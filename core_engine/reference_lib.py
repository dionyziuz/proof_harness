"""Generic, Dynamically Configurable External Lean 4 Reference Library Indexer & Hybrid Searcher.

Allows any proof_harness domain/campaign (e.g., number theory -> grh-lean, combinatorics -> custom libs)
to point dynamically via configuration (`REFERENCE_LEAN_LIBS` env var or `reference_libs.json`) at one
or more external Lean 4 library indexes, combining:
  1. Deterministic local JSON index (`index.json`) for fast (<10ms), exact Lean symbol/signature lookup
     with zero runtime service dependencies.
  2. Optional file-level local TurboVec semantic index (`index.tvim` + `turbovec_meta.json`) for
     conceptual mathematical discovery ("character sum bound", "primes in arithmetic progressions"),
     using the exact same `turbovec.IdMapIndex` + `fastembed` stack as `core_engine/memory.py`.
  3. Dependency-graph slicer (`extract_dependency_slice`) for exporting minimal, self-contained
     Subnet-66-safe drop-in packs from an external Lean 4 project.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import logging
import os
import re
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

logger = logging.getLogger(__name__)

# Lightweight in-process caches keyed by resolved path + mtime
_JSON_INDEX_CACHE: Dict[str, Tuple[float, Dict[str, Any]]] = {}
_TV_INDEX_CACHE: Dict[str, Tuple[float, float, Any, Dict[str, Any]]] = {}

_DECL_RE = re.compile(
    r"^(?:(?:noncomputable|protected|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.«»]+)", re.MULTILINE)
_MOD_DOC_RE = re.compile(r"/-!(.*?)-/", re.DOTALL)


def _uint64_id(text: str) -> int:
    digest = hashlib.sha256(text.encode("utf-8")).digest()
    return int.from_bytes(digest[:8], byteorder="little", signed=False) & 0x7FFFFFFFFFFFFFFF


def _extract_module_docstring(content: str) -> str:
    m = _MOD_DOC_RE.search(content[:8000])
    if not m:
        return ""
    doc = re.sub(r"\s+", " ", m.group(1)).strip()
    return doc[:1200]


def _extract_declarations(content: str, max_decls_per_file: int = 200) -> List[Dict[str, str]]:
    """Extracts top-level Lean declarations with compact type signatures and preceding doc comments."""
    lines = content.splitlines()
    n = len(lines)
    decls: List[Dict[str, str]] = []
    i = 0
    while i < n and len(decls) < max_decls_per_file:
        line = lines[i]
        m = _DECL_RE.match(line)
        if not m:
            i += 1
            continue
        kind, name = m.group(1), m.group(2)
        # Skip internal private helpers
        if line.lstrip().startswith("private "):
            i += 1
            continue
        # Capture brief preceding `/-- ... -/` doc comment if immediately above
        doc = ""
        if i > 0 and "-/" in lines[i - 1]:
            j = i - 1
            while j >= max(0, i - 12) and "/--" not in lines[j]:
                j -= 1
            if j >= 0 and "/--" in lines[j]:
                raw_doc = " ".join(lines[j:i])
                dm = re.search(r"/--(.*?)-/", raw_doc, re.DOTALL)
                if dm:
                    doc = re.sub(r"\s+", " ", dm.group(1)).strip()[:300]

        # Collect signature up to `:=` or `where` (max 8 lines)
        sig_parts = [line.strip()]
        k = i + 1
        while k < min(n, i + 8) and ":=" not in sig_parts[-1] and not sig_parts[-1].endswith("where"):
            nxt = lines[k].strip()
            if not nxt or _DECL_RE.match(lines[k]):
                break
            sig_parts.append(nxt)
            if ":=" in nxt or nxt.endswith("where"):
                break
            k += 1
        sig = " ".join(sig_parts)
        for stopper in (" := by", " :=", " where"):
            idx = sig.find(stopper)
            if idx != -1:
                sig = sig[:idx]
                break
        sig = re.sub(r"\s+", " ", sig).strip()[:420]

        decls.append({
            "kind": kind,
            "name": name,
            "signature": sig,
            "doc": doc,
            "line": str(i + 1),
        })
        i = max(i + 1, k)
    return decls


def _relpath_to_module(rel_path: str, module_prefix: str = "") -> str:
    stem = rel_path[:-5] if rel_path.endswith(".lean") else rel_path
    mod = stem.replace("/", ".").replace("\\", ".")
    if module_prefix:
        return f"{module_prefix.rstrip('.')}.{mod}"
    return mod


def build_reference_index(
    name: str,
    src_root: Path,
    out_dir: Path,
    module_prefix: str = "",
    build_turbovec: bool = True,
    description: str = "",
) -> Dict[str, Any]:
    """Builds a deterministic `index.json` + optional file-level TurboVec index for a Lean source root."""
    src_root = Path(src_root).resolve()
    out_dir = Path(out_dir).resolve()
    if not src_root.is_dir():
        raise FileNotFoundError(f"Lean source root does not exist: {src_root}")
    out_dir.mkdir(parents=True, exist_ok=True)

    lean_files = sorted(src_root.rglob("*.lean"))
    modules: List[Dict[str, Any]] = []
    total_decls = 0

    for lf in lean_files:
        rel = lf.relative_to(src_root).as_posix()
        try:
            content = lf.read_text(encoding="utf-8", errors="replace")
        except Exception as exc:
            logger.warning("Skipping %s: %s", lf, exc)
            continue
        mod_name = _relpath_to_module(rel, module_prefix=module_prefix)
        imports = _IMPORT_RE.findall(content[:6000])
        doc = _extract_module_docstring(content)
        decls = _extract_declarations(content)
        total_decls += len(decls)
        modules.append({
            "module": mod_name,
            "rel_path": rel,
            "size_bytes": lf.stat().st_size,
            "imports": imports,
            "doc": doc,
            "declarations": decls,
        })

    index_payload: Dict[str, Any] = {
        "schema_version": 1,
        "name": name,
        "description": description,
        "src_root": str(src_root),
        "module_prefix": module_prefix,
        "file_count": len(modules),
        "declaration_count": total_decls,
        "modules": modules,
    }
    index_json_path = out_dir / "index.json"
    tmp_json = index_json_path.with_suffix(".json.tmp")
    tmp_json.write_text(json.dumps(index_payload, ensure_ascii=False), encoding="utf-8")
    os.replace(tmp_json, index_json_path)

    tv_built = False
    tv_error = ""
    if build_turbovec and modules:
        try:
            import numpy as np
            import turbovec
            from core_engine.memory import _get_embedding_model

            os.environ.setdefault("OMP_NUM_THREADS", "4")
            model = _get_embedding_model()
            idx = turbovec.IdMapIndex(bit_width=4)
            meta_store: Dict[str, Dict[str, Any]] = {}
            texts: List[str] = []
            uids: List[int] = []

            for mod in modules:
                top_names = ", ".join(
                    d["name"] for d in mod["declarations"] if d["kind"] in ("theorem", "lemma", "def")
                )[:600]
                summary_text = (
                    f"Module: {mod['module']} ({mod['rel_path']})\n"
                    f"Summary: {mod['doc']}\n"
                    f"Key declarations: {top_names}"
                ).strip()
                uid = _uint64_id(f"{name}:{mod['rel_path']}")
                uids.append(uid)
                texts.append(summary_text)
                meta_store[str(uid)] = {
                    "library": name,
                    "module": mod["module"],
                    "rel_path": mod["rel_path"],
                    "doc": mod["doc"][:500],
                    "top_decls": [d["name"] for d in mod["declarations"][:12]],
                    "decl_count": len(mod["declarations"]),
                }

            vecs = np.array(list(model.embed(texts)), dtype=np.float32)
            ids_arr = np.array(uids, dtype=np.uint64)
            idx.add_with_ids(vecs, ids_arr)

            tv_path = out_dir / "index.tvim"
            meta_path = out_dir / "turbovec_meta.json"
            idx.write(str(tv_path))
            tmp_meta = meta_path.with_suffix(".json.tmp")
            tmp_meta.write_text(json.dumps(meta_store, ensure_ascii=False), encoding="utf-8")
            os.replace(tmp_meta, meta_path)
            tv_built = True
        except Exception as exc:
            tv_error = str(exc)
            logger.warning("TurboVec build skipped for reference library '%s': %s", name, exc)

    return {
        "name": name,
        "index_json": str(index_json_path),
        "file_count": len(modules),
        "declaration_count": total_decls,
        "turbovec_built": tv_built,
        "turbovec_error": tv_error,
    }


def _load_json_index(index_json_path: Path) -> Optional[Dict[str, Any]]:
    try:
        p = index_json_path.resolve()
        if not p.is_file():
            return None
        mtime = p.stat().st_mtime
        cached = _JSON_INDEX_CACHE.get(str(p))
        if cached is not None and cached[0] == mtime:
            return cached[1]
        data = json.loads(p.read_text(encoding="utf-8"))
        _JSON_INDEX_CACHE[str(p)] = (mtime, data)
        return data
    except Exception as exc:
        logger.warning("Failed to load reference library index %s: %s", index_json_path, exc)
        return None


def _load_turbovec_index(index_dir: Path) -> Optional[Tuple[Any, Dict[str, Any]]]:
    tv_path = index_dir / "index.tvim"
    meta_path = index_dir / "turbovec_meta.json"
    if not tv_path.is_file() or not meta_path.is_file():
        return None
    try:
        key = str(index_dir.resolve())
        tv_m = tv_path.stat().st_mtime
        meta_m = meta_path.stat().st_mtime
        cached = _TV_INDEX_CACHE.get(key)
        if cached is not None and cached[0] == tv_m and cached[1] == meta_m:
            return cached[2], cached[3]
        import turbovec

        idx = turbovec.IdMapIndex.load(str(tv_path))
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        _TV_INDEX_CACHE[key] = (tv_m, meta_m, idx, meta)
        return idx, meta
    except Exception as exc:
        logger.warning("Failed to load TurboVec reference index in %s: %s", index_dir, exc)
        return None


def _resolve_registry_entries(reg_path: Path) -> Tuple[List[Dict[str, Any]], List[Path]]:
    """Parses a `reference_libs.json` registry file and returns (library_entries, pack_dirs)."""
    libs: List[Dict[str, Any]] = []
    pack_dirs: List[Path] = []
    try:
        raw = json.loads(reg_path.read_text(encoding="utf-8"))
        base = reg_path.parent
        for item in raw.get("libraries", []):
            if not isinstance(item, dict) or not item.get("enabled", True):
                continue
            idx_rel = item.get("index_dir") or item.get("index_json")
            if not idx_rel:
                continue
            p = Path(idx_rel)
            if not p.is_absolute():
                p = (base / p).resolve()
            idx_json = p / "index.json" if p.is_dir() else p
            if idx_json.is_file():
                libs.append({
                    "name": item.get("name") or idx_json.parent.name,
                    "description": item.get("description", ""),
                    "index_json": idx_json,
                    "index_dir": idx_json.parent,
                })
        for pd in raw.get("packs_dirs", ["."]):
            p = Path(pd)
            if not p.is_absolute():
                p = (base / p).resolve()
            if p.is_dir():
                pack_dirs.append(p)
    except Exception as exc:
        logger.warning("Failed to parse reference_libs registry %s: %s", reg_path, exc)
    return libs, pack_dirs


def discover_reference_libs(
    work_dir: Optional[Path] = None,
    explicit_paths: Optional[str] = None,
) -> Tuple[List[Dict[str, Any]], List[Path]]:
    """Dynamically resolves configured external Lean reference libraries and drop-in pack directories.

    Resolution order:
      1. `explicit_paths` or `REFERENCE_LEAN_LIBS` env var (comma/colon-separated paths to
         `reference_libs.json`, index directories, or `index.json` files).
      2. Auto-discovery in `work_dir` and up to 2 ancestor levels for `reference_libs.json` or
         `shared_packs/reference_libs.json` (scoped strictly to local ancestors — zero disk sweeps).
    """
    raw_spec = (explicit_paths if explicit_paths is not None else os.getenv("REFERENCE_LEAN_LIBS", "")).strip()
    libs: List[Dict[str, Any]] = []
    pack_dirs: List[Path] = []
    seen_jsons: set[str] = set()
    seen_pdirs: set[str] = set()

    def _add_lib(entry: Dict[str, Any]) -> None:
        key = str(Path(entry["index_json"]).resolve())
        if key not in seen_jsons:
            seen_jsons.add(key)
            libs.append(entry)

    def _add_pdir(p: Path) -> None:
        key = str(p.resolve())
        if key not in seen_pdirs and p.is_dir():
            seen_pdirs.add(key)
            pack_dirs.append(p.resolve())

    # 1. Explicit paths from config / env var
    if raw_spec:
        for tok in re.split(r"[,:;]", raw_spec):
            tok = tok.strip()
            if not tok:
                continue
            p = Path(tok).expanduser()
            if not p.is_absolute() and work_dir:
                p = (Path(work_dir) / p).resolve()
            else:
                p = p.resolve()
            if p.is_file() and p.name == "reference_libs.json":
                r_libs, r_pdirs = _resolve_registry_entries(p)
                for e in r_libs:
                    _add_lib(e)
                for d in r_pdirs:
                    _add_pdir(d)
            elif p.is_file() and p.name.endswith(".json"):
                _add_lib({"name": p.parent.name, "description": "", "index_json": p, "index_dir": p.parent})
            elif p.is_dir():
                if (p / "reference_libs.json").is_file():
                    r_libs, r_pdirs = _resolve_registry_entries(p / "reference_libs.json")
                    for e in r_libs:
                        _add_lib(e)
                    for d in r_pdirs:
                        _add_pdir(d)
                elif (p / "index.json").is_file():
                    _add_lib({"name": p.name, "description": "", "index_json": p / "index.json", "index_dir": p})

    # 2. Scoped ancestor auto-discovery (work_dir, work_dir.parent, work_dir.parent.parent)
    if work_dir is not None:
        cur = Path(work_dir).resolve()
        for _ in range(3):
            for candidate in (cur / "reference_libs.json", cur / "shared_packs" / "reference_libs.json"):
                if candidate.is_file():
                    r_libs, r_pdirs = _resolve_registry_entries(candidate)
                    for e in r_libs:
                        _add_lib(e)
                    for d in r_pdirs:
                        _add_pdir(d)
            if cur.parent == cur:
                break
            cur = cur.parent

    return libs, pack_dirs


def list_shared_packs(
    work_dir: Optional[Path] = None,
    explicit_paths: Optional[str] = None,
) -> List[Dict[str, Any]]:
    """Lists pre-verified `pack_*.lean` drop-in files in configured `shared_packs/` directories."""
    _, pack_dirs = discover_reference_libs(work_dir=work_dir, explicit_paths=explicit_paths)
    packs: List[Dict[str, Any]] = []
    seen: set[str] = set()
    for pdir in pack_dirs:
        for pf in sorted(pdir.glob("pack_*.lean")):
            key = str(pf.resolve())
            if key in seen:
                continue
            seen.add(key)
            content = pf.read_text(encoding="utf-8", errors="replace")
            doc = _extract_module_docstring(content)
            decls = _extract_declarations(content, max_decls_per_file=50)
            packs.append({
                "name": pf.stem,
                "filename": pf.name,
                "path": key,
                "size_bytes": pf.stat().st_size,
                "doc": doc[:300],
                "decl_count": len(decls),
                "key_decls": [d["name"] for d in decls if d["kind"] in ("theorem", "lemma")][-8:],
            })
    return packs


def search_reference_libraries(
    query: str = "",
    work_dir: Optional[Path] = None,
    mode: str = "hybrid",
    limit: int = 12,
    explicit_paths: Optional[str] = None,
) -> str:
    """Hybrid search across all configured external Lean 4 reference libraries.

    Modes:
      - `exact`: Deterministic substring/token match on Lean declaration names, signatures, and paths.
      - `semantic`: Local TurboVec vector search over file-level module summaries.
      - `hybrid` (default): Runs both semantic module discovery (if TurboVec index exists) and exact
        Lean symbol/signature lookup, plus lists relevant pre-verified drop-in packs.
    """
    libs, _ = discover_reference_libs(work_dir=work_dir, explicit_paths=explicit_paths)
    packs = list_shared_packs(work_dir=work_dir, explicit_paths=explicit_paths)

    if not libs and not packs:
        return (
            "No external Lean reference libraries configured for this workspace. "
            "(Set REFERENCE_LEAN_LIBS or place a reference_libs.json in shared_packs/.)"
        )

    q = (query or "").strip()
    q_low = q.lower()
    tokens = [t for t in re.split(r"\s+", q_low) if t]
    limit = max(1, min(int(limit), 30))
    mode = (mode or "hybrid").strip().lower()

    out_lines: List[str] = []
    lib_summary = ", ".join(f"{e['name']}" for e in libs) or "none"
    out_lines.append(f"=== Reference Lean Libraries ({lib_summary}) | query={q!r} | mode={mode} ===")

    # 0. Matching pre-verified drop-in packs (always fast & high value)
    if packs:
        matching_packs = [
            p for p in packs
            if not tokens or all(
                t in f"{p['name']} {p['doc']} {' '.join(p['key_decls'])}".lower() for t in tokens
            ) or any(t in f"{p['name']} {p['doc']}".lower() for t in tokens)
        ]
        if matching_packs:
            out_lines.append("\n[Pre-Verified Drop-In Packs (ready to attach)]")
            for p in matching_packs[:5]:
                out_lines.append(
                    f"  • {p['name']} ({p['decl_count']} decls, {p['size_bytes']} B): {p['doc'][:180]}"
                )
                if p["key_decls"]:
                    out_lines.append(f"    key theorems: {', '.join(p['key_decls'][:6])}")

    # 1. Semantic file-level discovery via TurboVec
    if q and mode in ("hybrid", "semantic"):
        sem_hits: List[Tuple[float, Dict[str, Any]]] = []
        try:
            import numpy as np
            from core_engine.memory import _get_embedding_model

            model = None
            q_vec = None
            for lib in libs:
                tv_loaded = _load_turbovec_index(lib["index_dir"])
                if tv_loaded is None:
                    continue
                if model is None:
                    os.environ.setdefault("OMP_NUM_THREADS", "4")
                    model = _get_embedding_model()
                    q_vec = np.array([list(model.embed([q]))[0]], dtype=np.float32)
                idx, meta = tv_loaded
                k = min(max(limit, 5), max(1, len(meta)))
                scores, ids = idx.search(q_vec, k, allowlist=None)
                if len(scores) and len(ids):
                    for s, uid in zip(scores[0], ids[0]):
                        if uid == 18446744073709551615 or str(uid) not in meta:
                            continue
                        sem_hits.append((float(s), meta[str(uid)]))
        except Exception as exc:
            logger.debug("Semantic TurboVec search unavailable (falling back to exact): %s", exc)

        if sem_hits:
            sem_hits.sort(key=lambda x: x[0], reverse=True)
            top_sem = sem_hits[: min(limit, 8)]
            out_lines.append("\n[Semantic Module Matches (TurboVec)]")
            for score, payload in top_sem:
                decls_preview = ", ".join(payload.get("top_decls", [])[:6])
                out_lines.append(
                    f"  • [{score:.3f}] {payload.get('library')}:{payload.get('module')} "
                    f"({payload.get('decl_count', 0)} decls)"
                )
                if payload.get("doc"):
                    out_lines.append(f"    {payload['doc'][:220]}")
                if decls_preview:
                    out_lines.append(f"    decls: {decls_preview}")

    # 2. Exact / Token symbol & signature lookup via local JSON
    if mode in ("hybrid", "exact"):
        exact_hits: List[Tuple[int, str, str, Dict[str, str]]] = []
        for lib in libs:
            data = _load_json_index(lib["index_json"])
            if not data:
                continue
            lib_name = data.get("name") or lib["name"]
            for mod in data.get("modules", []):
                mod_name = mod.get("module", "")
                mod_doc_low = mod.get("doc", "").lower()
                mod_name_low = mod_name.lower()
                for d in mod.get("declarations", []):
                    d_name = d.get("name", "")
                    d_sig = d.get("signature", "")
                    d_doc = d.get("doc", "")
                    hay = f"{d_name} {d_sig} {d_doc} {mod_name_low} {mod_doc_low}".lower()
                    if not tokens:
                        if d.get("kind") in ("theorem", "lemma"):
                            exact_hits.append((1, lib_name, mod_name, d))
                        continue
                    if not all(t in hay for t in tokens):
                        continue
                    score = 0
                    dn_low = d_name.lower()
                    if q_low == dn_low:
                        score += 100
                    elif q_low in dn_low:
                        score += 50
                    score += sum(15 for t in tokens if t in dn_low)
                    score += sum(8 for t in tokens if t in mod_name_low)
                    score += sum(5 for t in tokens if t in d_sig.lower())
                    if d.get("kind") in ("theorem", "lemma"):
                        score += 3
                    exact_hits.append((score, lib_name, mod_name, d))

        exact_hits.sort(key=lambda x: x[0], reverse=True)
        out_lines.append(f"\n[Exact Symbol/Signature Matches (JSON, {len(exact_hits)} total)]")
        if not exact_hits:
            out_lines.append("  (no exact declaration matches — try broader keywords or single tokens)")
        else:
            for _, lib_name, mod_name, d in exact_hits[:limit]:
                out_lines.append(f"  • [{lib_name}:{mod_name}:{d.get('line', '?')}] `{d['signature']}`")
                if d.get("doc"):
                    out_lines.append(f"    {d['doc'][:180]}")

    return "\n".join(out_lines)


def extract_dependency_slice(
    index_json_path: Path,
    target_module: str,
    exclude_modules: Sequence[str] = ("Lib.Speed",),
) -> List[Dict[str, Any]]:
    """Computes the minimal topological import closure of `target_module` within an indexed library."""
    data = _load_json_index(Path(index_json_path))
    if not data:
        raise ValueError(f"Could not load index.json from {index_json_path}")

    by_mod: Dict[str, Dict[str, Any]] = {}
    for m in data.get("modules", []):
        by_mod[m["module"]] = m
        by_mod[m["rel_path"]] = m

    if target_module not in by_mod:
        # Try suffix match
        cands = [k for k in by_mod if k.endswith(target_module)]
        if len(cands) == 1:
            target_module = cands[0]
        else:
            raise KeyError(f"Module {target_module!r} not found in index (candidates: {cands[:5]})")

    excluded = set(exclude_modules)
    visited: set[str] = set()
    ordered: List[Dict[str, Any]] = []
    src_root = Path(data["src_root"])

    def dfs(mod_key: str) -> None:
        m = by_mod.get(mod_key)
        if not m:
            return
        canonical = m["module"]
        if canonical in visited or canonical in excluded:
            return
        visited.add(canonical)
        for imp in m.get("imports", []):
            if imp in by_mod and imp not in excluded:
                dfs(imp)
        item = dict(m)
        item["abs_path"] = str(src_root / m["rel_path"])
        ordered.append(item)

    dfs(target_module)
    return ordered


def read_reference_module(
    module: str,
    library: str = "",
    start_line: int = 1,
    max_lines: int = 160,
    work_dir: Optional[Path] = None,
    explicit_paths: Optional[str] = None,
) -> str:
    """Reads a paginated slice of a Lean 4 source file from a configured external reference library.

    Lets provers inspect and adapt/port exact `0 sorry` proofs into `Main.lean` (which
    `aggregate_verified_lemmas.py` then kernel-verifies into `Verified_Library.lean` for
    self-contained Subnet 66 bundling).
    """
    libs, _ = discover_reference_libs(work_dir=work_dir, explicit_paths=explicit_paths)
    if not libs:
        return "No external Lean reference libraries configured."

    mod_q = (module or "").strip()
    lib_q = (library or "").strip()
    start_line = max(1, int(start_line))
    max_lines = max(20, min(int(max_lines), 300))

    for lib in libs:
        if lib_q and lib["name"] != lib_q:
            continue
        data = _load_json_index(lib["index_json"])
        if not data:
            continue
        src_root = Path(data["src_root"]).resolve()
        for m in data.get("modules", []):
            if m["module"] == mod_q or m["rel_path"] == mod_q or m["module"].endswith(f".{mod_q}"):
                target = (src_root / m["rel_path"]).resolve()
                if not str(target).startswith(str(src_root)) or not target.is_file():
                    return f"ERROR: File path outside indexed root or missing: {m['rel_path']}"
                all_lines = target.read_text(encoding="utf-8", errors="replace").splitlines()
                end_line = min(len(all_lines), start_line + max_lines - 1)
                snippet = "\n".join(
                    f"{i}: {all_lines[i - 1]}" for i in range(start_line, end_line + 1)
                )
                more = (
                    f" (more lines: call read_reference_module({m['module']!r}, start_line={end_line + 1}))"
                    if end_line < len(all_lines)
                    else ""
                )
                return (
                    f"[{lib['name']}:{m['module']} | lines {start_line}..{end_line} of {len(all_lines)}]{more}\n"
                    f"Note: To use any lemma in a self-contained Subnet 66 proof, port it cleanly into Main.lean "
                    f"(prefixed with c<cycle>_, zero `import Lib.*`, zero `attribute`/`set_option`).\n\n"
                    f"{snippet}"
                )
    return f"Module {mod_q!r} not found in configured reference libraries ({[l['name'] for l in libs]})."


def format_reference_libs_briefing(
    work_dir: Optional[Path] = None,
    explicit_paths: Optional[str] = None,
) -> str:
    """Formats a compact prompt briefing when external reference libraries or shared packs are configured."""
    libs, _ = discover_reference_libs(work_dir=work_dir, explicit_paths=explicit_paths)
    packs = list_shared_packs(work_dir=work_dir, explicit_paths=explicit_paths)
    if not libs and not packs:
        return ""
    lines = ["\n\n--- EXTERNAL LEAN 4 REFERENCE LIBRARIES & SHARED PACKS (ON-DEMAND) ---"]
    for lib in libs:
        data = _load_json_index(lib["index_json"])
        fc = data.get("file_count", "?") if data else "?"
        dc = data.get("declaration_count", "?") if data else "?"
        desc = lib.get("description") or (data.get("description", "") if data else "")
        lines.append(f"- Reference library `{lib['name']}` ({fc} files, {dc} decls): {desc}")
    if packs:
        pack_names = ", ".join(p["name"] for p in packs[:8])
        lines.append(f"- Pre-verified Subnet-66 drop-in packs (`shared_packs/`): {pack_names}")
    lines.append(
        "- REPL tools: call `search_reference_library('topic or symbol')` (hybrid TurboVec + exact JSON), "
        "`read_reference_module('Lib.Analytic.PolyaVinogradov')` to inspect/port a proof into `Main.lean` "
        "(prefixed with `c<cycle>_`, zero `attribute`/`set_option`, so `aggregate_verified_lemmas.py` banks it "
        "into `Verified_Library.lean`), and `list_shared_packs()`."
    )
    return "\n".join(lines) + "\n"


def _main() -> None:
    parser = argparse.ArgumentParser(description="External Lean 4 Reference Library Indexer & Searcher")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_build = sub.add_parser("build", help="Build JSON + TurboVec index for a Lean source root")
    p_build.add_argument("--name", required=True)
    p_build.add_argument("--src-root", required=True)
    p_build.add_argument("--out-dir", required=True)
    p_build.add_argument("--module-prefix", default="")
    p_build.add_argument("--description", default="")
    p_build.add_argument("--no-turbovec", action="store_true")

    p_search = sub.add_parser("search", help="Search configured reference libraries")
    p_search.add_argument("query", nargs="?", default="")
    p_search.add_argument("--work-dir", default=".")
    p_search.add_argument("--paths", default=None)
    p_search.add_argument("--mode", choices=["hybrid", "exact", "semantic"], default="hybrid")
    p_search.add_argument("--limit", type=int, default=10)

    p_slice = sub.add_parser("slice", help="Print topological dependency slice for a module")
    p_slice.add_argument("--index-json", required=True)
    p_slice.add_argument("--module", required=True)

    args = parser.parse_args()
    if args.cmd == "build":
        res = build_reference_index(
            name=args.name,
            src_root=Path(args.src_root),
            out_dir=Path(args.out_dir),
            module_prefix=args.module_prefix,
            build_turbovec=not args.no_turbovec,
            description=args.description,
        )
        print(json.dumps(res, indent=2))
    elif args.cmd == "search":
        print(
            search_reference_libraries(
                query=args.query,
                work_dir=Path(args.work_dir),
                mode=args.mode,
                limit=args.limit,
                explicit_paths=args.paths,
            )
        )
    elif args.cmd == "slice":
        sl = extract_dependency_slice(Path(args.index_json), args.module)
        print(f"Topological slice for {args.module} ({len(sl)} files):")
        for item in sl:
            print(f"  - {item['module']} ({item['size_bytes']} B) -> {item['abs_path']}")


if __name__ == "__main__":
    _main()
