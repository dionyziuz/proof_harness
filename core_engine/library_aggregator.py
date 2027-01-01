#!/usr/bin/env python3
"""Universal Lean 4 Verified Library Aggregator, Incremental `.olean` Cache & Milestone Tracker.

Provides:
1. Deterministic extraction and deduplication of Lean 4 declarations (`def`, `abbrev`,
   `lemma`, `theorem`, `structure`, `inductive`) from curated `.lean` files, `Main.lean`,
   and session logs with watermarked incremental log scanning.
2. Verbatim `Challenge.lean` Target Lock & monotonic Signature Guarding (`lean_harness_guards`).
3. Hash-keyed `PreloadLib_<sha>.olean` precompilation & cache pruning (`ensure_preloaded_olean`,
   `prewarm_preloaded_olean`) plus fast incremental certification of newly harvested declarations
   against the cached baseline `.olean` before full-library kernel verification.
4. Granular per-cycle Lean module export (`lean_modules/`) and session log archiving (`chat_logs.zip`).
5. `milestones.json` progress and alpine pitch computation (`compute_milestone_progress`).

Zero hardcoded secrets or personal paths.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple
import zipfile

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

try:
    from core_engine.lean_harness_guards import (
        prune_retired_declarations,
        snapshot_and_verify_library_signatures,
        write_library_index_markdown,
    )
except ImportError:  # pragma: no cover
    prune_retired_declarations = None
    snapshot_and_verify_library_signatures = None
    write_library_index_markdown = None

DEFAULT_VALIDATOR_ROOT = Path(
    os.environ.get(
        "CONJECTURES_VALIDATOR_ROOT",
        str(Path.home() / ".cache" / "conjectures" / "verifier" / "conjectures-validator"),
    )
)
DEFAULT_TASKS_ROOT = Path(
    os.environ.get(
        "CONJECTURES_TASKS_ROOT",
        str(Path.home() / ".cache" / "conjectures" / "verifier" / "conjectures-tasks"),
    )
)

SHARED_PACK_RE = re.compile(
    r"^-- === BEGIN SHARED PACK: ([A-Za-z0-9_.-]+) ===\n.*?^-- === END SHARED PACK: \1 ===",
    re.MULTILINE | re.DOTALL,
)
_BASE_LEAN_PATH_CACHE: Dict[str, str] = {}
_PRELOAD_OLEAN_CACHE: Dict[str, Optional[Tuple[Path, str]]] = {}


def restore_unlimited_as() -> None:
    """Restore RLIMIT_AS to hard limit in child `lake env lean` processes.

    Python REPL sandboxes may lower RLIMIT_AS, whereas Lean 4 mmaps `.olean`
    files and thread arenas requiring larger virtual address space.
    """
    try:
        import resource

        _, hard = resource.getrlimit(resource.RLIMIT_AS)
        resource.setrlimit(resource.RLIMIT_AS, (hard, hard))
    except Exception:
        pass


def validator_env(
    validator_root: Optional[Path] = None,
    extra_lean_path: Optional[Path] = None,
) -> Dict[str, str]:
    """Constructs environment variables for invoking the pinned Lean 4 validator."""
    vroot = Path(validator_root or DEFAULT_VALIDATOR_ROOT)
    elan_dir = vroot / ".elan"
    env = dict(os.environ)
    env["ELAN_HOME"] = str(elan_dir)
    env["PATH"] = f"{elan_dir / 'bin'}{os.pathsep}{os.environ.get('PATH', '')}"
    if extra_lean_path is not None:
        vkey = str(vroot.resolve())
        base_lp = _BASE_LEAN_PATH_CACHE.get(vkey)
        if base_lp is None:
            lake_bin = elan_dir / "bin" / "lake"
            if lake_bin.is_file():
                p = subprocess.run(
                    [str(lake_bin), "env", "printenv", "LEAN_PATH"],
                    cwd=str(vroot),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=30.0,
                    check=False,
                    preexec_fn=restore_unlimited_as,
                )
                base_lp = p.stdout.strip()
            else:
                base_lp = ""
            _BASE_LEAN_PATH_CACHE[vkey] = base_lp
        env["LEAN_PATH"] = (
            f"{extra_lean_path}{os.pathsep}{base_lp}" if base_lp else str(extra_lean_path)
        )
    return env


def strip_preloaded_duplicates(code: str, lib_body: str) -> str:
    """Removes top-level declarations in `code` whose names already exist in `lib_body`."""
    if not lib_body or not code:
        return code
    all_names = set(
        re.findall(
            r"^\s*(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:(\[{.=]+)",
            lib_body,
            flags=re.MULTILINE,
        )
    )
    preload_names = all_names - {"target"}
    if not preload_names:
        return code
    decl_re = re.compile(
        r"^(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:(\[{.=]+)\b.*?"
        r"(?=\n(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|namespace|end|section|#check|#eval|#print)\b|\Z)",
        re.MULTILINE | re.DOTALL,
    )
    out_parts: List[str] = []
    last_idx = 0
    for m in decl_re.finditer(code):
        name = m.group(1)
        out_parts.append(code[last_idx : m.start()])
        if name not in preload_names:
            out_parts.append(m.group(0))
        last_idx = m.end()
    out_parts.append(code[last_idx:])
    return "".join(out_parts).strip()


def prune_preload_cache(cache_dir: Path, keep: int = 3) -> None:
    """Bounds disk usage in `.work/preload_cache` by keeping newest `keep` valid `.olean` entries."""
    try:
        now_t = time.time()
        for tmp_f in cache_dir.glob("PreloadLib_*.tmp*"):
            try:
                if tmp_f.is_file() and (now_t - tmp_f.stat().st_mtime) > 1800.0:
                    tmp_f.unlink(missing_ok=True)
            except Exception:
                pass
        oleans = sorted(
            (p for p in cache_dir.glob("PreloadLib_*.olean") if p.is_file()),
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )
        kept_stems = {p.stem for p in oleans[:keep]}
        for stale_olean in oleans[keep:]:
            stale_olean.unlink(missing_ok=True)
            stale_olean.with_suffix(".lean").unlink(missing_ok=True)
        for lean_f in cache_dir.glob("PreloadLib_*.lean"):
            try:
                if lean_f.stem not in kept_stems and not lean_f.with_suffix(".olean").is_file():
                    if (now_t - lean_f.stat().st_mtime) > 1800.0:
                        lean_f.unlink(missing_ok=True)
            except Exception:
                pass
    except Exception:
        pass


def ensure_preloaded_olean(
    header_txt: str,
    lib_body: str,
    footer_txt: str = "\n\nend Bounty\n\n",
    *,
    validator_root: Optional[Path] = None,
    timeout_s: float = 300.0,
) -> Optional[Tuple[Path, str]]:
    """Precompiles `header_txt + lib_body + footer_txt` to an atomic hash-keyed `PreloadLib_<hash>.olean`."""
    if not lib_body.strip():
        return None
    if header_txt:
        lib_body = strip_preloaded_duplicates(lib_body, header_txt)

    vroot = Path(validator_root or DEFAULT_VALIDATOR_ROOT)
    lake_bin = vroot / ".elan" / "bin" / "lake"
    if not lake_bin.is_file():
        return None

    key = hashlib.sha256(f"{header_txt}\n{lib_body}\n{footer_txt}".encode("utf-8")).hexdigest()[:16]
    cache_key = f"{vroot.resolve()}::{key}"
    if cache_key in _PRELOAD_OLEAN_CACHE:
        cached = _PRELOAD_OLEAN_CACHE[cache_key]
        if cached is not None:
            cached_olean = cached[0] / f"{cached[1]}.olean"
            if cached_olean.is_file() and cached_olean.stat().st_size > 0:
                return cached

    cache_dir = vroot / ".work" / "preload_cache"
    cache_dir.mkdir(parents=True, exist_ok=True)
    mod_name = f"PreloadLib_{key}"
    mod_lean = cache_dir / f"{mod_name}.lean"
    mod_olean = cache_dir / f"{mod_name}.olean"

    if not mod_olean.is_file() or mod_olean.stat().st_size == 0:
        src = (
            f"{header_txt}\nsection\nset_option linter.unusedVariables false\n"
            f"{lib_body}\nend\n{footer_txt}"
        )
        if not mod_lean.is_file():
            tmp_lean = cache_dir / f"{mod_name}.{os.getpid()}.lean.tmp"
            tmp_lean.write_text(src, encoding="utf-8")
            os.replace(tmp_lean, mod_lean)
        tmp_olean = cache_dir / f"{mod_name}.{os.getpid()}.olean.tmp"
        env = validator_env(validator_root=vroot, extra_lean_path=cache_dir)
        t0 = time.perf_counter()
        print(f"[PreloadCache] Precompiling {mod_name}.olean ...", flush=True)
        try:
            proc = subprocess.run(
                [str(lake_bin), "env", "lean", f"--root={cache_dir}", "-o", str(tmp_olean), str(mod_lean)],
                cwd=str(vroot),
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
                preexec_fn=restore_unlimited_as,
            )
            if proc.returncode != 0 or not tmp_olean.is_file() or tmp_olean.stat().st_size == 0:
                _PRELOAD_OLEAN_CACHE[cache_key] = None
                return None
            os.replace(tmp_olean, mod_olean)
            print(
                f"[PreloadCache] Built {mod_name}.olean in {time.perf_counter() - t0:.1f}s.",
                flush=True,
            )
            prune_preload_cache(cache_dir, keep=3)
        except subprocess.TimeoutExpired:
            _PRELOAD_OLEAN_CACHE[cache_key] = None
            return None
        finally:
            tmp_olean.unlink(missing_ok=True)

    res = (cache_dir, mod_name)
    _PRELOAD_OLEAN_CACHE[cache_key] = res
    return res


def resolve_task_bundle_dir(
    work_dir: Path,
    task_file: Optional[Path] = None,
    tasks_root: Optional[Path] = None,
) -> Optional[Path]:
    """Resolves `task_bundle/` inside `work_dir` or the external validator tasks cache."""
    local_bundle = work_dir / "task_bundle"
    if (local_bundle / "manifest.json").is_file():
        return local_bundle

    task_id = ""
    t_file = task_file
    if t_file is None:
        cands = sorted(work_dir.glob("task_*.json"))
        t_file = cands[0] if cands else None
    if t_file is not None and t_file.is_file():
        try:
            tdata = json.loads(t_file.read_text(encoding="utf-8"))
            task_id = str(tdata.get("subnet66_task_id") or tdata.get("task_id") or "").strip()
        except Exception:
            task_id = ""
    if not task_id:
        task_id = work_dir.name

    troot = Path(tasks_root or DEFAULT_TASKS_ROOT)
    v2_path = troot / "versions" / task_id
    if (v2_path / "manifest.json").is_file():
        return v2_path
    if troot.is_dir():
        for p in troot.glob("pool/*/*/manifest.json"):
            try:
                m = json.loads(p.read_text(encoding="utf-8"))
                if m.get("task_id") == task_id:
                    return p.parent
            except Exception:
                continue
    return None


def resolve_solution_wrapper(
    work_dir: Path,
    *,
    task_file: Optional[Path] = None,
    bundle_dir: Optional[Path] = None,
) -> Tuple[str, str]:
    """Returns `(header_txt, footer_txt)` for wrapping preloaded library `.olean` builds."""
    bdir = bundle_dir or resolve_task_bundle_dir(work_dir, task_file=task_file)
    header_candidates = [
        work_dir / "SolutionHeader.lean.txt",
        *([] if bdir is None else [bdir / "SolutionHeader.lean.txt"]),
    ]
    footer_candidates = [
        work_dir / "SolutionFooter.lean.txt",
        *([] if bdir is None else [bdir / "SolutionFooter.lean.txt"]),
    ]
    header_txt = ""
    for hp in header_candidates:
        if hp.is_file():
            header_txt = hp.read_text(encoding="utf-8")
            break
    if not header_txt:
        imports = detect_task_imports(task_file)
        header_txt = "\n".join(imports) + "\n\n"

    footer_txt = ""
    for fp in footer_candidates:
        if fp.is_file():
            footer_txt = fp.read_text(encoding="utf-8")
            break
    if not footer_txt and "namespace Bounty" in header_txt:
        footer_txt = "\n\nend Bounty\n\n"
    return header_txt, footer_txt


def prewarm_preloaded_olean(
    work_dir: Path,
    *,
    task_file: Optional[Path] = None,
    library_file: Optional[Path] = None,
    validator_root: Optional[Path] = None,
    bundle_dir: Optional[Path] = None,
) -> Optional[Tuple[Path, str]]:
    """Pre-warms the hash-keyed `PreloadLib_*.olean` cache for `Verified_Library.lean`."""
    work_dir = Path(work_dir).resolve()
    lib_p = Path(library_file) if library_file is not None else resolve_library_file(work_dir)
    if not lib_p.is_file():
        return None
    header_txt, footer_txt = resolve_solution_wrapper(
        work_dir, task_file=task_file, bundle_dir=bundle_dir
    )
    lib_lines = [
        line
        for line in lib_p.read_text(encoding="utf-8", errors="replace").splitlines()
        if not line.startswith("import ") and not line.startswith("set_option ")
    ]
    lib_body = "\n".join(lib_lines).strip()
    if not lib_body:
        return None
    return ensure_preloaded_olean(
        header_txt,
        lib_body,
        footer_txt,
        validator_root=validator_root,
    )


def resolve_task_file(work_dir: Path, explicit_task_file: Optional[Path] = None) -> Optional[Path]:
    """Resolves task JSON inside `work_dir` (`task_subnet66_*.json` or `task_*.json`)."""
    if explicit_task_file is not None:
        return Path(explicit_task_file).resolve()
    env_tf = os.environ.get("CONJECTURES_TASK_FILE", "").strip()
    if env_tf:
        p = Path(env_tf).resolve()
        if p.is_file():
            return p
    for pat in ("task_subnet66_*.json", "task_*.json"):
        cands = sorted(work_dir.glob(pat))
        if cands:
            return cands[0].resolve()
    return None


def resolve_library_file(work_dir: Path, explicit_library_file: Optional[Path] = None) -> Path:
    """Resolves verified library `.lean` path inside `work_dir`."""
    if explicit_library_file is not None:
        return Path(explicit_library_file).resolve()
    env_lib = (
        os.environ.get("CONJECTURES_LIBRARY_FILE", "").strip()
        or os.environ.get("ERDOS985_PRELOAD_LIB", "").strip()
    )
    if env_lib:
        p = Path(env_lib).resolve()
        if p.parent == work_dir.resolve() or p.is_file():
            return p
    legacy = work_dir / "Erdos985_Verified_Library.lean"
    if legacy.is_file():
        return legacy
    return work_dir / "Verified_Library.lean"


def split_shared_packs(text: str) -> Tuple[List[str], str]:
    """Extracts verbatim `-- === BEGIN SHARED PACK: ... ===` blocks intact."""
    packs = [m.group(0).strip() for m in SHARED_PACK_RE.finditer(text)]
    rest = SHARED_PACK_RE.sub("", text)
    return packs, rest


def strip_markdown_fences(text: str) -> str:
    """Removes stray markdown code fences and standalone block comments."""
    lines = [line for line in text.splitlines() if not line.strip().startswith("```")]
    cleaned = "\n".join(lines)
    cleaned = re.sub(r"/\-.*?\-/", "", cleaned, flags=re.DOTALL)
    return cleaned


def extract_lean_blocks_from_log(log_text: str) -> List[str]:
    """Extracts ```lean ... ``` code blocks AND triple-quoted Python probe_lean strings."""
    blocks: List[str] = []
    for m in re.finditer(r"```lean\s*\n(.*?)```", log_text, flags=re.DOTALL):
        blocks.append(m.group(1))
    for m in re.finditer(r"(?:r|f)?(?:\"\"\"|''')\s*\n(.*?)(?:\"\"\"|''')", log_text, flags=re.DOTALL):
        chunk = m.group(1)
        if re.search(
            r"^(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+c\d+_",
            chunk,
            flags=re.MULTILINE,
        ):
            blocks.append(chunk)
    return blocks


def extract_declarations(code: str) -> Dict[str, str]:
    """Extracts top-level `def`/`abbrev`/`theorem`/`lemma`/`structure`/`inductive` declarations."""
    cleaned = strip_markdown_fences(code)
    decl_re = re.compile(
        r"^(?:(?:open\s+[^\n]+\s+in\s*\n)*)(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:(\[{.=]+)\b.*?"
        r"(?=\n(?:open\s+[^\n]+\s+in\s*\n)*(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|namespace|end|section|open\s+|#check|#eval|#print)\b|\Z)",
        re.MULTILINE | re.DOTALL,
    )
    decls: Dict[str, str] = {}
    forbidden_re = re.compile(r"\b(?:sorry|admit|sorryAx|axiom)\b")
    dotted_re = re.compile(
        r"^(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+[^\s:(\[{.=]+\."
    )
    for m in decl_re.finditer(cleaned):
        name = m.group(1)
        if name in ("target", "foo"):
            continue
        full_text = m.group(0).strip()
        if dotted_re.match(full_text):
            continue
        if "..." in full_text or not re.search(r":=|\bwhere\b|=>", full_text):
            continue
        if forbidden_re.search(full_text):
            continue
        head_before_assign = full_text.split(":=", 1)[0]
        header_before_colon = head_before_assign.split(":", 1)[0] if ":" in head_before_assign else ""
        has_binder = ("(" in header_before_colon) or ("{" in header_before_colon) or ("[" in header_before_colon)
        if not has_binder and re.match(r"^(?:lemma|theorem)\b", full_text):
            rhs = full_text.split(":=", 1)[1].strip() if ":=" in full_text else ""
            if re.match(r"^(?:by\s+)?(?:norm_num|omega|ring|decide|simp|trivial|rfl|le_refl\b.*)$", rhs):
                continue
        decls[name] = full_text
    return decls


def _normalize_sig(sig: str) -> str:
    return re.sub(r"\s+", " ", sig).strip()


def detect_challenge_target_sigs(work_dir: Path) -> Dict[str, str]:
    """Extracts exact normalized theorem signatures for `theorem target_*` from `Challenge.lean`."""
    ch_path = work_dir / "Challenge.lean"
    if not ch_path.is_file():
        ch_path = work_dir / "task_bundle" / "Challenge.lean"
    if not ch_path.is_file():
        return {}
    try:
        text = ch_path.read_text(encoding="utf-8", errors="replace")
    except Exception:
        return {}
    sigs: Dict[str, str] = {}
    for m in re.finditer(
        r"^(?:theorem|lemma)\s+(target(?:_[A-Za-z0-9]+)?)\b(.*?):=\s*by\s+sorry\b",
        text,
        re.MULTILINE | re.DOTALL,
    ):
        name = m.group(1)
        sig_clean = re.sub(r"--[^\n]*", "", m.group(2))
        sigs[name] = _normalize_sig(sig_clean)
    return sigs


def decl_matches_challenge_sig(name: str, full_text: str, challenge_sigs: Dict[str, str]) -> bool:
    """Rejects weakened/reward-hacked `target_*` stubs that do not match `Challenge.lean` verbatim."""
    expected = challenge_sigs.get(name)
    if expected is None:
        return True
    head = full_text.split(":=", 1)[0]
    m = re.match(
        r"^(?:(?:open\s+[^\n]+\s+in\s*\n)*)(?:noncomputable\s+)?(?:theorem|lemma)\s+[^\s:(\[{.=]+\b(.*)$",
        head,
        re.DOTALL,
    )
    if not m:
        return False
    actual = _normalize_sig(re.sub(r"--[^\n]*", "", m.group(1)))
    return actual == expected


def detect_task_imports(task_file: Optional[Path] = None) -> List[str]:
    """Extracts validator wrapper `import ...` lines from `task_file`."""
    imports = ["import Mathlib"]
    if task_file is not None and task_file.is_file():
        try:
            prompt = json.loads(task_file.read_text(encoding="utf-8")).get("prompt", "")
            m = re.search(r"1\.\s*EXACT VALIDATOR WRAPPER.*?```lean\s*(.*?)```", prompt, re.DOTALL)
            if m:
                for line in m.group(1).splitlines():
                    s = line.strip()
                    if s.startswith("import ") and s not in imports:
                        imports.append(s)
        except Exception:
            pass
    return imports


def detect_task_open_scoped(work_dir: Path) -> List[str]:
    """Preserves `open scoped ...` lines from `SolutionHeader.lean.txt` / `Challenge.lean`."""
    opens: List[str] = []
    for fname in ("SolutionHeader.lean.txt", "Challenge.lean"):
        p = work_dir / fname
        if p.is_file():
            try:
                for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
                    s = line.strip()
                    if s.startswith("open scoped ") and s not in opens:
                        opens.append(s)
            except Exception:
                pass
    return opens


def render_library(
    decls: Dict[str, str],
    *,
    problem_label: str = "proof_harness",
    imports: Optional[Sequence[str]] = None,
    open_scoped: Optional[Sequence[str]] = None,
    shared_packs: Optional[Sequence[str]] = None,
) -> Tuple[str, List[Tuple[int, int, str]]]:
    """Renders the unified Lean 4 library and returns `(content, [(start_line, end_line, name)])`."""
    imp_lines = list(imports) if imports else ["import Mathlib"]
    open_lines = list(open_scoped) if open_scoped else []
    header_lines = [
        "-- ==============================================================================",
        f"-- {problem_label}: Aggregated Formal Lemma Library",
        "-- Pinned to Lean 4 / Mathlib (validator environment)",
        "-- All declarations 100% certified by Lean 4 kernel with 0 sorry and core axioms.",
        f"-- Last updated: {datetime.now(timezone.utc).isoformat()} | Total Declarations: {len(decls)}",
        "-- ==============================================================================",
        "",
        *imp_lines,
        "",
        "set_option linter.unusedVariables false",
        *open_lines,
        "",
    ]
    if shared_packs:
        for pk in shared_packs:
            header_lines.extend(pk.splitlines())
            header_lines.append("")

    current_line = len(header_lines) + 1
    body_blocks: List[str] = []
    spans: List[Tuple[int, int, str]] = []
    for name, body in decls.items():
        b_lines = body.splitlines()
        start_line = current_line
        end_line = current_line + len(b_lines) - 1
        spans.append((start_line, end_line, name))
        body_blocks.append(body)
        current_line = end_line + 2

    full_text = "\n".join(header_lines) + "\n" + "\n\n".join(body_blocks) + "\n"
    return full_text, spans


def _certify_incremental_delta(
    delta_decls: Dict[str, str],
    *,
    preload_olean: Tuple[Path, str],
    library_file: Path,
    validator_root: Path,
    open_scoped: Sequence[str],
    fallback_bodies: Optional[Dict[str, List[str]]] = None,
    max_prune_rounds: int = 40,
    timeout_s: float = 120.0,
) -> Tuple[Dict[str, str], List[str], bool]:
    """Fast incremental certification of ONLY `delta_decls` by importing `PreloadLib_<hash>.olean`."""
    cache_dir, mod_name = preload_olean
    lake_bin = validator_root / ".elan" / "bin" / "lake"
    if not lake_bin.is_file():
        return dict(delta_decls), [], False

    working = dict(delta_decls)
    pruned: List[str] = []
    alt_pool: Dict[str, List[str]] = {
        k: list(v) for k, v in (fallback_bodies or {}).items() if v and k in working
    }
    env = validator_env(validator_root=validator_root, extra_lean_path=cache_dir)
    err_line_re = re.compile(r":(\d+):\d+:\s*error\b")
    tmp_delta = library_file.with_suffix(".delta.tmp.lean")

    try:
        for attempt in range(1, max_prune_rounds + 1):
            if not working:
                return {}, pruned, True
            header_lines = [
                f"import {mod_name}",
                "set_option linter.unusedVariables false",
                *open_scoped,
                "",
            ]
            cur_line = len(header_lines) + 1
            blocks: List[str] = []
            spans: List[Tuple[int, int, str]] = []
            for name, body in working.items():
                b_lines = body.splitlines()
                s_ln = cur_line
                e_ln = cur_line + len(b_lines) - 1
                spans.append((s_ln, e_ln, name))
                blocks.append(body)
                cur_line = e_ln + 2
            content = "\n".join(header_lines) + "\n" + "\n\n".join(blocks) + "\n"
            tmp_delta.write_text(content, encoding="utf-8")

            try:
                proc = subprocess.run(
                    [str(lake_bin), "env", "lean", str(tmp_delta)],
                    cwd=str(validator_root),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    check=False,
                    preexec_fn=restore_unlimited_as,
                )
            except subprocess.TimeoutExpired:
                return working, pruned, False

            combined_out = (proc.stdout or "") + "\n" + (proc.stderr or "")
            if proc.returncode == 0 and not err_line_re.search(combined_out):
                print(
                    f"⚡ Incremental .olean check certified {len(working)} new declaration(s) "
                    f"against {mod_name}.olean on pass {attempt}.",
                    flush=True,
                )
                return working, pruned, True

            error_lines = {int(m.group(1)) for m in err_line_re.finditer(combined_out)}
            bad_names: List[str] = []
            for s_ln, e_ln, name in spans:
                if any(s_ln <= err_l <= e_ln for err_l in error_lines):
                    if name not in bad_names:
                        bad_names.append(name)
            if not bad_names:
                return working, pruned, False

            for name in bad_names:
                alts = alt_pool.get(name)
                if alts:
                    working[name] = alts.pop(0)
                else:
                    working.pop(name, None)
                    pruned.append(name)
        return working, pruned, False
    finally:
        tmp_delta.unlink(missing_ok=True)


def verify_and_prune_library(
    decls: Dict[str, str],
    *,
    library_file: Path,
    validator_root: Optional[Path] = None,
    problem_label: str = "proof_harness",
    imports: Optional[Sequence[str]] = None,
    open_scoped: Optional[Sequence[str]] = None,
    shared_packs: Optional[Sequence[str]] = None,
    max_prune_rounds: int = 40,
    timeout_s: float = 180.0,
    fallback_bodies: Optional[Dict[str, List[str]]] = None,
    prev_decls: Optional[Dict[str, str]] = None,
    work_dir: Optional[Path] = None,
    task_file: Optional[Path] = None,
    incremental: bool = True,
) -> Tuple[Dict[str, str], List[str], bool]:
    """Verifies `decls` against `lake env lean` (with optional `.olean` incremental pre-pruning)
    and atomically writes `library_file` only when 100% kernel verification succeeds."""
    working_decls = dict(decls)
    pruned_names: List[str] = []
    alt_pool: Dict[str, List[str]] = {
        k: list(v) for k, v in (fallback_bodies or {}).items() if v
    }

    vroot = Path(validator_root or DEFAULT_VALIDATOR_ROOT)
    lake_bin = vroot / ".elan" / "bin" / "lake"
    if not lake_bin.is_file():
        print("⚠️ Validator lake binary not found; leaving existing library untouched.")
        return working_decls, pruned_names, False

    # Optional fast incremental pre-pruning against cached baseline .olean
    if (
        incremental
        and prev_decls
        and work_dir is not None
        and library_file.is_file()
        and len(prev_decls) >= 10
    ):
        delta_keys = [k for k in working_decls.keys() if k not in prev_decls]
        if delta_keys:
            baseline_olean = prewarm_preloaded_olean(
                work_dir,
                task_file=task_file,
                library_file=library_file,
                validator_root=vroot,
            )
            if baseline_olean is not None:
                delta_map = {k: working_decls[k] for k in delta_keys}
                cert_delta, inc_pruned, inc_ok = _certify_incremental_delta(
                    delta_map,
                    preload_olean=baseline_olean,
                    library_file=library_file,
                    validator_root=vroot,
                    open_scoped=open_scoped or [],
                    fallback_bodies=alt_pool,
                    max_prune_rounds=max_prune_rounds,
                    timeout_s=min(timeout_s, 120.0),
                )
                if inc_ok:
                    for p_name in inc_pruned:
                        working_decls.pop(p_name, None)
                        pruned_names.append(p_name)
                    for k, body in cert_delta.items():
                        working_decls[k] = body

    env = validator_env(validator_root=vroot)
    err_line_re = re.compile(r":(\d+):\d+:\s*error\b")
    tmp_library = library_file.with_suffix(".tmp.lean")

    try:
        for attempt in range(1, max_prune_rounds + 1):
            content, spans = render_library(
                working_decls,
                problem_label=problem_label,
                imports=imports,
                open_scoped=open_scoped,
                shared_packs=shared_packs,
            )
            tmp_library.write_text(content, encoding="utf-8")

            try:
                proc = subprocess.run(
                    [str(lake_bin), "env", "lean", str(tmp_library)],
                    cwd=str(vroot),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=timeout_s,
                    check=False,
                    preexec_fn=restore_unlimited_as,
                )
            except subprocess.TimeoutExpired:
                print(
                    f"⚠️ Lean kernel check timed out after {timeout_s}s on attempt {attempt}; keeping existing library."
                )
                return working_decls, pruned_names, False

            combined_out = (proc.stdout or "") + "\n" + (proc.stderr or "")
            if proc.returncode == 0 and not err_line_re.search(combined_out):
                swap_tmp = library_file.with_suffix(f".{os.getpid()}.swap.tmp")
                swap_tmp.write_text(content, encoding="utf-8")
                os.replace(swap_tmp, library_file)
                print(
                    f"✅ Lean 4 kernel verified {len(working_decls)} declarations (0 errors, 0 sorry) on pass {attempt}."
                )
                return working_decls, pruned_names, True

            error_lines = {int(m.group(1)) for m in err_line_re.finditer(combined_out)}
            bad_names_this_round: List[str] = []
            for start_l, end_l, name in spans:
                if any(start_l <= err_l <= end_l for err_l in error_lines):
                    if name not in bad_names_this_round:
                        bad_names_this_round.append(name)

            if not bad_names_this_round:
                print("⚠️ Lean reported errors outside mapped declaration spans; keeping existing library:")
                print("\n".join(combined_out.splitlines()[:20]))
                return working_decls, pruned_names, False

            swapped_names: List[str] = []
            dropped_names: List[str] = []
            for name in bad_names_this_round:
                alts = alt_pool.get(name)
                if alts:
                    working_decls[name] = alts.pop(0)
                    swapped_names.append(name)
                else:
                    working_decls.pop(name, None)
                    pruned_names.append(name)
                    dropped_names.append(name)
            if swapped_names:
                print(
                    f"🔁 Pass {attempt}: Trying fallback body for {len(swapped_names)} declaration(s): {swapped_names}"
                )
            if dropped_names:
                print(
                    f"🔧 Pass {attempt}: Pruning {len(dropped_names)} uncompilable declaration(s): {dropped_names}"
                )

        print(f"⚠️ Reached max_prune_rounds={max_prune_rounds} without clean verification; keeping existing library.")
        return working_decls, pruned_names, False
    finally:
        tmp_library.unlink(missing_ok=True)


def write_granular_lean_modules(
    work_dir: Path,
    verified_decls: Dict[str, str],
    library_file: Path,
) -> Tuple[Path, int]:
    """Splits kernel-verified declarations into granular per-cycle Lean 4 modules."""
    mod_dir = work_dir / "lean_modules"
    mod_dir.mkdir(parents=True, exist_ok=True)

    header_lines: List[str] = []
    if library_file.is_file():
        for line in library_file.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith(("import ", "open ", "set_option ")):
                header_lines.append(line)
            elif line.startswith(
                ("lemma ", "theorem ", "def ", "noncomputable ", "abbrev ", "structure ", "class ", "inductive ")
            ):
                break
    header = "\n".join(header_lines) if header_lines else "import Mathlib"

    groups: Dict[str, List[Tuple[str, str]]] = {}
    for name, body in verified_decls.items():
        m = re.match(r"^c(\d+)_", name)
        key = f"Cycle_{int(m.group(1)):03d}" if m else "Misc"
        groups.setdefault(key, []).append((name, body))

    index_rows = [
        f"# Granular Lean 4 Modules — `{work_dir.name}`\n",
        f"- **Total Verified Declarations:** `{len(verified_decls)}` across `{len(groups)}` granular modules\n",
        "| Module | Declarations | Lines | Key Symbols |",
        "|---|---:|---:|---|",
    ]
    for mod_name in sorted(groups.keys()):
        items = groups[mod_name]
        mod_path = mod_dir / f"{mod_name}.lean"
        body_text = (
            f"-- Auto-generated granular Lean 4 module ({mod_name}) for {work_dir.name}\n"
            f"-- Declarations: {len(items)} (all kernel-verified in {library_file.name})\n\n"
            f"{header}\n\n"
            + "\n\n".join(b.strip() for _, b in items)
            + "\n"
        )
        mod_path.write_text(body_text, encoding="utf-8")
        n_lines = body_text.count("\n")
        sample = ", ".join(f"`{n}`" for n, _ in items[:4]) + (" ..." if len(items) > 4 else "")
        index_rows.append(f"| `{mod_name}.lean` | {len(items)} | {n_lines} | {sample} |")

    (mod_dir / "INDEX.md").write_text("\n".join(index_rows) + "\n", encoding="utf-8")
    return mod_dir, len(groups)


def aggregate_logs(logs_dir: Path) -> Optional[Path]:
    """Archives and compresses all session logs into `chat_logs.zip`."""
    logs_dir.mkdir(parents=True, exist_ok=True)
    zip_file = logs_dir / "chat_logs.zip"
    log_files = sorted(list(logs_dir.glob("*.log")) + list(logs_dir.glob("*.json")))
    with zipfile.ZipFile(zip_file, "w", zipfile.ZIP_DEFLATED) as zf:
        for f in log_files:
            if f.name != zip_file.name:
                zf.write(f, arcname=f.name)
    print(f"📦 Aggregated {len(log_files)} log files into: {zip_file} ({zip_file.stat().st_size / 1024:.1f} KB)")
    return zip_file


def compute_milestone_progress(
    work_dir: Path,
    *,
    library_file: Optional[Path] = None,
    problem_label: str = "",
) -> Dict[str, Any]:
    """Computes structured milestone & alpine-pitch completion metrics from `milestones.json`.

    Supports fine-grained `pitches` inside each milestone (excluding `status == 'abandoned'`),
    capping per-milestone pitch earnings at the parent milestone's `weight`.
    """
    work_dir = Path(work_dir)
    lib_path = Path(library_file) if library_file is not None else resolve_library_file(work_dir)
    ms_path = work_dir / "milestones.json"

    lines: List[str] = []
    if lib_path.is_file():
        text = lib_path.read_text(encoding="utf-8", errors="replace")
        lines = [
            ln
            for ln in text.splitlines()
            if ln.startswith(
                ("theorem ", "lemma ", "def ", "noncomputable def ", "abbrev ", "structure ", "inductive ")
            )
        ]

    raw_items: List[Dict[str, Any]] = []
    has_milestones_file = False
    if ms_path.is_file():
        try:
            raw_m = json.loads(ms_path.read_text(encoding="utf-8", errors="replace"))
            if isinstance(raw_m, list):
                raw_items = [m for m in raw_m if isinstance(m, dict) and "aliases" in m]
                has_milestones_file = bool(raw_items)
        except Exception:
            raw_items = []

    if not raw_items:
        fallback_items = [
            {"name": "Reusable helper lemmas", "aliases": ["lemma c1_", "theorem c1_", "def c1_"], "weight": 1.0},
            {"name": "Target theorem closed", "aliases": ["theorem target "], "weight": 1.0},
        ]
        raw_items = fallback_items

    verified_found = 0
    found_weight = 0.0
    total_weight = sum(float(m.get("weight", 1.0)) for m in raw_items) or 1.0
    breakdown: List[Dict[str, Any]] = []

    for idx, m in enumerate(raw_items):
        w = float(m.get("weight", 1.0))
        aliases = [str(a) for a in (m.get("aliases") or []) if str(a).strip()]
        matched_alias = next((a for a in aliases if any(a in ln for ln in lines)), None)
        pitches_info: List[Dict[str, Any]] = []
        if matched_alias is not None:
            verified_found += 1
            earned = w
            done = True
            for p in (m.get("pitches") or []):
                if not isinstance(p, dict):
                    continue
                p_status = str(p.get("status", "active")).lower()
                p_aliases = [str(a) for a in (p.get("aliases") or []) if str(a).strip()]
                p_hit = next((a for a in p_aliases if any(a in ln for ln in lines)), None)
                pitches_info.append(
                    {
                        "id": str(p.get("id", "")),
                        "name": str(p.get("name", "")),
                        "weight": float(p.get("weight", 0.0)),
                        "status": p_status,
                        "completed": p_status != "abandoned" and p_hit is not None,
                        "matched_alias": p_hit,
                    }
                )
        else:
            done = False
            p_earned = 0.0
            for p in (m.get("pitches") or []):
                if not isinstance(p, dict):
                    continue
                p_status = str(p.get("status", "active")).lower()
                p_weight = float(p.get("weight", 0.0))
                p_aliases = [str(a) for a in (p.get("aliases") or []) if str(a).strip()]
                p_hit = (
                    next((a for a in p_aliases if any(a in ln for ln in lines)), None)
                    if p_status != "abandoned"
                    else None
                )
                if p_status != "abandoned" and p_hit is not None:
                    p_earned += p_weight
                pitches_info.append(
                    {
                        "id": str(p.get("id", "")),
                        "name": str(p.get("name", "")),
                        "weight": p_weight,
                        "status": p_status,
                        "completed": p_status != "abandoned" and p_hit is not None,
                        "matched_alias": p_hit,
                    }
                )
            earned = min(w, p_earned)

        found_weight += earned
        breakdown.append(
            {
                "index": idx,
                "name": str(m.get("name", f"Milestone {idx}")),
                "weight": w,
                "earned_weight": round(earned, 3),
                "completed": done,
                "matched_alias": matched_alias,
                "pitches": pitches_info,
            }
        )

    pct = round((found_weight / total_weight) * 100.0, 2) if total_weight > 0 else 0.0
    return {
        "has_milestones": has_milestones_file,
        "verified_decls": len(lines),
        "completed": verified_found,
        "total": len(raw_items),
        "earned_weight": round(found_weight, 3),
        "total_weight": round(total_weight, 3),
        "progress_pct": pct,
        "items": breakdown if has_milestones_file else [],
    }


def aggregate_library(
    work_dir: Path,
    *,
    task_file: Optional[Path] = None,
    library_file: Optional[Path] = None,
    validator_root: Optional[Path] = None,
    prune_decls: Optional[Sequence[str]] = None,
    skip_prewarm: bool = False,
    incremental: bool = True,
) -> Dict[str, Any]:
    """End-to-end kernel-gated aggregation of verified Lean 4 declarations for `work_dir`."""
    work_dir = Path(work_dir).resolve()
    logs_dir = work_dir / "archive" / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)
    resolved_task = resolve_task_file(work_dir, task_file)
    resolved_lib = resolve_library_file(work_dir, library_file)
    vroot = Path(validator_root or DEFAULT_VALIDATOR_ROOT)

    problem_label = work_dir.name
    if resolved_task is not None and resolved_task.is_file():
        try:
            tdata = json.loads(resolved_task.read_text(encoding="utf-8"))
            problem_label = str(tdata.get("task_id") or problem_label)
        except Exception:
            pass

    print("=" * 68)
    print(f"{problem_label} Mathematical Lemma & Provenance Aggregator (Kernel-Gated)")
    print("=" * 68)

    all_decls: Dict[str, str] = {}
    prev_decls: Dict[str, str] = {}
    preserved_shared_packs: List[str] = []

    if resolved_lib.is_file():
        try:
            raw_lib = resolved_lib.read_text(encoding="utf-8")
            packs, remainder = split_shared_packs(raw_lib)
            preserved_shared_packs.extend(packs)
            prev_decls = extract_declarations(remainder)
        except Exception:
            prev_decls = {}

    main_path = work_dir / "Main.lean"
    curated_sources = sorted(
        [
            p
            for p in work_dir.glob("*.lean")
            if p.resolve() not in {resolved_lib.resolve(), main_path.resolve()}
            and not p.name.endswith(".tmp.lean")
        ],
        key=lambda x: x.name,
    )
    lean_sources = list(curated_sources)

    for src in curated_sources:
        try:
            text = src.read_text(encoding="utf-8")
        except Exception:
            continue
        decls = extract_declarations(text)
        for name, body in decls.items():
            if name not in all_decls:
                all_decls[name] = body
        print(f"• Inspected {src.name:38s}: extracted {len(decls):2d} sorry-free declarations")

    for name, body in prev_decls.items():
        if name not in all_decls:
            all_decls[name] = body

    main_decl_names: set[str] = set()
    fallback_bodies: Dict[str, List[str]] = {}
    if main_path.is_file():
        lean_sources.append(main_path)
        try:
            decls = extract_declarations(main_path.read_text(encoding="utf-8"))
            for name, body in decls.items():
                if name not in all_decls:
                    all_decls[name] = body
                    main_decl_names.add(name)
            print(f"• Inspected {main_path.name:38s}: extracted {len(decls):2d} sorry-free declarations")
        except Exception:
            pass

    watermark_path = logs_dir / ".aggregated_logs.json"
    processed_logs: Dict[str, int] = {}
    if watermark_path.is_file() and prev_decls:
        try:
            processed_logs = json.loads(watermark_path.read_text(encoding="utf-8"))
        except Exception:
            processed_logs = {}

    log_sources = sorted(logs_dir.glob("*_session.log")) if logs_dir.is_dir() else []
    recent_set = set(log_sources[-2:]) if len(log_sources) >= 2 else set(log_sources)
    scanned_mtimes: Dict[str, int] = {}
    log_decl_count = 0
    skipped_logs = 0
    for lpath in log_sources:
        try:
            mtime_ns = lpath.stat().st_mtime_ns
        except Exception:
            continue
        scanned_mtimes[lpath.name] = mtime_ns
        if lpath not in recent_set and processed_logs.get(lpath.name) == mtime_ns:
            skipped_logs += 1
            continue
        try:
            ltext = lpath.read_text(encoding="utf-8", errors="replace")
        except Exception:
            continue
        for block in extract_lean_blocks_from_log(ltext):
            bdecls = extract_declarations(block)
            for name, body in bdecls.items():
                if name in prev_decls:
                    continue
                if name in main_decl_names:
                    if body != all_decls.get(name):
                        alts = fallback_bodies.setdefault(name, [])
                        if body not in alts:
                            alts.insert(0, body)
                    continue
                if name not in all_decls:
                    log_decl_count += 1
                    all_decls[name] = body
                elif body != all_decls[name]:
                    prev_cand = all_decls[name]
                    alts = fallback_bodies.setdefault(name, [])
                    if prev_cand not in alts:
                        alts.insert(0, prev_cand)
                    all_decls[name] = body
    if log_decl_count or skipped_logs:
        print(
            f"• Harvested {log_decl_count:2d} new candidate declarations from session logs "
            f"(skipped {skipped_logs} unchanged older log(s) via watermark)"
        )

    challenge_target_sigs = detect_challenge_target_sigs(work_dir)
    if challenge_target_sigs:
        for tname in list(all_decls.keys()):
            if tname in challenge_target_sigs:
                if not decl_matches_challenge_sig(tname, all_decls[tname], challenge_target_sigs):
                    valid_alts = [
                        b
                        for b in fallback_bodies.get(tname, [])
                        if decl_matches_challenge_sig(tname, b, challenge_target_sigs)
                    ]
                    if valid_alts:
                        all_decls[tname] = valid_alts[0]
                        fallback_bodies[tname] = valid_alts[1:]
                        print(f"🛡️ Target Lock: replaced weakened `{tname}` with verbatim Challenge.lean candidate.")
                    else:
                        del all_decls[tname]
                        fallback_bodies.pop(tname, None)
                        print(
                            f"🛡️ Target Lock: rejected weakened/fake `{tname}` (does not match Challenge.lean verbatim)."
                        )
                elif tname in fallback_bodies:
                    fallback_bodies[tname] = [
                        b
                        for b in fallback_bodies[tname]
                        if decl_matches_challenge_sig(tname, b, challenge_target_sigs)
                    ]

    if snapshot_and_verify_library_signatures is not None:
        all_decls, guard_warnings = snapshot_and_verify_library_signatures(work_dir, all_decls, prev_decls)
        for gw in guard_warnings:
            print(f"🛡️ Signature Guard: {gw}")

    imports = detect_task_imports(resolved_task)
    open_scoped = detect_task_open_scoped(work_dir)

    verified_decls, pruned_names, kernel_ok = verify_and_prune_library(
        all_decls,
        library_file=resolved_lib,
        validator_root=vroot,
        problem_label=problem_label,
        imports=imports,
        open_scoped=open_scoped,
        shared_packs=preserved_shared_packs,
        fallback_bodies=fallback_bodies,
        prev_decls=prev_decls,
        work_dir=work_dir,
        task_file=resolved_task,
        incremental=incremental,
    )

    if kernel_ok and logs_dir.is_dir():
        try:
            merged_wm = {**processed_logs, **scanned_mtimes}
            watermark_path.write_text(json.dumps(merged_wm, indent=2), encoding="utf-8")
        except Exception:
            pass

    if kernel_ok and prune_decls and prune_retired_declarations is not None:
        req_prune = [d.strip() for d in prune_decls if d.strip()]
        if req_prune:
            pr_res = prune_retired_declarations(
                work_dir=work_dir,
                library_path=resolved_lib,
                retired_names=req_prune,
                validator_root=vroot,
            )
            if pr_res.get("applied"):
                for p_n in pr_res.get("pruned", []):
                    verified_decls.pop(p_n, None)
                print(
                    f"🧹 Safely pruned {len(pr_res['pruned'])} retired declaration(s) "
                    f"(backup: {Path(pr_res['backup_path']).name}): {pr_res['pruned']}"
                )

    if kernel_ok and write_library_index_markdown is not None:
        idx_md = write_library_index_markdown(work_dir, resolved_lib)
        if idx_md is not None:
            print(f"• Updated non-destructive signature index: {idx_md.name}")

    if kernel_ok:
        try:
            mod_dir, mod_count = write_granular_lean_modules(work_dir, verified_decls, resolved_lib)
            print(f"• Exported {mod_count} granular Lean 4 modules to: {mod_dir.name}/")
        except Exception as e:
            print(f"⚠️ Granular module export warning (non-fatal): {e}")

    warmed_mod: Optional[str] = None
    if kernel_ok and not skip_prewarm:
        try:
            warmed = prewarm_preloaded_olean(
                work_dir,
                task_file=resolved_task,
                library_file=resolved_lib,
                validator_root=vroot,
            )
            if warmed is not None:
                warmed_mod = warmed[1]
                print(f"⚡ Pre-warmed .olean preload cache: {warmed[1]}.olean")
        except Exception as e:
            print(f"⚠️ .olean cache pre-warm skipped (non-fatal): {e}")

    new_lemmas = [k for k in verified_decls.keys() if k not in prev_decls]
    print(
        f"• Total kernel-verified declarations: {len(verified_decls)} "
        f"(+{len(new_lemmas)} new, {len(pruned_names)} pruned)"
    )

    agg_log = logs_dir / "aggregation_history.log"
    now_iso = datetime.now(timezone.utc).isoformat()
    log_entry = (
        f"[{now_iso}] Aggregation Run: KernelVerified={kernel_ok} | "
        f"Total={len(verified_decls)} decls (+{len(new_lemmas)} new, {len(pruned_names)} pruned) | "
        f"Sources={len(lean_sources)} files | "
        f"New={new_lemmas if new_lemmas else 'none'} | "
        f"Pruned={pruned_names if pruned_names else 'none'}\n"
    )
    with open(agg_log, "a", encoding="utf-8") as alf:
        alf.write(log_entry)
    print(f"• Appended record to continuous log: {agg_log.name}")

    aggregate_logs(logs_dir)
    return {
        "kernel_ok": kernel_ok,
        "total_decls": len(verified_decls),
        "new_lemmas": new_lemmas,
        "pruned_names": pruned_names,
        "warmed_olean": warmed_mod,
        "library_file": str(resolved_lib),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Universal Lean 4 Verified Library Aggregator & .olean Preload Cache."
    )
    parser.add_argument("--work-dir", type=Path, required=True, help="Campaign working directory.")
    parser.add_argument("--task-file", type=Path, default=None, help="Optional task JSON path.")
    parser.add_argument("--library-file", type=Path, default=None, help="Optional verified library Lean output path.")
    parser.add_argument("--validator-root", type=Path, default=None, help="Optional Lean 4 validator root.")
    parser.add_argument(
        "--prune-decls",
        type=str,
        default="",
        help="Optional comma-separated list of retired declaration names to safely prune.",
    )
    parser.add_argument(
        "--skip-prewarm",
        action="store_true",
        default=False,
        help="Skip pre-warming the hash-keyed .olean preload cache after verification.",
    )
    parser.add_argument(
        "--no-incremental",
        action="store_true",
        default=False,
        help="Disable incremental .olean pre-pruning of new declarations.",
    )
    args = parser.parse_args(argv)
    prune_list = [d.strip() for d in args.prune_decls.split(",") if d.strip()]
    res = aggregate_library(
        work_dir=args.work_dir,
        task_file=args.task_file,
        library_file=args.library_file,
        validator_root=args.validator_root,
        prune_decls=prune_list,
        skip_prewarm=args.skip_prewarm,
        incremental=not args.no_incremental,
    )
    return 0 if res["kernel_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
