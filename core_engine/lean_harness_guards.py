"""lean_harness_guards.py — Non-Destructive Core-Engine Guardrails, Indexing & Advisory Triage for Lean 4 Proving.

Implements the safe-mode harness improvements derived from MMAT (arXiv:2607.04394) and
AI Co-Mathematician (arXiv:2605.06651) at the `core_engine` level:

1. Theorem & Library Signature `Guarding` Gate (`extract_declaration_signatures`, `check_signature_drift`,
   `snapshot_and_verify_library_signatures`):
   - Protects `theorem target` and already-banked `Verified_Library.lean` declarations from silent
     signature drift or proposition weakening.
2. Witness-Gated `Obstruction` Registry (` register_obstruction`, `load_obstructions`,
   `format_obstructions_briefing`):
   - Stores machine-readable mathematical dead routes in `<work_dir>/obstructions.json`.
   - Enforces the witness-only safety rule: only concrete mathematical refutations (counterexamples,
     LP/numerical feasibility witnesses, or vacuous-hypothesis proofs) are recorded—never mere tactic
     or syntax failures.
3. Non-Destructive Library `Golfer` / Compact Signature Indexer (`extract_library_index`,
   `search_library_signatures`, `write_library_index_markdown`, `format_compact_library_toc`):
   - Never deletes any declaration from `Verified_Library.lean`.
   - Builds a searchable signature Table of Contents and exposes `search_verified_library(query)`
     inside `LeanCompliantKernel`.
4. Advisory-Only `Regulator` Failure Triage (`classify_lean_failure_triage`):
   - Annotates compiler repair and strategic synthesis prompts with failure classification
     (`TACTIC_OR_TYPECLASS_GAP`, `PREMISE_OR_DUPLICATE_LOOKUP`, `UNSOLVED_SUBGOAL_SANITY_CHECK`)
     without blocking or skipping repair attempts.
5. Advisory-Only Stall Detector & Cached arXiv Literature Enrichment (`record_cycle_and_check_stall`,
   `retrieve_cached_arxiv_briefing`):
   - Tracks cycle progress in `archive/logs/stall_monitor.json` and emits non-blocking advisory
     diagnostics + cached `core_engine.research.search_math(..., prioritize_arxiv=True)` literature
     briefings when consecutive zero-declaration cycles occur.
6. Persistent Computational Workspace (`save_computational_witness`, `load_computational_witnesses`,
   `format_computational_witness_briefing`):
   - Persists Python REPL empirical findings, LP bounds, and finite-case witnesses across turns and
     cycles in `<work_dir>/archive/computational_workspace/witness_cache.json`.
"""

from __future__ import annotations

from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
import hashlib
import json
import os
import re

from .research import search_math

_DECL_HEADER_RE = re.compile(
    r"^(?:private\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b(.*?)(?::=|\bwhere\b)",
    re.MULTILINE | re.DOTALL,
)


def _strip_comments(code: str) -> str:
    """Strips Lean 4 block and line comments for deterministic signature comparison."""
    no_block = re.sub(r"/\-.*?\-/", " ", code, flags=re.DOTALL)
    no_line = re.sub(r"--[^\n]*", " ", no_block)
    return no_line


def normalize_signature(sig_text: str) -> str:
    """Collapses whitespace in a Lean 4 declaration header for canonical comparison."""
    cleaned = _strip_comments(sig_text)
    return re.sub(r"\s+", " ", cleaned).strip()


def extract_declaration_signatures(code: str) -> Dict[str, Dict[str, str]]:
    """Extracts `{name: {'kind': kind, 'signature': normalized_header, 'sha256': hash}}` from Lean 4 code."""
    cleaned = _strip_comments(code)
    result: Dict[str, Dict[str, str]] = {}
    for m in _DECL_HEADER_RE.finditer(cleaned):
        kind = m.group(1).strip()
        name = m.group(2).strip()
        params_and_type = re.sub(r"\s+", " ", m.group(3)).strip()
        norm_sig = f"{kind} {name} {params_and_type}".strip()
        sig_hash = hashlib.sha256(norm_sig.encode("utf-8")).hexdigest()[:16]
        result[name] = {
            "kind": kind,
            "name": name,
            "signature": norm_sig,
            "params_and_type": params_and_type,
            "sha256": sig_hash,
        }
    return result


def check_signature_drift(
    candidate_code: str,
    baseline_signatures: Dict[str, Dict[str, str]],
    protected_names: Optional[List[str]] = None,
) -> Tuple[bool, List[str]]:
    """Checks whether `candidate_code` mutates or weakens any protected/baseline signature.

    Returns `(ok, drift_warnings)`. Purely protective: only flags declarations that exist in both
    `candidate_code` and `baseline_signatures` with a *different* normalized type signature.
    """
    cand_sigs = extract_declaration_signatures(candidate_code)
    scope = set(protected_names) if protected_names is not None else set(baseline_signatures.keys())
    drifts: List[str] = []
    for name in sorted(scope):
        if name in cand_sigs and name in baseline_signatures:
            expected = baseline_signatures[name].get("params_and_type", "")
            actual = cand_sigs[name].get("params_and_type", "")
            if expected and actual and expected != actual:
                drifts.append(
                    f"Signature drift detected on `{name}`: expected `{expected[:160]}`, got `{actual[:160]}`"
                )
    return (len(drifts) == 0), drifts


def snapshot_and_verify_library_signatures(
    work_dir: Path,
    candidate_decls: Dict[str, str],
    prev_verified_decls: Dict[str, str],
) -> Tuple[Dict[str, str], List[str]]:
    """Enforces monotonic signature guarding when aggregating declarations into `Verified_Library.lean`.

    If a candidate declaration has the same name as an already-verified declaration in `prev_verified_decls`
    but alters its type signature, restores the verified declaration verbatim and logs the drift warning.
    Also writes a signature snapshot to `archive/logs/signature_guard_snapshot.json`.
    """
    guarded_decls = dict(candidate_decls)
    warnings: List[str] = []

    prev_sigs: Dict[str, Dict[str, str]] = {}
    for name, body in prev_verified_decls.items():
        extracted = extract_declaration_signatures(body)
        if name in extracted:
            prev_sigs[name] = extracted[name]

    for name, prev_body in prev_verified_decls.items():
        if name in guarded_decls and guarded_decls[name] != prev_body:
            cand_extracted = extract_declaration_signatures(guarded_decls[name])
            if name in prev_sigs and name in cand_extracted:
                if prev_sigs[name]["params_and_type"] != cand_extracted[name]["params_and_type"]:
                    warnings.append(
                        f"Guarded `{name}` against signature mutation "
                        f"(kept verified signature `{prev_sigs[name]['params_and_type'][:120]}`)."
                    )
                    guarded_decls[name] = prev_body

    # Persist snapshot of all guarded signatures
    try:
        logs_dir = work_dir / "archive" / "logs"
        logs_dir.mkdir(parents=True, exist_ok=True)
        snap_file = logs_dir / "signature_guard_snapshot.json"
        all_sigs: Dict[str, Dict[str, str]] = {}
        for name, body in guarded_decls.items():
            ext = extract_declaration_signatures(body)
            if name in ext:
                all_sigs[name] = ext[name]
        payload = {
            "updated_at": datetime.now(timezone.utc).isoformat(),
            "total_guarded_declarations": len(all_sigs),
            "warnings": warnings,
            "signatures": all_sigs,
        }
        snap_file.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    except Exception:
        pass

    return guarded_decls, warnings


# ==============================================================================
# 2. Witness-Gated Obstruction Registry (`obstructions.json`)
# ==============================================================================

_TACTIC_ONLY_REJECT_RE = re.compile(
    r"^(?:omega|ring|linarith|simp|rw|rewrite|typeclass|coercion|timeout|syntax)\s+(?:failed|error)\b",
    re.IGNORECASE,
)


def _obstructions_file(work_dir: Path) -> Path:
    return work_dir.resolve() / "obstructions.json"


def load_obstructions(work_dir: Optional[Path]) -> List[Dict[str, Any]]:
    """Loads witness-verified mathematical obstructions from `<work_dir>/obstructions.json`."""
    if work_dir is None:
        return []
    obs_path = _obstructions_file(work_dir)
    if not obs_path.is_file():
        return []
    try:
        data = json.loads(obs_path.read_text(encoding="utf-8"))
        if isinstance(data, dict) and isinstance(data.get("obstructions"), list):
            return data["obstructions"]
        if isinstance(data, list):
            return data
    except Exception:
        pass
    return []


def register_obstruction(
    work_dir: Path,
    dead_route: str,
    witness_or_no_go: str,
    banned_pattern: str = "",
    verified_by: str = "empirical_or_kernel_witness",
) -> Dict[str, Any]:
    """Registers a witness-backed mathematical obstruction in `<work_dir>/obstructions.json`.

    SAFETY GATE: Rejects vague or tactic-only failures so valid proof strategies are never
    prematurely banned due to temporary Lean syntax/tactic friction.
    """
    route_clean = (dead_route or "").strip()
    witness_clean = (witness_or_no_go or "").strip()
    if len(route_clean) < 10 or len(witness_clean) < 12:
        return {
            "registered": False,
            "reason": "Rejected: obstruction requires both a specific `dead_route` and a concrete mathematical `witness_or_no_go`.",
        }
    if _TACTIC_ONLY_REJECT_RE.match(witness_clean):
        return {
            "registered": False,
            "reason": "Rejected by Witness-Only Safety Gate: tactic/syntax failures are not mathematical obstructions.",
        }

    existing = load_obstructions(work_dir)
    for item in existing:
        if item.get("dead_route", "").strip().lower() == route_clean.lower():
            item["witness_or_no_go"] = witness_clean
            item["banned_pattern"] = banned_pattern.strip() or item.get("banned_pattern", "")
            item["updated_at"] = datetime.now(timezone.utc).isoformat()
            _save_obstructions(work_dir, existing)
            return {"registered": True, "updated": True, "id": item.get("id"), "total": len(existing)}

    new_id = f"OBS-{len(existing) + 1:03d}"
    entry = {
        "id": new_id,
        "dead_route": route_clean,
        "witness_or_no_go": witness_clean,
        "banned_pattern": banned_pattern.strip(),
        "verified_by": verified_by,
        "created_at": datetime.now(timezone.utc).isoformat(),
    }
    existing.append(entry)
    _save_obstructions(work_dir, existing)
    return {"registered": True, "updated": False, "id": new_id, "total": len(existing)}


def _save_obstructions(work_dir: Path, obstructions: List[Dict[str, Any]]) -> None:
    obs_path = _obstructions_file(work_dir)
    payload = {
        "updated_at": datetime.now(timezone.utc).isoformat(),
        "policy": "WITNESS_GATED_ONLY (concrete counterexamples, LP/numerical witnesses, or vacuous-hypothesis proofs; never tactic/syntax errors)",
        "obstructions": obstructions,
    }
    tmp_path = obs_path.with_suffix(".json.tmp")
    tmp_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    os.replace(tmp_path, obs_path)


def format_obstructions_briefing(work_dir: Optional[Path]) -> str:
    """Formats the witness-verified obstruction registry for prompt injection."""
    items = load_obstructions(work_dir)
    if not items:
        return ""
    lines = [
        "\n\n--- VERIFIED MATHEMATICAL OBSTRUCTION REGISTRY (WITNESS-GATED — DO NOT RE-ATTEMPT) ---",
        "The following routes have been mathematically refuted with concrete witnesses/counterexamples:",
    ]
    for it in items[-12:]:
        oid = it.get("id", "OBS")
        route = it.get("dead_route", "")
        witness = it.get("witness_or_no_go", "")
        banned = it.get("banned_pattern", "")
        ban_str = f" | Banned Pattern: `{banned}`" if banned else ""
        lines.append(f"  • [{oid}] Dead Route: {route}\n    Witness / No-Go: {witness}{ban_str}")
    return "\n".join(lines) + "\n"


# ==============================================================================
# 3. Non-Destructive Library Signature Indexer (`search_verified_library`)
# ==============================================================================


def extract_library_index(library_path: Optional[Path]) -> List[Dict[str, str]]:
    """Extracts an ordered list of `{name, kind, signature, params_and_type}` from `Verified_Library.lean`."""
    if library_path is None or not library_path.is_file():
        return []
    try:
        code = library_path.read_text(encoding="utf-8", errors="replace")
    except Exception:
        return []
    sigs = extract_declaration_signatures(code)
    return list(sigs.values())


def search_library_signatures(
    library_path: Optional[Path],
    query: str = "",
    limit: int = 25,
) -> str:
    """Searches `Verified_Library.lean` declaration names and type signatures without truncating the library."""
    entries = extract_library_index(library_path)
    if not entries:
        return "No verified declarations found in preloaded library."
    q = (query or "").strip().lower()
    if not q:
        selected = entries[-limit:]
        header = f"Showing latest {len(selected)}/{len(entries)} verified declarations in {library_path.name}:"
    else:
        tokens = [t for t in re.split(r"\s+", q) if t]
        scored: List[Tuple[int, int, Dict[str, str]]] = []
        for idx, item in enumerate(entries):
            hay = f"{item['name']} {item['params_and_type']}".lower()
            score = sum(3 if t in item["name"].lower() else (1 if t in hay else 0) for t in tokens)
            if score > 0:
                scored.append((score, idx, item))
        scored.sort(key=lambda x: (x[0], x[1]), reverse=True)
        selected = [x[2] for x in scored[:limit]]
        header = f"Found {len(selected)} matching verified declarations (out of {len(entries)} total) for query '{query}':"

    if not selected:
        return f"No verified declarations matched '{query}' (total declarations: {len(entries)}). Try a broader substring."
    lines = [header]
    for it in selected:
        lines.append(f"  - {it['signature']}")
    return "\n".join(lines)


def write_library_index_markdown(work_dir: Path, library_path: Path) -> Optional[Path]:
    """Generates `<work_dir>/Verified_Library_Index.md` as a compact, non-destructive signature index."""
    entries = extract_library_index(library_path)
    if not entries:
        return None
    out_md = work_dir / "Verified_Library_Index.md"
    lines = [
        f"# Verified Library Signature Index (`{library_path.name}`)",
        f"- **Updated:** `{datetime.now(timezone.utc).isoformat()}`",
        f"- **Total Kernel-Verified Declarations:** `{len(entries)}`",
        "",
        "## Recent Frontier Declarations (Last 40)",
    ]
    for it in entries[-40:]:
        lines.append(f"- `{it['signature']}`")
    lines.append("")
    lines.append("## Full Declaration Table of Contents")
    for it in entries:
        lines.append(f"- **`{it['name']}`** ({it['kind']}): `{it['params_and_type'][:180]}`")
    try:
        out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")
        return out_md
    except Exception:
        return None


def format_compact_library_toc(library_path: Optional[Path], max_recent: int = 25) -> str:
    """Formats a compact signature index of recent declarations for prompt context efficiency."""
    entries = extract_library_index(library_path)
    if not entries:
        return ""
    recent = entries[-max_recent:]
    lines = [
        f"\n\n--- PRELOADED VERIFIED LIBRARY SIGNATURE INDEX ({len(entries)} total in `{library_path.name}`) ---",
        "Tip: In the Python REPL, call `search_verified_library('keyword')` to inspect exact type signatures of any of the "
        f"{len(entries)} preloaded declarations. Recent {len(recent)} signatures:",
    ]
    for it in recent:
        lines.append(f"  • {it['signature'][:200]}")
    return "\n".join(lines) + "\n"


# ==============================================================================
# 4. Advisory-Only Regulator Failure Triage
# ==============================================================================


def classify_lean_failure_triage(
    compiler_output: str,
    status: str = "",
    verified_theorems: Optional[List[str]] = None,
) -> str:
    """Deterministic, non-blocking failure classifier (MMAT Regulator pattern).

    Categorizes Lean 4 compiler diagnostics to focus repair/next-cycle reasoning without ever
    aborting a valid proof attempt.
    """
    out = compiler_output or ""
    if not out.strip() and status == " PASSED":
        return ""

    categories: List[str] = []
    advice: List[str] = []

    if "has already been declared" in out:
        categories.append("DUPLICATE_PRELOADED_DECLARATION")
        advice.append(
            "Delete the duplicate lemma/def from your candidate block and call the preloaded `Verified_Library.lean` "
            "symbol directly (use `search_verified_library('<name>')` in Python REPL to check its exact signature)."
        )
    if "unknown identifier" in out or "unknown constant" in out:
        unk = re.findall(r"unknown (?:identifier|constant) '([^']+)'", out)
        unk_preview = ", ".join(dict.fromkeys(unk[:5]))
        categories.append("MISSING_PREMISE_OR_IDENTIFIER")
        advice.append(
            f"Unknown identifier(s) ({unk_preview or 'see compiler output'}): check `search_verified_library(...)` "
            "or test exact Mathlib lemma names with a 5-line `#check` inside `run_lean(...)` in the Python REPL."
        )
    if any(
        k in out
        for k in (
            "type mismatch",
            "failed to synthesize",
            "application type mismatch",
            "coe",
            "Finset.sup",
        )
    ):
        categories.append("TYPECLASS_OR_COERCION_MISMATCH")
        advice.append(
            "Type/coercion mismatch: isolate the failing `have` step into a standalone 10-line REPL check and verify "
            "`ℕ`/`ℤ`/`ℝ` casts (`exact_mod_cast`, `push_cast`, `omega`, or explicit type annotations)."
        )
    if any(
        k in out
        for k in (
            "unsolved goals",
            "omega could not prove",
            "linarith failed",
            "ring failed",
            "Tactic `decide` failed",
        )
    ):
        categories.append("UNSOLVED_SUBGOAL_OR_ARITHMETIC_GAP")
        advice.append(
            "Unsolved goal / arithmetic gap: (1) check if an explicit positivity or disjointness hypothesis is missing "
            "from the local context, and (2) optionally test the intermediate inequality on small finite cases in the "
            "Python REPL (`save_computational_witness(...)`) to confirm no edge-case hypothesis was omitted."
        )
    if "(deterministic) timeout" in out or "maximum recursion depth" in out or "whnf" in out:
        categories.append("ELABORATION_OR_WHNF_TIMEOUT")
        advice.append(
            "Elaboration/whnf timeout: break the monolithic proof into 2-3 smaller helper lemmas with explicit type "
            "signatures and avoid heavy `simp` or `decide` over symbolic expressions."
        )

    if not categories:
        return ""

    v_count = len(verified_theorems or [])
    lines = [
        f"--- ADVISORY REGULATOR FAILURE TRIAGE ({', '.join(categories)}) ---",
        f"• Verified helper declarations preserved so far: {v_count}",
    ]
    for item in advice:
        lines.append(f"• {item}")
    return "\n".join(lines)


# ==============================================================================
# 5. Advisory-Only Stall Monitor & Cached arXiv Literature Lookup
# ==============================================================================


def _extract_error_fingerprint(validation_summary: str) -> str:
    """Computes a short normalized fingerprint of the primary compiler error class."""
    s = (validation_summary or "").strip()
    m = re.search(r"error:\s*([^\n;]{1,100})", s)
    if m:
        norm = re.sub(r"/tmp/[^\s:]+:\d+:\d+:", "", m.group(1)).strip()
        norm = re.sub(r"\b\d+\b", "N", norm)
        return norm[:80]
    return s[:80]


def record_cycle_and_check_stall(
    work_dir: Path,
    cycle: int,
    total_decls: int,
    delta_decls: int,
    validation_summary: str,
) -> Dict[str, Any]:
    """Records cycle outcome in `archive/logs/stall_monitor.json` and returns advisory stall status.

    NEVER halts or aborts the proving loop; purely produces diagnostic context for strategic synthesis.
    """
    logs_dir = work_dir.resolve() / "archive" / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)
    mon_file = logs_dir / "stall_monitor.json"

    history: List[Dict[str, Any]] = []
    if mon_file.is_file():
        try:
            data = json.loads(mon_file.read_text(encoding="utf-8"))
            if isinstance(data.get("history"), list):
                history = data["history"]
        except Exception:
            history = []

    err_fp = _extract_error_fingerprint(validation_summary)
    entry = {
        "cycle": cycle,
        "total_decls": total_decls,
        "delta_decls": delta_decls,
        "error_fingerprint": err_fp,
        "timestamp": datetime.now(timezone.utc).isoformat(),
    }
    # Replace if re-running same cycle number
    history = [h for h in history if h.get("cycle") != cycle]
    history.append(entry)
    history.sort(key=lambda x: int(x.get("cycle", 0)))

    consecutive_zero_decls = 0
    for h in reversed(history):
        if int(h.get("delta_decls", 0)) <= 0:
            consecutive_zero_decls += 1
        else:
            break

    repeated_error_cycles = 0
    if err_fp:
        for h in reversed(history):
            if h.get("error_fingerprint") == err_fp:
                repeated_error_cycles += 1
            else:
                break

    is_advisory_stall = (consecutive_zero_decls >= 2) or (repeated_error_cycles >= 2)
    advisory_message = ""
    if is_advisory_stall:
        advisory_message = (
            f"\n\n--- ADVISORY STALL DIAGNOSTIC (NON-BLOCKING) ---\n"
            f"• Consecutive cycles with 0 newly banked library declarations: {consecutive_zero_decls}\n"
            f"• Consecutive cycles with same error fingerprint (`{err_fp}`): {repeated_error_cycles}\n"
            "• Advisory Guidance (Do NOT abandon a nearly-compiling lemma if only a minor coercion remains):\n"
            "  1. If the current lemma is failing solely on Lean 4 tactic/typeclass friction, decompose it into "
            "2 smaller atomic helper lemmas so the working half banks immediately into `Verified_Library.lean`.\n"
            "  2. If the subgoal itself may have a missing hypothesis or mathematical gap, run a quick finite Python "
            "verification in the REPL and check `obstructions.json` before spending another full cycle on the same form.\n"
        )

    payload = {
        "updated_at": datetime.now(timezone.utc).isoformat(),
        "consecutive_zero_decls": consecutive_zero_decls,
        "repeated_error_cycles": repeated_error_cycles,
        "is_advisory_stall": is_advisory_stall,
        "history": history[-50:],
    }
    try:
        mon_file.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    except Exception:
        pass

    return {
        "is_advisory_stall": is_advisory_stall,
        "consecutive_zero_decls": consecutive_zero_decls,
        "repeated_error_cycles": repeated_error_cycles,
        "advisory_message": advisory_message,
    }


def retrieve_cached_arxiv_briefing(
    work_dir: Optional[Path],
    query_seed: str,
    count: int = 3,
    force_refresh: bool = False,
) -> str:
    """Retrieves and caches arXiv-prioritized literature snippets via `core_engine.research.search_math`."""
    if not query_seed or not query_seed.strip():
        return ""
    cache_file: Optional[Path] = None
    if work_dir is not None:
        logs_dir = work_dir.resolve() / "archive" / "logs"
        logs_dir.mkdir(parents=True, exist_ok=True)
        cache_file = logs_dir / "arxiv_literature_cache.json"
        if cache_file.is_file() and not force_refresh:
            try:
                cached = json.loads(cache_file.read_text(encoding="utf-8"))
                if cached.get("briefing"):
                    return str(cached["briefing"])
            except Exception:
                pass

    # Prefer the human-readable problem title in `(Subnet 66: ... (<Title>))` or Section 4 if present
    title_m = re.search(r"\(Subnet\s*66:[^(]*\(([^)]+)\)\)", query_seed)
    seed_text = title_m.group(1) if title_m else query_seed

    # Extract clean mathematical keywords from seed_text, skipping harness/Lean boilerplate
    clean_line = re.sub(r"```.*?```", " ", seed_text, flags=re.DOTALL)
    clean_line = re.sub(r"\bfc-v2-[A-Za-z0-9\-]+\b", " ", clean_line)
    clean_line = re.sub(r"[^A-Za-z0-9_\-\s]", " ", clean_line)
    boilerplate = {
        "theorem",
        "lemma",
        "target",
        "import",
        "mathlib",
        "formalconjectures",
        "prove",
        "section",
        "mandatory",
        "validator",
        "wrapper",
        "formal",
        "formalizing",
        "proof",
        "bittensor",
        "subnet",
        "conjectures",
        "task",
        "solving",
        "lean",
        "exact",
        "solution",
        "header",
        "footer",
        "bounty",
        "inserted",
        "here",
        "math30",
        "catalog",
        "main",
    }
    words = [
        w
        for w in clean_line.split()
        if len(w) > 2 and w.lower() not in boilerplate and not w.isdigit()
    ]
    short_query = " ".join(dict.fromkeys(words[:10]))
    if not short_query:
        return ""

    try:
        results = search_math(short_query, count=count, timeout=20.0, prioritize_arxiv=True)
    except Exception:
        return ""

    if not results:
        return ""

    lines = ["\n\n--- CACHED ARXIV & MATHEMATICAL LITERATURE BRIEFING ---"]
    for idx, r in enumerate(results[:count], 1):
        title = r.get("title", "arXiv Preprint")
        url = r.get("url", "")
        snippet = re.sub(r"\s+", " ", (r.get("content") or r.get("snippet") or "")).strip()[:450]
        lines.append(f"  [{idx}] {title} ({url})\n      {snippet}")
    briefing = "\n".join(lines) + "\n"

    if cache_file is not None:
        try:
            cache_file.write_text(
                json.dumps(
                    {
                        "updated_at": datetime.now(timezone.utc).isoformat(),
                        "query": short_query,
                        "results": results[:count],
                        "briefing": briefing,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
        except Exception:
            pass
    return briefing


# ==============================================================================
# 6. Persistent Computational Workspace (`witness_cache.json`)
# ==============================================================================


def _witness_cache_file(work_dir: Path) -> Path:
    ws_dir = work_dir.resolve() / "archive" / "computational_workspace"
    ws_dir.mkdir(parents=True, exist_ok=True)
    return ws_dir / "witness_cache.json"


def load_computational_witnesses(work_dir: Optional[Path]) -> Dict[str, Any]:
    """Loads persisted Python REPL empirical checks/witnesses for the problem working directory."""
    if work_dir is None:
        return {}
    cfile = _witness_cache_file(work_dir)
    if not cfile.is_file():
        return {}
    try:
        data = json.loads(cfile.read_text(encoding="utf-8"))
        if isinstance(data, dict) and isinstance(data.get("witnesses"), dict):
            return data["witnesses"]
    except Exception:
        pass
    return {}


def save_computational_witness(
    work_dir: Path,
    key: str,
    summary: str,
    data: Any = None,
) -> Dict[str, Any]:
    """Persists an empirical finding, finite-case verification, or LP bound across turns and cycles."""
    k = (key or "").strip()
    if not k:
        return {"saved": False, "reason": "Empty witness key"}
    witnesses = load_computational_witnesses(work_dir)
    witnesses[k] = {
        "summary": (summary or "").strip()[:1000],
        "data": data,
        "updated_at": datetime.now(timezone.utc).isoformat(),
    }
    cfile = _witness_cache_file(work_dir)
    payload = {
        "updated_at": datetime.now(timezone.utc).isoformat(),
        "witnesses": witnesses,
    }
    tmp = cfile.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(payload, indent=2, default=str), encoding="utf-8")
    os.replace(tmp, cfile)
    return {"saved": True, "key": k, "total_witnesses": len(witnesses)}


def format_computational_witness_briefing(work_dir: Optional[Path]) -> str:
    """Formats persisted computational witnesses for prompt injection."""
    witnesses = load_computational_witnesses(work_dir)
    if not witnesses:
        return ""
    lines = [
        "\n\n--- PERSISTENT COMPUTATIONAL WORKSPACE (EMPIRICAL WITNESS CACHE) ---",
        "Tip: Use `save_computational_witness(key, summary, data)` and `load_computational_witnesses()` "
        "in the Python REPL to persist finite checks across turns/cycles:",
    ]
    for k, val in list(witnesses.items())[-10:]:
        lines.append(f"  • [{k}]: {val.get('summary', '')}")
    return "\n".join(lines) + "\n"


# ==============================================================================
# 7. Auto-Injected Full Untruncated Signatures for Active Steering Entrypoints
# ==============================================================================

_DECL_START_LINE_RE = re.compile(
    r"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
)


def _expand_steering_identifiers(text: str) -> List[str]:
    """Extracts candidate Lean declaration names mentioned in steering/task markdown,
    including brace-expanded shorthands like `c370_{weight_A,H_comp,E_rough}` or
    `c505_eh_weight_box_{split,char_factor}`. Preserves order of appearance (deduplicated).
    """
    if not text:
        return []
    found: List[str] = []
    seen: set[str] = set()

    def _add(name: str) -> None:
        n = name.strip()
        if len(n) >= 4 and n not in seen:
            seen.add(n)
            found.append(n)

    # 1. Expand braced shorthands: prefix{a,b,c}suffix
    brace_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\{([A-Za-z0-9_,'\s]+)\}([A-Za-z0-9_']*)")
    for m in brace_re.finditer(text):
        prefix, inner, suffix = m.group(1), m.group(2), m.group(3)
        for part in inner.split(","):
            p = part.strip()
            if p:
                _add(f"{prefix}{p}{suffix}")

    # 2. Extract plain Lean-like identifiers (prioritizing cycle-prefixed `c<N>_...` and snake_case names)
    ident_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']{3,})\b")
    for m in ident_re.finditer(text):
        tok = m.group(1)
        if "_" in tok or re.match(r"^c\d+_", tok):
            _add(tok)

    return found


def extract_full_declaration_signature_map(library_path: Optional[Path]) -> Dict[str, str]:
    """Maps every top-level declaration name in `Verified_Library.lean` to its FULL untruncated
    Lean 4 signature (from declaration keyword up to `:=` / `:= by`, preserving multiline parameters).
    """
    if library_path is None or not library_path.is_file():
        return {}
    try:
        lines = library_path.read_text(encoding="utf-8", errors="replace").splitlines()
    except Exception:
        return {}

    decl_starts: List[Tuple[int, str]] = []
    for idx, ln in enumerate(lines):
        m = _DECL_START_LINE_RE.match(ln)
        if m:
            decl_starts.append((idx, m.group(2)))

    sig_map: Dict[str, str] = {}
    for pos, (start_idx, name) in enumerate(decl_starts):
        end_limit = decl_starts[pos + 1][0] if pos + 1 < len(decl_starts) else len(lines)
        sig_lines: List[str] = []
        for k in range(start_idx, min(start_idx + 40, end_limit)):
            ln = lines[k]
            if ":= by" in ln:
                head = ln.split(":= by", 1)[0].rstrip()
                sig_lines.append(f"{head} := by ...")
                break
            if re.search(r":=\s*(?:\S|$)", ln):
                head = ln.split(":=", 1)[0].rstrip()
                sig_lines.append(f"{head} := ...")
                break
            sig_lines.append(ln)
        sig_map[name] = "\n".join(sig_lines).strip()
    return sig_map


def extract_steering_referenced_signatures(
    steering_texts: List[str],
    library_path: Optional[Path],
    max_chars: int = 14000,
    max_decls: int = 35,
) -> str:
    """Auto-extracts FULL untruncated Lean 4 signatures from `Verified_Library.lean` for all
    declarations referenced in active steering/tactical/Section-4 guidance.

    Eliminates wasted Turn-1 grep loops and argument-order guesses by putting exact signatures
    directly in Turn-1 prompt context.
    """
    if library_path is None or not library_path.is_file():
        return ""
    sig_map = extract_full_declaration_signature_map(library_path)
    if not sig_map:
        return ""

    # Prioritize symbols mentioned in the active door (Section 4) and tactical steering first
    ordered_chunks: List[str] = []
    for txt in steering_texts:
        if not txt or not txt.strip():
            continue
        m_s4 = re.search(r"(?:^|\n)(?:#{1,3}\s*Section\s*4\b|#{1,3}\s*4\.|4\.\s+MATHEMATICAL ARSENAL)", txt, re.IGNORECASE)
        if m_s4:
            ordered_chunks.append(txt[m_s4.start():])
            ordered_chunks.append(txt[:m_s4.start()])
        else:
            ordered_chunks.append(txt)

    matched_names: List[str] = []
    seen: set[str] = set()
    for chunk in ordered_chunks:
        for cand in _expand_steering_identifiers(chunk):
            if cand in sig_map and cand not in seen:
                seen.add(cand)
                matched_names.append(cand)
                if len(matched_names) >= max_decls:
                    break
        if len(matched_names) >= max_decls:
            break

    if not matched_names:
        return ""

    header = (
        "\n\n=== AUTO-INJECTED FULL UNTRUNCATED SIGNATURES FOR ACTIVE STEERING ENTRYPOINTS "
        f"({len(matched_names)} matched from `{library_path.name}`) ===\n"
        "Use these EXACT parameter orders and types directly (do NOT re-declare them or waste Turn 1 grepping them):\n"
        "```lean\n"
    )
    footer = "\n```\n=== END AUTO-INJECTED STEERING SIGNATURES ===\n"
    budget = max(1000, max_chars - len(header) - len(footer))

    blocks: List[str] = []
    used = 0
    for name in matched_names:
        blk = sig_map[name]
        sep = 2 if blocks else 0
        if used + sep + len(blk) > budget and blocks:
            break
        blocks.append(blk[: max(300, budget - used - sep)])
        used += sep + len(blocks[-1])

    if not blocks:
        return ""
    return header + "\n\n".join(blocks) + footer


# ==============================================================================
# 8. Safe Kernel-Verified Retired-Declaration Pruner (Tranche Maintenance)
# ==============================================================================


def prune_retired_declarations(
    work_dir: Path,
    library_path: Path,
    retired_names: List[str],
    validator_root: Optional[Path] = None,
    dry_run: bool = False,
    force: bool = False,
    timeout_s: float = 180.0,
) -> Dict[str, Any]:
    """Safely prunes explicitly retired/vacuous/dead declarations from `Verified_Library.lean`.

    Monotonic Safety Guarantees:
    1. NEVER touches `SHARED_PACK_BEGIN ... SHARED_PACK_END` blocks or `target`.
    2. NEVER prunes a declaration matched by an active/bolted milestone in `milestones.json`
       (unless `force=True`).
    3. Computes the exact reverse dependency graph across all top-level declarations and
       refuses to prune any declaration still referenced by a live (non-retired) declaration
       (fixpoint-resolved so a self-contained retired cluster can be cleanly removed together).
    4. Runs full `lake env lean` kernel verification on a staging file and ONLY atomically
       replaces `library_path` if `returncode == 0` with `0 errors` (after writing a backup
       to `<work_dir>/archive/library_backups/`).
    """
    import shutil
    import subprocess

    requested = [str(n).strip() for n in (retired_names or []) if str(n).strip()]
    requested = list(dict.fromkeys(requested))
    result: Dict[str, Any] = {
        "requested": requested,
        "pruned": [],
        "skipped_not_found": [],
        "skipped_protected": [],
        "skipped_live_dependents": {},
        "kernel_verified": False,
        "applied": False,
        "backup_path": "",
        "error": "",
    }
    if not requested or not library_path.is_file():
        return result

    raw_text = library_path.read_text(encoding="utf-8", errors="replace")

    # Separate header + preserved shared packs from regular declarations
    pack_re = re.compile(r"(?ms)^-- SHARED_PACK_BEGIN:.*?^-- SHARED_PACK_END:[^\n]*\n?")
    shared_packs = [m.group(0).strip() for m in pack_re.finditer(raw_text)]
    body_without_packs = pack_re.sub("\n", raw_text)

    # Extract header (everything before the first top-level declaration)
    lines = body_without_packs.splitlines()
    decl_positions: List[Tuple[int, str]] = []
    for idx, ln in enumerate(lines):
        m = _DECL_START_LINE_RE.match(ln)
        if m:
            decl_positions.append((idx, m.group(2)))

    if not decl_positions:
        return result

    first_decl_line = decl_positions[0][0]
    header_text = "\n".join(lines[:first_decl_line]).rstrip()

    # Preserve exact ordered declarations (name -> full block text)
    decls_ordered: List[Tuple[str, str]] = []
    for pos, (start_idx, name) in enumerate(decl_positions):
        end_idx = decl_positions[pos + 1][0] if pos + 1 < len(decl_positions) else len(lines)
        block = "\n".join(lines[start_idx:end_idx]).strip()
        decls_ordered.append((name, block))

    decl_map: Dict[str, str] = {n: b for n, b in decls_ordered}

    # Build protected set (target + shared pack decls + milestone-matched decls)
    protected: set[str] = {"target"}
    for pk in shared_packs:
        for m in _DECL_START_LINE_RE.finditer(pk):
            protected.add(m.group(2))

    if not force:
        ms_path = work_dir / "milestones.json"
        if ms_path.is_file():
            try:
                ms_data = json.loads(ms_path.read_text(encoding="utf-8", errors="replace"))
                ms_aliases: List[str] = []
                for m in (ms_data if isinstance(ms_data, list) else []):
                    if not isinstance(m, dict):
                        continue
                    ms_aliases.extend(str(a).strip() for a in (m.get("aliases") or []) if str(a).strip())
                    for p in (m.get("pitches") or []):
                        if isinstance(p, dict) and str(p.get("status", "active")).lower() != "abandoned":
                            ms_aliases.extend(str(a).strip() for a in (p.get("aliases") or []) if str(a).strip())
                for name in decl_map:
                    if any(a == name or (len(a) >= 6 and a in name) for a in ms_aliases):
                        protected.add(name)
            except Exception:
                pass

    candidates: set[str] = set()
    for name in requested:
        if name not in decl_map:
            result["skipped_not_found"].append(name)
        elif name in protected:
            result["skipped_protected"].append(name)
        else:
            candidates.add(name)

    if not candidates:
        return result

    # Compute fixpoint safe-to-prune set: drop from `candidates` any decl referenced by a non-candidate decl
    # Pre-tokenize each declaration's comment-stripped text into identifier sets for fast exact lookup
    token_sets: Dict[str, set[str]] = {}
    ident_re = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")
    for name, block in decls_ordered:
        toks = set(ident_re.findall(_strip_comments(block)))
        toks.discard(name)
        token_sets[name] = toks

    changed = True
    while changed:
        changed = False
        live_names = [n for n, _ in decls_ordered if n not in candidates]
        for cand in list(candidates):
            dependents = [u for u in live_names if cand in token_sets.get(u, ())]
            if dependents:
                candidates.remove(cand)
                result["skipped_live_dependents"][cand] = dependents[:8]
                changed = True

    if not candidates:
        return result

    pruned_list = [n for n, _ in decls_ordered if n in candidates]
    kept_blocks = [b for n, b in decls_ordered if n not in candidates]
    result["pruned"] = pruned_list

    # Reconstruct full library text preserving header + shared packs + kept declarations
    parts: List[str] = []
    if header_text:
        # Update total declarations count in header comment if present
        updated_header = re.sub(
            r"Total Declarations:\s*\d+",
            f"Total Declarations: {len(kept_blocks)}",
            header_text,
        )
        parts.append(updated_header)
    for pk in shared_packs:
        parts.append(pk)
    parts.extend(kept_blocks)
    new_content = "\n\n".join(p.strip() for p in parts if p.strip()) + "\n"

    if dry_run:
        return result

    # Kernel-verify staging file before atomic replacement
    vroot = validator_root or Path("/home/sysadmin/.cache/conjectures/verifier/conjectures-validator")
    lake_bin = vroot / ".elan" / "bin" / "lake"
    if not lake_bin.is_file():
        result["error"] = f"Validator lake binary not found at {lake_bin}"
        return result

    env = os.environ.copy()
    elan_dir = vroot / ".elan"
    env["ELAN_HOME"] = str(elan_dir)
    env["PATH"] = f"{elan_dir / 'bin'}:{env.get('PATH', '')}"

    tmp_path = library_path.with_suffix(f".prune.{os.getpid()}.tmp.lean")
    try:
        tmp_path.write_text(new_content, encoding="utf-8")
        proc = subprocess.run(
            [str(lake_bin), "env", "lean", str(tmp_path)],
            cwd=str(vroot),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        combined_out = (proc.stdout or "") + "\n" + (proc.stderr or "")
        has_err = bool(re.search(r":\d+:\d+:\s*error\b", combined_out))
        if proc.returncode != 0 or has_err:
            result["error"] = f"Lean kernel rejected pruned library (rc={proc.returncode}): {combined_out[:500]}"
            return result
        result["kernel_verified"] = True

        # Backup original library before atomic swap
        backup_dir = work_dir / "archive" / "library_backups"
        backup_dir.mkdir(parents=True, exist_ok=True)
        ts_tag = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")
        backup_path = backup_dir / f"{library_path.stem}_pre_prune_{ts_tag}.lean"
        shutil.copy2(library_path, backup_path)
        result["backup_path"] = str(backup_path)

        swap_tmp = library_path.with_suffix(f".swap.{os.getpid()}.tmp")
        swap_tmp.write_text(new_content, encoding="utf-8")
        os.replace(swap_tmp, library_path)
        result["applied"] = True

        # Refresh Verified_Library_Index.md
        write_library_index_markdown(work_dir, library_path)
    except subprocess.TimeoutExpired:
        result["error"] = f"Lean kernel check timed out after {timeout_s}s during pruning."
    except Exception as exc:
        result["error"] = f"Pruner exception: {exc}"
    finally:
        tmp_path.unlink(missing_ok=True)

    return result


def build_challenge_type_lock_checks(
    challenge_src: str,
    target_names: Optional[Sequence[str]] = None,
    present_theorems: Optional[Sequence[str]] = None,
) -> List[str]:
    """Builds Lean 4 verbatim type-lock checks from a `Challenge.lean` source.

    Handles both `theorem target : ∀ ... := by` and binder-before-colon
    `theorem target (x : T) ... : ... := by` declarations, preventing RL
    reward-hacking where a prover weakens or adds extra hypotheses to a target.
    """
    stripped = _strip_comments(challenge_src)
    target_set = set(target_names) if target_names is not None else None
    present_set = set(present_theorems) if present_theorems is not None else None
    checks: List[str] = []
    for m in re.finditer(
        r"^\s*theorem\s+([A-Za-z_][A-Za-z0-9_']*)([\s\S]*?):=\s*by\b",
        stripped,
        flags=re.MULTILINE,
    ):
        t_name = m.group(1).strip()
        t_sig = m.group(2).strip()
        if not t_name or not t_sig:
            continue
        if target_set is not None and t_name not in target_set:
            continue
        if present_set is not None and t_name not in present_set:
            continue
        if t_sig.startswith(":"):
            t_type = t_sig[1:].strip()
            checks.append(
                f"private theorem _type_lock_{t_name} : {t_type} := by\n"
                f"  first | exact {t_name} | (intros; apply {t_name} <;> assumption)"
            )
        else:
            checks.append(
                f"private theorem _type_lock_{t_name} {t_sig} := by\n"
                f"  first | exact {t_name} | (intros; apply {t_name} <;> assumption)"
            )
    return checks
