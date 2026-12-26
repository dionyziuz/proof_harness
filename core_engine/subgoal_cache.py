"""Global Lean 4 Subgoal Proof Cache (AlphaProof Nexus #3).

Indexes verified `0 sorry` Lean 4 `lemma`/`theorem` declarations by canonical
SHA-256 hash of their normalized type signature in a lightweight SQLite database.

Capabilities:
1. `record_verified_code(src, task_id)` — harvests every `0 sorry` `lemma`/`theorem`
   declaration from a verified Lean snippet and stores `(goal_hash, normalized_type,
   decl_name, proof_body)` persistently.
2. `lookup_goal(type_sig)` — O(1) lookup by normalized type signature (0 LLM tokens).
3. `autofill_sorry_subgoals(src)` — scans a candidate Lean snippet for `lemma`/`theorem`
   stubs ending in `:= by sorry` or `:= sorry` and transparently substitutes any cached
   verified proof body matching the exact normalized type signature.
4. `index_library_file(path, task_id)` — batch-seeds the cache from `Verified_Library.lean`.
"""

from __future__ import annotations

import hashlib
import os
import re
import sqlite3
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

_DEFAULT_CACHE_PATH = (
    Path(__file__).resolve().parent.parent
    / "data"
    / "personal"
    / "numbertheory"
    / ".subgoal_cache.sqlite"
)

_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*"
    r"(lemma|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)\b",
    re.MULTILINE,
)

_FORBIDDEN_PROOF_RE = re.compile(r"\b(sorry|admit|sorryAx|axiom)\b")
_SORRY_STUB_BODY_RE = re.compile(r"^:=\s*(?:by\s+)?sorry\s*$", re.DOTALL)


def get_cache_db_path() -> Path:
    env_path = os.environ.get("SUBGOAL_CACHE_DB", "").strip()
    return Path(env_path) if env_path else _DEFAULT_CACHE_PATH


def _strip_lean_comments(code: str) -> str:
    # Remove nested /- ... -/ block comments iteratively and -- line comments.
    out = re.sub(r"/-.*?-/", " ", code, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def normalize_goal_signature(sig: str) -> str:
    """Canonicalizes a Lean 4 theorem/lemma signature (binders + `: type`) for hashing."""
    cleaned = _strip_lean_comments(sig).strip()
    cleaned = re.sub(r"\s+", " ", cleaned)
    # Normalize spacing around common punctuation without changing tokens.
    cleaned = re.sub(r"\s*:\s*", " : ", cleaned)
    cleaned = re.sub(r"\s*,\s*", ", ", cleaned)
    return cleaned.strip()


def hash_goal_signature(sig: str) -> Tuple[str, str]:
    norm = normalize_goal_signature(sig)
    digest = hashlib.sha256(norm.encode("utf-8")).hexdigest()
    return digest, norm


def _find_top_level_assign(block: str) -> int:
    """Finds the index of the declaration's top-level `:=` outside parens/brackets/strings."""
    depth_paren = 0
    depth_brace = 0
    depth_brack = 0
    in_str = False
    i = 0
    n = len(block)
    while i < n:
        ch = block[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "-" and i + 1 < n and block[i + 1] == "-":
            nl = block.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "/" and i + 1 < n and block[i + 1] == "-":
            end = block.find("-/", i + 2)
            i = n if end == -1 else end + 2
            continue
        if ch == "(":
            depth_paren += 1
        elif ch == ")":
            depth_paren = max(0, depth_paren - 1)
        elif ch == "{":
            depth_brace += 1
        elif ch == "}":
            depth_brace = max(0, depth_brace - 1)
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            depth_brack = max(0, depth_brack - 1)
        elif (
            ch == ":"
            and i + 1 < n
            and block[i + 1] == "="
            and depth_paren == 0
            and depth_brace == 0
            and depth_brack == 0
        ):
            return i
        i += 1
    return -1


def extract_decl_blocks(src: str) -> List[Tuple[str, str, str, int, int]]:
    """Splits Lean source into top-level `lemma`/`theorem` blocks.

    Returns list of `(decl_name, raw_sig_after_name, proof_body_from_assign, start_idx, end_idx)`.
    """
    matches = list(_DECL_START_RE.finditer(src))
    if not matches:
        return []
    # Also note other top-level keywords that terminate a lemma/theorem block.
    term_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*"
        r"(?:lemma|theorem|def|abbrev|structure|inductive|class|instance|section|end|namespace|open|variable|set_option)\b",
        re.MULTILINE,
    )
    all_starts = sorted({m.start() for m in term_re.finditer(src)})

    results: List[Tuple[str, str, str, int, int]] = []
    for m in matches:
        start = m.start()
        decl_name = m.group(2)
        end = len(src)
        for pos in all_starts:
            if pos > start:
                end = pos
                break
        block = src[start:end].rstrip()
        name_end_in_block = m.end() - start
        assign_pos = _find_top_level_assign(block[name_end_in_block:])
        if assign_pos == -1:
            continue
        abs_assign = name_end_in_block + assign_pos
        raw_sig = block[name_end_in_block:abs_assign].strip()
        proof_body = block[abs_assign:].strip()
        if not raw_sig or not proof_body:
            continue
        results.append((decl_name, raw_sig, proof_body, start, start + len(block)))
    return results


def _connect(db_path: Optional[Path] = None) -> sqlite3.Connection:
    path = db_path or get_cache_db_path()
    path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(path), timeout=10.0)
    conn.execute("PRAGMA journal_mode=WAL;")
    conn.execute(
        """
        CREATE TABLE IF NOT EXISTS subgoal_cache (
            goal_hash TEXT PRIMARY KEY,
            normalized_type TEXT NOT NULL,
            decl_name TEXT NOT NULL,
            proof_body TEXT NOT NULL,
            task_id TEXT NOT NULL DEFAULT '',
            created_at REAL NOT NULL,
            hits INTEGER NOT NULL DEFAULT 0
        )
        """
    )
    return conn


def record_verified_code(
    src: str, task_id: str = "", db_path: Optional[Path] = None
) -> int:
    """Extracts verified `0 sorry` lemmas/theorems from `src` and upserts into SQLite."""
    blocks = extract_decl_blocks(src)
    if not blocks:
        return 0
    rows: List[Tuple[str, str, str, str, str, float]] = []
    now = time.time()
    for decl_name, raw_sig, proof_body, _, _ in blocks:
        if decl_name in {"target", "foo"}:
            continue
        if _FORBIDDEN_PROOF_RE.search(_strip_lean_comments(proof_body)):
            continue
        # Guard against huge multi-hundred-line umbrella wrappers; focus on reusable subgoals.
        if len(proof_body) > 12000 or len(raw_sig) < 8:
            continue
        g_hash, norm_sig = hash_goal_signature(raw_sig)
        if not norm_sig:
            continue
        rows.append((g_hash, norm_sig, decl_name, proof_body, task_id, now))
    if not rows:
        return 0
    try:
        with _connect(db_path) as conn:
            conn.executemany(
                """
                INSERT INTO subgoal_cache (goal_hash, normalized_type, decl_name, proof_body, task_id, created_at)
                VALUES (?, ?, ?, ?, ?, ?)
                ON CONFLICT(goal_hash) DO UPDATE SET
                    proof_body = CASE
                        WHEN length(excluded.proof_body) < length(subgoal_cache.proof_body)
                        THEN excluded.proof_body
                        ELSE subgoal_cache.proof_body
                    END,
                    decl_name = CASE
                        WHEN length(excluded.proof_body) < length(subgoal_cache.proof_body)
                        THEN excluded.decl_name
                        ELSE subgoal_cache.decl_name
                    END
                """,
                rows,
            )
        return len(rows)
    except Exception:
        return 0


def lookup_goal(
    type_sig: str, db_path: Optional[Path] = None
) -> Optional[Dict[str, Any]]:
    """Looks up a verified proof body by normalized Lean goal/type signature."""
    g_hash, norm_sig = hash_goal_signature(type_sig)
    if not norm_sig:
        return None
    try:
        with _connect(db_path) as conn:
            cur = conn.execute(
                "SELECT decl_name, proof_body, task_id, hits FROM subgoal_cache WHERE goal_hash = ?",
                (g_hash,),
            )
            row = cur.fetchone()
            if not row:
                return None
            conn.execute(
                "UPDATE subgoal_cache SET hits = hits + 1 WHERE goal_hash = ?",
                (g_hash,),
            )
            return {
                "goal_hash": g_hash,
                "decl_name": row[0],
                "proof_body": row[1],
                "task_id": row[2],
                "hits": int(row[3]) + 1,
            }
    except Exception:
        return None


def autofill_sorry_subgoals(
    src: str, db_path: Optional[Path] = None
) -> Tuple[str, List[str]]:
    """Replaces `:= by sorry` / `:= sorry` stubs in `src` with cached verified proofs."""
    if "sorry" not in src:
        return src, []
    blocks = extract_decl_blocks(src)
    if not blocks:
        return src, []
    replacements: List[Tuple[int, int, str, str]] = []
    for decl_name, raw_sig, proof_body, start, end in blocks:
        if not _SORRY_STUB_BODY_RE.match(_strip_lean_comments(proof_body).strip()):
            continue
        hit = lookup_goal(raw_sig, db_path=db_path)
        if not hit:
            continue
        block = src[start:end]
        assign_pos = _find_top_level_assign(block)
        if assign_pos == -1:
            continue
        new_block = block[:assign_pos] + hit["proof_body"]
        replacements.append((start, end, new_block, f"{decl_name} <- {hit['decl_name']}"))
    if not replacements:
        return src, []
    updated = src
    notes: List[str] = []
    for start, end, new_block, note in reversed(replacements):
        updated = updated[:start] + new_block + updated[end:]
        notes.append(note)
    notes.reverse()
    return updated, notes


def index_library_file(
    lib_path: Path, task_id: str = "", db_path: Optional[Path] = None
) -> int:
    if not lib_path.exists():
        return 0
    return record_verified_code(
        lib_path.read_text(encoding="utf-8", errors="ignore"),
        task_id=task_id or lib_path.parent.name,
        db_path=db_path,
    )


def cache_stats(db_path: Optional[Path] = None) -> Dict[str, Any]:
    try:
        with _connect(db_path) as conn:
            total = conn.execute("SELECT COUNT(*) FROM subgoal_cache").fetchone()[0]
            total_hits = conn.execute(
                "SELECT COALESCE(SUM(hits), 0) FROM subgoal_cache"
            ).fetchone()[0]
            return {"entries": int(total), "hits": int(total_hits), "db": str(db_path or get_cache_db_path())}
    except Exception:
        return {"entries": 0, "hits": 0, "db": str(db_path or get_cache_db_path())}
