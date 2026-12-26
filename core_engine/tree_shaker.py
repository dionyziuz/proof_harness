#!/usr/bin/env python3
"""Automatic Periodic Tree-Shaking for Verified_Library.lean.

Prunes unreachable Lean 4 declarations from long-running autonomous proving
libraries while preserving:
1. Verbatim header and all `-- === BEGIN/END SHARED PACK ===` blocks.
2. All scope/directive lines (`open`, `namespace`, `end`, `section`,
   `set_option`, `notation`, `local`, `scoped`, `variable`, `universe`,
   `attribute`, `instance`, etc.).
3. Smart BFS roots from `STEERING_GUIDANCE.md`, `Challenge.lean`, the last
   `recent_cycles` (default 3) via `c<N>_` prefixes, explicit `extra_roots`,
   and `protected_prefixes`.
4. Fail-safe atomic replacement: backs up original library, parks pruned
   declarations, verifies the candidate with `lake env lean` against the
   pinned validator, and ONLY calls `os.replace` on exit code 0 AND at least
   `min_pruned_lines` removed.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

DEFAULT_VALIDATOR_ROOT = Path(
    "/home/sysadmin/.cache/conjectures/verifier/conjectures-validator"
)
DEFAULT_PROTECTED_PREFIXES: Tuple[str, ...] = (
    "sp2_g1_",
    "sp2_g2_",
    "sp2_g3_",
    "sp2_g4_",
    "sp2_g5_",
)
DEFAULT_RECENT_CYCLES = 3
DEFAULT_MIN_PRUNED_LINES = 500

TRIGGER_MIN_LINES = 15000
TRIGGER_DELTA_LINES = 10000
TRIGGER_CYCLE_INTERVAL = 25
TRIGGER_CYCLE_MIN_LINES = 20000

_END_SHARED_PACK_RE = re.compile(r"^-- === END SHARED PACK\b")

_DECL_START_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|opaque|axiom|instance)\b"
    r"(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?"
)

_STRUCTURAL_START_RE = re.compile(
    r"^(?:open|namespace|end|section|set_option|notation|local|scoped|"
    r"variable|universe|attribute|import|macro|syntax|elab|"
    r"infix|infixl|infixr|prefix|postfix|declare_syntax_cat|#)\b"
)

_SCOPE_ONLY_RE = re.compile(r"^(?:open|namespace|end|section|set_option|import)\b")
_NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)")
_SECTION_RE = re.compile(r"^section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\b")
_END_SCOPE_RE = re.compile(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\b")

_IDENT_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\b")
_CYCLE_PREFIX_RE = re.compile(r"^c(\d+)_")
_CHALLENGE_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)


@dataclass
class DeclBlock:
    """A top-level unit in the body of a Lean 4 library file."""

    index: int
    kind: str  # "decl" | "structural"
    decl_keyword: str
    short_name: str
    qualified_name: str
    namespace_path: Tuple[str, ...]
    text: str
    always_keep: bool


@dataclass
class TreeShakeResult:
    """Structured outcome of a tree-shaking pass."""

    replaced: bool
    reason: str
    original_lines: int
    new_lines: int
    pruned_lines: int
    original_decls: int
    kept_decls: int
    pruned_decls: int
    root_count: int
    backup_path: Optional[Path] = None
    parked_path: Optional[Path] = None
    lean_verified: Optional[bool] = None
    lean_output: str = ""
    pruned_names: List[str] = field(default_factory=list)


def _restore_unlimited_as() -> None:
    try:
        import resource

        _, hard = resource.getrlimit(resource.RLIMIT_AS)
        resource.setrlimit(resource.RLIMIT_AS, (hard, hard))
    except Exception:
        pass


def strip_lean_comments_and_strings(text: str) -> str:
    """Strips nested `/- ... -/` comments, `-- ...` comments, and string literals."""
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == '"':
            in_string = True
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def _update_block_comment_depth(line: str, depth: int) -> int:
    """Tracks Lean 4 nested `/- ... -/` comment depth across lines."""
    i = 0
    n = len(line)
    in_string = False
    while i < n:
        ch = line[i]
        nxt = line[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth += 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            break
        if ch == '"':
            in_string = True
            i += 1
            continue
        i += 1
    return depth


def _is_attr_or_docstring_start(line: str) -> bool:
    return line.startswith("@[") or line.startswith("/--")


def split_header_and_body(text: str) -> Tuple[str, str]:
    """Splits a Lean file into `(verbatim_header, parseable_body)`.

    Preserves everything through the last `-- === END SHARED PACK` line verbatim.
    If no shared packs are present, preserves everything before the first
    top-level declaration (including any attached docstring/attribute) verbatim.
    """
    lines = text.splitlines(keepends=True)
    if not lines:
        return "", ""

    last_pack_end = -1
    for idx, line in enumerate(lines):
        if _END_SHARED_PACK_RE.match(line):
            last_pack_end = idx

    if last_pack_end >= 0:
        return "".join(lines[: last_pack_end + 1]), "".join(lines[last_pack_end + 1 :])

    # No shared pack markers: find the first column-0 declaration outside comments.
    depth = 0
    first_decl_idx = -1
    for idx, line in enumerate(lines):
        if depth == 0 and _DECL_START_RE.match(line):
            first_decl_idx = idx
            break
        depth = _update_block_comment_depth(line, depth)

    if first_decl_idx < 0:
        return text, ""

    # Include any immediately preceding column-0 @[...] attributes or /-- docstrings
    # with the first declaration so they stay attached to it.
    attach_idx = first_decl_idx
    j = first_decl_idx - 1
    while j >= 0:
        prev = lines[j]
        if prev.startswith("@["):
            attach_idx = j
            j -= 1
            continue
        if prev.rstrip().endswith("-/") and not prev.startswith(" "):
            # Walk back to matching /-- if this is a doc comment.
            k = j
            while k >= 0 and not lines[k].startswith("/--") and not lines[k].startswith("/-"):
                k -= 1
            if k >= 0 and lines[k].startswith("/--"):
                attach_idx = k
                j = k - 1
                continue
        break

    return "".join(lines[:attach_idx]), "".join(lines[attach_idx:])


def _apply_scope_line(
    line: str,
    scope_stack: List[Tuple[str, List[str]]],
) -> None:
    """Updates namespace/section stack from a column-0 scope directive."""
    m_ns = _NAMESPACE_RE.match(line)
    if m_ns:
        parts = [p for p in m_ns.group(1).split(".") if p]
        scope_stack.append(("namespace", parts))
        return
    m_sec = _SECTION_RE.match(line)
    if m_sec:
        name = m_sec.group(1)
        parts = [p for p in name.split(".") if p] if name else []
        scope_stack.append(("section", parts))
        return
    m_end = _END_SCOPE_RE.match(line)
    if m_end:
        if not scope_stack:
            return
        end_name = m_end.group(1)
        if not end_name:
            scope_stack.pop()
            return
        end_parts = [p for p in end_name.split(".") if p]
        # Pop matching entries from top of stack.
        for k in range(len(scope_stack) - 1, -1, -1):
            _, parts = scope_stack[k]
            if parts == end_parts or (parts and parts[-1] == end_parts[-1]):
                del scope_stack[k:]
                return
        scope_stack.pop()


def _current_namespace(scope_stack: List[Tuple[str, List[str]]]) -> Tuple[str, ...]:
    ns: List[str] = []
    for kind, parts in scope_stack:
        if kind == "namespace":
            ns.extend(parts)
    return tuple(ns)


def parse_lean_blocks(body: str) -> List[DeclBlock]:
    """Parses the body after the verbatim header into ordered `DeclBlock` items."""
    lines = body.splitlines(keepends=True)
    if not lines:
        return []

    blocks: List[DeclBlock] = []
    scope_stack: List[Tuple[str, List[str]]] = []

    current_kind: Optional[str] = None
    current_kw: str = ""
    current_short: str = ""
    current_ns: Tuple[str, ...] = ()
    current_always_keep: bool = True
    current_lines: List[str] = []

    pending_prefix: List[str] = []  # /-- docstrings and @[...] attributes for next decl
    depth = 0

    def _flush_current() -> None:
        nonlocal current_kind, current_kw, current_short, current_ns, current_always_keep, current_lines
        if not current_lines:
            current_kind = None
            return
        text = "".join(current_lines)
        qname = (
            ".".join((*current_ns, current_short))
            if (current_ns and current_short)
            else current_short
        )
        blocks.append(
            DeclBlock(
                index=len(blocks),
                kind=current_kind or "structural",
                decl_keyword=current_kw,
                short_name=current_short,
                qualified_name=qname,
                namespace_path=current_ns,
                text=text,
                always_keep=current_always_keep,
            )
        )
        current_kind = None
        current_kw = ""
        current_short = ""
        current_ns = ()
        current_always_keep = True
        current_lines = []

    def _flush_pending_as_structural() -> None:
        nonlocal pending_prefix
        if not pending_prefix:
            return
        text = "".join(pending_prefix)
        blocks.append(
            DeclBlock(
                index=len(blocks),
                kind="structural",
                decl_keyword="",
                short_name="",
                qualified_name="",
                namespace_path=_current_namespace(scope_stack),
                text=text,
                always_keep=True,
            )
        )
        pending_prefix = []

    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        in_comment_before = depth > 0
        next_depth = _update_block_comment_depth(line, depth)

        if in_comment_before:
            if pending_prefix:
                pending_prefix.append(line)
            else:
                current_lines.append(line)
            depth = next_depth
            i += 1
            continue

        # Column-0 docstring `/--` or attribute `@[...]` may belong to an upcoming decl.
        if _is_attr_or_docstring_start(line):
            _flush_current()
            pending_prefix.append(line)
            depth = next_depth
            i += 1
            continue

        # Column-0 declaration starter.
        m_decl = _DECL_START_RE.match(line)
        if m_decl:
            _flush_current()
            kw = m_decl.group(1)
            raw_name = m_decl.group(2) or ""
            # Guard against `instance : Foo` where regex might not capture a name.
            if raw_name in (":", ":=", "where", "{", "(", "["):
                raw_name = ""
            current_kind = "decl"
            current_kw = kw
            current_short = raw_name
            current_ns = _current_namespace(scope_stack)
            # Instances are used implicitly by Lean's typeclass synthesizer, so keep them pinned.
            current_always_keep = (kw == "instance") or (not raw_name)
            current_lines = pending_prefix + [line]
            pending_prefix = []
            depth = next_depth
            i += 1
            continue

        # Column-0 structural / scope directive.
        if _STRUCTURAL_START_RE.match(line):
            _flush_current()
            _flush_pending_as_structural()
            _apply_scope_line(line, scope_stack)
            current_kind = "structural"
            current_kw = ""
            current_short = ""
            current_ns = _current_namespace(scope_stack)
            current_always_keep = True
            current_lines = [line]
            depth = next_depth
            i += 1
            continue

        # Column-0 standalone `--` comment or blank line when pending_prefix is active:
        if pending_prefix:
            if line.strip() == "":
                # Blank line after docstring/attr before decl is still allowed in Lean.
                pending_prefix.append(line)
            else:
                # Not followed by a decl; treat pending_prefix as structural.
                _flush_pending_as_structural()
                current_kind = "structural"
                current_kw = ""
                current_short = ""
                current_ns = _current_namespace(scope_stack)
                current_always_keep = True
                current_lines = [line]
            depth = next_depth
            i += 1
            continue

        # Continuation line of current block (indented proof body, blank line, etc.).
        if current_kind is None:
            current_kind = "structural"
            current_kw = ""
            current_short = ""
            current_ns = _current_namespace(scope_stack)
            current_always_keep = True
        current_lines.append(line)
        depth = next_depth
        i += 1

    _flush_current()
    _flush_pending_as_structural()
    return blocks


def _expand_dotted_tokens(token: str) -> Iterable[str]:
    """Yields a token plus its dotted prefixes and terminal segment."""
    yield token
    if "." in token:
        parts = token.split(".")
        yield parts[-1]
        for k in range(1, len(parts)):
            yield ".".join(parts[:k])
            yield ".".join(parts[k:])


def _build_name_index(blocks: Sequence[DeclBlock]) -> Dict[str, Set[int]]:
    index: Dict[str, Set[int]] = {}
    for b in blocks:
        if b.kind != "decl" or not b.short_name:
            continue
        names = {b.short_name}
        if b.qualified_name:
            names.add(b.qualified_name)
        if "." in b.short_name:
            names.add(b.short_name.split(".")[-1])
        for nm in names:
            index.setdefault(nm, set()).add(b.index)
    return index


def _extract_identifiers(text: str) -> Set[str]:
    tokens: Set[str] = set()
    for m in _IDENT_RE.finditer(text):
        for tok in _expand_dotted_tokens(m.group(0)):
            tokens.add(tok)
    return tokens


def discover_roots(
    blocks: Sequence[DeclBlock],
    work_dir: Path,
    *,
    cycle: int = 0,
    recent_cycles: int = DEFAULT_RECENT_CYCLES,
    extra_roots: Optional[Sequence[str]] = None,
    protected_prefixes: Optional[Sequence[str]] = DEFAULT_PROTECTED_PREFIXES,
    steering_path: Optional[Path] = None,
    challenge_path: Optional[Path] = None,
) -> Set[int]:
    """Discovers BFS root declaration indices from steering, challenge, recency, and overrides."""
    name_index = _build_name_index(blocks)
    roots: Set[int] = set()

    def _add_matching_name(nm: str) -> None:
        for tok in _expand_dotted_tokens(nm):
            if tok in name_index:
                roots.update(name_index[tok])

    # 1. STEERING_GUIDANCE.md identifiers matching declared symbols.
    s_path = steering_path or (work_dir / "STEERING_GUIDANCE.md")
    if s_path.is_file():
        try:
            steering_txt = s_path.read_text(encoding="utf-8", errors="replace")
            for tok in _extract_identifiers(steering_txt):
                if tok in name_index:
                    roots.update(name_index[tok])
        except OSError:
            pass

    # 2. Challenge.lean target_* and theorem/lemma/def names.
    c_candidates: List[Path] = []
    if challenge_path is not None:
        c_candidates.append(challenge_path)
    else:
        c_candidates.extend(
            [
                work_dir / "Challenge.lean",
                work_dir / "task_bundle" / "Challenge.lean",
            ]
        )
    for c_path in c_candidates:
        if c_path.is_file():
            try:
                c_txt = strip_lean_comments_and_strings(
                    c_path.read_text(encoding="utf-8", errors="replace")
                )
                for m in _CHALLENGE_DECL_RE.finditer(c_txt):
                    _add_matching_name(m.group(1))
                for m in re.finditer(r"\btarget_[A-Za-z0-9_']*\b", c_txt):
                    _add_matching_name(m.group(0))
            except OSError:
                pass
            break

    # Always protect `target` and `target_*` declarations in the library itself.
    for b in blocks:
        if b.kind == "decl" and b.short_name:
            leaf = b.short_name.split(".")[-1]
            if leaf == "target" or leaf.startswith("target_"):
                roots.add(b.index)

    # 3. Recent cycles protection via `c<N>_` prefixes.
    if recent_cycles > 0:
        cycle_decls: List[Tuple[int, int]] = []
        for b in blocks:
            if b.kind != "decl" or not b.short_name:
                continue
            leaf = b.short_name.split(".")[-1]
            m_c = _CYCLE_PREFIX_RE.match(leaf)
            if m_c:
                cycle_decls.append((int(m_c.group(1)), b.index))
        if cycle_decls:
            max_found = max(c_num for c_num, _ in cycle_decls)
            ref_cycle = max(cycle, max_found) if cycle > 0 else max_found
            cutoff = ref_cycle - recent_cycles + 1
            for c_num, b_idx in cycle_decls:
                if c_num >= cutoff:
                    roots.add(b_idx)

    # 4. Explicit extra_roots.
    if extra_roots:
        for nm in extra_roots:
            if nm:
                _add_matching_name(str(nm).strip())

    # 5. Protected prefixes (e.g., sp2_g1_ .. sp2_g5_).
    if protected_prefixes:
        prefixes = tuple(p for p in protected_prefixes if p)
        if prefixes:
            for b in blocks:
                if b.kind != "decl" or not b.short_name:
                    continue
                leaf = b.short_name.split(".")[-1]
                if any(
                    b.short_name.startswith(p)
                    or leaf.startswith(p)
                    or b.qualified_name.startswith(p)
                    for p in prefixes
                ):
                    roots.add(b.index)

    return roots


def compute_reachable_indices(
    blocks: Sequence[DeclBlock],
    root_indices: Set[int],
) -> Set[int]:
    """Computes transitive dependency closure over `blocks` via BFS."""
    name_index = _build_name_index(blocks)
    visited: Set[int] = set(root_indices)
    queue: deque[int] = deque(sorted(root_indices))

    # Also seed dependencies referenced by pinned blocks (e.g., `instance`,
    # `attribute [simp] foo`, `notation ... => helper`, `local`, `scoped`).
    for b in blocks:
        if not b.always_keep:
            continue
        stripped = strip_lean_comments_and_strings(b.text).strip()
        if not stripped:
            continue
        first_line = stripped.splitlines()[0].strip()
        if _SCOPE_ONLY_RE.match(first_line):
            continue
        for tok in _extract_identifiers(stripped):
            for dep_idx in name_index.get(tok, ()):
                if dep_idx not in visited:
                    visited.add(dep_idx)
                    queue.append(dep_idx)

    while queue:
        idx = queue.popleft()
        stripped = strip_lean_comments_and_strings(blocks[idx].text)
        for tok in _extract_identifiers(stripped):
            for dep_idx in name_index.get(tok, ()):
                if dep_idx not in visited:
                    visited.add(dep_idx)
                    queue.append(dep_idx)

    return visited


def verify_lean_file(
    lean_file: Path,
    *,
    validator_root: Path = DEFAULT_VALIDATOR_ROOT,
    timeout: float = 300.0,
    runner: Optional[Callable[..., subprocess.CompletedProcess]] = None,
) -> Tuple[bool, str]:
    """Compiles a candidate `.lean` file with `lake env lean` against the validator."""
    lake_bin = validator_root / ".elan" / "bin" / "lake"
    if runner is None and not lake_bin.is_file():
        return False, f"Validator lake binary not found: {lake_bin}"

    env = dict(os.environ)
    env["ELAN_HOME"] = str(validator_root / ".elan")
    env["PATH"] = f"{validator_root / '.elan' / 'bin'}{os.pathsep}{env.get('PATH', '')}"

    cmd = [str(lake_bin), "env", "lean", str(lean_file.resolve())]
    exec_fn = runner or subprocess.run
    try:
        proc = exec_fn(
            cmd,
            cwd=str(validator_root),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            preexec_fn=_restore_unlimited_as if runner is None else None,
        )
    except subprocess.TimeoutExpired:
        return False, f"Lean verification timed out after {timeout:.0f}s"
    except Exception as exc:
        return False, f"Failed to execute lake env lean: {exc}"

    combined = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
    if proc.returncode != 0:
        return False, combined or f"lake env lean exited with code {proc.returncode}"
    return True, combined


def tree_shake_library(
    work_dir: Path,
    *,
    library_path: Optional[Path] = None,
    cycle: int = 0,
    recent_cycles: int = DEFAULT_RECENT_CYCLES,
    extra_roots: Optional[Sequence[str]] = None,
    protected_prefixes: Optional[Sequence[str]] = DEFAULT_PROTECTED_PREFIXES,
    min_pruned_lines: int = DEFAULT_MIN_PRUNED_LINES,
    verify_lean: bool = True,
    validator_root: Path = DEFAULT_VALIDATOR_ROOT,
    verify_timeout: float = 300.0,
    lean_runner: Optional[Callable[..., subprocess.CompletedProcess]] = None,
    steering_path: Optional[Path] = None,
    challenge_path: Optional[Path] = None,
) -> TreeShakeResult:
    """Runs a fail-safe, atomically verified tree-shaking pass on `Verified_Library.lean`."""
    work_dir = Path(work_dir)
    lib_path = Path(library_path) if library_path is not None else (work_dir / "Verified_Library.lean")

    if not lib_path.is_file():
        return TreeShakeResult(
            replaced=False,
            reason=f"Library file not found: {lib_path}",
            original_lines=0,
            new_lines=0,
            pruned_lines=0,
            original_decls=0,
            kept_decls=0,
            pruned_decls=0,
            root_count=0,
        )

    original_text = lib_path.read_text(encoding="utf-8", errors="replace")
    original_lines = len(original_text.splitlines())

    header, body = split_header_and_body(original_text)
    blocks = parse_lean_blocks(body)
    decl_blocks = [b for b in blocks if b.kind == "decl"]
    original_decls = len(decl_blocks)

    if original_decls == 0:
        return TreeShakeResult(
            replaced=False,
            reason="No prunable top-level declarations found after header/shared packs",
            original_lines=original_lines,
            new_lines=original_lines,
            pruned_lines=0,
            original_decls=0,
            kept_decls=0,
            pruned_decls=0,
            root_count=0,
        )

    roots = discover_roots(
        blocks,
        work_dir,
        cycle=cycle,
        recent_cycles=recent_cycles,
        extra_roots=extra_roots,
        protected_prefixes=protected_prefixes,
        steering_path=steering_path,
        challenge_path=challenge_path,
    )

    if not roots:
        return TreeShakeResult(
            replaced=False,
            reason="No BFS roots discovered (fail-safe: refusing to prune entire library)",
            original_lines=original_lines,
            new_lines=original_lines,
            pruned_lines=0,
            original_decls=original_decls,
            kept_decls=original_decls,
            pruned_decls=0,
            root_count=0,
        )

    reachable = compute_reachable_indices(blocks, roots)

    kept_parts: List[str] = [header]
    pruned_blocks: List[DeclBlock] = []
    kept_decls = 0

    for b in blocks:
        if b.always_keep or b.index in reachable:
            kept_parts.append(b.text)
            if b.kind == "decl":
                kept_decls += 1
        else:
            pruned_blocks.append(b)

    candidate_text = "".join(kept_parts)
    candidate_text = re.sub(r"\n{4,}", "\n\n\n", candidate_text)
    if candidate_text and not candidate_text.endswith("\n"):
        candidate_text += "\n"

    new_lines = len(candidate_text.splitlines())
    pruned_lines = original_lines - new_lines
    pruned_names = [b.qualified_name or b.short_name for b in pruned_blocks]

    if not pruned_blocks or pruned_lines < min_pruned_lines:
        return TreeShakeResult(
            replaced=False,
            reason=(
                f"Pruned lines ({pruned_lines}) below min_pruned_lines threshold ({min_pruned_lines}); "
                f"keeping original library untouched"
            ),
            original_lines=original_lines,
            new_lines=new_lines,
            pruned_lines=pruned_lines,
            original_decls=original_decls,
            kept_decls=kept_decls,
            pruned_decls=len(pruned_blocks),
            root_count=len(roots),
            pruned_names=pruned_names,
        )

    # Save backup and parked unused lemmas BEFORE verification/replacement.
    backup_dir = work_dir / "archive" / "library_backups" / f"pre_treeshake_c{cycle}"
    backup_dir.mkdir(parents=True, exist_ok=True)
    backup_path = backup_dir / lib_path.name
    shutil.copy2(lib_path, backup_path)

    parked_dir = work_dir / "archive" / "parked_unused_lemmas"
    parked_dir.mkdir(parents=True, exist_ok=True)
    parked_path = parked_dir / f"parked_c{cycle}_treeshake.lean"
    parked_header = (
        f"-- Parked unused declarations from cycle {cycle} tree-shake\n"
        f"-- Timestamp: {datetime.now(timezone.utc).isoformat()}\n"
        f"-- Original lines: {original_lines} -> Candidate lines: {new_lines} "
        f"(-{pruned_lines} lines, {len(pruned_blocks)} decls parked)\n\n"
    )
    parked_path.write_text(
        parked_header + "\n\n".join(b.text.strip() for b in pruned_blocks) + "\n",
        encoding="utf-8",
    )

    # Write candidate to same-directory temp file for atomic os.replace.
    tmp_candidate = lib_path.parent / f".{lib_path.name}.treeshake.{os.getpid()}.tmp.lean"
    lean_verified: Optional[bool] = None
    lean_output = ""
    replaced = False
    try:
        tmp_candidate.write_text(candidate_text, encoding="utf-8")
        if verify_lean:
            ok, out = verify_lean_file(
                tmp_candidate,
                validator_root=validator_root,
                timeout=verify_timeout,
                runner=lean_runner,
            )
            lean_verified = ok
            lean_output = out
            if not ok:
                return TreeShakeResult(
                    replaced=False,
                    reason=f"Lean verification failed; keeping original library untouched: {out[:300]}",
                    original_lines=original_lines,
                    new_lines=new_lines,
                    pruned_lines=pruned_lines,
                    original_decls=original_decls,
                    kept_decls=kept_decls,
                    pruned_decls=len(pruned_blocks),
                    root_count=len(roots),
                    backup_path=backup_path,
                    parked_path=parked_path,
                    lean_verified=False,
                    lean_output=out,
                    pruned_names=pruned_names,
                )

        os.replace(tmp_candidate, lib_path)
        replaced = True
        return TreeShakeResult(
            replaced=True,
            reason="ok",
            original_lines=original_lines,
            new_lines=new_lines,
            pruned_lines=pruned_lines,
            original_decls=original_decls,
            kept_decls=kept_decls,
            pruned_decls=len(pruned_blocks),
            root_count=len(roots),
            backup_path=backup_path,
            parked_path=parked_path,
            lean_verified=lean_verified,
            lean_output=lean_output,
            pruned_names=pruned_names,
        )
    finally:
        if not replaced and tmp_candidate.exists():
            try:
                tmp_candidate.unlink()
            except OSError:
                pass


# ---------------------------------------------------------------------------
# Trigger Policy & State Persistence
# ---------------------------------------------------------------------------


def treeshake_state_path(work_dir: Path) -> Path:
    return Path(work_dir) / "archive" / "treeshake_state.json"


def load_treeshake_state(work_dir: Path) -> Dict[str, Any]:
    path = treeshake_state_path(work_dir)
    if path.is_file():
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                return data
        except Exception:
            pass
    return {"last_treeshake_lines": 0, "last_treeshake_cycle": 0}


def save_treeshake_state(work_dir: Path, state: Dict[str, Any]) -> Path:
    path = treeshake_state_path(work_dir)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + f".{os.getpid()}.tmp")
    tmp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)
    return path


def should_trigger_treeshake(
    lib_lines: int,
    cycle: int,
    state: Dict[str, Any],
    *,
    min_lines: int = TRIGGER_MIN_LINES,
    delta_lines: int = TRIGGER_DELTA_LINES,
    cycle_interval: int = TRIGGER_CYCLE_INTERVAL,
    cycle_min_lines: int = TRIGGER_CYCLE_MIN_LINES,
) -> Tuple[bool, str]:
    """Evaluates whether automatic periodic tree-shaking should trigger."""
    if lib_lines < min_lines:
        return False, f"lib_lines ({lib_lines}) < {min_lines}"

    last_lines = int(state.get("last_treeshake_lines", 0) or 0)
    last_cycle = int(state.get("last_treeshake_cycle", 0) or 0)

    if lib_lines - last_lines >= delta_lines:
        return (
            True,
            f"lib_lines={lib_lines} grew by {lib_lines - last_lines} (>= {delta_lines}) since last tree-shake ({last_lines})",
        )

    if (cycle - last_cycle) >= cycle_interval and lib_lines >= cycle_min_lines:
        return (
            True,
            f"cycle delta={cycle - last_cycle} (>= {cycle_interval}) with lib_lines={lib_lines} (>= {cycle_min_lines})",
        )

    return (
        False,
        f"thresholds not met (lib_lines={lib_lines}, last_lines={last_lines}, cycle={cycle}, last_cycle={last_cycle})",
    )


def is_auto_treeshake_enabled() -> bool:
    return os.getenv("ENABLE_AUTO_TREESHAKE", "1").strip().lower() not in (
        "0",
        "false",
        "no",
        "off",
    )


def maybe_auto_treeshake(
    work_dir: Path,
    cycle: int,
    *,
    library_path: Optional[Path] = None,
    recent_cycles: int = DEFAULT_RECENT_CYCLES,
    extra_roots: Optional[Sequence[str]] = None,
    protected_prefixes: Optional[Sequence[str]] = DEFAULT_PROTECTED_PREFIXES,
    min_pruned_lines: int = DEFAULT_MIN_PRUNED_LINES,
    verify_lean: bool = True,
    validator_root: Path = DEFAULT_VALIDATOR_ROOT,
    verify_timeout: float = 300.0,
    lean_runner: Optional[Callable[..., subprocess.CompletedProcess]] = None,
    force_enable: bool = False,
) -> Optional[TreeShakeResult]:
    """Checks trigger policy and runs `tree_shake_library`, persisting `archive/treeshake_state.json`."""
    if not force_enable and not is_auto_treeshake_enabled():
        return None

    work_dir = Path(work_dir)
    lib_path = Path(library_path) if library_path is not None else (work_dir / "Verified_Library.lean")
    if not lib_path.is_file():
        return None

    lib_lines = len(lib_path.read_text(encoding="utf-8", errors="replace").splitlines())
    state = load_treeshake_state(work_dir)
    triggered, _why = should_trigger_treeshake(lib_lines, cycle, state)
    if not triggered:
        return None

    res = tree_shake_library(
        work_dir,
        library_path=lib_path,
        cycle=cycle,
        recent_cycles=recent_cycles,
        extra_roots=extra_roots,
        protected_prefixes=protected_prefixes,
        min_pruned_lines=min_pruned_lines,
        verify_lean=verify_lean,
        validator_root=validator_root,
        verify_timeout=verify_timeout,
        lean_runner=lean_runner,
    )

    new_state = {
        "last_treeshake_lines": res.new_lines if res.replaced else res.original_lines,
        "last_treeshake_cycle": cycle,
        "last_replaced": res.replaced,
        "last_reason": res.reason,
        "last_pruned_lines": res.pruned_lines,
        "last_pruned_decls": res.pruned_decls,
        "updated_at": datetime.now(timezone.utc).isoformat(),
    }
    save_treeshake_state(work_dir, new_state)
    return res
