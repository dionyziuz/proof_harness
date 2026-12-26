#!/usr/bin/env python3
"""Deterministic Palomar Registry pre-submission gatekeeper (Palomar-only).

Adapted from `science_checker/scripts/palomar_preflight.py` for standalone Lean 4
Palomar Registry repositories (NO arXiv / LaTeX requirement when `paper/` is absent).

Checks:
  1. Required files (`Challenge.lean`, `Solution.lean`, `comparator.json`,
     `formalization.yaml`, `README.md`, `lakefile.toml`, `lake-manifest.json`,
     `lean-toolchain`, `LICENSE`).
  2. Valid Lean `Name` (underscores only, no hyphens) in `lakefile.toml` and `lake-manifest.json`.
  3. Single `comparator.json` at repository root.
  4. `formalization.yaml` v0.4 JSON Schema validation (live `v0.4.schema.json` + structural check).
  5. `comparator.json` `definition_names` hard gate rejecting `structure`/`inductive`/`class`/`theorem`/`lemma`.
  6. Provenance & review-notes honesty checks (`original-proof` vs `independently-proves`,
     `self-assessed` disclaimer, Challenge vs Solution sorry separation).
  7. Palomar 10,000-line per-file limit & `module` header check on all `.lean` files.
  8. Exact 1-to-1 bijection across `comparator.json`, `Challenge.lean`, `Solution.lean`,
     and `formalization.yaml` `alignment.statements`, plus public theorem signature parity.
  9. Forbidden-token scan on `Solution.lean` (`sorry`, `admit`, `native_decide`, `unsafe`,
     `implemented_by`, `extern`, `axiom`).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Callable, Dict, List, Optional, Tuple
import urllib.request

import yaml

SCHEMA_URL = (
    "https://raw.githubusercontent.com/mathlib-initiative/"
    "formalization.yaml/main/schema/v0.4.schema.json"
)
FORBIDDEN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"(?m)^\s*(?:private\s+|public\s+)?axiom\b",
]
UNQUALIFIED_NOVELTY_PATTERNS = [
    r"\bnobody\s+has\b",
    r"\bno\s+one\s+has\s+ever\b",
    r"\bbeyond\s+all\s+known\s+literature\b",
    r"\bfirst\s+ever\s+in\s+history\b",
    r"\bstrictly\s+new\s+across\s+all\b",
]
HARNESS_CYCLE_TAG_RE = re.compile(r"(?<![A-Za-z0-9_])c(?:[1-9]\d{1,2}[a-z]?)(?![A-Za-z0-9_])")
PEER_REVIEW_CLAIM_RE = re.compile(r"\b(?:refereed|peer[- ]reviewed)\b", flags=re.I)


def strip_lean_comments(text: str) -> str:
    """Remove Lean block comments /- ... -/ and -- line comments."""
    out = re.sub(r"/-.*?-/", "", text, flags=re.S)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def extract_public_theorems(lean_text: str) -> Dict[str, str]:
    """Return {short_name: normalized_signature} for non-private theorems."""
    cleaned = strip_lean_comments(lean_text)
    pat = re.compile(r"(?m)^(?P<vis>(?:private|public)\s+)?theorem\s+(?P<name>[A-Za-z0-9_']+)")
    results: Dict[str, str] = {}
    n = len(cleaned)
    for m in pat.finditer(cleaned):
        vis = (m.group("vis") or "").strip()
        if vis == "private":
            continue
        name = m.group("name")
        i = m.end()
        depth = 0
        sig_end = i
        while i < n:
            ch = cleaned[i]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0 and cleaned[i : i + 2] == ":=":
                sig_end = i
                break
            i += 1
        sig = " ".join(cleaned[m.end() : sig_end].split())
        results[name] = sig
    return results


def _validate_v04_structural(doc: Any) -> Tuple[bool, str]:
    """Offline structural check for formalization.yaml v0.4 required top-level fields."""
    if not isinstance(doc, dict):
        return False, "formalization.yaml root must be a YAML mapping"
    if str(doc.get("schema_version") or "") != "0.4":
        return False, f"schema_version must be '0.4' (got {doc.get('schema_version')!r})"
    for key in ("title", "authors", "alignment"):
        if not doc.get(key):
            return False, f"missing required v0.4 field: {key}"
    alignment = doc.get("alignment")
    if not isinstance(alignment, dict) or not isinstance(alignment.get("statements"), list):
        return False, "alignment.statements must be a list"
    return True, "PASS (offline v0.4 structural check)"


def validate_v04_schema(
    doc: Any,
    *,
    validate_live: bool = True,
    schema_loader: Optional[Callable[[], Dict[str, Any]]] = None,
) -> Tuple[bool, str]:
    struct_ok, struct_msg = _validate_v04_structural(doc)
    if not struct_ok:
        return False, f"FAIL: {struct_msg}"
    if not validate_live and schema_loader is None:
        return True, struct_msg
    try:
        import jsonschema  # type: ignore
    except ImportError:
        return True, f"{struct_msg} (jsonschema not installed)"
    try:
        if schema_loader is not None:
            schema = schema_loader()
        else:
            with urllib.request.urlopen(SCHEMA_URL, timeout=8) as resp:
                schema = json.loads(resp.read().decode("utf-8"))
        jsonschema.validate(doc, schema)
        return True, "PASS (live v0.4.schema.json)"
    except Exception as exc:
        # Distinguish schema validation errors from offline network failures
        if exc.__class__.__name__ == "ValidationError":
            return False, f"FAIL: {exc}"
        return True, f"{struct_msg} (live schema fetch skipped: {exc})"


def check_git_commit_messages(repo: Path) -> List[str]:
    """Return any recent git commit messages containing misleading peer-review wording."""
    if not (repo / ".git").exists():
        return []
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo), "log", "--format=%h %s", "-n", "30"],
            capture_output=True,
            text=True,
            timeout=10,
        )
        if proc.returncode != 0:
            return []
        return [ln.strip() for ln in proc.stdout.splitlines() if PEER_REVIEW_CLAIM_RE.search(ln)]
    except Exception:
        return []


def run_palomar_preflight(
    repo: Path,
    *,
    validate_live_schema: bool = True,
    schema_loader: Optional[Callable[[], Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    """Runs all Palomar-native pre-submission gates on `repo` and returns a structured report."""
    repo = Path(repo).resolve()
    errors: List[str] = []
    warnings: List[str] = []
    passed: List[str] = []

    def fail(msg: str) -> None:
        errors.append(msg)

    def warn(msg: str) -> None:
        warnings.append(msg)

    def ok(msg: str) -> None:
        passed.append(msg)

    def _result() -> Dict[str, Any]:
        return {
            "ok": len(errors) == 0,
            "exit_code": 1 if errors else 0,
            "repo": str(repo),
            "error_count": len(errors),
            "warning_count": len(warnings),
            "errors": errors,
            "warnings": warnings,
            "passed": passed,
        }

    # 1. Required files
    required = [
        "Challenge.lean",
        "Solution.lean",
        "comparator.json",
        "formalization.yaml",
        "README.md",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "LICENSE",
    ]
    for rel in required:
        if not (repo / rel).exists():
            fail(f"Missing required file: {rel}")
    if (repo / ".lake").exists():
        warn("Found .lake/ directory inside repo (ensure gitignored & clean)")

    if errors:
        return _result()

    # 2. Valid Lean Name in lake-manifest.json & lakefile.toml
    mp = repo / "lake-manifest.json"
    mdata = json.loads(mp.read_text(encoding="utf-8"))
    mname = mdata.get("name", "")
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", str(mname)):
        fail(
            f"lake-manifest.json: package name {mname!r} is not a valid Lean Name "
            "(hyphens are rejected by Lake) — use underscores."
        )
    else:
        ok(f"lake-manifest.json package name valid Lean Name ({mname})")

    lfp = repo / "lakefile.toml"
    m_lf = re.search(r'^\s*name\s*=\s*"([^"]+)"', lfp.read_text(encoding="utf-8"), re.M)
    if m_lf:
        lname = m_lf.group(1)
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", lname):
            fail(
                f"lakefile.toml: package name {lname!r} is not a valid Lean Name "
                "(hyphens are rejected by Lake) — use underscores."
            )
        else:
            ok(f"lakefile.toml package name valid Lean Name ({lname})")
    else:
        fail("lakefile.toml missing package `name = \"...\"`")

    # 3. Single comparator.json at repository root
    all_comps = [
        str(p.relative_to(repo))
        for p in sorted(repo.rglob("comparator.json"))
        if ".git" not in p.parts and ".lake" not in p.parts
    ]
    if len(all_comps) > 1:
        fail(
            f"Multiple comparator.json files found in repository ({all_comps}) — "
            "Palomar expects a single comparator.json at repository root."
        )
    else:
        ok("Single comparator.json at repository root")

    comp = json.loads((repo / "comparator.json").read_text(encoding="utf-8"))
    fyaml = yaml.safe_load((repo / "formalization.yaml").read_text(encoding="utf-8"))

    # 4. formalization.yaml v0.4 schema validation
    schema_ok, schema_msg = validate_v04_schema(
        fyaml,
        validate_live=validate_live_schema,
        schema_loader=schema_loader,
    )
    if schema_ok:
        ok(f"formalization.yaml v0.4 schema: {schema_msg}")
    else:
        fail(f"formalization.yaml v0.4 schema: {schema_msg}")

    # 5. comparator.json nanoda & definition_names hard gate
    if comp.get("enable_nanoda") is not True:
        warn("comparator.json: enable_nanoda is not true")
    if comp.get("definition_names"):
        chal_text_for_defs = (repo / "Challenge.lean").read_text(encoding="utf-8")
        non_def_kinds: Dict[str, str] = {}
        missing_defs: List[str] = []
        for full_name in comp["definition_names"]:
            short_name = str(full_name).split(".")[-1]
            m_nondef = re.search(
                rf"^\s*(?:private\s+|protected\s+|noncomputable\s+)*(structure|inductive|class|theorem|lemma)\s+{re.escape(short_name)}\b",
                chal_text_for_defs,
                re.M,
            )
            m_def = re.search(
                rf"^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:def|abbrev)\s+{re.escape(short_name)}\b",
                chal_text_for_defs,
                re.M,
            )
            if m_nondef:
                non_def_kinds[str(full_name)] = m_nondef.group(1)
            elif not m_def:
                missing_defs.append(str(full_name))
        if non_def_kinds:
            fail(
                "comparator.json definition_names contains non-definition constant(s) "
                f"{non_def_kinds} — Palomar's comparator rejects structure/inductive/class "
                "entries with 'Challenge constant is not a definition'."
            )
        elif missing_defs:
            fail(
                f"comparator.json definition_names not found as def/abbrev in Challenge.lean: {missing_defs}"
            )
        else:
            ok(
                f"comparator.json definition_names all verified as def/abbrev "
                f"({len(comp['definition_names'])} entries, 0 structures/inductives)"
            )
    else:
        ok("comparator.json: zero custom definitions")

    # 6. Provenance & review-notes honesty checks
    sources = fyaml.get("sources") or []
    has_orig = any(isinstance(s, dict) and s.get("type") == "original-proof" for s in sources)
    has_indep = any(isinstance(s, dict) and s.get("relationship") == "independently-proves" for s in sources)
    if has_orig and has_indep:
        fail(
            "formalization.yaml mixes type='original-proof' with relationship='independently-proves'."
        )
    else:
        ok(f"Provenance consistency OK (original-proof={has_orig}, independently-proves={has_indep})")

    review_block = fyaml.get("review") or {}
    review_status = str(review_block.get("status") or "")
    review_notes = str(review_block.get("notes") or "")
    if review_status == "self-assessed":
        if not re.search(r"no\s+independent\s+human\s+peer", review_notes, flags=re.I):
            warn(
                "formalization.yaml review.notes (self-assessed) should explicitly state that "
                "'no independent human peer refereeing has occurred'."
            )
        else:
            ok("formalization.yaml review.notes explicitly disclaims independent human peer refereeing")

        git_ref_hits = check_git_commit_messages(repo)
        if git_ref_hits and not re.search(r"commit\s+message|prior\s+commit|earlier\s+commit", review_notes, flags=re.I):
            warn(
                f"Git history contains 'refereed'/'peer-reviewed' wording while review.status='self-assessed' ({git_ref_hits[0]})."
            )

    if review_notes:
        lumps_both = (
            "Challenge.lean" in review_notes
            and "Solution.lean" in review_notes
            and bool(re.search(r"sorry", review_notes, re.IGNORECASE))
            and not bool(
                re.search(
                    r"(?:deliberate|intentional)\s+`?sorry`?|sorry\s+placeholder",
                    review_notes,
                    re.IGNORECASE,
                )
            )
        )
        if lumps_both:
            warn(
                "formalization.yaml review.notes should explicitly separate Challenge.lean's "
                "deliberate sorry placeholders from Solution.lean's 0-sorry check."
            )
        else:
            ok("formalization.yaml review.notes cleanly separates Challenge vs. Solution sorry scope")

    # 7. Lean file-size (<= 10,000 lines) & `module` header checks
    lean_files = sorted(
        p for p in repo.rglob("*.lean")
        if ".lake" not in p.parts and ".git" not in p.parts and ".audit_preflight" not in p.parts
    )
    oversized: List[str] = []
    missing_module: List[str] = []
    for lf in lean_files:
        lf_lines = lf.read_text(encoding="utf-8").splitlines()
        rel = lf.relative_to(repo)
        if len(lf_lines) > 10000:
            oversized.append(f"{rel} ({len(lf_lines)} lines > 10,000)")
        first_nonempty = next((ln.strip() for ln in lf_lines if ln.strip()), "")
        if first_nonempty != "module":
            missing_module.append(f"{rel} (first line: {first_nonempty!r})")
    if oversized:
        fail(f"Palomar 10,000-line per-file limit exceeded: {', '.join(oversized)}")
    else:
        ok(f"All {len(lean_files)} .lean file(s) within Palomar 10,000-line limit")
    if missing_module:
        fail(f"Palomar requires 'module' header on every .lean file; missing in: {', '.join(missing_module)}")
    else:
        ok(f"All {len(lean_files)} .lean file(s) begin with 'module' header")

    # 8. Theorem bijection & signature parity
    ch_text = (repo / "Challenge.lean").read_text(encoding="utf-8")
    sol_text = (repo / "Solution.lean").read_text(encoding="utf-8")
    ch_thms = extract_public_theorems(ch_text)
    sol_thms = extract_public_theorems(sol_text)

    ns = (fyaml.get("alignment") or {}).get("namespace", "")
    prefix = f"{ns}." if ns else ""

    comp_thms = comp.get("theorem_names") or []
    yaml_thms = [s["lean"] for s in (fyaml.get("alignment") or {}).get("statements", []) if isinstance(s, dict) and "lean" in s]

    ch_fq = {prefix + k for k in ch_thms}
    sol_fq = {prefix + k for k in sol_thms}

    if set(comp_thms) != ch_fq:
        fail(
            f"comparator.json vs Challenge.lean mismatch: "
            f"comp-ch={sorted(set(comp_thms) - ch_fq)}, ch-comp={sorted(ch_fq - set(comp_thms))}"
        )
    else:
        ok(f"comparator.json <-> Challenge.lean exact bijection ({len(comp_thms)} theorems)")

    if set(comp_thms) != set(yaml_thms):
        fail(
            f"comparator.json vs formalization.yaml mismatch: "
            f"comp-yaml={sorted(set(comp_thms) - set(yaml_thms))}, yaml-comp={sorted(set(yaml_thms) - set(comp_thms))}"
        )
    else:
        ok(f"comparator.json <-> formalization.yaml exact bijection ({len(yaml_thms)} statements)")

    if ch_fq != sol_fq:
        fail(
            f"Challenge.lean vs Solution.lean public theorem mismatch: "
            f"ch-sol={sorted(ch_fq - sol_fq)}, sol-ch={sorted(sol_fq - ch_fq)}"
        )
    else:
        def _norm_unused(sig: str) -> str:
            return re.sub(r"\(\s*_([A-Za-z0-9_']+\s*:)", r"(\1", sig)

        sig_diffs = [k for k in ch_thms if _norm_unused(ch_thms[k]) != _norm_unused(sol_thms.get(k, ""))]
        if sig_diffs:
            fail(f"Signature mismatch between Challenge.lean and Solution.lean for: {sig_diffs}")
        else:
            ok(f"Challenge.lean <-> Solution.lean signature parity ({len(ch_thms)} theorems)")

    # 9. Forbidden tokens in Solution.lean
    sol_clean = strip_lean_comments(sol_text)
    found_forbidden = [tok for tok in FORBIDDEN_TOKENS if re.search(tok, sol_clean)]
    if found_forbidden:
        fail(f"Forbidden token(s) in Solution.lean: {found_forbidden}")
    else:
        ok("Solution.lean forbidden-token scan clean")

    # 10. Prose red-flag scans & README theorem coverage
    readme_text = (repo / "README.md").read_text(encoding="utf-8")
    fyaml_text = (repo / "formalization.yaml").read_text(encoding="utf-8")
    for label, txt in [
        ("Challenge.lean", ch_text),
        ("formalization.yaml", fyaml_text),
        ("README.md", readme_text),
    ]:
        for pat in UNQUALIFIED_NOVELTY_PATTERNS:
            if re.search(pat, txt, flags=re.I):
                warn(f"{label} matches unqualified novelty pattern '{pat}'")
        cycle_hits = sorted(set(HARNESS_CYCLE_TAG_RE.findall(txt)))
        if cycle_hits:
            warn(f"{label} may leak internal harness cycle tag(s): {cycle_hits}")

    missing_in_readme = [t for t in comp_thms if t not in readme_text]
    if missing_in_readme:
        warn(f"README.md does not mention theorem ID(s): {missing_in_readme}")
    else:
        ok("README.md mentions all compared theorem IDs")

    return _result()


def main() -> int:
    parser = argparse.ArgumentParser(description="Palomar Registry pre-submission gatekeeper (Palomar-only)")
    parser.add_argument("repo", type=Path, help="Path to standalone Palomar repository")
    parser.add_argument("--offline", action="store_true", help="Skip live v0.4.schema.json network fetch")
    parser.add_argument("--json", dest="json_out", type=Path, default=None, help="Optional JSON report output path")
    args = parser.parse_args()

    res = run_palomar_preflight(args.repo, validate_live_schema=not args.offline)
    for msg in res["passed"]:
        print(f"[ OK ] {msg}")
    for msg in res["warnings"]:
        print(f"[WARN] {msg}")
    for msg in res["errors"]:
        print(f"[FAIL] {msg}")
    print(f"\nSummary: {res['error_count']} error(s), {res['warning_count']} warning(s)")

    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    return int(res["exit_code"])


if __name__ == "__main__":
    raise SystemExit(main())
