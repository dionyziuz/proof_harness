#!/usr/bin/env python3
"""Automated Pre-Cycle-1 Challenge & Test Lemmas Preflight Gate (AlphaProof Nexus #5).

Runs BEFORE spawning an autonomous proving tmux loop (`scripts/launch_tier.sh`) to
catch misformalized challenges or broken custom bundles in seconds rather than
wasting hours of prover cycles:

1. Resolves the task bundle directory (`work_dir/task_bundle` for custom bundles,
   or the pinned Subnet 66 tasks cache via `--task-file`).
2. If using a custom bundle, verifies `custom_bundle.json` and `manifest.json`
   exist and are valid JSON with non-empty `theorem_names`.
3. Compiles `Challenge.lean` against `/home/sysadmin/.cache/conjectures/verifier/conjectures-validator`.
4. If `TestLemmas.lean` is present (in `work_dir/` or `bundle_dir/`), checks it
   for `sorry`/`admit` and compiles it against the validator + `Challenge.lean`
   context, aborting early (exit code 1) if misformalized.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

DEFAULT_VALIDATOR_ROOT = Path("/home/sysadmin/.cache/conjectures/verifier/conjectures-validator")
DEFAULT_TASKS_ROOT = Path("/home/sysadmin/.cache/conjectures/verifier/conjectures-tasks")

_FORBIDDEN_TEST_LEMMA_RE = re.compile(r"\b(sorry|admit|sorryAx|axiom)\b")


def _strip_lean_comments(code: str) -> str:
    out = re.sub(r"/-.*?-/", " ", code, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def _restore_unlimited_as() -> None:
    try:
        import resource
        _, hard = resource.getrlimit(resource.RLIMIT_AS)
        resource.setrlimit(resource.RLIMIT_AS, (hard, hard))
    except Exception:
        pass


def resolve_bundle_dir(
    work_dir: Path,
    task_json: Optional[Path] = None,
    tasks_root: Path = DEFAULT_TASKS_ROOT,
) -> Tuple[Optional[Path], bool, Optional[str]]:
    """Resolves `(bundle_dir, is_custom_bundle, task_id)` for a campaign."""
    local_bundle = work_dir / "task_bundle"
    task_id: Optional[str] = None
    if task_json and task_json.is_file():
        try:
            tdata = json.loads(task_json.read_text(encoding="utf-8"))
            task_id = tdata.get("subnet66_task_id") or tdata.get("task_id")
        except Exception:
            task_id = None

    if local_bundle.is_dir():
        return local_bundle, True, task_id

    if task_id:
        v2_path = tasks_root / "versions" / task_id
        if (v2_path / "manifest.json").is_file():
            return v2_path, False, task_id
        for p in tasks_root.glob("pool/*/*/manifest.json"):
            try:
                m = json.loads(p.read_text(encoding="utf-8"))
                if m.get("task_id") == task_id:
                    return p.parent, False, task_id
            except Exception:
                continue

    return None, False, task_id


def check_bundle_metadata(bundle_dir: Path, is_custom_bundle: bool) -> List[str]:
    """Validates `manifest.json`, `custom_bundle.json` (for custom bundles), and `Challenge.lean`."""
    errors: List[str] = []
    manifest_file = bundle_dir / "manifest.json"
    challenge_file = bundle_dir / "Challenge.lean"

    if is_custom_bundle:
        custom_file = bundle_dir / "custom_bundle.json"
        if not custom_file.is_file():
            errors.append(
                f"Missing required custom_bundle.json in custom bundle directory: {bundle_dir}"
            )
        else:
            try:
                json.loads(custom_file.read_text(encoding="utf-8"))
            except Exception as exc:
                errors.append(f"Invalid JSON in {custom_file}: {exc}")

    if not manifest_file.is_file():
        errors.append(f"Missing manifest.json in bundle directory: {bundle_dir}")
    else:
        try:
            m = json.loads(manifest_file.read_text(encoding="utf-8"))
            thms = m.get("theorem_names")
            if not isinstance(thms, list) or not thms:
                errors.append(f"manifest.json missing non-empty `theorem_names`: {manifest_file}")
        except Exception as exc:
            errors.append(f"Invalid JSON in {manifest_file}: {exc}")

    if not challenge_file.is_file():
        errors.append(f"Missing Challenge.lean in bundle directory: {bundle_dir}")

    return errors


def compile_lean_file(
    lean_file: Path,
    validator_root: Path = DEFAULT_VALIDATOR_ROOT,
    timeout: float = 180.0,
    runner: Optional[Callable[..., subprocess.CompletedProcess]] = None,
) -> Tuple[bool, str]:
    """Compiles a Lean 4 file against the pinned `conjectures-validator` toolchain."""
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
        return False, f"Lean compilation timed out after {timeout:.0f}s for {lean_file.name}"
    except Exception as exc:
        return False, f"Failed to execute lake env lean on {lean_file.name}: {exc}"

    combined = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
    if proc.returncode != 0:
        return False, combined or f"lake env lean exited with code {proc.returncode}"
    return True, combined


def _locate_test_lemmas(work_dir: Path, bundle_dir: Path) -> Optional[Path]:
    for candidate in (work_dir / "TestLemmas.lean", bundle_dir / "TestLemmas.lean"):
        if candidate.is_file():
            return candidate
    return None


def _compile_test_lemmas(
    test_lemmas_file: Path,
    challenge_file: Path,
    validator_root: Path,
    timeout: float,
    runner: Optional[Callable[..., subprocess.CompletedProcess]] = None,
) -> Tuple[bool, str]:
    """Validates and compiles `TestLemmas.lean` (appending to Challenge.lean if no imports)."""
    raw_src = test_lemmas_file.read_text(encoding="utf-8", errors="replace")
    stripped = _strip_lean_comments(raw_src)
    if _FORBIDDEN_TEST_LEMMA_RE.search(stripped):
        return (
            False,
            f"{test_lemmas_file.name} contains forbidden `sorry`/`admit`/`axiom`; "
            "test lemmas must be 0-sorry sanity checks.",
        )

    # If TestLemmas.lean has its own `import` header, compile directly; otherwise
    # stitch it cleanly after Challenge.lean in a temp file so it tests Challenge definitions.
    has_import = bool(re.search(r"^\s*import\s+", stripped, flags=re.MULTILINE))
    if has_import:
        return compile_lean_file(
            test_lemmas_file,
            validator_root=validator_root,
            timeout=timeout,
            runner=runner,
        )

    challenge_src = challenge_file.read_text(encoding="utf-8", errors="replace")
    combined_src = (
        f"{challenge_src.rstrip()}\n\n"
        "-- === PREFLIGHT TEST LEMMAS ===\n"
        f"{raw_src}\n"
    )
    with tempfile.NamedTemporaryFile(
        mode="w",
        suffix="_TestLemmas.lean",
        encoding="utf-8",
        delete=False,
    ) as tmp:
        tmp.write(combined_src)
        tmp_path = Path(tmp.name)
    try:
        return compile_lean_file(
            tmp_path,
            validator_root=validator_root,
            timeout=timeout,
            runner=runner,
        )
    finally:
        try:
            tmp_path.unlink(missing_ok=True)
        except Exception:
            pass


def run_preflight(
    work_dir: Path,
    task_json: Optional[Path] = None,
    validator_root: Path = DEFAULT_VALIDATOR_ROOT,
    tasks_root: Path = DEFAULT_TASKS_ROOT,
    timeout: float = 180.0,
    skip_lean: bool = False,
    runner: Optional[Callable[..., subprocess.CompletedProcess]] = None,
) -> Dict[str, Any]:
    """Executes all pre-Cycle-1 challenge & test-lemma preflight checks."""
    checks: List[Dict[str, Any]] = []
    errors: List[str] = []

    if not work_dir.is_dir():
        errors.append(f"Work directory does not exist: {work_dir}")
        return {
            "ok": False,
            "bundle_dir": None,
            "is_custom_bundle": False,
            "checks": checks,
            "errors": errors,
        }

    bundle_dir, is_custom, task_id = resolve_bundle_dir(
        work_dir=work_dir,
        task_json=task_json,
        tasks_root=tasks_root,
    )
    if bundle_dir is None:
        errors.append(
            f"Could not resolve task bundle for work_dir={work_dir} (task_id={task_id})."
        )
        return {
            "ok": False,
            "bundle_dir": None,
            "is_custom_bundle": is_custom,
            "checks": checks,
            "errors": errors,
        }

    checks.append(
        {
            "name": "resolve_bundle",
            "ok": True,
            "detail": f"{bundle_dir} (custom={is_custom})",
        }
    )

    meta_errors = check_bundle_metadata(bundle_dir, is_custom_bundle=is_custom)
    checks.append(
        {
            "name": "bundle_metadata",
            "ok": len(meta_errors) == 0,
            "detail": "ok" if not meta_errors else "; ".join(meta_errors),
        }
    )
    errors.extend(meta_errors)
    if meta_errors:
        return {
            "ok": False,
            "bundle_dir": str(bundle_dir),
            "is_custom_bundle": is_custom,
            "checks": checks,
            "errors": errors,
        }

    challenge_file = bundle_dir / "Challenge.lean"
    if not skip_lean:
        ch_ok, ch_out = compile_lean_file(
            challenge_file,
            validator_root=validator_root,
            timeout=timeout,
            runner=runner,
        )
        checks.append(
            {
                "name": "compile_challenge",
                "ok": ch_ok,
                "detail": "compiled cleanly" if ch_ok else ch_out[:1000],
            }
        )
        if not ch_ok:
            errors.append(f"Challenge.lean failed to compile:\n{ch_out[:1000]}")

    test_lemmas = _locate_test_lemmas(work_dir, bundle_dir)
    if test_lemmas is not None:
        if skip_lean:
            stripped = _strip_lean_comments(test_lemmas.read_text(encoding="utf-8", errors="replace"))
            tl_ok = not bool(_FORBIDDEN_TEST_LEMMA_RE.search(stripped))
            tl_out = "static check ok (skip_lean=True)" if tl_ok else "forbidden sorry/admit/axiom in TestLemmas.lean"
        else:
            tl_ok, tl_out = _compile_test_lemmas(
                test_lemmas_file=test_lemmas,
                challenge_file=challenge_file,
                validator_root=validator_root,
                timeout=timeout,
                runner=runner,
            )
        checks.append(
            {
                "name": "test_lemmas",
                "ok": tl_ok,
                "detail": f"{test_lemmas.name}: {'passed' if tl_ok else tl_out[:1000]}",
            }
        )
        if not tl_ok:
            errors.append(f"TestLemmas.lean failed preflight:\n{tl_out[:1000]}")
    else:
        checks.append(
            {
                "name": "test_lemmas",
                "ok": True,
                "detail": "not present (skipped)",
            }
        )

    return {
        "ok": len(errors) == 0,
        "bundle_dir": str(bundle_dir),
        "is_custom_bundle": is_custom,
        "checks": checks,
        "errors": errors,
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Pre-Cycle-1 Challenge.lean & TestLemmas.lean Preflight Gate."
    )
    parser.add_argument("--work-dir", type=Path, required=True, help="Campaign work directory.")
    parser.add_argument("--task-file", type=Path, default=None, help="Optional task JSON file.")
    parser.add_argument(
        "--validator-root",
        type=Path,
        default=DEFAULT_VALIDATOR_ROOT,
        help="Path to conjectures-validator directory.",
    )
    parser.add_argument(
        "--tasks-root",
        type=Path,
        default=DEFAULT_TASKS_ROOT,
        help="Path to conjectures-tasks cache directory.",
    )
    parser.add_argument("--timeout", type=float, default=180.0, help="Lean compile timeout (seconds).")
    parser.add_argument("--json", action="store_true", default=False, help="Emit JSON report.")
    args = parser.parse_args(argv)

    result = run_preflight(
        work_dir=args.work_dir,
        task_json=args.task_file,
        validator_root=args.validator_root,
        tasks_root=args.tasks_root,
        timeout=args.timeout,
    )

    if args.json:
        print(json.dumps(result, indent=2))
    else:
        status = "PASS" if result["ok"] else "FAIL"
        print(f"[Preflight Gate: {status}] bundle={result['bundle_dir']} custom={result['is_custom_bundle']}")
        for chk in result["checks"]:
            mark = "OK" if chk["ok"] else "FAIL"
            print(f"  - [{mark}] {chk['name']}: {chk['detail']}")
        for err in result["errors"]:
            print(f"ERROR: {err}", file=sys.stderr)

    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
