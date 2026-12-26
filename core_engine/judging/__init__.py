"""Proof-Harness Judging Package (Lean 4 Formal Compiler Judge).

Provides machine-checked, deterministic Lean 4 verification with zero tolerance
for `sorry`/`admit` or unauthorized custom axioms.
"""

from __future__ import annotations

from typing import Any, Dict, Optional

from .lean_judge import (
    ALLOWED_CORE_AXIOMS,
    LeanJudgeRecord,
    LeanKernelValidationResult,
    compute_lean_audit_scores,
    detect_dummy_target_stubs,
    extract_lean_code,
    extract_lean_declarations,
    format_lean_progress_bar,
    judge_lean_proof,
    run_lean_with_optional_lake,
    strip_lean_comments,
    verify_lean4_kernel,
)


def judge_proof(
    candidate: str,
    problem_prompt: Optional[str] = None,
    timeout_seconds: float = 60.0,
    **kwargs: Any,
) -> Dict[str, Any]:
    """Deterministic Lean 4 formal proof judge.

    Args:
        candidate: Candidate Lean 4 proof string (raw Lean or markdown fenced).
        problem_prompt: Optional problem statement / context.
        timeout_seconds: Lean compiler execution timeout in seconds.
        **kwargs: Extra parameters forwarded to ``judge_lean_proof`` (e.g. ``lean_bin``).

    Returns:
        Structured verification verdict dictionary.
    """
    lean_res = judge_lean_proof(
        candidate,
        problem_statement=problem_prompt,
        timeout=timeout_seconds,
        lean_bin=kwargs.get("lean_bin"),
    )
    return {
        "mode": "lean",
        "lean": lean_res,
        "verdict": lean_res["verdict"],
        "passed": lean_res["passed"],
        "status": lean_res["status"],
    }


__all__ = [
    "ALLOWED_CORE_AXIOMS",
    "LeanJudgeRecord",
    "LeanKernelValidationResult",
    "compute_lean_audit_scores",
    "detect_dummy_target_stubs",
    "extract_lean_code",
    "extract_lean_declarations",
    "format_lean_progress_bar",
    "judge_lean_proof",
    "judge_proof",
    "run_lean_with_optional_lake",
    "strip_lean_comments",
    "verify_lean4_kernel",
]
