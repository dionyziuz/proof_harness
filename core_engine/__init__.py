"""Proof-Harness: Autonomous Lean 4 Formal Theorem Proving Harness.

Dedicated 100% to machine-verified Lean 4 + Mathlib formal proofs with deterministic
`#print axioms` kernel auditing, autonomous campaign orchestration, subgoal caching,
diversity branching, evolutionary value discovery, and periodic tree-shaking.
"""

__version__ = "0.2.0"

from .config import PrimeMathConfig, configure_env_file, load_config
from .kernel import ExecutionResult, PersistentMathKernel
from .llm_client import TunnelThinkingClient
from .memory import CoALAMemoryManager, TurboVecUnavailableError
from .prover import MathProver
from .prover_config import ProverConfig, load_prover_config
from .prover_kernel import (
    AuditorKernel,
    ProverCompliantKernel,
    SandboxedMathKernel,
    TCSCompliantKernel,
)
from .prover_types import (
    AuditResult,
    CandidatePool,
    CandidateRecord,
    ProofResult,
    ProverSolveResult,
    ProverThresholds,
)
from .lean_runner import LeanRunResult, find_lean_binary, get_lean_version, run_lean
from .lean_prover import (
    ALLOWED_CORE_AXIOMS,
    LeanCompliantKernel,
    LeanKernel,
    LeanKernelValidationResult,
    LeanProver,
    extract_lean_declarations,
    strip_lean_comments,
    verify_lean4_kernel,
)
from .palomar_search import (
    cite_palomar_entry,
    format_palomar_attributions,
    load_palomar_attributions,
    read_palomar_lean,
    search_palomar_registry,
)
from .lean_harness_guards import (
    check_signature_drift,
    classify_lean_failure_triage,
    extract_declaration_signatures,
    extract_library_index,
    format_compact_library_toc,
    format_computational_witness_briefing,
    format_obstructions_briefing,
    load_computational_witnesses,
    load_obstructions,
    record_cycle_and_check_stall,
    register_obstruction,
    retrieve_cached_arxiv_briefing,
    save_computational_witness,
    search_library_signatures,
    snapshot_and_verify_library_signatures,
    write_library_index_markdown,
)
from .judging import (
    LeanJudgeRecord,
    extract_lean_code,
    judge_lean_proof,
    judge_proof,
)

__all__ = [
    "__version__",
    "PrimeMathConfig",
    "configure_env_file",
    "load_config",
    "PersistentMathKernel",
    "ExecutionResult",
    "TunnelThinkingClient",
    "CoALAMemoryManager",
    "TurboVecUnavailableError",
    "MathProver",
    "ProverConfig",
    "load_prover_config",
    "ProverCompliantKernel",
    "SandboxedMathKernel",
    "TCSCompliantKernel",
    "AuditorKernel",
    "ProofResult",
    "ProverSolveResult",
    "CandidatePool",
    "CandidateRecord",
    "AuditResult",
    "ProverThresholds",
    "run_lean",
    "LeanRunResult",
    "find_lean_binary",
    "get_lean_version",
    "LeanProver",
    "LeanKernel",
    "LeanCompliantKernel",
    "LeanKernelValidationResult",
    "verify_lean4_kernel",
    "ALLOWED_CORE_AXIOMS",
    "extract_lean_declarations",
    "strip_lean_comments",
    "search_palomar_registry",
    "read_palomar_lean",
    "cite_palomar_entry",
    "load_palomar_attributions",
    "format_palomar_attributions",
    "judge_lean_proof",
    "LeanJudgeRecord",
    "extract_lean_code",
    "judge_proof",
    "check_signature_drift",
    "classify_lean_failure_triage",
    "extract_declaration_signatures",
    "extract_library_index",
    "format_compact_library_toc",
    "format_computational_witness_briefing",
    "format_obstructions_briefing",
    "load_computational_witnesses",
    "load_obstructions",
    "record_cycle_and_check_stall",
    "register_obstruction",
    "retrieve_cached_arxiv_briefing",
    "save_computational_witness",
    "search_library_signatures",
    "snapshot_and_verify_library_signatures",
    "write_library_index_markdown",
]
