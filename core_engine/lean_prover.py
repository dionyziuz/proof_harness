"""lean_prover.py — Autonomous Lean 4 Formal Theorem Prover & Kernel Verification Engine.

Sits alongside `core_engine/prover.py` (`MathProver`, which generates and audits publication-grade
LaTeX proofs) as Prime Math's dedicated formal theorem prover for machine-certified Lean 4 (`.lean`)
artifacts.

Architecture:
1. Stage-0 Problem-Formulation & Axiom Purity Auditor:
   Verifies zero circular definitions, zero pre-baked conclusions, and ensures the target
   can be proved in Lean 4 with ZERO custom axioms.
2. Preloaded Lean 4 Interactive Kernel (`LeanKernel` / `LeanCompliantKernel`):
   Injects `verify_lean4_kernel`, `run_lean`, `judge_lean_proof`, and `audit_lean_semantic_depth`
   directly into the persistent Python REPL alongside `sympy` and `mpmath`.
3. Deterministic 5-Gate Lean 4 Compiler & Kernel Axiom Judge (`verify_lean4_kernel`):
   Replaces subjective LaTeX refereeing with 5 hard compiler gates:
   - Gate 1: Exact Lean 4 compilation (`returncode == 0`, 0 syntax/type errors, 0 unsolved goals).
   - Gate 2: Zero `sorry` / `admit` shortcuts and zero compiler warnings.
   - Gate 3: Automated `#print axioms <thm>` inspection across every theorem in the file,
     enforcing that ONLY standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`)
     appear. Any custom `axiom`, `constant`, `sorryAx`, or `unsafe` triggers immediate rejection.
   - Gate 4: Semantic depth & anti-tautology gate (`audit_lean_semantic_depth`).
   - Gate 5: Target theorem signature completeness check (`required_theorems`).
4. Closed-Loop Compiler Repair & Certified `.lean` Artifact Synthesis:
   Feeds exact Lean 4 compiler line numbers and goal states back into the reasoning loop until
   all 5 gates pass (`100% CERTIFIED HIT`).
"""

from __future__ import annotations

import datetime
import json
import logging
import os
import re
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple, Union

from .judging.lean_judge import (
    ALLOWED_CORE_AXIOMS,
    LeanKernelValidationResult,
    compute_lean_audit_scores,
    extract_lean_code,
    extract_lean_declarations,
    format_lean_progress_bar,
    judge_lean_proof,
    run_lean_with_optional_lake,
    strip_lean_comments,
    verify_lean4_kernel,
)
from .lean_harness_guards import (
    check_signature_drift,
    classify_lean_failure_triage,
    extract_declaration_signatures,
    format_compact_library_toc,
    format_computational_witness_briefing,
    format_obstructions_briefing,
    load_computational_witnesses,
    load_obstructions,
    register_obstruction,
    retrieve_cached_arxiv_briefing,
    save_computational_witness,
    search_library_signatures,
)
from .lean_runner import (
    LeanRunResult,
    audit_lean_semantic_depth,
    find_lean_binary,
    get_lean_version,
    run_lean,
)
from .prover import MathProver
from .prover_kernel import ProverCompliantKernel, TCSCompliantKernel
from .prover_types import AuditResult, ProofResult, ProverSolveResult, TCSSolveResult
from .palomar_search import (
    cite_palomar_entry as _cite_palomar_entry,
    format_palomar_attributions as _format_palomar_attributions,
    load_palomar_attributions as _load_palomar_attributions,
    read_palomar_lean as _read_palomar_lean,
    search_palomar_registry as _search_palomar_registry,
)
from .reference_lib import (
    format_reference_libs_briefing as _format_ref_libs_briefing,
    list_shared_packs as _list_ref_shared_packs,
    read_reference_module as _read_ref_module,
    search_reference_libraries as _search_ref_libraries,
)

logger = logging.getLogger("prime_math.lean_prover")

LEAN_PROVER_SYSTEM_PROMPT = """
================================================================================
LEAN 4 FORMAL THEOREM PROVER — ZERO-AXIOM MACHINE VERIFICATION ENGINE
================================================================================
You are the Autonomous Lean 4 Formal Theorem Prover for Prime Math.
Instead of producing subjective LaTeX prose, your objective is to produce a 100%
machine-certified Lean 4 formal proof file (`.lean`) that compiles cleanly with
ZERO errors, ZERO warnings, ZERO `sorry` shortcuts, and ZERO custom axioms.

CRITICAL LEAN 4 FORMAL VERIFICATION RULES:
1. Interactive REPL Testing First (`verify_lean4_kernel` / `run_lean`):
   - Your Python REPL kernel has `verify_lean4_kernel(lean_code, required_theorems=...)`
     and `run_lean(lean_code)` preloaded (plus `probe_lean(snippet)` when provided by a task
     wrapper). These tools genuinely run the Lean 4 compiler—NEVER claim they are mocked
     or disabled, and NEVER dismiss a proof direction in prose without testing a minimal
     10-15 line Lean compile probe first.
   - **Skeleton-First Typechecking (`probe_skeleton` when available):** For multi-lemma wiring
     proofs (combining ≥3 existing lemmas), call `probe_skeleton(skeleton_src)` on Turn 1 with
     temporary `have h_k : ... := by sorry` subgoals to lock every exact Lean type, cast, and
     argument order in seconds before filling in tactics. (`probe_skeleton` is strictly draft-only
     and never banks code; NEVER emit `sorry` in `verify_lemma`, `verify_lean4_kernel`, or your
     final ```lean ... ``` block!)
   - Work bottom-up: prove and compile tricky helper lemmas individually inside ```python ... ```
     blocks, then test the complete assembled file before outputting your final candidate:
     ```python
     lean_src = r'''
     ...
     '''
     res = verify_lean4_kernel(lean_src)
     print("PASSED:", res.passed, "STATUS:", res.status)
     print("THEOREMS:", res.theorems_found)
     print("AXIOMS:", res.axiom_report)
     if not res.passed:
         print("ISSUES:", res.issues_summary)
         print("COMPILER OUTPUT:\\n", res.compiler_output[:2500])
     ```
   - Fix every compiler error, type mismatch, or unused-variable warning inside the REPL
     BEFORE outputting your final candidate proof!

2. Environment, Imports & Wrapper Precedence (Non-Conflicting):
   - Always follow the active task specification's import and wrapper rules FIRST:
     • If the task uses an external validator wrapper or explicitly forbids `import`,
       `prelude`, `module`, or wrapper `namespace` declarations, emit declarations ONLY
       (no `import` lines) and make the code 100% self-contained against the provided imports.
     • Otherwise (for standalone Lean 4 files), begin with `import Std` or the exact imports
       requested by the task.

3. Strict Purity, Completeness & Namespace Hygiene:
   - NEVER use `sorry`, `admit`, `sorryAx`, `axiom`, `axioms`, `constant`, `constants`,
     `unsafe`, `extern`, or `partial`.
   - Every theorem must pass `#print axioms <thm>` using ONLY standard Lean 4 core axioms
     (`propext`, `Classical.choice`, `Quot.sound`, or no axioms).
   - NEVER emit `...` ellipses, dummy placeholders (`def foo`), or bare prototype
     signatures without bodies: every `def` / `lemma` / `theorem` must immediately carry
     its complete `:= ...` or `:= by ...` definition/proof.
   - NEVER open library namespaces (e.g., `namespace Nat.Prime`, `namespace ZMod`) or
     declare dotted library names that shadow or collide with existing declarations; give
     custom helpers clean problem-specific prefixes.
   - Prefix intentionally unused hypothesis binders with `_` (e.g., `(_hS : S > 0)`),
     because Lean compiler warnings are treated as validation failures.
   - **Asymptotic & Hypothesis Satisfiability Gate (Zero Vacuous `False → Q` Lemmas):**
     Before formalizing any lemma with parameter bounds/inequalities, verify in Python on
     actual concrete target parameters that ALL hypotheses hold simultaneously — NEVER bank
     a vacuous implication whose hypotheses contradict the actual target schedule.

4. Clean Tactics, Arithmetic & Anti-Loop Discipline:
   - Discharge `Nat`/`Int` linear, divisibility, and parity bounds directly with `omega`,
     `nlinarith`, or `Nat.div_mul_cancel`—NEVER emit repetitive primed-variable unrolling
     chains (`have h' ...`, `have h'' ...`) or brute-force hand arithmetic tables.
   - Use `decide` ONLY on small, finite, computable bounds (chunk bounded ranges if needed
     so `maxRecDepth` or timeouts are avoided).
   - Ensure required type coercions and typeclass instances (e.g., `(q : ZMod p)`,
     `haveI : Fact p.Prime := ⟨hp⟩`) are explicit where needed.

5. How to Output Your Final Candidate Proof:
   - Once `verify_lean4_kernel(lean_src).passed` is `True` in the Python REPL (or on your
     final turn after repairing diagnostics), output your complete, self-contained Lean 4
     source inside a single ```lean ... ``` code block containing all required theorems.
   - Passing the 5-Gate Lean 4 compiler + `#print axioms` audit is a 100% deterministic Certified Hit!

6. Palomar Registry Lean 4 Search & Mandatory Attribution:
   - You have live read access to the public Palomar Registry (`search_palomar_registry`,
     `read_palomar_lean`, `cite_palomar_entry`, `list_palomar_attributions`) covering thousands
     of machine-checked Lean 4 formalizations across all mathematical domains.
   - Every `read_palomar_lean` call automatically logs provenance and SPDX license metadata to
     `palomar_attributions.json` in the active work directory.
   - If you adapt a helper lemma or proof pattern from a permissive-licensed (MIT/Apache-2.0/BSD/CC0)
     Palomar entry, call `cite_palomar_entry(palomar_id, usage="adapted_lemma", notes="...")` and
     add a brief `/- Adapted from PALOMAR-... (Author, License) -/` comment above it.
   - NEVER copy code verbatim from copyleft (`GPL`/`AGPL`/`LGPL`) or unknown-license entries;
     use them only for high-level mathematical ideas and cite them cleanly.
"""

LEAN_STAGE0_AUDITOR_PROMPT = """You are the Stage-0 Formal Problem-Formulation & Axiom Purity Auditor.
Before the Lean 4 Formal Prover executes, audit the PROBLEM STATEMENT and CONTEXT to verify:
1. No Made-Up Circular Definitions (`no_made_up_definitions`):
   - Definitions and structures are mathematically sound and standard.
2. Zero Custom Axioms Required (`zero_custom_axioms_required`):
   - All target theorems are either unconditional mathematical truths OR explicitly formulated
     as pure implication theorems `(h : Hypothesis) -> Conclusion` that require zero global `axiom` declarations.
3. Conclusion Not Pre-Baked (`conclusion_not_pre_baked`):
   - The problem requires genuine formal definitions and non-trivial proofs (not `0 = 0`).
4. Well-Posed Lean 4 Specification (`lean_formalizable_specification`):
   - Target theorem names, types, and mathematical claims are well-specified for Lean 4 formalization.

Output ONLY a single valid JSON object:
{
  "no_made_up_definitions": true/false,
  "zero_custom_axioms_required": true/false,
  "conclusion_not_pre_baked": true/false,
  "lean_formalizable_specification": true/false,
  "verdict": "VALID" or "REJECT",
  "issues": "none" or detailed explanation
}
"""

LEAN_SYNTHESIS_SCRIBE_PROMPT = """You are the Lean 4 Formal Verification Scribe.
Given the Target Specification, current Lean 4 code with 1-indexed line numbers, and exact compiler/policy diagnostics,
repair all errors while preserving every already-verified helper declaration verbatim.

OUTPUT MODES (CHOOSE THE BEST ONE):
1. **SURGICAL PATCH MODE (PREFERRED whenever ≥1 helper lemma already compiles or errors are localized):**
   Output one or more exact search-and-replace blocks (fastest, zero truncation risk, never breaks green lemmas):
   <<<SEARCH
   exact contiguous lines copied verbatim from current Lean code (without line-number prefixes)
   ===
   exact replacement lines
   >>>REPLACE
2. **FULL FILE MODE (use ONLY if rewriting most of the file from scratch):**
   Output a complete, self-contained, compilable Lean 4 source file enclosed in a single ```lean ... ``` code block.

STRICT RULES:
1. Obey the exact import and wrapper rules in TARGET SPECIFICATION:
   - If the target forbids `import` / `namespace` (wrapper-managed file), emit declarations ONLY.
   - Otherwise, begin standalone files with `import Std` or the exact instructed import(s).
2. Preserve all already-verified helper declarations verbatim unless they cause a compiler or
   policy error, and include every required `def` / `lemma` / `theorem` in full.
3. NEVER use `sorry`, `admit`, `sorryAx`, `axiom`, `constant`, `unsafe`, `extern`, `partial`,
   `...` ellipses, dummy `foo` stubs, or bodyless prototype signatures.
4. Respect namespace hygiene (never open/shadow library namespaces) and prefix unused binders
   with `_` (e.g. `_h`) to eliminate warnings.
5. Fix the exact root errors instead of repeating failed tactic patterns; discharge `Nat`/`Int`
   arithmetic cleanly with `omega` / `nlinarith` rather than primed-variable (`h'''`) loops.
6. Output ONLY `<<<SEARCH ... === ... >>>REPLACE` patch blocks OR a single ```lean ... ``` code block.
"""


WIRING_MODE_ADDENDUM = """
================================================================================
ACTIVE EXECUTION MODE: CLOSING WIRING (GLUE-ONLY, SKELETON-FIRST WORKFLOW)
================================================================================
All required mathematical bricks are ALREADY verified in `Verified_Library.lean`
(their exact untruncated signatures are auto-injected above). Your SOLE mission
this cycle is to **wire those existing lemmas together** into the target bridge
theorem with `0 sorry` and `0 errors`.

MANDATORY 3-STAGE WIRING PROTOCOL:
1. **TURN 1 — SKELETON TYPECHECK (`probe_skeleton`):**
   - Do NOT invent new abstract definitions, wrappers, or alternative theorems.
   - Immediately call `probe_skeleton(skeleton_src)` with the EXACT target bridge
     declaration and 3–6 named intermediate steps (`have h1 : ... := by sorry`, ...,
     `have hk : ... := by sorry`) plus the final assembly step.
   - Fix EVERY type mismatch, implicit argument, and `ℕ`/`ℝ`/`ℂ` cast in the skeleton
     until `probe_skeleton` reports `typechecked: True` (takes ~3 seconds per check!).
2. **TURNS 2–4 — DISCHARGE EACH `have` ONE BY ONE:**
   - Replace each `sorry` step one at a time (using `probe_skeleton` to verify each
     step compiles cleanly without breaking later steps, or factoring a tricky step
     into a small `0 sorry` helper banked via `verify_lemma(...)`).
3. **BY TURN 5 — EMIT `Main.lean` FOR SURGICAL-PATCH REPAIR:**
   - Emit your complete `0 sorry` ```lean ... ``` block NO LATER than Turn 5 (never
     burn all turns inside `probe_lean` and leave `Main.lean` empty!) so the 6-attempt
     surgical-patch repair loop can close any remaining 1-line tactic/coercion errors
     in a single cycle.
""".strip()


class LeanCompliantKernel(ProverCompliantKernel):
    """Persistent Python REPL Kernel preloaded with `verify_lean4_kernel`, `verify_lemma`,
    `lean_tactic_help`, `run_lean`, `judge_lean_proof`, `sympy`, and `mpmath` so `LeanProver`
    can compile and debug Lean 4 code interactively on every turn.
    """

    def __init__(
        self,
        *args: Any,
        required_theorems: Optional[List[str]] = None,
        lake_dir: Optional[Path] = None,
        allow_palomar: Optional[bool] = None,
        **kwargs: Any,
    ) -> None:
        self.required_theorems: List[str] = list(required_theorems or [])
        self.lake_dir: Optional[Path] = lake_dir
        self.allow_palomar: Optional[bool] = allow_palomar
        self.last_verified_lean_result: Optional[LeanKernelValidationResult] = None
        self.verified_helper_lemmas: Dict[str, str] = {}
        super().__init__(*args, **kwargs)
        self._inject_lean_tools()

    def reset(self) -> None:
        super().reset()
        self.verified_helper_lemmas = {}
        self._inject_lean_tools()

    def _inject_lean_tools(self) -> None:
        def _repl_verify_lean4_kernel(
            code: str,
            required_theorems: Optional[List[str]] = None,
            timeout: float = 90.0,
        ) -> LeanKernelValidationResult:
            reqs = required_theorems if required_theorems is not None else self.required_theorems
            res = verify_lean4_kernel(
                code,
                required_theorems=reqs,
                timeout=timeout,
                lake_dir=self.lake_dir,
            )
            if res.passed:
                self.last_verified_lean_result = res
            return res

        def _repl_verify_lemma(lemma_code: str, timeout: float = 90.0) -> Dict[str, Any]:
            """Compiles a standalone helper lemma/theorem/def without requiring `target`,
            verifying 0 errors and 0 sorry, and banks it into `verified_helper_lemmas`.
            """
            res = verify_lean4_kernel(
                lemma_code,
                required_theorems=[],
                timeout=timeout,
                lake_dir=self.lake_dir,
                require_imports_or_structures=False,
            )
            if res.passed and res.verified_theorems:
                for thm_name in res.verified_theorems:
                    if thm_name != "target":
                        self.verified_helper_lemmas[thm_name] = lemma_code.strip()
            return {
                "passed": res.passed,
                "status": res.status,
                "verified_theorems": res.verified_theorems,
                "banked_helpers": list(self.verified_helper_lemmas.keys()),
                "issues": res.issues_summary,
                "compiler_output": res.compiler_output[:1500],
                "tactic_hints": diagnose_lean_compiler_traps(res.compiler_output),
                "regulator_triage": classify_lean_failure_triage(
                    res.compiler_output, res.status, res.verified_theorems
                ),
            }

        def _active_preload_lib() -> Optional[Path]:
            env_lib = (
                os.environ.get("CONJECTURES_PRELOAD_LIB", "").strip()
                or os.environ.get("ERDOS985_PRELOAD_LIB", "").strip()
            )
            if env_lib and Path(env_lib).is_file():
                return Path(env_lib).resolve()
            if self.lake_dir and (self.lake_dir / "Verified_Library.lean").is_file():
                return (self.lake_dir / "Verified_Library.lean").resolve()
            return None

        def _active_work_dir() -> Path:
            lib_p = _active_preload_lib()
            if lib_p is not None:
                return lib_p.parent
            env_wd = os.environ.get("CONJECTURES_WORK_DIR", "").strip()
            if env_wd and Path(env_wd).is_dir():
                return Path(env_wd).resolve()
            if self.lake_dir and self.lake_dir.is_dir():
                return self.lake_dir.resolve()
            return Path.cwd()

        def _repl_search_verified_library(query: str = "", limit: int = 25) -> str:
            return search_library_signatures(_active_preload_lib(), query=query, limit=limit)

        def _repl_search_reference_library(
            query: str = "", mode: str = "hybrid", limit: int = 12
        ) -> str:
            return _search_ref_libraries(
                query=query,
                work_dir=_active_work_dir(),
                mode=mode,
                limit=limit,
            )

        def _repl_list_shared_packs() -> List[Dict[str, Any]]:
            return _list_ref_shared_packs(work_dir=_active_work_dir())

        def _repl_read_reference_module(
            module: str, library: str = "", start_line: int = 1, max_lines: int = 160
        ) -> str:
            return _read_ref_module(
                module=module,
                library=library,
                start_line=start_line,
                max_lines=max_lines,
                work_dir=_active_work_dir(),
            )

        def _palomar_allowed() -> bool:
            if self.allow_palomar is not None:
                return bool(self.allow_palomar)
            return True

        def _repl_search_palomar_registry(
            query: str,
            arxiv: str = "",
            msc: str = "",
            trust: str = "high",
            limit: int = 10,
        ) -> str:
            if not _palomar_allowed():
                return "[Palomar Search disabled for this kernel (allow_palomar=False)]"
            return _search_palomar_registry(
                query=query,
                arxiv=arxiv,
                msc=msc,
                trust=trust,
                limit=limit,
                work_dir=_active_work_dir(),
            )

        def _repl_read_palomar_lean(
            palomar_id: str,
            file: str = "Challenge",
            start_line: int = 1,
            max_lines: int = 140,
            usage: str = "technique_inspiration",
            notes: str = "",
        ) -> str:
            if not _palomar_allowed():
                return "[Palomar Search disabled for this kernel (allow_palomar=False)]"
            return _read_palomar_lean(
                palomar_id=palomar_id,
                file=file,
                start_line=start_line,
                max_lines=max_lines,
                work_dir=_active_work_dir(),
                usage=usage,
                notes=notes,
            )

        def _repl_cite_palomar_entry(
            palomar_id: str,
            usage: str = "adapted_lemma",
            notes: str = "",
        ) -> Dict[str, Any]:
            if not _palomar_allowed():
                return {"error": "Palomar Search disabled for this kernel (allow_palomar=False)"}
            return _cite_palomar_entry(
                palomar_id=palomar_id,
                usage=usage,
                notes=notes,
                work_dir=_active_work_dir(),
            )

        def _repl_list_palomar_attributions() -> List[Dict[str, Any]]:
            return _load_palomar_attributions(_active_work_dir())

        def _repl_format_palomar_attributions(fmt: str = "all") -> str:
            return _format_palomar_attributions(_active_work_dir(), fmt=fmt)

        def _repl_register_obstruction(
            dead_route: str, witness_or_no_go: str, banned_pattern: str = ""
        ) -> Dict[str, Any]:
            return register_obstruction(
                _active_work_dir(),
                dead_route=dead_route,
                witness_or_no_go=witness_or_no_go,
                banned_pattern=banned_pattern,
            )

        def _repl_list_obstructions() -> List[Dict[str, Any]]:
            return load_obstructions(_active_work_dir())

        def _repl_save_computational_witness(
            key: str, summary: str, data: Any = None
        ) -> Dict[str, Any]:
            return save_computational_witness(_active_work_dir(), key=key, summary=summary, data=data)

        def _repl_load_computational_witnesses() -> Dict[str, Any]:
            return load_computational_witnesses(_active_work_dir())

        def _repl_check_signature_guard(candidate_code: str) -> Dict[str, Any]:
            lib_p = _active_preload_lib()
            base_sigs = (
                extract_declaration_signatures(lib_p.read_text(encoding="utf-8", errors="replace"))
                if (lib_p and lib_p.is_file())
                else {}
            )
            ok, drifts = check_signature_drift(candidate_code, base_sigs)
            return {"ok": ok, "drifts": drifts, "guarded_count": len(base_sigs)}

        tools = {
            "run_lean": run_lean,
            "judge_lean_proof": judge_lean_proof,
            "audit_lean_semantic_depth": audit_lean_semantic_depth,
            "verify_lean4_kernel": _repl_verify_lean4_kernel,
            "verify_lemma": _repl_verify_lemma,
            "lean_tactic_help": diagnose_lean_compiler_traps,
            "classify_lean_failure_triage": classify_lean_failure_triage,
            "search_verified_library": _repl_search_verified_library,
            "search_reference_library": _repl_search_reference_library,
            "read_reference_module": _repl_read_reference_module,
            "search_palomar_registry": _repl_search_palomar_registry,
            "read_palomar_lean": _repl_read_palomar_lean,
            "cite_palomar_entry": _repl_cite_palomar_entry,
            "list_palomar_attributions": _repl_list_palomar_attributions,
            "format_palomar_attributions": _repl_format_palomar_attributions,
            "list_shared_packs": _repl_list_shared_packs,
            "register_obstruction": _repl_register_obstruction,
            "list_obstructions": _repl_list_obstructions,
            "save_computational_witness": _repl_save_computational_witness,
            "load_computational_witnesses": _repl_load_computational_witnesses,
            "check_signature_guard": _repl_check_signature_guard,
            "extract_lean_declarations": extract_lean_declarations,
            "ALLOWED_CORE_AXIOMS": ALLOWED_CORE_AXIOMS,
            "REQUIRED_THEOREMS": list(self.required_theorems),
        }
        for name, obj in tools.items():
            self.namespace[name] = obj


def diagnose_lean_compiler_traps(compiler_output: str) -> str:
    """Deterministic Lean 4 / Mathlib error-to-idiom helper for common model failure modes."""
    if not compiler_output:
        return ""
    out = compiler_output
    hints: List[str] = []
    if "has already been declared" in out:
        hints.append(
            "• DUPLICATE DECLARATION: A lemma/theorem name is already in `Verified_Library.lean` or declared twice. "
            "Remove the duplicate declaration and call the preloaded lemma directly (or rename with a fresh cycle prefix)."
        )
    if "sup_eq_zero" in out or "Finset.sup" in out:
        hints.append(
            "• FINSET.SUP ON NAT: For `ℕ`, `0` is `⊥` (`Nat.bot_eq_zero`), so `@Finset.sup_eq_zero` often fails to unify. "
            "Use `apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro x hx` instead."
        )
    if "Tactic `rewrite` failed" in out or "Tactic `rw` failed" in out:
        hints.append(
            "• REWRITE FAILED: The target pattern is under binders (`fun i => ...` or `Finset.sum`) or syntactically differs. "
            "Use `simp_rw [...]`, `congr; ext i`, or prove an intermediate `have h_eq : ... := by ...` first."
        )
    if "linarith failed to find a contradiction" in out:
        hints.append(
            "• LINARITH FAILED: `linarith` is linear-only and cannot prove `A ≤ B` from `0 ≤ A` and `0 ≤ B` alone, nor handle nonlinear products/powers. "
            "Feed explicit bounding hypotheses (`have h : ...`) or use `nlinarith` / `gcongr` / `positivity`."
        )
    if "typeclass instance problem is stuck" in out:
        hints.append(
            "• STUCK TYPECLASS INSTANCE: Provide explicit type annotations (e.g. `(d : ℝ)`, `(Finset.univ : Finset (Fin n))`) "
            "or introduce needed instances (`haveI : Fact p.Prime := ⟨hp⟩`, `classical`)."
        )
    if "Tactic `introN` failed" in out:
        hints.append(
            "• INTRON FAILED: The goal's definition is not unfolded yet. Run `unfold <DefName>` or `dsimp [<DefName>]` before `intro`."
        )
    if "unsolved goals" in out:
        hints.append(
            "• UNSOLVED GOALS: A branch or tactic (`simp`, `cases`, `refine`) left residual goals. "
            "Check the exact goal state in `Compiler Output` and close every branch explicitly."
        )
    return "\n".join(hints)


_SURGICAL_PATCH_RE = re.compile(
    r"<<<SEARCH[ \t]*\r?\n(.*?)\r?\n===[ \t]*\r?\n(.*?)\r?\n>>>REPLACE",
    re.DOTALL,
)

_TOP_DECL_SPLIT_RE = re.compile(
    r"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_']*)\b",
    re.MULTILINE,
)


def apply_lean_surgical_patches(
    original_code: str,
    response_text: str,
) -> Tuple[Optional[str], List[str]]:
    """Applies one or more `<<<SEARCH ... === ... >>>REPLACE` surgical patches to `original_code`.

    Returns `(patched_code, notes)` when at least one patch matched, or `(None, notes)` so
    the caller can fall back cleanly to full-file ```lean``` extraction.
    """
    if not original_code or not response_text:
        return None, []
    matches = list(_SURGICAL_PATCH_RE.finditer(response_text))
    if not matches:
        return None, []

    updated = original_code
    notes: List[str] = []
    applied = 0

    for idx, m in enumerate(matches, 1):
        search_txt = m.group(1)
        replace_txt = m.group(2)
        if not search_txt.strip():
            notes.append(f"patch#{idx}: skipped empty SEARCH block")
            continue

        # 1. Exact substring match
        if search_txt in updated:
            updated = updated.replace(search_txt, replace_txt, 1)
            applied += 1
            notes.append(f"patch#{idx}: exact match applied ({len(search_txt.splitlines())}L -> {len(replace_txt.splitlines())}L)")
            continue

        # 2. Trailing-whitespace-tolerant line-slice match
        src_lines = updated.splitlines()
        needle_lines = [ln.rstrip() for ln in search_txt.splitlines()]
        n_len = len(needle_lines)
        matched_pos = -1
        for i in range(0, len(src_lines) - n_len + 1):
            if [src_lines[i + j].rstrip() for j in range(n_len)] == needle_lines:
                matched_pos = i
                break
        if matched_pos >= 0:
            repl_lines = replace_txt.splitlines()
            src_lines = src_lines[:matched_pos] + repl_lines + src_lines[matched_pos + n_len :]
            updated = "\n".join(src_lines)
            applied += 1
            notes.append(
                f"patch#{idx}: whitespace-tolerant match applied at L{matched_pos + 1} "
                f"({n_len}L -> {len(repl_lines)}L)"
            )
        else:
            notes.append(f"patch#{idx}: SEARCH block not found")

    if applied == 0:
        return None, notes
    return updated.strip(), notes


def _split_top_level_decls(code: str) -> List[Tuple[str, str]]:
    """Splits Lean 4 source into ordered `(decl_name, decl_block)` pairs."""
    if not code:
        return []
    starts = [(m.start(), m.group(1)) for m in _TOP_DECL_SPLIT_RE.finditer(code)]
    if not starts:
        return []
    out: List[Tuple[str, str]] = []
    for i, (pos, name) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else len(code)
        out.append((name, code[pos:end].strip()))
    return out


def preserve_verified_declarations(
    prev_code: str,
    new_code: str,
    verified_names: List[str],
    error_text: str = "",
) -> Tuple[str, List[str]]:
    """Prevents full-file repair rewrites from accidentally deleting already-green helper lemmas.

    Any declaration in `verified_names` (other than `target` or symbols flagged as duplicate/errored)
    that was present in `prev_code` and dropped in `new_code` is automatically restored above `new_code`.
    """
    if not prev_code or not new_code or not verified_names:
        return new_code, []
    prev_decls = _split_top_level_decls(prev_code)
    new_decls = _split_top_level_decls(new_code)
    new_name_set = {n for n, _ in new_decls}
    vset = set(verified_names) - {"target"}

    # Skip restoring any symbol explicitly complained about as duplicate in compiler output
    dup_names = set(re.findall(r"'([^']+)'\s+has already been declared", error_text or ""))
    dup_short = {d.rsplit(".", 1)[-1] for d in dup_names}

    restored_blocks: List[str] = []
    restored_names: List[str] = []
    for name, block in prev_decls:
        if name in vset and name not in new_name_set and name not in dup_short:
            restored_blocks.append(block)
            restored_names.append(name)

    if not restored_blocks:
        return new_code, []
    merged = "\n\n".join(restored_blocks) + "\n\n" + new_code.strip()
    return merged.strip(), restored_names


# Concise alias
LeanKernel = LeanCompliantKernel


class LeanProver(MathProver):
    """Autonomous Lean 4 Formal Theorem Prover and Kernel Verification Engine.

    Replaces subjective LaTeX refereeing and LaTeX typesetting with deterministic
    Lean 4 compilation, `#print axioms` kernel verification, and closed-loop compiler repair.
    Passing the 5-Gate Lean 4 engine check (`verify_lean4_kernel`) yields a 100% certified hit.
    """

    def __init__(
        self,
        *args: Any,
        required_theorems: Optional[List[str]] = None,
        lake_dir: Optional[Path] = None,
        max_compiler_repair_attempts: int = 5,
        escalation_client: Optional[Any] = None,
        **kwargs: Any,
    ) -> None:
        self.required_theorems: List[str] = list(required_theorems or [])
        self.lake_dir: Optional[Path] = lake_dir
        self.max_compiler_repair_attempts: int = max_compiler_repair_attempts
        self.escalation_client: Optional[Any] = escalation_client
        self.last_problem_audit_result: Optional[Dict[str, Any]] = None
        self.last_lean_validation: Optional[LeanKernelValidationResult] = None
        self.best_lean_validation: Optional[LeanKernelValidationResult] = None

        if "kernel" not in kwargs or kwargs["kernel"] is None:
            kwargs["kernel"] = LeanCompliantKernel(
                required_theorems=self.required_theorems,
                lake_dir=self.lake_dir,
            )
        elif isinstance(kwargs["kernel"], LeanCompliantKernel):
            kwargs["kernel"].required_theorems = list(self.required_theorems)
            kwargs["kernel"].lake_dir = self.lake_dir

        super().__init__(*args, **kwargs)

    def _get_base_prover_system_prompt(self) -> str:
        return LEAN_PROVER_SYSTEM_PROMPT

    def _get_repair_scribe_system_prompt(self) -> str:
        return LEAN_SYNTHESIS_SCRIBE_PROMPT

    def audit_problem_statement(self, task_prompt: str) -> Dict[str, Any]:
        """Stage-0 Formal Problem-Formulation & Axiom Purity Auditor."""
        self._log_write(
            "[Stage-0 Lean Problem-Statement Auditor]: Auditing target specification & axiom purity...\n"
        )
        try:
            resp = self.client.complete(
                [
                    {"role": "system", "content": LEAN_STAGE0_AUDITOR_PROMPT},
                    {
                        "role": "user",
                        "content": f"Audit this Lean 4 Task Specification:\n\n{task_prompt}",
                    },
                ],
                temperature=0.1,
                max_tokens=4096,
                enable_thinking=True,
                thinking_budget_tokens=2048,
                timeout_seconds=180.0,
            )
            content = (resp.content or "").strip()
            self._log_write(f"\n[Stage-0 Lean Problem Auditor Output]:\n{content}\n")
            parsed = self._parse_audit_json(content) or {}
            gates = (
                "no_made_up_definitions",
                "zero_custom_axioms_required",
                "conclusion_not_pre_baked",
                "lean_formalizable_specification",
            )
            failed = [g for g in gates if parsed.get(g) is False]
            verdict = (
                "REJECT"
                if (failed or str(parsed.get("verdict", "")).upper() == "REJECT")
                else "VALID"
            )
            parsed["verdict"] = verdict
            if failed and parsed.get("issues") in (None, "", "none"):
                parsed["issues"] = f"Failed Stage-0 formal specification gates: {failed}"
            self.last_problem_audit_result = parsed
            return parsed
        except Exception as exc:
            self._log_write(f"[Stage-0 Lean Problem Auditor Warning]: {exc}\n")
            res = {"verdict": "VALID", "issues": f"Stage-0 LLM audit skipped: {exc}"}
            self.last_problem_audit_result = res
            return res

    def validate_lean_candidate(self, candidate_text: str) -> LeanKernelValidationResult:
        """Runs the deterministic 5-gate Lean 4 compiler & `#print axioms` validator."""
        if isinstance(self.kernel, LeanCompliantKernel) and self.kernel.verified_helper_lemmas:
            existing_thms, existing_defs = extract_lean_declarations(candidate_text)
            existing_names = set(existing_thms) | set(existing_defs)
            missing_helpers = [
                code
                for name, code in self.kernel.verified_helper_lemmas.items()
                if name not in existing_names
            ]
            if missing_helpers and candidate_text.strip():
                candidate_text = "\n\n".join(missing_helpers) + "\n\n" + candidate_text

        val_res = verify_lean4_kernel(
            candidate_text,
            required_theorems=self.required_theorems,
            lake_dir=self.lake_dir,
            require_imports_or_structures=True,
        )
        if not val_res.passed and isinstance(self.kernel, LeanCompliantKernel):
            k_res = self.kernel.last_verified_lean_result
            if k_res is not None and k_res.passed:
                self._log_write(
                    "[LeanProver Kernel Recovery]: Recovered 100% certified Lean 4 proof directly from REPL kernel state.\n"
                )
                val_res = k_res

        self.last_lean_validation = val_res
        return val_res

    def _audit_proof_draft(self, task_prompt: str, proof_text: str) -> AuditResult:
        """Overrides subjective LaTeX LLM refereeing with 100% deterministic Lean 4 compiler validation
        and continuous multi-dimensional progress scoring.
        """
        val_res = self.validate_lean_candidate(proof_text)
        bar = format_lean_progress_bar(val_res.validity_score)
        self._log_write(
            f"\n[Deterministic Lean 4 Kernel Judge]: status={val_res.status}, passed={val_res.passed}, "
            f"theorems={val_res.theorems_found}, verified={val_res.verified_theorems}, "
            f"time={val_res.execution_time:.2f}s\n"
            f"[Audit Scores]: Validity={bar} | CompilerHealth={val_res.compiler_health_score:.2f} | "
            f"Rigor={val_res.rigor_score:.2f} | Completeness={val_res.completeness_score:.2f} | "
            f"BoundaryCases={val_res.boundary_cases_score:.2f}\n"
        )
        if val_res.axiom_report:
            self._log_write(f"[Kernel #print axioms Audit]: {json.dumps(val_res.axiom_report)}\n")

        if val_res.passed:
            self._log_write("[Deterministic Lean 4 Kernel Judge]: 100% CERTIFIED HIT!\n")
            return AuditResult(
                verdict="VALID",
                issues="none",
                validity=1.0,
                rigor=1.0,
                completeness=1.0,
                boundary_cases=1.0,
            )

        self._log_write(f"[Deterministic Lean 4 Kernel Judge REJECT]: {val_res.issues_summary}\n")
        trap_hints = diagnose_lean_compiler_traps(val_res.compiler_output)
        hints_block = f"• Targeted Tactic Remediation Hints:\n{trap_hints}\n" if trap_hints else ""
        detailed_feedback = (
            f"[LEAN 4 COMPILER & AXIOM AUDIT FAILED ({val_res.status})]:\n"
            f"• Validity Progress: {bar} (CompilerHealth={val_res.compiler_health_score:.2f}, "
            f"Rigor={val_res.rigor_score:.2f}, Completeness={val_res.completeness_score:.2f})\n"
            f"• Verified Theorems So Far: {val_res.verified_theorems}\n"
            f"• Issues: {val_res.issues_summary}\n"
            f"{hints_block}"
            f"• Compiler Output:\n{val_res.compiler_output[:2500]}\n"
            f"Action Required: Fix the exact Lean 4 compiler errors/warnings in `verify_lean4_kernel` "
            f"(or test individual helper lemmas via `verify_lemma(lemma_src)`) until `res.passed == True`."
        )
        return AuditResult(
            verdict="REJECT",
            issues=detailed_feedback,
            validity=val_res.validity_score,
            rigor=val_res.rigor_score,
            completeness=val_res.completeness_score,
            boundary_cases=val_res.boundary_cases_score,
        )

    @staticmethod
    def _candidate_rank(v: LeanKernelValidationResult) -> Tuple[bool, bool, int, float, float]:
        no_dup = not any("has already been declared" in e for e in v.compiler_errors)
        return (v.passed, no_dup, len(v.verified_theorems), v.completeness_score, v.validity_score)

    def _update_best_validation(
        self,
        candidate: LeanKernelValidationResult,
        on_step: Optional[Callable[[str, Any], None]] = None,
    ) -> LeanKernelValidationResult:
        if (
            self.best_lean_validation is None
            or self._candidate_rank(candidate) >= self._candidate_rank(self.best_lean_validation)
        ):
            self.best_lean_validation = candidate
            if on_step and candidate.lean_code.strip():
                on_step("best_updated", candidate)
        return self.best_lean_validation

    def _repair_lean_code_loop(
        self,
        task_prompt: str,
        initial_code: str,
        val_res: LeanKernelValidationResult,
        deadline: Optional[float] = None,
        on_step: Optional[Callable[[str, Any], None]] = None,
    ) -> LeanKernelValidationResult:
        """Closed-loop Lean 4 compiler repair: sends exact Lean 4 compiler errors and line numbers
        to the thinking model to repair syntax/tactic errors until `verify_lean4_kernel` passes.
        """
        current_code = initial_code
        current_val = val_res
        best_repair_val = val_res
        self._update_best_validation(val_res, on_step=on_step)

        for attempt in range(1, self.max_compiler_repair_attempts + 1):
            if current_val.passed:
                return current_val
            if deadline is not None:
                remaining = deadline - time.perf_counter()
                if remaining < 30.0:
                    self._log_write(
                        f"\n[Lean 4 Compiler Repair Loop Stopped]: Only {remaining:.1f}s remaining in cycle budget.\n"
                    )
                    break
                call_timeout = min(240.0, max(30.0, remaining))
            else:
                call_timeout = 240.0

            bar = format_lean_progress_bar(current_val.validity_score)
            error_count = len(current_val.compiler_errors)
            is_final_attempt = (attempt == self.max_compiler_repair_attempts)
            use_escalation = (
                self.escalation_client is not None
                and is_final_attempt
                and self.max_compiler_repair_attempts >= 2
                and 1 <= error_count <= 10
            )
            active_client = self.escalation_client if use_escalation else self.client
            self._log_write(
                f"\n[Lean 4 Compiler Repair Loop — Attempt {attempt}/{self.max_compiler_repair_attempts}]: "
                f"status={current_val.status}, errors={error_count}, "
                f"warnings={len(current_val.compiler_warnings)}, validity={bar}\n"
            )
            if use_escalation:
                esc_model = getattr(
                    getattr(self.escalation_client, "config", None), "model", "escalation-model"
                )
                self._log_write(
                    f"[Escalation Repair]: Routing final repair attempt to {esc_model} "
                    f"({error_count} localized errors)...\n"
                )
            elif self.escalation_client is not None and is_final_attempt:
                self._log_write(
                    f"[Escalation Repair]: Skipped (error_count={error_count}, "
                    f"attempts={self.max_compiler_repair_attempts}); using primary prover.\n"
                )
            numbered_code = "\n".join(
                f"{idx + 1:4d}: {line}" for idx, line in enumerate(current_code.splitlines())
            )
            trap_hints = diagnose_lean_compiler_traps(current_val.compiler_output)
            triage_note = classify_lean_failure_triage(
                current_val.compiler_output, current_val.status, current_val.verified_theorems
            )
            hints_section = f"--- TARGETED TACTIC REMEDIATION HINTS ---\n{trap_hints}\n\n" if trap_hints else ""
            triage_section = f"{triage_note}\n\n" if triage_note else ""
            is_long_file = len(current_code.splitlines()) >= 40
            patch_directive = (
                "MANDATORY (FILE >= 40 LINES — ZERO FULL-FILE REWRITES): Emit ONLY surgical "
                "`<<<SEARCH ... === ... >>>REPLACE` blocks targeting the failing lines "
                "(prevents truncation/SSE timeouts and guarantees zero regressions on already-green lemmas). "
                "Do NOT regurgitate the full file."
                if is_long_file
                else "PREFERRED: Emit surgical `<<<SEARCH ... === ... >>>REPLACE` blocks targeting only the failing lines "
                "(fastest and guarantees zero regressions on already-green lemmas). "
                "Alternatively, if rewriting from scratch, output the complete corrected Lean 4 file inside a single ```lean ... ``` block."
            )
            repair_user = (
                f"--- TARGET SPECIFICATION ---\n{task_prompt}\n\n"
                f"--- REQUIRED THEOREMS ---\n{self.required_theorems}\n\n"
                f"--- CURRENT LEAN 4 CODE (WITH LINE NUMBERS) ---\n{numbered_code}\n\n"
                f"--- LEAN 4 COMPILER DIAGNOSTICS ({current_val.status}) ---\n"
                f"Audit Progress: {bar} (Verified Theorems: {current_val.verified_theorems})\n"
                f"Issues Summary: {current_val.issues_summary}\n"
                f"{triage_section}"
                f"{hints_section}"
                f"Raw Compiler Output:\n{current_val.compiler_output}\n\n"
                "Repair every compiler error, warning, unsolved goal, or missing theorem above. "
                "Preserve all already-verified helper lemmas verbatim, and NEVER re-declare any symbol "
                "that is already in the preloaded library (`has already been declared`). "
                f"{patch_directive}"
            )
            if use_escalation:
                repair_user += (
                    "\n\n[ESCALATION REPAIR DIRECTIVE]: You are the senior Lean 4 / Mathlib escalation specialist "
                    f"resolving the final {error_count} localized error(s). "
                    "STRONGLY PREFER surgical `<<<SEARCH ... === ... >>>REPLACE` blocks targeting only the failing lines "
                    "so all already-green lemmas remain untouched."
                )
            try:
                resp = active_client.complete(
                    [
                        {"role": "system", "content": self._get_repair_scribe_system_prompt()},
                        {"role": "user", "content": repair_user},
                    ],
                    temperature=0.1,
                    max_tokens=32768,
                    enable_thinking=True,
                    thinking_budget_tokens=8192,
                    timeout_seconds=call_timeout,
                    max_retries=2,
                )
                repaired_text = (resp.content or "").strip()
                patched_code, patch_notes = apply_lean_surgical_patches(current_code, repaired_text)
                repair_mode = "full_file"
                if patched_code:
                    extracted = patched_code
                    repair_mode = f"surgical_patch ({'; '.join(patch_notes)})"
                else:
                    extracted = extract_lean_code(repaired_text)
                    if patch_notes:
                        self._log_write(
                            f"[Lean 4 Compiler Repair Loop — Patch Fallback]: {'; '.join(patch_notes)}\n"
                        )
                if extracted:
                    extracted, restored_green = preserve_verified_declarations(
                        current_code,
                        extracted,
                        current_val.verified_theorems,
                        current_val.compiler_output,
                    )
                    if restored_green:
                        self._log_write(
                            f"[Lean 4 Compiler Repair Loop — Green Preservation]: "
                            f"Auto-restored {len(restored_green)} verified helper(s): {restored_green}\n"
                        )
                    current_code = extracted
                    current_val = self.validate_lean_candidate(current_code)

                    self._log_write(
                        f"\n[Lean 4 Compiler Repair Loop — Attempt {attempt}/{self.max_compiler_repair_attempts} ({repair_mode})]: "
                        f"status={current_val.status}, errors={len(current_val.compiler_errors)}, "
                        f"warnings={len(current_val.compiler_warnings)}, validity={format_lean_progress_bar(current_val.validity_score)}, "
                        f"verified={current_val.verified_theorems}\n"
                        f"```lean\n{current_code}\n```\n"
                    )

                    if self._candidate_rank(current_val) >= self._candidate_rank(best_repair_val):
                        best_repair_val = current_val
                    self._update_best_validation(current_val, on_step=on_step)
                    if current_val.passed:
                        self._log_write(
                            f"[Lean 4 Compiler Repair Loop SUCCESS on Attempt {attempt}]: "
                            f"100% Certified in {current_val.execution_time:.2f}s!\n"
                        )
                        self.last_lean_validation = current_val
                        return current_val
            except Exception as exc:
                self._log_write(f"[Lean 4 Compiler Repair Loop Exception on Attempt {attempt}]: {exc}\n")

        self.last_lean_validation = best_repair_val
        return best_repair_val

    def prove_lean(
        self,
        task_id: str,
        task_prompt: str,
        max_iterations: Optional[int] = None,
        max_time_seconds: float = 3600.0,
        on_step: Optional[Callable[[str, Any], None]] = None,
        checkpoint_path: Optional[Union[Path, str]] = None,
    ) -> Tuple[TCSSolveResult, LeanKernelValidationResult]:
        """Dedicated Lean 4 Formal Proving Loop.

        On each turn:
        1. Streams reasoning + Python REPL + Lean 4 code from the model.
        2. Executes any ```python ... ``` blocks in `LeanCompliantKernel` (where `verify_lean4_kernel`
           is preloaded and automatically records any passing Lean 4 proof).
        3. Extracts any ```lean ... ``` candidate block (or recovers the verified Lean code from the REPL).
        4. Validates deterministically with `verify_lean4_kernel` (5-Gate Lean 4 compiler + `#print axioms` audit).
        5. If compilation fails, runs the targeted Lean 4 compiler repair loop or feeds exact compiler
           diagnostics into the next turn.
        6. As soon as `verify_lean4_kernel` passes (0 errors, 0 warnings, 0 sorry, 0 custom axioms),
           returns immediately with a 100% deterministic Certified Hit!
        """
        max_turns = max_iterations or self.default_max_iterations
        start_time = time.perf_counter()

        ckpt_p = Path(checkpoint_path) if checkpoint_path else self.checkpoint_path
        ckpt = self._load_checkpoint(ckpt_p, task_id)

        if isinstance(self.kernel, LeanCompliantKernel):
            self.kernel.required_theorems = list(self.required_theorems)
            self.kernel.last_verified_lean_result = None
            self.kernel.reset()

        req_banner = ""
        if self.required_theorems:
            req_banner = (
                "\n\nREQUIRED LEAN 4 THEOREM DECLARATIONS (must all be proved with 0 sorry and 0 custom axioms):\n"
                + "\n".join(f"  - `{t}`" for t in self.required_theorems)
            )

        lit_briefing = ""
        active_lib_env = (
            os.environ.get("CONJECTURES_PRELOAD_LIB", "").strip()
            or os.environ.get("ERDOS985_PRELOAD_LIB", "").strip()
        )
        active_lib_path = Path(active_lib_env).resolve() if (active_lib_env and Path(active_lib_env).is_file()) else None
        active_work_dir = active_lib_path.parent if active_lib_path else (
            Path(self.log_path).resolve().parent.parent.parent
            if getattr(self, "log_path", None) and Path(self.log_path).parent.name == "logs"
            else None
        )

        if getattr(self, "enable_literature_search", False):
            try:
                cached_arxiv = retrieve_cached_arxiv_briefing(active_work_dir, task_prompt)
                if cached_arxiv:
                    lit_briefing = cached_arxiv
                    self._log_write(lit_briefing)
                else:
                    brief = self._pre_proof_research(task_prompt)
                    if brief:
                        lit_briefing = f"\n\n--- PRE-PROOF ACADEMIC LITERATURE & LEMMA BRIEFING ---\n{brief}\n"
                        self._log_write(lit_briefing)
            except Exception as e:
                self._log_write(f"[Literature Search Warning]: {e}\n")

        harness_guards_briefing = ""
        try:
            obs_b = format_obstructions_briefing(active_work_dir)
            comp_b = format_computational_witness_briefing(active_work_dir)
            toc_b = format_compact_library_toc(active_lib_path, max_recent=20)
            harness_guards_briefing = f"{obs_b}{comp_b}{toc_b}"
        except Exception as e:
            self._log_write(f"[Harness Guards Briefing Warning]: {e}\n")

        heuristics_briefing = ""
        if getattr(self, "memory", None) is not None:
            try:
                rules = self.memory.query_procedural_heuristics(task_prompt[:600], limit=6, min_score=0.55)
                if rules:
                    formatted_rules = "\n".join(f"- {r}" for r in rules)
                    heuristics_briefing = (
                        "\n\n--- RETRIEVED TURBOVEC PROCEDURAL HEURISTICS (SHARED LESSONS LEARNED) ---\n"
                        f"{formatted_rules}\n"
                    )
                    self._log_write(heuristics_briefing)
            except Exception as e:
                self._log_write(f"[TurboVec Heuristic Retrieval Warning]: {e}\n")

        ref_lib_briefing = ""
        try:
            _wd_env = os.environ.get("CONJECTURES_WORK_DIR", "").strip()
            _wd = Path(_wd_env).resolve() if _wd_env else (self.kernel.lake_dir if getattr(self.kernel, "lake_dir", None) else Path.cwd())
            ref_lib_briefing = _format_ref_libs_briefing(work_dir=_wd)
            if ref_lib_briefing:
                self._log_write(ref_lib_briefing)
        except Exception as e:
            self._log_write(f"[Reference Library Briefing Warning]: {e}\n")

        start_turn = 1
        current_max_turns = max_turns
        enable_overtime_cfg = getattr(self.config, "enable_overtime", True)
        if ckpt and isinstance(ckpt.get("messages"), list) and ckpt["messages"]:
            messages = ckpt["messages"]
            reasoning_traces: List[str] = list(ckpt.get("reasoning_traces", []))
            code_history: List[str] = list(ckpt.get("code_history", []))
            start_turn = int(ckpt.get("turn", 0)) + 1
            ckpt_max = int(ckpt.get("current_max_turns", max_turns))
            current_max_turns = (
                max(max_turns, ckpt_max) if enable_overtime_cfg else max(max_turns, start_turn)
            )
            self._log_write(
                f"\n[LeanProver Checkpoint Resume] Loaded checkpoint from {ckpt_p}. "
                f"Resuming at Turn {start_turn}/{current_max_turns} (previous elapsed: {ckpt.get('elapsed_s', 0)}s).\n"
            )
            if on_step:
                on_step(
                    "checkpoint_resume",
                    {"turn": start_turn, "max_turns": current_max_turns, "checkpoint_path": str(ckpt_p)},
                )
        else:
            messages: List[Dict[str, str]] = [
                {"role": "system", "content": self._get_base_prover_system_prompt()},
                {
                    "role": "user",
                    "content": (
                        f"{task_prompt}{req_banner}{harness_guards_briefing}{ref_lib_briefing}{lit_briefing}{heuristics_briefing}\n\n"
                        "Use the Python REPL (`verify_lean4_kernel(lean_src)`, `verify_lemma(lemma_src)`, "
                        "`search_verified_library('keyword')`, `search_reference_library('keyword')`, "
                        "`read_reference_module('Lib.Module')`, `search_palomar_registry('query')`, "
                        "`read_palomar_lean('PALOMAR-...', file='Challenge'|'Solution')`, "
                        "`save_computational_witness(key, summary, data)`) "
                        "to test and verify your Lean 4 formalization interactively, then output the complete, "
                        "certified ```lean ... ``` file."
                    ),
                },
            ]
            reasoning_traces = []
            code_history = []

        best_val: Optional[LeanKernelValidationResult] = None
        self.best_lean_validation = None
        repair_ran = False
        turn = start_turn - 1

        while turn < current_max_turns:
            turn += 1
            elapsed = time.perf_counter() - start_time
            if elapsed >= max_time_seconds:
                self._log_write(f"\n[LeanProver Timeout] Reached {elapsed:.1f}s >= {max_time_seconds:.1f}s.\n")
                break

            if on_step:
                on_step("turn_start", turn)
            self._log_write(f"\n==================== LEAN PROVER TURN {turn}/{current_max_turns} ====================\n")

            r_text, c_text = self._stream_completion_with_retry(
                messages,
                max_tokens=32768,
                temperature=0.1,
                enable_thinking=self.enable_thinking,
                thinking_budget_tokens=12288,
                timeout_seconds=min(600.0, max(120.0, max_time_seconds - elapsed)),
            )
            if r_text:
                reasoning_traces.append(r_text)

            messages.append({"role": "assistant", "content": c_text})

            # 1. Execute any ```python ... ``` blocks in LeanKernel
            py_blocks = self.extract_code_blocks(c_text)
            repl_outputs: List[str] = []
            for idx, py_code in enumerate(py_blocks):
                if on_step:
                    on_step("code_start", {"turn": turn, "block": idx + 1})
                code_history.append(py_code)
                exec_res = self.kernel.execute(py_code, timeout_seconds=120.0)
                out_str = (exec_res.stdout or "").strip()
                err_str = (exec_res.error or exec_res.stderr or "").strip()
                combined_out = out_str + (f"\n[Error]: {err_str}" if err_str else "")
                repl_outputs.append(f"[Python REPL Block {idx + 1} Output]:\n{combined_out[:4000]}")
                self._log_write(f"\n[Turn {turn} Python REPL Block {idx + 1}]:\n{combined_out[:4000]}\n")

            # 2. Check if the REPL already certified a Lean 4 proof on this turn!
            if isinstance(self.kernel, LeanCompliantKernel) and self.kernel.last_verified_lean_result is not None:
                k_val = self.kernel.last_verified_lean_result
                if k_val.passed:
                    best_val = self._update_best_validation(k_val, on_step=on_step)
                    self.last_lean_validation = k_val
                    if on_step:
                        on_step("audit_result", {"verdict": "VALID", "validity": 1.0, "status": k_val.status})
                        on_step("proof_accepted", k_val.lean_code)
                    duration = round(time.perf_counter() - start_time, 2)
                    if ckpt_p is not None:
                        self._unlink_checkpoint(ckpt_p)
                    solve_res = TCSSolveResult(
                        task_id=task_id,
                        verified=True,
                        candidate_proof=k_val.lean_code,
                        audit_verdict="VALID",
                        audit_validity=1.0,
                        iterations=turn,
                        duration_s=duration,
                        reasoning_traces=reasoning_traces,
                        code_history=code_history,
                    )
                    return solve_res, k_val

            # 3. Extract any ```lean ... ``` block from assistant output (or reasoning fallback)
            lean_cand = extract_lean_code(c_text) or extract_lean_code(r_text)
            if lean_cand:
                self._log_write(f"\n[Turn {turn} Candidate Lean Code]:\n```lean\n{lean_cand}\n```\n")
                if on_step:
                    on_step("audit_start", lean_cand)
                val_res = self.validate_lean_candidate(lean_cand)
                prev_score = best_val.validity_score if best_val is not None else 0.0
                best_val = self._update_best_validation(val_res, on_step=on_step)

                # High-Potential Overtime Extension Gate (unlocks +4 turns on strong progress)
                enable_overtime = getattr(self.config, "enable_overtime", True)
                overtime_iters = int(getattr(self.config, "overtime_iterations", 4))
                overtime_thresh = float(getattr(self.config, "lean_overtime_validity_threshold", 0.50))
                if (
                    enable_overtime
                    and not val_res.passed
                    and turn == current_max_turns
                    and current_max_turns == max_turns
                    and best_val is not None
                    and best_val.validity_score >= overtime_thresh
                ):
                    current_max_turns += overtime_iters
                    overtime_seconds = float(getattr(self.config, "overtime_seconds_per_iter", 450.0) * overtime_iters)
                    max_time_seconds += overtime_seconds
                    self._log_write(
                        f"\n================================================================================\n"
                        f"[HIGH-POTENTIAL OVERTIME GATE TRIGGERED]\n"
                        f"Lean candidate achieved strong directional validity ({best_val.validity_score:.2f} >= {overtime_thresh:.2f}).\n"
                        f"Granting {overtime_iters}-turn overtime extension (Turn {turn} -> Max turns: {current_max_turns}, +{overtime_seconds:.0f}s).\n"
                        f"================================================================================\n\n"
                    )
                    if on_step:
                        on_step(
                            "overtime_triggered",
                            {
                                "new_max_turns": current_max_turns,
                                "validity": best_val.validity_score,
                                "extended_seconds": overtime_seconds,
                            },
                        )

                if not val_res.passed and turn == current_max_turns:
                    val_res = self._repair_lean_code_loop(
                        task_prompt,
                        lean_cand,
                        val_res,
                        deadline=start_time + max_time_seconds,
                        on_step=on_step,
                    )
                    repair_ran = True
                    best_val = self._update_best_validation(val_res, on_step=on_step)
                else:
                    repair_ran = False

                delta = round(val_res.validity_score - prev_score, 2)
                delta_str = f"+{delta:.2f}" if delta >= 0 else f"{delta:.2f}"
                bar = format_lean_progress_bar(val_res.validity_score)
                self._log_write(
                    f"\n[Turn {turn} Audit Progress]: Validity {bar} ({delta_str}) | "
                    f"CompilerHealth={val_res.compiler_health_score:.2f} | "
                    f"Rigor={val_res.rigor_score:.2f} | "
                    f"Completeness={val_res.completeness_score:.2f} | "
                    f"VerifiedTheorems={val_res.verified_theorems}\n"
                )
                self.last_lean_validation = val_res
                if on_step:
                    on_step(
                        "audit_result",
                        {
                            "verdict": val_res.verdict,
                            "validity": val_res.validity_score,
                            "rigor": val_res.rigor_score,
                            "completeness": val_res.completeness_score,
                            "boundary_cases": val_res.boundary_cases_score,
                            "compiler_health": val_res.compiler_health_score,
                            "verified_theorems": val_res.verified_theorems,
                            "progress_bar": bar,
                            "delta": delta,
                            "status": val_res.status,
                            "issues": val_res.issues_summary,
                        },
                    )

                if val_res.passed:
                    if on_step:
                        on_step("proof_accepted", val_res.lean_code)
                    duration = round(time.perf_counter() - start_time, 2)
                    if ckpt_p is not None:
                        self._unlink_checkpoint(ckpt_p)
                    solve_res = TCSSolveResult(
                        task_id=task_id,
                        verified=True,
                        candidate_proof=val_res.lean_code,
                        audit_verdict="VALID",
                        audit_validity=1.0,
                        iterations=turn,
                        duration_s=duration,
                        reasoning_traces=reasoning_traces,
                        code_history=code_history,
                    )
                    return solve_res, val_res

                feedback_parts = []
                if repl_outputs:
                    feedback_parts.append("\n\n".join(repl_outputs))
                trap_hints = diagnose_lean_compiler_traps(val_res.compiler_output)
                triage_note = classify_lean_failure_triage(
                    val_res.compiler_output, val_res.status, val_res.verified_theorems
                )
                hints_block = f"• Targeted Tactic Remediation Hints:\n{trap_hints}\n" if trap_hints else ""
                triage_block = f"{triage_note}\n" if triage_note else ""
                feedback_parts.append(
                    f"[LEAN 4 COMPILER & AXIOM AUDIT ({val_res.status})]:\n"
                    f"• Composite Progress: {bar} ({delta_str} from previous best)\n"
                    f"• Scores: CompilerHealth={val_res.compiler_health_score:.2f}, "
                    f"Rigor={val_res.rigor_score:.2f}, Completeness={val_res.completeness_score:.2f}\n"
                    f"• Verified Theorems So Far (keep verbatim): {val_res.verified_theorems}\n"
                    f"• Issues: {val_res.issues_summary}\n"
                    f"{triage_block}"
                    f"{hints_block}"
                    f"• Theorems Found: {val_res.theorems_found}\n"
                    f"• Missing Required Theorems: {val_res.missing_required_theorems}\n"
                    f"• Compiler Output:\n{val_res.compiler_output[:3000]}\n\n"
                    "Please repair the exact Lean 4 errors above (you can also test individual helper lemmas "
                    "one at a time via `verify_lemma(lemma_src)`), verify with `verify_lean4_kernel(lean_src)` "
                    "in a ```python``` block until `res.passed == True`, and output the complete ```lean``` file."
                )
                messages.append({"role": "user", "content": "\n\n".join(feedback_parts)})
            else:
                repair_ran = False
                feedback_parts = []
                if repl_outputs:
                    feedback_parts.append("\n\n".join(repl_outputs))
                if turn >= max(4, current_max_turns - 3) and best_val is None:
                    feedback_parts.append(
                        f"🚨 MANDATORY CODE-EMISSION DEADLINE (Turn {turn}/{current_max_turns}): "
                        "You have NOT emitted a single ```lean ... ``` candidate block yet! "
                        "STOP running grep-only Python turns immediately. On your VERY NEXT TURN, "
                        "output a complete `0 sorry` ```lean ... ``` block with your strongest concrete "
                        "lemmas (even partial bridges) so the kernel validates them and the Surgical-Patch "
                        "Repair Loop can finish any remaining errors!"
                    )
                else:
                    feedback_parts.append(
                        "Now test your complete Lean 4 proof in the Python REPL using `verify_lean4_kernel(lean_src)` "
                        "and output the complete, self-contained ```lean ... ``` file."
                    )
                messages.append({"role": "user", "content": "\n\n".join(feedback_parts)})

            # Save intra-cycle turn checkpoint atomically
            if ckpt_p is not None:
                try:
                    ckpt_payload = {
                        "version": 1,
                        "task_id": str(task_id),
                        "turn": turn,
                        "current_max_turns": current_max_turns,
                        "timestamp": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                        "elapsed_s": round(time.perf_counter() - start_time, 2),
                        "messages": messages,
                        "code_history": list(code_history),
                        "reasoning_traces": list(reasoning_traces),
                    }
                    ckpt_p.parent.mkdir(parents=True, exist_ok=True)
                    tmp_p = ckpt_p.with_suffix(ckpt_p.suffix + ".tmp")
                    with open(tmp_p, "w", encoding="utf-8") as f:
                        json.dump(ckpt_payload, f, ensure_ascii=False)
                        f.flush()
                        os.fsync(f.fileno())
                    os.replace(tmp_p, ckpt_p)
                except Exception as ce:
                    self._log_write(f"[Checkpoint Save Warning]: {ce}\n")

        if best_val is not None and not best_val.passed and best_val.lean_code and not repair_ran:
            best_val = self._repair_lean_code_loop(
                task_prompt,
                best_val.lean_code,
                best_val,
                deadline=start_time + max_time_seconds,
                on_step=on_step,
            )
            best_val = self._update_best_validation(best_val, on_step=on_step)

        if best_val is None:
            best_val = LeanKernelValidationResult(
                passed=False,
                verdict="REJECT",
                status="NO_LEAN_CODE",
                lean_code="",
                issues_summary="Prover completed turns without producing a certified Lean 4 file.",
            )

        if best_val.passed and ckpt_p is not None:
            self._unlink_checkpoint(ckpt_p)

        duration = round(time.perf_counter() - start_time, 2)
        solve_res = TCSSolveResult(
            task_id=task_id,
            verified=best_val.passed,
            candidate_proof=best_val.lean_code,
            audit_verdict=best_val.verdict,
            audit_validity=best_val.validity_score,
            iterations=turn if turn > 0 else max_turns,
            duration_s=duration,
            reasoning_traces=reasoning_traces,
            code_history=code_history,
        )
        return solve_res, best_val


__all__ = [
    "ALLOWED_CORE_AXIOMS",
    "WIRING_MODE_ADDENDUM",
    "LeanKernelValidationResult",
    "compute_lean_audit_scores",
    "format_lean_progress_bar",
    "verify_lean4_kernel",
    "extract_lean_declarations",
    "strip_lean_comments",
    "run_lean_with_optional_lake",
    "LeanCompliantKernel",
    "LeanKernel",
    "LeanProver",
]
