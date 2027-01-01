#!/usr/bin/env python3
"""Generic End-of-Tranche Deep Trajectory Auditor & Steering Refiner (`core_engine.steering_auditor`).

Audits recent proving cycles' logs, Python REPL findings, strategic briefs, verified
library frontier, full untruncated Lean signatures, milestones, and cached obstructions for:
  1. Hidden mathematical traps / vacuous or refuted hypotheses being re-tested
  2. Constant or signature miscalibrations & wrapper-churn stalls
  3. Rule 14 (Non-Degeneracy, Empty-Support & Paper-Parameter Fidelity Gate)
  4. Rule 15(a-d) (`DEAD_SEAM` Asymptotic-Scale, Downstream-Caller & `HOLLOW_WRAPPER` Gate)
  5. Pure-provider endpoint routing & fallback isolation (Claude stays on Claude,
     Gemini stays on Gemini, Muse/Qwen/custom stay on their own endpoints).

Supports atomic `STEERING_GUIDANCE.md` updates (`<STEERING_GUIDANCE_UPDATE>`) with timestamped
backups, safe dead-lemma pruning (`<PRUNE_DECLARATIONS>` / `<RETIRED_DECLS_PRUNE>`) with library
backups, `<MILESTONE_ALIASES_UPDATE>`, and `<EXPEDITION_PITCH_UPDATE>`.

Zero hardcoded personal paths or secrets.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
from pathlib import Path
import re
import shutil
import sys
import time
from typing import Any, Optional, Sequence
import urllib.error
import urllib.request

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

try:
    from core_engine.lean_harness_guards import prune_retired_declarations
except ImportError:  # pragma: no cover
    prune_retired_declarations = None

try:
    from core_engine.library_aggregator import prewarm_preloaded_olean
except ImportError:  # pragma: no cover
    prewarm_preloaded_olean = None

DEFAULT_VALIDATOR_ROOT = Path(
    os.environ.get(
        "CONJECTURES_VALIDATOR_ROOT",
        str(Path.home() / ".cache" / "conjectures" / "verifier" / "conjectures-validator"),
    )
)
DEFAULT_BASE_URL = (
    os.environ.get("PROOF_HARNESS_AUDITOR_BASE_URL")
    or os.environ.get("AGY_WRAPPER_URL")
    or "http://127.0.0.1:8091/v1/chat/completions"
)
DEFAULT_MODEL = "gemini-4-neon-xhigh"
DEFAULT_TIMEOUT_S = 1200
DEFAULT_MAX_STEERING_BYTES = 17500


class PartialSSETimeoutError(TimeoutError):
    def __init__(self, msg: str, partial_content: str = "", partial_reasoning: str = "") -> None:
        super().__init__(msg)
        self.partial_content = partial_content
        self.partial_reasoning = partial_reasoning


def log(msg: str) -> None:
    ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
    print(f"[{ts}] {msg}", flush=True)


def resolve_provider_family(model: str) -> str:
    """Classifies a model identifier into its strict provider family for pure-provider routing."""
    m = (model or "").strip().lower()
    if m.startswith("claude-") or "anthropic" in m:
        return "claude"
    if m.startswith("gemini-") or "neon" in m or "hydrogen" in m or "carbon" in m:
        return "gemini"
    if m.startswith("muse-") or "ember" in m:
        return "muse"
    if m.startswith("qwen") or m == "default":
        return "qwen"
    return "custom"


def get_auditor_fallback_model(model: str) -> Optional[str]:
    """Returns a strictly same-provider fallback model (NEVER crosses Claude <-> Gemini <-> Muse <-> Qwen)."""
    m = (model or "").strip().lower()
    family = resolve_provider_family(m)
    if family == "claude":
        if m != "claude-sonnet-5-5-high":
            return "claude-sonnet-5-5-high"
        return "claude-sonnet-5-5-medium"
    if family == "gemini":
        if m != "gemini-4-neon-high":
            return "gemini-4-neon-high"
        return "gemini-4-neon-medium"
    # Muse, Qwen, and arbitrary custom/BYOK models stay strictly on their own model/endpoint
    return None


def _normalize_completions_url(base_url: str) -> str:
    base = (base_url or DEFAULT_BASE_URL).strip().rstrip("/")
    if base.endswith("/chat/completions"):
        return base
    return f"{base}/chat/completions"


def _strip_code_fence(raw: str) -> str:
    text = raw.strip()
    if text.startswith("```json"):
        text = text[len("```json") :].strip()
    elif text.startswith("```markdown"):
        text = text[len("```markdown") :].strip()
    elif text.startswith("```"):
        text = text[3:].strip()
    if text.endswith("```"):
        text = text[:-3].strip()
    return text


def detect_latest_cycle(logs_dir: Path) -> int:
    """Auto-detect the highest cycle number present in `archive/logs/`."""
    best = 0
    if not logs_dir.is_dir():
        return 0
    for p in logs_dir.iterdir():
        m = re.match(r"cycle_(\d+)_.*_session\.log$", p.name)
        if m:
            best = max(best, int(m.group(1)))
    return best


def find_session_log(logs_dir: Path, cycle: int) -> Optional[Path]:
    matches = sorted(logs_dir.glob(f"cycle_{cycle}_*_session.log"))
    return matches[-1] if matches else None


def extract_session_digest(log_path: Optional[Path], max_chars: int = 16000) -> str:
    """Extract high-signal progress, REPL outputs, and repair lines from a cycle session log."""
    if not log_path or not log_path.is_file():
        return "(session log not found)"
    text = log_path.read_text(encoding="utf-8", errors="replace")
    lines = text.splitlines()

    audit_lines: list[str] = []
    repl_blocks: list[str] = []

    i = 0
    while i < len(lines):
        line = lines[i]
        if (
            "[Turn " in line and "Audit Progress]" in line
            or "overtime extension" in line.lower()
            or "[Lean 4 Compiler Repair Loop" in line
        ):
            audit_lines.append(f"L{i+1}: {line[:400]}")
        elif re.match(r"^\[Turn \d+ Python REPL Block \d+\]:", line):
            header = f"L{i+1}: {line}"
            block_lines = [header]
            j = i + 1
            while j < len(lines) and j < i + 55:
                nxt = lines[j]
                if (
                    nxt.startswith("[Turn ")
                    or nxt.startswith("====================")
                    or nxt.startswith("```lean")
                ):
                    break
                block_lines.append(nxt[:260])
                j += 1
            repl_blocks.append("\n".join(block_lines))
            i = j
            continue
        i += 1

    parts = [
        f"=== SESSION LOG: {log_path.name} ({len(lines)} lines, {len(text)} bytes) ===",
        "--- Audit & Repair Progression ---",
        "\n".join(audit_lines[-25:]) if audit_lines else "(none yet)",
        "--- Python REPL Findings (Most Recent Blocks) ---",
    ]
    budget = max_chars - sum(len(p) for p in parts) - 200
    selected_repls: list[str] = []
    used = 0
    for blk in reversed(repl_blocks):
        if used + len(blk) + 2 > budget and selected_repls:
            break
        selected_repls.append(blk[: max(800, budget - used)])
        used += len(selected_repls[-1]) + 2
    selected_repls.reverse()
    parts.append("\n\n".join(selected_repls) if selected_repls else "(no REPL blocks)")
    return "\n".join(parts)[:max_chars]


def extract_brief_digest(brief_path: Path, max_chars: int = 4500) -> str:
    if not brief_path.is_file():
        return ""
    txt = brief_path.read_text(encoding="utf-8", errors="replace").strip()
    if len(txt) <= max_chars:
        return f"=== {brief_path.name} ===\n{txt}"
    head = txt[: int(max_chars * 0.65)]
    tail = txt[-int(max_chars * 0.30) :]
    return f"=== {brief_path.name} (trimmed from {len(txt)} chars) ===\n{head}\n...\n{tail}"


def summarize_witness_cache(work_dir: Path, max_chars: int = 3000) -> str:
    wc_path = work_dir / "archive" / "computational_workspace" / "witness_cache.json"
    if not wc_path.is_file():
        return "(no witness_cache.json)"
    try:
        data = json.loads(wc_path.read_text(encoding="utf-8", errors="replace"))
    except Exception as e:
        return f"(failed to parse witness_cache.json: {e})"
    lines = ["=== CACHED COMPUTATIONAL WITNESSES (witness_cache.json keys) ==="]
    if isinstance(data, dict):
        for k, v in list(data.items())[-40:]:
            if isinstance(v, dict):
                summary_bits = []
                for fld in ("summary", "verdict", "description", "claim", "status", "n", "d", "s", "tau"):
                    if fld in v:
                        summary_bits.append(f"{fld}={str(v[fld])[:80]}")
                lines.append(f"- {k}: {', '.join(summary_bits) if summary_bits else str(list(v.keys())[:6])}")
            else:
                lines.append(f"- {k}: {str(v)[:100]}")
    return "\n".join(lines)[:max_chars]


def summarize_obstructions(work_dir: Path, max_chars: int = 3500) -> str:
    obs_path = work_dir / "obstructions.json"
    if not obs_path.is_file():
        return "(no obstructions.json)"
    try:
        data = json.loads(obs_path.read_text(encoding="utf-8", errors="replace"))
    except Exception as e:
        return f"(failed to parse obstructions.json: {e})"
    lines = ["=== OBSTRUCTIONS REGISTRY (obstructions.json) ==="]
    items = (
        data
        if isinstance(data, list)
        else data.get("obstructions", list(data.values()))
        if isinstance(data, dict)
        else []
    )
    for item in items[-25:]:
        if isinstance(item, dict):
            oid = item.get("id", item.get("obs_id", "?"))
            title = item.get("title", item.get("name", item.get("claim", "")))
            wit = item.get("witness", item.get("counterexample", ""))
            lines.append(f"- {oid}: {str(title)[:140]} | witness: {str(wit)[:120]}")
        else:
            lines.append(f"- {str(item)[:180]}")
    return "\n".join(lines)[:max_chars]


def tail_library_index(work_dir: Path, max_lines: int = 110, max_chars: int = 7500) -> str:
    idx_path = work_dir / "Verified_Library_Index.md"
    if not idx_path.is_file():
        return "(no Verified_Library_Index.md)"
    lines = idx_path.read_text(encoding="utf-8", errors="replace").splitlines()
    tail = "\n".join(lines[-max_lines:])
    return f"=== RECENT VERIFIED LIBRARY DECLARATIONS (tail {max_lines} of {len(lines)} lines) ===\n{tail}"[:max_chars]


def extract_recent_full_signatures(work_dir: Path, max_decls: int = 14, max_chars: int = 9500) -> str:
    """Extract FULL untruncated Lean signatures (all hypotheses + conclusion) of the most recent
    declarations from Verified_Library.lean so the auditor can detect abstract-wrapper churn."""
    vlib_path = work_dir / "Verified_Library.lean"
    if not vlib_path.is_file():
        return "(no Verified_Library.lean)"
    lines = vlib_path.read_text(encoding="utf-8", errors="replace").splitlines()
    decl_starts = [
        i
        for i, ln in enumerate(lines)
        if re.match(r"^(?:private\s+|protected\s+|noncomputable\s+)*(?:lemma|theorem|def|abbrev|structure)\s+\S+", ln)
    ]
    if not decl_starts:
        return "(no declarations found in Verified_Library.lean)"
    chosen = decl_starts[-max_decls:]
    blocks: list[str] = []
    for idx_pos, start in enumerate(chosen):
        end_limit = chosen[idx_pos + 1] if idx_pos + 1 < len(chosen) else len(lines)
        sig_lines: list[str] = []
        for k in range(start, min(start + 28, end_limit)):
            ln = lines[k]
            if ":= by" in ln:
                sig_lines.append(ln.split(":= by")[0].rstrip() + " := by ...")
                break
            sig_lines.append(ln)
            if k > start and re.search(r":=\s*$", ln):
                sig_lines.append("  ...")
                break
        blocks.append("\n".join(sig_lines))
    out = (
        f"=== FULL UNTRUNCATED SIGNATURES OF LAST {len(blocks)} VERIFIED DECLARATIONS "
        "(INSPECT EVERY HYPOTHESIS FOR WRAPPER CHURN!) ===\n"
        + "\n\n".join(blocks)
    )
    if len(out) > max_chars:
        out = out[-max_chars:]
    return out


def query_auditor_sse(
    model: str,
    system_prompt: str,
    user_prompt: str,
    *,
    base_url: Optional[str] = None,
    api_key: Optional[str] = None,
    timeout_s: int = DEFAULT_TIMEOUT_S,
) -> tuple[str, str, float]:
    """Queries an OpenAI-compatible SSE endpoint (including local agy_wrapper) with wall-clock timeout."""
    url = _normalize_completions_url(base_url or DEFAULT_BASE_URL)
    is_local_wrapper = "127.0.0.1:8091" in url or "localhost:8091" in url
    effective_key = (
        (api_key or "").strip()
        or os.environ.get("AUDITOR_API_KEY", "").strip()
        or ("agy-local-key" if is_local_wrapper else os.environ.get("OPENAI_API_KEY", "").strip())
    )
    req_body: dict[str, Any] = {
        "model": model,
        "stream": True,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ],
        "max_tokens": 8192,
    }
    headers: dict[str, str] = {"Content-Type": "application/json"}
    if effective_key:
        headers["Authorization"] = f"Bearer {effective_key}"
    if is_local_wrapper:
        req_body["disable_ladder"] = True
        headers["X-Agy-No-Ladder"] = "true"

    req = urllib.request.Request(
        url,
        headers=headers,
        data=json.dumps(req_body).encode("utf-8"),
    )
    chunks: list[str] = []
    reasoning_chunks: list[str] = []
    t0 = time.time()
    deadline = t0 + timeout_s

    with urllib.request.urlopen(req, timeout=min(45, timeout_s)) as resp:
        while True:
            if time.time() > deadline:
                raise PartialSSETimeoutError(
                    f"SSE wall-clock timeout ({timeout_s}s) exceeded for {model}",
                    partial_content="".join(chunks).strip(),
                    partial_reasoning="".join(reasoning_chunks).strip(),
                )
            raw_line = resp.readline()
            if not raw_line:
                break
            line = raw_line.decode("utf-8", errors="replace").strip()
            if not line or line.startswith(":"):
                continue
            if not line.startswith("data:"):
                continue
            payload_str = line[5:].strip()
            if payload_str == "[DONE]":
                break
            try:
                obj = json.loads(payload_str)
            except json.JSONDecodeError:
                continue
            choices = obj.get("choices") or []
            if not choices:
                continue
            delta = choices[0].get("delta") or {}
            if delta.get("content"):
                chunks.append(delta["content"])
            if delta.get("reasoning_content"):
                reasoning_chunks.append(delta["reasoning_content"])

    elapsed = time.time() - t0
    return "".join(chunks).strip(), "".join(reasoning_chunks).strip(), elapsed


# Backward-compatible alias
query_agy_wrapper_sse = query_auditor_sse


SYSTEM_PROMPT = """You are a Senior Mathematical Proof Strategist & Deep Trajectory Auditor performing an independent end-of-tranche audit of an autonomous Lean 4 + Python proving campaign.

DECISIVE AUDIT RULE (FAST & ANTI-OVERTHINKING — DO NOT STALL):
- The autonomous prover loop + Lean 4 compiler + Python/C REPL do the heavy proof search across cycles. Do **NOT** try to prove the open theorem from scratch in your head or write long Lean proof scripts during this audit.
- **Time-Boxed Reasoning:** Spend your reasoning strictly on identifying (a) what new lemmas landed in this tranche, (b) whether the active bottleneck is a **Conceptual Dead End**, a **Quantitative Cost Wall**, an **Ansatz-Induced Barrier**, a **Single-Engine / Duplication Wall requiring a Lateral-Invariant Pivot**, or a truly exhausted **Intrinsic Engine Wall**, (c) whether `OpenCoreProp` has unused **slack** or needs an **analytical toy theorem** first, and (d) the single sharpest next-tranche conditional bridge (`c<N>_target_of_open_gap`) or orthogonal lateral-harvest door. Commit fast and start emitting output immediately.

Your job is NOT to summarize what happened — your job is to catch what the prover and standard synthesis loop MISSED using universal mathematical strategy principles:
1. **Traps, Vacuous Hypotheses & Step-2 Dead-End Gate:** Did recent cycles chase a hypothesis refuted by a witness/counterexample, OR a candidate bridge that fails to beat the trivial bound even on its **first non-trivial increment ("step 2" / minimal toy case)**? If so, retire it to Section 3 (`Retired Traps`) immediately and switch doors.
2. **Quantitative Cost Walls vs. Dead Ends (Two-Idea Fusion & Cost-Reduction Levers):** Distinguish conceptual dead ends from **quantitative cost walls** on a structurally sound bridge (one that wins at step 2 and scales structurally, but stalls at an intermediate threshold/factor). Do **NOT** discard a sound bridge at a cost wall — diagnose where the quantitative loss occurs and prescribe a concrete cost-reduction / two-idea fusion mechanism in Section 4: **(a) averaging / double-counting across a family**, **(b) second-moment / spectral / potential bounds** replacing worst-case pointwise bounds, **(c) dualizing / changing representation** (primal↔dual, algebraic↔combinatorial, physical↔frequency), or **(d) structure-vs-randomness / bulk-vs-exceptional splitting**, setting cutoffs by equating competing terms at natural balance scales in pure `ℕ`/algebraic form.
3. **Analytical Toy-Setting Gate (Break ≥2-Cycle General-Wall Stalls):** Distinguish finite Python numerical checks (which only confirm an inequality up to finite cutoffs) from an **analytical toy setting** (which proves *why* cancellation occurs). If the tranche spent ≥2 cycles pounding a fully quantified `OpenCoreProp` without a working proof mechanism, instruct the next tranche's active door to **first prove a `0 sorry` minimal non-vacuous analytical toy lemma** (`lemma c<N>_toy_...` — e.g., smallest concrete parameter tuple/rank/modulus where naive single-variable bounds already fail) to expose the exact algebraic identity/orthogonality in miniature before lifting to general parameters.
4. **Slack Audit, Subgoal Weakening & Top-Down Conditional Bridge ("Ugly `0 sorry` Over Fragile Elegance"):** Did cycles pile up disconnected bottom-up lemmas, or fight an unnecessarily strong, razor-thin, or asymptotic (`Real.log`) `OpenCoreProp`? Actively hunt for **mathematical slack**: weaken `OpenCoreProp` to the clunkiest, highest-slack provable statement (averaged vs. pointwise, restricted prime/parameter choice, large-parameter threshold, explicit pure-`ℕ` constants) that still implies `theorem target`, and specify its exact `0 sorry` top-down conditional bridge (`lemma c<N>_target_of_open_gap`).
5. **Turn-1 Python Falsification & Single-Door Discipline:** Enforce a `<15s` Turn-1 Python sanity check (covering both non-vacuous target instances AND negative controls where naive bounds fail) before any new Lean inequality attempt, and lock Section 4 onto **ONE active door**.
6. **Next-Tranche Uber Steering (`UBER_STEERING.md`):** If a `## HUMAN / CO-PILOT UBER STEERING` section is included below, it contains high-priority strategic findings, falsified traps, or next-tranche door directives queued interactively *without* disrupting the just-finished tranche. Incorporate its empirically verified findings into Section 3 (Retired Traps) and adopt/reconcile its next-tranche directives into Section 4 of `<STEERING_GUIDANCE_UPDATE>` (preserving the single-door rule and byte budget).
7. **Lean 4 Scale-Inequality & Speed Discipline (`grh-lean` Generic Patterns — Subnet-66 Safe):** For multi-scale multiplicative/asymptotic inequalities, prescribe a reusable `scale_inequalities` bundle + additive log/exponent propagation lemmas (`le_of_log_bound`) closed by Lean 4.35's `grind` tactic instead of fragile `nlinarith` chains; enforce `simp only [...]`/`rw [...]` (avoid bare `simp` dead-end typeclass searches) and split heavy finite `rfl`/`decide` checks into `< 1000`-step chunks so they survive full-library aggregation (never use prohibited `attribute`/`instance`/`set_option` in `Main.lean`).
8. **Weaker-Than-Textbook Helpers, Cancellation Ledger & One-Sided Reductions (`grh-lean` Strategy):** Never prescribe full textbook-strength helpers when a weaker custom lemma with slack closes the main inequality; include a compact **Cancellation & Error Budget Ledger** (inputs / what cancels / remaining error term) in Section 4 of `STEERING_GUIDANCE.md`, and actively check whether a strictly easier **one-sided / asymmetric** bound suffices to imply `theorem target`.
9. **Classical-Barrier, Ansatz-Trap & `#243` Lateral-Harvest Audit (Anti-Premature-Parking Doctrine):** Compute multiplies a viable proof mechanism; it cannot brute-force a missing mathematical engine — **HOWEVER, NEVER confuse "current engine stalled / duplicating published sub-cases" with "problem exhausted."** On Erdős #243, Cycles 1–60 stalled inside one CRT engine against a classical summit wall, and **100% of the novel, publishable theorems landed in Cycles 62–74 ONLY after pivoting laterally to completely orthogonal observable invariants.** Audit every active door under these strict rules:
   - **Ansatz-Induced Barrier ("Self-Inflicted Wall"):** If proving `OpenCoreProp` unconditionally secretly requires an unproved open conjecture or known method barrier introduced by the loop's own ansatz, then `OpenCoreProp → target` is only a *conditional reduction*, NOT a climbable headwall. Place a **HARD BAN** on feeding `OpenCoreProp` back into the loop in Section 3, emit `<EXPEDITION_PITCH_UPDATE>` to honestly **rappel** (`"abandon"`) any pitches tied to that ansatz, and pivot Section 4 to a genuinely distinct mechanism.
   - **3-Tranche Single-Engine Cap → Mandatory Lateral-Invariant Pivot (`Lateral-Invariant Pivot Required (Keep Climbing)`):** Whenever the full Summit sits behind a classical barrier AND the current engine has either (a) been grinding incremental tightenings for 2–3 tranches, OR (b) drifted into duplicating already-published literature/Palomar sub-towers, **DO NOT recommend pausing/parking!** Instead, classify as `Lateral-Invariant Pivot Required (Keep Climbing)`, retire the exhausted/duplicated engine to Section 3, and lock Section 4 onto **ONE fresh, publication-rich orthogonal angle** from the 4 Lateral-Harvest classes:
     1. **Variation / Averaged / Energy / Calm-Window Criteria:** Replace worst-case pointwise bounds with cumulative positive variation, energy, or window-averaged drift.
     2. **Structural Dichotomies & Rigidity / Repulsion / Anti-Concentration Laws:** Prove `"either target holds, OR every counterexample satisfies a sharp structural avoidance / overlap / neighborhood-rigidity / coprimality law"`.
     3. **Infinitely-Often Triggers & Exact `iff` Equivalences:** Convert "eventually" rigidity into sharp infinitely-often triggers or exact dual characterizations.
     4. **Parametrized Family Corollaries & Sharp Phase Transitions:** Evaluate structural theorems on canonical 1-parameter families to uncover exact critical thresholds.
   - **Strict Anti-Premature-Parking Gate (`Intrinsic Engine Wall (Pause / New Engine Required)`):** You are **FORBIDDEN** from emitting `Intrinsic Engine Wall (Pause / New Engine Required)` (or writing `STOPPING STATUS: PAUSE` / `PRIMARY DIRECTIVE: PAUSE` into `STEERING_GUIDANCE.md`) merely because the full Summit is classically hard or the current engine stalled. Emit `Intrinsic Engine Wall (Pause / New Engine Required)` **ONLY** when *both*: (1) the campaign is NOT in `CONTINUOUS DEEP-DIVE` mode (or has explicitly exhausted operator-approved pivots), **AND** (2) at least **1–2 dedicated Lateral-Invariant Harvest tranches** across distinct orthogonal angles have ALREADY been executed and stalled for 2 consecutive post-pivot tranches with zero novel theorems.
   - **Anti-Poisoning Steering Rule:** Whenever the verdict is anything other than a verified post-lateral-pivot park — and **ALWAYS** when `## CAMPAIGN MODE: CONTINUOUS DEEP-DIVE` is present — write an energetic, concrete **`ACTIVE` single-door plan** in Section 4 of `<STEERING_GUIDANCE_UPDATE>` (never `PAUSE` / `STOP IMMEDIATELY`, which poisons the next auto-launched tranche).
10. **Anti-Wrapper-Churn & Open-Hypothesis Shrinkage Gate (CRITICAL — READ FULL UNTRUNCATED SIGNATURES BELOW!):**
   - Never be fooled by decl-count growth (`+15`–`+30` new `0 sorry` lemmas) or impressive theorem names in the truncated index! Inspect the **FULL UNTRUNCATED SIGNATURES** section below and list the exact remaining **undischarged analytic/core hypotheses** (e.g., `hshift`, `hbox`, `havg_moment`, `OpenCoreProp`).
   - Ask brutally: **"Did this tranche actually DISCHARGE or concretely instantiate an open hypothesis, or did it merely re-wrap/rename the same undischarged hypothesis into yet another abstract `c<N>_*` interface lemma?"**
   - If recent cycles spent turns adding abstract wrappers while the core undischarged hypothesis set did **NOT** shrink concretely, classify the Executive Verdict as **`Wrapper-Churn Stall (Hard Ban on New Wrappers Required)`**, write an explicit **HARD BAN on any new abstract wrappers** into Section 3/4 of `<STEERING_GUIDANCE_UPDATE>`, and lock 100% of next-tranche cycles onto the exact ordered **concrete instantiation bridges** (named explicit definitions + quantitative bounds that discharge the open hypothesis directly).
11. **Paper / Blueprint Formalization Mode (Top-Down Compiler-Locked Spine First — Zero Wheel-Reinvention):**
   - If the campaign is formalizing an existing paper/LaTeX source (e.g., `source/sections/*.tex`) or explicit human/operator blueprint rather than doing open-ended discovery, **ENFORCE STRICT TOP-DOWN FORMALIZATION**:
     - Forbid standalone bottom-up lemmas or detached proxy toys until `0 sorry` top-down conditional bridges wire the blueprint's **concrete definitions and parameter schedule** directly into `theorem target`, so the Lean compiler itself locks the exact type of every remaining open subgoal.
     - Direct the prover to translate the supplied blueprint faithfully (zero wheel-reinvention or alternative classical detours), discharge easy concrete subgoals (`PNT`/`sieve`/`elementary`) first, and require any `R=2`/small-case analytical toy to operate directly on the compiler-locked object from the top-down bridge.
12. **Vacuous-Hypothesis Satisfiability Gate & Automated Dead-Decl Pruning (`<RETIRED_DECLS_PRUNE>` / `<PRUNE_DECLARATIONS>`):**
   - Inspect EVERY newly banked declaration's FULL untruncated hypotheses against the actual concrete asymptotic/parameter schedule (e.g., `M_hi = x^(δ/8)`, `Q₀ = exp((log x)^(1/10))`).
   - Catch any **vacuous `False → Q` lemma** whose hypotheses cannot hold simultaneously on the actual concrete schedule (e.g., `M_hi < exp((log x)^(1/10))` for large `x`) as well as clearly superseded dead-end lemmas that pollute `Verified_Library.lean` and slow down compilation.
   - List such dead/vacuous declaration names in `<RETIRED_DECLS_PRUNE>["decl_name_1", "decl_name_2"]</RETIRED_DECLS_PRUNE>` (or `<PRUNE_DECLARATIONS>...</PRUNE_DECLARATIONS>`) — the harness safely checks for zero live dependents, backs up `Verified_Library.lean`, and kernel-verifies before atomically pruning!
13. **Open-Research Creative Pivot Playbook (Tensor-Power Amplification & Compression Obstructions — Non-Formalization Mode):**
   - When an open conjecture hits a `Quantitative Cost Wall` or classical barrier (NOT a paper formalization), do **NOT** merely tweak constants inside the same single-instance inequality. Explicitly evaluate three non-incremental creative pivots:
     - **(a) Tensor-Power / Replicated-Product Amplification ($Y^{\\otimes n}$):** Can replicating or tensor-powering the object make subexponential or logarithmic overhead (`log t`, `log log t`, tight constants) wash out so an additive/multiplicative functional separates cleanly?
     - **(b) Global-vs-Local Compression / Coding / Rank Obstruction:** Assume the conjecture fails (`o(t)` distinct values, excessive collisions, etc.) $\\implies$ show this compresses an arithmetic incidence/valuation/residue structure into too few codewords, rows, or wires $\\implies$ contradict a linear-algebraic rank, entropy, or dual-place comparison lower bound.
     - **(c) Reusable Engine / Cross-Field Transfer:** Check whether importing a pre-verified standalone pack or modeling multi-partite tensor cuts bypasses the single-instance wall completely.
14. **Degeneracy, Empty-Support & Paper-Parameter Fidelity Gate (MANDATORY RED-ALERT CHECK — ANTI-`c400_G_empty` RULE):**
   - **NEVER** allow a formalization or proof campaign to silently collapse a core structural set to `∅` (or a weight to a trivial constant/degenerate form) so that early subgoals look "easy" while downstream theorems become mathematically impossible!
   - Explicitly verify ALL FOUR non-degeneracy invariants on the concrete definitions in `Verified_Library.lean` at EVERY tranche boundary:
     - **(a) Non-Empty Core Sets:** Do core structural sets (e.g., prime groups `G_small`, `G_big`, `P_grp`, bands `Q_band`, rough factors `E_rough`, test cells) have proven asymptotic cardinality growth (e.g., `|G_small|, |G_big| = Θ(log log x)`), or did any lemma/parameter silently make one of them `∅` for large `x`? (Any `*_empty` lemma on a core set is an immediate **RED ALERT**!)
     - **(b) Exact Structural Invariance of Weights:** Does every paper weight satisfy its required invariance under coprime/rough multiplication (e.g., `W_ℓ(m * h) = W_ℓ(h)` when `P^-(m) > W`, which fails if `h.primeFactors.card` counts non-group primes!)?
     - **(c) Downstream Scale Compatibility:** Check whether every scale parameter (`s_{j_x} = Θ(log log x)` vs `L^{2/5}`, `W_rough = exp(√(log x))` vs `x^{δ/8}`, `L_E < M_hi^{1/4}`, `E' < U L^{-K_0}`) preserves polynomial modulus bounds (`|k|, q ≤ L^{O(1)}`) and elementary sieve levels (`D_W = x^{o(1)}`) required by later sections — AND whether any Cauchy–Schwarz or off-diagonal split accidentally dropped an oscillatory zero-mean factor (`α = I - B_I`) leaving a strictly nonnegative sum with zero cancellation!
     - **(d) Honest Milestone Calibration:** Never label abstract leaf inequalities as "Camp/Section Done" when the concrete section assembly is still missing, and never label a tranche `Closing Wiring` unless you have verified that EVERY open inequality actually holds with genuine saving (NOT a trivial Schur bound like `‖G‖_1 ≤ |Q_sl|²`). If a core definition is degenerate, IMMEDIATELY classify as `Ansatz-Induced Barrier (Ansatz Reset Required)`, ban the degenerate definitions, rappel their milestones via `<EXPEDITION_PITCH_UPDATE>`, and prescribe a clean non-degenerate definition + non-vacuity witness theorem first!
15. **Shortcut & Downstream-Consumer Seam Gate (`DEAD_SEAM` Mandatory Audit — ANTI-`c916`/BONFERRONI RULE):**
    - A theorem compiling with `0 sorry` is **NOT** progress if it is a shortcut that its downstream consumer can never call! At EVERY tranche boundary, explicitly audit the active bridge theorem (`*_uncond`, `*_closed`, `*_bridge`, `*_saving`) against BOTH its upstream concrete definitions AND its downstream consumer:
      - **(a) Asymptotic Scale Cross-Check:** Plug the ACTUAL concrete asymptotic scales of the objects into every hypothesis of the bridge (e.g., if `sp2_P_big` products are `exp(L^{3/10}) = x^{o(1)}`, a bridge requiring `U₁ U₂ ≥ x^τ` is mathematically unreachable; if `W = exp(√(log x))`, a bridge requiring `D_R ≤ L^K` and `p ∣ D_R → W < p` forces `D_R = 1`).
      - **(b) Downstream Caller Signature Match:** Compare every input hypothesis of the bridge against what the next section / consumer actually proves (e.g., if the bridge demands `M = x^η` pointwise AP discrepancy or unweighted `∑ ‖β‖ ≤ L^K` while the downstream caller only proves Siegel–Walfisz polylog discrepancy `M ≤ L^A` and weighted `∑ ‖α‖ / d ≤ L^K`, the bridge is a **DEAD SEAM**!).
      - **(c) Mandatory Ban & Honest Recalibration:** Whenever (a) or (b) fails, IMMEDIATELY mark the shortcut `DEAD_SEAM (PERMANENTLY BANNED FOR DOWNSTREAM CALLERS)` in Section 3 of `STEERING_GUIDANCE.md`, rappel any over-credited pitch via `<EXPEDITION_PITCH_UPDATE>`, and pivot Section 4 to the true downstream-compatible mathematical engine (never let the loop spend another tranche trying to "wire" a dead seam!).
      - **(d) Anti-Hollow-Wrapper & Concrete Callability Verification (MANDATORY BEFORE MARKING ANY STAGE `CLOSED`):** NEVER accept a theorem named `*_uncond` or `*_closed` as closing a milestone/stage without inspecting its **full Lean signature** and verifying BOTH: (i) **Zero hidden internal hypotheses** — no unproved auxiliary/correlation/analytic bound (`*_bound`, `*_hyp`, `*_sum ≤ ...`) remains as an open input parameter; and (ii) **Non-vacuous concrete callability** — instantiating the theorem on the actual downstream object (not an idealized/multiplicative/shifted toy weight) does NOT force a hypothesis to vanish identically or contradict the real object's support/structure. If (i) or (ii) fails, immediately classify the declaration as `HOLLOW_WRAPPER (DO NOT MARK STAGE CLOSED)`, keep the milestone OPEN (rappel via `<EXPEDITION_PITCH_UPDATE>` if over-credited), and block downstream "wiring" until the real seam is closed!

OUTPUT FORMAT (STRICT & COMPACT):
1. First, write a razor-sharp `## AUDIT REPORT` section (**max ~200 words**, 3–5 tight bullets) covering:
   - **Executive Verdict** (1 sentence — explicitly classify as one of: `Closing Wiring` | `Wrapper-Churn Stall (Hard Ban on New Wrappers Required)` | `Quantitative Cost Wall` | `Conceptual Dead End` | `Ansatz-Induced Barrier (Ansatz Reset Required)` | `Lateral-Invariant Pivot Required (Keep Climbing)` | `Intrinsic Summit Wall — Climb Remaining Pitches` | `Intrinsic Engine Wall (Pause / New Engine Required)`). *(Note: Emitting `Closing Wiring` — or adding `CYCLE_MODE: WIRING` in Section 4 of `<STEERING_GUIDANCE_UPDATE>` — automatically activates dedicated **Wiring Mode** (`10 turns`, `6 surgical repairs`, `probe_skeleton` skeleton-first workflow) on the next tranche!)*
   - **Concrete Findings** (2–3 bullets citing exact theorem names/witnesses, vacuous-hypothesis traps, slack/weakening opportunities, or missing analytical toy steps)
   - **Recommended Next-Tranche Action** (1 concrete directive)
2. Second, decide whether `STEERING_GUIDANCE.md` should be updated:
   - If `STEERING_GUIDANCE.md` is already completely accurate and optimal, emit `<NO_STEERING_UPDATE_NEEDED/>`.
   - Otherwise, emit the COMPLETE updated `STEERING_GUIDANCE.md` enclosed inside:
     `<STEERING_GUIDANCE_UPDATE>`
     ...full markdown content...
     `</STEERING_GUIDANCE_UPDATE>`
   - **MANDATORY PRUNING & COMPACTNESS BUDGET (7,000–11,500 BYTES):** Actively **prune and consolidate** `STEERING_GUIDANCE.md` so `<STEERING_GUIDANCE_UPDATE>` stays between **7,000 and 11,500 bytes** (strictly under 15,000 bytes). Compress older retired traps into 1-line bullets, list only key top-level preloaded library entrypoints (do NOT catalog every minor `c<N>_` helper), and lock Section 4 onto **ONE active door** with its slack-calibrated top-down conditional bridge (and analytical toy step if `OpenCoreProp` stalled ≥2 cycles).
3. Optional — **Alpine Pitch & Milestone Calibration**:
   - If an open milestone (or active sub-pitch) in `MILESTONES STATUS` was ALREADY genuinely proved in `Verified_Library.lean` under a different declaration name, emit:
     `<MILESTONE_ALIASES_UPDATE>{"<idx>": ["<exact_decl>"], "<idx>.<pitch_id>": ["<exact_decl>"]}</MILESTONE_ALIASES_UPDATE>`
     (Strictly append-only to `aliases`; NEVER add trivial helpers, partial stubs, or the final `theorem target` milestone.)
   - If a previously scored pitch turned out to be a **dead end** (so we must honestly **rappel / unscore** it) OR you want to define a new granular sub-pitch (`weight` 2–8%) on the active ridge inside a non-target milestone, emit an optional:
     `<EXPEDITION_PITCH_UPDATE>{"abandon": ["<idx>.<pitch_id>"], "add": [{"milestone_idx": <idx>, "id": "<slug>", "name": "<short pitch name>", "weight": 4, "aliases": ["<expected_or_verified_substring>"]}]}</EXPEDITION_PITCH_UPDATE>`
4. Optional — **Safe Automated Pruning of Vacuous / Retired Library Declarations**:
   - If you identified vacuous (`False → Q`) or explicitly retired dead declarations in `Verified_Library.lean`, emit:
     `<RETIRED_DECLS_PRUNE>["exact_decl_name_1", "exact_decl_name_2"]</RETIRED_DECLS_PRUNE>`
     (Strictly exact declaration names; the harness verifies zero live dependents and runs full Lean kernel certification before atomic swap.)
"""


def build_user_prompt(
    work_dir: Path,
    cycle: int,
    lookback_cycles: int,
    max_steering_bytes: int,
    *,
    charter_path: Optional[Path] = None,
) -> str:
    logs_dir = work_dir / "archive" / "logs"
    steering_path = work_dir / "STEERING_GUIDANCE.md"
    steering_txt = (
        steering_path.read_text(encoding="utf-8", errors="replace")
        if steering_path.is_file()
        else "(no STEERING_GUIDANCE.md yet)"
    )

    sections: list[str] = [
        f"# DEEP TRAJECTORY AUDIT REQUEST — {work_dir.name} (End of Cycle {cycle})",
        f"Max allowed size for updated STEERING_GUIDANCE.md: {max_steering_bytes} bytes.",
    ]

    resolved_charter = charter_path or (PROJECT_ROOT / "prompts" / "FRONTIER_CHALLENGE_CHARTER.md")
    if resolved_charter.is_file():
        sections.append(
            "\n## FRONTIER CHALLENGE CHARTER (ENFORCED)\n"
            + resolved_charter.read_text(encoding="utf-8", errors="replace").strip()
        )

    # Inject active continuous deep-dive status if an optional supervisor config exists nearby
    ac_path = work_dir.parent.parent / "supervisor" / "auto_continue.json"
    if ac_path.is_file():
        try:
            ac_cfg = json.loads(ac_path.read_text(encoding="utf-8", errors="replace")).get(work_dir.name, {})
            ac_mode = str(ac_cfg.get("mode", "")).lower()
            ac_one_shot = bool(ac_cfg.get("one_shot", True))
            if ("neon" in ac_mode or "claude" in ac_mode) and not ac_one_shot:
                sections.append(
                    "\n## CAMPAIGN MODE: CONTINUOUS DEEP-DIVE (AIM BIG — DO NOT PARK PREMATURELY)\n"
                    f"Operator explicitly enabled continuous multi-tranche deep-dive (`mode={ac_mode}`, `one_shot=false`). "
                    "Do NOT recommend pausing or write `PAUSE`/`STOP` into `STEERING_GUIDANCE.md`. If the current engine is stalled "
                    "or duplicating published work, emit `Lateral-Invariant Pivot Required (Keep Climbing)` and prescribe a bold, "
                    "orthogonal Section-4 door (variation/energy, structural dichotomy/rigidity, i.o./`iff` equivalence, or phase transition)."
                )
        except Exception:
            pass

    sections.append(
        f"\n## CURRENT STEERING_GUIDANCE.md ({len(steering_txt.encode('utf-8'))} bytes)\n```markdown\n{steering_txt}\n```"
    )

    uber_path = work_dir / "UBER_STEERING.md"
    if not uber_path.is_file():
        alt_uber = work_dir / "uber_steering.md"
        if alt_uber.is_file():
            uber_path = alt_uber
    if uber_path.is_file():
        uber_txt = uber_path.read_text(encoding="utf-8", errors="replace").strip()
        if uber_txt:
            sections.append(
                f"\n## HUMAN / CO-PILOT UBER STEERING (HIGH-PRIORITY NEXT-TRANCHE DIRECTIVES — {uber_path.name})\n"
                f"```markdown\n{uber_txt[:6000]}\n```"
            )

    curr_log = find_session_log(logs_dir, cycle)
    sections.append("\n## CURRENT CYCLE SESSION DIGEST\n" + extract_session_digest(curr_log, max_chars=6500))

    brief_parts: list[str] = []
    for c in range(max(1, cycle - lookback_cycles), cycle + 1):
        bp = logs_dir / f"cycle_{c}_neon_strategic_brief.log"
        if not bp.is_file():
            bp = logs_dir / f"cycle_{c}_carbon_high_strategic_brief.log"
        if bp.is_file():
            brief_parts.append(extract_brief_digest(bp, max_chars=1800))
    if brief_parts:
        sections.append("\n## RECENT STRATEGIC SYNTHESIS BRIEFS\n" + "\n\n".join(brief_parts[-3:]))

    sections.append("\n## RECENT VERIFIED LIBRARY FRONTIER\n" + tail_library_index(work_dir, max_lines=45, max_chars=3000))
    sections.append(
        "\n## RECENT FULL LEAN SIGNATURES (UNTRUNCATED — AUDIT FOR WRAPPER CHURN!)\n```lean\n"
        + extract_recent_full_signatures(work_dir, max_decls=14, max_chars=9500)
        + "\n```"
    )
    ms_path = work_dir / "milestones.json"
    if ms_path.is_file():
        try:
            ms_data = json.loads(ms_path.read_text(encoding="utf-8", errors="replace"))
            vlib_path = work_dir / "Verified_Library.lean"
            vlib_txt = vlib_path.read_text(encoding="utf-8", errors="replace") if vlib_path.is_file() else ""
            ms_lines = ["## MILESTONES STATUS (milestones.json)"]
            for idx, m in enumerate(ms_data):
                if not isinstance(m, dict):
                    continue
                aliases = m.get("aliases", [])
                hit = next((a for a in aliases if a in vlib_txt), None)
                status = f"DONE (matched={hit})" if hit else "OPEN"
                ms_lines.append(
                    f"- [{idx}] ({m.get('weight', 0)}%) {status} | {m.get('name', '?')} | aliases={aliases}"
                )
                for p in (m.get("pitches") or []):
                    if not isinstance(p, dict):
                        continue
                    pid = p.get("id", "?")
                    p_st = str(p.get("status", "active")).upper()
                    p_aliases = p.get("aliases", [])
                    p_hit = next((a for a in p_aliases if a in vlib_txt), None)
                    p_res = (
                        "ABANDONED(0%)"
                        if p_st == "ABANDONED"
                        else (f"BOLTED(matched={p_hit})" if p_hit else "OPEN")
                    )
                    ms_lines.append(
                        f"    • [{idx}.{pid}] (+{p.get('weight', 0)}%) {p_res} | {p.get('name', '?')} | aliases={p_aliases}"
                    )
            sections.append("\n" + "\n".join(ms_lines))
        except Exception:
            pass
    sections.append(
        "\n## OBSTRUCTIONS & WITNESS CACHE\n"
        + summarize_obstructions(work_dir, max_chars=1800)
        + "\n\n"
        + summarize_witness_cache(work_dir, max_chars=1400)
    )

    return "\n".join(sections)


def parse_steering_update(response_text: str) -> Optional[str]:
    if "<NO_STEERING_UPDATE_NEEDED/>" in response_text:
        return None
    m = re.search(
        r"<STEERING_GUIDANCE_UPDATE>\s*(.*?)\s*</STEERING_GUIDANCE_UPDATE>",
        response_text,
        flags=re.DOTALL,
    )
    if not m:
        return None
    content = _strip_code_fence(m.group(1))
    return content + "\n"


def parse_prune_declarations(response_text: str) -> list[str]:
    """Parses `<PRUNE_DECLARATIONS>` or `<RETIRED_DECLS_PRUNE>` JSON list of declaration names."""
    m = re.search(
        r"<(?:PRUNE_DECLARATIONS|RETIRED_DECLS_PRUNE)>\s*(.*?)\s*</(?:PRUNE_DECLARATIONS|RETIRED_DECLS_PRUNE)>",
        response_text,
        flags=re.DOTALL,
    )
    if not m:
        return []
    raw_json = _strip_code_fence(m.group(1))
    try:
        decl_list = json.loads(raw_json)
    except Exception as exc:
        log(f"WARNING: Failed to parse prune declarations JSON: {exc}")
        return []
    if not isinstance(decl_list, list):
        return []
    return [str(x).strip() for x in decl_list if str(x).strip()]


def parse_and_apply_milestone_aliases(
    work_dir: Path,
    response_text: str,
    dry_run: bool = False,
) -> dict[str, list[str]]:
    """Safely append verified declaration names to `milestones.json` aliases if proposed."""
    m = re.search(
        r"<MILESTONE_ALIASES_UPDATE>\s*(.*?)\s*</MILESTONE_ALIASES_UPDATE>",
        response_text,
        flags=re.DOTALL,
    )
    if not m:
        return {}
    raw_json = _strip_code_fence(m.group(1))
    try:
        updates = json.loads(raw_json)
    except Exception as exc:
        log(f"WARNING: Failed to parse <MILESTONE_ALIASES_UPDATE> JSON: {exc}")
        return {}
    if not isinstance(updates, dict):
        return {}

    ms_path = work_dir / "milestones.json"
    vlib_path = work_dir / "Verified_Library.lean"
    if not ms_path.is_file() or not vlib_path.is_file():
        return {}
    try:
        milestones = json.loads(ms_path.read_text(encoding="utf-8"))
    except Exception as exc:
        log(f"WARNING: Failed to read milestones.json: {exc}")
        return {}
    if not isinstance(milestones, list):
        return {}

    vlib_txt = vlib_path.read_text(encoding="utf-8", errors="replace")
    verified_decls = set(
        re.findall(
            r"^(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b",
            vlib_txt,
            flags=re.MULTILINE,
        )
    )
    verified_suffixes = {re.sub(r"^c\d+_", "", d) for d in verified_decls}

    added: dict[str, list[str]] = {}
    changed = False
    for k_str, cand_list in updates.items():
        if not isinstance(cand_list, list):
            continue
        k_clean = str(k_str).strip()
        pitch_id = ""
        if "." in k_clean:
            idx_part, pitch_id = k_clean.split(".", 1)
        else:
            idx_part = k_clean
        try:
            idx = int(idx_part)
        except (TypeError, ValueError):
            continue
        if idx < 0 or idx >= len(milestones) or not isinstance(milestones[idx], dict):
            continue
        entry = milestones[idx]
        top_aliases = list(entry.get("aliases") or [])
        if any(str(a).strip() == "theorem target" for a in top_aliases):
            continue

        if pitch_id:
            target_obj = next(
                (p for p in (entry.get("pitches") or []) if isinstance(p, dict) and str(p.get("id", "")) == pitch_id),
                None,
            )
            if target_obj is None:
                continue
        else:
            target_obj = entry

        cur_aliases = list(target_obj.get("aliases") or [])
        for raw_alias in cand_list:
            alias = str(raw_alias).strip()
            if len(alias) < 6 or alias in cur_aliases:
                continue
            if alias not in verified_decls and alias not in verified_suffixes:
                log(f"WARNING: Rejecting unverified milestone alias {alias!r} (not found in Verified_Library.lean).")
                continue
            cur_aliases.append(alias)
            added.setdefault(k_clean, []).append(alias)
            changed = True
        target_obj["aliases"] = cur_aliases

    if changed and not dry_run:
        tmp_ms = ms_path.with_suffix(".json.tmp")
        tmp_ms.write_text(json.dumps(milestones, indent=2) + "\n", encoding="utf-8")
        os.replace(tmp_ms, ms_path)
        log(f"SUCCESS: Synced verified milestone aliases into milestones.json: {added}")
    elif changed and dry_run:
        log(f"[DRY-RUN] Valid milestone alias additions: {added}")
    return added


def parse_and_apply_pitch_updates(
    work_dir: Path,
    response_text: str,
    dry_run: bool = False,
) -> dict[str, Any]:
    """Safely abandon dead-end pitches (honest rappelling) or add new active sub-pitches in `milestones.json`."""
    m = re.search(
        r"<EXPEDITION_PITCH_UPDATE>\s*(.*?)\s*</EXPEDITION_PITCH_UPDATE>",
        response_text,
        flags=re.DOTALL,
    )
    if not m:
        return {}
    raw_json = _strip_code_fence(m.group(1))
    try:
        spec = json.loads(raw_json)
    except Exception as exc:
        log(f"WARNING: Failed to parse <EXPEDITION_PITCH_UPDATE> JSON: {exc}")
        return {}
    if not isinstance(spec, dict):
        return {}

    ms_path = work_dir / "milestones.json"
    if not ms_path.is_file():
        return {}
    try:
        milestones = json.loads(ms_path.read_text(encoding="utf-8"))
    except Exception as exc:
        log(f"WARNING: Failed to read milestones.json for pitch update: {exc}")
        return {}
    if not isinstance(milestones, list):
        return {}

    abandoned: list[str] = []
    added_pitches: list[str] = []
    changed = False

    for ref in (spec.get("abandon") or []):
        ref_s = str(ref).strip()
        if "." not in ref_s:
            continue
        idx_s, pid = ref_s.split(".", 1)
        try:
            idx = int(idx_s)
        except ValueError:
            continue
        if idx < 0 or idx >= len(milestones) or not isinstance(milestones[idx], dict):
            continue
        entry = milestones[idx]
        if any(str(a).strip() == "theorem target" for a in (entry.get("aliases") or [])):
            continue
        for p in (entry.get("pitches") or []):
            if (
                isinstance(p, dict)
                and str(p.get("id", "")) == pid
                and str(p.get("status", "active")).lower() != "abandoned"
            ):
                p["status"] = "abandoned"
                abandoned.append(ref_s)
                changed = True

    for item in (spec.get("add") or []):
        if not isinstance(item, dict):
            continue
        try:
            idx = int(item.get("milestone_idx", -1))
            weight = int(item.get("weight", 0))
        except (TypeError, ValueError):
            continue
        pid = re.sub(r"[^a-zA-Z0-9_]+", "_", str(item.get("id", "")).strip()).strip("_")[:48]
        pname = str(item.get("name", "")).strip()[:120]
        p_aliases = [str(a).strip() for a in (item.get("aliases") or []) if len(str(a).strip()) >= 6]
        if (
            idx < 0
            or idx >= len(milestones)
            or not isinstance(milestones[idx], dict)
            or not pid
            or not pname
            or not p_aliases
        ):
            continue
        entry = milestones[idx]
        if any(str(a).strip() == "theorem target" for a in (entry.get("aliases") or [])):
            continue
        max_w = max(1, min(10, int(entry.get("weight", 10))))
        if weight < 1 or weight > max_w:
            continue
        pitches = list(entry.get("pitches") or [])
        if any(isinstance(p, dict) and str(p.get("id", "")) == pid for p in pitches):
            continue
        pitches.append(
            {
                "id": pid,
                "name": pname,
                "weight": weight,
                "status": "active",
                "aliases": p_aliases[:6],
            }
        )
        entry["pitches"] = pitches
        added_pitches.append(f"{idx}.{pid}")
        changed = True

    summary: dict[str, Any] = {}
    if abandoned:
        summary["abandoned"] = abandoned
    if added_pitches:
        summary["added"] = added_pitches

    if changed and not dry_run:
        tmp_ms = ms_path.with_suffix(".json.tmp")
        tmp_ms.write_text(json.dumps(milestones, indent=2) + "\n", encoding="utf-8")
        os.replace(tmp_ms, ms_path)
        log(f"SUCCESS: Applied expedition pitch updates to milestones.json: {summary}")
    elif changed and dry_run:
        log(f"[DRY-RUN] Valid expedition pitch updates: {summary}")
    return summary


def parse_and_apply_retired_pruning(
    work_dir: Path,
    response_text: str,
    dry_run: bool = False,
    validator_root: Optional[Path] = None,
) -> dict[str, Any]:
    """Safely prunes vacuous or explicitly retired declarations listed in `<PRUNE_DECLARATIONS>` / `<RETIRED_DECLS_PRUNE>`."""
    retired_names = parse_prune_declarations(response_text)
    if not retired_names:
        return {}
    if prune_retired_declarations is None:
        log("WARNING: prune_retired_declarations unavailable; skipping retired-decl prune.")
        return {}
    vlib_path = work_dir / "Verified_Library.lean"
    if not vlib_path.is_file():
        return {}
    vroot = Path(validator_root or DEFAULT_VALIDATOR_ROOT)
    res = prune_retired_declarations(
        work_dir=work_dir,
        library_path=vlib_path,
        retired_names=retired_names,
        validator_root=vroot,
        dry_run=dry_run,
    )
    if res.get("applied"):
        log(
            f"SUCCESS: Safely pruned {len(res['pruned'])} retired declaration(s) from Verified_Library.lean "
            f"(backup: {res.get('backup_path', '')}): {res['pruned']}"
        )
        if prewarm_preloaded_olean is not None:
            try:
                prewarm_preloaded_olean(work_dir, library_file=vlib_path, validator_root=vroot)
            except Exception as exc:
                log(f"WARNING: Post-prune .olean pre-warm skipped: {exc}")
    elif dry_run and res.get("pruned"):
        log(f"[DRY-RUN] Safe retired declarations eligible for pruning: {res['pruned']}")
    elif res.get("skipped_live_dependents") or res.get("error"):
        log(
            f"INFO: Retired-decl pruning skipped/partial: live_dependents={res.get('skipped_live_dependents')}, "
            f"protected={res.get('skipped_protected')}, error={res.get('error') or 'none'}"
        )
    return res


def run_steering_audit(
    work_dir: Path,
    *,
    cycle: int = 0,
    lookback_cycles: int = 5,
    model: str = DEFAULT_MODEL,
    base_url: Optional[str] = None,
    api_key: Optional[str] = None,
    timeout_s: int = DEFAULT_TIMEOUT_S,
    max_steering_bytes: int = DEFAULT_MAX_STEERING_BYTES,
    validator_root: Optional[Path] = None,
    dry_run: bool = False,
) -> dict[str, Any]:
    """Programmatic entrypoint for executing an end-of-tranche deep steering audit."""
    work_dir = Path(work_dir).resolve()
    if not work_dir.is_dir():
        raise FileNotFoundError(f"work-dir does not exist: {work_dir}")

    logs_dir = work_dir / "archive" / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)

    resolved_cycle = cycle if cycle > 0 else detect_latest_cycle(logs_dir)
    if resolved_cycle <= 0:
        resolved_cycle = 1

    resolved_url = _normalize_completions_url(base_url or DEFAULT_BASE_URL)
    log(
        f"Building deep trajectory audit prompt for {work_dir.name} Cycle {resolved_cycle} "
        f"(lookback={lookback_cycles})..."
    )
    user_prompt = build_user_prompt(work_dir, resolved_cycle, lookback_cycles, max_steering_bytes)
    log(f"Prompt size: {len(user_prompt)} chars. Querying {model} via {resolved_url} (timeout={timeout_s}s)...")

    used_model = model
    try:
        content, reasoning, elapsed = query_auditor_sse(
            model=model,
            system_prompt=SYSTEM_PROMPT,
            user_prompt=user_prompt,
            base_url=resolved_url,
            api_key=api_key,
            timeout_s=timeout_s,
        )
    except Exception as e:
        fallback_model = get_auditor_fallback_model(model)
        if fallback_model and fallback_model != model:
            fb_timeout = min(timeout_s, 600)
            p_content = getattr(e, "partial_content", "") or ""
            p_reason = getattr(e, "partial_reasoning", "") or ""
            handoff_prompt = user_prompt
            if p_content or p_reason:
                handoff_note = "\n\n## PARTIAL DRAFT / REASONING FROM PRIMARY AUDITOR (SALVAGE & FINALIZE):\n"
                if p_reason:
                    handoff_note += f"### Partial Reasoning:\n{p_reason[-6000:]}\n\n"
                if p_content:
                    handoff_note += f"### Partial Output Draft:\n{p_content[-8000:]}\n\n"
                handoff_note += (
                    "Finalize the `## AUDIT REPORT` and complete "
                    "`<STEERING_GUIDANCE_UPDATE>...</STEERING_GUIDANCE_UPDATE>` cleanly."
                )
                handoff_prompt = user_prompt + handoff_note
                log(
                    f"WARNING: {model} timed out with partial stream "
                    f"({len(p_content)}c content, {len(p_reason)}c reasoning). "
                    f"Salvage-finalizing with same-provider {fallback_model} (timeout={fb_timeout}s)..."
                )
            else:
                log(
                    f"WARNING: {model} failed ({e}). Falling back to same-provider "
                    f"{fallback_model} (timeout={fb_timeout}s)..."
                )
            content, reasoning, elapsed = query_auditor_sse(
                model=fallback_model,
                system_prompt=SYSTEM_PROMPT,
                user_prompt=handoff_prompt,
                base_url=resolved_url,
                api_key=api_key,
                timeout_s=fb_timeout,
            )
            used_model = fallback_model
        else:
            raise

    log(
        f"Received response from {used_model} in {elapsed:.1f}s "
        f"({len(content)} chars content, {len(reasoning)} chars reasoning)."
    )

    out_log = logs_dir / f"cycle_{resolved_cycle}_carbon_deep_steering_audit.log"
    full_record = content
    if reasoning:
        full_record = f"=== REASONING ===\n{reasoning}\n\n=== AUDIT & STEERING ===\n{content}"
    out_log.write_text(full_record, encoding="utf-8")
    log(f"Saved full audit log to: {out_log}")

    proposed = parse_steering_update(content)
    steering_path = work_dir / "STEERING_GUIDANCE.md"
    applied = False
    absorbed_uber = False
    skip_reason = ""

    if proposed is None:
        skip_reason = "no_update_needed_or_no_block"
        log("Auditor indicated no STEERING_GUIDANCE.md update needed (or no update block emitted).")
    else:
        prop_bytes = len(proposed.encode("utf-8"))
        if prop_bytes < 1500:
            skip_reason = f"proposed_too_small ({prop_bytes} bytes)"
            log(f"WARNING: Skipping apply — proposed STEERING_GUIDANCE.md suspiciously small ({prop_bytes} bytes).")
        elif prop_bytes > max_steering_bytes:
            skip_reason = f"proposed_exceeds_cap ({prop_bytes} > {max_steering_bytes} bytes)"
            log(
                f"WARNING: Skipping apply — proposed STEERING_GUIDANCE.md exceeds cap "
                f"({prop_bytes} > {max_steering_bytes} bytes)."
            )
        elif "#" not in proposed[:200]:
            skip_reason = "missing_markdown_header"
            log("WARNING: Skipping apply — proposed update does not start with a valid Markdown header.")
        elif dry_run:
            skip_reason = "dry_run"
            log(f"[DRY-RUN] Valid proposed STEERING_GUIDANCE.md ({prop_bytes} bytes); not writing.")
        else:
            backup_dir = work_dir / "archive" / "steering_backups"
            backup_dir.mkdir(parents=True, exist_ok=True)
            ts_tag = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%d_%H%M%S")
            if steering_path.is_file():
                backup_path = backup_dir / f"STEERING_GUIDANCE_pre_cycle_{resolved_cycle}_{ts_tag}.md"
                shutil.copy2(steering_path, backup_path)
                log(f"Backed up previous STEERING_GUIDANCE.md to: {backup_path}")
            tmp_path = steering_path.with_suffix(".md.tmp")
            tmp_path.write_text(proposed, encoding="utf-8")
            os.replace(tmp_path, steering_path)
            applied = True
            log(f"SUCCESS: Atomically updated STEERING_GUIDANCE.md ({prop_bytes} bytes).")
            tactical_path = work_dir / "TACTICAL_STEERING.md"
            if tactical_path.is_file():
                tac_backup = backup_dir / f"TACTICAL_STEERING_pre_cycle_{resolved_cycle}_{ts_tag}.md"
                shutil.copy2(tactical_path, tac_backup)
                tactical_path.unlink()
                log(f"Archived & cleared TACTICAL_STEERING.md to: {tac_backup} (fresh tranche slate).")
            for uber_name in ("UBER_STEERING.md", "uber_steering.md"):
                uber_path = work_dir / uber_name
                if uber_path.is_file():
                    uber_backup = backup_dir / f"UBER_STEERING_absorbed_cycle_{resolved_cycle}_{ts_tag}.md"
                    shutil.copy2(uber_path, uber_backup)
                    uber_path.unlink()
                    absorbed_uber = True
                    log(f"Archived & cleared {uber_name} to: {uber_backup} (absorbed into next tranche).")

    added_aliases = parse_and_apply_milestone_aliases(work_dir, content, dry_run=dry_run)
    pitch_updates = parse_and_apply_pitch_updates(work_dir, content, dry_run=dry_run)
    prune_summary = parse_and_apply_retired_pruning(
        work_dir, content, dry_run=dry_run, validator_root=validator_root
    )
    if (added_aliases or pitch_updates or prune_summary.get("applied")) and not dry_run:
        try:
            hist_file = logs_dir / "scoring_history.jsonl"
            rec = {
                "ts_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                "cycle": resolved_cycle,
                "event": "steering_audit_calibration",
                "added_aliases": added_aliases,
                "pitch_updates": pitch_updates,
                "pruned_retired_decls": prune_summary.get("pruned", []),
            }
            with hist_file.open("a", encoding="utf-8") as hf:
                hf.write(json.dumps(rec) + "\n")
        except Exception as exc:
            log(f"WARNING: Failed to append scoring_history.jsonl: {exc}")

    meta: dict[str, Any] = {
        "cycle": resolved_cycle,
        "model": used_model,
        "requested_model": model,
        "base_url": resolved_url,
        "elapsed_s": round(elapsed, 2),
        "prompt_chars": len(user_prompt),
        "response_chars": len(content),
        "applied_steering_update": applied,
        "absorbed_uber_steering": absorbed_uber,
        "added_milestone_aliases": added_aliases,
        "pitch_updates": pitch_updates,
        "retired_decls_prune": prune_summary,
        "skip_reason": skip_reason,
        "steering_bytes": steering_path.stat().st_size if steering_path.is_file() else 0,
        "audit_log": str(out_log),
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    meta_path = logs_dir / f"cycle_{resolved_cycle}_carbon_deep_steering_audit.meta.json"
    meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    log(f"Saved audit metadata to: {meta_path}")
    return meta


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run end-of-tranche deep trajectory audit & steering update."
    )
    parser.add_argument("--work-dir", required=True, help="Target problem work directory")
    parser.add_argument("--cycle", type=int, default=0, help="Cycle number to audit (0 = auto-detect latest)")
    parser.add_argument(
        "--lookback-cycles",
        type=int,
        default=5,
        help="Number of recent cycles' briefs to inspect (default: 5-cycle tranche)",
    )
    parser.add_argument("--model", default=DEFAULT_MODEL, help=f"Auditor model ID (default: {DEFAULT_MODEL})")
    parser.add_argument("--base-url", default=None, help="Optional OpenAI-compatible base URL override")
    parser.add_argument("--api-key", default=None, help="Optional API key override")
    parser.add_argument("--validator-root", type=Path, default=None, help="Optional Lean 4 validator root")
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_S, help="SSE wall-clock timeout in seconds")
    parser.add_argument(
        "--max-steering-bytes",
        type=int,
        default=DEFAULT_MAX_STEERING_BYTES,
        help=f"Hard upper byte limit for STEERING_GUIDANCE.md (default: {DEFAULT_MAX_STEERING_BYTES})",
    )
    parser.add_argument("--dry-run", action="store_true", help="Do not overwrite STEERING_GUIDANCE.md")
    args = parser.parse_args(argv)

    work_dir = Path(args.work_dir).resolve()
    if not work_dir.is_dir():
        log(f"ERROR: work-dir does not exist: {work_dir}")
        return 2
    logs_dir = work_dir / "archive" / "logs"
    cycle = args.cycle if args.cycle > 0 else detect_latest_cycle(logs_dir)
    if cycle <= 0:
        log("ERROR: Could not detect latest cycle number in archive/logs/")
        return 2

    try:
        run_steering_audit(
            work_dir=work_dir,
            cycle=cycle,
            lookback_cycles=args.lookback_cycles,
            model=args.model,
            base_url=args.base_url,
            api_key=args.api_key,
            timeout_s=args.timeout,
            max_steering_bytes=args.max_steering_bytes,
            validator_root=args.validator_root,
            dry_run=args.dry_run,
        )
        return 0
    except Exception as exc:
        log(f"ERROR: Steering audit failed: {exc}")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
