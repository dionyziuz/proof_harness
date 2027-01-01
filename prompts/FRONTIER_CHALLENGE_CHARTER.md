# Proof-Harness Frontier Challenge Charter (`FRONTIER_CHALLENGE_CHARTER.md`)

This charter is **mechanically enforced** by `scripts/preflight_challenge.py` (CLI & Web API), `core_engine/campaign_runner.py`, and `data/personal/numbertheory/carbon_deep_steering_audit.py`.

## 1. Two Explicit Campaign Modes

Proof-Harness supports two distinct, equally valid modes — never confuse one for the other:

1. **`formalization` Mode (Default):**
   - Goal: Machine-verify known theorems, published manuscripts, or reusable Lean 4 + Mathlib foundations (`0 sorry`, standard axioms only).
   - Preflight behavior: Passes cleanly as long as `Challenge.lean` and `TestLemmas.lean` compile with valid metadata — **no open conjecture required**.
2. **`frontier` Mode (Hard-Enforced Anti-Cowardice Gate):**
   - Activated when ANY of the following is set:
     - CLI: `--campaign-mode frontier`
     - Campaign config / task JSON: `"campaign_mode": "frontier"`
     - `Challenge.lean` header comment: `-- CAMPAIGN_MODE: FRONTIER`
   - Goal: Attack genuinely **open, unsolved-on-paper mathematical walls** (formalizing stepping-stone theorems along the way is encouraged, as long as the climax targets push strictly beyond known published results).
   - Preflight behavior (**HARD FAIL if violated**): `Challenge.lean` MUST contain explicit target-level classification comments tagging every climax target as `[OPEN-FRONTIER WALL]` (with a cited literature boundary), and may tag scaffolding targets as `[STEPPING-STONE]`:
     ```lean
     -- CAMPAIGN_MODE: FRONTIER
     -- [STEPPING-STONE] target_67: Arbitrary-dim JRSWW (2018) rotated-Petz recovery
     -- [OPEN-FRONTIER WALL] target_68: Sharp non-commuting Petz-stability gap beyond Carlen-Vershynina (2020)
     ```
   - If `campaign_mode == "frontier"` and **zero** targets are tagged `[OPEN-FRONTIER WALL]`, preflight **HARD FAILS (`ok = False`, exit code `1`)** and blocks campaign launch!

## 1.5. Stage-0 Problem Validity & Climbability Sweet-Spot Rubric

Before locking `Challenge.lean` for any new `frontier` campaign, evaluate every candidate `[OPEN-FRONTIER WALL]` target against this **3-Zone Climbability Rubric** and **Counterexample Gate**:

1. **Zone 1 — Too Easy (Scaffolding Only):** Known textbook/elementary bounds closable in `< 10` cycles on `standard` tier. Permitted as `[STEPPING-STONE]` targets or in `formalization` mode; **never** disguise as a climax `[OPEN-FRONTIER WALL]`.
2. **Zone 2 — The Frontier Sweet Spot (TARGET THIS!):** Deep, world-first Lean 4 walls where a genuine analytic/algebraic proof mechanism *exists* (e.g., complex interpolation + Carathéodory for finite-mixture JRSWW–Pinsker; Matomäki–Radziwiłł + van der Corput for Smooth Shifted Primes; recursive separator cutting for quadratic non-planar BPT; constructive dual HJB certificates), AND/OR sharp new quantitative constant/threshold improvements — hard enough that nobody else has proved it in Lean 4, yet **climbable to 100%**.
3. **Zone 3 — Unclimbable Classical Brick Wall (Lateral-Harvest Only):** Open conjectures with no known proof mechanism on Earth (e.g., full Erdős #243/#257/#699). Only enter with an explicit **Lateral-Invariant Harvest** charter (targeting new publishable phase transitions, dichotomies, or sharpness bounds on the ridge rather than frontal brute force).
4. **Mandatory Stage-0 Counterexample Stress Test:** Before launching Cycle 1, test every proposed frontier inequality on **extremal / boundary constructions** (e.g., embedding a linear-rate code on a 1D strip of a 2D grid, or testing `t = 0` vs `t ≠ 0` non-commuting density matrices) to verify the statement is **100% mathematically true** before spending a single prover cycle!

## 2. Tranche Audit Enforcement (Anti-Drift & Anti-Hollow-Milestone Rules)

During End-of-Tranche Deep Audits of any campaign:
- **Anti-Drift Rule:** Verify whether the prover is actually climbing toward the `[OPEN-FRONTIER WALL]` target(s) rather than endlessly polishing `[STEPPING-STONE]` formalizations or weakening the climax goal.
- **Anti-Hollow-Milestone & Downstream-Callability Rule:** NEVER mark a stage or milestone `CLOSED` based on theorem name (`*_uncond`, `*_closed`) or `0 sorry` alone. Inspect the theorem's full Lean signature to verify (a) **zero hidden internal hypotheses** (no unproved analytic/correlation/auxiliary bounds left as open input parameters) and (b) **concrete downstream callability** (hypotheses match the real downstream object without forcing vacuous/zero support or idealized structure). Any wrapper failing (a) or (b) MUST be flagged `HOLLOW_WRAPPER` and kept OPEN until concretely discharged.
- If a genuine open wall blocks direct closure, **never weaken the target** — invoke Lateral-Invariant Pivoting (variation/energy, structural dichotomies, sharp phase transitions, counterexample/tightness families) to harvest genuinely new, publishable theorems on the ridge.
