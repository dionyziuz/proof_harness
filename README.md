# Proof-Harness (`proof_harness`) 📐

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-11-000039.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039) [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-12-000071.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000071)

> **What it is:** a system that wraps a language model in a checking loop so it can prove hard math theorems. Every step is verified with real math tools, the system remembers what worked, and a second pass tries to break the proof before it counts.
>
> **What it did:** on 300 research-level problems, a 27B open model on a single GPU went from 12.7% to 26.7% solved, Muse from 22% to 46.3%, Gemini Flash from 33.7% to 55.3%. The loop fixed 16–33% of the problems each model got wrong on its own.
>
> **Read the story:** [Scale the Model, Scale the Harness](https://generativeai.pub/scale-the-model-scale-the-harness-unlocking-a-2-leap-in-mathematical-reasoning-231314ab3ea7) — published in Generative AI on Medium. All test results are public in `data/eval_results/`.

**Proof-Harness** is an open-source neuro-symbolic mathematical reasoning engine, autonomous theorem prover, and zero-trust deterministic Python/Lean execution harness.

Autonomous reasoning systems tackling research-level mathematics face three foundational challenges: **(1) Symbolic Verification Bottlenecks** (statistical next-token prediction alone cannot deterministically guarantee whether delicate multi-step algebraic derivations, inequality directions, and boundary cases hold), **(2) Continual Learning without Fine-Tuning** (the need to accumulate and specialize domain knowledge from solved problems across sessions without expensive model retraining), and **(3) Long-Horizon Search Governance** (when tackling stubborn open problems, extended reasoning can drift into cognitive perseveration—spending excessive tokens patching a flawed intermediate lemma rather than stepping back to explore alternative reductions, or running indefinitely without inspectable interim milestones).

**Proof-Harness (`proof_harness`)** addresses all three challenges by combining **seven-role cognitive partitioning** with three foundational pillars:
1. **The Zero-Trust Deterministic Mathematical Kernel Engine (`core_engine/kernel.py`, `core_engine/prover_kernel.py`, `core_engine/math_tools.py`, `core_engine/state_machine.py`)**: Dual-isolated, 3-layer airgapped symbolic and numerical execution kernels (`PersistentMathKernel` and ephemeral `AuditorKernel`) that provide **immediate accuracy and soundness verification**. Every claim is tested deterministically using **`SymPy`**, **`Z3`**, **50-digit `mpmath`**, **`NetworkX`**, specialized domain extensions (topology, planar duals, quantum CPTP channels, PSD operator inequalities), honest three-valued empirical semantics (`holds_on_samples`), Rule 11 anti-brute-force analytical ceilings (`guarded_range` ≤ 200,000), and a formal **Epistemic State Machine** (`MathStateMachine`) that automatically revokes fragile invariants under conditioning or restriction.
2. **The CoALA Heuristics & Continuous Domain Learning Engine (`core_engine/memory.py`, `core_engine/heuristic_validation.py`, `core_engine/remediation.py`)**: A continual learning architecture grounded in *Cognitive Architectures for Language Agents* (CoALA) where the harness **learns by solving over time**—distilling verified universal strategies (Procedural Memory) and failure post-mortems (Episodic Memory) into role-isolated vector embeddings in vector memory, governed by automated heuristic validation and sanitization. As practitioners and researchers use the harness to prove theorems across vertical domains, the system compounds domain intelligence through vector embeddings—with zero LLM weight fine-tuning.
3. **The Configurable Bounded Constraint & Human-in-the-Loop Governance Engine (`core_engine/compactor.py`, `core_engine/prover.py`, `core_engine/prover_auditor.py`, `core_engine/judging/`)**: Mathematical reasoning is treated as a **strictly bounded, adversarial search under resource limits**. The harness prevents models from thinking indefinitely through fully configurable spatial token leashes (calibrated reference defaults: `PROVER_COMPACTOR_MAX_CONTEXT_TOKENS=48000`, `PROVER_COMPACTOR_RESERVE_TOKENS=16000`), bounded cognitive thinking token budgets (`PROVER_THINKING_BUDGET=24576`, tunable to model verbosity), configurable iteration budgets (reference tournament: `PROVER_MAX_ITERATIONS=8`, Turns 1..8 Standard $\to$ Overtime Gate $\ge 0.35$ $\to$ Turns 9..12 Overtime $\to$ Forced Emission), in-the-loop adversarial auditing with score-gated repair routing (Surgical Repair for validity $\ge 0.40$, Early Acceptance for $\ge 0.70$), automated **anti-perseveration reductive pivots** (forcibly purging refuted mathematical premises from memory when an approach collapses), and **granular JSON checkpointing** (`checkpoints/*.ckpt.json`) that allows human researchers to inspect partial proofs on open problems, pause loss-free via SIGINT, and resume anytime with zero wasted compute.

📄 **Technical Papers & Deep Dives:**
- **Long-Horizon Harness Field Guide:** [`docs/articles/climbing-sideways-how-ai-harnesses-discover-new-math.md`](docs/articles/climbing-sideways-how-ai-harnesses-discover-new-math.md) (*Climbing Sideways: What 137 Human-Guided Cycles Taught Us About Building AI Harnesses That Discover New Math* — Systems-engineering lessons on compiler-verified memory, multi-timescale control loops, lateral pivoting, and human-in-the-loop governance from Erdős #243 and #263)
- **Flagship Benchmark Article:** [`docs/articles/the-2x-law-of-cognitive-scaffolding.md`](docs/articles/the-2x-law-of-cognitive-scaffolding.md) (*Scale the Model, Scale the Harness: Unlocking a 2× Leap in Mathematical Reasoning* — Empirical scaling dynamics, error-reduction cuts, and harness multipliers across Qwen-3.8-27B, Meta Muse 1.3, and Gemini 3.8 Flash on TCS-300)
- **The Architecture of Bounded Reasoning:** [`docs/articles/stop-thinking-forever-the-architecture-of-bounded-mathematical-reasoning.md`](docs/articles/stop-thinking-forever-the-architecture-of-bounded-mathematical-reasoning.md) (*Stop Thinking Forever: The Architecture of Bounded Mathematical Reasoning* — Why unconstrained reasoning models loop into multi-day black holes, how configurable constraints and reductive pivots force convergence, and orchestrating human-in-the-loop oversight on open research problems)
- **Deterministic Kernel Architecture:** [`docs/articles/how-an-agent-harness-unlocks-llm-math-reasoning.md`](docs/articles/how-an-agent-harness-unlocks-llm-math-reasoning.md) (*How an Agent Harness Unlocks LLM Mathematical Reasoning* — Engineering walk-through of the zero-trust Python/SymPy/Z3 execution kernel, continuous heuristic memory, and local 27B model deployment)
- **Verified Standalone Lean 4 Proofs (`0 sorry`, Mathlib-only, standard axioms):** [`verified_proofs/`](verified_proofs/README.md)
  - [`SylvesterSchur.lean`](verified_proofs/SylvesterSchur.lean) — Elementary pure-`ℕ` proof of the **Sylvester–Schur theorem** (`74` decls).
  - [`PolyaVinogradov.lean`](verified_proofs/PolyaVinogradov.lean) — Self-contained **Pólya–Vinogradov inequality** & primitive Gauss sum modulus (adapted from `grh-compact`, Apache 2.0).
  - [`Erdos49OppermannBarrier.lean`](verified_proofs/Erdos49OppermannBarrier.lean) — **Erdős Problem #49** (`152` decls): unconditional proof that `Erdos49.variants.primes_maximal` implies **Oppermann's 1877 conjecture** at every prime.
  - [`Erdos467PrimeCoverBounds.lean`](verified_proofs/Erdos467PrimeCoverBounds.lean) — **Erdős Problem #467** (`102` decls): greedy/sequential prime congruence-cover API, Chung–Erdős & multi-hit bounds, small-$x$ obstructions (`x=100`), Rankin smooth-number upper bounds, and Chebyshev central-binomial lower bounds.
  - [`Erdos545RamseyCompleteBounds.lean`](verified_proofs/Erdos545RamseyCompleteBounds.lean) — **Erdős Problem #545 (Erdős–Graham, 1975)** (`60` decls): diagonal Ramsey monotonicity, Erdős–Szekeres, small-vertex closures, Erdős (1947) exponential lower bound on `R(K_n)`, and split-graph upper bounds.
  - [`Erdos789SubsetSumBounds.lean`](verified_proofs/Erdos789SubsetSumBounds.lean) — **Erdős Problem #789** (`140` decls): unconditional **Korsky-class lower bound** `Ω(√(n · log log n / log n)) ≤ h(n) ≤ O(√n)`, full **Petridis induction**, and sharp `Ω(√n)` for all small-doubling, low-height, and effective-corank `b ≥ log₂ m` sets.
  - [`Erdos774DissociatedBounds.lean`](verified_proofs/Erdos774DissociatedBounds.lean) — **Erdős Problem #774 (Pisier, 1983)** (`109` decls): ultrafilter / Tychonoff compactness reduction, non-matroidality witness, logarithmic density & greedy log coloring, divisible-block & bounded-dyadic-density finite covers, and linear-independence bridges.
  - [`Erdos151CliqueTransversal.lean`](verified_proofs/Erdos151CliqueTransversal.lean) — **Erdős Problem #151** (`420` decls, `26` cycles): exact triangle-free closure, unconditional **beyond-`√(2n)` bound** `τ_C(G) ≤ n - (√2 + 10⁻⁴)√n`, Witness-Partition Edge-Clearing, **pure-`ℕ` Shearer (1995) `H(n) = Ω(√(n log₂ n))`**, `C_4`-free & `K_4`-free `ω(√n)` capstones, and exact Ramsey closures (`n ≤ 22`, `{26, 27}`, `H(37) ≤ 9`, `H(70) ≤ 16`).
  - [`Erdos893MersenneFermatBarrier.lean`](verified_proofs/Erdos893MersenneFermatBarrier.lean) — **Erdős Problem #893** (`62` decls): formalization of Kovač–Luca (2025) `[KoLu25]` (no finite limit for `f(2n)/f(n)`) plus unconditional sharp `3 + ε` Fermat-prime (1640) and Wagstaff-prime barriers.
  - [`Erdos158B2SetBounds.lean`](verified_proofs/Erdos158B2SetBounds.lean) — **Erdős Problem #158** (`69` decls): full **Erdős (1955) `B₂[1]` Sidon theorem**, exact `B₂[2]` Sidon-fiber lift (`liminf |X_d(N)|/√N = 0`), and Beta-convolution Abel-summation bound `liminf A(N)/√N ≤ 23/10`.
  - [`Erdos159RamseyC4KnBounds.lean`](verified_proofs/Erdos159RamseyC4KnBounds.lean) — **Erdős Problem #159** (`48` decls): Reiman (1958) + Turán pure-`ℕ` quadratic Ramsey bound `R(C_4, K_n) ≤ O(n^2)`, near-extremal dense reduction, Reiman degree-variance concentration, and Shearer `f(d)` tangent monotonicity.
  - [`Erdos243SylvesterBounds.lean`](verified_proofs/Erdos243SylvesterBounds.lean) — **Erdős Problem #243** (`528` decls, `18,446` lines): Badea (1993) & Erdős–Straus (1964), CRT hybrid smooth × subpolynomial cancellation unification, **unconditional theorems beyond Erdős–Straus 1964** (harmonic rate, sublinear positive-variation, zero-density collisions & divisibility irrationality), single-step Sylvester lock-in & exponential repulsion, and **Aho–Sloane (1973)** doubly-exponential constant `iff` bounds.
  - [`Erdos247LacunaryTranscendenceBounds.lean`](verified_proofs/Erdos247LacunaryTranscendenceBounds.lean) — **Erdős Problem #247 (Erdős–Graham, 1980)** (`79` decls): unconditional irrationality for all `limsup n_k/k = ∞`, Liouville & exponent-shadow transcendence (incl. `∑ 2^{-2^k}`), **BBCP (2004)** binary-weight bounds, and exact equivalence to weak Borel normality / dyadic-orbit non-concentration.
  - [`Erdos257LambertIrrationalBounds.lean`](verified_proofs/Erdos257LambertIrrationalBounds.lean) — **Erdős Problem #257 (Erdős, 1948 / 1980)** (`111` decls, `3` tranches): **unconditional `0 sorry` proof of irrationality of `∑_{a ∈ A} 1/(2^a - 1)` for EVERY infinite `A ⊆ ℕ⁺` with `∑ 1/a < ∞`** (`c13_irrational_of_pos_summable_inv`), plus exact reduction to the divergent-reciprocal core (`∑ 1/a = ∞`).
  - [`Erdos274HerzogSchonheimBounds.lean`](verified_proofs/Erdos274HerzogSchonheimBounds.lean) — **Erdős Problem #274 (Herzog–Schönheim, 1974)** (`54` decls): Neumann's finite-index & core-free quotient reduction, coset-disjointness & `p`-adic multiplicity bounds, spectral-weight inequalities, and `p`-group / double-coset layer obstructions.
  - [`Erdos287EgyptianGapBounds.lean`](verified_proofs/Erdos287EgyptianGapBounds.lean) — **Erdős Problem #287 (Erdős–Graham, 1980)** (`56` decls): unconditional Erdős (1932) `max_gap ≥ 2`, full `M ≤ 511` closure (`max_gap ≥ 3`), arbitrary-`K` local `p`-adic exclusion, surplus partition, and `2.5 * N < M < 8 * N` aspect lock.
  - [`Erdos295EgyptianMinLenBounds.lean`](verified_proofs/Erdos295EgyptianMinLenBounds.lean) — **Erdős Problem #295 (Erdős–Straus, 1971)** (`72` decls, `2` tranches): existence & harmonic baseline, **unconditional positive excess `k(N) - (e - 1)N ≥ 1/10`** crossing zero, exponential tail forcing, and **exact excess-`1/2` vs. rigid single-tail weighted-Giuga dichotomy**.
  - [`Erdos311EgyptianDeltaBounds.lean`](verified_proofs/Erdos311EgyptianDeltaBounds.lean) — **Erdős Problem #311 (Erdős–Graham, 1980)** (`101` decls): positivity & Chebyshev/PNT `lcm` lower bound (`-log δ(N) ≤ ψ(N)`), unit-fraction embedding, prime-divisibility exclusions, and coprime-split modular residue calculus.
  - [`Math30Source20SensitivityDegBounds.lean`](verified_proofs/Math30Source20SensitivityDegBounds.lean) — **Math30Catalog.source20 (Boolean Sensitivity vs. Exact Real Degree)** (`89` decls): unconditional `s(f) ≤ 4 · deg(f)^3`, Minsky–Papert symmetrization, Chebyshev expansion & cubic Markov brothers' inequality, plus Riesz interpolation foundations.
  - [`Math30Source21BlockSensitivityBounds.lean`](verified_proofs/Math30Source21BlockSensitivityBounds.lean) — **Math30Catalog.source21 (Cubic Block Sensitivity vs. Sensitivity)** (`53` decls): full **Hao Huang (2019) induced-subgraph matrix theorem** (`A_d^2 = d·I`, max degree `≥ √d` on `|S| > 2^{d-1}`), Fourier level extraction, minimal-block & Kenyon–Kutin `≤ 3` decomposition.
  - [`Erdos385CompositeMinFacBounds.lean`](verified_proofs/Erdos385CompositeMinFacBounds.lean) — **Erdős Problem #385 Part (i)** (`269` decls, `5` cycles): **unconditional natural density 1** for `F(n) > n`, self-contained Chebyshev `O(N / log N)` exception bound, unbounded excess `F(n) - n > K`, arbitrarily long consecutive runs, and 3-consecutive-even coverage.
  - [`Erdos313PrimaryPseudoperfectBounds.lean`](verified_proofs/Erdos313PrimaryPseudoperfectBounds.lean) — **Erdős Problem #313 (Primary Pseudoperfect Numbers)** (`139` decls, `5` cycles): exact `|P| ≤ 4` classification (`2, 6, 42, 1806`), odd-PPN `|P| ≥ 6` bound, port-defect calculus (7-prime witness `52495396602`), Giuga congruence equivalence, dual-port duality, and erase-and-replace branching.
  - [`Erdos324QuinticDistinctSumsBounds.lean`](verified_proofs/Erdos324QuinticDistinctSumsBounds.lean) — **Erdős Problem #324 (Quintic Sums `a^5 + b^5`)** (`93` decls, `5` cycles): cyclotomic `Φ_5` & `p`-adic fiber rigidity, `ℤ[φ]` golden-ratio triple-axis norm-coupling engine, quartic gap bounds, and small-range exclusions.
  - [`Erdos373SuranyiFactorialsBounds.lean`](verified_proofs/Erdos373SuranyiFactorialsBounds.lean) — **Erdős Problem #373 (Surányi's Equation `a!·b! = n!`)** (`173` decls, `5` cycles): Luca effective `abc` finiteness reduction, Erdős logarithmic gap & smoothness bounds (`n - a < 3 log₂ b`, `b < 7 log₂ n`), non-Wilson prime gap-4 exclusions, and infinitely many gap-2 exclusions.
  - [`Erdos264FactorialIrrationalityBounds.lean`](verified_proofs/Erdos264FactorialIrrationalityBounds.lean) — **Erdős Problem #264 Part (ii) (`n!` Irrationality Sequence)** (`63` decls, `5` cycles): unconditional irrationality under long zero-runs & LCM bounds, tail-denominator prime-power freezing, moment-integral linear forms, and `p`-adic shift calculus.
  - [`Erdos1082No3CollinearDistBounds.lean`](verified_proofs/Erdos1082No3CollinearDistBounds.lean) — **Erdős Problem #1082 Part (i) (No-3-Collinear Distinct Distances)** (`29` decls, `5` cycles): Szemerédi's `⌈n/3⌉` lower bound via bisector/circle incidence and exact `⌊n/2⌋` closure for all `n ≤ 7`.
  - [`Erdos263DoublyExpIrrationalityBounds.lean`](verified_proofs/Erdos263DoublyExpIrrationalityBounds.lean) — **Erdős Problem #263 Part (i) (`2^{2^n}` Irrationality Sequence)** (`53` decls, `5` cycles): unconditional irrationality for `b_n ≤ 2^{2^n}`, Sylvester-boundary `b_n^2 ≤ b_{n+1}+1` & exponentially-close quadratic criteria, and second-order `P_n`-recurrence obstruction engine.
  - [`Erdos291HarmonicGcdBounds.lean`](verified_proofs/Erdos291HarmonicGcdBounds.lean) — **Erdős Problem #291 Part (i) (Harmonic Coprimality)** (`32` decls, `5` cycles): leading base-`p` digit `ZMod p` reduction, reflection symmetry `H_{p-1-d} ≡ H_d (mod p)`, `L_n ≤ 16^n`, and unconditional large-prime elimination.
  - [`Erdos600ExtremalEdgeGapBounds.lean`](verified_proofs/Erdos600ExtremalEdgeGapBounds.lean) — **Erdős Problem #600 Part (i) (Extremal Triangle-Rich Edge Gap)** (`14` decls, `5` cycles): vertex-cloning edge-density monotonicity, 2-blowup & partial-blowup common-neighbor calculus.
  - [`Erdos241BoseChowlaSidonBounds.lean`](verified_proofs/Erdos241BoseChowlaSidonBounds.lean) — **Erdős Problem #241 (Bose–Chowla `B_r` Sidon Sets)** (`52` decls, `5` cycles): full `𝔽_{p^r}^×` discrete-log lower bound construction, `N^{1/r}` sandwich, Erdős–Turán `B_2` bound, and general `B_{p+q}` disjoint-split upper bounds.
  - [`Erdos44SidonExtensionBounds.lean`](verified_proofs/Erdos44SidonExtensionBounds.lean) — **Erdős Problem #44 (Extending Finite Sidon Sets)** (`48` decls, `6` cycles): Ruzsa primitive-root `(1/√2)√M` extension, full `(1 - ε)√M` closure for `|A| ≤ 2`, and sub-`L` cyclic-shift density-gain engine.
  - [`Erdos357ConsecSumsBounds.lean`](verified_proofs/Erdos357ConsecSumsBounds.lean) — **Erdős Problem #357 Part (i) (Distinct Consecutive Sums)** (`40` decls, `6` cycles): Erdős–Harzheim `k ≤ n/2 + O(√n)` via multi-length interval packing, prefix-sum Sidon equivalence, and outside-mid-band `≤ n/3 + O(√n)`.
  - [`Erdos396CentralBinomDivBounds.lean`](verified_proofs/Erdos396CentralBinomDivBounds.lean) — **Erdős Problem #396 (`∏(n-i) ∣ binom(2n, n)`)** (`106` decls, `5` cycles): Kummer carry calculus, CRT cutoff reduction, certified `k ≤ 2` witness closures, and bad-square/zero-carry sieve reduction.
  - [`Erdos359GreedyNonconsecBounds.lean`](verified_proofs/Erdos359GreedyNonconsecBounds.lean) — **Erdős Problem #359 Part (i) (Greedy Non-Consecutive-Sum Sequence)** (`136` decls, `5` cycles): unconditional `2/3` upper density, period-3 window exclusion, harmonic greedy covering, second-moment shell bounds, and greedy shell partition.
  - [`Erdos414TauOrbitsBounds.lean`](verified_proofs/Erdos414TauOrbitsBounds.lean) — **Erdős Problem #414 (`h(n) = n + τ(n)` Orbit Coalescence)** (`169` decls, `5` cycles): `h`-invariant gap `< 2√n`, periodicity elimination, exit-set double-counting, mod-4 parity/square arithmetic, and certified `≤ 59` coalescence.
  - [`Erdos1108FactorialSumPowersBounds.lean`](verified_proofs/Erdos1108FactorialSumPowersBounds.lean) — **Erdős Problem #1108 Part (i) (`k`-th Powers in Factorial Sums)** (`117` decls, `5` cycles): effective non-`k`-power prefix finiteness, consecutive-pair/triple closures, lacunary obstructions, and `χ_3` Dirichlet character bounds.
  - [`Erdos1203PrimeFactorGrowthBounds.lean`](verified_proofs/Erdos1203PrimeFactorGrowthBounds.lean) — **Erdős Problem #1203 (Prime-Factor Growth `F(n) → ∞`)** (`58` decls, `5` cycles): self-contained Euler-product Mertens lower & upper bounds, `ω(m) ≤ 4 log m / log log m`, and `F(n)` boundedness.
  - [`Erdos886ShortIntervalDivisorsBounds.lean`](verified_proofs/Erdos886ShortIntervalDivisorsBounds.lean) — **Erdős Problem #886 (Short-Interval Divisors `(√n, √n + n^{1/2 - ε})`)** (`54` decls, `5` cycles): complete `ε ≥ 1/4` closure (`card ≤ 1`), pairwise GCD/LCM `≫ n^ε` spacing engine, and general-`p` Laurent–Vandermonde / Cilleruelo–Jiménez-Urroz / Bombieri–Pila determinant engine (`card ≤ C_η n^{1/4 - ε + η}`).
  - [`Erdos340GreedySidonBounds.lean`](verified_proofs/Erdos340GreedySidonBounds.lean) — **Erdős Problem #340 (Mian–Chowla, 1944)** (`69` decls): exact greedy Sidon characterization, Mian–Chowla cubic upper bound & `Ω(N^{1/3})` asymptotic density, multiplicity-freeze obstruction, and box-volume overshoot framework.
  - [`Erdos383PrimeSqSmoothBounds.lean`](verified_proofs/Erdos383PrimeSqSmoothBounds.lean) — **Erdős Problem #383 (Erdős–Graham, 1980)** (`113` decls): unique large-prime dichotomy & window-divisor smoothness equivalence, unconditional `k = 0` closure, explicit witnesses up to `k = 4` (`p = 8663`), Pell-sequence smoothness, and Dirichlet simultaneous prime-factor savings.
  - [`Erdos455ConvexPrimesBounds.lean`](verified_proofs/Erdos455ConvexPrimesBounds.lean) — **Erdős Problem #455 (Erdős / Richter, 1976)** (`96` decls): unconditional quadratic lower bound `q(n)/n^2 ≥ 15/46 > 0.32`, primorial-plateau forcing, and low-curvature window reduction.
  - [`Erdos155SidonStepBounds.lean`](verified_proofs/Erdos155SidonStepBounds.lean) — **Erdős Problem #155** (`60` decls): full **Lindström (1969) bound** `F(N) ≤ √N + N^{1/4} + 1`, exact `k = 1, 2` step closures, subadditivity, and exact Golomb-span equivalence.
  - [`Erdos65CycleLengths.lean`](verified_proofs/Erdos65CycleLengths.lean) — **Erdős Problem #65 (Part II)** (`93` decls): exact `K_{a,b}` cycle-length evaluation, `C_4`-free & girth-5 Moore bounds, bipartite half-edge extraction, BFS-LCA two-branch cycle builder, and Abel-summation reciprocal lower bounds.
  - [`Erdos82RegularInducedBounds.lean`](verified_proofs/Erdos82RegularInducedBounds.lean) — **Erdős Problem #82 (Erdős–Fajtlowicz–Staton)** (`77` decls): Erdős–Szekeres Ramsey baseline `Nat.log 4 n + 1 ≤ F n`, irregular-absorption balancers & modular obstruction calculus, and Ramsey-bounded deficit-potential / degree-profile fiber framework.
  - [`Erdos85C4MinDegreeMonoBounds.lean`](verified_proofs/Erdos85C4MinDegreeMonoBounds.lean) — **Erdős Problem #85 (Erdős, 1975)** (`68` decls): Reiman `C_4`-free degree-sum & sharp quadratic upper bounds on `f(n)`, exact small-`n` evaluations (`f 3 = 3 > 2 = f 4`, `f 16 = 5`), characteristic-2 symplectic polarity regular `C_4`-free graphs, and explicit `4`-regular `C_4`-free ring-graph families for all even `n ≥ 16`.
  - [`Erdos91DistinctDistUniqueBounds.lean`](verified_proofs/Erdos91DistinctDistUniqueBounds.lean) — **Erdős Problem #91** (`278` decls, `15` cycles, Slot 2 Deep-Dive): pure-`ℕ` 3-prime Eisenstein norm sieve + dodecagon bound (`3·g(n)+1 < n`), unconditional flat-step non-uniqueness, **`> 2/3` lower density of non-unique `n`**, infinitely many consecutive non-unique pairs `(n, n+1)`, and exact jump-step equivalence.
  - [`Erdos98GeneralPosDistBounds.lean`](verified_proofs/Erdos98GeneralPosDistBounds.lean) — **Erdős Problem #98 (Erdős, 1975)** (`96` decls): unconditional `3 * h(n) ≥ n - 1`, explicit parabola general-position construction, color-degree `≤ 3`, Lorentz / Cayley–Menger determinant negativity, parallelogram rigidity, and twisted additive-energy bounds.
  - [`Erdos99MinDiamEquilateralBounds.lean`](verified_proofs/Erdos99MinDiamEquilateralBounds.lean) — **Erdős Problem #99 (Erdős, 1994 / Bezdek–Fodor, 1999)** (`56` decls): kissing-number `≤ 6` & triangle-free `unitDeg ≤ 5` ceilings, `D ≤ 2√n` packing bound, and equilibrium-stress endpoint obstructions.
  - [`Erdos100DistancesSeparatedBounds.lean`](verified_proofs/Erdos100DistancesSeparatedBounds.lean) — **Erdős Problem #100** (`71` decls): Erdős (1946) `√n` distinct distances, **Kanold `Ω(n^{3/4})` diameter theorem**, hyperbola & exact bisector-cone exclusion, and midpoint Lipschitz / slab-trap framework.
  - [`Erdos102RichLinesBounds.lean`](verified_proofs/Erdos102RichLinesBounds.lean) — **Erdős Problem #102** (`92` decls): planar 4-rich line pair-counting (`12 * richLineCount P ≤ n(n-1)`), sharp `c ≥ 1/12` closure, and dual sweep-line arrangement / slope-envelope framework.
  - [`Erdos103MinDiamCongruenceBounds.lean`](verified_proofs/Erdos103MinDiamCongruenceBounds.lean) — **Erdős Problem #103** (`88` decls): isometry-invariant `sqDistSum` family, local continuous-flex sufficiency (`h n = ⊤` for rattlers, arc-flex, low unit-degree), rigid-minimiser degree obstructions, and centroid-circle / subset-shift bounds.
  - [`Erdos104UnitCirclesBounds.lean`](verified_proofs/Erdos104UnitCirclesBounds.lean) — **Erdős Problem #104** (`56` decls): two-point unit-circle uniqueness & sharp `3 * maxUnitCircleCount n ≤ n(n-1)` bound, exact determinantal & orthocenter rigidity, divided-difference curvature obstructions, and two-parallel-lines quartic elimination.
  - [`Erdos949SumFreeBounds.lean`](verified_proofs/Erdos949SumFreeBounds.lean) — **Erdős Problem #949** (`262` decls): complete Lebesgue measurable, null-measurable, Baire-property & perfect-set Mycielski closures, Half-Set Dichotomy, **Ellis–Numakura idempotent ultrafilters**, **Hindman & Milliken–Taylor all-rational linear-form avoidance**, unconditional `K_{n, 𝔠}` finite-sums avoidance, and regular **Dushnik–Miller** closures.
  - [`Erdos950ReciprocalPrimeSum.lean`](verified_proofs/Erdos950ReciprocalPrimeSum.lean) — **Erdős Problem #950** (`66` decls): unconditional `liminf f(n) ≤ 1`, `limsup f(n) ≥ 1`, and Abel prime-gap reduction for `f(n) = ∑_{p < n} 1/(n - p)`.
  - [`Erdos1056FactorialCollisions.lean`](verified_proofs/Erdos1056FactorialCollisions.lean) — **Erdős Problem #1056** (`105` decls): exact Factorial-Collision Duality, unconditional closures for `2 ≤ k ≤ 10`, and infinitely-many-primes for `k ≤ 4`.
  - [`Erdos1094BinomMinFacBounds.lean`](verified_proofs/Erdos1094BinomMinFacBounds.lean) — **Erdős Problem #1094 (Erdős–Lacampagne–Selfridge, 1993)** (`74` decls): unconditional small-`k` (`k ≤ 7`) & central-binomial closures, Kummer-carry cap `n < lcm(1..k) + k`, `p`-adic valuation identity, and linear-band reduction.
  - [`Erdos1192JustBasisBounds.lean`](verified_proofs/Erdos1192JustBasisBounds.lean) — **Erdős Problem #1192 (Ruzsa 1990)** (`248` decls, `3` tranches, `6,532` lines): **complete `0 sorry` proof of Ruzsa's 1990 "just basis" theorem for `r = 2`**, exact modular-block `iff` equivalence for all `r ≥ 2`, DFT Parseval, and exhaustive `r = 3` structural/cyclotomic/spectral obstructions.
  - [`MarcusBlockPermanentBounds.lean`](verified_proofs/MarcusBlockPermanentBounds.lean) — **Marcus's Block-Permanent Conjecture (1965)** (`198` decls): full **Lieb (1966)** `m = 2` complex PSD dominance & PD equality rigidity, unequal-block Lieb & multi-block Marcus (1964), all-`(m, k)` nonnegative & gauge-nonnegative closures, direct-sum / diagonal-congruence invariance, **`3 × 3` complex PSD Chollet–Kronecker** (`A = B ⊗ I_k`, all `k ≥ 1`), and equal-block tridiagonal padding engine.

---

## 🏆 Headline Benchmark Results: TCS-Bench (N = 300)

Evaluated across **300 research-level problems from TCS-Bench** (arXiv Theoretical Computer Science preprints, [arXiv:2608.09538](https://arxiv.org/abs/2608.09538)). Every baseline and harness attempt has individual recorded validation logs and referee judgments in `data/eval_results/`:

| Model Architecture | Step 1: 1-Pass<br>Certified (≥ 0.50) | Step 1: 1-Pass<br>Directional (≥ 0.40) | Step 2: Harness<br>Pass (≥ 0.50) | Harness<br>Multiplier | Unsolved Problems<br>Reduced (Error Cut)* | Step 2: Directionally<br>Sound (≥ 0.40) | Near-Miss<br>Reservoir [0.30, 0.50) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Qwen-3.8-27B** *(Dense, 27B)* | 12.67% *(38/300)* | 18.00% *(54/300)* | **26.67%** *(80/300)* | **2.11×** *(+110.5%)* | **16.03%** *(42 / 262 cut)* | **36.33%** *(109/300)* | **56 tasks** *(29 dir + 27 part)* |
| **Meta Muse 1.3** *(Sparse MoE)* | 22.00% *(66/300)* | 26.00% *(78/300)* | **46.33%** *(139/300)* | **2.11×** *(+110.6%)* | **31.20%** *(73 / 234 cut)* | **50.67%** *(152/300)* | **32 tasks** *(13 dir + 19 part)* |
| **Gemini 3.8 Flash** *(Sparse MoE)* | 33.67% *(101/300)* | 39.67% *(119/300)* | **55.33%** *(166/300)* | **1.64×** *(+64.4%)* | **32.66%** *(65 / 199 cut)* | **62.67%** *(188/300)* | **30 tasks** *(22 dir + 8 part)* |
| **3-Model Oracle Portfolio Union** | **41.33%** *(124/300)* | **48.33%** *(145/300)* | **65.67%** *(197/300)* | **1.59×** *(+58.9%)* | **41.48%** *(73 / 176 cut)* | **73.00%** *(219/300)* | — |

*\*Note: **Unsolved Problems Reduced (Error Cut)** measures the percentage of Step-1 failures (300 − One-Pass Solved) rescued into certified passes ($\ge 0.50$) during Step 2.*

---

### ⚡ The Canonical 2-Step Evaluation Funnel

Starting with production benchmark runs, Proof-Harness adopts a **2-Step Evaluation Funnel** (`One-Shot Triage` $\to$ `Multi-Turn Cognitive Harness`) as the canonical evaluation protocol:

```text
[ Full Benchmark: 300 Research Problems ]
                   │
                   ▼
    ┌──────────────────────────────────────────────────────────────┐
    │ STEP 1: Fast Unassisted One-Shot Triage (T = 1)             │
    │  • Script: run_tcs_onepass_baseline.py                       │
    │  • Generous thinking timeout ceiling: 1200.0s                │
    │  • High-speed filtering: isolates immediate single-turn wins │
    └──────────────────────────────┬───────────────────────────────┘
                                   │
          ┌────────────────────────┴─────────────────────────┐
          ▼                                                  ▼
 [ Certified Sound Passes (≥ 0.50) ]              [ Unsolved / Flawed Drafts ]
   • Immediately locked in as proven                │
   • Excluded from expensive multi-turn compute      │
                                                     ▼
                         ┌──────────────────────────────────────────────────┐
                         │ STEP 2: Multi-Turn Cognitive Harness (T <= 12)   │
                         │  • Script: run_tcs_continuous_pipeline.py        │
                         │  • Seven-Role Cognitive Partitioning             │
                         │  • Skeptic, Falsifier, Auditor & Overtime Gate   │
                         │  • Solves hard problems requiring debate/repair │
                         └─────────────────────────┬────────────────────────┘
                                                   │
                                                   ▼
                         [ Canonical Benchmark Score: Step 1 + Step 2 Union ]
```

#### Why the 2-Step Funnel is Essential:
1. **Massive Compute Efficiency**: Models routinely solve 20–25% of theorems on the very first turn. Locking those in immediately eliminates running dozens of redundant 12-turn agent iterations, saving over 80+ hours of compute per 300-problem evaluation run.
2. **Mitigates Multi-Turn Revision Drift**: Frontier models can occasionally discover a near-perfect proof on Turn 1 ($T=1$), only for an overly aggressive internal referee or skeptic in Turns 2–12 to suggest unnecessary revisions that degrade bounds or hit max-turn limits. On Meta Muse Spark 1.3, Step 1 preserved **9 additional certified proofs** (e.g. median validities $\ge 0.85$–$0.95$) that drifted in a standalone multi-turn run.
3. **Reflects the True Capability Frontier**: Combining Step 1 triage with Step 2 deep reasoning captures both raw zero-shot capability and complex multi-turn error correction, driving Meta Muse 1.3 to **139 / 300 (46.33%) certified passes** (152 / 300 directionally sound), Gemini 3.8 Flash to **166 / 300 (55.33%) certified passes** (188 / 300 directionally sound), and the 3-model portfolio union to **197 / 300 (65.67%) certified passes** (219 / 300 directionally sound).

#### Shared Logs & Run Directory Architecture (`--prove-dir`)
By default, Step 1 and Step 2 share the **exact same run directory** (`--prove-dir data/eval_results/tcs_<model>_v1`):
- **Automatic Pass Quarantine**: When Step 2 launches into the shared directory populated by Step 1, it automatically inspects existing judgments (`--skip-passed-only`, enabled by default). Any task with an existing certified pass (`validity >= 0.50`) is immediately registered on the scorecard and **skipped by the solver** (saving 100% of LLM compute on already-solved theorems).
- **Automatic Failure Escalation**: Any task that failed in Step 1 (`validity < 0.50` or 0-char draft) is **automatically ignored and purged of stale failure state**, escalating directly to the full 7-role multi-turn agent harness (`MathProver`, Turns 1..12).
- **Unified Final Artifacts**: When Step 2 completes, the shared directory holds the complete, authoritative evaluation suite (`tasks/`, `judgments/`, `logs/`, `live_tracker.jsonl`, and `pipeline_metrics.json`) with all 300 problems cleanly unified.

---

### 🌌 Frontier Physics & Spacetime Thermodynamics Benchmark (100% Pass Rate)

Evaluated across mathematical physics and Algebraic Quantum Field Theory (AQFT) benchmarks using `unsloth/Qwen3.8-27B-NVFP4` with domain-isolated procedural memory:

| Benchmark Task ID | Historical Milestone / Paper | Core Derivation Focus | Turn & Latency | Validity Score | Result Status |
| :--- | :--- | :--- | :---: | :---: | :---: |
| **`task_gr-qc_9504004_statement_01_01`** | **Jacobson (1995)**: *Thermodynamics of Spacetime* | Derives the Einstein Field Equations $G_{ab} + \Lambda g_{ab} = \frac{8\pi G}{c^4} T_{ab}$ via local Rindler horizon thermal flux, Unruh temperature $\eta = \frac{\hbar \kappa}{2\pi c k_B}$, Raychaudhuri expansion, and Clausius entropy balance $\delta Q = T dS$. | Turn 3<br>(1,204.6s) | **0.86 / 1.00** | **PASS (Publication-Grade)** |
| **`task_2510.24491_statement_01_01`** | **Dorau & Much (2026)**: *Modular Flow on Null Hypersurfaces* | Proves that the modular Hamiltonian on null Cauchy surfaces generates local geometric translations $K_V = 2\pi \int H_V(x) T_{uu}(x) d\Sigma$ under local algebra inclusions. | Turn 8<br>(2,816.8s) | **0.76 / 1.00** | **PASS (Certified Sound)** |

- **Physics Suite Baseline Pass Rate:** **2 / 2 (100.0%)** recorded in `archive/eval_results_archive/physics_qwen_solved_v1/pipeline_metrics.json`.
- **Domain Memory Specialization:** Evaluated using dedicated `physics_procedural` memory partition (`--domain physics`), harvesting frontier heuristics from Casini (2008), Faulkner et al. (2014), Wall (2012), Bousso et al. (2014), and Ciolli–Longo–Ruzzi (2021).

---

## 🧠 Core Architecture & Engine Capabilities

```text
+==========================================================================================+
|                                   PRIME MATH HARNESS                                     |
+==========================================================================================+
|  Layer               | Module / Substrate              | Capabilities                    |
+----------------------+---------------------------------+---------------------------------+
| Pillar I: CoALA      | CoALAMemoryManager & Validator  | 5 role-isolated TurboVec        |
| Continual Learning   | (`memory.py`, `remediation.py`, | collections, automated heuristic|
| Engine               |  `heuristic_validation.py`)     | validation, 3-Tier Remediation  |
+----------------------+---------------------------------+---------------------------------+
| Pillar II: Zero-Trust| Persistent & Auditor Kernels    | SymPy, Z3, 50-dps mpmath,       |
| Deterministic Kernel | (`kernel.py`, `prover_kernel.py`| `holds_on_samples`, Rule 11     |
| & State Machine      |  `math_tools.py`,               | ceilings, `MathStateMachine`    |
|                      |  `state_machine.py`)            | fragile invariant revocation    |
+----------------------+---------------------------------+---------------------------------+
| Pillar III: Bounded  | Compactor & Governance Engine   | Context token leashes (48k/16k),|
| Constraint & HITL    | (`core_engine/compactor.py`,     | 8+4 turn budgets, overtime gate |
| Governance Engine    |  `prover.py`, `prover_auditor.py`| (>=0.35), reductive pivot, ckpt|
|                      |  `judging`)                      |                                 |
+----------------------+---------------------------------+---------------------------------+
| Flagship Theorem     | MathProver (7 Cognitive Roles)  | Turn-1 Proof Ban, Blueprint     |
| Prover (`prove`)     | (`prover.py`, `prover_stages.py`| Quarantine, 4-Msg Blackboard,   |
|                      |  `prover_auditor.py`)           | Noise-Band Occam's Razor        |
+----------------------+---------------------------------+---------------------------------+
| Formal Lean 4        | LeanProver & 5-Gate Kernel      | Interactive REPL `LeanKernel`,  |
| Prover (`lean_prover`| (`core_engine/lean_prover.py`,  | `#print axioms` purity audit,   |
| & `run_lean_prover`) |  `core_engine/judging/`)        | closed-loop compiler repair     |
+----------------------+---------------------------------+---------------------------------+
| Autonomous Numeric   | MathSolver Engine               | Small-case search -> Closed-form|
| Solver (`solve`)     | (`core_engine/solver.py`)       | derivation -> Boxed extraction  |
+----------------------+---------------------------------+---------------------------------+
| Adversarial          | MathFalsifier Engine            | Hunts minimal counterexamples   |
| Falsifier (`falsify`)| (`core_engine/falsifier.py`)    | via Z3 SMT & boundary search    |
+----------------------+---------------------------------+---------------------------------+
| Inductive            | MathDiscoverer Engine           | Mines closed-form laws, PSLQ    |
| Discoverer(`discover`)| (`core_engine/discoverer.py`)  | relations & recurrences         |
+----------------------+---------------------------------+---------------------------------+
| Proof Judging &      | Calibrated TCS & Lean 4 Judges  | Adaptive k=3 replicate median   |
| Formal Verification  | (`core_engine/judging/`,        | referee + zero-sorry Lean 4     |
|                      |  `core_engine/lean_runner.py`)  | compiler verification           |
+----------------------+---------------------------------+---------------------------------+
| MCP Server           | Model Context Protocol (stdio)  | 7 live tools for AI agents      |
|                      | (`core_engine/mcp_server.py`)   | & downstream applications       |
+==========================================================================================+
```

---

## 🧬 Pillar I: The CoALA Heuristics & Continuous Domain Learning Engine

Proof-Harness implements the **Cognitive Architectures for Language Agents (CoALA)** memory taxonomy ([`core_engine/memory.py`](core_engine/memory.py)) so the harness **continuously learns from the problems it solves** without modifying LLM weights.

### 1. Role-Isolated Procedural Vector Collections
Rather than dumping everything into one noisy RAG index, `CoALAMemoryManager` maintains **five role-isolated procedural collections** in the TurboVec vector database—one for each specialized stage of the prover:

| Agent Namespace (`agent_id`) | Vector Collection (`cos ≥ 0.65`) | What It Stores & Retrieves |
| :--- | :--- | :--- |
| **`prime_math`** | `prime_math_procedural` | **Deductive Logician & Solver**: Algebraic reductions, invariant formulation, concentration bounds. |
| **`tcs_architect`** | `tcs_architect_procedural` | **Context Architect**: Decomposing paper contexts, seeding state invariants, modular lemma chains. |
| **`tcs_verifier`** | `tcs_verifier_procedural` | **Pre-Flight Falsifier**: Fast small-instance boundary scripts and Monte Carlo sanity checks. |
| **`tcs_skeptic`** | `tcs_skeptic_procedural` | **Adversarial Skeptic**: Hostile `Z3`/`NetworkX` counterexample construction and degenerate parameter attacks. |
| **`tcs_scribe`** | `tcs_scribe_procedural` | **Publication Scribe**: Critical-path pruning, quantifier discharge, and journal-grade LaTeX synthesis. |

### 2. How the Harness Learns Over Time
- **Immediate Learning After Every Problem (`core_engine/prover.py`)**: Every time the harness finishes proving (or attempting) a theorem, it runs a brief reflection pass to ask: *"What general mathematical technique worked here, or what subtle trap caused an earlier draft to fail?"*
  - **Reusable Math Strategies → Procedural Vector Memory**: Generalizable techniques are embedded into the vector database so future problems in the same domain can retrieve them automatically. Near-duplicate rules (>90% similarity) are skipped so memory stays clean.
  - **Run Summaries → Episodic Logs**: A concise diagnostic summary of what succeeded or failed is saved to disk for post-run analysis.
- **Automated Failure Analysis & 3-Tier Fix Routing (`core_engine/remediation.py`)**: After a benchmark run, the remediation engine inspects failed tasks, identifies the root cause, and routes each fix to the right place:
  - **Tier 1 — Harness & Kernel Code Fixes**: If a failure exposed a bug or missing helper in the Python/SymPy kernel, it is flagged for engineering review.
  - **Tier 2 — Global System Prompts**: Reserved strictly for universal reasoning habits that apply to *every* math problem (e.g., *"always check boundary cases before writing a proof"*).
  - **Tier 3 — Domain Vector Memory (TurboVec)**: Any strategy specific to a mathematical domain (such as graph theory, Markov chains, or quantum channels) is stored in vector memory and retrieved only when relevant. If a proposed prompt rule is domain-specific rather than universal, the harness automatically moves it from Tier 2 to Tier 3 so global prompts never become bloated.

### 3. Automated Heuristic Validation & Sanitization
Before any learned strategy is saved to vector memory, [`core_engine/heuristic_validation.py`](core_engine/heuristic_validation.py) runs six automated checks to ensure only clean, generalizable mathematics is stored (and blocks self-retrieval during benchmarks):

| Check | Rule Enforced | What Gets Blocked |
| :--- | :--- | :--- |
| **1. Substantiveness** | ≥ 25 chars, non-placeholder | Empty strings, `"none"`, `"n/a"`, trivial filler. |
| **2. Anti-Extrapolation & Anti-Sieve** | Pure deductive methods only | Empirical guessing hacks (`Richardson extrapolation`, `Aitken delta-squared`, `Shanks`, `Wynn epsilon`) and brute-force sieves for asymptotic limits. |
| **3. Benchmark Anonymization** | No benchmark or task IDs | Any reference to `Problem #...`, `AIME`, `Project Euler`, `IMO`, `Putnam`, `FrontierMath`, `TCS-Bench`, or `task_...`. |
| **4. Title Decoupling** | Strip problem titles | Explicit mentions of the source paper or problem title. |
| **5. Instance Variable Bindings** | No hardcoded toy numbers | Problem-specific equations (`2^k == 3^m`, `for n = 1000`, `modulo 10^9 + 7`, `"in this specific problem"`). |
| **6. Ground-Truth & Constant Shield** | No answer or constant leaks | Any heuristic containing the expected answer or any 4+ digit constant from the problem statement. |

### 4. Domain-Specific Procedural Memory Partitioning (`--domain`)
In addition to role-isolated collections within pure mathematics, Proof-Harness supports **domain-specific procedural memory partitioning** via `TCS_MEMORY_DOMAIN="<domain>"` in `.env` or `--domain <name>` (`--memory-domain <name>`) on the CLI:
- **`prime_math` / `tcs`**: Default collections (`prime_math_procedural`, `tcs_architect_procedural`, etc.) storing universal graph, number theory, and combinatorics heuristics.
- **`physics`**: Dedicated `physics_procedural` collection storing specialized mathematical physics strategies (e.g., Tomita–Takesaki modular theory, KMS condition, Raychaudhuri optical scalars, Quantum Null Energy Condition $\langle T_{kk} \rangle \ge \frac{1}{2\pi} S''$, and horizon entropy balance $\delta Q = T dS$).
- **Clean Cross-Domain Isolation**: Prevents vertical domain lore from contaminating TCS queries or general math benchmarks, while allowing deep domain specialization to compound across sessions without risk of cross-domain hallucination.

---

## 🔬 Pillar II: The Zero-Trust Deterministic Mathematical Kernel Engine

A deterministic execution kernel is the foundation for agentic math solving. Proof-Harness enhances an LLM's generative token predictions by coupling the model to a **Zero-Trust Deterministic Mathematical Kernel** ([`core_engine/kernel.py`](core_engine/kernel.py), [`core_engine/prover_kernel.py`](core_engine/prover_kernel.py), [`core_engine/math_tools.py`](core_engine/math_tools.py), [`core_engine/state_machine.py`](core_engine/state_machine.py)) to rigorously verify algebra, inequalities, and invariant preservation.

### 1. Dual-Kernel Isolation (`PersistentMathKernel` vs. `AuditorKernel`)
- **`PersistentMathKernel` (Persistent Solver Kernel)**: Preserves verified symbolic expressions, helper functions, and the `MathStateMachine` across exploratory turns 1…T, with instant state rollback (`state.checkpoint('pre_claim')` / `state.rollback('pre_claim')`).
- **`AuditorKernel` (Ephemeral Referee Kernel)**: Spawned fresh from scratch (`timeout = 15s`) during Stage 1 of `_audit_proof_draft` with a completely disjoint namespace so buggy solver definitions can never contaminate proof auditing.

### 2. Preloaded Symbolic, SMT, Arbitrary-Precision & Diagnostic Toolkit
- **Exact Computer Algebra & SMT Solving**: Preloaded `sympy` (`sp`), `z3-solver` (`Solver`, `Int`, `Real`, `Bool`, `ForAll`, `Exists` with 10s timeout protection), `numpy` (`np`), `scipy`, `networkx` (`nx`), and optional Lean 4 verification (`lean_check`).
- **50-Digit Arbitrary-Precision Arithmetic**: `mpmath` configured to **50 decimal digits (`mp.dps = 50`)**, eliminating IEEE-754 float64 precision loss on delicate tail bounds and spectral gaps.
- **Preloaded Domain Diagnostic Operators ([`core_engine/math_tools.py`](core_engine/math_tools.py))**:
  1. `check_asymptotic_dominance(f_expr, g_expr, var='n')`: Computes symbolic limit ratios `lim_{n→∞} f(n)/g(n)` in SymPy to deterministically classify `o(g), O(g), Θ(g), Ω(g), ω(g)`.
  2. `check_event_covariance(sampler_fn, n_trials=2000, seed=42)`: Computes empirical covariance and Pearson correlation across 2,000 seeded Monte Carlo trials, flagging `DEPENDENCE DETECTED` whenever `|ρ| > 0.05`.
  3. `find_graph_counterexample(predicate_fn, max_n=7, include_random=True)`: Sweeps paths, cycles, complete graphs, stars, bipartite graphs, and Erdős–Rényi random graphs `G(n,p)` with **fail-closed exception semantics** (`inconclusive: True, verified: False` if the test predicate crashes).
  4. **Topological & Planar Graph Duals**:
     - `planar_dual_and_faces(edges_or_adj)`: Computes combinatorial planar embeddings, facial boundaries, enclosing cycles, and planar dual graphs for multiway cut and connectivity proofs.
     - `check_cycle_chords_and_holes(adj, cycle)`: Evaluates cycle chordality, induced chordless holes, and triangulation constraints.
  5. **SMT Constraint & Parameter Hierarchy Solvers**:
     - `smt_disjoint_paths(adj, sources, targets)`: Encodes and proves node-disjoint and edge-disjoint routing feasibility via Z3.
     - `smt_slice_terminal_pairing(terminals, slices)`: Validates terminal assignment constraints across topological slices.
     - `smt_check_parameter_hierarchy(constraints, hierarchy_order)`: Proves asymptotic multi-variable hierarchies (`k ≪ ℓ ≪ n`) under SMT constraints.
  6. **Quantum Channels & Operator Inequality Verification**:
     - `check_psd_inequality(A, B)`: Tests Loewner order positive semi-definite matrix inequalities (`A ⪰ B`) via Cholesky and Hermitian eigenvalue verification.
     - `check_quantum_channel_claim(kraus_ops)`: Verifies trace preservation (`∑ K_i† K_i = I`) and complete positivity for CPTP quantum channels.
     - `random_density_matrix(dim)`, `random_unitary(dim)`: Generates Haar-distributed random quantum states and unitaries for empirical operator witness testing.
     - `partial_trace(rho, dims, trace_out)`: Computes exact partial traces for quantum subsystem entropy and entanglement bounds.
     - `uhlmann_fidelity(rho, sigma)`: Computes quantum Uhlmann fidelity `F(ρ, σ)`.
  7. **NetworkX 3.x Compatibility Shims**:
     - Transparent compatibility shims for renamed or deprecated graph APIs (`nx.random_tree`, `nx.vertex_connectivity`, `nx.Graph.is_connected`), `np.trapz`, and `z3.Solver.constraints`.
- **Honest Three-Valued Empirical Semantics (`holds_on_samples`)**: `holds_on_samples(rel, max_points=2000)` provides an explicit three-valued Kleene truth value respecting SymPy domain assumptions (`integer`, `positive`, `prime`, `even`, `odd`):
  - `False`: Certified counterexample found.
  - `True`: Empirical survival across sample points (necessary sanity check, never conflated with formal proof).
  - `None`: Inconclusive or domain singularity.
- **Rule 11 Anti-Brute-Force Analytical Ceilings & APU Safeguards**: `guarded_range` blocks loops exceeding `MAX_DIAGNOSTIC_SIEVE_LIMIT = 200,000` elements, generator wraps enforce `MAX_COMBINATORIAL_STEPS = 200,000` to prevent memory thrashing on unified memory architectures (AMD Ryzen AI Max+ 395 UMA APU), and static AST inspection (`_combinatorial_ceiling`) blocks `O(n!)` `permutations(range(n))` for `n ≥ 7`—forcing analytical deduction over brute force.
- **Candidate Protection against Destructive Pivots**: `[Hard Pivot Prevented — Substantive/Best Candidate Protected]` prevents catastrophic loss of viable mathematical foundations (`v ≥ 0.25`), enforcing surgical revision instead of unconstrained backtracking.
- **3-Layer Benchmark Airgapping**: When `allow_internet=False`, `PersistentMathKernel` (via benchmark airgapping mixins) enforces (1) offline research tool stubs, (2) static AST blocking of 24 network modules and dynamic import/process escape hatches (`importlib`, `subprocess`, `ctypes`, `os.system`, `__import__`), and (3) a thread-local runtime `_socket_guard()` plus `_detect_trace_tampering()` stdout anti-forgery checks.

### 3. Epistemic State Machine (`MathStateMachine`)
[`core_engine/state_machine.py`](core_engine/state_machine.py) lives in the kernel namespace as `state` and tracks mathematical object provenance DAGs:
- **Hereditary Properties**: Preserved under sub-object restriction (`bipartite`, `planar`, `forest`, `acyclic`, `measurable`, `bounded_support`, `hermitian`, `positive_semidefinite`, `abelian`).
- **Fragile Properties**: Automatically **revoked** upon `state.derive(..., via=...)` under `conditioning`, `subgraph`, `projection`, `quotient`, `limit`, or `perturbation` (`independent`, `mutually_independent`, `martingale`, `connected`, `regular`, `invertible`, `positive_definite`).
- **Epistemic Scribe Gate**: Blocks handoff to the Publication Scribe if any active object has undischarged revoked properties without an explicit invariance witness (`state.assert_property(..., witness=...)`).

---

## ⏱️ Pillar III: The Configurable Bounded Constraint & Human-in-the-Loop Governance Engine

Unconstrained frontier reasoning models given hard, unsolved mathematical problems do not naturally converge; they fall into **cognitive perseveration**—burning hundreds of thousands of tokens debating the same flawed lemma, thrashing context windows, and disappearing into multi-day black holes. 

Proof-Harness treats mathematical reasoning as a **strictly bounded, resource-governed adversarial search**. Rather than permitting indefinite self-debate, the harness wraps the reasoning engine in configurable spatial, temporal, epistemic, and human-in-the-loop control surfaces.

> [!NOTE]
> **Tunable Reference Calibrations**: The parameter values listed below represent empirical reference calibrations used during our benchmark evaluation runs (e.g. across Qwen-27B, Meta Muse, and Gemini Flash). All parameters are externalized in `.env` and CLI flags—practitioners can fine-tune token ceilings, thinking budgets, and turn limits to match their own target models, compute budgets, and problem horizons.

```text
+========================================================================================+
|                       BOUNDED CONSTRAINT & GOVERNANCE SUBSTRATE                        |
|        (Reference Calibrations; Fully Tunable via .env & Command-Line Flags)           |
+========================================================================================+
| 1. Spatial & Token   | Dual-Buffer Token Compactor & Thinking Token Budgets            |
|    (Context Leash)   | • PROVER_COMPACTOR_MAX_CONTEXT_TOKENS (Ref: 48k–60k tokens)     |
|                      | • PROVER_COMPACTOR_RESERVE_TOKENS     (Ref: 16k tokens)         |
|                      | • PROVER_THINKING_BUDGET              (Ref: 24k–32k tokens)     |
|                      | Epistemic extraction: compacts scratchpads, preserves lemmas    |
+----------------------+-----------------------------------------------------------------+
| 2. Temporal Bounds   | Tiered Iteration & Overtime Gates                               |
|    (Turn Budgets)    | • Standard Iterations: Turns 1..8 (PROVER_MAX_ITERATIONS=8)     |
|                      | • Overtime Gate: Requires Validity >= 0.35 at Turn 8            |
|                      | • Overtime Runway: Turns 9..12 (PROVER_OVERTIME_ITERATIONS=4)   |
|                      | • Timeout Ceiling: PROVER_TIMEOUT_SECONDS (Ref: 3,600s)         |
|                      | • Hard Forced Termination at Turn 12 (cuts compute losses)      |
+----------------------+-----------------------------------------------------------------+
| 3. Epistemic Bounds  | Dual-Tier In-Loop Auditor & Score-Gated Routing                 |
|    (Referee Tiers)   | • Validity < 0.40  ──► Structural Defect Reprimand              |
|                      | • 0.40 <= v < 0.70 ──► Surgical Repair Mode (Preserves Lemmas)  |
|                      | • Validity >= 0.70 ──► Early Certified Exit (Auditor: VALID)    |
|                      | • External Calibrated Judge: Zero-trust k=3 replicate evaluation|
+----------------------+-----------------------------------------------------------------+
| 4. Cognitive Bounds  | Mandatory Reductive Pivot (Anti-Perseveration Engine)           |
|    (Anti-Looping)    | Purges refuted premises & kernel variables from MathStateMachine|
|                      | when an approach is disproved, forcing an orthogonal route      |
+----------------------+-----------------------------------------------------------------+
| 5. Human-in-the-Loop | Iterative Problem Refinement & Compounding Heuristics           |
|    (Collaborative)   | Bounded runs with score gates; human refines conjectures; vector |
|                      | memory & checkpoints preserve compounding proof heuristics       |
+========================================================================================+
```

### 1. Spatial & Token Boundaries: Dual-Buffer Context Compaction & Thinking Budgets
To prevent the U-shaped attention dip, eliminate mid-derivation truncation (`finish_reason='length'`), and govern internal reasoning depth, Proof-Harness implements an asymmetric dual-buffer context leash and thinking token budgets (calibrated defaults shown; fully tunable via `.env`):
- **Active Context Ceiling (`PROVER_COMPACTOR_MAX_CONTEXT_TOKENS=48000`)**: Reference conversation history ceiling (tune: 16,000 to 128,000+ depending on your model's effective attention span).
- **Synthesis Reserve Buffer (`PROVER_COMPACTOR_RESERVE_TOKENS=16000`)**: Strictly partitioned token reserve guaranteeing that the model always has sufficient token headroom to output complete, unclipped publication-grade proofs.
- **Thinking Token Budgets (`PROVER_THINKING_BUDGET=24576`)**: Enforces bounded internal reasoning traces per turn, preventing verbose reasoners from getting trapped in endless internal monologues or starving completion tokens. Specialized subagents receive role-tailored allocations (`PROVER_SCRIBE_THINKING_BUDGET=16384`, `PROVER_AUDITOR_THINKING_BUDGET=12288`). For concise reasoning models like Gemini Flash, users can tune this down to 2,048–4,096 tokens.
- **Epistemic Extraction**: When compaction triggers, the compactor never blindly drops tokens. It preserves the original problem prompt verbatim, retains verified invariants from `MathStateMachine`, preserves the last 2 active turns (`PROVER_COMPACTOR_KEEP_RECENT_TURNS=2`), and compresses earlier exploratory scratchpads into dense, symbolic lemmas.

### 2. Temporal Boundaries: Configurable Turn Budgets & The Overtime Gate
Problems are tackled across a staged tournament architecture:
1. **Standard Solving (Turns 1..8)**: Governed by `PROVER_MAX_ITERATIONS=8` (configurable via `PROVER_MAX_TURNS` or `--max-iterations`; can be scaled from 3–5 turns for simple verification up to 50+ turns for deep research conjectures). The model explores lemma structures, registers objects in the kernel, and formulates candidate proofs.
2. **Turn 8 Evaluation & Overtime Gate (`PROVER_OVERTIME_VALIDITY_THRESHOLD=0.35`)**:
   - If validity is **$< 0.35$**, the model is mathematically lost. The harness halts execution, cuts compute losses, submits the best candidate, and advances to the next task.
   - If validity is **$\ge 0.35$**, the foundational approach is viable. The harness unlocks **Overtime (Turns 9..12)** (`PROVER_OVERTIME_ITERATIONS=4`), granting up to 4 additional turns to repair isolated defects.
3. **Hard Forced Termination & Timeouts**: Even in overtime, execution is strictly capped at Turn 12 (or base + overtime) and `PROVER_TIMEOUT_SECONDS=3600.0`, guaranteeing that no problem can ever trap the cluster in an unbounded multi-day loop.

### 3. Epistemic Boundaries: Dual-Tier Referee Architecture
Proof-Harness completely rejects "LLM Self-Correction" in favor of an airgapped, dual-tier referee hierarchy:
- **Tier 1: In-Loop Adversarial Auditor (`prover_auditor.py`)**: Runs after every candidate proof draft in an isolated execution sandbox.
  - **Surgical Repair Routing ($\ge 0.40$)**: If validity reaches 0.40, the harness activates `Modular Lemma Immutability`. It instructs the model: *"Your previous draft achieved strong validity (0.45). Do NOT rewrite the proof. Make targeted, surgical repairs directly to the specific defect flagged."*
  - **Early Exit ($\ge 0.70$)**: If validity reaches certified sound threshold (`PROVER_AUDITOR_VALIDITY_THRESHOLD=0.70`), the proof is accepted immediately (`Auditor: VALID`), terminating iterations early.
- **Tier 2: External Benchmark Judge (`core_engine/judging/`)**: Evaluates final submissions across **3 independent replicates ($k=3$)** under strict benchmark criteria ($\ge 0.50$ for Certified Sound Pass, $\ge 0.40$ for Directionally Sound), eliminating internal evaluator bias.

### 4. Psychological Boundaries: The Multi-Turn Pivot Engine (When, Why & How We Pivot)
Across iterations, the harness balances two opposite risks: **cognitive perseveration** (wasting turns defending a refuted reduction) and **destructive amnesia** (wiping a 90%-complete proof over a minor boundary defect). After every audited turn $t$, `MathProver` routes through a **Tri-State Decision Gate**:
- **Route 1 — Candidate Protection & Surgical Revision**: When validity $\ge 0.25$, or `has_substantive_structure` (completeness/rigor $\ge 0.35$), or `is_boundary_defect`, hard pivots are **blocked**. If Turn $t$ regresses below an earlier draft, `CandidatePool` restores `pool.best` and enforces **Noise-Band Occam's Razor** ($\epsilon = 0.03$) on a **Stateless 4-Message Blackboard**.
- **Route 2 — Stagnant Loop Breaking (Bridging Lemma Mode)**: When a protected draft stagnates for $\ge 2$ surgical revisions (`stagnant_revisions >= 2`), the harness stops verbatim draft restoration and directs the solver to isolate and prove the missing bridging lemma first.
- **Route 3 — Clean-Slate Hard Pivot (4-Step Epistemic Reset)**: Triggered on single-strike collapse ($\le 0.05$), repeated low-validity refutation ($\ge 2$ rejections at $< 0.25$ with $\Delta v \le 0.05$), or deep stagnation ($\ge 6$ stagnant turns, `PROVER_STAGNATION_PIVOT_TURNS=6`):
  1. **Blackboard Collapse & Pruning**: Collapses context to 4 clean messages, prunes refuted drafts (`pool.prune_abandoned()`), and archives any moderate stagnant draft into cross-pivot fallback memory (`pool.archive_for_pivot()`).
  2. **Deterministic Kernel Purge**: Calls `kernel.reset()`, wiping all dead-end Python variables and refuted lemmas from `MathStateMachine` back to `init`.
  3. **Negative-Knowledge Ledger**: Pins `BANNED PREMISES / REFUTED ROUTES` (`dead_routes`) at the top of the blackboard so the solver starts clean without repeating the same mathematical trap.
  4. **1-Turn REPL-First Pivot Gate**: Locks `\begin{proof}` on Turn $t+1$, forcing the solver to propose and empirically test 2–3 orthogonal invariants in the Python REPL before unlocking formal LaTeX proof synthesis on Turn $t+2$.

### 5. Human-in-the-Loop (HITL): Iterative Problem Refinement & Compounding Heuristics
Designed specifically for human mathematicians collaborating on open research frontiers:
- **Bounded Autonomous Execution**: The harness runs bounded iterations with configurable loop ceilings and timeouts, self-improving and self-scoring via an in-loop auditor, ending with a definitive score rather than burning compute for days.
- **Human Evaluation & Decision Gate**: The human researcher evaluates the final candidate. If scores are low, or if the human spots a subtle domain flaw in a high-scoring draft, the human adjusts the problem statement—tightening assumptions, relaxing constraints, or decomposing the theorem into modular subgoals.
- **Compounding Heuristics & Vector Memory**: As runs iterate, continuous heuristic learning (procedural/episodic vector memory) builds on itself. Verified sub-lemmas, symbolic state objects, and refuted dead-ends are preserved, so subsequent runs start with compounding domain knowledge rather than from scratch.
- **Granular JSON Checkpoints & Resume**: Every turn is checkpointed to `checkpoints/{task_id}.ckpt.json`. Operators can pause via `SIGINT` (`Ctrl+C`) and resume instantly via `--resume-all` with zero recomputation.

---

## 🏛️ Flagship Theorem Prover & Seven-Role Cognitive Partitioning (`core_engine/prover.py`)

```mermaid
flowchart TD
    Task["Target Theorem Task\n(Context & Statement)"] --> S1["1. Context Architect\n(Blueprint Quarantine)"]
    S1 -->|"Quarantined Blueprint B\n+ state.register() seeds"| S2["2. Pre-Flight Falsifier\n(Pre-Turn Python Tests)"]
    S2 -->|"Verified Facts + Warnings"| S3["3. Deductive Logician\n(Turn-1 Proof Ban + REPL)"]
    
    S3 -->|"Emits [CLAIM] c_i"| S4["4. Adversarial Skeptic\n(Isolated Context Sandbox)"]
    S4 -->|"VERIFIED"| Rec["state.record_lemma(c_i)"]
    S4 -->|"REFUTED"| Roll["state.rollback('pre_claim')"]
    Rec --> S3
    Roll --> S3

    S3 -->|"[ALL CLAIMS ESTABLISHED]\n+ Epistemic State Gate"| S5["5. Publication Scribe\n(Critical-Path Pruning)"]
    S5 -->|"Candidate LaTeX \pi_t"| S6["6. Multi-Stage Proof Auditor\n(AuditorKernel + Referee)"]
    
    S6 -->|"v_int >= 0.90 or Max Turns"| PoolOut["CandidatePool Best Proof \pi*"]
    S6 -->|"REJECT / v_int < 0.90"| S7["7. Dynamic Critique Falsifier\n+ Hard Pivot / Overtime Controller"]
    S7 -->|"Surgical Repair or Clean-Slate Pivot"| S3
    PoolOut --> ExtJudge["External Calibrated Referee\n+ CoALA Memory Consolidation"]
```

### Closed-Loop Search Governance Highlights
- **Turn-1 Exploration Gate (`TURN-1 PROOF BAN`)**: Prohibits emitting `\begin{proof}` on Turn 1; the Logician must first explore invariants in `PersistentMathKernel` and propose structured `[CLAIM]` / `[REDUCTION]` steps.
- **Blueprint Quarantine**: Treats the Context Architect's blueprint as an `UNVERIFIED CONJECTURAL SKETCH`. If a Python check falsifies an intermediate inequality, the solver discards the intermediate bound rather than restricting the theorem's domain.
- **Multi-Stage Internal Proof Auditor ([`core_engine/prover_auditor.py`](core_engine/prover_auditor.py))**:
  1. *Stage 1*: Ephemeral `AuditorKernel` Python falsification.
  2. *Stage 1.5*: Deterministic regex pre-check (`_detect_unauthorized_restrictions`) catching mid-proof domain narrowing lacking a complementary case split.
  3. *Stage 2*: Academic Referee enforcing hard boolean validity caps (`statement_fidelity_exact` ≤ 0.25, `inequality_directions_verified` ≤ 0.30, `theorem_hypotheses_verified` ≤ 0.35).
  4. *Stage 2.5*: Adversarial second-opinion confirmation on borderline `[0.75, 0.88)` drafts.
- **Stateless 4-Message Blackboard & `CandidatePool` Noise-Band Occam's Razor (ε = 0.03)**: Collapses revision context to `[System, Clean Task Prompt, Pinned Candidate Proof, Surgical Repair Directive]`, penalizes revisions that bloat proof length by >50% for a ≤ 0.03 score bump, and triggers a **Clean-Slate Hard Pivot** (`kernel.reset()` + `BANNED PREMISES` ledger) when a reduction stagnates below `0.30` (unless protected by Candidate Protection).
- **High-Potential Overtime Gate (Turns 9–12)**: Grants +4 overtime turns when a Turn-8 draft achieves directional validity (≥ 0.35), converting 26.1% of overtime tasks into certified passes.

---

## ⚙️ Dual-Prover Architecture: `MathProver` (`prover.py`) vs. `LeanProver` (`lean_prover.py`)

Proof-Harness provides two complementary theorem-proving engines under [`core_engine/`](core_engine/):

| Dimension | `MathProver` ([`core_engine/prover.py`](core_engine/prover.py)) | `LeanProver` ([`core_engine/lean_prover.py`](core_engine/lean_prover.py)) |
| :--- | :--- | :--- |
| **Output Artifact** | Publication-grade LaTeX manuscript (`.tex` / `.pdf`) | Machine-certified Lean 4 source file (`.lean`) |
| **Interactive Kernel** | `TCSCompliantKernel` (`SymPy`, `Z3`, `mpmath`, `NetworkX`, `MathStateMachine`) | `LeanKernel` (`LeanCompliantKernel`: preloads `verify_lean4_kernel`, `run_lean`, `SymPy`, `mpmath`) |
| **Verification Authority** | Multi-stage LLM Referee (Auditor, Skeptic, Scribe) + `AuditorKernel` falsification | **Deterministic 5-Gate Lean 4 Compiler & `#print axioms` Kernel Judge** (`verify_lean4_kernel`) |
| **Axiom & Shortcut Enforcement** | Stage 1.5 unauthorized domain restriction regex + Stage 2 boolean validity caps | **Gate 1:** `0` compiler errors & `0` unsolved goals<br>**Gate 2:** `0` `sorry`/`admit` & `0` compiler warnings<br>**Gate 3:** `#print axioms <thm>` restricted strictly to `propext`, `Classical.choice`, `Quot.sound`<br>**Gate 4:** Semantic anti-tautology depth audit (`audit_lean_semantic_depth`)<br>**Gate 5:** Required theorem signature completeness (`required_theorems`) |
| **Error Recovery Loop** | Surgical LaTeX revision + Stateless 4-Message Blackboard + Hard Pivot | Closed-loop Lean 4 compiler repair feeding exact line numbers and goal states until `verify_lean4_kernel` passes |
| **Primary Use Case** | Research papers, asymptotic derivations, theoretical computer science & physics | 100% machine-checked formalization, zero-axiom proof certification, verified theorem libraries |

---

## 📚 Dynamic External Lean 4 Reference Libraries & Drop-In Packs (`core_engine/reference_lib.py`)

External Lean 4 libraries that are not yet in Mathlib (e.g., `grh-lean`'s `src/Lib/`, PNT+, or domain-specific formalizations) can be plugged dynamically into any `LeanProver` campaign without bloating `Verified_Library.lean` or violating single-file validator policies:

- **2-Prong Hybrid Search (`core_engine/reference_lib.py`):**
  1. **Local JSON Index (`index.json`):** Deterministic, `<10ms`, zero-dependency exact Lean declaration name & type-signature lookup.
  2. **File-Level TurboVec Index (`index.tvim`):** Semantic discovery over module docstrings + key exported theorems (1 vector per `.lean` file via `turbovec.IdMapIndex` + `BAAI/bge-small-en-v1.5`), with automatic fallback to exact search if unavailable.
  3. **Dependency Slicer (`extract_dependency_slice`):** Computes the minimal topological `import` closure of any target module so clean, single-file, zero-`attribute`/zero-`set_option` drop-in packs (`pack_*.lean`) can be extracted and kernel-verified once.
- **Dynamic Per-Domain Configuration (Zero Hardcoding in `core_engine/`):**
  - **Environment variable:** Set `REFERENCE_LEAN_LIBS` (or `PROVER_REFERENCE_LEAN_LIBS`) in `.env` to a comma/colon-separated list of `reference_libs.json` registries, index directories, or `index.json` files.
  - **Scoped auto-discovery:** Place a `reference_libs.json` or `shared_packs/reference_libs.json` inside a campaign or its domain directory (e.g., `data/personal/numbertheory/shared_packs/reference_libs.json`); `LeanProver` automatically discovers it (walking up at most 2 local ancestor levels) and exposes `search_reference_library(query, mode="hybrid", limit=12)` and `list_shared_packs()` inside the prover's Python REPL alongside `search_verified_library()`.
- **Indexing & Searching Any New Lean 4 Extension:**
  ```bash
  # 1. Build a hybrid JSON + TurboVec index for any Lean 4 source root
  python3 -m core_engine.reference_lib build \
    --name my_ext_lib \
    --src-root /path/to/ext/src/Lib \
    --out-dir /path/to/domain/shared_packs/my_ext_lib \
    --module-prefix Lib

  # 2. Register it in shared_packs/reference_libs.json (or pass via REFERENCE_LEAN_LIBS)
  # 3. Search semantically + by exact Lean signature
  python3 -m core_engine.reference_lib search "character sum bound" --work-dir /path/to/campaign

  # 4. Compute minimal topological import closure for exporting a drop-in pack
  python3 -m core_engine.reference_lib slice \
    --index-json /path/to/domain/shared_packs/my_ext_lib/index.json \
    --module Lib.Analytic.PolyaVinogradov
  ```
- **Universal Lean 4 Proof-Engineering & CoALA Heuristics:** `prime_math_procedural` and `numbertheory_procedural_procedural` in `data/memory/` include seeded universal heuristics (Gelfond–Schnirelman size-vs.-divisibility covolume sandwiching, one-sided Landau reductions, weaker-than-textbook helper lemmas with slack, Cancellation & Error Budget Ledgers, log/exponent `scale_inequalities` bundles, Lean 4.35 `grind`, targeted `simp only [...]`, and `<1000`-step chunked `rfl`/`decide` verifications).

---

## 📁 Repository Structure

```text
proof_harness/
├── core_engine/                     # Core neuro-symbolic reasoning & proving package
│   ├── prover.py                    # Central MathProver (LaTeX) orchestrator & multi-turn search loop
│   ├── lean_prover.py               # Formal LeanProver (.lean) orchestrator & 5-Gate Kernel Engine
│   ├── prover_stages.py             # 7-role cognitive stage prompts & subagent runners
│   ├── prover_auditor.py            # Multi-stage internal proof auditor & domain pre-checks
│   ├── prover_kernel.py             # Benchmark airgapped mixins & ephemeral AuditorKernel
│   ├── prover_types.py              # CandidatePool (Occam's Razor), AuditResult, ProofResult
│   ├── kernel.py                    # PersistentMathKernel, holds_on_samples, Rule 11 guards
│   ├── math_tools.py                # Preloaded asymptotic, covariance & graph diagnostics
│   ├── state_machine.py             # MathStateMachine (hereditary vs. fragile invariants)
│   ├── memory.py                    # CoALAMemoryManager (5 role-isolated TurboVec collections)
│   ├── heuristic_validation.py      # Automated Heuristic Validator & Sanitizer (PROVENANCE_VERSION = 2)
│   ├── remediation.py               # 3-Tier Autonomous RemediationEngine & Tier2Rubric
│   ├── compactor.py                 # Hybrid deterministic regex + neural context compactor
│   ├── solver.py                    # MathSolver for autonomous numerical/closed-form solving
│   ├── falsifier.py                 # MathFalsifier for Z3/boundary counterexample hunting
│   ├── discoverer.py                # MathDiscoverer for sequence & law mining (PSLQ/rsolve)
│   ├── lean_runner.py               # Sandboxed Lean 4 compiler & semantic anti-tautology verifier
│   ├── reference_lib.py             # Dynamic external Lean 4 library indexer, hybrid JSON+TurboVec search & slicer
│   ├── judging/                     # Decoupled external evaluation judges (tcs_judge, 5-gate lean_judge)
│   ├── mcp_server.py                # Model Context Protocol (MCP) stdio server
│   └── cli.py                       # Unified `prime-math` CLI entrypoint
├── scripts/                         # Benchmark orchestration & formal verification pipelines
│   ├── run_lean_prover.py           # CLI runner & 5-gate verifier for LeanProver (.lean tasks)
│   ├── run_tcs_continuous_pipeline.py
│   ├── run_tcs_bench_prove.py
│   ├── run_tcs_bench_judge.py
│   ├── run_open_problems_prove.py
│   └── tcs_bench_leakage_audit.py
├── docs/
│   ├── articles/                    # Technical papers & deep-dive engineering articles
│   │   ├── the-2x-law-of-cognitive-scaffolding.md
│   │   ├── stop-thinking-forever-the-architecture-of-bounded-mathematical-reasoning.md
│   │   └── how-an-agent-harness-unlocks-llm-math-reasoning.md
│   └── adr/                         # Architecture Decision Records
├── data/                            # Benchmark suites (TCS-Bench, Physics, Open Problems 50, Euler)
│   └── physics/tasks/               # Solved baselines & open AQFT horizon problems
├── tests/                           # Comprehensive pytest suite (260+ unit & integrity tests)
├── .env.example                     # Configuration template for DeepSeek / Meta Muse
├── .env.example.qwen                # Calibrated configuration for local Qwen3.8-27B
└── pyproject.toml                   # Package dependencies & CLI entrypoints
```

---

## 🚀 Installation & Quickstart

### 1. Install Dependencies
```bash
git clone https://github.com/dionyziuz/proof_harness.git
cd proof_harness
uv sync
uv pip install -e .
```

### 2. Configure `.env` and Model Endpoints
Copy the template and set your LLM endpoint and API credentials:
```bash
# Default DeepSeek / Meta Muse / Remote configuration
cp .env.example .env

# Alternatively, for local Qwen3.8-27B on consumer/APU hardware:
cp .env.example.qwen .env.qwen
```

> [!IMPORTANT]
> **Zero-Secrets & Git Ignore Guarantee**: All `.env`, `.env.*`, and `*.env.local` files are strictly excluded via `.gitignore` (`.gitignore:59-61`). API keys, tunnel URLs, and bearer tokens are never committed to version control. Only sanitized `.env.example*` templates are tracked.

You can also specify a custom environment file at runtime via `--env-file` (or `PROOF_HARNESS_ENV_FILE`), allowing concurrent runs with different endpoints or domain settings without modifying the active `.env`:
```bash
uv run prime-math prove "..." --env-file .env.qwen
```

### 3. Optional: Install Lean 4 (For Formal Compiler Verification)
```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
source ~/.bashrc
lean --version
```

### 4. Run the Test Suite
```bash
uv run pytest -v
```

---

## 🛠️ CLI Usage Guide

### 1. Autonomous Theorem Proving (`prove` & `run_lean_prover.py`)
```bash
# Standard airgapped mathematical derivation and LaTeX proof synthesis (MathProver)
uv run prime-math prove "Derive the stationary distribution, Perron-Frobenius spectral gap, and relaxation time of an irreducible row-stochastic matrix."

# Open research conjecture with literature search enabled (MathProver)
uv run prime-math prove "Investigate convergence rates and algebraic invariants of Apéry-like series" --literature-search

# Formal Lean 4 theorem proving with 5-gate compiler & #print axioms verification (LeanProver)
.venv/bin/python scripts/run_lean_prover.py --task-file path/to/task.json

# Deterministic 5-gate Lean 4 kernel audit of an existing .lean file (0 LLM calls)
.venv/bin/python scripts/run_lean_prover.py --verify-only path/to/Proof.lean
```

### 2. Autonomous Numerical & Closed-Form Problem Solving (`solve`)
```bash
uv run prime-math solve "Find the sum of all positive integers n < 1000 coprime to 30."
```

### 3. Adversarial Falsification & Counterexample Hunting (`falsify`)
```bash
uv run prime-math falsify "For all positive integers n, n^2 + n + 41 is always a prime number."
```

### 4. Inductive Mathematical Law Discovery (`discover`)
```bash
uv run prime-math discover "[1, 2, 5, 14, 42, 132, 429]"
```

### 5. Interactive Persistent Math REPL (`repl` & `eval` & `step`)
```bash
# Interactive stateful REPL (SymPy, Z3, 50-dps mpmath, NetworkX, math_tools preloaded)
uv run prime-math repl

# One-liner expression evaluation
uv run prime-math eval "Matrix([[1, 2], [3, 4]]).eigenvals()"

# Step-by-step interactive solver session
uv run prime-math step start "Prove that every tree on n >= 2 vertices is bipartite."
uv run prime-math step next
```

### 6. Managing CoALA Procedural Heuristics (`heuristic` & `remediate`)
```bash
# Search existing procedural rules in TurboVec by semantic similarity
uv run prime-math heuristic search "graph neighborhood BFS" --limit 5

# Validate and commit a universal heuristic to TurboVec
uv run prime-math heuristic add "When upper-bounding the neighborhood |N(S)| of a connected vertex set S, express S as a shortest-path tree or BFS layering from a root r and charge each boundary vertex in N(S) to its unique earliest ancestor in S."

# Run automated 3-tier post-evaluation failure remediation
uv run prime-math remediate --latest 1
```

### 7. Running Benchmark Suites (TCS-Bench, Physics, Open Problems, FrontierMath)

#### Frontier Physics Benchmark Suite (Jacobson 1995 & Dorau–Much 2026 Baselines)
Run the 2-problem solved physics baseline suite with local Qwen 27B and domain-isolated physics procedural memory:
```bash
.venv/bin/python scripts/run_tcs_continuous_pipeline.py \
  --env-file .env.physics_qwen \
  --tasks-file data/physics/tasks/physics_tasks.json \
  --domain physics \
  --prove-dir data/eval_results/physics_qwen_solved_v1
```

#### Open Problem Deep Exploration
Run deep open-conjecture exploration on frontier open problems (e.g. 50 turns with literature search and adversarial auditing):
```bash
.venv/bin/python scripts/run_open_problems_prove.py \
  --problem-id baillie-psw \
  --max-iterations 50 \
  --workers 2
```

#### Canonical 2-Step Autonomous TCS-Bench Pipeline (Shared Directory)
```bash
# Set target model run directory (shared across both steps)
RUN_DIR="data/eval_results/tcs_qwen_2step_v1"

# --- Step 1: Fast Unassisted One-Shot Triage (T = 1) ---
# Populates RUN_DIR; locks in all single-turn wins (validity >= 0.50) with 1200s timeouts
.venv/bin/python scripts/run_tcs_onepass_baseline.py \
  --prove-dir "$RUN_DIR" \
  --limit 300 \
  --workers 4 \
  --timeout 1200 \
  --judge-timeout 1200 \
  --telegram

# --- Step 2: Multi-Turn Cognitive Harness (T <= 12) in the SAME Directory ---
# Automatically skips Step 1 passes (0 extra compute) and re-solves/escalates all Step 1
# non-passes through the 7-role multi-turn agent harness (Skeptic, Auditor, Overtime Gate)
.venv/bin/python scripts/run_tcs_continuous_pipeline.py \
  --env-file .env \
  --domain tcs \
  --prove-dir "$RUN_DIR" \
  --workers 4 \
  --max-iterations 8 \
  --tcs-judge \
  --skip-passed-only \
  --telegram

# --- Optional: Merging Historical Separate Runs ---
# If Step 1 and Step 2 were executed in separate directories, merge them into a unified dataset:
.venv/bin/python scripts/combine_tcs_runs.py \
  --harness-dir data/eval_results/tcs_pipeline_300_muse_v1 \
  --onepass-dir data/eval_results/tcs_onepass_muse_v1 \
  --output-dir data/eval_results/tcs_combined_muse_v1
```

#### Standalone Bench Prover & Calibrated Judge
```bash
# Standalone prover on a specific task range
.venv/bin/python scripts/run_tcs_bench_prove.py \
  --prove-dir data/eval_results/tcs_prove_run \
  --task-range 1-20 \
  --domain tcs \
  --workers 2

# Standalone calibrated judge (or --config lean for Lean 4 formal verification)
.venv/bin/python scripts/run_tcs_bench_judge.py \
  --prove-dir data/eval_results/tcs_prove_run \
  --config b \
  --workers 2

# 10-Gram Jaccard containment & zero-leakage audit
.venv/bin/python scripts/tcs_bench_leakage_audit.py post \
  --prove-dir data/eval_results/tcs_prove_run

# Epoch AI 50 Open Mathematical Problems Pipeline
.venv/bin/python scripts/run_open_problems_prove.py --workers 2

# FrontierMath & Project Euler Benchmarks
uv run prime-math frontier --problems 1 --no-fast-composer --workers 2
uv run prime-math bench --start 1 --end 10 --workers 2
```

---

## 🔌 Model Context Protocol (MCP) Server Mode

`prime-math` runs natively as an MCP server over `stdio` for MCP-compatible AI clients and coding assistants:
```bash
uv run prime-math mcp
```
Exposes 7 tools ([`core_engine/mcp_server.py`](core_engine/mcp_server.py)):
- `solve_math_problem(problem, max_iterations)`
- `run_math_code(code, timeout_seconds)`
- `reset_math_session()`
- `inspect_math_session()`
- `get_recent_thinking_log(lines)`
- `search_math_heuristics(query, limit)`
- `record_math_heuristic(rule)`

---

## 🛡️ Domain-Agnostic Architectural Invariant

While Proof-Harness's **CoALA Vector Memory** can be trained to specialize in any vertical domain via embeddings, the core Python codebase in `core_engine/` remains **100% domain-agnostic pure mathematics**:
1. **Upstream / Downstream Separation**: Domain-specific data ingestion, telemetry, and backtesting belong in downstream skills or applications, which interact with `proof_harness` by injecting abstract mathematical structures (matrices, graphs, stochastic kernels, polynomials) into `PersistentMathKernel` (`reset_kernel=False`) or posing formal conjectures.
2. **Pure Procedural Hygiene**: Automated validation in [`core_engine/heuristic_validation.py`](core_engine/heuristic_validation.py) ensures that only reusable, universal mathematical strategies are committed to procedural memory.

---

## 📚 Academic References

- **[Cognitive Architectures for Language Agents (CoALA)](https://arxiv.org/abs/2309.02427)** *(Sumers et al., Princeton University & Google DeepMind, 2023)*: The tripartite cognitive memory taxonomy (Working, Procedural, and Episodic Memory) extended in [`core_engine/memory.py`](core_engine/memory.py).
- **[Prime Agent: A Self-Improving RLM Harness](https://arxiv.org/abs/2608.23552)** *(Prime Intellect with Princeton and MIT, August 2026, arXiv:2608.23552)*: Persistent Python REPL execution environments and procedural memory consolidation for long-horizon agentic task solving.
- **[Towards Autonomous Mathematics Research](https://arxiv.org/abs/2602.10177)** *(Tony Feng, Trieu H. Trinh, Demis Hassabis, Thang Luong, et al., Google DeepMind, 2026, arXiv:2602.10177)*: Decoupled natural language verification, agentic harnesses (Aletheia), and inference-time scaling for research-level mathematics.
- **[TCS-Bench](https://arxiv.org/abs/2608.09538)** *(arXiv:2608.09538)*: The 300-problem research-level Theoretical Computer Science benchmark suite.

---

## 📄 License

This project is licensed under the [MIT License](LICENSE).



