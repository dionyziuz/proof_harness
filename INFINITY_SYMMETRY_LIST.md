# Infinity-Cracker & Symmetry Bounty Priority List (Post-Stage-0.5 Pruning)

*Last updated: 2026-12-12 | Live `conjectures.io` bounty baseline: `$1,428.16` per open problem (277 open, all accepting both Lean 4 proofs and counterexamples).*

All 5 previously queued banked analytic bounties (`erdos124_ne_zero`, `erdos949_sumfree`, `erdos467_primecover`, `erdos1192_just_basis`, `erdos44_sidon_extension`) were screened by our **Stage 0.5 Pre-Lean Architecture Gate** (`run_stage05_blueprints.py`) and returned **`PARK`** before burning Lean cycles. They have been moved out of the active queue below.

---

## Active Top 4 Candidates (Pending Stage 0.5 / Search Screening)

> **Status:** None of these 4 have been run through Stage 0.5 yet — run Stage 0.5 on `erdos749` first (and architecture/search screening on the 3 finite-witness/symmetry targets) before committing Lean slots.

| Rank | Candidate (`conjectures.io` Slug) | Bounty | Type | Banked Progress | Why It Survived Pruning |
|---:|---|---:|---|---|---|
| **1** | **`erdos749-erdos-749`** | `$1,428.16` | Analytic (High-Slack) | Fresh (0 decls) | Gives **both** $\varepsilon$ density slack ($\underline{d}(A+A) \ge 1-\varepsilon$) **and** bounded-representation slack ($1_A * 1_A(n) \ll_\varepsilon 1$). Cleanest remaining analytic target; **run Stage 0.5 first**. |
| **2** | **`erdos307-erdos-307`** | `$1,428.16` | 1-Witness Search | `erdos307` (0 decls) | A **single finite pair of prime sets** $P, Q$ with $\left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right) = 1$ closes the entire bounty in ~15 lines of Lean. |
| **3** | **`marcus_block_perm`** (`fulloldproblemscatalog-marcusblockpermanent-conjecture`) | `$1,428.16` | Symmetry / 1-Witness Disproof | **198 decls** (C35) | $\mathrm{perm}(A) \ge \mathrm{perm}([\mathrm{perm}(A_{ij})])$ for complex Hermitian PSD block matrices. Dual track: small PSD counterexample (numerical search + exact algebraic rounding) or symmetric-tensor lift. |
| **4** | **`math30_matmul47`** (`math30catalog-source16`) | `$1,428.16` | 1-Witness Tensor Search | **394 decls** (C42) | Complex $4 \times 4$ exact bilinear matrix multiplication in $\le 47$ products (AlphaEvolve hit 48). A single 47-rank tensor witness wins immediately. |

*(Optional Bonus 1-Witness Check: **`erdos835-erdos-835`** — one $k > 2$ and a $(k+1)$-coloring of $\binom{[2k]}{k}$ where every $(k+1)$-subset sees all $k+1$ colors.)*

---

## Explicitly Parked (Killed by Stage 0.5 or Zero-Slack Walls — Do NOT Burn Cycles)

- **Killed by Stage 0.5 Gate (`run_stage05_blueprints.py`):**
  - `erdos124_ne_zero` — `PARK` (Step 0, 76s: zero-slack $\sum 1/(d-1)=1$ boundary + Furstenberg $\times 3, \times 4, \times 5$ wall).
  - `erdos949_sumfree` — `PARK` (Step 0, 37s).
  - `erdos467_primecover` — `PARK` (Step 0, 53s).
  - `erdos1192_just_basis` — `PARK` (XHigh Referee, 16m: coupon-collector $(\ln M)^2$ wall + non-birational twisted cubics + tiling wall).
  - `erdos44_sidon_extension` — `PARK` (XHigh Referee, 17m: macroscopic ceiling $\frac{1}{\sqrt{2}}(1+\frac{1}{6k}) < 1$ + Alexeev–Mixon 2025 Singer obstruction + $M^{3/4}$ spectral variance wall).
- **Other Parked / Completed Walls:** `erdos445_modinv` (Kloosterman-sum barrier), `erdos699`, `math30_source21`, `erdos151_cliquetrans`, `erdos263_doubly_exp_irrationality`, `erdos243_sylvester`, `erdos28`, `erdos66`, `erdos32`, `erdos9`, `erdos789_subsetsum`.
