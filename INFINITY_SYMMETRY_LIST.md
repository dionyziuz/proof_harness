# Infinity-Cracker & Symmetry Bounty Priority List

*Last updated: 2026-12-12 | Live `conjectures.io` bounty baseline: `$1,428.16` per open problem (277 open, all accepting both Lean 4 proofs and counterexamples).*

This queue ranks open `conjectures.io` bounties that fit the **4 OpenAI Wall-Breaking Design Principles** (plus algebraic/group symmetry), **prioritizing campaigns where we already have banked Lean 4 progress**:

1. **Slack Tradeoff (#1):** Problem gives $\varepsilon$ or density/average slack (no rigid sharp-threshold wall).
2. **Engineered Support & Symmetry (#2):** Existential construction where we can engineer factorable, CRT, algebraic, or group-invariant supports.
3. **Lifted State Space & High Moments (#3):** Breaks 2nd-moment / Cauchy–Schwarz variance walls via lifted mark/label coordinates and high ($2k$-th) moments.
4. **Bulk-vs.-Exceptional Frequency Splitting (#4):** Splits Fourier/Mellin/Kloosterman energy into a bounded exceptional set + bulk cancellation (avoiding GRH-grade pointwise walls).

---

## Tier A — Existing Campaigns With Banked Progress (Resume First!)

| Rank | Local Campaign (`data/personal/numbertheory/`) | `conjectures.io` Slug | Bounty | Banked Progress | Matching Rules | Current Frontier & Next Breakthrough Move |
|---:|---|---|---:|---|---|---|
| **1** | **`erdos124_ne_zero`** | `erdos124-erdos124-ne-zero` | `$1,428.16` | **1,202 decls** (C144) | **#3 High Moments + #4 Freq. Splitting** | **#1 overall shot.** Already reduced to deep minor-arc Riesz product bounds for $F_3, F_4, F_5$ on $\{3,4,5\}$. Apply **#3** (lifted digit-mark state space + $2k$-th moment) + **#4** (exceptional-frequency count vs. bulk decay) instead of pointwise $L^2$ bounds. |
| **2** | **`erdos1192_just_basis`** | `erdos1192-erdos-1192` | `$1,428.16` | **246 decls** (C15) | **#2 Engineered Support + #3 Variance/Moment** | **$r = 2$ baseline already closed (`0 sorry`)!** Open frontier is order-$r$ bases ($r \ge 3$) with $\sum_{n \le x} f_r(n)^2 \ll x$. Pure $L^2$-average (not pointwise Erdős–Turán): engineer block/digit-factored bases with lifted collision-moment control. |
| **3** | **`erdos467_primecover`** | `erdos467-erdos-467` | `$1,428.16` | **102 decls** (C6) | **#1 Slack + #2 CRT Support Engineering** | Purely existential: choose residues $a_p \pmod p$ for $p \le x$ and bipartition primes $A \sqcup B$ so every $n < x$ is covered by both $A$ and $B$. Engineer CRT-aligned blocks + greedy/LLL alteration with zero prime-distribution wall. |
| **4** | **`erdos44_sidon_extension`** | `erdos44-erdos-44` | `$1,428.16` | **48 decls** (C6) | **#1 Slack $\varepsilon$ + #2 Algebraic Symmetry** | Extend any finite Sidon set $A \subseteq [1, N]$ to $A \cup B \subseteq [1, M]$ of size $\ge (1-\varepsilon)M^{1/2}$. Singer/Bose–Chowla sets already hit $(1-o(1))M^{1/2}$; engineer dilation/shift symmetry mod $q$ to kill 3-term collisions $b_1+b_2-b_3 \in A$. |
| **5** | **`math30_matmul47`** | `math30catalog-source16` | `$1,428.16` | **394 decls** (C42) | **#2 Group Symmetry (1-Witness Tensor)** | Complex $4 \times 4$ exact bilinear multiplication in $\le 47$ products (AlphaEvolve hit 48). A **single finite 47-rank tensor witness** (found via symmetry-restricted continuous/discrete optimization + exact algebraic rounding) wins the bounty immediately. |
| **6** | **`marcus_block_perm`** | `fulloldproblemscatalog-marcusblockpermanent-conjecture` | `$1,428.16` | **198 decls** (C35) | **#2 Symmetry + #3 Tensor Lift (or 1-Witness Disproof)** | $\mathrm{perm}(A) \ge \mathrm{perm}([\mathrm{perm}(A_{ij})])$ for complex Hermitian PSD block matrices. Dual track: either a single small PSD block counterexample (via numerical optimization + exact rational/cyclotomic rounding) or symmetric-tensor lift proof. |
| **7** | **`erdos949_sumfree`** | `erdos949-erdos-949` | `$1,428.16` | **258 decls** (C27) | **#2 Engineered Support / Group Symmetry** | Given sum-free $S \subseteq \mathbb{R}$, construct continuum $A \subseteq \mathbb{R} \setminus S$ with $A+A \subseteq \mathbb{R}\setminus S$. Engineer Cantor/Hamel/$\mathbb{Q}$-vector-space coset symmetry. |
| **8** | **`erdos445_modinv`** | `erdos445-erdos-445` | `$1,428.16` | **39 decls** (C5) | **#1 Slack ($c > 1/2$) + #4 Freq./Kloosterman Split** | For $c > 1/2$ and large prime $p$, every interval $(n, n+p^c)$ contains $a,b$ with $ab \equiv 1 \pmod p$. *(Harder — near Kloosterman-sum barrier, keep below Ranks 1–6 unless #4 frequency splitting yields a new twist.)* |

---

## Tier B — Fresh High-Fit `conjectures.io` Bounties (Zero Cycles Yet)

| Rank | `conjectures.io` Slug | Bounty | Statement (Short) | Matching Rules |
|---:|---|---:|---|---|
| **B1** | **`erdos749-erdos-749`** | `$1,428.16` | For every $\varepsilon > 0$, $\exists A \subseteq \mathbb{N}$ with $\underline{d}(A+A) \ge 1-\varepsilon$ and $1_A * 1_A(n) \ll_\varepsilon 1$. | **#1 Slack $\varepsilon$ + #2 Engineered Support + #3 Lifted Collision Control** — cleanest fresh analytic target on the entire site! |
| **B2** | **`erdos120-erdos-120`** | `$1,428.16` | For any infinite $A \subseteq \mathbb{R}$, must there exist $E \subseteq \mathbb{R}$ of positive measure containing no affine copy $aA + b$ ($a \ne 0$)? | **#1 Measure Slack + #2 Cantor/Fat-Cantor Support Engineering** |

---

## Tier C — Bonus "1-Witness" Finite / Symmetry Search Bounties (Fastest First-Bounty Path)

Not Infinity-Crackers — instead, **one single finite witness** (found via symmetry-guided SAT/GPU/algebraic search and verified in ~15 lines of Lean) wins the full `$1,428.16` bounty:

| Slug | Bounty | Witness Needed | Existing Dir? |
|---|---:|---|---|
| **`erdos307-erdos-307`** | `$1,428.16` | Finite prime sets $P, Q$ with $\left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right) = 1$. | `erdos307` (0 decls) |
| **`erdos835-erdos-835`** | `$1,428.16` | One $k > 2$ and a $(k+1)$-coloring of $\binom{[2k]}{k}$ where every $(k+1)$-subset sees all $k+1$ colors. | Fresh |
| **`erdos686-erdos-686-variants-four`** / **`-twenty-five`** | `$1,428.16` each | One triple $(k, m, n)$ ($k \ge 2, m \ge n+k$) with $\frac{\prod_{i=1}^k(m+i)}{\prod_{i=1}^k(n+i)} = 4$ (or $25$). | Fresh |

---

## Explicitly Parked / Excluded (Do NOT Burn Cycles Here)

These have deep banked libraries or look tempting, but hit **zero-slack universal / classical walls** where OpenAI's 4 rules do *not* break the core obstruction:
- **Parked 70+-cycle zero-slack walls:** `erdos699` (1,565 decls, already submitted to Palomar), `math30_source21` (1,298 decls, TCS sensitivity/block-sensitivity), `erdos151_cliquetrans` (811 decls, extremal graph theory), `erdos263_doubly_exp_irrationality` (686 decls, Palomar repo), `erdos243_sylvester` (519 decls, registered on Palomar).
- **Zero-slack traps on `conjectures.io`:** `erdos28` / `erdos66` (pointwise Erdős–Turán), `erdos32` (additive complement of primes — hidden prime-gap wall), `erdos9` (primes + $2^k + 2^\ell$), `erdos789_subsetsum` (intrinsic engine wall at C25), and all classical prime-pattern / irrationality / Ramsey conjectures.

---

## Recommended Execution Order Once `order2_combined` Closes `target_6` (7/7)

1. **Slot 1 (Resume Immediately):** **`erdos124_ne_zero`** (1,202 decls already banked; apply OpenAI #3 + #4 playbook directly to $F_3, F_4, F_5$).
2. **Slot 2 (Next after `oai` or parallel):** **`erdos1192_just_basis`** (246 decls banked, $r=2$ already closed) or **`erdos467_primecover`** (102 decls banked, pure CRT engineering).
3. **Side-Channel Search (GPU/SAT, no LLM cycles needed):** **`math30_matmul47`** / **`erdos835`** / **`erdos307`** for a fast 1-witness bounty hit.
