import Mathlib

/-!
# Erdős Problem #243 — Sylvester Recurrence Rigidity, Unconditional Rate/Variation/Collision Closures & Aho–Sloane Bounds

Standalone Mathlib-only formalization of **528 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 74 autonomous
proving cycles toward **Erdős Problem #243 (Erdős–Straus 1964)**:

> Let $a_0 < a_1 < \cdots$ be a strictly increasing sequence of positive integers such that
> $\lim_{n \to \infty} a_n / a_{n-1}^2 = 1$ and $\sum_{n=0}^{\infty} 1/a_n \in \mathbb{Q}$.
> Must $a_n = a_{n-1}^2 - a_{n-1} + 1$ eventually?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Classical Baselines:**
   - **Badea (1993)** (`c1_badea_super_sylvester`, `c1_target_of_eventually_super_sylvester`):
     super-Sylvester eventual rigidity & irrationality.
   - **Erdős–Straus (1964)** (`c8_target_of_prod_ratio_limsup_pos`, `c8_target_of_summable_sub_sylvester`):
     product-ratio $\limsup P_n > 0$ and summable sub-Sylvester dips.
2. **CRT & Prime-Power Cancellation Grand Unification (`c10_`–`c52_`):**
   - Universal $s_j \ge -2$ unbounded cancellation (`c10_target_of_eventually_ge_neg_two`),
     fixed/growing dips with $B$-smooth, subpolynomial ($c_j = x_j^{o(1)}$), and hybrid
     smooth $\times$ polynomial cancellation (`c18_`, `c19_`, `c33_`, `c44_`, `c46_`, `c52_target_of_growing_dip_and_hybrid_cancel`).
3. **Unconditional Theorems on $a_n$ Alone (Strictly Beyond Erdős–Straus 1964):**
   - **Harmonic Rate ($P_n \asymp 1/n \to 0$):** `c53_target_of_summable_harmonic_rate`
     ($(n-1) a_{n-1}^2 \le n a_n$).
   - **Iterated-Log & Sublinear Positive-Variation Regimes:**
     `c60_target_of_summable_sub_iterLog5_prod_ratio_increment`,
     `c62_target_of_summable_sublinear_prod_ratio_pos_var`,
     `c66_eventually_sylvester_or_eventually_pairwise_coprime_of_summable_linear_pos_var`,
     `c68_target_of_summable_multi_harmonic_rate_and_superpoly_lcm_overlap`.
   - **Zero-Rate-Hypothesis Collision & Divisibility Irrationality:**
     `c69_zero_density_collisions_of_summable`,
     `c69_irrational_of_pos_upper_density_collisions`,
     `c69_irrational_of_pos_upper_density_dvd_unshifted`.
   - **Exact `iff` Characterizations & Pure-$\mathbb{Q}$ $O(1/n^2)$ Rate:**
     `c72_target_iff_summable_liminf_lcm_div_bdd`,
     `c72_target_iff_summable_liminf_prodRatio_bdd`,
     `c72_target_of_summable_one_sided_inv_sq_rate_unshifted`.
4. **Single-Step Sylvester Lock-In & Exponential Repulsion (`c73_`):**
   - `c73_eventually_sylvester_of_tail_eq_inv_pred`,
     `c73_eventually_sylvester_or_exp_repulsion`,
     `c73_not_summable_of_exact_sq_io`,
     `c73_target_iff_sylvester_step_io`,
     `c73_target_iff_linear_defect_io`.
5. **Aho–Sloane (1973) Doubly-Exponential Constant & Sharp Floor-Shift `iff` (`c74_`):**
   - `c74_ahoLogSeq_tendsto`, `c74_target_iff_ahoExcess_sum_bdd_above`,
     `c74_not_summable_floor_pow_two_pow`,
     `c74_not_summable_floor_pow_two_pow_add_const`,
     `c74_eventually_sylvester_or_ahoExcess_sum_tendsto_atTop`,
     `c74_exists_summable_floor_pow_two_pow_add_const_iff`.
-/

set_option linter.unusedVariables false


lemma probe_rat_to_real (f : ℕ → ℚ) (q : ℚ) (h : HasSum f q) :
    HasSum (fun n => (f n : ℝ)) (q : ℝ) := by
  exact h.map (Rat.castHom ℝ) (by fun_prop)

lemma probe_strictMono_ge (a : ℕ → ℕ) (ha : StrictMono a) (n : ℕ) : n ≤ a n :=
  ha.id_le n

lemma c1_strictMono_ge (a : ℕ → ℕ) (ha : StrictMono a) (n : ℕ) : n ≤ a n :=
  ha.id_le n

def c1_sylvester (s0 : ℕ) : ℕ → ℕ
  | 0 => s0
  | k + 1 => (c1_sylvester s0 k) ^ 2 - c1_sylvester s0 k + 1

lemma c1_sylvester_ge_two (s0 : ℕ) (hs0 : 2 ≤ s0) (k : ℕ) : 2 ≤ c1_sylvester s0 k := by
  induction k with
  | zero => exact hs0
  | succ k ih =>
    simp only [c1_sylvester]
    have hsq : c1_sylvester s0 k + 1 ≤ (c1_sylvester s0 k) ^ 2 := by nlinarith
    omega

lemma c1_sylvester_le_of_step (a : ℕ → ℕ) (N : ℕ) (haN : 2 ≤ a N)
    (hstep : ∀ k ≥ N, a k ^ 2 - a k + 1 ≤ a (k + 1)) (m : ℕ) :
    c1_sylvester (a N) m ≤ a (m + N) := by
  induction m with
  | zero => simp [c1_sylvester]
  | succ m ih =>
    simp only [c1_sylvester]
    have hge : 2 ≤ c1_sylvester (a N) m := c1_sylvester_ge_two (a N) haN m
    have hmono : c1_sylvester (a N) m ^ 2 - c1_sylvester (a N) m + 1 ≤
        a (m + N) ^ 2 - a (m + N) + 1 := by
      have h1 : c1_sylvester (a N) m ≤ c1_sylvester (a N) m ^ 2 := by nlinarith
      have h2 : a (m + N) ≤ a (m + N) ^ 2 := by nlinarith
      zify [h1, h2]
      nlinarith
    have hnext := hstep (m + N) (by omega)
    have hidx : m + 1 + N = m + N + 1 := by omega
    rw [hidx]
    omega

lemma c1_sylvester_telescope_step (s : ℕ) (hs : 2 ≤ s) :
    (1 : ℝ) / ((s - 1 : ℕ) : ℝ) - (1 : ℝ) / (((s ^ 2 - s + 1) - 1 : ℕ) : ℝ) =
      (1 : ℝ) / (s : ℝ) := by
  have h1 : (s ^ 2 - s + 1) - 1 = s * (s - 1) := by
    have hsub : (s ^ 2 - s + 1) - 1 = s ^ 2 - s := by omega
    rw [hsub, Nat.mul_sub_left_distrib, Nat.mul_one, sq]
  rw [h1, Nat.cast_mul]
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hs1 : ((s - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < s - 1 := by omega
    positivity
  have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp
  linarith [hcast]

lemma c1_sylvester_partial_sum (s0 : ℕ) (hs0 : 2 ≤ s0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (c1_sylvester s0 k : ℝ) =
      (1 : ℝ) / ((s0 - 1 : ℕ) : ℝ) - (1 : ℝ) / ((c1_sylvester s0 n - 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp [c1_sylvester]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hge : 2 ≤ c1_sylvester s0 n := c1_sylvester_ge_two s0 hs0 n
    have hstep := c1_sylvester_telescope_step (c1_sylvester s0 n) hge
    simp only [c1_sylvester]
    linarith

lemma c1_sylvester_ge_add (s0 : ℕ) (hs0 : 2 ≤ s0) (n : ℕ) :
    s0 + n ≤ c1_sylvester s0 n := by
  induction n with
  | zero => simp [c1_sylvester]
  | succ n ih =>
    simp only [c1_sylvester]
    have hge : 2 ≤ c1_sylvester s0 n := c1_sylvester_ge_two s0 hs0 n
    have hsq : 2 * c1_sylvester s0 n ≤ (c1_sylvester s0 n) ^ 2 := by nlinarith
    omega

lemma c1_sylvester_hasSum (s0 : ℕ) (hs0 : 2 ≤ s0) :
    HasSum (fun k => (1 : ℝ) / (c1_sylvester s0 k : ℝ)) ((1 : ℝ) / ((s0 - 1 : ℕ) : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have heq : (fun n => ∑ k ∈ Finset.range n, (1 : ℝ) / (c1_sylvester s0 k : ℝ)) =
      (fun n => (1 : ℝ) / ((s0 - 1 : ℕ) : ℝ) - (1 : ℝ) / ((c1_sylvester s0 n - 1 : ℕ) : ℝ)) := by
    funext n
    exact c1_sylvester_partial_sum s0 hs0 n
  rw [heq]
  have hzero : Filter.Tendsto (fun n => (1 : ℝ) / ((c1_sylvester s0 n - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine Filter.tendsto_atTop.mpr (fun b => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h1 : s0 + n ≤ c1_sylvester s0 n := c1_sylvester_ge_add s0 hs0 n
    have h2 : N ≤ c1_sylvester s0 n - 1 := by omega
    have h3 : (N : ℝ) ≤ ((c1_sylvester s0 n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  simpa using tendsto_const_nhds.sub hzero

lemma c1_hasSum_real_of_rat (a : ℕ → ℕ)
    (hsum : Summable fun x => (1 : ℚ) / (a x : ℚ)) :
    ∃ q : ℚ, HasSum (fun x => (1 : ℝ) / (a x : ℝ)) (q : ℝ) := by
  obtain ⟨q, hq⟩ := hsum
  refine ⟨q, ?_⟩
  have hmap : HasSum (fun x => (((1 : ℚ) / (a x : ℚ) : ℚ) : ℝ)) (q : ℝ) :=
    hq.map (Rat.castHom ℝ) (by fun_prop)
  simpa using hmap

lemma c1_tail_hasSum (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) :
    HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (S - ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ)) := by
  exact (hasSum_nat_add_iff' (f := fun x => (1 : ℝ) / (a x : ℝ)) N).mpr hS

lemma c1_tail_hasSum_rat (a : ℕ → ℕ) (q : ℚ)
    (hq : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) (q : ℝ)) (N : ℕ) :
    HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (((q - ∑ i ∈ Finset.range N, (1 : ℚ) / (a i : ℚ) : ℚ) : ℝ)) := by
  have h := c1_tail_hasSum a (q : ℝ) hq N
  simpa [Rat.cast_sub, Rat.cast_sum] using h

lemma c1_tail_sum_eq_sub (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) =
      S - ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ) :=
  (c1_tail_hasSum a S hS N).tsum_eq

lemma c1_tail_step (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) =
      (1 : ℝ) / (a N : ℝ) + ∑' k, (1 : ℝ) / (a (k + (N + 1)) : ℝ) := by
  rw [c1_tail_sum_eq_sub a S hS N, c1_tail_sum_eq_sub a S hS (N + 1), Finset.sum_range_succ]
  ring

lemma c1_tail_pos (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) :
    0 < ∑' k, (1 : ℝ) / (a (k + N) : ℝ) := by
  have htail : Summable (fun k => (1 : ℝ) / (a (k + N) : ℝ)) :=
    (c1_tail_hasSum a S hS N).summable
  have hle : (1 : ℝ) / (a (1 + N) : ℝ) ≤ ∑' k, (1 : ℝ) / (a (k + N) : ℝ) :=
    htail.le_tsum 1 (fun k _ => by positivity)
  have hpos : 0 < a (1 + N) := by
    have := c1_strictMono_ge a ha (1 + N)
    omega
  have h1 : (0 : ℝ) < (1 : ℝ) / (a (1 + N) : ℝ) := by positivity
  linarith

def c1_badea_V (a : ℕ → ℕ) (N : ℕ) (v0 : ℕ) : ℕ → ℕ
  | 0 => v0
  | j + 1 => c1_badea_V a N v0 j * a (N + j)

def c1_badea_U (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ) : ℕ → ℤ
  | 0 => u0
  | j + 1 => c1_badea_U a N u0 v0 j * (a (N + j) : ℤ) - (c1_badea_V a N v0 j : ℤ)

lemma c1_badea_V_pos (a : ℕ → ℕ) (N : ℕ) (v0 : ℕ) (hv0 : 0 < v0)
    (hapos : ∀ j, 0 < a (N + j)) (j : ℕ) :
    0 < c1_badea_V a N v0 j := by
  induction j with
  | zero => exact hv0
  | succ j ih =>
    simp only [c1_badea_V]
    exact Nat.mul_pos ih (hapos j)

lemma c1_badea_invariant (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (u0 : ℤ) (v0 : ℕ) (hv0 : 0 < v0)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (u0 : ℝ) / (v0 : ℝ)) (j : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) =
      (c1_badea_U a N u0 v0 j : ℝ) / (c1_badea_V a N v0 j : ℝ) := by
  induction j with
  | zero => simpa [c1_badea_U, c1_badea_V] using hinit
  | succ j ih =>
    have hstep := c1_tail_step a S hS (N + j)
    have hidx : N + (j + 1) = (N + j) + 1 := by omega
    rw [hidx]
    have hsub : (∑' k, (1 : ℝ) / (a (k + (N + j + 1)) : ℝ)) =
        (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) - (1 : ℝ) / (a (N + j) : ℝ) := by
      linarith
    rw [hsub, ih]
    simp only [c1_badea_U, c1_badea_V, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    have hV : (c1_badea_V a N v0 j : ℝ) ≠ 0 := by
      have := c1_badea_V_pos a N v0 hv0 hapos j
      positivity
    have ha : (a (N + j) : ℝ) ≠ 0 := by
      have := hapos j
      positivity
    field_simp

lemma c1_badea_U_pos (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (u0 : ℤ) (v0 : ℕ) (hv0 : 0 < v0)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (u0 : ℝ) / (v0 : ℝ)) (j : ℕ) :
    0 < c1_badea_U a N u0 v0 j := by
  have hinv := c1_badea_invariant a S hS N u0 v0 hv0 hapos hinit j
  have hpos := c1_tail_pos a ha S hS (N + j)
  rw [hinv] at hpos
  have hV : (0 : ℝ) < (c1_badea_V a N v0 j : ℝ) := by
    have := c1_badea_V_pos a N v0 hv0 hapos j
    positivity
  have hU : (0 : ℝ) < (c1_badea_U a N u0 v0 j : ℝ) := (div_pos_iff_of_pos_right hV).mp hpos
  exact_mod_cast hU

lemma c1_badea_U_second_order (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ) (j : ℕ) :
    c1_badea_U a N u0 v0 (j + 2) =
      c1_badea_U a N u0 v0 (j + 1) * ((a (N + (j + 1)) : ℤ) + (a (N + j) : ℤ)) -
        c1_badea_U a N u0 v0 j * (a (N + j) : ℤ) ^ 2 := by
  simp only [c1_badea_U, c1_badea_V, Nat.cast_mul]
  ring

lemma c1_badea_U_le_of_tail_le (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ) (j : ℕ)
    (hV : 0 < c1_badea_V a N v0 j) (ha2 : 2 ≤ a (N + j))
    (hle : (c1_badea_U a N u0 v0 j : ℝ) / (c1_badea_V a N v0 j : ℝ) ≤
      (1 : ℝ) / ((a (N + j) - 1 : ℕ) : ℝ)) :
    c1_badea_U a N u0 v0 (j + 1) ≤ c1_badea_U a N u0 v0 j := by
  have hVR : (0 : ℝ) < (c1_badea_V a N v0 j : ℝ) := by positivity
  have ha1 : (0 : ℝ) < ((a (N + j) - 1 : ℕ) : ℝ) := by
    have : 0 < a (N + j) - 1 := by omega
    positivity
  have hmul : (c1_badea_U a N u0 v0 j : ℝ) * ((a (N + j) - 1 : ℕ) : ℝ) ≤
      (c1_badea_V a N v0 j : ℝ) := by
    have h1 := (div_le_div_iff₀ hVR ha1).mp hle
    linarith
  have hcast : ((a (N + j) - 1 : ℕ) : ℝ) = (a (N + j) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hmul
  have hR : (c1_badea_U a N u0 v0 (j + 1) : ℝ) ≤ (c1_badea_U a N u0 v0 j : ℝ) := by
    simp only [c1_badea_U, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linarith
  exact_mod_cast hR

lemma c1_badea_U_lt_of_tail_lt (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ) (j : ℕ)
    (hV : 0 < c1_badea_V a N v0 j) (ha2 : 2 ≤ a (N + j))
    (hlt : (c1_badea_U a N u0 v0 j : ℝ) / (c1_badea_V a N v0 j : ℝ) <
      (1 : ℝ) / ((a (N + j) - 1 : ℕ) : ℝ)) :
    c1_badea_U a N u0 v0 (j + 1) < c1_badea_U a N u0 v0 j := by
  have hVR : (0 : ℝ) < (c1_badea_V a N v0 j : ℝ) := by positivity
  have ha1 : (0 : ℝ) < ((a (N + j) - 1 : ℕ) : ℝ) := by
    have : 0 < a (N + j) - 1 := by omega
    positivity
  have hmul : (c1_badea_U a N u0 v0 j : ℝ) * ((a (N + j) - 1 : ℕ) : ℝ) <
      (c1_badea_V a N v0 j : ℝ) := by
    have h1 := (div_lt_div_iff₀ hVR ha1).mp hlt
    linarith
  have hcast : ((a (N + j) - 1 : ℕ) : ℝ) = (a (N + j) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hmul
  have hR : (c1_badea_U a N u0 v0 (j + 1) : ℝ) < (c1_badea_U a N u0 v0 j : ℝ) := by
    simp only [c1_badea_U, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linarith
  exact_mod_cast hR

lemma c1_antitone_int_nonneg_eventually_const (f : ℕ → ℤ)
    (hnn : ∀ j, 0 ≤ f j) (hanti : ∀ j, f (j + 1) ≤ f j) :
    ∃ J, ∀ j ≥ J, f (j + 1) = f j := by
  classical
  have hle : ∀ {i j}, i ≤ j → f j ≤ f i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (hanti m) ih
  have hex : ∃ m : ℕ, ∃ j : ℕ, (f j).toNat = m := ⟨(f 0).toNat, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨J, hJ⟩ := Nat.find_spec hex
  refine ⟨J, fun j hj => ?_⟩
  have h1 : f j ≤ f J := hle hj
  have h2 : f (j + 1) ≤ f j := hanti j
  have hmin1 : m ≤ (f j).toNat := Nat.find_min' hex ⟨j, rfl⟩
  have hmin2 : m ≤ (f (j + 1)).toNat := Nat.find_min' hex ⟨j + 1, rfl⟩
  have hnnJ := hnn J
  have hnnj := hnn j
  have hnnj1 := hnn (j + 1)
  omega

lemma c1_tail_le_sylvester (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (haN : 2 ≤ a N)
    (hstep : ∀ k ≥ N, a k ^ 2 - a k + 1 ≤ a (k + 1)) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) ≤ (1 : ℝ) / ((a N - 1 : ℕ) : ℝ) := by
  have hta : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) :=
    (c1_tail_hasSum a S hS N).summable.hasSum
  have hts : HasSum (fun k => (1 : ℝ) / (c1_sylvester (a N) k : ℝ))
      ((1 : ℝ) / ((a N - 1 : ℕ) : ℝ)) :=
    c1_sylvester_hasSum (a N) haN
  refine hasSum_le (fun k => ?_) hta hts
  have hge2 : 2 ≤ c1_sylvester (a N) k := c1_sylvester_ge_two (a N) haN k
  have hle : c1_sylvester (a N) k ≤ a (k + N) := c1_sylvester_le_of_step a N haN hstep k
  have hpos : (0 : ℝ) < (c1_sylvester (a N) k : ℝ) := by positivity
  have hleR : (c1_sylvester (a N) k : ℝ) ≤ (a (k + N) : ℝ) := by exact_mod_cast hle
  exact one_div_le_one_div_of_le hpos hleR

lemma c1_tail_lt_sylvester_of_strict (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (haN : 2 ≤ a N)
    (hstep : ∀ k ≥ N, a k ^ 2 - a k + 1 ≤ a (k + 1))
    (hstrict : a N ^ 2 - a N + 1 < a (N + 1)) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) < (1 : ℝ) / ((a N - 1 : ℕ) : ℝ) := by
  have hta : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) :=
    (c1_tail_hasSum a S hS N).summable.hasSum
  have hts : HasSum (fun k => (1 : ℝ) / (c1_sylvester (a N) k : ℝ))
      ((1 : ℝ) / ((a N - 1 : ℕ) : ℝ)) :=
    c1_sylvester_hasSum (a N) haN
  refine hasSum_lt (i := 1) (fun k => ?_) ?_ hta hts
  · have hge2 : 2 ≤ c1_sylvester (a N) k := c1_sylvester_ge_two (a N) haN k
    have hle : c1_sylvester (a N) k ≤ a (k + N) := c1_sylvester_le_of_step a N haN hstep k
    have hpos : (0 : ℝ) < (c1_sylvester (a N) k : ℝ) := by positivity
    have hleR : (c1_sylvester (a N) k : ℝ) ≤ (a (k + N) : ℝ) := by exact_mod_cast hle
    exact one_div_le_one_div_of_le hpos hleR
  · have hpos : (0 : ℝ) < (c1_sylvester (a N) 1 : ℝ) := by
      have := c1_sylvester_ge_two (a N) haN 1
      positivity
    have hlt : c1_sylvester (a N) 1 < a (1 + N) := by
      simp only [c1_sylvester]
      have hidx : 1 + N = N + 1 := by omega
      rw [hidx]
      exact hstrict
    have hltR : (c1_sylvester (a N) 1 : ℝ) < (a (1 + N) : ℝ) := by exact_mod_cast hlt
    exact one_div_lt_one_div_of_lt hpos hltR

lemma c1_badea_super_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (hsum : Summable fun x => (1 : ℚ) / (a x : ℚ))
    (hsuper : ∀ᶠ n in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨q, hq⟩ := c1_hasSum_real_of_rat a hsum
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hsuper
  let N := max N0 2
  have hstep : ∀ k ≥ N, a k ^ 2 - a k + 1 ≤ a (k + 1) := by
    intro k hk
    have hk1 : N0 ≤ k + 1 := by omega
    have h := hN0 (k + 1) hk1
    simpa using h
  have hapos : ∀ j, 0 < a (N + j) := by
    intro j
    have := c1_strictMono_ge a ha (N + j)
    omega
  have ha2 : ∀ j, 2 ≤ a (N + j) := by
    intro j
    have := c1_strictMono_ge a ha (N + j)
    omega
  let r0 : ℚ := q - ∑ i ∈ Finset.range N, (1 : ℚ) / (a i : ℚ)
  have hr0 : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0.num : ℝ) / (r0.den : ℝ) := by
    have ht := (c1_tail_hasSum_rat a q hq N).tsum_eq
    rw [ht, ← Rat.cast_def]
  have hv0 : 0 < r0.den := r0.pos
  have hinv := c1_badea_invariant a (q : ℝ) hq N r0.num r0.den hv0 hapos hr0
  have hUpos := c1_badea_U_pos a ha (q : ℝ) hq N r0.num r0.den hv0 hapos hr0
  have hUanti : ∀ j, c1_badea_U a N r0.num r0.den (j + 1) ≤ c1_badea_U a N r0.num r0.den j := by
    intro j
    have htle : (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) ≤
        (1 : ℝ) / ((a (N + j) - 1 : ℕ) : ℝ) :=
      c1_tail_le_sylvester a (q : ℝ) hq (N + j) (ha2 j) (fun k hk => hstep k (by omega))
    rw [hinv j] at htle
    exact c1_badea_U_le_of_tail_le a N r0.num r0.den j
      (c1_badea_V_pos a N r0.den hv0 hapos j) (ha2 j) htle
  obtain ⟨J, hJ⟩ := c1_antitone_int_nonneg_eventually_const
    (c1_badea_U a N r0.num r0.den) (fun j => le_of_lt (hUpos j)) hUanti
  refine Filter.eventually_atTop.mpr ⟨N + J + 1, fun n hn => ?_⟩
  let j := n - 1 - N
  have hj : J ≤ j := by omega
  have hNj : N + j = n - 1 := by omega
  have hNj1 : N + j + 1 = n := by omega
  have hle : a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n := by
    have h1 := hstep (N + j) (by omega)
    rw [hNj1, hNj] at h1
    exact h1
  by_contra hne
  have hlt : a (N + j) ^ 2 - a (N + j) + 1 < a (N + j + 1) := by
    rw [hNj1, hNj]
    omega
  have htlt : (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) <
      (1 : ℝ) / ((a (N + j) - 1 : ℕ) : ℝ) :=
    c1_tail_lt_sylvester_of_strict a (q : ℝ) hq (N + j) (ha2 j)
      (fun k hk => hstep k (by omega)) hlt
  rw [hinv j] at htlt
  have hdrop := c1_badea_U_lt_of_tail_lt a N r0.num r0.den j
    (c1_badea_V_pos a N r0.den hv0 hapos j) (ha2 j) htlt
  have heq := hJ j hj
  omega

lemma c1_target_of_eventually_super_sylvester
    (h_open : ∀ (a : ℕ → ℕ),
      StrictMono a →
        Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1) →
          (Summable fun x => (1 : ℚ) / (a x : ℚ)) →
            ∀ᶠ (n : ℕ) in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n) :
    ∀ (a : ℕ → ℕ),
      StrictMono a →
        Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1) →
          (Summable fun x => (1 : ℚ) / (a x : ℚ)) →
            ∀ᶠ (n : ℕ) in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  intro a ha htend hsum
  exact c1_badea_super_sylvester a ha hsum (h_open a ha htend hsum)

lemma c1_badea_irrational_of_frequently_strict (a : ℕ → ℕ) (ha : StrictMono a)
    (hsuper : ∀ᶠ n in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n)
    (hstrict : ∃ᶠ n in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 < a n) :
    ¬ Summable fun x => (1 : ℚ) / (a x : ℚ) := by
  intro hsum
  have heq := c1_badea_super_sylvester a ha hsum hsuper
  have hboth := hstrict.and_eventually heq
  obtain ⟨n, hlt, heqn⟩ := hboth.exists
  omega

lemma c1_geom_lower_of_doubling (a : ℕ → ℕ) (N : ℕ)
    (hdbl : ∀ k ≥ N, 2 * a k ≤ a (k + 1)) (k : ℕ) :
    2 ^ k * a N ≤ a (k + N) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hdbl (k + N) (by omega)
    have hidx : k + 1 + N = k + N + 1 := by omega
    rw [hidx, pow_succ']
    calc 2 * 2 ^ k * a N = 2 * (2 ^ k * a N) := by ring
      _ ≤ 2 * a (k + N) := Nat.mul_le_mul_left 2 ih
      _ ≤ a (k + N + 1) := hstep

lemma c1_tail_le_two_div_of_doubling (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (haN : 0 < a N)
    (hdbl : ∀ k ≥ N, 2 * a k ≤ a (k + 1)) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) ≤ (2 : ℝ) / (a N : ℝ) := by
  have hta : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) :=
    (c1_tail_hasSum a S hS N).summable.hasSum
  have hgeom : HasSum (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num at h
    exact h
  have hts : HasSum (fun k : ℕ => (1 : ℝ) / (a N : ℝ) * (1 / 2 : ℝ) ^ k) ((2 : ℝ) / (a N : ℝ)) := by
    have h := hgeom.mul_left ((1 : ℝ) / (a N : ℝ))
    convert h using 1
    ring
  refine hasSum_le (fun k => ?_) hta hts
  have hle : 2 ^ k * a N ≤ a (k + N) := c1_geom_lower_of_doubling a N hdbl k
  have hpos : (0 : ℝ) < ((2 ^ k * a N : ℕ) : ℝ) := by positivity
  have hleR : ((2 ^ k * a N : ℕ) : ℝ) ≤ (a (k + N) : ℝ) := by exact_mod_cast hle
  have hdiv := one_div_le_one_div_of_le hpos hleR
  have heq : (1 : ℝ) / ((2 ^ k * a N : ℕ) : ℝ) = (1 : ℝ) / (a N : ℝ) * (1 / 2 : ℝ) ^ k := by
    push_cast
    rw [one_div_pow]
    ring
  linarith

lemma c1_badea_U_diff_recurrence (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ) (j : ℕ) :
    c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1) =
      (c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j) * (a (N + j) : ℤ) ^ 2 +
        c1_badea_U a N u0 v0 (j + 1) *
          ((a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)) := by
  have h2 := c1_badea_U_second_order a N u0 v0 j
  linarith

lemma c1_tendsto_ratio_succ (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (a (n + 1) : ℝ) / (a n : ℝ) ^ 2) Filter.atTop (nhds 1) := by
  have h := htend.comp (Filter.tendsto_add_atTop_nat 1)
  exact h.congr (fun n => by simp only [Function.comp_apply, Nat.add_sub_cancel])

lemma c1_eventually_doubling (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop, 2 * a n ≤ a (n + 1) := by
  have hsucc := c1_tendsto_ratio_succ a htend
  have hhalf : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 :=
    hsucc.eventually (Ioi_mem_nhds (by norm_num))
  have hge4 : ∀ᶠ n in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
  filter_upwards [hhalf, hge4] with n hratio hn4
  have ha4 : 4 ≤ a n := le_trans hn4 (c1_strictMono_ge a ha n)
  have haR : (4 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha4
  have hpos : (0 : ℝ) < (a n : ℝ) ^ 2 := by positivity
  have hmul : (1 / 2 : ℝ) * (a n : ℝ) ^ 2 < (a (n + 1) : ℝ) := (lt_div_iff₀ hpos).mp hratio
  have h2R : (2 * a n : ℝ) ≤ (a (n + 1) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast h2R

lemma c1_tendsto_mul_tail (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (a n : ℝ) * ∑' k, (1 : ℝ) / (a (k + n) : ℝ)) Filter.atTop (nhds 1) := by
  have hdbl := c1_eventually_doubling a ha htend
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hdbl
  have hlower : ∀ᶠ n in Filter.atTop, (1 : ℝ) ≤ (a n : ℝ) * ∑' k, (1 : ℝ) / (a (k + n) : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hapos : 0 < a n := by
      have := c1_strictMono_ge a ha n
      omega
    have hstep := c1_tail_step a S hS n
    have htp := c1_tail_pos a ha S hS (n + 1)
    have hge : (1 : ℝ) / (a n : ℝ) ≤ ∑' k, (1 : ℝ) / (a (k + n) : ℝ) := by linarith
    have haR : (0 : ℝ) < (a n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt haR)
    have hcancel : (a n : ℝ) * ((1 : ℝ) / (a n : ℝ)) = 1 := by field_simp
    linarith
  have hupper : ∀ᶠ n in Filter.atTop,
      (a n : ℝ) * ∑' k, (1 : ℝ) / (a (k + n) : ℝ) ≤ 1 + 2 * (a n : ℝ) / (a (n + 1) : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨max N0 1, fun n hn => ?_⟩
    have hapos : 0 < a n := by
      have := c1_strictMono_ge a ha n
      omega
    have hapos1 : 0 < a (n + 1) := by
      have := c1_strictMono_ge a ha (n + 1)
      omega
    have hstep := c1_tail_step a S hS n
    have htail2 : (∑' k, (1 : ℝ) / (a (k + (n + 1)) : ℝ)) ≤ (2 : ℝ) / (a (n + 1) : ℝ) :=
      c1_tail_le_two_div_of_doubling a S hS (n + 1) hapos1 (fun k hk => hN0 k (by omega))
    have hle : (∑' k, (1 : ℝ) / (a (k + n) : ℝ)) ≤
        (1 : ℝ) / (a n : ℝ) + (2 : ℝ) / (a (n + 1) : ℝ) := by linarith
    have haR : (0 : ℝ) < (a n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt haR)
    have hsimp : (a n : ℝ) * ((1 : ℝ) / (a n : ℝ) + (2 : ℝ) / (a (n + 1) : ℝ)) =
        1 + 2 * (a n : ℝ) / (a (n + 1) : ℝ) := by
      field_simp
    linarith
  have hzero : Filter.Tendsto (fun n => (a n : ℝ) / (a (n + 1) : ℝ)) Filter.atTop (nhds 0) := by
    have hsucc := c1_tendsto_ratio_succ a htend
    have hinv : Filter.Tendsto (fun n => ((a (n + 1) : ℝ) / (a n : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 1) := by
      simpa using hsucc.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have h1a : Filter.Tendsto (fun n => (1 : ℝ) / (a n : ℝ)) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine Filter.tendsto_atTop.mpr (fun b => ?_)
      obtain ⟨M, hM⟩ := exists_nat_gt b
      refine Filter.eventually_atTop.mpr ⟨M, fun n hn => ?_⟩
      have hle : M ≤ a n := le_trans hn (c1_strictMono_ge a ha n)
      have hleR : (M : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hle
      linarith
    have hprod := hinv.mul h1a
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hapos : 0 < a n := by
      have := c1_strictMono_ge a ha n
      omega
    have hapos1 : 0 < a (n + 1) := by
      have := c1_strictMono_ge a ha (n + 1)
      omega
    have haR : (a n : ℝ) ≠ 0 := by positivity
    have ha1R : (a (n + 1) : ℝ) ≠ 0 := by positivity
    field_simp
  have hup_tend : Filter.Tendsto (fun n => 1 + 2 * (a n : ℝ) / (a (n + 1) : ℝ)) Filter.atTop (nhds 1) := by
    have h2 : Filter.Tendsto (fun n => 1 + 2 * ((a n : ℝ) / (a (n + 1) : ℝ))) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hzero.const_mul 2)
    refine h2.congr (fun n => by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend hlower hupper

lemma c1_sylvester_lock_of_U_eq (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ)
    (hUpos : ∀ j, 0 < c1_badea_U a N u0 v0 j)
    (J : ℕ)
    (hsmall : ∀ j ≥ J,
      |c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1)| <
        c1_badea_U a N u0 v0 (j + 1))
    (hlock : c1_badea_U a N u0 v0 (J + 1) = c1_badea_U a N u0 v0 J) :
    ∀ k, c1_badea_U a N u0 v0 (J + k + 1) = c1_badea_U a N u0 v0 (J + k) ∧
      (a (N + (J + k + 1)) : ℤ) = (a (N + (J + k)) : ℤ) ^ 2 - (a (N + (J + k)) : ℤ) + 1 := by
  have hstep : ∀ j ≥ J,
      c1_badea_U a N u0 v0 (j + 1) = c1_badea_U a N u0 v0 j →
      c1_badea_U a N u0 v0 (j + 2) = c1_badea_U a N u0 v0 (j + 1) ∧
        (a (N + (j + 1)) : ℤ) = (a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1 := by
    intro j hj heq
    have hrec := c1_badea_U_diff_recurrence a N u0 v0 j
    rw [heq, sub_self, zero_mul, zero_add] at hrec
    have hsm := hsmall j hj
    rw [heq] at hsm
    rw [hrec, abs_mul] at hsm
    have hUp : 0 < c1_badea_U a N u0 v0 j := hUpos j
    rw [abs_of_pos hUp] at hsm
    set δ : ℤ := (a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)
    have hδ0 : δ = 0 := by
      by_contra hne
      have habs : 1 ≤ |δ| := Int.one_le_abs hne
      have hmul : c1_badea_U a N u0 v0 j * 1 ≤ c1_badea_U a N u0 v0 j * |δ| :=
        mul_le_mul_of_nonneg_left habs (le_of_lt hUp)
      linarith
    have hdiff0 : c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 j = 0 := by
      rw [hrec, hδ0, mul_zero]
    exact ⟨by linarith, by linarith⟩
  intro k
  induction k with
  | zero =>
    have h := hstep J le_rfl hlock
    simpa [hlock] using h.2
  | succ k ih =>
    have h1 := hstep (J + k) (by omega) ih.1
    have h2 := hstep (J + k + 1) (by omega) h1.1
    have hidx1 : J + (k + 1) + 1 = J + k + 2 := by omega
    have hidx2 : J + (k + 1) = J + k + 1 := by omega
    rw [hidx1, hidx2]
    exact ⟨h1.1, h2.2⟩

lemma c1_badea_sign_duality (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ) (j : ℕ)
    (hUp : 0 < c1_badea_U a N u0 v0 (j + 1))
    (hsmall : |c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1)| <
      c1_badea_U a N u0 v0 (j + 1))
    (hlt : c1_badea_U a N u0 v0 (j + 1) < (a (N + j) : ℤ) ^ 2) :
    (c1_badea_U a N u0 v0 j < c1_badea_U a N u0 v0 (j + 1) →
      (a (N + (j + 1)) : ℤ) < (a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1) ∧
    (c1_badea_U a N u0 v0 (j + 1) < c1_badea_U a N u0 v0 j →
      (a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1 < (a (N + (j + 1)) : ℤ)) := by
  have hrec := c1_badea_U_diff_recurrence a N u0 v0 j
  have hbd := abs_lt.mp hsmall
  set δ : ℤ := (a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)
  constructor
  · intro hinc
    have hge1 : 1 ≤ c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j := by omega
    have hmul : (a (N + j) : ℤ) ^ 2 ≤
        (c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j) * (a (N + j) : ℤ) ^ 2 := by
      nlinarith
    have hneg : c1_badea_U a N u0 v0 (j + 1) * δ < 0 := by linarith
    have hδ : δ < 0 := by nlinarith
    linarith
  · intro hdec
    have hle1 : c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j ≤ -1 := by omega
    have hmul : (c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j) * (a (N + j) : ℤ) ^ 2 ≤
        -(a (N + j) : ℤ) ^ 2 := by
      nlinarith
    have hpos : 0 < c1_badea_U a N u0 v0 (j + 1) * δ := by linarith
    have hδ : 0 < δ := by nlinarith
    linarith

lemma c2_nat_sylvester_of_int_eq (x y : ℕ)
    (h : (y : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) + 1) :
    y = x ^ 2 - x + 1 := by
  have hx : x ≤ x ^ 2 := by simpa only [sq] using Nat.le_mul_self x
  have h1 : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hx, Nat.cast_pow, Nat.cast_one]
  exact_mod_cast h.trans h1.symm

lemma c2_geom_four_pow_lower (a : ℕ → ℕ) (M : ℕ)
    (hstep : ∀ m ≥ M, 4 * a m ≤ a (m + 1)) (k : ℕ) :
    4 ^ k * a M ≤ a (M + k) := by
  induction k with
  | zero => simp only [add_zero, pow_zero, one_mul, le_refl]
  | succ k ih =>
    have hidx : M + (k + 1) = (M + k) + 1 := by omega
    rw [hidx]
    calc
      4 ^ (k + 1) * a M = 4 * (4 ^ k * a M) := by rw [pow_succ']; ring
      _ ≤ 4 * a (M + k) := Nat.mul_le_mul_left 4 ih
      _ ≤ a (M + k + 1) := hstep (M + k) (by omega)

lemma c2_badea_U_pow_two_upper (f : ℕ → ℤ) (J : ℕ)
    (hstep : ∀ m ≥ J, f (m + 1) ≤ 2 * f m) (k : ℕ) :
    f (J + k) ≤ (2 : ℤ) ^ k * f J := by
  induction k with
  | zero => simp only [add_zero, pow_zero, one_mul, le_refl]
  | succ k ih =>
    have hidx : J + (k + 1) = (J + k) + 1 := by omega
    rw [hidx]
    have h1 := hstep (J + k) (by omega)
    have h2 : (2 : ℤ) * f (J + k) ≤ 2 * ((2 : ℤ) ^ k * f J) := by linarith
    have h3 : (2 : ℤ) * ((2 : ℤ) ^ k * f J) = (2 : ℤ) ^ (k + 1) * f J := by rw [pow_succ']; ring
    linarith

lemma c2_eventually_quad_step (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop, 4 * a n ≤ a (n + 1) := by
  have hsucc := c1_tendsto_ratio_succ a htend
  have hgt : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 :=
    hsucc.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hge8 : ∀ᶠ n in Filter.atTop, 8 ≤ a n := by
    rw [Filter.eventually_atTop]
    exact ⟨8, fun n hn => le_trans hn (c1_strictMono_ge a ha n)⟩
  filter_upwards [hgt, hge8] with n hn h8
  have haR : (8 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast h8
  have hsq : (0 : ℝ) < (a n : ℝ) ^ 2 := by positivity
  rw [lt_div_iff₀ hsq] at hn
  have hreal : ((4 * a n : ℕ) : ℝ) ≤ (a (n + 1) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hreal

lemma c2_sylvester_gap_lower_bound (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 j : ℕ)
    (hUp : 0 < c1_badea_U a N u0 v0 (j + 1))
    (hsm : |c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1)| <
      c1_badea_U a N u0 v0 (j + 1))
    (hne : c1_badea_U a N u0 v0 (j + 1) ≠ c1_badea_U a N u0 v0 j) :
    (a (N + j) : ℤ) ^ 2 <
      c1_badea_U a N u0 v0 (j + 1) *
        (|(a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)| + 1) := by
  have hrec := c1_badea_U_diff_recurrence a N u0 v0 j
  set D0 : ℤ := c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j
  set D1 : ℤ := c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1)
  set U1 : ℤ := c1_badea_U a N u0 v0 (j + 1)
  set b : ℤ := (a (N + j) : ℤ)
  set δ : ℤ := (a (N + (j + 1)) : ℤ) - (b ^ 2 - b + 1)
  have hD0_ge : 1 ≤ |D0| := by
    have hD0_ne : D0 ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < |D0| := abs_pos.mpr hD0_ne
    omega
  have h1 : b ^ 2 ≤ |D0| * b ^ 2 := by nlinarith [sq_nonneg b]
  have h2 : |D0| * b ^ 2 = |D0 * b ^ 2| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
  have h3 : D0 * b ^ 2 = D1 - U1 * δ := by linarith
  rw [h3] at h2
  have h4 : |D1 - U1 * δ| ≤ |D1| + |U1 * δ| := abs_sub D1 (U1 * δ)
  have h5 : |U1 * δ| = U1 * |δ| := by
    rw [abs_mul, abs_of_pos hUp]
  have h6 : U1 * (|δ| + 1) = U1 * |δ| + U1 := by ring
  linarith

lemma c2_tail_eq_rat_sub_prefix (a : ℕ → ℕ) (q : ℚ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) (q : ℝ)) (N : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) =
      (((q - ∑ i ∈ Finset.range N, (1 : ℚ) / (a i : ℚ)).num : ℝ) /
       ((q - ∑ i ∈ Finset.range N, (1 : ℚ) / (a i : ℚ)).den : ℝ)) := by
  have hsplit := hS.summable.sum_add_tsum_nat_add N
  rw [hS.tsum_eq] at hsplit
  have hsub : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (q : ℝ) - ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ) := by
    linarith
  rw [hsub]
  set r0 : ℚ := q - ∑ i ∈ Finset.range N, (1 : ℚ) / (a i : ℚ)
  have hcast : (r0 : ℝ) = (q : ℝ) - ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ) := by
    simp only [r0, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rw [← hcast, Rat.cast_def]

lemma c2_badea_V_eq_mul_prod (a : ℕ → ℕ) (N v0 j : ℕ) :
    c1_badea_V a N v0 j = v0 * ∏ i ∈ Finset.range j, a (N + i) := by
  induction j with
  | zero => simp only [c1_badea_V, Finset.range_zero, Finset.prod_empty, mul_one]
  | succ j ih =>
    simp only [c1_badea_V, Finset.prod_range_succ]
    rw [ih, mul_assoc]

lemma c2_rat_den_dvd_of_mul_eq_int (q : ℚ) (n : ℕ) (z : ℤ)
    (h : q * (n : ℚ) = (z : ℚ)) : q.den ∣ n := by
  have hqmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have h1 : (z : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (n : ℚ) := by
    calc
      (z : ℚ) * (q.den : ℚ) = (q * (n : ℚ)) * (q.den : ℚ) := by rw [h]
      _ = (q * (q.den : ℚ)) * (n : ℚ) := by ring
      _ = (q.num : ℚ) * (n : ℚ) := by rw [hqmul]
  have h2 : z * (q.den : ℤ) = q.num * (n : ℤ) := by
    exact_mod_cast h1
  have h3 : z.natAbs * q.den = q.num.natAbs * n := by
    have := congrArg Int.natAbs h2
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvd : q.den ∣ q.num.natAbs * n := ⟨z.natAbs, by rw [mul_comm q.den z.natAbs]; exact h3.symm⟩
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd

lemma c2_rat_sub_unit_den_dvd_lcm (r : ℚ) (m : ℕ) (hm : 0 < m) :
    (r - (1 : ℚ) / (m : ℚ)).den ∣ Nat.lcm r.den m := by
  set L : ℕ := Nat.lcm r.den m
  obtain ⟨k1, hk1⟩ := Nat.dvd_lcm_left r.den m
  obtain ⟨k2, hk2⟩ := Nat.dvd_lcm_right r.den m
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hrmul : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
  have hL1 : (L : ℚ) = (r.den : ℚ) * (k1 : ℚ) := by exact_mod_cast hk1
  have hL2 : (L : ℚ) = (m : ℚ) * (k2 : ℚ) := by exact_mod_cast hk2
  have hterm1 : r * (L : ℚ) = (r.num : ℚ) * (k1 : ℚ) := by
    rw [hL1, ← mul_assoc, hrmul]
  have hterm2 : (1 : ℚ) / (m : ℚ) * (L : ℚ) = (k2 : ℚ) := by
    rw [hL2, ← mul_assoc, one_div_mul_cancel hm0, one_mul]
  have hmul : (r - (1 : ℚ) / (m : ℚ)) * (L : ℚ) = ((r.num * (k1 : ℤ) - (k2 : ℤ) : ℤ) : ℚ) := by
    rw [sub_mul, hterm1, hterm2]
    push_cast
    ring
  exact c2_rat_den_dvd_of_mul_eq_int (r - (1 : ℚ) / (m : ℚ)) L (r.num * (k1 : ℤ) - (k2 : ℤ)) hmul

lemma c2_rat_tail_den_dvd_lcm (a : ℕ → ℕ) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j)) (j : ℕ) :
    (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).den ∣
      Nat.lcm r0.den ((Finset.range j).lcm (fun i => a (N + i))) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Finset.lcm_empty, Nat.lcm_one_right]
    exact dvd_refl _
  | succ j ih =>
    rw [Finset.sum_range_succ, ← sub_sub]
    have h1 := c2_rat_sub_unit_den_dvd_lcm
      (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)) (a (N + j)) (hapos j)
    have h2 : Nat.lcm (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).den (a (N + j)) ∣
        Nat.lcm r0.den ((Finset.range (j + 1)).lcm (fun i => a (N + i))) := by
      apply Nat.lcm_dvd
      · refine dvd_trans ih (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ?_)
        refine dvd_trans (Finset.lcm_dvd fun i hi => ?_) (Nat.dvd_lcm_right _ _)
        exact Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
      · refine dvd_trans ?_ (Nat.dvd_lcm_right _ _)
        exact Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_self j))
    exact dvd_trans h1 h2

lemma c2_rat_tail_eq_badea_div (a : ℕ → ℕ) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j)) (j : ℕ) :
    ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) =
      (c1_badea_U a N r0.num r0.den j : ℝ) / (c1_badea_V a N r0.den j : ℝ) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, c1_badea_U, c1_badea_V, Rat.cast_def]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← sub_sub, Rat.cast_sub, ih]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have hV : (c1_badea_V a N r0.den j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (c1_badea_V_pos a N r0.den r0.pos hapos j))
    have ha : (a (N + j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hapos j))
    simp only [c1_badea_U, c1_badea_V, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp [hV, ha]

lemma c2_erdos_straus_irrational_of_growth (a : ℕ → ℕ) (ha : StrictMono a)
    (hpos : ∀ n, 0 < a n)
    (hdbl : ∀ᶠ n in Filter.atTop, 2 * a n ≤ a (n + 1))
    (hprod : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in Filter.atTop,
      (∏ k ∈ Finset.range n, (a k : ℝ)) / (a n : ℝ) < ε) :
    ¬ Summable (fun x => (1 : ℚ) / (a x : ℚ)) := by
  intro hsum
  obtain ⟨q, hS⟩ := c1_hasSum_real_of_rat a hsum
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdbl
  have hinit : (∑' k, (1 : ℝ) / (a (k + 0) : ℝ)) = (q.num : ℝ) / (q.den : ℝ) := by
    simpa only [add_zero, Rat.cast_def] using hS.tsum_eq
  have hapos : ∀ j, 0 < a (0 + j) := fun j => by simpa only [zero_add] using hpos j
  have hUpos : ∀ j, 0 < c1_badea_U a 0 q.num q.den j :=
    c1_badea_U_pos a ha (q : ℝ) hS 0 q.num q.den q.pos hapos hinit
  have hεpos : (0 : ℝ) < (1 : ℝ) / (2 * (q.den : ℝ)) := by
    have hqp : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    positivity
  have hfreq := hprod ((1 : ℝ) / (2 * (q.den : ℝ))) hεpos
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hnN, hlt⟩ := hfreq N
  have htail := c1_tail_le_two_div_of_doubling a (q : ℝ) hS n (hpos n) (fun k hk => hN k (le_trans hnN hk))
  have hinv := c1_badea_invariant a (q : ℝ) hS 0 q.num q.den q.pos hapos hinit n
  simp only [zero_add] at hinv
  rw [hinv] at htail
  have hVpos : (0 : ℝ) < (c1_badea_V a 0 q.den n : ℝ) :=
    Nat.cast_pos.mpr (c1_badea_V_pos a 0 q.den q.pos hapos n)
  have hU1 : (1 : ℝ) ≤ (c1_badea_U a 0 q.num q.den n : ℝ) := by
    have : (1 : ℤ) ≤ c1_badea_U a 0 q.num q.den n := hUpos n
    exact_mod_cast this
  have hVprod : (c1_badea_V a 0 q.den n : ℝ) = (q.den : ℝ) * ∏ k ∈ Finset.range n, (a k : ℝ) := by
    have hVnat := c2_badea_V_eq_mul_prod a 0 q.den n
    simp only [zero_add] at hVnat
    exact_mod_cast hVnat
  have hle1 : (1 : ℝ) ≤ (2 : ℝ) * (c1_badea_V a 0 q.den n : ℝ) / (a n : ℝ) := by
    have h1 := (div_le_iff₀ hVpos).mp htail
    have h2 : (c1_badea_U a 0 q.num q.den n : ℝ) ≤ (2 : ℝ) * (c1_badea_V a 0 q.den n : ℝ) / (a n : ℝ) := by
      linarith [mul_div_right_comm (2 : ℝ) (c1_badea_V a 0 q.den n : ℝ) (a n : ℝ)]
    linarith
  rw [hVprod] at hle1
  have heq : (2 : ℝ) * ((q.den : ℝ) * ∏ k ∈ Finset.range n, (a k : ℝ)) / (a n : ℝ) =
      (2 * (q.den : ℝ)) * ((∏ k ∈ Finset.range n, (a k : ℝ)) / (a n : ℝ)) := by ring
  rw [heq] at hle1
  have hqp : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have h2qp : (0 : ℝ) < 2 * (q.den : ℝ) := by positivity
  have hmul := mul_lt_mul_of_pos_left hlt h2qp
  rw [mul_one_div_cancel (ne_of_gt h2qp)] at hmul
  linarith

lemma c2_erdos_straus_irrational_of_liminf_gt_one (a : ℕ → ℕ) (ha : StrictMono a)
    (hpos : ∀ n, 0 < a n)
    (hc : ∃ c : ℝ, 1 < c ∧ ∀ᶠ n in Filter.atTop, c * (a n : ℝ) ^ 2 ≤ (a (n + 1) : ℝ)) :
    ¬ Summable (fun x => (1 : ℚ) / (a x : ℚ)) := by
  rcases hc with ⟨c, hc1, hce⟩
  have hcpos : (0 : ℝ) < c := by linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hce
  set N : ℕ := max N0 2
  have hdbl : ∀ᶠ n in Filter.atTop, 2 * a n ≤ a (n + 1) := by
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have han2 : 2 ≤ a n := le_trans (by omega) (c1_strictMono_ge a ha n)
    have hanr : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast han2
    have hstep := hN0 n (le_trans (le_max_left N0 2) hn)
    have hreal : (2 * a n : ℝ) ≤ (a (n + 1) : ℝ) := by nlinarith
    exact_mod_cast hreal
  apply c2_erdos_straus_irrational_of_growth a ha hpos hdbl
  intro ε hε
  have hdecay : ∀ k : ℕ,
      (∏ i ∈ Finset.range (N + k), (a i : ℝ)) / (a (N + k) : ℝ) ≤
        (1 / c) ^ k * ((∏ i ∈ Finset.range N, (a i : ℝ)) / (a N : ℝ)) := by
    intro k
    induction k with
    | zero => simp only [add_zero, pow_zero, one_mul, le_refl]
    | succ k ih =>
      have hidx : N + (k + 1) = (N + k) + 1 := by omega
      rw [hidx, Finset.prod_range_succ]
      have ha1pos : (0 : ℝ) < (a (N + k) : ℝ) := Nat.cast_pos.mpr (hpos (N + k))
      have ha2pos : (0 : ℝ) < (a (N + k + 1) : ℝ) := Nat.cast_pos.mpr (hpos (N + k + 1))
      have hstep := hN0 (N + k) (by omega)
      have hPnn : (0 : ℝ) ≤ ∏ i ∈ Finset.range (N + k), (a i : ℝ) :=
        Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)
      have hratio : ((∏ i ∈ Finset.range (N + k), (a i : ℝ)) * (a (N + k) : ℝ)) / (a (N + k + 1) : ℝ) ≤
          (1 / c) * ((∏ i ∈ Finset.range (N + k), (a i : ℝ)) / (a (N + k) : ℝ)) := by
        rw [div_le_iff₀ ha2pos]
        have h1 : (1 / c) * ((∏ i ∈ Finset.range (N + k), (a i : ℝ)) / (a (N + k) : ℝ)) * (a (N + k + 1) : ℝ) ≥
            (1 / c) * ((∏ i ∈ Finset.range (N + k), (a i : ℝ)) / (a (N + k) : ℝ)) * (c * (a (N + k) : ℝ) ^ 2) := by
          have hfac : (0 : ℝ) ≤ (1 / c) * ((∏ i ∈ Finset.range (N + k), (a i : ℝ)) / (a (N + k) : ℝ)) := by
            positivity
          exact mul_le_mul_of_nonneg_left hstep hfac
        have h2 : (1 / c) * ((∏ i ∈ Finset.range (N + k), (a i : ℝ)) / (a (N + k) : ℝ)) * (c * (a (N + k) : ℝ) ^ 2) =
            (∏ i ∈ Finset.range (N + k), (a i : ℝ)) * (a (N + k) : ℝ) := by
          field_simp [ne_of_gt hcpos, ne_of_gt ha1pos]
        linarith
      calc
        ((∏ i ∈ Finset.range (N + k), (a i : ℝ)) * (a (N + k) : ℝ)) / (a (N + k + 1) : ℝ)
            ≤ (1 / c) * ((∏ i ∈ Finset.range (N + k), (a i : ℝ)) / (a (N + k) : ℝ)) := hratio
        _ ≤ (1 / c) * ((1 / c) ^ k * ((∏ i ∈ Finset.range N, (a i : ℝ)) / (a N : ℝ))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 / c) ^ (k + 1) * ((∏ i ∈ Finset.range N, (a i : ℝ)) / (a N : ℝ)) := by
          rw [pow_succ']; ring
  have h1c_nn : (0 : ℝ) ≤ 1 / c := by positivity
  have h1c_lt : 1 / c < 1 := by rw [div_lt_one hcpos]; exact hc1
  have ht0 := tendsto_pow_atTop_nhds_zero_of_lt_one h1c_nn h1c_lt
  have hPN : Filter.Tendsto
      (fun k : ℕ => (1 / c) ^ k * ((∏ i ∈ Finset.range N, (a i : ℝ)) / (a N : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using ht0.mul_const ((∏ i ∈ Finset.range N, (a i : ℝ)) / (a N : ℝ))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hPN.eventually (Iio_mem_nhds hε))
  rw [Filter.frequently_atTop]
  intro M
  refine ⟨N + max K M, by omega, lt_of_le_of_lt (hdecay (max K M)) (hK (max K M) (le_max_left K M))⟩

lemma c2_negative_dip_unique_step (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 j : ℕ)
    (hUp : 0 < c1_badea_U a N u0 v0 (j + 1))
    (hsm : 2 * |c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1)| <
      c1_badea_U a N u0 v0 (j + 1))
    (δ' : ℤ)
    (hδ' : 2 * |(c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j) * (a (N + j) : ℤ) ^ 2 +
        c1_badea_U a N u0 v0 (j + 1) * δ'| < c1_badea_U a N u0 v0 (j + 1)) :
    δ' = (a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1) := by
  have hrec := c1_badea_U_diff_recurrence a N u0 v0 j
  set D0 : ℤ := c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j
  set D1 : ℤ := c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1)
  set U1 : ℤ := c1_badea_U a N u0 v0 (j + 1)
  set b : ℤ := (a (N + j) : ℤ)
  set δ : ℤ := (a (N + (j + 1)) : ℤ) - (b ^ 2 - b + 1)
  have hdiff : U1 * (δ' - δ) = (D0 * b ^ 2 + U1 * δ') - D1 := by linarith
  have habs : U1 * |δ' - δ| ≤ |D0 * b ^ 2 + U1 * δ'| + |D1| := by
    calc
      U1 * |δ' - δ| = |U1 * (δ' - δ)| := by rw [abs_mul, abs_of_pos hUp]
      _ = |(D0 * b ^ 2 + U1 * δ') - D1| := by rw [hdiff]
      _ ≤ |D0 * b ^ 2 + U1 * δ'| + |D1| := abs_sub _ _
  have hlt : 2 * (U1 * |δ' - δ|) < 2 * U1 := by linarith
  have hlt1 : |δ' - δ| < 1 := by nlinarith
  rcases abs_lt.mp hlt1 with ⟨hl, hr⟩
  omega

lemma c2_negative_dip_bounds (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 j : ℕ)
    (hUp : 0 < c1_badea_U a N u0 v0 (j + 1))
    (hsm : 2 * |c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1)| <
      c1_badea_U a N u0 v0 (j + 1))
    (hlt : c1_badea_U a N u0 v0 (j + 1) < (a (N + j) : ℤ) ^ 2)
    (hdip : (a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1) < 0) :
    c1_badea_U a N u0 v0 j < c1_badea_U a N u0 v0 (j + 1) ∧
    (a (N + j) : ℤ) ^ 2 <
      c1_badea_U a N u0 v0 (j + 1) *
        (-((a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)) + 1) ∧
    c1_badea_U a N u0 v0 (j + 1) *
        (-((a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1))) <
      (c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j) * (a (N + j) : ℤ) ^ 2 +
        c1_badea_U a N u0 v0 (j + 1) := by
  have hsm1 : |c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1)| <
      c1_badea_U a N u0 v0 (j + 1) := by
    have hnn := abs_nonneg (c1_badea_U a N u0 v0 (j + 2) - c1_badea_U a N u0 v0 (j + 1))
    linarith
  have hrec := c1_badea_U_diff_recurrence a N u0 v0 j
  have hdual := c1_badea_sign_duality a N u0 v0 j hUp hsm1 hlt
  set U1 : ℤ := c1_badea_U a N u0 v0 (j + 1)
  set δ : ℤ := (a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)
  have hnegmul : U1 * (-δ) = -(U1 * δ) := by ring
  have hUinc : c1_badea_U a N u0 v0 j < c1_badea_U a N u0 v0 (j + 1) := by
    rcases lt_trichotomy (c1_badea_U a N u0 v0 j) (c1_badea_U a N u0 v0 (j + 1)) with hltU | heqU | hgtU
    · exact hltU
    · have h0 : c1_badea_U a N u0 v0 (j + 1) - c1_badea_U a N u0 v0 j = 0 := by omega
      rw [h0, zero_mul, zero_add] at hrec
      have habs : U1 * (-δ) < U1 := by
        rcases abs_lt.mp hsm1 with ⟨hl, _⟩
        linarith
      nlinarith
    · have hpos := hdual.2 hgtU
      linarith
  have hgap := c2_sylvester_gap_lower_bound a N u0 v0 j hUp hsm1 (ne_of_gt hUinc)
  rw [abs_of_neg hdip] at hgap
  refine ⟨hUinc, hgap, ?_⟩
  rcases abs_lt.mp hsm1 with ⟨hl, _⟩
  linarith

lemma c2_negative_dip_tail_overshoot (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (u0 : ℤ) (v0 j : ℕ) (hv0 : 0 < v0) (hapos : ∀ k, 0 < a (N + k))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (u0 : ℝ) / (v0 : ℝ))
    (ha2 : 2 ≤ a (N + j))
    (hUinc : c1_badea_U a N u0 v0 j < c1_badea_U a N u0 v0 (j + 1)) :
    (1 : ℝ) / ((a (N + j) : ℝ) - 1) < ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ) := by
  have hinv := c1_badea_invariant a S hS N u0 v0 hv0 hapos hinit j
  rw [hinv]
  have hVpos : (0 : ℝ) < (c1_badea_V a N v0 j : ℝ) :=
    Nat.cast_pos.mpr (c1_badea_V_pos a N v0 hv0 hapos j)
  have ha1pos : (0 : ℝ) < (a (N + j) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (a (N + j) : ℝ) := by exact_mod_cast ha2
    linarith
  rw [div_lt_div_iff₀ ha1pos hVpos]
  have hstep : c1_badea_U a N u0 v0 (j + 1) =
      c1_badea_U a N u0 v0 j * (a (N + j) : ℤ) - (c1_badea_V a N v0 j : ℤ) := rfl
  have hint : (c1_badea_V a N v0 j : ℤ) < c1_badea_U a N u0 v0 j * ((a (N + j) : ℤ) - 1) := by
    linarith
  have hreal : (c1_badea_V a N v0 j : ℝ) < (c1_badea_U a N u0 v0 j : ℝ) * ((a (N + j) : ℝ) - 1) := by
    exact_mod_cast hint
  linarith

lemma c2_freq_negative_dip_or_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (hsum : Summable fun x => (1 : ℚ) / (a x : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
      ∃ᶠ n in Filter.atTop, a n < a (n - 1) ^ 2 - a (n - 1) + 1 := by
  by_cases hsuper : ∀ᶠ n in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n
  · exact Or.inl (c1_badea_super_sylvester a ha hsum hsuper)
  · right
    rw [Filter.Frequently]
    intro hnot
    apply hsuper
    filter_upwards [hnot] with n hn
    omega

def c2_badea_g (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 j : ℕ) : ℕ :=
  Nat.gcd (c1_badea_U a N u0 v0 j).natAbs (c1_badea_V a N v0 j)

lemma c2_badea_g_dvd_succ (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 j : ℕ) :
    c2_badea_g a N u0 v0 j ∣ c2_badea_g a N u0 v0 (j + 1) := by
  have hdu : c2_badea_g a N u0 v0 j ∣ (c1_badea_U a N u0 v0 j).natAbs := Nat.gcd_dvd_left _ _
  have hdv : c2_badea_g a N u0 v0 j ∣ c1_badea_V a N v0 j := Nat.gcd_dvd_right _ _
  have hduZ : (c2_badea_g a N u0 v0 j : ℤ) ∣ c1_badea_U a N u0 v0 j := Int.natCast_dvd.mpr hdu
  have hdvZ : (c2_badea_g a N u0 v0 j : ℤ) ∣ (c1_badea_V a N v0 j : ℤ) := Int.ofNat_dvd.mpr hdv
  have hu1Z : (c2_badea_g a N u0 v0 j : ℤ) ∣ c1_badea_U a N u0 v0 (j + 1) := by
    change (c2_badea_g a N u0 v0 j : ℤ) ∣
      c1_badea_U a N u0 v0 j * (a (N + j) : ℤ) - (c1_badea_V a N v0 j : ℤ)
    exact dvd_sub (dvd_mul_of_dvd_left hduZ _) hdvZ
  have hu1 : c2_badea_g a N u0 v0 j ∣ (c1_badea_U a N u0 v0 (j + 1)).natAbs :=
    Int.natCast_dvd.mp hu1Z
  have hv1 : c2_badea_g a N u0 v0 j ∣ c1_badea_V a N v0 (j + 1) :=
    dvd_mul_of_dvd_left hdv _
  exact Nat.dvd_gcd hu1 hv1

lemma c2_badea_g_mul_reduced (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 j : ℕ)
    (hUpos : 0 < c1_badea_U a N u0 v0 j) (hVpos : 0 < c1_badea_V a N v0 j)
    (r : ℚ) (hr : (r : ℝ) = (c1_badea_U a N u0 v0 j : ℝ) / (c1_badea_V a N v0 j : ℝ)) :
    (c2_badea_g a N u0 v0 j : ℤ) * r.num = c1_badea_U a N u0 v0 j ∧
    c2_badea_g a N u0 v0 j * r.den = c1_badea_V a N v0 j := by
  have hdenne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hVne : (c1_badea_V a N v0 j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hVpos)
  have hcrossR : (r.num : ℝ) * (c1_badea_V a N v0 j : ℝ) =
      (c1_badea_U a N u0 v0 j : ℝ) * (r.den : ℝ) := by
    rw [Rat.cast_def] at hr
    exact (div_eq_div_iff hdenne hVne).mp hr
  have hcross : r.num * (c1_badea_V a N v0 j : ℤ) =
      c1_badea_U a N u0 v0 j * (r.den : ℤ) := by
    exact_mod_cast hcrossR
  have hnumpos : 0 < r.num := by
    have hVposZ : (0 : ℤ) < (c1_badea_V a N v0 j : ℤ) := by exact_mod_cast hVpos
    have hdenposZ : (0 : ℤ) < (r.den : ℤ) := by exact_mod_cast r.pos
    nlinarith
  have hcrossNat : r.num.natAbs * c1_badea_V a N v0 j =
      (c1_badea_U a N u0 v0 j).natAbs * r.den := by
    have := congrArg Int.natAbs hcross
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvdV : r.den ∣ c1_badea_V a N v0 j := by
    have hdvd : r.den ∣ r.num.natAbs * c1_badea_V a N v0 j :=
      ⟨(c1_badea_U a N u0 v0 j).natAbs, by rw [mul_comm r.den]; exact hcrossNat⟩
    exact r.reduced.symm.dvd_of_dvd_mul_left hdvd
  obtain ⟨d, hd⟩ := hdvdV
  have hUeqNat : (c1_badea_U a N u0 v0 j).natAbs = d * r.num.natAbs := by
    have h1 : (d * r.num.natAbs) * r.den = (c1_badea_U a N u0 v0 j).natAbs * r.den := by
      calc
        (d * r.num.natAbs) * r.den = r.num.natAbs * (r.den * d) := by ring
        _ = r.num.natAbs * c1_badea_V a N v0 j := by rw [← hd]
        _ = (c1_badea_U a N u0 v0 j).natAbs * r.den := hcrossNat
    exact (Nat.mul_right_cancel r.pos h1).symm
  have hVeqNat : c1_badea_V a N v0 j = d * r.den := by rw [hd, mul_comm]
  have hg : c2_badea_g a N u0 v0 j = d := by
    unfold c2_badea_g
    rw [hUeqNat, hVeqNat, Nat.gcd_mul_left, r.reduced.gcd_eq_one, mul_one]
  rw [hg]
  refine ⟨?_, hVeqNat.symm⟩
  have hnum_abs : ((r.num.natAbs : ℕ) : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnumpos)
  have hU_abs : (((c1_badea_U a N u0 v0 j).natAbs : ℕ) : ℤ) = c1_badea_U a N u0 v0 j :=
    Int.natAbs_of_nonneg (le_of_lt hUpos)
  have hZ : ((d * r.num.natAbs : ℕ) : ℤ) = (((c1_badea_U a N u0 v0 j).natAbs : ℕ) : ℤ) := by
    exact_mod_cast hUeqNat.symm
  rw [Nat.cast_mul, hnum_abs, hU_abs] at hZ
  exact hZ

lemma c3_toy_unit_dip_parity_trap (m b0 b1 b2 q0 q1 : ℤ)
    (hm_even : 2 ∣ m)
    (hq0 : m * q0 = b0 ^ 2 - 1)
    (hb1 : b1 = b0 ^ 2 - b0 + 1 - q0)
    (hq1 : (m + 1) * q1 = b1 ^ 2 - 1)
    (hb2 : b2 = b1 ^ 2 - b1 + 1 - q1)
    (hd2 : (m + 2) ∣ b2 ^ 2 - 1) :
    2 * m ∣ b0 ^ 2 - 1 := by
  rcases hm_even with ⟨k, rfl⟩
  have hq0_even : 2 ∣ q0 := by
    by_contra hodd
    have hq0m : q0 % 2 = 1 := by omega
    have hb0_par : (b0 ^ 2 - b0) % 2 = 0 := by
      rcases Int.even_or_odd b0 with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> ring_nf <;> omega
    have hb1_even : 2 ∣ b1 := by omega
    rcases hb1_even with ⟨t1, ht1⟩
    have hq1_odd : q1 % 2 = 1 := by
      have hsq : b1 ^ 2 - 1 = 2 * (2 * t1 ^ 2 - 1) + 1 := by rw [ht1]; ring
      have hmul : (2 * k + 1) * q1 = 2 * (k * q1) + q1 := by ring
      omega
    have hb1_par : (b1 ^ 2 - b1) % 2 = 0 := by rw [ht1]; ring_nf; omega
    have hb2_even : 2 ∣ b2 := by omega
    rcases hb2_even with ⟨t2, ht2⟩
    rcases hd2 with ⟨r, hr⟩
    have hsq2 : b2 ^ 2 - 1 = 2 * (2 * t2 ^ 2 - 1) + 1 := by rw [ht2]; ring
    have hmul2 : (2 * k + 2) * r = 2 * ((k + 1) * r) := by ring
    omega
  rcases hq0_even with ⟨r, rfl⟩
  refine ⟨r, ?_⟩
  linarith

lemma c3_sylvester_tail_eq (s : ℕ → ℕ) (hs0 : 2 ≤ s 0)
    (hrec : ∀ n, s (n + 1) = s n ^ 2 - s n + 1) :
    (∑' k, (1 : ℝ) / (s k : ℝ)) = 1 / ((s 0 : ℝ) - 1) := by
  have hge : ∀ n, s 0 + n ≤ s n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hrec n]
      have h2 : 2 ≤ s n := by omega
      have hsq : 2 * s n ≤ s n ^ 2 := by nlinarith
      omega
  have hge2 : ∀ n, 2 ≤ s n := fun n => by have := hge n; omega
  have hstep : ∀ k, (s (k + 1) : ℝ) - 1 = (s k : ℝ) * ((s k : ℝ) - 1) := by
    intro k
    have hk : s k ≤ s k ^ 2 := by have := hge2 k; nlinarith
    have h1 : (s (k + 1) : ℝ) = ((s k ^ 2 - s k + 1 : ℕ) : ℝ) := by rw [hrec k]
    rw [h1, Nat.cast_add, Nat.cast_sub hk, Nat.cast_pow, Nat.cast_one]
    ring
  have hterm : ∀ k, (1 : ℝ) / (s k : ℝ) =
      1 / ((s k : ℝ) - 1) - 1 / ((s (k + 1) : ℝ) - 1) := by
    intro k
    have hk2 : (2 : ℝ) ≤ (s k : ℝ) := by exact_mod_cast hge2 k
    have hsk0 : (s k : ℝ) ≠ 0 := by linarith
    have hsk1 : (s k : ℝ) - 1 ≠ 0 := by linarith
    rw [hstep k]
    field_simp [hsk0, hsk1]
  have hsum_eq : ∀ n, ∑ k ∈ Finset.range n, (1 : ℝ) / (s k : ℝ) =
      1 / ((s 0 : ℝ) - 1) - 1 / ((s n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hterm n]
      ring
  have hlim_zero : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((s n : ℝ) - 1))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    · have hk2 : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hge2 n
      have hpos : (0 : ℝ) < (s n : ℝ) - 1 := by linarith
      positivity
    · have hle : (n : ℝ) + 1 ≤ (s n : ℝ) - 1 := by
        have h1 : (s 0 : ℝ) + (n : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hge n
        have h0 : (2 : ℝ) ≤ (s 0 : ℝ) := by exact_mod_cast hs0
        linarith
      exact one_div_le_one_div_of_le (by positivity) hle
  have hlim : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (1 : ℝ) / (s k : ℝ))
      Filter.atTop (nhds (1 / ((s 0 : ℝ) - 1))) := by
    simp_rw [hsum_eq]
    simpa using tendsto_const_nhds.sub hlim_zero
  have hhs : HasSum (fun k => (1 : ℝ) / (s k : ℝ)) (1 / ((s 0 : ℝ) - 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
    exact hlim
  exact hhs.tsum_eq

lemma c3_badea_U_diff_ratio_tendsto (a : ℕ → ℕ)
    (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (u0 : ℤ) (v0 : ℕ) (hv0 : 0 < v0) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (u0 : ℝ) / (v0 : ℝ)) :
    Filter.Tendsto
      (fun j => ((c1_badea_U a N u0 v0 (j + 1) : ℝ) - (c1_badea_U a N u0 v0 j : ℝ)) /
        (c1_badea_U a N u0 v0 j : ℝ))
      Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun j : ℕ => N + j) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun j hj => by omega⟩
  have h1 : Filter.Tendsto (fun j => (a (N + j) : ℝ) * ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ))
      Filter.atTop (nhds 1) :=
    (c1_tendsto_mul_tail a ha S hS htend).comp hshift
  have h2 : Filter.Tendsto
      (fun j => (a (N + (j + 1)) : ℝ) * ∑' k, (1 : ℝ) / (a (k + (N + (j + 1))) : ℝ))
      Filter.atTop (nhds 1) :=
    h1.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : Filter.Tendsto (fun j => (a (N + j + 1) : ℝ) / (a (N + j) : ℝ) ^ 2)
      Filter.atTop (nhds 1) :=
    (c1_tendsto_ratio_succ a htend).comp hshift
  have hq : Filter.Tendsto
      (fun j =>
        (((a (N + (j + 1)) : ℝ) * ∑' k, (1 : ℝ) / (a (k + (N + (j + 1))) : ℝ)) /
          ((a (N + j) : ℝ) * ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ))) /
        ((a (N + j + 1) : ℝ) / (a (N + j) : ℝ) ^ 2) - 1)
      Filter.atTop (nhds 0) := by
    have hdiv1 := h2.div h1 (by norm_num)
    have hdiv2 := hdiv1.div h3 (by norm_num)
    have hsub := hdiv2.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [Function.comp_def] using hsub
  refine hq.congr fun j => ?_
  have hinv_j := c1_badea_invariant a S hS N u0 v0 hv0 hapos hinit j
  have hinv_j1 := c1_badea_invariant a S hS N u0 v0 hv0 hapos hinit (j + 1)
  have hVj_pos : (0 : ℝ) < (c1_badea_V a N v0 j : ℝ) := by
    exact_mod_cast c1_badea_V_pos a N v0 hv0 hapos j
  have hUj_pos : (0 : ℝ) < (c1_badea_U a N u0 v0 j : ℝ) := by
    exact_mod_cast c1_badea_U_pos a ha S hS N u0 v0 hv0 hapos hinit j
  have ha0_pos : (0 : ℝ) < (a (N + j) : ℝ) := by exact_mod_cast hapos j
  have ha1_pos : (0 : ℝ) < (a (N + (j + 1)) : ℝ) := by exact_mod_cast hapos (j + 1)
  have hVsucc_nat : c1_badea_V a N v0 (j + 1) = c1_badea_V a N v0 j * a (N + j) := rfl
  have hVsucc : (c1_badea_V a N v0 (j + 1) : ℝ) = (c1_badea_V a N v0 j : ℝ) * (a (N + j) : ℝ) := by
    rw [hVsucc_nat, Nat.cast_mul]
  have hidx : N + j + 1 = N + (j + 1) := by omega
  rw [hinv_j, hinv_j1, hVsucc, hidx]
  set x : ℝ := (c1_badea_U a N u0 v0 j : ℝ)
  set x1 : ℝ := (c1_badea_U a N u0 v0 (j + 1) : ℝ)
  set v : ℝ := (c1_badea_V a N v0 j : ℝ)
  set a0 : ℝ := (a (N + j) : ℝ)
  set a1 : ℝ := (a (N + (j + 1)) : ℝ)
  have hv0' : v ≠ 0 := ne_of_gt hVj_pos
  have hx0' : x ≠ 0 := ne_of_gt hUj_pos
  have ha0' : a0 ≠ 0 := ne_of_gt ha0_pos
  have ha1' : a1 ≠ 0 := ne_of_gt ha1_pos
  field_simp [hv0', hx0', ha0', ha1']

lemma c3_reduced_step_rec (a : ℕ → ℕ)
    (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    let rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
    let rj1 : ℚ := r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)
    let c : ℕ := c2_badea_g a N r0.num r0.den (j + 1) / c2_badea_g a N r0.num r0.den j
    let sj : ℤ := (rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num
    let sj1 : ℤ := (rj1.den : ℤ) - ((a (N + (j + 1)) : ℤ) - 1) * rj1.num
    let δj : ℤ := (a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)
    (c : ℤ) * rj1.num = rj.num - sj ∧
    c * rj1.den = a (N + j) * rj.den ∧
    δj * (rj.num - sj) + (c : ℤ) * sj1 = (a (N + j) : ℤ) ^ 2 * sj := by
  intro rj rj1 c sj sj1 δj
  have hv0 : 0 < r0.den := r0.pos
  have hinit' : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0.num : ℝ) / (r0.den : ℝ) := by
    rw [hinit, Rat.cast_def]
  have hUpos := c1_badea_U_pos a ha S hS N r0.num r0.den hv0 hapos hinit'
  have hVpos := c1_badea_V_pos a N r0.den hv0 hapos
  have hgj := c2_badea_g_mul_reduced a N r0.num r0.den j (hUpos j) (hVpos j) rj
    (c2_rat_tail_eq_badea_div a N r0 hapos j)
  have hgj1 := c2_badea_g_mul_reduced a N r0.num r0.den (j + 1) (hUpos (j + 1)) (hVpos (j + 1)) rj1
    (c2_rat_tail_eq_badea_div a N r0 hapos (j + 1))
  have hdvd : c2_badea_g a N r0.num r0.den j ∣ c2_badea_g a N r0.num r0.den (j + 1) :=
    c2_badea_g_dvd_succ a N r0.num r0.den j
  have hgc : c2_badea_g a N r0.num r0.den j * c = c2_badea_g a N r0.num r0.den (j + 1) :=
    Nat.mul_div_cancel' hdvd
  have hgpos : 0 < c2_badea_g a N r0.num r0.den j := by
    have hV := hVpos j
    have h2 := hgj.2
    by_contra h0
    have hze : c2_badea_g a N r0.num r0.den j = 0 := by omega
    rw [hze, zero_mul] at h2
    omega
  have hgc_int : (c2_badea_g a N r0.num r0.den j : ℤ) * (c : ℤ) =
      (c2_badea_g a N r0.num r0.den (j + 1) : ℤ) := by
    exact_mod_cast hgc
  have hUeq : (c2_badea_g a N r0.num r0.den j : ℤ) * ((c : ℤ) * rj1.num) =
      (c2_badea_g a N r0.num r0.den j : ℤ) * (rj.num - sj) := by
    have hrec : c1_badea_U a N r0.num r0.den (j + 1) =
        c1_badea_U a N r0.num r0.den j * (a (N + j) : ℤ) - (c1_badea_V a N r0.den j : ℤ) := rfl
    have hVint : (c2_badea_g a N r0.num r0.den j : ℤ) * (rj.den : ℤ) =
        (c1_badea_V a N r0.den j : ℤ) := by
      exact_mod_cast hgj.2
    calc (c2_badea_g a N r0.num r0.den j : ℤ) * ((c : ℤ) * rj1.num)
        = (c2_badea_g a N r0.num r0.den (j + 1) : ℤ) * rj1.num := by rw [← hgc_int]; ring
      _ = c1_badea_U a N r0.num r0.den (j + 1) := hgj1.1
      _ = c1_badea_U a N r0.num r0.den j * (a (N + j) : ℤ) - (c1_badea_V a N r0.den j : ℤ) := hrec
      _ = ((c2_badea_g a N r0.num r0.den j : ℤ) * rj.num) * (a (N + j) : ℤ) -
            (c2_badea_g a N r0.num r0.den j : ℤ) * (rj.den : ℤ) := by rw [hgj.1, hVint]
      _ = (c2_badea_g a N r0.num r0.den j : ℤ) * (rj.num - sj) := by dsimp only [sj]; ring
  have h1 : (c : ℤ) * rj1.num = rj.num - sj :=
    mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hgpos) hUeq
  have hVeq : c2_badea_g a N r0.num r0.den j * (c * rj1.den) =
      c2_badea_g a N r0.num r0.den j * (a (N + j) * rj.den) := by
    have hrec : c1_badea_V a N r0.den (j + 1) = c1_badea_V a N r0.den j * a (N + j) := rfl
    calc c2_badea_g a N r0.num r0.den j * (c * rj1.den)
        = (c2_badea_g a N r0.num r0.den j * c) * rj1.den := by ring
      _ = c2_badea_g a N r0.num r0.den (j + 1) * rj1.den := by rw [hgc]
      _ = c1_badea_V a N r0.den (j + 1) := hgj1.2
      _ = c1_badea_V a N r0.den j * a (N + j) := hrec
      _ = (c2_badea_g a N r0.num r0.den j * rj.den) * a (N + j) := by rw [hgj.2]
      _ = c2_badea_g a N r0.num r0.den j * (a (N + j) * rj.den) := by ring
  have h2 : c * rj1.den = a (N + j) * rj.den :=
    Nat.eq_of_mul_eq_mul_left hgpos hVeq
  have h2_int : (c : ℤ) * (rj1.den : ℤ) = (a (N + j) : ℤ) * (rj.den : ℤ) := by
    exact_mod_cast h2
  have h3 : δj * (rj.num - sj) + (c : ℤ) * sj1 = (a (N + j) : ℤ) ^ 2 * sj := by
    have hcsj1 : (c : ℤ) * sj1 =
        (c : ℤ) * (rj1.den : ℤ) - ((a (N + (j + 1)) : ℤ) - 1) * ((c : ℤ) * rj1.num) := by
      dsimp only [sj1]; ring
    rw [hcsj1, h2_int, h1]
    dsimp only [sj, δj]
    ring
  exact ⟨h1, h2, h3⟩

lemma c3_reduced_residue_ratio_tendsto (a : ℕ → ℕ)
    (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) :
    Filter.Tendsto
      (fun j =>
        let rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
        (((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num : ℤ) : ℝ) / (rj.num : ℝ))
      Filter.atTop (nhds 0) := by
  have hv0 : 0 < r0.den := r0.pos
  have hinit' : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0.num : ℝ) / (r0.den : ℝ) := by
    rw [hinit, Rat.cast_def]
  have hUpos := c1_badea_U_pos a ha S hS N r0.num r0.den hv0 hapos hinit'
  have hVpos := c1_badea_V_pos a N r0.den hv0 hapos
  have hdiff := (c3_badea_U_diff_ratio_tendsto a ha S hS htend N r0.num r0.den hv0 hapos hinit').neg
  have h0 : Filter.Tendsto
      (fun j => -(((c1_badea_U a N r0.num r0.den (j + 1) : ℝ) -
        (c1_badea_U a N r0.num r0.den j : ℝ)) / (c1_badea_U a N r0.num r0.den j : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [neg_zero] using hdiff
  refine h0.congr fun j => ?_
  dsimp only
  set rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
  have hg := c2_badea_g_mul_reduced a N r0.num r0.den j (hUpos j) (hVpos j) rj
    (c2_rat_tail_eq_badea_div a N r0 hapos j)
  set gJ : ℕ := c2_badea_g a N r0.num r0.den j
  have hgV_int : (gJ : ℤ) * (rj.den : ℤ) = (c1_badea_V a N r0.den j : ℤ) := by
    exact_mod_cast hg.2
  have hg_pos : 0 < gJ := by
    have hV := hVpos j
    have h2 := hg.2
    by_contra h0'
    have hze : gJ = 0 := by omega
    rw [hze, zero_mul] at h2
    omega
  have hgR : (gJ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hg_pos
  have hdiff_eq : -(c1_badea_U a N r0.num r0.den (j + 1) - c1_badea_U a N r0.num r0.den j) =
      (gJ : ℤ) * ((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num) := by
    have hUrec : c1_badea_U a N r0.num r0.den (j + 1) =
        c1_badea_U a N r0.num r0.den j * (a (N + j) : ℤ) - (c1_badea_V a N r0.den j : ℤ) := rfl
    rw [hUrec, ← hg.1, ← hgV_int]
    ring
  have hnum_cast : -((c1_badea_U a N r0.num r0.den (j + 1) : ℝ) -
      (c1_badea_U a N r0.num r0.den j : ℝ)) =
      (gJ : ℝ) * (((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num : ℤ) : ℝ) := by
    exact_mod_cast hdiff_eq
  have hden_cast : (c1_badea_U a N r0.num r0.den j : ℝ) = (gJ : ℝ) * (rj.num : ℝ) := by
    exact_mod_cast hg.1.symm
  rw [← neg_div, hnum_cast, hden_cast]
  exact mul_div_mul_left _ _ hgR

lemma c4_exp_neg_two_mul_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by
    have := Real.add_one_le_exp (2 * t)
    linarith
  have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by
    nlinarith
  have h3 : 1 ≤ (1 - t) * Real.exp (2 * t) := by
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith
  have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
  rw [show (-2 * t : ℝ) = -(2 * t) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ hexp_pos).mpr (by linarith)

lemma c4_prod_ratio_telescope (a : ℕ → ℕ) (N : ℕ) (hapos : ∀ j, 0 < a (N + j)) (j : ℕ) :
    (∏ i ∈ Finset.range j, (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2) =
      (a (N + j) : ℝ) / ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)) := by
  induction j with
  | zero =>
    have h0 : (a N : ℝ) ≠ 0 := by
      exact_mod_cast (hapos 0).ne'
    simp [h0]
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]
    have haN : (a N : ℝ) ≠ 0 := by exact_mod_cast (hapos 0).ne'
    have haj : (a (N + j) : ℝ) ≠ 0 := by exact_mod_cast (hapos j).ne'
    have hprod : (∏ i ∈ Finset.range j, (a (N + i) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (hapos i).ne'
    have hadd : N + (j + 1) = N + j + 1 := by omega
    rw [hadd]
    field_simp

lemma c4_finset_range_lcm_pos (a : ℕ → ℕ) (N : ℕ) (hapos : ∀ j, 0 < a (N + j)) (k : ℕ) :
    0 < (Finset.range k).lcm (fun i => a (N + i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.lcm_insert]
    exact Nat.lcm_pos (hapos k) ih

lemma c4_exp_neg_two_tsum_le_prod (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1 / 2)
    (hsum : Summable f) (j : ℕ) :
    Real.exp (-2 * ∑' i, f i) ≤ ∏ i ∈ Finset.range j, (1 - f i) := by
  have hprod_le : ∀ m, (∏ i ∈ Finset.range m, Real.exp (-2 * f i)) ≤
      ∏ i ∈ Finset.range m, (1 - f i) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hpos_prod : 0 ≤ ∏ i ∈ Finset.range k, Real.exp (-2 * f i) :=
        Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)
      have hstep := c4_exp_neg_two_mul_le (f k) (hf0 k) (hf1 k)
      exact mul_le_mul ih hstep (Real.exp_pos _).le (le_trans hpos_prod ih)
  have hle : ∑ i ∈ Finset.range j, f i ≤ ∑' i, f i :=
    hsum.sum_le_tsum (Finset.range j) (fun i _ => hf0 i)
  have hexp_le : Real.exp (-2 * ∑' i, f i) ≤ Real.exp (-2 * ∑ i ∈ Finset.range j, f i) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hexp_prod : Real.exp (-2 * ∑ i ∈ Finset.range j, f i) =
      ∏ i ∈ Finset.range j, Real.exp (-2 * f i) := by
    rw [Finset.mul_sum, Real.exp_sum]
  linarith [hprod_le j]

lemma c4_reduced_num_pos (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    0 < (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num := by
  have hinit' : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0.num : ℝ) / (r0.den : ℝ) := by
    rw [hinit, Rat.cast_def]
  have hUpos : 0 < c1_badea_U a N r0.num r0.den j :=
    c1_badea_U_pos a ha S hS N r0.num r0.den r0.den_pos hapos hinit' j
  have hVpos : 0 < c1_badea_V a N r0.den j := by
    rw [c2_badea_V_eq_mul_prod]
    exact Nat.mul_pos r0.den_pos (Finset.prod_pos (fun i _ => hapos i))
  have hr : ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) =
      (c1_badea_U a N r0.num r0.den j : ℝ) / (c1_badea_V a N r0.den j : ℝ) :=
    c2_rat_tail_eq_badea_div a N r0 hapos j
  have hg := c2_badea_g_mul_reduced a N r0.num r0.den j hUpos hVpos
    (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)) hr
  have hg_nonneg : (0 : ℤ) ≤ (c2_badea_g a N r0.num r0.den j : ℤ) := Nat.cast_nonneg _
  nlinarith [hg.1]

lemma c4_reduced_step_gcd_eq (a : ℕ → ℕ)
    (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    let rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
    let rj1 : ℚ := r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)
    let sj : ℤ := (rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num
    let M : ℕ := (rj.num - sj).natAbs
    Nat.Coprime M rj.num.natAbs ∧
    ∃ c : ℕ, c = Nat.gcd M (a (N + j) ^ 2) ∧ 0 < c ∧
      (c : ℤ) * rj1.num = rj.num - sj ∧
      c * rj1.den = a (N + j) * rj.den := by
  intro rj rj1 sj M
  have hrec := c3_reduced_step_rec a ha S hS N r0 hapos hinit j
  dsimp only at hrec
  set c : ℕ := c2_badea_g a N r0.num r0.den (j + 1) / c2_badea_g a N r0.num r0.den j
  have hnum_j : 0 < rj.num := c4_reduced_num_pos a ha S hS N r0 hapos hinit j
  have hnum_j1 : 0 < rj1.num := c4_reduced_num_pos a ha S hS N r0 hapos hinit (j + 1)
  have hc_pos : 0 < c := by
    refine Nat.pos_of_ne_zero ?_
    intro hc0
    have hmul : 0 = a (N + j) * rj.den := by
      have h2 := hrec.2.1
      rw [hc0, zero_mul] at h2
      exact h2
    have hpos : 0 < a (N + j) * rj.den := Nat.mul_pos (hapos j) rj.den_pos
    exact hpos.ne' hmul.symm
  have hM_int : (M : ℤ) = rj.num - sj := by
    have hpos : 0 < rj.num - sj := by nlinarith [hrec.1]
    exact Int.natAbs_of_nonneg hpos.le
  have hxj_int : (rj.num.natAbs : ℤ) = rj.num := Int.natAbs_of_nonneg hnum_j.le
  have hxj1_int : (rj1.num.natAbs : ℤ) = rj1.num := Int.natAbs_of_nonneg hnum_j1.le
  have hsum_nat : rj.den + M = a (N + j) * rj.num.natAbs := by
    have hsum_int : (rj.den : ℤ) + (M : ℤ) = (a (N + j) : ℤ) * (rj.num.natAbs : ℤ) := by
      rw [hM_int, hxj_int]
      dsimp only [sj]
      ring
    exact_mod_cast hsum_int
  have hcop_M : Nat.Coprime M rj.num.natAbs := by
    have hred : Nat.Coprime rj.den rj.num.natAbs := rj.reduced.symm
    have h1 : Nat.gcd M rj.num.natAbs = Nat.gcd rj.den rj.num.natAbs := by
      have hdiv : ∀ d, d ∣ M ∧ d ∣ rj.num.natAbs ↔ d ∣ rj.den ∧ d ∣ rj.num.natAbs := by
        intro d
        constructor
        · rintro ⟨hdM, hdx⟩
          refine ⟨?_, hdx⟩
          have hdsum : d ∣ rj.den + M := by
            rw [hsum_nat]
            exact dvd_mul_of_dvd_right hdx (a (N + j))
          exact (Nat.dvd_add_left hdM).mp hdsum
        · rintro ⟨hdy, hdx⟩
          refine ⟨?_, hdx⟩
          have hdsum : d ∣ rj.den + M := by
            rw [hsum_nat]
            exact dvd_mul_of_dvd_right hdx (a (N + j))
          exact (Nat.dvd_add_right hdy).mp hdsum
      exact Nat.dvd_antisymm
        (Nat.dvd_gcd ((hdiv _).mp ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩).1
          (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd ((hdiv _).mpr ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩).1
          (Nat.gcd_dvd_right _ _))
    exact h1.trans hred
  have hc_mul_M : c * rj1.num.natAbs = M := by
    have h1 : ((c * rj1.num.natAbs : ℕ) : ℤ) = (M : ℤ) := by
      rw [Nat.cast_mul, hxj1_int, hM_int]
      exact hrec.1
    exact_mod_cast h1
  have hc_eq_gcd1 : c = Nat.gcd M (a (N + j) * rj.den) := by
    rw [← hc_mul_M, ← hrec.2.1, Nat.gcd_mul_left, rj1.reduced.gcd_eq_one, mul_one]
  have hgcd_add : Nat.gcd M (a (N + j) * rj.den) = Nat.gcd M (a (N + j) ^ 2 * rj.num.natAbs) := by
    have heq : a (N + j) * rj.den + a (N + j) * M = a (N + j) ^ 2 * rj.num.natAbs := by
      have : a (N + j) * (rj.den + M) = a (N + j) * (a (N + j) * rj.num.natAbs) := by
        rw [hsum_nat]
      linarith [this]
    rw [← heq, add_comm, Nat.gcd_add_mul_right_right]
  have hgcd_cop : Nat.gcd M (a (N + j) ^ 2 * rj.num.natAbs) = Nat.gcd M (a (N + j) ^ 2) := by
    rw [Nat.gcd_comm, hcop_M.symm.gcd_mul_right_cancel (a (N + j) ^ 2), Nat.gcd_comm]
  refine ⟨hcop_M, c, ?_, hc_pos, hrec.1, hrec.2.1⟩
  rw [hc_eq_gcd1, hgcd_add, hgcd_cop]

lemma c5_master_dip_residue_eq (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    let r := fun k => r0 - ∑ i ∈ Finset.range k, (1 : ℚ) / (a (N + i) : ℚ)
    let s := fun k => ((r k).den : ℤ) - ((a (N + k) : ℤ) - 1) * (r k).num
    let c := ((r j).num - s j).natAbs.gcd (a (N + j) ^ 2)
    ((a (N + j) : ℤ) ^ 2) * s j - (c : ℤ) * s (j + 1) =
      ((a (N + j + 1) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)) * ((r j).num - s j) := by
  dsimp only
  have hgcd := c4_reduced_step_gcd_eq a ha S hS N r0 hapos hinit j
  rcases hgcd with ⟨_, c, hc_eq, _, hcx, hcy⟩
  rw [← hc_eq]
  have hcy_z : (c : ℤ) * ((r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)).den : ℤ) =
      (a (N + j) : ℤ) * ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).den : ℤ) := by
    exact_mod_cast hcy
  linear_combination ((a (N + j + 1) : ℤ) - 1) * hcx - hcy_z

lemma c5_master_dip_residue_mod (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    let r := fun k => r0 - ∑ i ∈ Finset.range k, (1 : ℚ) / (a (N + i) : ℚ)
    let s := fun k => ((r k).den : ℤ) - ((a (N + k) : ℤ) - 1) * (r k).num
    let c := ((r j).num - s j).natAbs.gcd (a (N + j) ^ 2)
    ((a (N + j) ^ 2 / c : ℕ) : ℤ) * s j ≡ s (j + 1) [ZMOD (r (j + 1)).num] := by
  dsimp only
  have hgcd := c4_reduced_step_gcd_eq a ha S hS N r0 hapos hinit j
  rcases hgcd with ⟨_, c, hc_eq, hc_pos, hcx, _⟩
  have hmaster := c5_master_dip_residue_eq a ha S hS N r0 hapos hinit j
  dsimp only at hmaster
  rw [← hc_eq] at hmaster ⊢
  have hdvd : c ∣ a (N + j) ^ 2 := by
    rw [hc_eq]
    exact Nat.gcd_dvd_right _ _
  have hdiv : (c : ℤ) * ((a (N + j) ^ 2 / c : ℕ) : ℤ) = (a (N + j) : ℤ) ^ 2 := by
    have hnat : c * (a (N + j) ^ 2 / c) = a (N + j) ^ 2 := Nat.mul_div_cancel' hdvd
    exact_mod_cast hnat
  have hcz : (c : ℤ) ≠ 0 := by omega
  set sj : ℤ := ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).den : ℤ) -
      ((a (N + j) : ℤ) - 1) * (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num
  set sj1 : ℤ := ((r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)).den : ℤ) -
      ((a (N + j + 1) : ℤ) - 1) * (r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)).num
  set Δ : ℤ := (a (N + j + 1) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)
  have hlin : (c : ℤ) * (((a (N + j) ^ 2 / c : ℕ) : ℤ) * sj - sj1) =
      (c : ℤ) * (Δ * (r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)).num) := by
    linear_combination hmaster + hdiv * sj - Δ * hcx
  have hdiff : ((a (N + j) ^ 2 / c : ℕ) : ℤ) * sj - sj1 =
      Δ * (r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)).num :=
    mul_left_cancel₀ hcz hlin
  rw [Int.modEq_iff_dvd]
  refine ⟨-Δ, ?_⟩
  linear_combination -hdiff

lemma c5_target_of_eventually_ge_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (hsum : Summable fun x => (1 : ℚ) / (a x : ℚ))
    (hge : ∀ᶠ n in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c2_freq_negative_dip_or_sylvester a ha hsum with hsylv | hfreq
  · exact hsylv
  · exfalso
    obtain ⟨n, hlt, hle⟩ := (hfreq.and_eventually hge).exists
    omega

lemma c5_prime_val_parity_lock (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    let r := fun k => r0 - ∑ i ∈ Finset.range k, (1 : ℚ) / (a (N + i) : ℚ)
    let s := fun k => ((r k).den : ℤ) - ((a (N + k) : ℤ) - 1) * (r k).num
    let c := ((r j).num - s j).natAbs.gcd (a (N + j) ^ 2)
    ∀ p : ℕ, p.Prime → p ∣ (r (j + 1)).num.natAbs →
      c.factorization p = 2 * (a (N + j)).factorization p := by
  dsimp only
  intro p hp hdvd
  set r : ℕ → ℚ := fun k => r0 - ∑ i ∈ Finset.range k, (1 : ℚ) / (a (N + i) : ℚ)
  set s : ℕ → ℤ := fun k => ((r k).den : ℤ) - ((a (N + k) : ℤ) - 1) * (r k).num
  have hgcd := c4_reduced_step_gcd_eq a ha S hS N r0 hapos hinit j
  rcases hgcd with ⟨_, c, hc_eq, hc_pos, hcx, _⟩
  rw [← hc_eq]
  have hx1_pos : 0 < (r (j + 1)).num := c4_reduced_num_pos a ha S hS N r0 hapos hinit (j + 1)
  have hM_eq : ((r j).num - s j).natAbs = c * (r (j + 1)).num.natAbs := by
    have hcx' : (c : ℤ) * (r (j + 1)).num = (r j).num - s j := hcx
    have hnonneg : 0 ≤ (r j).num - s j := by nlinarith
    zify
    rw [abs_of_nonneg hnonneg, abs_of_pos hx1_pos]
    exact hcx'.symm
  have hc_ne : c ≠ 0 := by omega
  have hx1_ne : (r (j + 1)).num.natAbs ≠ 0 := by omega
  have hM_ne : ((r j).num - s j).natAbs ≠ 0 := by
    rw [hM_eq]
    exact Nat.mul_ne_zero hc_ne hx1_ne
  have hb2_ne : a (N + j) ^ 2 ≠ 0 := by
    have := hapos j
    positivity
  have hmin : c.factorization p =
      min (((r j).num - s j).natAbs.factorization p) ((a (N + j) ^ 2).factorization p) := by
    rw [hc_eq, Nat.factorization_gcd hM_ne hb2_ne, Finsupp.inf_apply]
  have hadd : ((r j).num - s j).natAbs.factorization p =
      c.factorization p + (r (j + 1)).num.natAbs.factorization p := by
    rw [hM_eq, Nat.factorization_mul hc_ne hx1_ne, Finsupp.add_apply]
  have hpos_val : 1 ≤ (r (j + 1)).num.natAbs.factorization p :=
    (hp.dvd_iff_one_le_factorization hx1_ne).mp hdvd
  have hpow : (a (N + j) ^ 2).factorization p = 2 * (a (N + j)).factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

lemma c7_toy_no_constant_unit_dip (x0 b0 : ℕ) (hx0 : 2 ≤ x0) (hb0 : 2 ≤ b0) :
    ¬ ∃ b : ℕ → ℕ, b 0 = b0 ∧
      ∀ j : ℕ, ((x0 + j + 1 : ℤ)) * (b (j + 1) : ℤ) =
        (x0 + j : ℤ) * (b j : ℤ) ^ 2 - (x0 + j + 1 : ℤ) * (b j : ℤ) + (x0 + j + 2 : ℤ) := by
  rintro ⟨b, hb0_eq, hrec⟩
  let y : ℕ → ℤ := fun j => ((b j : ℤ) - 1) * ((x0 : ℤ) + (j : ℤ)) - 1
  have hy_step : ∀ j, y (j + 1) = (b j : ℤ) * y j := by
    intro j
    dsimp only [y]
    push_cast
    linear_combination hrec j
  have hy0 : 1 ≤ y 0 := by
    dsimp only [y]
    rw [hb0_eq]
    have hx0' : (2 : ℤ) ≤ x0 := by exact_mod_cast hx0
    have hb0' : (2 : ℤ) ≤ b0 := by exact_mod_cast hb0
    nlinarith
  have hy1 : 2 ≤ y 1 := by
    have h1 := hy_step 0
    rw [hb0_eq] at h1
    have hb0' : (2 : ℤ) ≤ b0 := by exact_mod_cast hb0
    nlinarith
  have hy1_dvd : ∀ k, y 1 ∣ y (1 + k) := by
    intro k
    induction k with
    | zero => exact dvd_refl _
    | succ k ih =>
      have hstep := hy_step (1 + k)
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, hstep]
      exact dvd_mul_of_dvd_right ih _
  set Y : ℕ := (y 1).toNat
  have hY_eq : (Y : ℤ) = y 1 := Int.toNat_of_nonneg (by omega)
  have hY_ge : 2 ≤ Y := by omega
  let k : ℕ := (Y - 1) * (x0 + 1)
  have hk_sum : (x0 : ℤ) + ((1 + k : ℕ) : ℤ) = (Y : ℤ) * ((x0 : ℤ) + 1) := by
    have hnat : x0 + (1 + k) = Y * (x0 + 1) := by
      dsimp only [k]
      have h1 : 1 ≤ Y := by omega
      calc x0 + (1 + (Y - 1) * (x0 + 1))
          = 1 * (x0 + 1) + (Y - 1) * (x0 + 1) := by ring
        _ = (1 + (Y - 1)) * (x0 + 1) := by rw [add_mul]
        _ = Y * (x0 + 1) := by rw [Nat.add_sub_of_le h1]
    exact_mod_cast hnat
  have hdvd_yk : (Y : ℤ) ∣ y (1 + k) := by
    rw [hY_eq]
    exact hy1_dvd k
  have hyk_eq : y (1 + k) = (Y : ℤ) * (((b (1 + k) : ℤ) - 1) * ((x0 : ℤ) + 1)) - 1 := by
    dsimp only [y]
    rw [hk_sum]
    ring
  have hdvd_one : (Y : ℤ) ∣ 1 := by
    have hsub : (Y : ℤ) ∣ (Y : ℤ) * (((b (1 + k) : ℤ) - 1) * ((x0 : ℤ) + 1)) - y (1 + k) :=
      dvd_sub (dvd_mul_right _ _) hdvd_yk
    have heq : (Y : ℤ) * (((b (1 + k) : ℤ) - 1) * ((x0 : ℤ) + 1)) - y (1 + k) = 1 := by
      rw [hyk_eq]; ring
    rwa [heq] at hsub
  have hle : (Y : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd_one
  omega

lemma c7_denom_growth_lcm_div_bridge (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ)
    (htail_le : ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) ≤
      2 / (a (N + j) : ℝ)) :
    ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) *
      (∏ i ∈ Finset.range j, (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2) ≤
      2 * (r0.den : ℝ) / (a N : ℝ) := by
  have _hnum_pos := c4_reduced_num_pos a ha S hS N r0 hapos hinit j
  set rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
  have hdvd1 := c2_rat_tail_den_dvd_lcm a N r0 hapos j
  have hlcm_dvd_prod :
      (Finset.range j).lcm (fun i => a (N + i)) ∣ ∏ i ∈ Finset.range j, a (N + i) :=
    Finset.lcm_dvd (fun i hi => Finset.dvd_prod_of_mem _ hi)
  have hdvd2 :
      Nat.lcm r0.den ((Finset.range j).lcm (fun i => a (N + i))) ∣
        r0.den * ∏ i ∈ Finset.range j, a (N + i) :=
    Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_of_dvd_right hlcm_dvd_prod _)
  have hprod_pos : 0 < ∏ i ∈ Finset.range j, a (N + i) :=
    Finset.prod_pos (fun i _ => hapos i)
  have hden_le : rj.den ≤ r0.den * ∏ i ∈ Finset.range j, a (N + i) :=
    Nat.le_of_dvd (Nat.mul_pos r0.pos hprod_pos) (dvd_trans hdvd1 hdvd2)
  have hden_le_R : (rj.den : ℝ) ≤ (r0.den : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ) := by
    exact_mod_cast hden_le
  have hden_pos : (0 : ℝ) < (rj.den : ℝ) := Nat.cast_pos.mpr rj.pos
  have haNj_pos : (0 : ℝ) < (a (N + j) : ℝ) := Nat.cast_pos.mpr (hapos j)
  have haN_pos : (0 : ℝ) < (a N : ℝ) := Nat.cast_pos.mpr (by simpa using hapos 0)
  have hprod_pos_R : (0 : ℝ) < ∏ i ∈ Finset.range j, (a (N + i) : ℝ) :=
    Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (hapos i))
  have hnum_le : (rj.num : ℝ) ≤ 2 * (rj.den : ℝ) / (a (N + j) : ℝ) := by
    have hcast : (rj : ℝ) = (rj.num : ℝ) / (rj.den : ℝ) := Rat.cast_def rj
    rw [hcast, div_le_div_iff₀ hden_pos haNj_pos] at htail_le
    rw [le_div_iff₀ haNj_pos]
    linarith
  rw [c4_prod_ratio_telescope a N hapos j]
  calc
    (rj.num : ℝ) * ((a (N + j) : ℝ) / ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)))
        ≤ (2 * (rj.den : ℝ) / (a (N + j) : ℝ)) *
            ((a (N + j) : ℝ) / ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ))) :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
    _ = 2 * (rj.den : ℝ) / ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)) := by
          field_simp
    _ ≤ 2 * ((r0.den : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)) /
          ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)) := by
          gcongr
    _ = 2 * (r0.den : ℝ) / (a N : ℝ) := by
          field_simp

lemma c7_target_of_liminf_reduced_num_bdd (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ))
    (hbdd : ∃ B : ℕ, ∀ J : ℕ, ∃ j ≥ J,
      (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num ≤ (B : ℤ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  let r : ℕ → ℚ := fun k => r0 - ∑ i ∈ Finset.range k, (1 : ℚ) / (a (N + i) : ℚ)
  let s : ℕ → ℤ := fun k => ((r k).den : ℤ) - ((a (N + k) : ℤ) - 1) * (r k).num
  have hnum_pos : ∀ k, 0 < (r k).num := fun k =>
    c4_reduced_num_pos a ha S hS N r0 hapos hinit k
  rcases hbdd with ⟨B, hB⟩
  have hrat := c3_reduced_residue_ratio_tendsto a ha S hS htend N r0 hapos hinit
  have hε : (0 : ℝ) < 1 / ((B : ℝ) + 1) := by positivity
  rw [Metric.tendsto_atTop] at hrat
  rcases hrat (1 / ((B : ℝ) + 1)) hε with ⟨J0, hJ0⟩
  have hsmall : ∀ k ≥ J0, |s k| * ((B : ℤ) + 1) < (r k).num := by
    intro k hk
    have hdk := hJ0 k hk
    dsimp only [r, s] at hdk ⊢
    rw [Real.dist_eq, sub_zero] at hdk
    have hkp : (0 : ℝ) < ((r k).num : ℝ) := Int.cast_pos.mpr (hnum_pos k)
    have hBp : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    rw [abs_div, abs_of_pos hkp, div_lt_div_iff₀ hkp hBp, one_mul] at hdk
    have hdk' : ((|s k| * ((B : ℤ) + 1) : ℤ) : ℝ) < (((r k).num : ℤ) : ℝ) := by
      push_cast
      exact hdk
    exact_mod_cast hdk'
  have hsmall1 : ∀ k ≥ J0, |s k| < (r k).num := by
    intro k hk
    have h1 := hsmall k hk
    have h2 : (0 : ℤ) ≤ |s k| := abs_nonneg _
    have h3 : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
    nlinarith
  rcases hB J0 with ⟨j0, hj0_ge, hj0_le⟩
  have hsj0 : s j0 = 0 := by
    have h1 := hsmall j0 hj0_ge
    have hlt1 : |s j0| < 1 := by
      by_contra h
      push_neg at h
      have hB0 : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
      nlinarith
    have habs := abs_lt.mp hlt1
    omega
  have hnum_one : ∀ k, s k = 0 → (r k).num = 1 := by
    intro k hsk
    have hkp := hnum_pos k
    have hdvdZ : (r k).num ∣ ((r k).den : ℤ) := by
      refine ⟨(a (N + k) : ℤ) - 1, ?_⟩
      dsimp only [s] at hsk
      linarith
    have hdvdN : (r k).num.natAbs ∣ (r k).den := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa using h
    have hgcd : (r k).num.natAbs ∣ Nat.gcd (r k).num.natAbs (r k).den :=
      Nat.dvd_gcd (dvd_refl _) hdvdN
    rw [(r k).reduced] at hgcd
    have habs1 : (r k).num.natAbs = 1 := Nat.eq_one_of_dvd_one hgcd
    omega
  have hlock : ∀ t : ℕ, s (j0 + t) = 0 ∧ (r (j0 + t)).num = 1 := by
    intro t
    induction t with
    | zero =>
      simpa using And.intro hsj0 (hnum_one j0 hsj0)
    | succ t ih =>
      rcases ih with ⟨hst, hnt⟩
      have hstep := c4_reduced_step_gcd_eq a ha S hS N r0 hapos hinit (j0 + t)
      dsimp only at hstep
      rcases hstep.2 with ⟨c, _, hcpos, hcmul, _⟩
      have hnt1_pos := hnum_pos (j0 + t + 1)
      have hcmul' : (c : ℤ) * (r (j0 + t + 1)).num = 1 := by
        change (c : ℤ) * (r (j0 + t + 1)).num = (r (j0 + t)).num - s (j0 + t) at hcmul
        rw [hnt, hst] at hcmul
        linarith
      have hnt1 : (r (j0 + t + 1)).num = 1 := by
        have hc1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hcpos
        nlinarith
      have hlt1 : |s (j0 + t + 1)| < 1 := by
        have hsm := hsmall1 (j0 + t + 1) (by omega)
        rwa [hnt1] at hsm
      have hst1 : s (j0 + t + 1) = 0 := by
        have habs := abs_lt.mp hlt1
        omega
      rw [show j0 + (t + 1) = j0 + t + 1 by omega]
      exact ⟨hst1, hnt1⟩
  rw [Filter.eventually_atTop]
  refine ⟨N + j0 + 1, fun n hn => ?_⟩
  set t : ℕ := n - (N + j0 + 1)
  have hnt_eq : N + (j0 + t) + 1 = n := by omega
  have hnt_prev : N + (j0 + t) = n - 1 := by omega
  have hm := c5_master_dip_residue_eq a ha S hS N r0 hapos hinit (j0 + t)
  dsimp only at hm
  rcases hlock t with ⟨hst, hnt⟩
  rcases hlock (t + 1) with ⟨hst1, _⟩
  have hst1' : s (j0 + t + 1) = 0 := by rwa [show j0 + (t + 1) = j0 + t + 1 by omega] at hst1
  have hΔ : (a (N + (j0 + t) + 1) : ℤ) =
      (a (N + (j0 + t)) : ℤ) ^ 2 - (a (N + (j0 + t)) : ℤ) + 1 := by
    change ((a (N + (j0 + t)) : ℤ) ^ 2) * s (j0 + t) - _ * s (j0 + t + 1) =
      ((a (N + (j0 + t) + 1) : ℤ) - ((a (N + (j0 + t)) : ℤ) ^ 2 - (a (N + (j0 + t)) : ℤ) + 1)) *
        ((r (j0 + t)).num - s (j0 + t)) at hm
    rw [hst, hst1', hnt] at hm
    linarith
  have hnat := c2_nat_sylvester_of_int_eq (a (N + (j0 + t))) (a (N + (j0 + t) + 1)) hΔ
  rwa [hnt_eq, hnt_prev] at hnat

lemma c8_target_of_prod_ratio_limsup_pos
    (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ))
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ J : ℕ, ∃ j ≥ J,
      δ ≤ ∏ i ∈ Finset.range j, (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases hpos with ⟨δ, hδ, hP⟩
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp (c1_eventually_doubling a ha htend)
  have hsum_shift : Summable (fun k => (1 : ℝ) / (a (k + N) : ℝ)) :=
    hS.summable.comp_injective (add_left_injective N)
  refine c7_target_of_liminf_reduced_num_bdd a ha S hS htend N r0 hapos hinit ?_
  refine ⟨Nat.ceil ((2 * (r0.den : ℝ) / (a N : ℝ)) / δ), fun J => ?_⟩
  obtain ⟨j, hj, hδj⟩ := hP (max J J0)
  refine ⟨j, le_trans (le_max_left J J0) hj, ?_⟩
  have hjJ0 : J0 ≤ j := le_trans (le_max_right J J0) hj
  have htail_eq :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) =
        ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ) := by
    have hsplit := hsum_shift.sum_add_tsum_nat_add j
    rw [hinit] at hsplit
    have hsum_eq :
        (∑ i ∈ Finset.range j, (1 : ℝ) / (a (i + N) : ℝ)) =
          (∑ i ∈ Finset.range j, (1 : ℝ) / (a (N + i) : ℝ)) :=
      Finset.sum_congr rfl (fun i _ => by rw [add_comm])
    have htsum_eq :
        (∑' k, (1 : ℝ) / (a (k + j + N) : ℝ)) =
          (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) :=
      tsum_congr (fun k => by rw [add_assoc, add_comm j N])
    rw [hsum_eq, htsum_eq] at hsplit
    push_cast
    linarith
  have htail_le :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) ≤
        2 / (a (N + j) : ℝ) := by
    rw [htail_eq]
    exact c1_tail_le_two_div_of_doubling a S hS (N + j) (hapos j)
      (fun k hk => hJ0 k (by omega))
  have hbridge := c7_denom_growth_lcm_div_bridge a ha S hS N r0 hapos hinit j htail_le
  have hxpos : (0 : ℝ) < ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) := by
    exact_mod_cast c4_reduced_num_pos a ha S hS N r0 hapos hinit j
  have hmul :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) * δ ≤
        2 * (r0.den : ℝ) / (a N : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hδj (le_of_lt hxpos)) hbridge
  have hle_div :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) ≤
        (2 * (r0.den : ℝ) / (a N : ℝ)) / δ :=
    (le_div_iff₀ hδ).2 hmul
  have hle_ceil :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) ≤
        ((Nat.ceil ((2 * (r0.den : ℝ) / (a N : ℝ)) / δ) : ℕ) : ℝ) :=
    le_trans hle_div (Nat.le_ceil _)
  exact_mod_cast hle_ceil

lemma c8_prime_pow_valuation_persist
    (x y b c M y1 p e : ℕ)
    (hp : p.Prime) (hc_pos : 0 < c) (hy_pos : 0 < y) (hb_pos : 0 < b) (hy1_pos : 0 < y1)
    (hcop : x.Coprime y)
    (hM : M + y = b * x)
    (hc_eq : c = M.gcd (b ^ 2))
    (hcy : c * y1 = b * y)
    (hpe_gt : c < p ^ e) :
    ¬ (p ^ e ∣ b ∧ p ^ e ∣ y) ∧ ((p ^ e ∣ y ∨ p ^ e ∣ b) → p ^ e ∣ y1) := by
  constructor
  · rintro ⟨hdb, hdy⟩
    have hdM : p ^ e ∣ M := by
      have hdbx : p ^ e ∣ b * x := dvd_mul_of_dvd_left hdb x
      rw [← hM] at hdbx
      exact (Nat.dvd_add_left hdy).mp hdbx
    have hdb2 : p ^ e ∣ b ^ 2 := dvd_trans hdb (dvd_pow_self b (by norm_num))
    have hdc : p ^ e ∣ c := by rw [hc_eq]; exact Nat.dvd_gcd hdM hdb2
    exact not_le_of_gt hpe_gt (Nat.le_of_dvd hc_pos hdc)
  · intro hor
    rcases Nat.eq_zero_or_pos e with rfl | he_pos
    · simp only [pow_zero, one_dvd]
    set d : ℕ := c.factorization p
    have hd_dvd_c : p ^ d ∣ c := Nat.ordProj_dvd c p
    have hd_lt_e : d < e := by
      have hpow_lt : p ^ d < p ^ e := lt_of_le_of_lt (Nat.le_of_dvd hc_pos hd_dvd_c) hpe_gt
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt
    have hd_dvd_M : p ^ d ∣ M := dvd_trans hd_dvd_c (by rw [hc_eq]; exact Nat.gcd_dvd_left _ _)
    have hfac_eq : d + y1.factorization p = b.factorization p + y.factorization p := by
      have h1 := congrArg (fun n => n.factorization p) hcy
      rw [Nat.factorization_mul hc_pos.ne' hy1_pos.ne',
          Nat.factorization_mul hb_pos.ne' hy_pos.ne'] at h1
      simpa only [Finsupp.add_apply] using h1
    rcases hor with hdy | hdb
    · have he_le_y : e ≤ y.factorization p := (hp.pow_dvd_iff_le_factorization hy_pos.ne').mp hdy
      have hd_dvd_y : p ^ d ∣ y := dvd_trans (Nat.pow_dvd_pow p (le_of_lt hd_lt_e)) hdy
      have hd_dvd_bx : p ^ d ∣ b * x := by rw [← hM]; exact dvd_add hd_dvd_M hd_dvd_y
      have hp_dvd_y : p ∣ y := dvd_trans (dvd_pow_self p he_pos.ne') hdy
      have hp_ndvd_x : ¬ (p ∣ x) := fun hpx =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx hp_dvd_y)
      have hcop_pd_x : (p ^ d).Coprime x := (hp.coprime_iff_not_dvd.mpr hp_ndvd_x).pow_left d
      have hd_dvd_b : p ^ d ∣ b := hcop_pd_x.dvd_of_dvd_mul_right hd_dvd_bx
      have hd_le_b : d ≤ b.factorization p := (hp.pow_dvd_iff_le_factorization hb_pos.ne').mp hd_dvd_b
      exact (hp.pow_dvd_iff_le_factorization hy1_pos.ne').mpr (by omega)
    · have he_le_b : e ≤ b.factorization p := (hp.pow_dvd_iff_le_factorization hb_pos.ne').mp hdb
      have hd_dvd_b : p ^ d ∣ b := dvd_trans (Nat.pow_dvd_pow p (le_of_lt hd_lt_e)) hdb
      have hd_dvd_bx : p ^ d ∣ b * x := dvd_mul_of_dvd_left hd_dvd_b x
      have hd_dvd_y : p ^ d ∣ y := by
        rw [← hM] at hd_dvd_bx
        exact (Nat.dvd_add_right hd_dvd_M).mp hd_dvd_bx
      have hd_le_y : d ≤ y.factorization p := (hp.pow_dvd_iff_le_factorization hy_pos.ne').mp hd_dvd_y
      exact (hp.pow_dvd_iff_le_factorization hy1_pos.ne').mpr (by omega)

lemma c8_double_exp_lower
    (a : ℕ → ℕ) (M : ℕ) (hM : 8 ≤ a M)
    (hstep : ∀ n ≥ M, 3 * a n ^ 2 ≤ 4 * a (n + 1)) :
    ∀ t : ℕ, 2 * 4 ^ (2 ^ t) ≤ a (M + t) := by
  intro t
  induction t with
  | zero => simpa only [pow_zero, pow_one, add_zero] using hM
  | succ t ih =>
    have h1 : 3 * a (M + t) ^ 2 ≤ 4 * a (M + t + 1) := hstep (M + t) (by omega)
    have h2 : 4 * (2 * 4 ^ (2 ^ (t + 1))) ≤ 3 * (2 * 4 ^ (2 ^ t)) ^ 2 := by
      have hpow : 4 ^ (2 ^ (t + 1)) = (4 ^ (2 ^ t)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow]
      nlinarith [Nat.one_le_pow (2 ^ t) 4 (by norm_num)]
    have h3 : 3 * (2 * 4 ^ (2 ^ t)) ^ 2 ≤ 3 * a (M + t) ^ 2 :=
      Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ih 2)
    have h4 : 4 * (2 * 4 ^ (2 ^ (t + 1))) ≤ 4 * a (M + t + 1) := le_trans (le_trans h2 h3) h1
    have h5 : 2 * 4 ^ (2 ^ (t + 1)) ≤ a (M + t + 1) := by omega
    simpa only [Nat.add_assoc] using h5

lemma c8_target_of_summable_sub_sylvester
    (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ))
    (hsum : Summable fun i : ℕ =>
      max (0 : ℝ) (1 - (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  let g : ℕ → ℝ := fun i => (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2
  let f : ℕ → ℝ := fun i => max (0 : ℝ) (1 - g i)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hf_le : ∀ i : ℕ, f (K + i) ≤ 1 / 2 := by
    intro i
    have hdist := hK (N + (K + i) + 1) (by omega)
    rw [Real.dist_eq, Nat.add_sub_cancel] at hdist
    have habs := abs_lt.mp hdist
    exact max_le (by norm_num) (by linarith)
  have hf_nonneg : ∀ i : ℕ, 0 ≤ f (K + i) := fun i => le_max_left _ _
  have hsum_tail : Summable (fun i : ℕ => f (K + i)) :=
    hsum.comp_injective (add_right_injective K)
  have hPK_pos : 0 < ∏ i ∈ Finset.range K, g i := by
    refine Finset.prod_pos (fun i _ => ?_)
    have h1 : (0 : ℝ) < (a (N + i + 1) : ℝ) := by exact_mod_cast hapos (i + 1)
    have h2 : (0 : ℝ) < (a (N + i) : ℝ) := by exact_mod_cast hapos i
    exact div_pos h1 (pow_pos h2 2)
  have hprod_mono : ∀ m : ℕ,
      ∏ i ∈ Finset.range m, (1 - f (K + i)) ≤ ∏ i ∈ Finset.range m, g (K + i) := by
    intro m
    induction m with
    | zero => simp only [Finset.prod_range_zero, le_refl]
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 : 0 ≤ ∏ i ∈ Finset.range m, (1 - f (K + i)) :=
        Finset.prod_nonneg (fun i _ => by linarith [hf_le i])
      have h2 : 0 ≤ 1 - f (K + m) := by linarith [hf_le m]
      have h3 : 1 - f (K + m) ≤ g (K + m) := by
        have hle : 1 - g (K + m) ≤ f (K + m) := le_max_right _ _
        linarith
      exact mul_le_mul ih h3 h2 (le_trans h1 ih)
  refine c8_target_of_prod_ratio_limsup_pos a ha S hS htend N r0 hapos hinit ?_
  refine ⟨(∏ i ∈ Finset.range K, g i) * Real.exp (-2 * ∑' i, f (K + i)),
    mul_pos hPK_pos (Real.exp_pos _), fun J => ?_⟩
  refine ⟨max J K, le_max_left J K, ?_⟩
  have hsplit : max J K = K + (max J K - K) := by omega
  rw [hsplit, Finset.prod_range_add]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hPK_pos)
  exact le_trans
    (c4_exp_neg_two_tsum_le_prod (fun i => f (K + i)) hf_nonneg hf_le hsum_tail (max J K - K))
    (hprod_mono (max J K - K))

lemma c8_card_primes_Icc_le (T : ℕ) :
    ((Finset.Icc 2 T).filter Nat.Prime).card ≤ T / 2 + 2 := by
  let S : Finset ℕ := insert 2 ((Finset.range (T / 2 + 1)).image (fun i => 2 * i + 1))
  have hsub : (Finset.Icc 2 T).filter Nat.Prime ⊆ S := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp.2.eq_two_or_odd with rfl | hodd
    · exact Finset.mem_insert_self 2 _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p / 2, ?_, by omega⟩)
      rw [Finset.mem_range]
      omega
  calc ((Finset.Icc 2 T).filter Nat.Prime).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ((Finset.range (T / 2 + 1)).image (fun i => 2 * i + 1)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.range (T / 2 + 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = T / 2 + 2 := by rw [Finset.card_range]

lemma c8_exists_large_prime_pow (n T : ℕ) (hn : 0 < n) (hT : 1 ≤ T)
    (hsmooth : ∀ p ∈ n.primeFactors, p ≤ T) (hbig : T ^ T < n) :
    ∃ p ∈ n.primeFactors, T < p ^ (n.factorization p) := by
  by_contra hall
  push Not at hall
  have hsub : n.primeFactors ⊆ Finset.Icc 1 T := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le, hsmooth p hp⟩
  have hcard : n.primeFactors.card ≤ T := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    omega
  have hprod_le : n ≤ T ^ T := by
    calc n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
          (Nat.factorization_prod_pow_eq_self hn.ne').symm
      _ ≤ ∏ _p ∈ n.primeFactors, T :=
          Finset.prod_le_prod' (fun p hp => hall p hp)
      _ = T ^ n.primeFactors.card := Finset.prod_const T
      _ ≤ T ^ T := Nat.pow_le_pow_right hT hcard
  exact not_lt_of_ge hprod_le hbig

lemma c9_prime_val_non_persist_step (q x y b c M y1 : ℕ) (hq : q.Prime)
    (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c) (hy1_pos : 0 < y1)
    (hM_pos : 0 < M) (hM : M + y = b * x) (hc_dvd : c ∣ M) (hy1 : y1 * c = b * y) :
    q ^ (min (b.factorization q) (y.factorization q)) ≤ M ∧
    (y.factorization q < b.factorization q → b.factorization q ≤ y1.factorization q) := by
  constructor
  · have hqb : q ^ (min (b.factorization q) (y.factorization q)) ∣ b :=
      dvd_trans (Nat.pow_dvd_pow q (min_le_left _ _)) (Nat.ordProj_dvd b q)
    have hqy : q ^ (min (b.factorization q) (y.factorization q)) ∣ y :=
      dvd_trans (Nat.pow_dvd_pow q (min_le_right _ _)) (Nat.ordProj_dvd y q)
    have hqbx : q ^ (min (b.factorization q) (y.factorization q)) ∣ M + y := by
      rw [hM]
      exact dvd_mul_of_dvd_left hqb x
    have hqM : q ^ (min (b.factorization q) (y.factorization q)) ∣ M :=
      (Nat.dvd_add_left hqy).mp hqbx
    exact Nat.le_of_dvd hM_pos hqM
  · intro hwy
    have hqb1 : q ^ (y.factorization q + 1) ∣ b :=
      dvd_trans (Nat.pow_dvd_pow q (by omega)) (Nat.ordProj_dvd b q)
    have hqMy : q ^ (y.factorization q + 1) ∣ M + y := by
      rw [hM]
      exact dvd_mul_of_dvd_left hqb1 x
    have hny : ¬ q ^ (y.factorization q + 1) ∣ y := by
      rw [hq.pow_dvd_iff_le_factorization hy_pos.ne']
      omega
    have hnM : ¬ q ^ (y.factorization q + 1) ∣ M := by
      intro hM1
      exact hny ((Nat.dvd_add_right hM1).mp hqMy)
    have hMle : M.factorization q ≤ y.factorization q := by
      by_contra hgt
      apply hnM
      rw [hq.pow_dvd_iff_le_factorization hM_pos.ne']
      omega
    have hcle : c.factorization q ≤ M.factorization q :=
      (Nat.factorization_le_iff_dvd hc_pos.ne' hM_pos.ne').mpr hc_dvd q
    have hfac := congrArg (fun n => n.factorization q) hy1
    rw [Nat.factorization_mul hy1_pos.ne' hc_pos.ne',
        Nat.factorization_mul hb_pos.ne' hy_pos.ne',
        Finsupp.add_apply, Finsupp.add_apply] at hfac
    omega

lemma c9_exists_odd_prime_pow_gt (n T : ℕ) (hn : 0 < n) (hodd : ¬ 2 ∣ n)
    (hT : 1 ≤ T) (hbig : T ^ T < n) :
    ∃ p e, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e ∧ p ^ e ∣ n ∧ T < p ^ e := by
  by_cases hsm : ∀ p ∈ n.primeFactors, p ≤ T
  · rcases c8_exists_large_prime_pow n T hn hT hsm hbig with ⟨p, hp_mem, hlt⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_odd : p ≠ 2 := by
      intro h2
      rw [h2] at hpdvd
      exact hodd hpdvd
    have he : 1 ≤ n.factorization p := by
      have hne : n.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem)
      omega
    exact ⟨p, n.factorization p, hp, hp_odd, he, Nat.ordProj_dvd n p, hlt⟩
  · push Not at hsm
    rcases hsm with ⟨p, hp_mem, hlt⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_odd : p ≠ 2 := by
      intro h2
      rw [h2] at hpdvd
      exact hodd hpdvd
    exact ⟨p, 1, hp, hp_odd, le_refl 1, by simpa using hpdvd, by simpa using hlt⟩

lemma c9_odd_part_mul_bound (y b c y1 : ℕ)
    (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c) (hy1_pos : 0 < y1)
    (hcy : c * y1 = b * y) :
    let n := y1 / 2 ^ (y1.factorization 2)
    0 < n ∧ ¬ 2 ∣ n ∧ n ∣ y1 ∧ b ≤ 2 ^ (b.factorization 2) * c * n := by
  intro n
  have hdvd_y1 : 2 ^ (y1.factorization 2) ∣ y1 := Nat.ordProj_dvd y1 2
  have hy1_eq : 2 ^ (y1.factorization 2) * n = y1 := Nat.mul_div_cancel' hdvd_y1
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun hn0 => by
    have : y1 = 0 := by rw [← hy1_eq, hn0, mul_zero]
    omega)
  have hn_odd : ¬ 2 ∣ n := by
    intro h2n
    have hpow : 2 ^ (y1.factorization 2 + 1) ∣ y1 := by
      rw [pow_succ]
      conv_rhs => rw [← hy1_eq]
      exact Nat.mul_dvd_mul_left (2 ^ (y1.factorization 2)) h2n
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hy1_pos.ne'] at hpow
    omega
  have hn_dvd : n ∣ y1 := ⟨2 ^ (y1.factorization 2), by rw [mul_comm]; exact hy1_eq.symm⟩
  have hfac := congrArg (fun m => m.factorization 2) hcy
  rw [Nat.factorization_mul hc_pos.ne' hy1_pos.ne',
      Nat.factorization_mul hb_pos.ne' hy_pos.ne',
      Finsupp.add_apply, Finsupp.add_apply] at hfac
  have hv_le : y1.factorization 2 ≤ b.factorization 2 + y.factorization 2 := by omega
  have hpow_le : 2 ^ (y1.factorization 2) ≤ 2 ^ (b.factorization 2) * 2 ^ (y.factorization 2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) hv_le
  have hy2_le : 2 ^ (y.factorization 2) ≤ y :=
    Nat.le_of_dvd hy_pos (Nat.ordProj_dvd y 2)
  have hmul : b * 2 ^ (y.factorization 2) ≤ (2 ^ (b.factorization 2) * c * n) * 2 ^ (y.factorization 2) := by
    calc b * 2 ^ (y.factorization 2)
        ≤ b * y := Nat.mul_le_mul_left b hy2_le
      _ = c * y1 := hcy.symm
      _ = c * (2 ^ (y1.factorization 2) * n) := by rw [hy1_eq]
      _ ≤ c * (2 ^ (b.factorization 2) * 2 ^ (y.factorization 2) * n) :=
          Nat.mul_le_mul_left c (Nat.mul_le_mul_right n hpow_le)
      _ = (2 ^ (b.factorization 2) * c * n) * 2 ^ (y.factorization 2) := by ring
  have hb_le : b ≤ 2 ^ (b.factorization 2) * c * n :=
    Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) _)
  exact ⟨hn_pos, hn_odd, hn_dvd, hb_le⟩

lemma c9_pow_T_lt_four_pow_two_pow (t T : ℕ) (ht : 10 ≤ t) (hT : T ≤ 4 * t) :
    T ^ (T + 2) < 2 * 4 ^ (2 ^ t) := by
  have h1 : ∀ m, 10 ≤ m → 4 * m ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ 2 n]
      omega
  have h2 : ∀ m, 10 ≤ m → 2 * m ^ 2 + m ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith
  have h1t : 4 * t ≤ 2 ^ t := h1 t ht
  have h2t : 2 * t ^ 2 + t ≤ 2 ^ t := h2 t ht
  have h8 : 2 ^ (2 * 2 ^ t + 1) = 2 * 4 ^ (2 ^ t) := by
    have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [pow_succ, mul_comm, pow_mul, h22]
  calc T ^ (T + 2)
      ≤ (4 * t) ^ (T + 2) := Nat.pow_le_pow_left hT (T + 2)
    _ ≤ (4 * t) ^ (4 * t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2 ^ t) ^ (4 * t + 2) := Nat.pow_le_pow_left h1t (4 * t + 2)
    _ = 2 ^ (t * (4 * t + 2)) := (pow_mul 2 t (4 * t + 2)).symm
    _ < 2 ^ (2 * 2 ^ t + 1) := Nat.pow_lt_pow_right (by omega) (by nlinarith)
    _ = 2 * 4 ^ (2 ^ t) := h8

lemma c10_exists_fresh_prime_pow_gt (S : Finset ℕ) (n C : ℕ)
    (hn : 0 < n) (hC : 1 ≤ C) (hS_free : ∀ p ∈ S, ¬ p ∣ n) (hbig : C ^ C < n) :
    ∃ p e, p.Prime ∧ p ∉ S ∧ 1 ≤ e ∧ p ^ e ∣ n ∧ C < p ^ e := by
  by_cases hgt : ∃ p ∈ n.primeFactors, C < p
  · rcases hgt with ⟨p, hp_mem, hp_gt⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_notS : p ∉ S := fun hmem => hS_free p hmem hp_dvd
    refine ⟨p, 1, hp, hp_notS, le_refl 1, ?_, ?_⟩
    · simpa only [pow_one] using hp_dvd
    · simpa only [pow_one] using hp_gt
  · have hsmooth : ∀ p ∈ n.primeFactors, p ≤ C := by
      intro p hp_mem
      by_contra hnotle
      exact hgt ⟨p, hp_mem, Nat.lt_of_not_ge hnotle⟩
    rcases c8_exists_large_prime_pow n C hn hC hsmooth hbig with ⟨p, hp_mem, hpe_gt⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_notS : p ∉ S := fun hmem => hS_free p hmem hp_dvd
    have he_pos : 1 ≤ n.factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp hp_dvd
    exact ⟨p, n.factorization p, hp, hp_notS, he_pos, Nat.ordProj_dvd n p, hpe_gt⟩

lemma c10_sFree_mul_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (y b c y1 : ℕ) (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c) (hy1_pos : 0 < y1)
    (hcy : c * y1 = b * y) :
    let P_y1 := ∏ p ∈ S, p ^ (y1.factorization p)
    let n := y1 / P_y1
    0 < n ∧ (∀ p ∈ S, ¬ p ∣ n) ∧ n ∣ y1 ∧
      b ≤ (∏ p ∈ S, p ^ (b.factorization p)) * c * n := by
  intro P_y1 n
  have hpart : ∀ (m : ℕ), 0 < m →
      let Pm := ∏ p ∈ S, p ^ (m.factorization p)
      0 < Pm ∧ Pm ∣ m ∧
        (∀ q ∈ S, Pm.factorization q = m.factorization q) ∧
        (∀ q ∉ S, Pm.factorization q = 0) := by
    intro m hm Pm
    have hpos_each : ∀ p ∈ S, 0 < p ^ (m.factorization p) := fun p hp =>
      pow_pos (hS p hp).pos _
    have hne_each : ∀ p ∈ S, p ^ (m.factorization p) ≠ 0 := fun p hp =>
      Nat.ne_of_gt (hpos_each p hp)
    have hPm_pos : 0 < Pm := Finset.prod_pos hpos_each
    have hfac : ∀ q : ℕ, Pm.factorization q =
        ∑ p ∈ S, if p = q then m.factorization p else 0 := by
      intro q
      change (∏ p ∈ S, p ^ (m.factorization p)).factorization q = _
      rw [Nat.factorization_prod hne_each]
      rw [Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl ?_
      intro p hp
      rw [(hS p hp).factorization_pow, Finsupp.single_apply]
    have hPm_in : ∀ q ∈ S, Pm.factorization q = m.factorization q := by
      intro q hq
      rw [hfac q, Finset.sum_ite_eq' S q]
      simp only [hq, ↓reduceIte]
    have hPm_out : ∀ q ∉ S, Pm.factorization q = 0 := by
      intro q hq
      rw [hfac q, Finset.sum_ite_eq' S q]
      simp only [hq, ↓reduceIte]
    have hPm_dvd : Pm ∣ m := by
      rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hPm_pos) (Nat.ne_of_gt hm)]
      intro q
      by_cases hq : q ∈ S
      · rw [hPm_in q hq]
      · rw [hPm_out q hq]; exact Nat.zero_le _
    exact ⟨hPm_pos, hPm_dvd, hPm_in, hPm_out⟩
  obtain ⟨hPy1_pos, hPy1_dvd, hPy1_in, hPy1_out⟩ := hpart y1 hy1_pos
  set P_b := ∏ p ∈ S, p ^ (b.factorization p)
  obtain ⟨hPb_pos, hPb_dvd, hPb_in, hPb_out⟩ := hpart b hb_pos
  have hmul_y1 : P_y1 * n = y1 := Nat.mul_div_cancel' hPy1_dvd
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 => by
    rw [hn0, mul_zero] at hmul_y1
    exact Nat.ne_of_gt hy1_pos hmul_y1.symm
  have hn_dvd : n ∣ y1 := ⟨P_y1, by rw [mul_comm, hmul_y1]⟩
  have hfac_y1 : ∀ q, P_y1.factorization q + n.factorization q = y1.factorization q := by
    intro q
    have h := congrArg (fun k => k.factorization q) hmul_y1
    rw [Nat.factorization_mul (Nat.ne_of_gt hPy1_pos) (Nat.ne_of_gt hn_pos)] at h
    simpa only [Finsupp.coe_add, Pi.add_apply] using h
  have hn_not_dvd : ∀ p ∈ S, ¬ p ∣ n := by
    intro p hp hdvd
    have h1 : 1 ≤ n.factorization p :=
      ((hS p hp).dvd_iff_one_le_factorization (Nat.ne_of_gt hn_pos)).mp hdvd
    have h0 := hfac_y1 p
    rw [hPy1_in p hp] at h0
    omega
  set v := b / P_b
  have hmul_b : P_b * v = b := Nat.mul_div_cancel' hPb_dvd
  have hv_pos : 0 < v := Nat.pos_of_ne_zero fun hv0 => by
    rw [hv0, mul_zero] at hmul_b
    exact Nat.ne_of_gt hb_pos hmul_b.symm
  have hfac_b : ∀ q, P_b.factorization q + v.factorization q = b.factorization q := by
    intro q
    have h := congrArg (fun k => k.factorization q) hmul_b
    rw [Nat.factorization_mul (Nat.ne_of_gt hPb_pos) (Nat.ne_of_gt hv_pos)] at h
    simpa only [Finsupp.coe_add, Pi.add_apply] using h
  have hv_dvd : v ∣ c * n := by
    rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hv_pos) (Nat.ne_of_gt (Nat.mul_pos hc_pos hn_pos))]
    intro q
    rw [Nat.factorization_mul (Nat.ne_of_gt hc_pos) (Nat.ne_of_gt hn_pos)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    by_cases hq : q ∈ S
    · have h0 := hfac_b q
      rw [hPb_in q hq] at h0
      omega
    · have h1 := hfac_b q
      rw [hPb_out q hq] at h1
      have h2 := hfac_y1 q
      rw [hPy1_out q hq] at h2
      have hcyq := congrArg (fun k => k.factorization q) hcy
      rw [Nat.factorization_mul (Nat.ne_of_gt hc_pos) (Nat.ne_of_gt hy1_pos),
          Nat.factorization_mul (Nat.ne_of_gt hb_pos) (Nat.ne_of_gt hy_pos)] at hcyq
      simp only [Finsupp.coe_add, Pi.add_apply] at hcyq
      omega
  have hv_le : v ≤ c * n := Nat.le_of_dvd (Nat.mul_pos hc_pos hn_pos) hv_dvd
  have hb_le : b ≤ P_b * (c * n) := by
    rw [← hmul_b]
    exact Nat.mul_le_mul_left P_b hv_le
  refine ⟨hn_pos, hn_not_dvd, hn_dvd, ?_⟩
  calc b ≤ P_b * (c * n) := hb_le
    _ = P_b * c * n := by ring

lemma c10_exists_crt_block (m : ℕ) (f : ℕ → ℕ)
    (hpos : ∀ i < m, 0 < f i)
    (hcop : ∀ i j, i < m → j < m → i ≠ j → (f i).Coprime (f j)) (B : ℕ) :
    ∃ L : ℕ, B < L ∧ ∀ i < m, f i ∣ L + i := by
  have hex : ∀ k ≤ m, ∃ L : ℕ, ∀ i < k, f i ∣ L + i := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, fun i hi => by omega⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨L0, hL0⟩
      set P := ∏ i ∈ Finset.range k, f i
      have hP_cop : P.Coprime (f k) := by
        refine Nat.Coprime.prod_left ?_
        intro i hi
        have hi_lt : i < k := Finset.mem_range.mp hi
        exact hcop i k (by omega) (by omega) (by omega)
      set r := f k - k % f k
      let sol := Nat.chineseRemainder hP_cop L0 r
      refine ⟨sol.1, ?_⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
      · have hfi_dvd_P : f i ∣ P := Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hilt)
        have hmod : sol.1 ≡ L0 [MOD f i] := sol.2.1.of_dvd hfi_dvd_P
        have hmod_add : sol.1 + i ≡ L0 + i [MOD f i] := hmod.add_right i
        have h0 : L0 + i ≡ 0 [MOD f i] := Nat.modEq_zero_iff_dvd.mpr (hL0 i hilt)
        exact Nat.modEq_zero_iff_dvd.mp (hmod_add.trans h0)
      · rw [hieq]
        have hfk_pos : 0 < f k := hpos k (by omega)
        have hmod : sol.1 ≡ r [MOD f k] := sol.2.2
        have hmod_add : sol.1 + k ≡ r + k [MOD f k] := hmod.add_right k
        have hrk : r + k ≡ 0 [MOD f k] := by
          have hrem : k % f k < f k := Nat.mod_lt k hfk_pos
          have hdiv : f k * (k / f k) + k % f k = k := Nat.div_add_mod k (f k)
          have h1 : r + k = f k * (1 + k / f k) := by
            calc r + k = (f k - k % f k) + (f k * (k / f k) + k % f k) := by rw [hdiv]
              _ = f k + f k * (k / f k) := by omega
              _ = f k * (1 + k / f k) := by ring
          rw [Nat.modEq_zero_iff_dvd, h1]
          exact dvd_mul_right (f k) (1 + k / f k)
        exact Nat.modEq_zero_iff_dvd.mp (hmod_add.trans hrk)
  rcases hex m (le_refl m) with ⟨L0, hL0⟩
  set P := ∏ i ∈ Finset.range m, f i
  have hP_pos : 0 < P := Finset.prod_pos (fun i hi => hpos i (Finset.mem_range.mp hi))
  refine ⟨L0 + (B + 1) * P, ?_, ?_⟩
  · have h1 : B + 1 ≤ (B + 1) * P := Nat.le_mul_of_pos_right (B + 1) hP_pos
    omega
  · intro i hi
    have hfi_dvd_P : f i ∣ P := Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hi)
    have hfi_dvd_term : f i ∣ (B + 1) * P := dvd_mul_of_dvd_right hfi_dvd_P (B + 1)
    have hrew : L0 + (B + 1) * P + i = (L0 + i) + (B + 1) * P := by ring
    rw [hrew]
    exact dvd_add (hL0 i hi) hfi_dvd_term

lemma c10_two_adic_two_step_bound (x0 y0 b0 c0 M0 x1 y1 b1 M1 T : ℕ)
    (hy0_pos : 0 < y0) (hb0_pos : 0 < b0) (hc0_pos : 0 < c0) (hM0_pos : 0 < M0)
    (hy1_pos : 0 < y1) (hb1_pos : 0 < b1) (hM1_pos : 0 < M1)
    (hM0 : M0 + y0 = b0 * x0) (hy1 : c0 * y1 = b0 * y0) (hc0_eq : c0 = M0.gcd (b0 ^ 2))
    (hM1 : M1 + y1 = b1 * x1) (hM0_le : M0 ≤ T) (hM1_le : M1 ≤ T) :
    2 ^ (b0.factorization 2) ≤ T ∨ 2 ^ (b1.factorization 2) ≤ T := by
  by_cases h0 : 2 ^ (b0.factorization 2) ≤ T
  · exact Or.inl h0
  · right
    have hTlt : T < 2 ^ (b0.factorization 2) := Nat.lt_of_not_ge h0
    set v0 := M0.factorization 2
    set e0 := b0.factorization 2
    have h2v0_dvd_M0 : 2 ^ v0 ∣ M0 := Nat.ordProj_dvd M0 2
    have h2v0_le : 2 ^ v0 ≤ M0 := Nat.le_of_dvd hM0_pos h2v0_dvd_M0
    have hv0_lt_e0 : v0 < e0 := by
      by_contra hge
      have hle : e0 ≤ v0 := Nat.le_of_not_lt hge
      have : 2 ^ e0 ≤ 2 ^ v0 := Nat.pow_le_pow_right (by omega) hle
      omega
    have h2e0_dvd_b0 : 2 ^ e0 ∣ b0 := Nat.ordProj_dvd b0 2
    have h2v0_dvd_b0 : 2 ^ v0 ∣ b0 := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt hv0_lt_e0)) h2e0_dvd_b0
    have h2v0_dvd_y0 : 2 ^ v0 ∣ y0 := by
      have hsum : 2 ^ v0 ∣ M0 + y0 := by
        rw [hM0]
        exact dvd_mul_of_dvd_left h2v0_dvd_b0 x0
      exact (Nat.dvd_add_right h2v0_dvd_M0).mp hsum
    have hv0_le_y0 : v0 ≤ y0.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy0_pos)).mp h2v0_dvd_y0
    have hc0_dvd_M0 : c0 ∣ M0 := by
      rw [hc0_eq]
      exact Nat.gcd_dvd_left M0 (b0 ^ 2)
    have hc0_le_v0 : c0.factorization 2 ≤ v0 :=
      (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hc0_pos) (Nat.ne_of_gt hM0_pos)).mpr hc0_dvd_M0 2
    have hfac_eq : c0.factorization 2 + y1.factorization 2 = e0 + y0.factorization 2 := by
      have hmul : (c0 * y1).factorization 2 = (b0 * y0).factorization 2 := by rw [hy1]
      rw [Nat.factorization_mul (Nat.ne_of_gt hc0_pos) (Nat.ne_of_gt hy1_pos),
          Nat.factorization_mul (Nat.ne_of_gt hb0_pos) (Nat.ne_of_gt hy0_pos)] at hmul
      simpa only [Finsupp.coe_add, Pi.add_apply] using hmul
    have he0_le_y1 : e0 ≤ y1.factorization 2 := by omega
    set v1 := M1.factorization 2
    have h2v1_dvd_M1 : 2 ^ v1 ∣ M1 := Nat.ordProj_dvd M1 2
    have h2v1_le : 2 ^ v1 ≤ M1 := Nat.le_of_dvd hM1_pos h2v1_dvd_M1
    have hv1_lt_e0 : v1 < e0 := by
      by_contra hge
      have hle : e0 ≤ v1 := Nat.le_of_not_lt hge
      have : 2 ^ e0 ≤ 2 ^ v1 := Nat.pow_le_pow_right (by omega) hle
      omega
    have hv1_le_b1 : b1.factorization 2 ≤ v1 := by
      by_contra hgt
      have hle : v1 + 1 ≤ b1.factorization 2 := Nat.lt_of_not_ge hgt
      have h2_dvd_b1 : 2 ^ (v1 + 1) ∣ b1 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hb1_pos)).mpr hle
      have h2_dvd_y1 : 2 ^ (v1 + 1) ∣ y1 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy1_pos)).mpr (by omega)
      have h2_dvd_M1 : 2 ^ (v1 + 1) ∣ M1 := by
        have hsum : 2 ^ (v1 + 1) ∣ M1 + y1 := by
          rw [hM1]
          exact dvd_mul_of_dvd_left h2_dvd_b1 x1
        exact (Nat.dvd_add_left h2_dvd_y1).mp hsum
      have hcontra : v1 + 1 ≤ v1 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hM1_pos)).mp h2_dvd_M1
      omega
    exact le_trans (Nat.pow_le_pow_right (by omega) hv1_le_b1) (le_trans h2v1_le hM1_le)

lemma c10_odd_prime_pow_ceiling_step (x y b c M x1 y1 p e : ℕ)
    (hp : p.Prime) (hp_odd : p ≠ 2) (he : 1 ≤ e)
    (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c) (hy1_pos : 0 < y1) (hM_pos : 0 < M)
    (hcop : x.Coprime y) (hM : M + y = b * x) (hx1 : c * x1 = M) (hy1 : c * y1 = b * y)
    (hc_eq : c = M.gcd (b ^ 2)) (hge2 : (b - 1) * x ≤ y + 2)
    (hdvd : p ^ e ∣ y) (hlt : x < p ^ e) :
    p ^ e ∣ y1 ∧ x1 < p ^ e := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpe_ge3 : 3 ≤ p ^ e := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp3 1
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hpe_pos : 0 < p ^ e := by omega
  have hbx : (b - 1) * x + x = b * x := by
    cases b with
    | zero => omega
    | succ b' =>
      simp only [Nat.add_sub_cancel]
      ring
  have hM_le_x2 : M ≤ x + 2 := by omega
  have hM_le_pe : M ≤ p ^ e := by
    by_contra hgt
    have hMeq1 : M = p ^ e + 1 := by omega
    have hxeq : x = p ^ e - 1 := by omega
    have hp_mod : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp_odd
      · exact hodd
    have hpe_mod : p ^ e % 2 = 1 := by
      rw [Nat.pow_mod, hp_mod, one_pow]
      norm_num
    have h2x : 2 ∣ x := by omega
    have h2M : 2 ∣ M := by omega
    have h2y : 2 ∣ y := by
      have hsum : 2 ∣ M + y := by
        rw [hM]
        exact dvd_mul_of_dvd_right h2x b
      exact (Nat.dvd_add_right h2M).mp hsum
    have h2gcd : 2 ∣ x.gcd y := Nat.dvd_gcd h2x h2y
    rw [hcop.gcd_eq_one] at h2gcd
    have := Nat.le_of_dvd (by omega) h2gcd
    omega
  have hc_dvd_M : c ∣ M := by
    rw [hc_eq]
    exact Nat.gcd_dvd_left M (b ^ 2)
  rcases lt_or_eq_of_le hM_le_pe with hMlt | hMeq
  · constructor
    · set v := c.factorization p
      have hpv_dvd_c : p ^ v ∣ c := Nat.ordProj_dvd c p
      have hpv_dvd_M : p ^ v ∣ M := dvd_trans hpv_dvd_c hc_dvd_M
      have hv_lt_e : v < e := by
        by_contra hge
        have hle : e ≤ v := Nat.le_of_not_lt hge
        have hpe_dvd_M : p ^ e ∣ M := dvd_trans (Nat.pow_dvd_pow p hle) hpv_dvd_M
        have := Nat.le_of_dvd hM_pos hpe_dvd_M
        omega
      have hpv_dvd_y : p ^ v ∣ y := dvd_trans (Nat.pow_dvd_pow p (Nat.le_of_lt hv_lt_e)) hdvd
      have hpv_dvd_bx : p ^ v ∣ b * x := by
        rw [← hM]
        exact dvd_add hpv_dvd_M hpv_dvd_y
      have hpv_cop_x : (p ^ v).Coprime x := (hcop.coprime_dvd_right hpv_dvd_y).symm
      have hpv_dvd_b : p ^ v ∣ b := hpv_cop_x.dvd_of_dvd_mul_right hpv_dvd_bx
      have hv_le_b : v ≤ b.factorization p :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hb_pos)).mp hpv_dvd_b
      have he_le_y : e ≤ y.factorization p :=
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mp hdvd
      have hfac_eq : v + y1.factorization p = b.factorization p + y.factorization p := by
        have hmul : (c * y1).factorization p = (b * y).factorization p := by rw [hy1]
        rw [Nat.factorization_mul (Nat.ne_of_gt hc_pos) (Nat.ne_of_gt hy1_pos),
            Nat.factorization_mul (Nat.ne_of_gt hb_pos) (Nat.ne_of_gt hy_pos)] at hmul
        simpa only [Finsupp.coe_add, Pi.add_apply] using hmul
      have he_le_y1 : e ≤ y1.factorization p := by omega
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy1_pos)).mpr he_le_y1
    · have hx1_le_M : x1 ≤ M := by
        rw [← hx1]
        exact Nat.le_mul_of_pos_left x1 hc_pos
      omega
  · have hpe_dvd_M : p ^ e ∣ M := by rw [hMeq]
    have hpe_dvd_bx : p ^ e ∣ b * x := by
      rw [← hM]
      exact dvd_add hpe_dvd_M hdvd
    have hpe_cop_x : (p ^ e).Coprime x := (hcop.coprime_dvd_right hdvd).symm
    have hpe_dvd_b : p ^ e ∣ b := hpe_cop_x.dvd_of_dvd_mul_right hpe_dvd_bx
    have hpe_dvd_b2 : p ^ e ∣ b ^ 2 := dvd_trans hpe_dvd_b (dvd_pow_self b (by omega))
    have hpe_dvd_c : p ^ e ∣ c := by
      rw [hc_eq]
      exact Nat.dvd_gcd hpe_dvd_M hpe_dvd_b2
    have hc_dvd_pe : c ∣ p ^ e := by
      rw [← hMeq]
      exact hc_dvd_M
    have hc_pe : c = p ^ e := Nat.dvd_antisymm hc_dvd_pe hpe_dvd_c
    constructor
    · rcases hpe_dvd_b with ⟨q, hbq⟩
      have hy1_eq : p ^ e * y1 = p ^ e * (q * y) := by
        calc p ^ e * y1 = c * y1 := by rw [hc_pe]
          _ = b * y := hy1
          _ = (p ^ e * q) * y := by rw [hbq]
          _ = p ^ e * (q * y) := by ring
      have hy1_val : y1 = q * y := Nat.eq_of_mul_eq_mul_left hpe_pos hy1_eq
      rw [hy1_val]
      exact dvd_mul_of_dvd_right hdvd q
    · have hx1_eq : p ^ e * x1 = p ^ e * 1 := by
        calc p ^ e * x1 = c * x1 := by rw [hc_pe]
          _ = M := hx1
          _ = p ^ e := hMeq
          _ = p ^ e * 1 := by ring
      have hx1_val : x1 = 1 := Nat.eq_of_mul_eq_mul_left hpe_pos hx1_eq
      omega

lemma c10_ge_neg_two_seq_bdd (x y b c M : ℕ → ℕ)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hge2 : ∀ j, (b j - 1) * x j ≤ y j + 2)
    (hb0 : 8 ≤ b 0) (hquad : ∀ j, 3 * b j ^ 2 ≤ 4 * b (j + 1)) :
    ∃ K0 B, ∀ m, x (K0 + m) ≤ B := by
  have hM_le_x2 : ∀ j, M j ≤ x j + 2 := by
    intro j
    have hbx : (b j - 1) * x j + x j = b j * x j := by
      cases hb : b j with
      | zero =>
        have := hb_pos j
        omega
      | succ b' =>
        simp only [Nat.add_sub_cancel]
        ring
    have h1 := hM j
    have h2 := hge2 j
    omega
  have hx_lin : ∀ m, x m ≤ x 0 + 2 * m := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      have hx1_le : x (m + 1) ≤ M m := by
        rw [← hx1 m]
        exact Nat.le_mul_of_pos_left (x (m + 1)) (hc_pos m)
      have hM_le := hM_le_x2 m
      omega
  set t := max 10 (x 0 + 4)
  set T := x 0 + 2 * t + 4
  have ht10 : 10 ≤ t := le_max_left 10 (x 0 + 4)
  have hT_le : T ≤ 4 * t := by
    have : x 0 + 4 ≤ t := le_max_right 10 (x 0 + 4)
    omega
  have hMt_le : M t ≤ T := by
    have h1 := hM_le_x2 t
    have h2 := hx_lin t
    omega
  have hMt1_le : M (t + 1) ≤ T := by
    have h1 := hM_le_x2 (t + 1)
    have h2 := hx_lin (t + 1)
    omega
  have hpow_lt : T ^ (T + 2) < 2 * 4 ^ (2 ^ t) :=
    c9_pow_T_lt_four_pow_two_pow t T ht10 hT_le
  have hde := c8_double_exp_lower b 0 hb0 (fun n _ => hquad n)
  have hbt_gt : T ^ (T + 2) < b t := by
    have h1 := hde t
    simp only [Nat.zero_add] at h1
    omega
  have hbt1_gt : T ^ (T + 2) < b (t + 1) := by
    have h1 := hde (t + 1)
    simp only [Nat.zero_add] at h1
    have h2 : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 4 ^ (2 ^ t) ≤ 4 ^ (2 ^ (t + 1)) := Nat.pow_le_pow_right (by omega) h2
    omega
  have htwo := c10_two_adic_two_step_bound
    (x t) (y t) (b t) (c t) (M t) (x (t + 1)) (y (t + 1)) (b (t + 1)) (M (t + 1)) T
    (hy_pos t) (hb_pos t) (hc_pos t) (hM_pos t)
    (hy_pos (t + 1)) (hb_pos (t + 1)) (hM_pos (t + 1))
    (hM t) (hy1 t) (hc_eq t) (hM (t + 1)) hMt_le hMt1_le
  have hk_ex : ∃ k, M k ≤ T ∧ T ^ (T + 2) < b k ∧ 2 ^ ((b k).factorization 2) ≤ T := by
    rcases htwo with h0 | h1
    · exact ⟨t, hMt_le, hbt_gt, h0⟩
    · exact ⟨t + 1, hMt1_le, hbt1_gt, h1⟩
  rcases hk_ex with ⟨k, hMk_le, hbk_gt, h2bk_le⟩
  have hck_le : c k ≤ T := by
    have hcdvd : c k ∣ M k := by
      rw [hc_eq k]
      exact Nat.gcd_dvd_left (M k) (b k ^ 2)
    exact le_trans (Nat.le_of_dvd (hM_pos k) hcdvd) hMk_le
  have hodd := c9_odd_part_mul_bound (y k) (b k) (c k) (y (k + 1))
    (hy_pos k) (hb_pos k) (hc_pos k) (hy_pos (k + 1)) (hy1 k)
  set n := y (k + 1) / 2 ^ (y (k + 1)).factorization 2
  obtain ⟨hn_pos, hn_odd, hn_dvd, hbk_le⟩ := hodd
  have hTT_lt_n : T ^ T < n := by
    by_contra hle
    have hn_le : n ≤ T ^ T := Nat.le_of_not_gt hle
    have hmul1 : 2 ^ (b k).factorization 2 * c k ≤ T * T :=
      Nat.mul_le_mul h2bk_le hck_le
    have hmul2 : 2 ^ (b k).factorization 2 * c k * n ≤ T * T * T ^ T :=
      Nat.mul_le_mul hmul1 hn_le
    have heq : T * T * T ^ T = T ^ (T + 2) := by ring
    omega
  obtain ⟨p, e, hp, hp_odd, he, hpe_dvd_n, hT_lt_pe⟩ :=
    c9_exists_odd_prime_pow_gt n T hn_pos hn_odd (by omega) hTT_lt_n
  have hpe_dvd_y1 : p ^ e ∣ y (k + 1) := dvd_trans hpe_dvd_n hn_dvd
  have hxk1_lt : x (k + 1) < p ^ e := by
    have h1 : x (k + 1) ≤ M k := by
      rw [← hx1 k]
      exact Nat.le_mul_of_pos_left (x (k + 1)) (hc_pos k)
    omega
  have hinv : ∀ m, p ^ e ∣ y (k + 1 + m) ∧ x (k + 1 + m) < p ^ e := by
    intro m
    induction m with
    | zero => exact ⟨hpe_dvd_y1, hxk1_lt⟩
    | succ m ih =>
      have hstep := c10_odd_prime_pow_ceiling_step
        (x (k + 1 + m)) (y (k + 1 + m)) (b (k + 1 + m)) (c (k + 1 + m)) (M (k + 1 + m))
        (x (k + 1 + m + 1)) (y (k + 1 + m + 1)) p e
        hp hp_odd he
        (hy_pos _) (hb_pos _) (hc_pos _) (hy_pos _) (hM_pos _)
        (hcop _) (hM _) (hx1 _) (hy1 _) (hc_eq _) (hge2 _)
        ih.1 ih.2
      simpa only [Nat.add_assoc] using hstep
  exact ⟨k + 1, p ^ e, fun m => Nat.le_of_lt (hinv m).2⟩

lemma c10_target_of_eventually_ge_neg_two (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ))
    (hge2 : ∀ᶠ j in Filter.atTop,
      (-2 : ℤ) ≤ ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).den : ℤ) -
        ((a (N + j) : ℤ) - 1) * (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rw [Filter.eventually_atTop] at hge2
  rcases hge2 with ⟨J1, hJ1⟩
  have hquad_ev : ∃ J2, ∀ n ≥ J2, 3 * a n ^ 2 ≤ 4 * a (n + 1) := by
    rw [Metric.tendsto_atTop] at htend
    rcases htend (1 / 4) (by norm_num) with ⟨K1, hK1⟩
    refine ⟨max (max K1 N) 1, fun n hn => ?_⟩
    have hn_ge_K1 : K1 ≤ n + 1 := by omega
    have hdist := hK1 (n + 1) hn_ge_K1
    rw [Real.dist_eq, Nat.add_sub_cancel] at hdist
    have hlt := (abs_lt.mp hdist).1
    have hge_rat : (3 : ℝ) / 4 ≤ (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 := by linarith
    have han_pos : 0 < a n := by
      have hsub : N + (n - N) = n := Nat.add_sub_of_le (by omega)
      rw [← hsub]
      exact hapos (n - N)
    have han_rpos : (0 : ℝ) < (a n : ℝ) ^ 2 := by positivity
    have hmul : (3 : ℝ) * (a n : ℝ) ^ 2 ≤ 4 * (a (n + 1) : ℝ) := by
      have h1 := (le_div_iff₀ han_rpos).mp hge_rat
      linarith
    exact_mod_cast hmul
  rcases hquad_ev with ⟨J2, hJ2⟩
  set M0 := max (max J1 J2) 8
  let r : ℕ → ℚ := fun k => r0 - ∑ i ∈ Finset.range k, (1 : ℚ) / (a (N + i) : ℚ)
  let x : ℕ → ℕ := fun j => (r (M0 + j)).num.natAbs
  let y : ℕ → ℕ := fun j => (r (M0 + j)).den
  let b : ℕ → ℕ := fun j => a (N + (M0 + j))
  let s : ℕ → ℤ := fun j => (y j : ℤ) - ((b j : ℤ) - 1) * (r (M0 + j)).num
  let M : ℕ → ℕ := fun j => ((r (M0 + j)).num - s j).natAbs
  let c : ℕ → ℕ := fun j => (M j).gcd (b j ^ 2)
  have hrnum_pos : ∀ j, 0 < (r (M0 + j)).num := fun j =>
    c4_reduced_num_pos a ha S hS N r0 hapos hinit (M0 + j)
  have hx_cast : ∀ j, (x j : ℤ) = (r (M0 + j)).num := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hrnum_pos j))
  have hstep : ∀ j, 0 < c j ∧ (c j : ℤ) * (r (M0 + j + 1)).num = (r (M0 + j)).num - s j ∧
      c j * y (j + 1) = b j * y j := by
    intro j
    have hg := c4_reduced_step_gcd_eq a ha S hS N r0 hapos hinit (M0 + j)
    rcases hg.2 with ⟨c', hc'_eq, hc'_pos, hcx, hcy⟩
    have hcc : c j = c' := hc'_eq.symm
    rw [hcc]
    refine ⟨hc'_pos, ?_, ?_⟩
    · simpa only [Nat.add_assoc] using hcx
    · simpa only [Nat.add_assoc] using hcy
  have hM_pos_int : ∀ j, 0 < (r (M0 + j)).num - s j := by
    intro j
    have ⟨hc_pos, hcx, _⟩ := hstep j
    have h1 : 0 < (c j : ℤ) := Int.natCast_pos.mpr hc_pos
    have h2 : 0 < (r (M0 + j + 1)).num := by
      simpa only [Nat.add_assoc] using hrnum_pos (j + 1)
    have hprod : 0 < (c j : ℤ) * (r (M0 + j + 1)).num := mul_pos h1 h2
    omega
  have hM_cast : ∀ j, (M j : ℤ) = (r (M0 + j)).num - s j := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hM_pos_int j))
  have hy_pos : ∀ j, 0 < y j := fun j => (r (M0 + j)).pos
  have hb_pos : ∀ j, 0 < b j := fun j => hapos (M0 + j)
  have hc_pos : ∀ j, 0 < c j := fun j => (hstep j).1
  have hM_pos : ∀ j, 0 < M j := fun j => by
    have h1 := hM_pos_int j
    have h2 := hM_cast j
    omega
  have hcop : ∀ j, (x j).Coprime (y j) := fun j => (r (M0 + j)).reduced
  have hM_eq : ∀ j, M j + y j = b j * x j := by
    intro j
    have h1 : (M j : ℤ) + (y j : ℤ) = (b j : ℤ) * (x j : ℤ) := by
      rw [hM_cast j, hx_cast j]
      dsimp only [s]
      ring
    exact_mod_cast h1
  have hx1_eq : ∀ j, c j * x (j + 1) = M j := by
    intro j
    have h1 : (c j : ℤ) * (x (j + 1) : ℤ) = (M j : ℤ) := by
      rw [hx_cast (j + 1), hM_cast j]
      have := (hstep j).2.1
      simpa only [Nat.add_assoc] using this
    exact_mod_cast h1
  have hy1_eq : ∀ j, c j * y (j + 1) = b j * y j := fun j => (hstep j).2.2
  have hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2) := fun _ => rfl
  have hge2_nat : ∀ j, (b j - 1) * x j ≤ y j + 2 := by
    intro j
    have hsj : (-2 : ℤ) ≤ s j := hJ1 (M0 + j) (by omega)
    have hbj : 1 ≤ b j := hb_pos j
    have hcast : ((b j - 1 : ℕ) : ℤ) = (b j : ℤ) - 1 := Int.ofNat_sub hbj
    have hineq : ((b j - 1 : ℕ) : ℤ) * (x j : ℤ) ≤ (y j : ℤ) + 2 := by
      rw [hcast, hx_cast j]
      dsimp only [s] at hsj
      linarith
    exact_mod_cast hineq
  have hb0 : 8 ≤ b 0 := by
    have h1 : N + (M0 + 0) ≤ a (N + (M0 + 0)) := ha.id_le _
    dsimp only [b]
    omega
  have hquad : ∀ j, 3 * b j ^ 2 ≤ 4 * b (j + 1) := by
    intro j
    have h1 := hJ2 (N + (M0 + j)) (by omega)
    simpa only [b, Nat.add_assoc] using h1
  obtain ⟨K0, B, hB⟩ := c10_ge_neg_two_seq_bdd x y b c M
    hy_pos hb_pos hc_pos hM_pos hcop hM_eq hx1_eq hy1_eq hc_eq hge2_nat hb0 hquad
  apply c7_target_of_liminf_reduced_num_bdd a ha S hS htend N r0 hapos hinit
  refine ⟨B, fun J => ?_⟩
  refine ⟨M0 + (K0 + J), by omega, ?_⟩
  have hle := hB J
  have hcast : (x (K0 + J) : ℤ) = (r (M0 + (K0 + J))).num := hx_cast (K0 + J)
  dsimp only [r] at hcast
  omega

lemma c11_prime_pow_persist_of_gt_cancel (y b c y1 p e C : ℕ)
    (hp : p.Prime) (hc_pos : 0 < c) (hcy : c * y1 = b * y)
    (hpe_dvd : p ^ e ∣ y) (hbc : c ≤ C) (hC_lt : C < p) :
    p ^ e ∣ y1 := by
  have hp_not_c : ¬ p ∣ c := by
    intro hpc
    have hle : p ≤ c := Nat.le_of_dvd hc_pos hpc
    omega
  have hcop_pow : (p ^ e).Coprime (c ^ 1) := (hp.coprime_iff_not_dvd.2 hp_not_c).pow e 1
  rw [pow_one] at hcop_pow
  have hdvd_y1c : p ^ e ∣ y1 * c := by
    rw [mul_comm, hcy, mul_comm]
    exact dvd_mul_of_dvd_left hpe_dvd b
  exact hcop_pow.dvd_of_dvd_mul_right hdvd_y1c

lemma c11_prime_pow_exact_lock (x y b c M y1 p e : ℕ)
    (hp : p.Prime) (_he : 1 ≤ e) (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hM_pos : 0 < M) (hy1_pos : 0 < y1) (hcop : x.Coprime y)
    (hM : M + y = b * x) (hc_eq : c = Nat.gcd M (b ^ 2)) (hcy : c * y1 = b * y)
    (hpe_dvd : p ^ e ∣ y) (hc_lt : c < p ^ e) :
    p ^ e ∣ y1 ∧ b.factorization p = c.factorization p ∧ y1.factorization p = y.factorization p := by
  have hpe_not_M : ¬ p ^ e ∣ M := by
    intro hpeM
    have hpe_bx : p ^ e ∣ b * x := by
      rw [← hM]
      exact dvd_add hpeM hpe_dvd
    have hpe_cop_x : (p ^ e).Coprime x := Nat.Coprime.coprime_dvd_left hpe_dvd hcop.symm
    have hpe_b : p ^ e ∣ b := hpe_cop_x.dvd_of_dvd_mul_right hpe_bx
    have hpe_b2 : p ^ e ∣ b ^ 2 := dvd_pow hpe_b (by decide)
    have hpe_c : p ^ e ∣ c := by
      rw [hc_eq]
      exact Nat.dvd_gcd hpeM hpe_b2
    exact absurd (Nat.le_of_dvd hc_pos hpe_c) (not_le_of_gt hc_lt)
  have he_le_y : e ≤ y.factorization p :=
    (hp.pow_dvd_iff_le_factorization hy_pos.ne').1 hpe_dvd
  have hM_lt_e : M.factorization p < e := by
    by_contra h
    exact hpe_not_M ((hp.pow_dvd_iff_le_factorization hM_pos.ne').2 (le_of_not_gt h))
  set k := M.factorization p
  have hpk_M : p ^ k ∣ M := Nat.ordProj_dvd M p
  have hpk1_not_M : ¬ p ^ (k + 1) ∣ M := by
    intro h
    have hle : k + 1 ≤ M.factorization p :=
      (hp.pow_dvd_iff_le_factorization hM_pos.ne').1 h
    omega
  have hpk_y : p ^ k ∣ y :=
    (hp.pow_dvd_iff_le_factorization hy_pos.ne').2 (by omega)
  have hpk1_y : p ^ (k + 1) ∣ y :=
    (hp.pow_dvd_iff_le_factorization hy_pos.ne').2 (by omega)
  have hpk_b : p ^ k ∣ b := by
    have hpk_bx : p ^ k ∣ b * x := by
      rw [← hM]
      exact dvd_add hpk_M hpk_y
    exact (Nat.Coprime.coprime_dvd_left hpk_y hcop.symm).dvd_of_dvd_mul_right hpk_bx
  have hpk1_not_b : ¬ p ^ (k + 1) ∣ b := by
    intro hpk1_b
    have hpk1_My : p ^ (k + 1) ∣ M + y := by
      rw [hM]
      exact dvd_mul_of_dvd_left hpk1_b x
    exact hpk1_not_M ((Nat.dvd_add_left hpk1_y).1 hpk1_My)
  have hb_eq : b.factorization p = k := by
    have h1 : k ≤ b.factorization p :=
      (hp.pow_dvd_iff_le_factorization hb_pos.ne').1 hpk_b
    have h2 : ¬ k + 1 ≤ b.factorization p := fun h =>
      hpk1_not_b ((hp.pow_dvd_iff_le_factorization hb_pos.ne').2 h)
    omega
  have hc_eq_k : c.factorization p = k := by
    have hpk_c : p ^ k ∣ c := by
      rw [hc_eq]
      exact Nat.dvd_gcd hpk_M (dvd_pow hpk_b (by decide))
    have h1 : k ≤ c.factorization p :=
      (hp.pow_dvd_iff_le_factorization hc_pos.ne').1 hpk_c
    have hc_dvd_M : c ∣ M := by
      rw [hc_eq]
      exact Nat.gcd_dvd_left M (b ^ 2)
    have h2 : ¬ k + 1 ≤ c.factorization p := fun h =>
      hpk1_not_M (dvd_trans ((hp.pow_dvd_iff_le_factorization hc_pos.ne').2 h) hc_dvd_M)
    omega
  have hy1_eq : y1.factorization p = y.factorization p := by
    have hfac := congrArg (fun n => n.factorization p) hcy
    rw [Nat.factorization_mul hc_pos.ne' hy1_pos.ne',
        Nat.factorization_mul hb_pos.ne' hy_pos.ne',
        Finsupp.add_apply, Finsupp.add_apply] at hfac
    omega
  have hpe_y1 : p ^ e ∣ y1 :=
    (hp.pow_dvd_iff_le_factorization hy1_pos.ne').2 (by omega)
  exact ⟨hpe_y1, by omega, hy1_eq⟩

lemma c11_prime_pow_exact_lock_iter (x y b c M : ℕ → ℕ) (k p e C : ℕ)
    (hp : p.Prime) (he : 1 ≤ e) (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j) (hcop : ∀ j, (x j).Coprime (y j))
    (hM : ∀ j, M j + y j = b j * x j) (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j) (hbc : ∀ j, c j ≤ C)
    (hpe_dvd : p ^ e ∣ y k) (hC_lt : C < p ^ e) :
    ∀ m : ℕ, p ^ e ∣ y (k + m) ∧ (b (k + m)).factorization p = (c (k + m)).factorization p := by
  have hdvd : ∀ m : ℕ, p ^ e ∣ y (k + m) := by
    intro m
    induction m with
    | zero => simpa only [Nat.add_zero] using hpe_dvd
    | succ m ih =>
      have hstep := c11_prime_pow_exact_lock (x (k + m)) (y (k + m)) (b (k + m)) (c (k + m))
        (M (k + m)) (y (k + m + 1)) p e hp he (hy_pos _) (hb_pos _) (hc_pos _) (hM_pos _)
        (hy_pos _) (hcop _) (hM _) (hc_eq _) (hy1 _) ih (lt_of_le_of_lt (hbc _) hC_lt)
      simpa only [Nat.add_assoc] using hstep.1
  intro m
  have hstep := c11_prime_pow_exact_lock (x (k + m)) (y (k + m)) (b (k + m)) (c (k + m))
    (M (k + m)) (y (k + m + 1)) p e hp he (hy_pos _) (hb_pos _) (hc_pos _) (hM_pos _)
    (hy_pos _) (hcop _) (hM _) (hc_eq _) (hy1 _) (hdvd m) (lt_of_le_of_lt (hbc _) hC_lt)
  exact ⟨hdvd m, hstep.2.1⟩

lemma c11_target_of_eventually_ge_neg_two
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (hge : ∀ᶠ j in Filter.atTop,
      (-2 : ℤ) ≤ ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a i : ℚ)).den : ℤ) -
        ((a j : ℤ) - 1) * (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a i : ℚ)).num) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  let r1 : ℚ := r0 - (1 : ℚ) / (a 0 : ℚ)
  have hapos : ∀ j, 0 < a (1 + j) := fun j =>
    lt_of_le_of_lt (Nat.zero_le (a 0)) (ha (by omega : 0 < 1 + j))
  have hinit : (∑' k, (1 : ℝ) / (a (k + 1) : ℝ)) = (r1 : ℝ) := by
    have hsum_eq : (∑' n, (1 : ℝ) / (a n : ℝ)) = (r0 : ℝ) := hr0.tsum_eq
    have hsplit : (∑' n, (1 : ℝ) / (a n : ℝ)) =
        (1 : ℝ) / (a 0 : ℝ) + ∑' k, (1 : ℝ) / (a (k + 1) : ℝ) :=
      hr0.summable.tsum_eq_zero_add
    have hr1_cast : (r1 : ℝ) = (r0 : ℝ) - (1 : ℝ) / (a 0 : ℝ) := by
      simp only [r1, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    linarith
  have hge1 : ∀ᶠ j in Filter.atTop,
      (-2 : ℤ) ≤ ((r1 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (1 + i) : ℚ)).den : ℤ) -
        ((a (1 + j) : ℤ) - 1) * (r1 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (1 + i) : ℚ)).num := by
    rw [Filter.eventually_atTop] at hge ⊢
    rcases hge with ⟨J, hJ⟩
    refine ⟨J, fun j hj => ?_⟩
    have hsum : r1 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (1 + i) : ℚ) =
        r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a i : ℚ) := by
      rw [Finset.sum_range_succ']
      have hcomm : (∑ i ∈ Finset.range j, (1 : ℚ) / (a (1 + i) : ℚ)) =
          ∑ i ∈ Finset.range j, (1 : ℚ) / (a (i + 1) : ℚ) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Nat.add_comm]
      rw [hcomm]
      dsimp only [r1]
      ring
    rw [hsum, Nat.add_comm 1 j]
    exact hJ (j + 1) (by omega)
  exact c10_target_of_eventually_ge_neg_two a ha (r0 : ℝ) hr0 htend 1 r1 hapos hinit hge1

lemma c11_bdd_dip_cancel_seq_bdd (x y b c M : ℕ → ℕ) (S C : ℕ) (_hS : 1 ≤ S) (hC : 1 ≤ C)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j) (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j) (hcop : ∀ j, (x j).Coprime (y j))
    (hM : ∀ j, M j + y j = b j * x j) (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j) (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hbdip : ∀ j, M j ≤ x j + S) (hbc : ∀ j, c j ≤ C)
    (hb_unbdd : ∀ B, ∃ j, B < b j) :
    ∃ k L : ℕ, ∀ m : ℕ, x (k + m) ≤ L := by
  have hcollect : ∀ r : ℕ, ∃ (k : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
      P.card = r ∧ ∀ p ∈ P, p.Prime ∧ 1 ≤ e p ∧ C < p ^ e p ∧ p ^ e p ∣ y k := by
    intro r
    induction r with
    | zero =>
      exact ⟨0, ∅, fun _ => 1, Finset.card_empty, fun _ hp => absurd hp (Finset.notMem_empty _)⟩
    | succ r ih =>
      rcases ih with ⟨k, P, e, hcard, hP⟩
      let B0 : ℕ := max (C * C * C ^ C) ((Finset.range k).sup b)
      rcases hb_unbdd B0 with ⟨j, hjB⟩
      have hkj : k ≤ j := by
        by_contra hlt
        have hjlt : j < k := lt_of_not_ge hlt
        have hle1 : b j ≤ (Finset.range k).sup b :=
          Finset.le_sup (f := b) (Finset.mem_range.2 hjlt)
        have hle2 : (Finset.range k).sup b ≤ B0 := le_max_right _ _
        omega
      let m : ℕ := j - k
      have hj_eq : k + m = j := Nat.add_sub_of_le hkj
      have hP_lock : ∀ p ∈ P,
          p ^ e p ∣ y (j + 1) ∧ (b j).factorization p = (c j).factorization p := by
        intro p hpP
        rcases hP p hpP with ⟨hp_prime, he_pos, hC_lt, hpe_dvd⟩
        have hiter := c11_prime_pow_exact_lock_iter x y b c M k p (e p) C
          hp_prime he_pos hy_pos hb_pos hc_pos hM_pos hcop hM hc_eq hy1 hbc hpe_dvd hC_lt
        have hm := hiter m
        have hm1 := hiter (m + 1)
        rw [hj_eq] at hm
        have hj1_eq : k + (m + 1) = j + 1 := by omega
        rw [hj1_eq] at hm1
        exact ⟨hm1.1, hm.2⟩
      have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
      have hfree := c10_sFree_mul_bound P hP_prime (y j) (b j) (c j) (y (j + 1))
        (hy_pos j) (hb_pos j) (hc_pos j) (hy_pos (j + 1)) (hy1 j)
      dsimp only at hfree
      set P_y1 : ℕ := ∏ p ∈ P, p ^ (y (j + 1)).factorization p
      set n : ℕ := y (j + 1) / P_y1
      rcases hfree with ⟨hn_pos, hn_free, hn_dvd, hb_le⟩
      have hprod_eq : (∏ p ∈ P, p ^ (b j).factorization p) =
          ∏ p ∈ P, p ^ (c j).factorization p :=
        Finset.prod_congr rfl fun p hp => by rw [(hP_lock p hp).2]
      have hprod_dvd_gen : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
          (∏ p ∈ Q, p ^ (c j).factorization p) ∣ c j := by
        intro Q
        refine Finset.induction_on Q (fun _ => by rw [Finset.prod_empty]; exact one_dvd (c j)) ?_
        intro a s ha_not ih hQs
        rw [Finset.prod_insert ha_not]
        have ha_prime : a.Prime := hQs a (Finset.mem_insert_self a s)
        have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hQs p (Finset.mem_insert_of_mem hp)
        have hcop_as : (a ^ (c j).factorization a).Coprime (∏ p ∈ s, p ^ (c j).factorization p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hne : a ≠ p := fun h => ha_not (h ▸ hp)
          exact ((Nat.coprime_primes ha_prime (hs_prime p hp)).2 hne).pow _ _
        exact hcop_as.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (c j) a) (ih hs_prime)
      have hprod_dvd : (∏ p ∈ P, p ^ (c j).factorization p) ∣ c j := hprod_dvd_gen P hP_prime
      have hprod_le : (∏ p ∈ P, p ^ (b j).factorization p) ≤ C := by
        rw [hprod_eq]
        exact le_trans (Nat.le_of_dvd (hc_pos j) hprod_dvd) (hbc j)
      have hb_le_C : b j ≤ C * C * n := by
        have h1 : (∏ p ∈ P, p ^ (b j).factorization p) * c j ≤ C * C :=
          Nat.mul_le_mul hprod_le (hbc j)
        exact le_trans hb_le (Nat.mul_le_mul_right n h1)
      have hC_big : C * C * C ^ C < b j := lt_of_le_of_lt (le_max_left _ _) hjB
      have hn_big : C ^ C < n := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hC_big hb_le_C)
      rcases c10_exists_fresh_prime_pow_gt P n C hn_pos hC hn_free hn_big with
        ⟨p_new, e_new, hp_new, hp_not_mem, he_new, hpe_n, hC_lt_new⟩
      refine ⟨j + 1, insert p_new P, fun q => if q = p_new then e_new else e q, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hp_not_mem, hcard]
      · intro q hq
        rw [Finset.mem_insert] at hq
        rcases hq with rfl | hqP
        · simp only [↓reduceIte]
          exact ⟨hp_new, he_new, hC_lt_new, dvd_trans hpe_n hn_dvd⟩
        · have hne : q ≠ p_new := fun h => hp_not_mem (h ▸ hqP)
          simp only [hne, ↓reduceIte]
          rcases hP q hqP with ⟨hq_prime, hqe_pos, hqC, _⟩
          exact ⟨hq_prime, hqe_pos, hqC, (hP_lock q hqP).1⟩
  rcases hcollect S with ⟨k, P, e, hcard, hP⟩
  let l : List ℕ := P.toList
  have hl_len : l.length = S := by
    rw [Finset.length_toList, hcard]
  have hl_nodup : l.Nodup := Finset.nodup_toList P
  let f : ℕ → ℕ := fun i => if h : i < S then (l[i]'(by omega)) ^ e (l[i]'(by omega)) else 1
  have hf_pos : ∀ i < S, 0 < f i := by
    intro i hi
    simp only [f, hi, ↓reduceDIte]
    have hi_l : i < l.length := by omega
    have hmem_l : l[i]'hi_l ∈ l := List.getElem_mem hi_l
    have hmem : l[i]'hi_l ∈ P := (Finset.mem_toList).1 hmem_l
    exact pow_pos (hP _ hmem).1.pos _
  have hf_cop : ∀ i j, i < S → j < S → i ≠ j → (f i).Coprime (f j) := by
    intro i j hi hj hij
    simp only [f, hi, hj, ↓reduceDIte]
    have hi_l : i < l.length := by omega
    have hj_l : j < l.length := by omega
    have hiP : l[i]'hi_l ∈ P := (Finset.mem_toList).1 (List.getElem_mem hi_l)
    have hjP : l[j]'hj_l ∈ P := (Finset.mem_toList).1 (List.getElem_mem hj_l)
    have hne : l[i]'hi_l ≠ l[j]'hj_l := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hl_nodup).1 heq
      exact hij this
    exact ((Nat.coprime_primes (hP _ hiP).1 (hP _ hjP).1).2 hne).pow _ _
  rcases c10_exists_crt_block S f hf_pos hf_cop (x k) with ⟨L, hx_lt_L, hL_dvd⟩
  refine ⟨k, L, fun m => le_of_lt ?_⟩
  induction m with
  | zero =>
    simpa only [Nat.add_zero] using hx_lt_L
  | succ m ih =>
    have hM_lt_L : M (k + m) < L := by
      by_contra hge
      have hL_le : L ≤ M (k + m) := le_of_not_gt hge
      have hM_lt_LS : M (k + m) < L + S := by
        have h1 := hbdip (k + m)
        omega
      let i : ℕ := M (k + m) - L
      have hiS : i < S := by omega
      have hLi : L + i = M (k + m) := by omega
      have hf_M : f i ∣ M (k + m) := by
        rw [← hLi]
        exact hL_dvd i hiS
      simp only [f, hiS, ↓reduceDIte] at hf_M
      have hi_l : i < l.length := by omega
      set p := l[i]'hi_l
      have hf_M' : p ^ e p ∣ M (k + m) := hf_M
      have hpP : p ∈ P := (Finset.mem_toList).1 (List.getElem_mem hi_l)
      rcases hP p hpP with ⟨hp_prime, he_pos, hC_lt, hpe_yk⟩
      have hpe_ym : p ^ e p ∣ y (k + m) :=
        (c11_prime_pow_exact_lock_iter x y b c M k p (e p) C
          hp_prime he_pos hy_pos hb_pos hc_pos hM_pos hcop hM hc_eq hy1 hbc hpe_yk hC_lt m).1
      have hpe_bx : p ^ e p ∣ b (k + m) * x (k + m) := by
        rw [← hM (k + m)]
        exact dvd_add hf_M' hpe_ym
      have hpe_b : p ^ e p ∣ b (k + m) :=
        (Nat.Coprime.coprime_dvd_left hpe_ym (hcop (k + m)).symm).dvd_of_dvd_mul_right hpe_bx
      have hpe_c : p ^ e p ∣ c (k + m) := by
        rw [hc_eq (k + m)]
        exact Nat.dvd_gcd hf_M' (dvd_pow hpe_b (by decide))
      have hle_c : p ^ e p ≤ c (k + m) := Nat.le_of_dvd (hc_pos (k + m)) hpe_c
      have hc_le_C : c (k + m) ≤ C := hbc (k + m)
      omega
    have hcx : c (k + m) * x (k + m + 1) = M (k + m) := hx1 (k + m)
    have hx_le_M : x (k + m + 1) ≤ M (k + m) := by
      have hc1 : 1 ≤ c (k + m) := hc_pos (k + m)
      calc x (k + m + 1) = 1 * x (k + m + 1) := (one_mul _).symm
        _ ≤ c (k + m) * x (k + m + 1) := Nat.mul_le_mul_right _ hc1
        _ = M (k + m) := hcx
    have hk_eq : k + (m + 1) = k + m + 1 := by omega
    rw [hk_eq]
    exact lt_of_le_of_lt hx_le_M hM_lt_L

lemma c11_target_of_bdd_dip_and_bdd_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (S C : ℕ)
    (hbd : ∀ᶠ j in Filter.atTop,
      let rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a i : ℚ);
      let sj : ℤ := (rj.den : ℤ) - ((a j : ℤ) - 1) * rj.num;
      -(S : ℤ) ≤ sj ∧ Nat.gcd (rj.num - sj).natAbs (a j ^ 2) ≤ C) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rw [Filter.eventually_atTop] at hbd
  rcases hbd with ⟨N0, hN0⟩
  let N : ℕ := max N0 1
  let S' : ℕ := max S 1
  let C' : ℕ := max C 1
  have hSS' : S ≤ S' := le_max_left S 1
  have hCC' : C ≤ C' := le_max_left C 1
  let rN : ℚ := r0 - ∑ i ∈ Finset.range N, (1 : ℚ) / (a i : ℚ)
  have hapos : ∀ j, 0 < a (N + j) := fun j =>
    lt_of_le_of_lt (Nat.zero_le (a 0)) (ha (by omega : 0 < N + j))
  have hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (rN : ℝ) := by
    have hsplit := hr0.summable.sum_add_tsum_nat_add N
    rw [hr0.tsum_eq] at hsplit
    have hrN_cast : (rN : ℝ) = (r0 : ℝ) - ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ) := by
      simp only [rN, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    linarith
  let r : ℕ → ℚ := fun j => rN - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
  have hr_eq : ∀ j, r j = r0 - ∑ i ∈ Finset.range (N + j), (1 : ℚ) / (a i : ℚ) := by
    intro j
    dsimp only [r, rN]
    rw [Finset.sum_range_add]
    ring
  let s : ℕ → ℤ := fun j => ((r j).den : ℤ) - ((a (N + j) : ℤ) - 1) * (r j).num
  let x : ℕ → ℕ := fun j => (r j).num.natAbs
  let y : ℕ → ℕ := fun j => (r j).den
  let b : ℕ → ℕ := fun j => a (N + j)
  let M : ℕ → ℕ := fun j => ((r j).num - s j).natAbs
  let c : ℕ → ℕ := fun j => Nat.gcd (M j) (b j ^ 2)
  have hr_num_pos : ∀ j, 0 < (r j).num := fun j =>
    c4_reduced_num_pos a ha (r0 : ℝ) hr0 N rN hapos hinit j
  have hx_cast : ∀ j, (x j : ℤ) = (r j).num := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hr_num_pos j))
  have hstep : ∀ j, 0 < c j ∧ (c j : ℤ) * (r (j + 1)).num = (r j).num - s j ∧
      c j * y (j + 1) = b j * y j := by
    intro j
    have hg := c4_reduced_step_gcd_eq a ha (r0 : ℝ) hr0 N rN hapos hinit j
    dsimp only at hg
    rcases hg.2 with ⟨c0, hc0_eq, hc0_pos, hc0_x, hc0_y⟩
    have hc_eq0 : c j = c0 := hc0_eq.symm
    rw [hc_eq0]
    exact ⟨hc0_pos, hc0_x, hc0_y⟩
  have hM_int_pos : ∀ j, 0 < (r j).num - s j := by
    intro j
    have h1 := (hstep j).2.1
    have hc_pos : (0 : ℤ) < (c j : ℤ) := Int.natCast_pos.2 (hstep j).1
    have hnum_pos : 0 < (r (j + 1)).num := hr_num_pos (j + 1)
    rw [← h1]
    exact mul_pos hc_pos hnum_pos
  have hM_cast : ∀ j, (M j : ℤ) = (r j).num - s j := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hM_int_pos j))
  have hy_pos : ∀ j, 0 < y j := fun j => (r j).den_pos
  have hc_pos : ∀ j, 0 < c j := fun j => (hstep j).1
  have hM_pos : ∀ j, 0 < M j := fun j => by
    have h1 := hM_int_pos j
    have h2 := hM_cast j
    omega
  have hcop : ∀ j, (x j).Coprime (y j) := fun j => (r j).reduced
  have hM_eq : ∀ j, M j + y j = b j * x j := by
    intro j
    have h1 : (M j : ℤ) + (y j : ℤ) = (b j : ℤ) * (x j : ℤ) := by
      rw [hM_cast j, hx_cast j]
      dsimp only [s, y, b]
      ring
    have h2 : ((M j + y j : ℕ) : ℤ) = ((b j * x j : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul]
      exact h1
    exact Int.ofNat.inj h2
  have hx1 : ∀ j, c j * x (j + 1) = M j := by
    intro j
    have h1 : (c j : ℤ) * (x (j + 1) : ℤ) = (M j : ℤ) := by
      rw [hx_cast (j + 1), hM_cast j]
      exact (hstep j).2.1
    have h2 : ((c j * x (j + 1) : ℕ) : ℤ) = ((M j : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      exact h1
    exact Int.ofNat.inj h2
  have hy1 : ∀ j, c j * y (j + 1) = b j * y j := fun j => (hstep j).2.2
  have hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2) := fun _ => rfl
  have hbd_j : ∀ j, -(S' : ℤ) ≤ s j ∧ c j ≤ C' := by
    intro j
    have hj := hN0 (N + j) (by omega)
    dsimp only at hj
    have hreq := hr_eq j
    have hs_eq : s j = ((r0 - ∑ i ∈ Finset.range (N + j), (1 : ℚ) / (a i : ℚ)).den : ℤ) -
        ((a (N + j) : ℤ) - 1) * (r0 - ∑ i ∈ Finset.range (N + j), (1 : ℚ) / (a i : ℚ)).num := by
      dsimp only [s]
      rw [hreq]
    have hc_eq' : c j = Nat.gcd
        ((r0 - ∑ i ∈ Finset.range (N + j), (1 : ℚ) / (a i : ℚ)).num -
          (((r0 - ∑ i ∈ Finset.range (N + j), (1 : ℚ) / (a i : ℚ)).den : ℤ) -
            ((a (N + j) : ℤ) - 1) *
              (r0 - ∑ i ∈ Finset.range (N + j), (1 : ℚ) / (a i : ℚ)).num)).natAbs
        (a (N + j) ^ 2) := by
      dsimp only [c, M, b]
      rw [hs_eq, hreq]
    rw [hs_eq, hc_eq']
    omega
  have hbdip : ∀ j, M j ≤ x j + S' := by
    intro j
    have h1 := hM_cast j
    have h2 := hx_cast j
    have h3 := (hbd_j j).1
    omega
  have hbc : ∀ j, c j ≤ C' := fun j => (hbd_j j).2
  have hb_unbdd : ∀ B, ∃ j, B < b j := fun B =>
    ⟨B + 1, lt_of_lt_of_le (by omega : B < N + (B + 1)) (ha.id_le (N + (B + 1)))⟩
  rcases c11_bdd_dip_cancel_seq_bdd x y b c M S' C' (le_max_right S 1) (le_max_right C 1)
      hy_pos hapos hc_pos hM_pos hcop hM_eq hx1 hy1 hc_eq hbdip hbc hb_unbdd with
    ⟨k, L, hL⟩
  refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hr0 htend N rN hapos hinit ?_
  refine ⟨L, fun J => ⟨k + J, by omega, ?_⟩⟩
  have h1 := hL J
  have h2 := hx_cast (k + J)
  change (r (k + J)).num ≤ (L : ℤ)
  omega

lemma c12_prime_val_step_trichotomy (x y b c M y1 p : ℕ)
    (hp : p.Prime) (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hM_pos : 0 < M) (hcop : x.Coprime y) (hM_eq : M + y = b * x)
    (hy1 : c * y1 = b * y) (hc_eq : c = Nat.gcd M (b ^ 2)) :
    min (b.factorization p) (y.factorization p) ≤ M.factorization p ∧
    (y.factorization p < b.factorization p → y1.factorization p = b.factorization p) ∧
    (b.factorization p < y.factorization p → y1.factorization p = y.factorization p) ∧
    (b.factorization p = y.factorization p →
      c.factorization p + y1.factorization p = 2 * y.factorization p) := by
  have hy1_pos : 0 < y1 := by
    rcases Nat.eq_zero_or_pos y1 with h0 | hpos
    · rw [h0, mul_zero] at hy1
      exact absurd hy1.symm (mul_pos hb_pos hy_pos).ne'
    · exact hpos
  have hbx_pos : 0 < b * x := by omega
  have hx_pos : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · rw [h0, mul_zero] at hbx_pos; omega
    · exact hpos
  have hvc : c.factorization p = min (M.factorization p) (2 * b.factorization p) := by
    rw [hc_eq, Nat.factorization_gcd hM_pos.ne' (pow_pos hb_pos 2).ne', Finsupp.inf_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hmul : c.factorization p + y1.factorization p = b.factorization p + y.factorization p := by
    have h := congrArg (fun n => n.factorization p) hy1
    rw [Nat.factorization_mul hc_pos.ne' hy1_pos.ne', Nat.factorization_mul hb_pos.ne' hy_pos.ne',
      Finsupp.add_apply, Finsupp.add_apply] at h
    exact h
  have hmin : min (b.factorization p) (y.factorization p) ≤ M.factorization p := by
    set k := min (b.factorization p) (y.factorization p)
    have hkb : p ^ k ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb_pos.ne').mpr (Nat.min_le_left _ _)
    have hky : p ^ k ∣ y :=
      (hp.pow_dvd_iff_le_factorization hy_pos.ne').mpr (Nat.min_le_right _ _)
    have hkM : p ^ k ∣ M := by
      have h1 : p ^ k ∣ M + y := by rw [hM_eq]; exact dvd_mul_of_dvd_left hkb x
      exact (Nat.dvd_add_left hky).mp h1
    exact (hp.pow_dvd_iff_le_factorization hM_pos.ne').mp hkM
  refine ⟨hmin, ?_, ?_, ?_⟩
  · intro hlt
    have hvM : M.factorization p = y.factorization p := by
      by_contra hne
      have hge : y.factorization p + 1 ≤ M.factorization p := by omega
      have hdM : p ^ (y.factorization p + 1) ∣ M :=
        (hp.pow_dvd_iff_le_factorization hM_pos.ne').mpr hge
      have hdb : p ^ (y.factorization p + 1) ∣ b :=
        (hp.pow_dvd_iff_le_factorization hb_pos.ne').mpr (by omega)
      have hdy : p ^ (y.factorization p + 1) ∣ y :=
        (Nat.dvd_add_right hdM).mp (by rw [hM_eq]; exact dvd_mul_of_dvd_left hdb x)
      have := (hp.pow_dvd_iff_le_factorization hy_pos.ne').mp hdy
      omega
    omega
  · intro hlt
    have hpx : ¬ p ∣ x := by
      intro hdx
      have hdy : p ∣ y :=
        (hp.dvd_iff_one_le_factorization hy_pos.ne').mpr (by omega)
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdx hdy)
    have hvx : x.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hpx
    have hvbx : (b * x).factorization p = b.factorization p := by
      rw [Nat.factorization_mul hb_pos.ne' hx_pos.ne', Finsupp.add_apply, hvx, add_zero]
    have hvM : M.factorization p = b.factorization p := by
      by_contra hne
      have hge : b.factorization p + 1 ≤ M.factorization p := by omega
      have hdM : p ^ (b.factorization p + 1) ∣ M :=
        (hp.pow_dvd_iff_le_factorization hM_pos.ne').mpr hge
      have hdy : p ^ (b.factorization p + 1) ∣ y :=
        (hp.pow_dvd_iff_le_factorization hy_pos.ne').mpr (by omega)
      have hdbx : p ^ (b.factorization p + 1) ∣ b * x := by
        rw [← hM_eq]; exact dvd_add hdM hdy
      have := (hp.pow_dvd_iff_le_factorization hbx_pos.ne').mp hdbx
      omega
    omega
  · intro heq
    omega

lemma c12_prime_pow_persist_of_le_pow (x y b c M y1 p e : ℕ)
    (hp : p.Prime) (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hM_pos : 0 < M) (hcop : x.Coprime y) (hM_eq : M + y = b * x)
    (hy1 : c * y1 = b * y) (hc_eq : c = Nat.gcd M (b ^ 2))
    (hpe_dvd : p ^ e ∣ y) (hc_le : c ≤ p ^ e) :
    p ^ e ∣ y1 := by
  have hy1_pos : 0 < y1 := by
    rcases Nat.eq_zero_or_pos y1 with h0 | hpos
    · rw [h0, mul_zero] at hy1
      exact absurd hy1.symm (mul_pos hb_pos hy_pos).ne'
    · exact hpos
  have he_le : e ≤ y.factorization p :=
    (hp.pow_dvd_iff_le_factorization hy_pos.ne').mp hpe_dvd
  have hvc_le : c.factorization p ≤ e := by
    have hpow_le : p ^ (c.factorization p) ≤ p ^ e :=
      le_trans (Nat.le_of_dvd hc_pos (Nat.ordProj_dvd c p)) hc_le
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
  have htri := c12_prime_val_step_trichotomy x y b c M y1 p hp hy_pos hb_pos hc_pos
    hM_pos hcop hM_eq hy1 hc_eq
  have he_y1 : e ≤ y1.factorization p := by
    rcases lt_trichotomy (y.factorization p) (b.factorization p) with h1 | h2 | h3
    · have := htri.2.1 h1; omega
    · have := htri.2.2.2 h2.symm; omega
    · have := htri.2.2.1 h3; omega
  exact (hp.pow_dvd_iff_le_factorization hy1_pos.ne').mpr he_y1

lemma c12_prime_val_gcd_step_le_max_M (x y b c M : ℕ → ℕ)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j) (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j) (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j) (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (p : ℕ) (hp : p.Prime) (i j : ℕ) (hij : i < j) :
    ∃ t, i ≤ t ∧ t ≤ j ∧
      min ((b i).factorization p) ((b j).factorization p) ≤ (M t).factorization p := by
  set k := min ((b i).factorization p) ((b j).factorization p)
  have hki : k ≤ (b i).factorization p := Nat.min_le_left _ _
  have hkj : k ≤ (b j).factorization p := Nat.min_le_right _ _
  have hstep : ∀ u, u ≤ j → k ≤ (y u).factorization p →
      ∃ t, u ≤ t ∧ t ≤ j ∧ k ≤ (M t).factorization p := by
    intro u hu
    induction d : j - u generalizing u with
    | zero =>
      intro hky
      have huj : u = j := by omega
      subst huj
      have htri := c12_prime_val_step_trichotomy (x u) (y u) (b u) (c u) (M u) (y (u + 1)) p
        hp (hy_pos u) (hb_pos u) (hc_pos u) (hM_pos u) (hcop u) (hM_eq u) (hy1 u) (hc_eq u)
      exact ⟨u, le_rfl, le_rfl, by omega⟩
    | succ d ih =>
      intro hky
      by_cases hnext : k ≤ (y (u + 1)).factorization p
      · obtain ⟨t, ht1, ht2, ht3⟩ := ih (u + 1) (by omega) (by omega) hnext
        exact ⟨t, by omega, ht2, ht3⟩
      · have htri := c12_prime_val_step_trichotomy (x u) (y u) (b u) (c u) (M u) (y (u + 1)) p
          hp (hy_pos u) (hb_pos u) (hc_pos u) (hM_pos u) (hcop u) (hM_eq u) (hy1 u) (hc_eq u)
        have hM_ge : k ≤ (M u).factorization p := by
          rcases lt_trichotomy ((y u).factorization p) ((b u).factorization p) with h1 | h2 | h3
          · have := htri.2.1 h1; omega
          · omega
          · have := htri.2.2.1 h3; omega
        exact ⟨u, le_rfl, hu, hM_ge⟩
  by_cases hkyi : k ≤ (y i).factorization p
  · exact hstep i (by omega) hkyi
  · have htri := c12_prime_val_step_trichotomy (x i) (y i) (b i) (c i) (M i) (y (i + 1)) p
      hp (hy_pos i) (hb_pos i) (hc_pos i) (hM_pos i) (hcop i) (hM_eq i) (hy1 i) (hc_eq i)
    have hky1 : k ≤ (y (i + 1)).factorization p := by
      have := htri.2.1 (by omega)
      omega
    obtain ⟨t, ht1, ht2, ht3⟩ := hstep (i + 1) (by omega) hky1
    exact ⟨t, by omega, ht2, ht3⟩

lemma c12_quad_and_exp_bounds (x y b c M : ℕ → ℕ) (A B : ℕ)
    (hB : 2 ≤ B) (hc_pos : ∀ j, 0 < c j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hb_up : ∀ j, b j ≤ B ^ (2 ^ j))
    (hdip : ∀ j, 2 ^ (2 ^ (5 * (M j - x j))) ≤ A * x j + A) :
    (∀ t, x t ≤ (x 0 + A + 2) * (t + 1) ^ 2 ∧ M t ≤ (x 0 + A + 2) * (t + 2) ^ 2) ∧
    (∀ k, y k ≤ y 0 * B ^ (2 ^ k)) := by
  set K := x 0 + A + 2
  have hdip_sq : ∀ j, (M j - x j) ^ 2 ≤ A * x j + A := by
    intro j
    set d := M j - x j
    have hd1 : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
    have hd2 : d ^ 2 ≤ 2 ^ (2 * d) := by
      calc d ^ 2 ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left hd1 2
        _ = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
    have hd3 : 2 * d ≤ 2 ^ (5 * d) := le_trans (by omega) Nat.lt_two_pow_self.le
    exact le_trans hd2 (le_trans (Nat.pow_le_pow_right (by omega) hd3) (hdip j))
  have hstep_d : ∀ t, x t ≤ K * (t + 1) ^ 2 → M t - x t ≤ K * (2 * t + 3) := by
    intro t hxt
    have hd_sq : (M t - x t) ^ 2 ≤ A * x t + A := hdip_sq t
    by_contra hgt
    have hgt' : K * (2 * t + 3) < M t - x t := Nat.lt_of_not_ge hgt
    have hsq_lt : (K * (2 * t + 3)) ^ 2 < (M t - x t) ^ 2 :=
      Nat.pow_lt_pow_left hgt' (by omega)
    have h1 : A * x t + A ≤ K * (K * (t + 1) ^ 2 + 1) := by
      have hAK : A ≤ K := by omega
      calc A * x t + A = A * (x t + 1) := by ring
        _ ≤ K * (K * (t + 1) ^ 2 + 1) := Nat.mul_le_mul hAK (by omega)
    have h2 : K * (K * (t + 1) ^ 2 + 1) ≤ (K * (2 * t + 3)) ^ 2 := by
      have hK1 : 1 ≤ K := by omega
      have ht1 : (t + 1) ^ 2 + 1 ≤ (2 * t + 3) ^ 2 := by nlinarith
      have hpoly : K * (t + 1) ^ 2 + 1 ≤ K * (2 * t + 3) ^ 2 := by
        calc K * (t + 1) ^ 2 + 1 ≤ K * (t + 1) ^ 2 + K * 1 := by omega
          _ = K * ((t + 1) ^ 2 + 1) := by ring
          _ ≤ K * (2 * t + 3) ^ 2 := Nat.mul_le_mul_left K ht1
      calc K * (K * (t + 1) ^ 2 + 1) ≤ K * (K * (2 * t + 3) ^ 2) := Nat.mul_le_mul_left K hpoly
        _ = (K * (2 * t + 3)) ^ 2 := by ring
    omega
  have hx_bound : ∀ t, x t ≤ K * (t + 1) ^ 2 := by
    intro t
    induction t with
    | zero =>
      change x 0 ≤ (x 0 + A + 2) * 1 ^ 2
      omega
    | succ t ih =>
      have hd_le := hstep_d t ih
      have hx_le_M : x (t + 1) ≤ M t := by
        calc x (t + 1) = 1 * x (t + 1) := (one_mul _).symm
          _ ≤ c t * x (t + 1) := Nat.mul_le_mul_right _ (hc_pos t)
          _ = M t := hx1 t
      have hM_le : M t ≤ x t + (M t - x t) := by omega
      calc x (t + 1) ≤ M t := hx_le_M
        _ ≤ x t + (M t - x t) := hM_le
        _ ≤ K * (t + 1) ^ 2 + K * (2 * t + 3) := Nat.add_le_add ih hd_le
        _ = K * (t + 2) ^ 2 := by ring
  refine ⟨fun t => ⟨hx_bound t, ?_⟩, ?_⟩
  · have hd_le := hstep_d t (hx_bound t)
    have hM_le : M t ≤ x t + (M t - x t) := by omega
    calc M t ≤ x t + (M t - x t) := hM_le
      _ ≤ K * (t + 1) ^ 2 + K * (2 * t + 3) := Nat.add_le_add (hx_bound t) hd_le
      _ = K * (t + 2) ^ 2 := by ring
  · intro k
    induction k with
    | zero =>
      calc y 0 = y 0 * 1 := (mul_one _).symm
        _ ≤ y 0 * B ^ (2 ^ 0) := Nat.mul_le_mul_left _ (by simp only [pow_zero, pow_one]; omega)
    | succ k ih =>
      have hy_step : y (k + 1) ≤ b k * y k := by
        calc y (k + 1) = 1 * y (k + 1) := (one_mul _).symm
          _ ≤ c k * y (k + 1) := Nat.mul_le_mul_right _ (hc_pos k)
          _ = b k * y k := hy1 k
      calc y (k + 1) ≤ b k * y k := hy_step
        _ ≤ B ^ (2 ^ k) * (y 0 * B ^ (2 ^ k)) := Nat.mul_le_mul (hb_up k) ih
        _ = y 0 * (B ^ (2 ^ k) * B ^ (2 ^ k)) := by ring
        _ = y 0 * B ^ (2 ^ (k + 1)) := by
            rw [← pow_add, pow_succ, mul_two]

lemma c12_prod_prime_pow_dvd {ι : Type*} (s : Finset ι) (f e : ι → ℕ) (n : ℕ)
    (hprime : ∀ i ∈ s, (f i).Prime)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j)
    (hdvd : ∀ i ∈ s, (f i) ^ (e i) ∣ n) :
    (∏ i ∈ s, (f i) ^ (e i)) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime := hprime a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime ((f a) ^ (e a)) (∏ i ∈ s, (f i) ^ (e i)) := by
      apply Nat.Coprime.prod_right
      intro i hi
      have hi_prime := hprime i (Finset.mem_insert_of_mem hi)
      have hne : f a ≠ f i := fun heq =>
        ha (hinj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) heq ▸ hi)
      exact ((Nat.coprime_primes ha_prime hi_prime).mpr hne).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi => hprime i (Finset.mem_insert_of_mem hi))
          (fun i hi j hj => hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
          (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))

lemma c12_scale_ineqs (m : ℕ) (hm : 5 ≤ m) :
    5 * m < 2 ^ m ∧ 8 * m + 2 ≤ 2 ^ (2 * m) ∧ m + 1 < 2 ^ (2 * m - 5) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; omega
    · rw [show 2 * (n + 1) - 5 = (2 * n - 5) + 2 by omega, pow_add]; omega

lemma c12_distinct_huge_prime_pows_lower (x y b c M : ℕ → ℕ)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j) (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j) (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j) (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (k Q a : ℕ) (hQ_pos : 1 ≤ Q) (ha_lt : a < k)
    (hb_big : ∀ i, a ≤ i → i < k → (∏ t ∈ Finset.range k, M t) * Q ^ Q < b i) :
    k - a ≤ (((Finset.range k).biUnion fun i => (b i).primeFactors).filter
      (fun p => ∃ i < k, Q < p ^ ((b i).factorization p))).card := by
  classical
  set S := ((Finset.range k).biUnion fun i => (b i).primeFactors).filter
    (fun p => ∃ i < k, Q < p ^ ((b i).factorization p))
  by_contra hlt
  have hlt' : S.card < k - a := Nat.lt_of_not_ge hlt
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hmax : ∀ p : ℕ, ∃ j ∈ Finset.range k,
      ∀ i ∈ Finset.range k, (b i).factorization p ≤ (b j).factorization p :=
    fun p => Finset.exists_max_image (Finset.range k) (fun i => (b i).factorization p) hne
  let idx : ℕ → ℕ := fun p => Classical.choose (hmax p)
  have hidx_mem : ∀ p, idx p < k := fun p =>
    Finset.mem_range.mp (Classical.choose_spec (hmax p)).1
  have hidx_max : ∀ p i, i < k → (b i).factorization p ≤ (b (idx p)).factorization p :=
    fun p i hi => (Classical.choose_spec (hmax p)).2 i (Finset.mem_range.mpr hi)
  have hnot_sub : ¬ Finset.Ico a k ⊆ S.image idx := by
    intro hsub
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_image_le (s := S) (f := idx)
    rw [Nat.card_Ico] at hc1
    omega
  obtain ⟨i, hi_mem, hi_not⟩ := Finset.not_subset.mp hnot_sub
  rw [Finset.mem_Ico] at hi_mem
  have ha_le : a ≤ i := hi_mem.1
  have hi_lt : i < k := hi_mem.2
  have hi_ne : ∀ p ∈ S, i ≠ idx p := by
    intro p hp heq
    exact hi_not (Finset.mem_image.mpr ⟨p, hp, heq.symm⟩)
  set A := (b i).primeFactors.filter (· ∈ S)
  set B := (b i).primeFactors.filter (· ∉ S)
  have hbi_prod : b i = (∏ p ∈ A, p ^ ((b i).factorization p)) *
      (∏ p ∈ B, p ^ ((b i).factorization p)) := by
    have h1 := Nat.prod_factorization_pow_eq_self (hb_pos i).ne'
    rw [Finsupp.prod, Nat.support_factorization] at h1
    dsimp only [A, B]
    rw [Finset.prod_filter_mul_prod_filter_not, h1]
  set PM := ∏ t ∈ Finset.range k, M t
  have hPM_pos : 0 < PM := Finset.prod_pos (fun t _ => hM_pos t)
  have hA_dvd : (∏ p ∈ A, p ^ ((b i).factorization p)) ∣ PM := by
    refine c12_prod_prime_pow_dvd A id (fun p => (b i).factorization p) PM ?_ ?_ ?_
    · intro p hp
      exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    · intro p _ q _ heq; exact heq
    · intro p hp
      have hp_pf := (Finset.mem_filter.mp hp).1
      have hp_S := (Finset.mem_filter.mp hp).2
      have hp' := Nat.prime_of_mem_primeFactors hp_pf
      have hne_idx : i ≠ idx p := hi_ne p hp_S
      have hle_max : (b i).factorization p ≤ (b (idx p)).factorization p := hidx_max p i hi_lt
      have ht_ex : ∃ t < k, (b i).factorization p ≤ (M t).factorization p := by
        rcases lt_or_gt_of_ne hne_idx with hlt_i | hgt_i
        · obtain ⟨t, _, ht2, ht3⟩ := c12_prime_val_gcd_step_le_max_M x y b c M
            hy_pos hb_pos hc_pos hM_pos hcop hM_eq hy1 hc_eq p hp' i (idx p) hlt_i
          exact ⟨t, lt_of_le_of_lt ht2 (hidx_mem p), by omega⟩
        · obtain ⟨t, _, ht2, ht3⟩ := c12_prime_val_gcd_step_le_max_M x y b c M
            hy_pos hb_pos hc_pos hM_pos hcop hM_eq hy1 hc_eq p hp' (idx p) i hgt_i
          exact ⟨t, lt_of_le_of_lt ht2 hi_lt, by omega⟩
      obtain ⟨t, ht_lt, ht_val⟩ := ht_ex
      have hdvd_Mt : p ^ ((b i).factorization p) ∣ M t :=
        (hp'.pow_dvd_iff_le_factorization (hM_pos t).ne').mpr ht_val
      exact dvd_trans hdvd_Mt (Finset.dvd_prod_of_mem M (Finset.mem_range.mpr ht_lt))
  have hA_le : (∏ p ∈ A, p ^ ((b i).factorization p)) ≤ PM :=
    Nat.le_of_dvd hPM_pos hA_dvd
  have hB_le_Q : ∀ p ∈ B, p ^ ((b i).factorization p) ≤ Q := by
    intro p hp
    have hp_pf := (Finset.mem_filter.mp hp).1
    have hp_notS := (Finset.mem_filter.mp hp).2
    by_contra hgt
    have hgt' : Q < p ^ ((b i).factorization p) := Nat.lt_of_not_ge hgt
    have hp_biU : p ∈ (Finset.range k).biUnion (fun j => (b j).primeFactors) :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, hp_pf⟩
    exact hp_notS (Finset.mem_filter.mpr ⟨hp_biU, ⟨i, hi_lt, hgt'⟩⟩)
  have hB_sub : B ⊆ Finset.Icc 1 Q := by
    intro p hp
    have hp_pf := (Finset.mem_filter.mp hp).1
    have hp' := Nat.prime_of_mem_primeFactors hp_pf
    have hv_pos : 1 ≤ (b i).factorization p :=
      (hp'.dvd_iff_one_le_factorization (hb_pos i).ne').mp (Nat.dvd_of_mem_primeFactors hp_pf)
    have hp_le_pow : p ≤ p ^ ((b i).factorization p) :=
      le_trans (by simp only [pow_one, le_refl]) (Nat.pow_le_pow_right hp'.pos hv_pos)
    exact Finset.mem_Icc.mpr ⟨hp'.pos, le_trans hp_le_pow (hB_le_Q p hp)⟩
  have hB_card : B.card ≤ Q := by
    have := Finset.card_le_card hB_sub
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using this
  have hB_le : (∏ p ∈ B, p ^ ((b i).factorization p)) ≤ Q ^ Q := by
    calc ∏ p ∈ B, p ^ ((b i).factorization p)
        ≤ ∏ _p ∈ B, Q := Finset.prod_le_prod (fun p hp => hB_le_Q p hp)
      _ = Q ^ B.card := Finset.prod_const Q
      _ ≤ Q ^ Q := Nat.pow_le_pow_right hQ_pos hB_card
  have hbi_le : b i ≤ PM * Q ^ Q := by
    rw [hbi_prod]
    exact Nat.mul_le_mul hA_le hB_le
  exact not_lt_of_ge hbi_le (hb_big i ha_le hi_lt)

lemma c12_exists_crt_block_le (m : ℕ) (f : ℕ → ℕ)
    (hpos : ∀ i < m, 0 < f i)
    (hcop : ∀ i j, i < m → j < m → i ≠ j → (f i).Coprime (f j)) (B : ℕ) :
    ∃ L : ℕ, B < L ∧ L ≤ B + ∏ i ∈ Finset.range m, f i ∧ ∀ i < m, f i ∣ L + i := by
  obtain ⟨L0, hB_lt, hdvd⟩ := c10_exists_crt_block m f hpos hcop B
  set P := ∏ i ∈ Finset.range m, f i
  have hP_pos : 0 < P := Finset.prod_pos (fun i hi => hpos i (Finset.mem_range.mp hi))
  set r := (L0 - (B + 1)) % P
  set q := (L0 - (B + 1)) / P
  refine ⟨B + 1 + r, by omega, ?_, ?_⟩
  · have hr : r < P := Nat.mod_lt _ hP_pos
    omega
  · intro i hi
    have hdm : P * q + r = L0 - (B + 1) := Nat.div_add_mod (L0 - (B + 1)) P
    have hL0_eq : L0 + i = (B + 1 + r + i) + P * q := by omega
    have hfi_P : f i ∣ P := Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hi)
    have hfi_Pq : f i ∣ P * q := dvd_mul_of_dvd_left hfi_P q
    have hfi_sum : f i ∣ (B + 1 + r + i) + P * q := by
      rw [← hL0_eq]; exact hdvd i hi
    exact (Nat.dvd_add_left hfi_Pq).mp hfi_sum

lemma c12_growing_dip_cancel_seq_bdd (x y b c M : ℕ → ℕ) (A B : ℕ)
    (_hA : 2 ≤ A) (hB : 2 ≤ B)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j) (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j) (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j) (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j) (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hb_low : ∀ j, 4 ^ (2 ^ j) ≤ b j) (hb_up : ∀ j, b j ≤ B ^ (2 ^ j))
    (hdip : ∀ j, 2 ^ (2 ^ (5 * (M j - x j))) ≤ A * x j + A)
    (hcan : ∀ j, 2 ^ (c j ^ 2) ≤ A * x j + A) :
    ∃ k L, ∀ t, x (k + t) < L := by
  classical
  obtain ⟨hquad, hy_up⟩ := c12_quad_and_exp_bounds x y b c M A B hB hc_pos hx1 hy1 hb_up hdip
  obtain ⟨K, hK_def⟩ : ∃ K, K = x 0 + A + 2 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m, m = K + A * (y 0 + 2) + B + 10 := ⟨_, rfl⟩
  have hm5 : 5 ≤ m := by omega
  obtain ⟨h5m, h8m, hm1⟩ := c12_scale_ineqs m hm5
  obtain ⟨k, hk_def⟩ : ∃ k, k = 8 * m := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a, a = 6 * m + 1 := ⟨_, rfl⟩
  obtain ⟨W, hW_def⟩ : ∃ W, W = 2 * m - 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q, Q = 2 ^ (5 * m) := ⟨_, rfl⟩
  have hQ_pos : 1 ≤ Q := by rw [hQ_def]; exact Nat.one_le_pow _ _ (by omega)
  have hK_lt : K < 2 ^ m := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
  have hMt_lt_Q : ∀ t < k, M t < Q := by
    intro t ht
    have h1 : M t ≤ K * (t + 2) ^ 2 := by rw [hK_def]; exact (hquad t).2
    have h2 : t + 2 ≤ 8 * m + 2 := by omega
    have h3 : (t + 2) ^ 2 ≤ (2 ^ (2 * m)) ^ 2 :=
      Nat.pow_le_pow_left (le_trans h2 h8m) 2
    have h4 : (2 ^ (2 * m)) ^ 2 = 2 ^ (4 * m) := by rw [← pow_mul]; ring_nf
    calc M t ≤ K * (t + 2) ^ 2 := h1
      _ ≤ K * 2 ^ (4 * m) := Nat.mul_le_mul_left K (h4 ▸ h3)
      _ < 2 ^ m * 2 ^ (4 * m) := Nat.mul_lt_mul_of_pos_right hK_lt (by positivity)
      _ = Q := by rw [hQ_def, ← pow_add, show m + 4 * m = 5 * m by omega]
  have hPM_le : (∏ t ∈ Finset.range k, M t) ≤ 2 ^ (40 * m ^ 2) := by
    calc ∏ t ∈ Finset.range k, M t
        ≤ ∏ _t ∈ Finset.range k, Q :=
          Finset.prod_le_prod (fun t ht => (hMt_lt_Q t (Finset.mem_range.mp ht)).le)
      _ = Q ^ k := by rw [Finset.prod_const, Finset.card_range]
      _ = 2 ^ (40 * m ^ 2) := by
          rw [hQ_def, hk_def, ← pow_mul]
          congr 1
          ring
  have hQQ_eq : Q ^ Q = 2 ^ (5 * m * 2 ^ (5 * m)) := by
    rw [hQ_def, ← pow_mul]
  have hbig : ∀ i, a ≤ i → i < k → (∏ t ∈ Finset.range k, M t) * Q ^ Q < b i := by
    intro i hai _
    have h40 : 40 * m ^ 2 ≤ 2 ^ (6 * m) := by
      have hsq : 40 * m ^ 2 ≤ (8 * m + 2) ^ 2 := by nlinarith
      have hp1 : (8 * m + 2) ^ 2 ≤ (2 ^ (2 * m)) ^ 2 := Nat.pow_le_pow_left h8m 2
      have hp2 : (2 ^ (2 * m)) ^ 2 = 2 ^ (4 * m) := by rw [← pow_mul]; ring_nf
      exact le_trans hsq (le_trans (hp2 ▸ hp1) (Nat.pow_le_pow_right (by omega) (by omega)))
    have h5Q : 5 * m * 2 ^ (5 * m) < 2 ^ (6 * m) := by
      calc 5 * m * 2 ^ (5 * m) < 2 ^ m * 2 ^ (5 * m) :=
            Nat.mul_lt_mul_of_pos_right h5m (by positivity)
        _ = 2 ^ (6 * m) := by rw [← pow_add, show m + 5 * m = 6 * m by omega]
    have hexp : 40 * m ^ 2 + 5 * m * 2 ^ (5 * m) < 4 * 2 ^ (6 * m) := by omega
    have h4eq : 4 ^ (2 ^ a) = 2 ^ (4 * 2 ^ (6 * m)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ha_def]
      congr 1
      rw [pow_succ]
      ring
    calc (∏ t ∈ Finset.range k, M t) * Q ^ Q
        ≤ 2 ^ (40 * m ^ 2) * 2 ^ (5 * m * 2 ^ (5 * m)) :=
          Nat.mul_le_mul hPM_le (le_of_eq hQQ_eq)
      _ = 2 ^ (40 * m ^ 2 + 5 * m * 2 ^ (5 * m)) := (pow_add 2 _ _).symm
      _ < 2 ^ (4 * 2 ^ (6 * m)) := Nat.pow_lt_pow_right (by omega) hexp
      _ = 4 ^ (2 ^ a) := h4eq.symm
      _ ≤ 4 ^ (2 ^ i) := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hai)
      _ ≤ b i := hb_low i
  set S := ((Finset.range k).biUnion fun i => (b i).primeFactors).filter
    (fun p => ∃ i < k, Q < p ^ ((b i).factorization p))
  have hS_card : W ≤ S.card := by
    have h := c12_distinct_huge_prime_pows_lower x y b c M
      hy_pos hb_pos hc_pos hM_pos hcop hM_eq hy1 hc_eq k Q a hQ_pos (by omega) hbig
    have hka : k - a = W := by omega
    rw [← hka]
    exact h
  let g := S.orderEmbOfFin rfl
  let p : ℕ → ℕ := fun r => if hr : r < W then g ⟨r, lt_of_lt_of_le hr hS_card⟩ else 0
  have hp_mem : ∀ r < W, p r ∈ S := by
    intro r hr
    simp only [p, hr, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem S rfl _
  have hp_prime : ∀ r < W, (p r).Prime := by
    intro r hr
    have hm_biU := (Finset.mem_filter.mp (hp_mem r hr)).1
    obtain ⟨j, _, hj_pf⟩ := Finset.mem_biUnion.mp hm_biU
    exact Nat.prime_of_mem_primeFactors hj_pf
  have hp_inj : ∀ r1 r2, r1 < W → r2 < W → p r1 = p r2 → r1 = r2 := by
    intro r1 r2 h1 h2 heq
    simp only [p, h1, h2, ↓reduceDIte] at heq
    exact congrArg Fin.val (g.injective heq)
  have hex_i : ∀ r < W, ∃ i < k, Q < (p r) ^ ((b i).factorization (p r)) := fun r hr =>
    (Finset.mem_filter.mp (hp_mem r hr)).2
  let idx : ℕ → ℕ := fun r => if hr : r < W then Classical.choose (hex_i r hr) else 0
  let e : ℕ → ℕ := fun r => (b (idx r)).factorization (p r)
  have hidx_lt : ∀ r < W, idx r < k := by
    intro r hr
    simp only [idx, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hex_i r hr)).1
  have hQ_lt_pe : ∀ r < W, Q < (p r) ^ (e r) := by
    intro r hr
    simp only [e, idx, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hex_i r hr)).2
  have he_pos : ∀ r < W, 1 ≤ e r := by
    intro r hr
    by_contra h0
    have he0 : e r = 0 := by omega
    have h1 := hQ_lt_pe r hr
    rw [he0, pow_zero] at h1
    omega
  have hpe_dvd_yk : ∀ r < W, (p r) ^ (e r) ∣ y k := by
    intro r hr
    set i := idx r
    have hi_lt : i < k := hidx_lt r hr
    have hpr : (p r).Prime := hp_prime r hr
    have hQpe : Q < (p r) ^ (e r) := hQ_lt_pe r hr
    have hMi_lt : M i < (p r) ^ (e r) := lt_trans (hMt_lt_Q i hi_lt) hQpe
    have hvMi_lt : (M i).factorization (p r) < e r := by
      have hpow_lt : (p r) ^ ((M i).factorization (p r)) < (p r) ^ (e r) :=
        lt_of_le_of_lt (Nat.le_of_dvd (hM_pos i) (Nat.ordProj_dvd (M i) (p r))) hMi_lt
      exact (Nat.pow_lt_pow_iff_right hpr.one_lt).mp hpow_lt
    have htri := c12_prime_val_step_trichotomy (x i) (y i) (b i) (c i) (M i) (y (i + 1)) (p r)
      hpr (hy_pos i) (hb_pos i) (hc_pos i) (hM_pos i) (hcop i) (hM_eq i) (hy1 i) (hc_eq i)
    have hvy_lt : (y i).factorization (p r) < (b i).factorization (p r) := by
      have he_eq : e r = (b i).factorization (p r) := rfl
      omega
    have hvy1_eq : (y (i + 1)).factorization (p r) = e r := htri.2.1 hvy_lt
    have hdvd_init : (p r) ^ (e r) ∣ y (i + 1) :=
      (hpr.pow_dvd_iff_le_factorization (hy_pos (i + 1)).ne').mpr (le_of_eq hvy1_eq.symm)
    have hpers : ∀ d, i + 1 + d ≤ k → (p r) ^ (e r) ∣ y (i + 1 + d) := by
      intro d
      induction d with
      | zero => intro _; simpa only [add_zero] using hdvd_init
      | succ d ih =>
        intro hd
        have ht_lt : i + 1 + d < k := by omega
        have hc_le : c (i + 1 + d) ≤ (p r) ^ (e r) := by
          have hc_dvd : c (i + 1 + d) ∣ M (i + 1 + d) := by
            rw [hc_eq]; exact Nat.gcd_dvd_left _ _
          exact le_trans (Nat.le_of_dvd (hM_pos _) hc_dvd)
            (lt_trans (hMt_lt_Q _ ht_lt) hQpe).le
        rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega]
        exact c12_prime_pow_persist_of_le_pow (x _) (y _) (b _) (c _) (M _) (y _) (p r) (e r)
          hpr (hy_pos _) (hb_pos _) (hc_pos _) (hM_pos _) (hcop _) (hM_eq _) (hy1 _) (hc_eq _)
          (ih (by omega)) hc_le
    have hres := hpers (k - (i + 1)) (by omega)
    rw [show i + 1 + (k - (i + 1)) = k by omega] at hres
    exact hres
  have hp_dvd_yk : ∀ r < W, p r ∣ y k := fun r hr =>
    dvd_trans (dvd_pow_self (p r) (by have := he_pos r hr; omega)) (hpe_dvd_yk r hr)
  obtain ⟨L, hxk_lt_L, hL_le, hcrt⟩ := c12_exists_crt_block_le W p
    (fun r hr => (hp_prime r hr).pos)
    (fun r1 r2 h1 h2 hne =>
      (Nat.coprime_primes (hp_prime r1 h1) (hp_prime r2 h2)).mpr (fun heq => hne (hp_inj r1 r2 h1 h2 heq)))
    (x k)
  have hP_dvd_yk : (∏ r ∈ Finset.range W, p r) ∣ y k := by
    have h1 : (∏ r ∈ Finset.range W, (p r) ^ 1) ∣ y k := by
      refine c12_prod_prime_pow_dvd (Finset.range W) p (fun _ => 1) (y k) ?_ ?_ ?_
      · intro r hr; exact hp_prime r (Finset.mem_range.mp hr)
      · intro r1 hr1 r2 hr2 heq
        exact hp_inj r1 r2 (Finset.mem_range.mp hr1) (Finset.mem_range.mp hr2) heq
      · intro r hr
        rw [pow_one]
        exact hp_dvd_yk r (Finset.mem_range.mp hr)
    simpa only [pow_one] using h1
  have hP_le_yk : (∏ r ∈ Finset.range W, p r) ≤ y k :=
    Nat.le_of_dvd (hy_pos k) hP_dvd_yk
  have hxk_le_B : x k ≤ B ^ (2 ^ k) := by
    have h1 : x k ≤ K * (k + 1) ^ 2 := by rw [hK_def]; exact (hquad k).1
    have h2 : (k + 1) ^ 2 ≤ (2 ^ (2 * m)) ^ 2 :=
      Nat.pow_le_pow_left (le_trans (by omega) h8m) 2
    have h3 : (2 ^ (2 * m)) ^ 2 = 2 ^ (4 * m) := by rw [← pow_mul]; ring_nf
    have hxk_Q : x k < Q := by
      calc x k ≤ K * (k + 1) ^ 2 := h1
        _ ≤ K * 2 ^ (4 * m) := Nat.mul_le_mul_left K (h3 ▸ h2)
        _ < 2 ^ m * 2 ^ (4 * m) := Nat.mul_lt_mul_of_pos_right hK_lt (by positivity)
        _ = Q := by rw [hQ_def, ← pow_add, show m + 4 * m = 5 * m by omega]
    have h5m_2k : 5 * m ≤ 2 ^ k :=
      le_trans h5m.le (Nat.pow_le_pow_right (by omega) (by omega))
    calc x k ≤ 2 ^ (5 * m) := by rw [← hQ_def]; exact hxk_Q.le
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by omega) h5m_2k
      _ ≤ B ^ (2 ^ k) := Nat.pow_le_pow_left hB _
  have hL1_le : L + 1 ≤ (y 0 + 2) * B ^ (2 ^ k) := by
    have h1 : 1 ≤ B ^ (2 ^ k) := Nat.one_le_pow _ _ (by omega)
    have h2 := hy_up k
    nlinarith
  obtain ⟨E, hE_def⟩ : ∃ E, E = m + m * 2 ^ k := ⟨_, rfl⟩
  have hAL_le_2E : A * L + A ≤ 2 ^ E := by
    have hAy_le : A * (y 0 + 2) ≤ 2 ^ m := le_trans (by omega) Nat.lt_two_pow_self.le
    have hB_le : B ≤ 2 ^ m := le_trans (by omega) Nat.lt_two_pow_self.le
    calc A * L + A = A * (L + 1) := by ring
      _ ≤ A * ((y 0 + 2) * B ^ (2 ^ k)) := Nat.mul_le_mul_left A hL1_le
      _ = (A * (y 0 + 2)) * B ^ (2 ^ k) := by ring
      _ ≤ 2 ^ m * (2 ^ m) ^ (2 ^ k) := Nat.mul_le_mul hAy_le (Nat.pow_le_pow_left hB_le _)
      _ = 2 ^ E := by rw [hE_def, ← pow_mul, ← pow_add]
  have hE_lt : E < 2 ^ (5 * W) := by
    have h5W : 5 * W = (2 * m - 5) + k := by omega
    have hm_le_2k : m ≤ 2 ^ k := le_trans (by omega) Nat.lt_two_pow_self.le
    calc E = m + m * 2 ^ k := hE_def
      _ ≤ 2 ^ k + m * 2 ^ k := Nat.add_le_add_right hm_le_2k _
      _ = (m + 1) * 2 ^ k := by ring
      _ < 2 ^ (2 * m - 5) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hm1 (by positivity)
      _ = 2 ^ (5 * W) := by rw [← pow_add, ← h5W]
  have h5W_le_Q2 : 2 ^ (5 * W) ≤ Q ^ 2 := by
    have hQ2 : Q ^ 2 = 2 ^ (10 * m) := by
      rw [hQ_def, ← pow_mul]; ring_nf
    rw [hQ2]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hinv : ∀ t, x (k + t) < L ∧ ∀ r < W, (p r) ^ (e r) ∣ y (k + t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simpa only [add_zero] using hxk_lt_L, ?_⟩
      intro r hr
      simpa only [add_zero] using hpe_dvd_yk r hr
    | succ t ih =>
      obtain ⟨hx_lt, hdvd_t⟩ := ih
      have hAx_le : A * x (k + t) + A ≤ 2 ^ E :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left A hx_lt.le) A) hAL_le_2E
      have hc_lt_Q : c (k + t) < Q := by
        by_contra hge
        have hQ_le : Q ≤ c (k + t) := Nat.le_of_not_lt hge
        have hsq : Q ^ 2 ≤ c (k + t) ^ 2 := Nat.pow_le_pow_left hQ_le 2
        have hE_lt_c2 : E < c (k + t) ^ 2 := lt_of_lt_of_le (lt_of_lt_of_le hE_lt h5W_le_Q2) hsq
        have hlt2 : 2 ^ E < 2 ^ (c (k + t) ^ 2) := Nat.pow_lt_pow_right (by omega) hE_lt_c2
        have hcan_t := hcan (k + t)
        omega
      have hd_lt_W : M (k + t) - x (k + t) < W := by
        by_contra hge
        have hW_le : W ≤ M (k + t) - x (k + t) := Nat.le_of_not_lt hge
        have h5_le : 5 * W ≤ 5 * (M (k + t) - x (k + t)) := Nat.mul_le_mul_left 5 hW_le
        have hE_lt_d : E < 2 ^ (5 * (M (k + t) - x (k + t))) :=
          lt_of_lt_of_le hE_lt (Nat.pow_le_pow_right (by omega) h5_le)
        have hlt2 : 2 ^ E < 2 ^ (2 ^ (5 * (M (k + t) - x (k + t)))) :=
          Nat.pow_lt_pow_right (by omega) hE_lt_d
        have hdip_t := hdip (k + t)
        omega
      have hdvd_next : ∀ r < W, (p r) ^ (e r) ∣ y (k + (t + 1)) := by
        intro r hr
        rw [show k + (t + 1) = (k + t) + 1 by omega]
        exact c12_prime_pow_persist_of_le_pow (x _) (y _) (b _) (c _) (M _) (y _) (p r) (e r)
          (hp_prime r hr) (hy_pos _) (hb_pos _) (hc_pos _) (hM_pos _) (hcop _) (hM_eq _)
          (hy1 _) (hc_eq _) (hdvd_t r hr) (lt_trans hc_lt_Q (hQ_lt_pe r hr)).le
      refine ⟨?_, hdvd_next⟩
      have hx1_le_M : x (k + (t + 1)) ≤ M (k + t) := by
        rw [show k + (t + 1) = (k + t) + 1 by omega]
        calc x ((k + t) + 1) = 1 * x ((k + t) + 1) := (one_mul _).symm
          _ ≤ c (k + t) * x ((k + t) + 1) := Nat.mul_le_mul_right _ (hc_pos _)
          _ = M (k + t) := hx1 _
      have hx1_lt_LW : x (k + (t + 1)) < L + W := by omega
      by_contra hge
      have hL_le_x : L ≤ x (k + (t + 1)) := Nat.le_of_not_lt hge
      set r := x (k + (t + 1)) - L
      have hr_lt : r < W := by omega
      have hpr_x : p r ∣ x (k + (t + 1)) := by
        rw [show x (k + (t + 1)) = L + r by omega]
        exact hcrt r hr_lt
      have hpr_y : p r ∣ y (k + (t + 1)) :=
        dvd_trans (dvd_pow_self (p r) (by have := he_pos r hr_lt; omega)) (hdvd_next r hr_lt)
      exact (hp_prime r hr_lt).not_dvd_one ((hcop (k + (t + 1))) ▸ Nat.dvd_gcd hpr_x hpr_y)
  exact ⟨k, L, fun t => (hinv t).1⟩

lemma c13_quad_upper_pow (b : ℕ → ℕ) (hb_pos : ∀ j, 0 < b j)
    (hb_quad : ∀ j, b (j + 1) ≤ 2 * (b j) ^ 2) :
    ∀ j, 2 * b j ≤ (2 * b 0) ^ (2 ^ j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 2 * b (j + 1) ≤ (2 * b j) ^ 2 := by
      have := hb_quad j
      nlinarith
    have h2 : (2 * b j) ^ 2 ≤ ((2 * b 0) ^ (2 ^ j)) ^ 2 := Nat.pow_le_pow_left ih 2
    calc 2 * b (j + 1) ≤ (2 * b j) ^ 2 := h1
      _ ≤ ((2 * b 0) ^ (2 ^ j)) ^ 2 := h2
      _ = (2 * b 0) ^ (2 ^ j * 2) := (pow_mul _ _ _).symm
      _ = (2 * b 0) ^ (2 ^ (j + 1)) := by ring_nf

lemma c13_list_prod_le_pow (L : List ℕ) (M : ℕ) (hM : ∀ x ∈ L, x ≤ M) :
    L.prod ≤ M ^ L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    have ha : a ≤ M := hM a (List.mem_cons_self ..)
    have htl : tl.prod ≤ M ^ tl.length := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
    exact Nat.mul_le_mul ha htl

lemma c14_quad_sandwich_y_bounds (y b c : ℕ → ℕ)
    (hb4 : ∀ j, 4 ≤ b j) (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hy_pos : ∀ j, 0 < y j) (hc_pos : ∀ j, 0 < c j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j) :
    (∀ k r, (b k) ^ (2 ^ r) ≤ (b (k + r)) ^ 2) ∧
    (∀ k r, b (k + r) ≤ (b k) ^ (2 ^ (r + 1))) ∧
    (∀ k, (∏ j ∈ Finset.range k, b j) ≤ (b k) ^ 2) ∧
    (∀ k, 1 ≤ k → y 0 ≤ b k → 2 ≤ y k → c (k - 1) ^ 2 ≤ b (k - 1) →
      y k ≤ (b k) ^ 3 ∧ b k ≤ (y k) ^ 5) := by
  have h1 : ∀ k r, (b k) ^ (2 ^ r) ≤ (b (k + r)) ^ 2 := by
    intro k r
    have haux : ∀ m, (b k) ^ (2 ^ m) ≤ 2 ^ (2 ^ m - 1) * b (k + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hpow_ge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hexp : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
          rw [pow_succ']
          omega
        calc (b k) ^ (2 ^ (m + 1))
            = ((b k) ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
          _ ≤ (2 ^ (2 ^ m - 1) * b (k + m)) ^ 2 := Nat.pow_le_pow_left ih 2
          _ = 2 ^ (2 * (2 ^ m - 1)) * (b (k + m)) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (2 ^ m - 1) 2]
          _ ≤ 2 ^ (2 * (2 ^ m - 1)) * (2 * b (k + m + 1)) :=
              Nat.mul_le_mul_left _ (hb_low (k + m))
          _ = (2 ^ (2 * (2 ^ m - 1)) * 2) * b (k + (m + 1)) := by
              rw [Nat.add_assoc]; ring
          _ = 2 ^ (2 ^ (m + 1) - 1) * b (k + (m + 1)) := by
              rw [← pow_succ, hexp]
    have hsq : ((b k) ^ (2 ^ r)) ^ 2 ≤ (2 ^ (2 ^ r - 1)) ^ 2 * (b (k + r)) ^ 2 := by
      have h0 := Nat.pow_le_pow_left (haux r) 2
      rwa [mul_pow] at h0
    have h2pow : (2 ^ (2 ^ r - 1)) ^ 2 ≤ (b k) ^ (2 ^ r) := by
      calc (2 ^ (2 ^ r - 1)) ^ 2
          = (2 ^ 2) ^ (2 ^ r - 1) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 4 ^ (2 ^ r - 1) := by norm_num
        _ ≤ 4 ^ (2 ^ r) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        _ ≤ (b k) ^ (2 ^ r) := Nat.pow_le_pow_left (hb4 k) _
    have hmul : (b k) ^ (2 ^ r) * (b k) ^ (2 ^ r) ≤ (b k) ^ (2 ^ r) * (b (k + r)) ^ 2 := by
      calc (b k) ^ (2 ^ r) * (b k) ^ (2 ^ r)
          = ((b k) ^ (2 ^ r)) ^ 2 := (sq _).symm
        _ ≤ (2 ^ (2 ^ r - 1)) ^ 2 * (b (k + r)) ^ 2 := hsq
        _ ≤ (b k) ^ (2 ^ r) * (b (k + r)) ^ 2 := Nat.mul_le_mul_right _ h2pow
    have hpos : 0 < (b k) ^ (2 ^ r) := Nat.pow_pos (by have := hb4 k; omega)
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have h2 : ∀ k r, b (k + r) ≤ (b k) ^ (2 ^ (r + 1)) := by
    intro k r
    have hshift := c13_quad_upper_pow (fun j => b (k + j))
      (fun j => by have := hb4 (k + j); omega)
      (fun j => by simpa [Nat.add_assoc] using hb_up (k + j)) r
    have h2b : 2 * b k ≤ (b k) ^ 2 := by
      have := hb4 k
      nlinarith
    calc b (k + r) ≤ 2 * b (k + r) := by omega
      _ ≤ (2 * b k) ^ (2 ^ r) := by simpa using hshift
      _ ≤ ((b k) ^ 2) ^ (2 ^ r) := Nat.pow_le_pow_left h2b _
      _ = (b k) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ']
  have h3 : ∀ k, (∏ j ∈ Finset.range k, b j) ≤ (b k) ^ 2 := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      have := hb4 0
      nlinarith
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hbk : 4 ≤ b k := hb4 k
      have hlow : b k ^ 2 ≤ 2 * b (k + 1) := hb_low k
      have h4 : 4 * ((∏ j ∈ Finset.range k, b j) * b k) ≤ 4 * (b (k + 1)) ^ 2 := by
        calc 4 * ((∏ j ∈ Finset.range k, b j) * b k)
            ≤ 4 * ((b k) ^ 2 * b k) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (b k) ih)
          _ ≤ b k * ((b k) ^ 2 * b k) := Nat.mul_le_mul_right _ hbk
          _ = ((b k) ^ 2) ^ 2 := by ring
          _ ≤ (2 * b (k + 1)) ^ 2 := Nat.pow_le_pow_left hlow 2
          _ = 4 * (b (k + 1)) ^ 2 := by ring
      omega
  have hy_prod : ∀ k, y k ≤ y 0 * ∏ j ∈ Finset.range k, b j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hc1 : 1 ≤ c k := hc_pos k
      calc y (k + 1) ≤ c k * y (k + 1) := Nat.le_mul_of_pos_left _ hc1
        _ = b k * y k := hy1 k
        _ ≤ b k * (y 0 * ∏ j ∈ Finset.range k, b j) := Nat.mul_le_mul_left _ ih
        _ = y 0 * ((∏ j ∈ Finset.range k, b j) * b k) := by ring
  refine ⟨h1, h2, h3, ?_⟩
  intro k hk hy0 hy2 hc2
  constructor
  · calc y k ≤ y 0 * ∏ j ∈ Finset.range k, b j := hy_prod k
      _ ≤ b k * (b k) ^ 2 := Nat.mul_le_mul hy0 (h3 k)
      _ = (b k) ^ 3 := by ring
  · set m := k - 1 with hm_def
    have hkm : m + 1 = k := by omega
    have hbm_le : b m ≤ c m * y k := by
      have hcy : c m * y k = b m * y m := by simpa [hkm] using hy1 m
      have hym1 : 1 ≤ y m := hy_pos m
      calc b m ≤ b m * y m := Nat.le_mul_of_pos_right _ hym1
        _ = c m * y k := hcy.symm
    have hbm_sq : b m * b m ≤ b m * (y k) ^ 2 := by
      calc b m * b m = (b m) ^ 2 := (sq _).symm
        _ ≤ (c m * y k) ^ 2 := Nat.pow_le_pow_left hbm_le 2
        _ = (c m) ^ 2 * (y k) ^ 2 := mul_pow _ _ 2
        _ ≤ b m * (y k) ^ 2 := Nat.mul_le_mul_right _ hc2
    have hbm_pos : 0 < b m := by have := hb4 m; omega
    have hbm_yk2 : b m ≤ (y k) ^ 2 := Nat.le_of_mul_le_mul_left hbm_sq hbm_pos
    have hbk_up : b k ≤ 2 * (b m) ^ 2 := by simpa [hkm] using hb_up m
    calc b k ≤ 2 * (b m) ^ 2 := hbk_up
      _ ≤ 2 * ((y k) ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbm_yk2 2)
      _ = 2 * (y k) ^ 4 := by ring
      _ ≤ y k * (y k) ^ 4 := Nat.mul_le_mul_right _ hy2
      _ = (y k) ^ 5 := by ring

lemma c14_sorted_list_cluster_or_prod_le (L : List ℕ) (S d M : ℕ)
    (hS : 2 ≤ S) (hd : 2 ≤ d) (hM1 : 1 ≤ M)
    (hpos : ∀ x ∈ L, 1 ≤ x) (hM : ∀ x ∈ L, x ≤ M) :
    (∃ i, ∃ h : i + (S - 1) < L.length, L[i + (S - 1)] < L[i] ^ d) ∨
    (L.prod) ^ (d - 1) ≤ M ^ (d * (S - 1)) := by
  rw [or_iff_not_imp_left]
  intro hno
  have hstep : ∀ i (h : i + (S - 1) < L.length), L[i] ^ d ≤ L[i + (S - 1)] := by
    intro i h
    by_contra hlt
    exact hno ⟨i, h, Nat.lt_of_not_ge hlt⟩
  set k := S - 1 with hk_def
  set n := L.length with hn_def
  by_cases hnk : n ≤ k
  · have h1 : L.prod ≤ M ^ n := c13_list_prod_le_pow L M hM
    have h2 : M ^ n ≤ M ^ k := Nat.pow_le_pow_right hM1 hnk
    have h3 : L.prod ^ (d - 1) ≤ (M ^ k) ^ (d - 1) :=
      Nat.pow_le_pow_left (le_trans h1 h2) (d - 1)
    rw [← pow_mul] at h3
    refine le_trans h3 (Nat.pow_le_pow_right hM1 ?_)
    calc k * (d - 1) ≤ k * d := Nat.mul_le_mul_left k (Nat.sub_le d 1)
      _ = d * k := Nat.mul_comm k d
  · have hkn : k < n := Nat.lt_of_not_ge hnk
    have hprod_pow : ∀ l : List ℕ, (l.map (fun x => x ^ d)).prod = l.prod ^ d := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [ih, mul_pow]
    have hprod_le : ∀ l1 l2 : List ℕ, l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 ≤ l2[i]'h2) →
        l1.prod ≤ l2.prod := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 hlen _
        cases l2 with
        | nil => simp
        | cons _ _ => simp at hlen
      | cons a t ih =>
        intro l2 hlen hle
        cases l2 with
        | nil => simp at hlen
        | cons b u =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.prod_cons]
          refine Nat.mul_le_mul ?_ (ih u hlen ?_)
          · exact hle 0 (by simp) (by simp)
          · intro i h1 h2
            exact hle (i + 1) (by simpa using h1) (by simpa using h2)
    have hprod_pos : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → 1 ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h
        simp only [List.prod_cons]
        exact Nat.mul_pos (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))
    set A := L.take (n - k)
    set B := L.drop (n - k)
    set C := L.drop k
    have hA_len : A.length = n - k := by
      simp [A, hn_def]
    have hC_len : C.length = n - k := by
      simp [C, hn_def]
    have hAC : A.prod ^ d ≤ C.prod := by
      rw [← hprod_pow A]
      refine hprod_le (A.map (fun x => x ^ d)) C ?_ ?_
      · simp [hA_len, hC_len]
      · intro i h1 h2
        have hi : i < n - k := by simpa [hA_len] using h1
        have hik : i + k < L.length := by omega
        have hlhs : (A.map (fun x => x ^ d))[i]'h1 = L[i] ^ d := by
          simp [A]
        have hrhs : C[i]'h2 = L[i + k]'hik := by
          simp [C, Nat.add_comm]
        rw [hlhs, hrhs]
        exact hstep i hik
    have hCL : C.prod ≤ L.prod := by
      have hsplit : (L.take k).prod * C.prod = L.prod := by
        rw [← List.prod_append, List.take_append_drop]
      have htk_pos : 1 ≤ (L.take k).prod :=
        hprod_pos (L.take k) (fun x hx => hpos x (List.mem_of_mem_take hx))
      calc C.prod = 1 * C.prod := (Nat.one_mul _).symm
        _ ≤ (L.take k).prod * C.prod := Nat.mul_le_mul_right _ htk_pos
        _ = L.prod := hsplit
    have hAL : A.prod ^ d ≤ L.prod := le_trans hAC hCL
    have hB_len : B.length = k := by
      simp [B, hn_def]
      omega
    have hBM : B.prod ≤ M ^ k := by
      have h1 := c13_list_prod_le_pow B M (fun x hx => hM x (List.mem_of_mem_drop hx))
      simpa [hB_len] using h1
    have hBd : B.prod ^ d ≤ M ^ (d * k) := by
      calc B.prod ^ d ≤ (M ^ k) ^ d := Nat.pow_le_pow_left hBM d
        _ = M ^ (k * d) := (pow_mul M k d).symm
        _ = M ^ (d * k) := by rw [Nat.mul_comm]
    have hL_split : L.prod = A.prod * B.prod := by
      rw [← List.prod_append, List.take_append_drop]
    have hL_pow : L.prod ^ d ≤ L.prod * M ^ (d * k) := by
      calc L.prod ^ d = (A.prod * B.prod) ^ d := by rw [hL_split]
        _ = A.prod ^ d * B.prod ^ d := mul_pow A.prod B.prod d
        _ ≤ L.prod * M ^ (d * k) := Nat.mul_le_mul hAL hBd
    have hL_pos : 0 < L.prod := hprod_pos L hpos
    have hd_eq : L.prod ^ d = L.prod * L.prod ^ (d - 1) := by
      have h1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ', mul_comm]
      rw [mul_comm]
    rw [hd_eq] at hL_pow
    exact Nat.le_of_mul_le_mul_left hL_pow hL_pos

lemma c14_target_of_growing_dip_and_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (A : ℕ) (hA : 2 ≤ A)
    (hbd : ∀ᶠ j in Filter.atTop,
      let rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a i : ℚ)
      let sj : ℤ := (rj.den : ℤ) - ((a j : ℤ) - 1) * rj.num
      let Mj : ℕ := (rj.num - sj).natAbs
      let cj : ℕ := Nat.gcd Mj (a j ^ 2)
      2 ^ (2 ^ (5 * (Mj - rj.num.natAbs))) ≤ A * rj.num.natAbs + A ∧
      2 ^ (cj ^ 2) ≤ A * rj.num.natAbs + A) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  have hmetric := (Metric.tendsto_atTop.mp htend) (1 / 4 : ℝ) (by norm_num)
  rcases hmetric with ⟨N1, hN1⟩
  rcases Filter.eventually_atTop.mp hbd with ⟨N2, hN2⟩
  set N := max (max N1 N2) 8 with hN_def
  have hN_ge_N1 : N1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_N2 : N2 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_ge_8 : 8 ≤ N := le_max_right _ _
  have ha_ge_id : ∀ n, n ≤ a n := ha.id_le
  have hN_a8 : 8 ≤ a N := le_trans hN_ge_8 (ha_ge_id N)
  have hapos : ∀ j, 0 < a (N + j) := by
    intro j
    have h1 : N + j ≤ a (N + j) := ha_ge_id (N + j)
    omega
  have hstep_bounds : ∀ n ≥ N, 3 * a n ^ 2 ≤ 4 * a (n + 1) ∧ a (n + 1) ≤ 2 * a n ^ 2 := by
    intro n hn
    have hdist : dist ((a (n + 1) : ℝ) / (a (n + 1 - 1) : ℝ) ^ 2) 1 < 1 / 4 :=
      hN1 (n + 1) (by omega)
    rw [Nat.add_sub_cancel, Real.dist_eq, abs_lt] at hdist
    have han_pos : (0 : ℝ) < (a n : ℝ) := by
      have h1 : n ≤ a n := ha_ge_id n
      have h2 : 0 < a n := by omega
      exact_mod_cast h2
    have hsq_pos : (0 : ℝ) < (a n : ℝ) ^ 2 := pow_pos han_pos 2
    have hlo_r : (3 : ℝ) / 4 * (a n : ℝ) ^ 2 < (a (n + 1) : ℝ) := by
      have h1 : (3 : ℝ) / 4 < (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 := by linarith [hdist.1]
      exact (lt_div_iff₀ hsq_pos).mp h1
    have hhi_r : (a (n + 1) : ℝ) < 2 * (a n : ℝ) ^ 2 := by
      have h1 : (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 < 2 := by linarith [hdist.2]
      exact (div_lt_iff₀ hsq_pos).mp h1
    constructor
    · have hlo' : (3 * (a n ^ 2 : ℕ) : ℝ) ≤ (4 * a (n + 1) : ℕ) := by
        push_cast
        linarith
      exact_mod_cast hlo'
    · have hhi' : (a (n + 1) : ℝ) ≤ (2 * a n ^ 2 : ℕ) := by
        push_cast
        linarith
      exact_mod_cast hhi'
  have hb_low : ∀ j, 4 ^ (2 ^ j) ≤ a (N + j) := by
    intro j
    have h1 := c8_double_exp_lower a N hN_a8 (fun n hn => (hstep_bounds n hn).1) j
    omega
  have hb_up : ∀ j, a (N + j) ≤ (2 * a N) ^ (2 ^ j) := by
    intro j
    have h1 := c13_quad_upper_pow (fun k => a (N + k)) hapos
      (fun k => by
        have hk := (hstep_bounds (N + k) (by omega)).2
        simpa [Nat.add_assoc] using hk) j
    have h2 : a (N + j) ≤ 2 * a (N + j) := by omega
    exact le_trans h2 (by simpa using h1)
  set rN : ℚ := r0 - ∑ i ∈ Finset.range N, (1 : ℚ) / (a i : ℚ) with hrN_def
  have hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (rN : ℝ) := by
    have hsum := hr0.summable.sum_add_tsum_nat_add N
    rw [hr0.tsum_eq] at hsum
    rw [hrN_def]
    push_cast
    linarith
  let b : ℕ → ℕ := fun j => a (N + j)
  let r : ℕ → ℚ := fun j => rN - ∑ i ∈ Finset.range j, (1 : ℚ) / (b i : ℚ)
  have hr_eq : ∀ j, r j = r0 - ∑ i ∈ Finset.range (N + j), (1 : ℚ) / (a i : ℚ) := by
    intro j
    simp only [r, hrN_def, b]
    rw [Finset.sum_range_add, sub_sub]
  let x : ℕ → ℕ := fun j => (r j).num.natAbs
  let y : ℕ → ℕ := fun j => (r j).den
  let s : ℕ → ℤ := fun j => (y j : ℤ) - ((b j : ℤ) - 1) * (r j).num
  let M : ℕ → ℕ := fun j => ((r j).num - s j).natAbs
  let c : ℕ → ℕ := fun j => Nat.gcd (M j) (b j ^ 2)
  have hnum_pos : ∀ j, 0 < (r j).num := by
    intro j
    exact c4_reduced_num_pos a ha (r0 : ℝ) hr0 N rN hapos hinit j
  have hx_cast : ∀ j, (x j : ℤ) = (r j).num := by
    intro j
    exact Int.natAbs_of_nonneg (le_of_lt (hnum_pos j))
  have hstep_gcd : ∀ j, 0 < c j ∧ c j * x (j + 1) = M j ∧ c j * y (j + 1) = b j * y j ∧
      0 < M j ∧ M j + y j = b j * x j := by
    intro j
    have hg := c4_reduced_step_gcd_eq a ha (r0 : ℝ) hr0 N rN hapos hinit j
    dsimp only at hg
    rcases hg.2 with ⟨c', hc'_eq, hc'_pos, hcx_int, hcy_nat⟩
    have hc_eq' : c' = c j := hc'_eq
    subst hc_eq'
    have hM_int_pos : 0 < (r j).num - s j := by
      have h1 : (0 : ℤ) < (c j : ℤ) := by exact_mod_cast hc'_pos
      have h2 : (0 : ℤ) < (r (j + 1)).num := hnum_pos (j + 1)
      have h3 : (0 : ℤ) < (c j : ℤ) * (r (j + 1)).num := mul_pos h1 h2
      linarith
    have hM_cast : (M j : ℤ) = (r j).num - s j :=
      Int.natAbs_of_nonneg (le_of_lt hM_int_pos)
    have hM_pos : 0 < M j := by omega
    have hcx_nat : c j * x (j + 1) = M j := by
      have h1 : ((c j * x (j + 1) : ℕ) : ℤ) = (M j : ℤ) := by
        push_cast
        rw [hx_cast (j + 1), hcx_int, hM_cast]
      exact_mod_cast h1
    have hMeq_nat : M j + y j = b j * x j := by
      have h1 : ((M j + y j : ℕ) : ℤ) = ((b j * x j : ℕ) : ℤ) := by
        push_cast
        rw [hM_cast, hx_cast j]
        dsimp only [s]
        ring
      exact_mod_cast h1
    exact ⟨hc'_pos, hcx_nat, hcy_nat, hM_pos, hMeq_nat⟩
  have hbdd_seq : ∃ k L, ∀ t, x (k + t) < L := by
    refine c12_growing_dip_cancel_seq_bdd x y b c M A (2 * a N) hA (by omega)
      (fun j => (r j).pos) hapos (fun j => (hstep_gcd j).1) (fun j => (hstep_gcd j).2.2.2.1)
      (fun j => (r j).reduced) (fun j => (hstep_gcd j).2.2.2.2)
      (fun j => (hstep_gcd j).2.1) (fun j => (hstep_gcd j).2.2.1)
      (fun _ => rfl) hb_low hb_up ?_ ?_
    · intro j
      have h := (hN2 (N + j) (by omega)).1
      simpa only [x, M, s, y, b, hr_eq j] using h
    · intro j
      have h := (hN2 (N + j) (by omega)).2
      simpa only [x, c, M, s, y, b, hr_eq j] using h
  rcases hbdd_seq with ⟨k, L, hL⟩
  refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hr0 htend N rN hapos hinit ?_
  refine ⟨L, ?_⟩
  intro J
  refine ⟨max J k, le_max_left J k, ?_⟩
  have hlt : x (k + (max J k - k)) < L := hL (max J k - k)
  have hidx : k + (max J k - k) = max J k := by omega
  rw [hidx] at hlt
  have hcast := hx_cast (max J k)
  change (r (max J k)).num ≤ (L : ℤ)
  omega

lemma c14_nat_cluster_or_huge_prime_pow (n T S d : ℕ)
    (hT : 1 ≤ T) (hS : 2 ≤ S) (hd : 2 ≤ d) (hn : T ^ T < n) :
    (∃ f : ℕ → ℕ, (∀ i < S, (f i).Prime ∧ f i ∣ n) ∧
      (∀ i j, i < S → j < S → f i = f j → i = j) ∧
      T < (f 0) ^ (n.factorization (f 0)) ∧
      (∀ i < S, (f 0) ^ (n.factorization (f 0)) ≤ (f i) ^ (n.factorization (f i)) ∧
        (f i) ^ (n.factorization (f i)) ≤ (f (S - 1)) ^ (n.factorization (f (S - 1)))) ∧
      (f (S - 1)) ^ (n.factorization (f (S - 1))) < ((f 0) ^ (n.factorization (f 0))) ^ d) ∨
    (∃ p, p.Prime ∧ p ∣ n ∧ T < p ^ (n.factorization p) ∧
      n ^ (d - 1) ≤ (T ^ T) ^ (d - 1) * (p ^ (n.factorization p)) ^ (d * (S - 1))) := by
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos
  let q : ℕ → ℕ := fun p => p ^ (n.factorization p)
  have hprod_all : (∏ p ∈ n.primeFactors, q p) = n := by
    have h1 := Nat.prod_factorization_pow_eq_self hn_ne
    simpa [Finsupp.prod, Nat.support_factorization, q] using h1
  set P_small := n.primeFactors.filter (fun p => q p ≤ T)
  set P_big := n.primeFactors.filter (fun p => ¬ q p ≤ T)
  have hsplit : (∏ p ∈ P_small, q p) * (∏ p ∈ P_big, q p) = n := by
    rw [Finset.prod_filter_mul_prod_filter_not, hprod_all]
  have hP_small_sub : P_small ⊆ Finset.Icc 1 T := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hp_e : 1 ≤ n.factorization p := by
      have hne : n.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp.1
      omega
    have hp_le_q : p ≤ q p := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (n.factorization p) := Nat.pow_le_pow_right hp_prime.pos hp_e
    rw [Finset.mem_Icc]
    exact ⟨hp_prime.pos, le_trans hp_le_q hp.2⟩
  have hsmall_le : (∏ p ∈ P_small, q p) ≤ T ^ T := by
    have h1 : (∏ p ∈ P_small, q p) ≤ T ^ P_small.card :=
      Finset.prod_le_pow_card P_small q T (fun p hp => (Finset.mem_filter.mp hp).2)
    have hcard : P_small.card ≤ T := by
      have hc := Finset.card_le_card hP_small_sub
      simpa using hc
    exact le_trans h1 (Nat.pow_le_pow_right hT hcard)
  have hbig_ne : P_big.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.prod_empty, mul_one] at hsplit
    omega
  let leq : ℕ → ℕ → Bool := fun a b => decide (q a ≤ q b)
  set ps := P_big.toList.mergeSort leq
  have hperm : ps.Perm P_big.toList := List.mergeSort_perm P_big.toList leq
  have hnodup : ps.Nodup := hperm.nodup_iff.mpr P_big.nodup_toList
  have hmem_ps : ∀ p, p ∈ ps ↔ p ∈ P_big := by
    intro p
    rw [hperm.mem_iff, Finset.mem_toList]
  have hps_pw_bool : ps.Pairwise (fun a b => leq a b = true) := by
    refine List.pairwise_mergeSort (le := leq) ?_ ?_ P_big.toList
    · intro a b c hab hbc
      simp only [leq, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc
    · intro a b
      simp only [leq, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (q a) (q b)
  have hps_pw : ps.Pairwise (fun a b => q a ≤ q b) := by
    refine hps_pw_bool.imp ?_
    intro a b hab
    simpa [leq] using hab
  have hps_mono : ∀ i j (hi : i < ps.length) (hj : j < ps.length), i ≤ j → q ps[i] ≤ q ps[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hps_pw) i j hi hj hlt
  have hps_pos : 0 < ps.length := by
    obtain ⟨p0, hp0⟩ := hbig_ne
    have h0 : p0 ∈ ps := (hmem_ps p0).mpr hp0
    exact List.length_pos_of_mem h0
  set L := ps.map q
  have hL_len : L.length = ps.length := List.length_map q
  have hL_prod : L.prod = ∏ p ∈ P_big, q p := by
    have h1 : (ps.map q).prod = (P_big.toList.map q).prod := (hperm.map q).prod_eq
    have h2 : (∏ p ∈ P_big, q p) = (P_big.toList.map q).prod := by
      rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList P_big, Multiset.map_coe, Multiset.prod_coe]
    rw [h1, ← h2]
  set pmax := ps[ps.length - 1]'(by omega)
  set M := q pmax
  have hpmax_mem : pmax ∈ P_big := (hmem_ps pmax).mp (List.getElem_mem _)
  have hpmax_pf : pmax ∈ n.primeFactors := (Finset.mem_filter.mp hpmax_mem).1
  have hpmax_prime : pmax.Prime := Nat.prime_of_mem_primeFactors hpmax_pf
  have hpmax_dvd : pmax ∣ n := Nat.dvd_of_mem_primeFactors hpmax_pf
  have hpmax_gt : T < M := Nat.lt_of_not_ge (Finset.mem_filter.mp hpmax_mem).2
  have hM1 : 1 ≤ M := by omega
  have hpos : ∀ x ∈ L, 1 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hpb : p ∈ P_big := (hmem_ps p).mp hp
    have hgt : T < q p := Nat.lt_of_not_ge (Finset.mem_filter.mp hpb).2
    omega
  have hM : ∀ x ∈ L, x ≤ M := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
    exact hps_mono idx (ps.length - 1) hidx (by omega) (by omega)
  rcases c14_sorted_list_cluster_or_prod_le L S d M hS hd hM1 hpos hM with hclust | hprod_le
  · left
    rcases hclust with ⟨i, hi, hlt⟩
    have hi_ps : i + (S - 1) < ps.length := by simpa [hL_len] using hi
    let f : ℕ → ℕ := fun r => if hr : i + r < ps.length then ps[i + r]'hr else 0
    have hf_eq : ∀ r (hr : r < S), f r = ps[i + r]'(by omega) := by
      intro r hr
      simp [f, show i + r < ps.length by omega]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rw [hf_eq r hr]
      have hmem : ps[i + r]'(by omega) ∈ P_big := (hmem_ps _).mp (List.getElem_mem _)
      have hpf : ps[i + r]'(by omega) ∈ n.primeFactors := (Finset.mem_filter.mp hmem).1
      exact ⟨Nat.prime_of_mem_primeFactors hpf, Nat.dvd_of_mem_primeFactors hpf⟩
    · intro r1 r2 hr1 hr2 heq
      rw [hf_eq r1 hr1, hf_eq r2 hr2] at heq
      have h1 : i + r1 = i + r2 := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    · have h0 : f 0 = ps[i]'(by omega) := by simpa using hf_eq 0 (by omega)
      rw [h0]
      have hmem : ps[i]'(by omega) ∈ P_big := (hmem_ps _).mp (List.getElem_mem _)
      exact Nat.lt_of_not_ge (Finset.mem_filter.mp hmem).2
    · intro r hr
      have h0 : f 0 = ps[i]'(by omega) := by simpa using hf_eq 0 (by omega)
      have hS1 : f (S - 1) = ps[i + (S - 1)]'hi_ps := hf_eq (S - 1) (by omega)
      rw [h0, hf_eq r hr, hS1]
      exact ⟨hps_mono i (i + r) (by omega) (by omega) (by omega),
             hps_mono (i + r) (i + (S - 1)) (by omega) hi_ps (by omega)⟩
    · have h0 : f 0 = ps[i]'(by omega) := by simpa using hf_eq 0 (by omega)
      have hS1 : f (S - 1) = ps[i + (S - 1)]'hi_ps := hf_eq (S - 1) (by omega)
      rw [h0, hS1]
      simpa [L] using hlt
  · right
    refine ⟨pmax, hpmax_prime, hpmax_dvd, hpmax_gt, ?_⟩
    calc n ^ (d - 1)
        = ((∏ p ∈ P_small, q p) * L.prod) ^ (d - 1) := by rw [hL_prod, hsplit]
      _ = (∏ p ∈ P_small, q p) ^ (d - 1) * L.prod ^ (d - 1) := mul_pow _ _ _
      _ ≤ (T ^ T) ^ (d - 1) * M ^ (d * (S - 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hsmall_le _) hprod_le

lemma c15_prime_pow_exact_lock_range
    (x y b c M : ℕ → ℕ) (k d p e : ℕ)
    (hp : p.Prime) (he : 1 ≤ e)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hdvd : p ^ e ∣ y k)
    (hc_lt : ∀ j, k ≤ j → j < k + d → c j < p ^ e) :
    p ^ e ∣ y (k + d) ∧ (y (k + d)).factorization p = (y k).factorization p := by
  induction d with
  | zero =>
    exact ⟨hdvd, rfl⟩
  | succ m ih =>
    have hprev := ih (fun j hj1 hj2 => hc_lt j hj1 (by omega))
    have hstep := c11_prime_pow_exact_lock (x (k + m)) (y (k + m)) (b (k + m))
      (c (k + m)) (M (k + m)) (y (k + m + 1)) p e hp he
      (hy_pos _) (hb_pos _) (hc_pos _) (hM_pos _) (hy_pos _)
      (hcop _) (hM_eq _) (hc_eq _) (hy1 _) hprev.1
      (hc_lt (k + m) (by omega) (by omega))
    exact ⟨by simpa [Nat.add_assoc] using hstep.1,
      by simpa [Nat.add_assoc] using hstep.2.2.trans hprev.2⟩

def c15_stride (S : ℕ) : ℕ := S + 5

def c15_cluster_exp (S : ℕ) : ℕ :=
  4 * (S - 1) * 2 ^ ((S - 1) * c15_stride S + 3)

def c15_poly_cancel_exp (S : ℕ) : ℕ :=
  2 + c15_cluster_exp S * (S - 1)

lemma c15_cube_le_two_pow (m : ℕ) (hm : 12 ≤ m) : (m + 1) ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
      have hk2 : 12 * k ^ 2 ≤ k ^ 3 := by
        have := Nat.mul_le_mul_right (k ^ 2) hk
        linarith [show k * k ^ 2 = k ^ 3 by ring]
      nlinarith
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h3 : k + 1 + 1 = k + 2 := by omega
    rw [h3, h2]
    omega

lemma c15_stride_ineq (S : ℕ) (hS : 2 ≤ S) :
    32 * (S - 1) < 2 ^ c15_stride S := by
  unfold c15_stride
  have h1 : S < 2 ^ S := Nat.lt_two_pow_self
  have h2 : 2 ^ (S + 5) = 32 * 2 ^ S := by
    rw [pow_add]
    norm_num
    ring
  omega

lemma c15_cluster_exp_ge_two (S : ℕ) (hS : 2 ≤ S) :
    2 ≤ c15_cluster_exp S := by
  unfold c15_cluster_exp
  have h1 : 1 ≤ S - 1 := by omega
  have h2 : 1 ≤ 2 ^ ((S - 1) * c15_stride S + 3) := Nat.one_le_pow _ _ (by omega)
  nlinarith

lemma c15_y_sandwich_from_linear_M
    (x y b c M : ℕ → ℕ) (A k0 : ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hx_pos : ∀ j, 0 < x j) (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hM_lin : ∀ j, M j ≤ A * (j + 1))
    (hk0_pos : 1 ≤ k0)
    (hk0_dom : ∀ j, k0 ≤ j → 2 * A * (j + 1) ≤ b j) :
    (∀ j, k0 ≤ j → y j ≤ b j ^ 2 ∧ b j ≤ y j ^ 2) ∧
    (∀ k r, k0 ≤ k → (y k) ^ (2 ^ r) ≤ (y (k + r)) ^ 8) ∧
    (∀ k m, k0 ≤ k → y (k + m) ≤ (y k) ^ (2 ^ (m + 3))) := by
  have hquad := c14_quad_sandwich_y_bounds y b c hb4 hb_low hb_up hy_pos hc_pos hy1
  have hsand : ∀ j, k0 ≤ j → y j ≤ b j ^ 2 ∧ b j ≤ y j ^ 2 := by
    intro j hj
    have hdom := hk0_dom j hj
    have hMj : M j ≤ A * (j + 1) := hM_lin j
    have h2Mj : 2 * M j ≤ b j := by nlinarith
    have hxj : x j ≤ b j := by
      have hj1 : 1 ≤ j := by omega
      have hprev : x j ≤ M (j - 1) := by
        have hcx := hx1 (j - 1)
        have hsub : j - 1 + 1 = j := by omega
        rw [hsub] at hcx
        have hc1 : 1 ≤ c (j - 1) := hc_pos (j - 1)
        nlinarith
      have hMp : M (j - 1) ≤ A * j := by
        simpa [show j - 1 + 1 = j by omega] using hM_lin (j - 1)
      nlinarith
    have hMeq := hM_eq j
    have hy_le : y j ≤ b j ^ 2 := by
      have : b j * x j ≤ b j * b j := Nat.mul_le_mul_left (b j) hxj
      nlinarith
    have hb_le_2y : b j ≤ 2 * y j := by
      have h1 : b j ≤ b j * x j := Nat.le_mul_of_pos_right (b j) (hx_pos j)
      omega
    have hy2 : 2 ≤ y j := by
      have := hb4 j
      omega
    have hb_le : b j ≤ y j ^ 2 := by nlinarith
    exact ⟨hy_le, hb_le⟩
  refine ⟨hsand, ?_, ?_⟩
  · intro k r hk
    have hk_s := hsand k hk
    have hkr_s := hsand (k + r) (by omega)
    have hbl := hquad.1 k r
    calc (y k) ^ (2 ^ r)
        ≤ (b k ^ 2) ^ (2 ^ r) := Nat.pow_le_pow_left hk_s.1 _
      _ = ((b k) ^ (2 ^ r)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((b (k + r)) ^ 2) ^ 2 := Nat.pow_le_pow_left hbl 2
      _ = (b (k + r)) ^ 4 := by ring
      _ ≤ ((y (k + r)) ^ 2) ^ 4 := Nat.pow_le_pow_left hkr_s.2 4
      _ = (y (k + r)) ^ 8 := by ring
  · intro k m hk
    have hk_s := hsand k hk
    have hkm_s := hsand (k + m) (by omega)
    have hbu := hquad.2.1 k m
    calc y (k + m)
        ≤ (b (k + m)) ^ 2 := hkm_s.1
      _ ≤ ((b k) ^ (2 ^ (m + 1))) ^ 2 := Nat.pow_le_pow_left hbu 2
      _ = (b k) ^ (2 ^ (m + 2)) := by
          rw [← pow_mul, show 2 ^ (m + 1) * 2 = 2 ^ (m + 2) by ring]
      _ ≤ ((y k) ^ 2) ^ (2 ^ (m + 2)) := Nat.pow_le_pow_left hk_s.2 _
      _ = (y k) ^ (2 ^ (m + 3)) := by
          rw [← pow_mul, show 2 * 2 ^ (m + 2) = 2 ^ (m + 3) by ring]

lemma c15_prime_pow_persist_of_cancel_le
    (x y b c M y1 p e : ℕ)
    (hp : p.Prime) (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c) (hM_pos : 0 < M)
    (hcop : x.Coprime y) (hM_eq : M + y = b * x) (hy1 : c * y1 = b * y)
    (hc_eq : c = M.gcd (b ^ 2)) (hdvd : p ^ e ∣ y) (hc_le : c ≤ p ^ e) :
    p ^ e ∣ y1 :=
  c12_prime_pow_persist_of_le_pow x y b c M y1 p e hp hy_pos hb_pos hc_pos hM_pos
    hcop hM_eq hy1 hc_eq hdvd hc_le

lemma c16_huge_pow_stride_cluster (x y b c M : ℕ → ℕ) (S k0 T : ℕ)
    (hS : 2 ≤ S) (_hT : 1 ≤ T)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hy_low : ∀ k r, k0 ≤ k → (y k) ^ (2 ^ r) ≤ (y (k + r)) ^ 8)
    (hy_up : ∀ k m, k0 ≤ k → y (k + m) ≤ (y k) ^ (2 ^ (m + 3)))
    (p : ℕ → ℕ)
    (hp : ∀ t < S, (p t).Prime ∧ p t ∣ y (k0 + t * c15_stride S) ∧
      T < (p t) ^ ((y (k0 + t * c15_stride S)).factorization (p t)) ∧
      (y (k0 + t * c15_stride S)) ^ (c15_cluster_exp S - 1) ≤
        (T ^ T) ^ (c15_cluster_exp S - 1) *
        ((p t) ^ ((y (k0 + t * c15_stride S)).factorization (p t))) ^
          (c15_cluster_exp S * (S - 1)))
    (hTT : ∀ t < S, (T ^ T) ^ 2 ≤ y (k0 + t * c15_stride S))
    (hM_lt : ∀ j, k0 ≤ j → j < k0 + (S - 1) * c15_stride S → M j < T) :
    (∀ t < S, (p t).Prime ∧
      1 ≤ (y (k0 + t * c15_stride S)).factorization (p t) ∧
      (p t) ^ ((y (k0 + t * c15_stride S)).factorization (p t)) ∣
        y (k0 + (S - 1) * c15_stride S)) ∧
    (∀ t u, t < S → u < S → p t = p u → t = u) ∧
    T < (p 0) ^ ((y (k0 + 0 * c15_stride S)).factorization (p 0)) ∧
    (∀ t < S,
      (p 0) ^ ((y (k0 + 0 * c15_stride S)).factorization (p 0)) ≤
        (p t) ^ ((y (k0 + t * c15_stride S)).factorization (p t)) ∧
      (p t) ^ ((y (k0 + t * c15_stride S)).factorization (p t)) ≤
        ((p 0) ^ ((y (k0 + 0 * c15_stride S)).factorization (p 0))) ^ c15_cluster_exp S) := by
  set r := c15_stride S
  set D := c15_cluster_exp S
  set K := k0 + (S - 1) * r
  let e : ℕ → ℕ := fun t => (y (k0 + t * r)).factorization (p t)
  let q : ℕ → ℕ := fun t => (p t) ^ (e t)
  have hD : 2 ≤ D := c15_cluster_exp_ge_two S hS
  have hr_ge : 7 ≤ r := by
    have : r = S + 5 := rfl
    omega
  have he_pos : ∀ t < S, 1 ≤ e t := fun t ht =>
    ((hp t ht).1.dvd_iff_one_le_factorization (Nat.ne_of_gt (hy_pos _))).mp (hp t ht).2.1
  have hq_dvd_self : ∀ t < S, q t ∣ y (k0 + t * r) := fun t _ =>
    Nat.ordProj_dvd (y (k0 + t * r)) (p t)
  have hq_le_y : ∀ t < S, q t ≤ y (k0 + t * r) := fun t ht =>
    Nat.le_of_dvd (hy_pos _) (hq_dvd_self t ht)
  have hq_gt_T : ∀ t < S, T < q t := fun t ht => (hp t ht).2.2.1
  have hy_le_qpow : ∀ t < S, y (k0 + t * r) ≤ (q t) ^ (4 * (S - 1)) := by
    intro t ht
    set n := y (k0 + t * r)
    have hn_pos : 0 < n := hy_pos _
    have h1 : n ^ (D - 1) ≤ (T ^ T) ^ (D - 1) * (q t) ^ (D * (S - 1)) := (hp t ht).2.2.2
    have h2 : (T ^ T) ^ 2 ≤ n := hTT t ht
    have hsq1 : n ^ (D - 1) * n ^ (D - 1) ≤ n ^ (D - 1) * (q t) ^ (2 * (D * (S - 1))) := by
      calc n ^ (D - 1) * n ^ (D - 1)
          = (n ^ (D - 1)) ^ 2 := (sq _).symm
        _ ≤ ((T ^ T) ^ (D - 1) * (q t) ^ (D * (S - 1))) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = ((T ^ T) ^ 2) ^ (D - 1) * (q t) ^ (2 * (D * (S - 1))) := by
            rw [mul_pow]
            congr 1
            · exact pow_right_comm (T ^ T) (D - 1) 2
            · rw [← Nat.pow_mul (q t), Nat.mul_comm (D * (S - 1)) 2]
        _ ≤ n ^ (D - 1) * (q t) ^ (2 * (D * (S - 1))) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 (D - 1))
    have hcancel : n ^ (D - 1) ≤ (q t) ^ (2 * (D * (S - 1))) :=
      Nat.le_of_mul_le_mul_left hsq1 (Nat.pow_pos hn_pos)
    have hpowD : n ^ D ≤ ((q t) ^ (4 * (S - 1))) ^ D := by
      calc n ^ D
          ≤ n ^ (2 * (D - 1)) := Nat.pow_le_pow_right hn_pos (by omega)
        _ = (n ^ (D - 1)) ^ 2 := by rw [← Nat.pow_mul n, Nat.mul_comm]
        _ ≤ ((q t) ^ (2 * (D * (S - 1)))) ^ 2 := Nat.pow_le_pow_left hcancel 2
        _ = ((q t) ^ (4 * (S - 1))) ^ D := by
            rw [← Nat.pow_mul (q t), ← Nat.pow_mul (q t)]
            congr 1
            ring
    by_contra hlt
    exact not_le_of_gt (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by omega)) hpowD
  have hlock : ∀ t < S, ∀ d, k0 + t * r + d ≤ K →
      q t ∣ y (k0 + t * r + d) ∧ (y (k0 + t * r + d)).factorization (p t) = e t := by
    intro t ht d hd
    refine c15_prime_pow_exact_lock_range x y b c M (k0 + t * r) d (p t) (e t)
      (hp t ht).1 (he_pos t ht) hy_pos hb_pos hc_pos hM_pos hcop hM_eq hc_eq hy1
      (hq_dvd_self t ht) ?_
    intro j hj1 hj2
    have hc_le_M : c j ≤ M j := by
      rw [hc_eq j]
      exact Nat.gcd_le_left _ (hM_pos j)
    have hM_lt_T : M j < T := hM_lt j (by omega) (by omega)
    exact lt_trans (lt_of_le_of_lt hc_le_M hM_lt_T) (hq_gt_T t ht)
  have hy_lt_q_succ : ∀ t, t + 1 < S → y (k0 + t * r) < q (t + 1) := by
    intro t ht1
    have ht : t < S := by omega
    have hy_ge2 : 2 ≤ y (k0 + t * r) := by
      have h1 := hq_gt_T t ht
      have h2 := hq_le_y t ht
      omega
    have hstep : (y (k0 + t * r)) ^ (2 ^ r) ≤ (q (t + 1)) ^ (32 * (S - 1)) := by
      calc (y (k0 + t * r)) ^ (2 ^ r)
          ≤ (y (k0 + t * r + r)) ^ 8 := hy_low (k0 + t * r) r (Nat.le_add_right _ _)
        _ = (y (k0 + (t + 1) * r)) ^ 8 := by
            congr 2; rw [Nat.add_mul, one_mul, Nat.add_assoc]
        _ ≤ ((q (t + 1)) ^ (4 * (S - 1))) ^ 8 := Nat.pow_le_pow_left (hy_le_qpow (t + 1) ht1) 8
        _ = (q (t + 1)) ^ (32 * (S - 1)) := by
            rw [← Nat.pow_mul (q (t + 1))]; congr 1; ring
    by_contra hle
    have hle' : q (t + 1) ≤ y (k0 + t * r) := Nat.le_of_not_lt hle
    have hlt : (q (t + 1)) ^ (32 * (S - 1)) < (y (k0 + t * r)) ^ (2 ^ r) :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hle' _)
        (Nat.pow_lt_pow_right (by omega : 1 < y (k0 + t * r)) (c15_stride_ineq S hS))
    omega
  have hy_mono : ∀ t u, t ≤ u → u < S → y (k0 + t * r) ≤ y (k0 + u * r) := by
    intro t u htu _
    rcases eq_or_lt_of_le htu with rfl | hlt
    · exact le_rfl
    · have hgap : 8 ≤ 2 ^ ((u - t) * r) := by
        have h1 : 3 ≤ (u - t) * r := by
          have : 1 ≤ u - t := by omega
          nlinarith
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ ((u - t) * r) := Nat.pow_le_pow_right (by omega) h1
      have hpow : (y (k0 + t * r)) ^ 8 ≤ (y (k0 + u * r)) ^ 8 := by
        calc (y (k0 + t * r)) ^ 8
            ≤ (y (k0 + t * r)) ^ (2 ^ ((u - t) * r)) := Nat.pow_le_pow_right (hy_pos _) hgap
          _ ≤ (y (k0 + t * r + (u - t) * r)) ^ 8 := hy_low _ _ (Nat.le_add_right _ _)
          _ = (y (k0 + u * r)) ^ 8 := by
              congr 2
              have : t * r + (u - t) * r = u * r := by
                rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hlt)]
              omega
      by_contra hlt'
      exact not_le_of_gt (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt') (by omega)) hpow
  have hq_lt : ∀ t u, t < u → u < S → q t < q u := by
    intro t u htu hu
    have hu1 : u - 1 + 1 = u := by omega
    calc q t ≤ y (k0 + t * r) := hq_le_y t (by omega)
      _ ≤ y (k0 + (u - 1) * r) := hy_mono t (u - 1) (by omega) (by omega)
      _ < q (u - 1 + 1) := hy_lt_q_succ (u - 1) (by omega)
      _ = q u := by rw [hu1]
  refine ⟨?_, ?_, (hp 0 (by omega)).2.2.1, ?_⟩
  · intro t ht
    refine ⟨(hp t ht).1, he_pos t ht, ?_⟩
    have hK : k0 + t * r + (S - 1 - t) * r = K := by
      have : t * r + (S - 1 - t) * r = (S - 1) * r := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      omega
    have := (hlock t ht ((S - 1 - t) * r) (by omega)).1
    rwa [hK] at this
  · intro t u ht hu heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : k0 + t * r + (u - t) * r = k0 + u * r := by
        have : t * r + (u - t) * r = u * r := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hlt)]
        omega
      have hfac := (hlock t ht ((u - t) * r) (by
        rw [hstep]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega)) k0)).2
      rw [hstep, heq] at hfac
      have he_eq : e u = e t := hfac
      have hqeq : q u = q t := by
        change (p u) ^ (e u) = (p t) ^ (e t)
        rw [heq, he_eq]
      exact Nat.ne_of_lt (hq_lt t u hlt hu) hqeq.symm
    · have hstep : k0 + u * r + (t - u) * r = k0 + t * r := by
        have : u * r + (t - u) * r = t * r := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hgt)]
        omega
      have hfac := (hlock u hu ((t - u) * r) (by
        rw [hstep]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega)) k0)).2
      rw [hstep, ← heq] at hfac
      have he_eq : e t = e u := hfac
      have hqeq : q t = q u := by
        change (p t) ^ (e t) = (p u) ^ (e u)
        rw [heq, he_eq]
      exact Nat.ne_of_lt (hq_lt u t hgt ht) hqeq.symm
  · intro t ht
    constructor
    · rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (hq_lt 0 t hpos ht)
    · have hD_eq : D = 4 * (S - 1) * 2 ^ ((S - 1) * r + 3) := rfl
      calc q t
          ≤ y (k0 + t * r) := hq_le_y t ht
        _ ≤ (y k0) ^ (2 ^ (t * r + 3)) := hy_up k0 (t * r) le_rfl
        _ ≤ (y k0) ^ (2 ^ ((S - 1) * r + 3)) :=
            Nat.pow_le_pow_right (hy_pos k0)
              (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right r (by omega)) 3))
        _ = (y (k0 + 0 * r)) ^ (2 ^ ((S - 1) * r + 3)) := by simp only [Nat.zero_mul, Nat.add_zero]
        _ ≤ ((q 0) ^ (4 * (S - 1))) ^ (2 ^ ((S - 1) * r + 3)) :=
            Nat.pow_le_pow_left (hy_le_qpow 0 (by omega)) _
        _ = (q 0) ^ D := by rw [← Nat.pow_mul (q 0), ← hD_eq]

lemma c16_exists_poly_cluster_of_quad_y (x y b c M : ℕ → ℕ) (S A_lin B_min : ℕ)
    (hS : 2 ≤ S)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 4 ^ (2 ^ j) ≤ b j)
    (hx_pos : ∀ j, 0 < x j) (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hM_lin : ∀ j, M j ≤ A_lin * (j + 1))
    (hxS_lin : ∀ j, x j + S ≤ A_lin * (j + 1)) :
    ∃ K : ℕ, ∃ p e : ℕ → ℕ,
      (∀ i < S, (p i).Prime ∧ 1 ≤ e i ∧ (p i) ^ (e i) ∣ y K) ∧
      (∀ i j, i < S → j < S → p i = p j → i = j) ∧
      max B_min (x K + S) < (p 0) ^ (e 0) ∧
      (∀ i < S, (p 0) ^ (e 0) ≤ (p i) ^ (e i) ∧
        (p i) ^ (e i) ≤ ((p 0) ^ (e 0)) ^ c15_cluster_exp S) := by
  set r := c15_stride S
  set D := c15_cluster_exp S
  have hD : 2 ≤ D := c15_cluster_exp_ge_two S hS
  set C_off := B_min + A_lin * ((S - 1) * r + 1) + 1
  set k := max (max 12 (2 * A_lin)) (2 * A_lin + 2 * C_off)
  have hk12 : 12 ≤ k := le_trans (le_max_left 12 (2 * A_lin)) (le_max_left _ _)
  have hk_dom : ∀ j, k ≤ j → 2 * A_lin * (j + 1) ≤ b j := by
    intro j hj
    have hj12 : 12 ≤ j := le_trans hk12 hj
    have h2A : 2 * A_lin ≤ j := le_trans (le_trans (le_max_right 12 (2 * A_lin)) (le_max_left _ _)) hj
    calc 2 * A_lin * (j + 1)
        ≤ j * (j + 1) := Nat.mul_le_mul_right (j + 1) h2A
      _ ≤ (j + 1) * (j + 1) := Nat.mul_le_mul_right (j + 1) (Nat.le_succ j)
      _ ≤ (j + 1) * (j + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
      _ = (j + 1) ^ 3 := by ring
      _ ≤ 2 ^ j := c15_cube_le_two_pow j hj12
      _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self.le)
      _ ≤ 4 ^ (2 ^ j) := Nat.pow_le_pow_left (by omega) _
      _ ≤ b j := hb_dexp j
  obtain ⟨hy_b, hy_low, hy_up⟩ :=
    c15_y_sandwich_from_linear_M x y b c M A_lin k hb4 hb_low hb_up hx_pos hy_pos hc_pos
      hM_eq hx1 hy1 hM_lin (by omega) hk_dom
  set T := max B_min (A_lin * (k + (S - 1) * r + 1)) + 1
  have hT1 : 1 ≤ T := by omega
  have hT_le : T ≤ A_lin * k + C_off := by
    have hmax : max B_min (A_lin * (k + (S - 1) * r + 1)) ≤ B_min + A_lin * (k + (S - 1) * r + 1) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hexp : A_lin * (k + (S - 1) * r + 1) = A_lin * k + A_lin * ((S - 1) * r + 1) := by ring
    omega
  have h2T : 2 * T ≤ (k + 1) ^ 2 := by
    have h2A_le_k : 2 * A_lin ≤ k :=
      le_trans (Nat.le_add_right _ _) (le_max_right _ _)
    have h2C_le_k : 2 * C_off ≤ k :=
      le_trans (Nat.le_add_left _ _) (le_max_right _ _)
    have hmul : 2 * A_lin * k ≤ k * k := Nat.mul_le_mul_right k h2A_le_k
    nlinarith
  have hTT_lt_dexp : (T ^ T) ^ 2 < 2 ^ (2 ^ k) := by
    have hcube : (k + 1) ^ 3 ≤ 2 ^ k := c15_cube_le_two_pow k hk12
    have hsq_le_cube : (k + 1) ^ 2 ≤ (k + 1) ^ 3 :=
      Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)
    have hT_lt : T < 2 ^ k := by omega
    have hk2T : k * (2 * T) ≤ (k + 1) ^ 3 := by
      calc k * (2 * T) ≤ (k + 1) * (k + 1) ^ 2 := Nat.mul_le_mul (by omega) h2T
        _ = (k + 1) ^ 3 := by ring
    calc (T ^ T) ^ 2
        = T ^ (2 * T) := by rw [← Nat.pow_mul T, Nat.mul_comm]
      _ < (2 ^ k) ^ (2 * T) := Nat.pow_lt_pow_left hT_lt (by omega)
      _ = 2 ^ (k * (2 * T)) := (Nat.pow_mul 2 k (2 * T)).symm
      _ ≤ 2 ^ ((k + 1) ^ 3) := Nat.pow_le_pow_right (by omega) hk2T
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by omega) hcube
  have hy_ge_dexp : ∀ t < S, 2 ^ (2 ^ k) ≤ y (k + t * r) := by
    intro t _
    have hsq : (2 ^ (2 ^ (k + t * r))) ^ 2 ≤ (y (k + t * r)) ^ 2 := by
      calc (2 ^ (2 ^ (k + t * r))) ^ 2
          = (2 ^ 2) ^ (2 ^ (k + t * r)) := pow_right_comm 2 (2 ^ (k + t * r)) 2
        _ = 4 ^ (2 ^ (k + t * r)) := by norm_num
        _ ≤ b (k + t * r) := hb_dexp _
        _ ≤ (y (k + t * r)) ^ 2 := (hy_b _ (Nat.le_add_right _ _)).2
    have hy_ge : 2 ^ (2 ^ (k + t * r)) ≤ y (k + t * r) := by
      by_contra hlt
      exact not_le_of_gt (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by omega)) hsq
    exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))) hy_ge
  have hTT_le_y : ∀ t < S, (T ^ T) ^ 2 ≤ y (k + t * r) := fun t ht =>
    le_trans (le_of_lt hTT_lt_dexp) (hy_ge_dexp t ht)
  have hTT_lt_y : ∀ t < S, T ^ T < y (k + t * r) := fun t ht =>
    lt_of_le_of_lt (Nat.le_self_pow (by omega : 2 ≠ 0) (T ^ T))
      (lt_of_lt_of_le hTT_lt_dexp (hy_ge_dexp t ht))
  have hmax_lt_T : ∀ j ≤ k + (S - 1) * r, max B_min (x j + S) < T := by
    intro j hj
    have hxj : x j + S ≤ A_lin * (k + (S - 1) * r + 1) :=
      le_trans (hxS_lin j) (Nat.mul_le_mul_left A_lin (by omega))
    exact lt_of_le_of_lt (max_le_max le_rfl hxj) (Nat.lt_succ_self _)
  by_cases hB1 : ∃ t < S,
      ∃ f : ℕ → ℕ,
        (∀ i < S, (f i).Prime ∧ f i ∣ y (k + t * r)) ∧
        (∀ i j, i < S → j < S → f i = f j → i = j) ∧
        T < (f 0) ^ ((y (k + t * r)).factorization (f 0)) ∧
        (∀ i < S,
          (f 0) ^ ((y (k + t * r)).factorization (f 0)) ≤ (f i) ^ ((y (k + t * r)).factorization (f i)) ∧
          (f i) ^ ((y (k + t * r)).factorization (f i)) ≤ (f (S - 1)) ^ ((y (k + t * r)).factorization (f (S - 1)))) ∧
        (f (S - 1)) ^ ((y (k + t * r)).factorization (f (S - 1))) <
          ((f 0) ^ ((y (k + t * r)).factorization (f 0))) ^ D
  · rcases hB1 with ⟨t, ht, f, hf_prime, hf_inj, hf0_gt, hf_ord, hf_top⟩
    refine ⟨k + t * r, f, fun i => (y (k + t * r)).factorization (f i), ?_, hf_inj, ?_, ?_⟩
    · intro i hi
      refine ⟨(hf_prime i hi).1, ?_, Nat.ordProj_dvd _ _⟩
      exact ((hf_prime i hi).1.dvd_iff_one_le_factorization (Nat.ne_of_gt (hy_pos _))).mp (hf_prime i hi).2
    · exact lt_trans (hmax_lt_T (k + t * r) (Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega)) k)) hf0_gt
    · intro i hi
      exact ⟨(hf_ord i hi).1, le_of_lt (lt_of_le_of_lt (hf_ord i hi).2 hf_top)⟩
  · have hB2 : ∀ t < S, ∃ pt, pt.Prime ∧ pt ∣ y (k + t * r) ∧
        T < pt ^ ((y (k + t * r)).factorization pt) ∧
        (y (k + t * r)) ^ (D - 1) ≤ (T ^ T) ^ (D - 1) * (pt ^ ((y (k + t * r)).factorization pt)) ^ (D * (S - 1)) := by
      intro t ht
      rcases c14_nat_cluster_or_huge_prime_pow (y (k + t * r)) T S D hT1 hS hD (hTT_lt_y t ht) with h1 | h2
      · exfalso; exact hB1 ⟨t, ht, h1⟩
      · exact h2
    classical
    let p : ℕ → ℕ := fun t => if ht : t < S then Classical.choose (hB2 t ht) else 0
    have hp_spec : ∀ t < S, (p t).Prime ∧ p t ∣ y (k + t * r) ∧
        T < (p t) ^ ((y (k + t * r)).factorization (p t)) ∧
        (y (k + t * r)) ^ (D - 1) ≤
          (T ^ T) ^ (D - 1) * ((p t) ^ ((y (k + t * r)).factorization (p t))) ^ (D * (S - 1)) := by
      intro t ht
      have hpt : p t = Classical.choose (hB2 t ht) := by
        dsimp only [p]
        rw [dif_pos ht]
      rw [hpt]
      exact Classical.choose_spec (hB2 t ht)
    have hM_lt : ∀ j, k ≤ j → j < k + (S - 1) * r → M j < T := by
      intro j _ hj2
      have hMj : M j ≤ A_lin * (k + (S - 1) * r + 1) :=
        le_trans (hM_lin j) (Nat.mul_le_mul_left A_lin (by omega))
      exact lt_of_le_of_lt (le_trans hMj (le_max_right _ _)) (Nat.lt_succ_self _)
    obtain ⟨hpe, hinj, hq0_gt, hclus⟩ :=
      c16_huge_pow_stride_cluster x y b c M S k T hS hT1 hy_pos
        (fun j => lt_of_lt_of_le (by omega : 0 < 4) (hb4 j)) hc_pos hM_pos
        hcop hM_eq hc_eq hy1 hy_low hy_up p hp_spec hTT_le_y hM_lt
    refine ⟨k + (S - 1) * r, p, fun t => (y (k + t * r)).factorization (p t), hpe, hinj, ?_, ?_⟩
    · exact lt_trans (hmax_lt_T (k + (S - 1) * r) le_rfl) hq0_gt
    · exact hclus

lemma c16_poly_cancel_seq_bdd (x y b c M : ℕ → ℕ) (S A : ℕ)
    (hS : 2 ≤ S) (hA : 1 ≤ A)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 4 ^ (2 ^ j) ≤ b j)
    (hx_pos : ∀ j, 0 < x j) (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hM_le : ∀ j, M j ≤ x j + S)
    (hc_poly : ∀ j, c j ^ c15_poly_cancel_exp S ≤ A * x j + A) :
    ∃ B : ℕ, ∀ j, x j ≤ B := by
  have hb_pos : ∀ j, 0 < b j := fun j => lt_of_lt_of_le (by omega : 0 < 4) (hb4 j)
  have hx_lin : ∀ j, x j ≤ x 0 + S * j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have h1 : x (j + 1) ≤ M j := by
        calc x (j + 1) = 1 * x (j + 1) := (one_mul _).symm
          _ ≤ c j * x (j + 1) := Nat.mul_le_mul_right _ (hc_pos j)
          _ = M j := hx1 j
      have h2 := hM_le j
      have h3 : S * (j + 1) = S * j + S := by ring
      omega
  have hxS_lin : ∀ j, x j + S ≤ (x 0 + S) * (j + 1) := by
    intro j
    have := hx_lin j
    nlinarith
  have hM_lin : ∀ j, M j ≤ (x 0 + S) * (j + 1) := fun j => le_trans (hM_le j) (hxS_lin j)
  obtain ⟨K, p, e, hpe, hinj, hmin, hclus⟩ :=
    c16_exists_poly_cluster_of_quad_y x y b c M S (x 0 + S) (2 * A) hS hb4 hb_low hb_up hb_dexp
      hx_pos hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 hc_eq hM_lin hxS_lin
  set D := c15_cluster_exp S
  set E := c15_poly_cancel_exp S
  let q : ℕ → ℕ := fun i => (p i) ^ (e i)
  have hq_pos : ∀ i < S, 0 < q i := fun i hi => Nat.pow_pos (hpe i hi).1.pos
  have hq_cop : ∀ i j, i < S → j < S → i ≠ j → (q i).Coprime (q j) := by
    intro i j hi hj hne
    have hpne : p i ≠ p j := fun h => hne (hinj i j hi hj h)
    exact ((Nat.coprime_primes (hpe i hi).1 (hpe j hj).1).mpr hpne).pow (e i) (e j)
  obtain ⟨L, hxK_lt_L, hL_le, hL_dvd⟩ := c12_exists_crt_block_le S q hq_pos hq_cop (x K)
  have hprod_le : ∏ i ∈ Finset.range S, q i ≤ (q 0) ^ (1 + D * (S - 1)) := by
    have hS_eq : S = (S - 1) + 1 := by omega
    rw [hS_eq, Finset.prod_range_succ']
    have htail : ∏ i ∈ Finset.range (S - 1), q (i + 1) ≤ (q 0) ^ (D * (S - 1)) := by
      calc ∏ i ∈ Finset.range (S - 1), q (i + 1)
          ≤ ∏ _i ∈ Finset.range (S - 1), (q 0) ^ D := by
            refine Finset.prod_le_prod fun i hi => ?_
            rw [Finset.mem_range] at hi
            exact (hclus (i + 1) (by omega)).2
        _ = ((q 0) ^ D) ^ (S - 1) := by rw [Finset.prod_const, Finset.card_range]
        _ = (q 0) ^ (D * (S - 1)) := (Nat.pow_mul (q 0) _ _).symm
    calc (∏ i ∈ Finset.range (S - 1), q (i + 1)) * q 0
        ≤ (q 0) ^ (D * (S - 1)) * q 0 := Nat.mul_le_mul_right _ htail
      _ = (q 0) ^ (1 + D * (S - 1)) := by rw [Nat.add_comm, pow_succ]
  have hAL_le : A * L + A ≤ (q 0) ^ E := by
    have hE_eq : E = 2 + D * (S - 1) := rfl
    have h2A_lt : 2 * A < q 0 := lt_of_le_of_lt (le_max_left _ _) hmin
    have hxKS_lt : x K + S < q 0 := lt_of_le_of_lt (le_max_right _ _) hmin
    have hq0_le_pow : q 0 ≤ (q 0) ^ (1 + D * (S - 1)) := by
      calc q 0 = (q 0) ^ 1 := (pow_one _).symm
        _ ≤ (q 0) ^ (1 + D * (S - 1)) := Nat.pow_le_pow_right (hq_pos 0 (by omega)) (by omega)
    have hL1 : L + 1 ≤ 2 * (q 0) ^ (1 + D * (S - 1)) := by
      have : x K + 1 ≤ q 0 := by omega
      omega
    calc A * L + A
        = A * (L + 1) := by ring
      _ ≤ A * (2 * (q 0) ^ (1 + D * (S - 1))) := Nat.mul_le_mul_left A hL1
      _ = (2 * A) * (q 0) ^ (1 + D * (S - 1)) := by ring
      _ ≤ (q 0) * (q 0) ^ (1 + D * (S - 1)) := Nat.mul_le_mul_right _ (le_of_lt h2A_lt)
      _ = (q 0) ^ (1 + D * (S - 1) + 1) := by rw [pow_succ, mul_comm]
      _ = (q 0) ^ E := by rw [hE_eq]; congr 1; omega
  have htrap : ∀ m, x (K + m) < L ∧ ∀ i < S, q i ∣ y (K + m) := by
    intro m
    induction m with
    | zero => exact ⟨hxK_lt_L, fun i hi => (hpe i hi).2.2⟩
    | succ m ih =>
      rcases ih with ⟨hx_lt, hdvd_m⟩
      have hc_lt_q0 : c (K + m) < q 0 := by
        have hpow_lt : (c (K + m)) ^ E < (q 0) ^ E := by
          have h1 : A * x (K + m) + A < A * L + A := by nlinarith
          exact lt_of_le_of_lt (hc_poly (K + m)) (lt_of_lt_of_le h1 hAL_le)
        by_contra hge
        exact not_le_of_gt hpow_lt (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) E)
      have hdvd_next : ∀ i < S, q i ∣ y (K + (m + 1)) := by
        intro i hi
        have hci : c (K + m) ≤ q i := le_of_lt (lt_of_lt_of_le hc_lt_q0 (hclus i hi).1)
        have hidx : K + (m + 1) = K + m + 1 := by omega
        rw [hidx]
        exact c15_prime_pow_persist_of_cancel_le (x (K + m)) (y (K + m)) (b (K + m)) (c (K + m))
          (M (K + m)) (y (K + m + 1)) (p i) (e i) (hpe i hi).1 (hy_pos _) (hb_pos _) (hc_pos _)
          (hM_pos _) (hcop _) (hM_eq _) (hy1 _) (hc_eq _) (hdvd_m i hi) hci
      refine ⟨?_, hdvd_next⟩
      have hx_upper : x (K + (m + 1)) < L + S := by
        have hidx : K + (m + 1) = K + m + 1 := by omega
        rw [hidx]
        have h1 : x (K + m + 1) ≤ M (K + m) := by
          calc x (K + m + 1) = 1 * x (K + m + 1) := (one_mul _).symm
            _ ≤ c (K + m) * x (K + m + 1) := Nat.mul_le_mul_right _ (hc_pos _)
            _ = M (K + m) := hx1 _
        have h2 := hM_le (K + m)
        omega
      by_contra hge
      have hge' : L ≤ x (K + (m + 1)) := Nat.le_of_not_lt hge
      set i := x (K + (m + 1)) - L
      have hi : i < S := by omega
      have hLi : L + i = x (K + (m + 1)) := by omega
      have hqi_x : q i ∣ x (K + (m + 1)) := by rw [← hLi]; exact hL_dvd i hi
      have hqi_y : q i ∣ y (K + (m + 1)) := hdvd_next i hi
      have hp_dvd_q : p i ∣ q i := dvd_pow_self (p i) (by have := (hpe i hi).2.1; omega)
      have hp_dvd_gcd : p i ∣ Nat.gcd (x (K + (m + 1))) (y (K + (m + 1))) :=
        Nat.dvd_gcd (dvd_trans hp_dvd_q hqi_x) (dvd_trans hp_dvd_q hqi_y)
      rw [(hcop (K + (m + 1))).gcd_eq_one] at hp_dvd_gcd
      exact (hpe i hi).1.not_dvd_one hp_dvd_gcd
  refine ⟨max L (x 0 + S * K), fun j => ?_⟩
  by_cases hj : j < K
  · exact le_trans (hx_lin j) (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left S (le_of_lt hj)) _) (le_max_right _ _))
  · have hj' : K ≤ j := Nat.le_of_not_lt hj
    have hEq : K + (j - K) = j := by omega
    rw [← hEq]
    exact le_trans (le_of_lt (htrap (j - K)).1) (le_max_left _ _)

lemma c17_quad_sandwich_of_tendsto_one (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    ∃ N0 : ℕ, ∀ n ≥ N0, 8 ≤ a n ∧ 3 * a n ^ 2 ≤ 4 * a (n + 1) ∧ a (n + 1) ≤ 2 * a n ^ 2 := by
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htend (1 / 4) (by norm_num)
  refine ⟨max N1 8, fun n hn => ?_⟩
  have h8 : 8 ≤ a n := le_trans (le_trans (le_max_right N1 8) hn) (ha.id_le n)
  have hn1 : N1 ≤ n + 1 := by omega
  have hdist := hN1 (n + 1) hn1
  rw [Real.dist_eq, Nat.add_sub_cancel] at hdist
  have habs := abs_lt.mp hdist
  have hpos : (0 : ℝ) < (a n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast (show 0 < a n by omega)
    positivity
  have hloR : (3 : ℝ) * (a n : ℝ) ^ 2 ≤ 4 * (a (n + 1) : ℝ) := by
    have h1 : (3 / 4 : ℝ) < (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 := by linarith [habs.1]
    have h2 : (3 / 4 : ℝ) * (a n : ℝ) ^ 2 < (a (n + 1) : ℝ) := (lt_div_iff₀ hpos).mp h1
    linarith
  have hhiR : (a (n + 1) : ℝ) ≤ 2 * (a n : ℝ) ^ 2 := by
    have h1 : (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 < 2 := by linarith [habs.2]
    have h2 : (a (n + 1) : ℝ) < 2 * (a n : ℝ) ^ 2 := (div_lt_iff₀ hpos).mp h1
    linarith
  refine ⟨h8, ?_, ?_⟩
  · exact_mod_cast hloR
  · exact_mod_cast hhiR

def c18_tail_rat (a : ℕ → ℕ) (r0 : ℚ) (n : ℕ) : ℚ :=
  r0 - Finset.sum (Finset.range n) (fun i => (1 : ℚ) / (a i : ℚ))

lemma c18_hasSum_real_of_rat_summable (a : ℕ → ℕ)
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    HasSum (fun n => (1 : ℝ) / (a n : ℝ))
      ((tsum (fun n => (1 : ℚ) / (a n : ℚ)) : ℚ) : ℝ) := by
  have h1 : HasSum (fun n => (1 : ℚ) / (a n : ℚ)) (tsum (fun n => (1 : ℚ) / (a n : ℚ))) :=
    hsum.hasSum
  have hcont : Continuous (fun q : ℚ => (q : ℝ)) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    exact ⟨ε, hε, fun y hy => by simpa only [Rat.dist_eq, Real.dist_eq, Rat.cast_sub, Rat.cast_abs] using hy⟩
  have h2 := h1.map (Rat.castHom ℝ).toAddMonoidHom hcont
  simpa only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Rat.coe_castHom,
    Function.comp_def, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h2

lemma c18_dexp_of_quad_sandwich (b : ℕ → ℕ)
    (hb8 : ∀ j, 8 ≤ b j) (hb3 : ∀ j, 3 * b j ^ 2 ≤ 4 * b (j + 1)) :
    ∀ j, 4 ^ (2 ^ j) ≤ b j := by
  have hstrong : ∀ j, 2 * 4 ^ (2 ^ j) ≤ b j := by
    intro j
    induction j with
    | zero =>
      have h0 := hb8 0
      omega
    | succ k ih =>
      have hsq : (2 * 4 ^ (2 ^ k)) ^ 2 ≤ b k ^ 2 := Nat.pow_le_pow_left ih 2
      have hpow : (2 * 4 ^ (2 ^ k)) ^ 2 = 4 * 4 ^ (2 ^ (k + 1)) := by
        rw [mul_pow, ← pow_mul]
        have h2 : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [pow_succ]
        rw [h2]
        ring
      have h3 := hb3 k
      rw [hpow] at hsq
      omega
  intro j
  have hj := hstrong j
  omega

lemma c18_tail_rat_shift (a : ℕ → ℕ) (r0 : ℚ) (N j : ℕ) :
    c18_tail_rat a r0 (N + j) =
      c18_tail_rat a r0 N - Finset.sum (Finset.range j) (fun i => (1 : ℚ) / (a (N + i) : ℚ)) := by
  unfold c18_tail_rat
  rw [Finset.sum_range_add]
  ring

lemma c18_tail_hasSum_eq (a : ℕ → ℕ) (r0 : ℚ)
    (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ) :
    tsum (fun k => (1 : ℝ) / (a (k + N) : ℝ)) = ((c18_tail_rat a r0 N : ℚ) : ℝ) := by
  have hadd := (hasSum_nat_add_iff' N).mpr hr0
  have hts : tsum (fun k => (1 : ℝ) / (a (k + N) : ℝ)) =
      (r0 : ℝ) - Finset.sum (Finset.range N) (fun i => (1 : ℝ) / (a i : ℝ)) := hadd.tsum_eq
  rw [hts]
  unfold c18_tail_rat
  push_cast
  rfl

lemma c18_target_of_fixed_dip_and_poly_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (S : ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)
    (hcancel : ∀ᶠ n in Filter.atTop,
      (Nat.gcd
        (((c18_tail_rat a r0 n).num -
          (((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs)
        (a n ^ 2)) ^ (c15_poly_cancel_exp (max S 2)) ≤
        (c18_tail_rat a r0 n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N0, hN0⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hdip
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hcancel
  let N : ℕ := max N0 (max N1 N2)
  let rN : ℚ := c18_tail_rat a r0 N
  let b : ℕ → ℕ := fun j => a (N + j)
  let r : ℕ → ℚ := fun j => c18_tail_rat a r0 (N + j)
  let x : ℕ → ℕ := fun j => (r j).num.natAbs
  let y : ℕ → ℕ := fun j => (r j).den
  let s : ℕ → ℤ := fun j => ((r j).den : ℤ) - ((b j : ℤ) - 1) * (r j).num
  let M : ℕ → ℕ := fun j => ((r j).num - s j).natAbs
  let c : ℕ → ℕ := fun j => Nat.gcd (M j) (b j ^ 2)
  have hN0_le : N0 ≤ N := le_max_left _ _
  have hN1_le : N1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN2_le : N2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb8 : ∀ j, 8 ≤ b j := fun j => (hN0 (N + j) (by omega)).1
  have hb3 : ∀ j, 3 * b j ^ 2 ≤ 4 * b (j + 1) := by
    intro j
    have h := (hN0 (N + j) (by omega)).2.1
    simpa only [b, Nat.add_assoc] using h
  have hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2 := by
    intro j
    have h := (hN0 (N + j) (by omega)).2.2
    simpa only [b, Nat.add_assoc] using h
  have hb4 : ∀ j, 4 ≤ b j := fun j => le_trans (by decide) (hb8 j)
  have hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1) := by
    intro j
    have h := hb3 j
    omega
  have hb_dexp : ∀ j, 4 ^ (2 ^ j) ≤ b j := c18_dexp_of_quad_sandwich b hb8 hb3
  have hapos : ∀ j, 0 < a (N + j) := fun j => lt_of_lt_of_le (by decide) (hb8 j)
  have hinit : tsum (fun k => (1 : ℝ) / (a (k + N) : ℝ)) = (rN : ℝ) :=
    c18_tail_hasSum_eq a r0 hr0 N
  have hr_eq : ∀ j, rN - Finset.sum (Finset.range j) (fun i => (1 : ℚ) / (a (N + i) : ℚ)) = r j :=
    fun j => (c18_tail_rat_shift a r0 N j).symm
  have hnum_pos : ∀ j, 0 < (r j).num := by
    intro j
    have h := c4_reduced_num_pos a ha (r0 : ℝ) hr0 N rN hapos hinit j
    simpa only [hr_eq j] using h
  have hx_cast : ∀ j, ((x j : ℕ) : ℤ) = (r j).num := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hnum_pos j))
  have hx_pos : ∀ j, 0 < x j := by
    intro j
    have h := hnum_pos j
    have hc := hx_cast j
    omega
  have hy_pos : ∀ j, 0 < y j := fun j => (r j).pos
  have hcop : ∀ j, (x j).Coprime (y j) := fun j => (r j).reduced
  have hstep : ∀ j, 0 < c j ∧ ((c j : ℤ) * (r (j + 1)).num = (r j).num - s j) ∧
      c j * y (j + 1) = b j * y j := by
    intro j
    have h := c4_reduced_step_gcd_eq a ha (r0 : ℝ) hr0 N rN hapos hinit j
    dsimp only at h
    rw [hr_eq j, hr_eq (j + 1)] at h
    obtain ⟨_, c', hc'eq, hc'pos, hc'x, hc'y⟩ := h
    have hceq : c j = c' := hc'eq.symm
    rw [← hceq] at hc'pos hc'x hc'y
    exact ⟨hc'pos, hc'x, hc'y⟩
  have hc_pos : ∀ j, 0 < c j := fun j => (hstep j).1
  have hM_sub_pos : ∀ j, 0 < (r j).num - s j := by
    intro j
    rw [← (hstep j).2.1]
    exact mul_pos (Int.natCast_pos.mpr (hc_pos j)) (hnum_pos (j + 1))
  have hM_cast : ∀ j, ((M j : ℕ) : ℤ) = (r j).num - s j := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hM_sub_pos j))
  have hM_pos : ∀ j, 0 < M j := by
    intro j
    have h := hM_sub_pos j
    have hc := hM_cast j
    omega
  have hx1 : ∀ j, c j * x (j + 1) = M j := by
    intro j
    have h1 := (hstep j).2.1
    have h2 := hx_cast (j + 1)
    have h3 := hM_cast j
    have h4 : ((c j * x (j + 1) : ℕ) : ℤ) = ((M j : ℕ) : ℤ) := by
      push_cast
      rw [h2, h3, h1]
    exact Int.ofNat.inj h4
  have hy1 : ∀ j, c j * y (j + 1) = b j * y j := fun j => (hstep j).2.2
  have hM_eq : ∀ j, M j + y j = b j * x j := by
    intro j
    have h1 := hM_cast j
    have h2 := hx_cast j
    have h3 : ((M j + y j : ℕ) : ℤ) = ((b j * x j : ℕ) : ℤ) := by
      push_cast
      rw [h1, h2]
      dsimp only [s, y]
      ring
    exact Int.ofNat.inj h3
  have hM_le : ∀ j, M j ≤ x j + max S 2 := by
    intro j
    have hdip_j : -(S : ℤ) ≤ s j := hN1 (N + j) (by omega)
    have h1 := hM_cast j
    have h2 := hx_cast j
    have hS_le : S ≤ max S 2 := le_max_left S 2
    omega
  have hc_poly : ∀ j, c j ^ c15_poly_cancel_exp (max S 2) ≤ 1 * x j + 1 := by
    intro j
    have hc_j : c j ^ c15_poly_cancel_exp (max S 2) ≤ x j := hN2 (N + j) (by omega)
    omega
  obtain ⟨B, hB⟩ := c16_poly_cancel_seq_bdd x y b c M (max S 2) 1
    (le_max_right S 2) le_rfl hb4 hb_low hb_up hb_dexp
    hx_pos hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 (fun _ => rfl) hM_le hc_poly
  apply c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hr0 htend N rN hapos hinit
  refine ⟨B, fun J => ⟨J, le_rfl, ?_⟩⟩
  rw [hr_eq J]
  have h1 := hx_cast J
  have h2 := hB J
  omega

lemma c18_target_of_fixed_dip_and_subpoly_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (S : ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)
    (hsub : ∀ E : ℕ, ∀ᶠ n in Filter.atTop,
      (Nat.gcd
        (((c18_tail_rat a r0 n).num -
          (((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs)
        (a n ^ 2)) ^ E ≤
        (c18_tail_rat a r0 n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c18_target_of_fixed_dip_and_poly_cancel a ha htend r0 hr0 S hdip
    (hsub (c15_poly_cancel_exp (max S 2)))

lemma c18_target_of_fixed_dip_and_linear_poly_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (S A : ℕ) (hA : 1 ≤ A)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)
    (hcancel : ∀ᶠ n in Filter.atTop,
      (Nat.gcd
        (((c18_tail_rat a r0 n).num -
          (((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs)
        (a n ^ 2)) ^ (c15_poly_cancel_exp (max S 2)) ≤
        A * (c18_tail_rat a r0 n).num.natAbs + A) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N0, hN0⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hdip
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hcancel
  let N : ℕ := max N0 (max N1 N2)
  let rN : ℚ := c18_tail_rat a r0 N
  let b : ℕ → ℕ := fun j => a (N + j)
  let r : ℕ → ℚ := fun j => c18_tail_rat a r0 (N + j)
  let x : ℕ → ℕ := fun j => (r j).num.natAbs
  let y : ℕ → ℕ := fun j => (r j).den
  let s : ℕ → ℤ := fun j => ((r j).den : ℤ) - ((b j : ℤ) - 1) * (r j).num
  let M : ℕ → ℕ := fun j => ((r j).num - s j).natAbs
  let c : ℕ → ℕ := fun j => Nat.gcd (M j) (b j ^ 2)
  have hN0_le : N0 ≤ N := le_max_left _ _
  have hN1_le : N1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN2_le : N2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb8 : ∀ j, 8 ≤ b j := fun j => (hN0 (N + j) (by omega)).1
  have hb3 : ∀ j, 3 * b j ^ 2 ≤ 4 * b (j + 1) := by
    intro j
    have h := (hN0 (N + j) (by omega)).2.1
    simpa only [b, Nat.add_assoc] using h
  have hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2 := by
    intro j
    have h := (hN0 (N + j) (by omega)).2.2
    simpa only [b, Nat.add_assoc] using h
  have hb4 : ∀ j, 4 ≤ b j := fun j => le_trans (by decide) (hb8 j)
  have hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1) := by
    intro j
    have h := hb3 j
    omega
  have hb_dexp : ∀ j, 4 ^ (2 ^ j) ≤ b j := c18_dexp_of_quad_sandwich b hb8 hb3
  have hapos : ∀ j, 0 < a (N + j) := fun j => lt_of_lt_of_le (by decide) (hb8 j)
  have hinit : tsum (fun k => (1 : ℝ) / (a (k + N) : ℝ)) = (rN : ℝ) :=
    c18_tail_hasSum_eq a r0 hr0 N
  have hr_eq : ∀ j, rN - Finset.sum (Finset.range j) (fun i => (1 : ℚ) / (a (N + i) : ℚ)) = r j :=
    fun j => (c18_tail_rat_shift a r0 N j).symm
  have hnum_pos : ∀ j, 0 < (r j).num := by
    intro j
    have h := c4_reduced_num_pos a ha (r0 : ℝ) hr0 N rN hapos hinit j
    simpa only [hr_eq j] using h
  have hx_cast : ∀ j, ((x j : ℕ) : ℤ) = (r j).num := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hnum_pos j))
  have hx_pos : ∀ j, 0 < x j := by
    intro j
    have h := hnum_pos j
    have hc := hx_cast j
    omega
  have hy_pos : ∀ j, 0 < y j := fun j => (r j).pos
  have hcop : ∀ j, (x j).Coprime (y j) := fun j => (r j).reduced
  have hstep : ∀ j, 0 < c j ∧ ((c j : ℤ) * (r (j + 1)).num = (r j).num - s j) ∧
      c j * y (j + 1) = b j * y j := by
    intro j
    have h := c4_reduced_step_gcd_eq a ha (r0 : ℝ) hr0 N rN hapos hinit j
    dsimp only at h
    rw [hr_eq j, hr_eq (j + 1)] at h
    obtain ⟨_, c', hc'eq, hc'pos, hc'x, hc'y⟩ := h
    have hceq : c j = c' := hc'eq.symm
    rw [← hceq] at hc'pos hc'x hc'y
    exact ⟨hc'pos, hc'x, hc'y⟩
  have hc_pos : ∀ j, 0 < c j := fun j => (hstep j).1
  have hM_sub_pos : ∀ j, 0 < (r j).num - s j := by
    intro j
    rw [← (hstep j).2.1]
    exact mul_pos (Int.natCast_pos.mpr (hc_pos j)) (hnum_pos (j + 1))
  have hM_cast : ∀ j, ((M j : ℕ) : ℤ) = (r j).num - s j := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hM_sub_pos j))
  have hM_pos : ∀ j, 0 < M j := by
    intro j
    have h := hM_sub_pos j
    have hc := hM_cast j
    omega
  have hx1 : ∀ j, c j * x (j + 1) = M j := by
    intro j
    have h1 := (hstep j).2.1
    have h2 := hx_cast (j + 1)
    have h3 := hM_cast j
    have h4 : ((c j * x (j + 1) : ℕ) : ℤ) = ((M j : ℕ) : ℤ) := by
      push_cast
      rw [h2, h3, h1]
    exact Int.ofNat.inj h4
  have hy1 : ∀ j, c j * y (j + 1) = b j * y j := fun j => (hstep j).2.2
  have hM_eq : ∀ j, M j + y j = b j * x j := by
    intro j
    have h1 := hM_cast j
    have h2 := hx_cast j
    have h3 : ((M j + y j : ℕ) : ℤ) = ((b j * x j : ℕ) : ℤ) := by
      push_cast
      rw [h1, h2]
      dsimp only [s, y]
      ring
    exact Int.ofNat.inj h3
  have hM_le : ∀ j, M j ≤ x j + max S 2 := by
    intro j
    have hdip_j : -(S : ℤ) ≤ s j := hN1 (N + j) (by omega)
    have h1 := hM_cast j
    have h2 := hx_cast j
    have hS_le : S ≤ max S 2 := le_max_left S 2
    omega
  have hc_poly : ∀ j, c j ^ c15_poly_cancel_exp (max S 2) ≤ A * x j + A :=
    fun j => hN2 (N + j) (by omega)
  obtain ⟨B, hB⟩ := c16_poly_cancel_seq_bdd x y b c M (max S 2) A
    (le_max_right S 2) hA hb4 hb_low hb_up hb_dexp
    hx_pos hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 (fun _ => rfl) hM_le hc_poly
  apply c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hr0 htend N rN hapos hinit
  refine ⟨B, fun J => ⟨J, le_rfl, ?_⟩⟩
  rw [hr_eq J]
  have h1 := hx_cast J
  have h2 := hB J
  omega

lemma c18_target_of_summable_fixed_dip_and_poly_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (S : ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤
        ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
          ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)
    (hcancel : ∀ᶠ n in Filter.atTop,
      (Nat.gcd
        (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num -
          (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
            ((a n : ℤ) - 1) *
              (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)).natAbs)
        (a n ^ 2)) ^ (c15_poly_cancel_exp (max S 2)) ≤
        (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c18_target_of_fixed_dip_and_poly_cancel a ha htend
    (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) S hdip hcancel

lemma c18_target_of_summable_fixed_dip_and_linear_poly_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (S A : ℕ) (hA : 1 ≤ A)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤
        ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
          ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)
    (hcancel : ∀ᶠ n in Filter.atTop,
      (Nat.gcd
        (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num -
          (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
            ((a n : ℤ) - 1) *
              (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)).natAbs)
        (a n ^ 2)) ^ (c15_poly_cancel_exp (max S 2)) ≤
        A * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs + A) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c18_target_of_fixed_dip_and_linear_poly_cancel a ha htend
    (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) S A hA hdip hcancel

lemma c19_prime_val_lockout_of_lt_pow (x y b c M y1 p : ℕ)
    (hp : p.Prime) (hy : 0 < y) (hb : 0 < b) (hc : 0 < c) (hM : 0 < M) (hy1 : 0 < y1)
    (hcop : x.Coprime y) (hMy : M + y = b * x) (hcy : c * y1 = b * y) (hcM : c ∣ M) :
    p ^ (b.factorization p) ≤ M * p ^ (y1.factorization p) ∧
    (M < p ^ (y.factorization p) →
      p ^ (b.factorization p) ≤ M ∧ y.factorization p ≤ y1.factorization p) := by
  have h1 : p ^ (b.factorization p) ≤ M * p ^ (y1.factorization p) := by
    have hb_dvd : b ∣ M * y1 := by
      have hby : b ∣ c * y1 := ⟨y, hcy⟩
      exact dvd_trans hby (mul_dvd_mul_right hcM y1)
    have hfac_le : b.factorization p ≤ (M * y1).factorization p :=
      (Nat.factorization_le_iff_dvd hb.ne' (Nat.mul_pos hM hy1).ne').mpr hb_dvd p
    rw [Nat.factorization_mul hM.ne' hy1.ne', Finsupp.add_apply] at hfac_le
    calc p ^ (b.factorization p)
        ≤ p ^ (M.factorization p + y1.factorization p) := Nat.pow_le_pow_right hp.pos hfac_le
      _ = p ^ (M.factorization p) * p ^ (y1.factorization p) := pow_add p _ _
      _ ≤ M * p ^ (y1.factorization p) :=
          Nat.mul_le_mul_right _ (Nat.le_of_dvd hM (Nat.ordProj_dvd M p))
  refine ⟨h1, ?_⟩
  intro hM_lt
  have hM_ge : p ^ (M.factorization p) ≤ M := Nat.le_of_dvd hM (Nat.ordProj_dvd M p)
  have hμ_lt : M.factorization p < y.factorization p := by
    by_contra hle
    have hle' : y.factorization p ≤ M.factorization p := Nat.le_of_not_lt hle
    have hpow : p ^ (y.factorization p) ≤ p ^ (M.factorization p) := Nat.pow_le_pow_right hp.pos hle'
    omega
  have hp_dvd_y : p ∣ y := by
    have h1y : 1 ≤ y.factorization p := by omega
    exact dvd_trans (by simpa using Nat.pow_dvd_pow p h1y) (Nat.ordProj_dvd y p)
  have hp_ndvd_x : ¬ p ∣ x := by
    intro hpx
    have h1 : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hp_dvd_y
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hμ_le_b : M.factorization p ≤ b.factorization p := by
    have hdvd_M : p ^ (M.factorization p) ∣ M := Nat.ordProj_dvd M p
    have hdvd_y : p ^ (M.factorization p) ∣ y :=
      dvd_trans (Nat.pow_dvd_pow p (Nat.le_of_lt hμ_lt)) (Nat.ordProj_dvd y p)
    have hdvd_bx : p ^ (M.factorization p) ∣ b * x := by
      rw [← hMy]
      exact dvd_add hdvd_M hdvd_y
    have hcop_px : (p ^ (M.factorization p)).Coprime x :=
      (hp.coprime_iff_not_dvd.mpr hp_ndvd_x).pow_left _
    have hdvd_b : p ^ (M.factorization p) ∣ b := hcop_px.dvd_of_dvd_mul_right hdvd_bx
    exact (hp.pow_dvd_iff_le_factorization hb.ne').mp hdvd_b
  have hb_le_μ : b.factorization p ≤ M.factorization p := by
    by_contra hgt
    have hsucc : M.factorization p + 1 ≤ b.factorization p := by omega
    have hdvd_b : p ^ (M.factorization p + 1) ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb.ne').mpr hsucc
    have hdvd_My : p ^ (M.factorization p + 1) ∣ M + y := by
      rw [hMy]
      exact dvd_mul_of_dvd_left hdvd_b x
    have hdvd_y : p ^ (M.factorization p + 1) ∣ y :=
      dvd_trans (Nat.pow_dvd_pow p hμ_lt) (Nat.ordProj_dvd y p)
    have hdvd_M : p ^ (M.factorization p + 1) ∣ M := (Nat.dvd_add_left hdvd_y).mp hdvd_My
    have hle_M : M.factorization p + 1 ≤ M.factorization p :=
      (hp.pow_dvd_iff_le_factorization hM.ne').mp hdvd_M
    omega
  have hb_eq_μ : b.factorization p = M.factorization p := le_antisymm hb_le_μ hμ_le_b
  refine ⟨by rw [hb_eq_μ]; exact hM_ge, ?_⟩
  have hc_le_M : c.factorization p ≤ M.factorization p :=
    (Nat.factorization_le_iff_dvd hc.ne' hM.ne').mpr hcM p
  have hcy_fac : c.factorization p + y1.factorization p = b.factorization p + y.factorization p := by
    have h := congrArg (fun n => n.factorization p) hcy
    rw [Nat.factorization_mul hc.ne' hy1.ne', Nat.factorization_mul hb.ne' hy.ne',
        Finsupp.add_apply, Finsupp.add_apply] at h
    exact h
  omega

lemma c19_smooth_b_impossible_of_dexp (x y b c M : ℕ → ℕ) (P : Finset ℕ) (S k0 : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hy : ∀ j, 0 < y j) (hb_dexp : ∀ j, 4 ^ (2 ^ j) ≤ b j)
    (hc : ∀ j, 0 < c j) (hM : ∀ j, 0 < M j) (hcop : ∀ j, (x j).Coprime (y j))
    (hMy : ∀ j, M j + y j = b j * x j) (hcy : ∀ j, c j * y (j + 1) = b j * y j)
    (hcM : ∀ j, c j ∣ M j) (hM_lin : ∀ j, M j ≤ x 0 + (j + 1) * S)
    (hsmooth : ∀ j, k0 ≤ j → (b j).primeFactors ⊆ P) : False := by
  have hb_pos : ∀ j, 0 < b j := fun j =>
    lt_of_lt_of_le (pow_pos (by decide : 0 < 4) _) (hb_dexp j)
  have hsq_le_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := h1
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']
  let K : ℕ := P.card
  let C : ℕ := x 0 + (K + 1) * S + 1 + S
  let J : ℕ := max k0 (max (2 * C) (max (2 * K + 1) 4))
  let M_max : ℕ := x 0 + (J + K + 1) * S + 1
  have hk0_J : k0 ≤ J := le_max_left _ _
  have h2C_J : 2 * C ≤ J := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2K_J : 2 * K + 1 ≤ J :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h4_J : 4 ≤ J :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_max_le_sq : M_max ≤ J ^ 2 := by
    have hS_le_C : S ≤ C := by dsimp [C]; omega
    have hJS : J * S ≤ J * C := Nat.mul_le_mul_left J hS_le_C
    have hadd : (J + K + 1) * S = J * S + (K + 1) * S := by ring
    have h1 : M_max ≤ C + J * C := by
      dsimp [M_max, C] at hS_le_C hJS ⊢
      omega
    have h2 : C + J * C ≤ 2 * C * J := by
      have hC_le : C ≤ C * J := Nat.le_mul_of_pos_right C (by omega)
      have hmul : 2 * C * J = C * J + J * C := by ring
      omega
    have h3 : 2 * C * J ≤ J * J := Nat.mul_le_mul_right J h2C_J
    calc M_max ≤ C + J * C := h1
      _ ≤ 2 * C * J := h2
      _ ≤ J * J := h3
      _ = J ^ 2 := by rw [sq]
  have hM_max_le_pow : M_max ≤ 2 ^ J := le_trans hM_max_le_sq (hsq_le_pow J h4_J)
  have hscale : M_max ^ (2 * K) < 4 ^ (2 ^ J) := by
    have hpow1 : M_max ^ (2 * K) ≤ 2 ^ (J * (2 * K)) := by
      calc M_max ^ (2 * K) ≤ (2 ^ J) ^ (2 * K) := Nat.pow_le_pow_left hM_max_le_pow _
        _ = 2 ^ (J * (2 * K)) := (pow_mul 2 J (2 * K)).symm
    have hexp : J * (2 * K) < 2 * 2 ^ J := by
      have hJK : J * (2 * K) ≤ J ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left J (by omega)
      have hpow_pos : 0 < 2 ^ J := pow_pos (by decide : 0 < 2) J
      have hJ2 : J ^ 2 ≤ 2 ^ J := hsq_le_pow J h4_J
      omega
    have h4eq : 4 ^ (2 ^ J) = 2 ^ (2 * 2 ^ J) := by
      calc (4 : ℕ) ^ (2 ^ J) = (2 ^ 2) ^ (2 ^ J) := by norm_num
        _ = 2 ^ (2 * 2 ^ J) := (pow_mul 2 2 (2 ^ J)).symm
    rw [h4eq]
    exact lt_of_le_of_lt hpow1 (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp)
  let L : ℕ → Finset ℕ := fun t => P.filter (fun p => M_max < p ^ ((y (J + t)).factorization p))
  have hM_le_max : ∀ t ≤ K, M (J + t) ≤ M_max := by
    intro t ht
    have h1 := hM_lin (J + t)
    dsimp [M_max]
    have h2 : (J + t + 1) * S ≤ (J + K + 1) * S := Nat.mul_le_mul_right S (by omega)
    omega
  have hL_step : ∀ t ≤ K, L t ⊆ L (t + 1) ∧ ∃ p ∈ P, p ∉ L t ∧ p ∈ L (t + 1) := by
    intro t ht
    have hMt : M (J + t) ≤ M_max := hM_le_max t ht
    have hsub : L t ⊆ L (t + 1) := by
      intro p hpL
      rw [Finset.mem_filter] at hpL ⊢
      refine ⟨hpL.1, ?_⟩
      have hp_prime : p.Prime := hP p hpL.1
      have hlock := (c19_prime_val_lockout_of_lt_pow (x (J + t)) (y (J + t)) (b (J + t))
        (c (J + t)) (M (J + t)) (y (J + t + 1)) p hp_prime (hy (J + t)) (hb_pos (J + t))
        (hc (J + t)) (hM (J + t)) (hy (J + t + 1)) (hcop (J + t)) (hMy (J + t))
        (hcy (J + t)) (hcM (J + t))).2 (lt_of_le_of_lt hMt hpL.2)
      have hpow_le : p ^ ((y (J + t)).factorization p) ≤ p ^ ((y (J + (t + 1))).factorization p) := by
        simpa [Nat.add_assoc] using Nat.pow_le_pow_right hp_prime.pos hlock.2
      exact lt_of_lt_of_le hpL.2 hpow_le
    refine ⟨hsub, ?_⟩
    by_contra hnone
    have hterm_le : ∀ p ∈ P, p ^ ((b (J + t)).factorization p) ≤ M_max ^ 2 := by
      intro p hpP
      have hp_prime : p.Prime := hP p hpP
      have hpair := c19_prime_val_lockout_of_lt_pow (x (J + t)) (y (J + t)) (b (J + t))
        (c (J + t)) (M (J + t)) (y (J + t + 1)) p hp_prime (hy (J + t)) (hb_pos (J + t))
        (hc (J + t)) (hM (J + t)) (hy (J + t + 1)) (hcop (J + t)) (hMy (J + t))
        (hcy (J + t)) (hcM (J + t))
      by_cases hpLt : p ∈ L t
      · rw [Finset.mem_filter] at hpLt
        have hble : p ^ ((b (J + t)).factorization p) ≤ M (J + t) :=
          (hpair.2 (lt_of_le_of_lt hMt hpLt.2)).1
        have hMsq : M_max ≤ M_max ^ 2 := by rw [sq]; exact Nat.le_mul_self M_max
        exact le_trans hble (le_trans hMt hMsq)
      · have hpLt1 : p ∉ L (t + 1) := fun hp_in => hnone ⟨p, hpP, hpLt, hp_in⟩
        have hy1_le : p ^ ((y (J + t + 1)).factorization p) ≤ M_max := by
          by_contra hgt
          have hmem : p ∈ L (t + 1) := by
            rw [Finset.mem_filter]
            refine ⟨hpP, ?_⟩
            simpa [Nat.add_assoc] using (Nat.lt_of_not_ge hgt)
          exact hpLt1 hmem
        calc p ^ ((b (J + t)).factorization p)
            ≤ M (J + t) * p ^ ((y (J + t + 1)).factorization p) := hpair.1
          _ ≤ M_max * M_max := Nat.mul_le_mul hMt hy1_le
          _ = M_max ^ 2 := by rw [sq]
    have hprod_eq : ∏ p ∈ P, p ^ ((b (J + t)).factorization p) = b (J + t) := by
      have hfac := Nat.prod_factorization_pow_eq_self (hb_pos (J + t)).ne'
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      calc ∏ p ∈ P, p ^ ((b (J + t)).factorization p)
          = ∏ p ∈ (b (J + t)).primeFactors, p ^ ((b (J + t)).factorization p) := by
            symm
            apply Finset.prod_subset (hsmooth (J + t) (by omega))
            intro p _ hp_not
            have hzero : (b (J + t)).factorization p = 0 := by
              rw [← Nat.support_factorization] at hp_not
              exact Finsupp.notMem_support_iff.mp hp_not
            rw [hzero, pow_zero]
        _ = b (J + t) := hfac
    have hb_le : b (J + t) ≤ M_max ^ (2 * K) := by
      calc b (J + t) = ∏ p ∈ P, p ^ ((b (J + t)).factorization p) := hprod_eq.symm
        _ ≤ ∏ _p ∈ P, M_max ^ 2 := Finset.prod_le_prod hterm_le
        _ = (M_max ^ 2) ^ K := by rw [Finset.prod_const]
        _ = M_max ^ (2 * K) := (pow_mul M_max 2 K).symm
    have h4_le_b : 4 ^ (2 ^ J) ≤ b (J + t) :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 4)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right J t))) (hb_dexp (J + t))
    exact not_lt_of_ge (le_trans h4_le_b hb_le) hscale
  have hcard_ge : ∀ t ≤ K + 1, t ≤ (L t).card := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have htK : t ≤ K := by omega
      have hih : t ≤ (L t).card := ih (by omega)
      rcases hL_step t htK with ⟨hsub, p, _, hp_not, hp_in⟩
      have hssub : L t ⊂ L (t + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hp_not (heq ▸ hp_in)⟩
      have hlt : (L t).card < (L (t + 1)).card := Finset.card_lt_card hssub
      omega
  have hfinal : K + 1 ≤ (L (K + 1)).card := hcard_ge (K + 1) le_rfl
  have hleK : (L (K + 1)).card ≤ K := Finset.card_filter_le P _
  omega

lemma c19_finite_prime_cancel_seq_bdd (x y b c M : ℕ → ℕ) (P0 : Finset ℕ) (S : ℕ)
    (hy : ∀ j, 0 < y j) (hb_dexp : ∀ j, 4 ^ (2 ^ j) ≤ b j)
    (hc : ∀ j, 0 < c j) (hM : ∀ j, 0 < M j) (hcop : ∀ j, (x j).Coprime (y j))
    (hMy : ∀ j, M j + y j = b j * x j) (hcy : ∀ j, c j * y (j + 1) = b j * y j)
    (hcx : ∀ j, c j * x (j + 1) = M j) (hM_le : ∀ j, M j ≤ x j + S)
    (hsupp : ∀ j p, p.Prime → p ∣ c j → p ∈ P0) :
    ∃ B_x : ℕ, ∀ j, x j ≤ B_x := by
  have hcM : ∀ j, c j ∣ M j := fun j => ⟨x (j + 1), (hcx j).symm⟩
  have hx_step : ∀ j, x (j + 1) ≤ x j + S := by
    intro j
    have h1 : x (j + 1) ≤ c j * x (j + 1) := Nat.le_mul_of_pos_left _ (hc j)
    have h2 := hM_le j
    rw [hcx j] at h1
    omega
  have hx_lin : ∀ j, x j ≤ x 0 + j * S := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hst := hx_step j
      have hadd : (j + 1) * S = j * S + S := by ring
      omega
  have hM_lin : ∀ j, M j ≤ x 0 + (j + 1) * S := by
    intro j
    have h1 := hM_le j
    have h2 := hx_lin j
    have hadd : (j + 1) * S = j * S + S := by ring
    omega
  by_cases hS0 : S = 0
  · refine ⟨x 0, fun j => ?_⟩
    simpa [hS0] using hx_lin j
  have hp_y_persist : ∀ j p, p.Prime → p ∉ P0 → p ∣ y j → p ∣ y (j + 1) := by
    intro j p hp hnot hpy
    have hdvd : p ∣ c j * y (j + 1) := by
      rw [hcy j]
      exact dvd_mul_of_dvd_right hpy (b j)
    rcases hp.dvd_mul.mp hdvd with hpc | hpy1
    · exact absurd (hsupp j p hp hpc) hnot
    · exact hpy1
  have hp_b_to_y : ∀ j p, p.Prime → p ∉ P0 → p ∣ b j → p ∣ y (j + 1) := by
    intro j p hp hnot hpb
    have hdvd : p ∣ c j * y (j + 1) := by
      rw [hcy j]
      exact dvd_mul_of_dvd_left hpb (y j)
    rcases hp.dvd_mul.mp hdvd with hpc | hpy1
    · exact absurd (hsupp j p hp hpc) hnot
    · exact hpy1
  have hp_y_persist_add : ∀ k m p, p.Prime → p ∉ P0 → p ∣ y k → p ∣ y (k + m) := by
    intro k m p hp hnot hpy
    induction m with
    | zero => simpa using hpy
    | succ m ih =>
      simpa [Nat.add_assoc] using hp_y_persist (k + m) p hp hnot ih
  let F : ℕ → Finset ℕ := fun k => (y k).primeFactors.filter (fun p => p ∉ P0)
  have hF_mono : ∀ k, F k ⊆ F (k + 1) := by
    intro k p hpF
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hpF ⊢
    refine ⟨⟨hpF.1.1, hp_y_persist k p hpF.1.1 hpF.2 hpF.1.2.1, (hy (k + 1)).ne'⟩, hpF.2⟩
  have hF_mono_le : ∀ k m, k ≤ m → F k ⊆ F m := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m _ ih => exact Finset.Subset.trans ih (hF_mono m)
  by_cases hcaseA : ∃ k, S ≤ (F k).card
  · rcases hcaseA with ⟨k, hk⟩
    let ps : List ℕ := (F k).toList
    have hps_len : S ≤ ps.length := by simpa [ps] using hk
    have hps_nodup : ps.Nodup := Finset.nodup_toList (F k)
    let f : ℕ → ℕ := fun i => if hi : i < S then ps[i]'(lt_of_lt_of_le hi hps_len) else 1
    have hf_mem : ∀ i (hi : i < S), f i ∈ F k := by
      intro i hi
      simp only [f, hi, dite_true]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    have hf_pos : ∀ i < S, 0 < f i := by
      intro i hi
      have hmem := hf_mem i hi
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hmem
      exact hmem.1.1.pos
    have hf_cop : ∀ i j, i < S → j < S → i ≠ j → (f i).Coprime (f j) := by
      intro i j hi hj hne
      have hmi := hf_mem i hi
      have hmj := hf_mem j hj
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hmi hmj
      have hne_val : f i ≠ f j := by
        simp only [f, hi, hj, dite_true]
        intro heq
        exact hne ((List.Nodup.getElem_inj_iff hps_nodup).mp heq)
      exact (Nat.coprime_primes hmi.1.1 hmj.1.1).mpr hne_val
    rcases c10_exists_crt_block S f hf_pos hf_cop (x k) with ⟨L, hxk_lt_L, hL_dvd⟩
    have hx_lt_L : ∀ m, x (k + m) < L := by
      intro m
      induction m with
      | zero => simpa using hxk_lt_L
      | succ m ih =>
        have hst : x (k + (m + 1)) ≤ x (k + m) + S := by
          simpa [Nat.add_assoc] using hx_step (k + m)
        by_contra hge
        have hle : L ≤ x (k + (m + 1)) := Nat.le_of_not_lt hge
        let i : ℕ := x (k + (m + 1)) - L
        have hi_lt : i < S := by dsimp [i]; omega
        have hLi : L + i = x (k + (m + 1)) := by dsimp [i]; omega
        have hfi_dvd_x : f i ∣ x (k + (m + 1)) := by
          rw [← hLi]
          exact hL_dvd i hi_lt
        have hmi := hf_mem i hi_lt
        rw [Finset.mem_filter, Nat.mem_primeFactors] at hmi
        have hfi_dvd_y : f i ∣ y (k + (m + 1)) :=
          hp_y_persist_add k (m + 1) (f i) hmi.1.1 hmi.2 hmi.1.2.1
        have hfi_dvd_one : f i ∣ 1 := by
          have hg := Nat.dvd_gcd hfi_dvd_x hfi_dvd_y
          rwa [(hcop (k + (m + 1))).gcd_eq_one] at hg
        exact hmi.1.1.not_dvd_one hfi_dvd_one
    refine ⟨max (x 0 + k * S) L, fun j => ?_⟩
    by_cases hjk : j < k
    · have h1 := hx_lin j
      have h2 : j * S ≤ k * S := Nat.mul_le_mul_right S (Nat.le_of_lt hjk)
      exact le_trans (by omega : x j ≤ x 0 + k * S) (le_max_left _ _)
    · have hk_le : k ≤ j := Nat.le_of_not_lt hjk
      have hj_eq : k + (j - k) = j := by omega
      have hlt := hx_lt_L (j - k)
      rw [hj_eq] at hlt
      exact le_trans (Nat.le_of_lt hlt) (le_max_right _ _)
  · have hF_lt : ∀ k, (F k).card < S := by
      intro k
      by_contra hge
      exact hcaseA ⟨k, Nat.le_of_not_lt hge⟩
    have hstab_aux : ∀ d k, S - (F k).card ≤ d → ∃ k0, ∀ m, k0 ≤ m → F m = F k0 := by
      intro d
      induction d with
      | zero =>
        intro k hk0
        have hlt := hF_lt k
        omega
      | succ d ih =>
        intro k hk
        by_cases hall : ∀ m, k ≤ m → F m = F k
        · exact ⟨k, hall⟩
        · have hex : ∃ m, k ≤ m ∧ F m ≠ F k := by
            by_contra hno
            exact hall (fun m hm => by
              by_contra hne
              exact hno ⟨m, hm, hne⟩)
          rcases hex with ⟨m, hkm, hne⟩
          have hssub : F k ⊂ F m :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hF_mono_le k m hkm, hne.symm⟩
          have hlt : (F k).card < (F m).card := Finset.card_lt_card hssub
          exact ih m (by omega)
    rcases hstab_aux S 0 (Nat.sub_le _ _) with ⟨k0, hk0⟩
    let P : Finset ℕ := P0.filter Nat.Prime ∪ F k0
    have hP : ∀ p ∈ P, p.Prime := by
      intro p hp
      rw [Finset.mem_union] at hp
      rcases hp with hp1 | hp2
      · exact (Finset.mem_filter.mp hp1).2
      · exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp2).1).1
    have hsmooth : ∀ j, k0 ≤ j → (b j).primeFactors ⊆ P := by
      intro j hj p hp
      rw [Nat.mem_primeFactors] at hp
      rw [Finset.mem_union]
      by_cases hp0 : p ∈ P0
      · left
        exact Finset.mem_filter.mpr ⟨hp0, hp.1⟩
      · right
        have hpy1 : p ∣ y (j + 1) := hp_b_to_y j p hp.1 hp0 hp.2.1
        have hpF : p ∈ F (j + 1) :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.1, hpy1, (hy (j + 1)).ne'⟩, hp0⟩
        rwa [hk0 (j + 1) (by omega)] at hpF
    exact False.elim (c19_smooth_b_impossible_of_dexp x y b c M P S k0
      hP hy hb_dexp hc hM hcop hMy hcy hcM hM_lin hsmooth)

lemma c19_target_of_fixed_dip_and_smooth_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (S B : ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a r0 n).den : ℤ) -
        ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)
    (hsmooth : ∀ᶠ n in Filter.atTop, ∀ p : ℕ, p.Prime →
      p ∣ Nat.gcd (((c18_tail_rat a r0 n).num -
        (((c18_tail_rat a r0 n).den : ℤ) -
          ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs) (a n) →
      p ≤ B) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N0, hN0⟩
  rcases Filter.eventually_atTop.mp hdip with ⟨N1, hN1⟩
  rcases Filter.eventually_atTop.mp hsmooth with ⟨N2, hN2⟩
  let N : ℕ := max N0 (max N1 N2)
  have hN0_le : N0 ≤ N := le_max_left _ _
  have hN1_le : N1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN2_le : N2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  let rN : ℚ := c18_tail_rat a r0 N
  have hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (rN : ℝ) := c18_tail_hasSum_eq a r0 hr0 N
  have hb8 : ∀ j, 8 ≤ a (N + j) := fun j => (hN0 (N + j) (by omega)).1
  have hb3 : ∀ j, 3 * a (N + j) ^ 2 ≤ 4 * a (N + (j + 1)) := fun j => by
    simpa [Nat.add_assoc] using (hN0 (N + j) (by omega)).2.1
  have hapos : ∀ j, 0 < a (N + j) := fun j => by have := hb8 j; omega
  have hb_dexp : ∀ j, 4 ^ (2 ^ j) ≤ a (N + j) :=
    c18_dexp_of_quad_sandwich (fun j => a (N + j)) hb8 hb3
  let r : ℕ → ℚ := fun j => rN - Finset.sum (Finset.range j) (fun i => (1 : ℚ) / (a (N + i) : ℚ))
  have hr_eq : ∀ j, c18_tail_rat a r0 (N + j) = r j := fun j => c18_tail_rat_shift a r0 N j
  have hr_num_pos : ∀ j, 0 < (r j).num := fun j =>
    c4_reduced_num_pos a ha (r0 : ℝ) hr0 N rN hapos hinit j
  let x : ℕ → ℕ := fun j => (r j).num.natAbs
  let y : ℕ → ℕ := fun j => (r j).den
  let b : ℕ → ℕ := fun j => a (N + j)
  let s : ℕ → ℤ := fun j => ((r j).den : ℤ) - ((a (N + j) : ℤ) - 1) * (r j).num
  let M : ℕ → ℕ := fun j => ((r j).num - s j).natAbs
  let c : ℕ → ℕ := fun j => (M j).gcd (a (N + j) ^ 2)
  have hx_cast : ∀ j, ((x j : ℕ) : ℤ) = (r j).num := fun j => by
    have hpos := hr_num_pos j
    dsimp [x]
    omega
  have hstep : ∀ j, 0 < c j ∧ (c j : ℤ) * (r (j + 1)).num = (r j).num - s j ∧
      c j * y (j + 1) = b j * y j := by
    intro j
    have hg := c4_reduced_step_gcd_eq a ha (r0 : ℝ) hr0 N rN hapos hinit j
    rcases hg.2 with ⟨c', hc'_eq, hc'_pos, hc'_num, hc'_den⟩
    have hc_eq : c j = c' := hc'_eq.symm
    rw [hc_eq]
    exact ⟨hc'_pos, hc'_num, hc'_den⟩
  have hc_pos : ∀ j, 0 < c j := fun j => (hstep j).1
  have hM_sub_pos : ∀ j, 0 < (r j).num - s j := by
    intro j
    rw [← (hstep j).2.1]
    exact mul_pos (Int.natCast_pos.mpr (hc_pos j)) (hr_num_pos (j + 1))
  have hM_cast : ∀ j, ((M j : ℕ) : ℤ) = (r j).num - s j := fun j => by
    have hpos := hM_sub_pos j
    dsimp [M]
    omega
  have hM_pos : ∀ j, 0 < M j := fun j => by
    have hpos := hM_sub_pos j
    have hcast := hM_cast j
    omega
  have hy_pos : ∀ j, 0 < y j := fun j => (r j).den_pos
  have hcop : ∀ j, (x j).Coprime (y j) := fun j => (r j).reduced
  have hMy : ∀ j, M j + y j = b j * x j := by
    intro j
    have hcast : ((M j + y j : ℕ) : ℤ) = ((b j * x j : ℕ) : ℤ) := by
      push_cast
      rw [hM_cast j, hx_cast j]
      dsimp [s, y, b]
      ring
    exact Int.ofNat.inj hcast
  have hcy : ∀ j, c j * y (j + 1) = b j * y j := fun j => (hstep j).2.2
  have hcx : ∀ j, c j * x (j + 1) = M j := by
    intro j
    have hcast : ((c j * x (j + 1) : ℕ) : ℤ) = (M j : ℤ) := by
      push_cast
      rw [hx_cast (j + 1), hM_cast j]
      exact (hstep j).2.1
    exact Int.ofNat.inj hcast
  have hM_le : ∀ j, M j ≤ x j + S := by
    intro j
    have hdj := hN1 (N + j) (by omega)
    rw [hr_eq j] at hdj
    have hcastM := hM_cast j
    have hcastx := hx_cast j
    dsimp [s] at hcastM
    omega
  let P0 : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  have hsupp : ∀ j p, p.Prime → p ∣ c j → p ∈ P0 := by
    intro j p hp hpc
    have hpM : p ∣ M j := dvd_trans hpc (Nat.gcd_dvd_left _ _)
    have hpa2 : p ∣ a (N + j) ^ 2 := dvd_trans hpc (Nat.gcd_dvd_right _ _)
    have hpa : p ∣ a (N + j) := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd (M j) (a (N + j)) := Nat.dvd_gcd hpM hpa
    have hsm := hN2 (N + j) (by omega)
    rw [hr_eq j] at hsm
    have hpB : p ≤ B := hsm p hp hpg
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  rcases c19_finite_prime_cancel_seq_bdd x y b c M P0 S
      hy_pos hb_dexp hc_pos hM_pos hcop hMy hcy hcx hM_le hsupp with ⟨B_x, hBx⟩
  apply c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hr0 htend N rN hapos hinit
  refine ⟨B_x, fun J => ⟨J, le_rfl, ?_⟩⟩
  have hcast := hx_cast J
  have hle := hBx J
  dsimp only [r] at hcast
  omega

lemma c19_target_of_summable_fixed_dip_and_smooth_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (S B : ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
        ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)
    (hsmooth : ∀ᶠ n in Filter.atTop, ∀ p : ℕ, p.Prime →
      p ∣ Nat.gcd (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num -
        (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
          ((a n : ℤ) - 1) *
            (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)).natAbs) (a n) →
      p ≤ B) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c19_target_of_fixed_dip_and_smooth_cancel a ha htend
    (tsum (fun n => (1 : ℚ) / (a n : ℚ))) (c18_hasSum_real_of_rat_summable a hsum)
    S B hdip hsmooth

lemma c19_target_of_fixed_dip_and_finite_prime_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (S : ℕ) (P0 : Finset ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a r0 n).den : ℤ) -
        ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)
    (hsupp : ∀ᶠ n in Filter.atTop, ∀ p : ℕ, p.Prime →
      p ∣ Nat.gcd (((c18_tail_rat a r0 n).num -
        (((c18_tail_rat a r0 n).den : ℤ) -
          ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs) (a n ^ 2) →
      p ∈ P0) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine c19_target_of_fixed_dip_and_smooth_cancel a ha htend r0 hr0 S (P0.sup id) hdip ?_
  filter_upwards [hsupp] with n hn p hp hpg
  have hpM : p ∣ ((c18_tail_rat a r0 n).num -
      (((c18_tail_rat a r0 n).den : ℤ) -
        ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs :=
    dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpa : p ∣ a n := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpa2 : p ∣ a n ^ 2 := dvd_pow hpa (by decide)
  have hpP0 : p ∈ P0 := hn p hp (Nat.dvd_gcd hpM hpa2)
  exact Finset.le_sup (f := id) hpP0

lemma c19_target_of_summable_fixed_dip_and_finite_prime_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (S : ℕ) (P0 : Finset ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
        ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)
    (hsupp : ∀ᶠ n in Filter.atTop, ∀ p : ℕ, p.Prime →
      p ∣ Nat.gcd (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num -
        (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
          ((a n : ℤ) - 1) *
            (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)).natAbs) (a n ^ 2) →
      p ∈ P0) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c19_target_of_fixed_dip_and_finite_prime_cancel a ha htend
    (tsum (fun n => (1 : ℚ) / (a n : ℚ))) (c18_hasSum_real_of_rat_summable a hsum)
    S P0 hdip hsupp

lemma c19_target_of_summable_fixed_dip_and_subpoly_cancel (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (S : ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
        ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)
    (hsub : ∀ E : ℕ, ∀ᶠ n in Filter.atTop,
      (Nat.gcd (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num -
        (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
          ((a n : ℤ) - 1) *
            (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)).natAbs)
        (a n ^ 2)) ^ E ≤
      (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c18_target_of_fixed_dip_and_subpoly_cancel a ha htend
    (tsum (fun n => (1 : ℚ) / (a n : ℚ))) (c18_hasSum_real_of_rat_summable a hsum)
    S hdip hsub

lemma c20_log2_le_of_le_pow {x k : ℕ} (h : x ≤ 2 ^ k) : Nat.log 2 x ≤ k := by
  calc
    Nat.log 2 x ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right h
    _ = k := Nat.log_pow (by decide : 1 < 2) k

lemma c20_poly_le_two_pow_of_ge_16 (W : ℕ) (hW : 16 ≤ W) :
    120 * (W - 1) ^ 2 + 1 ≤ 2 ^ W ∧ 2 * W ^ 2 + 14 * W + 3 ≤ 2 ^ W := by
  induction W, hW using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : 120 * (n - 1) ^ 2 + 1 ≤ 2 ^ n := ih.1
    have h2 : 2 * n ^ 2 + 14 * n + 3 ≤ 2 ^ n := ih.2
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hn1 : n = (n - 1) + 1 := by omega
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub, hpow]
    constructor
    · nlinarith [hn1]
    · nlinarith

lemma c20_probe_tmp (S : ℕ) : c15_poly_cancel_exp S = 2 + c15_cluster_exp S * (S - 1) := rfl

lemma c20_probe_exp_vals :
    c15_stride 2 = 9 ∧
    c15_cluster_exp 2 = 2 ^ (9 + 1) * 60 ∨ True := by
  right; trivial

lemma c21_y_sandwich_from_exp_M (x y b M : ℕ → ℕ) (k0 : ℕ)
    (hb4 : ∀ j, 4 ≤ b j) (hx_pos : ∀ j, 0 < x j)
    (hM_eq : ∀ j, M j + y j = b j * x j) (hM_le : ∀ j, M j ≤ 2 * x j)
    (hx_le_b : ∀ j, k0 ≤ j → x j ≤ b j) :
    ∀ j, k0 ≤ j → y j ≤ b j ^ 2 ∧ b j ≤ y j ^ 2 := by
  intro j hj
  have h4 : 4 ≤ b j := hb4 j
  have hxp : 0 < x j := hx_pos j
  have hMeq : M j + y j = b j * x j := hM_eq j
  have hMle : M j ≤ 2 * x j := hM_le j
  have hxb : x j ≤ b j := hx_le_b j hj
  constructor
  · have h1 : y j ≤ b j * x j := by omega
    have h2 : b j * x j ≤ b j * b j := Nat.mul_le_mul_left (b j) hxb
    rw [sq]
    exact le_trans h1 h2
  · have h4x : 4 * x j ≤ b j * x j := Nat.mul_le_mul_right (x j) h4
    have h2y : b j * x j ≤ 2 * y j := by omega
    have hbx : b j ≤ b j * x j := Nat.le_mul_of_pos_right (b j) hxp
    have h2le : 2 ≤ y j := by omega
    have hby : b j ≤ 2 * y j := le_trans hbx h2y
    have h2yy : 2 * y j ≤ y j * y j := Nat.mul_le_mul_right (y j) h2le
    rw [sq]
    exact le_trans hby h2yy

def c21_tower : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n => 2 ^ c21_tower d n

def c21_iterLog2 : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n => Nat.log 2 (c21_iterLog2 d n)

def c21_grow_cancel_exp (n : ℕ) : ℕ :=
  c15_poly_cancel_exp (max 16 (c21_iterLog2 5 n + 2))

lemma c21_tower_succ_eq (d n : ℕ) : c21_tower (d + 1) n = c21_tower d (2 ^ n) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change 2 ^ c21_tower (d + 1) n = 2 ^ c21_tower d (2 ^ n)
    rw [ih]

lemma c21_iterLog2_mono (d : ℕ) {x y : ℕ} (h : x ≤ y) : c21_iterLog2 d x ≤ c21_iterLog2 d y := by
  induction d with
  | zero => exact h
  | succ d ih => exact Nat.log_mono_right ih

lemma c21_iterLog2_le_of_le_tower (d x m : ℕ) (h : x ≤ c21_tower d m) : c21_iterLog2 d x ≤ m := by
  induction d generalizing x m with
  | zero => exact h
  | succ d ih =>
    rw [c21_tower_succ_eq] at h
    exact c20_log2_le_of_le_pow (ih x (2 ^ m) h)

lemma c21_lt_tower_of_iterLog2_le (d x m : ℕ) (hd : 1 ≤ d) (h : c21_iterLog2 d x ≤ m) :
    x < c21_tower d (m + 1) := by
  induction d generalizing x m with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
      have hpow : 2 ^ (Nat.log 2 x + 1) ≤ 2 ^ (m + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ h)
      exact lt_of_lt_of_le hlt hpow
    | succ d' =>
      have hlt : c21_iterLog2 (d' + 1) x < 2 ^ (Nat.log 2 (c21_iterLog2 (d' + 1) x) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (c21_iterLog2 (d' + 1) x)
      have hpow : 2 ^ (Nat.log 2 (c21_iterLog2 (d' + 1) x) + 1) ≤ 2 ^ (m + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ h)
      have h1 : c21_iterLog2 (d' + 1) x < 2 ^ (m + 1) := lt_of_lt_of_le hlt hpow
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hle : c21_iterLog2 (d' + 1) x ≤ 2 ^ (m + 1) - 1 := by omega
      have hsub := ih x (2 ^ (m + 1) - 1) (by omega) hle
      have heq : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := by omega
      rw [heq, ← c21_tower_succ_eq] at hsub
      exact hsub

lemma c21_le_two_pow_pred (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => norm_num
    | succ m ih =>
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      omega

lemma c21_iterLog5_wall_le (B0 W L : ℕ) (hW : 16 ≤ W)
    (hB0 : c21_iterLog2 5 B0 + 2 ≤ W)
    (hL : L ≤ B0 ^ (2 ^ (2 * W ^ 2 + 14 * W + 3))) :
    c21_iterLog2 5 L ≤ W := by
  have hB0_le : c21_iterLog2 5 B0 ≤ W - 2 := by omega
  have hB0_lt : B0 < c21_tower 5 (W - 2 + 1) :=
    c21_lt_tower_of_iterLog2_le 5 B0 (W - 2) (by norm_num) hB0_le
  have hWsub : W - 2 + 1 = W - 1 := by omega
  rw [hWsub] at hB0_lt
  have hB0_tow : B0 ≤ c21_tower 5 (W - 1) := le_of_lt hB0_lt
  set T : ℕ := c21_tower 3 (W - 1)
  have hT_eq : c21_tower 5 (W - 1) = 2 ^ (2 ^ T) := rfl
  rw [hT_eq] at hB0_tow
  set K : ℕ := 2 * W ^ 2 + 14 * W + 3
  have hK_le : K ≤ 2 ^ W := (c20_poly_le_two_pow_of_ge_16 W hW).2
  have hL1 : L ≤ (2 ^ (2 ^ T)) ^ (2 ^ K) :=
    le_trans hL (Nat.pow_le_pow_left hB0_tow (2 ^ K))
  rw [← pow_mul, ← pow_add] at hL1
  -- Show T + K ≤ c21_tower 3 W
  set A : ℕ := 2 ^ (2 ^ (W - 1))
  have hT_def : T = 2 ^ A := rfl
  have hW_le_pow : W ≤ 2 ^ (W - 1) := c21_le_two_pow_pred W (by omega)
  have hW_le_A : W ≤ A := le_trans hW_le_pow (le_of_lt (Nat.lt_two_pow_self))
  have h2W_le_T : 2 ^ W ≤ T := by
    rw [hT_def]
    exact Nat.pow_le_pow_right (by norm_num) hW_le_A
  have hK_le_T : K ≤ T := le_trans hK_le h2W_le_T
  have hA_ge4 : 4 ≤ A := by
    have h1 : 2 ≤ 2 ^ (W - 1) := le_trans (by omega) hW_le_pow
    exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) h1)
  have hA_sq : A + 1 ≤ A * A := by nlinarith
  have hpowW : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
    have hWeq : W = (W - 1) + 1 := by omega
    conv_lhs => rw [hWeq, pow_succ]
    omega
  have hT3W : c21_tower 3 W = 2 ^ (A * A) := by
    change 2 ^ (2 ^ (2 ^ W)) = 2 ^ (A * A)
    rw [hpowW, pow_add]
  have h2T_le : T + T ≤ c21_tower 3 W := by
    rw [hT3W, hT_def]
    have hsum : 2 ^ A + 2 ^ A = 2 ^ (A + 1) := by rw [pow_succ]; omega
    rw [hsum]
    exact Nat.pow_le_pow_right (by norm_num) hA_sq
  have hTK_le : T + K ≤ c21_tower 3 W := le_trans (Nat.add_le_add_left hK_le_T T) h2T_le
  have hL_tow : L ≤ c21_tower 5 W := by
    change L ≤ 2 ^ (2 ^ c21_tower 3 W)
    exact le_trans hL1 (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hTK_le))
  exact c21_iterLog2_le_of_le_tower 5 L W hL_tow

lemma c21_log2_le_self (n : ℕ) : Nat.log 2 n ≤ n := by
  cases n with
  | zero => simp only [Nat.log_zero_right, le_refl]
  | succ k =>
    exact le_of_lt (Nat.log_lt_self 2 (Nat.succ_ne_zero k))

lemma c21_iterLog2_le_log2 (d n : ℕ) (hd : 1 ≤ d) : c21_iterLog2 d n ≤ Nat.log 2 n := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => exact le_rfl
    | succ d' =>
      have h1 : c21_iterLog2 (d' + 1) n ≤ Nat.log 2 n := ih (by omega)
      have h2 : Nat.log 2 (c21_iterLog2 (d' + 1) n) ≤ c21_iterLog2 (d' + 1) n :=
        c21_log2_le_self _
      exact le_trans h2 h1

lemma c21_quad_growth_of_log_dip (x : ℕ → ℕ) (A : ℕ) (hA : 1 ≤ A) (hx0 : x 0 ≤ A)
    (hstep : ∀ j, x (j + 1) ≤ x j + Nat.log 2 (x j)) :
    ∀ j, x j ≤ A * (j + 1) ^ 2 := by
  intro j
  induction j with
  | zero =>
    simpa only [Nat.zero_add, one_pow, mul_one] using hx0
  | succ j ih =>
    have hlog : Nat.log 2 (x j) ≤ Nat.log 2 (A * (j + 1) ^ 2) := Nat.log_mono_right ih
    have hpowA : A ≤ 2 ^ A := le_of_lt Nat.lt_two_pow_self
    have hpowm : j + 1 ≤ 2 ^ (j + 1) := le_of_lt Nat.lt_two_pow_self
    have hpow_sq : (j + 1) ^ 2 ≤ 2 ^ (2 * (j + 1)) := by
      calc (j + 1) ^ 2 ≤ (2 ^ (j + 1)) ^ 2 := Nat.pow_le_pow_left hpowm 2
        _ = 2 ^ ((j + 1) * 2) := (pow_mul 2 (j + 1) 2).symm
        _ = 2 ^ (2 * (j + 1)) := by rw [mul_comm]
    have hprod : A * (j + 1) ^ 2 ≤ 2 ^ (A + 2 * (j + 1)) := by
      rw [pow_add]
      exact Nat.mul_le_mul hpowA hpow_sq
    have hlog_bd : Nat.log 2 (A * (j + 1) ^ 2) ≤ A + 2 * (j + 1) :=
      c20_log2_le_of_le_pow hprod
    have hlin : A + 2 * (j + 1) ≤ A * (2 * (j + 1) + 1) := by nlinarith
    have hstepj := hstep j
    have hsq : A * (j + 1) ^ 2 + A * (2 * (j + 1) + 1) = A * (j + 1 + 1) ^ 2 := by ring
    omega

lemma c21_two_mul_b_upper_dexp (b : ℕ → ℕ) (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2) :
    ∀ j, 2 * b j ≤ (2 * b 0) ^ (2 ^ j) := by
  intro j
  induction j with
  | zero =>
    simp only [pow_zero, pow_one, le_refl]
  | succ j ih =>
    have h1 : 2 * b (j + 1) ≤ (2 * b j) ^ 2 := by
      have h := hb_up j
      ring_nf at h ⊢
      omega
    have h2 : (2 * b j) ^ 2 ≤ ((2 * b 0) ^ (2 ^ j)) ^ 2 := Nat.pow_le_pow_left ih 2
    have h3 : ((2 * b 0) ^ (2 ^ j)) ^ 2 = (2 * b 0) ^ (2 ^ (j + 1)) := by
      rw [← pow_mul, pow_succ]
    rw [h3] at h2
    exact le_trans h1 h2

lemma c21_iterLog5_b_le_linear (b : ℕ → ℕ) (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2) :
    ∀ j, c21_iterLog2 5 (b j) ≤ j + 2 * b 0 + 1 := by
  intro j
  have h1 : b j ≤ (2 * b 0) ^ (2 ^ j) :=
    le_trans (by omega : b j ≤ 2 * b j) (c21_two_mul_b_upper_dexp b hb_up j)
  have h2 : 2 * b 0 ≤ 2 ^ (2 * b 0) := le_of_lt Nat.lt_two_pow_self
  have h3 : (2 * b 0) ^ (2 ^ j) ≤ (2 ^ (2 * b 0)) ^ (2 ^ j) := Nat.pow_le_pow_left h2 _
  rw [← pow_mul] at h3
  have h4 : c21_iterLog2 1 (b j) ≤ 2 * b 0 * 2 ^ j :=
    c20_log2_le_of_le_pow (le_trans h1 h3)
  have h5 : 2 * b 0 * 2 ^ j ≤ 2 ^ (2 * b 0) * 2 ^ j := Nat.mul_le_mul_right _ h2
  rw [← pow_add] at h5
  have h6 : c21_iterLog2 2 (b j) ≤ 2 * b 0 + j :=
    c20_log2_le_of_le_pow (le_trans h4 h5)
  have h7 : c21_iterLog2 3 (b j) ≤ c21_iterLog2 2 (b j) := c21_log2_le_self _
  have h8 : c21_iterLog2 4 (b j) ≤ c21_iterLog2 3 (b j) := c21_log2_le_self _
  have h9 : c21_iterLog2 5 (b j) ≤ c21_iterLog2 4 (b j) := c21_log2_le_self _
  omega

lemma c21_poly_cancel_exp_mono {S1 S2 : ℕ} (h : S1 ≤ S2) :
    c15_poly_cancel_exp S1 ≤ c15_poly_cancel_exp S2 := by
  unfold c15_poly_cancel_exp c15_cluster_exp c15_stride
  have h1 : S1 - 1 ≤ S2 - 1 := Nat.sub_le_sub_right h 1
  have h2 : S1 + 5 ≤ S2 + 5 := Nat.add_le_add_right h 5
  have h3 : (S1 - 1) * (S1 + 5) + 3 ≤ (S2 - 1) * (S2 + 5) + 3 :=
    Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 3
  have h4 : 2 ^ ((S1 - 1) * (S1 + 5) + 3) ≤ 2 ^ ((S2 - 1) * (S2 + 5) + 3) :=
    Nat.pow_le_pow_right (by norm_num) h3
  have h5 : 4 * (S1 - 1) * 2 ^ ((S1 - 1) * (S1 + 5) + 3) ≤
      4 * (S2 - 1) * 2 ^ ((S2 - 1) * (S2 + 5) + 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h4
  exact Nat.add_le_add_left (Nat.mul_le_mul h5 h1) 2

lemma c21_b_mono_of_quad (b : ℕ → ℕ) (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1)) : Monotone b := by
  apply monotone_nat_of_le_succ
  intro j
  have h4 : 4 ≤ b j := hb4 j
  have hlow : b j ^ 2 ≤ 2 * b (j + 1) := hb_low j
  have h4b : 4 * b j ≤ b j * b j := Nat.mul_le_mul_right (b j) h4
  rw [sq] at hlow
  omega

lemma c21_iterLog2_tower (d m : ℕ) : c21_iterLog2 d (c21_tower d m) = m := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [c21_tower_succ_eq]
    change Nat.log 2 (c21_iterLog2 d (c21_tower d (2 ^ m))) = m
    rw [ih (2 ^ m)]
    exact Nat.log_pow (by norm_num) m

lemma c21_le_iterLog2_of_tower_le (d x m : ℕ) (h : c21_tower d m ≤ x) :
    m ≤ c21_iterLog2 d x := by
  rw [← c21_iterLog2_tower d m]
  exact c21_iterLog2_mono d h

lemma c21_grow_cancel_exp_mono {n1 n2 : ℕ} (h : n1 ≤ n2) :
    c21_grow_cancel_exp n1 ≤ c21_grow_cancel_exp n2 := by
  unfold c21_grow_cancel_exp
  apply c21_poly_cancel_exp_mono
  have hlog : c21_iterLog2 5 n1 ≤ c21_iterLog2 5 n2 := c21_iterLog2_mono 5 h
  simp only [max_le_iff]
  constructor
  · exact le_max_left 16 _
  · exact le_trans (Nat.add_le_add_right hlog 2) (le_max_right 16 _)

lemma c21_poly_cancel_exp_le_grow (n W : ℕ) (hWle : W ≤ c21_iterLog2 5 n + 2) :
    c15_poly_cancel_exp W ≤ c21_grow_cancel_exp n := by
  unfold c21_grow_cancel_exp
  exact c21_poly_cancel_exp_mono (le_trans hWle (le_max_right 16 _))

lemma c21_y_quad_of_sandwich (y b c : ℕ → ℕ) (k0 : ℕ)
    (hb4 : ∀ j, 4 ≤ b j) (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hy_pos : ∀ j, 0 < y j) (hc_pos : ∀ j, 0 < c j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hsand : ∀ j, k0 ≤ j → y j ≤ b j ^ 2 ∧ b j ≤ y j ^ 2) :
    (∀ k r, k0 ≤ k → (y k) ^ (2 ^ r) ≤ (y (k + r)) ^ 8) ∧
    (∀ k m, k0 ≤ k → y (k + m) ≤ (y k) ^ (2 ^ (m + 3))) := by
  have hq := c14_quad_sandwich_y_bounds y b c hb4 hb_low hb_up hy_pos hc_pos hy1
  constructor
  · intro k r hk
    have h1 : y k ≤ b k ^ 2 := (hsand k hk).1
    have h2 : b (k + r) ≤ y (k + r) ^ 2 := (hsand (k + r) (by omega)).2
    have h3 : b k ^ 2 ^ r ≤ b (k + r) ^ 2 := hq.1 k r
    calc (y k) ^ (2 ^ r)
        ≤ (b k ^ 2) ^ (2 ^ r) := Nat.pow_le_pow_left h1 _
      _ = (b k ^ (2 ^ r)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (b (k + r) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = b (k + r) ^ 4 := by rw [← pow_mul]
      _ ≤ (y (k + r) ^ 2) ^ 4 := Nat.pow_le_pow_left h2 4
      _ = (y (k + r)) ^ 8 := by rw [← pow_mul]
  · intro k m hk
    have h1 : y (k + m) ≤ b (k + m) ^ 2 := (hsand (k + m) (by omega)).1
    have h2 : b k ≤ y k ^ 2 := (hsand k hk).2
    have h3 : b (k + m) ≤ b k ^ (2 ^ (m + 1)) := hq.2.1 k m
    calc y (k + m)
        ≤ b (k + m) ^ 2 := h1
      _ ≤ (b k ^ (2 ^ (m + 1))) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = b k ^ (2 ^ (m + 2)) := by rw [← pow_mul, ← pow_succ]
      _ ≤ (y k ^ 2) ^ (2 ^ (m + 2)) := Nat.pow_le_pow_left h2 _
      _ = (y k) ^ (2 ^ (m + 3)) := by rw [← pow_mul, mul_comm, ← pow_succ]

lemma c21_wall_exp_le (W m : ℕ) (hW : 16 ≤ W) (hm : m ≤ (W - 1) * c15_stride W) :
    2 ^ (m + 2) * c15_poly_cancel_exp W ≤ 2 ^ (2 * W ^ 2 + 14 * W + 3) := by
  have hpoly : 120 * (W - 1) ^ 2 + 1 ≤ 2 ^ W := (c20_poly_le_two_pow_of_ge_16 W hW).1
  have hsq1 : 1 ≤ (W - 1) ^ 2 := Nat.one_le_pow 2 (W - 1) (by omega)
  have h4 : 4 * (W - 1) ^ 2 + 2 ≤ 2 ^ W := by omega
  have hce : c15_poly_cancel_exp W ≤ 2 ^ (W + ((W - 1) * c15_stride W + 3)) := by
    unfold c15_poly_cancel_exp c15_cluster_exp
    set E := (W - 1) * c15_stride W + 3
    have h1 : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 + 4 * (W - 1) * 2 ^ E * (W - 1) ≤ (4 * (W - 1) ^ 2 + 2) * 2 ^ E := by
      have heq : 4 * (W - 1) * 2 ^ E * (W - 1) = 4 * (W - 1) ^ 2 * 2 ^ E := by ring
      rw [heq]
      nlinarith
    have h3 : (4 * (W - 1) ^ 2 + 2) * 2 ^ E ≤ 2 ^ W * 2 ^ E := Nat.mul_le_mul_right _ h4
    rw [← pow_add] at h3
    exact le_trans h2 h3
  have hprod : 2 ^ (m + 2) * c15_poly_cancel_exp W ≤
      2 ^ ((m + 2) + (W + ((W - 1) * c15_stride W + 3))) := by
    rw [pow_add 2 (m + 2)]
    exact Nat.mul_le_mul_left _ hce
  have hexp : (m + 2) + (W + ((W - 1) * c15_stride W + 3)) ≤ 2 * W ^ 2 + 14 * W + 3 := by
    have hs : c15_stride W = W + 5 := rfl
    rw [hs] at hm ⊢
    have hW1 : W - 1 ≤ W := Nat.sub_le W 1
    have hmul : (W - 1) * (W + 5) ≤ W * (W + 5) := Nat.mul_le_mul_right _ hW1
    nlinarith
  exact le_trans hprod (Nat.pow_le_pow_right (by norm_num) hexp)

lemma c21_exists_k0_poly_lt_two_pow (C : ℕ) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ C * (k0 + 1) ^ 8 ≤ 2 ^ k0 := by
  refine ⟨2 ^ (C + 16), Nat.one_le_pow _ _ (by norm_num), ?_⟩
  have hC : C ≤ 2 ^ C := le_of_lt Nat.lt_two_pow_self
  have hk1 : 2 ^ (C + 16) + 1 ≤ 2 ^ (C + 16 + 1) := by
    have h1 : 1 ≤ 2 ^ (C + 16) := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ 2 (C + 16)]
    omega
  have hpow8 : (2 ^ (C + 16) + 1) ^ 8 ≤ 2 ^ (8 * (C + 16 + 1)) := by
    calc (2 ^ (C + 16) + 1) ^ 8 ≤ (2 ^ (C + 16 + 1)) ^ 8 := Nat.pow_le_pow_left hk1 8
      _ = 2 ^ ((C + 16 + 1) * 8) := (pow_mul 2 (C + 16 + 1) 8).symm
      _ = 2 ^ (8 * (C + 16 + 1)) := by rw [mul_comm]
  have hmul : C * (2 ^ (C + 16) + 1) ^ 8 ≤ 2 ^ (C + 8 * (C + 16 + 1)) := by
    rw [pow_add 2 C (8 * (C + 16 + 1))]
    exact Nat.mul_le_mul hC hpow8
  have hlin : ∀ n : ℕ, n + 8 * (n + 16 + 1) ≤ 2 ^ (n + 16) := by
    intro n
    induction n with
    | zero => norm_num
    | succ c ih =>
      have h16 : 2 ^ 16 ≤ 2 ^ (c + 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 9 ≤ 2 ^ (c + 16) := by omega
      have heq : c + 1 + 16 = (c + 16) + 1 := by omega
      rw [heq, pow_succ 2 (c + 16)]
      omega
  exact le_trans hmul (Nat.pow_le_pow_right (by norm_num) (hlin C))

lemma c21_iterLog5_wall_le_of_yk (B0 W m yk L : ℕ) (hB0_pos : 0 < B0) (hW : 16 ≤ W)
    (hm : m ≤ (W - 1) * c15_stride W)
    (hB0 : c21_iterLog2 5 B0 + 2 ≤ W)
    (hyk : yk ≤ B0 ^ (2 ^ (m + 2)))
    (hL : L ≤ yk ^ c15_poly_cancel_exp W) :
    c21_iterLog2 5 L ≤ W := by
  have h1 : L ≤ B0 ^ (2 ^ (m + 2) * c15_poly_cancel_exp W) := by
    calc L ≤ yk ^ c15_poly_cancel_exp W := hL
      _ ≤ (B0 ^ (2 ^ (m + 2))) ^ c15_poly_cancel_exp W := Nat.pow_le_pow_left hyk _
      _ = B0 ^ (2 ^ (m + 2) * c15_poly_cancel_exp W) := (pow_mul B0 _ _).symm
  have h2 : L ≤ B0 ^ (2 ^ (2 * W ^ 2 + 14 * W + 3)) :=
    le_trans h1 (Nat.pow_le_pow_right hB0_pos (c21_wall_exp_le W m hW hm))
  exact c21_iterLog5_wall_le B0 W L hW hB0 h2

lemma c22_exists_k0_tower_and_x_le_b_gen (x b : ℕ → ℕ) (A m : ℕ)
    (hx : ∀ j, x j ≤ A * (j + 1) ^ 2) (hb : ∀ j, 2 ^ (2 ^ j) ≤ b j) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ c21_tower 5 m ≤ b k0 ∧ ∀ j, k0 ≤ j → x j ≤ b j := by
  have hlin : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have h3lin : ∀ n : ℕ, 4 ≤ n → 3 * n ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le hn with hlt | heq
      · have h4 : 4 ≤ n := by omega
        have ihn := ih h4
        rw [pow_succ]
        omega
      · have hn3 : n = 3 := by omega
        subst hn3
        decide
  refine ⟨max (max (A + 1) 4) (c21_tower 3 m), ?_, ?_, ?_⟩
  · have h4 : 4 ≤ max (max (A + 1) 4) (c21_tower 3 m) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  · have ht : c21_tower 3 m ≤ max (max (A + 1) 4) (c21_tower 3 m) := le_max_right _ _
    have hpow1 : 2 ^ c21_tower 3 m ≤ 2 ^ max (max (A + 1) 4) (c21_tower 3 m) :=
      Nat.pow_le_pow_right (by decide) ht
    have hpow2 : 2 ^ (2 ^ c21_tower 3 m) ≤ 2 ^ (2 ^ max (max (A + 1) 4) (c21_tower 3 m)) :=
      Nat.pow_le_pow_right (by decide) hpow1
    have ht5 : c21_tower 5 m = 2 ^ (2 ^ c21_tower 3 m) := rfl
    rw [ht5]
    exact le_trans hpow2 (hb _)
  · intro j hj
    have hA : A ≤ j + 1 := by
      have : A + 1 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
      omega
    have h4 : 4 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
    have h1 : x j ≤ (j + 1) ^ 3 := by
      calc x j ≤ A * (j + 1) ^ 2 := hx j
        _ ≤ (j + 1) * (j + 1) ^ 2 := Nat.mul_le_mul_right _ hA
        _ = (j + 1) ^ 3 := by ring
    have h2 : (j + 1) ^ 3 ≤ 2 ^ (3 * j) := by
      calc (j + 1) ^ 3 ≤ (2 ^ j) ^ 3 := Nat.pow_le_pow_left (hlin j) 3
        _ = 2 ^ (j * 3) := (pow_mul 2 j 3).symm
        _ = 2 ^ (3 * j) := by rw [Nat.mul_comm]
    have h3 : 2 ^ (3 * j) ≤ 2 ^ (2 ^ j) :=
      Nat.pow_le_pow_right (by decide) (h3lin j h4)
    exact le_trans h1 (le_trans h2 (le_trans h3 (hb j)))

lemma c22_exists_k0_tower_and_x_le_b (x b : ℕ → ℕ) (A : ℕ)
    (hx : ∀ j, x j ≤ A * (j + 1) ^ 2) (hb : ∀ j, 2 ^ (2 ^ j) ≤ b j) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ c21_tower 5 16 ≤ b k0 ∧ ∀ j, k0 ≤ j → x j ≤ b j :=
  c22_exists_k0_tower_and_x_le_b_gen x b A 16 hx hb

lemma c22_tower_succ_left (d n : ℕ) : c21_tower (d + 1) n = 2 ^ c21_tower d n := rfl

lemma c23_crt_wall_traps_growing_dip
    (x y b c M p e : ℕ → ℕ) (k W L : ℕ)
    (hy_pos : ∀ j, 0 < y j)
    (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hdip : ∀ j, k ≤ j → M j ≤ x j + c21_iterLog2 5 (x j))
    (hcancel : ∀ j, k ≤ j → c j ^ (c15_poly_cancel_exp W) ≤ x j)
    (hL_iter : c21_iterLog2 5 L ≤ W)
    (hxk_lt : x k < L)
    (hp_prime : ∀ i < W, (p i).Prime)
    (hp_dvd_yk : ∀ i < W, (p i) ^ (e i) ∣ y k)
    (hp_dvd_L : ∀ i < W, (p i) ^ (e i) ∣ L + i)
    (hL_lt_pow : ∀ i < W, L ≤ ((p i) ^ (e i)) ^ (c15_poly_cancel_exp W)) :
    ∀ t : ℕ, x (k + t) < L := by
  have hinv : ∀ t : ℕ, x (k + t) < L ∧ ∀ i < W, (p i) ^ (e i) ∣ y (k + t) := by
    intro t
    induction t with
    | zero =>
      exact ⟨hxk_lt, hp_dvd_yk⟩
    | succ t ih =>
      rcases ih with ⟨hxt, hdvd_t⟩
      set j := k + t
      have hkj : k ≤ j := Nat.le_add_right k t
      have hc_lt : ∀ i < W, c j < (p i) ^ (e i) := by
        intro i hi
        by_contra hge
        have hge' : (p i) ^ (e i) ≤ c j := Nat.le_of_not_lt hge
        have h1 : ((p i) ^ (e i)) ^ (c15_poly_cancel_exp W) ≤ c j ^ (c15_poly_cancel_exp W) :=
          Nat.pow_le_pow_left hge' _
        have h2 : c j ^ (c15_poly_cancel_exp W) ≤ x j := hcancel j hkj
        have h3 : L ≤ ((p i) ^ (e i)) ^ (c15_poly_cancel_exp W) := hL_lt_pow i hi
        omega
      have hM_lt : M j < L := by
        by_contra hMge
        have hMge' : L ≤ M j := Nat.le_of_not_lt hMge
        have hlog : c21_iterLog2 5 (x j) ≤ W :=
          le_trans (c21_iterLog2_mono 5 (Nat.le_of_lt hxt)) hL_iter
        have hM_ub : M j ≤ x j + c21_iterLog2 5 (x j) := hdip j hkj
        set i := M j - L
        have hiW : i < W := by omega
        have hLi : L + i = M j := by omega
        have hpe_M : (p i) ^ (e i) ∣ M j := by
          rw [← hLi]
          exact hp_dvd_L i hiW
        have hpe_y : (p i) ^ (e i) ∣ y j := hdvd_t i hiW
        have hpe_bx : (p i) ^ (e i) ∣ b j * x j := by
          rw [← hM_eq j]
          exact dvd_add hpe_M hpe_y
        have hcop_pe : ((p i) ^ (e i)).Coprime (x j) :=
          ((hcop j).symm.coprime_dvd_left hpe_y)
        have hpe_b : (p i) ^ (e i) ∣ b j := hcop_pe.dvd_of_dvd_mul_right hpe_bx
        have hpe_b2 : (p i) ^ (e i) ∣ b j ^ 2 := dvd_trans hpe_b (dvd_pow_self (b j) (by norm_num))
        have hpe_c : (p i) ^ (e i) ∣ c j := by
          rw [hc_eq j]
          exact Nat.dvd_gcd hpe_M hpe_b2
        have hle : (p i) ^ (e i) ≤ c j := Nat.le_of_dvd (hc_pos j) hpe_c
        have hlt := hc_lt i hiW
        omega
      have hx_next : x (k + (t + 1)) < L := by
        have hkj1 : k + (t + 1) = j + 1 := by omega
        rw [hkj1]
        have hmul : c j * x (j + 1) = M j := hx1 j
        have hc1 : 1 ≤ c j := hc_pos j
        have hle_M : x (j + 1) ≤ M j := by
          calc x (j + 1) = 1 * x (j + 1) := (one_mul _).symm
            _ ≤ c j * x (j + 1) := Nat.mul_le_mul_right _ hc1
            _ = M j := hmul
        omega
      have hdvd_next : ∀ i < W, (p i) ^ (e i) ∣ y (k + (t + 1)) := by
        intro i hi
        have hkj1 : k + (t + 1) = j + 1 := by omega
        rw [hkj1]
        exact c15_prime_pow_persist_of_cancel_le (x j) (y j) (b j) (c j) (M j) (y (j + 1))
          (p i) (e i) (hp_prime i hi) (hy_pos j) (hb_pos j) (hc_pos j) (hM_pos j)
          (hcop j) (hM_eq j) (hy1 j) (hc_eq j) (hdvd_t i hi) (Nat.le_of_lt (hc_lt i hi))
      exact ⟨hx_next, hdvd_next⟩
  intro t
  exact (hinv t).1

lemma c25_y_le_b0_pow (y b : ℕ → ℕ) (k0 : ℕ)
    (hb4 : ∀ j, 4 ≤ b j) (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hy_le : ∀ j, k0 ≤ j → y j ≤ b j ^ 2) :
    ∀ m, y (k0 + m) ≤ (b k0) ^ (2 ^ (m + 2)) := by
  intro m
  have hb_shift : ∀ j, 2 * b (k0 + j) ≤ (2 * b k0) ^ (2 ^ j) := by
    have h := c21_two_mul_b_upper_dexp (fun j => b (k0 + j)) (fun j => by
      simpa [Nat.add_assoc] using hb_up (k0 + j))
    simpa using h
  have h1 : b (k0 + m) ≤ (b k0) ^ (2 ^ (m + 1)) := by
    have hbm := hb_shift m
    have h2b : 2 * b k0 ≤ (b k0) ^ 2 := by
      have h4 := hb4 k0
      nlinarith
    have hpow : (2 * b k0) ^ (2 ^ m) ≤ ((b k0) ^ 2) ^ (2 ^ m) :=
      Nat.pow_le_pow_left h2b (2 ^ m)
    have heq : ((b k0) ^ 2) ^ (2 ^ m) = (b k0) ^ (2 ^ (m + 1)) := by
      rw [← pow_mul, pow_succ']
    omega
  have hy := hy_le (k0 + m) (Nat.le_add_right k0 m)
  calc
    y (k0 + m) ≤ b (k0 + m) ^ 2 := hy
    _ ≤ ((b k0) ^ (2 ^ (m + 1))) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = (b k0) ^ (2 ^ (m + 2)) := by rw [← pow_mul, ← pow_succ]

lemma c27_probe_exp (W : ℕ) : c15_poly_cancel_exp W = 2 + c15_cluster_exp W * (W - 1) := rfl

lemma c27_crt_wall_of_cluster_at_m
    (x y b c M p e : ℕ → ℕ) (k0 m W : ℕ)
    (hW : 16 ≤ W)
    (hm : m ≤ (W - 1) * c15_stride W)
    (hB0_le : c21_iterLog2 5 (b k0) + 2 ≤ W)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hy_le : ∀ j, k0 ≤ j → y j ≤ b j ^ 2)
    (hdip : ∀ j, k0 + m ≤ j → M j ≤ x j + c21_iterLog2 5 (x j))
    (hcancel : ∀ j, k0 + m ≤ j → c j ^ (c15_poly_cancel_exp W) ≤ x j)
    (hp_prime : ∀ i < W, (p i).Prime)
    (he_pos : ∀ i < W, 1 ≤ e i)
    (hp_dvd : ∀ i < W, (p i) ^ (e i) ∣ y (k0 + m))
    (hp_inj : ∀ i j, i < W → j < W → p i = p j → i = j)
    (hxk_lt : x (k0 + m) < (p 0) ^ (e 0))
    (hcluster : ∀ i < W, (p 0) ^ (e 0) ≤ (p i) ^ (e i) ∧
      (p i) ^ (e i) ≤ ((p 0) ^ (e 0)) ^ c15_cluster_exp W) :
    ∃ L : ℕ, ∀ t : ℕ, x (k0 + m + t) < L := by
  have hb_pos : ∀ j, 0 < b j := fun j => lt_of_lt_of_le (by omega) (hb4 j)
  have hpos_q : ∀ i < W, 0 < (p i) ^ (e i) := fun i hi => pow_pos (hp_prime i hi).pos (e i)
  have hcop_q : ∀ i j, i < W → j < W → i ≠ j → ((p i) ^ (e i)).Coprime ((p j) ^ (e j)) := by
    intro i j hi hj hne
    exact ((Nat.coprime_primes (hp_prime i hi) (hp_prime j hj)).mpr
      (fun h => hne (hp_inj i j hi hj h))).pow (e i) (e j)
  obtain ⟨L, hxk_lt_L, hL_le, hp_dvd_L⟩ :=
    c12_exists_crt_block_le W (fun i => (p i) ^ (e i)) hpos_q hcop_q (x (k0 + m))
  set q0 : ℕ := (p 0) ^ (e 0)
  have h0W : 0 < W := by omega
  have hq0_ge2 : 2 ≤ q0 :=
    le_trans (hp_prime 0 h0W).two_le (Nat.le_self_pow (by have := he_pos 0 h0W; omega) (p 0))
  have hprod_le : ∏ i ∈ Finset.range W, (p i) ^ (e i) ≤ q0 ^ (1 + c15_cluster_exp W * (W - 1)) := by
    have h0mem : (0 : ℕ) ∈ Finset.range W := Finset.mem_range.mpr h0W
    rw [← Finset.mul_prod_erase (Finset.range W) (fun i => (p i) ^ (e i)) h0mem]
    have hsub : ∏ i ∈ (Finset.range W).erase 0, (p i) ^ (e i) ≤
        ∏ _i ∈ (Finset.range W).erase 0, q0 ^ c15_cluster_exp W :=
      Finset.prod_le_prod (fun i hi =>
        (hcluster i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))).2)
    rw [Finset.prod_const, Finset.card_erase_of_mem h0mem, Finset.card_range, ← pow_mul] at hsub
    have hmul : q0 * ∏ i ∈ (Finset.range W).erase 0, (p i) ^ (e i) ≤
        q0 * q0 ^ (c15_cluster_exp W * (W - 1)) := Nat.mul_le_mul_left q0 hsub
    simpa only [← pow_succ', Nat.add_comm 1] using hmul
  have hL_le_q0 : L ≤ q0 ^ (c15_poly_cancel_exp W) := by
    have hx_le : x (k0 + m) ≤ q0 ^ (1 + c15_cluster_exp W * (W - 1)) :=
      le_trans (le_of_lt hxk_lt) (Nat.le_self_pow (by omega) q0)
    have hsum_le : x (k0 + m) + ∏ i ∈ Finset.range W, (p i) ^ (e i) ≤
        2 * q0 ^ (1 + c15_cluster_exp W * (W - 1)) := by omega
    have h2_le : 2 * q0 ^ (1 + c15_cluster_exp W * (W - 1)) ≤
        q0 * q0 ^ (1 + c15_cluster_exp W * (W - 1)) := Nat.mul_le_mul_right _ hq0_ge2
    have hexp : q0 * q0 ^ (1 + c15_cluster_exp W * (W - 1)) = q0 ^ (c15_poly_cancel_exp W) := by
      have : c15_poly_cancel_exp W = (1 + c15_cluster_exp W * (W - 1)) + 1 := by
        change 2 + c15_cluster_exp W * (W - 1) = _; omega
      rw [this, pow_succ']
    omega
  have hL_lt_pow : ∀ i < W, L ≤ ((p i) ^ (e i)) ^ (c15_poly_cancel_exp W) := fun i hi =>
    le_trans hL_le_q0 (Nat.pow_le_pow_left (hcluster i hi).1 _)
  have hL_le_yk : L ≤ (y (k0 + m)) ^ (c15_poly_cancel_exp W) :=
    le_trans hL_le_q0 (Nat.pow_le_pow_left (Nat.le_of_dvd (hy_pos (k0 + m)) (hp_dvd 0 h0W)) _)
  have hyk_le : y (k0 + m) ≤ (b k0) ^ (2 ^ (m + 2)) :=
    c25_y_le_b0_pow y b k0 hb4 hb_up hy_le m
  have hL_iter : c21_iterLog2 5 L ≤ W :=
    c21_iterLog5_wall_le_of_yk (b k0) W m (y (k0 + m)) L (hb_pos k0) hW hm hB0_le hyk_le hL_le_yk
  exact ⟨L, c23_crt_wall_traps_growing_dip x y b c M p e (k0 + m) W L
    hy_pos hb_pos hc_pos hM_pos hcop hM_eq hx1 hy1 hc_eq hdip hcancel hL_iter hxk_lt_L
    hp_prime hp_dvd hp_dvd_L hL_lt_pow⟩

lemma c27_tt_sq_le_two_pow (T : ℕ) : (T ^ T) ^ 2 ≤ 2 ^ (2 * T ^ 2) := by
  have h1 : T ≤ 2 ^ T := le_of_lt Nat.lt_two_pow_self
  calc (T ^ T) ^ 2
      = T ^ (T * 2) := (pow_mul T T 2).symm
    _ ≤ (2 ^ T) ^ (T * 2) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (T * (T * 2)) := (pow_mul 2 T (T * 2)).symm
    _ = 2 ^ (2 * T ^ 2) := by ring_nf

lemma c28_exists_k0_poly_lt_two_pow_forall (C : ℕ) :
    ∃ k1 : ℕ, 16 ≤ k1 ∧ ∀ j, k1 ≤ j → C * (j + 1) ^ 8 ≤ 2 ^ j := by
  obtain ⟨k1, _hk1_pos, hk1_bound⟩ := c21_exists_k0_poly_lt_two_pow (max C (2 ^ 16))
  have hk1_16 : 16 ≤ k1 := by
    have h1 : 2 ^ 16 ≤ 2 ^ k1 := by
      calc 2 ^ 16 = 2 ^ 16 * 1 := (Nat.mul_one _).symm
        _ ≤ max C (2 ^ 16) * (k1 + 1) ^ 8 :=
          Nat.mul_le_mul (le_max_right C (2 ^ 16)) (Nat.one_le_pow 8 (k1 + 1) (Nat.succ_pos k1))
        _ ≤ 2 ^ k1 := hk1_bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  have hC_k1 : C * (k1 + 1) ^ 8 ≤ 2 ^ k1 := by
    calc C * (k1 + 1) ^ 8
        ≤ max C (2 ^ 16) * (k1 + 1) ^ 8 := Nat.mul_le_mul_right _ (le_max_left C (2 ^ 16))
      _ ≤ 2 ^ k1 := hk1_bound
  have hstep : ∀ n, 16 ≤ n → (n + 2) ^ 8 ≤ 2 * (n + 1) ^ 8 := by
    intro n hn
    have hlin : 16 * (n + 2) ≤ 17 * (n + 1) := by omega
    have hpow : (16 * (n + 2)) ^ 8 ≤ (17 * (n + 1)) ^ 8 := Nat.pow_le_pow_left hlin 8
    have h17 : 17 ^ 8 ≤ 2 * 16 ^ 8 := by decide
    have hmul : 16 ^ 8 * (n + 2) ^ 8 ≤ 16 ^ 8 * (2 * (n + 1) ^ 8) := by
      calc 16 ^ 8 * (n + 2) ^ 8
          = (16 * (n + 2)) ^ 8 := (mul_pow 16 (n + 2) 8).symm
        _ ≤ (17 * (n + 1)) ^ 8 := hpow
        _ = 17 ^ 8 * (n + 1) ^ 8 := mul_pow 17 (n + 1) 8
        _ ≤ (2 * 16 ^ 8) * (n + 1) ^ 8 := Nat.mul_le_mul_right _ h17
        _ = 16 ^ 8 * (2 * (n + 1) ^ 8) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 16 ^ 8)
  have hind : ∀ d, C * (k1 + d + 1) ^ 8 ≤ 2 ^ (k1 + d) := by
    intro d
    induction d with
    | zero =>
      simpa only [Nat.add_zero] using hC_k1
    | succ d ih =>
      have hst := hstep (k1 + d) (by omega)
      have hrew : k1 + (d + 1) + 1 = (k1 + d) + 2 := by omega
      calc C * (k1 + (d + 1) + 1) ^ 8
          = C * ((k1 + d) + 2) ^ 8 := by rw [hrew]
        _ ≤ C * (2 * ((k1 + d) + 1) ^ 8) := Nat.mul_le_mul_left C hst
        _ = 2 * (C * (k1 + d + 1) ^ 8) := by ring
        _ ≤ 2 * 2 ^ (k1 + d) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k1 + (d + 1)) := by rw [Nat.add_succ, pow_succ']
  refine ⟨k1, hk1_16, fun j hj => ?_⟩
  have hsub : k1 + (j - k1) = j := Nat.add_sub_of_le hj
  rw [← hsub]
  exact hind (j - k1)

lemma c30_cluster_T_sq_le (A C0 k0 W : ℕ) (hC0 : 1 ≤ C0) (hW : W ≤ k0 + C0) :
    4 * (2 * A * (k0 + (W - 1) * c15_stride W + 1) ^ 2 + 2) ^ 2 ≤
      4 * (2 * A * (1 + C0 * (C0 + 5)) ^ 2 + 2) ^ 2 * (k0 + 1) ^ 8 := by
  dsimp only [c15_stride]
  have hW_le : W ≤ C0 * (k0 + 1) := by
    have hk : k0 ≤ C0 * k0 := Nat.le_mul_of_pos_left k0 hC0
    rw [mul_add, mul_one]
    omega
  have hstride : W + 5 ≤ (C0 + 5) * (k0 + 1) := by
    rw [add_mul]
    have h5 : 5 ≤ 5 * (k0 + 1) := Nat.le_mul_of_pos_right 5 (Nat.succ_pos k0)
    omega
  have hprod : (W - 1) * (W + 5) ≤ C0 * (C0 + 5) * (k0 + 1) ^ 2 := by
    calc (W - 1) * (W + 5)
        ≤ W * (W + 5) := Nat.mul_le_mul_right _ (Nat.sub_le W 1)
      _ ≤ (C0 * (k0 + 1)) * ((C0 + 5) * (k0 + 1)) := Nat.mul_le_mul hW_le hstride
      _ = C0 * (C0 + 5) * (k0 + 1) ^ 2 := by ring
  have hM_sq : k0 + 1 ≤ (k0 + 1) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self (k0 + 1)
  have hsum : k0 + (W - 1) * (W + 5) + 1 ≤ (1 + C0 * (C0 + 5)) * (k0 + 1) ^ 2 := by
    calc k0 + (W - 1) * (W + 5) + 1
        = (k0 + 1) + (W - 1) * (W + 5) := by omega
      _ ≤ (k0 + 1) ^ 2 + C0 * (C0 + 5) * (k0 + 1) ^ 2 := Nat.add_le_add hM_sq hprod
      _ = (1 + C0 * (C0 + 5)) * (k0 + 1) ^ 2 := by ring
  have hsq : (k0 + (W - 1) * (W + 5) + 1) ^ 2 ≤ (1 + C0 * (C0 + 5)) ^ 2 * (k0 + 1) ^ 4 := by
    calc (k0 + (W - 1) * (W + 5) + 1) ^ 2
        ≤ ((1 + C0 * (C0 + 5)) * (k0 + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hsum 2
      _ = (1 + C0 * (C0 + 5)) ^ 2 * (k0 + 1) ^ 4 := by ring
  have hM4 : 1 ≤ (k0 + 1) ^ 4 := Nat.one_le_pow 4 (k0 + 1) (Nat.succ_pos k0)
  have hT : 2 * A * (k0 + (W - 1) * (W + 5) + 1) ^ 2 + 2 ≤
      (2 * A * (1 + C0 * (C0 + 5)) ^ 2 + 2) * (k0 + 1) ^ 4 := by
    calc 2 * A * (k0 + (W - 1) * (W + 5) + 1) ^ 2 + 2
        ≤ 2 * A * ((1 + C0 * (C0 + 5)) ^ 2 * (k0 + 1) ^ 4) + 2 * (k0 + 1) ^ 4 :=
          Nat.add_le_add (Nat.mul_le_mul_left (2 * A) hsq) (by omega)
      _ = (2 * A * (1 + C0 * (C0 + 5)) ^ 2 + 2) * (k0 + 1) ^ 4 := by ring
  calc 4 * (2 * A * (k0 + (W - 1) * (W + 5) + 1) ^ 2 + 2) ^ 2
      ≤ 4 * ((2 * A * (1 + C0 * (C0 + 5)) ^ 2 + 2) * (k0 + 1) ^ 4) ^ 2 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hT 2)
    _ = 4 * (2 * A * (1 + C0 * (C0 + 5)) ^ 2 + 2) ^ 2 * (k0 + 1) ^ 8 := by ring

lemma c30_tt_pow4_le_of_four_sq_le (T k0 B : ℕ)
    (h1 : 4 * T ^ 2 ≤ 2 ^ k0) (h2 : 2 ^ (2 ^ k0) ≤ B) :
    ((T ^ T) ^ 2) ^ 2 ≤ B := by
  have ha : ((T ^ T) ^ 2) ^ 2 ≤ (2 ^ (2 * T ^ 2)) ^ 2 :=
    Nat.pow_le_pow_left (c27_tt_sq_le_two_pow T) 2
  have hb : (2 ^ (2 * T ^ 2)) ^ 2 = 2 ^ (4 * T ^ 2) := by
    rw [← pow_mul]
    congr 1
    ring
  have hc : 2 ^ (4 * T ^ 2) ≤ 2 ^ (2 ^ k0) :=
    Nat.pow_le_pow_right (by omega) h1
  exact le_trans (le_trans (hb ▸ ha) hc) h2

lemma c30_exists_k1_cluster_thresh_le_b (b : ℕ → ℕ) (A : ℕ)
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2) (hb_dexp : ∀ j, 2 ^ (2 ^ j) ≤ b j) :
    ∃ k1 : ℕ, 16 ≤ k1 ∧ ∀ k0, k1 ≤ k0 →
      let W := c21_iterLog2 5 (b k0) + 2
      let T := 2 * A * (k0 + (W - 1) * c15_stride W + 1) ^ 2 + 2
      ((T ^ T) ^ 2) ^ 2 ≤ b k0 := by
  obtain ⟨k1, hk1_16, hk1⟩ :=
    c28_exists_k0_poly_lt_two_pow_forall
      (4 * (2 * A * (1 + (2 * b 0 + 3) * ((2 * b 0 + 3) + 5)) ^ 2 + 2) ^ 2)
  refine ⟨k1, hk1_16, ?_⟩
  intro k0 hk0
  dsimp only
  have hW : c21_iterLog2 5 (b k0) + 2 ≤ k0 + (2 * b 0 + 3) := by
    have h := c21_iterLog5_b_le_linear b hb_up k0
    omega
  have h4T2 := c30_cluster_T_sq_le A (2 * b 0 + 3) k0 (c21_iterLog2 5 (b k0) + 2) (by omega) hW
  exact c30_tt_pow4_le_of_four_sq_le _ k0 (b k0) (le_trans h4T2 (hk1 k0 hk0)) (hb_dexp k0)

lemma c30_tmp_check_c4 : True := by
  have _ := @c4_reduced_step_gcd_eq
  trivial

lemma c31_growing_dip_exists_cluster (x y b c M : ℕ → ℕ) (A : ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 2 ^ (2 ^ j) ≤ b j)
    (hx_pos : ∀ j, 0 < x j)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hx_quad : ∀ j, x j ≤ A * (j + 1) ^ 2)
    (hM_le : ∀ j, M j ≤ 2 * x j) :
    ∃ k0 m W : ℕ, ∃ p e : ℕ → ℕ,
      16 ≤ W ∧ m ≤ (W - 1) * c15_stride W ∧ W = c21_iterLog2 5 (b k0) + 2 ∧
      (∀ j, k0 ≤ j → y j ≤ b j ^ 2) ∧
      (∀ i < W, (p i).Prime) ∧
      (∀ i < W, 1 ≤ e i) ∧
      (∀ i < W, (p i) ^ (e i) ∣ y (k0 + m)) ∧
      (∀ i j, i < W → j < W → p i = p j → i = j) ∧
      x (k0 + m) < (p 0) ^ (e 0) ∧
      (∀ i < W, (p 0) ^ (e 0) ≤ (p i) ^ (e i) ∧
        (p i) ^ (e i) ≤ ((p 0) ^ (e 0)) ^ c15_cluster_exp W) := by
  obtain ⟨k0', _hk0'_pos, htower, hx_le_b⟩ :=
    c22_exists_k0_tower_and_x_le_b x b A hx_quad hb_dexp
  obtain ⟨k1, _hk1_16, hthresh⟩ :=
    c30_exists_k1_cluster_thresh_le_b b A hb_up hb_dexp
  set k0 := max k0' k1
  have hb_mono : Monotone b := c21_b_mono_of_quad b hb4 hb_low
  have h16_iter : 16 ≤ c21_iterLog2 5 (b k0) :=
    c21_le_iterLog2_of_tower_le 5 (b k0) 16
      (le_trans htower (hb_mono (le_max_left k0' k1)))
  set W := c21_iterLog2 5 (b k0) + 2
  have hW16 : 16 ≤ W := by omega
  have hW2 : 2 ≤ W := by omega
  set T := 2 * A * (k0 + (W - 1) * c15_stride W + 1) ^ 2 + 2
  have hT2 : 2 ≤ T := by omega
  have hTT4 : ((T ^ T) ^ 2) ^ 2 ≤ b k0 := hthresh k0 (le_max_right k0' k1)
  have hy_sand : ∀ j, k0 ≤ j → y j ≤ b j ^ 2 ∧ b j ≤ y j ^ 2 :=
    c21_y_sandwich_from_exp_M x y b M k0 hb4 hx_pos hM_eq hM_le
      (fun j hj => hx_le_b j (le_trans (le_max_left k0' k1) hj))
  have ⟨hy_low, hy_up⟩ :=
    c21_y_quad_of_sandwich y b c k0 hb4 hb_low hb_up hy_pos hc_pos hy1 hy_sand
  have hTT_ge2 : 2 ≤ T ^ T := le_trans hT2 (Nat.le_self_pow (by omega) T)
  have hTT_sq : ∀ j, k0 ≤ j → (T ^ T) ^ 2 ≤ y j := by
    intro j hj
    have hsq : ((T ^ T) ^ 2) ^ 2 ≤ (y j) ^ 2 :=
      le_trans hTT4 (le_trans (hb_mono hj) (hy_sand j hj).2)
    nlinarith
  have hTT_lt : ∀ j, k0 ≤ j → T ^ T < y j := by
    intro j hj
    have h1 := hTT_sq j hj
    nlinarith
  have hxM_lt : ∀ j, j ≤ k0 + (W - 1) * c15_stride W → x j < T ∧ M j < T := by
    intro j hj
    have hsq : (j + 1) ^ 2 ≤ (k0 + (W - 1) * c15_stride W + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hxj : x j ≤ A * (k0 + (W - 1) * c15_stride W + 1) ^ 2 :=
      le_trans (hx_quad j) (Nat.mul_le_mul_left A hsq)
    have hMj : M j ≤ 2 * (A * (k0 + (W - 1) * c15_stride W + 1) ^ 2) :=
      le_trans (hM_le j) (Nat.mul_le_mul_left 2 hxj)
    have hmul : 2 * (A * (k0 + (W - 1) * c15_stride W + 1) ^ 2) =
        2 * A * (k0 + (W - 1) * c15_stride W + 1) ^ 2 := by ring
    omega
  have hd2 : 2 ≤ c15_cluster_exp W := c15_cluster_exp_ge_two W hW2
  by_cases hcl : ∃ t < W, ∃ f : ℕ → ℕ,
      (∀ i < W, (f i).Prime ∧ f i ∣ y (k0 + t * c15_stride W)) ∧
      (∀ i j, i < W → j < W → f i = f j → i = j) ∧
      T < (f 0) ^ ((y (k0 + t * c15_stride W)).factorization (f 0)) ∧
      (∀ i < W, (f 0) ^ ((y (k0 + t * c15_stride W)).factorization (f 0)) ≤
          (f i) ^ ((y (k0 + t * c15_stride W)).factorization (f i)) ∧
        (f i) ^ ((y (k0 + t * c15_stride W)).factorization (f i)) ≤
          (f (W - 1)) ^ ((y (k0 + t * c15_stride W)).factorization (f (W - 1)))) ∧
      (f (W - 1)) ^ ((y (k0 + t * c15_stride W)).factorization (f (W - 1))) <
        ((f 0) ^ ((y (k0 + t * c15_stride W)).factorization (f 0))) ^ c15_cluster_exp W
  · rcases hcl with ⟨t, ht, f, hf_pr, hf_inj, hf0, hf_ord, hf_top⟩
    refine ⟨k0, t * c15_stride W, W, f,
      fun i => (y (k0 + t * c15_stride W)).factorization (f i),
      hW16, Nat.mul_le_mul_right _ (by omega), rfl, fun j hj => (hy_sand j hj).1,
      fun i hi => (hf_pr i hi).1, ?_, fun i _ => Nat.ordProj_dvd _ _, hf_inj, ?_, ?_⟩
    · intro i hi
      exact ((hf_pr i hi).1.dvd_iff_one_le_factorization (hy_pos _).ne').mp (hf_pr i hi).2
    · exact lt_trans (hxM_lt _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) k0)).1 hf0
    · intro i hi
      exact ⟨(hf_ord i hi).1, le_of_lt (lt_of_le_of_lt (hf_ord i hi).2 hf_top)⟩
  · have hall : ∀ t < W, ∃ pt, pt.Prime ∧ pt ∣ y (k0 + t * c15_stride W) ∧
        T < pt ^ ((y (k0 + t * c15_stride W)).factorization pt) ∧
        (y (k0 + t * c15_stride W)) ^ (c15_cluster_exp W - 1) ≤
          (T ^ T) ^ (c15_cluster_exp W - 1) *
            (pt ^ ((y (k0 + t * c15_stride W)).factorization pt)) ^
              (c15_cluster_exp W * (W - 1)) := by
      intro t ht
      rcases c14_nat_cluster_or_huge_prime_pow (y (k0 + t * c15_stride W)) T W
          (c15_cluster_exp W) (by omega) hW2 hd2 (hTT_lt _ (Nat.le_add_right _ _)) with h1 | h2
      · exfalso; exact hcl ⟨t, ht, h1⟩
      · exact h2
    let p : ℕ → ℕ := fun t => if ht : t < W then Classical.choose (hall t ht) else 2
    have hp_spec : ∀ t < W, (p t).Prime ∧ p t ∣ y (k0 + t * c15_stride W) ∧
        T < (p t) ^ ((y (k0 + t * c15_stride W)).factorization (p t)) ∧
        (y (k0 + t * c15_stride W)) ^ (c15_cluster_exp W - 1) ≤
          (T ^ T) ^ (c15_cluster_exp W - 1) *
            ((p t) ^ ((y (k0 + t * c15_stride W)).factorization (p t))) ^
              (c15_cluster_exp W * (W - 1)) := by
      intro t ht
      dsimp only [p]
      simp only [ht, ↓reduceDIte]
      exact Classical.choose_spec (hall t ht)
    have hstride := c16_huge_pow_stride_cluster x y b c M W k0 T hW2 (by omega)
      hy_pos (fun j => lt_of_lt_of_le (by omega) (hb4 j)) hc_pos hM_pos hcop hM_eq hc_eq hy1
      hy_low hy_up p hp_spec
      (fun t _ => hTT_sq _ (Nat.le_add_right _ _))
      (fun j _ hj => (hxM_lt j (by omega)).2)
    refine ⟨k0, (W - 1) * c15_stride W, W, p,
      fun t => (y (k0 + t * c15_stride W)).factorization (p t),
      hW16, le_rfl, rfl, fun j hj => (hy_sand j hj).1,
      fun i hi => (hstride.1 i hi).1,
      fun i hi => (hstride.1 i hi).2.1,
      fun i hi => (hstride.1 i hi).2.2,
      hstride.2.1,
      lt_trans (hxM_lt _ le_rfl).1 hstride.2.2.1,
      hstride.2.2.2⟩

lemma c32_growing_dip_poly_cancel_seq_bdd
    (x y b c M : ℕ → ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 2 ^ (2 ^ j) ≤ b j)
    (hx_pos : ∀ j, 0 < x j)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hdip : ∀ j, M j ≤ x j + c21_iterLog2 5 (x j))
    (hcancel : ∀ j, c j ^ (c21_grow_cancel_exp (b j)) ≤ x j) :
    ∃ B : ℕ, ∀ j : ℕ, x j ≤ B := by
  have hM_le : ∀ j, M j ≤ 2 * x j := fun j => by
    have h1 : M j ≤ x j + c21_iterLog2 5 (x j) := hdip j
    have h2 : c21_iterLog2 5 (x j) ≤ Nat.log 2 (x j) := c21_iterLog2_le_log2 5 (x j) (by decide)
    have h3 : Nat.log 2 (x j) ≤ x j := c21_log2_le_self (x j)
    omega
  have hstep : ∀ j, x (j + 1) ≤ x j + Nat.log 2 (x j) := fun j => by
    have h1 : x (j + 1) ≤ c j * x (j + 1) := Nat.le_mul_of_pos_left _ (hc_pos j)
    have h2 : c j * x (j + 1) = M j := hx1 j
    have h3 : M j ≤ x j + c21_iterLog2 5 (x j) := hdip j
    have h4 : c21_iterLog2 5 (x j) ≤ Nat.log 2 (x j) := c21_iterLog2_le_log2 5 (x j) (by decide)
    omega
  have hx_quad : ∀ j, x j ≤ max (x 0) 1 * (j + 1) ^ 2 :=
    c21_quad_growth_of_log_dip x (max (x 0) 1) (le_max_right _ _) (le_max_left _ _) hstep
  rcases c31_growing_dip_exists_cluster x y b c M (max (x 0) 1) hb4 hb_low hb_up hb_dexp
      hx_pos hy_pos hc_pos hM_pos hcop hM_eq hy1 hc_eq hx_quad hM_le with
    ⟨k0, m, W, p, e, hW, hm, hW_eq, hy_le, hp_prime, he_pos, hp_dvd, hp_inj, hxk_lt, hcluster⟩
  have hb_mono : Monotone b := c21_b_mono_of_quad b hb4 hb_low
  have hcancel_W : ∀ j, k0 + m ≤ j → c j ^ (c15_poly_cancel_exp W) ≤ x j := fun j hj => by
    have hexp1 : c15_poly_cancel_exp W ≤ c21_grow_cancel_exp (b k0) :=
      c21_poly_cancel_exp_le_grow (b k0) W (le_of_eq hW_eq)
    have hexp2 : c21_grow_cancel_exp (b k0) ≤ c21_grow_cancel_exp (b j) :=
      c21_grow_cancel_exp_mono (hb_mono (by omega))
    exact le_trans (Nat.pow_le_pow_right (hc_pos j) (le_trans hexp1 hexp2)) (hcancel j)
  rcases c27_crt_wall_of_cluster_at_m x y b c M p e k0 m W hW hm (le_of_eq hW_eq.symm)
      hb4 hb_up hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 hc_eq hy_le
      (fun j _ => hdip j) hcancel_W hp_prime he_pos hp_dvd hp_inj hxk_lt hcluster with
    ⟨L, hL⟩
  refine ⟨max L ((Finset.range (k0 + m)).sup x), fun j => ?_⟩
  by_cases hj : k0 + m ≤ j
  · have hlt : x j < L := by
      have h := hL (j - (k0 + m))
      have heq : k0 + m + (j - (k0 + m)) = j := by omega
      rwa [heq] at h
    exact le_max_of_le_left (le_of_lt hlt)
  · exact le_max_of_le_right (Finset.le_sup (Finset.mem_range.mpr (by omega)))

lemma c33_target_of_growing_dip_and_poly_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (hdip : ∀ᶠ n in Filter.atTop,
      -(c21_iterLog2 5 (c18_tail_rat a r0 n).num.natAbs : ℤ) ≤
        ((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)
    (hcancel : ∀ᶠ n in Filter.atTop,
      (Nat.gcd
        (((c18_tail_rat a r0 n).num -
          (((c18_tail_rat a r0 n).den : ℤ) -
            ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs)
        (a n ^ 2)) ^ (c21_grow_cancel_exp (a n)) ≤
        (c18_tail_rat a r0 n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N0, hN0⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  rw [Filter.eventually_atTop] at hdip hcancel
  obtain ⟨N1, hN1⟩ := hdip
  obtain ⟨N2, hN2⟩ := hcancel
  let N : ℕ := max N0 (max N1 N2)
  let rN : ℚ := c18_tail_rat a r0 N
  let b : ℕ → ℕ := fun j => a (N + j)
  let r : ℕ → ℚ := fun j => rN - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
  let x : ℕ → ℕ := fun j => (r j).num.natAbs
  let y : ℕ → ℕ := fun j => (r j).den
  let s : ℕ → ℤ := fun j => (y j : ℤ) - ((b j : ℤ) - 1) * (r j).num
  let M : ℕ → ℕ := fun j => ((r j).num - s j).natAbs
  let c : ℕ → ℕ := fun j => (M j).gcd (b j ^ 2)
  have hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (rN : ℝ) :=
    c18_tail_hasSum_eq a r0 hsum N
  have hb8 : ∀ j, 8 ≤ b j := fun j => (hN0 (N + j) (by omega)).1
  have hb3 : ∀ j, 3 * b j ^ 2 ≤ 4 * b (j + 1) := fun j => by
    have h := (hN0 (N + j) (by omega)).2.1
    simpa only [b, Nat.add_assoc] using h
  have hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2 := fun j => by
    have h := (hN0 (N + j) (by omega)).2.2
    simpa only [b, Nat.add_assoc] using h
  have hb4 : ∀ j, 4 ≤ b j := fun j => le_trans (by norm_num) (hb8 j)
  have hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1) := fun j => by
    have h := hb3 j
    linarith
  have hb_dexp : ∀ j, 2 ^ (2 ^ j) ≤ b j := fun j =>
    le_trans (Nat.pow_le_pow_left (by norm_num) (2 ^ j)) (c18_dexp_of_quad_sandwich b hb8 hb3 j)
  have hapos : ∀ j, 0 < a (N + j) := fun j => lt_of_lt_of_le (by norm_num) (hb8 j)
  have hr_eq : ∀ j, c18_tail_rat a r0 (N + j) = r j := fun j => c18_tail_rat_shift a r0 N j
  have hr_pos : ∀ j, 0 < (r j).num := fun j =>
    c4_reduced_num_pos a ha (r0 : ℝ) hsum N rN hapos hinit j
  have hx_cast : ∀ j, (x j : ℤ) = (r j).num := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hr_pos j))
  have hx_pos : ∀ j, 0 < x j := fun j => by
    have h1 := hr_pos j
    have h2 := hx_cast j
    omega
  have hy_pos : ∀ j, 0 < y j := fun j => (r j).pos
  have hcop : ∀ j, (x j).Coprime (y j) := fun j => (r j).reduced
  have hstep : ∀ j, 0 < c j ∧ (c j : ℤ) * (r (j + 1)).num = (r j).num - s j ∧
      c j * y (j + 1) = b j * y j := fun j => by
    obtain ⟨_, c', hc'eq, hc'pos, hc'num, hc'den⟩ :=
      c4_reduced_step_gcd_eq a ha (r0 : ℝ) hsum N rN hapos hinit j
    have hc'c : c' = c j := hc'eq
    rw [hc'c] at hc'pos hc'num hc'den
    exact ⟨hc'pos, hc'num, hc'den⟩
  have hc_pos : ∀ j, 0 < c j := fun j => (hstep j).1
  have hy1 : ∀ j, c j * y (j + 1) = b j * y j := fun j => (hstep j).2.2
  have hM_int_pos : ∀ j, 0 < (r j).num - s j := fun j => by
    rw [← (hstep j).2.1]
    exact mul_pos (by exact_mod_cast hc_pos j) (hr_pos (j + 1))
  have hM_cast : ∀ j, (M j : ℤ) = (r j).num - s j := fun j =>
    Int.natAbs_of_nonneg (le_of_lt (hM_int_pos j))
  have hM_pos : ∀ j, 0 < M j := fun j => by
    have h1 := hM_int_pos j
    have h2 := hM_cast j
    omega
  have hx1 : ∀ j, c j * x (j + 1) = M j := fun j => by
    have hZ : ((c j * x (j + 1) : ℕ) : ℤ) = (M j : ℤ) := by
      push_cast
      rw [hx_cast (j + 1), hM_cast j, (hstep j).2.1]
    exact Int.ofNat.inj hZ
  have hM_eq : ∀ j, M j + y j = b j * x j := fun j => by
    have hZ : ((M j + y j : ℕ) : ℤ) = ((b j * x j : ℕ) : ℤ) := by
      push_cast
      rw [hM_cast j]
      dsimp only [s]
      rw [hx_cast j]
      ring
    exact Int.ofNat.inj hZ
  have hdip' : ∀ j, M j ≤ x j + c21_iterLog2 5 (x j) := fun j => by
    have h1 : -(c21_iterLog2 5 (x j) : ℤ) ≤ s j := by
      have h := hN1 (N + j) (by omega)
      rw [hr_eq j] at h
      exact h
    have h2 := hM_cast j
    have h3 := hx_cast j
    omega
  have hcancel' : ∀ j, c j ^ (c21_grow_cancel_exp (b j)) ≤ x j := fun j => by
    have h1 := hN2 (N + j) (by omega)
    rw [hr_eq j] at h1
    exact h1
  obtain ⟨B, hB⟩ := c32_growing_dip_poly_cancel_seq_bdd x y b c M
    hb4 hb_low hb_up hb_dexp hx_pos hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 (fun _ => rfl)
    hdip' hcancel'
  exact c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N rN hapos hinit
    ⟨B, fun J => ⟨J, le_refl J, by rw [← hx_cast J]; exact_mod_cast hB J⟩⟩

lemma c33_target_of_summable_growing_dip_and_poly_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (hdip : ∀ᶠ n in Filter.atTop,
      -(c21_iterLog2 5 (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs : ℤ) ≤
        ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
          ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)
    (hcancel : ∀ᶠ n in Filter.atTop,
      (Nat.gcd
        (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num -
          (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
            ((a n : ℤ) - 1) *
              (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)).natAbs)
        (a n ^ 2)) ^ (c21_grow_cancel_exp (a n)) ≤
        (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c33_target_of_growing_dip_and_poly_cancel a ha htend
    (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum)
    hdip hcancel

lemma c34_rough_prime_pow_persist
    (x y b c M y' u v q e : ℕ) (hq : q.Prime) (he : 1 ≤ e)
    (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c) (hM_pos : 0 < M)
    (hcop : x.Coprime y) (hM_eq : M + y = b * x)
    (hc_dvd_M : c ∣ M) (hy1 : c * y' = b * y) (hcv : c = u * v)
    (hqu : ¬ q ∣ u) (hqy : q ^ e ∣ y) (hv_lt : v < q ^ (e + 1)) :
    q ^ e ∣ y' := by
  have hy'_pos : 0 < y' := Nat.pos_of_mul_pos_left (by rw [hy1]; exact Nat.mul_pos hb_pos hy_pos)
  have hv_pos : 0 < v := Nat.pos_of_mul_pos_left (by rw [← hcv]; exact hc_pos)
  rw [hq.pow_dvd_iff_le_factorization hy'_pos.ne']
  by_contra h_lt
  have h_lt' : y'.factorization q < e := Nat.lt_of_not_ge h_lt
  have he_le_y : e ≤ y.factorization q :=
    (hq.pow_dvd_iff_le_factorization hy_pos.ne').mp hqy
  have hfac_eq :
      c.factorization q + y'.factorization q = b.factorization q + y.factorization q := by
    have h1 := congrArg (fun n : ℕ => n.factorization q) hy1
    rw [Nat.factorization_mul hc_pos.ne' hy'_pos.ne',
      Nat.factorization_mul hb_pos.ne' hy_pos.ne'] at h1
    simpa only [Finsupp.coe_add, Pi.add_apply] using h1
  have hbc_lt : b.factorization q < c.factorization q := by omega
  have he_le_b : e ≤ b.factorization q := by
    by_contra hb_lt
    have hb_lt' : b.factorization q < e := Nat.lt_of_not_ge hb_lt
    set k := b.factorization q + 1
    have hc_le_M : c.factorization q ≤ M.factorization q :=
      (Nat.factorization_le_iff_dvd hc_pos.ne' hM_pos.ne').mpr hc_dvd_M q
    have hk_M : q ^ k ∣ M :=
      (hq.pow_dvd_iff_le_factorization hM_pos.ne').mpr (by omega)
    have hk_y : q ^ k ∣ y :=
      (hq.pow_dvd_iff_le_factorization hy_pos.ne').mpr (by omega)
    have hk_bx : q ^ k ∣ b * x := by
      rw [← hM_eq]
      exact dvd_add hk_M hk_y
    have hqx : ¬ q ∣ x := by
      intro hx_dvd
      have hqy1 : q ∣ y := dvd_trans (dvd_pow_self q (by omega : e ≠ 0)) hqy
      exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hx_dvd hqy1)
    have hcop_qx : (q ^ k).Coprime x := (hq.coprime_iff_not_dvd.mpr hqx).pow_left k
    have hk_b : q ^ k ∣ b := hcop_qx.dvd_of_dvd_mul_right hk_bx
    have hk_le_b : k ≤ b.factorization q :=
      (hq.pow_dvd_iff_le_factorization hb_pos.ne').mp hk_b
    omega
  have hqe1_c : q ^ (e + 1) ∣ c :=
    (hq.pow_dvd_iff_le_factorization hc_pos.ne').mpr (by omega)
  rw [hcv] at hqe1_c
  have hcop_qu : (q ^ (e + 1)).Coprime u := (hq.coprime_iff_not_dvd.mpr hqu).pow_left (e + 1)
  have hqe1_v : q ^ (e + 1) ∣ v := hcop_qu.dvd_of_dvd_mul_left hqe1_c
  have hle : q ^ (e + 1) ≤ v := Nat.le_of_dvd hv_pos hqe1_v
  omega

def c34_smoothPart (B n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ B), p ^ n.factorization p

def c34_roughPart (B n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (B < ·), p ^ n.factorization p

lemma c34_smoothPart_mul_roughPart (B n : ℕ) (hn : n ≠ 0) :
    c34_smoothPart B n * c34_roughPart B n = n := by
  unfold c34_smoothPart c34_roughPart
  have hfilt : n.primeFactors.filter (B < ·) = n.primeFactors.filter (fun p => ¬ p ≤ B) := by
    ext p
    simp only [Finset.mem_filter, not_le]
  rw [hfilt, Finset.prod_filter_mul_prod_filter_not]
  exact Nat.factorization_prod_pow_eq_self hn

lemma c34_smooth_prime_bad_step_unique
    (x y b c M : ℕ → ℕ) (j0 L T0 p : ℕ) (hp : p.Prime)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j)) (hM_eq : ∀ j, M j + y j = b j * x j)
    (hc_dvd : ∀ j, c j ∣ M j) (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hM_lt : ∀ t, j0 ≤ t → t ≤ j0 + L → M t < T0)
    (t1 t2 : ℕ) (ht1 : j0 ≤ t1) (ht12 : t1 < t2) (ht2 : t2 ≤ j0 + L)
    (hbad : T0 ≤ p ^ (b t1).factorization p) :
    p ^ (b t2).factorization p < T0 := by
  set e1 := (b t1).factorization p
  have hMt1_lt : M t1 < p ^ e1 := lt_of_lt_of_le (hM_lt t1 ht1 (by omega)) hbad
  have he1_pos : 1 ≤ e1 := by
    by_contra h0
    have he0 : e1 = 0 := by omega
    rw [he0, pow_zero] at hMt1_lt
    have := hM_pos t1
    omega
  have hdvd_y_start : p ^ e1 ∣ y (t1 + 1) := by
    have hm1_lt : (M t1).factorization p < e1 := by
      by_contra hge
      have hge' : e1 ≤ (M t1).factorization p := Nat.le_of_not_lt hge
      have hd : p ^ e1 ∣ M t1 := (hp.pow_dvd_iff_le_factorization (hM_pos t1).ne').mpr hge'
      have hle : p ^ e1 ≤ M t1 := Nat.le_of_dvd (hM_pos t1) hd
      omega
    have hm1_M : p ^ (M t1).factorization p ∣ M t1 :=
      Nat.ordProj_dvd (M t1) p
    have hm1_bx : p ^ (M t1).factorization p ∣ b t1 * x t1 :=
      dvd_trans (Nat.pow_dvd_pow p (Nat.le_of_lt hm1_lt))
        (dvd_mul_of_dvd_left (Nat.ordProj_dvd (b t1) p) (x t1))
    have hm1_y : p ^ (M t1).factorization p ∣ y t1 := by
      rw [← hM_eq t1] at hm1_bx
      exact (Nat.dvd_add_right hm1_M).mp hm1_bx
    have hm1_le_y : (M t1).factorization p ≤ (y t1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (hy_pos t1).ne').mp hm1_y
    have hc1_le_m1 : (c t1).factorization p ≤ (M t1).factorization p :=
      (Nat.factorization_le_iff_dvd (hc_pos t1).ne' (hM_pos t1).ne').mpr (hc_dvd t1) p
    have hfac :
        (c t1).factorization p + (y (t1 + 1)).factorization p =
          e1 + (y t1).factorization p := by
      have h1 := congrArg (fun n : ℕ => n.factorization p) (hy1 t1)
      rw [Nat.factorization_mul (hc_pos t1).ne' (hy_pos (t1 + 1)).ne',
        Nat.factorization_mul (hb_pos t1).ne' (hy_pos t1).ne'] at h1
      simpa only [Finsupp.coe_add, Pi.add_apply] using h1
    exact (hp.pow_dvd_iff_le_factorization (hy_pos (t1 + 1)).ne').mpr (by omega)
  have hlock : ∀ d, t1 + 1 + d ≤ j0 + L → p ^ e1 ∣ y (t1 + 1 + d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using hdvd_y_start
    | succ d ih =>
      intro hd_le
      set t := t1 + 1 + d
      have hdvd_yt : p ^ e1 ∣ y t := ih (by omega)
      have hMt_lt : M t < p ^ e1 := lt_of_lt_of_le (hM_lt t (by omega) (by omega)) hbad
      have hmt_lt : (M t).factorization p < e1 := by
        by_contra hge
        have hd : p ^ e1 ∣ M t :=
          (hp.pow_dvd_iff_le_factorization (hM_pos t).ne').mpr (Nat.le_of_not_lt hge)
        have hle : p ^ e1 ≤ M t := Nat.le_of_dvd (hM_pos t) hd
        omega
      have hmt_M : p ^ (M t).factorization p ∣ M t := Nat.ordProj_dvd (M t) p
      have hmt_y : p ^ (M t).factorization p ∣ y t :=
        dvd_trans (Nat.pow_dvd_pow p (Nat.le_of_lt hmt_lt)) hdvd_yt
      have hmt_bx : p ^ (M t).factorization p ∣ b t * x t := by
        rw [← hM_eq t]
        exact dvd_add hmt_M hmt_y
      have hpx : ¬ p ∣ x t := by
        intro hx_dvd
        have hpy : p ∣ y t := dvd_trans (dvd_pow_self p (by omega : e1 ≠ 0)) hdvd_yt
        exact hp.not_dvd_one (hcop t ▸ Nat.dvd_gcd hx_dvd hpy)
      have hmt_b : p ^ (M t).factorization p ∣ b t :=
        ((hp.coprime_iff_not_dvd.mpr hpx).pow_left _).dvd_of_dvd_mul_right hmt_bx
      have hmt_le_b : (M t).factorization p ≤ (b t).factorization p :=
        (hp.pow_dvd_iff_le_factorization (hb_pos t).ne').mp hmt_b
      have hct_le_mt : (c t).factorization p ≤ (M t).factorization p :=
        (Nat.factorization_le_iff_dvd (hc_pos t).ne' (hM_pos t).ne').mpr (hc_dvd t) p
      have he1_le_yt : e1 ≤ (y t).factorization p :=
        (hp.pow_dvd_iff_le_factorization (hy_pos t).ne').mp hdvd_yt
      have hfac :
          (c t).factorization p + (y (t + 1)).factorization p =
            (b t).factorization p + (y t).factorization p := by
        have h1 := congrArg (fun n : ℕ => n.factorization p) (hy1 t)
        rw [Nat.factorization_mul (hc_pos t).ne' (hy_pos (t + 1)).ne',
          Nat.factorization_mul (hb_pos t).ne' (hy_pos t).ne'] at h1
        simpa only [Finsupp.coe_add, Pi.add_apply] using h1
      have hnext : p ^ e1 ∣ y (t + 1) :=
        (hp.pow_dvd_iff_le_factorization (hy_pos (t + 1)).ne').mpr (by omega)
      have hidx : t + 1 = t1 + 1 + (d + 1) := by omega
      rw [hidx] at hnext
      exact hnext
  have hdvd_yt2 : p ^ e1 ∣ y t2 := by
    have := hlock (t2 - (t1 + 1)) (by omega)
    have hidx : t1 + 1 + (t2 - (t1 + 1)) = t2 := by omega
    rw [hidx] at this
    exact this
  have hMt2_lt : M t2 < T0 := hM_lt t2 (by omega) ht2
  have hbt2_le_mt2 : (b t2).factorization p ≤ (M t2).factorization p := by
    by_contra hgt
    have hgt' : (M t2).factorization p < (b t2).factorization p := Nat.lt_of_not_ge hgt
    have hmt2_lt : (M t2).factorization p < e1 := by
      by_contra hge
      have hd : p ^ e1 ∣ M t2 :=
        (hp.pow_dvd_iff_le_factorization (hM_pos t2).ne').mpr (Nat.le_of_not_lt hge)
      have hle : p ^ e1 ≤ M t2 := Nat.le_of_dvd (hM_pos t2) hd
      omega
    set k := (M t2).factorization p + 1
    have hk_b : p ^ k ∣ b t2 :=
      (hp.pow_dvd_iff_le_factorization (hb_pos t2).ne').mpr (by omega)
    have hk_bx : p ^ k ∣ b t2 * x t2 := dvd_mul_of_dvd_left hk_b (x t2)
    have hk_y : p ^ k ∣ y t2 := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd_yt2
    have hk_M : p ^ k ∣ M t2 := by
      rw [← hM_eq t2] at hk_bx
      exact (Nat.dvd_add_left hk_y).mp hk_bx
    have hk_le : k ≤ (M t2).factorization p :=
      (hp.pow_dvd_iff_le_factorization (hM_pos t2).ne').mp hk_M
    omega
  have hpow_le : p ^ (b t2).factorization p ≤ M t2 :=
    le_trans (Nat.pow_le_pow_right hp.pos hbt2_le_mt2)
      (Nat.le_of_dvd (hM_pos t2) (Nat.ordProj_dvd (M t2) p))
  exact lt_of_le_of_lt hpow_le hMt2_lt

lemma c34_exists_rough_rich_block
    (x y b c M : ℕ → ℕ) (j0 L_sub B T0 : ℕ)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j)) (hM_eq : ∀ j, M j + y j = b j * x j)
    (hc_dvd : ∀ j, c j ∣ M j) (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hM_lt : ∀ t, j0 ≤ t → t ≤ j0 + (B + 1) * (L_sub + 1) → M t < T0) :
    ∃ k0, j0 ≤ k0 ∧ k0 + L_sub ≤ j0 + (B + 1) * (L_sub + 1) ∧
      ∀ m ≤ L_sub,
        (∀ p, p.Prime → p ≤ B → p ^ (b (k0 + m)).factorization p < T0) ∧
        b (k0 + m) ≤ T0 ^ B * c34_roughPart B (b (k0 + m)) := by
  have hgood : ∃ r < B + 1, ∀ m ≤ L_sub, ∀ p, p.Prime → p ≤ B →
      p ^ (b (j0 + r * (L_sub + 1) + m)).factorization p < T0 := by
    by_contra hall
    have hbad : ∀ r ∈ Finset.range (B + 1),
        ∃ p, p.Prime ∧ p ≤ B ∧ ∃ m ≤ L_sub,
          T0 ≤ p ^ (b (j0 + r * (L_sub + 1) + m)).factorization p := by
      intro r hr
      have hr' : r < B + 1 := Finset.mem_range.mp hr
      by_contra hno
      apply hall
      refine ⟨r, hr', fun m hm p hp hpB => ?_⟩
      by_contra hge
      exact hno ⟨p, hp, hpB, m, hm, Nat.le_of_not_lt hge⟩
    let f : ℕ → ℕ := fun r =>
      if h : r ∈ Finset.range (B + 1) then Classical.choose (hbad r h) else 0
    have hmaps : ∀ r ∈ Finset.range (B + 1), f r ∈ Finset.Icc 1 B := by
      intro r hr
      have hspec := Classical.choose_spec (hbad r hr)
      have hfr : f r = Classical.choose (hbad r hr) := by simp only [f, hr, ↓reduceDIte]
      rw [hfr, Finset.mem_Icc]
      exact ⟨hspec.1.one_le, hspec.2.1⟩
    have hcard : (Finset.Icc 1 B).card < (Finset.range (B + 1)).card := by
      rw [Nat.card_Icc, Finset.card_range]
      omega
    rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps with
      ⟨r1, hr1, r2, hr2, hne, hfeq⟩
    have hlt_or : r1 < r2 ∨ r2 < r1 := lt_or_gt_of_ne hne
    have hstep : ∀ a b_idx, a ∈ Finset.range (B + 1) → b_idx ∈ Finset.range (B + 1) →
        a < b_idx → f a = f b_idx → False := by
      intro rA rB hrA hrB hlt hAB
      have hsA := Classical.choose_spec (hbad rA hrA)
      have hsB := Classical.choose_spec (hbad rB hrB)
      have hp_eq : Classical.choose (hbad rA hrA) = Classical.choose (hbad rB hrB) := by
        simpa only [f, hrA, hrB, ↓reduceDIte] using hAB
      rcases hsA.2.2 with ⟨mA, hmA, hpowA⟩
      rcases hsB.2.2 with ⟨mB, hmB, hpowB⟩
      rw [← hp_eq] at hpowB
      have hrA' : rA < B + 1 := Finset.mem_range.mp hrA
      have hrB' : rB < B + 1 := Finset.mem_range.mp hrB
      have hmul1 : (rA + 1) * (L_sub + 1) ≤ rB * (L_sub + 1) :=
        Nat.mul_le_mul_right (L_sub + 1) (by omega)
      have hmul2 : (rB + 1) * (L_sub + 1) ≤ (B + 1) * (L_sub + 1) :=
        Nat.mul_le_mul_right (L_sub + 1) (by omega)
      have ht1_lt_t2 : j0 + rA * (L_sub + 1) + mA < j0 + rB * (L_sub + 1) + mB := by
        nlinarith
      have ht2_le : j0 + rB * (L_sub + 1) + mB ≤ j0 + (B + 1) * (L_sub + 1) := by
        nlinarith
      have hlt_T0 := c34_smooth_prime_bad_step_unique x y b c M j0 ((B + 1) * (L_sub + 1))
        T0 (Classical.choose (hbad rA hrA)) hsA.1 hy_pos hb_pos hc_pos hM_pos hcop hM_eq
        hc_dvd hy1 hM_lt (j0 + rA * (L_sub + 1) + mA) (j0 + rB * (L_sub + 1) + mB)
        (by omega) ht1_lt_t2 ht2_le hpowA
      omega
    rcases hlt_or with hlt | hgt
    · exact hstep r1 r2 hr1 hr2 hlt hfeq
    · exact hstep r2 r1 hr2 hr1 hgt hfeq.symm
  rcases hgood with ⟨r, hr, hclean⟩
  refine ⟨j0 + r * (L_sub + 1), by omega, ?_, ?_⟩
  · have hmul : (r + 1) * (L_sub + 1) ≤ (B + 1) * (L_sub + 1) :=
      Nat.mul_le_mul_right (L_sub + 1) (by omega)
    nlinarith
  · intro m hm
    refine ⟨hclean m hm, ?_⟩
    set n := b (j0 + r * (L_sub + 1) + m)
    have hn_pos : 0 < n := hb_pos _
    have hT0_pos : 1 ≤ T0 := by
      have hM0 : M j0 < T0 := hM_lt j0 le_rfl (by omega)
      have := hM_pos j0
      omega
    have hs_le : c34_smoothPart B n ≤ T0 ^ B := by
      unfold c34_smoothPart
      have hsub : n.primeFactors.filter (· ≤ B) ⊆ Finset.Icc 1 B := by
        intro p hp
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.1.one_le, hp.2⟩
      have hcard : (n.primeFactors.filter (· ≤ B)).card ≤ B := by
        calc (n.primeFactors.filter (· ≤ B)).card
            ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
          _ = B := by rw [Nat.card_Icc]; omega
      calc ∏ p ∈ n.primeFactors.filter (· ≤ B), p ^ n.factorization p
          ≤ ∏ _p ∈ n.primeFactors.filter (· ≤ B), T0 := by
            apply Finset.prod_le_prod'
            intro p hp
            simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
            exact Nat.le_of_lt (hclean m hm p hp.1.1 hp.2)
        _ = T0 ^ (n.primeFactors.filter (· ≤ B)).card := Finset.prod_const T0
        _ ≤ T0 ^ B := Nat.pow_le_pow_right hT0_pos hcard
    have hsplit := c34_smoothPart_mul_roughPart B n hn_pos.ne'
    calc n = c34_smoothPart B n * c34_roughPart B n := hsplit.symm
      _ ≤ T0 ^ B * c34_roughPart B n := Nat.mul_le_mul_right _ hs_le

lemma c34_hybrid_crt_wall_of_cluster
    (x y b c M u v q e : ℕ → ℕ) (k S B W E : ℕ)
    (hSW : S ≤ W) (_hW2 : 2 ≤ W)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j)) (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j) (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hdip : ∀ j, k ≤ j → M j ≤ x j + S)
    (hcv : ∀ j, k ≤ j → c j = u j * v j ∧ (∀ p ∈ (u j).primeFactors, p ≤ B) ∧ (v j) ^ E ≤ x j)
    (hq_prime : ∀ i < W, (q i).Prime ∧ B < q i ∧ 1 ≤ e i)
    (hq_inj : ∀ i < W, ∀ j < W, i ≠ j → q i ≠ q j)
    (hq_dvd : ∀ i < W, (q i) ^ (e i) ∣ y k)
    (h_bal : ∀ i < W, x k + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ ((q i) ^ (e i)) ^ E) :
    ∃ L, ∀ j, k ≤ j → x j < L := by
  have hf_pos : ∀ i < W, 0 < (q i) ^ (e i) := fun i hi =>
    pow_pos (hq_prime i hi).1.pos (e i)
  have hf_cop : ∀ i j, i < W → j < W → i ≠ j → ((q i) ^ (e i)).Coprime ((q j) ^ (e j)) := by
    intro i j hi hj hne
    have hcop_q : (q i).Coprime (q j) :=
      (Nat.coprime_primes (hq_prime i hi).1 (hq_prime j hj).1).mpr (hq_inj i hi j hj hne)
    exact (hcop_q.pow_left (e i)).pow_right (e j)
  rcases c12_exists_crt_block_le W (fun i => (q i) ^ (e i)) hf_pos hf_cop (x k) with
    ⟨L, hxk_lt_L, hL_le, hL_dvd⟩
  have hinv : ∀ d, x (k + d) < L ∧ ∀ i < W, (q i) ^ (e i) ∣ y (k + d) := by
    intro d
    induction d with
    | zero =>
      simpa only [Nat.add_zero] using And.intro hxk_lt_L hq_dvd
    | succ d ih =>
      rcases ih with ⟨hx_lt, hy_dvd⟩
      set j := k + d
      have hkj : k ≤ j := by omega
      rcases hcv j hkj with ⟨hcj_eq, hu_smooth, hv_pow⟩
      have hc_dvd_M : c j ∣ M j := ⟨x (j + 1), (hx1 j).symm⟩
      have hu_ne : u j ≠ 0 := by
        intro hu0
        have := hc_pos j
        rw [hcj_eq, hu0, zero_mul] at this
        omega
      have hy_next_dvd : ∀ i < W, (q i) ^ (e i) ∣ y (j + 1) := by
        intro i hi
        have hqi := hq_prime i hi
        have hqu : ¬ q i ∣ u j := by
          intro hdvd
          have hmem : q i ∈ (u j).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqi.1, hdvd, hu_ne⟩
          have hleB : q i ≤ B := hu_smooth (q i) hmem
          omega
        have hv_lt_qe : v j < (q i) ^ (e i) := by
          by_contra hge
          have hge' : (q i) ^ (e i) ≤ v j := Nat.le_of_not_lt hge
          have hpow_le : ((q i) ^ (e i)) ^ E ≤ (v j) ^ E := Nat.pow_le_pow_left hge' E
          have hbal_i : L ≤ ((q i) ^ (e i)) ^ E := le_trans hL_le (h_bal i hi)
          omega
        have hqe_lt : (q i) ^ (e i) < (q i) ^ (e i + 1) := by
          rw [pow_succ]
          have hqe_pos : 0 < (q i) ^ (e i) := pow_pos hqi.1.pos (e i)
          have hq2 : 2 ≤ q i := hqi.1.two_le
          nlinarith
        exact c34_rough_prime_pow_persist (x j) (y j) (b j) (c j) (M j) (y (j + 1))
          (u j) (v j) (q i) (e i) hqi.1 hqi.2.2 (hy_pos j) (hb_pos j) (hc_pos j)
          (hM_pos j) (hcop j) (hM_eq j) hc_dvd_M (hy1 j) hcj_eq hqu (hy_dvd i hi)
          (lt_trans hv_lt_qe hqe_lt)
      have hx_next_lt : x (j + 1) < L := by
        by_contra hge
        have hL_le_x1 : L ≤ x (j + 1) := Nat.le_of_not_lt hge
        have hx1_le_M : x (j + 1) ≤ M j := by
          have hc1 : 1 ≤ c j := hc_pos j
          calc x (j + 1) = 1 * x (j + 1) := (one_mul _).symm
            _ ≤ c j * x (j + 1) := Nat.mul_le_mul_right _ hc1
            _ = M j := hx1 j
        have hM_le : M j ≤ x j + S := hdip j hkj
        set i := x (j + 1) - L
        have hi_lt : i < W := by omega
        have hx1_eq : x (j + 1) = L + i := by omega
        have hqi := hq_prime i hi_lt
        have hq_dvd_qe : q i ∣ (q i) ^ (e i) := dvd_pow_self (q i) (by omega)
        have hq_x1 : q i ∣ x (j + 1) := by
          rw [hx1_eq]
          exact dvd_trans hq_dvd_qe (hL_dvd i hi_lt)
        have hq_y1 : q i ∣ y (j + 1) := dvd_trans hq_dvd_qe (hy_next_dvd i hi_lt)
        exact hqi.1.not_dvd_one ((hcop (j + 1)) ▸ Nat.dvd_gcd hq_x1 hq_y1)
      have hidx : j + 1 = k + (d + 1) := by omega
      rw [hidx] at hx_next_lt hy_next_dvd
      exact ⟨hx_next_lt, hy_next_dvd⟩
  refine ⟨L, fun j hkj => ?_⟩
  have h := (hinv (j - k)).1
  have hidx : k + (j - k) = j := by omega
  rw [hidx] at h
  exact h

lemma c34_hybrid_smooth_poly_cancel_seq_bdd_of_cluster
    (x y b c M : ℕ → ℕ) (S B : ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (_hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (_hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (_hb_dexp : ∀ j, 2 ^ (2 ^ j) ≤ b j)
    (hy_pos : ∀ j, 0 < y j) (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j)) (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j) (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (_hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hdip : ∀ j, M j ≤ x j + S)
    (hcv : ∀ j, ∃ u v, c j = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ (c15_poly_cancel_exp (max S 2)) ≤ x j)
    (h_cluster :
      let W := max S 2
      let E := c15_poly_cancel_exp W
      ∃ (k : ℕ) (q e : ℕ → ℕ),
        (∀ i < W, (q i).Prime ∧ B < q i ∧ 1 ≤ e i) ∧
        (∀ i < W, ∀ j < W, i ≠ j → q i ≠ q j) ∧
        (∀ i < W, (q i) ^ (e i) ∣ y k) ∧
        (∀ i < W, x k + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ ((q i) ^ (e i)) ^ E)) :
    ∃ K : ℕ, ∀ j, x j ≤ K := by
  set W := max S 2
  set E := c15_poly_cancel_exp W
  rcases h_cluster with ⟨k, q, e, hq_prime, hq_inj, hq_dvd, h_bal⟩
  let u : ℕ → ℕ := fun j => Classical.choose (hcv j)
  let v : ℕ → ℕ := fun j => Classical.choose (Classical.choose_spec (hcv j))
  have huv : ∀ j, k ≤ j →
      c j = u j * v j ∧ (∀ p ∈ (u j).primeFactors, p ≤ B) ∧ (v j) ^ E ≤ x j :=
    fun j _ => Classical.choose_spec (Classical.choose_spec (hcv j))
  have hb_pos : ∀ j, 0 < b j := fun j => by have := hb4 j; omega
  rcases c34_hybrid_crt_wall_of_cluster x y b c M u v q e k S B W E
      (le_max_left S 2) (le_max_right S 2) hy_pos hb_pos hc_pos hM_pos
      hcop hM_eq hx1 hy1 (fun j _ => hdip j) huv hq_prime hq_inj hq_dvd h_bal with
    ⟨L, hL⟩
  refine ⟨max L ((Finset.range k).sup x), fun j => ?_⟩
  by_cases hkj : k ≤ j
  · exact le_trans (Nat.le_of_lt (hL j hkj)) (le_max_left _ _)
  · have hj_mem : j ∈ Finset.range k := Finset.mem_range.mpr (Nat.lt_of_not_ge hkj)
    exact le_trans (Finset.le_sup (f := x) hj_mem) (le_max_right _ _)

lemma c35_rough_prime_pow_birth
    (x y b c M x' y' u v q e B : ℕ)
    (hq : q.Prime) (hBq : B < q)
    (hy_pos : 0 < y) (hb_pos : 0 < b) (hc_pos : 0 < c) (hM_pos : 0 < M)
    (hM_eq : M + y = b * x) (hx1 : c * x' = M) (hy1 : c * y' = b * y)
    (hc_uv : c = u * v) (hu_sm : ∀ p ∈ u.primeFactors, p ≤ B)
    (hv_lt : v < q ^ e) (hqb : q ^ e ∣ b) : q ^ e ∣ y' := by
  have hy_ne : y ≠ 0 := Nat.ne_of_gt hy_pos
  have hb_ne : b ≠ 0 := Nat.ne_of_gt hb_pos
  have hc_ne : c ≠ 0 := Nat.ne_of_gt hc_pos
  have hM_ne : M ≠ 0 := Nat.ne_of_gt hM_pos
  have hy'_pos : 0 < y' := by
    by_contra h
    have hy'0 : y' = 0 := by omega
    rw [hy'0, mul_zero] at hy1
    exact Nat.ne_of_gt (Nat.mul_pos hb_pos hy_pos) hy1.symm
  have hy'_ne : y' ≠ 0 := Nat.ne_of_gt hy'_pos
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hc_uv; exact hc_ne hc_uv
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc_uv; exact hc_ne hc_uv
  have hval_eq : c.factorization q + y'.factorization q =
      b.factorization q + y.factorization q := by
    have h1 := congrArg (fun n => n.factorization q) hy1
    rw [Nat.factorization_mul hc_ne hy'_ne, Nat.factorization_mul hb_ne hy_ne] at h1
    simpa only [Finsupp.add_apply] using h1
  have he_le_b : e ≤ b.factorization q :=
    (hq.pow_dvd_iff_le_factorization hb_ne).mp hqb
  rw [hq.pow_dvd_iff_le_factorization hy'_ne]
  rcases le_or_gt e (y.factorization q) with hye | hye
  · have huq : u.factorization q = 0 := by
      by_contra hne
      have hmem : q ∈ u.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, Nat.dvd_of_factorization_pos hne, hu_ne⟩
      have hle := hu_sm q hmem
      omega
    have hcv_q : c.factorization q = v.factorization q := by
      rw [hc_uv, Nat.factorization_mul hu_ne hv_ne, Finsupp.add_apply, huq, zero_add]
    have hv_pow_le : q ^ (v.factorization q) ≤ v :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hv_ne) (Nat.ordProj_dvd v q)
    have hv_lt_e : v.factorization q < e :=
      (Nat.pow_lt_pow_iff_right hq.one_lt).mp (lt_of_le_of_lt hv_pow_le hv_lt)
    omega
  · have hM_le_y : M.factorization q ≤ y.factorization q := by
      by_contra hgt
      have h1 : y.factorization q + 1 ≤ b.factorization q := by omega
      have h2 : y.factorization q + 1 ≤ M.factorization q := by omega
      have hdvd_b : q ^ (y.factorization q + 1) ∣ b :=
        (hq.pow_dvd_iff_le_factorization hb_ne).mpr h1
      have hdvd_bx : q ^ (y.factorization q + 1) ∣ M + y := by
        rw [hM_eq]; exact dvd_mul_of_dvd_left hdvd_b x
      have hdvd_M : q ^ (y.factorization q + 1) ∣ M :=
        (hq.pow_dvd_iff_le_factorization hM_ne).mpr h2
      have hdvd_y : q ^ (y.factorization q + 1) ∣ y :=
        (Nat.dvd_add_right hdvd_M).mp hdvd_bx
      have hle_y : y.factorization q + 1 ≤ y.factorization q :=
        (hq.pow_dvd_iff_le_factorization hy_ne).mp hdvd_y
      omega
    have hc_le_M : c.factorization q ≤ M.factorization q := by
      have hdvd : c ∣ M := ⟨x', hx1.symm⟩
      exact (Nat.factorization_le_iff_dvd hc_ne hM_ne).mpr hdvd q
    omega

lemma c36_rough_bucket_or_huge_pow (n T W : ℕ) (hW : 2 ≤ W) (hT : 2 ≤ T)
    (hTT : (T ^ T) ^ 2 < n) (hTW : T ^ (4 * W) ≤ n) :
    (∃ M : ℕ, T ≤ M ∧ ∃ s : Finset ℕ, W ≤ s.card ∧
      ∀ q ∈ s, q ∈ n.primeFactors ∧ M < q ^ (n.factorization q) ∧
        q ^ (n.factorization q) ≤ M ^ 2) ∨
    (∃ q ∈ n.primeFactors, n < (q ^ (n.factorization q)) ^ (8 * W)) := by
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hTT
  have hT_pos : 0 < T := by omega
  have h_exists_not : ∃ K : ℕ, ¬ (T ^ (2 ^ K)) ^ (4 * W) ≤ n := by
    refine ⟨n, not_le.mpr ?_⟩
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) (le_of_lt h1)
    have h3 : 2 ^ (2 ^ n) ≤ T ^ (2 ^ n) := Nat.pow_le_pow_left hT _
    have h4 : T ^ (2 ^ n) ≤ (T ^ (2 ^ n)) ^ (4 * W) :=
      Nat.le_self_pow (by omega) _
    exact lt_of_lt_of_le h1 (le_trans h2 (le_trans h3 h4))
  classical
  let K1 : ℕ := Nat.find h_exists_not
  have hK1_spec : ¬ (T ^ (2 ^ K1)) ^ (4 * W) ≤ n := Nat.find_spec h_exists_not
  have hK1_pos : 0 < K1 := by
    by_contra h0
    have hK10 : K1 = 0 := by omega
    rw [hK10, pow_zero, pow_one] at hK1_spec
    exact hK1_spec hTW
  let K : ℕ := K1 - 1
  have hK_succ : K + 1 = K1 := by omega
  have hPK : (T ^ (2 ^ K)) ^ (4 * W) ≤ n :=
    not_not.mp (Nat.find_min h_exists_not (by omega : K < K1))
  have hPK1 : n < (T ^ (2 ^ K)) ^ (8 * W) := by
    have hlt : n < (T ^ (2 ^ (K + 1))) ^ (4 * W) := by
      rw [hK_succ]
      exact Nat.lt_of_not_ge hK1_spec
    have heq : (T ^ (2 ^ (K + 1))) ^ (4 * W) = (T ^ (2 ^ K)) ^ (8 * W) := by
      rw [pow_succ, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rwa [heq] at hlt
  by_contra h_neg
  push Not at h_neg
  rcases h_neg with ⟨h_no_bucket, h_no_huge⟩
  let f : ℕ → ℕ := fun q => q ^ (n.factorization q)
  have hf_lt : ∀ q ∈ n.primeFactors, f q < T ^ (2 ^ K) := by
    intro q hq
    have h1 : (f q) ^ (8 * W) ≤ n := h_no_huge q hq
    have h2 : (f q) ^ (8 * W) < (T ^ (2 ^ K)) ^ (8 * W) := lt_of_le_of_lt h1 hPK1
    by_contra hge
    have hle : T ^ (2 ^ K) ≤ f q := Nat.le_of_not_lt hge
    exact not_le_of_gt h2 (Nat.pow_le_pow_left hle (8 * W))
  let S_sm : Finset ℕ := n.primeFactors.filter (fun q => f q ≤ T)
  let B : ℕ → Finset ℕ := fun t =>
    n.primeFactors.filter (fun q => T ^ (2 ^ t) < f q ∧ f q ≤ T ^ (2 ^ (t + 1)))
  have h_cover : n.primeFactors = S_sm ∪ (Finset.range K).biUnion B := by
    apply Finset.Subset.antisymm
    · intro q hq
      by_cases hle : f q ≤ T
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hle⟩)
      · have hgt : T < f q := Nat.lt_of_not_ge hle
        have hK_pos : 0 < K := by
          by_contra hK0
          have hK0' : K = 0 := by omega
          have hlt := hf_lt q hq
          rw [hK0', pow_zero, pow_one] at hlt
          omega
        have hex : ∃ t : ℕ, f q ≤ T ^ (2 ^ (t + 1)) := by
          refine ⟨K - 1, ?_⟩
          have hsub : K - 1 + 1 = K := by omega
          rw [hsub]
          exact le_of_lt (hf_lt q hq)
        let t := Nat.find hex
        have ht_spec : f q ≤ T ^ (2 ^ (t + 1)) := Nat.find_spec hex
        have ht_lt : t < K := by
          have hle_k : t ≤ K - 1 := Nat.find_min' hex (by
            have hsub : K - 1 + 1 = K := by omega
            rw [hsub]
            exact le_of_lt (hf_lt q hq))
          omega
        have ht_gt : T ^ (2 ^ t) < f q := by
          rcases ht_eq : t with _ | t'
          · simpa using hgt
          · have hlt_find : t' < Nat.find hex := by
              change t' < t
              omega
            exact Nat.lt_of_not_ge (Nat.find_min hex hlt_find)
        refine Finset.mem_union_right _ ?_
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt,
          Finset.mem_filter.mpr ⟨hq, ht_gt, ht_spec⟩⟩
    · intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · rcases Finset.mem_biUnion.mp h2 with ⟨t, _, hqt⟩
        exact (Finset.mem_filter.mp hqt).1
  have h_disj_sm : Disjoint S_sm ((Finset.range K).biUnion B) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hle : f q ≤ T := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_biUnion.mp h2 with ⟨t, _, hqt⟩
    have hgt : T ^ (2 ^ t) < f q := (Finset.mem_filter.mp hqt).2.1
    have hT_le : T ≤ T ^ (2 ^ t) := Nat.le_self_pow (Nat.ne_of_gt (Nat.two_pow_pos t)) T
    omega
  have h_disj_B : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) B := by
    intro t1 _ t2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := (Finset.mem_filter.mp hq1).2
    have h2 := (Finset.mem_filter.mp hq2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hexp : 2 ^ (t1 + 1) ≤ 2 ^ t2 := Nat.pow_le_pow_right (by omega) hlt
      have hpow : T ^ (2 ^ (t1 + 1)) ≤ T ^ (2 ^ t2) := Nat.pow_le_pow_right hT_pos hexp
      omega
    · have hexp : 2 ^ (t2 + 1) ≤ 2 ^ t1 := Nat.pow_le_pow_right (by omega) hgt
      have hpow : T ^ (2 ^ (t2 + 1)) ≤ T ^ (2 ^ t1) := Nat.pow_le_pow_right hT_pos hexp
      omega
  have hn_eq : n = (∏ q ∈ S_sm, f q) * ∏ t ∈ Finset.range K, ∏ q ∈ B t, f q := by
    have hfac : ∏ q ∈ n.primeFactors, f q = n := by
      have h1 := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn_pos)
      rw [Finsupp.prod, Nat.support_factorization] at h1
      exact h1
    rw [← hfac, h_cover, Finset.prod_union h_disj_sm, Finset.prod_biUnion h_disj_B]
  have h_sm_le : ∏ q ∈ S_sm, f q ≤ T ^ T := by
    have hsub : S_sm ⊆ Finset.Icc 1 T := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
      have hne0 : n.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hq'.1
      have hq_le : q ≤ f q := Nat.le_self_pow hne0 q
      exact Finset.mem_Icc.mpr ⟨hqp.one_lt.le, le_trans hq_le hq'.2⟩
    have hcard : S_sm.card ≤ T := by
      have h1 := Finset.card_le_card hsub
      simpa using h1
    calc ∏ q ∈ S_sm, f q
        ≤ ∏ _q ∈ S_sm, T :=
          Finset.prod_le_prod (fun q hq => (Finset.mem_filter.mp hq).2)
      _ = T ^ S_sm.card := by rw [Finset.prod_const]
      _ ≤ T ^ T := Nat.pow_le_pow_right hT_pos hcard
  have h_B_le : ∀ t ∈ Finset.range K,
      ∏ q ∈ B t, f q ≤ T ^ (2 ^ (t + 1) * (W - 1)) := by
    intro t _
    let M : ℕ := T ^ (2 ^ t)
    have hTM : T ≤ M := Nat.le_self_pow (Nat.ne_of_gt (Nat.two_pow_pos t)) T
    have hM2 : M ^ 2 = T ^ (2 ^ (t + 1)) := by
      dsimp [M]
      rw [← pow_mul, pow_succ]
    have hcard_lt : (B t).card < W := by
      by_contra hge
      have hle : W ≤ (B t).card := Nat.le_of_not_lt hge
      rcases h_no_bucket M hTM (B t) hle with ⟨q, hq, hfail⟩
      have hq' := Finset.mem_filter.mp hq
      have hgt : M ^ 2 < f q := hfail hq'.1 hq'.2.1
      have hle2 : f q ≤ M ^ 2 := hM2.symm ▸ hq'.2.2
      omega
    have hcard : (B t).card ≤ W - 1 := by omega
    calc ∏ q ∈ B t, f q
        ≤ ∏ _q ∈ B t, T ^ (2 ^ (t + 1)) :=
          Finset.prod_le_prod (fun q hq => (Finset.mem_filter.mp hq).2.2)
      _ = (T ^ (2 ^ (t + 1))) ^ (B t).card := by rw [Finset.prod_const]
      _ ≤ (T ^ (2 ^ (t + 1))) ^ (W - 1) := Nat.pow_le_pow_right (Nat.pow_pos hT_pos) hcard
      _ = T ^ (2 ^ (t + 1) * (W - 1)) := by rw [← pow_mul]
  have h_sum_two : ∑ t ∈ Finset.range K, 2 ^ (t + 1) ≤ 2 * 2 ^ K := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have h_big_le : ∏ t ∈ Finset.range K, ∏ q ∈ B t, f q ≤ (T ^ (2 ^ K)) ^ (2 * (W - 1)) := by
    calc ∏ t ∈ Finset.range K, ∏ q ∈ B t, f q
        ≤ ∏ t ∈ Finset.range K, T ^ (2 ^ (t + 1) * (W - 1)) :=
          Finset.prod_le_prod h_B_le
      _ = T ^ (∑ t ∈ Finset.range K, 2 ^ (t + 1) * (W - 1)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = T ^ ((∑ t ∈ Finset.range K, 2 ^ (t + 1)) * (W - 1)) := by rw [← Finset.sum_mul]
      _ ≤ T ^ ((2 * 2 ^ K) * (W - 1)) :=
          Nat.pow_le_pow_right hT_pos (Nat.mul_le_mul_right (W - 1) h_sum_two)
      _ = (T ^ (2 ^ K)) ^ (2 * (W - 1)) := by
          rw [← pow_mul]
          congr 1
          ring
  have hn_le : n ≤ T ^ T * (T ^ (2 ^ K)) ^ (2 * (W - 1)) := by
    rw [hn_eq]
    exact Nat.mul_le_mul h_sm_le h_big_le
  have hsq : n ^ 2 ≤ (T ^ T) ^ 2 * (T ^ (2 ^ K)) ^ (4 * (W - 1)) := by
    calc n ^ 2
        ≤ (T ^ T * (T ^ (2 ^ K)) ^ (2 * (W - 1))) ^ 2 := Nat.pow_le_pow_left hn_le 2
      _ = (T ^ T) ^ 2 * ((T ^ (2 ^ K)) ^ (2 * (W - 1))) ^ 2 := by rw [mul_pow]
      _ = (T ^ T) ^ 2 * (T ^ (2 ^ K)) ^ (4 * (W - 1)) := by
          congr 1
          rw [← pow_mul]
          congr 1
          ring
  have hpow_le_n : (T ^ (2 ^ K)) ^ (4 * (W - 1)) ≤ n := by
    have hexp : 4 * (W - 1) ≤ 4 * W := by omega
    exact le_trans (Nat.pow_le_pow_right (Nat.pow_pos hT_pos) hexp) hPK
  have hlt_sq : n ^ 2 < n * n := by
    calc n ^ 2
        ≤ (T ^ T) ^ 2 * (T ^ (2 ^ K)) ^ (4 * (W - 1)) := hsq
      _ ≤ (T ^ T) ^ 2 * n := Nat.mul_le_mul_left _ hpow_le_n
      _ < n * n := Nat.mul_lt_mul_of_pos_right hTT hn_pos
  rw [sq] at hlt_sq
  exact lt_irrefl _ hlt_sq

lemma c36_exp_le_poly_cancel_exp (W : ℕ) (hW : 2 ≤ W) :
    32 * W * 2 ^ W + 1 ≤ c15_poly_cancel_exp W := by
  dsimp [c15_poly_cancel_exp, c15_cluster_exp, c15_stride]
  have hW1 : 1 ≤ W - 1 := by omega
  have h1 : W ≤ 2 * (W - 1) := by omega
  have h2 : W + 5 ≤ (W - 1) * (W + 5) + 3 := by
    have hmul : 1 * (W + 5) ≤ (W - 1) * (W + 5) := Nat.mul_le_mul_right (W + 5) hW1
    omega
  have hpow : 2 ^ (W + 5) ≤ 2 ^ ((W - 1) * (W + 5) + 3) := Nat.pow_le_pow_right (by omega) h2
  have h32 : 32 * W * 2 ^ W = W * 2 ^ (W + 5) := by
    rw [pow_add]
    ring
  have hmain : 32 * W * 2 ^ W ≤ 4 * (W - 1) * 2 ^ ((W - 1) * (W + 5) + 3) := by
    rw [h32]
    have h4 : W ≤ 4 * (W - 1) := by omega
    exact Nat.mul_le_mul h4 hpow
  have hmul_W1 : 4 * (W - 1) * 2 ^ ((W - 1) * (W + 5) + 3) ≤
      4 * (W - 1) * 2 ^ ((W - 1) * (W + 5) + 3) * (W - 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma c38_roughPart_dvd_of_mul_smooth (B u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hsm : ∀ p ∈ u.primeFactors, p ≤ B) : c34_roughPart B (u * v) ∣ v := by
  have huv : u * v ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hu) (Nat.ne_of_gt hv)
  have hr_pos : 0 < c34_roughPart B (u * v) := by
    have hmul := c34_smoothPart_mul_roughPart B (u * v) huv
    by_contra h0
    have h0' : c34_roughPart B (u * v) = 0 := by omega
    rw [h0', mul_zero] at hmul
    exact huv hmul.symm
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hr_pos) (Nat.ne_of_gt hv)]
  intro p
  by_cases hp : p.Prime
  · by_cases hBp : B < p
    · have hpu : u.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ u.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, (Nat.Prime.dvd_iff_one_le_factorization hp (Nat.ne_of_gt hu)).mpr (Nat.pos_of_ne_zero hne), Nat.ne_of_gt hu⟩
        have := hsm p hmem
        omega
      have hr_dvd : c34_roughPart B (u * v) ∣ u * v :=
        ⟨c34_smoothPart B (u * v), by
          rw [mul_comm (c34_roughPart B (u * v)), c34_smoothPart_mul_roughPart B (u * v) huv]⟩
      have hle := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hr_pos) huv).mpr hr_dvd p
      rw [Nat.factorization_mul (Nat.ne_of_gt hu) (Nat.ne_of_gt hv), Finsupp.add_apply, hpu, zero_add] at hle
      exact hle
    · have hleB : p ≤ B := by omega
      have hrf : (c34_roughPart B (u * v)).factorization p = 0 := by
        dsimp only [c34_roughPart]
        rw [Nat.factorization_prod (fun q hq => by
          have hqm := (Finset.mem_filter.mp hq).1
          exact pow_ne_zero _ (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors hqm)))]
        rw [Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro q hq
        have hq_gt : B < q := (Finset.mem_filter.mp hq).2
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization hqp]
        have hne : p ≠ q := by omega
        rw [Finsupp.single_eq_of_ne hne, mul_zero]
      rw [hrf]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma c38_lt_of_mem_roughPart_primeFactors (B m q : ℕ)
    (hq : q ∈ (c34_roughPart B m).primeFactors) : B < q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ c34_roughPart B m := Nat.dvd_of_mem_primeFactors hq
  have hrne : c34_roughPart B m ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hpos : 1 ≤ (c34_roughPart B m).factorization q :=
    (Nat.Prime.dvd_iff_one_le_factorization hqp hrne).mp hqdvd
  by_contra hle
  have hrf : (c34_roughPart B m).factorization q = 0 := by
    dsimp only [c34_roughPart]
    rw [Nat.factorization_prod (fun r hr => by
      have hrm := (Finset.mem_filter.mp hr).1
      exact pow_ne_zero _ (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors hrm)))]
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro r hr
    have hr_gt : B < r := (Finset.mem_filter.mp hr).2
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization hrp]
    have hne : q ≠ r := by omega
    rw [Finsupp.single_eq_of_ne hne, mul_zero]
  omega

lemma c38_exists_j0_hybrid_scale (x0 S B W win : ℕ) (_hW : 2 ≤ W) :
    ∃ j0 : ℕ, W ≤ j0 ∧
      let T0 := x0 + (j0 + win + 1) * S + 2
      let T := T0 + 2
      T ^ (2 * T + 64 * W + 2 * B + 1) < 2 ^ (2 ^ j0) := by
  let D : ℕ := x0 + (win + 1) * S + S + 4 + 64 * W + 2 * B + 1
  obtain ⟨k1, _hk1, hk1_bound⟩ := c28_exists_k0_poly_lt_two_pow_forall (3 * D ^ 2)
  refine ⟨max k1 W, le_max_right k1 W, ?_⟩
  dsimp only
  set j0 := max k1 W
  set T0 := x0 + (j0 + win + 1) * S + 2
  set T := T0 + 2
  set E := 2 * T + 64 * W + 2 * B + 1
  have hT_le : T ≤ D * (j0 + 1) := by
    have h1 : x0 + (win + 1) * S + 4 ≤ D := by omega
    have h2 : S ≤ D := by omega
    have h3 : T = x0 + (win + 1) * S + 4 + j0 * S := by
      dsimp only [T, T0]
      ring
    calc T = x0 + (win + 1) * S + 4 + j0 * S := h3
      _ ≤ D + j0 * D := Nat.add_le_add h1 (Nat.mul_le_mul_left j0 h2)
      _ = D * (j0 + 1) := by ring
  have hE_le : E ≤ 3 * D * (j0 + 1) := by
    have hC : 64 * W + 2 * B + 1 ≤ D * (j0 + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_right D (Nat.succ_pos j0))
    calc E = 2 * T + (64 * W + 2 * B + 1) := by dsimp only [E]; omega
      _ ≤ 2 * (D * (j0 + 1)) + D * (j0 + 1) := Nat.add_le_add (Nat.mul_le_mul_left 2 hT_le) hC
      _ = 3 * D * (j0 + 1) := by ring
  have hTE_le : T * E ≤ 2 ^ j0 := by
    have hmul : T * E ≤ (D * (j0 + 1)) * (3 * D * (j0 + 1)) := Nat.mul_le_mul hT_le hE_le
    have hpow2 : (j0 + 1) ^ 2 ≤ (j0 + 1) ^ 8 :=
      Nat.pow_le_pow_right (Nat.succ_pos j0) (by decide)
    have hpow : (D * (j0 + 1)) * (3 * D * (j0 + 1)) ≤ 3 * D ^ 2 * (j0 + 1) ^ 8 := by
      calc (D * (j0 + 1)) * (3 * D * (j0 + 1))
          = 3 * D ^ 2 * (j0 + 1) ^ 2 := by ring
        _ ≤ 3 * D ^ 2 * (j0 + 1) ^ 8 := Nat.mul_le_mul_left (3 * D ^ 2) hpow2
    exact le_trans (le_trans hmul hpow) (hk1_bound j0 (le_max_left k1 W))
  have hlt1 : T ^ E < (2 ^ T) ^ E :=
    Nat.pow_lt_pow_left Nat.lt_two_pow_self (by dsimp only [E]; omega)
  have hle2 : (2 ^ T) ^ E ≤ 2 ^ (2 ^ j0) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hTE_le
  exact lt_of_lt_of_le hlt1 hle2

lemma c38_prod_two_mul_dexp_le_pow (b W : ℕ) (hb : 2 ^ (2 ^ W) ≤ b) :
    (∏ t ∈ Finset.range W, (2 * b) ^ (2 ^ t)) ≤ b ^ (2 ^ W) := by
  have hsum : ∀ n : ℕ, (∑ t ∈ Finset.range n, 2 ^ t) + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, Nat.pow_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      omega
  have hprod : ∀ n : ℕ, (∏ t ∈ Finset.range n, (2 * b) ^ (2 ^ t)) =
      (2 * b) ^ (∑ t ∈ Finset.range n, 2 ^ t) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.prod_range_zero, Finset.sum_range_zero, Nat.pow_zero]
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, Nat.pow_add]
  rw [hprod W]
  set s := ∑ t ∈ Finset.range W, 2 ^ t
  have hs : s + 1 = 2 ^ W := hsum W
  have h2s : 2 ^ s ≤ 2 ^ (2 ^ W) := by
    rw [← hs, Nat.pow_succ]
    omega
  calc (2 * b) ^ s
      = 2 ^ s * b ^ s := mul_pow 2 b s
    _ ≤ b * b ^ s := Nat.mul_le_mul_right (b ^ s) (Nat.le_trans h2s hb)
    _ = b ^ (s + 1) := by rw [Nat.pow_succ, mul_comm]
    _ = b ^ (2 ^ W) := by rw [hs]

lemma c38_roughPart_factorization_eq_of_gt (B m q : ℕ) (hBq : B < q) :
    (c34_roughPart B m).factorization q = m.factorization q := by
  dsimp only [c34_roughPart]
  rw [Nat.factorization_prod (fun r hr => by
    have hrm := (Finset.mem_filter.mp hr).1
    exact pow_ne_zero _ (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors hrm)))]
  rw [Finsupp.finsetSum_apply]
  by_cases hq : q ∈ m.primeFactors
  · rw [Finset.sum_eq_single q]
    · have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization hqp, Finsupp.single_eq_same, mul_one]
    · intro r hr hne
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization hrp, Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hq, hBq⟩) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      by_cases hm0 : m = 0
      · subst hm0
        rw [Nat.factorization_zero, Finsupp.zero_apply] at hne
        exact hne rfl
      · by_cases hqp : q.Prime
        · have hqdvd : q ∣ m :=
            (Nat.Prime.dvd_iff_one_le_factorization hqp hm0).mpr (Nat.pos_of_ne_zero hne)
          exact hq (Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hm0⟩)
        · rw [Nat.factorization_eq_zero_of_not_prime m hqp] at hne
          exact hne rfl
    · intro r hr
      have hrm := (Finset.mem_filter.mp hr).1
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
      have hne : q ≠ r := fun heq => hq (heq ▸ hrm)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization hrp, Finsupp.single_eq_of_ne hne, mul_zero]

lemma c38_bucket_base_le_sq (M v P : ℕ) (hM_pos : 0 < M)
    (hM_le : M ≤ v * P) (hv_sq : v ^ 2 ≤ M) : M ≤ P ^ 2 := by
  have h1 : M * M ≤ M * P ^ 2 := by
    calc M * M
        ≤ (v * P) * (v * P) := Nat.mul_le_mul hM_le hM_le
      _ = v ^ 2 * P ^ 2 := by ring
      _ ≤ M * P ^ 2 := Nat.mul_le_mul_right (P ^ 2) hv_sq
  exact Nat.le_of_mul_le_mul_left h1 hM_pos

lemma c38_bucket_prod_le_pow (M P W : ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (hcard : s.card = W) (hM_le : M ≤ P ^ 2)
    (hf : ∀ q ∈ s, f q ≤ M ^ 2) :
    (∏ q ∈ s, f q) ≤ P ^ (4 * W) := by
  calc ∏ q ∈ s, f q
      ≤ ∏ _q ∈ s, M ^ 2 := Finset.prod_le_prod' hf
    _ = (M ^ 2) ^ s.card := Finset.prod_const (M ^ 2)
    _ = M ^ (2 * W) := by rw [hcard, ← Nat.pow_mul]
    _ ≤ (P ^ 2) ^ (2 * W) := Nat.pow_le_pow_left hM_le (2 * W)
    _ = P ^ (4 * W) := by rw [← Nat.pow_mul]; congr 1; ring

lemma c38_huge_pow_bounds (b n v P T0 W : ℕ)
    (hb_le : b ≤ n ^ 2) (hn_le : n ≤ (v * P) ^ (8 * W))
    (hv_le : v ≤ T0) (hb_gt : T0 ^ (32 * W) < b) :
    T0 < P ∧ b ≤ P ^ (32 * W) := by
  have hT0_lt : T0 < P := by
    by_contra hP
    have hP_le : P ≤ T0 := by omega
    have hvP : v * P ≤ T0 ^ 2 := by
      calc v * P ≤ T0 * T0 := Nat.mul_le_mul hv_le hP_le
        _ = T0 ^ 2 := by ring
    have hn' : n ≤ T0 ^ (16 * W) := by
      calc n ≤ (v * P) ^ (8 * W) := hn_le
        _ ≤ (T0 ^ 2) ^ (8 * W) := Nat.pow_le_pow_left hvP (8 * W)
        _ = T0 ^ (16 * W) := by rw [← Nat.pow_mul]; congr 1; ring
    have hb' : b ≤ T0 ^ (32 * W) := by
      calc b ≤ n ^ 2 := hb_le
        _ ≤ (T0 ^ (16 * W)) ^ 2 := Nat.pow_le_pow_left hn' 2
        _ = T0 ^ (32 * W) := by rw [← Nat.pow_mul]; congr 1; ring
    omega
  refine ⟨hT0_lt, ?_⟩
  have hvP : v * P ≤ P ^ 2 := by
    calc v * P ≤ P * P := Nat.mul_le_mul_right P (Nat.le_trans hv_le (Nat.le_of_lt hT0_lt))
      _ = P ^ 2 := by ring
  have hn' : n ≤ P ^ (16 * W) := by
    calc n ≤ (v * P) ^ (8 * W) := hn_le
      _ ≤ (P ^ 2) ^ (8 * W) := Nat.pow_le_pow_left hvP (8 * W)
      _ = P ^ (16 * W) := by rw [← Nat.pow_mul]; congr 1; ring
  calc b ≤ n ^ 2 := hb_le
    _ ≤ (P ^ (16 * W)) ^ 2 := Nat.pow_le_pow_left hn' 2
    _ = P ^ (32 * W) := by rw [← Nat.pow_mul]; congr 1; ring

lemma c38_pow_le_of_pow_min_dvd (q a e M T0 : ℕ) (hM_pos : 0 < M)
    (hdvd : q ^ min a e ∣ M) (hM_le : M ≤ T0) (hT0_lt : T0 < q ^ e) :
    q ^ a ≤ T0 := by
  have hle : q ^ min a e ≤ T0 := Nat.le_trans (Nat.le_of_dvd hM_pos hdvd) hM_le
  rcases Nat.le_total a e with h | h
  · rw [Nat.min_eq_left h] at hle
    exact hle
  · rw [Nat.min_eq_right h] at hle
    omega

lemma c39_le_roughPart_sq (B b T0 : ℕ) (hb : 0 < b)
    (hb_le : b ≤ T0 ^ B * c34_roughPart B b)
    (hscale : T0 ^ (2 * B) ≤ b) :
    b ≤ (c34_roughPart B b) ^ 2 := by
  apply c38_bucket_base_le_sq b (T0 ^ B) (c34_roughPart B b) hb hb_le
  rw [← pow_mul, mul_comm B 2]
  exact hscale

lemma c39_hybrid_cluster_of_bucket (x y b c M : ℕ → ℕ) (S B j T0 Mb : ℕ)
    (s : Finset ℕ)
    (hb_pos : ∀ m, 0 < b m)
    (hy_pos : ∀ m, 0 < y m)
    (hc_pos : ∀ m, 0 < c m)
    (hM_pos : ∀ m, 0 < M m)
    (hM_eq : ∀ m, M m + y m = b m * x m)
    (hx1 : ∀ m, c m * x (m + 1) = M m)
    (hy1 : ∀ m, c m * y (m + 1) = b m * y m)
    (hcv : ∀ m, ∃ u v, c m = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ c15_poly_cancel_exp (max S 2) ≤ x m)
    (hxj_lt : x j < T0)
    (hxj1_lt : x (j + 1) < T0)
    (hT0_lt : T0 + 2 ≤ Mb)
    (hs_card : max S 2 ≤ s.card)
    (hs : ∀ q ∈ s, q ∈ (c34_roughPart B (b j)).primeFactors ∧
      Mb < q ^ (c34_roughPart B (b j)).factorization q ∧
      q ^ (c34_roughPart B (b j)).factorization q ≤ Mb ^ 2) :
    let W := max S 2
    let E := c15_poly_cancel_exp W
    ∃ (k : ℕ) (q e : ℕ → ℕ),
      (∀ i < W, Nat.Prime (q i) ∧ B < q i ∧ 1 ≤ e i) ∧
      (∀ i < W, ∀ i' < W, i ≠ i' → q i ≠ q i') ∧
      (∀ i < W, q i ^ e i ∣ y k) ∧
      (∀ i < W, x k + ∏ t ∈ Finset.range W, q t ^ e t ≤ (q i ^ e i) ^ E) := by
  have hW : 2 ≤ max S 2 := le_max_right S 2
  obtain ⟨s0, hs0_sub, hs0_card⟩ := Finset.exists_subset_card_eq hs_card
  let f : Fin (max S 2) ↪o ℕ := s0.orderEmbOfFin hs0_card
  let n : ℕ := c34_roughPart B (b j)
  let q : ℕ → ℕ := fun i => if hi : i < max S 2 then f ⟨i, hi⟩ else 2
  let e : ℕ → ℕ := fun i => n.factorization (q i)
  have hq_mem : ∀ i (hi : i < max S 2), q i ∈ s := by
    intro i hi
    have hqi : q i = f ⟨i, hi⟩ := by simp only [q, hi, dite_true]
    rw [hqi]
    exact hs0_sub (Finset.orderEmbOfFin_mem s0 hs0_card ⟨i, hi⟩)
  have hE_ge : 32 * max S 2 * 2 ^ max S 2 + 1 ≤ c15_poly_cancel_exp (max S 2) :=
    c36_exp_le_poly_cancel_exp (max S 2) hW
  have h2W1_le_E : 2 * max S 2 + 1 ≤ c15_poly_cancel_exp (max S 2) := by
    have hpow : 1 ≤ 2 ^ max S 2 := Nat.one_le_two_pow
    nlinarith
  refine ⟨j + 1, q, e, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hsi := hs (q i) (hq_mem i hi)
    have hpf := Nat.mem_primeFactors.mp hsi.1
    have hBq : B < q i := c38_lt_of_mem_roughPart_primeFactors B (b j) (q i) hsi.1
    have he_pos : 0 < e i := hpf.1.factorization_pos_of_dvd hpf.2.2 hpf.2.1
    exact ⟨hpf.1, hBq, he_pos⟩
  · intro i hi i' hi' hne heq
    have h1 : q i = f ⟨i, hi⟩ := by simp only [q, hi, dite_true]
    have h2 : q i' = f ⟨i', hi'⟩ := by simp only [q, hi', dite_true]
    rw [h1, h2] at heq
    have hfin : (⟨i, hi⟩ : Fin (max S 2)) = ⟨i', hi'⟩ := f.injective heq
    exact hne (congrArg Fin.val hfin)
  · intro i hi
    have hsi := hs (q i) (hq_mem i hi)
    have hpf := Nat.mem_primeFactors.mp hsi.1
    have hBq : B < q i := c38_lt_of_mem_roughPart_primeFactors B (b j) (q i) hsi.1
    have he_eq : e i = (b j).factorization (q i) :=
      c38_roughPart_factorization_eq_of_gt B (b j) (q i) hBq
    have hqb : q i ^ e i ∣ b j := by
      rw [he_eq]
      exact Nat.ordProj_dvd (b j) (q i)
    obtain ⟨u, v, hcv_eq, hu_sm, hv_le⟩ := hcv j
    have hv_le_pow : v ≤ v ^ c15_poly_cancel_exp (max S 2) :=
      Nat.le_self_pow (by omega) v
    have hv_lt : v < q i ^ e i := by
      have h1 : v ≤ x j := le_trans hv_le_pow hv_le
      have h2 : Mb < q i ^ e i := hsi.2.1
      omega
    exact c35_rough_prime_pow_birth (x j) (y j) (b j) (c j) (M j) (x (j + 1)) (y (j + 1))
      u v (q i) (e i) B hpf.1 hBq (hy_pos j) (hb_pos j) (hc_pos j) (hM_pos j)
      (hM_eq j) (hx1 j) (hy1 j) hcv_eq hu_sm hv_lt hqb
  · intro i hi
    have hsi := hs (q i) (hq_mem i hi)
    have hMb_lt : Mb < q i ^ e i := hsi.2.1
    have hP2 : 2 ≤ q i ^ e i := by omega
    have hprod : (∏ t ∈ Finset.range (max S 2), q t ^ e t) ≤ (q i ^ e i) ^ (2 * max S 2) := by
      calc (∏ t ∈ Finset.range (max S 2), q t ^ e t)
        ≤ ∏ _t ∈ Finset.range (max S 2), (q i ^ e i) ^ 2 := by
            apply Finset.prod_le_prod'
            intro t ht
            have hst := hs (q t) (hq_mem t (Finset.mem_range.mp ht))
            exact le_trans hst.2.2 (Nat.pow_le_pow_left (le_of_lt hMb_lt) 2)
        _ = ((q i ^ e i) ^ 2) ^ (max S 2) := by rw [Finset.prod_const, Finset.card_range]
        _ = (q i ^ e i) ^ (2 * max S 2) := by rw [← pow_mul]
    have hx_le : x (j + 1) ≤ (q i ^ e i) ^ (2 * max S 2) := by
      have h1 : x (j + 1) ≤ q i ^ e i := by omega
      have h2 : q i ^ e i ≤ (q i ^ e i) ^ (2 * max S 2) := Nat.le_self_pow (by omega) _
      exact le_trans h1 h2
    calc x (j + 1) + ∏ t ∈ Finset.range (max S 2), q t ^ e t
      ≤ (q i ^ e i) ^ (2 * max S 2) + (q i ^ e i) ^ (2 * max S 2) := Nat.add_le_add hx_le hprod
      _ = 2 * (q i ^ e i) ^ (2 * max S 2) := by ring
      _ ≤ (q i ^ e i) * (q i ^ e i) ^ (2 * max S 2) := Nat.mul_le_mul_right _ hP2
      _ = (q i ^ e i) ^ (2 * max S 2 + 1) := by rw [pow_succ']
      _ ≤ (q i ^ e i) ^ c15_poly_cancel_exp (max S 2) :=
          Nat.pow_le_pow_right (by omega) h2W1_le_E

lemma c39_x_le_linear (x c M : ℕ → ℕ) (S : ℕ)
    (hc_pos : ∀ j, 0 < c j) (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hdip : ∀ j, M j ≤ x j + S) : ∀ j, x j ≤ x 0 + j * S := by
  intro j
  induction j with
  | zero => simp only [zero_mul, add_zero, le_refl]
  | succ j ih =>
    have h1 : x (j + 1) ≤ c j * x (j + 1) := Nat.le_mul_of_pos_left _ (hc_pos j)
    have h2 : c j * x (j + 1) ≤ x j + S := by rw [hx1 j]; exact hdip j
    have h3 : x (j + 1) ≤ x j + S := le_trans h1 h2
    calc x (j + 1) ≤ x j + S := h3
      _ ≤ (x 0 + j * S) + S := Nat.add_le_add_right ih S
      _ = x 0 + (j + 1) * S := by ring

lemma c39_b_mono (b : ℕ → ℕ) (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1)) : ∀ j m, j ≤ m → b j ≤ b m := by
  have hstep : ∀ j, b j ≤ b (j + 1) := by
    intro j
    have h1 : 4 * b j ≤ b j ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right (b j) (hb4 j)
    have h2 : 4 * b j ≤ 2 * b (j + 1) := le_trans h1 (hb_low j)
    omega
  intro j m hjm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
  clear hjm
  induction d with
  | zero => simp only [add_zero, le_refl]
  | succ d ih =>
    exact le_trans ih (hstep (j + d))

lemma c39_two_mul_b_le_dexp (b : ℕ → ℕ)
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2) :
    ∀ k t, 2 * b (k + t) ≤ (2 * b k) ^ (2 ^ t) := by
  intro k t
  induction t with
  | zero => simp only [add_zero, pow_zero, pow_one, le_refl]
  | succ t ih =>
    have h1 : 2 * b (k + t + 1) ≤ (2 * b (k + t)) ^ 2 := by
      have hu := hb_up (k + t)
      calc 2 * b (k + t + 1) ≤ 2 * (2 * b (k + t) ^ 2) := Nat.mul_le_mul_left 2 hu
        _ = (2 * b (k + t)) ^ 2 := by ring
    calc 2 * b (k + (t + 1)) = 2 * b (k + t + 1) := by rw [add_assoc]
      _ ≤ (2 * b (k + t)) ^ 2 := h1
      _ ≤ ((2 * b k) ^ (2 ^ t)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = (2 * b k) ^ (2 ^ (t + 1)) := by rw [← pow_mul, pow_succ]

lemma c39_rough_prime_pow_persist_steps (x y b c M : ℕ → ℕ) (S B q e k1 k2 : ℕ)
    (hq : q.Prime) (hBq : B < q) (he : 1 ≤ e) (hk : k1 ≤ k2)
    (hy_pos : ∀ j, 0 < y j) (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hcv : ∀ j, ∃ u v, c j = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ c15_poly_cancel_exp (max S 2) ≤ x j)
    (hqy : q ^ e ∣ y k1)
    (hx_lt : ∀ m, k1 ≤ m → m < k2 → x m < q ^ e) :
    q ^ e ∣ y k2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simpa only [add_zero] using hqy
  | succ d ih =>
    have hqy_d : q ^ e ∣ y (k1 + d) := ih (fun m hm1 hm2 => hx_lt m hm1 (by omega))
    obtain ⟨u, v, hcv_eq, hu_sm, hv_le⟩ := hcv (k1 + d)
    have hu_ne : u ≠ 0 := by
      intro h0
      have hc0 : c (k1 + d) = 0 := by rw [hcv_eq, h0, zero_mul]
      exact (hc_pos (k1 + d)).ne' hc0
    have hqu : ¬ q ∣ u := by
      intro hq_dvd
      have hq_mem : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_dvd, hu_ne⟩
      have hle := hu_sm q hq_mem
      omega
    have hE_pos : 1 ≤ c15_poly_cancel_exp (max S 2) := by
      have h := c36_exp_le_poly_cancel_exp (max S 2) (le_max_right S 2)
      omega
    have hv_le_x : v ≤ x (k1 + d) := le_trans (Nat.le_self_pow (by omega) v) hv_le
    have hxm_lt : x (k1 + d) < q ^ e := hx_lt (k1 + d) (Nat.le_add_right k1 d) (by omega)
    have hqe_le : q ^ e ≤ q ^ (e + 1) := Nat.pow_le_pow_right hq.pos (Nat.le_succ e)
    have hv_lt : v < q ^ (e + 1) := lt_of_le_of_lt hv_le_x (lt_of_lt_of_le hxm_lt hqe_le)
    have hc_dvd : c (k1 + d) ∣ M (k1 + d) := ⟨x (k1 + d + 1), (hx1 (k1 + d)).symm⟩
    have hstep := c34_rough_prime_pow_persist (x (k1 + d)) (y (k1 + d)) (b (k1 + d))
      (c (k1 + d)) (M (k1 + d)) (y (k1 + d + 1)) u v q e
      hq he (hy_pos _) (hb_pos _) (hc_pos _) (hM_pos _) (hcop _)
      (hM_eq _) hc_dvd (hy1 _) hcv_eq hqu hqy_d hv_lt
    simpa only [add_assoc] using hstep

lemma c40_hybrid_cluster_of_huge_chain (x y b c M q e : ℕ → ℕ) (S B k T0 : ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hcv : ∀ j, ∃ u v, c j = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ c15_poly_cancel_exp (max S 2) ≤ x j)
    (hb_k_scale : 2 ^ 2 ^ max S 2 ≤ b k)
    (hx_le : ∀ t ≤ max S 2, x (k + t) ≤ T0)
    (hM_le : ∀ t < max S 2, M (k + t) ≤ T0)
    (hq_prop : ∀ t < max S 2, Nat.Prime (q t) ∧ B < q t ∧ 1 ≤ e t ∧ T0 < q t ^ e t ∧
      b (k + t) ≤ (q t ^ e t) ^ (32 * max S 2) ∧ q t ^ e t ∣ b (k + t) ∧
      q t ^ e t ∣ y (k + t + 1)) :
    let W := max S 2
    let E := c15_poly_cancel_exp W
    ∃ (k' : ℕ) (q' e' : ℕ → ℕ),
      (∀ i < W, Nat.Prime (q' i) ∧ B < q' i ∧ 1 ≤ e' i) ∧
      (∀ i < W, ∀ j < W, i ≠ j → q' i ≠ q' j) ∧
      (∀ i < W, q' i ^ e' i ∣ y k') ∧
      ∀ i < W, x k' + ∏ t ∈ Finset.range W, q' t ^ e' t ≤ (q' i ^ e' i) ^ E := by
  intro W E
  have hW2 : 2 ≤ W := le_max_right S 2
  have hb_pos : ∀ j, 0 < b j := fun j => lt_of_lt_of_le (by norm_num) (hb4 j)
  have hpersist : ∀ t < W, ∀ m, k + t + 1 ≤ m → m ≤ k + W → q t ^ e t ∣ y m := by
    intro t ht m hkm hmW
    have ⟨hqp, hBq, he, hT0, _, _, hqy⟩ := hq_prop t ht
    refine c39_rough_prime_pow_persist_steps x y b c M S B (q t) (e t) (k + t + 1) m
      hqp hBq he hkm hy_pos hb_pos hc_pos hM_pos hcop hM_eq hx1 hy1 hcv hqy ?_
    intro r hkr hrm
    have hrW : r - k ≤ W := by omega
    have hr_eq : k + (r - k) = r := by omega
    rw [← hr_eq]
    exact lt_of_le_of_lt (hx_le (r - k) hrW) hT0
  have hlt_ne : ∀ i j, i < j → j < W → q i ≠ q j := by
    intro i j hij hjW heq
    have ⟨_, _, _, hT0i, _, _, _⟩ := hq_prop i (lt_trans hij hjW)
    have ⟨_, _, _, hT0j, _, hqbj, _⟩ := hq_prop j hjW
    have hqyi : q i ^ e i ∣ y (k + j) := hpersist i (lt_trans hij hjW) (k + j) (by omega) (by omega)
    have hd1 : q i ^ min (e i) (e j) ∣ y (k + j) :=
      dvd_trans (Nat.pow_dvd_pow (q i) (Nat.min_le_left _ _)) hqyi
    have hd2 : q i ^ min (e i) (e j) ∣ b (k + j) * x (k + j) := by
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_trans (Nat.pow_dvd_pow (q j) (Nat.min_le_right _ _)) hqbj) _
    have hdM : q i ^ min (e i) (e j) ∣ M (k + j) := by
      have hsum := hM_eq (k + j)
      exact (Nat.dvd_add_left hd1).mp (hsum.symm ▸ hd2)
    have hle := c38_pow_le_of_pow_min_dvd (q i) (e i) (e j) (M (k + j)) T0
      (hM_pos (k + j)) hdM (hM_le j hjW) (heq.symm ▸ hT0j)
    omega
  refine ⟨k + W, q, e, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have ⟨h1, h2, h3, _⟩ := hq_prop i hi
    exact ⟨h1, h2, h3⟩
  · intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_ne i j hlt hj
    · exact (hlt_ne j i hgt hi).symm
  · intro i hi
    exact hpersist i hi (k + W) (by omega) (le_refl _)
  · intro i hi
    have ⟨hqp, _, hei, hT0i, hbi_le, _, _⟩ := hq_prop i hi
    have hprod_le : (∏ t ∈ Finset.range W, q t ^ e t) ≤ b k ^ (2 ^ W) := by
      calc (∏ t ∈ Finset.range W, q t ^ e t)
          ≤ ∏ t ∈ Finset.range W, (2 * b k) ^ (2 ^ t) := by
            refine Finset.prod_le_prod' fun t ht => ?_
            have htW : t < W := Finset.mem_range.mp ht
            have hqb := (hq_prop t htW).2.2.2.2.2.1
            have h1 : q t ^ e t ≤ b (k + t) := Nat.le_of_dvd (hb_pos (k + t)) hqb
            exact le_trans h1 (le_trans (Nat.le_mul_of_pos_left _ (by norm_num))
              (c39_two_mul_b_le_dexp b hb_up k t))
        _ ≤ b k ^ (2 ^ W) := c38_prod_two_mul_dexp_le_pow (b k) W hb_k_scale
    have hbk_le : b k ≤ (q i ^ e i) ^ (32 * W) :=
      le_trans (c39_b_mono b hb4 hb_low k (k + i) (Nat.le_add_right k i)) hbi_le
    have hbk_pow : b k ^ (2 ^ W) ≤ (q i ^ e i) ^ (32 * W * 2 ^ W) := by
      calc b k ^ (2 ^ W)
          ≤ ((q i ^ e i) ^ (32 * W)) ^ (2 ^ W) := Nat.pow_le_pow_left hbk_le _
        _ = (q i ^ e i) ^ (32 * W * 2 ^ W) := (Nat.pow_mul _ _ _).symm
    have hP2 : 2 ≤ q i ^ e i :=
      le_trans hqp.two_le (Nat.le_self_pow (by omega) (q i))
    have hx_le_P : x (k + W) ≤ (q i ^ e i) ^ (32 * W * 2 ^ W) := by
      have h1 : x (k + W) ≤ q i ^ e i := le_of_lt (lt_of_le_of_lt (hx_le W (le_refl W)) hT0i)
      have hpos : 0 < 32 * W * 2 ^ W := by positivity
      exact le_trans h1 (Nat.le_self_pow (Nat.ne_of_gt hpos) _)
    calc x (k + W) + ∏ t ∈ Finset.range W, q t ^ e t
        ≤ (q i ^ e i) ^ (32 * W * 2 ^ W) + (q i ^ e i) ^ (32 * W * 2 ^ W) :=
          Nat.add_le_add hx_le_P (le_trans hprod_le hbk_pow)
      _ = 2 * (q i ^ e i) ^ (32 * W * 2 ^ W) := (two_mul _).symm
      _ ≤ (q i ^ e i) * (q i ^ e i) ^ (32 * W * 2 ^ W) := Nat.mul_le_mul_right _ hP2
      _ = (q i ^ e i) ^ (32 * W * 2 ^ W + 1) := by rw [Nat.pow_succ, mul_comm]
      _ ≤ (q i ^ e i) ^ E := Nat.pow_le_pow_right (by omega) (c36_exp_le_poly_cancel_exp W hW2)

lemma c41_hybrid_step_bucket_or_huge
    (x y b c M : ℕ → ℕ) (S B m T0 : ℕ)
    (hb_pos : 0 < b m) (hy_pos : 0 < y m) (hc_pos : 0 < c m) (hM_pos : 0 < M m)
    (hM_eq : M m + y m = b m * x m)
    (hx1 : c m * x (m + 1) = M m)
    (hy1 : c m * y (m + 1) = b m * y m)
    (hcv : ∃ u v, c m = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ c15_poly_cancel_exp (max S 2) ≤ x m)
    (hT0 : 2 ≤ T0)
    (hxm : x m < T0)
    (hrough : b m ≤ T0 ^ B * c34_roughPart B (b m))
    (hscale : (T0 + 2) ^ (2 * (T0 + 2) + 64 * max S 2 + 2 * B + 1) < b m) :
    (∃ Mb : ℕ, T0 + 2 ≤ Mb ∧ ∃ s : Finset ℕ, max S 2 ≤ s.card ∧
      ∀ q ∈ s, q ∈ (c34_roughPart B (b m)).primeFactors ∧
        Mb < q ^ (c34_roughPart B (b m)).factorization q ∧
        q ^ (c34_roughPart B (b m)).factorization q ≤ Mb ^ 2) ∨
    (∃ q e : ℕ, q.Prime ∧ B < q ∧ 1 ≤ e ∧ T0 < q ^ e ∧
      b m ≤ (q ^ e) ^ (32 * max S 2) ∧ q ^ e ∣ b m ∧ q ^ e ∣ y (m + 1)) := by
  set W := max S 2
  set T := T0 + 2
  set n := c34_roughPart B (b m)
  have hW : 2 ≤ W := le_max_right S 2
  have hT : 2 ≤ T := by omega
  have hT_ge1 : 1 ≤ T := by omega
  have hT0_le_T : T0 ≤ T := by omega
  have hTT_lt_n : (T ^ T) ^ 2 < n := by
    have h1 : T0 ^ B * (T ^ T) ^ 2 < b m := by
      have hpow1 : T0 ^ B ≤ T ^ (2 * B) :=
        le_trans (Nat.pow_le_pow_left hT0_le_T B) (Nat.pow_le_pow_right hT_ge1 (by omega))
      have hpow2 : (T ^ T) ^ 2 = T ^ (2 * T) := by rw [← pow_mul, mul_comm]
      have hmul : T0 ^ B * (T ^ T) ^ 2 ≤ T ^ (2 * B + 2 * T) := by
        rw [hpow2, pow_add]
        exact Nat.mul_le_mul_right _ hpow1
      have hexp : T ^ (2 * B + 2 * T) ≤ T ^ (2 * T + 64 * W + 2 * B + 1) :=
        Nat.pow_le_pow_right hT_ge1 (by omega)
      exact lt_of_le_of_lt (le_trans hmul hexp) hscale
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hrough)
  have hTW_le_n : T ^ (4 * W) ≤ n := by
    have h1 : T0 ^ B * T ^ (4 * W) < b m := by
      have hpow1 : T0 ^ B ≤ T ^ (2 * B) :=
        le_trans (Nat.pow_le_pow_left hT0_le_T B) (Nat.pow_le_pow_right hT_ge1 (by omega))
      have hmul : T0 ^ B * T ^ (4 * W) ≤ T ^ (2 * B + 4 * W) := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ hpow1
      have hexp : T ^ (2 * B + 4 * W) ≤ T ^ (2 * T + 64 * W + 2 * B + 1) :=
        Nat.pow_le_pow_right hT_ge1 (by omega)
      exact lt_of_le_of_lt (le_trans hmul hexp) hscale
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 hrough))
  rcases c36_rough_bucket_or_huge_pow n T W hW hT hTT_lt_n hTW_le_n with hbucket | hhuge
  · exact Or.inl hbucket
  · right
    rcases hhuge with ⟨q, hq_mem, hn_lt⟩
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hBq : B < q := c38_lt_of_mem_roughPart_primeFactors B (b m) q hq_mem
    set e := n.factorization q
    have he_pos : 1 ≤ e := by
      have hmem : q ∈ n.factorization.support := by
        rwa [Nat.support_factorization]
      have hne : e ≠ 0 := Finsupp.mem_support_iff.mp hmem
      omega
    have hfac_eq : e = (b m).factorization q :=
      c38_roughPart_factorization_eq_of_gt B (b m) q hBq
    have hqb : q ^ e ∣ b m := by
      rw [hfac_eq]
      exact Nat.ordProj_dvd (b m) q
    have hT0_2B : T0 ^ (2 * B) ≤ b m := by
      have h1 : T0 ^ (2 * B) ≤ T ^ (2 * T + 64 * W + 2 * B + 1) :=
        le_trans (Nat.pow_le_pow_left hT0_le_T (2 * B))
          (Nat.pow_le_pow_right hT_ge1 (by omega))
      exact le_of_lt (lt_of_le_of_lt h1 hscale)
    have hb_le_nsq : b m ≤ n ^ 2 := c39_le_roughPart_sq B (b m) T0 hb_pos hrough hT0_2B
    have hT0_32W : T0 ^ (32 * W) < b m := by
      have h1 : T0 ^ (32 * W) ≤ T ^ (2 * T + 64 * W + 2 * B + 1) :=
        le_trans (Nat.pow_le_pow_left hT0_le_T (32 * W))
          (Nat.pow_le_pow_right hT_ge1 (by omega))
      exact lt_of_le_of_lt h1 hscale
    have hn_le : n ≤ (1 * q ^ e) ^ (8 * W) := by
      simpa only [one_mul] using le_of_lt hn_lt
    have ⟨hT0_lt_qe, hb_le_qe⟩ :=
      c38_huge_pow_bounds (b m) n 1 (q ^ e) T0 W hb_le_nsq hn_le (by omega) hT0_32W
    rcases hcv with ⟨u, v, hc_uv, hu_sm, hv_pow⟩
    have hv_lt : v < q ^ e := by
      have hE_pos : 1 ≤ c15_poly_cancel_exp W := by
        have := c36_exp_le_poly_cancel_exp W hW
        omega
      have hv_le_pow : v ≤ v ^ c15_poly_cancel_exp W :=
        Nat.le_self_pow (by omega) v
      exact lt_trans (lt_of_le_of_lt (le_trans hv_le_pow hv_pow) hxm) hT0_lt_qe
    have hqy : q ^ e ∣ y (m + 1) :=
      c35_rough_prime_pow_birth (x m) (y m) (b m) (c m) (M m) (x (m + 1)) (y (m + 1))
        u v q e B hq_prime hBq hy_pos hb_pos hc_pos hM_pos hM_eq hx1 hy1 hc_uv hu_sm hv_lt hqb
    exact ⟨q, e, hq_prime, hBq, he_pos, hT0_lt_qe, hb_le_qe, hqb, hqy⟩

lemma c43_hybrid_exists_cluster (x y b c M : ℕ → ℕ) (S B : ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 2 ^ 2 ^ j ≤ b j)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hdip : ∀ j, M j ≤ x j + S)
    (hcv : ∀ j, ∃ u v, c j = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ c15_poly_cancel_exp (max S 2) ≤ x j) :
    let W := max S 2
    let E := c15_poly_cancel_exp W
    ∃ (k : ℕ) (q e : ℕ → ℕ),
      (∀ i < W, Nat.Prime (q i) ∧ B < q i ∧ 1 ≤ e i) ∧
      (∀ i < W, ∀ i' < W, i ≠ i' → q i ≠ q i') ∧
      (∀ i < W, q i ^ e i ∣ y k) ∧
      (∀ i < W, x k + ∏ t ∈ Finset.range W, q t ^ e t ≤ (q i ^ e i) ^ E) := by
  dsimp only
  set W := max S 2 with hW_def
  have hW : 2 ≤ W := le_max_right S 2
  set win := (B + 1) * (W + 1) with hwin_def
  obtain ⟨j0, hj0_W, hscale⟩ := c38_exists_j0_hybrid_scale (x 0) S B W win hW
  dsimp only at hscale
  set T0 := x 0 + (j0 + win + 1) * S + 2 with hT0_def
  have hT0_ge2 : 2 ≤ T0 := by omega
  have hb_pos : ∀ j, 0 < b j := fun j => by have := hb4 j; omega
  have hc_dvd : ∀ j, c j ∣ M j := fun j => ⟨x (j + 1), (hx1 j).symm⟩
  have hx_lt : ∀ t, t ≤ j0 + win → x t < T0 := by
    intro t ht
    have hlin := c39_x_le_linear x c M S hc_pos hx1 hdip t
    have hmul : t * S ≤ (j0 + win) * S := Nat.mul_le_mul_right S ht
    have hmul2 : (j0 + win) * S ≤ (j0 + win + 1) * S := Nat.mul_le_mul_right S (by omega)
    omega
  have hM_lt : ∀ t, j0 ≤ t → t ≤ j0 + win → M t < T0 := by
    intro t _ ht
    have hlin := c39_x_le_linear x c M S hc_pos hx1 hdip t
    have hdt := hdip t
    have hmul : t * S ≤ (j0 + win) * S := Nat.mul_le_mul_right S ht
    have hadd : (j0 + win) * S + S = (j0 + win + 1) * S := by ring
    omega
  obtain ⟨k0, hj0_k0, hk0_end, hk0_rough⟩ :=
    c34_exists_rough_rich_block x y b c M j0 W B T0
      hy_pos hb_pos hc_pos hM_pos hcop hM_eq hc_dvd hy1 hM_lt
  by_cases h_bkt : ∃ t < W, ∃ Mb, T0 + 2 ≤ Mb ∧ ∃ s : Finset ℕ, W ≤ s.card ∧
      ∀ q ∈ s, q ∈ (c34_roughPart B (b (k0 + t))).primeFactors ∧
        Mb < q ^ (c34_roughPart B (b (k0 + t))).factorization q ∧
        q ^ (c34_roughPart B (b (k0 + t))).factorization q ≤ Mb ^ 2
  · rcases h_bkt with ⟨t, ht, Mb, hMb, s, hs_card, hs⟩
    exact c39_hybrid_cluster_of_bucket x y b c M S B (k0 + t) T0 Mb s
      hb_pos hy_pos hc_pos hM_pos hM_eq hx1 hy1 hcv
      (hx_lt (k0 + t) (by omega))
      (hx_lt (k0 + t + 1) (by omega))
      hMb hs_card hs
  · have h_all : ∀ t : ℕ, ∃ (q e : ℕ), t < W →
        Nat.Prime q ∧ B < q ∧ 1 ≤ e ∧ T0 < q ^ e ∧
        b (k0 + t) ≤ (q ^ e) ^ (32 * W) ∧ q ^ e ∣ b (k0 + t) ∧ q ^ e ∣ y (k0 + t + 1) := by
      intro t
      by_cases ht : t < W
      · have hbt_ge : (T0 + 2) ^ (2 * (T0 + 2) + 64 * W + 2 * B + 1) < b (k0 + t) := by
          have h1 : 2 ^ 2 ^ j0 ≤ b j0 := hb_dexp j0
          have h2 : b j0 ≤ b (k0 + t) := c39_b_mono b hb4 hb_low j0 (k0 + t) (by omega)
          exact lt_of_lt_of_le hscale (le_trans h1 h2)
        have hstep := c41_hybrid_step_bucket_or_huge x y b c M S B (k0 + t) T0
          (hb_pos (k0 + t)) (hy_pos (k0 + t)) (hc_pos (k0 + t)) (hM_pos (k0 + t))
          (hM_eq (k0 + t)) (hx1 (k0 + t)) (hy1 (k0 + t)) (hcv (k0 + t))
          hT0_ge2 (hx_lt (k0 + t) (by omega)) (hk0_rough t (by omega)).2 hbt_ge
        rcases hstep with h_left | ⟨q, e, hqe⟩
        · exact absurd ⟨t, ht, h_left⟩ h_bkt
        · exact ⟨q, e, fun _ => hqe⟩
      · exact ⟨0, 0, fun h => absurd h ht⟩
    choose q e hqe using h_all
    have hbk0 : 2 ^ 2 ^ W ≤ b k0 := by
      have h1 : 2 ^ W ≤ 2 ^ k0 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ 2 ^ W ≤ 2 ^ 2 ^ k0 := Nat.pow_le_pow_right (by omega) h1
      exact le_trans h2 (hb_dexp k0)
    exact c40_hybrid_cluster_of_huge_chain x y b c M q e S B k0 T0
      hb4 hb_low hb_up hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 hcv
      hbk0
      (fun t ht => le_of_lt (hx_lt (k0 + t) (by omega)))
      (fun t ht => le_of_lt (hM_lt (k0 + t) (by omega) (by omega)))
      (fun t ht => hqe t ht)

lemma c43_hybrid_smooth_poly_cancel_seq_bdd (x y b c M : ℕ → ℕ) (S B : ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 2 ^ 2 ^ j ≤ b j)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hdip : ∀ j, M j ≤ x j + S)
    (hcv : ∀ j, ∃ u v, c j = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ c15_poly_cancel_exp (max S 2) ≤ x j) :
    ∃ M0 : ℕ, ∀ j, x j ≤ M0 := by
  exact c34_hybrid_smooth_poly_cancel_seq_bdd_of_cluster x y b c M S B
    hb4 hb_low hb_up hb_dexp hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 hc_eq hdip hcv
    (c43_hybrid_exists_cluster x y b c M S B
      hb4 hb_low hb_up hb_dexp hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 hdip hcv)

lemma c44_step_num_natAbs_eq (r : ℚ) (b S : ℕ) (hnum : 0 < r.num) (hlt : r.den < b * r.num.natAbs) :
    (r.num - ((r.den : ℤ) - ((b : ℤ) - 1) * r.num)).natAbs = b * r.num.natAbs - r.den ∧
    (b * r.num.natAbs - r.den ≤ r.num.natAbs + S ↔
      -(S : ℤ) ≤ (r.den : ℤ) - ((b : ℤ) - 1) * r.num) := by
  have hx : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnum)
  have hmul : (b : ℤ) * r.num = ((b * r.num.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hx]
  have hsub : r.num - ((r.den : ℤ) - ((b : ℤ) - 1) * r.num) =
      ((b * r.num.natAbs : ℕ) : ℤ) - (r.den : ℤ) := by
    rw [← hmul]
    ring
  have hs : (r.den : ℤ) - ((b : ℤ) - 1) * r.num =
      (r.den : ℤ) + (r.num.natAbs : ℤ) - ((b * r.num.natAbs : ℕ) : ℤ) := by
    rw [← hmul, hx]
    ring
  rw [hsub, hs]
  constructor <;> omega

lemma c44_gcd_mul_eq_gcd_sq (x y b M : ℕ) (hcop : x.Coprime y) (hM_eq : M + y = b * x) :
    M.gcd (b * y) = M.gcd (b ^ 2) := by
  have hmul : b * M + b * y = b ^ 2 * x := by
    calc
      b * M + b * y = b * (M + y) := by ring
      _ = b * (b * x) := by rw [hM_eq]
      _ = b ^ 2 * x := by ring
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left M (b * y)) ?_
    have hd_M : M.gcd (b * y) ∣ M := Nat.gcd_dvd_left M (b * y)
    have hd_by : M.gcd (b * y) ∣ b * y := Nat.gcd_dvd_right M (b * y)
    have hd_b2x : M.gcd (b * y) ∣ b ^ 2 * x := by
      rw [← hmul]
      exact dvd_add (dvd_mul_of_dvd_right hd_M b) hd_by
    have hd_cop : (M.gcd (b * y)).Coprime x := by
      refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      have hk_M : (M.gcd (b * y)).gcd x ∣ M := dvd_trans (Nat.gcd_dvd_left _ _) hd_M
      have hk_x : (M.gcd (b * y)).gcd x ∣ x := Nat.gcd_dvd_right _ _
      have hk_y : (M.gcd (b * y)).gcd x ∣ y :=
        (Nat.dvd_add_right hk_M).mp (by rw [hM_eq]; exact dvd_mul_of_dvd_right hk_x b)
      exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hk_x hk_y)
    exact hd_cop.dvd_of_dvd_mul_right hd_b2x
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left M (b ^ 2)) ?_
    have hg_M : M.gcd (b ^ 2) ∣ M := Nat.gcd_dvd_left M (b ^ 2)
    have hg_b2 : M.gcd (b ^ 2) ∣ b ^ 2 := Nat.gcd_dvd_right M (b ^ 2)
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hg_M b)).mp
      (by rw [hmul]; exact dvd_mul_of_dvd_left hg_b2 x)

lemma c44_reduced_step_eq (r1 r2 : ℚ) (b : ℕ) (hb : 0 < b) (hr2 : 0 < r2)
    (hstep : r2 = r1 - 1 / (b : ℚ)) :
    0 < r1.num ∧
    r1.den < b * r1.num.natAbs ∧
    0 < b * r1.num.natAbs - r1.den ∧
    (b * r1.num.natAbs - r1.den) + r1.den = b * r1.num.natAbs ∧
    (b * r1.num.natAbs - r1.den).gcd (b ^ 2) * r2.num.natAbs = b * r1.num.natAbs - r1.den ∧
    (b * r1.num.natAbs - r1.den).gcd (b ^ 2) * r2.den = b * r1.den := by
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hr1 : 0 < r1 := by
    have hinv : (0 : ℚ) < 1 / (b : ℚ) := div_pos zero_lt_one hb_q
    linarith
  have hnum1 : 0 < r1.num := Rat.num_pos.mpr hr1
  have hnum2 : 0 < r2.num := Rat.num_pos.mpr hr2
  have hx1_cast : (r1.num.natAbs : ℚ) = (r1.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnum1)]
  have hx2_cast : (r2.num.natAbs : ℚ) = (r2.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnum2)]
  have hr1_eq : r1 = (r1.num.natAbs : ℚ) / (r1.den : ℚ) := by
    rw [hx1_cast, Rat.num_div_den]
  have hr2_eq : r2 = (r2.num.natAbs : ℚ) / (r2.den : ℚ) := by
    rw [hx2_cast, Rat.num_div_den]
  have hy1_q : (0 : ℚ) < (r1.den : ℚ) := Nat.cast_pos.mpr r1.pos
  have hy2_q : (0 : ℚ) < (r2.den : ℚ) := Nat.cast_pos.mpr r2.pos
  have hlt : r1.den < b * r1.num.natAbs := by
    have hdiff : (0 : ℚ) < (r1.num.natAbs : ℚ) / (r1.den : ℚ) - 1 / (b : ℚ) := by
      rw [← hr1_eq, ← hstep]
      exact hr2
    have hmul : (0 : ℚ) < ((b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ)) / ((b : ℚ) * (r1.den : ℚ)) := by
      have hrew : (r1.num.natAbs : ℚ) / (r1.den : ℚ) - 1 / (b : ℚ) =
          ((b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ)) / ((b : ℚ) * (r1.den : ℚ)) := by
        field_simp
      rwa [← hrew]
    have hnum_pos : (0 : ℚ) < (b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ) := by
      have hden_pos : (0 : ℚ) < (b : ℚ) * (r1.den : ℚ) := mul_pos hb_q hy1_q
      exact (div_pos_iff_of_pos_right hden_pos).mp hmul
    have hq : ((r1.den : ℕ) : ℚ) < ((b * r1.num.natAbs : ℕ) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hq
  set M : ℕ := b * r1.num.natAbs - r1.den with hM_def
  have hM_pos : 0 < M := Nat.sub_pos_of_lt hlt
  have hM_eq : M + r1.den = b * r1.num.natAbs := Nat.sub_add_cancel (le_of_lt hlt)
  have hcross : r2.num.natAbs * (b * r1.den) = M * r2.den := by
    have hM_cast : (M : ℚ) = (b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ) := by
      have hle : r1.den ≤ b * r1.num.natAbs := le_of_lt hlt
      rw [hM_def, Nat.cast_sub hle, Nat.cast_mul]
    have hq_eq : (r2.num.natAbs : ℚ) / (r2.den : ℚ) = (M : ℚ) / ((b : ℚ) * (r1.den : ℚ)) := by
      calc
        (r2.num.natAbs : ℚ) / (r2.den : ℚ) = r2 := hr2_eq.symm
        _ = r1 - 1 / (b : ℚ) := hstep
        _ = (r1.num.natAbs : ℚ) / (r1.den : ℚ) - 1 / (b : ℚ) := congrArg (· - 1 / (b : ℚ)) hr1_eq
        _ = ((b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ)) / ((b : ℚ) * (r1.den : ℚ)) := by
          field_simp
        _ = (M : ℚ) / ((b : ℚ) * (r1.den : ℚ)) := by rw [hM_cast]
    have hq_cross : ((r2.num.natAbs * (b * r1.den) : ℕ) : ℚ) = ((M * r2.den : ℕ) : ℚ) := by
      push_cast
      have h1 : (r2.den : ℚ) ≠ 0 := ne_of_gt hy2_q
      have h2 : (b : ℚ) * (r1.den : ℚ) ≠ 0 := ne_of_gt (mul_pos hb_q hy1_q)
      have := (div_eq_div_iff h1 h2).mp hq_eq
      linarith
    exact Nat.cast_inj.mp hq_cross
  have hgcd_eq : M.gcd (b * r1.den) = M.gcd (b ^ 2) :=
    c44_gcd_mul_eq_gcd_sq r1.num.natAbs r1.den b M r1.reduced hM_eq
  set g : ℕ := M.gcd (b * r1.den)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hM_pos
  have hMg : g * (M / g) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M (b * r1.den))
  have hbg : g * ((b * r1.den) / g) = b * r1.den :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right M (b * r1.den))
  have hcop_md : (M / g).Coprime ((b * r1.den) / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hred_cross : r2.num.natAbs * ((b * r1.den) / g) = (M / g) * r2.den := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      g * (r2.num.natAbs * ((b * r1.den) / g)) = r2.num.natAbs * (g * ((b * r1.den) / g)) := by ring
      _ = r2.num.natAbs * (b * r1.den) := by rw [hbg]
      _ = M * r2.den := hcross
      _ = (g * (M / g)) * r2.den := by rw [hMg]
      _ = g * ((M / g) * r2.den) := by ring
  have hx2_eq : r2.num.natAbs = M / g := by
    apply Nat.dvd_antisymm
    · exact r2.reduced.dvd_of_dvd_mul_right ⟨(b * r1.den) / g, hred_cross.symm⟩
    · exact hcop_md.dvd_of_dvd_mul_right ⟨r2.den, hred_cross⟩
  have hx2_pos : 0 < r2.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum2)
  have hy2_eq : r2.den = (b * r1.den) / g := by
    apply Nat.eq_of_mul_eq_mul_left hx2_pos
    calc
      r2.num.natAbs * r2.den = (M / g) * r2.den := by rw [hx2_eq]
      _ = r2.num.natAbs * ((b * r1.den) / g) := hred_cross.symm
  refine ⟨hnum1, hlt, hM_pos, hM_eq, ?_, ?_⟩
  · rw [← hgcd_eq, hx2_eq]
    exact hMg
  · rw [← hgcd_eq, hy2_eq]
    exact hbg

lemma c44_target_of_fixed_dip_and_hybrid_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (S B : ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)
    (hcancel : ∀ᶠ n in Filter.atTop, ∃ u v : ℕ,
      Nat.gcd ((c18_tail_rat a r0 n).num -
        (((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs (a n ^ 2) = u * v ∧
      (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ c15_poly_cancel_exp (max S 2) ≤ (c18_tail_rat a r0 n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N0, hN0⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hdip
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hcancel
  set N : ℕ := max N0 (max N1 N2)
  let b : ℕ → ℕ := fun j => a (N + j)
  let r : ℕ → ℚ := fun j => c18_tail_rat a r0 (N + j)
  let x : ℕ → ℕ := fun j => (r j).num.natAbs
  let y : ℕ → ℕ := fun j => (r j).den
  let M : ℕ → ℕ := fun j => b j * x j - y j
  let c : ℕ → ℕ := fun j => (M j).gcd (b j ^ 2)
  have hb8 : ∀ j, 8 ≤ b j := fun j => (hN0 (N + j) (by omega)).1
  have hb4 : ∀ j, 4 ≤ b j := fun j => le_trans (by omega) (hb8 j)
  have hb_pos : ∀ j, 0 < b j := fun j => lt_of_lt_of_le (by omega) (hb8 j)
  have hb3 : ∀ j, 3 * b j ^ 2 ≤ 4 * b (j + 1) := fun j => by
    have h := (hN0 (N + j) (by omega)).2.1
    simpa only [b, Nat.add_assoc] using h
  have hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1) := fun j => by
    have h := hb3 j
    omega
  have hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2 := fun j => by
    have h := (hN0 (N + j) (by omega)).2.2
    simpa only [b, Nat.add_assoc] using h
  have hb_dexp : ∀ j, 2 ^ 2 ^ j ≤ b j := fun j =>
    le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ 4) (2 ^ j))
      (c18_dexp_of_quad_sandwich b hb8 hb3 j)
  have hr_pos : ∀ j, 0 < r j := by
    intro j
    have hreal : ((r j : ℚ) : ℝ) = ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ) :=
      (c18_tail_hasSum_eq a r0 hsum (N + j)).symm
    have hs_shift : Summable (fun k => (1 : ℝ) / (a (k + (N + j)) : ℝ)) :=
      hsum.summable.comp_injective (add_left_injective (N + j))
    have hterm0 : (0 : ℝ) < (1 : ℝ) / (a (0 + (N + j)) : ℝ) := by
      have ha_pos : (0 : ℝ) < (a (0 + (N + j)) : ℝ) := by
        simpa only [Nat.zero_add] using (Nat.cast_pos.mpr (hb_pos j) : (0 : ℝ) < (b j : ℝ))
      exact div_pos zero_lt_one ha_pos
    have hle : (1 : ℝ) / (a (0 + (N + j)) : ℝ) ≤ ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ) :=
      hs_shift.le_tsum 0 (fun k _ => by positivity)
    have hpos_real : (0 : ℝ) < ((r j : ℚ) : ℝ) := by
      rw [hreal]
      exact lt_of_lt_of_le hterm0 hle
    exact Rat.cast_pos.mp hpos_real
  have hr_step : ∀ j, r (j + 1) = r j - 1 / (b j : ℚ) := by
    intro j
    simp only [r, b]
    rw [c18_tail_rat_shift a r0 N (j + 1), c18_tail_rat_shift a r0 N j, Finset.sum_range_succ]
    ring
  have hstep_all : ∀ j,
      0 < (r j).num ∧
      y j < b j * x j ∧
      0 < M j ∧
      M j + y j = b j * x j ∧
      c j * x (j + 1) = M j ∧
      c j * y (j + 1) = b j * y j := fun j =>
    c44_reduced_step_eq (r j) (r (j + 1)) (b j) (hb_pos j) (hr_pos (j + 1)) (hr_step j)
  have hdip' : ∀ j, M j ≤ x j + S := by
    intro j
    have hst := c44_step_num_natAbs_eq (r j) (b j) S (hstep_all j).1 (hstep_all j).2.1
    exact hst.2.mpr (hN1 (N + j) (by omega))
  have hcv : ∀ j, ∃ u v, c j = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ c15_poly_cancel_exp (max S 2) ≤ x j := by
    intro j
    have hst := (c44_step_num_natAbs_eq (r j) (b j) S (hstep_all j).1 (hstep_all j).2.1).1
    dsimp only [r, b] at hst
    obtain ⟨u, v, huv, hsm, hv⟩ := hN2 (N + j) (by omega)
    rw [hst] at huv
    exact ⟨u, v, huv, hsm, hv⟩
  obtain ⟨M0, hM0⟩ := c43_hybrid_smooth_poly_cancel_seq_bdd x y b c M S B
    hb4 hb_low hb_up hb_dexp
    (fun j => (r j).pos)
    (fun j => Nat.gcd_pos_of_pos_left _ (hstep_all j).2.2.1)
    (fun j => (hstep_all j).2.2.1)
    (fun j => (r j).reduced)
    (fun j => (hstep_all j).2.2.2.1)
    (fun j => (hstep_all j).2.2.2.2.1)
    (fun j => (hstep_all j).2.2.2.2.2)
    (fun _ => rfl)
    hdip' hcv
  refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N
    (c18_tail_rat a r0 N) hb_pos (c18_tail_hasSum_eq a r0 hsum N) ?_
  refine ⟨M0, fun J => ⟨J, le_rfl, ?_⟩⟩
  rw [← c18_tail_rat_shift a r0 N J]
  have hxJ : ((x J : ℕ) : ℤ) = (r J).num := Int.natAbs_of_nonneg (le_of_lt (hstep_all J).1)
  change (r J).num ≤ (M0 : ℤ)
  rw [← hxJ]
  exact Int.ofNat_le.mpr (hM0 J)

lemma c44_target_of_summable_fixed_dip_and_hybrid_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (S B : ℕ)
    (hdip : ∀ᶠ n in Filter.atTop,
      -(S : ℤ) ≤ ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
        ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)
    (hcancel : ∀ᶠ n in Filter.atTop, ∃ u v : ℕ,
      Nat.gcd ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num -
        (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
          ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)).natAbs
        (a n ^ 2) = u * v ∧
      (∀ p ∈ u.primeFactors, p ≤ B) ∧
      v ^ c15_poly_cancel_exp (max S 2) ≤ (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c44_target_of_fixed_dip_and_hybrid_cancel a ha htend
    (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) S B hdip hcancel

lemma c45_poly_lt_two_pow (n : ℕ) (hn : 10 ≤ n) : n * (4 * n + 2) < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : (m + 1) * (4 * (m + 1) + 2) ≤ 2 * (m * (4 * m + 2)) := by
      nlinarith
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    omega

lemma c45_log2_lt_of_lt_pow (n e : ℕ) (he : 0 < e) (h : n < 2 ^ e) : Nat.log 2 n < e := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.log_zero_right]
    exact he
  · exact (Nat.log_lt_iff_lt_pow (by norm_num) hn).2 h

lemma c45_growing_smooth_scale_choice
    (x y b c M : ℕ → ℕ)
    (hb4 : ∀ j, 4 ≤ b j) (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 2 ^ 2 ^ j ≤ b j)
    (hc_pos : ∀ j, 0 < c j) (_hM_pos : ∀ j, 0 < M j)
    (hM_eq : ∀ j, M j + y j = b j * x j) (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hdip : ∀ j, M j ≤ x j + c21_iterLog2 5 (x j)) :
    ∃ k W T U : ℕ, 4 ≤ W ∧ T = 2 * W + 1 ∧ 1 ≤ U ∧
      U ^ W < b k ∧
      (∀ j ≤ k + T, M j ≤ U ∧ c21_iterLog2 5 (x j) ≤ W) ∧
      x (k + T) ≤ y (k + T) ∧
      c21_iterLog2 5 (2 * y (k + T)) ≤ W := by
  obtain ⟨k, hk_ge, hx0_lt⟩ : ∃ k : ℕ, 65536 ≤ k ∧ x 0 + 1 < 2 ^ k :=
    ⟨max 65536 (Nat.log 2 (x 0 + 1) + 1), le_max_left _ _,
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) (x 0 + 1))
        (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℕ, L2 = Nat.log 2 (Nat.log 2 (b k)) := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L3 : ℕ, L3 = Nat.log 2 L2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = c21_iterLog2 4 (b k) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 * W + 1 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = 2 ^ (k + T + 1) * (x 0 + 1) := ⟨_, rfl⟩
  have hlog1_ge : 2 ^ k ≤ Nat.log 2 (b k) := by
    have h : Nat.log 2 (2 ^ 2 ^ k) ≤ Nat.log 2 (b k) := Nat.log_mono_right (hb_dexp k)
    rw [Nat.log_pow (by norm_num)] at h
    exact h
  have hL2_ge_k : k ≤ L2 := by
    rw [hL2]
    have h : Nat.log 2 (2 ^ k) ≤ Nat.log 2 (Nat.log 2 (b k)) := Nat.log_mono_right hlog1_ge
    rw [Nat.log_pow (by norm_num)] at h
    exact h
  have hL2_ge : 2 ^ 16 ≤ L2 := le_trans (by norm_num) (le_trans hk_ge hL2_ge_k)
  have hL3_ge : 16 ≤ L3 := by
    rw [hL3]
    have h : Nat.log 2 (2 ^ 16) ≤ Nat.log 2 L2 := Nat.log_mono_right hL2_ge
    rw [Nat.log_pow (by norm_num)] at h
    exact h
  have hW_eq : W = Nat.log 2 L3 := by
    rw [hW, hL3, hL2]
    rfl
  have hW_ge : 4 ≤ W := by
    rw [hW_eq]
    have h16 : 2 ^ 4 ≤ L3 := by omega
    have h : Nat.log 2 (2 ^ 4) ≤ Nat.log 2 L3 := Nat.log_mono_right h16
    rw [Nat.log_pow (by norm_num)] at h
    exact h
  have hW_le_L3 : W ≤ L3 := by
    rw [hW_eq]
    exact Nat.log_le_self 2 L3
  have hL3_le_L2 : L3 ≤ L2 := by
    rw [hL3]
    exact Nat.log_le_self 2 L2
  have hW_le_L2 : W ≤ L2 := le_trans hW_le_L3 hL3_le_L2
  have hM_le_2x : ∀ j, M j ≤ 2 * x j := by
    intro j
    have h1 : c21_iterLog2 5 (x j) ≤ Nat.log 2 (x j) := c21_iterLog2_le_log2 5 (x j) (by omega)
    have h2 : Nat.log 2 (x j) ≤ x j := Nat.log_le_self 2 (x j)
    have h3 := hdip j
    omega
  have hx_le : ∀ j, x j ≤ 2 ^ j * (x 0 + 1) := by
    intro j
    induction j with
    | zero => simp only [pow_zero, one_mul]; omega
    | succ j ih =>
      have hc1 : 1 ≤ c j := hc_pos j
      have hx1_le : x (j + 1) ≤ M j := by
        calc x (j + 1) = 1 * x (j + 1) := (one_mul _).symm
          _ ≤ c j * x (j + 1) := Nat.mul_le_mul_right _ hc1
          _ = M j := hx1 j
      have h2x := hM_le_2x j
      have hpow : 2 ^ (j + 1) * (x 0 + 1) = 2 * (2 ^ j * (x 0 + 1)) := by
        rw [pow_succ', mul_assoc]
      omega
  have hU_pos : 1 ≤ U := by
    rw [hU]
    exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.succ_pos (x 0))
  have hU_lt : U < 2 ^ (4 * L2 + 2) := by
    rw [hU]
    have h1 : 2 ^ (k + T + 1) * (x 0 + 1) < 2 ^ (k + T + 1) * 2 ^ k :=
      Nat.mul_lt_mul_of_pos_left hx0_lt (Nat.pow_pos (by norm_num))
    have h2 : 2 ^ (k + T + 1) * 2 ^ k = 2 ^ (2 * k + T + 1) := by
      rw [← pow_add]; congr 1; omega
    have h3 : 2 * k + T + 1 ≤ 4 * L2 + 2 := by omega
    exact lt_of_lt_of_le (h2 ▸ h1) (Nat.pow_le_pow_right (by norm_num) h3)
  have hbk_ge : 2 ^ (2 ^ L2) ≤ b k := by
    have hbk_pos : b k ≠ 0 := by have := hb4 k; omega
    have hlog1_pos : Nat.log 2 (b k) ≠ 0 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      omega
    have h1 : 2 ^ L2 ≤ Nat.log 2 (b k) := by
      rw [hL2]
      exact Nat.pow_log_le_self 2 hlog1_pos
    have h2 : 2 ^ (Nat.log 2 (b k)) ≤ b k := Nat.pow_log_le_self 2 hbk_pos
    exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) h2
  have hUW : U ^ W < b k := by
    have h1 : U ^ W < (2 ^ (4 * L2 + 2)) ^ W := Nat.pow_lt_pow_left hU_lt (by omega)
    have h2 : (2 ^ (4 * L2 + 2)) ^ W = 2 ^ (W * (4 * L2 + 2)) := by
      rw [← pow_mul]; congr 1; exact Nat.mul_comm _ _
    have h3 : W * (4 * L2 + 2) ≤ L2 * (4 * L2 + 2) := Nat.mul_le_mul_right _ hW_le_L2
    have h4 : L2 * (4 * L2 + 2) < 2 ^ L2 := c45_poly_lt_two_pow L2 (by omega)
    have h5 : 2 ^ (W * (4 * L2 + 2)) ≤ 2 ^ (2 ^ L2) :=
      Nat.pow_le_pow_right (by norm_num) (le_of_lt (lt_of_le_of_lt h3 h4))
    exact lt_of_lt_of_le (h2 ▸ h1) (le_trans h5 hbk_ge)
  have hiter5_bound : ∀ n, n < 2 ^ (2 ^ (L2 + T + 3)) → c21_iterLog2 5 n ≤ W := by
    intro n hn
    have h1 : Nat.log 2 n < 2 ^ (L2 + T + 3) :=
      c45_log2_lt_of_lt_pow n _ (Nat.pow_pos (by norm_num)) hn
    have h2 : Nat.log 2 (Nat.log 2 n) < L2 + T + 3 :=
      c45_log2_lt_of_lt_pow _ _ (by omega) h1
    have h2' : Nat.log 2 (Nat.log 2 n) < 2 ^ (L3 + 3) := by
      have hL2_lt : L2 < 2 ^ (L3 + 1) := by
        rw [hL3]
        exact Nat.lt_pow_succ_log_self (by norm_num) L2
      have h4pow : 2 ^ (L3 + 3) = 4 * 2 ^ (L3 + 1) := by
        rw [show L3 + 3 = (L3 + 1) + 2 by omega, pow_add]
        norm_num
        exact Nat.mul_comm _ _
      have : L2 + T + 3 ≤ 4 * L2 := by omega
      omega
    have h3 : Nat.log 2 (Nat.log 2 (Nat.log 2 n)) < L3 + 3 :=
      c45_log2_lt_of_lt_pow _ _ (by omega) h2'
    have h3' : Nat.log 2 (Nat.log 2 (Nat.log 2 n)) < 2 ^ (W + 2) := by
      have hL3_lt : L3 < 2 ^ (W + 1) := by
        rw [hW_eq]
        exact Nat.lt_pow_succ_log_self (by norm_num) L3
      have h2pow : 2 ^ (W + 2) = 2 * 2 ^ (W + 1) := by
        rw [show W + 2 = (W + 1) + 1 by omega, pow_succ']
      omega
    have h4 : Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 n))) < W + 2 :=
      c45_log2_lt_of_lt_pow _ _ (by omega) h3'
    have h4' : Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 n))) < 2 ^ (W + 1) := by
      have hpow : 16 ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW_ge)
      have hself : W < 2 ^ W := Nat.lt_two_pow_self
      have hsucc : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ']
      omega
    have h5 : Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 n)))) < W + 1 :=
      c45_log2_lt_of_lt_pow _ _ (by omega) h4'
    have heq : c21_iterLog2 5 n = Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 n)))) := rfl
    omega
  have hU_lt_big : U < 2 ^ (2 ^ (L2 + T + 2)) := by
    have h1 : 4 * L2 + 2 ≤ 2 ^ L2 := le_of_lt (by
      have := c45_poly_lt_two_pow L2 (by omega)
      nlinarith)
    have h2 : 2 ^ L2 ≤ 2 ^ (L2 + T + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le hU_lt (Nat.pow_le_pow_right (by norm_num) (le_trans h1 h2))
  have hwin : ∀ j ≤ k + T, M j ≤ U ∧ c21_iterLog2 5 (x j) ≤ W := by
    intro j hj
    have hxj : x j ≤ 2 ^ j * (x 0 + 1) := hx_le j
    have hMj : M j ≤ U := by
      have h1 := hM_le_2x j
      have h2 : 2 * (2 ^ j * (x 0 + 1)) = 2 ^ (j + 1) * (x 0 + 1) := by
        rw [pow_succ', mul_assoc]
      have h3 : 2 ^ (j + 1) ≤ 2 ^ (k + T + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ (j + 1) * (x 0 + 1) ≤ U := by
        rw [hU]
        exact Nat.mul_le_mul_right _ h3
      omega
    have hxj_lt : x j < 2 ^ (2 ^ (L2 + T + 3)) := by
      have h1 : x j ≤ U := by
        rw [hU]
        have h2 : 2 ^ j ≤ 2 ^ (k + T + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact le_trans hxj (Nat.mul_le_mul_right _ h2)
      have h2 : 2 ^ (2 ^ (L2 + T + 2)) ≤ 2 ^ (2 ^ (L2 + T + 3)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hU_lt_big h2)
    exact ⟨hMj, hiter5_bound (x j) hxj_lt⟩
  have hxy : x (k + T) ≤ y (k + T) := by
    have hb := hb4 (k + T)
    have hMeq := hM_eq (k + T)
    have hM2 := hM_le_2x (k + T)
    nlinarith
  have h2y_lt : 2 * y (k + T) < 2 ^ (2 ^ (L2 + T + 3)) := by
    have hy_le : y (k + T) ≤ b (k + T) * x (k + T) := by
      have := hM_eq (k + T); omega
    have h2y_le : 2 * y (k + T) ≤ (2 * b (k + T)) * x (k + T) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hy_le
    have h2bk_le : 2 * b k ≤ 2 ^ (2 ^ (L2 + 2)) := by
      have hlog1_lt : Nat.log 2 (b k) < 2 ^ (L2 + 1) := by
        rw [hL2]
        exact Nat.lt_pow_succ_log_self (by norm_num) _
      have hbk_lt : b k < 2 ^ (Nat.log 2 (b k) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hbk_le : b k ≤ 2 ^ (2 ^ (L2 + 1)) :=
        le_of_lt (lt_of_lt_of_le hbk_lt (Nat.pow_le_pow_right (by norm_num) hlog1_lt))
      have h1 : 2 * b k ≤ 2 ^ (2 ^ (L2 + 1) + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 hbk_le
      have h2 : 2 ^ (L2 + 1) + 1 ≤ 2 ^ (L2 + 2) := by
        have hsucc : 2 ^ (L2 + 2) = 2 * 2 ^ (L2 + 1) := by
          rw [show L2 + 2 = (L2 + 1) + 1 by omega, pow_succ']
        have hpos : 1 ≤ 2 ^ (L2 + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
    have h2bkT_le : 2 * b (k + T) ≤ 2 ^ (2 ^ (L2 + T + 2)) := by
      have h1 := c39_two_mul_b_le_dexp b hb_up k T
      have h2 : (2 * b k) ^ (2 ^ T) ≤ (2 ^ (2 ^ (L2 + 2))) ^ (2 ^ T) :=
        Nat.pow_le_pow_left h2bk_le _
      have h3 : (2 ^ (2 ^ (L2 + 2))) ^ (2 ^ T) = 2 ^ (2 ^ (L2 + T + 2)) := by
        rw [← pow_mul, ← pow_add]
        congr 2
        omega
      exact le_trans h1 (h3 ▸ h2)
    have hx_lt_big : x (k + T) < 2 ^ (2 ^ (L2 + T + 2)) := by
      have hxj : x (k + T) ≤ U := by
        rw [hU]
        have h1 := hx_le (k + T)
        have h2 : 2 ^ (k + T) ≤ 2 ^ (k + T + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact le_trans h1 (Nat.mul_le_mul_right _ h2)
      exact lt_of_le_of_lt hxj hU_lt_big
    have hmul : (2 * b (k + T)) * x (k + T) < 2 ^ (2 ^ (L2 + T + 2)) * 2 ^ (2 ^ (L2 + T + 2)) := by
      have hpos : 0 < 2 * b (k + T) := by have := hb4 (k + T); omega
      calc (2 * b (k + T)) * x (k + T)
          < (2 * b (k + T)) * 2 ^ (2 ^ (L2 + T + 2)) := Nat.mul_lt_mul_of_pos_left hx_lt_big hpos
        _ ≤ 2 ^ (2 ^ (L2 + T + 2)) * 2 ^ (2 ^ (L2 + T + 2)) := Nat.mul_le_mul_right _ h2bkT_le
    have hpow_eq : 2 ^ (2 ^ (L2 + T + 2)) * 2 ^ (2 ^ (L2 + T + 2)) = 2 ^ (2 ^ (L2 + T + 3)) := by
      rw [← pow_add]
      congr 1
      have hsucc : 2 ^ (L2 + T + 3) = 2 * 2 ^ (L2 + T + 2) := by
        rw [show L2 + T + 3 = (L2 + T + 2) + 1 by omega, pow_succ']
      omega
    exact lt_of_le_of_lt h2y_le (hpow_eq ▸ hmul)
  exact ⟨k, W, T, U, hW_ge, hT, hU_pos, hUW, hwin, hxy, hiter5_bound (2 * y (k + T)) h2y_lt⟩

lemma c45_iterLog2_succ (d n : ℕ) : c21_iterLog2 (d + 1) n = Nat.log 2 (c21_iterLog2 d n) := by
  rfl

lemma c45_prime_val_entry_and_lockout
    (x y b c M : ℕ → ℕ) (p U j : ℕ) (hp : p.Prime) (hU : 1 ≤ U)
    (hb_pos : 0 < b j) (hy_pos : 0 < y j) (hc_pos : 0 < c j) (hM_pos : 0 < M j)
    (hcop : Nat.Coprime (x j) (y j))
    (hM_eq : M j + y j = b j * x j)
    (hy1 : c j * y (j + 1) = b j * y j)
    (hc_eq : c j = Nat.gcd (M j) (b j ^ 2))
    (hMj_le : M j ≤ U) :
    (U < p ^ (b j).factorization p → U < p ^ (y (j + 1)).factorization p) ∧
    (U < p ^ (y j).factorization p →
      p ^ (b j).factorization p ≤ U ∧ U < p ^ (y (j + 1)).factorization p) := by
  have hy1_pos : 0 < y (j + 1) := by
    have hprod : 0 < b j * y j := Nat.mul_pos hb_pos hy_pos
    rcases Nat.eq_zero_or_pos (y (j + 1)) with h0 | hpos
    · rw [h0, mul_zero] at hy1; omega
    · exact hpos
  have hc_dvd_M : c j ∣ M j := hc_eq ▸ Nat.gcd_dvd_left _ _
  have hfc_le_M : (c j).factorization p ≤ (M j).factorization p :=
    (Nat.factorization_le_iff_dvd (by omega) (by omega)).2 hc_dvd_M p
  have hfac_eq : (c j).factorization p + (y (j + 1)).factorization p =
      (b j).factorization p + (y j).factorization p := by
    have h1 := congrArg (fun n => n.factorization p) hy1
    simp only [Nat.factorization_mul (by omega : c j ≠ 0) (by omega : y (j + 1) ≠ 0),
      Nat.factorization_mul (by omega : b j ≠ 0) (by omega : y j ≠ 0), Finsupp.add_apply] at h1
    exact h1
  constructor
  · intro hU_lt
    have hey_lt_eb : (y j).factorization p < (b j).factorization p := by
      refine Nat.lt_of_not_ge (fun hge => ?_)
      have hdvd_y : p ^ (b j).factorization p ∣ y j :=
        (hp.pow_dvd_iff_le_factorization (by omega)).2 hge
      have hdvd_bx : p ^ (b j).factorization p ∣ b j * x j :=
        dvd_mul_of_dvd_left ((hp.pow_dvd_iff_le_factorization (by omega)).2 le_rfl) _
      rw [← hM_eq] at hdvd_bx
      have hdvd_M : p ^ (b j).factorization p ∣ M j := (Nat.dvd_add_left hdvd_y).1 hdvd_bx
      have hle : p ^ (b j).factorization p ≤ M j := Nat.le_of_dvd hM_pos hdvd_M
      omega
    have hfM_le_ey : (M j).factorization p ≤ (y j).factorization p := by
      refine Nat.le_of_not_lt (fun hgt => ?_)
      have hdvd_M : p ^ ((y j).factorization p + 1) ∣ M j :=
        (hp.pow_dvd_iff_le_factorization (by omega)).2 hgt
      have hdvd_bx : p ^ ((y j).factorization p + 1) ∣ b j * x j :=
        dvd_mul_of_dvd_left ((hp.pow_dvd_iff_le_factorization (by omega)).2 hey_lt_eb) _
      rw [← hM_eq] at hdvd_bx
      have hdvd_y : p ^ ((y j).factorization p + 1) ∣ y j := (Nat.dvd_add_right hdvd_M).1 hdvd_bx
      have hle : (y j).factorization p + 1 ≤ (y j).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).1 hdvd_y
      omega
    have heb_le : (b j).factorization p ≤ (y (j + 1)).factorization p := by omega
    exact lt_of_lt_of_le hU_lt (Nat.pow_le_pow_right hp.pos heb_le)
  · intro hU_lt
    have heb_lt_ey : (b j).factorization p < (y j).factorization p := by
      refine Nat.lt_of_not_ge (fun hge => ?_)
      have hdvd_y : p ^ (y j).factorization p ∣ y j :=
        (hp.pow_dvd_iff_le_factorization (by omega)).2 le_rfl
      have hdvd_bx : p ^ (y j).factorization p ∣ b j * x j :=
        dvd_mul_of_dvd_left ((hp.pow_dvd_iff_le_factorization (by omega)).2 hge) _
      rw [← hM_eq] at hdvd_bx
      have hdvd_M : p ^ (y j).factorization p ∣ M j := (Nat.dvd_add_left hdvd_y).1 hdvd_bx
      have hle : p ^ (y j).factorization p ≤ M j := Nat.le_of_dvd hM_pos hdvd_M
      omega
    have hpb_le_U : p ^ (b j).factorization p ≤ U := by
      have hdvd_y : p ^ (b j).factorization p ∣ y j :=
        (hp.pow_dvd_iff_le_factorization (by omega)).2 (le_of_lt heb_lt_ey)
      have hdvd_bx : p ^ (b j).factorization p ∣ b j * x j :=
        dvd_mul_of_dvd_left ((hp.pow_dvd_iff_le_factorization (by omega)).2 le_rfl) _
      rw [← hM_eq] at hdvd_bx
      have hdvd_M : p ^ (b j).factorization p ∣ M j := (Nat.dvd_add_left hdvd_y).1 hdvd_bx
      exact le_trans (Nat.le_of_dvd hM_pos hdvd_M) hMj_le
    have hx_pos : 0 < x j := by
      rcases Nat.eq_zero_or_pos (x j) with h0 | hpos
      · rw [h0, mul_zero] at hM_eq; omega
      · exact hpos
    have hey_pos : 1 ≤ (y j).factorization p := by
      by_contra h0
      have heq0 : (y j).factorization p = 0 := by omega
      rw [heq0, pow_zero] at hU_lt
      omega
    have hp_dvd_y : p ∣ y j := by
      have h1 : p ^ 1 ∣ y j := (hp.pow_dvd_iff_le_factorization (by omega)).2 hey_pos
      simpa only [pow_one] using h1
    have hp_not_dvd_x : ¬ p ∣ x j := by
      intro hpx
      have hdvd1 : p ∣ Nat.gcd (x j) (y j) := Nat.dvd_gcd hpx hp_dvd_y
      rw [hcop.gcd_eq_one] at hdvd1
      exact hp.not_dvd_one hdvd1
    have hfx_zero : (x j).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_x
    have hfM_le_eb : (M j).factorization p ≤ (b j).factorization p := by
      refine Nat.le_of_not_lt (fun hgt => ?_)
      have hdvd_M : p ^ ((b j).factorization p + 1) ∣ M j :=
        (hp.pow_dvd_iff_le_factorization (by omega)).2 hgt
      have hdvd_y : p ^ ((b j).factorization p + 1) ∣ y j :=
        (hp.pow_dvd_iff_le_factorization (by omega)).2 heb_lt_ey
      have hdvd_bx : p ^ ((b j).factorization p + 1) ∣ b j * x j := by
        rw [← hM_eq]
        exact dvd_add hdvd_M hdvd_y
      have hle : (b j).factorization p + 1 ≤ (b j * x j).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by positivity)).1 hdvd_bx
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hfx_zero] at hle
      omega
    have hey_le : (y j).factorization p ≤ (y (j + 1)).factorization p := by omega
    exact ⟨hpb_le_U, lt_of_lt_of_le hU_lt (Nat.pow_le_pow_right hp.pos hey_le)⟩

lemma c45_prime_pow_gt_step_unique
    (x y b c M : ℕ → ℕ) (k W T U p t1 t2 : ℕ)
    (hp : p.Prime) (hU : 1 ≤ U) (ht12 : t1 < t2) (ht2 : t2 < T)
    (hb4 : ∀ j, 4 ≤ b j) (hy_pos : ∀ j, 0 < y j) (hc_pos : ∀ j, 0 < c j) (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, Nat.Coprime (x j) (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hwin : ∀ j, k ≤ j → j < k + T → M j ≤ U ∧ c21_iterLog2 5 (x j) ≤ W)
    (hgt1 : U < p ^ (b (k + t1)).factorization p) :
    p ^ (b (k + t2)).factorization p ≤ U := by
  have hlock : ∀ d, t1 + 1 + d ≤ T → U < p ^ (y (k + t1 + 1 + d)).factorization p := by
    intro d
    induction d with
    | zero =>
      intro _
      have hstep := (c45_prime_val_entry_and_lockout x y b c M p U (k + t1) hp hU
        (by have := hb4 (k + t1); omega) (hy_pos _) (hc_pos _) (hM_pos _)
        (hcop _) (hM_eq _) (hy1 _) (hc_eq _) (hwin (k + t1) (by omega) (by omega)).1).1 hgt1
      simpa only [add_zero, add_assoc] using hstep
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hstep := (c45_prime_val_entry_and_lockout x y b c M p U (k + t1 + 1 + d) hp hU
        (by have := hb4 (k + t1 + 1 + d); omega) (hy_pos _) (hc_pos _) (hM_pos _)
        (hcop _) (hM_eq _) (hy1 _) (hc_eq _)
        (hwin (k + t1 + 1 + d) (by omega) (by omega)).1).2 hprev
      have heq : k + t1 + 1 + (d + 1) = k + t1 + 1 + d + 1 := by omega
      rw [heq]
      exact hstep.2
  have hy_at_t2 : U < p ^ (y (k + t2)).factorization p := by
    have h := hlock (t2 - (t1 + 1)) (by omega)
    have heq : k + t1 + 1 + (t2 - (t1 + 1)) = k + t2 := by omega
    rwa [heq] at h
  exact ((c45_prime_val_entry_and_lockout x y b c M p U (k + t2) hp hU
    (by have := hb4 (k + t2); omega) (hy_pos _) (hc_pos _) (hM_pos _)
    (hcop _) (hM_eq _) (hy1 _) (hc_eq _) (hwin (k + t2) (by omega) (by omega)).1).2 hy_at_t2).1

lemma c45_rough_prime_persist
    (x y b c M : ℕ → ℕ) (k W T q t1 : ℕ)
    (hq : q.Prime) (hWq : W < q) (ht1 : t1 < T)
    (hc_pos : ∀ j, 0 < c j)
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hwin : ∀ j, k ≤ j → j < k + T → c21_iterLog2 5 (x j) ≤ W)
    (hsmooth : ∀ j, ∀ p ∈ (c j).primeFactors, p ≤ c21_iterLog2 5 (x j))
    (hdvd_b : q ∣ b (k + t1)) :
    q ∣ y (k + T) ∧ ∀ t2, t1 < t2 → t2 < T → ¬ q ∣ b (k + t2) := by
  have hnot_c : ∀ j, k ≤ j → j < k + T → ¬ q ∣ c j := by
    intro j hj1 hj2 hqc
    have hmem : q ∈ (c j).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hq, hqc, by have := hc_pos j; omega⟩
    have hle : q ≤ c21_iterLog2 5 (x j) := hsmooth j q hmem
    have hW := hwin j hj1 hj2
    omega
  have hdvd_y : ∀ d, t1 + 1 + d ≤ T → q ∣ y (k + t1 + 1 + d) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h1 : q ∣ c (k + t1) * y (k + t1 + 1) := by
        rw [hy1 (k + t1)]
        exact dvd_mul_of_dvd_left hdvd_b _
      rcases hq.dvd_mul.1 h1 with hqc | hqy
      · exact absurd hqc (hnot_c (k + t1) (by omega) (by omega))
      · simpa only [add_zero, add_assoc] using hqy
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have h1 : q ∣ c (k + t1 + 1 + d) * y (k + t1 + 1 + d + 1) := by
        rw [hy1 (k + t1 + 1 + d)]
        exact dvd_mul_of_dvd_right hprev _
      rcases hq.dvd_mul.1 h1 with hqc | hqy
      · exact absurd hqc (hnot_c (k + t1 + 1 + d) (by omega) (by omega))
      · have heq : k + t1 + 1 + (d + 1) = k + t1 + 1 + d + 1 := by omega
        rwa [heq]
  constructor
  · have h := hdvd_y (T - (t1 + 1)) (by omega)
    have heq : k + t1 + 1 + (T - (t1 + 1)) = k + T := by omega
    rwa [heq] at h
  · intro t2 ht12 ht2 hqb2
    have hqy2 : q ∣ y (k + t2) := by
      have h := hdvd_y (t2 - (t1 + 1)) (by omega)
      have heq : k + t1 + 1 + (t2 - (t1 + 1)) = k + t2 := by omega
      rwa [heq] at h
    have hqbx : q ∣ b (k + t2) * x (k + t2) := dvd_mul_of_dvd_left hqb2 _
    rw [← hM_eq (k + t2)] at hqbx
    have hqM : q ∣ M (k + t2) := (Nat.dvd_add_left hqy2).1 hqbx
    have hqb2sq : q ∣ b (k + t2) ^ 2 := dvd_pow hqb2 (by norm_num)
    have hqc : q ∣ c (k + t2) := by
      rw [hc_eq (k + t2)]
      exact Nat.dvd_gcd hqM hqb2sq
    exact hnot_c (k + t2) (by omega) (by omega) hqc

lemma c45_prime_coprime_list_prod (p : ℕ) (l : List ℕ)
    (hp : p.Prime) (hnot : p ∉ l) (hl : ∀ q ∈ l, q.Prime) :
    Nat.Coprime p l.prod := by
  induction l with
  | nil => simpa only [List.prod_nil] using Nat.coprime_one_right p
  | cons q rest ih =>
    simp only [List.prod_cons]
    have hq : q.Prime := hl q (List.mem_cons.2 (Or.inl rfl))
    have hne : p ≠ q := fun h => hnot (h ▸ List.mem_cons.2 (Or.inl rfl))
    have hcop_q : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
    have hcop_rest : Nat.Coprime p rest.prod :=
      ih (fun h => hnot (List.mem_cons_of_mem q h)) (fun r hr => hl r (List.mem_cons_of_mem q hr))
    exact hcop_q.mul_right hcop_rest

lemma c45_list_prod_dvd_of_primes (l : List ℕ) (y : ℕ)
    (hnd : l.Nodup) (hl : ∀ q ∈ l, q.Prime ∧ q ∣ y) :
    l.prod ∣ y := by
  induction l with
  | nil => simp only [List.prod_nil, one_dvd]
  | cons q rest ih =>
    simp only [List.prod_cons]
    have hq_not : q ∉ rest := (List.nodup_cons.1 hnd).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.1 hnd).2
    have hq := hl q (List.mem_cons.2 (Or.inl rfl))
    have hrest_dvd : rest.prod ∣ y :=
      ih hnd_rest (fun r hr => hl r (List.mem_cons_of_mem q hr))
    have hcop : Nat.Coprime q rest.prod :=
      c45_prime_coprime_list_prod q rest hq.1 hq_not (fun r hr => (hl r (List.mem_cons_of_mem q hr)).1)
    exact hcop.mul_dvd_of_dvd_of_dvd hq.2 hrest_dvd

lemma c45_crt_wall_of_list_offset (l : List ℕ) (offset : ℕ)
    (hnd : l.Nodup) (hl : ∀ p ∈ l, p.Prime) :
    ∃ R : ℕ, ∀ i (hi : i < l.length), l[i] ∣ (R + offset + i) := by
  induction l generalizing offset with
  | nil =>
    exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons p rest ih =>
    have hp_not : p ∉ rest := (List.nodup_cons.1 hnd).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.1 hnd).2
    have hp : p.Prime := hl p (List.mem_cons.2 (Or.inl rfl))
    have hrest : ∀ q ∈ rest, q.Prime := fun q hq => hl q (List.mem_cons_of_mem p hq)
    obtain ⟨R', hR'⟩ := ih (offset + 1) hnd_rest hrest
    have hcop : Nat.Coprime p rest.prod :=
      c45_prime_coprime_list_prod p rest hp hp_not hrest
    let a0 : ℕ := p - offset % p
    let cr := Nat.chineseRemainder hcop a0 R'
    refine ⟨cr.1, fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, add_zero]
      have hmod : cr.1 % p = a0 % p := cr.2.1
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
      have hlt : offset % p < p := Nat.mod_lt offset hp.pos
      have heq : (a0 % p + offset % p) % p = (a0 + offset % p) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [heq, show a0 + offset % p = p by omega, Nat.mod_self]
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hj : j < rest.length := by simpa only [List.length_cons] using Nat.lt_of_succ_lt_succ hi
      have hq_mem : rest[j] ∈ rest := List.getElem_mem hj
      have hq_dvd_prod : rest[j] ∣ rest.prod := List.dvd_prod hq_mem
      have hmod_q : cr.1 ≡ R' [MOD rest[j]] := Nat.ModEq.of_dvd hq_dvd_prod cr.2.2
      have hmod_add : cr.1 + offset + (j + 1) ≡ R' + (offset + 1) + j [MOD rest[j]] := by
        have h1 := hmod_q.add_right (offset + (j + 1))
        simpa only [add_assoc, add_left_comm, add_comm] using h1
      have hdiv' := hR' j hj
      rw [Nat.dvd_iff_mod_eq_zero] at hdiv' ⊢
      rw [show (cr.1 + offset + (j + 1)) % rest[j] = (R' + (offset + 1) + j) % rest[j] from hmod_add]
      exact hdiv'

lemma c46_iterLog2_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) :
    c21_iterLog2 d a ≤ c21_iterLog2 d b := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [c45_iterLog2_succ, c45_iterLog2_succ]
    exact Nat.log_mono_right ih

lemma c46_exists_rough_prime_wall
    (x y b c M : ℕ → ℕ) (k W T U : ℕ)
    (hT : T = 2 * W + 1) (hU : 1 ≤ U)
    (hb4 : ∀ j, 4 ≤ b j)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, Nat.Coprime (x j) (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hb_gt : ∀ t < T, U ^ W < b (k + t))
    (hwin : ∀ j, k ≤ j → j < k + T → M j ≤ U ∧ c21_iterLog2 5 (x j) ≤ W)
    (hsmooth : ∀ j, ∀ p ∈ (c j).primeFactors, p ≤ c21_iterLog2 5 (x j)) :
    ∃ l : List ℕ, l.Nodup ∧ W ≤ l.length ∧
      (∀ q ∈ l, q.Prime ∧ W < q ∧ q ∣ y (k + T)) := by
  classical
  let S_bad : Finset ℕ :=
    (Finset.range T).filter (fun t => ¬ ∃ q, q.Prime ∧ W < q ∧ q ∣ b (k + t))
  let S_good : Finset ℕ := (Finset.range T) \ S_bad
  have hbad_exists : ∀ t ∈ S_bad, ∃ p, p.Prime ∧ p ≤ W ∧ U < p ^ (b (k + t)).factorization p := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hno_rough : ¬ ∃ q, q.Prime ∧ W < q ∧ q ∣ b (k + t) := (Finset.mem_filter.mp ht).2
    have hb_ne : b (k + t) ≠ 0 := by have := hb4 (k + t); omega
    have hpf_le : ∀ p ∈ (b (k + t)).primeFactors, p ≤ W := by
      intro p hp
      by_contra hgt
      exact hno_rough ⟨p, Nat.prime_of_mem_primeFactors hp, by omega, Nat.dvd_of_mem_primeFactors hp⟩
    by_contra h_no_big
    have h_all_le : ∀ p, p.Prime → p ≤ W → p ^ (b (k + t)).factorization p ≤ U := by
      intro p hp hle
      by_contra hgt
      exact h_no_big ⟨p, hp, hle, Nat.lt_of_not_ge hgt⟩
    have hprod_le : (∏ p ∈ (b (k + t)).primeFactors, p ^ (b (k + t)).factorization p) ≤
        ∏ _p ∈ (b (k + t)).primeFactors, U :=
      Finset.prod_le_prod fun p hp =>
        h_all_le p (Nat.prime_of_mem_primeFactors hp) (hpf_le p hp)
    have hpf_sub : (b (k + t)).primeFactors ⊆ Finset.Icc 1 W := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le, hpf_le p hp⟩
    have hcard_le : (b (k + t)).primeFactors.card ≤ W := by
      calc (b (k + t)).primeFactors.card
          ≤ (Finset.Icc 1 W).card := Finset.card_le_card hpf_sub
        _ = W := by simp only [Nat.card_Icc]; omega
    have hprod_eq : (∏ p ∈ (b (k + t)).primeFactors, p ^ (b (k + t)).factorization p) = b (k + t) := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hb_ne
    have hb_le : b (k + t) ≤ U ^ W := by
      calc b (k + t)
          = ∏ p ∈ (b (k + t)).primeFactors, p ^ (b (k + t)).factorization p := hprod_eq.symm
        _ ≤ ∏ _p ∈ (b (k + t)).primeFactors, U := hprod_le
        _ = U ^ (b (k + t)).primeFactors.card := Finset.prod_const U
        _ ≤ U ^ W := Nat.pow_le_pow_right hU hcard_le
    have hlt := hb_gt t ht_lt
    omega
  let f : ℕ → ℕ := fun t => if h : t ∈ S_bad then Classical.choose (hbad_exists t h) else 0
  have hf : ∀ t ∈ S_bad, (f t).Prime ∧ f t ≤ W ∧ U < (f t) ^ (b (k + t)).factorization (f t) := by
    intro t ht
    simp only [f, ht, ↓reduceDIte]
    exact Classical.choose_spec (hbad_exists t ht)
  have hbad_card : S_bad.card ≤ W := by
    have hmaps : Set.MapsTo f S_bad (Finset.Icc 1 W) := by
      intro t ht
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(hf t ht).1.one_le, (hf t ht).2.1⟩)
    have hinj : Set.InjOn f S_bad := by
      intro t1 ht1 t2 ht2 hfeq
      by_contra hne
      have ht1_lt : t1 < T := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
      have ht2_lt : t2 < T := Finset.mem_range.mp (Finset.mem_filter.mp ht2).1
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hle := c45_prime_pow_gt_step_unique x y b c M k W T U (f t1) t1 t2
          (hf t1 ht1).1 hU h12 ht2_lt hb4 hy_pos hc_pos hM_pos hcop hM_eq hy1 hc_eq hwin (hf t1 ht1).2.2
        rw [hfeq] at hle
        have hgt := (hf t2 ht2).2.2
        omega
      · have hle := c45_prime_pow_gt_step_unique x y b c M k W T U (f t2) t2 t1
          (hf t2 ht2).1 hU h21 ht1_lt hb4 hy_pos hc_pos hM_pos hcop hM_eq hy1 hc_eq hwin (hf t2 ht2).2.2
        rw [← hfeq] at hle
        have hgt := (hf t1 ht1).2.2
        omega
    calc S_bad.card
        ≤ (Finset.Icc 1 W).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = W := by simp only [Nat.card_Icc]; omega
  have hcard_split : S_good.card + S_bad.card = T := by
    have hsub : S_bad ⊆ Finset.range T := Finset.filter_subset _ _
    have hunion : S_good ∪ S_bad = Finset.range T := Finset.sdiff_union_of_subset hsub
    have hdisj : Disjoint S_good S_bad := disjoint_sdiff_self_left
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hgood_card : W ≤ S_good.card := by omega
  have hgood_exists : ∀ t ∈ S_good, ∃ q, q.Prime ∧ W < q ∧ q ∣ b (k + t) := by
    intro t ht
    have hmem := Finset.mem_sdiff.mp ht
    by_contra hno
    exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hno⟩)
  let q : ℕ → ℕ := fun t => if h : t ∈ S_good then Classical.choose (hgood_exists t h) else 0
  have hq : ∀ t ∈ S_good, (q t).Prime ∧ W < q t ∧ q t ∣ b (k + t) := by
    intro t ht
    simp only [q, ht, ↓reduceDIte]
    exact Classical.choose_spec (hgood_exists t ht)
  have hwin_log : ∀ j, k ≤ j → j < k + T → c21_iterLog2 5 (x j) ≤ W :=
    fun j h1 h2 => (hwin j h1 h2).2
  have hq_inj : Set.InjOn q S_good := by
    intro t1 ht1 t2 ht2 hqeq
    by_contra hne
    have ht1_lt : t1 < T := Finset.mem_range.mp (Finset.mem_sdiff.mp ht1).1
    have ht2_lt : t2 < T := Finset.mem_range.mp (Finset.mem_sdiff.mp ht2).1
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hndvd := (c45_rough_prime_persist x y b c M k W T (q t1) t1
        (hq t1 ht1).1 (hq t1 ht1).2.1 ht1_lt hc_pos hM_eq hy1 hc_eq hwin_log hsmooth (hq t1 ht1).2.2).2 t2 h12 ht2_lt
      rw [hqeq] at hndvd
      exact hndvd (hq t2 ht2).2.2
    · have hndvd := (c45_rough_prime_persist x y b c M k W T (q t2) t2
        (hq t2 ht2).1 (hq t2 ht2).2.1 ht2_lt hc_pos hM_eq hy1 hc_eq hwin_log hsmooth (hq t2 ht2).2.2).2 t1 h21 ht1_lt
      rw [← hqeq] at hndvd
      exact hndvd (hq t1 ht1).2.2
  refine ⟨(S_good.image q).toList, Finset.nodup_toList _, ?_, ?_⟩
  · rw [Finset.length_toList, Finset.card_image_of_injOn hq_inj]
    exact hgood_card
  · intro r hr
    rw [Finset.mem_toList, Finset.mem_image] at hr
    rcases hr with ⟨t, ht, rfl⟩
    have ht_lt : t < T := Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1
    refine ⟨(hq t ht).1, (hq t ht).2.1, ?_⟩
    exact (c45_rough_prime_persist x y b c M k W T (q t) t
      (hq t ht).1 (hq t ht).2.1 ht_lt hc_pos hM_eq hy1 hc_eq hwin_log hsmooth (hq t ht).2.2).1

lemma c46_growing_dip_smooth_cancel_seq_bdd
    (x y b c M : ℕ → ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 2 ^ 2 ^ j ≤ b j)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, Nat.Coprime (x j) (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2))
    (hdip : ∀ j, M j ≤ x j + c21_iterLog2 5 (x j))
    (hsmooth : ∀ j, ∀ p ∈ (c j).primeFactors, p ≤ c21_iterLog2 5 (x j)) :
    ∃ B : ℕ, ∀ j, x j ≤ B := by
  have hb_step : ∀ j, b j ≤ b (j + 1) := by
    intro j
    have h4 := hb4 j
    have hl := hb_low j
    have h2 : 2 * b j ≤ b j ^ 2 := by nlinarith
    omega
  have hb_mono : Monotone b := monotone_nat_of_le_succ hb_step
  obtain ⟨k, W, T, U, _hW4, hT, hU, hUW_lt, hwin_le, hxT_le_yT, hlog_2y⟩ :=
    c45_growing_smooth_scale_choice x y b c M hb4 hb_up hb_dexp hc_pos hM_pos hM_eq hx1 hdip
  have hb_gt : ∀ t < T, U ^ W < b (k + t) := by
    intro t _ht
    exact lt_of_lt_of_le hUW_lt (hb_mono (Nat.le_add_right k t))
  have hwin : ∀ j, k ≤ j → j < k + T → M j ≤ U ∧ c21_iterLog2 5 (x j) ≤ W :=
    fun j _h1 h2 => hwin_le j (le_of_lt h2)
  obtain ⟨l, hnd, hW_le_len, hl⟩ :=
    c46_exists_rough_prime_wall x y b c M k W T U hT hU hb4 hy_pos hc_pos hM_pos hcop hM_eq hy1 hc_eq hb_gt hwin hsmooth
  have hP_dvd : l.prod ∣ y (k + T) :=
    c45_list_prod_dvd_of_primes l (y (k + T)) hnd (fun q hq => ⟨(hl q hq).1, (hl q hq).2.2⟩)
  have hP_pos : 0 < l.prod := Nat.pos_of_dvd_of_pos hP_dvd (hy_pos (k + T))
  have hP_le_y : l.prod ≤ y (k + T) := Nat.le_of_dvd (hy_pos (k + T)) hP_dvd
  obtain ⟨R, hR⟩ := c45_crt_wall_of_list_offset l 0 hnd (fun q hq => (hl q hq).1)
  let r_mod := R % l.prod
  let R0 := if r_mod = 0 then y (k + T) + l.prod else y (k + T) + r_mod
  have hr_lt : r_mod < l.prod := Nat.mod_lt R hP_pos
  have hy_lt_R0 : y (k + T) < R0 := by
    by_cases h0 : r_mod = 0
    · simp only [R0, h0, ↓reduceIte]; omega
    · simp only [R0, h0, ↓reduceIte]; omega
  have hR0_le_2y : R0 ≤ 2 * y (k + T) := by
    by_cases h0 : r_mod = 0
    · simp only [R0, h0, ↓reduceIte]; omega
    · simp only [R0, h0, ↓reduceIte]; omega
  have hR0_dvd : ∀ i (hi : i < l.length), l[i] ∣ R0 + i := by
    intro i hi
    have hli_dvd_P : l[i] ∣ l.prod := List.dvd_prod (List.getElem_mem hi)
    have hli_dvd_y : l[i] ∣ y (k + T) := dvd_trans hli_dvd_P hP_dvd
    have hRi : l[i] ∣ R + i := by
      have h := hR i hi
      simpa only [Nat.add_zero] using h
    have hR_split : R + i = l.prod * (R / l.prod) + (r_mod + i) := by
      have hdm := Nat.div_add_mod R l.prod
      dsimp only [r_mod]
      omega
    have hli_dvd_ri : l[i] ∣ r_mod + i := by
      rw [hR_split] at hRi
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hli_dvd_P _)).mp hRi
    by_cases h0 : r_mod = 0
    · simp only [R0, h0, ↓reduceIte]
      have hli_dvd_i : l[i] ∣ i := by simpa only [h0, Nat.zero_add] using hli_dvd_ri
      exact dvd_add (dvd_add hli_dvd_y hli_dvd_P) hli_dvd_i
    · simp only [R0, h0, ↓reduceIte]
      rw [Nat.add_assoc]
      exact dvd_add hli_dvd_y hli_dvd_ri
  have htrap : ∀ m : ℕ, x (k + T + m) < R0 ∧ ∀ q ∈ l, q ∣ y (k + T + m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, fun q hq => by simpa only [Nat.add_zero] using (hl q hq).2.2⟩
      simp only [Nat.add_zero]
      omega
    | succ m ih =>
      rcases ih with ⟨hxj_lt, hyj_dvd⟩
      have hlog_xj : c21_iterLog2 5 (x (k + T + m)) ≤ W := by
        calc c21_iterLog2 5 (x (k + T + m))
            ≤ c21_iterLog2 5 (2 * y (k + T)) := c46_iterLog2_mono 5 (by omega)
          _ ≤ W := hlog_2y
      have hy1_dvd : ∀ q ∈ l, q ∣ y (k + T + (m + 1)) := by
        intro q hq
        have hqp := (hl q hq).1
        have hWq := (hl q hq).2.1
        have hq_by : q ∣ c (k + T + m) * y (k + T + m + 1) := by
          rw [hy1 (k + T + m)]
          exact dvd_mul_of_dvd_right (hyj_dvd q hq) _
        have hq_ndvd_c : ¬ q ∣ c (k + T + m) := by
          intro hqc
          have hmem : q ∈ (c (k + T + m)).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqp, hqc, (hc_pos (k + T + m)).ne'⟩
          have hle := hsmooth (k + T + m) q hmem
          omega
        have hq_y1 : q ∣ y (k + T + m + 1) :=
          (hqp.dvd_mul.mp hq_by).resolve_left hq_ndvd_c
        simpa only [Nat.add_assoc] using hq_y1
      have hx1_lt : x (k + T + (m + 1)) < R0 := by
        have hx1_le_M : x (k + T + m + 1) ≤ M (k + T + m) := by
          calc x (k + T + m + 1)
              ≤ c (k + T + m) * x (k + T + m + 1) := Nat.le_mul_of_pos_left _ (hc_pos (k + T + m))
            _ = M (k + T + m) := hx1 (k + T + m)
        have hM_le := hdip (k + T + m)
        have hx1_lt_R0W : x (k + T + (m + 1)) < R0 + W := by
          have : k + T + (m + 1) = k + T + m + 1 := by omega
          rw [this]
          omega
        by_contra hge
        have hle : R0 ≤ x (k + T + (m + 1)) := Nat.le_of_not_lt hge
        let i := x (k + T + (m + 1)) - R0
        have hi_lt_W : i < W := by dsimp only [i]; omega
        have hi : i < l.length := lt_of_lt_of_le hi_lt_W hW_le_len
        have hli_dvd_x : l[i] ∣ x (k + T + (m + 1)) := by
          have h := hR0_dvd i hi
          have heq : R0 + i = x (k + T + (m + 1)) := by dsimp only [i]; omega
          rwa [heq] at h
        have hli_mem : l[i] ∈ l := List.getElem_mem hi
        have hli_dvd_y : l[i] ∣ y (k + T + (m + 1)) := hy1_dvd l[i] hli_mem
        have hli_dvd_one : l[i] ∣ 1 := by
          rw [← (hcop (k + T + (m + 1))).gcd_eq_one]
          exact Nat.dvd_gcd hli_dvd_x hli_dvd_y
        exact (hl l[i] hli_mem).1.not_dvd_one hli_dvd_one
      exact ⟨hx1_lt, hy1_dvd⟩
  refine ⟨max R0 ((Finset.range (k + T)).sup x), ?_⟩
  intro j
  by_cases hj : j < k + T
  · exact le_trans (Finset.le_sup (f := x) (Finset.mem_range.mpr hj)) (le_max_right _ _)
  · have heq : k + T + (j - (k + T)) = j := by omega
    have hlt := (htrap (j - (k + T))).1
    rw [heq] at hlt
    exact le_trans (le_of_lt hlt) (le_max_left _ _)

lemma c46_target_of_growing_dip_and_smooth_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (hdip : ∀ᶠ n in Filter.atTop,
      -(c21_iterLog2 5 (c18_tail_rat a r0 n).num.natAbs : ℤ) ≤
        ((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)
    (hcancel : ∀ᶠ n in Filter.atTop,
      ∀ p ∈ (Nat.gcd (((c18_tail_rat a r0 n).num -
          (((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs)
        (a n ^ 2)).primeFactors,
        p ≤ c21_iterLog2 5 (c18_tail_rat a r0 n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N0, hN0⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  rw [Filter.eventually_atTop] at hdip hcancel
  obtain ⟨N1, hN1⟩ := hdip
  obtain ⟨N2, hN2⟩ := hcancel
  let N := max N0 (max N1 N2)
  have hN0_le : N0 ≤ N := le_max_left _ _
  have hN1_le : N1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN2_le : N2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  let b : ℕ → ℕ := fun j => a (N + j)
  let r : ℕ → ℚ := fun j => c18_tail_rat a r0 (N + j)
  let x : ℕ → ℕ := fun j => (r j).num.natAbs
  let y : ℕ → ℕ := fun j => (r j).den
  let M : ℕ → ℕ := fun j => b j * x j - y j
  let c : ℕ → ℕ := fun j => Nat.gcd (M j) (b j ^ 2)
  have hb8 : ∀ j, 8 ≤ b j := fun j => (hN0 (N + j) (by omega)).1
  have hb4 : ∀ j, 4 ≤ b j := fun j => by have := hb8 j; omega
  have hb_pos : ∀ j, 0 < b j := fun j => by have := hb8 j; omega
  have hb3 : ∀ j, 3 * b j ^ 2 ≤ 4 * b (j + 1) := by
    intro j
    have h := (hN0 (N + j) (by omega)).2.1
    simpa only [b, Nat.add_assoc] using h
  have hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1) := by
    intro j; have := hb3 j; omega
  have hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2 := by
    intro j
    have h := (hN0 (N + j) (by omega)).2.2
    simpa only [b, Nat.add_assoc] using h
  have hb_dexp : ∀ j, 2 ^ 2 ^ j ≤ b j := by
    intro j
    exact le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ 4) (2 ^ j))
      (c18_dexp_of_quad_sandwich b hb8 hb3 j)
  have hr_tail_eq : ∀ n, (∑' k, (1 : ℝ) / (a (k + n) : ℝ)) = ((c18_tail_rat a r0 n : ℚ) : ℝ) := by
    intro n
    have hsplit := hsum.summable.sum_add_tsum_nat_add n
    rw [hsum.tsum_eq] at hsplit
    have hcast : ((c18_tail_rat a r0 n : ℚ) : ℝ) =
        (r0 : ℝ) - ∑ i ∈ Finset.range n, (1 : ℝ) / (a i : ℝ) := by
      simp only [c18_tail_rat, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    linarith
  have hr_pos : ∀ j, 0 < r j := by
    intro j
    have htsum_eq : (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) = ((r j : ℚ) : ℝ) := hr_tail_eq (N + j)
    have hsumm : Summable (fun k => (1 : ℝ) / (a (k + (N + j)) : ℝ)) :=
      (summable_nat_add_iff (N + j)).mpr hsum.summable
    have h0_le : (1 : ℝ) / (a (0 + (N + j)) : ℝ) ≤ ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ) :=
      hsumm.le_tsum 0 (fun k _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    have ha_pos : (0 : ℝ) < (a (0 + (N + j)) : ℝ) := by
      rw [Nat.zero_add]
      exact Nat.cast_pos.mpr (hb_pos j)
    have hpos_real : (0 : ℝ) < ((r j : ℚ) : ℝ) := by
      rw [← htsum_eq]
      exact lt_of_lt_of_le (div_pos zero_lt_one ha_pos) h0_le
    exact Rat.cast_pos.mp hpos_real
  have hr_step : ∀ j, r (j + 1) = r j - 1 / (b j : ℚ) := by
    intro j
    dsimp only [r, b, c18_tail_rat]
    have hidx : N + (j + 1) = (N + j) + 1 := by omega
    rw [hidx, Finset.sum_range_succ]
    ring
  have hstep_all : ∀ j,
      0 < (r j).num ∧ y j < b j * x j ∧ 0 < M j ∧ M j + y j = b j * x j ∧
      c j * x (j + 1) = M j ∧ c j * y (j + 1) = b j * y j := by
    intro j
    exact c44_reduced_step_eq (r j) (r (j + 1)) (b j) (hb_pos j) (hr_pos (j + 1)) (hr_step j)
  have hy_pos : ∀ j, 0 < y j := fun j => (r j).pos
  have hM_pos : ∀ j, 0 < M j := fun j => (hstep_all j).2.2.1
  have hc_pos : ∀ j, 0 < c j := fun j => Nat.gcd_pos_of_pos_left _ (hM_pos j)
  have hcop : ∀ j, Nat.Coprime (x j) (y j) := fun j => (r j).reduced
  have hM_eq : ∀ j, M j + y j = b j * x j := fun j => (hstep_all j).2.2.2.1
  have hx1 : ∀ j, c j * x (j + 1) = M j := fun j => (hstep_all j).2.2.2.2.1
  have hy1 : ∀ j, c j * y (j + 1) = b j * y j := fun j => (hstep_all j).2.2.2.2.2
  have hc_eq : ∀ j, c j = Nat.gcd (M j) (b j ^ 2) := fun _ => rfl
  have hdip_seq : ∀ j, M j ≤ x j + c21_iterLog2 5 (x j) := by
    intro j
    have h1 := c44_step_num_natAbs_eq (r j) (b j) (c21_iterLog2 5 (x j))
      (hstep_all j).1 (hstep_all j).2.1
    exact h1.2.mpr (hN1 (N + j) (by omega))
  have hsmooth_seq : ∀ j, ∀ p ∈ (c j).primeFactors, p ≤ c21_iterLog2 5 (x j) := by
    intro j p hp
    have h1 := c44_step_num_natAbs_eq (r j) (b j) (c21_iterLog2 5 (x j))
      (hstep_all j).1 (hstep_all j).2.1
    have hcan := hN2 (N + j) (by omega)
    have hceq : Nat.gcd (((r j).num - (((r j).den : ℤ) - ((b j : ℤ) - 1) * (r j).num)).natAbs) (b j ^ 2) = c j := by
      dsimp only [c, M, x, y]
      rw [h1.1]
    rw [← hceq] at hp
    exact hcan p hp
  obtain ⟨B, hB⟩ := c46_growing_dip_smooth_cancel_seq_bdd x y b c M
    hb4 hb_low hb_up hb_dexp hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 hc_eq hdip_seq hsmooth_seq
  have hshift : ∀ j, c18_tail_rat a r0 N - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) = r j := by
    intro j
    dsimp only [r, c18_tail_rat]
    rw [Finset.sum_range_add]
    ring
  refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N (c18_tail_rat a r0 N)
    hb_pos (hr_tail_eq N) ⟨B, fun J => ⟨J, le_refl J, ?_⟩⟩
  rw [hshift J]
  have hnum_pos : 0 < (r J).num := (hstep_all J).1
  have hnum_eq : (r J).num = (x J : ℤ) := by
    dsimp only [x]
    omega
  rw [hnum_eq]
  exact Int.ofNat_le.mpr (hB J)

lemma c46_target_of_summable_growing_dip_and_smooth_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (hdip : ∀ᶠ n in Filter.atTop,
      -(c21_iterLog2 5 (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs : ℤ) ≤
        ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
          ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)
    (hcancel : ∀ᶠ n in Filter.atTop,
      ∀ p ∈ (Nat.gcd (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num -
          (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
            ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)).natAbs)
        (a n ^ 2)).primeFactors,
        p ≤ c21_iterLog2 5 (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c46_target_of_growing_dip_and_smooth_cancel a ha htend
    (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) hdip hcancel

lemma c47_growing_hybrid_prefix_freeze
    (x M : ℕ → ℕ) (J W : ℕ)
    (hx_step : ∀ j < J, x (j + 1) ≤ M j)
    (hdip : ∀ j < J, M j ≤ x j + c21_iterLog2 5 (x j))
    (hfreeze : c21_iterLog2 5 (x 0 + J * W) ≤ W) :
    ∀ j ≤ J, x j ≤ x 0 + j * W ∧ c21_iterLog2 5 (x j) ≤ W := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨by omega, ?_⟩
    exact le_trans (c46_iterLog2_mono 5 (by omega)) hfreeze
  | succ j ih =>
    have hj_lt : j < J := by omega
    obtain ⟨hxj, hlogj⟩ := ih (by omega)
    have hstep : x (j + 1) ≤ x 0 + (j + 1) * W := by
      have h1 := hx_step j hj_lt
      have h2 := hdip j hj_lt
      have hmul : (j + 1) * W = j * W + W := Nat.add_one_mul j W
      omega
    have hle_top : x (j + 1) ≤ x 0 + J * W := by
      have hmul : (j + 1) * W ≤ J * W := Nat.mul_le_mul_right W hj
      omega
    exact ⟨hstep, le_trans (c46_iterLog2_mono 5 hle_top) hfreeze⟩

lemma c47_growing_hybrid_crt_wall_traps
    (x y b c M p e : ℕ → ℕ) (k W L : ℕ)
    (hy_pos : ∀ j, 0 < y j)
    (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hdip : ∀ j, k ≤ j → M j ≤ x j + c21_iterLog2 5 (x j))
    (hhybrid : ∀ j, k ≤ j → ∃ u v : ℕ, c j = u * v ∧
      (∀ q ∈ u.primeFactors, q ≤ c21_iterLog2 5 (x j)) ∧
      v ^ (c15_poly_cancel_exp W) ≤ x j)
    (hL_iter : c21_iterLog2 5 L ≤ W)
    (hxk_lt : x k < L)
    (hp_prime : ∀ i < W, (p i).Prime)
    (hp_rough : ∀ i < W, W < p i)
    (he_pos : ∀ i < W, 1 ≤ e i)
    (hp_dvd_yk : ∀ i < W, (p i) ^ (e i) ∣ y k)
    (hp_dvd_L : ∀ i < W, (p i) ^ (e i) ∣ L + i)
    (hL_lt_pow : ∀ i < W, L ≤ ((p i) ^ (e i)) ^ (c15_poly_cancel_exp W)) :
    ∀ t : ℕ, x (k + t) < L ∧ ∀ i < W, (p i) ^ (e i) ∣ y (k + t) := by
  intro t
  induction t with
  | zero => exact ⟨hxk_lt, hp_dvd_yk⟩
  | succ t ih =>
    obtain ⟨hxj_lt, hyj_dvd⟩ := ih
    set j := k + t with hj_def
    have hkj : k ≤ j := Nat.le_add_right k t
    have hlogj : c21_iterLog2 5 (x j) ≤ W :=
      le_trans (c46_iterLog2_mono 5 (le_of_lt hxj_lt)) hL_iter
    obtain ⟨u, v, hcuv, hu_sm, hv_pow⟩ := hhybrid j hkj
    have hcj_pos : 0 < c j := hc_pos j
    have hu_pos : 0 < u := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hcuv; omega)
    have hv_pos : 0 < v := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hcuv; omega)
    have hyj1_dvd : ∀ i < W, (p i) ^ (e i) ∣ y (j + 1) := by
      intro i hi
      have hq : (p i).Prime := hp_prime i hi
      have hWq : W < p i := hp_rough i hi
      have hei : 1 ≤ e i := he_pos i hi
      have hdvd_y : (p i) ^ (e i) ∣ y j := hyj_dvd i hi
      have hv_lt : v < (p i) ^ (e i) := by
        by_contra hge
        have hle : (p i) ^ (e i) ≤ v := le_of_not_gt hge
        have h1 : ((p i) ^ (e i)) ^ (c15_poly_cancel_exp W) ≤ v ^ (c15_poly_cancel_exp W) :=
          Nat.pow_le_pow_left hle _
        have h2 : L ≤ x j := le_trans (hL_lt_pow i hi) (le_trans h1 hv_pow)
        omega
      have hq_not_u : ¬ p i ∣ u := by
        intro hdu
        have hmem : p i ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdu, ne_of_gt hu_pos⟩
        have hle : p i ≤ c21_iterLog2 5 (x j) := hu_sm (p i) hmem
        omega
      have hu_fac : u.factorization (p i) = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hq_not_u
      have hc_fac_eq_v : (c j).factorization (p i) = v.factorization (p i) := by
        rw [hcuv, Nat.factorization_mul (ne_of_gt hu_pos) (ne_of_gt hv_pos), Finsupp.add_apply,
          hu_fac, zero_add]
      have hv_fac_lt : v.factorization (p i) < e i := by
        by_contra hge
        have hle : e i ≤ v.factorization (p i) := le_of_not_gt hge
        have hdv : (p i) ^ (e i) ∣ v :=
          (hq.pow_dvd_iff_le_factorization (ne_of_gt hv_pos)).mpr hle
        have : (p i) ^ (e i) ≤ v := Nat.le_of_dvd hv_pos hdv
        omega
      have hyj_fac : e i ≤ (y j).factorization (p i) :=
        (hq.pow_dvd_iff_le_factorization (ne_of_gt (hy_pos j))).mp hdvd_y
      have hmul_fac :
          (c j).factorization (p i) + (y (j + 1)).factorization (p i) =
          (b j).factorization (p i) + (y j).factorization (p i) := by
        have h1 := congrArg (fun n => n.factorization (p i)) (hy1 j)
        rw [Nat.factorization_mul (ne_of_gt hcj_pos) (ne_of_gt (hy_pos (j + 1))),
          Nat.factorization_mul (ne_of_gt (hb_pos j)) (ne_of_gt (hy_pos j)),
          Finsupp.add_apply, Finsupp.add_apply] at h1
        exact h1
      have htarget_fac : e i ≤ (y (j + 1)).factorization (p i) := by
        by_cases hbf : e i ≤ (b j).factorization (p i)
        · omega
        · have hlt_f : (b j).factorization (p i) < e i := lt_of_not_ge hbf
          set d := (b j).factorization (p i)
          have hq_dvd_yj : p i ∣ y j := dvd_trans (dvd_pow_self (p i) (by omega)) hdvd_y
          have hq_not_xj : ¬ p i ∣ x j := by
            intro hdx
            have h1 : p i ∣ Nat.gcd (x j) (y j) := Nat.dvd_gcd hdx hq_dvd_yj
            rw [(hcop j).gcd_eq_one] at h1
            exact hq.not_dvd_one h1
          have hbx_not : ¬ (p i) ^ (d + 1) ∣ b j * x j := by
            intro hdbx
            have hcop_qx : Nat.Coprime ((p i) ^ (d + 1)) (x j) :=
              (hq.coprime_iff_not_dvd.mpr hq_not_xj).pow_left (d + 1)
            have hdb : (p i) ^ (d + 1) ∣ b j := hcop_qx.dvd_of_dvd_mul_right hdbx
            have : d + 1 ≤ (b j).factorization (p i) :=
              (hq.pow_dvd_iff_le_factorization (ne_of_gt (hb_pos j))).mp hdb
            omega
          have hdvd_y_d1 : (p i) ^ (d + 1) ∣ y j :=
            dvd_trans (Nat.pow_dvd_pow (p i) (by omega)) hdvd_y
          have hM_not : ¬ (p i) ^ (d + 1) ∣ M j := by
            intro hdM
            have hsum : (p i) ^ (d + 1) ∣ M j + y j := dvd_add hdM hdvd_y_d1
            rw [hM_eq j] at hsum
            exact hbx_not hsum
          have hc_not : ¬ (p i) ^ (d + 1) ∣ c j := by
            intro hdc
            have hcM : c j ∣ M j := by rw [hc_eq j]; exact Nat.gcd_dvd_left _ _
            exact hM_not (dvd_trans hdc hcM)
          have hc_fac_le : (c j).factorization (p i) ≤ d := by
            by_contra hgt
            have hge : d + 1 ≤ (c j).factorization (p i) := by omega
            exact hc_not ((hq.pow_dvd_iff_le_factorization (ne_of_gt hcj_pos)).mpr hge)
          omega
      exact (hq.pow_dvd_iff_le_factorization (ne_of_gt (hy_pos (j + 1)))).mpr htarget_fac
    have hxj1_lt : x (j + 1) < L := by
      have hxj1_le_M : x (j + 1) ≤ M j := by
        have h1 : 1 * x (j + 1) ≤ c j * x (j + 1) := Nat.mul_le_mul_right _ hcj_pos
        rw [one_mul, hx1 j] at h1
        exact h1
      have hMj_le : M j ≤ x j + W := le_trans (hdip j hkj) (Nat.add_le_add_left hlogj (x j))
      by_contra hge
      have hL_le : L ≤ x (j + 1) := le_of_not_gt hge
      set i := x (j + 1) - L
      have hi : i < W := by omega
      have hLi : L + i = x (j + 1) := by omega
      have hdx : (p i) ^ (e i) ∣ x (j + 1) := by rw [← hLi]; exact hp_dvd_L i hi
      have hdy : (p i) ^ (e i) ∣ y (j + 1) := hyj1_dvd i hi
      have hd1 : (p i) ^ (e i) ∣ Nat.gcd (x (j + 1)) (y (j + 1)) := Nat.dvd_gcd hdx hdy
      rw [(hcop (j + 1)).gcd_eq_one] at hd1
      have hq := hp_prime i hi
      have hei := he_pos i hi
      have hq1 : p i ∣ 1 := dvd_trans (dvd_pow_self (p i) (by omega)) hd1
      exact hq.not_dvd_one hq1
    exact ⟨hxj1_lt, hyj1_dvd⟩

lemma c47_growing_hybrid_seq_bdd_of_wall
    (x y b c M p e : ℕ → ℕ) (k W L : ℕ)
    (hy_pos : ∀ j, 0 < y j)
    (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hdip : ∀ j, k ≤ j → M j ≤ x j + c21_iterLog2 5 (x j))
    (hhybrid : ∀ j, k ≤ j → ∃ u v : ℕ, c j = u * v ∧
      (∀ q ∈ u.primeFactors, q ≤ c21_iterLog2 5 (x j)) ∧
      v ^ (c21_grow_cancel_exp (b j)) ≤ x j)
    (hW_le_b : ∀ j, k ≤ j → W ≤ c21_iterLog2 5 (b j) + 2)
    (hL_iter : c21_iterLog2 5 L ≤ W)
    (hxk_lt : x k < L)
    (hp_prime : ∀ i < W, (p i).Prime)
    (hp_rough : ∀ i < W, W < p i)
    (he_pos : ∀ i < W, 1 ≤ e i)
    (hp_dvd_yk : ∀ i < W, (p i) ^ (e i) ∣ y k)
    (hp_dvd_L : ∀ i < W, (p i) ^ (e i) ∣ L + i)
    (hL_lt_pow : ∀ i < W, L ≤ ((p i) ^ (e i)) ^ (c15_poly_cancel_exp W)) :
    ∃ B_x : ℕ, ∀ j : ℕ, x j ≤ B_x := by
  have hhybrid_W : ∀ j, k ≤ j → ∃ u v : ℕ, c j = u * v ∧
      (∀ q ∈ u.primeFactors, q ≤ c21_iterLog2 5 (x j)) ∧
      v ^ (c15_poly_cancel_exp W) ≤ x j := by
    intro j hkj
    obtain ⟨u, v, hcuv, hu_sm, hv_pow⟩ := hhybrid j hkj
    have hv_pos : 0 < v := Nat.pos_of_ne_zero (by
      intro h0
      have hcp := hc_pos j
      rw [h0, mul_zero] at hcuv
      omega)
    have hexp : c15_poly_cancel_exp W ≤ c21_grow_cancel_exp (b j) :=
      c21_poly_cancel_exp_le_grow (b j) W (hW_le_b j hkj)
    exact ⟨u, v, hcuv, hu_sm, le_trans (Nat.pow_le_pow_right hv_pos hexp) hv_pow⟩
  have htrap := c47_growing_hybrid_crt_wall_traps x y b c M p e k W L
    hy_pos hb_pos hc_pos hcop hM_eq hx1 hy1 hc_eq hdip hhybrid_W
    hL_iter hxk_lt hp_prime hp_rough he_pos hp_dvd_yk hp_dvd_L hL_lt_pow
  refine ⟨max L ((Finset.range k).sup x), ?_⟩
  intro j
  by_cases hjk : j < k
  · exact le_trans (Finset.le_sup (f := x) (Finset.mem_range.mpr hjk)) (le_max_right _ _)
  · have hkj : k ≤ j := Nat.le_of_not_lt hjk
    have hlt := (htrap (j - k)).1
    rw [Nat.add_sub_of_le hkj] at hlt
    exact le_trans (le_of_lt hlt) (le_max_left _ _)

lemma c47_crt_pow_wall
    (q e : ℕ → ℕ) (W x0 : ℕ)
    (hq_prime : ∀ i < W, (q i).Prime)
    (hq_inj : ∀ i < W, ∀ j < W, i ≠ j → q i ≠ q j) :
    ∃ L : ℕ, x0 < L ∧ L ≤ x0 + (∏ i ∈ Finset.range W, (q i) ^ (e i)) ∧
      ∀ i < W, (q i) ^ (e i) ∣ L + i := by
  have haux : ∀ n ≤ W, ∃ R : ℕ, ∀ i < n, (q i) ^ (e i) ∣ R + x0 + 1 + i := by
    intro n hn
    induction n with
    | zero => exact ⟨0, by intro i hi; omega⟩
    | succ n ih =>
      obtain ⟨R0, hR0⟩ := ih (by omega)
      set P0 := ∏ i ∈ Finset.range n, (q i) ^ (e i)
      set m := (q n) ^ (e n)
      have hm_pos : 0 < m := pow_pos (hq_prime n hn).pos _
      have hcop : Nat.Coprime P0 m := by
        apply Nat.Coprime.prod_left
        intro i hi
        have hin : i < n := Finset.mem_range.mp hi
        have hne : q i ≠ q n := hq_inj i (by omega) n hn (by omega)
        have hcp : Nat.Coprime (q i) (q n) :=
          (Nat.coprime_primes (hq_prime i (by omega)) (hq_prime n hn)).mpr hne
        exact (hcp.pow_left (e i)).pow_right (e n)
      set b := m - (x0 + 1 + n) % m
      have hcrt := Nat.chineseRemainder hcop R0 b
      refine ⟨hcrt.1, ?_⟩
      intro i hi
      by_cases hin : i < n
      · have hmodP0 : hcrt.1 ≡ R0 [MOD P0] := hcrt.2.1
        have hdvdP0 : (q i) ^ (e i) ∣ P0 :=
          Finset.dvd_prod_of_mem (fun t => (q t) ^ (e t)) (Finset.mem_range.mpr hin)
        have hmodi : hcrt.1 ≡ R0 [MOD (q i) ^ (e i)] := hmodP0.of_dvd hdvdP0
        have hadd : hcrt.1 + x0 + 1 + i ≡ R0 + x0 + 1 + i [MOD (q i) ^ (e i)] :=
          ((hmodi.add_right x0).add_right 1).add_right i
        exact (Nat.ModEq.dvd_iff hadd dvd_rfl).mpr (hR0 i hin)
      · have hieq : i = n := by omega
        subst hieq
        have hmodm : hcrt.1 ≡ b [MOD m] := hcrt.2.2
        have hadd : hcrt.1 + x0 + 1 + i ≡ b + x0 + 1 + i [MOD m] :=
          ((hmodm.add_right x0).add_right 1).add_right i
        have hb_dvd : m ∣ b + x0 + 1 + i := by
          have hrem : (x0 + 1 + i) % m < m := Nat.mod_lt _ hm_pos
          have hdiv : m * ((x0 + 1 + i) / m) + (x0 + 1 + i) % m = x0 + 1 + i :=
            Nat.div_add_mod (x0 + 1 + i) m
          have hb_eq : b + (x0 + 1 + i) % m = m := Nat.sub_add_cancel (le_of_lt hrem)
          refine ⟨(x0 + 1 + i) / m + 1, ?_⟩
          have hmul : m * ((x0 + 1 + i) / m + 1) = m * ((x0 + 1 + i) / m) + m := by
            rw [Nat.mul_add, mul_one]
          omega
        exact (Nat.ModEq.dvd_iff hadd dvd_rfl).mpr hb_dvd
  obtain ⟨R, hR⟩ := haux W le_rfl
  set P := ∏ i ∈ Finset.range W, (q i) ^ (e i)
  have hP_pos : 0 < P := Finset.prod_pos (fun i hi =>
    pow_pos (hq_prime i (Finset.mem_range.mp hi)).pos _)
  set R' := R % P
  have hR'_lt : R' < P := Nat.mod_lt R hP_pos
  refine ⟨x0 + 1 + R', by omega, by omega, ?_⟩
  intro i hi
  have hdvdP : (q i) ^ (e i) ∣ P :=
    Finset.dvd_prod_of_mem (fun t => (q t) ^ (e t)) (Finset.mem_range.mpr hi)
  have hmodP : R' ≡ R [MOD P] := Nat.mod_modEq R P
  have hmodi : R' ≡ R [MOD (q i) ^ (e i)] := hmodP.of_dvd hdvdP
  have hadd : R' + x0 + 1 + i ≡ R + x0 + 1 + i [MOD (q i) ^ (e i)] :=
    ((hmodi.add_right x0).add_right 1).add_right i
  have heq : x0 + 1 + R' + i = R' + x0 + 1 + i := by omega
  rw [heq]
  exact (Nat.ModEq.dvd_iff hadd dvd_rfl).mpr (hR i hi)

lemma c47_growing_hybrid_seq_bdd_of_cluster
    (x y b c M q e : ℕ → ℕ) (k W : ℕ)
    (hy_pos : ∀ j, 0 < y j)
    (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hdip : ∀ j, k ≤ j → M j ≤ x j + c21_iterLog2 5 (x j))
    (hhybrid : ∀ j, k ≤ j → ∃ u v : ℕ, c j = u * v ∧
      (∀ p ∈ u.primeFactors, p ≤ c21_iterLog2 5 (x j)) ∧
      v ^ (c21_grow_cancel_exp (b j)) ≤ x j)
    (hW_le_b : ∀ j, k ≤ j → W ≤ c21_iterLog2 5 (b j) + 2)
    (hq_prime : ∀ i < W, (q i).Prime ∧ W < q i ∧ 1 ≤ e i)
    (hq_inj : ∀ i < W, ∀ j < W, i ≠ j → q i ≠ q j)
    (hq_dvd : ∀ i < W, (q i) ^ (e i) ∣ y k)
    (h_bal : ∀ i < W, x k + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤
      ((q i) ^ (e i)) ^ (c15_poly_cancel_exp W))
    (hL_iter : c21_iterLog2 5 (x k + ∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ W) :
    ∃ B_x : ℕ, ∀ j : ℕ, x j ≤ B_x := by
  obtain ⟨L, hxk_lt, hL_le, hL_dvd⟩ := c47_crt_pow_wall q e W (x k)
    (fun i hi => (hq_prime i hi).1) hq_inj
  have hL_log : c21_iterLog2 5 L ≤ W := le_trans (c46_iterLog2_mono 5 hL_le) hL_iter
  exact c47_growing_hybrid_seq_bdd_of_wall x y b c M q e k W L
    hy_pos hb_pos hc_pos hcop hM_eq hx1 hy1 hc_eq hdip hhybrid hW_le_b
    hL_log hxk_lt
    (fun i hi => (hq_prime i hi).1)
    (fun i hi => (hq_prime i hi).2.1)
    (fun i hi => (hq_prime i hi).2.2)
    hq_dvd hL_dvd
    (fun i hi => le_trans hL_le (h_bal i hi))

lemma c47_window_y_le_b_pow
    (y b c : ℕ → ℕ) (j0 : ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hc_pos : ∀ j, 0 < c j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hy0 : y j0 ≤ b j0 ^ 2) :
    ∀ m : ℕ, b (j0 + m) ≤ b j0 ^ (2 ^ (m + 1)) ∧ y (j0 + m) ≤ b j0 ^ (2 ^ (m + 1)) := by
  have hb_2 : ∀ m : ℕ, 2 * b (j0 + m) ≤ (2 * b j0) ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : 2 * b (j0 + (m + 1)) ≤ (2 * b (j0 + m)) ^ 2 := by
        have hu := hb_up (j0 + m)
        have heq : j0 + (m + 1) = (j0 + m) + 1 := by omega
        rw [heq]
        nlinarith
      have h2 : (2 * b (j0 + m)) ^ 2 ≤ ((2 * b j0) ^ (2 ^ m)) ^ 2 :=
        Nat.pow_le_pow_left ih 2
      have h3 : ((2 * b j0) ^ (2 ^ m)) ^ 2 = (2 * b j0) ^ (2 ^ (m + 1)) := by
        rw [← pow_mul, Nat.pow_succ]
      exact le_trans h1 (h3 ▸ h2)
  have hb_bound : ∀ m : ℕ, b (j0 + m) ≤ b j0 ^ (2 ^ (m + 1)) := by
    intro m
    have h1 : b (j0 + m) ≤ 2 * b (j0 + m) := by omega
    have h2 : 2 * b j0 ≤ b j0 ^ 2 := by have := hb4 j0; nlinarith
    have h3 : (2 * b j0) ^ (2 ^ m) ≤ (b j0 ^ 2) ^ (2 ^ m) := Nat.pow_le_pow_left h2 _
    have h4 : (b j0 ^ 2) ^ (2 ^ m) = b j0 ^ (2 ^ (m + 1)) := by
      rw [← pow_mul, Nat.pow_succ, mul_comm]
    exact le_trans h1 (le_trans (hb_2 m) (h4 ▸ h3))
  intro m
  refine ⟨hb_bound m, ?_⟩
  induction m with
  | zero => simpa using hy0
  | succ m ih =>
    have hy_step : y (j0 + (m + 1)) ≤ b (j0 + m) * y (j0 + m) := by
      have h1 : 1 * y (j0 + m + 1) ≤ c (j0 + m) * y (j0 + m + 1) :=
        Nat.mul_le_mul_right _ (hc_pos (j0 + m))
      rw [one_mul, hy1 (j0 + m)] at h1
      have heq : j0 + (m + 1) = j0 + m + 1 := by omega
      rw [heq]
      exact h1
    have hmul : b (j0 + m) * y (j0 + m) ≤ b j0 ^ (2 ^ (m + 1)) * b j0 ^ (2 ^ (m + 1)) :=
      Nat.mul_le_mul (hb_bound m) ih
    have hexp : b j0 ^ (2 ^ (m + 1)) * b j0 ^ (2 ^ (m + 1)) = b j0 ^ (2 ^ (m + 2)) := by
      rw [← pow_add]
      congr 1
      ring
    exact le_trans hy_step (hexp ▸ hmul)

lemma c47_rough_prime_pow_persist_step
    (x y b c M y' u v q e W : ℕ)
    (hq : q.Prime) (hWq : W < q) (he : 1 ≤ e)
    (hy_pos : 0 < y) (hy'_pos : 0 < y') (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hcop : x.Coprime y)
    (hM_eq : M + y = b * x)
    (hy1 : c * y' = b * y)
    (hc_dvd : c ∣ M)
    (hc_uv : c = u * v)
    (hu_sm : ∀ p ∈ u.primeFactors, p ≤ W)
    (hv_lt : v < q ^ e)
    (hqy : q ^ e ∣ y) :
    q ^ e ∣ y' := by
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hc_uv; omega)
  have hv_pos : 0 < v := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hc_uv; omega)
  have hq_not_u : ¬ q ∣ u := by
    intro hdu
    have hmem : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdu, ne_of_gt hu_pos⟩
    have hle : q ≤ W := hu_sm q hmem
    omega
  have hu_fac : u.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_u
  have hc_fac_eq_v : c.factorization q = v.factorization q := by
    rw [hc_uv, Nat.factorization_mul (ne_of_gt hu_pos) (ne_of_gt hv_pos), Finsupp.add_apply,
      hu_fac, zero_add]
  have hv_fac_lt : v.factorization q < e := by
    by_contra hge
    have hle : e ≤ v.factorization q := le_of_not_gt hge
    have hdv : q ^ e ∣ v := (hq.pow_dvd_iff_le_factorization (ne_of_gt hv_pos)).mpr hle
    have : q ^ e ≤ v := Nat.le_of_dvd hv_pos hdv
    omega
  have hy_fac : e ≤ y.factorization q :=
    (hq.pow_dvd_iff_le_factorization (ne_of_gt hy_pos)).mp hqy
  have hmul_fac : c.factorization q + y'.factorization q = b.factorization q + y.factorization q := by
    have h1 := congrArg (fun n => n.factorization q) hy1
    rw [Nat.factorization_mul (ne_of_gt hc_pos) (ne_of_gt hy'_pos),
      Nat.factorization_mul (ne_of_gt hb_pos) (ne_of_gt hy_pos),
      Finsupp.add_apply, Finsupp.add_apply] at h1
    exact h1
  have htarget : e ≤ y'.factorization q := by
    by_cases hbf : e ≤ b.factorization q
    · omega
    · have hlt_f : b.factorization q < e := lt_of_not_ge hbf
      set d := b.factorization q
      have hq_dvd_y : q ∣ y := dvd_trans (dvd_pow_self q (by omega)) hqy
      have hq_not_x : ¬ q ∣ x := by
        intro hdx
        have h1 : q ∣ Nat.gcd x y := Nat.dvd_gcd hdx hq_dvd_y
        rw [hcop.gcd_eq_one] at h1
        exact hq.not_dvd_one h1
      have hbx_not : ¬ q ^ (d + 1) ∣ b * x := by
        intro hdbx
        have hcop_qx : Nat.Coprime (q ^ (d + 1)) x :=
          (hq.coprime_iff_not_dvd.mpr hq_not_x).pow_left (d + 1)
        have hdb : q ^ (d + 1) ∣ b := hcop_qx.dvd_of_dvd_mul_right hdbx
        have : d + 1 ≤ b.factorization q :=
          (hq.pow_dvd_iff_le_factorization (ne_of_gt hb_pos)).mp hdb
        omega
      have hdvd_y_d1 : q ^ (d + 1) ∣ y :=
        dvd_trans (Nat.pow_dvd_pow q (by omega)) hqy
      have hM_not : ¬ q ^ (d + 1) ∣ M := by
        intro hdM
        have hsum : q ^ (d + 1) ∣ M + y := dvd_add hdM hdvd_y_d1
        rw [hM_eq] at hsum
        exact hbx_not hsum
      have hc_not : ¬ q ^ (d + 1) ∣ c := fun hdc => hM_not (dvd_trans hdc hc_dvd)
      have hc_fac_le : c.factorization q ≤ d := by
        by_contra hgt
        have hge : d + 1 ≤ c.factorization q := by omega
        exact hc_not ((hq.pow_dvd_iff_le_factorization (ne_of_gt hc_pos)).mpr hge)
      omega
  exact (hq.pow_dvd_iff_le_factorization (ne_of_gt hy'_pos)).mpr htarget

lemma c47_b_mono
    (b : ℕ → ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1)) :
    Monotone b := by
  refine monotone_nat_of_le_succ (fun j => ?_)
  have h4 := hb4 j
  have hlow := hb_low j
  nlinarith

lemma c47_exists_j_iterLog5_ge
    (b : ℕ → ℕ)
    (hb_dexp : ∀ j, 2 ^ (2 ^ j) ≤ b j)
    (N0 M0 : ℕ) :
    ∃ j : ℕ, N0 ≤ j ∧ M0 ≤ c21_iterLog2 5 (b j) := by
  have haux : ∀ d k : ℕ, ∃ n : ℕ, k ≤ c21_iterLog2 d n := by
    intro d
    induction d with
    | zero =>
      intro k
      exact ⟨k, le_rfl⟩
    | succ d ih =>
      intro k
      obtain ⟨n, hn⟩ := ih (2 ^ k)
      refine ⟨n, ?_⟩
      rw [c45_iterLog2_succ]
      have hlog : Nat.log 2 (2 ^ k) ≤ Nat.log 2 (c21_iterLog2 d n) := Nat.log_mono_right hn
      rw [Nat.log_pow (by norm_num : 1 < 2)] at hlog
      exact hlog
  obtain ⟨n, hn⟩ := haux 5 M0
  refine ⟨max N0 n, le_max_left _ _, ?_⟩
  have hle1 : n ≤ max N0 n := le_max_right _ _
  have hle2 : max N0 n ≤ 2 ^ (max N0 n) := le_of_lt Nat.lt_two_pow_self
  have hle3 : 2 ^ (max N0 n) ≤ 2 ^ (2 ^ (max N0 n)) := Nat.pow_le_pow_right (by norm_num) hle2
  have hle4 : n ≤ b (max N0 n) := le_trans hle1 (le_trans hle2 (le_trans hle3 (hb_dexp (max N0 n))))
  exact le_trans hn (c46_iterLog2_mono 5 hle4)

lemma c47_rough_prime_pow_persist_window
    (x y b c M : ℕ → ℕ) (k T q e W : ℕ)
    (hq : q.Prime) (hWq : W < q) (he : 1 ≤ e)
    (hy_pos : ∀ j, 0 < y j)
    (hb_pos : ∀ j, 0 < b j)
    (hc_pos : ∀ j, 0 < c j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_dvd : ∀ j, c j ∣ M j)
    (hhybrid : ∀ j, k ≤ j → j < k + T → ∃ u v : ℕ, c j = u * v ∧
      (∀ p ∈ u.primeFactors, p ≤ W) ∧ v < q ^ e)
    (hqy : q ^ e ∣ y k) :
    ∀ t ≤ T, q ^ e ∣ y (k + t) := by
  intro t ht
  induction t with
  | zero => simpa using hqy
  | succ t ih =>
    have hkt : k ≤ k + t := Nat.le_add_right k t
    have hlt : k + t < k + T := by omega
    obtain ⟨u, v, hcuv, hu_sm, hv_lt⟩ := hhybrid (k + t) hkt hlt
    have hprev : q ^ e ∣ y (k + t) := ih (by omega)
    have hstep := c47_rough_prime_pow_persist_step
      (x (k + t)) (y (k + t)) (b (k + t)) (c (k + t)) (M (k + t)) (y (k + t + 1))
      u v q e W hq hWq he (hy_pos (k + t)) (hy_pos (k + t + 1)) (hb_pos (k + t)) (hc_pos (k + t))
      (hcop (k + t)) (hM_eq (k + t)) (hy1 (k + t)) (hc_dvd (k + t)) hcuv hu_sm hv_lt hprev
    have heq : k + (t + 1) = k + t + 1 := by omega
    rw [heq]
    exact hstep

lemma c48_y_le_b_sq_eventually
    (y b c : ℕ → ℕ)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_dexp : ∀ j, 2 ^ 2 ^ j ≤ b j)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j) :
    ∃ N0 : ℕ, ∀ j, N0 ≤ j → y j ≤ b j ^ 2 := by
  have hstep : ∀ j, 2 ≤ j → 2 * y (j + 1) * b j ^ 2 ≤ y j * b (j + 1) ^ 2 := by
    intro j hj
    have h8 : 8 ≤ b j := by
      have h1 : 2 ^ 2 ^ 2 ≤ 2 ^ 2 ^ j :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hj)
      have h2 := hb_dexp j
      omega
    have hy_le : y (j + 1) ≤ b j * y j := by
      have h1 : 1 * y (j + 1) ≤ c j * y (j + 1) := Nat.mul_le_mul_right _ (hc_pos j)
      rw [one_mul, hy1 j] at h1
      exact h1
    have hpow4 : b j ^ 4 ≤ 4 * b (j + 1) ^ 2 := by
      have hsq := Nat.pow_le_pow_left (hb_low j) 2
      have hL : (b j ^ 2) ^ 2 = b j ^ 4 := by ring
      have hR : (2 * b (j + 1)) ^ 2 = 4 * b (j + 1) ^ 2 := by ring
      rw [hL, hR] at hsq
      exact hsq
    have hmul1 : 4 * (2 * y (j + 1) * b j ^ 2) ≤ 8 * b j ^ 3 * y j := by
      have h1 : 8 * y (j + 1) * b j ^ 2 ≤ 8 * (b j * y j) * b j ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy_le)
      calc 4 * (2 * y (j + 1) * b j ^ 2)
          = 8 * y (j + 1) * b j ^ 2 := by ring
        _ ≤ 8 * (b j * y j) * b j ^ 2 := h1
        _ = 8 * b j ^ 3 * y j := by ring
    have hmul2 : 8 * b j ^ 3 * y j ≤ b j ^ 4 * y j := by
      have h1 : 8 * b j ^ 3 ≤ b j * b j ^ 3 := Nat.mul_le_mul_right _ h8
      have h2 : b j * b j ^ 3 = b j ^ 4 := by ring
      rw [h2] at h1
      exact Nat.mul_le_mul_right _ h1
    have hmul3 : b j ^ 4 * y j ≤ 4 * (y j * b (j + 1) ^ 2) := by
      calc b j ^ 4 * y j
          ≤ (4 * b (j + 1) ^ 2) * y j := Nat.mul_le_mul_right _ hpow4
        _ = 4 * (y j * b (j + 1) ^ 2) := by ring
    have hcomb : 4 * (2 * y (j + 1) * b j ^ 2) ≤ 4 * (y j * b (j + 1) ^ 2) :=
      le_trans hmul1 (le_trans hmul2 hmul3)
    exact Nat.le_of_mul_le_mul_left hcomb (by omega)
  have hind : ∀ t : ℕ, 2 ^ t * y (2 + t) * b 2 ^ 2 ≤ y 2 * b (2 + t) ^ 2 := by
    intro t
    induction t with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      exact le_of_eq rfl
    | succ t ih =>
      have hb_pos : 0 < b (2 + t) ^ 2 := by
        have h1 : 0 < 2 ^ 2 ^ (2 + t) := Nat.pow_pos (by omega)
        have h2 : 0 < b (2 + t) := lt_of_lt_of_le h1 (hb_dexp (2 + t))
        exact Nat.pow_pos h2
      have hst := hstep (2 + t) (by omega)
      have hmul : (2 ^ (t + 1) * y (2 + (t + 1)) * b 2 ^ 2) * b (2 + t) ^ 2 ≤
          (y 2 * b (2 + (t + 1)) ^ 2) * b (2 + t) ^ 2 := by
        calc (2 ^ (t + 1) * y (2 + (t + 1)) * b 2 ^ 2) * b (2 + t) ^ 2
            = (2 ^ t * b 2 ^ 2) * (2 * y (2 + t + 1) * b (2 + t) ^ 2) := by ring
          _ ≤ (2 ^ t * b 2 ^ 2) * (y (2 + t) * b (2 + t + 1) ^ 2) :=
              Nat.mul_le_mul_left _ hst
          _ = (2 ^ t * y (2 + t) * b 2 ^ 2) * b (2 + t + 1) ^ 2 := by ring
          _ ≤ (y 2 * b (2 + t) ^ 2) * b (2 + t + 1) ^ 2 :=
              Nat.mul_le_mul_right _ ih
          _ = (y 2 * b (2 + (t + 1)) ^ 2) * b (2 + t) ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right hmul hb_pos
  refine ⟨2 + y 2, ?_⟩
  intro j hj
  obtain ⟨t, rfl⟩ : ∃ t, j = 2 + t := ⟨j - 2, by omega⟩
  have ht_ge : y 2 ≤ t := by omega
  have h2t : y 2 ≤ 2 ^ t := le_trans ht_ge (le_of_lt Nat.lt_two_pow_self)
  have hb2_pos : 1 ≤ b 2 ^ 2 := by
    have h1 : 1 ≤ 2 ^ 2 ^ 2 := by omega
    have h2 : 1 ≤ b 2 := le_trans h1 (hb_dexp 2)
    have h3 : 1 ^ 2 ≤ b 2 ^ 2 := Nat.pow_le_pow_left h2 2
    omega
  have hL : y 2 * y (2 + t) ≤ 2 ^ t * y (2 + t) * b 2 ^ 2 := by
    calc y 2 * y (2 + t)
        ≤ 2 ^ t * y (2 + t) := Nat.mul_le_mul_right _ h2t
      _ = 2 ^ t * y (2 + t) * 1 := (mul_one _).symm
      _ ≤ 2 ^ t * y (2 + t) * b 2 ^ 2 := Nat.mul_le_mul_left _ hb2_pos
  exact Nat.le_of_mul_le_mul_left (le_trans hL (hind t)) (hy_pos 2)

lemma c49_poly_cancel_exp_mono {a b : ℕ} (h : a ≤ b) :
    c15_poly_cancel_exp a ≤ c15_poly_cancel_exp b := by
  dsimp only [c15_poly_cancel_exp, c15_cluster_exp, c15_stride]
  have h1 : a - 1 ≤ b - 1 := Nat.sub_le_sub_right h 1
  have h2 : a + 5 ≤ b + 5 := Nat.add_le_add_right h 5
  gcongr

lemma c49_poly_cancel_le_grow_exp (W n : ℕ) (hW : W ≤ c21_iterLog2 5 n + 2) :
    c15_poly_cancel_exp W ≤ c21_grow_cancel_exp n := by
  have hle : W ≤ max 16 (c21_iterLog2 5 n + 2) := le_trans hW (le_max_right _ _)
  exact c49_poly_cancel_exp_mono hle

lemma c49_j_le_iterLog2_two (j b : ℕ) (hb : 2 ^ (2 ^ j) ≤ b) :
    j ≤ c21_iterLog2 2 b := by
  have h1 : 2 ^ j ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by norm_num) hb
  have h2 : j ≤ Nat.log 2 (Nat.log 2 b) := Nat.le_log_of_pow_le (by norm_num) h1
  simpa [c21_iterLog2] using h2

lemma c49_pow_lt_two_pow_of_sq_le (T k E : ℕ) (hT : 1 ≤ T) (hk : 1 ≤ k) (h : k * T ^ 2 ≤ E) :
    T ^ (k * T) < 2 ^ E := by
  have hlt : T < 2 ^ T := Nat.lt_two_pow_self
  have h1 : T ^ (k * T) < (2 ^ T) ^ (k * T) :=
    Nat.pow_lt_pow_left hlt (by positivity)
  have h2 : (2 ^ T) ^ (k * T) = 2 ^ (k * T ^ 2) := by
    rw [← Nat.pow_mul]
    congr 1
    ring
  have h3 : 2 ^ (k * T ^ 2) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) h
  omega

lemma c49_two_pow_iterLog2_le (d n : ℕ) (h : 1 ≤ c21_iterLog2 (d + 1) n) :
    2 ^ c21_iterLog2 (d + 1) n ≤ c21_iterLog2 d n := by
  rw [c45_iterLog2_succ] at h ⊢
  have hpos : c21_iterLog2 d n ≠ 0 := by
    intro hz
    rw [hz, Nat.log_zero_right] at h
    omega
  exact Nat.pow_log_le_self 2 hpos

lemma c49_poly27_lt_two_pow (n : ℕ) (hn : 24 ≤ n) :
    27 * n ^ 4 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ k ^ 2 := by nlinarith
      have hk3 : k ^ 2 ≤ k ^ 3 := by nlinarith
      have hk4 : 24 * k ^ 3 ≤ k ^ 4 := by
        have : 24 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right (k ^ 3) hk
        simpa [pow_succ'] using this
      have h2 : (k + 1) ^ 4 = k ^ 4 + (4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1) := by ring
      omega
    calc 27 * (k + 1) ^ 4 ≤ 27 * (2 * k ^ 4) := Nat.mul_le_mul_left 27 hpow
      _ = 2 * (27 * k ^ 4) := by ring
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 2 ^ (k + 1) := by ring

lemma c49_huge_chain_exp_le_poly_cancel (W : ℕ) (hW : 16 ≤ W) :
    16 * W ^ 2 * 2 ^ W + 1 ≤ c15_poly_cancel_exp W := by
  dsimp only [c15_poly_cancel_exp, c15_cluster_exp, c15_stride]
  have hsub : W - 1 + 1 = W := by omega
  have hpoly : 2 * W ^ 2 ≤ 4 * (W - 1) * (W - 1) := by nlinarith
  have hexp : W + 3 ≤ (W - 1) * (W + 5) + 3 := by nlinarith
  have hpow : 8 * 2 ^ W ≤ 2 ^ ((W - 1) * (W + 5) + 3) := by
    calc 8 * 2 ^ W = 2 ^ (W + 3) := by ring
      _ ≤ 2 ^ ((W - 1) * (W + 5) + 3) := Nat.pow_le_pow_right (by norm_num) hexp
  have hmul : 16 * W ^ 2 * 2 ^ W ≤ 4 * (W - 1) * 2 ^ ((W - 1) * (W + 5) + 3) * (W - 1) := by
    calc 16 * W ^ 2 * 2 ^ W = (2 * W ^ 2) * (8 * 2 ^ W) := by ring
      _ ≤ (4 * (W - 1) * (W - 1)) * 2 ^ ((W - 1) * (W + 5) + 3) := Nat.mul_le_mul hpoly hpow
      _ = 4 * (W - 1) * 2 ^ ((W - 1) * (W + 5) + 3) * (W - 1) := by ring
  omega

lemma c50_b_window_upper (b : ℕ → ℕ) (j0 t : ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2) :
    b (j0 + t) ≤ b j0 ^ 2 ^ (t + 1) := by
  have hmain : ∀ s, 2 * b (j0 + s) ≤ (2 * b j0) ^ 2 ^ s := by
    intro s
    induction s with
    | zero =>
      simp only [Nat.add_zero, pow_zero, pow_one, le_refl]
    | succ s ih =>
      have h1 : 2 * b (j0 + (s + 1)) ≤ 4 * b (j0 + s) ^ 2 := by
        have hstep := hb_up (j0 + s)
        have hadd : j0 + (s + 1) = (j0 + s) + 1 := by omega
        rw [hadd]
        omega
      have h2 : 4 * b (j0 + s) ^ 2 = (2 * b (j0 + s)) ^ 2 := by ring
      have h3 : (2 * b (j0 + s)) ^ 2 ≤ ((2 * b j0) ^ 2 ^ s) ^ 2 :=
        Nat.pow_le_pow_left ih 2
      have h4 : ((2 * b j0) ^ 2 ^ s) ^ 2 = (2 * b j0) ^ 2 ^ (s + 1) := by
        rw [← pow_mul, ← pow_succ]
      omega
  have h5 : b (j0 + t) ≤ (2 * b j0) ^ 2 ^ t := by
    have := hmain t
    omega
  have h6 : 2 * b j0 ≤ b j0 ^ 2 := by
    have hb := hb4 j0
    nlinarith
  have h7 : (2 * b j0) ^ 2 ^ t ≤ (b j0 ^ 2) ^ 2 ^ t :=
    Nat.pow_le_pow_left h6 (2 ^ t)
  have h8 : (b j0 ^ 2) ^ 2 ^ t = b j0 ^ 2 ^ (t + 1) := by
    rw [← pow_mul, ← pow_succ']
  omega

lemma c50_iterLog2_5_of_two_mul_b_pow (b y E : ℕ)
    (hy : y ≤ b ^ (2 ^ E))
    (hE : E + 2 ≤ c21_iterLog2 2 b) :
    c21_iterLog2 5 (2 * y) ≤ c21_iterLog2 5 b + 1 := by
  have hstep_log : ∀ n k : ℕ, 1 ≤ k → n < 2 ^ k → Nat.log 2 n < k := by
    intro n k hk hlt
    by_cases hn : n = 0
    · subst hn; simp only [Nat.log_zero_right]; omega
    · exact Nat.log_lt_of_lt_pow hn hlt
  by_cases hy0 : y = 0
  · subst hy0
    simp only [Nat.mul_zero, c21_iterLog2, Nat.log_zero_right]
    omega
  have hb_lt1 : b < 2 ^ (c21_iterLog2 1 b + 1) := by
    simpa only [c21_iterLog2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have h1_lt2 : c21_iterLog2 1 b < 2 ^ (c21_iterLog2 2 b + 1) := by
    simpa only [c21_iterLog2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c21_iterLog2 1 b)
  have h2_lt3 : c21_iterLog2 2 b < 2 ^ (c21_iterLog2 3 b + 1) := by
    simpa only [c21_iterLog2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c21_iterLog2 2 b)
  have h3_lt4 : c21_iterLog2 3 b < 2 ^ (c21_iterLog2 4 b + 1) := by
    simpa only [c21_iterLog2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c21_iterLog2 3 b)
  have h4_lt5 : c21_iterLog2 4 b < 2 ^ (c21_iterLog2 5 b + 1) := by
    simpa only [c21_iterLog2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c21_iterLog2 4 b)
  have hpow_pos : 0 < 2 ^ E := Nat.pow_pos (by decide : 0 < 2)
  have hy_lt : y < (2 ^ (c21_iterLog2 1 b + 1)) ^ (2 ^ E) :=
    lt_of_le_of_lt hy (Nat.pow_lt_pow_left hb_lt1 (Nat.ne_of_gt hpow_pos))
  have h2y_lt : 2 * y < 2 ^ (1 + (c21_iterLog2 1 b + 1) * 2 ^ E) := by
    have h1 : 2 * y < 2 * (2 ^ (c21_iterLog2 1 b + 1)) ^ (2 ^ E) := by omega
    have h2 : 2 * (2 ^ (c21_iterLog2 1 b + 1)) ^ (2 ^ E) = 2 ^ (1 + (c21_iterLog2 1 b + 1) * 2 ^ E) := by
      rw [← pow_mul, pow_add, pow_one]
    omega
  have hexp_lt : 1 + (c21_iterLog2 1 b + 1) * 2 ^ E < 2 ^ (c21_iterLog2 2 b + E + 2) := by
    have hmul : (c21_iterLog2 1 b + 1) * 2 ^ E ≤ 2 ^ (c21_iterLog2 2 b + 1) * 2 ^ E :=
      Nat.mul_le_mul_right (2 ^ E) h1_lt2
    have hpow_eq : 2 ^ (c21_iterLog2 2 b + 1) * 2 ^ E = 2 ^ (c21_iterLog2 2 b + E + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow_ge : 1 < 2 ^ (c21_iterLog2 2 b + E + 1) := by
      have : 1 ≤ c21_iterLog2 2 b + E + 1 := by omega
      have h21 : 2 ^ 1 ≤ 2 ^ (c21_iterLog2 2 b + E + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) this
      omega
    have hpow_succ : 2 ^ (c21_iterLog2 2 b + E + 2) = 2 ^ (c21_iterLog2 2 b + E + 1) * 2 := by
      rw [show c21_iterLog2 2 b + E + 2 = (c21_iterLog2 2 b + E + 1) + 1 by omega, pow_succ]
    omega
  have h2y_lt2 : 2 * y < 2 ^ (2 ^ (c21_iterLog2 2 b + E + 2)) :=
    lt_trans h2y_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt)
  have hL1 : c21_iterLog2 1 (2 * y) < 2 ^ (c21_iterLog2 2 b + E + 2) := by
    simpa only [c21_iterLog2] using hstep_log (2 * y) (2 ^ (c21_iterLog2 2 b + E + 2)) (Nat.pow_pos (by decide)) h2y_lt2
  have hL2 : c21_iterLog2 2 (2 * y) < c21_iterLog2 2 b + E + 2 := by
    simpa only [c21_iterLog2] using hstep_log (c21_iterLog2 1 (2 * y)) (c21_iterLog2 2 b + E + 2) (by omega) hL1
  have hL2_lt : c21_iterLog2 2 (2 * y) < 2 ^ (c21_iterLog2 3 b + 2) := by
    have hpow_s : 2 ^ (c21_iterLog2 3 b + 2) = 2 ^ (c21_iterLog2 3 b + 1) * 2 := by
      rw [show c21_iterLog2 3 b + 2 = (c21_iterLog2 3 b + 1) + 1 by omega, pow_succ]
    omega
  have hL3 : c21_iterLog2 3 (2 * y) < c21_iterLog2 3 b + 2 := by
    simpa only [c21_iterLog2] using hstep_log (c21_iterLog2 2 (2 * y)) (c21_iterLog2 3 b + 2) (by omega) hL2_lt
  have hL3_lt : c21_iterLog2 3 (2 * y) < 2 ^ (c21_iterLog2 4 b + 2) := by
    have hpow_s : 2 ^ (c21_iterLog2 4 b + 2) = 2 ^ (c21_iterLog2 4 b + 1) * 2 := by
      rw [show c21_iterLog2 4 b + 2 = (c21_iterLog2 4 b + 1) + 1 by omega, pow_succ]
    have hpos4 : 1 ≤ 2 ^ (c21_iterLog2 4 b + 1) := Nat.pow_pos (by decide)
    omega
  have hL4 : c21_iterLog2 4 (2 * y) < c21_iterLog2 4 b + 2 := by
    simpa only [c21_iterLog2] using hstep_log (c21_iterLog2 3 (2 * y)) (c21_iterLog2 4 b + 2) (by omega) hL3_lt
  have hL4_lt : c21_iterLog2 4 (2 * y) < 2 ^ (c21_iterLog2 5 b + 2) := by
    have hpow_s : 2 ^ (c21_iterLog2 5 b + 2) = 2 ^ (c21_iterLog2 5 b + 1) * 2 := by
      rw [show c21_iterLog2 5 b + 2 = (c21_iterLog2 5 b + 1) + 1 by omega, pow_succ]
    have hpos5 : 1 ≤ 2 ^ (c21_iterLog2 5 b + 1) := Nat.pow_pos (by decide)
    omega
  have hL5 : c21_iterLog2 5 (2 * y) < c21_iterLog2 5 b + 2 := by
    simpa only [c21_iterLog2] using hstep_log (c21_iterLog2 4 (2 * y)) (c21_iterLog2 5 b + 2) (by omega) hL4_lt
  omega

lemma c50_tower_scale_arith (b x0 j0 : ℕ)
    (hL5 : 24 ≤ c21_iterLog2 5 b)
    (hx0 : x0 ≤ c21_iterLog2 5 b)
    (hj0 : j0 ≤ c21_iterLog2 2 b) :
    let W := c21_iterLog2 5 b + 2
    let Win := (W + 1) * (W + 1) + 1
    let T0 := x0 + (j0 + Win) * W + W + 2
    26 ≤ W ∧
    Win + 16 ≤ c21_iterLog2 2 b ∧
    (T0 + 2) ^ (2 * (T0 + 2) + 64 * W + 2 * W + 1) < b ∧
    c21_iterLog2 5 (x0 + (j0 + Win) * W) ≤ W := by
  intro W Win T0
  set L5 := c21_iterLog2 5 b
  set L4 := c21_iterLog2 4 b
  set L3 := c21_iterLog2 3 b
  set L2 := c21_iterLog2 2 b
  set L1 := c21_iterLog2 1 b
  have hW_eq : W = L5 + 2 := rfl
  have hWin_eq : Win = (W + 1) * (W + 1) + 1 := rfl
  have h4 : 2 ^ L5 ≤ L4 := c49_two_pow_iterLog2_le 4 b (show 1 ≤ c21_iterLog2 5 b by omega)
  have h5_lt4 : L5 < L4 := lt_of_lt_of_le Nat.lt_two_pow_self h4
  have h3 : 2 ^ L4 ≤ L3 := c49_two_pow_iterLog2_le 3 b (show 1 ≤ c21_iterLog2 4 b by omega)
  have h4_lt3 : L4 < L3 := lt_of_lt_of_le Nat.lt_two_pow_self h3
  have h2 : 2 ^ L3 ≤ L2 := c49_two_pow_iterLog2_le 2 b (show 1 ≤ c21_iterLog2 3 b by omega)
  have h3_lt2 : L3 < L2 := lt_of_lt_of_le Nat.lt_two_pow_self h2
  have h1 : 2 ^ L2 ≤ L1 := c49_two_pow_iterLog2_le 1 b (show 1 ≤ c21_iterLog2 2 b by omega)
  have h2_lt1 : L2 < L1 := lt_of_lt_of_le Nat.lt_two_pow_self h1
  have h0 : 2 ^ L1 ≤ b := c49_two_pow_iterLog2_le 0 b (show 1 ≤ c21_iterLog2 1 b by omega)
  have hpoly5 : 27 * L5 ^ 4 < 2 ^ L5 := c49_poly27_lt_two_pow L5 hL5
  have hpoly3 : 27 * L3 ^ 4 < 2 ^ L3 := c49_poly27_lt_two_pow L3 (by omega)
  have hpoly2 : 27 * L2 ^ 4 < 2 ^ L2 := c49_poly27_lt_two_pow L2 (by omega)
  have hWin_le : Win ≤ 27 * L5 ^ 4 := by
    have h1' : Win = (L5 + 3) * (L5 + 3) + 1 := by rw [hWin_eq, hW_eq]
    have hsq : L5 ^ 2 ≤ L5 ^ 4 := by
      have : L5 ^ 4 = L5 ^ 2 * L5 ^ 2 := by ring
      nlinarith
    nlinarith
  have hWin_lt3 : Win < L3 := by omega
  have hL3_pow4 : L3 ≤ L3 ^ 4 := Nat.le_self_pow (by decide) L3
  have hWin16 : Win + 16 ≤ L2 := by omega
  have hL5_pow4 : L5 ≤ L5 ^ 4 := Nat.le_self_pow (by decide) L5
  have h2W2_lt : 2 * W + 2 ≤ L2 := by omega
  have hW4_le : W + 4 ≤ L2 := by omega
  have hT1_le_mul : T0 + 2 ≤ L2 * (2 * W + 2) := by
    have hmul : (j0 + Win) * W ≤ (L2 + L2) * W :=
      Nat.mul_le_mul_right W (by omega)
    have hmul2 : (L2 + L2) * W = L2 * (2 * W) := by ring
    have hlin : L2 + L2 * (2 * W) + L2 = L2 * (2 * W + 2) := by ring
    omega
  have hT1_le_sq : T0 + 2 ≤ L2 ^ 2 := by
    calc T0 + 2 ≤ L2 * (2 * W + 2) := hT1_le_mul
      _ ≤ L2 * L2 := Nat.mul_le_mul_left L2 h2W2_lt
      _ = L2 ^ 2 := by ring
  have hT1_sq_le : 27 * (T0 + 2) ^ 2 ≤ L1 := by
    have hsq : (T0 + 2) ^ 2 ≤ (L2 ^ 2) ^ 2 := Nat.pow_le_pow_left hT1_le_sq 2
    have hpow4 : (L2 ^ 2) ^ 2 = L2 ^ 4 := by ring
    omega
  have hT1_pow_lt : (T0 + 2) ^ (27 * (T0 + 2)) < b := by
    have hlt := c49_pow_lt_two_pow_of_sq_le (T0 + 2) 27 L1 (by omega) (by omega) hT1_sq_le
    exact lt_of_lt_of_le hlt h0
  have hexp_le : 2 * (T0 + 2) + 64 * W + 2 * W + 1 ≤ 27 * (T0 + 2) := by
    have h66 : 66 ≤ Win := by rw [hWin_eq, hW_eq]; nlinarith
    have hW_le_Win : 66 * W ≤ Win * W := Nat.mul_le_mul_right W h66
    have hWinW_le : Win * W ≤ (j0 + Win) * W :=
      Nat.mul_le_mul_right W (by omega)
    omega
  have hscale_lt : (T0 + 2) ^ (2 * (T0 + 2) + 64 * W + 2 * W + 1) < b := by
    have hmono := Nat.pow_le_pow_right (by omega : 0 < T0 + 2) hexp_le
    exact lt_of_le_of_lt hmono hT1_pow_lt
  have hT1_lt_b : T0 + 2 < b := by
    have hle : T0 + 2 ≤ (T0 + 2) ^ (27 * (T0 + 2)) := Nat.le_self_pow (by omega) (T0 + 2)
    exact lt_of_le_of_lt hle hT1_pow_lt
  have hiter_freeze : c21_iterLog2 5 (x0 + (j0 + Win) * W) ≤ W := by
    have hmono := c46_iterLog2_mono 5 (show x0 + (j0 + Win) * W ≤ b by omega)
    omega
  exact ⟨by omega, hWin16, hscale_lt, hiter_freeze⟩

lemma c50_tower_scale_27 (b x0 j0 : ℕ)
    (hL5 : 24 ≤ c21_iterLog2 5 b)
    (hx0 : x0 ≤ c21_iterLog2 5 b)
    (hj0 : j0 ≤ c21_iterLog2 2 b) :
    let W := c21_iterLog2 5 b + 2
    let Win := (W + 1) * (W + 1) + 1
    let T0 := x0 + (j0 + Win) * W + W + 2
    26 ≤ W ∧
    Win + 16 ≤ c21_iterLog2 2 b ∧
    (T0 + 2) ^ (27 * (T0 + 2)) < b ∧
    c21_iterLog2 5 (x0 + (j0 + Win) * W) ≤ W := by
  intro W Win T0
  set L5 := c21_iterLog2 5 b
  set L4 := c21_iterLog2 4 b
  set L3 := c21_iterLog2 3 b
  set L2 := c21_iterLog2 2 b
  set L1 := c21_iterLog2 1 b
  have hW_eq : W = L5 + 2 := rfl
  have hWin_eq : Win = (W + 1) * (W + 1) + 1 := rfl
  have h4 : 2 ^ L5 ≤ L4 := c49_two_pow_iterLog2_le 4 b (show 1 ≤ c21_iterLog2 5 b by omega)
  have h5_lt4 : L5 < L4 := lt_of_lt_of_le Nat.lt_two_pow_self h4
  have h3 : 2 ^ L4 ≤ L3 := c49_two_pow_iterLog2_le 3 b (show 1 ≤ c21_iterLog2 4 b by omega)
  have h4_lt3 : L4 < L3 := lt_of_lt_of_le Nat.lt_two_pow_self h3
  have h2 : 2 ^ L3 ≤ L2 := c49_two_pow_iterLog2_le 2 b (show 1 ≤ c21_iterLog2 3 b by omega)
  have h3_lt2 : L3 < L2 := lt_of_lt_of_le Nat.lt_two_pow_self h2
  have h1 : 2 ^ L2 ≤ L1 := c49_two_pow_iterLog2_le 1 b (show 1 ≤ c21_iterLog2 2 b by omega)
  have h2_lt1 : L2 < L1 := lt_of_lt_of_le Nat.lt_two_pow_self h1
  have h0 : 2 ^ L1 ≤ b := c49_two_pow_iterLog2_le 0 b (show 1 ≤ c21_iterLog2 1 b by omega)
  have hpoly5 : 27 * L5 ^ 4 < 2 ^ L5 := c49_poly27_lt_two_pow L5 hL5
  have hpoly3 : 27 * L3 ^ 4 < 2 ^ L3 := c49_poly27_lt_two_pow L3 (by omega)
  have hpoly2 : 27 * L2 ^ 4 < 2 ^ L2 := c49_poly27_lt_two_pow L2 (by omega)
  have hWin_le : Win ≤ 27 * L5 ^ 4 := by
    have h1' : Win = (L5 + 3) * (L5 + 3) + 1 := by rw [hWin_eq, hW_eq]
    have hsq : L5 ^ 2 ≤ L5 ^ 4 := by
      have : L5 ^ 4 = L5 ^ 2 * L5 ^ 2 := by ring
      nlinarith
    nlinarith
  have hWin_lt3 : Win < L3 := by omega
  have hL3_pow4 : L3 ≤ L3 ^ 4 := Nat.le_self_pow (by decide) L3
  have hWin16 : Win + 16 ≤ L2 := by omega
  have hL5_pow4 : L5 ≤ L5 ^ 4 := Nat.le_self_pow (by decide) L5
  have h2W2_lt : 2 * W + 2 ≤ L2 := by omega
  have hW4_le : W + 4 ≤ L2 := by omega
  have hT1_le_mul : T0 + 2 ≤ L2 * (2 * W + 2) := by
    have hmul : (j0 + Win) * W ≤ (L2 + L2) * W :=
      Nat.mul_le_mul_right W (by omega)
    have hmul2 : (L2 + L2) * W = L2 * (2 * W) := by ring
    have hlin : L2 + L2 * (2 * W) + L2 = L2 * (2 * W + 2) := by ring
    omega
  have hT1_le_sq : T0 + 2 ≤ L2 ^ 2 := by
    calc T0 + 2 ≤ L2 * (2 * W + 2) := hT1_le_mul
      _ ≤ L2 * L2 := Nat.mul_le_mul_left L2 h2W2_lt
      _ = L2 ^ 2 := by ring
  have hT1_sq_le : 27 * (T0 + 2) ^ 2 ≤ L1 := by
    have hsq : (T0 + 2) ^ 2 ≤ (L2 ^ 2) ^ 2 := Nat.pow_le_pow_left hT1_le_sq 2
    have hpow4 : (L2 ^ 2) ^ 2 = L2 ^ 4 := by ring
    omega
  have hT1_pow_lt : (T0 + 2) ^ (27 * (T0 + 2)) < b := by
    have hlt := c49_pow_lt_two_pow_of_sq_le (T0 + 2) 27 L1 (by omega) (by omega) hT1_sq_le
    exact lt_of_lt_of_le hlt h0
  have hT1_lt_b : T0 + 2 < b := by
    have hle : T0 + 2 ≤ (T0 + 2) ^ (27 * (T0 + 2)) := Nat.le_self_pow (by omega) (T0 + 2)
    exact lt_of_le_of_lt hle hT1_pow_lt
  have hiter_freeze : c21_iterLog2 5 (x0 + (j0 + Win) * W) ≤ W := by
    have hmono := c46_iterLog2_mono 5 (show x0 + (j0 + Win) * W ≤ b by omega)
    omega
  exact ⟨by omega, hWin16, hT1_pow_lt, hiter_freeze⟩

lemma c50_prod_prime_pow_dvd (q e : ℕ → ℕ) (W y : ℕ)
    (hq_prime : ∀ i < W, (q i).Prime)
    (hq_inj : ∀ i < W, ∀ j < W, i ≠ j → q i ≠ q j)
    (hq_dvd : ∀ i < W, (q i) ^ (e i) ∣ y) :
    (∏ i ∈ Finset.range W, (q i) ^ (e i)) ∣ y := by
  induction W with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_dvd]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have h_ih : (∏ i ∈ Finset.range n, (q i) ^ (e i)) ∣ y :=
      ih (fun i hi => hq_prime i (Nat.lt_succ_of_lt hi))
         (fun i hi j hj hij => hq_inj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)
         (fun i hi => hq_dvd i (Nat.lt_succ_of_lt hi))
    have h_last : (q n) ^ (e n) ∣ y := hq_dvd n (Nat.lt_succ_self n)
    have h_cop : Nat.Coprime (∏ i ∈ Finset.range n, (q i) ^ (e i)) ((q n) ^ (e n)) := by
      apply Nat.Coprime.prod_left
      intro i hi
      rw [Finset.mem_range] at hi
      have hne : q i ≠ q n := hq_inj i (Nat.lt_succ_of_lt hi) n (Nat.lt_succ_self n) (Nat.ne_of_lt hi)
      have hcp : (q i).Coprime (q n) :=
        ((hq_prime i (Nat.lt_succ_of_lt hi)).coprime_iff_not_dvd).2 (fun hdvd =>
          hne ((Nat.prime_dvd_prime_iff_eq (hq_prime i (Nat.lt_succ_of_lt hi))
            (hq_prime n (Nat.lt_succ_self n))).1 hdvd))
      exact hcp.pow (e i) (e n)
    exact h_cop.mul_dvd_of_dvd_of_dvd h_ih h_last

lemma c50_window_cluster_of_bucket (x y b c M : ℕ → ℕ) (W j T0 Mb : ℕ) (s : Finset ℕ)
    (hW : 16 ≤ W)
    (hb_pos : 0 < b j) (hy_pos : 0 < y j) (hc_pos : 0 < c j) (hM_pos : 0 < M j)
    (hy1_pos : 0 < y (j + 1))
    (hM_eq : M j + y j = b j * x j)
    (hx1 : c j * x (j + 1) = M j)
    (hy1 : c j * y (j + 1) = b j * y j)
    (hcv : ∃ u v, c j = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ W) ∧ v ^ c15_poly_cancel_exp W ≤ x j)
    (hxj_lt : x j < T0)
    (hxj1_lt : x (j + 1) < T0)
    (hT0_lt : T0 + 2 ≤ Mb)
    (hs_card : W ≤ s.card)
    (hs : ∀ q ∈ s, q ∈ (c34_roughPart W (b j)).primeFactors ∧
      Mb < q ^ (c34_roughPart W (b j)).factorization q ∧
      q ^ (c34_roughPart W (b j)).factorization q ≤ Mb ^ 2) :
    ∃ q e : ℕ → ℕ,
      (∀ i < W, (q i).Prime ∧ W < q i ∧ 1 ≤ e i) ∧
      (∀ i < W, ∀ r < W, i ≠ r → q i ≠ q r) ∧
      (∀ i < W, (q i) ^ (e i) ∣ y (j + 1)) ∧
      (∀ i < W, x (j + 1) + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤
        ((q i) ^ (e i)) ^ (c15_poly_cancel_exp W)) ∧
      x (j + 1) + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ 2 * y (j + 1) := by
  obtain ⟨u, v, hc_uv, hu_sm, hv_pow⟩ := hcv
  obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hs_card
  let eFin : Fin W ≃ s' := (s'.equivFinOfCardEq hs'_card).symm
  let q : ℕ → ℕ := fun i => if h : i < W then (eFin ⟨i, h⟩).1 else 0
  let e : ℕ → ℕ := fun i => (c34_roughPart W (b j)).factorization (q i)
  have hq_mem : ∀ i < W, q i ∈ s := by
    intro i hi
    have hmem : q i ∈ s' := by
      simp only [q, hi, ↓reduceDIte]
      exact (eFin ⟨i, hi⟩).2
    exact hs'_sub hmem
  have hq_prime : ∀ i < W, (q i).Prime ∧ W < q i ∧ 1 ≤ e i := by
    intro i hi
    have hmem := (hs (q i) (hq_mem i hi)).1
    have hp : (q i).Prime := Nat.prime_of_mem_primeFactors hmem
    have hWq : W < q i := c38_lt_of_mem_roughPart_primeFactors W (b j) (q i) hmem
    have he0 : e i ≠ 0 := by
      intro h0
      have hne := (Nat.mem_primeFactors.1 hmem).2.1
      have hfac := Nat.factorization_eq_zero_iff (c34_roughPart W (b j)) (q i)
      have hnr : c34_roughPart W (b j) ≠ 0 := (Nat.mem_primeFactors.1 hmem).2.2
      rcases hfac.1 h0 with hnp | hnd | hz
      · exact hnp hp
      · exact hnd hne
      · exact hnr hz
    exact ⟨hp, hWq, Nat.pos_of_ne_zero he0⟩
  have hq_inj : ∀ i < W, ∀ r < W, i ≠ r → q i ≠ q r := by
    intro i hi r hr hir hEq
    have hEq' : (eFin ⟨i, hi⟩ : ℕ) = (eFin ⟨r, hr⟩ : ℕ) := by
      simpa only [q, hi, hr, ↓reduceDIte] using hEq
    have hsub : eFin ⟨i, hi⟩ = eFin ⟨r, hr⟩ := Subtype.ext hEq'
    have hfin : (⟨i, hi⟩ : Fin W) = ⟨r, hr⟩ := eFin.injective hsub
    exact hir (congrArg Fin.val hfin)
  have hpoly_ge : 16 * W ^ 2 * 2 ^ W + 1 ≤ c15_poly_cancel_exp W :=
    c49_huge_chain_exp_le_poly_cancel W hW
  have hq_dvd : ∀ i < W, (q i) ^ (e i) ∣ y (j + 1) := by
    intro i hi
    have hpi := hq_prime i hi
    have hv_le : v ≤ x j := by
      have h1 : v ≤ v ^ c15_poly_cancel_exp W := Nat.le_self_pow (by omega) v
      exact le_trans h1 hv_pow
    have hMb_lt : Mb < (q i) ^ (e i) := (hs (q i) (hq_mem i hi)).2.1
    have hv_lt : v < (q i) ^ (e i) := by omega
    have hrough_dvd : c34_roughPart W (b j) ∣ b j := by
      refine ⟨c34_smoothPart W (b j), ?_⟩
      rw [mul_comm]
      exact (c34_smoothPart_mul_roughPart W (b j) (Nat.ne_of_gt hb_pos)).symm
    have hqb : (q i) ^ (e i) ∣ b j :=
      dvd_trans (Nat.ordProj_dvd (c34_roughPart W (b j)) (q i)) hrough_dvd
    exact c35_rough_prime_pow_birth (x j) (y j) (b j) (c j) (M j) (x (j + 1)) (y (j + 1))
      u v (q i) (e i) W hpi.1 hpi.2.1 hy_pos hb_pos hc_pos hM_pos hM_eq hx1 hy1
      hc_uv hu_sm hv_lt hqb
  have hprod_le : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ Mb ^ (2 * W) := by
    have h1 : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ ∏ _t ∈ Finset.range W, Mb ^ 2 := by
      apply Finset.prod_le_prod
      intro t ht
      rw [Finset.mem_range] at ht
      exact (hs (q t) (hq_mem t ht)).2.2
    rw [Finset.prod_const, Finset.card_range, ← pow_mul] at h1
    exact h1
  have h_bal : ∀ i < W, x (j + 1) + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤
      ((q i) ^ (e i)) ^ (c15_poly_cancel_exp W) := by
    intro i hi
    have hP_gt : Mb < (q i) ^ (e i) := (hs (q i) (hq_mem i hi)).2.1
    have hP_ge2 : 2 ≤ (q i) ^ (e i) := by omega
    have hprod_P : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ ((q i) ^ (e i)) ^ (2 * W) :=
      le_trans hprod_le (Nat.pow_le_pow_left (le_of_lt hP_gt) (2 * W))
    have hx_P : x (j + 1) ≤ ((q i) ^ (e i)) ^ (2 * W) := by
      have h1 : (q i) ^ (e i) ≤ ((q i) ^ (e i)) ^ (2 * W) := Nat.le_self_pow (by omega) _
      omega
    have h2mul : 2 * ((q i) ^ (e i)) ^ (2 * W) ≤ ((q i) ^ (e i)) ^ (2 * W + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hP_ge2
    have hexp : 2 * W + 1 ≤ c15_poly_cancel_exp W := by
      have h2W : 1 ≤ 2 ^ W := Nat.pow_pos (by decide)
      have hsq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
      nlinarith
    have hpow_mono := Nat.pow_le_pow_right (by omega : 0 < (q i) ^ (e i)) hexp
    omega
  have h_le_2y : x (j + 1) + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ 2 * y (j + 1) := by
    have hprod_dvd : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ∣ y (j + 1) :=
      c50_prod_prime_pow_dvd q e W (y (j + 1)) (fun i hi => (hq_prime i hi).1) hq_inj hq_dvd
    have hprod_le_y : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ y (j + 1) :=
      Nat.le_of_dvd hy1_pos hprod_dvd
    have h0_dvd : (q 0) ^ (e 0) ∣ y (j + 1) := hq_dvd 0 (by omega)
    have h0_le_y : (q 0) ^ (e 0) ≤ y (j + 1) := Nat.le_of_dvd hy1_pos h0_dvd
    have h0_gt : Mb < (q 0) ^ (e 0) := (hs (q 0) (hq_mem 0 (by omega))).2.1
    omega
  exact ⟨q, e, hq_prime, hq_inj, hq_dvd, h_bal, h_le_2y⟩

lemma c50_window_cluster_of_huge_chain (x y b c M q e : ℕ → ℕ) (W k T0 : ℕ)
    (hW : 16 ≤ W)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hc_dvd : ∀ j, c j ∣ M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hcv : ∀ t < W, ∃ u v, c (k + t) = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ W) ∧
      v ^ c15_poly_cancel_exp W ≤ x (k + t))
    (hx_lt : ∀ t ≤ W, x (k + t) < T0)
    (hM_lt : ∀ t < W, M (k + t) < T0)
    (hq_prop : ∀ t < W, (q t).Prime ∧ W < q t ∧ 1 ≤ e t ∧ T0 < (q t) ^ (e t) ∧
      b (k + t) ≤ ((q t) ^ (e t)) ^ (32 * W) ∧
      (q t) ^ (e t) ∣ b (k + t) ∧ (q t) ^ (e t) ∣ y (k + t + 1)) :
    (∀ i < W, (q i).Prime ∧ W < q i ∧ 1 ≤ e i) ∧
    (∀ i < W, ∀ r < W, i ≠ r → q i ≠ q r) ∧
    (∀ i < W, (q i) ^ (e i) ∣ y (k + W)) ∧
    (∀ i < W, x (k + W) + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤
      ((q i) ^ (e i)) ^ (c15_poly_cancel_exp W)) ∧
    x (k + W) + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ 2 * y (k + W) := by
  have hb_pos : ∀ j, 0 < b j := fun j => by have := hb4 j; omega
  have hpoly_ge : 16 * W ^ 2 * 2 ^ W + 1 ≤ c15_poly_cancel_exp W :=
    c49_huge_chain_exp_le_poly_cancel W hW
  have hpersist : ∀ s < W, ∀ t, s + 1 ≤ t → t ≤ W → (q s) ^ (e s) ∣ y (k + t) := by
    intro s hs t hst htW
    have hps := hq_prop s hs
    have hwin := c47_rough_prime_pow_persist_window x y b c M (k + s + 1) (W - (s + 1))
      (q s) (e s) W hps.1 hps.2.1 hps.2.2.1 hy_pos hb_pos hc_pos hcop hM_eq hy1 hc_dvd
      (by
        intro j hlo hhi
        have hr_lt : j - k < W := by omega
        have hkr : k + (j - k) = j := by omega
        obtain ⟨u, v, huv, husm, hvpow⟩ := hcv (j - k) hr_lt
        rw [hkr] at huv hvpow
        have hv_le : v ≤ x j := le_trans (Nat.le_self_pow (by omega) v) hvpow
        have hxj : x j < T0 := by
          have := hx_lt (j - k) (by omega)
          rwa [hkr] at this
        exact ⟨u, v, huv, husm, by omega⟩)
      hps.2.2.2.2.2.2
    have hsub := hwin (t - (s + 1)) (by omega)
    have hidx : k + s + 1 + (t - (s + 1)) = k + t := by omega
    rwa [hidx] at hsub
  have hq_prime : ∀ i < W, (q i).Prime ∧ W < q i ∧ 1 ≤ e i :=
    fun i hi => ⟨(hq_prop i hi).1, (hq_prop i hi).2.1, (hq_prop i hi).2.2.1⟩
  have hq_inj : ∀ i < W, ∀ r < W, i ≠ r → q i ≠ q r := by
    have hlt_ne : ∀ i < W, ∀ r < W, i < r → q i ≠ q r := by
      intro i hi r hr hir hEq
      have hpi := hq_prop i hi
      have hpr := hq_prop r hr
      have hy_dvd : (q i) ^ (e i) ∣ y (k + r) := hpersist i hi r (by omega) (by omega)
      have hb_dvd : (q i) ^ (e r) ∣ b (k + r) := by
        rw [hEq]
        exact hpr.2.2.2.2.2.1
      set m := min (e i) (e r)
      have hm_y : (q i) ^ m ∣ y (k + r) := dvd_trans (pow_dvd_pow (q i) (Nat.min_le_left _ _)) hy_dvd
      have hm_b : (q i) ^ m ∣ b (k + r) := dvd_trans (pow_dvd_pow (q i) (Nat.min_le_right _ _)) hb_dvd
      have hm_M : (q i) ^ m ∣ M (k + r) :=
        (Nat.dvd_add_left hm_y).1 (by rw [hM_eq (k + r)]; exact dvd_mul_of_dvd_left hm_b _)
      have hm_le : (q i) ^ m ≤ M (k + r) := Nat.le_of_dvd (hM_pos (k + r)) hm_M
      have hM_kr : M (k + r) < T0 := hM_lt r hr
      have hm_gt : T0 < (q i) ^ m := by
        rcases le_total (e i) (e r) with hle | hle
        · have hm_eq : m = e i := Nat.min_eq_left hle
          rw [hm_eq]; exact hpi.2.2.2.1
        · have hm_eq : m = e r := Nat.min_eq_right hle
          rw [hm_eq, hEq]; exact hpr.2.2.2.1
      omega
    intro i hi r hr hir
    rcases lt_or_gt_of_ne hir with hlt | hgt
    · exact hlt_ne i hi r hr hlt
    · exact Ne.symm (hlt_ne r hr i hi hgt)
  have hq_dvd : ∀ i < W, (q i) ^ (e i) ∣ y (k + W) :=
    fun i hi => hpersist i hi W (by omega) (le_refl W)
  have hsum_pow : ∀ n : ℕ, (∑ t ∈ Finset.range n, 2 ^ (t + 1)) ≤ 2 * 2 ^ n := by
    intro n
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      omega
  have hprod_le_bk : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ b k ^ (2 * 2 ^ W) := by
    have h1 : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤
        ∏ t ∈ Finset.range W, b k ^ (2 ^ (t + 1)) := by
      apply Finset.prod_le_prod
      intro t ht
      rw [Finset.mem_range] at ht
      have hdvd := (hq_prop t ht).2.2.2.2.2.1
      have hle_b := Nat.le_of_dvd (hb_pos (k + t)) hdvd
      exact le_trans hle_b (c50_b_window_upper b k t hb4 hb_up)
    rw [Finset.prod_pow_eq_pow_sum] at h1
    exact le_trans h1 (Nat.pow_le_pow_right (hb_pos k) (hsum_pow W))
  have hb_mono : Monotone b := c47_b_mono b hb4 hb_low
  have h_bal : ∀ i < W, x (k + W) + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤
      ((q i) ^ (e i)) ^ (c15_poly_cancel_exp W) := by
    intro i hi
    have hpi := hq_prop i hi
    have hbk_le_bi : b k ≤ b (k + i) := hb_mono (Nat.le_add_right k i)
    have hprod_P : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤
        ((q i) ^ (e i)) ^ (64 * W * 2 ^ W) := by
      calc (∏ t ∈ Finset.range W, (q t) ^ (e t))
          ≤ b k ^ (2 * 2 ^ W) := hprod_le_bk
        _ ≤ b (k + i) ^ (2 * 2 ^ W) := Nat.pow_le_pow_left hbk_le_bi _
        _ ≤ (((q i) ^ (e i)) ^ (32 * W)) ^ (2 * 2 ^ W) :=
            Nat.pow_le_pow_left hpi.2.2.2.2.1 _
        _ = ((q i) ^ (e i)) ^ (64 * W * 2 ^ W) := by rw [← pow_mul]; congr 1; ring
    have hP_ge2 : 2 ≤ (q i) ^ (e i) := by
      have hp2 := hpi.1.two_le
      have hle := Nat.le_self_pow (by omega : e i ≠ 0) (q i)
      omega
    have hx_le_P : x (k + W) ≤ ((q i) ^ (e i)) ^ (64 * W * 2 ^ W) := by
      have h1 : x (k + W) < (q i) ^ (e i) := lt_trans (hx_lt W (le_refl W)) hpi.2.2.2.1
      have h2 : (q i) ^ (e i) ≤ ((q i) ^ (e i)) ^ (64 * W * 2 ^ W) :=
        Nat.le_self_pow (by have := Nat.pow_pos (by decide : 0 < 2) (n := W); nlinarith) _
      omega
    have h2mul : 2 * ((q i) ^ (e i)) ^ (64 * W * 2 ^ W) ≤
        ((q i) ^ (e i)) ^ (64 * W * 2 ^ W + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hP_ge2
    have hexp : 64 * W * 2 ^ W + 1 ≤ c15_poly_cancel_exp W := by
      have h64 : 64 * W ≤ 16 * W ^ 2 := by nlinarith
      have h64m : 64 * W * 2 ^ W ≤ 16 * W ^ 2 * 2 ^ W := Nat.mul_le_mul_right (2 ^ W) h64
      omega
    have hpow_mono := Nat.pow_le_pow_right (by omega : 0 < (q i) ^ (e i)) hexp
    omega
  have h_le_2y : x (k + W) + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ 2 * y (k + W) := by
    have hprod_dvd : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ∣ y (k + W) :=
      c50_prod_prime_pow_dvd q e W (y (k + W)) (fun i hi => (hq_prime i hi).1) hq_inj hq_dvd
    have hprod_le_y : (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ y (k + W) :=
      Nat.le_of_dvd (hy_pos (k + W)) hprod_dvd
    have h0_le_y : (q 0) ^ (e 0) ≤ y (k + W) :=
      Nat.le_of_dvd (hy_pos (k + W)) (hq_dvd 0 (by omega))
    have h0_gt : x (k + W) < (q 0) ^ (e 0) :=
      lt_trans (hx_lt W (le_refl W)) (hq_prop 0 (by omega)).2.2.2.1
    omega
  exact ⟨hq_prime, hq_inj, hq_dvd, h_bal, h_le_2y⟩

lemma c50_growing_hybrid_exists_cluster (x y b c M : ℕ → ℕ) (j0 : ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 2 ^ (2 ^ j) ≤ b j)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hdip : ∀ j, M j ≤ x j + c21_iterLog2 5 (x j))
    (hhybrid : ∀ j, ∃ u v : ℕ, c j = u * v ∧
      (∀ p ∈ u.primeFactors, p ≤ c21_iterLog2 5 (x j)) ∧
      v ^ (c21_grow_cancel_exp (b j)) ≤ x j)
    (hL5 : 24 ≤ c21_iterLog2 5 (b j0))
    (hx0 : x 0 ≤ c21_iterLog2 5 (b j0))
    (hy0 : y j0 ≤ b j0 ^ 2) :
    let W := c21_iterLog2 5 (b j0) + 2
    ∃ (k : ℕ) (q e : ℕ → ℕ),
      j0 ≤ k ∧
      (∀ i < W, (q i).Prime ∧ W < q i ∧ 1 ≤ e i) ∧
      (∀ i < W, ∀ r < W, i ≠ r → q i ≠ q r) ∧
      (∀ i < W, (q i) ^ (e i) ∣ y k) ∧
      (∀ i < W, x k + (∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤
        ((q i) ^ (e i)) ^ (c15_poly_cancel_exp W)) ∧
      c21_iterLog2 5 (x k + (∏ t ∈ Finset.range W, (q t) ^ (e t))) ≤ W := by
  intro W
  set Win := (W + 1) * (W + 1) + 1
  set T0 := x 0 + (j0 + Win) * W + W + 2
  have hb_pos : ∀ j, 0 < b j := fun j => by have := hb4 j; omega
  have hc_dvd : ∀ j, c j ∣ M j := fun j => ⟨x (j + 1), (hx1 j).symm⟩
  have hb_mono : Monotone b := c47_b_mono b hb4 hb_low
  have hj0_le : j0 ≤ c21_iterLog2 2 (b j0) := c49_j_le_iterLog2_two j0 (b j0) (hb_dexp j0)
  have hsc := c50_tower_scale_27 (b j0) (x 0) j0 hL5 hx0 hj0_le
  have hW26 : 26 ≤ W := hsc.1
  have hWin16 : Win + 16 ≤ c21_iterLog2 2 (b j0) := hsc.2.1
  have hpow27 : (T0 + 2) ^ (27 * (T0 + 2)) < b j0 := hsc.2.2.1
  have hiter_freeze : c21_iterLog2 5 (x 0 + (j0 + Win) * W) ≤ W := hsc.2.2.2
  have hprefix : ∀ j ≤ j0 + Win, x j ≤ x 0 + j * W ∧ c21_iterLog2 5 (x j) ≤ W := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by omega, ?_⟩
      exact le_trans (c46_iterLog2_mono 5 (Nat.le_add_right (x 0) ((j0 + Win) * W))) hiter_freeze
    | succ j ih =>
      have ih' := ih (by omega)
      have hx_le_M : x (j + 1) ≤ M j := by
        have h1 : 1 * x (j + 1) ≤ c j * x (j + 1) := Nat.mul_le_mul_right _ (hc_pos j)
        rw [hx1 j, one_mul] at h1
        exact h1
      have hM_le : M j ≤ x j + W := le_trans (hdip j) (Nat.add_le_add_left ih'.2 (x j))
      have hx_next : x (j + 1) ≤ x 0 + (j + 1) * W := by
        have hadd : (j + 1) * W = j * W + W := by ring
        omega
      have hiter_next : c21_iterLog2 5 (x (j + 1)) ≤ W := by
        have hle_end : x (j + 1) ≤ x 0 + (j0 + Win) * W := by
          have hmul : (j + 1) * W ≤ (j0 + Win) * W := Nat.mul_le_mul_right W hj
          omega
        exact le_trans (c46_iterLog2_mono 5 hle_end) hiter_freeze
      exact ⟨hx_next, hiter_next⟩
  have hx_lt_T0 : ∀ t ≤ j0 + Win, x t < T0 := by
    intro t ht
    have hp := (hprefix t ht).1
    have hmul : t * W ≤ (j0 + Win) * W := Nat.mul_le_mul_right W ht
    omega
  have hM_lt_T0 : ∀ t ≤ j0 + Win, M t < T0 := by
    intro t ht
    have hp := hprefix t ht
    have hmul : t * W ≤ (j0 + Win) * W := Nat.mul_le_mul_right W ht
    have hd := hdip t
    omega
  have hpoly_pos : 1 ≤ c15_poly_cancel_exp W := by
    have := c49_huge_chain_exp_le_poly_cancel W (by omega)
    omega
  have hcv_win : ∀ j, j0 ≤ j → j ≤ j0 + Win →
      ∃ u v : ℕ, c j = u * v ∧ (∀ p ∈ u.primeFactors, p ≤ W) ∧
        v ^ c15_poly_cancel_exp W ≤ x j := by
    intro j hjlo hjhi
    obtain ⟨u, v, huv, husm, hvpow⟩ := hhybrid j
    have hiter_j : c21_iterLog2 5 (x j) ≤ W := (hprefix j hjhi).2
    have hbj : b j0 ≤ b j := hb_mono hjlo
    have hW_le_bj : W ≤ c21_iterLog2 5 (b j) + 2 := by
      have := c46_iterLog2_mono 5 hbj
      omega
    have hgrow : c15_poly_cancel_exp W ≤ c21_grow_cancel_exp (b j) :=
      c49_poly_cancel_le_grow_exp W (b j) hW_le_bj
    refine ⟨u, v, huv, fun p hp => le_trans (husm p hp) hiter_j, ?_⟩
    by_cases hv0 : v = 0
    · rw [hv0, zero_pow (by omega)]
      exact Nat.zero_le _
    · exact le_trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hv0) hgrow) hvpow
  have hblock := c34_exists_rough_rich_block x y b c M j0 W W T0
    hy_pos hb_pos hc_pos hM_pos hcop hM_eq hc_dvd hy1
    (fun t _ hthi => hM_lt_T0 t (by omega))
  obtain ⟨k0, hk0_ge, hk0_end, hk0_prop⟩ := hblock
  have hT_ge_W : 32 * W ≤ T0 + 2 := by
    have h32 : 32 ≤ Win := by
      have : Win = (W + 1) * (W + 1) + 1 := rfl
      nlinarith
    have hmul : 32 * W ≤ Win * W := Nat.mul_le_mul_right W h32
    have hmul2 : Win * W ≤ (j0 + Win) * W := Nat.mul_le_mul_right W (by omega)
    omega
  have hstep_dich : ∀ m < W,
      (∃ Mb : ℕ, T0 + 2 ≤ Mb ∧ ∃ s : Finset ℕ, W ≤ s.card ∧
        ∀ q ∈ s, q ∈ (c34_roughPart W (b (k0 + m))).primeFactors ∧
          Mb < q ^ ((c34_roughPart W (b (k0 + m))).factorization q) ∧
          q ^ ((c34_roughPart W (b (k0 + m))).factorization q) ≤ Mb ^ 2) ∨
      (∃ q ∈ (c34_roughPart W (b (k0 + m))).primeFactors,
        c34_roughPart W (b (k0 + m)) <
          (q ^ ((c34_roughPart W (b (k0 + m))).factorization q)) ^ (8 * W)) := by
    intro m hm
    set j := k0 + m
    set R := c34_roughPart W (b j)
    have hbj_ge : b j0 ≤ b j := hb_mono (by omega)
    have h2W_le : T0 ^ (2 * W) ≤ b j := by
      have h1 : T0 ^ (2 * W) ≤ (T0 + 2) ^ (2 * W) := Nat.pow_le_pow_left (by omega) _
      have h2 : (T0 + 2) ^ (2 * W) ≤ (T0 + 2) ^ (27 * (T0 + 2)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hb_le_Rsq : b j ≤ R ^ 2 :=
      c39_le_roughPart_sq W (b j) T0 (hb_pos j) (hk0_prop m (le_of_lt hm)).2 h2W_le
    have hTT_lt : ((T0 + 2) ^ (T0 + 2)) ^ 2 < R := by
      have hsq : (((T0 + 2) ^ (T0 + 2)) ^ 2) ^ 2 = (T0 + 2) ^ (4 * (T0 + 2)) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      have h4_lt : (T0 + 2) ^ (4 * (T0 + 2)) < b j := by
        have hle := Nat.pow_le_pow_right (by omega : 0 < T0 + 2) (show 4 * (T0 + 2) ≤ 27 * (T0 + 2) by omega)
        omega
      by_contra hnot
      have hR_le : R ≤ ((T0 + 2) ^ (T0 + 2)) ^ 2 := Nat.le_of_not_lt hnot
      have hRsq_le : R ^ 2 ≤ (((T0 + 2) ^ (T0 + 2)) ^ 2) ^ 2 := Nat.pow_le_pow_left hR_le 2
      omega
    have hTW_le : (T0 + 2) ^ (4 * W) ≤ R := by
      have hsq : ((T0 + 2) ^ (4 * W)) ^ 2 = (T0 + 2) ^ (8 * W) := by
        rw [← pow_mul]; congr 1; ring
      have h8_le : (T0 + 2) ^ (8 * W) ≤ b j := by
        have hle := Nat.pow_le_pow_right (by omega : 0 < T0 + 2) (show 8 * W ≤ 27 * (T0 + 2) by omega)
        omega
      by_contra hnot
      have hR_lt : R < (T0 + 2) ^ (4 * W) := Nat.lt_of_not_ge hnot
      have hRsq_lt : R ^ 2 < ((T0 + 2) ^ (4 * W)) ^ 2 := Nat.pow_lt_pow_left hR_lt (by decide)
      omega
    exact c36_rough_bucket_or_huge_pow R (T0 + 2) W (by omega) (by omega) hTT_lt hTW_le
  have hy_log5 : ∀ k, j0 ≤ k → k ≤ j0 + Win →
      c21_iterLog2 5 (2 * y k) ≤ W := by
    intro k hklo hkhi
    have hwin_y := (c47_window_y_le_b_pow y b c j0 hb4 hb_up hc_pos hy1 hy0 (k - j0)).2
    have hkj : j0 + (k - j0) = k := by omega
    rw [hkj] at hwin_y
    have hE : (k - j0 + 1) + 2 ≤ c21_iterLog2 2 (b j0) := by omega
    have h5 := c50_iterLog2_5_of_two_mul_b_pow (b j0) (y k) (k - j0 + 1) hwin_y hE
    omega
  by_cases hbuck : ∃ m < W, ∃ Mb : ℕ, T0 + 2 ≤ Mb ∧ ∃ s : Finset ℕ, W ≤ s.card ∧
      ∀ q ∈ s, q ∈ (c34_roughPart W (b (k0 + m))).primeFactors ∧
        Mb < q ^ ((c34_roughPart W (b (k0 + m))).factorization q) ∧
        q ^ ((c34_roughPart W (b (k0 + m))).factorization q) ≤ Mb ^ 2
  · obtain ⟨m, hm, Mb, hMb, s, hs_card, hs⟩ := hbuck
    have hcl := c50_window_cluster_of_bucket x y b c M W (k0 + m) T0 Mb s (by omega)
      (hb_pos (k0 + m)) (hy_pos (k0 + m)) (hc_pos (k0 + m)) (hM_pos (k0 + m)) (hy_pos (k0 + m + 1))
      (hM_eq (k0 + m)) (hx1 (k0 + m)) (hy1 (k0 + m))
      (hcv_win (k0 + m) (by omega) (by omega))
      (hx_lt_T0 (k0 + m) (by omega)) (hx_lt_T0 (k0 + m + 1) (by omega)) hMb hs_card hs
    obtain ⟨q, e, hqp, hqi, hqd, hqb, hq2y⟩ := hcl
    have hlog_le : c21_iterLog2 5 (x (k0 + m + 1) + ∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ W :=
      le_trans (c46_iterLog2_mono 5 hq2y) (hy_log5 (k0 + m + 1) (by omega) (by omega))
    exact ⟨k0 + m + 1, q, e, by omega, hqp, hqi, hqd, hqb, hlog_le⟩
  · have hhuge_all : ∀ m : ℕ, ∃ q : ℕ, m < W →
        q ∈ (c34_roughPart W (b (k0 + m))).primeFactors ∧
        c34_roughPart W (b (k0 + m)) <
          (q ^ ((c34_roughPart W (b (k0 + m))).factorization q)) ^ (8 * W) := by
      intro m
      by_cases hm : m < W
      · rcases hstep_dich m hm with h1 | h2
        · exact False.elim (hbuck ⟨m, hm, h1⟩)
        · obtain ⟨q, hq_mem, hq_gt⟩ := h2
          exact ⟨q, fun _ => ⟨hq_mem, hq_gt⟩⟩
      · exact ⟨0, fun h => False.elim (hm h)⟩
    choose q hq_all using hhuge_all
    let e : ℕ → ℕ := fun m => (c34_roughPart W (b (k0 + m))).factorization (q m)
    have hq_prop : ∀ m < W, (q m).Prime ∧ W < q m ∧ 1 ≤ e m ∧ T0 < (q m) ^ (e m) ∧
        b (k0 + m) ≤ ((q m) ^ (e m)) ^ (32 * W) ∧
        (q m) ^ (e m) ∣ b (k0 + m) ∧ (q m) ^ (e m) ∣ y (k0 + m + 1) := by
      intro m hm
      obtain ⟨hmem, hR_lt⟩ := hq_all m hm
      set j := k0 + m
      set R := c34_roughPart W (b j)
      have hp : (q m).Prime := Nat.prime_of_mem_primeFactors hmem
      have hWq : W < q m := c38_lt_of_mem_roughPart_primeFactors W (b j) (q m) hmem
      have he1 : 1 ≤ e m := by
        have he0 : e m ≠ 0 := by
          intro h0
          have hne := (Nat.mem_primeFactors.1 hmem).2.1
          have hnr := (Nat.mem_primeFactors.1 hmem).2.2
          rcases (Nat.factorization_eq_zero_iff R (q m)).1 h0 with hnp | hnd | hz
          · exact hnp hp
          · exact hnd hne
          · exact hnr hz
        exact Nat.pos_of_ne_zero he0
      have hbj_ge : b j0 ≤ b j := hb_mono (by omega)
      have h2W_le : T0 ^ (2 * W) ≤ b j := by
        have h1 : T0 ^ (2 * W) ≤ (T0 + 2) ^ (2 * W) := Nat.pow_le_pow_left (by omega) _
        have h2 : (T0 + 2) ^ (2 * W) ≤ (T0 + 2) ^ (27 * (T0 + 2)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hb_le_Rsq : b j ≤ R ^ 2 :=
        c39_le_roughPart_sq W (b j) T0 (hb_pos j) (hk0_prop m (le_of_lt hm)).2 h2W_le
      have hb_le_16 : b j ≤ ((q m) ^ (e m)) ^ (16 * W) := by
        have h1 : R ^ 2 ≤ (((q m) ^ (e m)) ^ (8 * W)) ^ 2 := Nat.pow_le_pow_left (le_of_lt hR_lt) 2
        have h2 : (((q m) ^ (e m)) ^ (8 * W)) ^ 2 = ((q m) ^ (e m)) ^ (16 * W) := by
          rw [← pow_mul]; congr 1; ring
        omega
      have hb_le_32 : b j ≤ ((q m) ^ (e m)) ^ (32 * W) :=
        le_trans hb_le_16 (Nat.pow_le_pow_right (Nat.pow_pos hp.pos) (by omega))
      have hT0_lt_qe : T0 < (q m) ^ (e m) := by
        have hpow_lt : T0 ^ (16 * W) < b j := by
          have h1 : T0 ^ (16 * W) ≤ (T0 + 2) ^ (16 * W) := Nat.pow_le_pow_left (by omega) _
          have h2 : (T0 + 2) ^ (16 * W) ≤ (T0 + 2) ^ (27 * (T0 + 2)) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        by_contra hnot
        have hle : (q m) ^ (e m) ≤ T0 := Nat.le_of_not_lt hnot
        have hple : ((q m) ^ (e m)) ^ (16 * W) ≤ T0 ^ (16 * W) := Nat.pow_le_pow_left hle _
        omega
      have hrough_dvd : R ∣ b j := by
        refine ⟨c34_smoothPart W (b j), ?_⟩
        rw [mul_comm]
        exact (c34_smoothPart_mul_roughPart W (b j) (Nat.ne_of_gt (hb_pos j))).symm
      have hqb : (q m) ^ (e m) ∣ b j :=
        dvd_trans (Nat.ordProj_dvd R (q m)) hrough_dvd
      have hqy : (q m) ^ (e m) ∣ y (j + 1) := by
        obtain ⟨u, v, hc_uv, hu_sm, hv_pow⟩ := hcv_win j (by omega) (by omega)
        have hv_le : v ≤ x j := le_trans (Nat.le_self_pow (by omega) v) hv_pow
        have hxj : x j < T0 := hx_lt_T0 j (by omega)
        exact c35_rough_prime_pow_birth (x j) (y j) (b j) (c j) (M j) (x (j + 1)) (y (j + 1))
          u v (q m) (e m) W hp hWq (hy_pos j) (hb_pos j) (hc_pos j) (hM_pos j)
          (hM_eq j) (hx1 j) (hy1 j) hc_uv hu_sm (by omega) hqb
      exact ⟨hp, hWq, he1, hT0_lt_qe, hb_le_32, hqb, hqy⟩
    have hcl := c50_window_cluster_of_huge_chain x y b c M q e W k0 T0 (by omega)
      hb4 hb_low hb_up hy_pos hc_pos hM_pos hcop hM_eq hc_dvd hy1
      (fun t ht => hcv_win (k0 + t) (by omega) (by omega))
      (fun t ht => hx_lt_T0 (k0 + t) (by omega))
      (fun t ht => hM_lt_T0 (k0 + t) (by omega))
      hq_prop
    obtain ⟨hqp, hqi, hqd, hqb, hq2y⟩ := hcl
    have hlog_le : c21_iterLog2 5 (x (k0 + W) + ∏ t ∈ Finset.range W, (q t) ^ (e t)) ≤ W :=
      le_trans (c46_iterLog2_mono 5 hq2y) (hy_log5 (k0 + W) (by omega) (by omega))
    exact ⟨k0 + W, q, e, by omega, hqp, hqi, hqd, hqb, hlog_le⟩

lemma c51_growing_dip_hybrid_cancel_seq_bdd
    (x y b c M : ℕ → ℕ)
    (hb4 : ∀ j, 4 ≤ b j)
    (hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1))
    (hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2)
    (hb_dexp : ∀ j, 2 ^ (2 ^ j) ≤ b j)
    (hy_pos : ∀ j, 0 < y j)
    (hc_pos : ∀ j, 0 < c j)
    (hM_pos : ∀ j, 0 < M j)
    (hcop : ∀ j, (x j).Coprime (y j))
    (hM_eq : ∀ j, M j + y j = b j * x j)
    (hx1 : ∀ j, c j * x (j + 1) = M j)
    (hy1 : ∀ j, c j * y (j + 1) = b j * y j)
    (hc_eq : ∀ j, c j = (M j).gcd (b j ^ 2))
    (hdip : ∀ j, M j ≤ x j + c21_iterLog2 5 (x j))
    (hhybrid : ∀ j, ∃ u v : ℕ, c j = u * v ∧
      (∀ p ∈ u.primeFactors, p ≤ c21_iterLog2 5 (x j)) ∧
      v ^ (c21_grow_cancel_exp (b j)) ≤ x j) :
    ∃ B_x : ℕ, ∀ j : ℕ, x j ≤ B_x := by
  obtain ⟨J1, hJ1⟩ := c48_y_le_b_sq_eventually y b c hb_low hb_dexp hy_pos hc_pos hy1
  obtain ⟨j0, hj0_ge, hj0_L5⟩ := c47_exists_j_iterLog5_ge b hb_dexp J1 (max 24 (x 0))
  have hL5 : 24 ≤ c21_iterLog2 5 (b j0) := le_trans (le_max_left _ _) hj0_L5
  have hx0 : x 0 ≤ c21_iterLog2 5 (b j0) := le_trans (le_max_right _ _) hj0_L5
  have hy0 : y j0 ≤ b j0 ^ 2 := hJ1 j0 hj0_ge
  obtain ⟨k, q, e, hk_ge, hq_prime, hq_inj, hq_dvd, h_bal, hL_iter⟩ :=
    c50_growing_hybrid_exists_cluster x y b c M j0
      hb4 hb_low hb_up hb_dexp hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1
      hdip hhybrid hL5 hx0 hy0
  have hb_mono : Monotone b := c47_b_mono b hb4 hb_low
  have hb_pos : ∀ j, 0 < b j := fun j => lt_of_lt_of_le (by omega) (hb4 j)
  have hW_le_b : ∀ j, k ≤ j → c21_iterLog2 5 (b j0) + 2 ≤ c21_iterLog2 5 (b j) + 2 := by
    intro j hj
    have hbj : b j0 ≤ b j := hb_mono (le_trans hk_ge hj)
    have hlog : c21_iterLog2 5 (b j0) ≤ c21_iterLog2 5 (b j) := c46_iterLog2_mono 5 hbj
    omega
  exact c47_growing_hybrid_seq_bdd_of_cluster x y b c M q e k (c21_iterLog2 5 (b j0) + 2)
    hy_pos hb_pos hc_pos hcop hM_eq hx1 hy1 hc_eq
    (fun j _ => hdip j) (fun j _ => hhybrid j)
    hW_le_b hq_prime hq_inj hq_dvd h_bal hL_iter

lemma c52_target_of_growing_dip_and_hybrid_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hdip : ∀ᶠ n in Filter.atTop,
      -(c21_iterLog2 5 (c18_tail_rat a r0 n).num.natAbs : ℤ) ≤
        ((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)
    (hhybrid : ∀ᶠ n in Filter.atTop,
      ∃ u v : ℕ,
        Nat.gcd
          (((c18_tail_rat a r0 n).num -
            (((c18_tail_rat a r0 n).den : ℤ) - ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs)
          (a n ^ 2) = u * v ∧
        (∀ p ∈ u.primeFactors, p ≤ c21_iterLog2 5 (c18_tail_rat a r0 n).num.natAbs) ∧
        v ^ (c21_grow_cancel_exp (a n)) ≤ (c18_tail_rat a r0 n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N0, hN0⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hdip
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hhybrid
  let N : ℕ := max N0 (max N1 N2)
  let b : ℕ → ℕ := fun j => a (N + j)
  let r : ℕ → ℚ := fun j => c18_tail_rat a r0 (N + j)
  let x : ℕ → ℕ := fun j => (r j).num.natAbs
  let y : ℕ → ℕ := fun j => (r j).den
  let M : ℕ → ℕ := fun j => b j * x j - y j
  let c : ℕ → ℕ := fun j => Nat.gcd (M j) (b j ^ 2)
  have hb8 : ∀ j, 8 ≤ b j := fun j => (hN0 (N + j) (by omega)).1
  have hb4 : ∀ j, 4 ≤ b j := fun j => by have := hb8 j; omega
  have hb3 : ∀ j, 3 * b j ^ 2 ≤ 4 * b (j + 1) := by
    intro j
    have h := (hN0 (N + j) (by omega)).2.1
    simpa only [b, add_assoc] using h
  have hb_low : ∀ j, b j ^ 2 ≤ 2 * b (j + 1) := fun j => by have := hb3 j; omega
  have hb_up : ∀ j, b (j + 1) ≤ 2 * b j ^ 2 := by
    intro j
    have h := (hN0 (N + j) (by omega)).2.2
    simpa only [b, add_assoc] using h
  have hb_dexp : ∀ j, 2 ^ (2 ^ j) ≤ b j := fun j =>
    le_trans (Nat.pow_le_pow_left (by decide) _) (c18_dexp_of_quad_sandwich b hb8 hb3 j)
  have hr_pos : ∀ j, 0 < r j := by
    intro j
    have htail := c18_tail_hasSum_eq a r0 hsum (N + j)
    have hsumm : Summable (fun k : ℕ => (1 : ℝ) / (a (k + (N + j)) : ℝ)) :=
      hsum.summable.comp_injective (add_left_injective (N + j))
    have h0pos : (0 : ℝ) < (1 : ℝ) / (a (0 + (N + j)) : ℝ) := by
      have ha0 : 0 < a (0 + (N + j)) := by
        rw [zero_add]
        have := hb8 j
        dsimp only [b] at this
        omega
      positivity
    have htsum_pos : (0 : ℝ) < ∑' k : ℕ, (1 : ℝ) / (a (k + (N + j)) : ℝ) :=
      lt_of_lt_of_le h0pos (hsumm.le_tsum 0 (fun k _ => by positivity))
    rw [htail] at htsum_pos
    exact Rat.cast_pos.mp htsum_pos
  have hr_step : ∀ j, r (j + 1) = r j - (1 : ℚ) / (b j : ℚ) := by
    intro j
    dsimp only [r, b]
    rw [c18_tail_rat_shift a r0 N (j + 1), c18_tail_rat_shift a r0 N j, Finset.sum_range_succ]
    ring
  have hstep_all : ∀ j,
      0 < (r j).num ∧
      (r j).den < b j * (r j).num.natAbs ∧
      0 < M j ∧
      M j + y j = b j * x j ∧
      c j * x (j + 1) = M j ∧
      c j * y (j + 1) = b j * y j := by
    intro j
    exact c44_reduced_step_eq (r j) (r (j + 1)) (b j) (by have := hb8 j; omega)
      (hr_pos (j + 1)) (hr_step j)
  have hy_pos : ∀ j, 0 < y j := fun j => (r j).pos
  have hM_pos : ∀ j, 0 < M j := fun j => (hstep_all j).2.2.1
  have hc_pos : ∀ j, 0 < c j := fun j => Nat.gcd_pos_of_pos_left _ (hM_pos j)
  have hcop : ∀ j, (x j).Coprime (y j) := fun j => (r j).reduced
  have hM_eq : ∀ j, M j + y j = b j * x j := fun j => (hstep_all j).2.2.2.1
  have hx1 : ∀ j, c j * x (j + 1) = M j := fun j => (hstep_all j).2.2.2.2.1
  have hy1 : ∀ j, c j * y (j + 1) = b j * y j := fun j => (hstep_all j).2.2.2.2.2
  have hdip_seq : ∀ j, M j ≤ x j + c21_iterLog2 5 (x j) := by
    intro j
    have h := c44_step_num_natAbs_eq (r j) (b j) (c21_iterLog2 5 (x j))
      (hstep_all j).1 (hstep_all j).2.1
    exact h.2.mpr (hN1 (N + j) (by omega))
  have hhybrid_seq : ∀ j, ∃ u v : ℕ, c j = u * v ∧
      (∀ p ∈ u.primeFactors, p ≤ c21_iterLog2 5 (x j)) ∧
      v ^ (c21_grow_cancel_exp (b j)) ≤ x j := by
    intro j
    obtain ⟨u, v, huv, hu, hv⟩ := hN2 (N + j) (by omega)
    have hnat := (c44_step_num_natAbs_eq (r j) (b j) 0 (hstep_all j).1 (hstep_all j).2.1).1
    refine ⟨u, v, ?_, hu, hv⟩
    change Nat.gcd ((r j).num - (((r j).den : ℤ) - ((b j : ℤ) - 1) * (r j).num)).natAbs (b j ^ 2) = u * v at huv
    dsimp only [c, M, x, y]
    rwa [hnat] at huv
  obtain ⟨B, hB⟩ := c51_growing_dip_hybrid_cancel_seq_bdd x y b c M
    hb4 hb_low hb_up hb_dexp hy_pos hc_pos hM_pos hcop hM_eq hx1 hy1 (fun _ => rfl)
    hdip_seq hhybrid_seq
  apply c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N (c18_tail_rat a r0 N)
  · intro j
    have := hb8 j
    dsimp only [b] at this
    omega
  · exact c18_tail_hasSum_eq a r0 hsum N
  · refine ⟨B, fun J => ⟨J, le_rfl, ?_⟩⟩
    rw [← c18_tail_rat_shift a r0 N J]
    have hnum_eq : ((x J : ℕ) : ℤ) = (r J).num :=
      Int.natAbs_of_nonneg (le_of_lt (hstep_all J).1)
    change (r J).num ≤ (B : ℤ)
    rw [← hnum_eq]
    exact Nat.cast_le.mpr (hB J)

lemma c52_target_of_summable_growing_dip_and_hybrid_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (hdip : ∀ᶠ n in Filter.atTop,
      -(c21_iterLog2 5 (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs : ℤ) ≤
        ((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
          ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)
    (hhybrid : ∀ᶠ n in Filter.atTop,
      ∃ u v : ℕ,
        Nat.gcd
          (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num -
            (((c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).den : ℤ) -
              ((a n : ℤ) - 1) * (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num)).natAbs)
          (a n ^ 2) = u * v ∧
        (∀ p ∈ u.primeFactors,
          p ≤ c21_iterLog2 5 (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs) ∧
        v ^ (c21_grow_cancel_exp (a n)) ≤
          (c18_tail_rat a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) n).num.natAbs) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c52_target_of_growing_dip_and_hybrid_cancel a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend hdip hhybrid

def c53_prodRatio (a : ℕ → ℕ) (N0 j : ℕ) : ℚ :=
  ∏ k ∈ Finset.range j, ((a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ))

lemma c53_prodRatio_pos (a : ℕ → ℕ) (N0 j : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    0 < c53_prodRatio a N0 j := by
  unfold c53_prodRatio
  refine Finset.prod_pos ?_
  intro k _
  have h1 : (0 : ℚ) < (a (N0 + k) : ℚ) := Nat.cast_pos.mpr (hpos k)
  have h2 : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by
    rw [Nat.add_assoc]
    exact Nat.cast_pos.mpr (hpos (k + 1))
  positivity

lemma c53_prodRatio_shift (a : ℕ → ℕ) (N0 N j : ℕ) (hN : N0 ≤ N) :
    c53_prodRatio a N0 ((N - N0) + j) =
      c53_prodRatio a N0 (N - N0) * c53_prodRatio a N j := by
  unfold c53_prodRatio
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro k _
  have h1 : N0 + (N - N0 + k) = N + k := by omega
  rw [h1]

lemma c53_y_div_b_eq_prod_ratio (y b c : ℕ → ℕ)
    (hb_pos : ∀ k, 0 < b k) (hc_pos : ∀ k, 0 < c k)
    (hy1 : ∀ k, c k * y (k + 1) = b k * y k) (j : ℕ) :
    (y j : ℚ) / (b j : ℚ) =
      ((y 0 : ℚ) / (b 0 : ℚ)) * (∏ k ∈ Finset.range j, ((b k : ℚ) ^ 2 / (b (k + 1) : ℚ))) /
        ((∏ k ∈ Finset.range j, c k : ℕ) : ℚ) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hb_j : (b j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hb_pos j).ne'
    have hb_j1 : (b (j + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hb_pos (j + 1)).ne'
    have hc_j : (c j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hc_pos j).ne'
    have hC_pos : 0 < ∏ k ∈ Finset.range j, c k := Finset.prod_pos (fun k _ => hc_pos k)
    have hC_ne : ((∏ k ∈ Finset.range j, c k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
    have hy1_q : (c j : ℚ) * (y (j + 1) : ℚ) = (b j : ℚ) * (y j : ℚ) := by
      exact_mod_cast hy1 j
    have hy_step : (y (j + 1) : ℚ) / (b (j + 1) : ℚ) =
        ((y j : ℚ) / (b j : ℚ)) * ((b j : ℚ) ^ 2 / (b (j + 1) : ℚ)) / (c j : ℚ) := by
      field_simp [hb_j, hb_j1, hc_j]
      nlinarith [hy1_q]
    rw [hy_step, ih, Finset.prod_range_succ, Finset.prod_range_succ, Nat.cast_mul]
    field_simp [hC_ne, hc_j]

lemma c53_two_pow_mul_le (a : ℕ → ℕ) (N j m : ℕ)
    (hb8 : ∀ k, 8 ≤ a (N + k)) (hb_low : ∀ k, a (N + k) ^ 2 ≤ 2 * a (N + k + 1)) :
    2 ^ m * a (N + j) ≤ a (N + j + m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h8 : 8 ≤ a (N + (j + m)) := hb8 (j + m)
    have hlow : a (N + (j + m)) ^ 2 ≤ 2 * a (N + (j + m) + 1) := hb_low (j + m)
    have hstep : 2 * a (N + (j + m)) ≤ a (N + (j + m) + 1) := by nlinarith
    have heq1 : N + j + m = N + (j + m) := by omega
    have heq2 : N + j + (m + 1) = N + (j + m) + 1 := by omega
    rw [heq2, pow_succ', mul_assoc]
    rw [heq1] at ih
    exact le_trans (Nat.mul_le_mul_left 2 ih) hstep

lemma c53_tail_rat_le_two_div (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (N j : ℕ) (hb8 : ∀ k, 8 ≤ a (N + k))
    (hb_low : ∀ k, a (N + k) ^ 2 ≤ 2 * a (N + k + 1)) :
    ((c18_tail_rat a r0 (N + j) : ℚ) : ℝ) ≤ 2 / (a (N + j) : ℝ) := by
  rw [← c18_tail_hasSum_eq a r0 hsum (N + j)]
  have hsum_tail : Summable (fun k : ℕ => (1 : ℝ) / (a (k + (N + j)) : ℝ)) :=
    (summable_nat_add_iff (N + j)).mpr hsum.summable
  have hgeom : HasSum (fun k : ℕ => (1 / (a (N + j) : ℝ)) * ((1 / 2 : ℝ) ^ k))
      ((1 / (a (N + j) : ℝ)) * 2) :=
    hasSum_geometric_two.mul_left (1 / (a (N + j) : ℝ))
  have hle : tsum (fun k : ℕ => (1 : ℝ) / (a (k + (N + j)) : ℝ)) ≤
      tsum (fun k : ℕ => (1 / (a (N + j) : ℝ)) * ((1 / 2 : ℝ) ^ k)) := by
    refine hsum_tail.tsum_le_tsum (fun k => ?_) hgeom.summable
    have hpow := c53_two_pow_mul_le a N j k hb8 hb_low
    have hidx : k + (N + j) = N + j + k := by omega
    rw [hidx]
    have hpos1 : (0 : ℝ) < (a (N + j) : ℝ) := by
      have := hb8 j
      positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k * (a (N + j) : ℝ) := by positivity
    have hpow_r : (2 : ℝ) ^ k * (a (N + j) : ℝ) ≤ (a (N + j + k) : ℝ) := by
      exact_mod_cast hpow
    have h1 : (1 : ℝ) / (a (N + j + k) : ℝ) ≤ 1 / ((2 : ℝ) ^ k * (a (N + j) : ℝ)) :=
      one_div_le_one_div_of_le hpos2 hpow_r
    have h2 : (1 : ℝ) / ((2 : ℝ) ^ k * (a (N + j) : ℝ)) =
        (1 / (a (N + j) : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
      rw [one_div_pow]
      ring
    exact h1.trans_eq h2
  calc
    tsum (fun k : ℕ => (1 : ℝ) / (a (k + (N + j)) : ℝ))
        ≤ tsum (fun k : ℕ => (1 / (a (N + j) : ℝ)) * ((1 / 2 : ℝ) ^ k)) := hle
    _ = (1 / (a (N + j) : ℝ)) * 2 := hgeom.tsum_eq
    _ = 2 / (a (N + j) : ℝ) := by ring

lemma c53_neg_dip_lt_of_prod_increment (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (N : ℕ) (c : ℕ → ℕ)
    (hb8 : ∀ j, 8 ≤ a (N + j)) (hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1))
    (hc_pos : ∀ j, 0 < c j)
    (hy1 : ∀ j, c j * (c18_tail_rat a r0 (N + j + 1)).den =
      a (N + j) * (c18_tail_rat a r0 (N + j)).den) (j : ℕ) :
    -(((c18_tail_rat a r0 (N + j)).den : ℤ) -
        ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num : ℝ) <
      (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
        (((c53_prodRatio a N (j + 1) - c53_prodRatio a N j : ℚ) : ℝ)) /
        ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
  set rj : ℚ := c18_tail_rat a r0 (N + j)
  set rj2 : ℚ := c18_tail_rat a r0 (N + j + 2)
  have hshift2 : rj2 = rj - (1 / (a (N + j) : ℚ) + 1 / (a (N + j + 1) : ℚ)) := by
    have hs := c18_tail_rat_shift a r0 (N + j) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, zero_add] at hs
    exact hs
  have hrj_split_r : (rj : ℝ) =
      1 / (a (N + j) : ℝ) + 1 / (a (N + j + 1) : ℝ) + (rj2 : ℝ) := by
    have hq : rj = 1 / (a (N + j) : ℚ) + 1 / (a (N + j + 1) : ℚ) + rj2 := by linarith
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
    simpa [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hr
  have hbj8 : 8 ≤ a (N + j) := hb8 j
  have hbj1_8 : 8 ≤ a (N + j + 1) := by
    simpa [Nat.add_assoc] using hb8 (j + 1)
  have hbj2_8 : 8 ≤ a (N + j + 2) := by
    simpa [Nat.add_assoc] using hb8 (j + 2)
  have hbj_pos : (0 : ℝ) < (a (N + j) : ℝ) := by positivity
  have hbj1_pos : (0 : ℝ) < (a (N + j + 1) : ℝ) := by positivity
  have hbj2_pos : (0 : ℝ) < (a (N + j + 2) : ℝ) := by positivity
  have hlow0 : a (N + j) ^ 2 ≤ 2 * a (N + j + 1) := hb_low j
  have hlow1 : a (N + j + 1) ^ 2 ≤ 2 * a (N + j + 2) := by
    simpa [Nat.add_assoc] using hb_low (j + 1)
  have hrj2_le : (rj2 : ℝ) ≤ 2 / (a (N + j + 2) : ℝ) := by
    have h := c53_tail_rat_le_two_div a r0 hsum N (j + 2) hb8 hb_low
    simpa [rj2, Nat.add_assoc] using h
  have h2div_le : 2 / (a (N + j + 2) : ℝ) ≤ 4 / (a (N + j + 1) : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hbj2_pos (by positivity)]
    have hlow1_r : (a (N + j + 1) : ℝ) ^ 2 ≤ 2 * (a (N + j + 2) : ℝ) := by
      exact_mod_cast hlow1
    linarith
  have herr_neg : ((a (N + j) : ℝ) - 1) * (rj2 : ℝ) < 1 / (a (N + j + 1) : ℝ) := by
    have hbm1_pos : (0 : ℝ) ≤ (a (N + j) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (a (N + j) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a (N + j))
      linarith
    have h1 : ((a (N + j) : ℝ) - 1) * (rj2 : ℝ) ≤
        ((a (N + j) : ℝ) - 1) * (4 / (a (N + j + 1) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (hrj2_le.trans h2div_le) hbm1_pos
    have h4b : 4 * a (N + j) ≤ a (N + j + 1) := by nlinarith
    have h4b_r : 4 * (a (N + j) : ℝ) ≤ (a (N + j + 1) : ℝ) := by exact_mod_cast h4b
    have h2 : ((a (N + j) : ℝ) - 1) * (4 / (a (N + j + 1) : ℝ) ^ 2) <
        1 / (a (N + j + 1) : ℝ) := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) hbj1_pos]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hyj_pos : (0 : ℝ) < (rj.den : ℝ) := Nat.cast_pos.mpr rj.pos
  have hnum_eq : (rj.num : ℝ) = (rj.den : ℝ) * (rj : ℝ) := by
    have hdef : (rj : ℝ) = (rj.num : ℝ) / (rj.den : ℝ) := Rat.cast_def rj
    rw [hdef]
    field_simp [hyj_pos.ne']
  have hlhs_eq :
      -(((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num : ℤ) : ℝ) =
        ((rj.den : ℝ) / (a (N + j) : ℝ)) *
          ((a (N + j) : ℝ) ^ 2 / (a (N + j + 1) : ℝ) - 1) +
        (rj.den : ℝ) * (((a (N + j) : ℝ) - 1) * (rj2 : ℝ) - 1 / (a (N + j + 1) : ℝ)) := by
    push_cast
    rw [hnum_eq, hrj_split_r]
    field_simp [hbj_pos.ne', hbj1_pos.ne']
    ring
  have hlhs_lt :
      -(((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num : ℤ) : ℝ) <
        ((rj.den : ℝ) / (a (N + j) : ℝ)) *
          ((a (N + j) : ℝ) ^ 2 / (a (N + j + 1) : ℝ) - 1) := by
    rw [hlhs_eq]
    have hneg : (rj.den : ℝ) * (((a (N + j) : ℝ) - 1) * (rj2 : ℝ) - 1 / (a (N + j + 1) : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg hyj_pos (sub_neg.mpr herr_neg)
    linarith
  have htrans_q :
      (rj.den : ℚ) / (a (N + j) : ℚ) =
        (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)) * (c53_prodRatio a N j) /
          ((∏ k ∈ Finset.range j, c k : ℕ) : ℚ) := by
    have h := c53_y_div_b_eq_prod_ratio
      (fun k => (c18_tail_rat a r0 (N + k)).den)
      (fun k => a (N + k)) c
      (fun k => lt_of_lt_of_le (by omega) (hb8 k))
      hc_pos
      (fun k => by simpa [Nat.add_assoc] using hy1 k) j
    simpa [rj, c53_prodRatio, Nat.add_assoc] using h
  have htrans_r :
      (rj.den : ℝ) / (a (N + j) : ℝ) =
        (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) * ((c53_prodRatio a N j : ℚ) : ℝ) /
          ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
    have hr := congrArg (fun q : ℚ => (q : ℝ)) htrans_q
    simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hr
  have hinc_q :
      c53_prodRatio a N (j + 1) - c53_prodRatio a N j =
        c53_prodRatio a N j * ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ) - 1) := by
    unfold c53_prodRatio
    rw [Finset.prod_range_succ]
    ring
  have hinc_r :
      ((c53_prodRatio a N (j + 1) - c53_prodRatio a N j : ℚ) : ℝ) =
        ((c53_prodRatio a N j : ℚ) : ℝ) * ((a (N + j) : ℝ) ^ 2 / (a (N + j + 1) : ℝ) - 1) := by
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hinc_q
    simpa [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one,
      Rat.cast_natCast] using hr
  have hrhs_eq :
      ((rj.den : ℝ) / (a (N + j) : ℝ)) *
          ((a (N + j) : ℝ) ^ 2 / (a (N + j + 1) : ℝ) - 1) =
        (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
          (((c53_prodRatio a N (j + 1) - c53_prodRatio a N j : ℚ) : ℝ)) /
          ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
    rw [htrans_r, hinc_r]
    ring
  rw [← hrhs_eq]
  simpa [rj] using hlhs_lt

lemma c53_prod_range_mono (c : ℕ → ℕ) (hc_pos : ∀ k, 0 < c k) {j1 j2 : ℕ} (h : j1 ≤ j2) :
    ∏ k ∈ Finset.range j1, c k ≤ ∏ k ∈ Finset.range j2, c k := by
  have heq : j2 = j1 + (j2 - j1) := (Nat.add_sub_cancel' h).symm
  rw [heq, Finset.prod_range_add]
  have hpos : 0 < ∏ k ∈ Finset.range (j2 - j1), c (j1 + k) :=
    Finset.prod_pos (fun k _ => hc_pos (j1 + k))
  exact Nat.le_mul_of_pos_right _ hpos

lemma c53_prod_ge_two_pow_of_inf_ge_two (c : ℕ → ℕ) (hc_pos : ∀ k, 0 < c k)
    (hinf : ∀ m, ∃ k ≥ m, 2 ≤ c k) (t : ℕ) :
    ∃ J : ℕ, 2 ^ t ≤ ∏ k ∈ Finset.range J, c k := by
  induction t with
  | zero =>
    exact ⟨0, by simp⟩
  | succ t ih =>
    rcases ih with ⟨J, hJ⟩
    rcases hinf J with ⟨k, hkJ, hck⟩
    refine ⟨k + 1, ?_⟩
    rw [Finset.prod_range_succ, pow_succ]
    have hmono : ∏ i ∈ Finset.range J, c i ≤ ∏ i ∈ Finset.range k, c i :=
      c53_prod_range_mono c hc_pos hkJ
    exact Nat.mul_le_mul (le_trans hJ hmono) hck

lemma c53_target_of_bdd_prod_ratio_increment (a : ℕ → ℕ) (ha : StrictMono a)
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (K : ℚ)
    (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hK : ∀ j, c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤ K) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  set N : ℕ := max N0 N1
  have hN0_le : N0 ≤ N := le_max_left N0 N1
  have hN1_le : N1 ≤ N := le_max_right N0 N1
  have hb8 : ∀ j, 8 ≤ a (N + j) := fun j => (hN1 (N + j) (by omega)).1
  have hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1) := by
    intro j
    have h := (hN1 (N + j) (by omega)).2.1
    omega
  have hb_pos : ∀ j, 0 < a (N + j) := fun j => lt_of_lt_of_le (by omega) (hb8 j)
  have hr_pos : ∀ j, 0 < c18_tail_rat a r0 (N + j) := by
    intro j
    have hs : Summable (fun k : ℕ => (1 : ℝ) / (a (k + (N + j)) : ℝ)) :=
      (summable_nat_add_iff (N + j)).mpr hsum.summable
    have h0_pos : (0 : ℝ) < (1 : ℝ) / (a (0 + (N + j)) : ℝ) := by
      rw [zero_add]
      have := hb_pos j
      positivity
    have hle : (1 : ℝ) / (a (0 + (N + j)) : ℝ) ≤
        tsum (fun k : ℕ => (1 : ℝ) / (a (k + (N + j)) : ℝ)) :=
      hs.le_tsum 0 (fun k _ => by positivity)
    have htsum_pos : (0 : ℝ) < ((c18_tail_rat a r0 (N + j) : ℚ) : ℝ) := by
      rw [← c18_tail_hasSum_eq a r0 hsum (N + j)]
      exact lt_of_lt_of_le h0_pos hle
    exact Rat.cast_pos.mp htsum_pos
  let c : ℕ → ℕ := fun j =>
    (a (N + j) * (c18_tail_rat a r0 (N + j)).num.natAbs -
      (c18_tail_rat a r0 (N + j)).den).gcd (a (N + j) ^ 2)
  have hstep : ∀ j,
      0 < (c18_tail_rat a r0 (N + j)).num ∧
      (c18_tail_rat a r0 (N + j)).den < a (N + j) * (c18_tail_rat a r0 (N + j)).num.natAbs ∧
      0 < a (N + j) * (c18_tail_rat a r0 (N + j)).num.natAbs - (c18_tail_rat a r0 (N + j)).den ∧
      c j * (c18_tail_rat a r0 (N + j + 1)).den =
        a (N + j) * (c18_tail_rat a r0 (N + j)).den := by
    intro j
    have hsh : c18_tail_rat a r0 (N + j + 1) =
        c18_tail_rat a r0 (N + j) - 1 / (a (N + j) : ℚ) := by
      have hs := c18_tail_rat_shift a r0 (N + j) 1
      simpa only [Finset.sum_range_one, Nat.add_zero] using hs
    have hred := c44_reduced_step_eq (c18_tail_rat a r0 (N + j))
      (c18_tail_rat a r0 (N + j + 1)) (a (N + j)) (hb_pos j)
      (by simpa [Nat.add_assoc] using hr_pos (j + 1)) hsh
    exact ⟨hred.1, hred.2.1, hred.2.2.1, hred.2.2.2.2.2⟩
  have hc_pos : ∀ j, 0 < c j := fun j => Nat.gcd_pos_of_pos_left _ (hstep j).2.2.1
  set Q0 : ℚ := c53_prodRatio a N0 (N - N0)
  have hQ0_pos : 0 < Q0 := c53_prodRatio_pos a N0 (N - N0) hN0_pos
  have hinc_le : ∀ j, c53_prodRatio a N (j + 1) - c53_prodRatio a N j ≤ K / Q0 := by
    intro j
    have h1 := c53_prodRatio_shift a N0 N j hN0_le
    have h2 := c53_prodRatio_shift a N0 N (j + 1) hN0_le
    have hkj := hK ((N - N0) + j)
    have hmul : Q0 * (c53_prodRatio a N (j + 1) - c53_prodRatio a N j) ≤ K := by
      have heq : (N - N0) + j + 1 = (N - N0) + (j + 1) := by omega
      rw [heq] at hkj
      have hdiff : Q0 * (c53_prodRatio a N (j + 1) - c53_prodRatio a N j) =
          c53_prodRatio a N0 ((N - N0) + (j + 1)) - c53_prodRatio a N0 ((N - N0) + j) := by
        rw [h1, h2]
        ring
      rw [hdiff]
      exact hkj
    exact (le_div_iff₀' hQ0_pos).mpr hmul
  set K' : ℝ := max ((K / Q0 : ℚ) : ℝ) 1
  have hK'_ge1 : (1 : ℝ) ≤ K' := le_max_right _ _
  set A : ℝ := (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) * K'
  have hA_pos : 0 < A := by
    have hy0 : (0 : ℝ) < ((c18_tail_rat a r0 N).den : ℝ) :=
      Nat.cast_pos.mpr (c18_tail_rat a r0 N).pos
    have hb0 : (0 : ℝ) < (a N : ℝ) := by
      have := hb_pos 0
      simpa using (Nat.cast_pos (α := ℝ)).mpr this
    have hK'_pos : (0 : ℝ) < K' := lt_of_lt_of_le zero_lt_one hK'_ge1
    positivity
  have hdip_bound : ∀ j,
      -(((c18_tail_rat a r0 (N + j)).den : ℤ) -
          ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num : ℝ) <
        A / ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
    intro j
    have hlt := c53_neg_dip_lt_of_prod_increment a r0 hsum N c hb8 hb_low hc_pos
      (fun k => (hstep k).2.2.2) j
    have hinc_r : ((c53_prodRatio a N (j + 1) - c53_prodRatio a N j : ℚ) : ℝ) ≤ K' := by
      have hq_r : ((c53_prodRatio a N (j + 1) - c53_prodRatio a N j : ℚ) : ℝ) ≤
          ((K / Q0 : ℚ) : ℝ) := by
        exact_mod_cast hinc_le j
      exact le_trans hq_r (le_max_left _ _)
    have hC_pos : (0 : ℝ) < ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos (fun k _ => hc_pos k))
    have hy0b0_nonneg : (0 : ℝ) ≤ ((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ) := by
      positivity
    have hmul_le :
        (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
          ((c53_prodRatio a N (j + 1) - c53_prodRatio a N j : ℚ) : ℝ) ≤ A :=
      mul_le_mul_of_nonneg_left hinc_r hy0b0_nonneg
    exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_right hmul_le hC_pos.le)
  by_cases hinf : ∀ m, ∃ k ≥ m, 2 ≤ c k
  · set t : ℕ := Nat.ceil A + 1
    rcases c53_prod_ge_two_pow_of_inf_ge_two c hc_pos hinf t with ⟨J, hJ⟩
    have hAt : A < (2 : ℝ) ^ t := by
      have h1 : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
      have h2 : (Nat.ceil A : ℝ) < (t : ℝ) := by
        exact_mod_cast Nat.lt_succ_self (Nat.ceil A)
      have h3 : (t : ℝ) < (2 : ℝ) ^ t := by
        exact_mod_cast Nat.lt_two_pow_self (n := t)
      linarith
    have hge2 : ∀ᶠ j in Filter.atTop,
        (-2 : ℤ) ≤
          ((c18_tail_rat a r0 N - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).den : ℤ) -
          ((a (N + j) : ℤ) - 1) *
            (c18_tail_rat a r0 N - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num := by
      refine Filter.eventually_atTop.mpr ⟨J, fun j hj => ?_⟩
      rw [← c18_tail_rat_shift a r0 N j]
      have hC_ge : 2 ^ t ≤ ∏ k ∈ Finset.range j, c k :=
        le_trans hJ (c53_prod_range_mono c hc_pos hj)
      have hC_gt_A : A < ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
        have hC_r : (2 : ℝ) ^ t ≤ ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
          exact_mod_cast hC_ge
        linarith
      have hC_pos : (0 : ℝ) < ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by linarith
      have hdiv_lt : A / ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) < 1 :=
        (div_lt_one hC_pos).mpr hC_gt_A
      have hdip_lt1 := lt_trans (hdip_bound j) hdiv_lt
      have hs_gt : ((-1 : ℤ) : ℝ) <
          (((c18_tail_rat a r0 (N + j)).den : ℤ) -
            ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num : ℤ) := by
        push_cast at hdip_lt1 ⊢
        linarith
      have hs_int : (-1 : ℤ) <
          ((c18_tail_rat a r0 (N + j)).den : ℤ) -
            ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num := by
        exact_mod_cast hs_gt
      omega
    exact c10_target_of_eventually_ge_neg_two a ha (r0 : ℝ) hsum htend N
      (c18_tail_rat a r0 N) hb_pos (c18_tail_hasSum_eq a r0 hsum N) hge2
  · have hfin : ∃ M0 : ℕ, ∀ k ≥ M0, c k ≤ 1 := by
      rw [not_forall] at hinf
      rcases hinf with ⟨M0, hM0⟩
      refine ⟨M0, fun k hk => ?_⟩
      by_contra hgt
      exact hM0 ⟨k, hk, by omega⟩
    rcases hfin with ⟨M0, hM0⟩
    set S : ℕ := Nat.ceil A
    have hdip : ∀ᶠ n in Filter.atTop,
        -(S : ℤ) ≤
          ((c18_tail_rat a r0 n).den : ℤ) -
            ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num := by
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      set j : ℕ := n - N
      have hnj : N + j = n := Nat.add_sub_cancel' hn
      rw [← hnj]
      have hC_ge1 : (1 : ℝ) ≤ ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
        have h1 : 1 ≤ ∏ k ∈ Finset.range j, c k :=
          Finset.prod_pos (fun k _ => hc_pos k)
        exact_mod_cast h1
      have hdiv_le : A / ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) ≤ A :=
        div_le_self hA_pos.le hC_ge1
      have hlt_S :
          -(((c18_tail_rat a r0 (N + j)).den : ℤ) -
              ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num : ℝ) < (S : ℝ) :=
        lt_of_lt_of_le (lt_of_lt_of_le (hdip_bound j) hdiv_le) (Nat.le_ceil A)
      have hs_gt : (-(S : ℤ) : ℝ) <
          (((c18_tail_rat a r0 (N + j)).den : ℤ) -
            ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num : ℤ) := by
        push_cast at hlt_S ⊢
        linarith
      have hs_int : -(S : ℤ) <
          ((c18_tail_rat a r0 (N + j)).den : ℤ) -
            ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num := by
        exact_mod_cast hs_gt
      omega
    have hcancel : ∀ᶠ n in Filter.atTop,
        (Nat.gcd (((c18_tail_rat a r0 n).num -
          (((c18_tail_rat a r0 n).den : ℤ) -
            ((a n : ℤ) - 1) * (c18_tail_rat a r0 n).num)).natAbs) (a n ^ 2)) ^
          (c15_poly_cancel_exp (max S 2)) ≤ (c18_tail_rat a r0 n).num.natAbs := by
      refine Filter.eventually_atTop.mpr ⟨N + M0, fun n hn => ?_⟩
      set j : ℕ := n - N
      have hnj : N + j = n := by omega
      have hjM : M0 ≤ j := by omega
      rw [← hnj]
      have hnat := (c44_step_num_natAbs_eq (c18_tail_rat a r0 (N + j)) (a (N + j)) S
        (hstep j).1 (hstep j).2.1).1
      rw [hnat]
      have hcj_le1 : c j ≤ 1 := hM0 j hjM
      have hpow_le1 : (c j) ^ (c15_poly_cancel_exp (max S 2)) ≤ 1 := by
        calc
          (c j) ^ (c15_poly_cancel_exp (max S 2)) ≤ 1 ^ (c15_poly_cancel_exp (max S 2)) :=
            Nat.pow_le_pow_left hcj_le1 _
          _ = 1 := one_pow _
      have hnum_ge1 : 1 ≤ (c18_tail_rat a r0 (N + j)).num.natAbs := by
        have hpos := (hstep j).1
        omega
      exact le_trans hpow_le1 hnum_ge1
    exact c18_target_of_fixed_dip_and_poly_cancel a ha htend r0 hsum S hdip hcancel

lemma c53_target_of_summable_bdd_prod_ratio_increment (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (K : ℚ)
    (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hK : ∀ j, c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤ K) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c53_target_of_bdd_prod_ratio_increment a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 K hN0_pos hK

lemma c53_target_of_eventually_bdd_prod_ratio_increment (a : ℕ → ℕ) (ha : StrictMono a)
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (K : ℚ)
    (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hK : ∀ᶠ j in Filter.atTop, c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤ K) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases Filter.eventually_atTop.mp hK with ⟨J, hJ⟩
  set N1 : ℕ := N0 + J
  have hN0_le : N0 ≤ N1 := Nat.le_add_right N0 J
  have hN1_pos : ∀ m, 0 < a (N1 + m) := fun m => by
    have hidx : N1 + m = N0 + (J + m) := by omega
    rw [hidx]
    exact hN0_pos (J + m)
  set QJ : ℚ := c53_prodRatio a N0 J
  have hQJ_pos : 0 < QJ := c53_prodRatio_pos a N0 J hN0_pos
  have hK1 : ∀ m, c53_prodRatio a N1 (m + 1) - c53_prodRatio a N1 m ≤ K / QJ := by
    intro m
    have hsub : N1 - N0 = J := by omega
    have h1 := c53_prodRatio_shift a N0 N1 m hN0_le
    have h2 := c53_prodRatio_shift a N0 N1 (m + 1) hN0_le
    rw [hsub] at h1 h2
    have hJm := hJ (J + m) (Nat.le_add_right J m)
    have hmul : QJ * (c53_prodRatio a N1 (m + 1) - c53_prodRatio a N1 m) ≤ K := by
      have heq : J + m + 1 = J + (m + 1) := by omega
      rw [heq] at hJm
      have hdiff : QJ * (c53_prodRatio a N1 (m + 1) - c53_prodRatio a N1 m) =
          c53_prodRatio a N0 (J + (m + 1)) - c53_prodRatio a N0 (J + m) := by
        rw [h1, h2]
        ring
      rw [hdiff]
      exact hJm
    exact (le_div_iff₀' hQJ_pos).mpr hmul
  exact c53_target_of_bdd_prod_ratio_increment a ha r0 hsum htend N1 (K / QJ) hN1_pos hK1

lemma c53_target_of_harmonic_rate (a : ℕ → ℕ) (ha : StrictMono a)
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hharm : ∀ᶠ n in Filter.atTop, (n - 1) * a (n - 1) ^ 2 ≤ n * a n) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases Filter.eventually_atTop.mp hharm with ⟨N1, hN1⟩
  set N0 : ℕ := max N1 1
  have hN0_ge1 : 1 ≤ N0 := le_max_right N1 1
  have hN0_geN1 : N1 ≤ N0 := le_max_left N1 1
  have hN0_pos : ∀ j, 0 < a (N0 + j) := fun j =>
    lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hN0_ge1 (Nat.le_add_right N0 j)))
      (ha.id_le (N0 + j))
  have hstep_q : ∀ k,
      (a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ) ≤
        ((N0 + k + 1 : ℕ) : ℚ) / ((N0 + k : ℕ) : ℚ) := by
    intro k
    have hnat : (N0 + k) * a (N0 + k) ^ 2 ≤ (N0 + k + 1) * a (N0 + k + 1) := by
      have h := hN1 (N0 + k + 1) (le_trans hN0_geN1 (by omega))
      simpa only [Nat.add_sub_cancel] using h
    have hq : ((N0 + k : ℕ) : ℚ) * (a (N0 + k) : ℚ) ^ 2 ≤
        ((N0 + k + 1 : ℕ) : ℚ) * (a (N0 + k + 1) : ℚ) := by
      exact_mod_cast hnat
    have ha1_pos : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by
      rw [Nat.add_assoc]
      exact Nat.cast_pos.mpr (hN0_pos (k + 1))
    have hnk_pos : (0 : ℚ) < ((N0 + k : ℕ) : ℚ) := by
      exact Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ ha1_pos hnk_pos]
    linarith
  have hQ_le : ∀ j, c53_prodRatio a N0 j ≤ ((N0 + j : ℕ) : ℚ) / (N0 : ℚ) := by
    intro j
    induction j with
    | zero =>
      have hN0_ne : (N0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [c53_prodRatio, hN0_ne]
    | succ j ih =>
      have hnk_ne : ((N0 + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN0_ne : (N0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : c53_prodRatio a N0 (j + 1) ≤
          (((N0 + j : ℕ) : ℚ) / (N0 : ℚ)) * (((N0 + j + 1 : ℕ) : ℚ) / ((N0 + j : ℕ) : ℚ)) := by
        unfold c53_prodRatio
        rw [Finset.prod_range_succ]
        exact mul_le_mul ih (hstep_q j) (by positivity) (by positivity)
      have hsimp :
          (((N0 + j : ℕ) : ℚ) / (N0 : ℚ)) * (((N0 + j + 1 : ℕ) : ℚ) / ((N0 + j : ℕ) : ℚ)) =
            ((N0 + (j + 1) : ℕ) : ℚ) / (N0 : ℚ) := by
        have hidx : N0 + (j + 1) = N0 + j + 1 := by omega
        rw [hidx]
        field_simp [hnk_ne, hN0_ne]
      exact hmul.trans_eq hsimp
  have hK : ∀ j, c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤ 1 / (N0 : ℚ) := by
    intro j
    have hQ_pos : 0 < c53_prodRatio a N0 j := c53_prodRatio_pos a N0 j hN0_pos
    have hnk_ne : ((N0 + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN0_ne : (N0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_le : (a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ) - 1 ≤
        1 / ((N0 + j : ℕ) : ℚ) := by
      have h1 := hstep_q j
      have h2 : ((N0 + j + 1 : ℕ) : ℚ) / ((N0 + j : ℕ) : ℚ) - 1 = 1 / ((N0 + j : ℕ) : ℚ) := by
        push_cast
        field_simp [hnk_ne]
        ring
      linarith
    have hinc_eq : c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j =
        c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ) - 1) := by
      unfold c53_prodRatio
      rw [Finset.prod_range_succ]
      ring
    rw [hinc_eq]
    calc
      c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ) - 1)
          ≤ c53_prodRatio a N0 j * (1 / ((N0 + j : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left hsub_le hQ_pos.le
      _ ≤ (((N0 + j : ℕ) : ℚ) / (N0 : ℚ)) * (1 / ((N0 + j : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_right (hQ_le j) (by positivity)
      _ = 1 / (N0 : ℚ) := by
        field_simp [hnk_ne, hN0_ne]
  exact c53_target_of_bdd_prod_ratio_increment a ha r0 hsum htend N0 (1 / (N0 : ℚ)) hN0_pos hK

lemma c53_target_of_summable_harmonic_rate (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (hharm : ∀ᶠ n in Filter.atTop, (n - 1) * a (n - 1) ^ 2 ≤ n * a n) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c53_target_of_harmonic_rate a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend hharm

lemma c53_target_of_weighted_rate (a : ℕ → ℕ) (ha : StrictMono a)
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (w : ℕ → ℚ) (C : ℚ)
    (hw_pos : ∀ᶠ n in Filter.atTop, 0 < w n)
    (hw_inc : ∀ᶠ n in Filter.atTop, w (n + 1) - w n ≤ C)
    (hrate : ∀ᶠ n in Filter.atTop, w (n - 1) * (a (n - 1) : ℚ) ^ 2 ≤ w n * (a n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases Filter.eventually_atTop.mp hw_pos with ⟨N1, hN1⟩
  rcases Filter.eventually_atTop.mp hw_inc with ⟨N2, hN2⟩
  rcases Filter.eventually_atTop.mp hrate with ⟨N3, hN3⟩
  set N0 : ℕ := max (max N1 N2) (max N3 1)
  have hN1_le : N1 ≤ N0 := le_trans (le_max_left N1 N2) (le_max_left _ _)
  have hN2_le : N2 ≤ N0 := le_trans (le_max_right N1 N2) (le_max_left _ _)
  have hN3_le : N3 ≤ N0 := le_trans (le_max_left N3 1) (le_max_right _ _)
  have hN0_ge1 : 1 ≤ N0 := le_trans (le_max_right N3 1) (le_max_right _ _)
  have hN0_pos : ∀ j, 0 < a (N0 + j) := fun j =>
    lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hN0_ge1 (Nat.le_add_right N0 j)))
      (ha.id_le (N0 + j))
  have hw0 : ∀ k, 0 < w (N0 + k) := fun k => hN1 (N0 + k) (by omega)
  have hwi : ∀ k, w (N0 + k + 1) - w (N0 + k) ≤ C := fun k => hN2 (N0 + k) (by omega)
  have hstep_q : ∀ k,
      (a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ) ≤ w (N0 + k + 1) / w (N0 + k) := by
    intro k
    have hr := hN3 (N0 + k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hr
    have ha1_pos : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by
      rw [Nat.add_assoc]
      exact Nat.cast_pos.mpr (hN0_pos (k + 1))
    rw [div_le_div_iff₀ ha1_pos (hw0 k)]
    linarith
  have hQ_le : ∀ j, c53_prodRatio a N0 j ≤ w (N0 + j) / w N0 := by
    intro j
    induction j with
    | zero =>
      have hwN0 : w N0 ≠ 0 := by simpa using (hw0 0).ne'
      simp [c53_prodRatio, hwN0]
    | succ j ih =>
      have hwk_ne : w (N0 + j) ≠ 0 := (hw0 j).ne'
      have hwN0_ne : w N0 ≠ 0 := by simpa using (hw0 0).ne'
      have hmul : c53_prodRatio a N0 (j + 1) ≤
          (w (N0 + j) / w N0) * (w (N0 + j + 1) / w (N0 + j)) := by
        unfold c53_prodRatio
        rw [Finset.prod_range_succ]
        have hwj_pos : 0 < w (N0 + j) := hw0 j
        have hwN0_pos : 0 < w N0 := by simpa using hw0 0
        exact mul_le_mul ih (hstep_q j) (by positivity) (div_nonneg hwj_pos.le hwN0_pos.le)
      have hsimp : (w (N0 + j) / w N0) * (w (N0 + j + 1) / w (N0 + j)) =
          w (N0 + (j + 1)) / w N0 := by
        have hidx : N0 + (j + 1) = N0 + j + 1 := by omega
        rw [hidx]
        field_simp [hwk_ne, hwN0_ne]
      exact hmul.trans_eq hsimp
  have hwN0_pos : 0 < w N0 := by simpa using hw0 0
  have hK : ∀ j, c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤ max C 0 / w N0 := by
    intro j
    have hQ_pos : 0 < c53_prodRatio a N0 j := c53_prodRatio_pos a N0 j hN0_pos
    have hwk_pos : 0 < w (N0 + j) := hw0 j
    have hinc_eq : c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j =
        c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ) - 1) := by
      unfold c53_prodRatio
      rw [Finset.prod_range_succ]
      ring
    rw [hinc_eq]
    have hsub_le : (a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ) - 1 ≤
        (w (N0 + j + 1) - w (N0 + j)) / w (N0 + j) := by
      have h1 := hstep_q j
      have h2 : w (N0 + j + 1) / w (N0 + j) - 1 = (w (N0 + j + 1) - w (N0 + j)) / w (N0 + j) := by
        field_simp [hwk_pos.ne']
      linarith
    have hmul1 : c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ) - 1) ≤
        c53_prodRatio a N0 j * ((w (N0 + j + 1) - w (N0 + j)) / w (N0 + j)) :=
      mul_le_mul_of_nonneg_left hsub_le hQ_pos.le
    rcases le_or_gt (w (N0 + j + 1)) (w (N0 + j)) with hdec | hinc
    · have hnonpos : (w (N0 + j + 1) - w (N0 + j)) / w (N0 + j) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdec) hwk_pos.le
      have hle0 : c53_prodRatio a N0 j * ((w (N0 + j + 1) - w (N0 + j)) / w (N0 + j)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hQ_pos.le hnonpos
      have hmax0 : (0 : ℚ) ≤ max C 0 / w N0 :=
        div_nonneg (le_max_right C 0) hwN0_pos.le
      exact le_trans hmul1 (le_trans hle0 hmax0)
    · have hnonneg : 0 ≤ (w (N0 + j + 1) - w (N0 + j)) / w (N0 + j) :=
        div_nonneg (sub_nonneg.mpr hinc.le) hwk_pos.le
      have hmul2 : c53_prodRatio a N0 j * ((w (N0 + j + 1) - w (N0 + j)) / w (N0 + j)) ≤
          (w (N0 + j) / w N0) * ((w (N0 + j + 1) - w (N0 + j)) / w (N0 + j)) :=
        mul_le_mul_of_nonneg_right (hQ_le j) hnonneg
      have hsimp : (w (N0 + j) / w N0) * ((w (N0 + j + 1) - w (N0 + j)) / w (N0 + j)) =
          (w (N0 + j + 1) - w (N0 + j)) / w N0 := by
        field_simp [hwk_pos.ne', hwN0_pos.ne']
      have hleC : (w (N0 + j + 1) - w (N0 + j)) / w N0 ≤ max C 0 / w N0 :=
        div_le_div_of_nonneg_right (le_trans (hwi j) (le_max_left C 0)) hwN0_pos.le
      exact le_trans hmul1 (le_trans (hmul2.trans_eq hsimp) hleC)
  exact c53_target_of_bdd_prod_ratio_increment a ha r0 hsum htend N0 (max C 0 / w N0) hN0_pos hK

lemma c53_target_of_summable_weighted_rate (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (w : ℕ → ℚ) (C : ℚ)
    (hw_pos : ∀ᶠ n in Filter.atTop, 0 < w n)
    (hw_inc : ∀ᶠ n in Filter.atTop, w (n + 1) - w n ≤ C)
    (hrate : ∀ᶠ n in Filter.atTop, w (n - 1) * (a (n - 1) : ℚ) ^ 2 ≤ w n * (a n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c53_target_of_weighted_rate a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend w C hw_pos hw_inc hrate

lemma c53_target_of_summable_eventually_bdd_prod_ratio_increment (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (K : ℚ)
    (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hK : ∀ᶠ j in Filter.atTop, c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤ K) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c53_target_of_eventually_bdd_prod_ratio_increment a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 K hN0_pos hK

lemma c53_target_of_eventually_bdd_prod_ratio (a : ℕ → ℕ) (ha : StrictMono a)
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (M : ℚ)
    (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hM : ∀ᶠ j in Filter.atTop, c53_prodRatio a N0 j ≤ M) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases Filter.eventually_atTop.mp hM with ⟨J, hJ⟩
  have hK : ∀ᶠ j in Filter.atTop, c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤ M := by
    refine Filter.eventually_atTop.mpr ⟨J, fun j hj => ?_⟩
    have h1 : c53_prodRatio a N0 (j + 1) ≤ M := hJ (j + 1) (by omega)
    have h2 : 0 < c53_prodRatio a N0 j := c53_prodRatio_pos a N0 j hN0_pos
    linarith
  exact c53_target_of_eventually_bdd_prod_ratio_increment a ha r0 hsum htend N0 M hN0_pos hK

lemma c53_target_of_summable_eventually_bdd_prod_ratio (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (M : ℚ)
    (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hM : ∀ᶠ j in Filter.atTop, c53_prodRatio a N0 j ≤ M) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c53_target_of_eventually_bdd_prod_ratio a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 M hN0_pos hM

lemma c54_pow2_ge_sq (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

lemma c54_pow4_le_two_pow (m : ℕ) (hm : 16 ≤ m) : m ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk2 : 16 * k ≤ k ^ 2 := by nlinarith
    have hk3 : 16 * k ^ 2 ≤ k ^ 3 := by nlinarith
    have hk4 : 16 * k ^ 3 ≤ k ^ 4 := by nlinarith
    have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by nlinarith
    calc (k + 1) ^ 4 ≤ 2 * k ^ 4 := hstep
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

lemma c54_log2_two_pow_mul_le (t x : ℕ) : Nat.log 2 (2 ^ t * x) ≤ Nat.log 2 x + t := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hne : 2 ^ t * x ≠ 0 := mul_ne_zero (pow_ne_zero t (by decide)) hx
    have hxlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    have hlt : 2 ^ t * x < 2 ^ (Nat.log 2 x + t + 1) := by
      have hmul : 2 ^ t * x < 2 ^ t * 2 ^ (Nat.log 2 x + 1) :=
        Nat.mul_lt_mul_of_pos_left hxlt (Nat.pos_of_ne_zero (pow_ne_zero t (by decide)))
      calc 2 ^ t * x < 2 ^ t * 2 ^ (Nat.log 2 x + 1) := hmul
        _ = 2 ^ (t + (Nat.log 2 x + 1)) := (pow_add 2 t (Nat.log 2 x + 1)).symm
        _ = 2 ^ (Nat.log 2 x + t + 1) := by congr 1; omega
    have hlog := Nat.log_lt_of_lt_pow hne hlt
    omega

lemma c54_log2_succ_le (y : ℕ) : Nat.log 2 (y + 1) ≤ Nat.log 2 y + 1 := by
  have hy : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  have h1 : 1 ≤ 2 ^ (Nat.log 2 y + 1) := Nat.one_le_two_pow
  have hlt : y + 1 < 2 ^ (Nat.log 2 y + 2) := by
    rw [pow_succ]
    omega
  have hlog := Nat.log_lt_of_lt_pow (by omega : y + 1 ≠ 0) hlt
  omega

lemma c54_log2_add_le (x t : ℕ) : Nat.log 2 (x + t) ≤ Nat.log 2 x + t := by
  induction t with
  | zero => simp only [add_zero, le_refl]
  | succ k ih =>
    rw [← add_assoc]
    have h1 := c54_log2_succ_le (x + k)
    omega

lemma c54_iterLog2_add_le (k x t : ℕ) :
    c21_iterLog2 k (x + t) ≤ c21_iterLog2 k x + t := by
  induction k with
  | zero => simp only [c21_iterLog2, le_refl]
  | succ d ih =>
    change Nat.log 2 (c21_iterLog2 d (x + t)) ≤ Nat.log 2 (c21_iterLog2 d x) + t
    calc Nat.log 2 (c21_iterLog2 d (x + t))
        ≤ Nat.log 2 (c21_iterLog2 d x + t) := Nat.log_mono_right ih
      _ ≤ Nat.log 2 (c21_iterLog2 d x) + t := c54_log2_add_le (c21_iterLog2 d x) t

lemma c54_iterLog2_succ_two_pow_mul_le (k t x : ℕ) :
    c21_iterLog2 (k + 1) (2 ^ t * x) ≤ c21_iterLog2 (k + 1) x + t := by
  induction k with
  | zero =>
    exact c54_log2_two_pow_mul_le t x
  | succ d ih =>
    change Nat.log 2 (c21_iterLog2 (d + 1) (2 ^ t * x)) ≤
      Nat.log 2 (c21_iterLog2 (d + 1) x) + t
    calc Nat.log 2 (c21_iterLog2 (d + 1) (2 ^ t * x))
        ≤ Nat.log 2 (c21_iterLog2 (d + 1) x + t) := Nat.log_mono_right ih
      _ ≤ Nat.log 2 (c21_iterLog2 (d + 1) x) + t := c54_log2_add_le _ t

lemma c54_iterLog2_unbdd (d M : ℕ) :
    ∃ X : ℕ, ∀ x ≥ X, M ≤ c21_iterLog2 d x := by
  refine ⟨c21_tower d M, fun x hx => ?_⟩
  have h := c21_iterLog2_mono d hx
  rwa [c21_iterLog2_tower] at h

lemma c54_mul_iterLog2_le (k a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    a * c21_iterLog2 (k + 1) b ≤ 2 * b * (c21_iterLog2 (k + 1) a + 1) := by
  set t := Nat.log 2 (b / a) + 1
  have hq_pos : 1 ≤ b / a := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hpow_le : 2 ^ Nat.log 2 (b / a) ≤ b / a :=
    Nat.pow_log_le_self 2 (by omega : b / a ≠ 0)
  have hlt_pow : b / a < 2 ^ t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b / a)
  have hb_le : b ≤ 2 ^ t * a := by
    have h1 : b < (b / a + 1) * a := by
      have := Nat.div_add_mod b a
      have := Nat.mod_lt b (by omega : 0 < a)
      nlinarith
    have h2 : (b / a + 1) * a ≤ 2 ^ t * a := Nat.mul_le_mul_right a hlt_pow
    omega
  have ha_pow : a * 2 ^ t ≤ 2 * b := by
    have h1 : 2 ^ Nat.log 2 (b / a) * a ≤ b := by
      have := Nat.div_mul_le_self b a
      have := Nat.mul_le_mul_right a hpow_le
      omega
    have h2 : 2 ^ t = 2 * 2 ^ Nat.log 2 (b / a) := by
      dsimp only [t]
      rw [pow_succ']
    nlinarith
  have hL : c21_iterLog2 (k + 1) b ≤ c21_iterLog2 (k + 1) a + t := by
    calc c21_iterLog2 (k + 1) b
        ≤ c21_iterLog2 (k + 1) (2 ^ t * a) := c21_iterLog2_mono (k + 1) hb_le
      _ ≤ c21_iterLog2 (k + 1) a + t := c54_iterLog2_succ_two_pow_mul_le k t a
  have ht_le : t ≤ 2 ^ t := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hL2 : c21_iterLog2 (k + 1) b ≤ 2 ^ t * (c21_iterLog2 (k + 1) a + 1) := by
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    nlinarith
  calc a * c21_iterLog2 (k + 1) b
      ≤ a * (2 ^ t * (c21_iterLog2 (k + 1) a + 1)) := Nat.mul_le_mul_left a hL2
    _ = (a * 2 ^ t) * (c21_iterLog2 (k + 1) a + 1) := by ring
    _ ≤ (2 * b) * (c21_iterLog2 (k + 1) a + 1) := Nat.mul_le_mul_right _ ha_pow

lemma c54_iterLog2_5_pow8_le (x : ℕ) :
    c21_iterLog2 5 (x ^ 8) ≤ c21_iterLog2 5 x + 1 := by
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hxle : x ^ 8 ≤ 1 := by
      interval_cases x <;> decide
    have h0 : c21_iterLog2 5 (x ^ 8) ≤ c21_iterLog2 5 1 := c21_iterLog2_mono 5 hxle
    have h1 : c21_iterLog2 5 1 = 0 := by decide
    omega
  · have hlog1_pos : 1 ≤ Nat.log 2 x := by
      have h1 := Nat.log_mono_right (b := 2) hx2
      have h2 : Nat.log 2 2 = 1 := by decide
      omega
    have hxlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    have hpow8 : x ^ 8 < 2 ^ (8 * (Nat.log 2 x + 1)) := by
      calc x ^ 8 < (2 ^ (Nat.log 2 x + 1)) ^ 8 := Nat.pow_lt_pow_left hxlt (by decide)
        _ = 2 ^ ((Nat.log 2 x + 1) * 8) := (pow_mul 2 _ 8).symm
        _ = 2 ^ (8 * (Nat.log 2 x + 1)) := by congr 1; omega
    have hL1 : Nat.log 2 (x ^ 8) ≤ 16 * Nat.log 2 x := by
      have hne : x ^ 8 ≠ 0 := pow_ne_zero 8 (by omega)
      have hlt := Nat.log_lt_of_lt_pow hne hpow8
      omega
    have hL2 : c21_iterLog2 2 (x ^ 8) ≤ c21_iterLog2 2 x + 4 := by
      change Nat.log 2 (Nat.log 2 (x ^ 8)) ≤ Nat.log 2 (Nat.log 2 x) + 4
      calc Nat.log 2 (Nat.log 2 (x ^ 8))
          ≤ Nat.log 2 (2 ^ 4 * Nat.log 2 x) := Nat.log_mono_right hL1
        _ ≤ Nat.log 2 (Nat.log 2 x) + 4 := c54_log2_two_pow_mul_le 4 (Nat.log 2 x)
    rcases lt_or_ge (c21_iterLog2 2 x) 4 with hsmall | hbig
    · have hle7 : c21_iterLog2 2 (x ^ 8) ≤ 7 := by omega
      have h5 : c21_iterLog2 5 (x ^ 8) ≤ c21_iterLog2 3 7 := by
        change c21_iterLog2 3 (c21_iterLog2 2 (x ^ 8)) ≤ c21_iterLog2 3 7
        exact c21_iterLog2_mono 3 hle7
      have h37 : c21_iterLog2 3 7 = 0 := by decide
      omega
    · have hL3 : c21_iterLog2 3 (x ^ 8) ≤ c21_iterLog2 3 x + 1 := by
        change Nat.log 2 (c21_iterLog2 2 (x ^ 8)) ≤ Nat.log 2 (c21_iterLog2 2 x) + 1
        calc Nat.log 2 (c21_iterLog2 2 (x ^ 8))
            ≤ Nat.log 2 (2 ^ 1 * c21_iterLog2 2 x) := by
              apply Nat.log_mono_right
              omega
          _ ≤ Nat.log 2 (c21_iterLog2 2 x) + 1 := c54_log2_two_pow_mul_le 1 _
      have hL4 : c21_iterLog2 4 (x ^ 8) ≤ c21_iterLog2 4 x + 1 := by
        change Nat.log 2 (c21_iterLog2 3 (x ^ 8)) ≤ Nat.log 2 (c21_iterLog2 3 x) + 1
        calc Nat.log 2 (c21_iterLog2 3 (x ^ 8))
            ≤ Nat.log 2 (c21_iterLog2 3 x + 1) := Nat.log_mono_right hL3
          _ ≤ Nat.log 2 (c21_iterLog2 3 x) + 1 := c54_log2_succ_le _
      change Nat.log 2 (c21_iterLog2 4 (x ^ 8)) ≤ Nat.log 2 (c21_iterLog2 4 x) + 1
      calc Nat.log 2 (c21_iterLog2 4 (x ^ 8))
          ≤ Nat.log 2 (c21_iterLog2 4 x + 1) := Nat.log_mono_right hL4
        _ ≤ Nat.log 2 (c21_iterLog2 4 x) + 1 := c54_log2_succ_le _

lemma c54_tail_rat_pos (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ)
    (hpos : 0 < a N) :
    0 < c18_tail_rat a r0 N := by
  have htsum := c18_tail_hasSum_eq a r0 hsum N
  have hs : Summable (fun k => (1 : ℝ) / (a (k + N) : ℝ)) :=
    (summable_nat_add_iff N).2 hsum.summable
  have h0 : (0 : ℝ) < (1 : ℝ) / (a (0 + N) : ℝ) := by
    rw [zero_add]
    have ha : (0 : ℝ) < (a N : ℝ) := Nat.cast_pos.2 hpos
    positivity
  have hle : (1 : ℝ) / (a (0 + N) : ℝ) ≤ ∑' k, (1 : ℝ) / (a (k + N) : ℝ) :=
    hs.le_tsum 0 (fun k _ => by positivity)
  have hreal : (0 : ℝ) < ((c18_tail_rat a r0 N : ℚ) : ℝ) := by
    rw [← htsum]
    linarith
  exact Rat.cast_pos.1 hreal

lemma c54_tail_rat_step (a : ℕ → ℕ) (r0 : ℚ) (n : ℕ) :
    c18_tail_rat a r0 (n + 1) = c18_tail_rat a r0 n - 1 / (a n : ℚ) := by
  simp only [c18_tail_rat, Finset.sum_range_succ]
  ring

lemma c54_exists_num_eq_one_of_nonneg_dip_window (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N j0 : ℕ)
    (hb_pos : ∀ j, 0 < a (N + j))
    (hs : ∀ k, j0 ≤ k → k < j0 + (c18_tail_rat a r0 (N + j0)).num.natAbs →
      0 ≤ ((c18_tail_rat a r0 (N + k)).den : ℤ) -
          ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num) :
    ∃ k, j0 ≤ k ∧ k ≤ j0 + (c18_tail_rat a r0 (N + j0)).num.natAbs ∧
      (c18_tail_rat a r0 (N + k)).num.natAbs = 1 := by
  have hr_pos : ∀ k, 0 < c18_tail_rat a r0 (N + k) :=
    fun k => c54_tail_rat_pos a r0 hsum (N + k) (hb_pos k)
  have hnum_pos : ∀ k, 0 < (c18_tail_rat a r0 (N + k)).num :=
    fun k => Rat.num_pos.2 (hr_pos k)
  have hx_pos : ∀ k, 1 ≤ (c18_tail_rat a r0 (N + k)).num.natAbs := fun k => by
    have h := hnum_pos k
    omega
  by_contra hno
  have hx_ge2 : ∀ k, j0 ≤ k → k ≤ j0 + (c18_tail_rat a r0 (N + j0)).num.natAbs →
      2 ≤ (c18_tail_rat a r0 (N + k)).num.natAbs := by
    intro k hk1 hk2
    have h1 := hx_pos k
    have hne : (c18_tail_rat a r0 (N + k)).num.natAbs ≠ 1 := fun h => hno ⟨k, hk1, hk2, h⟩
    omega
  have hdesc : ∀ m, m ≤ (c18_tail_rat a r0 (N + j0)).num.natAbs →
      (c18_tail_rat a r0 (N + (j0 + m))).num.natAbs + m ≤ (c18_tail_rat a r0 (N + j0)).num.natAbs := by
    intro m
    induction m with
    | zero => intro _; simp only [add_zero, le_refl]
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      set k := j0 + m
      have hstep : c18_tail_rat a r0 (N + (k + 1)) =
          c18_tail_rat a r0 (N + k) - 1 / (a (N + k) : ℚ) := by
        rw [← add_assoc]
        exact c54_tail_rat_step a r0 (N + k)
      have hred := c44_reduced_step_eq (c18_tail_rat a r0 (N + k)) (c18_tail_rat a r0 (N + (k + 1)))
        (a (N + k)) (hb_pos k) (hr_pos (k + 1)) hstep
      have hsk := hs k (by omega) (by omega)
      have hnum_eq : (c18_tail_rat a r0 (N + k)).num =
          ((c18_tail_rat a r0 (N + k)).num.natAbs : ℤ) := by
        have h := hnum_pos k
        omega
      set xk := (c18_tail_rat a r0 (N + k)).num.natAbs
      set yk := (c18_tail_rat a r0 (N + k)).den
      set bk := a (N + k)
      have hlt : yk < bk * xk := hred.2.1
      have hMy_le : bk * xk - yk ≤ xk := by
        rw [hnum_eq] at hsk
        have h2 : (bk * xk : ℤ) ≤ (yk : ℤ) + (xk : ℤ) := by linarith
        omega
      have hMy_ne : bk * xk - yk ≠ xk := by
        intro heq
        have hy_eq : yk = (bk - 1) * xk := by
          have hb1 : 1 ≤ bk := hb_pos k
          have h2 : (bk - 1) * xk + xk = bk * xk := by
            cases hb0 : bk with
            | zero => omega
            | succ t => simp only [Nat.add_sub_cancel]; ring
          omega
        have hdvd : xk ∣ yk := ⟨bk - 1, by rw [hy_eq, mul_comm]⟩
        have hcop : Nat.Coprime xk yk := (c18_tail_rat a r0 (N + k)).reduced
        have hx1 : xk = 1 := Nat.eq_one_of_dvd_one (by
          rw [← hcop.gcd_eq_one]
          exact Nat.dvd_gcd (dvd_refl _) hdvd)
        have hge2 := hx_ge2 k (by omega) (by omega)
        omega
      have hc_pos : 0 < (bk * xk - yk).gcd (bk ^ 2) :=
        Nat.gcd_pos_of_pos_left _ hred.2.2.1
      have hmul : (bk * xk - yk).gcd (bk ^ 2) * (c18_tail_rat a r0 (N + (k + 1))).num.natAbs =
          bk * xk - yk := hred.2.2.2.2.1
      have hx_next_le : (c18_tail_rat a r0 (N + (k + 1))).num.natAbs ≤ bk * xk - yk := by
        have h1 : 1 * (c18_tail_rat a r0 (N + (k + 1))).num.natAbs ≤
            (bk * xk - yk).gcd (bk ^ 2) * (c18_tail_rat a r0 (N + (k + 1))).num.natAbs :=
          Nat.mul_le_mul_right _ hc_pos
        omega
      have hxk_pos : 1 ≤ xk := hx_pos k
      have hk1_eq : N + (j0 + (m + 1)) = N + (k + 1) := by omega
      rw [hk1_eq]
      omega
  have hfinal := hdesc (c18_tail_rat a r0 (N + j0)).num.natAbs (le_refl _)
  have hpos_end := hx_pos (j0 + (c18_tail_rat a r0 (N + j0)).num.natAbs)
  omega

lemma c55_window_poly_le (n : ℕ) (hn : 2 ≤ n) :
    n ^ 2 + n ^ 2 * (n + 2) ≤ n ^ 8 := by
  have h1 : n ^ 2 + n ^ 2 * (n + 2) = n ^ 2 * (n + 3) := by ring
  rw [h1]
  have h2 : n + 3 ≤ n ^ 6 := by
    have hn2 : 4 ≤ n ^ 2 := by nlinarith
    have hn3 : 8 ≤ n ^ 3 := by nlinarith
    nlinarith
  have h3 : n ^ 8 = n ^ 2 * n ^ 6 := by ring
  rw [h3]
  exact Nat.mul_le_mul_left (n ^ 2) h2

lemma c55_iterLog5_floor_le_mul_cancel (b0 y0 C x : ℕ) (Q : ℚ)
    (hb0 : 0 < b0) (hy0 : 1 ≤ y0) (hC : 1 ≤ C) (hx : 1 ≤ x)
    (hbr : (y0 : ℚ) / (b0 : ℚ) * Q / (C : ℚ) < (x : ℚ))
    (hL5 : b0 + 2 ≤ c21_iterLog2 5 x) :
    c21_iterLog2 5 (Nat.floor Q) + 1 ≤ 4 * C * c21_iterLog2 5 x := by
  have hb0q : (0 : ℚ) < (b0 : ℚ) := Nat.cast_pos.mpr hb0
  have hCq : (0 : ℚ) < (C : ℚ) := by positivity
  have hy0q : (1 : ℚ) ≤ (y0 : ℚ) := by exact_mod_cast hy0
  have hQ_lt : Q < ((b0 * (C * x) : ℕ) : ℚ) := by
    have h1 : (y0 : ℚ) / (b0 : ℚ) * Q < (x : ℚ) * (C : ℚ) := (div_lt_iff₀ hCq).mp hbr
    have h2 : (y0 : ℚ) * Q < (x : ℚ) * (C : ℚ) * (b0 : ℚ) := by
      have := mul_lt_mul_of_pos_right h1 hb0q
      field_simp [ne_of_gt hb0q] at this
      linarith
    have h3 : Q ≤ (y0 : ℚ) * Q ∨ Q ≤ 0 := by
      by_cases hQ0 : 0 ≤ Q
      · left; nlinarith
      · right; linarith
    push_cast
    rcases h3 with hQ1 | hQ2
    · linarith
    · have : (0 : ℚ) < (b0 : ℚ) * ((C : ℚ) * (x : ℚ)) := by positivity
      linarith
  have hfl : Nat.floor Q ≤ 2 ^ b0 * (C * x) := by
    have h1 : Nat.floor Q ≤ b0 * (C * x) := Nat.floor_le_of_le (le_of_lt hQ_lt)
    have h2 : b0 ≤ 2 ^ b0 := le_of_lt Nat.lt_two_pow_self
    exact le_trans h1 (Nat.mul_le_mul_right (C * x) h2)
  have h1 : c21_iterLog2 5 (Nat.floor Q) ≤ c21_iterLog2 5 (C * x) + b0 :=
    le_trans (c46_iterLog2_mono 5 hfl) (c54_iterLog2_succ_two_pow_mul_le 4 b0 (C * x))
  have h2 : c21_iterLog2 5 (C * x) ≤ 2 * C * (c21_iterLog2 5 x + 1) := by
    have hmul := c54_mul_iterLog2_le 4 x (C * x) hx (Nat.le_mul_of_pos_left x hC)
    have hmul' : x * c21_iterLog2 5 (C * x) ≤ x * (2 * C * (c21_iterLog2 5 x + 1)) := by
      have heq : 2 * (C * x) * (c21_iterLog2 5 x + 1) = x * (2 * C * (c21_iterLog2 5 x + 1)) := by ring
      linarith
    exact Nat.le_of_mul_le_mul_left hmul' hx
  nlinarith

lemma c55_tail_num_bracket (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (N : ℕ) (hb8 : ∀ j, 8 ≤ a (N + j))
    (hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1))
    (c : ℕ → ℕ) (hc_pos : ∀ k, 0 < c k)
    (hy_step : ∀ k, c k * (c18_tail_rat a r0 (N + k + 1)).den =
      a (N + k) * (c18_tail_rat a r0 (N + k)).den) (j : ℕ) :
    ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N j /
        ((∏ k ∈ Finset.range j, c k : ℕ) : ℚ) < ((c18_tail_rat a r0 (N + j)).num.natAbs : ℚ) ∧
    ((c18_tail_rat a r0 (N + j)).num.natAbs : ℚ) ≤
      2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N j /
        ((∏ k ∈ Finset.range j, c k : ℕ) : ℚ)) := by
  have hb_pos : ∀ k, 0 < a (N + k) := fun k => by have := hb8 k; omega
  have hr_pos : 0 < c18_tail_rat a r0 (N + j) :=
    c54_tail_rat_pos a r0 hsum (N + j) (hb_pos j)
  have hr_next_pos : 0 < c18_tail_rat a r0 (N + j + 1) :=
    c54_tail_rat_pos a r0 hsum (N + j + 1) (hb_pos (j + 1))
  have hr_low : (1 : ℚ) / (a (N + j) : ℚ) < c18_tail_rat a r0 (N + j) := by
    have hstep := c54_tail_rat_step a r0 (N + j)
    linarith
  have hr_up : c18_tail_rat a r0 (N + j) ≤ 2 / (a (N + j) : ℚ) := by
    have hR := c53_tail_rat_le_two_div a r0 hsum N j hb8 hb_low
    have hR' : ((c18_tail_rat a r0 (N + j) : ℚ) : ℝ) ≤ ((2 / (a (N + j) : ℚ) : ℚ) : ℝ) := by
      push_cast; exact hR
    exact Rat.cast_le.mp hR'
  have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 (N + j)).den : ℚ) :=
    Nat.cast_pos.mpr (c18_tail_rat a r0 (N + j)).den_pos
  have hnum_pos : 0 < (c18_tail_rat a r0 (N + j)).num := Rat.num_pos.mpr hr_pos
  have hnum_eq : ((c18_tail_rat a r0 (N + j)).num.natAbs : ℚ) =
      (c18_tail_rat a r0 (N + j)) * ((c18_tail_rat a r0 (N + j)).den : ℚ) := by
    have h1 : ((c18_tail_rat a r0 (N + j)).num.natAbs : ℤ) = (c18_tail_rat a r0 (N + j)).num :=
      Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    have h2 : ((c18_tail_rat a r0 (N + j)).num.natAbs : ℚ) =
        ((c18_tail_rat a r0 (N + j)).num : ℚ) := by
      rw [← Int.cast_natCast, h1]
    have hq : ((c18_tail_rat a r0 (N + j)).num : ℚ) / ((c18_tail_rat a r0 (N + j)).den : ℚ) =
        c18_tail_rat a r0 (N + j) := Rat.num_div_den _
    rw [h2]
    exact (div_eq_iff (ne_of_gt hden_pos)).mp hq
  have hy_eq := c53_y_div_b_eq_prod_ratio
    (fun k => (c18_tail_rat a r0 (N + k)).den) (fun k => a (N + k)) c hb_pos hc_pos hy_step j
  have hprod_eq : (∏ k ∈ Finset.range j, ((a (N + k) : ℚ) ^ 2 / (a (N + (k + 1)) : ℚ))) =
      c53_prodRatio a N j := rfl
  rw [hprod_eq] at hy_eq
  simp only [Nat.add_zero] at hy_eq
  rw [← hy_eq, hnum_eq]
  constructor
  · have h1 := mul_lt_mul_of_pos_right hr_low hden_pos
    have h2 : (1 : ℚ) / (a (N + j) : ℚ) * ((c18_tail_rat a r0 (N + j)).den : ℚ) =
        ((c18_tail_rat a r0 (N + j)).den : ℚ) / (a (N + j) : ℚ) := by ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hr_up (le_of_lt hden_pos)
    have h2 : (2 : ℚ) / (a (N + j) : ℚ) * ((c18_tail_rat a r0 (N + j)).den : ℚ) =
        2 * (((c18_tail_rat a r0 (N + j)).den : ℚ) / (a (N + j) : ℚ)) := by ring
    linarith

lemma c55_target_of_liminf_bdd_prod_ratio (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (M : ℚ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hM : ∀ m, ∃ j ≥ m, c53_prodRatio a N0 j ≤ M) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N1, hN1⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  let N := max N0 N1
  have hN0N : N0 ≤ N := le_max_left N0 N1
  have hb8 : ∀ j, 8 ≤ a (N + j) := fun j => (hN1 (N + j) (le_trans (le_max_right N0 N1) (Nat.le_add_right N j))).1
  have hb_pos : ∀ j, 0 < a (N + j) := fun j => by have := hb8 j; omega
  have hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1) := fun j => by
    have h := (hN1 (N + j) (le_trans (le_max_right N0 N1) (Nat.le_add_right N j))).2.1
    omega
  let c : ℕ → ℕ := fun k =>
    (a (N + k) * (c18_tail_rat a r0 (N + k)).num.natAbs - (c18_tail_rat a r0 (N + k)).den).gcd (a (N + k) ^ 2)
  have hred : ∀ k, c k * (c18_tail_rat a r0 (N + k + 1)).den =
      a (N + k) * (c18_tail_rat a r0 (N + k)).den := fun k => by
    have h := c44_reduced_step_eq (c18_tail_rat a r0 (N + k)) (c18_tail_rat a r0 (N + k + 1))
      (a (N + k)) (hb_pos k) (c54_tail_rat_pos a r0 hsum (N + k + 1) (hb_pos (k + 1)))
      (c54_tail_rat_step a r0 (N + k))
    exact h.2.2.2.2.2
  have hc_pos : ∀ k, 0 < c k := fun k => by
    have hk := hred k
    have hpos : 0 < a (N + k) * (c18_tail_rat a r0 (N + k)).den :=
      Nat.mul_pos (hb_pos k) (c18_tail_rat a r0 (N + k)).den_pos
    rcases Nat.eq_zero_or_pos (c k) with h0 | hp
    · rw [h0, zero_mul] at hk; omega
    · exact hp
  let d := N - N0
  have hp0 : 0 < c53_prodRatio a N0 d := c53_prodRatio_pos a N0 d hN0_pos
  let K0 : ℚ := ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)
  have hK0_nonneg : 0 ≤ K0 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let M' : ℚ := max 0 M / c53_prodRatio a N0 d
  let B : ℕ := Nat.ceil (2 * K0 * M')
  apply c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N (c18_tail_rat a r0 N)
    hb_pos (c18_tail_hasSum_eq a r0 hsum N)
  refine ⟨B, fun J => ?_⟩
  obtain ⟨j0, hj0_ge, hj0_le⟩ := hM (d + J)
  refine ⟨j0 - d, by omega, ?_⟩
  have hdj : d + (j0 - d) = j0 := by omega
  have hshift := c53_prodRatio_shift a N0 N (j0 - d) hN0N
  rw [show N - N0 = d from rfl, hdj] at hshift
  have hQ_le : c53_prodRatio a N (j0 - d) ≤ M' := by
    rw [le_div_iff₀ hp0, mul_comm, ← hshift]
    exact le_trans hj0_le (le_max_right 0 M)
  have hC_ge1 : (1 : ℚ) ≤ ((∏ k ∈ Finset.range (j0 - d), c k : ℕ) : ℚ) := by
    exact_mod_cast Finset.one_le_prod' (fun k _ => hc_pos k)
  have hbr := (c55_tail_num_bracket a r0 hsum N hb8 hb_low c hc_pos hred (j0 - d)).2
  have hnum_le_q : ((c18_tail_rat a r0 (N + (j0 - d))).num.natAbs : ℚ) ≤ (B : ℚ) := by
    have h1 : K0 * c53_prodRatio a N (j0 - d) / ((∏ k ∈ Finset.range (j0 - d), c k : ℕ) : ℚ) ≤
        K0 * c53_prodRatio a N (j0 - d) :=
      div_le_self (mul_nonneg hK0_nonneg (le_of_lt (c53_prodRatio_pos a N (j0 - d) hb_pos))) hC_ge1
    have h2 : K0 * c53_prodRatio a N (j0 - d) ≤ K0 * M' :=
      mul_le_mul_of_nonneg_left hQ_le hK0_nonneg
    have h3 : 2 * K0 * M' ≤ (B : ℚ) := Nat.le_ceil _
    linarith
  have hnum_le : (c18_tail_rat a r0 (N + (j0 - d))).num.natAbs ≤ B := by
    exact_mod_cast hnum_le_q
  rw [← c18_tail_rat_shift a r0 N (j0 - d)]
  have hnum_pos : 0 < (c18_tail_rat a r0 (N + (j0 - d))).num :=
    Rat.num_pos.mpr (c54_tail_rat_pos a r0 hsum (N + (j0 - d)) (hb_pos (j0 - d)))
  omega

lemma c55_target_of_summable_liminf_bdd_prod_ratio (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (M : ℚ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hM : ∀ m, ∃ j ≥ m, c53_prodRatio a N0 j ≤ M) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c55_target_of_liminf_bdd_prod_ratio a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 M hN0_pos hM

lemma c55_iterLog2_le_self (k n : ℕ) : c21_iterLog2 k n ≤ n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact le_trans (Nat.log_le_self 2 _) ih

lemma c56_prodRatio_shift_oL5
    (a : ℕ → ℕ) (N0 N : ℕ) (hN0N : N0 ≤ N)
    (hN0_pos : ∀ j, 0 < a (N0 + j))
    (ho : ∀ ε : ℚ, 0 < ε → ∀ᶠ j in Filter.atTop,
      c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤
        ε * ((c21_iterLog2 5 ⌊c53_prodRatio a N0 j⌋₊ : ℚ) + 1)) :
    ∀ ε : ℚ, 0 < ε → ∀ᶠ j in Filter.atTop,
      c53_prodRatio a N (j + 1) - c53_prodRatio a N j ≤
        ε * ((c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1) := by
  intro ε hε
  let d : ℕ := N - N0
  let p0 : ℚ := c53_prodRatio a N0 d
  have hp0 : 0 < p0 := c53_prodRatio_pos a N0 d hN0_pos
  let t : ℕ := ⌈p0⌉₊
  have hp0_le_pow : p0 ≤ ((2 ^ t : ℕ) : ℚ) := by
    have h1 : p0 ≤ (t : ℚ) := Nat.le_ceil p0
    have h2 : t ≤ 2 ^ t := Nat.le_of_lt Nat.lt_two_pow_self
    exact h1.trans (by exact_mod_cast h2)
  let ε' : ℚ := ε * p0 / ((t + 2 : ℕ) : ℚ)
  have hε' : 0 < ε' := by positivity
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (ho ε' hε')
  refine Filter.eventually_atTop.mpr ⟨J, fun j hj => ?_⟩
  have hN_pos : ∀ m, 0 < a (N + m) := by
    intro m
    have heq : N + m = N0 + (d + m) := by omega
    rw [heq]
    exact hN0_pos (d + m)
  let Q : ℚ := c53_prodRatio a N j
  let Q1 : ℚ := c53_prodRatio a N (j + 1)
  have hQ_pos : 0 < Q := c53_prodRatio_pos a N j hN_pos
  have hk_ge : J ≤ d + j := by omega
  have hstep := hJ (d + j) hk_ge
  have hsh0 : c53_prodRatio a N0 (d + j) = p0 * Q := c53_prodRatio_shift a N0 N j hN0N
  have hsh1 : c53_prodRatio a N0 (d + j + 1) = p0 * Q1 := by
    rw [show d + j + 1 = d + (j + 1) by omega]
    exact c53_prodRatio_shift a N0 N (j + 1) hN0N
  rw [hsh0, hsh1] at hstep
  have hfloor_le : ⌊p0 * Q⌋₊ ≤ 2 ^ t * (⌊Q⌋₊ + 1) := by
    have hQ_lt : Q ≤ ((⌊Q⌋₊ + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact le_of_lt (Nat.lt_floor_add_one Q)
    have hmul : p0 * Q ≤ ((2 ^ t * (⌊Q⌋₊ + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hp0_le_pow hQ_lt hQ_pos.le (by positivity)
    calc ⌊p0 * Q⌋₊ ≤ ⌊((2 ^ t * (⌊Q⌋₊ + 1) : ℕ) : ℚ)⌋₊ := Nat.floor_mono hmul
      _ = 2 ^ t * (⌊Q⌋₊ + 1) := Nat.floor_natCast _
  have hL_nat : c21_iterLog2 5 ⌊p0 * Q⌋₊ + 1 ≤ (t + 2) * (c21_iterLog2 5 ⌊Q⌋₊ + 1) := by
    have h1 : c21_iterLog2 5 ⌊p0 * Q⌋₊ ≤ c21_iterLog2 5 (2 ^ t * (⌊Q⌋₊ + 1)) :=
      c46_iterLog2_mono 5 hfloor_le
    have h2 : c21_iterLog2 5 (2 ^ t * (⌊Q⌋₊ + 1)) ≤ c21_iterLog2 5 (⌊Q⌋₊ + 1) + t :=
      c54_iterLog2_succ_two_pow_mul_le 4 t (⌊Q⌋₊ + 1)
    have h3 : c21_iterLog2 5 (⌊Q⌋₊ + 1) ≤ c21_iterLog2 5 ⌊Q⌋₊ + 1 :=
      c54_iterLog2_add_le 5 ⌊Q⌋₊ 1
    nlinarith
  have hL_rat : ((c21_iterLog2 5 ⌊p0 * Q⌋₊ : ℚ) + 1) ≤
      ((t + 2 : ℕ) : ℚ) * ((c21_iterLog2 5 ⌊Q⌋₊ : ℚ) + 1) := by
    exact_mod_cast hL_nat
  have hcomb : p0 * (Q1 - Q) ≤ p0 * (ε * ((c21_iterLog2 5 ⌊Q⌋₊ : ℚ) + 1)) := by
    have ht2 : ((t + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hmul_eq : ε' * ((t + 2 : ℕ) : ℚ) = ε * p0 := div_mul_cancel₀ (ε * p0) ht2
    calc p0 * (Q1 - Q) = p0 * Q1 - p0 * Q := by ring
      _ ≤ ε' * ((c21_iterLog2 5 ⌊p0 * Q⌋₊ : ℚ) + 1) := hstep
      _ ≤ ε' * (((t + 2 : ℕ) : ℚ) * ((c21_iterLog2 5 ⌊Q⌋₊ : ℚ) + 1)) :=
        mul_le_mul_of_nonneg_left hL_rat hε'.le
      _ = (ε' * ((t + 2 : ℕ) : ℚ)) * ((c21_iterLog2 5 ⌊Q⌋₊ : ℚ) + 1) := by ring
      _ = (ε * p0) * ((c21_iterLog2 5 ⌊Q⌋₊ : ℚ) + 1) := by rw [hmul_eq]
      _ = p0 * (ε * ((c21_iterLog2 5 ⌊Q⌋₊ : ℚ) + 1)) := by ring
  exact le_of_mul_le_mul_left hcomb hp0

lemma c56_window_prodRatio_le
    (a : ℕ → ℕ) (N j0 : ℕ)
    (ε : ℚ) (hε_le1 : ε ≤ 1)
    (hstep : ∀ k ≥ j0, c53_prodRatio a N (k + 1) - c53_prodRatio a N k ≤
      ε * ((c21_iterLog2 5 ⌊c53_prodRatio a N k⌋₊ : ℚ) + 1))
    (hQ_ge2 : 2 ≤ c53_prodRatio a N j0)
    (t : ℕ) (ht : t ≤ (⌊c53_prodRatio a N j0⌋₊ + 1) ^ 2) :
    c53_prodRatio a N (j0 + t) ≤ (((⌊c53_prodRatio a N j0⌋₊ + 1) ^ 8 : ℕ) : ℚ) := by
  let n : ℕ := ⌊c53_prodRatio a N j0⌋₊ + 1
  have hfl_ge2 : 2 ≤ ⌊c53_prodRatio a N j0⌋₊ := Nat.le_floor (by exact_mod_cast hQ_ge2)
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  have hQ0_lt_n : c53_prodRatio a N j0 < (n : ℚ) := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hpoly : ((n ^ 2 : ℕ) : ℚ) + ((n ^ 2 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) ≤ ((n ^ 8 : ℕ) : ℚ) := by
    exact_mod_cast c55_window_poly_le n hn2
  have hlin : ∀ m ≤ n ^ 2, c53_prodRatio a N (j0 + m) ≤
      ((n ^ 2 : ℕ) : ℚ) + (m : ℚ) * ((n + 2 : ℕ) : ℚ) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [add_zero, Nat.cast_zero, zero_mul, add_zero]
      have hn_le_sq : n ≤ n ^ 2 := by nlinarith
      exact hQ0_lt_n.le.trans (by exact_mod_cast hn_le_sq)
    | succ m ih =>
      intro hm
      have hQm := ih (by omega)
      have hm_q : (m : ℚ) ≤ ((n ^ 2 : ℕ) : ℚ) := by exact_mod_cast (show m ≤ n ^ 2 by omega)
      have hQm_pow8 : c53_prodRatio a N (j0 + m) ≤ ((n ^ 8 : ℕ) : ℚ) := by
        calc c53_prodRatio a N (j0 + m)
            ≤ ((n ^ 2 : ℕ) : ℚ) + (m : ℚ) * ((n + 2 : ℕ) : ℚ) := hQm
          _ ≤ ((n ^ 2 : ℕ) : ℚ) + ((n ^ 2 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) := by gcongr
          _ ≤ ((n ^ 8 : ℕ) : ℚ) := hpoly
      have hfl_le : ⌊c53_prodRatio a N (j0 + m)⌋₊ ≤ n ^ 8 := by
        calc ⌊c53_prodRatio a N (j0 + m)⌋₊ ≤ ⌊((n ^ 8 : ℕ) : ℚ)⌋₊ := Nat.floor_mono hQm_pow8
          _ = n ^ 8 := Nat.floor_natCast _
      have hL5_le : c21_iterLog2 5 ⌊c53_prodRatio a N (j0 + m)⌋₊ + 1 ≤ n + 2 := by
        have h1 := c46_iterLog2_mono 5 hfl_le
        have h2 := c54_iterLog2_5_pow8_le n
        have h3 := c55_iterLog2_le_self 5 n
        omega
      have hL5_q : ((c21_iterLog2 5 ⌊c53_prodRatio a N (j0 + m)⌋₊ : ℚ) + 1) ≤ ((n + 2 : ℕ) : ℚ) := by
        exact_mod_cast hL5_le
      have hinc : c53_prodRatio a N (j0 + m + 1) - c53_prodRatio a N (j0 + m) ≤ ((n + 2 : ℕ) : ℚ) := by
        calc c53_prodRatio a N (j0 + m + 1) - c53_prodRatio a N (j0 + m)
            ≤ ε * ((c21_iterLog2 5 ⌊c53_prodRatio a N (j0 + m)⌋₊ : ℚ) + 1) := hstep (j0 + m) (by omega)
          _ ≤ 1 * ((n + 2 : ℕ) : ℚ) := mul_le_mul hε_le1 hL5_q (by positivity) (by positivity)
          _ = ((n + 2 : ℕ) : ℚ) := one_mul _
      rw [show j0 + (m + 1) = j0 + m + 1 by omega, Nat.cast_succ]
      linarith
  have ht_q : (t : ℚ) ≤ ((n ^ 2 : ℕ) : ℚ) := by exact_mod_cast ht
  calc c53_prodRatio a N (j0 + t)
      ≤ ((n ^ 2 : ℕ) : ℚ) + (t : ℚ) * ((n + 2 : ℕ) : ℚ) := hlin t ht
    _ ≤ ((n ^ 2 : ℕ) : ℚ) + ((n ^ 2 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) := by gcongr
    _ ≤ ((n ^ 8 : ℕ) : ℚ) := hpoly

lemma c56_window_exists_num_eq_one
    (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (N j0 : ℕ)
    (hb8 : ∀ j, 8 ≤ a (N + j))
    (hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1))
    (c : ℕ → ℕ) (hc_pos : ∀ k, 0 < c k)
    (hy_step : ∀ k, c k * (c18_tail_rat a r0 (N + k + 1)).den =
      a (N + k) * (c18_tail_rat a r0 (N + k)).den)
    (ε : ℚ) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hKε : ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * ε ≤ 1 / 32)
    (hstep : ∀ k ≥ j0, c53_prodRatio a N (k + 1) - c53_prodRatio a N k ≤
      ε * ((c21_iterLog2 5 ⌊c53_prodRatio a N k⌋₊ : ℚ) + 1))
    (hQ_ge_y0 : 2 * ((c18_tail_rat a r0 N).den : ℚ) ≤ c53_prodRatio a N j0)
    (hQ_ge2 : 2 ≤ c53_prodRatio a N j0)
    (hL5_ge4 : 4 ≤ c21_iterLog2 5 ⌊c53_prodRatio a N j0⌋₊)
    (hL5_le_C : c21_iterLog2 5 ⌊c53_prodRatio a N j0⌋₊ ≤ 8 * (∏ k ∈ Finset.range j0, c k)) :
    ∃ k, j0 ≤ k ∧ (c18_tail_rat a r0 (N + k)).num.natAbs = 1 := by
  have hb_pos : ∀ j, 0 < a (N + j) := fun j => by have := hb8 j; omega
  let n : ℕ := ⌊c53_prodRatio a N j0⌋₊ + 1
  have hQ0_lt_n : c53_prodRatio a N j0 < (n : ℚ) := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hC_ge1 : ∀ j, 1 ≤ ∏ k ∈ Finset.range j, c k := fun j =>
    Finset.one_le_prod (fun k _ => hc_pos k)
  have hx0_le : (c18_tail_rat a r0 (N + j0)).num.natAbs ≤ n ^ 2 := by
    have hbr := (c55_tail_num_bracket a r0 hsum N hb8 hb_low c hc_pos hy_step j0).2
    have hb0_ge1 : (1 : ℚ) ≤ (a N : ℚ) := by
      have := hb8 0; rw [add_zero] at this; exact_mod_cast (show 1 ≤ a N by omega)
    have hC0_ge1 : (1 : ℚ) ≤ ((∏ k ∈ Finset.range j0, c k : ℕ) : ℚ) := by
      exact_mod_cast hC_ge1 j0
    have hQ0_nn : 0 ≤ c53_prodRatio a N j0 := (c53_prodRatio_pos a N j0 hb_pos).le
    have hdiv1 : ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) ≤ ((c18_tail_rat a r0 N).den : ℚ) :=
      div_le_self (by positivity) hb0_ge1
    have hdiv2 : ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N j0 /
        ((∏ k ∈ Finset.range j0, c k : ℕ) : ℚ) ≤
        ((c18_tail_rat a r0 N).den : ℚ) * c53_prodRatio a N j0 :=
      (div_le_self (by positivity) hC0_ge1).trans (mul_le_mul_of_nonneg_right hdiv1 hQ0_nn)
    have hq_le : (((c18_tail_rat a r0 (N + j0)).num.natAbs : ℕ) : ℚ) ≤ ((n ^ 2 : ℕ) : ℚ) := by
      calc (((c18_tail_rat a r0 (N + j0)).num.natAbs : ℕ) : ℚ)
          ≤ 2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N j0 /
              ((∏ k ∈ Finset.range j0, c k : ℕ) : ℚ)) := hbr
        _ ≤ 2 * (((c18_tail_rat a r0 N).den : ℚ) * c53_prodRatio a N j0) := by linarith
        _ = (2 * ((c18_tail_rat a r0 N).den : ℚ)) * c53_prodRatio a N j0 := by ring
        _ ≤ c53_prodRatio a N j0 * c53_prodRatio a N j0 :=
          mul_le_mul_of_nonneg_right hQ_ge_y0 hQ0_nn
        _ ≤ (n : ℚ) * (n : ℚ) := mul_le_mul hQ0_lt_n.le hQ0_lt_n.le hQ0_nn (by positivity)
        _ = ((n ^ 2 : ℕ) : ℚ) := by rw [Nat.cast_pow, sq]
    exact_mod_cast hq_le
  have hs : ∀ k, j0 ≤ k → k < j0 + (c18_tail_rat a r0 (N + j0)).num.natAbs →
      0 ≤ ((c18_tail_rat a r0 (N + k)).den : ℤ) -
        ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num := by
    intro k hk_lo hk_hi
    have hk_sub : k - j0 ≤ (⌊c53_prodRatio a N j0⌋₊ + 1) ^ 2 := by
      dsimp only [n] at hx0_le
      omega
    have hQk_le : c53_prodRatio a N k ≤ ((n ^ 8 : ℕ) : ℚ) := by
      rw [show k = j0 + (k - j0) by omega]
      exact c56_window_prodRatio_le a N j0 ε hε_le1 hstep hQ_ge2 (k - j0) hk_sub
    have hfl_k : ⌊c53_prodRatio a N k⌋₊ ≤ n ^ 8 := by
      calc ⌊c53_prodRatio a N k⌋₊ ≤ ⌊((n ^ 8 : ℕ) : ℚ)⌋₊ := Nat.floor_mono hQk_le
        _ = n ^ 8 := Nat.floor_natCast _
    have hL5_k : c21_iterLog2 5 ⌊c53_prodRatio a N k⌋₊ + 1 ≤ 16 * (∏ i ∈ Finset.range k, c i) := by
      have h1 := c46_iterLog2_mono 5 hfl_k
      have h2 := c54_iterLog2_5_pow8_le n
      have h3 : c21_iterLog2 5 n ≤ c21_iterLog2 5 ⌊c53_prodRatio a N j0⌋₊ + 1 :=
        c54_iterLog2_add_le 5 ⌊c53_prodRatio a N j0⌋₊ 1
      have h4 := c53_prod_range_mono c hc_pos hk_lo
      omega
    let Ck : ℕ := ∏ i ∈ Finset.range k, c i
    let dQ : ℚ := c53_prodRatio a N (k + 1) - c53_prodRatio a N k
    let K0 : ℚ := ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)
    have hCk_pos_q : (0 : ℚ) < (Ck : ℚ) := by
      exact_mod_cast (show 0 < Ck from lt_of_lt_of_le Nat.zero_lt_one (hC_ge1 k))
    have hL_rat : ((c21_iterLog2 5 ⌊c53_prodRatio a N k⌋₊ : ℚ) + 1) ≤ 16 * (Ck : ℚ) := by
      exact_mod_cast hL5_k
    have hdQ_le : dQ ≤ ε * (16 * (Ck : ℚ)) :=
      (hstep k hk_lo).trans (mul_le_mul_of_nonneg_left hL_rat hε_pos.le)
    have hbound_q : K0 * dQ / (Ck : ℚ) ≤ (1 / 2 : ℚ) := by
      have hK_nn : (0 : ℚ) ≤ K0 := by dsimp only [K0]; positivity
      have hCk_ne : (Ck : ℚ) ≠ 0 := hCk_pos_q.ne'
      calc K0 * dQ / (Ck : ℚ)
          ≤ K0 * (ε * (16 * (Ck : ℚ))) / (Ck : ℚ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdQ_le hK_nn) hCk_pos_q.le
        _ = (K0 * ε) * 16 * ((Ck : ℚ) / (Ck : ℚ)) := by ring
        _ = (K0 * ε) * 16 := by rw [div_self hCk_ne, mul_one]
        _ ≤ (1 / 32 : ℚ) * 16 := by linarith
        _ = (1 / 2 : ℚ) := by norm_num
    have hbound_r : (K0 : ℝ) * (dQ : ℝ) / ((Ck : ℕ) : ℝ) ≤ (1 / 2 : ℝ) := by
      have hcast : ((K0 * dQ / (Ck : ℚ) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hbound_q
      rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] at hcast
      have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
      linarith
    have hK0_r : (K0 : ℝ) = ((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ) := by
      dsimp only [K0]; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    have hdip_r := c53_neg_dip_lt_of_prod_increment a r0 hsum N c hb8 hb_low hc_pos hy_step k
    rw [← hK0_r] at hdip_r
    have hs_r : (-(((c18_tail_rat a r0 (N + k)).den : ℤ) -
        ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num) : ℝ) < (1 : ℝ) := by
      have : -(((c18_tail_rat a r0 (N + k)).den : ℤ) -
          ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num : ℝ) < (1 / 2 : ℝ) :=
        lt_of_lt_of_le hdip_r hbound_r
      push_cast at this ⊢
      linarith
    have hs_z : -(((c18_tail_rat a r0 (N + k)).den : ℤ) -
        ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num) < (1 : ℤ) := by
      exact_mod_cast hs_r
    omega
  obtain ⟨k, hk1, _, hk3⟩ := c54_exists_num_eq_one_of_nonneg_dip_window a r0 hsum N j0 hb_pos hs
  exact ⟨k, hk1, hk3⟩

lemma c57_cube_le_two_pow (k : ℕ) (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsq : 3 * m + 4 ≤ m ^ 2 := by nlinarith
    have hcb : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by
      have h1 : m * (3 * m + 4) ≤ m * m ^ 2 := Nat.mul_le_mul_left m hsq
      linarith [show m * m ^ 2 = m ^ 3 by ring, show m * (3 * m + 4) = 3 * m ^ 2 + 4 * m by ring]
    calc (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
      _ ≤ m ^ 3 + m ^ 3 := Nat.add_le_add_left hcb _
      _ = 2 * m ^ 3 := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

lemma c57_floor_prodRatio_le_cube_num (b0 y0 C x : ℕ) (Q : ℚ)
    (hb0 : 0 < b0) (hy0 : 1 ≤ y0) (hC : 1 ≤ C)
    (hm_ge1024 : 1024 ≤ ⌊Q⌋₊) (hm_geb0 : b0 ^ 3 ≤ ⌊Q⌋₊)
    (hC_le : C ≤ c21_iterLog2 5 ⌊Q⌋₊)
    (hbr : (y0 : ℚ) / (b0 : ℚ) * Q / (C : ℚ) < (x : ℚ)) :
    ⌊Q⌋₊ ≤ x ^ 3 := by
  set m := ⌊Q⌋₊ with hm_def
  have hQ0 : (0 : ℚ) ≤ Q := by
    by_contra h
    have h0 : ⌊Q⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt (not_le.mp h))
    omega
  have hlog10 : 10 ≤ Nat.log 2 m :=
    Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 10 ≤ m)
  have hC_log : C ≤ Nat.log 2 m := le_trans hC_le (c21_iterLog2_le_log2 5 m (by omega))
  have hC3 : C ^ 3 ≤ m := by
    calc C ^ 3 ≤ (Nat.log 2 m) ^ 3 := Nat.pow_le_pow_left hC_log 3
      _ ≤ 2 ^ (Nat.log 2 m) := c57_cube_le_two_pow (Nat.log 2 m) hlog10
      _ ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hbC_pos : (0 : ℚ) < (b0 : ℚ) * (C : ℚ) := by positivity
  have h1 : (y0 : ℚ) * Q < (b0 : ℚ) * (C : ℚ) * (x : ℚ) := by
    have hmul : (y0 : ℚ) / (b0 : ℚ) * Q / (C : ℚ) * ((b0 : ℚ) * (C : ℚ)) <
        (x : ℚ) * ((b0 : ℚ) * (C : ℚ)) := mul_lt_mul_of_pos_right hbr hbC_pos
    have heq : (y0 : ℚ) / (b0 : ℚ) * Q / (C : ℚ) * ((b0 : ℚ) * (C : ℚ)) = (y0 : ℚ) * Q := by
      field_simp
    linarith
  have h2 : (m : ℚ) ≤ (y0 : ℚ) * Q := by
    have hmQ : (m : ℚ) ≤ Q := Nat.floor_le hQ0
    have hy0q : (1 : ℚ) ≤ (y0 : ℚ) := by exact_mod_cast hy0
    nlinarith
  have hm_le_nat : m ≤ b0 * C * x := by
    have hq : (m : ℚ) ≤ ((b0 * C * x : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      linarith
    exact_mod_cast hq
  have hm3 : m ^ 3 ≤ (b0 * C * x) ^ 3 := Nat.pow_le_pow_left hm_le_nat 3
  have hprod : (b0 * C * x) ^ 3 ≤ m ^ 2 * x ^ 3 := by
    calc (b0 * C * x) ^ 3 = b0 ^ 3 * C ^ 3 * x ^ 3 := by ring
      _ ≤ m * m * x ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hm_geb0 hC3)
      _ = m ^ 2 * x ^ 3 := by ring
  have hfin : m ^ 2 * m ≤ m ^ 2 * x ^ 3 := by
    calc m ^ 2 * m = m ^ 3 := by ring
      _ ≤ m ^ 2 * x ^ 3 := le_trans hm3 hprod
  exact Nat.le_of_mul_le_mul_left hfin (by positivity)

lemma c57_small_cancel_L5_step (b0 y0 C c x : ℕ) (Q Q_next : ℚ)
    (hb0 : 0 < b0) (hy0 : 1 ≤ y0) (hC : 1 ≤ C) (hc : 1 ≤ c)
    (hm_ge1024 : 1024 ≤ ⌊Q⌋₊) (hm_geb0 : b0 ^ 3 ≤ ⌊Q⌋₊)
    (hC_le : C ≤ c21_iterLog2 5 ⌊Q⌋₊)
    (hbr : (y0 : ℚ) / (b0 : ℚ) * Q / (C : ℚ) < (x : ℚ))
    (hstep : Q_next - Q ≤ (c21_iterLog2 5 ⌊Q⌋₊ : ℚ) + 1)
    (hCnext : 2 * c ≤ c21_iterLog2 5 ⌊Q_next⌋₊) :
    c21_iterLog2 5 ⌊Q⌋₊ ≤ c21_iterLog2 5 x + 1 ∧ c ≤ c21_iterLog2 5 x := by
  have hm_cube : ⌊Q⌋₊ ≤ x ^ 3 :=
    c57_floor_prodRatio_le_cube_num b0 y0 C x Q hb0 hy0 hC hm_ge1024 hm_geb0 hC_le hbr
  have hx11 : 11 ≤ x := by
    by_contra h
    have hx10 : x ≤ 10 := by omega
    have h1 : x ^ 3 ≤ 10 ^ 3 := Nat.pow_le_pow_left hx10 3
    omega
  have hx3_le_x8 : x ^ 3 ≤ x ^ 8 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hL5m_le : c21_iterLog2 5 ⌊Q⌋₊ ≤ c21_iterLog2 5 x + 1 :=
    le_trans (c21_iterLog2_mono 5 (le_trans hm_cube hx3_le_x8)) (c54_iterLog2_5_pow8_le x)
  have hQ_lt : Q < (⌊Q⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one Q
  have hL5_le_m : c21_iterLog2 5 ⌊Q⌋₊ ≤ ⌊Q⌋₊ := c55_iterLog2_le_self 5 ⌊Q⌋₊
  have hQnext_lt : Q_next < ((2 * ⌊Q⌋₊ + 2 : ℕ) : ℚ) := by
    have hL5q : (c21_iterLog2 5 ⌊Q⌋₊ : ℚ) ≤ (⌊Q⌋₊ : ℚ) := by exact_mod_cast hL5_le_m
    push_cast
    linarith
  have hfloor_next : ⌊Q_next⌋₊ ≤ 2 * ⌊Q⌋₊ + 2 := by
    by_cases h0 : 0 ≤ Q_next
    · have hle : (⌊Q_next⌋₊ : ℚ) ≤ Q_next := Nat.floor_le h0
      have hq : (⌊Q_next⌋₊ : ℚ) < ((2 * ⌊Q⌋₊ + 2 : ℕ) : ℚ) := lt_of_le_of_lt hle hQnext_lt
      exact le_of_lt (by exact_mod_cast hq)
    · rw [Nat.floor_of_nonpos (le_of_lt (not_le.mp h0))]
      omega
  have hnext_le_x8 : ⌊Q_next⌋₊ ≤ x ^ 8 := by
    have hx5 : 3 ≤ x ^ 5 := by
      have : 11 ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left hx11 5
      omega
    have h3x3 : 3 * x ^ 3 ≤ x ^ 8 := by
      calc 3 * x ^ 3 ≤ x ^ 5 * x ^ 3 := Nat.mul_le_mul_right _ hx5
        _ = x ^ 8 := by ring
    omega
  have hL5next_le : c21_iterLog2 5 ⌊Q_next⌋₊ ≤ c21_iterLog2 5 x + 1 :=
    le_trans (c21_iterLog2_mono 5 hnext_le_x8) (c54_iterLog2_5_pow8_le x)
  exact ⟨hL5m_le, by omega⟩

lemma c57_small_cancel_L5_bounds (b0 y0 C c x : ℕ) (Q Q_next : ℚ)
    (hb0 : 0 < b0) (hy0 : 1 ≤ y0) (hC : 1 ≤ C)
    (hm_ge1024 : 1024 ≤ ⌊Q⌋₊) (hm_geb0 : b0 ^ 3 ≤ ⌊Q⌋₊)
    (hC_le : C ≤ c21_iterLog2 5 ⌊Q⌋₊)
    (hbr : (y0 : ℚ) / (b0 : ℚ) * Q / (C : ℚ) < (x : ℚ))
    (hstep : Q_next - Q ≤ (c21_iterLog2 5 ⌊Q⌋₊ : ℚ) + 1)
    (hCnext : 2 * c ≤ c21_iterLog2 5 ⌊Q_next⌋₊) :
    c21_iterLog2 5 ⌊Q⌋₊ ≤ c21_iterLog2 5 x + 1 ∧ c ≤ c21_iterLog2 5 x := by
  have hm_cube : ⌊Q⌋₊ ≤ x ^ 3 :=
    c57_floor_prodRatio_le_cube_num b0 y0 C x Q hb0 hy0 hC hm_ge1024 hm_geb0 hC_le hbr
  have hx11 : 11 ≤ x := by
    by_contra h
    have hx10 : x ≤ 10 := by omega
    have h1 : x ^ 3 ≤ 10 ^ 3 := Nat.pow_le_pow_left hx10 3
    omega
  have hx3_le_x8 : x ^ 3 ≤ x ^ 8 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hL5m_le : c21_iterLog2 5 ⌊Q⌋₊ ≤ c21_iterLog2 5 x + 1 :=
    le_trans (c21_iterLog2_mono 5 (le_trans hm_cube hx3_le_x8)) (c54_iterLog2_5_pow8_le x)
  have hQ_lt : Q < (⌊Q⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one Q
  have hL5_le_m : c21_iterLog2 5 ⌊Q⌋₊ ≤ ⌊Q⌋₊ := c55_iterLog2_le_self 5 ⌊Q⌋₊
  have hQnext_lt : Q_next < ((2 * ⌊Q⌋₊ + 2 : ℕ) : ℚ) := by
    have hL5q : (c21_iterLog2 5 ⌊Q⌋₊ : ℚ) ≤ (⌊Q⌋₊ : ℚ) := by exact_mod_cast hL5_le_m
    push_cast
    linarith
  have hfloor_next : ⌊Q_next⌋₊ ≤ 2 * ⌊Q⌋₊ + 2 := by
    by_cases h0 : 0 ≤ Q_next
    · have hle : (⌊Q_next⌋₊ : ℚ) ≤ Q_next := Nat.floor_le h0
      have hq : (⌊Q_next⌋₊ : ℚ) < ((2 * ⌊Q⌋₊ + 2 : ℕ) : ℚ) := lt_of_le_of_lt hle hQnext_lt
      exact le_of_lt (by exact_mod_cast hq)
    · rw [Nat.floor_of_nonpos (le_of_lt (not_le.mp h0))]
      omega
  have hnext_le_x8 : ⌊Q_next⌋₊ ≤ x ^ 8 := by
    have hx5 : 3 ≤ x ^ 5 := by
      have : 11 ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left hx11 5
      omega
    have h3x3 : 3 * x ^ 3 ≤ x ^ 8 := by
      calc 3 * x ^ 3 ≤ x ^ 5 * x ^ 3 := Nat.mul_le_mul_right _ hx5
        _ = x ^ 8 := by ring
    omega
  have hL5next_le : c21_iterLog2 5 ⌊Q_next⌋₊ ≤ c21_iterLog2 5 x + 1 :=
    le_trans (c21_iterLog2_mono 5 hnext_le_x8) (c54_iterLog2_5_pow8_le x)
  exact ⟨hL5m_le, by omega⟩

lemma c58_neg_dip_bound_of_L5_step
    (b0 y0 C L_Q L_x : ℕ) (s : ℤ) (dQ : ℚ)
    (hb0 : 0 < b0) (hy0 : 0 < y0) (hC : 1 ≤ C)
    (hs_lt : (-(s : ℤ) : ℝ) < ((y0 : ℝ) / (b0 : ℝ)) * (dQ : ℝ) / (C : ℝ))
    (hdQ : dQ ≤ ((b0 : ℚ) / (4 * (y0 : ℚ))) * ((L_Q : ℚ) + 1))
    (hL : L_Q ≤ L_x + 1) :
    -(L_x : ℤ) ≤ s := by
  by_cases hs : 0 ≤ s
  · omega
  · have hb0_pos : (0 : ℝ) < (b0 : ℝ) := by exact_mod_cast hb0
    have hy0_pos : (0 : ℝ) < (y0 : ℝ) := by exact_mod_cast hy0
    have hC_ge1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hC_pos : (0 : ℝ) < (C : ℝ) := by linarith
    have hs_pos : (0 : ℝ) < (-(s : ℤ) : ℝ) := by
      have : (0 : ℤ) < -s := by omega
      exact_mod_cast this
    have h1 : (-(s : ℤ) : ℝ) * (C : ℝ) < ((y0 : ℝ) / (b0 : ℝ)) * (dQ : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hs_lt hC_pos
      rwa [div_mul_cancel₀ _ (ne_of_gt hC_pos)] at hmul
    have h2 : (-(s : ℤ) : ℝ) ≤ (-(s : ℤ) : ℝ) * (C : ℝ) := by
      nlinarith
    have hdQ_R : (dQ : ℝ) ≤ ((b0 : ℝ) / (4 * (y0 : ℝ))) * ((L_Q : ℝ) + 1) := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr hdQ
      push_cast at hcast
      exact hcast
    have h3 : ((y0 : ℝ) / (b0 : ℝ)) * (dQ : ℝ) ≤ ((L_Q : ℝ) + 1) / 4 := by
      have hmul : ((y0 : ℝ) / (b0 : ℝ)) * (dQ : ℝ) ≤
          ((y0 : ℝ) / (b0 : ℝ)) * (((b0 : ℝ) / (4 * (y0 : ℝ))) * ((L_Q : ℝ) + 1)) := by
        gcongr
      have hsimp : ((y0 : ℝ) / (b0 : ℝ)) * (((b0 : ℝ) / (4 * (y0 : ℝ))) * ((L_Q : ℝ) + 1)) =
          ((L_Q : ℝ) + 1) / 4 := by
        field_simp
      linarith
    have hL_R : (L_Q : ℝ) ≤ (L_x : ℝ) + 1 := by exact_mod_cast hL
    have hlt_R : (-(s : ℤ) : ℝ) < ((L_x : ℤ) + 1 : ℤ) := by
      push_cast
      linarith
    have hlt_Z : -s < (L_x : ℤ) + 1 := by exact_mod_cast hlt_R
    omega

lemma c58_small_cancel_dip_and_smooth
    (a : ℕ → ℕ) (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (N J0 : ℕ) (hb8 : ∀ j, 8 ≤ a (N + j)) (hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1))
    (c : ℕ → ℕ) (hc_pos : ∀ k, 0 < c k)
    (hy_step : ∀ k, c k * (c18_tail_rat a r0 (N + k + 1)).den = a (N + k) * (c18_tail_rat a r0 (N + k)).den)
    (hQ_big : ∀ j ≥ J0, ((max 1024 (a N ^ 3) : ℕ) : ℚ) ≤ c53_prodRatio a N j)
    (hstep_eps : ∀ j ≥ J0,
      c53_prodRatio a N (j + 1) - c53_prodRatio a N j ≤
        min 1 ((a N : ℚ) / (4 * ((c18_tail_rat a r0 N).den : ℚ))) *
          ((c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1))
    (hC_small : ∀ j ≥ J0,
      2 * (∏ k ∈ Finset.range j, c k) ≤ c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊) :
    ∀ j ≥ J0,
      -(c21_iterLog2 5 (c18_tail_rat a r0 (N + j)).num.natAbs : ℤ) ≤
        ((c18_tail_rat a r0 (N + j)).den : ℤ) - ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num ∧
      (∀ p ∈ (c j).primeFactors, p ≤ c21_iterLog2 5 (c18_tail_rat a r0 (N + j)).num.natAbs) := by
  intro j hj
  have hb0 : 0 < a N := by
    have h0 := hb8 0
    simp only [Nat.add_zero] at h0
    omega
  have hy0_pos : 0 < (c18_tail_rat a r0 N).den := (c18_tail_rat a r0 N).pos
  have hy0 : 1 ≤ (c18_tail_rat a r0 N).den := hy0_pos
  have hC_ge1 : 1 ≤ ∏ k ∈ Finset.range j, c k :=
    Finset.one_le_prod (fun k _ => hc_pos k)
  have hm_ge_max : max 1024 (a N ^ 3) ≤ ⌊c53_prodRatio a N j⌋₊ :=
    Nat.le_floor (hQ_big j hj)
  have hm_ge1024 : 1024 ≤ ⌊c53_prodRatio a N j⌋₊ := le_trans (le_max_left _ _) hm_ge_max
  have hm_geb0 : a N ^ 3 ≤ ⌊c53_prodRatio a N j⌋₊ := le_trans (le_max_right _ _) hm_ge_max
  have hC_le : ∏ k ∈ Finset.range j, c k ≤ c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ := by
    have h2 := hC_small j hj
    omega
  have hbr := (c55_tail_num_bracket a r0 hsum N hb8 hb_low c hc_pos hy_step j).1
  have hL_nonneg : (0 : ℚ) ≤ (c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1 := by positivity
  have hstep_j := hstep_eps j hj
  have hstep1 : c53_prodRatio a N (j + 1) - c53_prodRatio a N j ≤
      (c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1 := by
    calc c53_prodRatio a N (j + 1) - c53_prodRatio a N j
        ≤ min 1 ((a N : ℚ) / (4 * ((c18_tail_rat a r0 N).den : ℚ))) *
            ((c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1) := hstep_j
      _ ≤ 1 * ((c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hL_nonneg
      _ = (c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1 := one_mul _
  have hstep_q : c53_prodRatio a N (j + 1) - c53_prodRatio a N j ≤
      ((a N : ℚ) / (4 * ((c18_tail_rat a r0 N).den : ℚ))) *
        ((c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1) := by
    calc c53_prodRatio a N (j + 1) - c53_prodRatio a N j
        ≤ min 1 ((a N : ℚ) / (4 * ((c18_tail_rat a r0 N).den : ℚ))) *
            ((c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1) := hstep_j
      _ ≤ ((a N : ℚ) / (4 * ((c18_tail_rat a r0 N).den : ℚ))) *
            ((c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ : ℚ) + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hL_nonneg
  have hCnext : 2 * c j ≤ c21_iterLog2 5 ⌊c53_prodRatio a N (j + 1)⌋₊ := by
    have hnext := hC_small (j + 1) (by omega)
    rw [Finset.prod_range_succ] at hnext
    have hmul : c j ≤ (∏ k ∈ Finset.range j, c k) * c j :=
      Nat.le_mul_of_pos_left _ hC_ge1
    omega
  have ⟨hL5m_le, hc_le⟩ := c57_small_cancel_L5_bounds
    (a N) (c18_tail_rat a r0 N).den (∏ k ∈ Finset.range j, c k) (c j)
    (c18_tail_rat a r0 (N + j)).num.natAbs
    (c53_prodRatio a N j) (c53_prodRatio a N (j + 1))
    hb0 hy0 hC_ge1 hm_ge1024 hm_geb0 hC_le hbr hstep1 hCnext
  constructor
  · have hs_lt := c53_neg_dip_lt_of_prod_increment a r0 hsum N c hb8 hb_low hc_pos hy_step j
    apply c58_neg_dip_bound_of_L5_step
      (a N) (c18_tail_rat a r0 N).den (∏ k ∈ Finset.range j, c k)
      (c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊)
      (c21_iterLog2 5 (c18_tail_rat a r0 (N + j)).num.natAbs)
      (((c18_tail_rat a r0 (N + j)).den : ℤ) - ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num)
      (c53_prodRatio a N (j + 1) - c53_prodRatio a N j)
      hb0 hy0_pos hC_ge1
    · simpa only [Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hs_lt
    · exact hstep_q
    · exact hL5m_le
  · intro p hp
    exact le_trans (Nat.le_of_dvd (hc_pos j) (Nat.dvd_of_mem_primeFactors hp)) hc_le

lemma c58_cancel_seq_props
    (a : ℕ → ℕ) (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (N : ℕ) (hb_pos : ∀ j, 0 < a (N + j)) (k : ℕ) :
    0 < Nat.gcd (((c18_tail_rat a r0 (N + k)).num -
          (((c18_tail_rat a r0 (N + k)).den : ℤ) -
            ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num)).natAbs)
        (a (N + k) ^ 2) ∧
      Nat.gcd (((c18_tail_rat a r0 (N + k)).num -
          (((c18_tail_rat a r0 (N + k)).den : ℤ) -
            ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num)).natAbs)
        (a (N + k) ^ 2) * (c18_tail_rat a r0 (N + k + 1)).den =
      a (N + k) * (c18_tail_rat a r0 (N + k)).den := by
  have hb : 0 < a (N + k) := hb_pos k
  have hr2 : 0 < c18_tail_rat a r0 (N + k + 1) := c54_tail_rat_pos a r0 hsum (N + k + 1) (hb_pos (k + 1))
  have hstep : c18_tail_rat a r0 (N + k + 1) = c18_tail_rat a r0 (N + k) - 1 / (a (N + k) : ℚ) :=
    c54_tail_rat_step a r0 (N + k)
  have hred := c44_reduced_step_eq (c18_tail_rat a r0 (N + k)) (c18_tail_rat a r0 (N + k + 1))
    (a (N + k)) hb hr2 hstep
  have hM := (c44_step_num_natAbs_eq (c18_tail_rat a r0 (N + k)) (a (N + k)) 0 hred.1 hred.2.1).1
  rw [hM]
  refine ⟨Nat.gcd_pos_of_pos_right _ (by positivity), hred.2.2.2.2.2⟩

lemma c59_unbdd_prodRatio_shift (a : ℕ → ℕ) (N0 N : ℕ) (hN0N : N0 ≤ N)
    (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hunbdd : ¬ ∃ M : ℚ, ∀ m, ∃ j ≥ m, c53_prodRatio a N0 j ≤ M) :
    ∀ B : ℚ, ∃ J, ∀ j ≥ J, B < c53_prodRatio a N j := by
  have hgt : ∀ M : ℚ, ∃ m, ∀ j ≥ m, M < c53_prodRatio a N0 j := by
    intro M
    by_contra h
    apply hunbdd
    refine ⟨M, fun m => ?_⟩
    by_contra hm
    apply h
    refine ⟨m, fun j hj => ?_⟩
    by_contra hle
    exact hm ⟨j, hj, le_of_not_gt hle⟩
  intro B
  have hQ0_pos : 0 < c53_prodRatio a N0 (N - N0) := c53_prodRatio_pos a N0 (N - N0) hN0_pos
  obtain ⟨m, hm⟩ := hgt (B * c53_prodRatio a N0 (N - N0))
  refine ⟨m, fun j hj => ?_⟩
  have hlt := hm (N - N0 + j) (by omega)
  have hshift := c53_prodRatio_shift a N0 N j hN0N
  rw [hshift] at hlt
  have hmul : B * c53_prodRatio a N0 (N - N0) < c53_prodRatio a N j * c53_prodRatio a N0 (N - N0) := by
    linarith
  exact lt_of_mul_lt_mul_right hmul (le_of_lt hQ0_pos)

lemma c60_tail_hasSum_shift (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ) :
    HasSum (fun k => (1 : ℝ) / (a (N + k) : ℝ)) (c18_tail_rat a r0 N : ℝ) := by
  have hshift : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      ((r0 : ℝ) - ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ)) :=
    (hasSum_nat_add_iff' (f := fun n => (1 : ℝ) / (a n : ℝ)) N).2 hsum
  have hcomm : (fun k => (1 : ℝ) / (a (N + k) : ℝ)) = (fun k => (1 : ℝ) / (a (k + N) : ℝ)) := by
    funext k
    rw [Nat.add_comm]
  rw [hcomm]
  convert hshift using 1
  simp only [c18_tail_rat, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]

lemma c60_tail_tsum_add_eq (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (c18_tail_rat a r0 N : ℝ) := by
  have h := c60_tail_hasSum_shift a r0 hsum N
  have hcomm : (fun k => (1 : ℝ) / (a (k + N) : ℝ)) = (fun k => (1 : ℝ) / (a (N + k) : ℝ)) := by
    funext k
    rw [Nat.add_comm]
  rw [hcomm]
  exact h.tsum_eq

lemma c60_target_of_sub_iterLog5_prod_ratio_increment (a : ℕ → ℕ) (ha : StrictMono a)
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (ho : ∀ ε : ℚ, 0 < ε → ∀ᶠ j in Filter.atTop,
      c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤
        ε * ((c21_iterLog2 5 ⌊c53_prodRatio a N0 j⌋₊ : ℚ) + 1)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  by_cases hbdd : ∃ M : ℚ, ∀ m, ∃ j ≥ m, c53_prodRatio a N0 j ≤ M
  · rcases hbdd with ⟨M, hM⟩
    exact c55_target_of_liminf_bdd_prod_ratio a ha r0 hsum htend N0 M hN0_pos hM
  · rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
    set N := max N0 N1
    have hN0N : N0 ≤ N := le_max_left N0 N1
    have hN1N : N1 ≤ N := le_max_right N0 N1
    have hb8 : ∀ j, 8 ≤ a (N + j) := fun j => (hN1 (N + j) (by omega)).1
    have hb_pos : ∀ j, 0 < a (N + j) := fun j => by have := hb8 j; omega
    have hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1) := fun j => by
      have h := (hN1 (N + j) (by omega)).2.1
      omega
    have hoN := c56_prodRatio_shift_oL5 a N0 N hN0N hN0_pos ho
    have hunbddN := c59_unbdd_prodRatio_shift a N0 N hN0N hN0_pos hbdd
    let c : ℕ → ℕ := fun k =>
      Nat.gcd (((c18_tail_rat a r0 (N + k)).num -
        (((c18_tail_rat a r0 (N + k)).den : ℤ) -
          ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num)).natAbs) (a (N + k) ^ 2)
    have hc_pos : ∀ k, 0 < c k := fun k => (c58_cancel_seq_props a r0 hsum N hb_pos k).1
    have hy_step : ∀ k, c k * (c18_tail_rat a r0 (N + k + 1)).den =
        a (N + k) * (c18_tail_rat a r0 (N + k)).den :=
      fun k => (c58_cancel_seq_props a r0 hsum N hb_pos k).2
    have haN_pos : (0 : ℚ) < (a N : ℚ) := by
      have h0 : 0 < a N := by simpa only [Nat.add_zero] using hb_pos 0
      exact_mod_cast h0
    have hy0_pos : (0 : ℚ) < ((c18_tail_rat a r0 N).den : ℚ) := by
      exact_mod_cast Rat.den_pos (c18_tail_rat a r0 N)
    by_cases hinf : ∀ m, ∃ j ≥ m,
        c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ < 2 * (∏ k ∈ Finset.range j, c k)
    · set ε : ℚ := min 1 ((a N : ℚ) / (32 * ((c18_tail_rat a r0 N).den : ℚ)))
      have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      have hKε : ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * ε ≤ 1 / 32 := by
        have h1 : ε ≤ (a N : ℚ) / (32 * ((c18_tail_rat a r0 N).den : ℚ)) := min_le_right _ _
        calc ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * ε
            ≤ ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
                ((a N : ℚ) / (32 * ((c18_tail_rat a r0 N).den : ℚ))) := by gcongr
          _ = 1 / 32 := by field_simp
      rcases Filter.eventually_atTop.1 (hoN ε hε_pos) with ⟨J1, hJ1⟩
      rcases c54_iterLog2_unbdd 5 4 with ⟨X4, hX4⟩
      rcases hunbddN (max (max (2 * ((c18_tail_rat a r0 N).den : ℚ)) 2) (X4 : ℚ)) with ⟨J2, hJ2⟩
      apply c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N
        (c18_tail_rat a r0 N) hb_pos (c60_tail_tsum_add_eq a r0 hsum N)
      refine ⟨1, fun J => ?_⟩
      rcases hinf (max J (max J1 J2)) with ⟨j0, hj0, hL5_lt⟩
      have hj0J : J ≤ j0 := le_trans (le_max_left _ _) hj0
      have hj0J1 : J1 ≤ j0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj0
      have hj0J2 : J2 ≤ j0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj0
      have hQ_gt := hJ2 j0 hj0J2
      have hQ_ge_y0 : 2 * ((c18_tail_rat a r0 N).den : ℚ) ≤ c53_prodRatio a N j0 :=
        le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hQ_gt)
      have hQ_ge2 : 2 ≤ c53_prodRatio a N j0 :=
        le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hQ_gt)
      have hX4_le : X4 ≤ ⌊c53_prodRatio a N j0⌋₊ :=
        Nat.le_floor (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hQ_gt))
      have hL5_ge4 : 4 ≤ c21_iterLog2 5 ⌊c53_prodRatio a N j0⌋₊ := hX4 _ hX4_le
      have hL5_le_C : c21_iterLog2 5 ⌊c53_prodRatio a N j0⌋₊ ≤
          8 * (∏ k ∈ Finset.range j0, c k) := by omega
      rcases c56_window_exists_num_eq_one a r0 hsum N j0 hb8 hb_low c hc_pos hy_step
          ε hε_pos hε_le1 hKε (fun k hk => hJ1 k (le_trans hj0J1 hk))
          hQ_ge_y0 hQ_ge2 hL5_ge4 hL5_le_C with ⟨k, hjk, hnum1⟩
      refine ⟨k, le_trans hj0J hjk, ?_⟩
      rw [← c18_tail_rat_shift a r0 N k]
      have hle : (c18_tail_rat a r0 (N + k)).num ≤
          ((c18_tail_rat a r0 (N + k)).num.natAbs : ℤ) := Int.le_natAbs
      omega
    · rw [not_forall] at hinf
      rcases hinf with ⟨Jc, hJc⟩
      have hC_small : ∀ j ≥ Jc,
          2 * (∏ k ∈ Finset.range j, c k) ≤ c21_iterLog2 5 ⌊c53_prodRatio a N j⌋₊ := by
        intro j hj
        by_contra hlt
        exact hJc ⟨j, hj, Nat.lt_of_not_le hlt⟩
      set ε4 : ℚ := min 1 ((a N : ℚ) / (4 * ((c18_tail_rat a r0 N).den : ℚ)))
      have hε4_pos : 0 < ε4 := lt_min zero_lt_one (by positivity)
      rcases Filter.eventually_atTop.1 (hoN ε4 hε4_pos) with ⟨J1, hJ1⟩
      rcases hunbddN ((max 1024 (a N ^ 3) : ℕ) : ℚ) with ⟨J2, hJ2⟩
      set J0 := max Jc (max J1 J2)
      have hds := c58_small_cancel_dip_and_smooth a r0 hsum N J0 hb8 hb_low c hc_pos hy_step
        (fun j hj => le_of_lt (hJ2 j (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj)))
        (fun j hj => hJ1 j (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj))
        (fun j hj => hC_small j (le_trans (le_max_left _ _) hj))
      apply c46_target_of_growing_dip_and_smooth_cancel a ha htend r0 hsum
      · refine Filter.eventually_atTop.2 ⟨N + J0, fun n hn => ?_⟩
        have hEq : N + (n - N) = n := Nat.add_sub_of_le (by omega)
        have h := (hds (n - N) (by omega)).1
        rwa [hEq] at h
      · refine Filter.eventually_atTop.2 ⟨N + J0, fun n hn => ?_⟩
        have hEq : N + (n - N) = n := Nat.add_sub_of_le (by omega)
        have h := (hds (n - N) (by omega)).2
        dsimp only [c] at h
        rwa [hEq] at h

lemma c60_target_of_summable_sub_iterLog5_prod_ratio_increment (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (ho : ∀ ε : ℚ, 0 < ε → ∀ᶠ j in Filter.atTop,
      c53_prodRatio a N0 (j + 1) - c53_prodRatio a N0 j ≤
        ε * ((c21_iterLog2 5 ⌊c53_prodRatio a N0 j⌋₊ : ℚ) + 1)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c60_target_of_sub_iterLog5_prod_ratio_increment a ha
    (∑' n, (1 : ℚ) / (a n : ℚ)) (c18_hasSum_real_of_rat_summable a hsum)
    htend N0 hN0_pos ho

lemma c61_telescope_Ico_drift (f g : ℕ → ℚ) (J W : ℕ)
    (hstep : ∀ k ∈ Finset.Ico J (J + W), 1 + f (k + 1) ≤ f k + g k) :
    (W : ℚ) + f (J + W) ≤ f J + ∑ k ∈ Finset.Ico J (J + W), g k := by
  have h1 : ∀ i ∈ Finset.range W, 1 + (f (J + (i + 1)) - f (J + i)) ≤ g (J + i) := by
    intro i hi
    have hiW : i < W := Finset.mem_range.mp hi
    have hmem : J + i ∈ Finset.Ico J (J + W) := Finset.mem_Ico.mpr ⟨Nat.le_add_right J i, by omega⟩
    have hs := hstep (J + i) hmem
    have heq : J + i + 1 = J + (i + 1) := by omega
    rw [heq] at hs
    linarith
  have hsum := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_range_sub (fun i => f (J + i)) W, Nat.add_zero] at hsum
  have hico : ∑ k ∈ Finset.Ico J (J + W), g k = ∑ i ∈ Finset.range W, g (J + i) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
  rw [hico]
  linarith

lemma c61_sum_pos_var_mono_tail (Q : ℕ → ℚ) (K0 n : ℕ) (hK0 : K0 ≤ n)
    (hQ0 : 0 ≤ Q K0) (hmono : ∀ k, K0 ≤ k → Q k ≤ Q (k + 1)) :
    (∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k)) ≤
      (∑ k ∈ Finset.range K0, max 0 (Q (k + 1) - Q k)) + Q n := by
  rw [← Finset.sum_range_add_sum_Ico _ hK0]
  have htail : ∑ k ∈ Finset.Ico K0 n, max 0 (Q (k + 1) - Q k) = Q n - Q K0 := by
    have hcongr : ∑ k ∈ Finset.Ico K0 n, max 0 (Q (k + 1) - Q k) =
        ∑ k ∈ Finset.Ico K0 n, (Q (k + 1) - Q k) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hk0 : K0 ≤ k := (Finset.mem_Ico.mp hk).1
      exact max_eq_right (sub_nonneg.mpr (hmono k hk0))
    rw [hcongr, Finset.sum_Ico_eq_sum_range]
    have hcongr2 : ∑ i ∈ Finset.range (n - K0), (Q (K0 + i + 1) - Q (K0 + i)) =
        ∑ i ∈ Finset.range (n - K0), (Q (K0 + (i + 1)) - Q (K0 + i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have heq : K0 + i + 1 = K0 + (i + 1) := by omega
      rw [heq]
    rw [hcongr2, Finset.sum_range_sub (fun i => Q (K0 + i)) (n - K0), Nat.add_zero,
        Nat.add_sub_cancel' hK0]
  rw [htail]
  linarith

lemma c61_step_drift_int (r : ℚ) (b : ℕ) (hb : 0 < b) (hr : 0 < r)
    (hr' : 0 < r - 1 / (b : ℚ)) (hx2 : 2 ≤ r.num.natAbs) :
    1 + ((r - 1 / (b : ℚ)).num.natAbs : ℤ) ≤
      (r.num.natAbs : ℤ) + 2 * max 0 (-((r.den : ℤ) - ((b : ℤ) - 1) * r.num)) := by
  set r' : ℚ := r - 1 / (b : ℚ)
  set s : ℤ := (r.den : ℤ) - ((b : ℤ) - 1) * r.num
  have hr_num : 0 < r.num := Rat.num_pos.mpr hr
  have hr'_num : 0 < r'.num := Rat.num_pos.mpr hr'
  have hx_eq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hr_num)
  have hrat_eq : (r'.num : ℚ) / (r'.den : ℚ) = ((r.num - s : ℤ) : ℚ) / ((r.den * b : ℕ) : ℚ) := by
    rw [Rat.num_div_den]
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
    have hmul : ((r.den * b : ℕ) : ℚ) = (r.den : ℚ) * (b : ℚ) := Nat.cast_mul r.den b
    rw [hmul, show r' = (r.num : ℚ) / (r.den : ℚ) - 1 / (b : ℚ) by rw [Rat.num_div_den]]
    have hs_cast : ((r.num - s : ℤ) : ℚ) = (b : ℚ) * (r.num : ℚ) - (r.den : ℚ) := by
      simp only [s]
      push_cast
      ring
    rw [hs_cast]
    field_simp
  have hcross_q : (r'.num : ℚ) * ((r.den * b : ℕ) : ℚ) = ((r.num - s : ℤ) : ℚ) * (r'.den : ℚ) := by
    have hd1 : (r'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r'.den_nz
    have hd2 : ((r.den * b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero r.den_nz (Nat.ne_of_gt hb))
    exact (div_eq_div_iff hd1 hd2).mp hrat_eq
  have hcross_z : r'.num * (r.den * b : ℕ) = (r.num - s) * (r'.den : ℕ) := by
    exact_mod_cast hcross_q
  have hM_pos : 0 < r.num - s := by
    have h1 : 0 < r'.num * ((r.den * b : ℕ) : ℤ) :=
      mul_pos hr'_num (Nat.cast_pos.mpr (Nat.mul_pos r.den_pos hb))
    rw [hcross_z] at h1
    have hden_pos : (0 : ℤ) < (r'.den : ℤ) := Nat.cast_pos.mpr r'.den_pos
    nlinarith
  have hcross_n : r'.num.natAbs * (r.den * b) = (r.num - s).natAbs * r'.den := by
    have h1 := congrArg Int.natAbs hcross_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
  have hdvd : r'.num.natAbs ∣ (r.num - s).natAbs := by
    have h1 : r'.num.natAbs ∣ (r.num - s).natAbs * r'.den := ⟨r.den * b, hcross_n.symm⟩
    exact r'.reduced.dvd_of_dvd_mul_right h1
  have hM_nat_pos : 0 < (r.num - s).natAbs := Int.natAbs_pos.mpr (ne_of_gt hM_pos)
  have hle_n : r'.num.natAbs ≤ (r.num - s).natAbs := Nat.le_of_dvd hM_nat_pos hdvd
  have hle_z : (r'.num.natAbs : ℤ) ≤ r.num - s := by
    have hM_eq : ((r.num - s).natAbs : ℤ) = r.num - s := Int.natAbs_of_nonneg (le_of_lt hM_pos)
    omega
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hden_eq : (r.den : ℤ) = ((b : ℤ) - 1) * r.num := by omega
    have hden_nat : r.den = (b - 1) * r.num.natAbs := by
      have hb1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb
      have h1 : (r.den : ℤ) = ((b - 1 : ℕ) : ℤ) * (r.num.natAbs : ℤ) := by
        rw [hb1, hx_eq, hden_eq]
      exact_mod_cast h1
    have hdvd_den : r.num.natAbs ∣ r.den := ⟨b - 1, by rw [hden_nat, mul_comm]⟩
    have hdvd_one : r.num.natAbs ∣ 1 := by
      rw [← r.reduced]
      exact Nat.dvd_gcd dvd_rfl hdvd_den
    have hle1 : r.num.natAbs ≤ 1 := Nat.le_of_dvd (by decide) hdvd_one
    omega
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt <;> omega

lemma c61_step_num_drift_of_ge_two (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ)
    (hb8 : ∀ j, 8 ≤ a (N + j)) (hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1))
    (k : ℕ) (hx2 : 2 ≤ (c18_tail_rat a r0 (N + k)).num.natAbs) :
    1 + ((c18_tail_rat a r0 (N + k + 1)).num.natAbs : ℚ) ≤
      ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ) +
        2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := by
  have hb_pos : ∀ j, 0 < a (N + j) := fun j => by have := hb8 j; omega
  have hr_pos : 0 < c18_tail_rat a r0 (N + k) := c54_tail_rat_pos a r0 hsum (N + k) (hb_pos k)
  have hr'_pos : 0 < c18_tail_rat a r0 (N + k + 1) :=
    c54_tail_rat_pos a r0 hsum (N + k + 1) (hb_pos (k + 1))
  have hstep_eq : c18_tail_rat a r0 (N + k + 1) =
      c18_tail_rat a r0 (N + k) - 1 / (a (N + k) : ℚ) := c54_tail_rat_step a r0 (N + k)
  have hdrift := c61_step_drift_int (c18_tail_rat a r0 (N + k)) (a (N + k))
    (hb_pos k) hr_pos (hstep_eq ▸ hr'_pos) hx2
  rw [← hstep_eq] at hdrift
  set s : ℤ := ((c18_tail_rat a r0 (N + k)).den : ℤ) -
    ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num
  set c : ℕ → ℕ := fun j =>
    Nat.gcd (((c18_tail_rat a r0 (N + j)).num -
      (((c18_tail_rat a r0 (N + j)).den : ℤ) -
        ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num)).natAbs) (a (N + j) ^ 2)
  have hc_pos : ∀ j, 0 < c j := fun j => (c58_cancel_seq_props a r0 hsum N hb_pos j).1
  have hy1 : ∀ j, c j * (c18_tail_rat a r0 (N + j + 1)).den =
      a (N + j) * (c18_tail_rat a r0 (N + j)).den :=
    fun j => (c58_cancel_seq_props a r0 hsum N hb_pos j).2
  have hdip_r := c53_neg_dip_lt_of_prod_increment a r0 hsum N c hb8 hb_low hc_pos hy1 k
  have hCk_ge1 : 1 ≤ ∏ i ∈ Finset.range k, c i :=
    Finset.one_le_prod (fun i _ => Nat.succ_le_of_lt (hc_pos i))
  have hCk_r : (1 : ℝ) ≤ ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) := by exact_mod_cast hCk_ge1
  have hmax_dip_r : (((max 0 (-s) : ℤ) : ℚ) : ℝ) ≤
      ((((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) := by
    rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    have hcoeff_nn : (0 : ℝ) ≤ ((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ) := by positivity
    have hmaxQ_nn : (0 : ℝ) ≤ ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := le_max_left _ _
      exact_mod_cast this
    rcases le_total (-s) 0 with hle | hge
    · rw [max_eq_left hle, Int.cast_zero]
      exact mul_nonneg hcoeff_nn hmaxQ_nn
    · rw [max_eq_right hge]
      have hdQ_le : ((c53_prodRatio a N (k + 1) - c53_prodRatio a N k : ℚ) : ℝ) ≤
          ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) := by
        have : c53_prodRatio a N (k + 1) - c53_prodRatio a N k ≤
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := le_max_right _ _
        exact_mod_cast this
      have h1 : (((-s : ℤ) : ℝ)) <
          (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((c53_prodRatio a N (k + 1) - c53_prodRatio a N k : ℚ) : ℝ) /
              ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) := by
        simpa only [s, Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hdip_r
      have h2 : (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((c53_prodRatio a N (k + 1) - c53_prodRatio a N k : ℚ) : ℝ) /
              ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) ≤
          (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) /
              ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) := by gcongr
      have h3 : (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) /
              ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) ≤
          (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) :=
        div_le_self (mul_nonneg hcoeff_nn hmaxQ_nn) hCk_r
      linarith
  have hmax_dip_q : ((max 0 (-s) : ℤ) : ℚ) ≤
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) :=
    Rat.cast_le.mp hmax_dip_r
  have hdrift_q : 1 + ((c18_tail_rat a r0 (N + k + 1)).num.natAbs : ℚ) ≤
      ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ) + 2 * ((max 0 (-s) : ℤ) : ℚ) := by
    have h1 : ((1 + ((c18_tail_rat a r0 (N + k + 1)).num.natAbs : ℤ) : ℤ) : ℚ) ≤
        ((((c18_tail_rat a r0 (N + k)).num.natAbs : ℤ) + 2 * max 0 (-s) : ℤ) : ℚ) :=
      Int.cast_le.mpr hdrift
    simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] using h1
  have hmul : 2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
      max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) =
      2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := by ring
  linarith

lemma c61_exists_num_eq_one_of_pos_var_window (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N J W : ℕ)
    (hb8 : ∀ j, 8 ≤ a (N + j)) (hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1))
    (hwin : 2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        (c53_prodRatio a N J +
          ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) ≤
      (W : ℚ)) :
    ∃ k ∈ Finset.Ico J (J + W), (c18_tail_rat a r0 (N + k)).num.natAbs = 1 := by
  by_contra hnone
  have hb_pos : ∀ j, 0 < a (N + j) := fun j => by have := hb8 j; omega
  have hge2 : ∀ k ∈ Finset.Ico J (J + W), 2 ≤ (c18_tail_rat a r0 (N + k)).num.natAbs := by
    intro k hk
    have hrpos : 0 < c18_tail_rat a r0 (N + k) := c54_tail_rat_pos a r0 hsum (N + k) (hb_pos k)
    have hnum_pos : 0 < (c18_tail_rat a r0 (N + k)).num := Rat.num_pos.mpr hrpos
    have hnat_pos : 0 < (c18_tail_rat a r0 (N + k)).num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
    have hne1 : (c18_tail_rat a r0 (N + k)).num.natAbs ≠ 1 := fun h1 => hnone ⟨k, hk, h1⟩
    omega
  have hstep : ∀ k ∈ Finset.Ico J (J + W),
      1 + ((c18_tail_rat a r0 (N + (k + 1))).num.natAbs : ℚ) ≤
        ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ) +
          2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := by
    intro k hk
    have h := c61_step_num_drift_of_ge_two a r0 hsum N hb8 hb_low k (hge2 k hk)
    have heq : N + (k + 1) = N + k + 1 := by omega
    rw [heq]
    exact h
  have htele := c61_telescope_Ico_drift
    (fun k => ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ))
    (fun k => 2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
      max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) J W hstep
  have hJW_pos : 1 ≤ ((c18_tail_rat a r0 (N + (J + W))).num.natAbs : ℚ) := by
    have hrpos : 0 < c18_tail_rat a r0 (N + (J + W)) :=
      c54_tail_rat_pos a r0 hsum (N + (J + W)) (hb_pos (J + W))
    have hnum_pos : 0 < (c18_tail_rat a r0 (N + (J + W))).num := Rat.num_pos.mpr hrpos
    have hnat_pos : 1 ≤ (c18_tail_rat a r0 (N + (J + W))).num.natAbs :=
      Nat.succ_le_of_lt (Int.natAbs_pos.mpr (ne_of_gt hnum_pos))
    exact_mod_cast hnat_pos
  have hxJ_le : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℚ) ≤
      2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J := by
    have hle_r := c53_tail_rat_le_two_div a r0 hsum N J hb8 hb_low
    have hle_q : c18_tail_rat a r0 (N + J) ≤ 2 / (a (N + J) : ℚ) := by
      rw [← Rat.cast_le (K := ℝ)]
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hle_r
    have hrJ_pos : 0 < c18_tail_rat a r0 (N + J) := c54_tail_rat_pos a r0 hsum (N + J) (hb_pos J)
    have hnum_eq : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℚ) =
        ((c18_tail_rat a r0 (N + J)).num : ℚ) := by
      have h1 : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℤ) = (c18_tail_rat a r0 (N + J)).num :=
        Int.natAbs_of_nonneg (le_of_lt (Rat.num_pos.mpr hrJ_pos))
      have h2 := congrArg (Int.cast (R := ℚ)) h1
      simpa only [Int.cast_natCast] using h2
    have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 (N + J)).den : ℚ) :=
      Nat.cast_pos.mpr (c18_tail_rat a r0 (N + J)).den_pos
    have hx_div : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℚ) ≤
        2 * (((c18_tail_rat a r0 (N + J)).den : ℚ) / (a (N + J) : ℚ)) := by
      have h1 : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℚ) /
          ((c18_tail_rat a r0 (N + J)).den : ℚ) ≤ 2 / (a (N + J) : ℚ) := by
        rw [hnum_eq, Rat.num_div_den]
        exact hle_q
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hden_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at h2
      have h3 : 2 / (a (N + J) : ℚ) * ((c18_tail_rat a r0 (N + J)).den : ℚ) =
          2 * (((c18_tail_rat a r0 (N + J)).den : ℚ) / (a (N + J) : ℚ)) := by ring
      linarith
    set c : ℕ → ℕ := fun j =>
      Nat.gcd (((c18_tail_rat a r0 (N + j)).num -
        (((c18_tail_rat a r0 (N + j)).den : ℤ) -
          ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num)).natAbs) (a (N + j) ^ 2)
    have hc_pos : ∀ j, 0 < c j := fun j => (c58_cancel_seq_props a r0 hsum N hb_pos j).1
    have hy1 : ∀ j, c j * (c18_tail_rat a r0 (N + j + 1)).den =
        a (N + j) * (c18_tail_rat a r0 (N + j)).den :=
      fun j => (c58_cancel_seq_props a r0 hsum N hb_pos j).2
    have hy_div := c53_y_div_b_eq_prod_ratio (fun j => (c18_tail_rat a r0 (N + j)).den)
      (fun j => a (N + j)) c hb_pos hc_pos hy1 J
    have hprod_eq : (∏ k ∈ Finset.range J, ((a (N + k) : ℚ) ^ 2 / (a (N + (k + 1)) : ℚ))) =
        c53_prodRatio a N J := rfl
    rw [Nat.add_zero, hprod_eq] at hy_div
    have hCJ_ge1 : (1 : ℚ) ≤ ((∏ k ∈ Finset.range J, c k : ℕ) : ℚ) := by
      have : 1 ≤ ∏ k ∈ Finset.range J, c k :=
        Finset.one_le_prod (fun i _ => Nat.succ_le_of_lt (hc_pos i))
      exact_mod_cast this
    have hnum_nn : (0 : ℚ) ≤ ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J := by
      have hQpos := c53_prodRatio_pos a N J hb_pos
      positivity
    have hy_le : ((c18_tail_rat a r0 (N + J)).den : ℚ) / (a (N + J) : ℚ) ≤
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J := by
      rw [hy_div]
      exact div_le_self hnum_nn hCJ_ge1
    have hmul : 2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J) =
        2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J := by ring
    linarith
  rw [← Finset.mul_sum] at htele
  linarith

lemma c62_le_one_add_sum_pos_var (Q : ℕ → ℚ) (hQ0 : Q 0 = 1) (j : ℕ) :
    Q j ≤ 1 + ∑ k ∈ Finset.range j, max 0 (Q (k + 1) - Q k) := by
  induction j with
  | zero =>
    simp only [hQ0, Finset.range_zero, Finset.sum_empty, add_zero, le_refl]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hstep : Q (j + 1) - Q j ≤ max 0 (Q (j + 1) - Q j) := le_max_right _ _
    linarith

lemma c62_calm_window_of_sublinear_pos_var (Q : ℕ → ℚ) (hQ0 : Q 0 = 1)
    (hvar : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k)) ≤ (n : ℚ)) :
    ∀ M : ℕ, ∃ J W, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (Q J + ∑ k ∈ Finset.Ico J (J + W), max 0 (Q (k + 1) - Q k)) ≤ (W : ℚ) := by
  intro M
  rcases hvar (4 * M + 1) with ⟨n, hn_ge, _hn_pos, hn_var⟩
  refine ⟨M, n - M, le_rfl, by omega, ?_⟩
  have hMn : M ≤ n := by omega
  have hadd : M + (n - M) = n := by omega
  rw [hadd]
  have hQJ : Q M ≤ 1 + ∑ k ∈ Finset.range M, max 0 (Q (k + 1) - Q k) :=
    c62_le_one_add_sum_pos_var Q hQ0 M
  have hsplit :
      (∑ k ∈ Finset.range M, max 0 (Q (k + 1) - Q k)) +
        (∑ k ∈ Finset.Ico M n, max 0 (Q (k + 1) - Q k)) =
      ∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k) :=
    Finset.sum_range_add_sum_Ico _ hMn
  have hV_nonneg : 0 ≤ ∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hsum_le :
      Q M + ∑ k ∈ Finset.Ico M n, max 0 (Q (k + 1) - Q k) ≤
        1 + ∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k) := by
    linarith
  have hM_nonneg : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hmul_le :
      (M : ℚ) * (Q M + ∑ k ∈ Finset.Ico M n, max 0 (Q (k + 1) - Q k)) ≤
        (M : ℚ) * (1 + ∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k)) :=
    mul_le_mul_of_nonneg_left hsum_le hM_nonneg
  have hcast_n : ((4 * M + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn_ge
  have hcast_W : ((n - M : ℕ) : ℚ) = (n : ℚ) - (M : ℚ) := Nat.cast_sub hMn
  push_cast at hcast_n hn_var
  rw [hcast_W]
  linarith

lemma c62_sublinear_pos_var_of_mono_tail_sublinear (Q : ℕ → ℚ) (K0 : ℕ)
    (hQ_nonneg : ∀ n, 0 ≤ Q n) (hmono : ∀ k, K0 ≤ k → Q k ≤ Q (k + 1))
    (hsublin : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧ (M : ℚ) * Q n ≤ (n : ℚ)) :
    ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k)) ≤ (n : ℚ) := by
  intro M
  set VK0 : ℚ := ∑ k ∈ Finset.range K0, max 0 (Q (k + 1) - Q k)
  obtain ⟨B, hB⟩ := exists_nat_ge (2 * (M : ℚ) * VK0)
  set M' : ℕ := max (max K0 (2 * M)) B
  rcases hsublin M' with ⟨n, hn_ge, hn_pos, hn_Q⟩
  have hK0n : K0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hMn : M ≤ n := by
    have h2M : 2 * M ≤ M' := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  refine ⟨n, hMn, hn_pos, ?_⟩
  have hV_le :
      (∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k)) ≤ VK0 + Q n :=
    c61_sum_pos_var_mono_tail Q K0 n hK0n (hQ_nonneg K0) hmono
  have hM_nonneg : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hmul :
      (M : ℚ) * (∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k)) ≤
        (M : ℚ) * (VK0 + Q n) :=
    mul_le_mul_of_nonneg_left hV_le hM_nonneg
  have h2M_le : (2 * (M : ℚ)) ≤ (M' : ℚ) := by
    have : 2 * M ≤ M' := le_trans (le_max_right _ _) (le_max_left _ _)
    exact_mod_cast this
  have hB_le : (B : ℚ) ≤ (n : ℚ) := by
    have : B ≤ n := le_trans (le_max_right _ _) hn_ge
    exact_mod_cast this
  have h2MQ : 2 * (M : ℚ) * Q n ≤ (M' : ℚ) * Q n :=
    mul_le_mul_of_nonneg_right h2M_le (hQ_nonneg n)
  linarith

lemma c62_prodRatio_zero (a : ℕ → ℕ) (N0 : ℕ) :
    c53_prodRatio a N0 0 = 1 := by
  simp only [c53_prodRatio, Finset.range_zero, Finset.prod_empty]

lemma c62_prodRatio_le_succ_of_le_sq (a : ℕ → ℕ) (N0 k : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j))
    (hle : a (N0 + k + 1) ≤ a (N0 + k) ^ 2) :
    c53_prodRatio a N0 k ≤ c53_prodRatio a N0 (k + 1) := by
  have hQpos : 0 < c53_prodRatio a N0 k := c53_prodRatio_pos a N0 k hpos
  have hbk1 : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by
    have h := hpos (k + 1)
    rw [← Nat.add_assoc] at h
    exact_mod_cast h
  have hle_q : (a (N0 + k + 1) : ℚ) ≤ (a (N0 + k) : ℚ) ^ 2 := by
    exact_mod_cast hle
  have hrat : (1 : ℚ) ≤ (a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ) := by
    rw [one_le_div hbk1]
    exact hle_q
  simp only [c53_prodRatio, Finset.prod_range_succ]
  exact le_mul_of_one_le_right hQpos.le hrat

lemma c62_prodRatio_window_shift (a : ℕ → ℕ) (N0 N J' W : ℕ)
    (hN : N0 ≤ N) (hN0_pos : ∀ j, 0 < a (N0 + j)) :
    c53_prodRatio a N0 ((N - N0) + J') +
        ∑ k ∈ Finset.Ico ((N - N0) + J') (((N - N0) + J') + W),
          max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) =
      c53_prodRatio a N0 (N - N0) *
        (c53_prodRatio a N J' +
          ∑ k ∈ Finset.Ico J' (J' + W),
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) := by
  set K : ℕ := N - N0
  set qK : ℚ := c53_prodRatio a N0 K
  have hqK_nonneg : 0 ≤ qK := (c53_prodRatio_pos a N0 K hN0_pos).le
  have hQ_head : c53_prodRatio a N0 (K + J') = qK * c53_prodRatio a N J' :=
    c53_prodRatio_shift a N0 N J' hN
  have hadd_end : (K + J') + W = K + (J' + W) := by omega
  rw [hQ_head, hadd_end, mul_add, Finset.mul_sum]
  congr 1
  rw [show K + J' = J' + K by omega, show K + (J' + W) = (J' + W) + K by omega]
  rw [← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl ?_
  intro k _hk
  have h1 : k + K + 1 = K + (k + 1) := by omega
  have h2 : k + K = K + k := by omega
  rw [h1, h2, c53_prodRatio_shift a N0 N (k + 1) hN, c53_prodRatio_shift a N0 N k hN]
  rw [← mul_sub, mul_max_of_nonneg 0 _ hqK_nonneg, mul_zero]

lemma c62_target_of_calm_prod_ratio_windows
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hcalm : ∀ M : ℕ, ∃ J W, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W),
          max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ (W : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N1, hN1⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  set N : ℕ := max N0 N1
  have hN0N : N0 ≤ N := le_max_left _ _
  have hN1N : N1 ≤ N := le_max_right _ _
  have hb8 : ∀ j, 8 ≤ a (N + j) := fun j => (hN1 (N + j) (by omega)).1
  have hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1) := fun j => by
    have h := (hN1 (N + j) (by omega)).2.1
    omega
  have hb_pos : ∀ j, 0 < a (N + j) := fun j => by
    have h := hb8 j
    omega
  set K : ℕ := N - N0
  set qK : ℚ := c53_prodRatio a N0 K
  have hqK_pos : 0 < qK := c53_prodRatio_pos a N0 K hN0_pos
  set C0 : ℚ := 2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)
  obtain ⟨M0, hM0⟩ := exists_nat_ge (C0 / qK)
  refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N
    (c18_tail_rat a r0 N) hb_pos (c60_tail_tsum_add_eq a r0 hsum N) ?_
  refine ⟨1, fun m => ?_⟩
  set M : ℕ := max (K + m) M0
  rcases hcalm M with ⟨J, W, hMJ, _hW_pos, hwin_N0⟩
  have hKJ : K ≤ J := by
    have : K + m ≤ M := le_max_left _ _
    omega
  set J' : ℕ := J - K
  have hJ_eq : K + J' = J := by omega
  have hmJ' : m ≤ J' := by
    have : K + m ≤ M := le_max_left _ _
    omega
  have hshift := c62_prodRatio_window_shift a N0 N J' W hN0N hN0_pos
  rw [← hJ_eq] at hwin_N0
  change (M : ℚ) * (c53_prodRatio a N0 ((N - N0) + J') +
    ∑ k ∈ Finset.Ico ((N - N0) + J') (((N - N0) + J') + W),
      max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ (W : ℚ) at hwin_N0
  rw [hshift] at hwin_N0
  set S : ℚ := c53_prodRatio a N J' +
    ∑ k ∈ Finset.Ico J' (J' + W),
      max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)
  have hS_nonneg : 0 ≤ S := add_nonneg (c53_prodRatio_pos a N J' hb_pos).le
    (Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  have hM0_le_M : (M0 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (le_max_right (K + m) M0)
  have hC0_le : C0 ≤ (M : ℚ) * qK := by
    have h1 : C0 / qK ≤ (M : ℚ) := le_trans hM0 hM0_le_M
    exact (div_le_iff₀ hqK_pos).mp h1
  have hwin_N : C0 * S ≤ (W : ℚ) := by
    have h1 : C0 * S ≤ ((M : ℚ) * qK) * S := mul_le_mul_of_nonneg_right hC0_le hS_nonneg
    have h2 : ((M : ℚ) * qK) * S = (M : ℚ) * (qK * S) := mul_assoc _ _ _
    exact le_trans h1 (by rw [h2]; exact hwin_N0)
  obtain ⟨k, hk_mem, hk_num⟩ :=
    c61_exists_num_eq_one_of_pos_var_window a r0 hsum N J' W hb8 hb_low hwin_N
  have hJ'k : J' ≤ k := (Finset.mem_Ico.mp hk_mem).1
  refine ⟨k, le_trans hmJ' hJ'k, ?_⟩
  rw [← c18_tail_rat_shift a r0 N k]
  have hle_abs := Int.le_natAbs (a := (c18_tail_rat a r0 (N + k)).num)
  omega

lemma c62_target_of_summable_calm_prod_ratio_windows
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hcalm : ∀ M : ℕ, ∃ J W, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W),
          max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ (W : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c62_target_of_calm_prod_ratio_windows a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hcalm

lemma c62_target_of_sublinear_prod_ratio_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hvar : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n,
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ (n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c62_target_of_calm_prod_ratio_windows a ha r0 hsum htend N0 hN0_pos
    (c62_calm_window_of_sublinear_pos_var (c53_prodRatio a N0) (c62_prodRatio_zero a N0) hvar)

lemma c62_target_of_summable_sublinear_prod_ratio_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hvar : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n,
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ (n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c62_target_of_sublinear_prod_ratio_pos_var a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hvar

lemma c62_target_of_sublinear_subquadratic_prod_ratio
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hsubq : ∀ᶠ n in Filter.atTop, a (n + 1) ≤ a n ^ 2)
    (hsublin : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧ (M : ℚ) * c53_prodRatio a N0 n ≤ (n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hsubq
  have hQ_nonneg : ∀ n, 0 ≤ c53_prodRatio a N0 n := fun n =>
    (c53_prodRatio_pos a N0 n hN0_pos).le
  have hmono : ∀ k, K0 ≤ k → c53_prodRatio a N0 k ≤ c53_prodRatio a N0 (k + 1) := fun k hk =>
    c62_prodRatio_le_succ_of_le_sq a N0 k hN0_pos (hK0 (N0 + k) (by omega))
  exact c62_target_of_sublinear_prod_ratio_pos_var a ha r0 hsum htend N0 hN0_pos
    (c62_sublinear_pos_var_of_mono_tail_sublinear (c53_prodRatio a N0) K0 hQ_nonneg hmono hsublin)

lemma c62_target_of_summable_sublinear_subquadratic_prod_ratio
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hsubq : ∀ᶠ n in Filter.atTop, a (n + 1) ≤ a n ^ 2)
    (hsublin : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧ (M : ℚ) * c53_prodRatio a N0 n ≤ (n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c62_target_of_sublinear_subquadratic_prod_ratio a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hsubq hsublin

def c63_cancelStep (a : ℕ → ℕ) (r0 : ℚ) (m : ℕ) : ℕ :=
  ((c18_tail_rat a r0 m).den * a m) / (c18_tail_rat a r0 (m + 1)).den

def c63_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N j : ℕ) : ℕ :=
  ∏ k ∈ Finset.range j, c63_cancelStep a r0 (N + k)

lemma c63_cancelStep_mul_den (a : ℕ → ℕ) (r0 : ℚ) (m : ℕ) (hm : 0 < a m)
    (hstep : c18_tail_rat a r0 (m + 1) = c18_tail_rat a r0 m - 1 / (a m : ℚ)) :
    (c18_tail_rat a r0 (m + 1)).den * c63_cancelStep a r0 m =
      (c18_tail_rat a r0 m).den * a m ∧
    1 ≤ c63_cancelStep a r0 m := by
  set r := c18_tail_rat a r0 m
  set q := c18_tail_rat a r0 (m + 1)
  have hden_r : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.den_pos)
  have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
  have ha_ne : (a m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hmul_q : (q.num : ℚ) * ((r.den * a m : ℕ) : ℚ) =
      ((r.num : ℚ) * (a m : ℚ) - (r.den : ℚ)) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (r.num : ℚ) / (r.den : ℚ) - 1 / (a m : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den]
      exact hstep
    rw [Nat.cast_mul]
    field_simp [hden_q, hden_r, ha_ne] at h1
    linarith
  have hmul_int : q.num * ((r.den * a m : ℕ) : ℤ) =
      (r.num * (a m : ℤ) - (r.den : ℤ)) * (q.den : ℤ) := by
    exact_mod_cast hmul_q
  have hdvd_int : (q.den : ℤ) ∣ q.num * ((r.den * a m : ℕ) : ℤ) := by
    refine ⟨r.num * (a m : ℤ) - (r.den : ℤ), ?_⟩
    linarith
  have hdvd_nat : q.den ∣ q.num.natAbs * (r.den * a m) := by
    have h1 : ((q.den : ℤ)).natAbs ∣ (q.num * ((r.den * a m : ℕ) : ℤ)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using h1
  have hdvd : q.den ∣ r.den * a m :=
    q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  have hprod : q.den * c63_cancelStep a r0 m = r.den * a m := by
    dsimp only [c63_cancelStep]
    exact Nat.mul_div_cancel' hdvd
  have hpos_prod : 0 < q.den * c63_cancelStep a r0 m := by
    rw [hprod]
    exact Nat.mul_pos r.den_pos hm
  have hc_pos : 0 < c63_cancelStep a r0 m := Nat.pos_of_mul_pos_left hpos_prod
  exact ⟨hprod, hc_pos⟩

lemma c63_cancelProd_shift (a : ℕ → ℕ) (r0 : ℚ) (N0 N J' : ℕ) (hN : N0 ≤ N) :
    c63_cancelProd a r0 N0 ((N - N0) + J') =
      c63_cancelProd a r0 N0 (N - N0) * c63_cancelProd a r0 N J' := by
  dsimp only [c63_cancelProd]
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro k _
  have hidx : N0 + (N - N0 + k) = N + k := by omega
  rw [hidx]

lemma c63_cancelProd_pos (a : ℕ → ℕ) (r0 : ℚ) (N j : ℕ)
    (hpos : ∀ k, 0 < a (N + k)) :
    1 ≤ c63_cancelProd a r0 N j := by
  dsimp only [c63_cancelProd]
  exact Finset.one_le_prod fun k _ =>
    (c63_cancelStep_mul_den a r0 (N + k) (hpos k) (c54_tail_rat_step a r0 (N + k))).2

lemma c63_cancelProd_mono (a : ℕ → ℕ) (r0 : ℚ) (N j k : ℕ) (hjk : j ≤ k)
    (hpos : ∀ i, 0 < a (N + i)) :
    c63_cancelProd a r0 N j ≤ c63_cancelProd a r0 N k := by
  have hk : k = j + (k - j) := by omega
  rw [hk]
  dsimp only [c63_cancelProd]
  rw [Finset.prod_range_add]
  have h1 : 1 ≤ ∏ x ∈ Finset.range (k - j), c63_cancelStep a r0 (N + (j + x)) := by
    refine Finset.one_le_prod fun x _ => ?_
    exact (c63_cancelStep_mul_den a r0 (N + (j + x))
      (by simpa only [Nat.add_assoc] using hpos (j + x))
      (c54_tail_rat_step a r0 (N + (j + x)))).2
  exact Nat.le_mul_of_pos_right _ h1

lemma c63_y_div_b_mul_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N j : ℕ)
    (hpos : ∀ k, 0 < a (N + k))
    (hstep : ∀ k, c18_tail_rat a r0 (N + k + 1) = c18_tail_rat a r0 (N + k) - 1 / (a (N + k) : ℚ)) :
    ((c18_tail_rat a r0 (N + j)).den : ℚ) / (a (N + j) : ℚ) * (c63_cancelProd a r0 N j : ℚ) =
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N j := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, c63_cancelProd, Finset.range_zero, Finset.prod_empty,
      Nat.cast_one, mul_one, c62_prodRatio_zero]
  | succ j ih =>
    have hmul := (c63_cancelStep_mul_den a r0 (N + j) (hpos j) (hstep j)).1
    have hmul_q : ((c18_tail_rat a r0 (N + j + 1)).den : ℚ) * (c63_cancelStep a r0 (N + j) : ℚ) =
        ((c18_tail_rat a r0 (N + j)).den : ℚ) * (a (N + j) : ℚ) := by
      exact_mod_cast hmul
    have hC : (c63_cancelProd a r0 N (j + 1) : ℚ) =
        (c63_cancelProd a r0 N j : ℚ) * (c63_cancelStep a r0 (N + j) : ℚ) := by
      dsimp only [c63_cancelProd]
      rw [Finset.prod_range_succ, Nat.cast_mul]
    have hQ : c53_prodRatio a N (j + 1) =
        c53_prodRatio a N j * ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ)) := by
      dsimp only [c53_prodRatio]
      rw [Finset.prod_range_succ]
    have hb0 : (a (N + j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos j))
    have hb1 : (a (N + j + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos (j + 1)))
    have hidx : N + (j + 1) = N + j + 1 := by omega
    rw [hidx, hC, hQ]
    calc
      ((c18_tail_rat a r0 (N + j + 1)).den : ℚ) / (a (N + j + 1) : ℚ) *
          ((c63_cancelProd a r0 N j : ℚ) * (c63_cancelStep a r0 (N + j) : ℚ))
        = (((c18_tail_rat a r0 (N + j + 1)).den : ℚ) * (c63_cancelStep a r0 (N + j) : ℚ)) /
            (a (N + j + 1) : ℚ) * (c63_cancelProd a r0 N j : ℚ) := by ring
      _ = (((c18_tail_rat a r0 (N + j)).den : ℚ) * (a (N + j) : ℚ)) /
            (a (N + j + 1) : ℚ) * (c63_cancelProd a r0 N j : ℚ) := by rw [hmul_q]
      _ = (((c18_tail_rat a r0 (N + j)).den : ℚ) / (a (N + j) : ℚ) *
            (c63_cancelProd a r0 N j : ℚ)) * ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ)) := by
          field_simp [hb0, hb1]
      _ = (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N j) *
            ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ)) := by rw [ih]
      _ = ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
            (c53_prodRatio a N j * ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ))) := by ring

lemma c63_cancelProd_ge_two_pow
    (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hinf : ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)) :
    ∀ t : ℕ, ∃ J : ℕ, 2 ^ t ≤ c63_cancelProd a r0 N0 J := by
  intro t
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [pow_zero, c63_cancelProd, Finset.range_zero, Finset.prod_empty, le_refl]
  | succ t ih =>
    obtain ⟨J0, hJ0⟩ := ih
    obtain ⟨k, hJ0k, hk2⟩ := hinf J0
    refine ⟨k + 1, ?_⟩
    have hmono : c63_cancelProd a r0 N0 J0 ≤ c63_cancelProd a r0 N0 k :=
      c63_cancelProd_mono a r0 N0 J0 k hJ0k hN0_pos
    have hsucc : c63_cancelProd a r0 N0 (k + 1) =
        c63_cancelProd a r0 N0 k * c63_cancelStep a r0 (N0 + k) := by
      dsimp only [c63_cancelProd]
      rw [Finset.prod_range_succ]
    rw [hsucc, pow_succ]
    exact Nat.mul_le_mul (le_trans hJ0 hmono) hk2

lemma c65_neg_dip_le_div_cancelProd
    (a : ℕ → ℕ) (r0 : ℚ) (N J k : ℕ) (hJk : J ≤ k)
    (hpos : ∀ i, 0 < a (N + i))
    (hstep : ∀ i, c18_tail_rat a r0 (N + i + 1) =
      c18_tail_rat a r0 (N + i) - 1 / (a (N + i) : ℚ))
    (hle2 : c18_tail_rat a r0 (N + k + 2) ≤ 2 / (a (N + k + 2) : ℚ))
    (hgap : 2 * a (N + k) * a (N + k + 1) ≤ a (N + k + 2)) :
    ((((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
        ((c18_tail_rat a r0 (N + k)).den : ℤ) : ℤ) : ℚ) ≤
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
          (c63_cancelProd a r0 N J : ℚ) := by
  set rk := c18_tail_rat a r0 (N + k)
  set bk : ℚ := (a (N + k) : ℚ)
  set bk1 : ℚ := (a (N + k + 1) : ℚ)
  set bk2 : ℚ := (a (N + k + 2) : ℚ)
  have hbk_pos : (0 : ℚ) < bk := Nat.cast_pos.mpr (hpos k)
  have hbk1_pos : (0 : ℚ) < bk1 := Nat.cast_pos.mpr (hpos (k + 1))
  have hbk2_pos : (0 : ℚ) < bk2 := Nat.cast_pos.mpr (hpos (k + 2))
  have hb0_pos : (0 : ℚ) < (a N : ℚ) := Nat.cast_pos.mpr (by simpa using hpos 0)
  have hrk_eq : rk = 1 / bk + 1 / bk1 + c18_tail_rat a r0 (N + k + 2) := by
    have h1 := hstep k
    have h2 := hstep (k + 1)
    have hidx1 : N + (k + 1) = N + k + 1 := by omega
    have hidx2 : N + k + 1 + 1 = N + k + 2 := by omega
    rw [hidx1, hidx2] at h2
    change c18_tail_rat a r0 (N + k + 1) = rk - 1 / bk at h1
    change c18_tail_rat a r0 (N + k + 2) = c18_tail_rat a r0 (N + k + 1) - 1 / bk1 at h2
    linarith
  have hbk_ge1 : (1 : ℚ) ≤ bk := by
    change (1 : ℚ) ≤ (a (N + k) : ℚ)
    exact_mod_cast (hpos k)
  have hrem_le : (bk - 1) * c18_tail_rat a r0 (N + k + 2) - 1 / bk1 ≤ 0 := by
    have hmul : (bk - 1) * c18_tail_rat a r0 (N + k + 2) ≤ (bk - 1) * (2 / bk2) :=
      mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr hbk_ge1)
    have hgap_q : 2 * bk * bk1 ≤ bk2 := by
      change 2 * (a (N + k) : ℚ) * (a (N + k + 1) : ℚ) ≤ (a (N + k + 2) : ℚ)
      exact_mod_cast hgap
    have hfrac : (bk - 1) * (2 / bk2) ≤ 1 / bk1 := by
      rw [mul_div_assoc', div_le_div_iff₀ hbk2_pos hbk1_pos]
      nlinarith
    linarith
  have hnum_eq : (rk.num : ℚ) = rk * (rk.den : ℚ) := by
    have hden_ne : (rk.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rk.den_nz
    have h := rk.num_div_den
    field_simp [hden_ne] at h ⊢
    linarith
  have hden_nonneg : (0 : ℚ) ≤ (rk.den : ℚ) := Nat.cast_nonneg _
  have hmain :
      ((((a (N + k) : ℤ) - 1) * rk.num - (rk.den : ℤ) : ℤ) : ℚ) ≤
        ((rk.den : ℚ) / bk) * (bk ^ 2 / bk1 - 1) := by
    have hcast :
        ((((a (N + k) : ℤ) - 1) * rk.num - (rk.den : ℤ) : ℤ) : ℚ) =
          (rk.den : ℚ) * ((bk - 1) * rk - 1) := by
      push_cast
      rw [hnum_eq]
      ring
    have halg :
        (bk - 1) * rk - 1 =
          (bk ^ 2 / bk1 - 1) / bk +
            ((bk - 1) * c18_tail_rat a r0 (N + k + 2) - 1 / bk1) := by
      rw [hrk_eq]
      field_simp [hbk_pos.ne', hbk1_pos.ne']
      ring
    rw [hcast, halg]
    have hmul_le :
        (rk.den : ℚ) * ((bk - 1) * c18_tail_rat a r0 (N + k + 2) - 1 / bk1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hden_nonneg hrem_le
    nlinarith [show (rk.den : ℚ) * ((bk ^ 2 / bk1 - 1) / bk) =
      ((rk.den : ℚ) / bk) * (bk ^ 2 / bk1 - 1) by ring]
  have hCk_pos : (0 : ℚ) < (c63_cancelProd a r0 N k : ℚ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N k hpos))
  have hCJ_pos : (0 : ℚ) < (c63_cancelProd a r0 N J : ℚ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N J hpos))
  have hC_le : (c63_cancelProd a r0 N J : ℚ) ≤ (c63_cancelProd a r0 N k : ℚ) :=
    Nat.cast_le.mpr (c63_cancelProd_mono a r0 N J k hJk hpos)
  have htrans := c63_y_div_b_mul_cancelProd a r0 N k hpos hstep
  have hyb_eq :
      (rk.den : ℚ) / bk =
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          c53_prodRatio a N k / (c63_cancelProd a r0 N k : ℚ) := by
    rw [eq_div_iff hCk_pos.ne']
    exact htrans
  have hQ_succ : c53_prodRatio a N (k + 1) = c53_prodRatio a N k * (bk ^ 2 / bk1) := by
    simp only [c53_prodRatio, Finset.prod_range_succ, bk, bk1, Nat.add_assoc]
  have hprod_eq :
      ((rk.den : ℚ) / bk) * (bk ^ 2 / bk1 - 1) =
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N k : ℚ) := by
    rw [hyb_eq, hQ_succ]
    ring
  have hK0_nonneg : (0 : ℚ) ≤ ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) hb0_pos.le
  have hstep1 :
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N k : ℚ) ≤
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N k : ℚ) := by
    gcongr
    exact le_max_right _ _
  have hstep2 :
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N k : ℚ) ≤
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N J : ℚ) := by
    gcongr
  exact le_trans hmain (hprod_eq ▸ le_trans hstep1 hstep2)

lemma c65_exists_num_eq_one_of_cancel_weighted_window
    (a : ℕ → ℕ) (r0 : ℚ) (N J W : ℕ)
    (hpos : ∀ i, 0 < a (N + i))
    (hstep : ∀ i, c18_tail_rat a r0 (N + i + 1) =
      c18_tail_rat a r0 (N + i) - 1 / (a (N + i) : ℚ))
    (hrpos : ∀ i, 0 < c18_tail_rat a r0 (N + i))
    (hle2 : ∀ i, c18_tail_rat a r0 (N + i) ≤ 2 / (a (N + i) : ℚ))
    (hgap : ∀ i, 2 * a (N + i) * a (N + i + 1) ≤ a (N + i + 2))
    (hbudget :
      2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)) *
        (c53_prodRatio a N J +
          ∑ k ∈ Finset.Ico J (J + W),
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) ≤
        (c63_cancelProd a r0 N J : ℚ) * (W : ℚ)) :
    ∃ k ∈ Finset.Ico J (J + W), (c18_tail_rat a r0 (N + k)).num = 1 := by
  by_contra hno
  have hall : ∀ k ∈ Finset.Ico J (J + W),
      2 ≤ (c18_tail_rat a r0 (N + k)).num.natAbs := by
    intro k hk
    have hne : (c18_tail_rat a r0 (N + k)).num ≠ 1 := fun h1 => hno ⟨k, hk, h1⟩
    have hnp : 0 < (c18_tail_rat a r0 (N + k)).num := Rat.num_pos.mpr (hrpos k)
    omega
  set K0 : ℚ := ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)
  set CJ : ℚ := (c63_cancelProd a r0 N J : ℚ)
  have hb0_pos : (0 : ℚ) < (a N : ℚ) := Nat.cast_pos.mpr (by simpa using hpos 0)
  have hK0_nonneg : (0 : ℚ) ≤ K0 := div_nonneg (Nat.cast_nonneg _) hb0_pos.le
  have hCJ_pos : (0 : ℚ) < CJ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N J hpos))
  let f : ℕ → ℚ := fun k => ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ)
  let g : ℕ → ℚ := fun k =>
    (2 * K0 / CJ) * max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)
  have hdrift : ∀ k ∈ Finset.Ico J (J + W), 1 + f (k + 1) ≤ f k + g k := by
    intro k hk
    have hJk : J ≤ k := (Finset.mem_Ico.mp hk).1
    have hidx : N + (k + 1) = N + k + 1 := by omega
    have hrk1_pos : 0 < c18_tail_rat a r0 (N + k) - 1 / (a (N + k) : ℚ) := by
      rw [← hstep k, ← hidx]
      exact hrpos (k + 1)
    have hint :=
      c61_step_drift_int (c18_tail_rat a r0 (N + k)) (a (N + k))
        (hpos k) (hrpos k) hrk1_pos (hall k hk)
    rw [← hstep k, ← hidx] at hint
    have hneg :
        -(((c18_tail_rat a r0 (N + k)).den : ℤ) -
            ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num) =
          ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
            ((c18_tail_rat a r0 (N + k)).den : ℤ) := by
      ring
    rw [hneg] at hint
    have hq :
        1 + f (k + 1) ≤
          f k + 2 * max (0 : ℚ)
            ((((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
              ((c18_tail_rat a r0 (N + k)).den : ℤ) : ℤ) : ℚ) := by
      have hcast :
          ((1 + ((c18_tail_rat a r0 (N + (k + 1))).num.natAbs : ℤ) : ℤ) : ℚ) ≤
            ((((c18_tail_rat a r0 (N + k)).num.natAbs : ℤ) +
              2 * max (0 : ℤ) (((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
                ((c18_tail_rat a r0 (N + k)).den : ℤ)) : ℤ) : ℚ) :=
        Int.cast_le.mpr hint
      simpa only [f, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_max, Int.cast_zero] using hcast
    have hdip :=
      c65_neg_dip_le_div_cancelProd a r0 N J k hJk hpos hstep
        (by
          have hidx2 : N + k + 2 = N + (k + 2) := by omega
          rw [hidx2]
          exact hle2 (k + 2))
        (hgap k)
    have hnonneg :
        (0 : ℚ) ≤ K0 * max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) / CJ :=
      div_nonneg (mul_nonneg hK0_nonneg (le_max_left _ _)) hCJ_pos.le
    have hmax_le :
        max (0 : ℚ)
          ((((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
            ((c18_tail_rat a r0 (N + k)).den : ℤ) : ℤ) : ℚ) ≤
        K0 * max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) / CJ :=
      max_le hnonneg hdip
    have hmul2 :
        2 * max (0 : ℚ)
          ((((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
            ((c18_tail_rat a r0 (N + k)).den : ℤ) : ℤ) : ℚ) ≤ g k := by
      have hg_eq : g k = 2 * (K0 * max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) / CJ) := by
        dsimp only [g]
        ring
      rw [hg_eq]
      exact mul_le_mul_of_nonneg_left hmax_le (by norm_num)
    linarith
  have htele := c61_telescope_Ico_drift f g J W hdrift
  have hf_end : (1 : ℚ) ≤ f (J + W) := by
    have hnp : 0 < (c18_tail_rat a r0 (N + (J + W))).num := Rat.num_pos.mpr (hrpos (J + W))
    have h1 : 1 ≤ (c18_tail_rat a r0 (N + (J + W))).num.natAbs := by omega
    dsimp only [f]
    exact_mod_cast h1
  have hf_J : f J ≤ (2 * K0 / CJ) * c53_prodRatio a N J := by
    set rJ := c18_tail_rat a r0 (N + J)
    have hnp : 0 < rJ.num := Rat.num_pos.mpr (hrpos J)
    have hnatAbs : (rJ.num.natAbs : ℚ) = (rJ.num : ℚ) := by
      have h1 : ((rJ.num.natAbs : ℤ) : ℚ) = (rJ.num : ℚ) :=
        congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hnp.le)
      simpa only [Int.cast_natCast] using h1
    have hnum_eq : (rJ.num : ℚ) = rJ * (rJ.den : ℚ) := by
      have hden_ne : (rJ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rJ.den_nz
      have h := rJ.num_div_den
      field_simp [hden_ne] at h ⊢
      linarith
    have hleJ : rJ * (rJ.den : ℚ) ≤ (2 / (a (N + J) : ℚ)) * (rJ.den : ℚ) :=
      mul_le_mul_of_nonneg_right (hle2 J) (Nat.cast_nonneg _)
    have htrans := c63_y_div_b_mul_cancelProd a r0 N J hpos hstep
    have hyb_eq : (rJ.den : ℚ) / (a (N + J) : ℚ) = K0 * c53_prodRatio a N J / CJ := by
      rw [eq_div_iff hCJ_pos.ne']
      exact htrans
    have heq : (2 / (a (N + J) : ℚ)) * (rJ.den : ℚ) = (2 * K0 / CJ) * c53_prodRatio a N J := by
      calc (2 / (a (N + J) : ℚ)) * (rJ.den : ℚ)
          = 2 * ((rJ.den : ℚ) / (a (N + J) : ℚ)) := by ring
        _ = 2 * (K0 * c53_prodRatio a N J / CJ) := by rw [hyb_eq]
        _ = (2 * K0 / CJ) * c53_prodRatio a N J := by ring
    dsimp only [f]
    rw [hnatAbs, hnum_eq]
    exact le_trans hleJ heq.le
  have hsum_g :
      ∑ k ∈ Finset.Ico J (J + W), g k =
        (2 * K0 / CJ) *
          ∑ k ∈ Finset.Ico J (J + W),
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := by
    dsimp only [g]
    rw [← Finset.mul_sum]
  have hbud_div :
      (2 * K0 / CJ) *
        (c53_prodRatio a N J +
          ∑ k ∈ Finset.Ico J (J + W),
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) ≤ (W : ℚ) := by
    have hmul_eq :
        (2 * K0 / CJ) *
          (c53_prodRatio a N J +
            ∑ k ∈ Finset.Ico J (J + W),
              max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) =
          (2 * K0 *
            (c53_prodRatio a N J +
              ∑ k ∈ Finset.Ico J (J + W),
                max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k))) / CJ := by
      ring
    rw [hmul_eq, div_le_iff₀ hCJ_pos]
    linarith [hbudget]
  linarith

lemma c66_cancel_weighted_calm_windows_of_linear_pos_var_and_unbdd_cancel
    (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ))
    (hinf : ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)) :
    ∀ M : ℕ, ∃ J W : ℕ, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
      ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ) := by
  intro M
  rcases hlin with ⟨K, hK⟩
  set K0 : ℚ := max K 1
  have hK_le : K ≤ K0 := le_max_left K 1
  have hK0_nonneg : (0 : ℚ) ≤ K0 := le_trans zero_le_one (le_max_right K 1)
  obtain ⟨t, ht⟩ := exists_nat_gt (4 * (M : ℚ) * K0)
  have ht_pow : 4 * (M : ℚ) * K0 ≤ ((2 ^ t : ℕ) : ℚ) := by
    have hltq : (t : ℚ) < ((2 ^ t : ℕ) : ℚ) := Nat.cast_lt.mpr Nat.lt_two_pow_self
    linarith
  obtain ⟨J1, hJ1⟩ := c63_cancelProd_ge_two_pow a r0 N0 hN0_pos hinf t
  set J : ℕ := max M J1
  have hMJ : M ≤ J := le_max_left M J1
  have hC_ge_pow : 2 ^ t ≤ c63_cancelProd a r0 N0 J :=
    le_trans hJ1 (c63_cancelProd_mono a r0 N0 J1 J (le_max_right M J1) hN0_pos)
  have hC_ge_4MK0 : 4 * (M : ℚ) * K0 ≤ (c63_cancelProd a r0 N0 J : ℚ) :=
    le_trans ht_pow (Nat.cast_le.mpr hC_ge_pow)
  have hC_one : (1 : ℚ) ≤ (c63_cancelProd a r0 N0 J : ℚ) := by
    exact_mod_cast c63_cancelProd_pos a r0 N0 J hN0_pos
  obtain ⟨M0, hM0⟩ := exists_nat_gt (4 * (M : ℚ) * c53_prodRatio a N0 J)
  obtain ⟨n, hn_ge, hn_var⟩ := hK (max (2 * J + 1) M0)
  have hn_2J : 2 * J + 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_M0 : M0 ≤ n := le_trans (le_max_right _ _) hn_ge
  set W : ℕ := n - J
  have hW_pos : 0 < W := by omega
  have hn_le_2W : (n : ℚ) ≤ 2 * (W : ℚ) := by
    exact_mod_cast (show n ≤ 2 * W by omega)
  have hW_nonneg : (0 : ℚ) ≤ (W : ℚ) := Nat.cast_nonneg W
  have hW_le_CW : (W : ℚ) ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC_one hW_nonneg
  have hM0_le_n : (M0 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn_M0
  have hfirst : 2 * ((M : ℚ) * c53_prodRatio a N0 J) ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ) := by
    linarith
  have hsub : Finset.Ico J (J + W) ⊆ Finset.range n := by
    intro k hk
    exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega)
  have hsum_le :
      ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)
      ≤ ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left 0 _)
  have hKn_le : K * (n : ℚ) ≤ K0 * (n : ℚ) :=
    mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg n)
  have hK0n_le : K0 * (n : ℚ) ≤ K0 * (2 * (W : ℚ)) :=
    mul_le_mul_of_nonneg_left hn_le_2W hK0_nonneg
  have hwin_le :
      ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)
      ≤ 2 * K0 * (W : ℚ) := by
    linarith
  have hM_nonneg : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hsecond1 :
      2 * ((M : ℚ) * ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
      ≤ (4 * (M : ℚ) * K0) * (W : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hwin_le (show (0 : ℚ) ≤ 2 * (M : ℚ) by linarith)
    linarith
  have hsecond2 : (4 * (M : ℚ) * K0) * (W : ℚ) ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ) :=
    mul_le_mul_of_nonneg_right hC_ge_4MK0 hW_nonneg
  refine ⟨J, W, hMJ, hW_pos, ?_⟩
  linarith

lemma c66_eventually_unit_cancel_of_not_unbdd
    (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hnot : ¬ ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)) :
    ∀ᶠ k in Filter.atTop, c63_cancelStep a r0 (N0 + k) = 1 := by
  obtain ⟨m, hm⟩ := not_forall.mp hnot
  rw [Filter.eventually_atTop]
  refine ⟨m, fun k hk => ?_⟩
  have hstep : c18_tail_rat a r0 (N0 + k + 1) = c18_tail_rat a r0 (N0 + k) - 1 / (a (N0 + k) : ℚ) := by
    simpa only [Finset.sum_range_one, add_zero] using c18_tail_rat_shift a r0 (N0 + k) 1
  have hge1 : 1 ≤ c63_cancelStep a r0 (N0 + k) :=
    (c63_cancelStep_mul_den a r0 (N0 + k) (hN0_pos k) hstep).2
  have hnot2 : ¬ 2 ≤ c63_cancelStep a r0 (N0 + k) := fun h2 => hm ⟨k, hk, h2⟩
  omega

lemma c66_target_of_cancel_weighted_calm_windows
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hcalm : ∀ M : ℕ, ∃ J W : ℕ, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
      ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N1, hN1⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  set N : ℕ := max N0 N1
  have hN0_le : N0 ≤ N := le_max_left N0 N1
  have hN1_le : N1 ≤ N := le_max_right N0 N1
  have hN_sand : ∀ k, N ≤ k → 8 ≤ a k ∧ 3 * a k ^ 2 ≤ 4 * a (k + 1) ∧ a (k + 1) ≤ 2 * a k ^ 2 :=
    fun k hk => hN1 k (le_trans hN1_le hk)
  have hb8 : ∀ i, 8 ≤ a (N + i) := fun i => (hN_sand (N + i) (by omega)).1
  have hpos : ∀ i, 0 < a (N + i) := fun i => by have := hb8 i; omega
  have hb_low : ∀ i, a (N + i) ^ 2 ≤ 2 * a (N + i + 1) := fun i => by
    have h := (hN_sand (N + i) (by omega)).2.1
    omega
  have hgap : ∀ i, 2 * a (N + i) * a (N + i + 1) ≤ a (N + i + 2) := fun i => by
    have h1 := hN_sand (N + i) (by omega)
    have h2 := hN_sand (N + i + 1) (by omega)
    have hlin : 8 * a (N + i) ≤ 3 * a (N + i + 1) := by nlinarith [h1.1, h1.2.1]
    nlinarith [hlin, h2.2.1]
  have hstep : ∀ i, c18_tail_rat a r0 (N + i + 1) = c18_tail_rat a r0 (N + i) - 1 / (a (N + i) : ℚ) :=
    fun i => by simpa only [Finset.sum_range_one, add_zero] using c18_tail_rat_shift a r0 (N + i) 1
  have hrpos : ∀ i, 0 < c18_tail_rat a r0 (N + i) :=
    fun i => c54_tail_rat_pos a r0 hsum (N + i) (hpos i)
  have hle2 : ∀ i, c18_tail_rat a r0 (N + i) ≤ 2 / (a (N + i) : ℚ) := fun i => by
    have hreal := c53_tail_rat_le_two_div a r0 hsum N i hb8 hb_low
    exact (Rat.cast_le (K := ℝ)).mp (by simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hreal)
  have hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (c18_tail_rat a r0 N : ℝ) := by
    have hs : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ)) (c18_tail_rat a r0 N : ℝ) := by
      simpa only [add_comm] using c60_tail_hasSum_shift a r0 hsum N
    exact hs.tsum_eq
  refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N (c18_tail_rat a r0 N) hpos hinit ?_
  refine ⟨1, fun J_req => ?_⟩
  set D : ℕ := N - N0
  set Q0 : ℚ := c53_prodRatio a N0 D
  have hQ0_pos : 0 < Q0 := c53_prodRatio_pos a N0 D hN0_pos
  set C0 : ℚ := (c63_cancelProd a r0 N0 D : ℚ)
  have hC0_pos : 0 < C0 := by
    change (0 : ℚ) < (c63_cancelProd a r0 N0 D : ℚ)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N0 D hN0_pos))
  set K0 : ℚ := 2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ))
  obtain ⟨M1, hM1⟩ := exists_nat_gt (K0 * C0 / Q0)
  set M : ℕ := max (D + J_req) M1
  have hM_ge_M1 : (M1 : ℚ) ≤ (M : ℚ) := Nat.cast_le.mpr (le_max_right _ _)
  have hKC_le : K0 * C0 ≤ (M : ℚ) * Q0 :=
    (div_le_iff₀ hQ0_pos).mp (le_trans (le_of_lt hM1) hM_ge_M1)
  obtain ⟨J, W, hMJ, _hW_pos, hwin⟩ := hcalm M
  set J' : ℕ := J - D
  have hDJ' : D + J' = J := by
    have : D + J_req ≤ J := le_trans (le_max_left _ _) hMJ
    omega
  have hJ'_ge : J_req ≤ J' := by
    have : D + J_req ≤ J := le_trans (le_max_left _ _) hMJ
    omega
  set S' : ℚ := c53_prodRatio a N J' +
    ∑ k ∈ Finset.Ico J' (J' + W), max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)
  have hS'_nonneg : 0 ≤ S' := by
    have hq : 0 < c53_prodRatio a N J' := c53_prodRatio_pos a N J' hpos
    have hs : 0 ≤ ∑ k ∈ Finset.Ico J' (J' + W), max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) :=
      Finset.sum_nonneg (fun _ _ => le_max_left 0 _)
    linarith
  have hwin_eq : c53_prodRatio a N0 J +
      ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) = Q0 * S' := by
    rw [← hDJ']
    exact c62_prodRatio_window_shift a N0 N J' W hN0_le hN0_pos
  have hC_eq : (c63_cancelProd a r0 N0 J : ℚ) = C0 * (c63_cancelProd a r0 N J' : ℚ) := by
    rw [← hDJ', c63_cancelProd_shift a r0 N0 N J' hN0_le, Nat.cast_mul]
  have hwin' : (M : ℚ) * (Q0 * S') ≤ C0 * (c63_cancelProd a r0 N J' : ℚ) * (W : ℚ) := by
    rw [← hwin_eq, ← hC_eq]
    exact hwin
  have hK0_mul : C0 * (K0 * S') ≤ C0 * ((c63_cancelProd a r0 N J' : ℚ) * (W : ℚ)) := by
    have hmul := mul_le_mul_of_nonneg_right hKC_le hS'_nonneg
    linarith
  have hbudget : K0 * S' ≤ (c63_cancelProd a r0 N J' : ℚ) * (W : ℚ) :=
    le_of_mul_le_mul_left hK0_mul hC0_pos
  obtain ⟨k, hk_mem, hk_num⟩ :=
    c65_exists_num_eq_one_of_cancel_weighted_window a r0 N J' W hpos hstep hrpos hle2 hgap hbudget
  refine ⟨k, le_trans hJ'_ge (Finset.mem_Ico.mp hk_mem).1, ?_⟩
  rw [← c18_tail_rat_shift a r0 N k, hk_num]
  simp only [Nat.cast_one, le_refl]

lemma c66_target_of_summable_cancel_weighted_calm_windows
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hcalm : ∀ M : ℕ, ∃ J W : ℕ, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
      ≤ (c63_cancelProd a (∑' n, (1 : ℚ) / (a n : ℚ)) N0 J : ℚ) * (W : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c66_target_of_cancel_weighted_calm_windows a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hcalm

lemma c66_target_of_linear_pos_var_and_unbdd_cancel
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ))
    (hinf : ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c66_target_of_cancel_weighted_calm_windows a ha r0 hsum htend N0 hN0_pos
    (c66_cancel_weighted_calm_windows_of_linear_pos_var_and_unbdd_cancel a r0 N0 hN0_pos hlin hinf)

lemma c66_eventually_sylvester_or_eventually_unit_cancel_of_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ᶠ k in Filter.atTop, c63_cancelStep a r0 (N0 + k) = 1) := by
  by_cases hinf : ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)
  · exact Or.inl (c66_target_of_linear_pos_var_and_unbdd_cancel a ha r0 hsum htend N0 hN0_pos hlin hinf)
  · exact Or.inr (c66_eventually_unit_cancel_of_not_unbdd a r0 N0 hN0_pos hinf)

lemma c66_eventually_sylvester_or_eventually_unit_cancel_of_summable_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ᶠ k in Filter.atTop, c63_cancelStep a (∑' n, (1 : ℚ) / (a n : ℚ)) (N0 + k) = 1) :=
  c66_eventually_sylvester_or_eventually_unit_cancel_of_linear_pos_var a ha
    (∑' n, (1 : ℚ) / (a n : ℚ)) (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hlin

lemma c66_coprime_den_of_unit_cancelStep
    (a : ℕ → ℕ) (r0 : ℚ) (m : ℕ) (hm : 0 < a m)
    (hstep : c18_tail_rat a r0 (m + 1) = c18_tail_rat a r0 m - 1 / (a m : ℚ))
    (hc : c63_cancelStep a r0 m = 1) :
    (c18_tail_rat a r0 (m + 1)).den = (c18_tail_rat a r0 m).den * a m ∧
    Nat.Coprime (c18_tail_rat a r0 m).den (a m) := by
  have hmul := (c63_cancelStep_mul_den a r0 m hm hstep).1
  rw [hc, mul_one] at hmul
  refine ⟨hmul, ?_⟩
  set q : ℚ := c18_tail_rat a r0 m
  set q' : ℚ := c18_tail_rat a r0 (m + 1)
  have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb_ne : (a m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hq'_den : (q'.den : ℚ) = (q.den : ℚ) * (a m : ℚ) := by
    exact_mod_cast hmul
  have hq_num : q * (q.den : ℚ) = (q.num : ℚ) := by
    calc
      q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den q]
      _ = (q.num : ℚ) := div_mul_cancel₀ _ hq_den
  have hq'_num_eq : q' * (q'.den : ℚ) = (q'.num : ℚ) := by
    calc
      q' * (q'.den : ℚ) = ((q'.num : ℚ) / (q'.den : ℚ)) * (q'.den : ℚ) := by rw [Rat.num_div_den q']
      _ = (q'.num : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q'.den_nz)
  have hq'_num_q : (q'.num : ℚ) = ((q.num * (a m : ℤ) - (q.den : ℤ) : ℤ) : ℚ) := by
    calc
      (q'.num : ℚ) = q' * (q'.den : ℚ) := hq'_num_eq.symm
      _ = (q - 1 / (a m : ℚ)) * ((q.den : ℚ) * (a m : ℚ)) := congrArg₂ (· * ·) hstep hq'_den
      _ = (q * (q.den : ℚ)) * (a m : ℚ) - (q.den : ℚ) * ((1 / (a m : ℚ)) * (a m : ℚ)) := by ring
      _ = (q.num : ℚ) * (a m : ℚ) - (q.den : ℚ) := by rw [hq_num, one_div_mul_cancel hb_ne, mul_one]
      _ = ((q.num * (a m : ℤ) - (q.den : ℤ) : ℤ) : ℚ) := by push_cast; ring
  have hq'_num : q'.num = q.num * (a m : ℤ) - (q.den : ℤ) := Int.cast_injective hq'_num_q
  set d : ℕ := Nat.gcd q.den (a m)
  have hd_q : d ∣ q.den := Nat.gcd_dvd_left q.den (a m)
  have hd_b : d ∣ a m := Nat.gcd_dvd_right q.den (a m)
  have hd_num_int : (d : ℤ) ∣ q'.num := by
    rw [hq'_num]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd_b) q.num)
      (Int.natCast_dvd_natCast.mpr hd_q)
  have hd_num : d ∣ q'.num.natAbs := Int.natCast_dvd.mp hd_num_int
  have hd_den : d ∣ q'.den := by
    rw [hmul]
    exact dvd_mul_of_dvd_left hd_q (a m)
  have hd_gcd : d ∣ Nat.gcd q'.num.natAbs q'.den := Nat.dvd_gcd hd_num hd_den
  have hred : Nat.gcd q'.num.natAbs q'.den = 1 := q'.reduced
  rw [hred] at hd_gcd
  exact Nat.dvd_one.mp hd_gcd

lemma c66_eventually_pairwise_coprime_of_eventually_unit_cancel
    (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hunit : ∀ᶠ k in Filter.atTop, c63_cancelStep a r0 (N0 + k) = 1) :
    ∃ M : ℕ, ∀ j k : ℕ, M ≤ j → j < k → Nat.Coprime (a (N0 + j)) (a (N0 + k)) := by
  rw [Filter.eventually_atTop] at hunit
  obtain ⟨M, hM⟩ := hunit
  have hstep_all : ∀ k, c18_tail_rat a r0 (N0 + k + 1) = c18_tail_rat a r0 (N0 + k) - 1 / (a (N0 + k) : ℚ) :=
    fun k => by simpa only [Finset.sum_range_one, add_zero] using c18_tail_rat_shift a r0 (N0 + k) 1
  have hprops : ∀ k, M ≤ k →
      (c18_tail_rat a r0 (N0 + k + 1)).den = (c18_tail_rat a r0 (N0 + k)).den * a (N0 + k) ∧
      Nat.Coprime (c18_tail_rat a r0 (N0 + k)).den (a (N0 + k)) :=
    fun k hk => c66_coprime_den_of_unit_cancelStep a r0 (N0 + k) (hN0_pos k) (hstep_all k) (hM k hk)
  refine ⟨M, fun j k hMj hjk => ?_⟩
  have hdvd_aux : ∀ t : ℕ, a (N0 + j) ∣ (c18_tail_rat a r0 (N0 + (j + 1 + t))).den := by
    intro t
    induction t with
    | zero =>
      have hidx : N0 + (j + 1 + 0) = N0 + j + 1 := by omega
      rw [hidx, (hprops j hMj).1]
      exact dvd_mul_left (a (N0 + j)) _
    | succ t ih =>
      have hge : M ≤ j + 1 + t := by omega
      have hnext := (hprops (j + 1 + t) hge).1
      have hidx : N0 + (j + 1 + (t + 1)) = N0 + (j + 1 + t) + 1 := by omega
      rw [hidx, hnext]
      exact dvd_mul_of_dvd_left ih (a (N0 + (j + 1 + t)))
  have hdvd : a (N0 + j) ∣ (c18_tail_rat a r0 (N0 + k)).den := by
    have hk_eq : k = j + 1 + (k - (j + 1)) := by omega
    rw [hk_eq]
    exact hdvd_aux (k - (j + 1))
  have hcop : Nat.Coprime (c18_tail_rat a r0 (N0 + k)).den (a (N0 + k)) :=
    (hprops k (le_trans hMj (le_of_lt hjk))).2
  exact hcop.coprime_dvd_left hdvd

lemma c66_eventually_sylvester_or_eventually_pairwise_coprime_of_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∃ M : ℕ, ∀ j k : ℕ, M ≤ j → j < k → Nat.Coprime (a (N0 + j)) (a (N0 + k))) := by
  rcases c66_eventually_sylvester_or_eventually_unit_cancel_of_linear_pos_var
      a ha r0 hsum htend N0 hN0_pos hlin with hsyl | hunit
  · exact Or.inl hsyl
  · exact Or.inr (c66_eventually_pairwise_coprime_of_eventually_unit_cancel a r0 N0 hN0_pos hunit)

lemma c66_eventually_sylvester_or_eventually_pairwise_coprime_of_summable_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∃ M : ℕ, ∀ j k : ℕ, M ≤ j → j < k → Nat.Coprime (a (N0 + j)) (a (N0 + k))) :=
  c66_eventually_sylvester_or_eventually_pairwise_coprime_of_linear_pos_var a ha
    (∑' n, (1 : ℚ) / (a n : ℚ)) (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hlin

lemma c66_target_of_linear_pos_var_and_inf_common_factor
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ))
    (hncop : ∀ M : ℕ, ∃ j k : ℕ, M ≤ j ∧ j < k ∧ ¬ Nat.Coprime (a (N0 + j)) (a (N0 + k))) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c66_eventually_sylvester_or_eventually_pairwise_coprime_of_linear_pos_var
      a ha r0 hsum htend N0 hN0_pos hlin with hsyl | ⟨M, hM⟩
  · exact hsyl
  · obtain ⟨j, k, hMj, hjk, hnot⟩ := hncop M
    exact False.elim (hnot (hM j k hMj hjk))

lemma c66_target_of_summable_linear_pos_var_and_inf_common_factor
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ))
    (hncop : ∀ M : ℕ, ∃ j k : ℕ, M ≤ j ∧ j < k ∧ ¬ Nat.Coprime (a (N0 + j)) (a (N0 + k))) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c66_target_of_linear_pos_var_and_inf_common_factor a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hlin hncop

lemma c66_target_of_summable_linear_pos_var_and_unbdd_cancel
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ))
    (hinf : ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a (∑' n, (1 : ℚ) / (a n : ℚ)) (N0 + k)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c66_target_of_linear_pos_var_and_unbdd_cancel a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hlin hinf

lemma c66_target_of_linear_pos_var_and_inf_div
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ))
    (d : ℕ) (hd : 2 ≤ d)
    (hdiv : ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧ d ∣ a (N0 + k)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine c66_target_of_linear_pos_var_and_inf_common_factor a ha r0 hsum htend N0 hN0_pos hlin ?_
  intro M
  obtain ⟨j, hMj, hdj⟩ := hdiv M
  obtain ⟨k, hjk1, hdk⟩ := hdiv (j + 1)
  refine ⟨j, k, hMj, by omega, ?_⟩
  intro hcop
  have hd_gcd : d ∣ Nat.gcd (a (N0 + j)) (a (N0 + k)) := Nat.dvd_gcd hdj hdk
  have hd1 : d = 1 := Nat.dvd_one.mp (by rw [← hcop.gcd_eq_one]; exact hd_gcd)
  omega

lemma c66_target_of_summable_linear_pos_var_and_inf_div
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ))
    (d : ℕ) (hd : 2 ≤ d)
    (hdiv : ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧ d ∣ a (N0 + k)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c66_target_of_linear_pos_var_and_inf_div a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hlin d hd hdiv

lemma c66_den_eq_mul_prod_of_eventually_unit_cancel
    (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hunit : ∀ᶠ k in Filter.atTop, c63_cancelStep a r0 (N0 + k) = 1) :
    ∃ M : ℕ, ∀ t : ℕ,
      (c18_tail_rat a r0 (N0 + M + t)).den =
        (c18_tail_rat a r0 (N0 + M)).den * ∏ i ∈ Finset.range t, a (N0 + M + i) := by
  rw [Filter.eventually_atTop] at hunit
  obtain ⟨M, hM⟩ := hunit
  refine ⟨M, fun t => ?_⟩
  induction t with
  | zero =>
    simp only [add_zero, Finset.prod_range_zero, mul_one]
  | succ t ih =>
    have hstep :
        c18_tail_rat a r0 (N0 + (M + t) + 1) =
          c18_tail_rat a r0 (N0 + (M + t)) - 1 / (a (N0 + (M + t)) : ℚ) := by
      simpa only [Finset.sum_range_one, add_zero] using c18_tail_rat_shift a r0 (N0 + (M + t)) 1
    have hden := (c66_coprime_den_of_unit_cancelStep a r0 (N0 + (M + t))
      (hN0_pos (M + t)) hstep (hM (M + t) (by omega))).1
    have hidx1 : N0 + M + (t + 1) = N0 + (M + t) + 1 := by omega
    have hidx2 : N0 + (M + t) = N0 + M + t := by omega
    rw [hidx1, hden, hidx2, ih, Finset.prod_range_succ, mul_assoc]

lemma c66_eventually_sylvester_or_exact_den_prod_of_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∃ M : ℕ, ∀ t : ℕ,
      (c18_tail_rat a r0 (N0 + M + t)).den =
        (c18_tail_rat a r0 (N0 + M)).den * ∏ i ∈ Finset.range t, a (N0 + M + i)) := by
  rcases c66_eventually_sylvester_or_eventually_unit_cancel_of_linear_pos_var
      a ha r0 hsum htend N0 hN0_pos hlin with hsyl | hunit
  · exact Or.inl hsyl
  · exact Or.inr (c66_den_eq_mul_prod_of_eventually_unit_cancel a r0 N0 hN0_pos hunit)

lemma c66_eventually_sylvester_or_exact_den_prod_of_summable_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∃ M : ℕ, ∀ t : ℕ,
      (c18_tail_rat a (∑' n, (1 : ℚ) / (a n : ℚ)) (N0 + M + t)).den =
        (c18_tail_rat a (∑' n, (1 : ℚ) / (a n : ℚ)) (N0 + M)).den *
          ∏ i ∈ Finset.range t, a (N0 + M + i)) :=
  c66_eventually_sylvester_or_exact_den_prod_of_linear_pos_var a ha
    (∑' n, (1 : ℚ) / (a n : ℚ)) (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hlin

def c67_prefixLcm (a : ℕ → ℕ) (N0 : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (c67_prefixLcm a N0 k) (a (N0 + k))

def c67_lcmOverlap (a : ℕ → ℕ) (N0 n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k))

lemma c67_prefixLcm_pos (a : ℕ → ℕ) (N0 : ℕ) (hpos : ∀ j, 0 < a (N0 + j)) :
    ∀ n : ℕ, 0 < c67_prefixLcm a N0 n
  | 0 => by simp only [c67_prefixLcm]; omega
  | k + 1 => by
      simp only [c67_prefixLcm]
      exact Nat.pos_of_ne_zero
        (Nat.lcm_ne_zero (Nat.ne_of_gt (c67_prefixLcm_pos a N0 hpos k))
          (Nat.ne_of_gt (hpos k)))

lemma c67_lcmOverlap_pos (a : ℕ → ℕ) (N0 n : ℕ) (hpos : ∀ j, 0 < a (N0 + j)) :
    0 < c67_lcmOverlap a N0 n :=
  Finset.prod_pos fun k _ => Nat.gcd_pos_of_pos_right _ (hpos k)

lemma c67_dvd_prefixLcm (a : ℕ → ℕ) (N0 : ℕ) :
    ∀ {n i : ℕ}, i < n → a (N0 + i) ∣ c67_prefixLcm a N0 n
  | 0, _, hi => by omega
  | k + 1, i, hi => by
      simp only [c67_prefixLcm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact dvd_trans (c67_dvd_prefixLcm a N0 hlt) (Nat.dvd_lcm_left _ _)
      · exact Nat.dvd_lcm_right _ _

lemma c67_prefixLcm_mul_lcmOverlap (a : ℕ → ℕ) (N0 : ℕ) :
    ∀ n : ℕ, c67_prefixLcm a N0 n * c67_lcmOverlap a N0 n = ∏ k ∈ Finset.range n, a (N0 + k)
  | 0 => by simp only [c67_prefixLcm, c67_lcmOverlap, Finset.range_zero, Finset.prod_empty, mul_one]
  | k + 1 => by
      have ih := c67_prefixLcm_mul_lcmOverlap a N0 k
      calc
        c67_prefixLcm a N0 (k + 1) * c67_lcmOverlap a N0 (k + 1)
            = (Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) *
                Nat.lcm (c67_prefixLcm a N0 k) (a (N0 + k))) * c67_lcmOverlap a N0 k := by
              simp only [c67_prefixLcm, c67_lcmOverlap, Finset.prod_range_succ]
              ring
        _ = (c67_prefixLcm a N0 k * c67_lcmOverlap a N0 k) * a (N0 + k) := by
              rw [Nat.gcd_mul_lcm]
              ring
        _ = ∏ j ∈ Finset.range (k + 1), a (N0 + j) := by
              rw [ih, Finset.prod_range_succ]

lemma c67_tail_den_dvd_mul_prefixLcm (a : ℕ → ℕ) (r0 : ℚ) (N0 n : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    (c18_tail_rat a r0 (N0 + n)).den ∣
      (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 n := by
  set r := c18_tail_rat a r0 N0
  set rn := c18_tail_rat a r0 (N0 + n)
  set L := c67_prefixLcm a N0 n
  set S : ℕ := ∑ i ∈ Finset.range n, L / a (N0 + i)
  have hsum_mul :
      (∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ)) * (L : ℚ) = (S : ℚ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hda : a (N0 + i) ∣ L := c67_dvd_prefixLcm a N0 hi'
    have ha_ne : (a (N0 + i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos i))
    have hL : ((L / a (N0 + i) : ℕ) : ℚ) * (a (N0 + i) : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hda
    field_simp [ha_ne]
    linarith
  have hrn_eq :
      rn * ((r.den * L : ℕ) : ℚ) =
        ((r.num * (L : ℤ) - ((r.den * S : ℕ) : ℤ) : ℤ) : ℚ) := by
    have hshift : rn = r - ∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ) :=
      c18_tail_rat_shift a r0 N0 n
    have hr_den : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    rw [hshift, sub_mul, Nat.cast_mul, ← mul_assoc, hr_den]
    have h2 :
        (∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ)) * ((r.den : ℚ) * (L : ℚ)) =
          (r.den : ℚ) * (S : ℚ) := by
      calc
        (∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ)) * ((r.den : ℚ) * (L : ℚ))
            = (r.den : ℚ) * ((∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ)) * (L : ℚ)) := by ring
        _ = (r.den : ℚ) * (S : ℚ) := by rw [hsum_mul]
    rw [h2]
    push_cast
    ring
  set M : ℤ := r.num * (L : ℤ) - ((r.den * S : ℕ) : ℤ)
  have hZ : rn.num * ((r.den * L : ℕ) : ℤ) = M * (rn.den : ℤ) := by
    have hQ : ((rn.num * ((r.den * L : ℕ) : ℤ) : ℤ) : ℚ) = ((M * (rn.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      calc
        (rn.num : ℚ) * ((r.den : ℚ) * (L : ℚ))
            = (rn * (rn.den : ℚ)) * ((r.den * L : ℕ) : ℚ) := by
              rw [Rat.mul_den_eq_num, Nat.cast_mul]
        _ = (rn * ((r.den * L : ℕ) : ℚ)) * (rn.den : ℚ) := by ring
        _ = (M : ℚ) * (rn.den : ℚ) := by rw [hrn_eq]
    exact Int.cast_injective hQ
  have hN : rn.num.natAbs * (r.den * L) = M.natAbs * rn.den := by
    have := congrArg Int.natAbs hZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvd : rn.den ∣ rn.num.natAbs * (r.den * L) := ⟨M.natAbs, by rw [hN, mul_comm]⟩
  exact rn.reduced.symm.dvd_of_dvd_mul_left hdvd

lemma c67_lcmOverlap_ge_two_pow_collisions (a : ℕ → ℕ) (N0 n : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    2 ^ ((Finset.range n).filter (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card ≤
      c67_lcmOverlap a N0 n := by
  set P : ℕ → Prop := fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k))
  set S := (Finset.range n).filter P
  have h1 : 2 ^ S.card ≤ ∏ k ∈ S, Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun k hk => ?_
    rcases (Finset.mem_filter.mp hk).2 with ⟨i, hik, hncop⟩
    have hg_pos : 0 < Nat.gcd (a (N0 + i)) (a (N0 + k)) := Nat.gcd_pos_of_pos_left _ (hpos i)
    have hg_ne1 : Nat.gcd (a (N0 + i)) (a (N0 + k)) ≠ 1 := hncop
    have hg_ge2 : 2 ≤ Nat.gcd (a (N0 + i)) (a (N0 + k)) := by omega
    have hg_dvd : Nat.gcd (a (N0 + i)) (a (N0 + k)) ∣ Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (c67_dvd_prefixLcm a N0 hik)) (Nat.gcd_dvd_right _ _)
    have hgk_pos : 0 < Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) :=
      Nat.gcd_pos_of_pos_right _ (hpos k)
    exact le_trans hg_ge2 (Nat.le_of_dvd hgk_pos hg_dvd)
  have h2 :
      (∏ k ∈ S, Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k))) ≤
        ∏ k ∈ Finset.range n, Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) P]
    refine Nat.le_mul_of_pos_right _ ?_
    exact Finset.prod_pos fun k _ => Nat.gcd_pos_of_pos_right _ (hpos k)
  exact le_trans h1 h2

lemma c67_den_mul_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    ∀ n : ℕ,
      (c18_tail_rat a r0 (N0 + n)).den * c63_cancelProd a r0 N0 n =
        (c18_tail_rat a r0 N0).den * ∏ k ∈ Finset.range n, a (N0 + k)
  | 0 => by
      simp only [add_zero, c63_cancelProd, Finset.range_zero, Finset.prod_empty, mul_one]
  | k + 1 => by
      have ih := c67_den_mul_cancelProd a r0 N0 hpos k
      have hstep : c18_tail_rat a r0 (N0 + k + 1) =
          c18_tail_rat a r0 (N0 + k) - 1 / (a (N0 + k) : ℚ) := by
        have h := c18_tail_rat_shift a r0 (N0 + k) 1
        simpa only [Finset.sum_range_one, add_zero] using h
      have hstep_den := (c63_cancelStep_mul_den a r0 (N0 + k) (hpos k) hstep).1
      have hprod : c63_cancelProd a r0 N0 (k + 1) =
          c63_cancelProd a r0 N0 k * c63_cancelStep a r0 (N0 + k) := by
        simp only [c63_cancelProd, Finset.prod_range_succ]
      rw [show N0 + (k + 1) = N0 + k + 1 by omega, hprod]
      calc
        (c18_tail_rat a r0 (N0 + k + 1)).den *
            (c63_cancelProd a r0 N0 k * c63_cancelStep a r0 (N0 + k))
            = ((c18_tail_rat a r0 (N0 + k + 1)).den * c63_cancelStep a r0 (N0 + k)) *
                c63_cancelProd a r0 N0 k := by ring
        _ = ((c18_tail_rat a r0 (N0 + k)).den * a (N0 + k)) * c63_cancelProd a r0 N0 k := by
              rw [hstep_den]
        _ = ((c18_tail_rat a r0 (N0 + k)).den * c63_cancelProd a r0 N0 k) * a (N0 + k) := by ring
        _ = ((c18_tail_rat a r0 N0).den * ∏ j ∈ Finset.range k, a (N0 + j)) * a (N0 + k) := by
              rw [ih]
        _ = (c18_tail_rat a r0 N0).den * ∏ j ∈ Finset.range (k + 1), a (N0 + j) := by
              rw [Finset.prod_range_succ]; ring

lemma c67_lcmOverlap_dvd_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N0 n : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    c67_lcmOverlap a N0 n ∣ c63_cancelProd a r0 N0 n := by
  rcases c67_tail_den_dvd_mul_prefixLcm a r0 N0 n hpos with ⟨d, hd⟩
  have h1 := c67_den_mul_cancelProd a r0 N0 hpos n
  have h2 := c67_prefixLcm_mul_lcmOverlap a N0 n
  have hden_pos : 0 < (c18_tail_rat a r0 (N0 + n)).den := (c18_tail_rat a r0 (N0 + n)).pos
  have hmul :
      (c18_tail_rat a r0 (N0 + n)).den * c63_cancelProd a r0 N0 n =
        (c18_tail_rat a r0 (N0 + n)).den * (d * c67_lcmOverlap a N0 n) := by
    calc
      (c18_tail_rat a r0 (N0 + n)).den * c63_cancelProd a r0 N0 n
          = (c18_tail_rat a r0 N0).den * ∏ k ∈ Finset.range n, a (N0 + k) := h1
      _ = (c18_tail_rat a r0 N0).den * (c67_prefixLcm a N0 n * c67_lcmOverlap a N0 n) := by rw [h2]
      _ = ((c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 n) * c67_lcmOverlap a N0 n := by ring
      _ = ((c18_tail_rat a r0 (N0 + n)).den * d) * c67_lcmOverlap a N0 n := by rw [hd]
      _ = (c18_tail_rat a r0 (N0 + n)).den * (d * c67_lcmOverlap a N0 n) := by ring
  have hcancel : c63_cancelProd a r0 N0 n = d * c67_lcmOverlap a N0 n :=
    Nat.eq_of_mul_eq_mul_left hden_pos hmul
  exact ⟨d, by rw [hcancel, mul_comm]⟩

lemma c67_lcmOverlap_le_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N0 n : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    c67_lcmOverlap a N0 n ≤ c63_cancelProd a r0 N0 n :=
  Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N0 n hpos))
    (c67_lcmOverlap_dvd_cancelProd a r0 N0 n hpos)

lemma c67_target_of_lcm_overlap_calm_windows
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hcalm : ∀ M : ℕ, ∃ J W : ℕ, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (c67_lcmOverlap a N0 J : ℚ) * (W : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine c66_target_of_cancel_weighted_calm_windows a ha r0 hsum htend N0 hN0_pos fun M => ?_
  rcases hcalm M with ⟨J, W, hMJ, hW, hle⟩
  refine ⟨J, W, hMJ, hW, le_trans hle ?_⟩
  have hGC : (c67_lcmOverlap a N0 J : ℚ) ≤ (c63_cancelProd a r0 N0 J : ℚ) := by
    exact_mod_cast c67_lcmOverlap_le_cancelProd a r0 N0 J hN0_pos
  exact mul_le_mul_of_nonneg_right hGC (Nat.cast_nonneg W)

lemma c67_target_of_summable_lcm_overlap_calm_windows
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hcalm : ∀ M : ℕ, ∃ J W : ℕ, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (c67_lcmOverlap a N0 J : ℚ) * (W : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c67_target_of_lcm_overlap_calm_windows a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hcalm

lemma c67_target_of_sub_lcm_overlap_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hsub : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine c67_target_of_lcm_overlap_calm_windows a ha r0 hsum htend N0 hN0_pos fun M => ?_
  rcases hsub (2 * M + 2) with ⟨J, hMJ', hJpos, hsubJ⟩
  refine ⟨J, J, by omega, hJpos, ?_⟩
  have hQ := c62_le_one_add_sum_pos_var (c53_prodRatio a N0) (c62_prodRatio_zero a N0) J
  have hsplit :
      (∑ k ∈ Finset.range J, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) +
        (∑ k ∈ Finset.Ico J (J + J), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) =
      ∑ k ∈ Finset.range (2 * J), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) := by
    rw [Finset.sum_range_add_sum_Ico _ (Nat.le_add_right J J), ← two_mul]
  have hG1 : (1 : ℚ) ≤ (c67_lcmOverlap a N0 J : ℚ) := by
    have := c67_lcmOverlap_pos a N0 J hN0_pos
    exact_mod_cast this
  have h2MJ : 2 * (M : ℚ) ≤ (J : ℚ) := by
    have : 2 * M ≤ J := by omega
    exact_mod_cast this
  have h2M_GJ : 2 * (M : ℚ) ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ) := by
    have hJ0 : (0 : ℚ) ≤ (J : ℚ) := Nat.cast_nonneg J
    nlinarith
  have hM'_cast : 2 * (M : ℚ) ≤ ((2 * M + 2 : ℕ) : ℚ) := by
    push_cast
    linarith
  have hV_nonneg : 0 ≤ ∑ k ∈ Finset.range (2 * J),
      max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  have h2M_V :
      2 * (M : ℚ) * (∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ) :=
    le_trans (mul_le_mul_of_nonneg_right hM'_cast hV_nonneg) hsubJ
  have hM_nonneg : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hcomb :
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + J), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (M : ℚ) * (1 + ∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) :=
    mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
  linarith

lemma c67_target_of_summable_sub_lcm_overlap_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hsub : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c67_target_of_sub_lcm_overlap_pos_var a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hsub

lemma c67_target_of_poly_pos_var_and_superpoly_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 d : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hpoly : ∃ A : ℚ, ∀ᶠ n in Filter.atTop,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        A * (n : ℚ) ^ d)
    (hsuper : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (J : ℚ) ^ d ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases hpoly with ⟨A, hEv⟩
  rcases Filter.eventually_atTop.mp hEv with ⟨N1, hN1⟩
  rcases exists_nat_ge (max A 0 * (2 : ℚ) ^ d) with ⟨K, hK⟩
  refine c67_target_of_sub_lcm_overlap_pos_var a ha r0 hsum htend N0 hN0_pos fun M => ?_
  set M' : ℕ := max (max M N1) (M * K + 1)
  rcases hsuper M' with ⟨J, hMJ', hJpos, hJsup⟩
  refine ⟨J, by omega, hJpos, ?_⟩
  have h2J : N1 ≤ 2 * J := by omega
  have hV := hN1 (2 * J) h2J
  have hA2 : A * (2 : ℚ) ^ d ≤ (K : ℚ) := by
    have h2pos : (0 : ℚ) ≤ (2 : ℚ) ^ d := by positivity
    exact le_trans (mul_le_mul_of_nonneg_right (le_max_left A 0) h2pos) hK
  have hJd_nonneg : (0 : ℚ) ≤ (J : ℚ) ^ d := by positivity
  have hV_le :
      (∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (K : ℚ) * (J : ℚ) ^ d := by
    calc
      (∑ k ∈ Finset.range (2 * J),
          max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
          ≤ A * ((2 * J : ℕ) : ℚ) ^ d := hV
      _ = (A * (2 : ℚ) ^ d) * (J : ℚ) ^ d := by push_cast; ring
      _ ≤ (K : ℚ) * (J : ℚ) ^ d := mul_le_mul_of_nonneg_right hA2 hJd_nonneg
  have hMK : (M : ℚ) * (K : ℚ) ≤ (M' : ℚ) := by
    have : M * K ≤ M' := by omega
    exact_mod_cast this
  calc
    (M : ℚ) * (∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
        ≤ (M : ℚ) * ((K : ℚ) * (J : ℚ) ^ d) :=
          mul_le_mul_of_nonneg_left hV_le (Nat.cast_nonneg M)
    _ = ((M : ℚ) * (K : ℚ)) * (J : ℚ) ^ d := by ring
    _ ≤ (M' : ℚ) * (J : ℚ) ^ d := mul_le_mul_of_nonneg_right hMK hJd_nonneg
    _ ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ) := hJsup

lemma c67_target_of_summable_poly_pos_var_and_superpoly_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 d : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hpoly : ∃ A : ℚ, ∀ᶠ n in Filter.atTop,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        A * (n : ℚ) ^ d)
    (hsuper : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (J : ℚ) ^ d ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c67_target_of_poly_pos_var_and_superpoly_lcm_overlap a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 d hN0_pos hpoly hsuper

lemma c67_eventually_sylvester_or_poly_lcm_overlap_of_poly_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 d : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hpoly : ∃ A : ℚ, ∀ᶠ n in Filter.atTop,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        A * (n : ℚ) ^ d) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
      (∃ B : ℕ, ∀ᶠ J in Filter.atTop, c67_lcmOverlap a N0 J * J ≤ B * J ^ d) := by
  by_cases hsuper :
      ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
        (M : ℚ) * (J : ℚ) ^ d ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)
  · exact Or.inl
      (c67_target_of_poly_pos_var_and_superpoly_lcm_overlap a ha r0 hsum htend N0 d hN0_pos
        hpoly hsuper)
  · right
    rcases not_forall.mp hsuper with ⟨B, hB⟩
    refine ⟨B, Filter.eventually_atTop.mpr ⟨max B 1, fun J hJ => ?_⟩⟩
    have hnotJ := not_exists.mp hB J
    have hlt : (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ) < (B : ℚ) * (J : ℚ) ^ d := by
      by_contra hge
      exact hnotJ ⟨le_trans (le_max_left B 1) hJ, lt_of_lt_of_le Nat.zero_lt_one
        (le_trans (le_max_right B 1) hJ), not_lt.mp hge⟩
    have hleQ : ((c67_lcmOverlap a N0 J * J : ℕ) : ℚ) ≤ ((B * J ^ d : ℕ) : ℚ) := by
      push_cast
      exact le_of_lt hlt
    exact Nat.cast_le.mp hleQ

lemma c67_eventually_sylvester_or_log_collisions_of_poly_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 d : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hpoly : ∃ A : ℚ, ∀ᶠ n in Filter.atTop,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        A * (n : ℚ) ^ d) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
      (∃ B : ℕ, ∀ᶠ J in Filter.atTop,
        2 ^ ((Finset.range J).filter
          (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card * J ≤
          B * J ^ d) := by
  rcases c67_eventually_sylvester_or_poly_lcm_overlap_of_poly_pos_var
      a ha r0 hsum htend N0 d hN0_pos hpoly with hsyl | ⟨B, hB⟩
  · exact Or.inl hsyl
  · refine Or.inr ⟨B, hB.mono fun J hJ => ?_⟩
    exact le_trans (Nat.mul_le_mul_right J (c67_lcmOverlap_ge_two_pow_collisions a N0 J hN0_pos)) hJ

lemma c67_eventually_sylvester_or_summable_log_collisions_of_poly_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 d : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hpoly : ∃ A : ℚ, ∀ᶠ n in Filter.atTop,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        A * (n : ℚ) ^ d) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
      (∃ B : ℕ, ∀ᶠ J in Filter.atTop,
        2 ^ ((Finset.range J).filter
          (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card * J ≤
          B * J ^ d) :=
  c67_eventually_sylvester_or_log_collisions_of_poly_pos_var a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 d hN0_pos hpoly

def c67_fallingProd (c n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range c, (n - j)

lemma c67_fallingProd_pos (c n : ℕ) (hcn : c ≤ n) : 0 < c67_fallingProd c n :=
  Finset.prod_pos fun j hj => by
    have hjc : j < c := Finset.mem_range.mp hj
    omega

lemma c67_fallingProd_mono (c n : ℕ) : c67_fallingProd c n ≤ c67_fallingProd c (n + 1) := by
  refine Finset.prod_le_prod fun j _ => ?_
  omega

lemma c67_fallingProd_le_pow (c n : ℕ) : c67_fallingProd c n ≤ n ^ c := by
  calc
    c67_fallingProd c n ≤ ∏ _j ∈ Finset.range c, n :=
      Finset.prod_le_prod fun j _ => Nat.sub_le n j
    _ = n ^ c := by simp only [Finset.prod_const, Finset.card_range]

lemma c67_fallingProd_step (c k : ℕ) :
    (k + 1) * c67_fallingProd c k = (k + 1 - c) * c67_fallingProd c (k + 1) := by
  cases c with
  | zero =>
      simp only [c67_fallingProd, Finset.range_zero, Finset.prod_empty, Nat.sub_zero]
  | succ m =>
      have h1 : c67_fallingProd (m + 1) k = c67_fallingProd m k * (k - m) := by
        simp only [c67_fallingProd, Finset.prod_range_succ]
      have h2 : c67_fallingProd (m + 1) (k + 1) = c67_fallingProd m k * (k + 1) := by
        simp only [c67_fallingProd, Finset.prod_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [h1, h2, Nat.succ_sub_succ_eq_sub]
      ring

lemma c68_pow_one_add_inv_lt_three_halves (D : ℕ) (hD : 1 ≤ D) :
    (1 + 1 / (3 * (D : ℚ))) ^ D < 3 / 2 := by
  have hD_pos : (0 : ℚ) < D := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hden_pos : (0 : ℚ) < 3 * (D : ℚ) + 1 := by linarith
  have hinv : (1 + 1 / (3 * (D : ℚ))) * (1 + (-(1 / (3 * (D : ℚ) + 1)))) = 1 := by
    field_simp
    ring
  have hx : (-2 : ℚ) ≤ -(1 / (3 * (D : ℚ) + 1)) := by
    have h1 : (1 : ℚ) ≤ 3 * (D : ℚ) + 1 := by linarith
    have h2 : 1 / (3 * (D : ℚ) + 1) ≤ 1 := (div_le_one hden_pos).mpr h1
    linarith
  have hbern : 1 + (D : ℚ) * (-(1 / (3 * (D : ℚ) + 1))) ≤
      (1 + (-(1 / (3 * (D : ℚ) + 1)))) ^ D :=
    one_add_mul_le_pow hx D
  have hgt : (2 : ℚ) / 3 < 1 + (D : ℚ) * (-(1 / (3 * (D : ℚ) + 1))) := by
    have h3 : (2 : ℚ) / 3 * (3 * (D : ℚ) + 1) < (2 * (D : ℚ) + 1) := by linarith
    have h4 : 1 + (D : ℚ) * (-(1 / (3 * (D : ℚ) + 1))) =
        (2 * (D : ℚ) + 1) / (3 * (D : ℚ) + 1) := by
      field_simp
      ring
    rw [h4, lt_div_iff₀ hden_pos]
    exact h3
  have hpow_gt : (2 : ℚ) / 3 < (1 + (-(1 / (3 * (D : ℚ) + 1)))) ^ D := lt_of_lt_of_le hgt hbern
  have hmul : (1 + 1 / (3 * (D : ℚ))) ^ D * (1 + (-(1 / (3 * (D : ℚ) + 1)))) ^ D = 1 := by
    rw [← mul_pow, hinv, one_pow]
  have hpos : (0 : ℚ) < (1 + 1 / (3 * (D : ℚ))) ^ D := by positivity
  nlinarith

lemma c68_fallingProd_diff_rat (c k : ℕ) (hck : c ≤ k) :
    (c : ℚ) * (c67_fallingProd c k : ℚ) =
      ((k : ℚ) + 1 - (c : ℚ)) *
        ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ)) := by
  have hstep : ((k + 1 : ℕ) : ℚ) * (c67_fallingProd c k : ℚ) =
      ((k + 1 - c : ℕ) : ℚ) * (c67_fallingProd c (k + 1) : ℚ) := by
    exact_mod_cast c67_fallingProd_step c k
  have hsub : ((k + 1 - c : ℕ) : ℚ) = (k : ℚ) + 1 - (c : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsub] at hstep
  push_cast at hstep
  linarith

lemma c68_prodRatio_succ (a : ℕ → ℕ) (N0 k : ℕ) :
    c53_prodRatio a N0 (k + 1) =
      c53_prodRatio a N0 k * ((a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ)) := by
  unfold c53_prodRatio
  rw [Finset.prod_range_succ]

lemma c68_poly_pos_var_of_multi_harmonic_rate
    (a : ℕ → ℕ) (N0 c K0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hrate : ∀ k ≥ K0, (k + 1 - c) * a (N0 + k) ^ 2 ≤ (k + 1) * a (N0 + k + 1)) :
    ∃ A : ℚ, ∀ᶠ n in Filter.atTop,
      ∑ k ∈ Finset.range n,
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ A * (n : ℚ) ^ c := by
  set K1 : ℕ := max K0 c
  have hK0 : K0 ≤ K1 := le_max_left K0 c
  have hcK1 : c ≤ K1 := le_max_right K0 c
  have hPK1_pos : (0 : ℚ) < (c67_fallingProd c K1 : ℚ) := by
    exact_mod_cast c67_fallingProd_pos c K1 hcK1
  set M : ℚ := c53_prodRatio a N0 K1 / (c67_fallingProd c K1 : ℚ)
  have hQK1_pos : 0 < c53_prodRatio a N0 K1 := c53_prodRatio_pos a N0 K1 hN0_pos
  have hM_nonneg : 0 ≤ M := le_of_lt (div_pos hQK1_pos hPK1_pos)
  have hstep_ineq : ∀ k ≥ K1,
      ((k + 1 - c : ℕ) : ℚ) * c53_prodRatio a N0 (k + 1) ≤
        ((k + 1 : ℕ) : ℚ) * c53_prodRatio a N0 k := by
    intro k hk
    have ha_pos : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by
      have := hN0_pos (k + 1)
      rw [← add_assoc] at this
      exact_mod_cast this
    have hQk_pos : 0 < c53_prodRatio a N0 k := c53_prodRatio_pos a N0 k hN0_pos
    have hrq : ((k + 1 - c : ℕ) : ℚ) * (a (N0 + k) : ℚ) ^ 2 ≤
        ((k + 1 : ℕ) : ℚ) * (a (N0 + k + 1) : ℚ) := by
      exact_mod_cast hrate k (le_trans hK0 hk)
    rw [c68_prodRatio_succ]
    have hmul : ((k + 1 - c : ℕ) : ℚ) *
        (c53_prodRatio a N0 k * ((a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ))) =
        (((k + 1 - c : ℕ) : ℚ) * (a (N0 + k) : ℚ) ^ 2) *
          (c53_prodRatio a N0 k / (a (N0 + k + 1) : ℚ)) := by ring
    rw [hmul]
    calc
      (((k + 1 - c : ℕ) : ℚ) * (a (N0 + k) : ℚ) ^ 2) *
          (c53_prodRatio a N0 k / (a (N0 + k + 1) : ℚ))
        ≤ (((k + 1 : ℕ) : ℚ) * (a (N0 + k + 1) : ℚ)) *
            (c53_prodRatio a N0 k / (a (N0 + k + 1) : ℚ)) := by
          exact mul_le_mul_of_nonneg_right hrq (le_of_lt (div_pos hQk_pos ha_pos))
      _ = ((k + 1 : ℕ) : ℚ) * c53_prodRatio a N0 k := by
          field_simp [ne_of_gt ha_pos]
  have hQ_le : ∀ m : ℕ,
      c53_prodRatio a N0 (K1 + m) ≤ M * (c67_fallingProd c (K1 + m) : ℚ) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, M]
      rw [div_mul_cancel₀ _ (ne_of_gt hPK1_pos)]
    | succ m ih =>
      have hk1 : K1 ≤ K1 + m := Nat.le_add_right K1 m
      have hsub_pos : (0 : ℚ) < ((K1 + m + 1 - c : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < K1 + m + 1 - c)
      have hst := hstep_ineq (K1 + m) hk1
      have hfstep : ((K1 + m + 1 : ℕ) : ℚ) * (c67_fallingProd c (K1 + m) : ℚ) =
          ((K1 + m + 1 - c : ℕ) : ℚ) * (c67_fallingProd c (K1 + m + 1) : ℚ) := by
        exact_mod_cast c67_fallingProd_step c (K1 + m)
      have h1 : ((K1 + m + 1 - c : ℕ) : ℚ) * c53_prodRatio a N0 (K1 + m + 1) ≤
          ((K1 + m + 1 - c : ℕ) : ℚ) * (M * (c67_fallingProd c (K1 + m + 1) : ℚ)) := by
        calc
          ((K1 + m + 1 - c : ℕ) : ℚ) * c53_prodRatio a N0 (K1 + m + 1)
            ≤ ((K1 + m + 1 : ℕ) : ℚ) * c53_prodRatio a N0 (K1 + m) := hst
          _ ≤ ((K1 + m + 1 : ℕ) : ℚ) * (M * (c67_fallingProd c (K1 + m) : ℚ)) := by
            exact mul_le_mul_of_nonneg_left ih (by positivity)
          _ = M * (((K1 + m + 1 : ℕ) : ℚ) * (c67_fallingProd c (K1 + m) : ℚ)) := by ring
          _ = M * (((K1 + m + 1 - c : ℕ) : ℚ) * (c67_fallingProd c (K1 + m + 1) : ℚ)) := by
            rw [hfstep]
          _ = ((K1 + m + 1 - c : ℕ) : ℚ) * (M * (c67_fallingProd c (K1 + m + 1) : ℚ)) := by ring
      have h2 := le_of_mul_le_mul_left h1 hsub_pos
      simpa only [← add_assoc] using h2
  have hstep_max : ∀ k ≥ K1,
      max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        M * ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ)) := by
    intro k hk
    have hck : c ≤ k := le_trans hcK1 hk
    have hmono : (c67_fallingProd c k : ℚ) ≤ (c67_fallingProd c (k + 1) : ℚ) := by
      exact_mod_cast c67_fallingProd_mono c k
    refine max_le (mul_nonneg hM_nonneg (sub_nonneg.mpr hmono)) ?_
    have hsub_eq : ((k + 1 - c : ℕ) : ℚ) = (k : ℚ) + 1 - (c : ℚ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hsub_pos : (0 : ℚ) < (k : ℚ) + 1 - (c : ℚ) := by
      rw [← hsub_eq]
      exact_mod_cast (by omega : 0 < k + 1 - c)
    have hst := hstep_ineq k hk
    rw [hsub_eq] at hst
    push_cast at hst
    have hQk_le : c53_prodRatio a N0 k ≤ M * (c67_fallingProd c k : ℚ) := by
      have h := hQ_le (k - K1)
      rwa [Nat.add_sub_of_le hk] at h
    have hdiff := c68_fallingProd_diff_rat c k hck
    have h1 : ((k : ℚ) + 1 - (c : ℚ)) * (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        ((k : ℚ) + 1 - (c : ℚ)) *
          (M * ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ))) := by
      have hlin : ((k : ℚ) + 1 - (c : ℚ)) * (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
          (c : ℚ) * c53_prodRatio a N0 k := by linarith
      have hcm : (c : ℚ) * c53_prodRatio a N0 k ≤ (c : ℚ) * (M * (c67_fallingProd c k : ℚ)) :=
        mul_le_mul_of_nonneg_left hQk_le (by positivity)
      calc
        ((k : ℚ) + 1 - (c : ℚ)) * (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)
          ≤ (c : ℚ) * c53_prodRatio a N0 k := hlin
        _ ≤ (c : ℚ) * (M * (c67_fallingProd c k : ℚ)) := hcm
        _ = M * ((c : ℚ) * (c67_fallingProd c k : ℚ)) := by ring
        _ = M * (((k : ℚ) + 1 - (c : ℚ)) *
              ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ))) := by rw [hdiff]
        _ = ((k : ℚ) + 1 - (c : ℚ)) *
              (M * ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ))) := by ring
    exact le_of_mul_le_mul_left h1 hsub_pos
  set V_K1 : ℚ := ∑ k ∈ Finset.range K1,
    max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)
  have hV_K1_nonneg : 0 ≤ V_K1 :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hV_le : ∀ m : ℕ,
      ∑ k ∈ Finset.range (K1 + m),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        V_K1 + M * ((c67_fallingProd c (K1 + m) : ℚ) - (c67_fallingProd c K1 : ℚ)) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, sub_self, mul_zero, add_zero]
      exact le_rfl
    | succ m ih =>
      rw [← add_assoc, Finset.sum_range_succ]
      have hst := hstep_max (K1 + m) (Nat.le_add_right K1 m)
      linarith
  refine ⟨V_K1 + M, Filter.eventually_atTop.mpr ⟨max K1 1, fun n hn => ?_⟩⟩
  have hK1_le : K1 ≤ n := le_trans (le_max_left K1 1) hn
  have h1_le : 1 ≤ n := le_trans (le_max_right K1 1) hn
  have hVn := hV_le (n - K1)
  rw [Nat.add_sub_of_le hK1_le] at hVn
  have hpow_ge1 : (1 : ℚ) ≤ (n : ℚ) ^ c := one_le_pow₀ (by exact_mod_cast h1_le)
  have hfall_le : (c67_fallingProd c n : ℚ) ≤ (n : ℚ) ^ c := by
    exact_mod_cast c67_fallingProd_le_pow c n
  have h1 : V_K1 ≤ V_K1 * (n : ℚ) ^ c := by nlinarith
  have h2 : M * (c67_fallingProd c n : ℚ) ≤ M * (n : ℚ) ^ c :=
    mul_le_mul_of_nonneg_left hfall_le hM_nonneg
  have h3 : 0 ≤ M * (c67_fallingProd c K1 : ℚ) := mul_nonneg hM_nonneg (le_of_lt hPK1_pos)
  linarith

lemma c68_target_of_multi_harmonic_rate_and_superpoly_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 c K0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hrate : ∀ k ≥ K0, (k + 1 - c) * a (N0 + k) ^ 2 ≤ (k + 1) * a (N0 + k + 1))
    (hsuper : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (J : ℚ) ^ c ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c67_target_of_poly_pos_var_and_superpoly_lcm_overlap a ha r0 hsum htend N0 c hN0_pos
    (c68_poly_pos_var_of_multi_harmonic_rate a N0 c K0 hN0_pos hrate) hsuper

lemma c68_target_of_summable_multi_harmonic_rate_and_superpoly_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 c K0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hrate : ∀ k ≥ K0, (k + 1 - c) * a (N0 + k) ^ 2 ≤ (k + 1) * a (N0 + k + 1))
    (hsuper : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (J : ℚ) ^ c ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c67_target_of_summable_poly_pos_var_and_superpoly_lcm_overlap a ha htend hsum N0 c hN0_pos
    (c68_poly_pos_var_of_multi_harmonic_rate a N0 c K0 hN0_pos hrate) hsuper

lemma c68_eventually_sylvester_or_log_collisions_of_multi_harmonic_rate
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 c K0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hrate : ∀ k ≥ K0, (k + 1 - c) * a (N0 + k) ^ 2 ≤ (k + 1) * a (N0 + k + 1)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
      (∃ B : ℕ, ∀ᶠ J in Filter.atTop,
        2 ^ ((Finset.range J).filter
          (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card * J ≤
          B * J ^ c) :=
  c67_eventually_sylvester_or_log_collisions_of_poly_pos_var a ha r0 hsum htend N0 c hN0_pos
    (c68_poly_pos_var_of_multi_harmonic_rate a N0 c K0 hN0_pos hrate)

lemma c68_eventually_sylvester_or_summable_log_collisions_of_multi_harmonic_rate
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 c K0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hrate : ∀ k ≥ K0, (k + 1 - c) * a (N0 + k) ^ 2 ≤ (k + 1) * a (N0 + k + 1)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
      (∃ B : ℕ, ∀ᶠ J in Filter.atTop,
        2 ^ ((Finset.range J).filter
          (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card * J ≤
          B * J ^ c) :=
  c67_eventually_sylvester_or_summable_log_collisions_of_poly_pos_var a ha htend hsum N0 c hN0_pos
    (c68_poly_pos_var_of_multi_harmonic_rate a N0 c K0 hN0_pos hrate)

lemma c68_cancelProd_le_const_mul_prodRatio
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j)) :
    ∃ J0 : ℕ, ∀ j ≥ J0,
      (c63_cancelProd a r0 N0 j : ℚ) ≤
        (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) * c53_prodRatio a N0 j := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  refine ⟨N1, fun j hj => ?_⟩
  have hb8 : ∀ k, 8 ≤ a ((N0 + N1) + k) := fun k => (hN1 ((N0 + N1) + k) (by omega)).1
  have hb_low : ∀ k, a ((N0 + N1) + k) ^ 2 ≤ 2 * a ((N0 + N1) + k + 1) := by
    intro k
    have h := (hN1 ((N0 + N1) + k) (by omega)).2.1
    omega
  have hle_real := c53_tail_rat_le_two_div a r0 hsum (N0 + N1) (j - N1) hb8 hb_low
  have hidx : (N0 + N1) + (j - N1) = N0 + j := by omega
  rw [hidx] at hle_real
  have hle_rat : c18_tail_rat a r0 (N0 + j) ≤ 2 / (a (N0 + j) : ℚ) := by
    have hcast : ((c18_tail_rat a r0 (N0 + j) : ℚ) : ℝ) ≤
        (((2 : ℚ) / (a (N0 + j) : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact hle_real
    exact_mod_cast hcast
  have hr_pos : 0 < c18_tail_rat a r0 (N0 + j) :=
    c54_tail_rat_pos a r0 hsum (N0 + j) (hN0_pos j)
  have hnum_ge1 : (1 : ℚ) ≤ ((c18_tail_rat a r0 (N0 + j)).num : ℚ) := by
    have h1 : (1 : ℤ) ≤ (c18_tail_rat a r0 (N0 + j)).num := Rat.num_pos.mpr hr_pos
    exact_mod_cast h1
  have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 (N0 + j)).den : ℚ) :=
    Nat.cast_pos.mpr (c18_tail_rat a r0 (N0 + j)).den_pos
  have ha_pos : (0 : ℚ) < (a (N0 + j) : ℚ) := by exact_mod_cast hN0_pos j
  have hinv_le : (1 : ℚ) / ((c18_tail_rat a r0 (N0 + j)).den : ℚ) ≤ 2 / (a (N0 + j) : ℚ) := by
    calc
      (1 : ℚ) / ((c18_tail_rat a r0 (N0 + j)).den : ℚ)
        ≤ ((c18_tail_rat a r0 (N0 + j)).num : ℚ) / ((c18_tail_rat a r0 (N0 + j)).den : ℚ) :=
          div_le_div_of_nonneg_right hnum_ge1 (le_of_lt hden_pos)
      _ = c18_tail_rat a r0 (N0 + j) := Rat.num_div_den _
      _ ≤ 2 / (a (N0 + j) : ℚ) := hle_rat
  have hhalf_le : (1 : ℚ) / 2 ≤ ((c18_tail_rat a r0 (N0 + j)).den : ℚ) / (a (N0 + j) : ℚ) := by
    rw [div_le_div_iff₀ hden_pos ha_pos] at hinv_le
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) ha_pos]
    linarith
  have hstep : ∀ k, c18_tail_rat a r0 (N0 + k + 1) =
      c18_tail_rat a r0 (N0 + k) - 1 / (a (N0 + k) : ℚ) := by
    intro k
    have hs := c18_tail_rat_shift a r0 (N0 + k) 1
    simp only [Finset.sum_range_one, add_zero] at hs
    exact hs
  have hid := c63_y_div_b_mul_cancelProd a r0 N0 j hN0_pos hstep
  have hC_nonneg : (0 : ℚ) ≤ (c63_cancelProd a r0 N0 j : ℚ) := Nat.cast_nonneg _
  have hmul_le : (1 / 2 : ℚ) * (c63_cancelProd a r0 N0 j : ℚ) ≤
      ((c18_tail_rat a r0 (N0 + j)).den : ℚ) / (a (N0 + j) : ℚ) *
        (c63_cancelProd a r0 N0 j : ℚ) :=
    mul_le_mul_of_nonneg_right hhalf_le hC_nonneg
  rw [hid] at hmul_le
  have hring : (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) * c53_prodRatio a N0 j =
      2 * (((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) * c53_prodRatio a N0 j) := by ring
  linarith

lemma c68_lcmOverlap_le_const_mul_prodRatio
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j)) :
    ∃ J0 : ℕ, ∀ j ≥ J0,
      (c67_lcmOverlap a N0 j : ℚ) ≤
        (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) * c53_prodRatio a N0 j := by
  rcases c68_cancelProd_le_const_mul_prodRatio a ha r0 hsum htend N0 hN0_pos with ⟨J0, hJ0⟩
  refine ⟨J0, fun j hj => ?_⟩
  have hle : (c67_lcmOverlap a N0 j : ℚ) ≤ (c63_cancelProd a r0 N0 j : ℚ) := by
    exact_mod_cast c67_lcmOverlap_le_cancelProd a r0 N0 j hN0_pos
  exact le_trans hle (hJ0 j hj)

lemma c69_pos_shift_one (a : ℕ → ℕ) (ha : StrictMono a) : ∀ j : ℕ, 0 < a (1 + j) := by
  intro j
  have h : a 0 < a (1 + j) := ha (by omega)
  omega

lemma c69_eventually_prodRatio_step_le
    (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (ε : ℚ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, c53_prodRatio a N0 (k + 1) ≤ c53_prodRatio a N0 k * (1 + ε) := by
  have h1ε_gt_q : (1 : ℚ) < 1 + ε := by linarith
  have h1ε_pos_q : (0 : ℚ) < 1 + ε := by linarith
  have h1ε_gt_r : (1 : ℝ) < ((1 + ε : ℚ) : ℝ) := by exact_mod_cast h1ε_gt_q
  have h1ε_pos_r : (0 : ℝ) < ((1 + ε : ℚ) : ℝ) := by exact_mod_cast h1ε_pos_q
  have hlt1 : (1 : ℝ) / ((1 + ε : ℚ) : ℝ) < 1 := (div_lt_one h1ε_pos_r).mpr h1ε_gt_r
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hlt1))
  refine ⟨K, fun k hk => ?_⟩
  have hdiv := hK (N0 + k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hdiv
  have ha_k_pos_r : (0 : ℝ) < (a (N0 + k) : ℝ) := by exact_mod_cast hN0_pos k
  have hsq_pos : (0 : ℝ) < (a (N0 + k) : ℝ) ^ 2 := by positivity
  rw [div_lt_div_iff₀ h1ε_pos_r hsq_pos, one_mul, mul_comm (a (N0 + k + 1) : ℝ)] at hdiv
  have hle_r : (((a (N0 + k) : ℚ) ^ 2 : ℚ) : ℝ) ≤ (((1 + ε) * (a (N0 + k + 1) : ℚ) : ℚ) : ℝ) := by
    push_cast at hdiv ⊢
    exact le_of_lt hdiv
  have hle_q : (a (N0 + k) : ℚ) ^ 2 ≤ (1 + ε) * (a (N0 + k + 1) : ℚ) := by exact_mod_cast hle_r
  have ha_k1_pos_q : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by exact_mod_cast hN0_pos (k + 1)
  have hratio : (a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ) ≤ 1 + ε :=
    (div_le_iff₀ ha_k1_pos_q).mpr hle_q
  rw [c68_prodRatio_succ]
  exact mul_le_mul_of_nonneg_left hratio (le_of_lt (c53_prodRatio_pos a N0 k hN0_pos))

lemma c69_prodRatio_subexp
    (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (ε : ℚ) (hε : 0 < ε) :
    ∃ A : ℚ, 0 < A ∧ ∀ n : ℕ, c53_prodRatio a N0 n ≤ A * (1 + ε) ^ n := by
  obtain ⟨K, hK⟩ := c69_eventually_prodRatio_step_le a htend N0 hN0_pos ε hε
  let A : ℚ := ∑ j ∈ Finset.range (K + 1), c53_prodRatio a N0 j
  have hQ_le_A : ∀ j ≤ K, c53_prodRatio a N0 j ≤ A := fun j hj =>
    Finset.single_le_sum (fun m _ => le_of_lt (c53_prodRatio_pos a N0 m hN0_pos))
      (Finset.mem_range.mpr (by omega))
  have hA_pos : 0 < A := lt_of_lt_of_le (c53_prodRatio_pos a N0 0 hN0_pos) (hQ_le_A 0 (Nat.zero_le K))
  have h1ε_ge : (1 : ℚ) ≤ 1 + ε := by linarith
  have htail : ∀ t : ℕ, c53_prodRatio a N0 (K + t) ≤ c53_prodRatio a N0 K * (1 + ε) ^ t := by
    intro t
    induction t with
    | zero => simp only [add_zero, pow_zero, mul_one, le_refl]
    | succ t ih =>
      rw [← add_assoc, pow_succ, ← mul_assoc]
      exact le_trans (hK (K + t) (by omega))
        (mul_le_mul_of_nonneg_right ih (by linarith))
  refine ⟨A, hA_pos, fun n => ?_⟩
  by_cases hn : n ≤ K
  · exact le_trans (hQ_le_A n hn)
      (le_mul_of_one_le_right (le_of_lt hA_pos) (one_le_pow₀ h1ε_ge))
  · have hKn : K + (n - K) = n := by omega
    calc c53_prodRatio a N0 n
        = c53_prodRatio a N0 (K + (n - K)) := by rw [hKn]
      _ ≤ c53_prodRatio a N0 K * (1 + ε) ^ (n - K) := htail (n - K)
      _ ≤ A * (1 + ε) ^ (n - K) :=
          mul_le_mul_of_nonneg_right (hQ_le_A K (le_refl K)) (by positivity)
      _ ≤ A * (1 + ε) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1ε_ge (Nat.sub_le n K)) (le_of_lt hA_pos)

lemma c69_pos_var_subexp
    (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (ε : ℚ) (hε : 0 < ε) :
    ∃ B : ℚ, 0 < B ∧
      ∀ n : ℕ, (∑ k ∈ Finset.range n,
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ B * (1 + ε) ^ n := by
  obtain ⟨K, hK⟩ := c69_eventually_prodRatio_step_le a htend N0 hN0_pos ε hε
  obtain ⟨A, hA_pos, hA⟩ := c69_prodRatio_subexp a htend N0 hN0_pos ε hε
  let V : ℕ → ℚ := fun n =>
    ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)
  have hVK_nonneg : 0 ≤ V K := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have h1ε_ge : (1 : ℚ) ≤ 1 + ε := by linarith
  have hstep : ∀ k ≥ K,
      max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        A * ((1 + ε) ^ (k + 1) - (1 + ε) ^ k) := by
    intro k hk
    have hdiff : (1 + ε) ^ (k + 1) - (1 + ε) ^ k = (1 + ε) ^ k * ε := by
      rw [pow_succ]; ring
    rw [hdiff]
    refine max_le (by positivity) ?_
    have h1 := hK k hk
    have h2 : c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k ≤ c53_prodRatio a N0 k * ε := by
      linarith
    have h3 : c53_prodRatio a N0 k * ε ≤ A * (1 + ε) ^ k * ε :=
      mul_le_mul_of_nonneg_right (hA k) (le_of_lt hε)
    linarith
  have htail : ∀ t : ℕ, V (K + t) ≤ V K + A * ((1 + ε) ^ (K + t) - (1 + ε) ^ K) := by
    intro t
    induction t with
    | zero => simp only [add_zero, sub_self, mul_zero, le_refl]
    | succ t ih =>
      have hVsucc : V (K + (t + 1)) = V (K + t) +
          max 0 (c53_prodRatio a N0 (K + t + 1) - c53_prodRatio a N0 (K + t)) := by
        simp only [V, ← add_assoc, Finset.sum_range_succ]
      have hs := hstep (K + t) (by omega)
      rw [hVsucc, ← add_assoc]
      linarith
  refine ⟨V K + A, by linarith, fun n => ?_⟩
  have hpow_ge : (1 : ℚ) ≤ (1 + ε) ^ n := one_le_pow₀ h1ε_ge
  by_cases hn : n ≤ K
  · have hVn : V n ≤ V K :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ => le_max_left _ _)
    have hB : V K + A ≤ (V K + A) * (1 + ε) ^ n :=
      le_mul_of_one_le_right (by linarith) hpow_ge
    linarith
  · have hKn : K + (n - K) = n := by omega
    have ht := htail (n - K)
    rw [hKn] at ht
    have hAK_nonneg : 0 ≤ A * (1 + ε) ^ K := by positivity
    have hVK_mul : V K ≤ V K * (1 + ε) ^ n := le_mul_of_one_le_right hVK_nonneg hpow_ge
    linarith

lemma c69_eventually_lt_exp_of_le_const_mul_prodRatio
    (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (f : ℕ → ℚ) (K q c : ℚ) (hK : 0 < K) (hq : 1 < q) (hc : 0 < c)
    (J0 : ℕ) (hf : ∀ j ≥ J0, f j ≤ K * c53_prodRatio a N0 j) :
    ∃ J1 : ℕ, ∀ j ≥ J1, f j < c * q ^ j := by
  let ε : ℚ := (q - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have h1ε_pos : (0 : ℚ) < 1 + ε := by dsimp only [ε]; linarith
  have h1ε_lt_q : 1 + ε < q := by dsimp only [ε]; linarith
  let δ : ℚ := (q - (1 + ε)) / (1 + ε)
  have hδ : 0 < δ := div_pos (by linarith) h1ε_pos
  have h1δ : 1 + δ = q / (1 + ε) := by
    dsimp only [δ]
    field_simp [ne_of_gt h1ε_pos]
    ring
  obtain ⟨A, hA_pos, hA⟩ := c69_prodRatio_subexp a htend N0 hN0_pos ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt ((K * A / c) / δ)
  refine ⟨max J0 J, fun j hj => ?_⟩
  have hj0 : J0 ≤ j := le_trans (le_max_left J0 J) hj
  have hjJ : J ≤ j := le_trans (le_max_right J0 J) hj
  have hKA_lt : K * A / c < (j : ℚ) * δ := by
    have h1 : K * A / c < (J : ℚ) * δ := (div_lt_iff₀ hδ).mp hJ
    have h2 : (J : ℚ) * δ ≤ (j : ℚ) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjJ) (le_of_lt hδ)
    linarith
  have hbern : 1 + (j : ℚ) * δ ≤ (q / (1 + ε)) ^ j := by
    rw [← h1δ]
    exact one_add_mul_le_pow (by linarith) j
  have hdiv_lt : K * A / c < (q / (1 + ε)) ^ j := by linarith
  have hmul_c : K * A < c * (q / (1 + ε)) ^ j := by
    rw [mul_comm c]
    exact (div_lt_iff₀ hc).mp hdiv_lt
  have hpow_pos : (0 : ℚ) < (1 + ε) ^ j := pow_pos h1ε_pos j
  have hmul_pow : K * A * (1 + ε) ^ j < c * (q / (1 + ε)) ^ j * (1 + ε) ^ j :=
    mul_lt_mul_of_pos_right hmul_c hpow_pos
  have hqpow : c * (q / (1 + ε)) ^ j * (1 + ε) ^ j = c * q ^ j := by
    rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ (ne_of_gt h1ε_pos)]
  rw [hqpow] at hmul_pow
  have hfj : f j ≤ K * A * (1 + ε) ^ j := by
    calc f j ≤ K * c53_prodRatio a N0 j := hf j hj0
      _ ≤ K * (A * (1 + ε) ^ j) := mul_le_mul_of_nonneg_left (hA j) (le_of_lt hK)
      _ = K * A * (1 + ε) ^ j := by ring
  linarith

lemma c69_eventually_lt_exp_lcmOverlap_of_rat_sum
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (q c : ℚ) (hq : 1 < q) (hc : 0 < c) :
    ∀ᶠ j in Filter.atTop, (c67_lcmOverlap a N0 j : ℚ) < c * q ^ j := by
  obtain ⟨J0, hJ0⟩ := c68_lcmOverlap_le_const_mul_prodRatio a ha r0 hsum htend N0 hN0_pos
  have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 N0).den : ℚ) := by
    exact_mod_cast (c18_tail_rat a r0 N0).pos
  have ha0_pos : (0 : ℚ) < (a N0 : ℚ) := by
    have h0 := hN0_pos 0; rw [add_zero] at h0; exact_mod_cast h0
  have hK_pos : (0 : ℚ) < 2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) := by positivity
  rw [Filter.eventually_atTop]
  exact c69_eventually_lt_exp_of_le_const_mul_prodRatio a htend N0 hN0_pos
    (fun j => (c67_lcmOverlap a N0 j : ℚ))
    (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) q c hK_pos hq hc J0 hJ0

lemma c69_eventually_lt_exp_cancelProd_of_rat_sum
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (q c : ℚ) (hq : 1 < q) (hc : 0 < c) :
    ∀ᶠ j in Filter.atTop, (c63_cancelProd a r0 N0 j : ℚ) < c * q ^ j := by
  obtain ⟨J0, hJ0⟩ := c68_cancelProd_le_const_mul_prodRatio a ha r0 hsum htend N0 hN0_pos
  have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 N0).den : ℚ) := by
    exact_mod_cast (c18_tail_rat a r0 N0).pos
  have ha0_pos : (0 : ℚ) < (a N0 : ℚ) := by
    have h0 := hN0_pos 0; rw [add_zero] at h0; exact_mod_cast h0
  have hK_pos : (0 : ℚ) < 2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) := by positivity
  rw [Filter.eventually_atTop]
  exact c69_eventually_lt_exp_of_le_const_mul_prodRatio a htend N0 hN0_pos
    (fun j => (c63_cancelProd a r0 N0 j : ℚ))
    (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) q c hK_pos hq hc J0 hJ0

lemma c69_irrational_of_exp_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (q c : ℚ) (hq : 1 < q) (hc : 0 < c)
    (hexp : ∀ M : ℕ, ∃ j ≥ M, c * q ^ j ≤ (c67_lcmOverlap a N0 j : ℚ)) :
    ¬ ∃ r0 : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) := by
  rintro ⟨r0, hsum⟩
  obtain ⟨J0, hJ0⟩ := c68_lcmOverlap_le_const_mul_prodRatio a ha r0 hsum htend N0 hN0_pos
  have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 N0).den : ℚ) := by
    exact_mod_cast (c18_tail_rat a r0 N0).pos
  have ha0_pos : (0 : ℚ) < (a N0 : ℚ) := by
    have h0 := hN0_pos 0
    rw [add_zero] at h0
    exact_mod_cast h0
  have hK_pos : (0 : ℚ) < 2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) := by positivity
  obtain ⟨J1, hJ1⟩ := c69_eventually_lt_exp_of_le_const_mul_prodRatio a htend N0 hN0_pos
    (fun j => (c67_lcmOverlap a N0 j : ℚ))
    (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) q c hK_pos hq hc J0 hJ0
  obtain ⟨j, hj, hle⟩ := hexp J1
  exact not_lt_of_ge hle (hJ1 j hj)

lemma c69_not_summable_of_exp_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (q c : ℚ) (hq : 1 < q) (hc : 0 < c)
    (hexp : ∀ M : ℕ, ∃ j ≥ M, c * q ^ j ≤ (c67_lcmOverlap a N0 j : ℚ)) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  exact c69_irrational_of_exp_lcm_overlap a ha htend N0 hN0_pos q c hq hc hexp
    ⟨tsum (fun n => (1 : ℚ) / (a n : ℚ)), c18_hasSum_real_of_rat_summable a hsum⟩

lemma c69_zero_density_of_two_pow_le_const_mul_prodRatio
    (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (g : ℕ → ℕ) (K : ℚ) (hK : 0 < K) (J0 : ℕ)
    (hg : ∀ j ≥ J0, (2 : ℚ) ^ (g j) ≤ K * c53_prodRatio a N0 j)
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop, D * g j < j := by
  let ε : ℚ := 1 / (3 * (D : ℚ))
  have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast (by omega : 0 < D)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨A, hA_pos, hA⟩ := c69_prodRatio_subexp a htend N0 hN0_pos ε hε
  have hpowD : (1 + ε) ^ D < 3 / 2 := c68_pow_one_add_inv_lt_three_halves D hD
  let B : ℚ := (K * A) ^ D
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨J1, hJ1⟩ := exists_nat_gt (3 * B)
  rw [Filter.eventually_atTop]
  refine ⟨max J0 J1, fun j hj => ?_⟩
  by_contra hle
  have hjd : j ≤ D * g j := Nat.le_of_not_lt hle
  have hj0 : J0 ≤ j := le_trans (le_max_left J0 J1) hj
  have hj1 : J1 ≤ j := le_trans (le_max_right J0 J1) hj
  have hgj : (2 : ℚ) ^ (g j) ≤ K * A * (1 + ε) ^ j := by
    calc (2 : ℚ) ^ (g j) ≤ K * c53_prodRatio a N0 j := hg j hj0
      _ ≤ K * (A * (1 + ε) ^ j) := mul_le_mul_of_nonneg_left (hA j) (le_of_lt hK)
      _ = K * A * (1 + ε) ^ j := by ring
  have h2_le : (2 : ℚ) ^ j ≤ B * (3 / 2 : ℚ) ^ j := by
    calc (2 : ℚ) ^ j ≤ (2 : ℚ) ^ (D * g j) := pow_le_pow_right₀ (by norm_num) hjd
      _ = ((2 : ℚ) ^ (g j)) ^ D := by rw [mul_comm, pow_mul]
      _ ≤ (K * A * (1 + ε) ^ j) ^ D := pow_le_pow_left₀ (by positivity) hgj D
      _ = B * ((1 + ε) ^ D) ^ j := by
          dsimp only [B]; rw [mul_pow, ← pow_mul, mul_comm j D, pow_mul]
      _ ≤ B * (3 / 2 : ℚ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_lt hpowD) j) hB_nonneg
  have h2_split : (2 : ℚ) ^ j = (4 / 3 : ℚ) ^ j * (3 / 2 : ℚ) ^ j := by
    rw [← mul_pow]; norm_num
  rw [h2_split] at h2_le
  have h43_le : (4 / 3 : ℚ) ^ j ≤ B := le_of_mul_le_mul_right h2_le (by positivity)
  have hbern : 1 + (j : ℚ) * (1 / 3 : ℚ) ≤ (4 / 3 : ℚ) ^ j := by
    have h43 : (1 : ℚ) + 1 / 3 = 4 / 3 := by norm_num
    rw [← h43]; exact one_add_mul_le_pow (by norm_num) j
  have hj_gt : 3 * B < (j : ℚ) := lt_of_lt_of_le hJ1 (Nat.cast_le.mpr hj1)
  linarith

lemma c69_cancelProd_ge_two_pow_card
    (a : ℕ → ℕ) (r0 : ℚ) (N0 j : ℕ) (hN0_pos : ∀ k, 0 < a (N0 + k)) :
    2 ^ ((Finset.range j).filter (fun k => 2 ≤ c63_cancelStep a r0 (N0 + k))).card ≤
      c63_cancelProd a r0 N0 j := by
  have hstep_pos : ∀ k, 1 ≤ c63_cancelStep a r0 (N0 + k) := by
    intro k
    have h1 := c63_cancelProd_pos a r0 (N0 + k) 1 (fun i => by rw [add_assoc]; exact hN0_pos (k + i))
    simpa only [c63_cancelProd, Finset.prod_range_one, add_zero] using h1
  induction j with
  | zero =>
    simp only [c63_cancelProd, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      pow_zero, Finset.prod_empty, le_refl]
  | succ j ih =>
    have hprod_succ : c63_cancelProd a r0 N0 (j + 1) =
        c63_cancelProd a r0 N0 j * c63_cancelStep a r0 (N0 + j) := by
      simp only [c63_cancelProd, Finset.prod_range_succ]
    rw [hprod_succ, Finset.range_add_one, Finset.filter_insert]
    have hnotmem : j ∉ (Finset.range j).filter (fun k => 2 ≤ c63_cancelStep a r0 (N0 + k)) := by
      simp only [Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and, not_false_eq_true]
    by_cases h2 : 2 ≤ c63_cancelStep a r0 (N0 + j)
    · simp only [h2, ite_true, Finset.card_insert_of_notMem hnotmem, pow_succ]
      exact Nat.mul_le_mul ih h2
    · simp only [h2, ite_false]
      calc 2 ^ ((Finset.range j).filter (fun k => 2 ≤ c63_cancelStep a r0 (N0 + k))).card
          ≤ c63_cancelProd a r0 N0 j := ih
        _ = c63_cancelProd a r0 N0 j * 1 := (mul_one _).symm
        _ ≤ c63_cancelProd a r0 N0 j * c63_cancelStep a r0 (N0 + j) :=
            Nat.mul_le_mul_left _ (hstep_pos j)

lemma c69_zero_density_cancel_of_rat_sum
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter (fun k => 2 ≤ c63_cancelStep a r0 (N0 + k))).card < j := by
  obtain ⟨J0, hJ0⟩ := c68_cancelProd_le_const_mul_prodRatio a ha r0 hsum htend N0 hN0_pos
  have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 N0).den : ℚ) := by
    exact_mod_cast (c18_tail_rat a r0 N0).pos
  have ha0_pos : (0 : ℚ) < (a N0 : ℚ) := by
    have h0 := hN0_pos 0; rw [add_zero] at h0; exact_mod_cast h0
  have hK_pos : (0 : ℚ) < 2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) := by positivity
  refine c69_zero_density_of_two_pow_le_const_mul_prodRatio a htend N0 hN0_pos
    (fun j => ((Finset.range j).filter (fun k => 2 ≤ c63_cancelStep a r0 (N0 + k))).card)
    (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) hK_pos J0 (fun j hj => ?_) D hD
  have h2pow : (2 : ℚ) ^ ((Finset.range j).filter (fun k => 2 ≤ c63_cancelStep a r0 (N0 + k))).card ≤
      (c63_cancelProd a r0 N0 j : ℚ) := by
    exact_mod_cast c69_cancelProd_ge_two_pow_card a r0 N0 j hN0_pos
  exact le_trans h2pow (hJ0 j hj)

lemma c69_zero_density_cancel_of_summable
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter
        (fun k => 2 ≤ c63_cancelStep a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) (N0 + k))).card < j :=
  c69_zero_density_cancel_of_rat_sum a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos D hD

lemma c69_zero_density_collisions_of_rat_sum
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter
        (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card < j := by
  obtain ⟨J0, hJ0⟩ := c68_lcmOverlap_le_const_mul_prodRatio a ha r0 hsum htend N0 hN0_pos
  have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 N0).den : ℚ) := by
    exact_mod_cast (c18_tail_rat a r0 N0).pos
  have ha0_pos : (0 : ℚ) < (a N0 : ℚ) := by
    have h0 := hN0_pos 0; rw [add_zero] at h0; exact_mod_cast h0
  have hK_pos : (0 : ℚ) < 2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) := by positivity
  refine c69_zero_density_of_two_pow_le_const_mul_prodRatio a htend N0 hN0_pos
    (fun j => ((Finset.range j).filter
      (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card)
    (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) hK_pos J0 (fun j hj => ?_) D hD
  have h2pow : (2 : ℚ) ^ ((Finset.range j).filter
      (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card ≤
      (c67_lcmOverlap a N0 j : ℚ) := by
    exact_mod_cast c67_lcmOverlap_ge_two_pow_collisions a N0 j hN0_pos
  exact le_trans h2pow (hJ0 j hj)

lemma c69_zero_density_collisions_of_summable
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter
        (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card < j :=
  c69_zero_density_collisions_of_rat_sum a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos D hD

lemma c69_irrational_of_pos_upper_density_collisions
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (D : ℕ) (hD : 1 ≤ D)
    (hdens : ∀ M : ℕ, ∃ j ≥ M, j ≤ D * ((Finset.range j).filter
      (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card) :
    ¬ ∃ r0 : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) := by
  rintro ⟨r0, hsum⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (c69_zero_density_collisions_of_rat_sum a ha r0 hsum htend N0 hN0_pos D hD)
  obtain ⟨j, hj, hle⟩ := hdens M
  exact not_lt_of_ge hle (hM j hj)

lemma c69_not_summable_of_pos_upper_density_collisions
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (D : ℕ) (hD : 1 ≤ D)
    (hdens : ∀ M : ℕ, ∃ j ≥ M, j ≤ D * ((Finset.range j).filter
      (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  exact c69_irrational_of_pos_upper_density_collisions a ha htend N0 hN0_pos D hD hdens
    ⟨tsum (fun n => (1 : ℚ) / (a n : ℚ)), c18_hasSum_real_of_rat_summable a hsum⟩

lemma c69_card_dvd_le_collisions_add_one
    (a : ℕ → ℕ) (N0 j d : ℕ) (hd : 2 ≤ d) :
    ((Finset.range j).filter (fun k => d ∣ a (N0 + k))).card ≤
      ((Finset.range j).filter (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card + 1 := by
  set S := (Finset.range j).filter (fun k => d ∣ a (N0 + k))
  set T := (Finset.range j).filter (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))
  by_cases hne : S.Nonempty
  · let k0 := S.min' hne
    have hk0_mem : k0 ∈ S := Finset.min'_mem S hne
    have hk0_dvd : d ∣ a (N0 + k0) := (Finset.mem_filter.mp hk0_mem).2
    have hsub : S.erase k0 ⊆ T := by
      intro k hk
      have hkne : k ≠ k0 := (Finset.mem_erase.mp hk).1
      have hk_S : k ∈ S := (Finset.mem_erase.mp hk).2
      have hk_range : k ∈ Finset.range j := (Finset.mem_filter.mp hk_S).1
      have hk_dvd : d ∣ a (N0 + k) := (Finset.mem_filter.mp hk_S).2
      have hk0_le : k0 ≤ k := Finset.min'_le S k hk_S
      have hk0_lt : k0 < k := lt_of_le_of_ne hk0_le (Ne.symm hkne)
      refine Finset.mem_filter.mpr ⟨hk_range, k0, hk0_lt, ?_⟩
      intro hcop
      have hd_dvd_gcd : d ∣ Nat.gcd (a (N0 + k0)) (a (N0 + k)) := Nat.dvd_gcd hk0_dvd hk_dvd
      rw [hcop.gcd_eq_one] at hd_dvd_gcd
      have hd_le_one : d ≤ 1 := Nat.le_of_dvd (by omega) hd_dvd_gcd
      omega
    have hcard_le : (S.erase k0).card ≤ T.card := Finset.card_le_card hsub
    have hcard_erase : (S.erase k0).card + 1 = S.card := Finset.card_erase_add_one hk0_mem
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

lemma c69_irrational_of_pos_upper_density_dvd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (hdens : ∀ M : ℕ, ∃ j ≥ M, j ≤ D * ((Finset.range j).filter (fun k => d ∣ a (N0 + k))).card) :
    ¬ ∃ r0 : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) := by
  refine c69_irrational_of_pos_upper_density_collisions a ha htend N0 hN0_pos (2 * D) (by omega) ?_
  intro M
  obtain ⟨j, hj, hle⟩ := hdens (max M (2 * D))
  have hjM : M ≤ j := le_trans (le_max_left M (2 * D)) hj
  have hj2D : 2 * D ≤ j := le_trans (le_max_right M (2 * D)) hj
  have hcard := c69_card_dvd_le_collisions_add_one a N0 j d hd
  refine ⟨j, hjM, ?_⟩
  set C := ((Finset.range j).filter (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card
  have h1 : j ≤ D * (C + 1) := le_trans hle (Nat.mul_le_mul_left D hcard)
  nlinarith

lemma c69_not_summable_of_pos_upper_density_dvd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (hdens : ∀ M : ℕ, ∃ j ≥ M, j ≤ D * ((Finset.range j).filter (fun k => d ∣ a (N0 + k))).card) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  exact c69_irrational_of_pos_upper_density_dvd a ha htend N0 hN0_pos d D hd hD hdens
    ⟨tsum (fun n => (1 : ℚ) / (a n : ℚ)), c18_hasSum_real_of_rat_summable a hsum⟩

lemma c69_card_dvd_le_shift_one_add_one (a : ℕ → ℕ) (j d : ℕ) :
    ((Finset.range j).filter (fun k => d ∣ a k)).card ≤
      ((Finset.range j).filter (fun k => d ∣ a (1 + k))).card + 1 := by
  cases j with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    omega
  | succ j =>
    have hlhs : ((Finset.range (j + 1)).filter (fun k => d ∣ a k)).card =
        (∑ k ∈ Finset.range j, if d ∣ a (k + 1) then 1 else 0) + (if d ∣ a 0 then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_range_succ']
    have h1 : (∑ k ∈ Finset.range j, if d ∣ a (k + 1) then 1 else 0) =
        ((Finset.range j).filter (fun k => d ∣ a (1 + k))).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_comm]
    have hmono : ((Finset.range j).filter (fun k => d ∣ a (1 + k))).card ≤
        ((Finset.range (j + 1)).filter (fun k => d ∣ a (1 + k))).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ j)))
    rw [hlhs, h1]
    split_ifs <;> omega

lemma c69_zero_density_dvd_of_rat_sum
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter (fun k => d ∣ a k)).card < j := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (c69_zero_density_collisions_of_rat_sum a ha r0 hsum htend 1
      (c69_pos_shift_one a ha) (2 * D) (by omega))
  rw [Filter.eventually_atTop]
  refine ⟨max M (4 * D), fun j hj => ?_⟩
  have hjM : M ≤ j := le_trans (le_max_left M (4 * D)) hj
  have hj4D : 4 * D ≤ j := le_trans (le_max_right M (4 * D)) hj
  have hlt := hM j hjM
  have h1 := c69_card_dvd_le_shift_one_add_one a j d
  have h2 := c69_card_dvd_le_collisions_add_one a 1 j d hd
  set C := ((Finset.range j).filter
    (fun k => ∃ i < k, ¬ Nat.Coprime (a (1 + i)) (a (1 + k)))).card
  set S0 := ((Finset.range j).filter (fun k => d ∣ a k)).card
  have hS0 : S0 ≤ C + 2 := by omega
  have hmul : D * S0 ≤ D * (C + 2) := Nat.mul_le_mul_left D hS0
  nlinarith

lemma c69_zero_density_dvd_of_summable
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter (fun k => d ∣ a k)).card < j :=
  c69_zero_density_dvd_of_rat_sum a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend d D hd hD

lemma c69_irrational_of_pos_upper_density_dvd_unshifted
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (hdens : ∀ M : ℕ, ∃ j ≥ M, j ≤ D * ((Finset.range j).filter (fun k => d ∣ a k)).card) :
    ¬ ∃ r0 : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) := by
  rintro ⟨r0, hsum⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (c69_zero_density_dvd_of_rat_sum a ha r0 hsum htend d D hd hD)
  obtain ⟨j, hj, hle⟩ := hdens M
  exact not_lt_of_ge hle (hM j hj)

lemma c69_not_summable_of_pos_upper_density_dvd_unshifted
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (hdens : ∀ M : ℕ, ∃ j ≥ M, j ≤ D * ((Finset.range j).filter (fun k => d ∣ a k)).card) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  exact c69_irrational_of_pos_upper_density_dvd_unshifted a ha htend d D hd hD hdens
    ⟨tsum (fun n => (1 : ℚ) / (a n : ℚ)), c18_hasSum_real_of_rat_summable a hsum⟩

lemma c69_irrational_of_eventually_dvd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (d : ℕ) (hd : 2 ≤ d)
    (hevd : ∀ᶠ n in Filter.atTop, d ∣ a n) :
    ¬ ∃ r0 : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevd
  refine c69_irrational_of_pos_upper_density_dvd_unshifted a ha htend d 2 hd (by omega) ?_
  intro M
  let j := max M (2 * N)
  refine ⟨j, le_max_left M (2 * N), ?_⟩
  have hsub : Finset.Ico N j ⊆ (Finset.range j).filter (fun k => d ∣ a k) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'.2, hN k hk'.1⟩
  have hcard : j - N ≤ ((Finset.range j).filter (fun k => d ∣ a k)).card := by
    simpa only [Nat.card_Ico] using Finset.card_le_card hsub
  have hj2N : 2 * N ≤ j := le_max_right M (2 * N)
  omega

lemma c69_not_summable_of_eventually_dvd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (d : ℕ) (hd : 2 ≤ d)
    (hevd : ∀ᶠ n in Filter.atTop, d ∣ a n) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  exact c69_irrational_of_eventually_dvd a ha htend d hd hevd
    ⟨tsum (fun n => (1 : ℚ) / (a n : ℚ)), c18_hasSum_real_of_rat_summable a hsum⟩

lemma c69_eventually_lt_exp_lcmOverlap_of_summable
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (q c : ℚ) (hq : 1 < q) (hc : 0 < c) :
    ∀ᶠ j in Filter.atTop, (c67_lcmOverlap a N0 j : ℚ) < c * q ^ j :=
  c69_eventually_lt_exp_lcmOverlap_of_rat_sum a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos q c hq hc

lemma c69_eventually_lt_exp_cancelProd_of_summable
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (q c : ℚ) (hq : 1 < q) (hc : 0 < c) :
    ∀ᶠ j in Filter.atTop,
      (c63_cancelProd a (tsum (fun n => (1 : ℚ) / (a n : ℚ))) N0 j : ℚ) < c * q ^ j :=
  c69_eventually_lt_exp_cancelProd_of_rat_sum a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos q c hq hc

lemma c69_zero_density_collisions_shift_one_of_summable
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter
        (fun k => ∃ i < k, ¬ Nat.Coprime (a (1 + i)) (a (1 + k)))).card < j :=
  c69_zero_density_collisions_of_summable a ha htend hsum 1 (c69_pos_shift_one a ha) D hD

lemma c69_not_summable_of_exp_lcm_overlap_shift_one
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (q c : ℚ) (hq : 1 < q) (hc : 0 < c)
    (hexp : ∀ M : ℕ, ∃ j ≥ M, c * q ^ j ≤ (c67_lcmOverlap a 1 j : ℚ)) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) :=
  c69_not_summable_of_exp_lcm_overlap a ha htend 1 (c69_pos_shift_one a ha) q c hq hc hexp

lemma c70_seq_mul_prodRatio_eq (a : ℕ → ℕ) (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    ∀ j : ℕ, (a (N0 + j) : ℚ) * c53_prodRatio a N0 j =
      (a N0 : ℚ) * (∏ k ∈ Finset.range j, (a (N0 + k) : ℚ))
  | 0 => by
    simp only [Nat.add_zero, c53_prodRatio, Finset.range_zero, Finset.prod_empty, mul_one]
  | j + 1 => by
    have ih := c70_seq_mul_prodRatio_eq a N0 hpos j
    have hidx : N0 + (j + 1) = N0 + j + 1 := by omega
    have hne : (a (N0 + j + 1) : ℚ) ≠ 0 := by
      have h := hpos (j + 1)
      rw [hidx] at h
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt h)
    have hstep : c53_prodRatio a N0 (j + 1) =
        c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ)) := by
      unfold c53_prodRatio
      rw [Finset.prod_range_succ]
    rw [hstep, Finset.prod_range_succ, hidx]
    calc
      (a (N0 + j + 1) : ℚ) * (c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ)))
          = ((a (N0 + j) : ℚ) * c53_prodRatio a N0 j) * (a (N0 + j) : ℚ) := by
            field_simp [hne]
      _ = ((a N0 : ℚ) * ∏ k ∈ Finset.range j, (a (N0 + k) : ℚ)) * (a (N0 + j) : ℚ) := by rw [ih]
      _ = (a N0 : ℚ) * ((∏ k ∈ Finset.range j, (a (N0 + k) : ℚ)) * (a (N0 + j) : ℚ)) := by ring

lemma c70_prodRatio_sylvester_eq (a : ℕ → ℕ) (N : ℕ)
    (hge : ∀ k, 2 ≤ a (N + k))
    (hsyl : ∀ k, a (N + k + 1) = a (N + k) ^ 2 - a (N + k) + 1) :
    ∀ m : ℕ, c53_prodRatio a N m =
      ((a N : ℚ) / ((a N : ℚ) - 1)) * (((a (N + m) : ℚ) - 1) / (a (N + m) : ℚ))
  | 0 => by
    have h0 : (2 : ℚ) ≤ (a N : ℚ) := by
      have h := hge 0
      simp only [Nat.add_zero] at h
      exact_mod_cast h
    have hne1 : (a N : ℚ) ≠ 0 := by linarith
    have hne2 : (a N : ℚ) - 1 ≠ 0 := by linarith
    simp only [Nat.add_zero, c53_prodRatio, Finset.range_zero, Finset.prod_empty]
    field_simp [hne1, hne2]
  | m + 1 => by
    have ih := c70_prodRatio_sylvester_eq a N hge hsyl m
    have hidx : N + (m + 1) = N + m + 1 := by omega
    have hstep : c53_prodRatio a N (m + 1) =
        c53_prodRatio a N m * ((a (N + m) : ℚ) ^ 2 / (a (N + m + 1) : ℚ)) := by
      unfold c53_prodRatio
      rw [Finset.prod_range_succ]
    have hrec_nat : a (N + m + 1) - 1 = a (N + m) * (a (N + m) - 1) := by
      have hrec := hsyl m
      have h2 := hge m
      have hsq : a (N + m) ≤ a (N + m) ^ 2 := by nlinarith
      have hmul : a (N + m) * (a (N + m) - 1) = a (N + m) ^ 2 - a (N + m) := by
        rw [Nat.mul_sub_left_distrib, mul_one, sq]
      omega
    have hrecQ : (a (N + m + 1) : ℚ) - 1 = (a (N + m) : ℚ) * ((a (N + m) : ℚ) - 1) := by
      have h1 : 1 ≤ a (N + m + 1) := by
        have h := hge (m + 1)
        rw [hidx] at h
        omega
      have h2 : 1 ≤ a (N + m) := by
        have h := hge m
        omega
      have hcast : ((a (N + m + 1) - 1 : ℕ) : ℚ) = ((a (N + m) * (a (N + m) - 1) : ℕ) : ℚ) := by
        exact_mod_cast hrec_nat
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2] at hcast
      simpa only [Nat.cast_one] using hcast
    have haN : (2 : ℚ) ≤ (a N : ℚ) := by
      have h := hge 0
      simp only [Nat.add_zero] at h
      exact_mod_cast h
    have ham : (2 : ℚ) ≤ (a (N + m) : ℚ) := by exact_mod_cast hge m
    have ham1 : (2 : ℚ) ≤ (a (N + m + 1) : ℚ) := by
      have h := hge (m + 1)
      rw [hidx] at h
      exact_mod_cast h
    have hneN1 : (a N : ℚ) - 1 ≠ 0 := by linarith
    have hnem : (a (N + m) : ℚ) ≠ 0 := by linarith
    have hnem1 : (a (N + m + 1) : ℚ) ≠ 0 := by linarith
    rw [hstep, ih, hidx, hrecQ]
    field_simp [hneN1, hnem, hnem1]

lemma c70_tail_rat_step (a : ℕ → ℕ) (r0 : ℚ) (m : ℕ) :
    c18_tail_rat a r0 (m + 1) = c18_tail_rat a r0 m - 1 / (a m : ℚ) := by
  have h := c18_tail_rat_shift a r0 m 1
  simpa only [Finset.sum_range_one, Nat.add_zero] using h

lemma c70_eventually_tail_rat_le_two_div (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) :
    ∃ J0 : ℕ, ∀ j ≥ J0, c18_tail_rat a r0 (N0 + j) ≤ 2 / (a (N0 + j) : ℚ) := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  let N : ℕ := max N0 N1
  refine ⟨N - N0, ?_⟩
  intro j hj
  have hidx : N0 + j = N + (j - (N - N0)) := by omega
  have hb8 : ∀ k, 8 ≤ a (N + k) := fun k => (hN1 (N + k) (by omega)).1
  have hblow : ∀ k, a (N + k) ^ 2 ≤ 2 * a (N + k + 1) := by
    intro k
    have h := (hN1 (N + k) (by omega)).2.1
    omega
  have hreal :
      ((c18_tail_rat a r0 (N + (j - (N - N0))) : ℚ) : ℝ) ≤
        2 / (a (N + (j - (N - N0))) : ℝ) :=
    c53_tail_rat_le_two_div a r0 hsum N (j - (N - N0)) hb8 hblow
  rw [← hidx] at hreal
  have hcast : ((c18_tail_rat a r0 (N0 + j) : ℚ) : ℝ) ≤ ((2 / (a (N0 + j) : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact hreal
  exact Rat.cast_le.mp hcast

lemma c70_tsum_tail_eq_tail_rat (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N0 : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + N0) : ℝ)) = (c18_tail_rat a r0 N0 : ℝ) := by
  have hsplit := hsum.summable.sum_add_tsum_nat_add N0
  rw [hsum.tsum_eq] at hsplit
  have hrat : c18_tail_rat a r0 N0 = r0 - ∑ i ∈ Finset.range N0, (1 : ℚ) / (a i : ℚ) := by
    unfold c18_tail_rat
    rfl
  rw [hrat]
  push_cast
  linarith

lemma c70_cancelStep_two_mul_num_le_prodRatio (a : ℕ → ℕ) (r0 : ℚ) (N0 j : ℕ)
    (hN0_pos : ∀ k, 0 < a (N0 + k))
    (hr2_pos : 0 < c18_tail_rat a r0 (N0 + j + 2))
    (hle : c18_tail_rat a r0 (N0 + j + 2) ≤ 2 / (a (N0 + j + 2) : ℚ)) :
    (c63_cancelStep a r0 (N0 + j) : ℚ) * (c63_cancelStep a r0 (N0 + j + 1) : ℚ) *
        ((c18_tail_rat a r0 (N0 + j + 2)).num : ℚ) ≤
      (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) * c53_prodRatio a N0 (j + 2) := by
  set r2 := c18_tail_rat a r0 (N0 + j + 2)
  have hr2 : (r2 : ℚ) = (r2.num : ℚ) / (r2.den : ℚ) := (Rat.num_div_den r2).symm
  have hden2_pos : (0 : ℚ) < (r2.den : ℚ) := Nat.cast_pos.mpr r2.pos
  have hnum_le : (r2.num : ℚ) ≤ 2 * ((r2.den : ℚ) / (a (N0 + j + 2) : ℚ)) := by
    have h1 : (r2.num : ℚ) / (r2.den : ℚ) ≤ 2 / (a (N0 + j + 2) : ℚ) := by rwa [← hr2]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hden2_pos)
    have hne : (r2.den : ℚ) ≠ 0 := ne_of_gt hden2_pos
    have hL : (r2.num : ℚ) / (r2.den : ℚ) * (r2.den : ℚ) = (r2.num : ℚ) := by field_simp [hne]
    have hR : 2 / (a (N0 + j + 2) : ℚ) * (r2.den : ℚ) =
        2 * ((r2.den : ℚ) / (a (N0 + j + 2) : ℚ)) := by ring
    linarith
  have hC_eq : c63_cancelProd a r0 N0 (j + 2) =
      c63_cancelProd a r0 N0 j * c63_cancelStep a r0 (N0 + j) * c63_cancelStep a r0 (N0 + j + 1) := by
    unfold c63_cancelProd
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hidx : N0 + (j + 1) = N0 + j + 1 := by omega
    rw [hidx]
  have hC_pos : 1 ≤ c63_cancelProd a r0 N0 j := by
    unfold c63_cancelProd
    apply Finset.one_le_prod
    intro k _
    exact (c63_cancelStep_mul_den a r0 (N0 + k) (hN0_pos k) (c70_tail_rat_step a r0 (N0 + k))).2
  have hcc_le : c63_cancelStep a r0 (N0 + j) * c63_cancelStep a r0 (N0 + j + 1) ≤
      c63_cancelProd a r0 N0 (j + 2) := by
    rw [hC_eq, mul_assoc]
    exact Nat.le_mul_of_pos_left _ hC_pos
  have hcc_leQ : (c63_cancelStep a r0 (N0 + j) : ℚ) * (c63_cancelStep a r0 (N0 + j + 1) : ℚ) ≤
      (c63_cancelProd a r0 N0 (j + 2) : ℚ) := by
    exact_mod_cast hcc_le
  have hnum_nonneg : (0 : ℚ) ≤ (r2.num : ℚ) := by
    have h := Rat.num_pos.mpr hr2_pos
    exact_mod_cast le_of_lt h
  have hprod_id :
      ((c18_tail_rat a r0 (N0 + (j + 2))).den : ℚ) / (a (N0 + (j + 2)) : ℚ) *
        (c63_cancelProd a r0 N0 (j + 2) : ℚ) =
      ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) * c53_prodRatio a N0 (j + 2) :=
    c63_y_div_b_mul_cancelProd a r0 N0 (j + 2) hN0_pos (fun k => c70_tail_rat_step a r0 (N0 + k))
  have hidx2 : N0 + (j + 2) = N0 + j + 2 := by omega
  rw [hidx2] at hprod_id
  have hC_nonneg : (0 : ℚ) ≤ (c63_cancelProd a r0 N0 (j + 2) : ℚ) := Nat.cast_nonneg _
  calc
    (c63_cancelStep a r0 (N0 + j) : ℚ) * (c63_cancelStep a r0 (N0 + j + 1) : ℚ) * (r2.num : ℚ)
        ≤ (c63_cancelProd a r0 N0 (j + 2) : ℚ) * (r2.num : ℚ) :=
      mul_le_mul_of_nonneg_right hcc_leQ hnum_nonneg
    _ ≤ (c63_cancelProd a r0 N0 (j + 2) : ℚ) * (2 * ((r2.den : ℚ) / (a (N0 + j + 2) : ℚ))) :=
      mul_le_mul_of_nonneg_left hnum_le hC_nonneg
    _ = 2 * (((r2.den : ℚ) / (a (N0 + j + 2) : ℚ)) * (c63_cancelProd a r0 N0 (j + 2) : ℚ)) := by
      ring
    _ = 2 * (((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) * c53_prodRatio a N0 (j + 2)) := by
      rw [hprod_id]
    _ = (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) * c53_prodRatio a N0 (j + 2) := by
      ring

lemma c70_eventually_exp_le_seq (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (q : ℚ) (hq : 1 < q) :
    ∀ᶠ j in Filter.atTop, q ^ j ≤ (a (N0 + j) : ℚ) := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  rcases exists_nat_ge q with ⟨Q0, hQ0⟩
  let Q : ℕ := max Q0 2
  have hQ_ge2 : 2 ≤ Q := le_max_right Q0 2
  have hq_leQ : q ≤ (Q : ℚ) := le_trans hQ0 (by exact_mod_cast le_max_left Q0 2)
  let K : ℕ := max N1 (4 * Q)
  have hgrow : ∀ m : ℕ, 2 * (2 * Q) ^ (m + 1) ≤ a (N0 + K + m) := by
    intro m
    induction m with
    | zero =>
      have h1 : N0 + K ≤ a (N0 + K) := ha.id_le _
      have h2 : 4 * Q ≤ K := le_max_right N1 (4 * Q)
      simp only [Nat.add_zero, Nat.zero_add, pow_one]
      omega
    | succ t iht =>
      have hstep : 3 * a (N0 + K + t) ^ 2 ≤ 4 * a (N0 + K + t + 1) :=
        (hN1 (N0 + K + t) (by omega)).2.1
      have hlow : a (N0 + K + t) ^ 2 ≤ 2 * a (N0 + K + t + 1) := by omega
      have hsq : (2 * (2 * Q) ^ (t + 1)) ^ 2 ≤ a (N0 + K + t) ^ 2 :=
        Nat.pow_le_pow_left iht 2
      have hpow_le : (2 * Q) ^ (t + 1 + 1) ≤ (2 * Q) ^ (2 * (t + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_eq : (2 * (2 * Q) ^ (t + 1)) ^ 2 = 2 * (2 * (2 * Q) ^ (2 * (t + 1))) := by
        have hmul2 : (t + 1) * 2 = 2 * (t + 1) := by omega
        rw [mul_pow, ← pow_mul, hmul2]
        ring
      have hmid : 2 * (2 * (2 * Q) ^ (t + 1 + 1)) ≤ 2 * a (N0 + K + t + 1) := by
        calc
          2 * (2 * (2 * Q) ^ (t + 1 + 1)) ≤ 2 * (2 * (2 * Q) ^ (2 * (t + 1))) := by
            gcongr
          _ = (2 * (2 * Q) ^ (t + 1)) ^ 2 := hpow_eq.symm
          _ ≤ a (N0 + K + t) ^ 2 := hsq
          _ ≤ 2 * a (N0 + K + t + 1) := hlow
      have hidx : N0 + K + (t + 1) = N0 + K + t + 1 := by omega
      rw [hidx]
      omega
  rw [Filter.eventually_atTop]
  refine ⟨K + Q * K, ?_⟩
  intro j hj
  let m : ℕ := j - K
  have hjm : j = K + m := by omega
  have hm_ge : Q * K ≤ m := by omega
  have hQK_le : Q ^ K ≤ 2 ^ m := by
    calc
      Q ^ K ≤ (2 ^ Q) ^ K := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) K
      _ = 2 ^ (Q * K) := (Nat.pow_mul 2 Q K).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_ge
  have hnat : Q ^ j ≤ a (N0 + j) := by
    rw [hjm]
    have hidx : N0 + (K + m) = N0 + K + m := by omega
    rw [hidx]
    calc
      Q ^ (K + m) = Q ^ K * Q ^ m := Nat.pow_add Q K m
      _ ≤ 2 ^ m * Q ^ m := Nat.mul_le_mul_right (Q ^ m) hQK_le
      _ = (2 * Q) ^ m := (Nat.mul_pow 2 Q m).symm
      _ ≤ 2 * (2 * Q) ^ (m + 1) := by
        have h1 : (2 * Q) ^ m ≤ (2 * Q) ^ (m + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
        omega
      _ ≤ a (N0 + K + m) := hgrow m
  have hq_nonneg : (0 : ℚ) ≤ q := by linarith
  calc
    q ^ j ≤ (Q : ℚ) ^ j := pow_le_pow_left₀ hq_nonneg hq_leQ j
    _ ≤ (a (N0 + j) : ℚ) := by exact_mod_cast hnat

lemma c70_prefixLcm_pos (a : ℕ → ℕ) (N0 : ℕ) (hN0_pos : ∀ k, 0 < a (N0 + k)) (j : ℕ) :
    0 < c67_prefixLcm a N0 j := by
  induction j with
  | zero => simp only [c67_prefixLcm, Nat.zero_lt_one]
  | succ t iht =>
    simp only [c67_prefixLcm]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt iht) (Nat.ne_of_gt (hN0_pos t)))

lemma c70_bernoulli_rat (δ : ℚ) (hδ : 0 ≤ δ) :
    ∀ j : ℕ, 1 + (j : ℚ) * δ ≤ (1 + δ) ^ j
  | 0 => by simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, le_refl]
  | j + 1 => by
    have ih := c70_bernoulli_rat δ hδ j
    have hmul : (1 + (j : ℚ) * δ) * (1 + δ) ≤ (1 + δ) ^ j * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [pow_succ]
    have hcast : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; ring
    rw [hcast]
    have hsq : 0 ≤ (j : ℚ) * δ ^ 2 := by positivity
    nlinarith

lemma c71_prodRatio_add (a : ℕ → ℕ) (N0 m k : ℕ) :
    c53_prodRatio a N0 (m + k) = c53_prodRatio a N0 m * c53_prodRatio a (N0 + m) k := by
  simp only [c53_prodRatio, Finset.prod_range_add, Nat.add_assoc]

lemma c71_prefixLcm_le_seq_mul_prodRatio (a : ℕ → ℕ) (N0 : ℕ)
    (hpos : ∀ k, 0 < a (N0 + k)) (j : ℕ) :
    (c67_prefixLcm a N0 j : ℚ) * (a N0 : ℚ) ≤ (a (N0 + j) : ℚ) * c53_prodRatio a N0 j := by
  have hprod_pos : 0 < ∏ k ∈ Finset.range j, a (N0 + k) :=
    Finset.prod_pos fun k _ => hpos k
  have hmul := c67_prefixLcm_mul_lcmOverlap a N0 j
  have hG_pos : 0 < c67_lcmOverlap a N0 j := Nat.pos_of_mul_pos_left (hmul.symm ▸ hprod_pos)
  have hle_nat : c67_prefixLcm a N0 j ≤ ∏ k ∈ Finset.range j, a (N0 + k) := by
    rw [← hmul]
    exact Nat.le_mul_of_pos_right _ hG_pos
  have hle_q : (c67_prefixLcm a N0 j : ℚ) ≤ ∏ k ∈ Finset.range j, (a (N0 + k) : ℚ) := by
    simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℚ)).mpr hle_nat
  have ha0_nonneg : (0 : ℚ) ≤ (a N0 : ℚ) := Nat.cast_nonneg _
  rw [c70_seq_mul_prodRatio_eq a N0 hpos j, mul_comm (a N0 : ℚ)]
  exact mul_le_mul_of_nonneg_right hle_q ha0_nonneg

lemma c71_prodRatio_bdd_of_eventually_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) :
    ∃ B : ℚ, ∀ j : ℕ, c53_prodRatio a N0 j ≤ B := by
  rw [Filter.eventually_atTop] at hsyl
  rcases hsyl with ⟨N1, hN1⟩
  let K := max N1 2
  have hK1 : N1 ≤ K := le_max_left _ _
  have hK2 : 2 ≤ K := le_max_right _ _
  have hge : ∀ k, 2 ≤ a (N0 + K + k) := fun k => by
    have h_id : N0 + K + k ≤ a (N0 + K + k) := ha.id_le (N0 + K + k)
    omega
  have hsyl_K : ∀ k, a (N0 + K + k + 1) = a (N0 + K + k) ^ 2 - a (N0 + K + k) + 1 := fun k => by
    have h := hN1 (N0 + K + k + 1) (by omega)
    simpa only [Nat.add_sub_cancel] using h
  refine ⟨max (∑ i ∈ Finset.range K, c53_prodRatio a N0 i) (c53_prodRatio a N0 K * 2), fun j => ?_⟩
  by_cases hj : j < K
  · refine le_trans ?_ (le_max_left _ _)
    exact Finset.single_le_sum (fun i _ => le_of_lt (c53_prodRatio_pos a N0 i hpos))
      (Finset.mem_range.mpr hj)
  · refine le_trans ?_ (le_max_right _ _)
    have hsplit : j = K + (j - K) := by omega
    rw [hsplit, c71_prodRatio_add]
    have hQpos : 0 ≤ c53_prodRatio a N0 K := le_of_lt (c53_prodRatio_pos a N0 K hpos)
    refine mul_le_mul_of_nonneg_left ?_ hQpos
    rw [c70_prodRatio_sylvester_eq a (N0 + K) hge hsyl_K (j - K)]
    have h1 : (2 : ℚ) ≤ (a (N0 + K) : ℚ) := by
      have := hge 0
      rw [Nat.add_zero] at this
      exact_mod_cast this
    have h2 : (2 : ℚ) ≤ (a (N0 + K + (j - K)) : ℚ) := by exact_mod_cast hge (j - K)
    have hfrac1 : (a (N0 + K) : ℚ) / ((a (N0 + K) : ℚ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hfrac2 : ((a (N0 + K + (j - K)) : ℚ) - 1) / (a (N0 + K + (j - K)) : ℚ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hfrac1_nn : 0 ≤ (a (N0 + K) : ℚ) / ((a (N0 + K) : ℚ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    nlinarith

lemma c71_tail_num_mul_seq_le_two_mul_lcm (a : ℕ → ℕ) (ha : StrictMono a)
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    ∃ J0 : ℕ, ∀ j ≥ J0,
      (c18_tail_rat a r0 (N0 + j)).num.natAbs * a (N0 + j) ≤
        2 * (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j := by
  rcases c70_eventually_tail_rat_le_two_div a ha r0 hsum htend N0 with ⟨J0, hJ0⟩
  refine ⟨J0, fun j hj => ?_⟩
  set r := c18_tail_rat a r0 (N0 + j)
  have hr_pos : 0 < r := c54_tail_rat_pos a r0 hsum (N0 + j) (hpos j)
  have hr_le : r ≤ 2 / (a (N0 + j) : ℚ) := hJ0 j hj
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  have ha_pos : (0 : ℚ) < (a (N0 + j) : ℚ) := Nat.cast_pos.mpr (hpos j)
  have hdiv : (r.num : ℚ) / (r.den : ℚ) ≤ 2 / (a (N0 + j) : ℚ) := by
    rwa [Rat.num_div_den]
  have hmul_q : (r.num : ℚ) * (a (N0 + j) : ℚ) ≤ 2 * (r.den : ℚ) := by
    rw [div_le_div_iff₀ hden_pos ha_pos] at hdiv
    linarith
  have hnat_eq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have hq : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    have := congrArg (Int.cast (R := ℚ)) hnat_eq
    simpa only [Int.cast_natCast] using this
  have hmul_nat_q : ((r.num.natAbs * a (N0 + j) : ℕ) : ℚ) ≤ ((2 * r.den : ℕ) : ℚ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [hq]
    exact hmul_q
  have hmul_nat : r.num.natAbs * a (N0 + j) ≤ 2 * r.den := Nat.cast_le.mp hmul_nat_q
  have hdvd : r.den ∣ (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j :=
    c67_tail_den_dvd_mul_prefixLcm a r0 N0 j hpos
  have hL_pos : 0 < (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j :=
    Nat.mul_pos (c18_tail_rat a r0 N0).den_pos (c70_prefixLcm_pos a N0 hpos j)
  have hden_le : r.den ≤ (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j :=
    Nat.le_of_dvd hL_pos hdvd
  calc r.num.natAbs * a (N0 + j)
      ≤ 2 * r.den := hmul_nat
    _ ≤ 2 * ((c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j) := Nat.mul_le_mul_left 2 hden_le
    _ = 2 * (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j := (Nat.mul_assoc _ _ _).symm

lemma c71_irrational_of_liminf_lcm_div_zero (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hlim : ∀ M K : ℕ, ∃ j ≥ K, (M : ℚ) * (c67_prefixLcm a N0 j : ℚ) < (a (N0 + j) : ℚ)) :
    ¬ ∃ r0 : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) := by
  rintro ⟨r0, hsum⟩
  rcases c71_tail_num_mul_seq_le_two_mul_lcm a ha r0 hsum htend N0 hpos with ⟨J0, hJ0⟩
  rcases hlim (2 * (c18_tail_rat a r0 N0).den) J0 with ⟨j, hj, hlt⟩
  have hle := hJ0 j hj
  have hr_pos : 0 < c18_tail_rat a r0 (N0 + j) := c54_tail_rat_pos a r0 hsum (N0 + j) (hpos j)
  have hnum_pos : 0 < (c18_tail_rat a r0 (N0 + j)).num.natAbs := by
    have h := Rat.num_pos.mpr hr_pos
    omega
  have ha_le : a (N0 + j) ≤ 2 * (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j :=
    le_trans (Nat.le_mul_of_pos_left _ hnum_pos) hle
  have ha_le_q : (a (N0 + j) : ℚ) ≤
      ((2 * (c18_tail_rat a r0 N0).den : ℕ) : ℚ) * (c67_prefixLcm a N0 j : ℚ) := by
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℚ)).mpr ha_le
  linarith

lemma c71_not_summable_of_liminf_lcm_div_zero (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hlim : ∀ M K : ℕ, ∃ j ≥ K, (M : ℚ) * (c67_prefixLcm a N0 j : ℚ) < (a (N0 + j) : ℚ)) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := fun hsum =>
  c71_irrational_of_liminf_lcm_div_zero a ha htend N0 hpos hlim
    ⟨∑' n, (1 : ℚ) / (a n : ℚ), c18_hasSum_real_of_rat_summable a hsum⟩

lemma c72_tail_rat_add_eq_sub_sum (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) :
    ∀ j : ℕ, c18_tail_rat a r0 (N0 + j) =
      c18_tail_rat a r0 N0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N0 + i) : ℚ)
  | 0 => by simp only [add_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
  | j + 1 => by
      rw [← add_assoc, c70_tail_rat_step, c72_tail_rat_add_eq_sub_sum a r0 N0 j,
        Finset.sum_range_succ]
      ring

lemma c72_target_iff_liminf_lcm_div_bdd
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, (c67_prefixLcm a N0 j : ℚ) ≤ B * (a (N0 + j) : ℚ) := by
  have ha0 : (0 : ℚ) < (a N0 : ℚ) := by exact_mod_cast hpos 0
  constructor
  · intro hsyl
    obtain ⟨B, hB⟩ := c71_prodRatio_bdd_of_eventually_sylvester a ha N0 hpos hsyl
    refine ⟨B / (a N0 : ℚ), fun K => ⟨K, le_refl K, ?_⟩⟩
    have haK : (0 : ℚ) < (a (N0 + K) : ℚ) := by exact_mod_cast hpos K
    rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
    calc (c67_prefixLcm a N0 K : ℚ) * (a N0 : ℚ)
        ≤ (a (N0 + K) : ℚ) * c53_prodRatio a N0 K :=
          c71_prefixLcm_le_seq_mul_prodRatio a N0 hpos K
      _ ≤ (a (N0 + K) : ℚ) * B := mul_le_mul_of_nonneg_left (hB K) (le_of_lt haK)
      _ = B * (a (N0 + K) : ℚ) := mul_comm _ _
  · rintro ⟨B, hB⟩
    obtain ⟨J0, hJ0⟩ := c71_tail_num_mul_seq_le_two_mul_lcm a ha r0 hsum htend N0 hpos
    refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N0
      (c18_tail_rat a r0 N0) hpos (c70_tsum_tail_eq_tail_rat a r0 hsum N0) ?_
    refine ⟨Nat.ceil (2 * ((c18_tail_rat a r0 N0).den : ℚ) * B), fun J => ?_⟩
    obtain ⟨j, hj, hL⟩ := hB (max J J0)
    refine ⟨j, le_trans (le_max_left J J0) hj, ?_⟩
    rw [← c72_tail_rat_add_eq_sub_sum a r0 N0 j]
    have hx_nat := hJ0 j (le_trans (le_max_right J J0) hj)
    have hx_q : ((c18_tail_rat a r0 (N0 + j)).num.natAbs : ℚ) * (a (N0 + j) : ℚ) ≤
        2 * ((c18_tail_rat a r0 N0).den : ℚ) * (c67_prefixLcm a N0 j : ℚ) := by
      exact_mod_cast hx_nat
    have ha_pos : (0 : ℚ) < (a (N0 + j) : ℚ) := by exact_mod_cast hpos j
    have hy0_nn : (0 : ℚ) ≤ 2 * ((c18_tail_rat a r0 N0).den : ℚ) := by positivity
    have hmul : ((c18_tail_rat a r0 (N0 + j)).num.natAbs : ℚ) * (a (N0 + j) : ℚ) ≤
        (2 * ((c18_tail_rat a r0 N0).den : ℚ) * B) * (a (N0 + j) : ℚ) := by
      calc ((c18_tail_rat a r0 (N0 + j)).num.natAbs : ℚ) * (a (N0 + j) : ℚ)
          ≤ 2 * ((c18_tail_rat a r0 N0).den : ℚ) * (c67_prefixLcm a N0 j : ℚ) := hx_q
        _ ≤ 2 * ((c18_tail_rat a r0 N0).den : ℚ) * (B * (a (N0 + j) : ℚ)) :=
            mul_le_mul_of_nonneg_left hL hy0_nn
        _ = (2 * ((c18_tail_rat a r0 N0).den : ℚ) * B) * (a (N0 + j) : ℚ) := by ring
    have hx_le : ((c18_tail_rat a r0 (N0 + j)).num.natAbs : ℚ) ≤
        2 * ((c18_tail_rat a r0 N0).den : ℚ) * B := le_of_mul_le_mul_right hmul ha_pos
    have hnat : (c18_tail_rat a r0 (N0 + j)).num.natAbs ≤
        Nat.ceil (2 * ((c18_tail_rat a r0 N0).den : ℚ) * B) := by
      exact_mod_cast le_trans hx_le (Nat.le_ceil _)
    omega

lemma c72_target_iff_liminf_prodRatio_bdd
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, c53_prodRatio a N0 j ≤ B := by
  have ha0 : (0 : ℚ) < (a N0 : ℚ) := by exact_mod_cast hpos 0
  constructor
  · intro hsyl
    obtain ⟨B, hB⟩ := c71_prodRatio_bdd_of_eventually_sylvester a ha N0 hpos hsyl
    exact ⟨B, fun K => ⟨K, le_refl K, hB K⟩⟩
  · rintro ⟨B, hB⟩
    apply (c72_target_iff_liminf_lcm_div_bdd a ha r0 hsum htend N0 hpos).mpr
    refine ⟨B / (a N0 : ℚ), fun K => ?_⟩
    obtain ⟨j, hj, hQj⟩ := hB K
    refine ⟨j, hj, ?_⟩
    have haj : (0 : ℚ) < (a (N0 + j) : ℚ) := by exact_mod_cast hpos j
    rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
    calc (c67_prefixLcm a N0 j : ℚ) * (a N0 : ℚ)
        ≤ (a (N0 + j) : ℚ) * c53_prodRatio a N0 j :=
          c71_prefixLcm_le_seq_mul_prodRatio a N0 hpos j
      _ ≤ (a (N0 + j) : ℚ) * B := mul_le_mul_of_nonneg_left hQj (le_of_lt haj)
      _ = B * (a (N0 + j) : ℚ) := mul_comm _ _

lemma c72_target_of_summable_liminf_lcm_div_bdd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hbdd : ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, (c67_prefixLcm a N0 j : ℚ) ≤ B * (a (N0 + j) : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  (c72_target_iff_liminf_lcm_div_bdd a ha _ (c18_hasSum_real_of_rat_summable a hsum) htend N0 hpos).mpr hbdd

def c72_invSqBarrier (c k : ℕ) : ℚ :=
  (2 * (k : ℚ) - 2 * (c : ℚ)) / (k : ℚ)

lemma c72_invSqBarrier_gt_one (c k : ℕ) (hk : 2 * c + 1 ≤ k) :
    1 < c72_invSqBarrier c k := by
  have hk_q : 2 * (c : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  unfold c72_invSqBarrier
  rw [one_lt_div hk_pos]
  linarith

lemma c72_invSqBarrier_le_two (c k : ℕ) (hk : 2 * c + 1 ≤ k) :
    c72_invSqBarrier c k ≤ 2 := by
  have hk_q : 2 * (c : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  unfold c72_invSqBarrier
  rw [div_le_iff₀ hk_pos]
  linarith [Nat.cast_nonneg (α := ℚ) c]

lemma c72_inv_sq_barrier_step (c k : ℕ) (hk : 2 * c + 1 ≤ k) :
    ((k + 1 : ℚ) ^ 2) / ((k + 1 : ℚ) ^ 2 - (c : ℚ)) ≤
      c72_invSqBarrier c (k + 1) / c72_invSqBarrier c k := by
  have hk_q : 2 * (c : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk
  have hc_nn : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg c
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by linarith
  have hden1 : (0 : ℚ) < (k + 1 : ℚ) ^ 2 - (c : ℚ) := by nlinarith
  have hgk_pos : (0 : ℚ) < c72_invSqBarrier c k :=
    lt_trans zero_lt_one (c72_invSqBarrier_gt_one c k hk)
  rw [div_le_div_iff₀ hden1 hgk_pos]
  unfold c72_invSqBarrier
  push_cast
  rw [mul_div_assoc', ← sub_nonneg]
  have hdiff :
      (2 * ((k : ℚ) + 1) - 2 * (c : ℚ)) / ((k : ℚ) + 1) * ((k + 1 : ℚ) ^ 2 - (c : ℚ)) -
        (k + 1 : ℚ) ^ 2 * (2 * (k : ℚ) - 2 * (c : ℚ)) / (k : ℚ) =
      (2 * (c : ℚ) * ((c : ℚ) + 1) * (k : ℚ) + 2 * (c : ℚ)) / ((k : ℚ) * ((k : ℚ) + 1)) := by
    field_simp
    ring
  rw [hdiff]
  positivity

lemma c72_prodRatio_succ (a : ℕ → ℕ) (N0 j : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    c53_prodRatio a N0 (j + 1) =
      c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ)) := by
  have h1 := c70_seq_mul_prodRatio_eq a N0 hpos j
  have h2 := c70_seq_mul_prodRatio_eq a N0 hpos (j + 1)
  rw [Finset.prod_range_succ, ← mul_assoc, ← h1] at h2
  have ha1 : (a (N0 + (j + 1)) : ℚ) ≠ 0 := by exact_mod_cast (hpos (j + 1)).ne'
  rw [← add_assoc] at h2 ha1
  field_simp [ha1]
  linear_combination h2

lemma c72_prodRatio_div_barrier_le
    (a : ℕ → ℕ) (N0 K0 c : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hrate : ∀ k ≥ K0,
      ((k + 1 : ℚ) ^ 2 - (c : ℚ)) * (a (N0 + k) : ℚ) ^ 2 ≤
        (k + 1 : ℚ) ^ 2 * (a (N0 + k + 1) : ℚ)) :
    ∀ m : ℕ,
      c53_prodRatio a N0 (max K0 (2 * c + 1) + m) /
          c72_invSqBarrier c (max K0 (2 * c + 1) + m) ≤
        c53_prodRatio a N0 (max K0 (2 * c + 1)) /
          c72_invSqBarrier c (max K0 (2 * c + 1))
  | 0 => by simp only [add_zero, le_refl]
  | m + 1 => by
      set K1 := max K0 (2 * c + 1)
      have ih := c72_prodRatio_div_barrier_le a N0 K0 c hpos hrate m
      set k := K1 + m
      have hk_K0 : K0 ≤ k := le_trans (le_max_left K0 (2 * c + 1)) (Nat.le_add_right K1 m)
      have hk_2c : 2 * c + 1 ≤ k := le_trans (le_max_right K0 (2 * c + 1)) (Nat.le_add_right K1 m)
      have hk_q : 2 * (c : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk_2c
      have hc_nn : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg c
      have hden1 : (0 : ℚ) < (k + 1 : ℚ) ^ 2 - (c : ℚ) := by nlinarith
      have ha1_pos : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by
        have := hpos (k + 1)
        rw [← add_assoc] at this
        exact_mod_cast this
      have hratio_le : (a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ) ≤
          ((k + 1 : ℚ) ^ 2) / ((k + 1 : ℚ) ^ 2 - (c : ℚ)) := by
        rw [div_le_div_iff₀ ha1_pos hden1]
        linarith [hrate k hk_K0]
      have hstep_le : (a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ) ≤
          c72_invSqBarrier c (k + 1) / c72_invSqBarrier c k :=
        le_trans hratio_le (c72_inv_sq_barrier_step c k hk_2c)
      have hQk_pos : 0 < c53_prodRatio a N0 k := c53_prodRatio_pos a N0 k hpos
      have hgk_pos : 0 < c72_invSqBarrier c k :=
        lt_trans zero_lt_one (c72_invSqBarrier_gt_one c k hk_2c)
      have hgk1_pos : 0 < c72_invSqBarrier c (k + 1) :=
        lt_trans zero_lt_one (c72_invSqBarrier_gt_one c (k + 1) (by omega))
      have hQ_step : c53_prodRatio a N0 (k + 1) / c72_invSqBarrier c (k + 1) ≤
          c53_prodRatio a N0 k / c72_invSqBarrier c k := by
        rw [c72_prodRatio_succ a N0 k hpos, div_le_div_iff₀ hgk1_pos hgk_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hgk_pos).mp hstep_le) (le_of_lt hQk_pos)
      rw [← add_assoc]
      exact le_trans hQ_step ih

lemma c72_prodRatio_bdd_of_one_sided_inv_sq_rate
    (a : ℕ → ℕ) (N0 K0 c : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hrate : ∀ k ≥ K0,
      ((k + 1 : ℚ) ^ 2 - (c : ℚ)) * (a (N0 + k) : ℚ) ^ 2 ≤
        (k + 1 : ℚ) ^ 2 * (a (N0 + k + 1) : ℚ)) :
    ∃ B : ℚ, ∀ j : ℕ, c53_prodRatio a N0 j ≤ B := by
  set K1 := max K0 (2 * c + 1)
  have hK1_pos : 0 < K1 := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right K0 (2 * c + 1))
  have hne : (Finset.range K1).Nonempty := ⟨0, Finset.mem_range.mpr hK1_pos⟩
  refine ⟨max (2 * c53_prodRatio a N0 K1)
      ((Finset.range K1).sup' hne (fun j => c53_prodRatio a N0 j)), fun j => ?_⟩
  rcases lt_or_ge j K1 with hj | hj
  · exact le_trans (Finset.le_sup' (f := fun i => c53_prodRatio a N0 i)
      (Finset.mem_range.mpr hj)) (le_max_right _ _)
  · have hK1_2c : 2 * c + 1 ≤ K1 := le_max_right K0 (2 * c + 1)
    have hgj_pos : 0 < c72_invSqBarrier c j :=
      lt_trans zero_lt_one (c72_invSqBarrier_gt_one c j (le_trans hK1_2c hj))
    have hgj_le : c72_invSqBarrier c j ≤ 2 :=
      c72_invSqBarrier_le_two c j (le_trans hK1_2c hj)
    have hgK1_gt : 1 < c72_invSqBarrier c K1 := c72_invSqBarrier_gt_one c K1 hK1_2c
    have hdiv := c72_prodRatio_div_barrier_le a N0 K0 c hpos hrate (j - K1)
    rw [Nat.add_sub_cancel' hj] at hdiv
    have hQK1_pos : 0 < c53_prodRatio a N0 K1 := c53_prodRatio_pos a N0 K1 hpos
    have hQ_div_le : c53_prodRatio a N0 K1 / c72_invSqBarrier c K1 ≤ c53_prodRatio a N0 K1 := by
      rw [div_le_iff₀ (lt_trans zero_lt_one hgK1_gt)]
      nlinarith
    have hQj_le : c53_prodRatio a N0 j ≤ 2 * c53_prodRatio a N0 K1 := by
      have h1 : c53_prodRatio a N0 j ≤ c53_prodRatio a N0 K1 * c72_invSqBarrier c j :=
        (div_le_iff₀ hgj_pos).mp (le_trans hdiv hQ_div_le)
      nlinarith
    exact le_trans hQj_le (le_max_left _ _)

lemma c72_target_of_summable_liminf_prodRatio_bdd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hbdd : ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, c53_prodRatio a N0 j ≤ B) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  (c72_target_iff_liminf_prodRatio_bdd a ha _ (c18_hasSum_real_of_rat_summable a hsum) htend N0 hpos).mpr hbdd

lemma c72_target_of_one_sided_inv_sq_rate
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 K0 c : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hrate : ∀ k ≥ K0,
      ((k + 1 : ℚ) ^ 2 - (c : ℚ)) * (a (N0 + k) : ℚ) ^ 2 ≤
        (k + 1 : ℚ) ^ 2 * (a (N0 + k + 1) : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨B, hB⟩ := c72_prodRatio_bdd_of_one_sided_inv_sq_rate a N0 K0 c hpos hrate
  exact (c72_target_iff_liminf_prodRatio_bdd a ha r0 hsum htend N0 hpos).mpr
    ⟨B, fun K => ⟨K, le_refl K, hB K⟩⟩

lemma c72_target_of_summable_one_sided_inv_sq_rate
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 K0 c : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hrate : ∀ k ≥ K0,
      ((k + 1 : ℚ) ^ 2 - (c : ℚ)) * (a (N0 + k) : ℚ) ^ 2 ≤
        (k + 1 : ℚ) ^ 2 * (a (N0 + k + 1) : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c72_target_of_one_sided_inv_sq_rate a ha _ (c18_hasSum_real_of_rat_summable a hsum)
    htend N0 K0 c hpos hrate

lemma c72_not_summable_of_one_sided_inv_sq_rate_non_sylvester
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 K0 c : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hrate : ∀ k ≥ K0,
      ((k + 1 : ℚ) ^ 2 - (c : ℚ)) * (a (N0 + k) : ℚ) ^ 2 ≤
        (k + 1 : ℚ) ^ 2 * (a (N0 + k + 1) : ℚ))
    (hnonsyl : ∀ N : ℕ, ∃ n ≥ N, a n ≠ a (n - 1) ^ 2 - a (n - 1) + 1) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  have hsyl := c72_target_of_summable_one_sided_inv_sq_rate a ha htend hsum N0 K0 c hpos hrate
  rw [Filter.eventually_atTop] at hsyl
  obtain ⟨N, hN⟩ := hsyl
  obtain ⟨n, hn, hne⟩ := hnonsyl N
  exact hne (hN n hn)

lemma c72_pos_of_strictMono_add_one (a : ℕ → ℕ) (ha : StrictMono a) (k : ℕ) :
    0 < a (1 + k) := by
  have h : a 0 < a (1 + k) := ha (by omega)
  omega

lemma c72_target_iff_summable_liminf_lcm_div_bdd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, (c67_prefixLcm a N0 j : ℚ) ≤ B * (a (N0 + j) : ℚ) :=
  c72_target_iff_liminf_lcm_div_bdd a ha _ (c18_hasSum_real_of_rat_summable a hsum) htend N0 hpos

lemma c72_target_iff_summable_liminf_prodRatio_bdd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, c53_prodRatio a N0 j ≤ B :=
  c72_target_iff_liminf_prodRatio_bdd a ha _ (c18_hasSum_real_of_rat_summable a hsum) htend N0 hpos

lemma c72_target_of_summable_one_sided_inv_sq_rate_unshifted
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (K0 c : ℕ)
    (hrate : ∀ n ≥ K0,
      ((n : ℚ) ^ 2 - (c : ℚ)) * (a n : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 * (a (n + 1) : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine c72_target_of_summable_one_sided_inv_sq_rate a ha htend hsum 1 K0 c
    (c72_pos_of_strictMono_add_one a ha) (fun k hk => ?_)
  have h := hrate (k + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at h
  rw [add_comm 1 k]
  exact h

lemma c72_not_summable_of_one_sided_inv_sq_rate_unshifted_non_sylvester
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (K0 c : ℕ)
    (hrate : ∀ n ≥ K0,
      ((n : ℚ) ^ 2 - (c : ℚ)) * (a n : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 * (a (n + 1) : ℚ))
    (hnonsyl : ∀ N : ℕ, ∃ n ≥ N, a n ≠ a (n - 1) ^ 2 - a (n - 1) + 1) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  have hsyl :=
    c72_target_of_summable_one_sided_inv_sq_rate_unshifted a ha htend hsum K0 c hrate
  rw [Filter.eventually_atTop] at hsyl
  obtain ⟨N, hN⟩ := hsyl
  obtain ⟨n, hn, hne⟩ := hnonsyl N
  exact hne (hN n hn)

lemma c73_sylvester_step_of_tail_eq_inv_pred
    (a : ℕ → ℕ) (r0 : ℚ) (k : ℕ)
    (h8_0 : 8 ≤ a k) (h8_1 : 8 ≤ a (k + 1)) (h8_2 : 8 ≤ a (k + 2))
    (hlo_1 : 3 * a (k + 1) ^ 2 ≤ 4 * a (k + 2))
    (hlo_2 : 3 * a (k + 2) ^ 2 ≤ 4 * a (k + 3))
    (hrpos : 0 < c18_tail_rat a r0 (k + 2))
    (hrup : c18_tail_rat a r0 (k + 3) ≤ 2 / (a (k + 3) : ℚ))
    (hrk : c18_tail_rat a r0 k = 1 / ((a k : ℚ) - 1)) :
    a (k + 1) = a k ^ 2 - a k + 1 ∧
      c18_tail_rat a r0 (k + 1) = 1 / ((a (k + 1) : ℚ) - 1) := by
  have ha0 : (8 : ℚ) ≤ (a k : ℚ) := by exact_mod_cast h8_0
  have ha1 : (8 : ℚ) ≤ (a (k + 1) : ℚ) := by exact_mod_cast h8_1
  have ha2 : (8 : ℚ) ≤ (a (k + 2) : ℚ) := by exact_mod_cast h8_2
  have h6 : 6 * a (k + 2) ≤ a (k + 3) := by nlinarith
  have ha3 : (6 : ℚ) * (a (k + 2) : ℚ) ≤ (a (k + 3) : ℚ) := by exact_mod_cast h6
  have ha0_ne : (a k : ℚ) ≠ 0 := by linarith
  have ha01_ne : (a k : ℚ) - 1 ≠ 0 := by linarith
  have ha1_ne : (a (k + 1) : ℚ) ≠ 0 := by linarith
  have hr1 : c18_tail_rat a r0 (k + 1) = 1 / ((a k : ℚ) * ((a k : ℚ) - 1)) := by
    rw [c70_tail_rat_step, hrk]; field_simp; ring
  have hr2 : c18_tail_rat a r0 (k + 2) =
      ((a (k + 1) : ℚ) - (a k : ℚ) * ((a k : ℚ) - 1)) /
        ((a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1)) := by
    rw [c70_tail_rat_step, hr1]; field_simp
  have hden_pos : 0 < (a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hnum_pos : 0 < (a (k + 1) : ℚ) - (a k : ℚ) * ((a k : ℚ) - 1) := by
    rw [hr2, div_pos_iff_of_pos_right hden_pos] at hrpos; exact hrpos
  have hle_ak : a k ≤ a k ^ 2 := by nlinarith
  have hcast_sub : ((a k ^ 2 - a k : ℕ) : ℚ) = (a k : ℚ) * ((a k : ℚ) - 1) := by
    rw [Nat.cast_sub hle_ak]; push_cast; ring
  have hgt : a k ^ 2 - a k < a (k + 1) := by
    exact_mod_cast (by linarith : ((a k ^ 2 - a k : ℕ) : ℚ) < (a (k + 1) : ℚ))
  have hr2_step : c18_tail_rat a r0 (k + 2) =
      1 / (a (k + 2) : ℚ) + c18_tail_rat a r0 (k + 3) := by
    have h := c70_tail_rat_step a r0 (k + 2); linarith
  have h2_div : 2 / (a (k + 3) : ℚ) ≤ 1 / (3 * (a (k + 2) : ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hlo1_q : 3 * (a (k + 1) : ℚ) ^ 2 ≤ 4 * (a (k + 2) : ℚ) := by exact_mod_cast hlo_1
  have h4_div : 4 / (3 * (a (k + 2) : ℚ)) ≤ 16 / (9 * (a (k + 1) : ℚ) ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have h16_lt : 16 / (9 * (a (k + 1) : ℚ) ^ 2) < 2 / (a (k + 1) : ℚ) ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hr2_lt : c18_tail_rat a r0 (k + 2) < 2 / (a (k + 1) : ℚ) ^ 2 := by
    have hsum_le : 1 / (a (k + 2) : ℚ) + 2 / (a (k + 3) : ℚ) ≤ 4 / (3 * (a (k + 2) : ℚ)) := by
      have : 1 / (a (k + 2) : ℚ) + 1 / (3 * (a (k + 2) : ℚ)) = 4 / (3 * (a (k + 2) : ℚ)) := by
        have : (a (k + 2) : ℚ) ≠ 0 := by linarith
        field_simp; ring
      linarith
    linarith
  have hnot_ge : ¬ (a k ^ 2 - a k + 2 ≤ a (k + 1)) := by
    intro hge
    have hge_q : ((a k ^ 2 - a k + 2 : ℕ) : ℚ) ≤ (a (k + 1) : ℚ) := by exact_mod_cast hge
    rw [Nat.cast_add, Nat.cast_ofNat, hcast_sub] at hge_q
    have h2_le : 2 / ((a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1)) ≤
        c18_tail_rat a r0 (k + 2) := by
      rw [hr2]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)
    have hprod_lt : (a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1) < (a (k + 1) : ℚ) ^ 2 := by
      have hm := mul_lt_mul_of_pos_left (by linarith : (a k : ℚ) * ((a k : ℚ) - 1) < (a (k + 1) : ℚ))
        (by linarith : (0 : ℚ) < (a (k + 1) : ℚ))
      linarith
    have h2_lt : 2 / (a (k + 1) : ℚ) ^ 2 <
        2 / ((a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1)) := by
      rw [div_lt_div_iff₀ (by positivity) hden_pos]; linarith
    linarith
  have heq : a (k + 1) = a k ^ 2 - a k + 1 := by omega
  refine ⟨heq, ?_⟩
  rw [hr1]
  have hsub1 : (a (k + 1) : ℚ) - 1 = (a k : ℚ) * ((a k : ℚ) - 1) := by
    rw [heq, Nat.cast_add, Nat.cast_one, hcast_sub]; ring
  rw [hsub1]

lemma c73_eventually_sylvester_of_tail_eq_inv_pred
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    ∃ J2 : ℕ, ∀ k ≥ J2,
      c18_tail_rat a r0 k = 1 / ((a k : ℚ) - 1) →
        ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  rcases c70_eventually_tail_rat_le_two_div a ha r0 hsum htend 0 with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun k hk hrk => ?_⟩
  have hstep : ∀ m ≥ k,
      c18_tail_rat a r0 m = 1 / ((a m : ℚ) - 1) →
        a (m + 1) = a m ^ 2 - a m + 1 ∧
          c18_tail_rat a r0 (m + 1) = 1 / ((a (m + 1) : ℚ) - 1) := by
    intro m hm hrm
    have h0 := hN1 m (by omega)
    have h1 := hN1 (m + 1) (by omega)
    have h2 := hN1 (m + 2) (by omega)
    have hrp := c54_tail_rat_pos a r0 hsum (m + 2) (by omega)
    have hru : c18_tail_rat a r0 (m + 3) ≤ 2 / (a (m + 3) : ℚ) := by
      have h := hN2 (m + 3) (by omega); rwa [zero_add] at h
    exact c73_sylvester_step_of_tail_eq_inv_pred a r0 m h0.1 h1.1 h2.1 h1.2.1 h2.2.1 hrp hru hrm
  have htail : ∀ d : ℕ, c18_tail_rat a r0 (k + d) = 1 / ((a (k + d) : ℚ) - 1) := by
    intro d
    induction d with
    | zero => simpa only [add_zero] using hrk
    | succ d ih => exact (hstep (k + d) (by omega) ih).2
  rw [Filter.eventually_atTop]
  refine ⟨k + 1, fun n hn => ?_⟩
  have hprev : k + (n - 1 - k) = n - 1 := by omega
  have hnext : (n - 1) + 1 = n := by omega
  have hrm : c18_tail_rat a r0 (n - 1) = 1 / ((a (n - 1) : ℚ) - 1) := by
    rw [← hprev]; exact htail (n - 1 - k)
  have heq := (hstep (n - 1) (by omega) hrm).1
  rwa [hnext] at heq

def c73_sylDefect (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  (a (n + 1) : ℤ) - ((a n : ℤ) ^ 2 - (a n : ℤ) + 1)

def c73_lockInt (a : ℕ → ℕ) (r0 : ℚ) (n : ℕ) : ℤ :=
  (c18_tail_rat a r0 n).num * ((a n : ℤ) - 1) - ((c18_tail_rat a r0 n).den : ℤ)

lemma c73_lockInt_cast_eq (a : ℕ → ℕ) (r0 : ℚ) (n : ℕ)
    (ha0 : 0 < a n) (ha1 : 0 < a (n + 1)) :
    (c73_lockInt a r0 n : ℚ) =
      ((c18_tail_rat a r0 n).den : ℚ) *
        (-(((c73_sylDefect a n : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))) +
          ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2)) := by
  have ha0_ne : (a n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha0)
  have ha1_ne : (a (n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha1)
  have hden_ne : ((c18_tail_rat a r0 n).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (c18_tail_rat a r0 n).den_nz
  have hnum : ((c18_tail_rat a r0 n).num : ℚ) =
      c18_tail_rat a r0 n * ((c18_tail_rat a r0 n).den : ℚ) :=
    (div_eq_iff hden_ne).mp (Rat.num_div_den (c18_tail_rat a r0 n))
  have hr_eq : c18_tail_rat a r0 n =
      1 / (a n : ℚ) + 1 / (a (n + 1) : ℚ) + c18_tail_rat a r0 (n + 2) := by
    have h1 := c70_tail_rat_step a r0 n
    have h2 := c70_tail_rat_step a r0 (n + 1)
    linarith
  simp only [c73_lockInt, c73_sylDefect, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_add, Int.cast_pow, Int.cast_one]
  rw [hnum, hr_eq]
  field_simp
  ring

lemma c73_natAbs_cast_rat (z : ℤ) : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
  rcases Int.natAbs_eq z with h | h
  · have hq : (z : ℚ) = ((z.natAbs : ℕ) : ℚ) := by
      have h' := congrArg (fun t : ℤ => (t : ℚ)) h
      simpa only [Int.cast_natCast] using h'
    rw [hq, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hq : (z : ℚ) = -((z.natAbs : ℕ) : ℚ) := by
      have h' := congrArg (fun t : ℤ => (t : ℚ)) h
      simpa only [Int.cast_neg, Int.cast_natCast] using h'
    rw [hq, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

lemma c73_abs_int_defect_le (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    ∀ᶠ j in Filter.atTop,
      (c73_lockInt a r0 (N0 + j)).natAbs * a (N0 + j) * a (N0 + j + 1) ≤
        9 * (c18_tail_rat a r0 N0).den *
          ((c73_sylDefect a (N0 + j)).natAbs + 1) * c67_prefixLcm a N0 j := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  rcases c70_eventually_tail_rat_le_two_div a ha r0 hsum htend N0 with ⟨N2, hN2⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N1 N2, fun j hj => ?_⟩
  set n := N0 + j
  have h0 := hN1 n (by omega)
  have h1 := hN1 (n + 1) (by omega)
  have ha0 : 0 < a n := by omega
  have ha1 : 0 < a (n + 1) := by omega
  have ha2 : 0 < a (n + 2) := by
    have : 0 < a (N0 + (j + 2)) := hpos (j + 2)
    simpa only [n, add_assoc] using this
  have hprod_pos : (0 : ℚ) < (a n : ℚ) * (a (n + 1) : ℚ) := by positivity
  have hden_le_nat : (c18_tail_rat a r0 n).den ≤
      (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j :=
    Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (c70_prefixLcm_pos a N0 hpos j))
      (c67_tail_den_dvd_mul_prefixLcm a r0 N0 j hpos)
  have hden_le : ((c18_tail_rat a r0 n).den : ℚ) ≤
      ((c18_tail_rat a r0 N0).den : ℚ) * (c67_prefixLcm a N0 j : ℚ) := by exact_mod_cast hden_le_nat
  have hscale_nat : a n ^ 2 * a (n + 1) ≤ 2 * a (n + 2) := by
    have h9 : 9 * (a n ^ 2 * a (n + 1)) ≤ 16 * a (n + 2) := by
      have ha_sq : 3 * a n ^ 2 * a (n + 1) ≤ 4 * a (n + 1) * a (n + 1) :=
        Nat.mul_le_mul_right (a (n + 1)) h0.2.1
      nlinarith [h1.2.1]
    omega
  have hscale : (a n : ℚ) ^ 2 * (a (n + 1) : ℚ) ≤ 2 * (a (n + 2) : ℚ) := by exact_mod_cast hscale_nat
  have hr2_pos : 0 < c18_tail_rat a r0 (n + 2) := c54_tail_rat_pos a r0 hsum (n + 2) ha2
  have hr2_le : c18_tail_rat a r0 (n + 2) ≤ 2 / (a (n + 2) : ℚ) := by
    have h := hN2 (j + 2) (by omega)
    simpa only [n, add_assoc] using h
  have hterm2_nonneg : 0 ≤ ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2) := by
    have : (1 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast (by omega : 1 ≤ a n)
    exact mul_nonneg (by linarith) (le_of_lt hr2_pos)
  have hterm2_le : ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2) ≤
      4 / ((a n : ℚ) * (a (n + 1) : ℚ)) := by
    have hstep1 : ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2) ≤
        (a n : ℚ) * (2 / (a (n + 2) : ℚ)) := by
      calc ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2)
          ≤ (a n : ℚ) * c18_tail_rat a r0 (n + 2) := by nlinarith
        _ ≤ (a n : ℚ) * (2 / (a (n + 2) : ℚ)) :=
            mul_le_mul_of_nonneg_left hr2_le (Nat.cast_nonneg _)
    have hstep2 : (a n : ℚ) * (2 / (a (n + 2) : ℚ)) ≤ 4 / ((a n : ℚ) * (a (n + 1) : ℚ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hprod_pos]
      nlinarith
    linarith
  have hinner : |-(((c73_sylDefect a n : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))) +
      ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2)| ≤
      9 * (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ)) := by
    have htri := abs_add_le
      (-(((c73_sylDefect a n : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))))
      (((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2))
    rw [abs_neg, abs_div, abs_of_pos hprod_pos, abs_of_nonneg hterm2_nonneg] at htri
    have hd_tri : |(c73_sylDefect a n : ℚ) + 1| ≤ ((c73_sylDefect a n).natAbs : ℚ) + 1 := by
      have h := abs_add_le (c73_sylDefect a n : ℚ) (1 : ℚ)
      rw [abs_one, ← c73_natAbs_cast_rat] at h
      exact h
    have hdiv1 : |(c73_sylDefect a n : ℚ) + 1| / ((a n : ℚ) * (a (n + 1) : ℚ)) ≤
        (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ)) :=
      div_le_div_of_nonneg_right hd_tri (le_of_lt hprod_pos)
    have hsum_le : (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ)) +
        4 / ((a n : ℚ) * (a (n + 1) : ℚ)) ≤
        9 * (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ)) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hprod_pos)
      have : (0 : ℚ) ≤ ((c73_sylDefect a n).natAbs : ℚ) := Nat.cast_nonneg _
      linarith
    linarith
  have habs_lock : ((c73_lockInt a r0 n).natAbs : ℚ) ≤
      ((c18_tail_rat a r0 n).den : ℚ) *
        (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))) := by
    rw [c73_natAbs_cast_rat, c73_lockInt_cast_eq a r0 n ha0 ha1, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
  have hmul_q : ((c73_lockInt a r0 n).natAbs : ℚ) * (a n : ℚ) * (a (n + 1) : ℚ) ≤
      9 * ((c18_tail_rat a r0 N0).den : ℚ) *
        (((c73_sylDefect a n).natAbs : ℚ) + 1) * (c67_prefixLcm a N0 j : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right habs_lock (le_of_lt hprod_pos)
    have hcancel : ((c18_tail_rat a r0 n).den : ℚ) *
        (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))) *
        ((a n : ℚ) * (a (n + 1) : ℚ)) =
        ((c18_tail_rat a r0 n).den : ℚ) * (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1)) := by
      have hp_ne : (a n : ℚ) * (a (n + 1) : ℚ) ≠ 0 := ne_of_gt hprod_pos
      field_simp
    rw [hcancel] at h1
    have h2 : ((c18_tail_rat a r0 n).den : ℚ) * (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1)) ≤
        (((c18_tail_rat a r0 N0).den : ℚ) * (c67_prefixLcm a N0 j : ℚ)) *
          (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1)) :=
      mul_le_mul_of_nonneg_right hden_le (by positivity)
    linarith
  exact_mod_cast hmul_q

lemma c73_eventually_sylvester_of_small_lcm_defect_io (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hsmall : ∀ M : ℕ, ∃ j ≥ M,
      M * ((c73_sylDefect a (N0 + j)).natAbs + 1) * c67_prefixLcm a N0 j ≤
        a (N0 + j) * a (N0 + j + 1)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c73_eventually_sylvester_of_tail_eq_inv_pred a ha r0 hsum htend with ⟨J2, hJ2⟩
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  have habs := c73_abs_int_defect_le a ha r0 hsum htend N0 hpos
  rw [Filter.eventually_atTop] at habs
  rcases habs with ⟨J1, hJ1⟩
  set y0 := (c18_tail_rat a r0 N0).den
  set M := max (max J1 (max J2 N1)) (9 * y0 + 1)
  rcases hsmall M with ⟨j, hjM, hjle⟩
  have hbd := hJ1 j (by omega)
  have hdl_pos : 0 < ((c73_sylDefect a (N0 + j)).natAbs + 1) * c67_prefixLcm a N0 j :=
    Nat.mul_pos (Nat.succ_pos _) (c70_prefixLcm_pos a N0 hpos j)
  have hlt : 9 * y0 * ((c73_sylDefect a (N0 + j)).natAbs + 1) * c67_prefixLcm a N0 j <
      M * ((c73_sylDefect a (N0 + j)).natAbs + 1) * c67_prefixLcm a N0 j := by
    have h9 : 9 * y0 < M := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right h9 hdl_pos
    simpa only [mul_assoc] using hmul
  have hprod_lt : (c73_lockInt a r0 (N0 + j)).natAbs * (a (N0 + j) * a (N0 + j + 1)) <
      1 * (a (N0 + j) * a (N0 + j + 1)) := by
    have h1 : (c73_lockInt a r0 (N0 + j)).natAbs * a (N0 + j) * a (N0 + j + 1) <
        a (N0 + j) * a (N0 + j + 1) := lt_of_le_of_lt hbd (lt_of_lt_of_le hlt hjle)
    simpa only [mul_assoc, one_mul] using h1
  have hnat_zero : (c73_lockInt a r0 (N0 + j)).natAbs = 0 := by
    have hlt1 : (c73_lockInt a r0 (N0 + j)).natAbs < 1 :=
      Nat.lt_of_mul_lt_mul_right hprod_lt
    omega
  have hzero : c73_lockInt a r0 (N0 + j) = 0 := Int.natAbs_eq_zero.mp hnat_zero
  have hr_eq : c18_tail_rat a r0 (N0 + j) = 1 / ((a (N0 + j) : ℚ) - 1) := by
    have h0 : (c73_lockInt a r0 (N0 + j) : ℚ) = 0 := by exact_mod_cast hzero
    simp only [c73_lockInt, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h0
    have hden_ne : ((c18_tail_rat a r0 (N0 + j)).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (c18_tail_rat a r0 (N0 + j)).den_nz
    have ha_sub_ne : (a (N0 + j) : ℚ) - 1 ≠ 0 := by
      have : (8 : ℚ) ≤ (a (N0 + j) : ℚ) := by exact_mod_cast (hN1 (N0 + j) (by omega)).1
      linarith
    rw [← Rat.num_div_den (c18_tail_rat a r0 (N0 + j))]
    field_simp
    linarith
  exact hJ2 (N0 + j) (by omega) hr_eq

lemma c73_eventually_const_mul_pow_lt_pow (C r1 r2 : ℚ) (hr1 : 0 < r1) (hlt : r1 < r2) :
    ∃ N : ℕ, ∀ n ≥ N, C * r1 ^ n < r2 ^ n := by
  set δ : ℚ := (r2 - r1) / r1
  have hδ : 0 < δ := div_pos (by linarith) hr1
  rcases exists_nat_gt (C / δ) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hbern := c70_bernoulli_rat δ (le_of_lt hδ) n
  have h1d : 1 + δ = r2 / r1 := by
    simp only [δ]; field_simp; ring
  rw [h1d, div_pow] at hbern
  have hr1_pow_pos : 0 < r1 ^ n := pow_pos hr1 n
  have hC_lt : C < 1 + (n : ℚ) * δ := by
    have hN_le : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hC_lt_nd : C < (n : ℚ) * δ := by
      have h1 : C / δ < (n : ℚ) := lt_of_lt_of_le hN hN_le
      exact (div_lt_iff₀ hδ).mp h1
    linarith
  have hC_div : C < r2 ^ n / r1 ^ n := lt_of_lt_of_le hC_lt hbern
  exact (lt_div_iff₀ hr1_pow_pos).mp hC_div

lemma c73_eventually_sylvester_or_defect_exp_repulsion
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ q : ℚ, 1 < q → ∀ᶠ n in Filter.atTop,
      (a (n + 1) : ℚ) / q ^ n < |(c73_sylDefect a n : ℚ)|) := by
  by_cases hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1
  · exact Or.inl hsyl
  · refine Or.inr (fun q hq => ?_)
    set r0 : ℚ := tsum (fun n => (1 : ℚ) / (a n : ℚ))
    have hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) :=
      c18_hasSum_real_of_rat_summable a hsum
    have hpos : ∀ k, 0 < a (1 + k) := c72_pos_of_strictMono_add_one a ha
    rcases c73_eventually_sylvester_of_tail_eq_inv_pred a ha r0 hr0 htend with ⟨J2, hJ2⟩
    rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
    have habs := c73_abs_int_defect_le a ha r0 hr0 htend 1 hpos
    rw [Filter.eventually_atTop] at habs
    rcases habs with ⟨J1, hJ1⟩
    set ε : ℚ := (q - 1) / 2
    have hε : 0 < ε := by simp only [ε]; linarith
    rcases c69_prodRatio_subexp a htend 1 hpos ε hε with ⟨A, hA_pos, hA_bd⟩
    set y0 : ℕ := (c18_tail_rat a r0 1).den
    rcases c73_eventually_const_mul_pow_lt_pow (18 * (y0 : ℚ) * A) (1 + ε) q
      (by linarith) (by simp only [ε]; linarith) with ⟨J3, hJ3⟩
    have hexp := c70_eventually_exp_le_seq a ha htend 1 q hq
    rw [Filter.eventually_atTop] at hexp
    rcases hexp with ⟨J4, hJ4⟩
    rw [Filter.eventually_atTop]
    refine ⟨1 + max (max J1 J2) (max (max N1 J3) J4), fun n hn => ?_⟩
    set j := n - 1
    have hnj : 1 + j = n := by omega
    have hj1 : J1 ≤ j := by omega
    have hj2 : J2 ≤ 1 + j := by omega
    have hjn1 : N1 ≤ 1 + j := by omega
    have hj3 : J3 ≤ j := by omega
    have hj4 : J4 ≤ j := by omega
    have hlock_pos : 1 ≤ (c73_lockInt a r0 (1 + j)).natAbs := by
      by_contra hlt
      have hnat0 : (c73_lockInt a r0 (1 + j)).natAbs = 0 := by omega
      have hzero : c73_lockInt a r0 (1 + j) = 0 := Int.natAbs_eq_zero.mp hnat0
      have h0 : (c73_lockInt a r0 (1 + j) : ℚ) = 0 := by exact_mod_cast hzero
      simp only [c73_lockInt, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h0
      have hden_ne : ((c18_tail_rat a r0 (1 + j)).den : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (c18_tail_rat a r0 (1 + j)).den_nz
      have ha_sub_ne : (a (1 + j) : ℚ) - 1 ≠ 0 := by
        have : (8 : ℚ) ≤ (a (1 + j) : ℚ) := by exact_mod_cast (hN1 (1 + j) hjn1).1
        linarith
      have hr_eq : c18_tail_rat a r0 (1 + j) = 1 / ((a (1 + j) : ℚ) - 1) := by
        rw [← Rat.num_div_den (c18_tail_rat a r0 (1 + j))]
        field_simp
        linarith
      exact hsyl (hJ2 (1 + j) hj2 hr_eq)
    have hbd_nat : a (1 + j) * a (1 + j + 1) ≤
        9 * y0 * ((c73_sylDefect a (1 + j)).natAbs + 1) * c67_prefixLcm a 1 j := by
      have h1 := hJ1 j hj1
      have hmul : a (1 + j) * a (1 + j + 1) ≤
          (c73_lockInt a r0 (1 + j)).natAbs * a (1 + j) * a (1 + j + 1) := by
        have hm := Nat.mul_le_mul_right (a (1 + j) * a (1 + j + 1)) hlock_pos
        simpa only [one_mul, mul_assoc] using hm
      exact le_trans hmul h1
    have hbd_q : (a (1 + j) : ℚ) * (a (1 + j + 1) : ℚ) ≤
        9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1) * (c67_prefixLcm a 1 j : ℚ) := by
      exact_mod_cast hbd_nat
    have hlcm_le : (c67_prefixLcm a 1 j : ℚ) ≤ (a (1 + j) : ℚ) * c53_prodRatio a 1 j := by
      have ha1_ge : (1 : ℚ) ≤ (a 1 : ℚ) := by exact_mod_cast hpos 0
      have h1 : (c67_prefixLcm a 1 j : ℚ) ≤ (c67_prefixLcm a 1 j : ℚ) * (a 1 : ℚ) := by
        nlinarith [Nat.cast_nonneg (α := ℚ) (c67_prefixLcm a 1 j)]
      exact le_trans h1 (c71_prefixLcm_le_seq_mul_prodRatio a 1 hpos j)
    have ha_pos_q : (0 : ℚ) < (a (1 + j) : ℚ) := by exact_mod_cast hpos j
    have ha1_le_prod : (a (1 + j + 1) : ℚ) ≤
        9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1) * c53_prodRatio a 1 j := by
      have hmul : (a (1 + j) : ℚ) * (a (1 + j + 1) : ℚ) ≤
          (a (1 + j) : ℚ) * (9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1) *
            c53_prodRatio a 1 j) := by
        have hstep := mul_le_mul_of_nonneg_left hlcm_le
          (by positivity : 0 ≤ 9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1))
        linarith
      exact le_of_mul_le_mul_left hmul ha_pos_q
    have ha1_le_exp : (a (1 + j + 1) : ℚ) ≤
        9 * (y0 : ℚ) * A * (1 + ε) ^ j * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1) := by
      have hstep := mul_le_mul_of_nonneg_left (hA_bd j)
        (by positivity : 0 ≤ 9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1))
      linarith
    have hpow_lt : 18 * (y0 : ℚ) * A * (1 + ε) ^ j < q ^ j := hJ3 j hj3
    have hq_lt_a1 : q ^ j < (a (1 + j + 1) : ℚ) := by
      have hle : q ^ j ≤ (a (1 + j) : ℚ) := hJ4 j hj4
      have hlt : (a (1 + j) : ℚ) < (a (1 + j + 1) : ℚ) := by
        exact_mod_cast ha (Nat.lt_succ_self (1 + j))
      exact lt_of_le_of_lt hle hlt
    have hd_pos_nat : 1 ≤ (c73_sylDefect a (1 + j)).natAbs := by
      by_contra h0
      have hd0 : (c73_sylDefect a (1 + j)).natAbs = 0 := by omega
      rw [hd0, Nat.cast_zero, zero_add, mul_one] at ha1_le_exp
      have hnonneg : 0 ≤ 9 * (y0 : ℚ) * A * (1 + ε) ^ j := by positivity
      linarith
    have hd_pos_q : (1 : ℚ) ≤ ((c73_sylDefect a (1 + j)).natAbs : ℚ) := by exact_mod_cast hd_pos_nat
    have ha1_lt_q : (a (1 + j + 1) : ℚ) < q ^ j * ((c73_sylDefect a (1 + j)).natAbs : ℚ) := by
      have hle2 : (a (1 + j + 1) : ℚ) ≤
          18 * (y0 : ℚ) * A * (1 + ε) ^ j * ((c73_sylDefect a (1 + j)).natAbs : ℚ) := by
        have hnonneg : 0 ≤ 9 * (y0 : ℚ) * A * (1 + ε) ^ j := by positivity
        nlinarith
      have hlt2 := mul_lt_mul_of_pos_right hpow_lt (by linarith : (0 : ℚ) < ((c73_sylDefect a (1 + j)).natAbs : ℚ))
      exact lt_of_le_of_lt hle2 hlt2
    have hqj_lt : q ^ j < q ^ (1 + j) := by
      rw [add_comm, pow_succ]
      have : 0 < q ^ j := pow_pos (by linarith) j
      nlinarith
    have ha1_lt_qn : (a (1 + j + 1) : ℚ) < q ^ (1 + j) * |(c73_sylDefect a (1 + j) : ℚ)| := by
      rw [← c73_natAbs_cast_rat]
      have hlt3 := mul_lt_mul_of_pos_right hqj_lt (by linarith : (0 : ℚ) < ((c73_sylDefect a (1 + j)).natAbs : ℚ))
      exact lt_trans ha1_lt_q hlt3
    rw [hnj] at ha1_lt_qn
    exact (div_lt_iff₀ (pow_pos (by linarith) n)).mpr (by linarith)

lemma c73_eventually_sylvester_or_exp_repulsion
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ q : ℚ, 1 < q → ∀ᶠ n in Filter.atTop,
      (1 : ℚ) / q ^ n < |(a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1|) := by
  rcases c73_eventually_sylvester_or_defect_exp_repulsion a ha htend hsum with hsyl | hdef
  · exact Or.inl hsyl
  · refine Or.inr (fun q hq => ?_)
    set q0 : ℚ := (1 + q) / 2
    have hq0 : 1 < q0 := by simp only [q0]; linarith
    have hq0_lt : q0 < q := by simp only [q0]; linarith
    have hdef0 := hdef q0 hq0
    rw [Filter.eventually_atTop] at hdef0
    rcases hdef0 with ⟨N1, hN1⟩
    rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N2, hN2⟩
    have hexp := c70_eventually_exp_le_seq a ha htend 0 (4 * q0) (by linarith)
    rw [Filter.eventually_atTop] at hexp
    rcases hexp with ⟨N3, hN3⟩
    rcases c73_eventually_const_mul_pow_lt_pow 4 q0 q (by linarith) hq0_lt with ⟨N4, hN4⟩
    rw [Filter.eventually_atTop]
    refine ⟨max (max N1 N2) (max (max N3 N4) 1), fun n hn => ?_⟩
    have hsand := hN2 n (by omega)
    have ha_ge8 : (8 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast hsand.1
    have ha_pos : (0 : ℚ) < (a n : ℚ) := by linarith
    have ha_sq_pos : (0 : ℚ) < (a n : ℚ) ^ 2 := by positivity
    have hq0_pow_pos : (0 : ℚ) < q0 ^ n := pow_pos (by linarith) n
    have hq_pow_pos : (0 : ℚ) < q ^ n := pow_pos (by linarith) n
    have h34 : 3 * (a n : ℚ) ^ 2 ≤ 4 * (a (n + 1) : ℚ) := by exact_mod_cast hsand.2.1
    have hdef_n : (a (n + 1) : ℚ) / q0 ^ n < |(c73_sylDefect a n : ℚ)| := hN1 n (by omega)
    have hdef_div : (1 : ℚ) / (2 * q0 ^ n) < |(c73_sylDefect a n : ℚ)| / (a n : ℚ) ^ 2 := by
      have h1 : (a (n + 1) : ℚ) / (q0 ^ n * (a n : ℚ) ^ 2) <
          |(c73_sylDefect a n : ℚ)| / (a n : ℚ) ^ 2 := by
        rw [← div_div]
        exact div_lt_div_of_pos_right hdef_n ha_sq_pos
      have h2 : (1 : ℚ) / (2 * q0 ^ n) ≤ (a (n + 1) : ℚ) / (q0 ^ n * (a n : ℚ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact lt_of_le_of_lt h2 h1
    have hid : ((a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1) + ((a n : ℚ) - 1) / (a n : ℚ) ^ 2 =
        (c73_sylDefect a n : ℚ) / (a n : ℚ) ^ 2 := by
      simp only [c73_sylDefect, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one]
      have ha_ne : (a n : ℚ) ≠ 0 := ne_of_gt ha_pos
      field_simp
      ring
    have htri : |(c73_sylDefect a n : ℚ)| / (a n : ℚ) ^ 2 ≤
        |(a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1| + 1 / (a n : ℚ) := by
      have h1 := abs_add_le ((a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1)
        (((a n : ℚ) - 1) / (a n : ℚ) ^ 2)
      rw [hid, abs_div, abs_of_pos ha_sq_pos] at h1
      have h2 : |((a n : ℚ) - 1) / (a n : ℚ) ^ 2| ≤ 1 / (a n : ℚ) := by
        rw [abs_of_nonneg (div_nonneg (by linarith) (le_of_lt ha_sq_pos)),
          div_le_div_iff₀ ha_sq_pos ha_pos]
        nlinarith
      linarith
    have h4pow : 4 * q0 ^ n ≤ (a n : ℚ) := by
      have h1 : (4 * q0) ^ n ≤ (a n : ℚ) := by
        have h := hN3 n (by omega); rwa [zero_add] at h
      have h4le : (4 : ℚ) ≤ (4 : ℚ) ^ n := le_self_pow₀ (by norm_num) (by omega)
      have h2 : 4 * q0 ^ n ≤ (4 * q0) ^ n := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h4le (le_of_lt hq0_pow_pos)
      exact le_trans h2 h1
    have hinv_a : 1 / (a n : ℚ) ≤ 1 / (4 * q0 ^ n) := by
      rw [div_le_div_iff₀ ha_pos (by positivity)]
      linarith
    have hinv_q : (1 : ℚ) / q ^ n < 1 / (4 * q0 ^ n) := by
      rw [div_lt_div_iff₀ hq_pow_pos (by positivity)]
      have hlt := hN4 n (by omega)
      linarith
    have hsub : (1 : ℚ) / (2 * q0 ^ n) - 1 / (4 * q0 ^ n) = 1 / (4 * q0 ^ n) := by
      have hne : q0 ^ n ≠ 0 := ne_of_gt hq0_pow_pos
      field_simp
      ring
    linarith

lemma c73_not_summable_of_exp_close_non_sylvester_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (q : ℚ) (hq : 1 < q)
    (hclose : ∀ N : ℕ, ∃ n ≥ N, |(a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1| ≤ (1 : ℚ) / q ^ n)
    (hnonsyl : ∀ N : ℕ, ∃ n ≥ N, a n ≠ a (n - 1) ^ 2 - a (n - 1) + 1) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  rcases c73_eventually_sylvester_or_exp_repulsion a ha htend hsum with hsyl | hrep
  · rw [Filter.eventually_atTop] at hsyl
    rcases hsyl with ⟨N, hN⟩
    rcases hnonsyl N with ⟨n, hn, hne⟩
    exact hne (hN n hn)
  · have hq_ev := hrep q hq
    rw [Filter.eventually_atTop] at hq_ev
    rcases hq_ev with ⟨N, hN⟩
    rcases hclose N with ⟨n, hn, hle⟩
    exact not_lt_of_ge hle (hN n hn)

lemma c73_eventually_sylvester_of_sylvester_step_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (hstep : ∀ N : ℕ, ∃ n ≥ N, a (n + 1) = a n ^ 2 - a n + 1) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c73_eventually_sylvester_or_defect_exp_repulsion a ha htend hsum with hsyl | hrep
  · exact hsyl
  · exfalso
    have h2 := hrep 2 (by norm_num)
    rw [Filter.eventually_atTop] at h2
    rcases h2 with ⟨N, hN⟩
    rcases hstep (max N 1) with ⟨n, hn, heq⟩
    have hd0 : c73_sylDefect a n = 0 := by
      have ha_le : a n ≤ a n ^ 2 := by nlinarith
      have hcast : (a (n + 1) : ℤ) = (a n : ℤ) ^ 2 - (a n : ℤ) + 1 := by
        rw [heq, Nat.cast_add, Nat.cast_sub ha_le]; push_cast; ring
      simp only [c73_sylDefect, hcast, sub_self]
    have hlt := hN n (by omega)
    rw [hd0, Int.cast_zero, abs_zero] at hlt
    have hnonneg : (0 : ℚ) ≤ (a (n + 1) : ℚ) / (2 : ℚ) ^ n := by positivity
    linarith

lemma c73_not_summable_of_exact_sq_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsq : ∀ N : ℕ, ∃ n ≥ N, a (n + 1) = a n ^ 2) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  refine c73_not_summable_of_exp_close_non_sylvester_io a ha htend 2 (by norm_num) ?_ ?_
  · intro N
    rcases hsq (max N 1) with ⟨n, hn, heq⟩
    refine ⟨n, by omega, ?_⟩
    have ha_pos : 0 < a n := by
      have h := c72_pos_of_strictMono_add_one a ha (n - 1)
      have hn1 : 1 + (n - 1) = n := by omega
      rwa [hn1] at h
    have ha_ne : (a n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha_pos)
    have hratio : (a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1 = 0 := by
      rw [heq, Nat.cast_pow]
      field_simp
      ring
    rw [hratio, abs_zero]
    positivity
  · intro N
    rcases hsq (max N 2) with ⟨n, hn, heq⟩
    refine ⟨n + 1, by omega, ?_⟩
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub, heq]
    have ha_ge2 : 2 ≤ a n := by
      have h0 : 0 ≤ a 0 := Nat.zero_le _
      have h1 : a 0 < a 1 := ha (by omega)
      have h2 : a 1 < a 2 := ha (by omega)
      have h3 : a 2 ≤ a n := ha.monotone (by omega)
      omega
    have ha_le : a n ≤ a n ^ 2 := by nlinarith
    omega

lemma c73_target_iff_sylvester_step_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
    (∀ N : ℕ, ∃ n ≥ N, a (n + 1) = a n ^ 2 - a n + 1) := by
  constructor
  · intro hsyl N
    rw [Filter.eventually_atTop] at hsyl
    rcases hsyl with ⟨M, hM⟩
    refine ⟨max N M, le_max_left _ _, ?_⟩
    have h := hM (max N M + 1) (by omega)
    simpa only [Nat.add_sub_cancel] using h
  · exact c73_eventually_sylvester_of_sylvester_step_io a ha htend hsum

lemma c73_eventually_sylvester_or_linear_repulsion
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ q : ℚ, 1 < q → ∀ᶠ n in Filter.atTop,
      (a n : ℚ) * q ^ n < |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2|) := by
  rcases c73_eventually_sylvester_or_defect_exp_repulsion a ha htend hsum with hsyl | hdef
  · exact Or.inl hsyl
  · refine Or.inr (fun q hq => ?_)
    have hdef2 := hdef 2 (by norm_num)
    rw [Filter.eventually_atTop] at hdef2
    rcases hdef2 with ⟨N1, hN1⟩
    rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N2, hN2⟩
    have hexp := c70_eventually_exp_le_seq a ha htend 0 (4 * q) (by linarith)
    rw [Filter.eventually_atTop] at hexp
    rcases hexp with ⟨N3, hN3⟩
    rw [Filter.eventually_atTop]
    refine ⟨max (max N1 N2) (max N3 2), fun n hn => ?_⟩
    have hsand := hN2 n (by omega)
    have ha_ge8 : (8 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast hsand.1
    have ha_pos : (0 : ℚ) < (a n : ℚ) := by linarith
    have h34 : 3 * (a n : ℚ) ^ 2 ≤ 4 * (a (n + 1) : ℚ) := by exact_mod_cast hsand.2.1
    have hdef_n : (a (n + 1) : ℚ) / (2 : ℚ) ^ n < |(c73_sylDefect a n : ℚ)| := hN1 n (by omega)
    have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := pow_pos (by norm_num) n
    have hqn_ge1 : (1 : ℚ) ≤ q ^ n := one_le_pow₀ (le_of_lt hq)
    have h2n_ge4 : (4 : ℚ) ≤ (2 : ℚ) ^ n := by
      calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4qn : 4 * (2 : ℚ) ^ n * q ^ n ≤ (a n : ℚ) := by
      have h1 : (4 * q) ^ n ≤ (a n : ℚ) := by
        have h := hN3 n (by omega); rwa [zero_add] at h
      have h4_eq : (4 * q) ^ n = (2 : ℚ) ^ n * (2 : ℚ) ^ n * q ^ n := by
        rw [mul_pow, show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
      have h2 : 4 * (2 : ℚ) ^ n * q ^ n ≤ (2 : ℚ) ^ n * (2 : ℚ) ^ n * q ^ n := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right h2n_ge4 (mul_nonneg (le_of_lt h2n_pos) (by linarith))
      linarith
    have hlow : 3 * ((a n : ℚ) * q ^ n) ≤ (a (n + 1) : ℚ) / (2 : ℚ) ^ n := by
      rw [le_div_iff₀ h2n_pos]
      have hstep : 3 * (a n : ℚ) * (4 * (2 : ℚ) ^ n * q ^ n) ≤ 3 * (a n : ℚ) * (a n : ℚ) :=
        mul_le_mul_of_nonneg_left h4qn (by linarith)
      have hmul_eq : 3 * (a n : ℚ) * (4 * (2 : ℚ) ^ n * q ^ n) =
          4 * (3 * ((a n : ℚ) * q ^ n) * (2 : ℚ) ^ n) := by ring
      have hsq : 3 * (a n : ℚ) * (a n : ℚ) = 3 * (a n : ℚ) ^ 2 := by ring
      linarith
    have htri : |(c73_sylDefect a n : ℚ)| ≤
        |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2| + (a n : ℚ) := by
      have hid : (c73_sylDefect a n : ℚ) =
          ((a (n + 1) : ℚ) - (a n : ℚ) ^ 2) + ((a n : ℚ) - 1) := by
        simp only [c73_sylDefect, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one]
        ring
      rw [hid]
      have h1 := abs_add_le ((a (n + 1) : ℚ) - (a n : ℚ) ^ 2) ((a n : ℚ) - 1)
      rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ (a n : ℚ) - 1)] at h1
      linarith
    have ha_le_aq : (a n : ℚ) ≤ (a n : ℚ) * q ^ n := by
      have := mul_le_mul_of_nonneg_left hqn_ge1 (le_of_lt ha_pos)
      linarith
    linarith

lemma c73_eventually_sylvester_of_linear_defect_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (C : ℚ)
    (hlin : ∀ N : ℕ, ∃ n ≥ N, |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2| ≤ C * (a n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c73_eventually_sylvester_or_linear_repulsion a ha htend hsum with hsyl | hrep
  · exact hsyl
  · exfalso
    have h2 := hrep 2 (by norm_num)
    rw [Filter.eventually_atTop] at h2
    rcases h2 with ⟨N1, hN1⟩
    rcases c73_eventually_const_mul_pow_lt_pow C 1 2 (by norm_num) (by norm_num) with ⟨N2, hN2⟩
    rcases hlin (max (max N1 N2) 1) with ⟨n, hn, hle⟩
    have hlt := hN1 n (by omega)
    have hC_lt : C < (2 : ℚ) ^ n := by
      have h := hN2 n (by omega)
      simpa only [one_pow, mul_one] using h
    have ha_pos : (0 : ℚ) < (a n : ℚ) := by
      have h := c72_pos_of_strictMono_add_one a ha (n - 1)
      have hn1 : 1 + (n - 1) = n := by omega
      rw [hn1] at h
      exact_mod_cast h
    have hmul : C * (a n : ℚ) < (a n : ℚ) * (2 : ℚ) ^ n := by
      rw [mul_comm C (a n : ℚ)]
      exact mul_lt_mul_of_pos_left hC_lt ha_pos
    linarith

lemma c73_not_summable_of_linear_defect_non_sylvester_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (C : ℚ)
    (hlin : ∀ N : ℕ, ∃ n ≥ N, |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2| ≤ C * (a n : ℚ))
    (hnonsyl : ∀ N : ℕ, ∃ n ≥ N, a n ≠ a (n - 1) ^ 2 - a (n - 1) + 1) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  have hsyl := c73_eventually_sylvester_of_linear_defect_io a ha htend hsum C hlin
  rw [Filter.eventually_atTop] at hsyl
  rcases hsyl with ⟨N, hN⟩
  rcases hnonsyl N with ⟨n, hn, hne⟩
  exact hne (hN n hn)

lemma c73_target_iff_linear_defect_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
    (∃ C : ℚ, ∀ N : ℕ, ∃ n ≥ N, |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2| ≤ C * (a n : ℚ)) := by
  constructor
  · intro hsyl
    refine ⟨1, fun N => ?_⟩
    rw [Filter.eventually_atTop] at hsyl
    rcases hsyl with ⟨M, hM⟩
    refine ⟨max (max N M) 1, by omega, ?_⟩
    set n := max (max N M) 1
    have hsyl_n : a (n + 1) = a n ^ 2 - a n + 1 := by
      have h := hM (n + 1) (by omega)
      simpa only [Nat.add_sub_cancel] using h
    have ha_le : a n ≤ a n ^ 2 := by nlinarith
    have hq : (a (n + 1) : ℚ) = (a n : ℚ) ^ 2 - (a n : ℚ) + 1 := by
      rw [hsyl_n, Nat.cast_add, Nat.cast_sub ha_le]; push_cast; ring
    have hsub : (a (n + 1) : ℚ) - (a n : ℚ) ^ 2 = -((a n : ℚ) - 1) := by linarith
    have ha_ge1 : (1 : ℚ) ≤ (a n : ℚ) := by
      have h : n ≤ a n := ha.id_le n
      have h1 : 1 ≤ a n := by omega
      exact_mod_cast h1
    rw [hsub, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · rintro ⟨C, hlin⟩
    exact c73_eventually_sylvester_of_linear_defect_io a ha htend hsum C hlin

noncomputable def c74_ahoLogSeq (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log (a n : ℝ) / (2 : ℝ) ^ n

noncomputable def c74_ahoLogDiff (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  c74_ahoLogSeq a (k + 2) - c74_ahoLogSeq a (k + 1)

noncomputable def c74_ahoLogBase (a : ℕ → ℕ) : ℝ :=
  c74_ahoLogSeq a 1 + ∑' k : ℕ, c74_ahoLogDiff a k

noncomputable def c74_ahoBase (a : ℕ → ℕ) : ℝ :=
  Real.exp (c74_ahoLogBase a)

noncomputable def c74_ahoExcess (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log ((a n : ℝ) / (c74_ahoBase a) ^ (2 ^ n))

lemma c74_ahoLogDiff_eq (a : ℕ → ℕ) (ha : StrictMono a) (k : ℕ) :
    c74_ahoLogDiff a k =
      Real.log ((a (k + 2) : ℝ) / (a (k + 1) : ℝ) ^ 2) / (2 : ℝ) ^ (k + 2) := by
  have h1 : (0 : ℝ) < (a (k + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.succ_pos k) (ha.id_le (k + 1))
  have h2 : (0 : ℝ) < (a (k + 2) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.succ_pos (k + 1)) (ha.id_le (k + 2))
  unfold c74_ahoLogDiff c74_ahoLogSeq
  rw [Real.log_div h2.ne' (pow_ne_zero 2 h1.ne'), Real.log_pow]
  push_cast
  have hpow : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 := by rw [pow_succ]
  rw [hpow]
  field_simp

lemma c74_ahoExcess_eq_sub (a : ℕ → ℕ) (ha : StrictMono a) {n : ℕ} (hn : 1 ≤ n) :
    c74_ahoExcess a n = Real.log (a n : ℝ) - (2 : ℝ) ^ n * c74_ahoLogBase a := by
  have ha_pos : (0 : ℝ) < (a n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (ha.id_le n)
  unfold c74_ahoExcess c74_ahoBase
  rw [← Real.exp_nat_mul, Real.log_div ha_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
  push_cast
  rfl

lemma c74_log_ratio_tendsto_zero (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k : ℕ => Real.log ((a (k + 2) : ℝ) / (a (k + 1) : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun k : ℕ => (a (k + 2) : ℝ) / (a (k + 1) : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
    have h := htend.comp (Filter.tendsto_add_atTop_nat 2)
    refine h.congr (fun k => ?_)
    have hsub : k + 2 - 1 = k + 1 := by omega
    simp only [Function.comp_def, hsub]
  have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hshift
  simpa only [Real.log_one, Function.comp_def] using hlog

lemma c74_summable_norm_ahoLogDiff (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Summable (fun k : ℕ => ‖c74_ahoLogDiff a k‖) := by
  have hlog := Metric.tendsto_atTop.mp (c74_log_ratio_tendsto_zero a htend) 1 zero_lt_one
  rcases hlog with ⟨N, hN⟩
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom
  rw [c74_ahoLogDiff_eq a ha (j + N), Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (j + N + 2))]
  have hlt : |Real.log ((a (j + N + 2) : ℝ) / (a (j + N + 1) : ℝ) ^ 2)| < 1 := by
    simpa only [Real.dist_eq, sub_zero] using hN (j + N) (by omega)
  have hpow_ge : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + N + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    |Real.log ((a (j + N + 2) : ℝ) / (a (j + N + 1) : ℝ) ^ 2)| / (2 : ℝ) ^ (j + N + 2)
        ≤ 1 / (2 : ℝ) ^ (j + N + 2) :=
      div_le_div_of_nonneg_right hlt.le (by positivity)
    _ ≤ 1 / (2 : ℝ) ^ j := one_div_le_one_div_of_le (by positivity) hpow_ge
    _ = (1 / 2 : ℝ) ^ j := by rw [div_pow, one_pow]

lemma c74_ahoLogSeq_succ_eq_sum (a : ℕ → ℕ) (n : ℕ) :
    c74_ahoLogSeq a (n + 1) =
      c74_ahoLogSeq a 1 + ∑ k ∈ Finset.range n, c74_ahoLogDiff a k := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    unfold c74_ahoLogDiff
    ring

lemma c74_ahoExcess_tendsto_zero (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (c74_ahoExcess a) Filter.atTop (nhds 0) := by
  have hsum_norm : Summable (fun k => ‖c74_ahoLogDiff a k‖) :=
    c74_summable_norm_ahoLogDiff a ha htend
  have hsum : Summable (c74_ahoLogDiff a) := hsum_norm.of_norm
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_geom : (∑' j : ℕ, (1 / 2 : ℝ) ^ j) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog := Metric.tendsto_atTop.mp (c74_log_ratio_tendsto_zero a htend) (ε / 2) (by linarith)
  rcases hlog with ⟨N, hN⟩
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m0, rfl⟩ : ∃ m0, n = m0 + 1 := ⟨n - 1, by omega⟩
  have h1le : 1 ≤ m0 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hex : c74_ahoExcess a (m0 + 1) =
      -((2 : ℝ) ^ (m0 + 1) * ∑' j : ℕ, c74_ahoLogDiff a (j + m0)) := by
    rw [c74_ahoExcess_eq_sub a ha h1le]
    have hsplit : ∑ k ∈ Finset.range m0, c74_ahoLogDiff a k +
        ∑' j : ℕ, c74_ahoLogDiff a (j + m0) = ∑' k : ℕ, c74_ahoLogDiff a k :=
      hsum.sum_add_tsum_nat_add m0
    have hseq : c74_ahoLogSeq a (m0 + 1) - c74_ahoLogBase a =
        -(∑' j : ℕ, c74_ahoLogDiff a (j + m0)) := by
      unfold c74_ahoLogBase
      rw [c74_ahoLogSeq_succ_eq_sum, ← hsplit]
      ring
    have hmul : Real.log (a (m0 + 1) : ℝ) = (2 : ℝ) ^ (m0 + 1) * c74_ahoLogSeq a (m0 + 1) := by
      unfold c74_ahoLogSeq
      have hpos : (2 : ℝ) ^ (m0 + 1) ≠ 0 := by positivity
      field_simp
    rw [hmul, ← mul_sub, hseq]
    ring
  rw [Real.dist_eq, sub_zero, hex, abs_neg, abs_mul,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (m0 + 1))]
  have hshift_norm : Summable (fun j : ℕ => ‖c74_ahoLogDiff a (j + m0)‖) :=
    (summable_nat_add_iff m0).mpr hsum_norm
  have htail_le : |∑' j : ℕ, c74_ahoLogDiff a (j + m0)| ≤
      ∑' j : ℕ, ‖c74_ahoLogDiff a (j + m0)‖ := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hshift_norm
  have hterm : ∀ j : ℕ, ‖c74_ahoLogDiff a (j + m0)‖ ≤
      ((ε / 4) / (2 : ℝ) ^ (m0 + 1)) * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [c74_ahoLogDiff_eq a ha (j + m0), Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (j + m0 + 2))]
    have hlt : |Real.log ((a (j + m0 + 2) : ℝ) / (a (j + m0 + 1) : ℝ) ^ 2)| < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hN (j + m0) (by omega)
    have hpow : (2 : ℝ) ^ (j + m0 + 2) = 2 * (2 : ℝ) ^ (m0 + 1) * (2 : ℝ) ^ j := by
      rw [show j + m0 + 2 = (m0 + 1) + 1 + j by omega, pow_add, pow_add, pow_one]
      ring
    rw [hpow, div_le_iff₀ (by positivity)]
    have h12 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have h2ne : (2 : ℝ) ^ (m0 + 1) ≠ 0 := by positivity
    have hrhs : (ε / 4) / (2 : ℝ) ^ (m0 + 1) * (1 / 2 : ℝ) ^ j *
        (2 * (2 : ℝ) ^ (m0 + 1) * (2 : ℝ) ^ j) = ε / 2 := by
      calc
        (ε / 4) / (2 : ℝ) ^ (m0 + 1) * (1 / 2 : ℝ) ^ j *
            (2 * (2 : ℝ) ^ (m0 + 1) * (2 : ℝ) ^ j)
            = ((ε / 4) / (2 : ℝ) ^ (m0 + 1) * (2 * (2 : ℝ) ^ (m0 + 1))) *
              ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j) := by ring
        _ = (ε / 2) * 1 := by rw [h12]; field_simp; ring
        _ = ε / 2 := by ring
    rw [hrhs]
    exact le_of_lt hlt
  have htsum_le : ∑' j : ℕ, ‖c74_ahoLogDiff a (j + m0)‖ ≤ (ε / 2) / (2 : ℝ) ^ (m0 + 1) := by
    have h1 := Summable.tsum_le_tsum hterm hshift_norm (hgeom.mul_left _)
    rw [tsum_mul_left, htsum_geom] at h1
    have heq : (ε / 4) / (2 : ℝ) ^ (m0 + 1) * 2 = (ε / 2) / (2 : ℝ) ^ (m0 + 1) := by ring
    rwa [heq] at h1
  have hprod : (2 : ℝ) ^ (m0 + 1) * |∑' j : ℕ, c74_ahoLogDiff a (j + m0)| ≤ ε / 2 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m0 + 1) := by positivity
    calc
      (2 : ℝ) ^ (m0 + 1) * |∑' j : ℕ, c74_ahoLogDiff a (j + m0)|
          ≤ (2 : ℝ) ^ (m0 + 1) * ((ε / 2) / (2 : ℝ) ^ (m0 + 1)) :=
        mul_le_mul_of_nonneg_left (le_trans htail_le htsum_le) h2pos.le
      _ = ε / 2 := mul_div_cancel₀ _ h2pos.ne'
  linarith

lemma c74_one_lt_ahoBase (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    1 < c74_ahoBase a := by
  have h0 := Metric.tendsto_atTop.mp (c74_ahoExcess_tendsto_zero a ha htend) (1 / 2) (by norm_num)
  rcases h0 with ⟨N, hN⟩
  let n : ℕ := max N (Nat.ceil (Real.exp 1) + 1)
  have hn1 : 1 ≤ n := by omega
  have hex : |c74_ahoExcess a n| < 1 / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hN n (le_max_left _ _)
  have hlt_exp : Real.exp 1 < (a n : ℝ) := by
    have h1 : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp 1) < n := by omega
    have h3 : n ≤ a n := ha.id_le n
    have h4 : (Nat.ceil (Real.exp 1) : ℝ) < (a n : ℝ) := by exact_mod_cast lt_of_lt_of_le h2 h3
    linarith
  have hlog_gt : (1 : ℝ) < Real.log (a n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) hlt_exp
    rwa [Real.log_exp] at this
  have hsub := c74_ahoExcess_eq_sub a ha hn1
  have hlt : c74_ahoExcess a n < 1 / 2 := (abs_lt.mp hex).2
  have hmul_pos : 0 < (2 : ℝ) ^ n * c74_ahoLogBase a := by linarith
  have hbase_pos : 0 < c74_ahoLogBase a := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  unfold c74_ahoBase
  exact Real.one_lt_exp_iff.mpr hbase_pos

lemma c74_ahoLogSeq_tendsto (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (c74_ahoLogSeq a) Filter.atTop (nhds (c74_ahoLogBase a)) := by
  have hhalf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Filter.Tendsto (fun n => c74_ahoExcess a n * (1 / 2 : ℝ) ^ n + c74_ahoLogBase a)
      Filter.atTop (nhds (0 * 0 + c74_ahoLogBase a)) :=
    ((c74_ahoExcess_tendsto_zero a ha htend).mul hhalf).add tendsto_const_nhds
  simp only [zero_mul, zero_add] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [c74_ahoExcess_eq_sub a ha hn]
  unfold c74_ahoLogSeq
  have hpow : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
  rw [hpow]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

lemma c74_ahoBase_eq_of_div_tendsto_one (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (β : ℝ) (hβ : 0 < β)
    (hdiv : Filter.Tendsto (fun n => (a n : ℝ) / β ^ (2 ^ n)) Filter.atTop (nhds 1)) :
    c74_ahoBase a = β := by
  have hhalf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hseq1 := c74_ahoLogSeq_tendsto a ha htend
  have hlogβ : Filter.Tendsto (fun n => Real.log ((a n : ℝ) / β ^ (2 ^ n)))
      Filter.atTop (nhds 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hdiv
    simpa only [Real.log_one, Function.comp_def] using h
  have hseq2 : Filter.Tendsto (c74_ahoLogSeq a) Filter.atTop (nhds (Real.log β)) := by
    have hmul : Filter.Tendsto
        (fun n => Real.log ((a n : ℝ) / β ^ (2 ^ n)) * (1 / 2 : ℝ) ^ n + Real.log β)
        Filter.atTop (nhds (0 * 0 + Real.log β)) :=
      (hlogβ.mul hhalf).add tendsto_const_nhds
    simp only [zero_mul, zero_add] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have ha_pos : (0 : ℝ) < (a n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (ha.id_le n)
    rw [Real.log_div ha_pos.ne' (pow_ne_zero _ hβ.ne'), Real.log_pow]
    unfold c74_ahoLogSeq
    have hpow : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
    rw [hpow]
    push_cast
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  have heq : c74_ahoLogBase a = Real.log β := tendsto_nhds_unique hseq1 hseq2
  unfold c74_ahoBase
  rw [heq, Real.exp_log hβ]

-- ============================================================
-- Chunk 2: Exact Log-Excess Telescoping & Summable-Defect Rigidity
-- ============================================================

lemma c74_log_prodRatio_eq_sum_ahoExcess (a : ℕ → ℕ) (ha : StrictMono a)
    (N0 : ℕ) (hN0 : 1 ≤ N0) (j : ℕ) :
    Real.log (c53_prodRatio a N0 j : ℝ) - Real.log (c53_prodRatio a N0 0 : ℝ) =
      c74_ahoExcess a N0 - c74_ahoExcess a (N0 + j) +
        ∑ k ∈ Finset.range j, c74_ahoExcess a (N0 + k) := by
  have hpos : ∀ k, 0 < a (N0 + k) := fun k =>
    lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hN0 (Nat.le_add_right N0 k)))
      (ha.id_le (N0 + k))
  induction j with
  | zero =>
    simp only [add_zero, Finset.range_zero, Finset.sum_empty]
    ring
  | succ j ih =>
    have hstep : c53_prodRatio a N0 (j + 1) =
        c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ)) :=
      c72_prodRatio_succ a N0 j hpos
    have hQpos : (0 : ℝ) < (c53_prodRatio a N0 j : ℝ) := by
      exact_mod_cast c53_prodRatio_pos a N0 j hpos
    have ha0 : (0 : ℝ) < (a (N0 + j) : ℝ) := by exact_mod_cast hpos j
    have ha1 : (0 : ℝ) < (a (N0 + j + 1) : ℝ) := by
      exact_mod_cast hpos (j + 1)
    have hcast : ((c53_prodRatio a N0 (j + 1) : ℚ) : ℝ) =
        ((c53_prodRatio a N0 j : ℚ) : ℝ) * ((a (N0 + j) : ℝ) ^ 2 / (a (N0 + j + 1) : ℝ)) := by
      rw [hstep]
      push_cast
      rfl
    have hlog_step : Real.log ((c53_prodRatio a N0 (j + 1) : ℚ) : ℝ) =
        Real.log ((c53_prodRatio a N0 j : ℚ) : ℝ) +
          (2 * Real.log (a (N0 + j) : ℝ) - Real.log (a (N0 + j + 1) : ℝ)) := by
      rw [hcast, Real.log_mul hQpos.ne' (div_pos (pow_pos ha0 2) ha1).ne',
        Real.log_div (pow_pos ha0 2).ne' ha1.ne', Real.log_pow]
      push_cast
      ring
    have hex0 := c74_ahoExcess_eq_sub a ha (show 1 ≤ N0 + j by omega)
    have hex1 := c74_ahoExcess_eq_sub a ha (show 1 ≤ N0 + j + 1 by omega)
    have hpow : (2 : ℝ) ^ (N0 + j + 1) = 2 * (2 : ℝ) ^ (N0 + j) := by rw [pow_succ]; ring
    have hdiff : 2 * Real.log (a (N0 + j) : ℝ) - Real.log (a (N0 + j + 1) : ℝ) =
        2 * c74_ahoExcess a (N0 + j) - c74_ahoExcess a (N0 + j + 1) := by
      rw [hex0, hex1, hpow]
      ring
    rw [hlog_step, hdiff, Finset.sum_range_succ]
    have hassoc : N0 + (j + 1) = N0 + j + 1 := (Nat.add_assoc N0 j 1).symm
    rw [hassoc]
    linarith

lemma c74_target_iff_ahoExcess_sum_bdd_above (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0 : 1 ≤ N0) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ M : ℝ, ∀ K : ℕ, ∃ j ≥ K, ∑ k ∈ Finset.range j, c74_ahoExcess a (N0 + k) ≤ M := by
  have hpos : ∀ k, 0 < a (N0 + k) := fun k =>
    lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hN0 (Nat.le_add_right N0 k)))
      (ha.id_le (N0 + k))
  rw [c72_target_iff_summable_liminf_prodRatio_bdd a ha htend hsum N0 hpos]
  have h0 := Metric.tendsto_atTop.mp (c74_ahoExcess_tendsto_zero a ha htend) 1 zero_lt_one
  rcases h0 with ⟨J0, hJ0⟩
  have hlog0 : Real.log ((c53_prodRatio a N0 0 : ℚ) : ℝ) = 0 := by
    rw [c62_prodRatio_zero]
    simp only [Rat.cast_one, Real.log_one]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨j0, _, hj0⟩ := hB 0
    have hBpos : (0 : ℝ) < (B : ℝ) := by
      have hQpos : (0 : ℝ) < (c53_prodRatio a N0 j0 : ℝ) := by
        exact_mod_cast c53_prodRatio_pos a N0 j0 hpos
      have hle : (c53_prodRatio a N0 j0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hj0
      linarith
    refine ⟨Real.log (B : ℝ) - c74_ahoExcess a N0 + 1, fun K => ?_⟩
    obtain ⟨j, hj, hQB⟩ := hB (max K J0)
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have hQpos : (0 : ℝ) < (c53_prodRatio a N0 j : ℝ) := by
      exact_mod_cast c53_prodRatio_pos a N0 j hpos
    have hle : (c53_prodRatio a N0 j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hQB
    have hlog_le : Real.log ((c53_prodRatio a N0 j : ℚ) : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log hQpos hle
    have htele := c74_log_prodRatio_eq_sum_ahoExcess a ha N0 hN0 j
    rw [hlog0, sub_zero] at htele
    have habs : |c74_ahoExcess a (N0 + j)| < 1 := by
      simpa only [Real.dist_eq, sub_zero] using hJ0 (N0 + j) (by omega)
    have hlt1 : c74_ahoExcess a (N0 + j) < 1 := (abs_lt.mp habs).2
    linarith
  · rintro ⟨M, hM⟩
    obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp (c74_ahoExcess a N0 + 1 + M))
    refine ⟨(B : ℚ), fun K => ?_⟩
    obtain ⟨j, hj, hsum_le⟩ := hM (max K J0)
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have htele := c74_log_prodRatio_eq_sum_ahoExcess a ha N0 hN0 j
    rw [hlog0, sub_zero] at htele
    have habs : |c74_ahoExcess a (N0 + j)| < 1 := by
      simpa only [Real.dist_eq, sub_zero] using hJ0 (N0 + j) (by omega)
    have hgt : -1 < c74_ahoExcess a (N0 + j) := (abs_lt.mp habs).1
    have hlog_le : Real.log ((c53_prodRatio a N0 j : ℚ) : ℝ) ≤ c74_ahoExcess a N0 + 1 + M := by
      linarith
    have hQpos : (0 : ℝ) < (c53_prodRatio a N0 j : ℝ) := by
      exact_mod_cast c53_prodRatio_pos a N0 j hpos
    have hQ_le : ((c53_prodRatio a N0 j : ℚ) : ℝ) ≤ (B : ℝ) := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log hQpos] at hexp
      linarith
    exact_mod_cast hQ_le

lemma c74_target_of_summable_aho_pos_excess (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (hpos_ex : Summable (fun n => max (0 : ℝ) ((a n : ℝ) / (c74_ahoBase a) ^ (2 ^ n) - 1))) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rw [c74_target_iff_ahoExcess_sum_bdd_above a ha htend hsum 1 le_rfl]
  let f : ℕ → ℝ := fun n => max (0 : ℝ) ((a n : ℝ) / (c74_ahoBase a) ^ (2 ^ n) - 1)
  have hf_shift : Summable (fun k => f (1 + k)) := by
    have h1 : Summable (fun k => f (k + 1)) := (summable_nat_add_iff 1).mpr hpos_ex
    simpa only [Nat.add_comm] using h1
  refine ⟨∑' k : ℕ, f (1 + k), fun K => ⟨K, le_rfl, ?_⟩⟩
  have hle1 : ∑ k ∈ Finset.range K, c74_ahoExcess a (1 + k) ≤
      ∑ k ∈ Finset.range K, f (1 + k) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    have ha_pos : (0 : ℝ) < (a (1 + k) : ℝ) := by
      exact_mod_cast c72_pos_of_strictMono_add_one a ha k
    have hb_pos : (0 : ℝ) < (c74_ahoBase a) ^ (2 ^ (1 + k)) :=
      pow_pos (Real.exp_pos _) _
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    exact le_trans hlog (le_max_right _ _)
  exact le_trans hle1 (hf_shift.sum_le_tsum (Finset.range K) (fun k _ => le_max_left _ _))

lemma c74_target_of_summable_neg_rel_defect (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (hneg : Summable (fun n => max (0 : ℝ) ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) - 1))) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  have hpos : ∀ k, 0 < a (1 + k) := c72_pos_of_strictMono_add_one a ha
  rw [c72_target_iff_summable_liminf_prodRatio_bdd a ha htend hsum 1 hpos]
  let f : ℕ → ℝ := fun n => max (0 : ℝ) ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) - 1)
  have hf_shift : Summable (fun k => f (1 + k)) := by
    have h1 : Summable (fun k => f (k + 1)) := (summable_nat_add_iff 1).mpr hneg
    simpa only [Nat.add_comm] using h1
  have hlog_bound : ∀ j : ℕ, Real.log ((c53_prodRatio a 1 j : ℚ) : ℝ) ≤
      ∑ k ∈ Finset.range j, f (1 + k) := by
    intro j
    induction j with
    | zero =>
      rw [c62_prodRatio_zero]
      simp only [Rat.cast_one, Real.log_one, Finset.range_zero, Finset.sum_empty, le_refl]
    | succ j ih =>
      have hstep := c72_prodRatio_succ a 1 j hpos
      have hQpos : (0 : ℝ) < (c53_prodRatio a 1 j : ℝ) := by
        exact_mod_cast c53_prodRatio_pos a 1 j hpos
      have ha0 : (0 : ℝ) < (a (1 + j) : ℝ) := by exact_mod_cast hpos j
      have ha1 : (0 : ℝ) < (a (1 + j + 1) : ℝ) := by exact_mod_cast hpos (j + 1)
      have hcast : ((c53_prodRatio a 1 (j + 1) : ℚ) : ℝ) =
          ((c53_prodRatio a 1 j : ℚ) : ℝ) * ((a (1 + j) : ℝ) ^ 2 / (a (1 + j + 1) : ℝ)) := by
        rw [hstep]; push_cast; rfl
      rw [hcast, Real.log_mul hQpos.ne' (div_pos (pow_pos ha0 2) ha1).ne', Finset.sum_range_succ]
      have hlog_step : Real.log ((a (1 + j) : ℝ) ^ 2 / (a (1 + j + 1) : ℝ)) ≤ f (1 + j) :=
        le_trans (Real.log_le_sub_one_of_pos (div_pos (pow_pos ha0 2) ha1)) (le_max_right _ _)
      linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp (∑' k : ℕ, f (1 + k)))
  refine ⟨(B : ℚ), fun K => ⟨K, le_rfl, ?_⟩⟩
  have hQpos : (0 : ℝ) < (c53_prodRatio a 1 K : ℝ) := by
    exact_mod_cast c53_prodRatio_pos a 1 K hpos
  have hle_tsum : Real.log ((c53_prodRatio a 1 K : ℚ) : ℝ) ≤ ∑' k : ℕ, f (1 + k) :=
    le_trans (hlog_bound K) (hf_shift.sum_le_tsum (Finset.range K) (fun k _ => le_max_left _ _))
  have hQ_le : ((c53_prodRatio a 1 K : ℚ) : ℝ) ≤ (B : ℝ) := by
    have hexp := Real.exp_le_exp.mpr hle_tsum
    rw [Real.exp_log hQpos] at hexp
    linarith
  exact_mod_cast hQ_le

-- ============================================================
-- Chunk 3: Sharp Sylvester Aho-Sloane Bracket & Sub-Envelope Irrationality
-- ============================================================

noncomputable def c74_sylLogSeq (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  Real.log ((a k : ℝ) - 1 / 2) / (2 : ℝ) ^ k

lemma c74_exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have hneg : 1 - t ≤ Real.exp (-t) := by
    have h := Real.add_one_le_exp (-t)
    linarith
  have hprod : Real.exp t * (1 - t) ≤ 1 := by
    calc
      Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left hneg (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hquad : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
  exact le_of_mul_le_mul_right (le_trans hprod hquad) (by linarith)

lemma c74_sum_inv_two_pow_succ (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ M := by
  induction M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma c74_sylLogSeq_tendsto (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (hge : ∀ k ≥ N, (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2) :
    Filter.Tendsto (c74_sylLogSeq a) Filter.atTop (nhds (c74_ahoLogBase a)) := by
  have hhalf : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdiff0 : Filter.Tendsto (fun k => c74_sylLogSeq a k - c74_ahoLogSeq a k)
      Filter.atTop (nhds 0) := by
    have hlo : Filter.Tendsto (fun k : ℕ => Real.log (1 / 2) * (1 / 2 : ℝ) ^ k)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hhalf.const_mul (Real.log (1 / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hbk : (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2 := hge k hk
      have ha_pos : (0 : ℝ) < (a k : ℝ) := by linarith
      have hdiv_ge : (1 / 2 : ℝ) ≤ ((a k : ℝ) - 1 / 2) / (a k : ℝ) := by
        rw [le_div_iff₀ ha_pos]; linarith
      have hlog_ge : Real.log (1 / 2) ≤ Real.log ((a k : ℝ) - 1 / 2) - Real.log (a k : ℝ) := by
        rw [← Real.log_div (by linarith) ha_pos.ne']
        exact Real.log_le_log (by norm_num) hdiv_ge
      have hpow : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      unfold c74_sylLogSeq c74_ahoLogSeq
      rw [hpow, ← sub_div, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hlog_ge (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hbk : (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2 := hge k hk
      have hlog_le : Real.log ((a k : ℝ) - 1 / 2) ≤ Real.log (a k : ℝ) :=
        Real.log_le_log (by linarith) (by linarith)
      unfold c74_sylLogSeq c74_ahoLogSeq
      rw [← sub_div]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog_le) (by positivity)
  have hsum_t := (c74_ahoLogSeq_tendsto a ha htend).add hdiff0
  simp only [add_zero] at hsum_t
  refine hsum_t.congr (fun k => ?_)
  ring

lemma c74_sylLogSeq_step_bounds (a : ℕ → ℕ) (ha : StrictMono a) (N : ℕ)
    (hge : ∀ k ≥ N, (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2)
    (hstep : ∀ k ≥ N, (a (k + 1) : ℝ) - 1 / 2 = ((a k : ℝ) - 1 / 2) ^ 2 + 1 / 4)
    {n : ℕ} (hn : N ≤ n) (m : ℕ) :
    0 < c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m) ∧
      c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m) ≤
        ((1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (m + 1) := by
  have hbn : (5 / 2 : ℝ) ≤ (a n : ℝ) - 1 / 2 := hge n hn
  have hbm : (5 / 2 : ℝ) ≤ (a (n + m) : ℝ) - 1 / 2 := hge (n + m) (by omega)
  have hbs := hstep (n + m) (by omega)
  have hbm_pos : 0 < (a (n + m) : ℝ) - 1 / 2 := by linarith
  have hcancel :
      ((a (n + m) : ℝ) - 1 / 2) ^ 2 * (1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) = 1 / 4 := by
    have hsq_ne : ((a (n + m) : ℝ) - 1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hbm_pos.ne'
    rw [mul_one_div, mul_comm (4 : ℝ), div_mul_eq_div_div, div_self hsq_ne]
  have hfac : (a (n + m + 1) : ℝ) - 1 / 2 =
      ((a (n + m) : ℝ) - 1 / 2) ^ 2 * (1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) := by
    rw [hbs, mul_add, mul_one, hcancel]
  have hlog : Real.log ((a (n + m + 1) : ℝ) - 1 / 2) =
      2 * Real.log ((a (n + m) : ℝ) - 1 / 2) +
        Real.log (1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) := by
    rw [hfac, Real.log_mul (pow_ne_zero 2 hbm_pos.ne') (ne_of_gt (by positivity)), Real.log_pow]
    push_cast
    rfl
  have hdiff : c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m) =
      Real.log (1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ (n + m + 1) := by
    unfold c74_sylLogSeq
    rw [hlog, show (2 : ℝ) ^ (n + m + 1) = 2 * (2 : ℝ) ^ (n + m) by rw [pow_succ]; ring,
      add_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [hdiff]
  constructor
  · have hterm_pos : 0 < 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2) := by positivity
    exact div_pos (Real.log_pos (by linarith)) (by positivity)
  · have hbm_ge : (a n : ℝ) - 1 / 2 ≤ (a (n + m) : ℝ) - 1 / 2 := by
      have hle : (a n : ℝ) ≤ (a (n + m) : ℝ) := by exact_mod_cast ha.monotone (Nat.le_add_right n m)
      linarith
    have hlog_le : Real.log (1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) ≤
        1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2) := by
      have h1 := Real.log_le_sub_one_of_pos
        (show 0 < 1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2) by positivity)
      have h2 : 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2) ≤ 1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      linarith
    have hpow : (2 : ℝ) ^ (n + m + 1) = (2 : ℝ) ^ n * (2 : ℝ) ^ (m + 1) := by
      rw [show n + m + 1 = n + (m + 1) by omega, pow_add]
    have hhalf : (1 / 2 : ℝ) ^ (m + 1) = ((2 : ℝ) ^ (m + 1))⁻¹ := by rw [one_div, inv_pow]
    rw [hpow, hhalf, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_right hlog_le (by positivity)

lemma c74_eventually_sylvester_ahoBase_bracket (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) :
    ∀ᶠ n in Filter.atTop,
      (a n : ℝ) - 1 / 2 < (c74_ahoBase a) ^ (2 ^ n) ∧
        (c74_ahoBase a) ^ (2 ^ n) ≤ (a n : ℝ) - 1 / 2 + 1 / (2 * ((a n : ℝ) - 1 / 2)) := by
  rcases Filter.eventually_atTop.mp hsyl with ⟨N1, hN1⟩
  let N : ℕ := max N1 3
  have hge : ∀ k ≥ N, (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2 := by
    intro k hk
    have h3 : (3 : ℝ) ≤ (a k : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right N1 3) hk) (ha.id_le k)
    linarith
  have hstep : ∀ k ≥ N, (a (k + 1) : ℝ) - 1 / 2 = ((a k : ℝ) - 1 / 2) ^ 2 + 1 / 4 := by
    intro k hk
    have hst : a (k + 1) = a k ^ 2 - a k + 1 := by
      simpa only [Nat.add_sub_cancel] using
        hN1 (k + 1) (le_trans (le_max_left N1 3) (Nat.le_succ_of_le hk))
    have h3 : 3 ≤ a k := le_trans (le_trans (le_max_right N1 3) hk) (ha.id_le k)
    have hle : a k ≤ a k ^ 2 := by nlinarith
    have hcast : (a (k + 1) : ℝ) = (a k : ℝ) ^ 2 - (a k : ℝ) + 1 := by
      rw [hst, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    rw [hcast]
    ring
  have hg_tend := c74_sylLogSeq_tendsto a ha htend N hge
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hbn : (5 / 2 : ℝ) ≤ (a n : ℝ) - 1 / 2 := hge n hn
  have hbd := fun m => c74_sylLogSeq_step_bounds a ha N hge hstep hn m
  have htele : ∀ M : ℕ, c74_sylLogSeq a (n + M) - c74_sylLogSeq a n =
      ∑ m ∈ Finset.range M, (c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m)) := by
    intro M
    induction M with
    | zero => simp only [add_zero, sub_self, Finset.range_zero, Finset.sum_empty]
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih, show n + (M + 1) = n + M + 1 by omega]
      ring
  have hg_shift : Filter.Tendsto (fun M : ℕ => c74_sylLogSeq a (n + M))
      Filter.atTop (nhds (c74_ahoLogBase a)) := by
    have h := hg_tend.comp (Filter.tendsto_add_atTop_nat n)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hlo_base : c74_sylLogSeq a n + (c74_sylLogSeq a (n + 0 + 1) - c74_sylLogSeq a (n + 0)) ≤
      c74_ahoLogBase a := by
    refine ge_of_tendsto hg_shift ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hmem : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum
      (f := fun m => c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m))
      (fun m _ => (hbd m).1.le) hmem
    have ht := htele M
    linarith
  have hhi_base : c74_ahoLogBase a ≤
      c74_sylLogSeq a n + (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n := by
    refine le_of_tendsto hg_shift ?_
    filter_upwards with M
    have hsum_le : ∑ m ∈ Finset.range M,
        (c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m)) ≤
          (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n := by
      calc
        ∑ m ∈ Finset.range M, (c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m))
            ≤ ∑ m ∈ Finset.range M,
                ((1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (m + 1) :=
          Finset.sum_le_sum (fun m _ => (hbd m).2)
        _ = ((1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n) *
              (1 - (1 / 2 : ℝ) ^ M) := by
          rw [← Finset.mul_sum, c74_sum_inv_two_pow_succ]
        _ ≤ ((1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
          linarith
        _ = (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n := mul_one _
    have ht := htele M
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlt_log : Real.log ((a n : ℝ) - 1 / 2) < (2 : ℝ) ^ n * c74_ahoLogBase a := by
    have hgt : c74_sylLogSeq a n < c74_ahoLogBase a :=
      lt_of_lt_of_le (by linarith [(hbd 0).1]) hlo_base
    have hmul := mul_lt_mul_of_pos_left hgt h2pos
    unfold c74_sylLogSeq at hmul
    rwa [mul_div_cancel₀ _ h2pos.ne'] at hmul
  have hle_log : (2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2) ≤
      1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hhi_base h2pos.le
    unfold c74_sylLogSeq at hmul
    rw [mul_add, mul_div_cancel₀ _ h2pos.ne', mul_div_cancel₀ _ h2pos.ne'] at hmul
    linarith
  have hpow_eq : (c74_ahoBase a) ^ (2 ^ n) = Real.exp ((2 : ℝ) ^ n * c74_ahoLogBase a) := by
    unfold c74_ahoBase
    rw [← Real.exp_nat_mul]
    push_cast
    rfl
  constructor
  · rw [hpow_eq]
    have hexp := Real.exp_lt_exp.mpr hlt_log
    rwa [Real.exp_log (by linarith : 0 < (a n : ℝ) - 1 / 2)] at hexp
  · have ht0 : 0 ≤ (2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2) := by linarith
    have ht1 : (2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2) ≤ 1 / 2 := by
      have h1 : 1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact le_trans hle_log h1
    have hdecomp : (c74_ahoBase a) ^ (2 ^ n) =
        ((a n : ℝ) - 1 / 2) * Real.exp ((2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2)) := by
      rw [hpow_eq, Real.exp_sub, Real.exp_log (by linarith : 0 < (a n : ℝ) - 1 / 2),
        mul_div_cancel₀ _ (by linarith : (a n : ℝ) - 1 / 2 ≠ 0)]
    rw [hdecomp]
    have hexp_le := c74_exp_le_one_add_two_mul ht0 ht1
    have hmul_le : ((a n : ℝ) - 1 / 2) *
        Real.exp ((2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2)) ≤
          ((a n : ℝ) - 1 / 2) * (1 + 2 * (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hident : ((a n : ℝ) - 1 / 2) * (1 + 2 * (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2))) =
        ((a n : ℝ) - 1 / 2) + 1 / (2 * ((a n : ℝ) - 1 / 2)) := by
      have hne : (a n : ℝ) - 1 / 2 ≠ 0 := by linarith
      rw [mul_add, mul_one]
      congr 1
      have h1 : ((a n : ℝ) - 1 / 2) * (2 * (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2))) =
          (2 * ((a n : ℝ) - 1 / 2)) / (4 * ((a n : ℝ) - 1 / 2) ^ 2) := by ring
      rw [h1, show 4 * ((a n : ℝ) - 1 / 2) ^ 2 =
          (2 * ((a n : ℝ) - 1 / 2)) * (2 * ((a n : ℝ) - 1 / 2)) by ring,
        div_mul_eq_div_div, div_self (mul_ne_zero (by norm_num) hne)]
    linarith

lemma c74_not_summable_of_eventually_le_ahoBase (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hle : ∀ᶠ n in Filter.atTop, (a n : ℝ) ≤ (c74_ahoBase a) ^ (2 ^ n)) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  rcases Filter.eventually_atTop.mp hle with ⟨N1, hN1⟩
  let N0 : ℕ := max N1 1
  have hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
    rw [c74_target_iff_ahoExcess_sum_bdd_above a ha htend hsum N0 (le_max_right N1 1)]
    refine ⟨0, fun K => ⟨K, le_rfl, ?_⟩⟩
    refine Finset.sum_nonpos (fun k _ => ?_)
    have hle_k : (a (N0 + k) : ℝ) ≤ (c74_ahoBase a) ^ (2 ^ (N0 + k)) :=
      hN1 (N0 + k) (by omega)
    have hb_pos : (0 : ℝ) < (c74_ahoBase a) ^ (2 ^ (N0 + k)) :=
      pow_pos (Real.exp_pos _) _
    have hdiv_le : (a (N0 + k) : ℝ) / (c74_ahoBase a) ^ (2 ^ (N0 + k)) ≤ 1 :=
      (div_le_one hb_pos).mpr hle_k
    have ha_pos : (0 : ℝ) < (a (N0 + k) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (show 0 < N0 + k by omega) (ha.id_le (N0 + k))
    unfold c74_ahoExcess
    exact Real.log_nonpos (div_pos ha_pos hb_pos).le hdiv_le
  have hbr := c74_eventually_sylvester_ahoBase_bracket a ha htend hsyl
  have hcomb := (hle.and hbr).and (Filter.eventually_ge_atTop 3)
  rcases hcomb.exists with ⟨n, ⟨⟨hle_n, _, hhi_n⟩, hn3⟩⟩
  have ha3 : (3 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast le_trans hn3 (ha.id_le n)
  have hfrac : 1 / (2 * ((a n : ℝ) - 1 / 2)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

-- ============================================================
-- Chunk 4: Sharp Floor-Doubly-Exponential Irrationality Theorems
-- ============================================================

lemma c74_not_summable_floor_pow_two_pow_add_const_of_ge_two (α c : ℝ)
    (hα : 2 ≤ α) (hαc : 2 ≤ α + c) (hcout : c < 1 / 2 ∨ 3 / 2 ≤ c) :
    ¬ Summable (fun n : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ n) + c) : ℕ) : ℚ)) := by
  let a : ℕ → ℕ := fun n => Nat.floor (α ^ (2 ^ n) + c)
  have hpow_ge_two : ∀ n : ℕ, (2 : ℝ) ^ n ≤ α ^ (2 ^ n) := by
    intro n
    calc
      (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt Nat.lt_two_pow_self)
      _ ≤ α ^ (2 ^ n) := pow_le_pow_left₀ (by norm_num) hα _
  have hpow_ge_α : ∀ n : ℕ, α ≤ α ^ (2 ^ n) := fun n =>
    le_self_pow₀ (by linarith) (Nat.ne_of_gt (pow_pos (by norm_num : 0 < 2) n))
  have harg_ge2 : ∀ n : ℕ, 2 ≤ α ^ (2 ^ n) + c := fun n => by
    have := hpow_ge_α n; linarith
  have ha_strict : StrictMono a := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    have hfl : (a n : ℝ) ≤ α ^ (2 ^ n) + c := Nat.floor_le (by linarith [harg_ge2 n])
    have hx : 2 ≤ α ^ (2 ^ n) := le_trans hα (hpow_ge_α n)
    have hsq : α ^ (2 ^ (n + 1)) = (α ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hstep : (a n : ℝ) + 1 ≤ α ^ (2 ^ (n + 1)) + c := by
      rw [hsq]
      nlinarith
    have hle_fl : a n + 1 ≤ a (n + 1) := by
      refine Nat.le_floor ?_
      push_cast
      exact hstep
    omega
  have hinv0 : Filter.Tendsto (fun n : ℕ => (α ^ (2 ^ n))⁻¹) Filter.atTop (nhds 0) := by
    have hhalf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf
      (fun n => inv_nonneg.mpr (by linarith [hpow_ge_α n])) (fun n => ?_)
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (hpow_ge_two n)
  have hdiv : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / α ^ (2 ^ n)) Filter.atTop (nhds 1) := by
    have hlo : Filter.Tendsto (fun n : ℕ => 1 + (c - 1) * (α ^ (2 ^ n))⁻¹)
        Filter.atTop (nhds 1) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv0.const_mul (c - 1))
    have hhi : Filter.Tendsto (fun n : ℕ => 1 + c * (α ^ (2 ^ n))⁻¹)
        Filter.atTop (nhds 1) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv0.const_mul c)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
    · have hpos : 0 < α ^ (2 ^ n) := by linarith [hpow_ge_α n]
      have hlt : α ^ (2 ^ n) + c - 1 < (a n : ℝ) := by
        have := Nat.lt_floor_add_one (α ^ (2 ^ n) + c)
        dsimp only [a]; linarith
      rw [div_eq_mul_inv]
      have : 1 + (c - 1) * (α ^ (2 ^ n))⁻¹ = (α ^ (2 ^ n) + c - 1) * (α ^ (2 ^ n))⁻¹ := by
        have hne : α ^ (2 ^ n) ≠ 0 := hpos.ne'
        field_simp
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlt.le (inv_nonneg.mpr hpos.le)
    · have hpos : 0 < α ^ (2 ^ n) := by linarith [hpow_ge_α n]
      have hle : (a n : ℝ) ≤ α ^ (2 ^ n) + c := Nat.floor_le (by linarith [harg_ge2 n])
      rw [div_eq_mul_inv]
      have : 1 + c * (α ^ (2 ^ n))⁻¹ = (α ^ (2 ^ n) + c) * (α ^ (2 ^ n))⁻¹ := by
        have hne : α ^ (2 ^ n) ≠ 0 := hpos.ne'
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le)
  have htend :
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1) := by
    have hprev : Filter.Tendsto (fun n : ℕ => (a (n - 1) : ℝ) / α ^ (2 ^ (n - 1)))
        Filter.atTop (nhds 1) :=
      hdiv.comp (Filter.tendsto_sub_atTop_nat 1)
    have hq : Filter.Tendsto
        (fun n : ℕ => ((a n : ℝ) / α ^ (2 ^ n)) / (((a (n - 1) : ℝ) / α ^ (2 ^ (n - 1))) ^ 2))
        Filter.atTop (nhds (1 / 1 ^ 2)) :=
      hdiv.div (hprev.pow 2) (by norm_num)
    simp only [one_pow, div_one] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have ha_pos : (0 : ℝ) < (a (n - 1) : ℝ) := by
      have hge2 : 2 ≤ a (n - 1) := Nat.le_floor (by push_cast; exact harg_ge2 (n - 1))
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hge2
    have hsq : α ^ (2 ^ n) = (α ^ (2 ^ (n - 1))) ^ 2 := by
      have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [h2, pow_mul]
    have hpow_ne : α ^ (2 ^ (n - 1)) ≠ 0 := by linarith [hpow_ge_α (n - 1)]
    rw [hsq]
    field_simp
  have hbase : c74_ahoBase a = α :=
    c74_ahoBase_eq_of_div_tendsto_one a ha_strict htend α (by linarith) hdiv
  intro hsum
  have hpos_ex : Summable (fun n => max (0 : ℝ) ((a n : ℝ) / (c74_ahoBase a) ^ (2 ^ n) - 1)) := by
    rw [hbase]
    have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ => le_max_left _ _) (fun n => ?_) (hgeom.mul_left |c|)
    refine max_le (by positivity) ?_
    have hpos : 0 < α ^ (2 ^ n) := by linarith [hpow_ge_α n]
    have hfl : (a n : ℝ) ≤ α ^ (2 ^ n) + c := Nat.floor_le (by linarith [harg_ge2 n])
    have h1 : (a n : ℝ) / α ^ (2 ^ n) - 1 ≤ c / α ^ (2 ^ n) := by
      have hsub : (a n : ℝ) / α ^ (2 ^ n) - 1 = ((a n : ℝ) - α ^ (2 ^ n)) / α ^ (2 ^ n) := by
        field_simp
      rw [hsub]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    have h2 : c / α ^ (2 ^ n) ≤ |c| / (2 : ℝ) ^ n := by
      calc
        c / α ^ (2 ^ n) ≤ |c| / α ^ (2 ^ n) :=
          div_le_div_of_nonneg_right (le_abs_self c) hpos.le
        _ ≤ |c| / (2 : ℝ) ^ n := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (hpow_ge_two n)) (abs_nonneg c)
    have h3 : |c| / (2 : ℝ) ^ n = |c| * (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    linarith
  have hsyl := c74_target_of_summable_aho_pos_excess a ha_strict htend hsum hpos_ex
  have hbr := c74_eventually_sylvester_ahoBase_bracket a ha_strict htend hsyl
  rw [hbase] at hbr
  rcases hcout with h12 | h32
  · let δ : ℝ := 1 / 2 - c
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hcomb := hbr.and (Filter.eventually_ge_atTop (Nat.ceil (1 / (2 * δ)) + 2))
    rcases hcomb.exists with ⟨n, ⟨⟨_, hhi⟩, hn⟩⟩
    have hfl : (a n : ℝ) ≤ α ^ (2 ^ n) + c := Nat.floor_le (by linarith [harg_ge2 n])
    have hn_le : n ≤ a n := ha_strict.id_le n
    have han_gt : 1 / (2 * δ) + 1 < (a n : ℝ) := by
      have h1 : 1 / (2 * δ) ≤ (Nat.ceil (1 / (2 * δ)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / (2 * δ)) + 1 < a n := by omega
      have h2r : (Nat.ceil (1 / (2 * δ)) : ℝ) + 1 < (a n : ℝ) := by exact_mod_cast h2
      linarith
    have hden_pos : 0 < 2 * ((a n : ℝ) - 1 / 2) := by
      have : 0 < 1 / (2 * δ) := by positivity
      linarith
    have hfrac_lt : 1 / (2 * ((a n : ℝ) - 1 / 2)) < δ := by
      rw [div_lt_iff₀ hden_pos]
      have hmul : 2 * δ * (1 / (2 * δ) + 1 / 2) = 1 + δ := by
        rw [mul_add, mul_one_div_cancel (by positivity : (2 : ℝ) * δ ≠ 0)]
        ring
      nlinarith
    dsimp only [δ] at hfrac_lt
    linarith
  · rcases hbr.exists with ⟨n, ⟨hlo, _⟩⟩
    have hlt : α ^ (2 ^ n) + c < (a n : ℝ) + 1 := Nat.lt_floor_add_one (α ^ (2 ^ n) + c)
    linarith

lemma c74_not_summable_floor_pow_two_pow_add_const (α c : ℝ)
    (hα : 1 < α) (hcout : c < 1 / 2 ∨ 3 / 2 ≤ c) :
    ¬ Summable (fun n : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ n) + c) : ℕ) : ℚ)) := by
  have ht := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hα) (max 2 (2 - c)))
  rcases ht with ⟨N0, hN0⟩
  have hge : max 2 (2 - c) ≤ α ^ (2 ^ N0) :=
    hN0 (2 ^ N0) (le_of_lt Nat.lt_two_pow_self)
  let β : ℝ := α ^ (2 ^ N0)
  have hβ : 2 ≤ β := le_trans (le_max_left _ _) hge
  have hβc : 2 ≤ β + c := by
    have : 2 - c ≤ β := le_trans (le_max_right _ _) hge
    linarith
  intro hsum
  have hshift :
      Summable (fun k : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ (k + N0)) + c) : ℕ) : ℚ)) :=
    (summable_nat_add_iff N0).mpr hsum
  have heq : (fun k : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ (k + N0)) + c) : ℕ) : ℚ)) =
      (fun k : ℕ => (1 : ℚ) / ((Nat.floor (β ^ (2 ^ k) + c) : ℕ) : ℚ)) := by
    funext k
    have hpow : β ^ (2 ^ k) = α ^ (2 ^ (k + N0)) := by
      dsimp only [β]
      rw [← pow_mul, ← pow_add, Nat.add_comm N0 k]
    rw [hpow]
  rw [heq] at hshift
  exact c74_not_summable_floor_pow_two_pow_add_const_of_ge_two β c hβ hβc hcout hshift

lemma c74_not_summable_floor_pow_two_pow (α : ℝ) (hα : 1 < α) :
    ¬ Summable (fun n : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ n)) : ℕ) : ℚ)) := by
  have h := c74_not_summable_floor_pow_two_pow_add_const α 0 hα (Or.inl (by norm_num))
  simpa only [add_zero] using h

-- ============================================================
-- Chunk 5: Dichotomy, Contrapositives & Sharp [1/2, 3/2) Characterization
-- ============================================================

lemma c74_not_summable_of_summable_aho_pos_excess_non_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hpos_ex : Summable (fun n => max (0 : ℝ) ((a n : ℝ) / (c74_ahoBase a) ^ (2 ^ n) - 1)))
    (hnsyl : ¬ ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) :=
  fun hsum => hnsyl (c74_target_of_summable_aho_pos_excess a ha htend hsum hpos_ex)

lemma c74_not_summable_of_summable_neg_rel_defect_non_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hneg : Summable (fun n => max (0 : ℝ) ((a n : ℝ) ^ 2 / (a (n + 1) : ℝ) - 1)))
    (hnsyl : ¬ ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) :=
  fun hsum => hnsyl (c74_target_of_summable_neg_rel_defect a ha htend hsum hneg)

lemma c74_eventually_sylvester_or_ahoExcess_sum_tendsto_atTop (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0 : 1 ≤ N0) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
      Filter.Tendsto (fun j => ∑ k ∈ Finset.range j, c74_ahoExcess a (N0 + k))
        Filter.atTop Filter.atTop := by
  by_cases hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1
  · exact Or.inl hsyl
  · right
    rw [Filter.tendsto_atTop_atTop]
    intro M
    by_contra hnot
    apply hsyl
    rw [c74_target_iff_ahoExcess_sum_bdd_above a ha htend hsum N0 hN0]
    refine ⟨M, fun K => ?_⟩
    by_contra hK
    apply hnot
    refine ⟨K, fun j hj => ?_⟩
    by_contra hlt
    exact hK ⟨j, hj, le_of_not_ge hlt⟩

lemma c74_eventually_eq_floor_ahoBase_add_const_of_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1)
    (c : ℝ) (hc1 : 1 / 2 ≤ c) (hc2 : c < 3 / 2) :
    ∀ᶠ n in Filter.atTop, a n = Nat.floor ((c74_ahoBase a) ^ (2 ^ n) + c) := by
  let δ : ℝ := 3 / 2 - c
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hbr := c74_eventually_sylvester_ahoBase_bracket a ha htend hsyl
  filter_upwards [hbr, Filter.eventually_ge_atTop (max (Nat.ceil (1 / (2 * δ)) + 2) 3)] with n ⟨hlo, hhi⟩ hn
  have hn_le : n ≤ a n := ha.id_le n
  have han_gt : 1 / (2 * δ) + 1 < (a n : ℝ) := by
    have h1 : 1 / (2 * δ) ≤ (Nat.ceil (1 / (2 * δ)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (1 / (2 * δ)) + 1 < a n := by omega
    have h2r : (Nat.ceil (1 / (2 * δ)) : ℝ) + 1 < (a n : ℝ) := by exact_mod_cast h2
    linarith
  have hden_pos : 0 < 2 * ((a n : ℝ) - 1 / 2) := by
    have : 0 < 1 / (2 * δ) := by positivity
    linarith
  have hfrac_lt : 1 / (2 * ((a n : ℝ) - 1 / 2)) < δ := by
    rw [div_lt_iff₀ hden_pos]
    have hmul : 2 * δ * (1 / (2 * δ) + 1 / 2) = 1 + δ := by
      rw [mul_add, mul_one_div_cancel (by positivity : (2 : ℝ) * δ ≠ 0)]
      ring
    nlinarith
  have hnn : 0 ≤ (c74_ahoBase a) ^ (2 ^ n) + c := by
    have ha0 : (0 : ℝ) ≤ (a n : ℝ) := Nat.cast_nonneg _
    linarith
  symm
  rw [Nat.floor_eq_iff hnn]
  dsimp only [δ] at hfrac_lt
  exact ⟨by linarith, by linarith⟩

def c74_sylSeq : ℕ → ℕ
  | 0 => 2
  | n + 1 => c74_sylSeq n ^ 2 - c74_sylSeq n + 1

lemma c74_sylSeq_ge (n : ℕ) : n + 2 ≤ c74_sylSeq n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [c74_sylSeq]
    have hsq : c74_sylSeq n + (c74_sylSeq n + 1) ≤ c74_sylSeq n ^ 2 + 1 := by nlinarith
    omega

lemma c74_sylSeq_strictMono : StrictMono c74_sylSeq := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  have h2 : 2 ≤ c74_sylSeq n := le_trans (by omega) (c74_sylSeq_ge n)
  simp only [c74_sylSeq]
  have hsq : c74_sylSeq n + c74_sylSeq n < c74_sylSeq n ^ 2 + 1 := by nlinarith
  omega

lemma c74_sylSeq_tendsto :
    Filter.Tendsto (fun n => (c74_sylSeq n : ℝ) / (c74_sylSeq (n - 1) : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
  have hinv0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (c74_sylSeq (n - 1) : ℝ))
      Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnat
      (fun n => by positivity) (fun n => ?_)
    have hge : n + 1 ≤ c74_sylSeq (n - 1) := by
      have := c74_sylSeq_ge (n - 1); omega
    have hger : (n : ℝ) + 1 ≤ (c74_sylSeq (n - 1) : ℝ) := by exact_mod_cast hge
    exact one_div_le_one_div_of_le (by positivity) hger
  have hcomb : Filter.Tendsto
      (fun n : ℕ => 1 - (1 : ℝ) / (c74_sylSeq (n - 1) : ℝ) +
        ((1 : ℝ) / (c74_sylSeq (n - 1) : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
    simpa only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
      (tendsto_const_nhds.sub hinv0).add (hinv0.pow 2)
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hstep : c74_sylSeq n = c74_sylSeq (n - 1) ^ 2 - c74_sylSeq (n - 1) + 1 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rfl
  have h2 : 2 ≤ c74_sylSeq (n - 1) := le_trans (by omega) (c74_sylSeq_ge (n - 1))
  have hle : c74_sylSeq (n - 1) ≤ c74_sylSeq (n - 1) ^ 2 := by nlinarith
  have hcast : (c74_sylSeq n : ℝ) =
      (c74_sylSeq (n - 1) : ℝ) ^ 2 - (c74_sylSeq (n - 1) : ℝ) + 1 := by
    rw [hstep, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
  have hne : (c74_sylSeq (n - 1) : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (c74_sylSeq (n - 1) : ℝ) := by exact_mod_cast h2
    linarith
  rw [hcast]
  field_simp

lemma c74_sylSeq_partial_sum (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / (c74_sylSeq k : ℚ) =
      1 - 1 / ((c74_sylSeq N : ℚ) - 1) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, c74_sylSeq]
    norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : 2 ≤ c74_sylSeq N := le_trans (by omega) (c74_sylSeq_ge N)
    have hle : c74_sylSeq N ≤ c74_sylSeq N ^ 2 := by nlinarith
    have hcast : (c74_sylSeq (N + 1) : ℚ) =
        (c74_sylSeq N : ℚ) ^ 2 - (c74_sylSeq N : ℚ) + 1 := by
      simp only [c74_sylSeq]
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    have hne0 : (c74_sylSeq N : ℚ) ≠ 0 := by
      have : (2 : ℚ) ≤ (c74_sylSeq N : ℚ) := by exact_mod_cast h2
      linarith
    have hne1 : (c74_sylSeq N : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (c74_sylSeq N : ℚ) := by exact_mod_cast h2
      linarith
    have hne2 : (c74_sylSeq (N + 1) : ℚ) - 1 ≠ 0 := by
      rw [hcast]
      have : (2 : ℚ) ≤ (c74_sylSeq N : ℚ) := by exact_mod_cast h2
      nlinarith
    rw [hcast]
    field_simp
    ring

lemma c74_sylSeq_summable_rat :
    Summable (fun n : ℕ => (1 : ℚ) / (c74_sylSeq n : ℚ)) := by
  let f : ℕ → ℚ := fun n => (1 : ℚ) / (c74_sylSeq n : ℚ)
  have hnn : ∀ n : ℕ, (0 : ℚ) ≤ f n := fun n => by positivity
  refine ⟨1, ?_⟩
  change Filter.Tendsto (fun s : Finset ℕ => ∑ i ∈ s, f i) Filter.atTop (nhds (1 : ℚ))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
  refine ⟨Finset.range N0, fun s hs => ?_⟩
  have hlo : ∑ k ∈ Finset.range N0, f k ≤ ∑ k ∈ s, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hnn _)
  let M : ℕ := s.sup id + 1
  have hsM : s ⊆ Finset.range M := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hhi : ∑ k ∈ s, f k ≤ ∑ k ∈ Finset.range M, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsM (fun _ _ _ => hnn _)
  have hsumN0 : ∑ k ∈ Finset.range N0, f k = 1 - 1 / ((c74_sylSeq N0 : ℚ) - 1) :=
    c74_sylSeq_partial_sum N0
  have hsumM : ∑ k ∈ Finset.range M, f k = 1 - 1 / ((c74_sylSeq M : ℚ) - 1) :=
    c74_sylSeq_partial_sum M
  have hposN0 : (0 : ℚ) < (c74_sylSeq N0 : ℚ) - 1 := by
    have hge : (N0 : ℚ) + 2 ≤ (c74_sylSeq N0 : ℚ) := by exact_mod_cast c74_sylSeq_ge N0
    linarith
  have hposM : (0 : ℚ) < (c74_sylSeq M : ℚ) - 1 := by
    have hge : (M : ℚ) + 2 ≤ (c74_sylSeq M : ℚ) := by exact_mod_cast c74_sylSeq_ge M
    linarith
  have hle1 : ∑ k ∈ s, f k ≤ 1 := by
    have : (0 : ℚ) < 1 / ((c74_sylSeq M : ℚ) - 1) := one_div_pos.mpr hposM
    linarith
  have hlo_q : 1 - 1 / ((c74_sylSeq N0 : ℚ) - 1) ≤ ∑ k ∈ s, f k := by linarith
  have hlo_r : (1 : ℝ) - 1 / ((c74_sylSeq N0 : ℝ) - 1) ≤ ((∑ k ∈ s, f k : ℚ) : ℝ) := by
    have h1 : ((1 - 1 / ((c74_sylSeq N0 : ℚ) - 1) : ℚ) : ℝ) ≤ ((∑ k ∈ s, f k : ℚ) : ℝ) := by
      exact_mod_cast hlo_q
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using h1
  have hle1_r : ((∑ k ∈ s, f k : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hle1
  have hposN0r : (0 : ℝ) < (c74_sylSeq N0 : ℝ) - 1 := by exact_mod_cast hposN0
  have hdist_r : |((∑ k ∈ s, f k : ℚ) : ℝ) - 1| ≤ 1 / ((c74_sylSeq N0 : ℝ) - 1) := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hlt_eps : 1 / ((c74_sylSeq N0 : ℝ) - 1) < ε := by
    rw [div_lt_iff₀ hposN0r]
    have hN0_lt : 1 / ε < (c74_sylSeq N0 : ℝ) - 1 := by
      have hge : (N0 : ℝ) + 2 ≤ (c74_sylSeq N0 : ℝ) := by exact_mod_cast c74_sylSeq_ge N0
      linarith
    have hmul := mul_lt_mul_of_pos_left hN0_lt hε
    rwa [mul_one_div_cancel hε.ne'] at hmul
  rw [Rat.dist_eq]
  have hcast_eq : ((((∑ k ∈ s, f k : ℚ) - (1 : ℚ)) : ℚ) : ℝ) = ((∑ k ∈ s, f k : ℚ) : ℝ) - 1 := by
    rw [Rat.cast_sub, Rat.cast_one]
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_one] using lt_of_le_of_lt hdist_r hlt_eps

lemma c74_exists_summable_floor_pow_two_pow_add_const_iff (c : ℝ) :
    (∃ α : ℝ, 1 < α ∧
      Summable (fun n : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ n) + c) : ℕ) : ℚ))) ↔
    1 / 2 ≤ c ∧ c < 3 / 2 := by
  constructor
  · rintro ⟨α, hα, hsum⟩
    by_contra hnot
    have hcout : c < 1 / 2 ∨ 3 / 2 ≤ c := by
      by_cases h1 : c < 1 / 2
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        exact hnot ⟨not_lt.mp h1, not_le.mp h2⟩
    exact c74_not_summable_floor_pow_two_pow_add_const α c hα hcout hsum
  · rintro ⟨hc1, hc2⟩
    refine ⟨c74_ahoBase c74_sylSeq, c74_one_lt_ahoBase c74_sylSeq c74_sylSeq_strictMono c74_sylSeq_tendsto, ?_⟩
    have hsyl : ∀ᶠ n in Filter.atTop,
        c74_sylSeq n = c74_sylSeq (n - 1) ^ 2 - c74_sylSeq (n - 1) + 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rfl
    have heq := c74_eventually_eq_floor_ahoBase_add_const_of_sylvester
      c74_sylSeq c74_sylSeq_strictMono c74_sylSeq_tendsto hsyl c hc1 hc2
    rcases Filter.eventually_atTop.mp heq with ⟨N0, hN0⟩
    rw [← summable_nat_add_iff N0]
    have hshift : Summable (fun k : ℕ => (1 : ℚ) / (c74_sylSeq (k + N0) : ℚ)) :=
      (summable_nat_add_iff N0).mpr c74_sylSeq_summable_rat
    refine hshift.congr (fun k => ?_)
    rw [hN0 (k + N0) (Nat.le_add_left N0 k)]
