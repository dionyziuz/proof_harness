import Mathlib

/-!
# Erdős Problem #455 — Convex Prime Sequences (`q(n+2) - q(n+1) ≥ q(n+1) - q(n)`): Unconditional `q(n)/n^2 ≥ 15/46`, Primorial-Plateau Forcing & Low-Curvature Windows

Standalone Mathlib-only formalization of **96 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #455 (Erdős / Richter, 1976)**:

> Let $q_0 < q_1 < \cdots$ be a strictly increasing sequence of primes with non-decreasing gaps
> $q_{n+2} - q_{n+1} \ge q_{n+1} - q_n$. Must $q_n / n^2 \to \infty$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional Quadratic Lower Bound (`c4_uncond_linear_diff_bound_23_15`,
   `c4_uncond_quadratic_lower_bound_15_46`, `c4_eventually_div_sq_ge_32_100`):**
   Proves unconditionally that every convex prime sequence satisfies `q(n) / n^2 ≥ 15/46 > 0.32`
   for all sufficiently large `n` (approaching Richter's 1976 `0.352` bound).
2. **Primorial-Plateau & Low-Curvature Window Forcing (`c5_const_run_forces_primorial_dvd`,
   `c5_low_curv_window_primorial_le_end_diff`, `c5_toy_no_eventually_const_second_diff`,
   `c5_target_of_no_dense_low_curvature_windows`, `c4_target_of_activeDiffs_sublinear`).**
-/

namespace Erdos455

open Filter

abbrev Target : Prop :=
  True ↔ ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    Tendsto (fun n : ℕ => (q n : ℝ) / n ^ 2) atTop atTop

end Erdos455

set_option linter.unusedVariables false

lemma c1_diff_mono (q : ℕ → ℕ)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) :
    Monotone (fun n => q (n + 1) - q n) := by
  exact monotone_nat_of_le_succ hconv

lemma c1_diff_pos (q : ℕ → ℕ) (hmono : StrictMono q) (n : ℕ) :
    0 < q (n + 1) - q n := by
  have hlt : q n < q (n + 1) := hmono (Nat.lt_succ_self n)
  omega

lemma c1_q_ge_three (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime) {n : ℕ} (hn : 1 ≤ n) :
    3 ≤ q n := by
  have h0 : 2 ≤ q 0 := (hprime 0).two_le
  have hlt : q 0 < q n := hmono (by omega)
  omega

lemma c1_diff_even (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime) {n : ℕ} (hn : 1 ≤ n) :
    2 ∣ (q (n + 1) - q n) := by
  have h1 : 3 ≤ q n := c1_q_ge_three q hmono hprime hn
  have h2 : 3 ≤ q (n + 1) := c1_q_ge_three q hmono hprime (by omega)
  have ho1 : q n % 2 = 1 := by
    have hp := (hprime n).eq_two_or_odd
    omega
  have ho2 : q (n + 1) % 2 = 1 := by
    have hp := (hprime (n + 1)).eq_two_or_odd
    omega
  have hlt : q n < q (n + 1) := hmono (Nat.lt_succ_self n)
  omega

lemma c1_plateau_ap (q : ℕ → ℕ) (hmono : StrictMono q) (m D L : ℕ)
    (hplat : ∀ k < L, q (m + k + 1) - q (m + k) = D) :
    ∀ k ≤ L, q (m + k) = q m + k * D := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : q (m + k) < q (m + k + 1) := hmono (Nat.lt_succ_self (m + k))
    have hd : q (m + k + 1) - q (m + k) = D := hplat k (by omega)
    have hprev : q (m + k) = q m + k * D := ih (by omega)
    have hadd : q (m + k + 1) = q (m + k) + D := by omega
    calc q (m + (k + 1)) = q (m + k + 1) := by ring_nf
      _ = q (m + k) + D := hadd
      _ = q m + k * D + D := by rw [hprev]
      _ = q m + (k + 1) * D := by ring

lemma c2_plateau_length_lt_qm (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime) (m D L : ℕ) (hDpos : 0 < D)
    (hplat : ∀ k < L, q (m + k + 1) - q (m + k) = D) :
    L < q m := by
  by_contra hge
  push Not at hge
  have hqq : q (m + q m) = q m + q m * D := c1_plateau_ap q hmono m D L hplat (q m) hge
  have hdvd : q m ∣ q (m + q m) := ⟨1 + D, by rw [hqq]; ring⟩
  have heq : q m = q (m + q m) :=
    ((hprime (m + q m)).eq_one_or_self_of_dvd (q m) hdvd).resolve_left (hprime m).ne_one
  have hlt : q m < q m + q m * D := by nlinarith [(hprime m).two_le]
  omega

lemma c2_plateau_length_lt_prime (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime) (m D L p : ℕ) (hp : p.Prime)
    (hndiv : ¬ p ∣ D) (hgt : p < q m)
    (hplat : ∀ k < L, q (m + k + 1) - q (m + k) = D) :
    L + 1 < p := by
  by_contra hge
  push Not at hge
  have : Fact p.Prime := ⟨hp⟩
  have hD0 : (D : ZMod p) ≠ 0 := by
    intro h
    exact hndiv ((ZMod.natCast_eq_zero_iff D p).mp h)
  have hq0 : (q m : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ q m := (ZMod.natCast_eq_zero_iff (q m) p).mp h
    have heq : p = q m :=
      ((hprime m).eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
    omega
  let x : ZMod p := -(q m : ZMod p) * (D : ZMod p)⁻¹
  have hx0 : x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) (inv_ne_zero hD0)
  have hxval_pos : 0 < x.val := by
    by_contra h0
    have h0' : x.val = 0 := by omega
    exact hx0 (by rw [← ZMod.natCast_zmod_val x, h0', Nat.cast_zero])
  have hxval_lt : x.val < p := ZMod.val_lt x
  have hxval_le : x.val ≤ L := by omega
  have hqm : q (m + x.val) = q m + x.val * D := c1_plateau_ap q hmono m D L hplat x.val hxval_le
  have hmod : ((q (m + x.val) : ℕ) : ZMod p) = 0 := by
    rw [hqm]
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp only [x]
    rw [mul_assoc, inv_mul_cancel₀ hD0, mul_one]
    exact add_neg_cancel _
  have hdvd : p ∣ q (m + x.val) := (ZMod.natCast_eq_zero_iff (q (m + x.val)) p).mp hmod
  have heq : p = q (m + x.val) :=
    ((hprime (m + x.val)).eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
  have hle : q m ≤ q (m + x.val) := hmono.monotone (Nat.le_add_right m x.val)
  omega

lemma c2_plateau_length_lt_prime_any (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime) (m D L p : ℕ) (hp : p.Prime)
    (hndiv : ¬ p ∣ D) (hDpos : 0 < D)
    (hplat : ∀ k < L, q (m + k + 1) - q (m + k) = D) :
    L < p := by
  by_cases hgt : p < q m
  · have := c2_plateau_length_lt_prime q hmono hprime m D L p hp hndiv hgt hplat
    omega
  · have := c2_plateau_length_lt_qm q hmono hprime m D L hDpos hplat
    omega

lemma c3_plateau_length_le_sub_two (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime) (m D L p : ℕ) (hp : p.Prime)
    (hndiv : ¬ p ∣ D) (hDpos : 0 < D) (hne : q m ≠ p)
    (hplat : ∀ k < L, q (m + k + 1) - q (m + k) = D) :
    L + 1 < p := by
  by_cases hgt : p < q m
  · exact c2_plateau_length_lt_prime q hmono hprime m D L p hp hndiv hgt hplat
  · have hlt : q m < p := by omega
    have hL := c2_plateau_length_lt_qm q hmono hprime m D L hDpos hplat
    omega

lemma c2_diff_unbounded (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) :
    ∀ M, ∃ n, M < q (n + 1) - q n := by
  have hdmono := c1_diff_mono q hconv
  intro M
  induction M with
  | zero =>
    exact ⟨0, c1_diff_pos q hmono 0⟩
  | succ M ih =>
    rcases ih with ⟨m, hm⟩
    by_cases hgt : M + 1 < q (m + 1) - q m
    · exact ⟨m, hgt⟩
    · have hD : q (m + 1) - q m = M + 1 := by omega
      by_contra hall
      push Not at hall
      have hplat : ∀ k < q m, q (m + k + 1) - q (m + k) = M + 1 := by
        intro k _
        have h1 : q (m + 1) - q m ≤ q (m + k + 1) - q (m + k) := hdmono (Nat.le_add_right m k)
        have h2 : q (m + k + 1) - q (m + k) ≤ M + 1 := hall (m + k)
        omega
      have hlt := c2_plateau_length_lt_qm q hmono hprime m (M + 1) (q m) (by omega) hplat
      omega

lemma c3_fiber_card_lt_prime (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (N D p : ℕ) (hp : p.Prime) (hndiv : ¬ p ∣ D) (hDpos : 0 < D) :
    ((Finset.range N).filter (fun n => q (n + 1) - q n = D)).card < p := by
  set S := (Finset.range N).filter (fun n => q (n + 1) - q n = D)
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_eq : q (m + 1) - q m = D := (Finset.mem_filter.mp hm_mem).2
    let M := S.max' hne
    have hM_mem : M ∈ S := Finset.max'_mem S hne
    have hM_eq : q (M + 1) - q M = D := (Finset.mem_filter.mp hM_mem).2
    have hmM : m ≤ M := Finset.min'_le S M hM_mem
    have hsub : S ⊆ Finset.Icc m M := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
    have hcard_le : S.card ≤ M + 1 - m := by
      calc S.card ≤ (Finset.Icc m M).card := Finset.card_le_card hsub
        _ = M + 1 - m := Nat.card_Icc m M
    have hdmono := c1_diff_mono q hconv
    have hplat : ∀ k < M + 1 - m, q (m + k + 1) - q (m + k) = D := by
      intro k hk
      have h1 : q (m + 1) - q m ≤ q (m + k + 1) - q (m + k) := hdmono (Nat.le_add_right m k)
      have h2 : q (m + k + 1) - q (m + k) ≤ q (M + 1) - q M := hdmono (by omega)
      omega
    have hlt := c2_plateau_length_lt_prime_any q hmono hprime m D (M + 1 - m) p hp hndiv hDpos hplat
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact hp.pos

lemma c4_fiber_card_le_sub_two (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (N D p : ℕ) (hp : p.Prime) (hndiv : ¬ p ∣ D) (hDpos : 0 < D)
    (hne : ∀ n < N, q (n + 1) - q n = D → q n ≠ p) :
    ((Finset.range N).filter (fun n => q (n + 1) - q n = D)).card + 1 < p := by
  set S := (Finset.range N).filter (fun n => q (n + 1) - q n = D)
  by_cases hneS : S.Nonempty
  · let m := S.min' hneS
    have hm_mem : m ∈ S := Finset.min'_mem S hneS
    have hm_lt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_eq : q (m + 1) - q m = D := (Finset.mem_filter.mp hm_mem).2
    let M := S.max' hneS
    have hM_mem : M ∈ S := Finset.max'_mem S hneS
    have hM_eq : q (M + 1) - q M = D := (Finset.mem_filter.mp hM_mem).2
    have hmM : m ≤ M := Finset.min'_le S M hM_mem
    have hsub : S ⊆ Finset.Icc m M := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
    have hcard_le : S.card ≤ M + 1 - m := by
      calc S.card ≤ (Finset.Icc m M).card := Finset.card_le_card hsub
        _ = M + 1 - m := Nat.card_Icc m M
    have hdmono := c1_diff_mono q hconv
    have hplat : ∀ k < M + 1 - m, q (m + k + 1) - q (m + k) = D := by
      intro k hk
      have h1 : q (m + 1) - q m ≤ q (m + k + 1) - q (m + k) := hdmono (Nat.le_add_right m k)
      have h2 : q (m + k + 1) - q (m + k) ≤ q (M + 1) - q M := hdmono (by omega)
      omega
    have hlt := c3_plateau_length_le_sub_two q hmono hprime m D (M + 1 - m) p hp hndiv hDpos
      (hne m hm_lt hm_eq) hplat
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.card_empty]
    have := hp.two_le
    omega

lemma c5_sum_diff_eq (q : ℕ → ℕ) (hmono : StrictMono q) (N : ℕ) :
    q N = q 0 + ∑ n ∈ Finset.range N, (q (n + 1) - q n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hlt : q N < q (N + 1) := hmono (Nat.lt_succ_self N)
    omega

noncomputable def c5_nthPrime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime k

noncomputable def c5_primorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (k + 1), c5_nthPrime i

lemma c5_nthPrime_prime (k : ℕ) : (c5_nthPrime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k

lemma c5_nthPrime_strictMono : StrictMono c5_nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

lemma c5_nthPrime_zero : c5_nthPrime 0 = 2 :=
  Nat.nth_prime_zero_eq_two

lemma c5_primorial_pos (k : ℕ) : 0 < c5_primorial k := by
  unfold c5_primorial
  exact Finset.prod_pos fun i _ => (c5_nthPrime_prime i).pos

lemma c5_primorial_succ (k : ℕ) :
    c5_primorial (k + 1) = c5_primorial k * c5_nthPrime (k + 1) := by
  unfold c5_primorial
  rw [Finset.prod_range_succ]

lemma c6_nthPrime_surj (p : ℕ) (hp : p.Prime) : ∃ k, c5_nthPrime k = p := by
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  exact Nat.nth_count hp

lemma c6_card_multiples_Icc (X P : ℕ) (hP : 0 < P) :
    ((Finset.Icc 1 X).filter (fun D => P ∣ D)).card = X / P := by
  have hbij : (Finset.Icc 1 X).filter (fun D => P ∣ D) =
      (Finset.Icc 1 (X / P)).image (fun m => P * m) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, hX⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0
        have : m = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm]; exact hX)
    · rintro ⟨m, ⟨hm1, hmX⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, ⟨m, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le hP).mp hmX
      linarith
  rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt hP))]
  rw [Nat.card_Icc]
  exact Nat.add_sub_cancel (X / P) 1

lemma c2_tendsto_div_sq_of_diff_superlinear (q : ℕ → ℕ) (hmono : StrictMono q)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (hdiff : Filter.Tendsto (fun n : ℕ => ((q (n + 1) - q n : ℕ) : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => (q n : ℝ) / (n : ℝ) ^ 2) Filter.atTop Filter.atTop := by
  have hdmono := c1_diff_mono q hconv
  have hq_lower : ∀ n : ℕ, 2 ≤ n →
      (n / 2) * (q (n / 2 + 1) - q (n / 2)) ≤ q n := by
    intro n hn
    have hsum : ∀ k, q (n / 2) + k * (q (n / 2 + 1) - q (n / 2)) ≤ q (n / 2 + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : q (n / 2 + 1) - q (n / 2) ≤ q (n / 2 + k + 1) - q (n / 2 + k) :=
          hdmono (Nat.le_add_right (n / 2) k)
        have hlt : q (n / 2 + k) < q (n / 2 + k + 1) := hmono (Nat.lt_succ_self _)
        have hadd : q (n / 2 + k) + (q (n / 2 + 1) - q (n / 2)) ≤ q (n / 2 + k + 1) := by omega
        have heq : n / 2 + (k + 1) = n / 2 + k + 1 := by omega
        rw [heq]
        calc q (n / 2) + (k + 1) * (q (n / 2 + 1) - q (n / 2))
            = (q (n / 2) + k * (q (n / 2 + 1) - q (n / 2))) + (q (n / 2 + 1) - q (n / 2)) := by ring
          _ ≤ q (n / 2 + k) + (q (n / 2 + 1) - q (n / 2)) := Nat.add_le_add_right ih _
          _ ≤ q (n / 2 + k + 1) := hadd
    have h1 := hsum (n / 2)
    have h2 : q (n / 2 + n / 2) ≤ q n := hmono.monotone (by omega)
    omega
  rw [Filter.tendsto_atTop_atTop] at hdiff ⊢
  intro b
  rcases hdiff (max (9 * b) 0) with ⟨N, hN⟩
  refine ⟨max (2 * N) 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hhalf_ge : N ≤ n / 2 := by omega
  have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 1 ≤ n / 2 := by omega
    exact_mod_cast (by omega : 0 < n / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : 0 < n)
  have hdn : max (9 * b) 0 ≤ ((q (n / 2 + 1) - q (n / 2) : ℕ) : ℝ) / ((n / 2 : ℕ) : ℝ) :=
    hN (n / 2) hhalf_ge
  have hdn' : 9 * b ≤ ((q (n / 2 + 1) - q (n / 2) : ℕ) : ℝ) / ((n / 2 : ℕ) : ℝ) :=
    le_trans (le_max_left _ _) hdn
  have hdn0 : 0 ≤ ((q (n / 2 + 1) - q (n / 2) : ℕ) : ℝ) / ((n / 2 : ℕ) : ℝ) :=
    le_trans (le_max_right _ _) hdn
  have hmul : 9 * b * ((n / 2 : ℕ) : ℝ) ≤ ((q (n / 2 + 1) - q (n / 2) : ℕ) : ℝ) := by
    exact (le_div_iff₀ hhalf_pos).mp hdn'
  have hql : (((n / 2 : ℕ) : ℝ) * ((q (n / 2 + 1) - q (n / 2) : ℕ) : ℝ)) ≤ (q n : ℝ) := by
    exact_mod_cast hq_lower n hn2
  have h3half : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast this
  have hsq : (n : ℝ) ^ 2 ≤ 9 * ((n / 2 : ℕ) : ℝ) ^ 2 := by
    nlinarith
  have hqn_ge : b * (n : ℝ) ^ 2 ≤ (q n : ℝ) := by
    by_cases hb : b ≤ 0
    · have : b * (n : ℝ) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (n : ℝ)]
      have : (0 : ℝ) ≤ (q n : ℝ) := Nat.cast_nonneg _
      linarith
    · push Not at hb
      nlinarith
  exact (le_div_iff₀ (sq_pos_of_pos hn_pos)).mpr hqn_ge

lemma c2_nthPrime_succ_le_two_mul (r : ℕ) : c5_nthPrime (r + 1) ≤ 2 * c5_nthPrime r := by
  have hpos : c5_nthPrime r ≠ 0 := (c5_nthPrime_prime r).ne_zero
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (c5_nthPrime r) hpos
  obtain ⟨k, rfl⟩ := c6_nthPrime_surj p hp
  have hrk : r < k := c5_nthPrime_strictMono.lt_iff_lt.mp hgt
  have hle' : c5_nthPrime (r + 1) ≤ c5_nthPrime k :=
    c5_nthPrime_strictMono.monotone (Nat.succ_le_of_lt hrk)
  omega

lemma c2_sum_div_two_pow_le (M X : ℕ) :
    ∑ j ∈ Finset.range M, X / 2 ^ j ≤ 2 * X := by
  induction M generalizing X with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hstep : ∑ j ∈ Finset.range M, X / 2 ^ (j + 1) =
        ∑ j ∈ Finset.range M, (X / 2) / 2 ^ j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hstep]
    have hih := ih (X / 2)
    omega

lemma c2_toy_quad_plateau_lt_prime_root
    (q : ℕ → ℕ) (hprime : ∀ n, (q n).Prime)
    (m L p j₀ : ℕ) (_hj₀ : j₀ < L) (hp : p.Prime)
    (hdvd : p ∣ q (m + j₀)) (hlt : p < q (m + j₀)) : False := by
  rcases (hprime (m + j₀)).eq_one_or_self_of_dvd p hdvd with h1 | h2
  · exact hp.ne_one h1
  · omega

lemma c2_toy_quad_plateau_lt_qm
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (m c L : ℕ)
    (hquad : ∀ j ≤ L, q (m + j) = q m + j * (q (m + 1) - q m) + c * (j * (j - 1))) :
    L < q m := by
  by_contra hge
  have hle : q m ≤ L := Nat.le_of_not_lt hge
  have hval := hquad (q m) hle
  have hdvd : q m ∣ q (m + q m) := by
    rw [hval]
    refine ⟨1 + (q (m + 1) - q m) + c * (q m - 1), ?_⟩
    ring
  have hlt : q m < q (m + q m) := hmono (by have := (hprime m).pos; omega)
  exact c2_toy_quad_plateau_lt_prime_root q hprime m (L + 1) (q m) (q m) (by omega)
    (hprime m) hdvd hlt

lemma c2_div_mul_le_div (X a b : ℕ) (ha : 0 < a) :
    X / (a * b) * b ≤ X / a := by
  rw [Nat.le_div_iff_mul_le ha]
  calc X / (a * b) * b * a = X / (a * b) * (a * b) := by ring
    _ ≤ X := Nat.div_mul_le_self X (a * b)

def c2_activeDiffs (q : ℕ → ℕ) (N X : ℕ) : Finset ℕ :=
  ((Finset.range N).filter (fun n => q (n + 1) - q n ≤ X)).image (fun n => q (n + 1) - q n)

lemma _probe_ad_A (q : ℕ → ℕ) (N X : ℕ) :
    c2_activeDiffs q N X =
      ((Finset.range N).filter (fun n => q (n + 1) - q n ≤ X)).image (fun n => q (n + 1) - q n) := rfl

lemma c3_primorial_zero : c5_primorial 0 = 2 := by
  rw [c5_primorial, Nat.zero_add, Finset.prod_range_one, c5_nthPrime_zero]

lemma c3_primorial_mul_two_pow_le (a j : ℕ) :
    c5_primorial a * 2 ^ j ≤ c5_primorial (a + j) := by
  induction j with
  | zero => simp only [pow_zero, mul_one, add_zero, le_refl]
  | succ k ih =>
    rw [← Nat.add_assoc, c5_primorial_succ, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih (c5_nthPrime_prime (a + k + 1)).two_le

lemma c3_two_pow_succ_le_primorial (j : ℕ) : 2 ^ (j + 1) ≤ c5_primorial j := by
  have h := c3_primorial_mul_two_pow_le 0 j
  rw [c3_primorial_zero, Nat.zero_add] at h
  rw [pow_succ']
  exact h

lemma c3_lt_primorial (r : ℕ) : r < c5_primorial r := by
  calc
    r < 2 ^ r := Nat.lt_two_pow_self
    _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ r)
    _ ≤ c5_primorial r := c3_two_pow_succ_le_primorial r

lemma c3_not_dvd_primorial_of_lt (r k : ℕ) (hk : k ≤ r) :
    ¬ c5_nthPrime (r + 1) ∣ c5_primorial k := by
  induction k with
  | zero =>
    rw [c3_primorial_zero]
    intro hdvd
    have hle : c5_nthPrime (r + 1) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hlt : c5_nthPrime 0 < c5_nthPrime (r + 1) := c5_nthPrime_strictMono (Nat.succ_pos r)
    rw [c5_nthPrime_zero] at hlt
    omega
  | succ m ih =>
    rw [c5_primorial_succ]
    intro hdvd
    rcases (c5_nthPrime_prime (r + 1)).dvd_mul.mp hdvd with h1 | h2
    · exact ih (Nat.le_of_succ_le hk) h1
    · have hle : c5_nthPrime (r + 1) ≤ c5_nthPrime (m + 1) :=
        Nat.le_of_dvd (c5_nthPrime_prime (m + 1)).pos h2
      have hlt : c5_nthPrime (m + 1) < c5_nthPrime (r + 1) :=
        c5_nthPrime_strictMono (Nat.lt_succ_of_le hk)
      omega

lemma c3_primorial_coprime_nthPrime_succ (r : ℕ) :
    Nat.Coprime (c5_primorial r) (c5_nthPrime (r + 1)) := by
  exact ((c5_nthPrime_prime (r + 1)).coprime_iff_not_dvd.mpr
    (c3_not_dvd_primorial_of_lt r r le_rfl)).symm

lemma c3_exists_prime_le_not_dvd_of_not_primorial_dvd (k D : ℕ)
    (hndiv : ¬ c5_primorial k ∣ D) :
    ∃ i ≤ k, ¬ c5_nthPrime i ∣ D := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    rw [c5_nthPrime_zero]
    rw [c3_primorial_zero] at hndiv
    exact hndiv
  | succ m ih =>
    by_cases hdiv_m : c5_primorial m ∣ D
    · refine ⟨m + 1, le_rfl, ?_⟩
      intro hp
      have hmul : c5_primorial m * c5_nthPrime (m + 1) ∣ D :=
        (c3_primorial_coprime_nthPrime_succ m).mul_dvd_of_dvd_of_dvd hdiv_m hp
      rw [← c5_primorial_succ] at hmul
      exact hndiv hmul
    · rcases ih hdiv_m with ⟨i, hi, hni⟩
      exact ⟨i, Nat.le_succ_of_le hi, hni⟩

lemma c3_primorial_tail_card_le (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) (R N X : ℕ) :
    ((Finset.range N).filter (fun n =>
      q (n + 1) - q n ≤ X ∧ c5_primorial (R + 1) ∣ q (n + 1) - q n)).card
      ≤ 4 * (X / c5_primorial R) := by
  set T := (Finset.range N).filter (fun n =>
    q (n + 1) - q n ≤ X ∧ c5_primorial (R + 1) ∣ q (n + 1) - q n) with hT_def
  let rOf : ℕ → ℕ := fun D => Nat.findGreatest (fun r => c5_primorial r ∣ D) X
  have hr_spec : ∀ D, 0 < D → D ≤ X → c5_primorial (R + 1) ∣ D →
      R + 1 ≤ rOf D ∧ rOf D ≤ X ∧ c5_primorial (rOf D) ∣ D ∧ ¬ c5_nthPrime (rOf D + 1) ∣ D := by
    intro D hDpos hDX hPR1
    have hR1_le : R + 1 ≤ X := by
      have h1 : R + 1 < c5_primorial (R + 1) := c3_lt_primorial (R + 1)
      have h2 : c5_primorial (R + 1) ≤ D := Nat.le_of_dvd hDpos hPR1
      omega
    have hge : R + 1 ≤ rOf D := Nat.le_findGreatest hR1_le hPR1
    have hle : rOf D ≤ X := Nat.findGreatest_le X
    have hdvd : c5_primorial (rOf D) ∣ D :=
      Nat.findGreatest_spec (P := fun r => c5_primorial r ∣ D) hR1_le hPR1
    have hndvd_prim : ¬ c5_primorial (rOf D + 1) ∣ D := by
      intro hdiv
      by_cases hlt : rOf D + 1 ≤ X
      · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (rOf D)) hlt hdiv
      · have hbig : X < c5_primorial (rOf D + 1) :=
          lt_of_le_of_lt (by omega) (c3_lt_primorial (rOf D + 1))
        have hleD : c5_primorial (rOf D + 1) ≤ D := Nat.le_of_dvd hDpos hdiv
        omega
    have hndvd_p : ¬ c5_nthPrime (rOf D + 1) ∣ D := by
      intro hpD
      have hcop := c3_primorial_coprime_nthPrime_succ (rOf D)
      have hmul : c5_primorial (rOf D) * c5_nthPrime (rOf D + 1) ∣ D :=
        hcop.mul_dvd_of_dvd_of_dvd hdvd hpD
      rw [← c5_primorial_succ] at hmul
      exact hndvd_prim hmul
    exact ⟨hge, hle, hdvd, hndvd_p⟩
  have hmaps : ∀ n ∈ T, rOf (q (n + 1) - q n) - (R + 1) ∈ Finset.range (X + 1) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hDpos : 0 < q (n + 1) - q n := Nat.sub_pos_of_lt (hmono (Nat.lt_succ_self n))
    have hsp := hr_spec (q (n + 1) - q n) hDpos hn'.2.1 hn'.2.2
    exact Finset.mem_range.mpr (by omega)
  have hdecomp : T.card = ∑ j ∈ Finset.range (X + 1),
      (T.filter (fun n => rOf (q (n + 1) - q n) - (R + 1) = j)).card := by
    exact Finset.card_eq_sum_card_fiberwise hmaps
  have hterm : ∀ j ∈ Finset.range (X + 1),
      (T.filter (fun n => rOf (q (n + 1) - q n) - (R + 1) = j)).card ≤
        2 * ((X / c5_primorial R) / 2 ^ j) := by
    intro j _
    set r := R + 1 + j
    set Tj := T.filter (fun n => rOf (q (n + 1) - q n) - (R + 1) = j)
    set Sr := (Finset.Icc 1 X).filter (fun D => c5_primorial r ∣ D)
    have hmapsD : ∀ n ∈ Tj, q (n + 1) - q n ∈ Sr := by
      intro n hn
      have hn1 := Finset.mem_filter.mp hn
      have hnT := Finset.mem_filter.mp hn1.1
      have hDpos : 0 < q (n + 1) - q n := Nat.sub_pos_of_lt (hmono (Nat.lt_succ_self n))
      have hsp := hr_spec (q (n + 1) - q n) hDpos hnT.2.1 hnT.2.2
      have hreq : rOf (q (n + 1) - q n) = r := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hDpos, hnT.2.1⟩, hreq ▸ hsp.2.2.1⟩
    have hcard_Tj : Tj.card = ∑ D ∈ Sr, (Tj.filter (fun n => q (n + 1) - q n = D)).card :=
      Finset.card_eq_sum_card_fiberwise hmapsD
    have hfib : ∀ D ∈ Sr,
        (Tj.filter (fun n => q (n + 1) - q n = D)).card ≤ c5_nthPrime (r + 1) := by
      intro D hD
      by_cases hne : (Tj.filter (fun n => q (n + 1) - q n = D)).Nonempty
      · rcases hne with ⟨n₀, hn₀⟩
        have hn₀' := Finset.mem_filter.mp hn₀
        have hn₀1 := Finset.mem_filter.mp hn₀'.1
        have hn₀T := Finset.mem_filter.mp hn₀1.1
        have hDpos : 0 < D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).1
        have hsp := hr_spec D hDpos (Finset.mem_Icc.mp (Finset.mem_filter.mp hD).1).2
          (hn₀'.2 ▸ hn₀T.2.2)
        have hreq : rOf D = r := by
          have := hn₀1.2
          rw [hn₀'.2] at this
          omega
        have hndiv : ¬ c5_nthPrime (r + 1) ∣ D := hreq ▸ hsp.2.2.2
        have hsub : Tj.filter (fun n => q (n + 1) - q n = D) ⊆
            (Finset.range N).filter (fun n => q (n + 1) - q n = D) := by
          intro n hn
          have hn' := Finset.mem_filter.mp hn
          have hnT := Finset.mem_filter.mp (Finset.mem_filter.mp hn'.1).1
          exact Finset.mem_filter.mpr ⟨hnT.1, hn'.2⟩
        exact le_trans (Finset.card_le_card hsub)
          (le_of_lt (c3_fiber_card_lt_prime q hmono hprime hconv N D
            (c5_nthPrime (r + 1)) (c5_nthPrime_prime (r + 1)) hndiv hDpos))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hstep1 : Tj.card ≤ Sr.card * c5_nthPrime (r + 1) := by
      rw [hcard_Tj]
      calc
        ∑ D ∈ Sr, (Tj.filter (fun n => q (n + 1) - q n = D)).card
            ≤ ∑ _D ∈ Sr, c5_nthPrime (r + 1) := Finset.sum_le_sum hfib
        _ = Sr.card * c5_nthPrime (r + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hSr_card : Sr.card = X / c5_primorial r :=
      c6_card_multiples_Icc X (c5_primorial r) (c5_primorial_pos r)
    have hstep2 : Sr.card * c5_nthPrime (r + 1) ≤ 2 * (X / c5_primorial (R + j)) := by
      rw [hSr_card]
      have hpr : c5_primorial r = c5_primorial (R + j) * c5_nthPrime r := by
        have hr_eq : r = (R + j) + 1 := by omega
        rw [hr_eq, c5_primorial_succ]
      calc
        X / c5_primorial r * c5_nthPrime (r + 1)
            ≤ X / c5_primorial r * (2 * c5_nthPrime r) :=
              Nat.mul_le_mul_left _ (c2_nthPrime_succ_le_two_mul r)
        _ = 2 * (X / (c5_primorial (R + j) * c5_nthPrime r) * c5_nthPrime r) := by
              rw [hpr]; ring
        _ ≤ 2 * (X / c5_primorial (R + j)) :=
              Nat.mul_le_mul_left 2
                (c2_div_mul_le_div X (c5_primorial (R + j)) (c5_nthPrime r) (c5_primorial_pos _))
    have hstep3 : X / c5_primorial (R + j) ≤ (X / c5_primorial R) / 2 ^ j := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_left (c3_primorial_mul_two_pow_le R j)
        (Nat.mul_pos (c5_primorial_pos R) (pow_pos (by omega) j))
    exact le_trans hstep1 (le_trans hstep2 (Nat.mul_le_mul_left 2 hstep3))
  rw [hdecomp]
  calc
    ∑ j ∈ Finset.range (X + 1),
        (T.filter (fun n => rOf (q (n + 1) - q n) - (R + 1) = j)).card
        ≤ ∑ j ∈ Finset.range (X + 1), 2 * ((X / c5_primorial R) / 2 ^ j) :=
          Finset.sum_le_sum hterm
    _ = 2 * ∑ j ∈ Finset.range (X + 1), (X / c5_primorial R) / 2 ^ j := by
          rw [Finset.mul_sum]
    _ ≤ 2 * (2 * (X / c5_primorial R)) :=
          Nat.mul_le_mul_left 2 (c2_sum_div_two_pow_le (X + 1) (X / c5_primorial R))
    _ = 4 * (X / c5_primorial R) := by ring

lemma c3_target_of_activeDiffs_sublinear (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime) (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (h_act : ∀ K : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ N, K * (c2_activeDiffs q N X).card ≤ X) :
    Filter.Tendsto (fun n : ℕ => (q n : ℝ) / ((n : ℝ) ^ 2)) Filter.atTop Filter.atTop := by
  refine c2_tendsto_div_sq_of_diff_superlinear q hmono hconv ?_
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set C : ℕ := max 1 (Nat.ceil B)
  have hBC : B ≤ (C : ℝ) := le_trans (Nat.le_ceil B) (Nat.cast_le.mpr (le_max_right 1 _))
  set R : ℕ := 8 * C
  have h8C_le_PR : 8 * C ≤ c5_primorial R := le_of_lt (c3_lt_primorial R)
  rcases h_act (2 * C * c5_nthPrime (R + 1)) with ⟨X₀, hX₀⟩
  rcases c2_diff_unbounded q hmono hprime hconv X₀ with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 1, ?_⟩
  intro n hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hn)
  set X : ℕ := q (n + 1) - q n
  have hX_ge : X₀ ≤ X :=
    le_trans (le_of_lt hN₀) (c1_diff_mono q hconv (le_trans (le_max_left N₀ 1) hn))
  set S := (Finset.range (n + 1)).filter (fun k => q (k + 1) - q k ≤ X)
  set S_bulk := (Finset.range (n + 1)).filter
    (fun k => q (k + 1) - q k ≤ X ∧ ¬ c5_primorial (R + 1) ∣ q (k + 1) - q k)
  set S_tail := (Finset.range (n + 1)).filter
    (fun k => q (k + 1) - q k ≤ X ∧ c5_primorial (R + 1) ∣ q (k + 1) - q k)
  have hS_eq : S = Finset.range (n + 1) := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hk
    exact c1_diff_mono q hconv (Nat.le_of_lt_succ hk)
  have hS_card : S.card = n + 1 := by
    rw [hS_eq, Finset.card_range]
  have hS_sub : S ⊆ S_bulk ∪ S_tail := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    by_cases hdiv : c5_primorial (R + 1) ∣ q (k + 1) - q k
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk'.1, hk'.2, hdiv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk'.1, hk'.2, hdiv⟩)
  have hS_split : S.card ≤ S_bulk.card + S_tail.card :=
    le_trans (Finset.card_le_card hS_sub) (Finset.card_union_le S_bulk S_tail)
  have htail_le : S_tail.card ≤ 4 * (X / c5_primorial R) :=
    c3_primorial_tail_card_le q hmono hprime hconv R (n + 1) X
  have hmaps_bulk : ∀ k ∈ S_bulk, q (k + 1) - q k ∈ c2_activeDiffs q (n + 1) X := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk'.1, hk'.2.1⟩, rfl⟩
  have hbulk_decomp : S_bulk.card =
      ∑ D ∈ c2_activeDiffs q (n + 1) X, (S_bulk.filter (fun k => q (k + 1) - q k = D)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps_bulk
  have hbulk_fib : ∀ D ∈ c2_activeDiffs q (n + 1) X,
      (S_bulk.filter (fun k => q (k + 1) - q k = D)).card ≤ c5_nthPrime (R + 1) := by
    intro D _
    by_cases hne : (S_bulk.filter (fun k => q (k + 1) - q k = D)).Nonempty
    · rcases hne with ⟨k₀, hk₀⟩
      have hk₀' := Finset.mem_filter.mp hk₀
      have hk₀b := Finset.mem_filter.mp hk₀'.1
      have hDpos : 0 < D := by
        rw [← hk₀'.2]
        exact Nat.sub_pos_of_lt (hmono (Nat.lt_succ_self k₀))
      have hndiv_P : ¬ c5_primorial (R + 1) ∣ D := hk₀'.2 ▸ hk₀b.2.2
      rcases c3_exists_prime_le_not_dvd_of_not_primorial_dvd (R + 1) D hndiv_P with ⟨i, hi, hni⟩
      have hsub : S_bulk.filter (fun k => q (k + 1) - q k = D) ⊆
          (Finset.range (n + 1)).filter (fun k => q (k + 1) - q k = D) := by
        intro k hk
        have hk' := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk'.1).1, hk'.2⟩
      calc
        (S_bulk.filter (fun k => q (k + 1) - q k = D)).card
            ≤ ((Finset.range (n + 1)).filter (fun k => q (k + 1) - q k = D)).card :=
              Finset.card_le_card hsub
        _ ≤ c5_nthPrime i :=
              le_of_lt (c3_fiber_card_lt_prime q hmono hprime hconv (n + 1) D
                (c5_nthPrime i) (c5_nthPrime_prime i) hni hDpos)
        _ ≤ c5_nthPrime (R + 1) := c5_nthPrime_strictMono.monotone hi
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hbulk_le : S_bulk.card ≤ (c2_activeDiffs q (n + 1) X).card * c5_nthPrime (R + 1) := by
    rw [hbulk_decomp]
    calc
      ∑ D ∈ c2_activeDiffs q (n + 1) X, (S_bulk.filter (fun k => q (k + 1) - q k = D)).card
          ≤ ∑ _D ∈ c2_activeDiffs q (n + 1) X, c5_nthPrime (R + 1) := Finset.sum_le_sum hbulk_fib
      _ = (c2_activeDiffs q (n + 1) X).card * c5_nthPrime (R + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hbulk_bound : 2 * C * S_bulk.card ≤ X := by
    calc
      2 * C * S_bulk.card
          ≤ 2 * C * ((c2_activeDiffs q (n + 1) X).card * c5_nthPrime (R + 1)) :=
            Nat.mul_le_mul_left _ hbulk_le
      _ = 2 * C * c5_nthPrime (R + 1) * (c2_activeDiffs q (n + 1) X).card := by ring
      _ ≤ X := hX₀ X hX_ge (n + 1)
  have htail_bound : 2 * C * S_tail.card ≤ X := by
    calc
      2 * C * S_tail.card
          ≤ 2 * C * (4 * (X / c5_primorial R)) := Nat.mul_le_mul_left _ htail_le
      _ = 8 * C * (X / c5_primorial R) := by ring
      _ ≤ c5_primorial R * (X / c5_primorial R) := Nat.mul_le_mul_right _ h8C_le_PR
      _ ≤ X := Nat.mul_div_le X (c5_primorial R)
  have hCn_le_X : C * n ≤ X := by
    have h2 : 2 * C * (n + 1) ≤ 2 * X := by
      calc
        2 * C * (n + 1) = 2 * C * S.card := by rw [hS_card]
        _ ≤ 2 * C * (S_bulk.card + S_tail.card) := Nat.mul_le_mul_left _ hS_split
        _ = 2 * C * S_bulk.card + 2 * C * S_tail.card := by ring
        _ ≤ X + X := Nat.add_le_add hbulk_bound htail_bound
        _ = 2 * X := by ring
    have hmul : 2 * (C * n) ≤ 2 * X := by
      calc
        2 * (C * n) ≤ 2 * C * (n + 1) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C (Nat.le_succ n))
        _ ≤ 2 * X := h2
    omega
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hCn_R : (C : ℝ) * (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hCn_le_X
  have hC_div : (C : ℝ) ≤ (X : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos_R).mpr hCn_R
  exact le_trans hBC hC_div

def c3_affineLine (p : ℕ) (c : ℕ → ℕ) (k : ℕ) : Finset (Fin p × Fin p) :=
  Finset.univ.filter (fun x => (x.1.val + k * x.2.val + c k) % p = 0)

lemma c3_affineLine_card (p : ℕ) (hp : p.Prime) (c : ℕ → ℕ) (k : ℕ) :
    (c3_affineLine p c k).card = p := by
  let f : Fin p → Fin p × Fin p := fun b =>
    (⟨(p - (k * b.val + c k) % p) % p, Nat.mod_lt _ hp.pos⟩, b)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    exact congrArg Prod.snd h
  have himg : Finset.univ.image f = c3_affineLine p c k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, c3_affineLine, Finset.mem_filter]
    constructor
    · rintro ⟨b, rfl⟩
      have hr : (k * b.val + c k) % p < p := Nat.mod_lt _ hp.pos
      rw [add_assoc, Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.sub_add_cancel (le_of_lt hr),
        Nat.mod_self]
    · intro hmod
      refine ⟨x.2, ?_⟩
      refine Prod.ext (Fin.ext ?_) rfl
      show (p - (k * x.2.val + c k) % p) % p = x.1.val
      set r := (k * x.2.val + c k) % p with hr_def
      have hr : r < p := Nat.mod_lt _ hp.pos
      have hmod' : (x.1.val + r) % p = 0 := by
        rw [hr_def, Nat.add_mod_mod, ← add_assoc]
        exact hmod
      rcases Nat.dvd_of_mod_eq_zero hmod' with ⟨t, ht⟩
      have ht_le : t ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ t := by omega
        have hmul : p * 2 ≤ p * t := Nat.mul_le_mul_left p h2
        have hxlt : x.1.val < p := x.1.isLt
        omega
      by_cases ht0 : t = 0
      · rw [ht0, mul_zero] at ht
        have hx0 : x.1.val = 0 := by omega
        have hr0 : r = 0 := by omega
        rw [hr0, Nat.sub_zero, Nat.mod_self, hx0]
      · have ht1 : t = 1 := by omega
        rw [ht1, mul_one] at ht
        have hsub : p - r = x.1.val := by omega
        rw [hsub, Nat.mod_eq_of_lt x.1.isLt]
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

lemma c3_affineLine_inter_card_le_one (p : ℕ) (hp : p.Prime) (c : ℕ → ℕ)
    (i k : ℕ) (hik : i < k) (hkp : k < p) :
    (c3_affineLine p c i ∩ c3_affineLine p c k).card ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  have hxi : ((x.1.val + i * x.2.val + c i : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2)
  have hxk : ((x.1.val + k * x.2.val + c k : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2)
  have hyi : ((y.1.val + i * y.2.val + c i : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero
      (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2)
  have hyk : ((y.1.val + k * y.2.val + c k : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero
      (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2)
  push_cast at hxi hxk hyi hyk
  have hdiff : ((k : ZMod p) - (i : ZMod p)) * ((x.2.val : ZMod p) - (y.2.val : ZMod p)) = 0 := by
    linear_combination (hxk - hyk) - (hxi - hyi)
  have hki_ne : (k : ZMod p) - (i : ZMod p) ≠ 0 := by
    intro h0
    have hcast : ((k - i : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (le_of_lt hik)]
      exact h0
    have hdvd : p ∣ k - i := (ZMod.natCast_eq_zero_iff (k - i) p).mp hcast
    have hle : p ≤ k - i := Nat.le_of_dvd (by omega) hdvd
    omega
  have h2z : (x.2.val : ZMod p) = (y.2.val : ZMod p) := by
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact absurd h1 hki_ne
    · exact sub_eq_zero.mp h2
  have h1z : (x.1.val : ZMod p) = (y.1.val : ZMod p) := by
    have hsub : (x.1.val : ZMod p) - (y.1.val : ZMod p) = 0 := by
      linear_combination (hxi - hyi) - (i : ZMod p) * (sub_eq_zero.mpr h2z)
    exact sub_eq_zero.mp hsub
  have h2 : x.2 = y.2 := by
    ext
    have hv := congrArg ZMod.val h2z
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt x.2.isLt,
      Nat.mod_eq_of_lt y.2.isLt] at hv
    exact hv
  have h1 : x.1 = y.1 := by
    ext
    have hv := congrArg ZMod.val h1z
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt x.1.isLt,
      Nat.mod_eq_of_lt y.1.isLt] at hv
    exact hv
  exact Prod.ext h1 h2

lemma c3_biUnion_affineLine_card_ge (p : ℕ) (hp : p.Prime) (c : ℕ → ℕ) (m : ℕ) (hm : m ≤ p) :
    2 * (m * p) ≤ 2 * ((Finset.range m).biUnion (c3_affineLine p c)).card + m * (m - 1) := by
  induction m with
  | zero => simp only [zero_mul, Finset.range_zero, Finset.biUnion_empty, Finset.card_empty,
      add_zero, le_refl]
  | succ k ih =>
    have hkp : k < p := Nat.lt_of_succ_le hm
    have ih' := ih (le_of_lt hkp)
    set U := (Finset.range k).biUnion (c3_affineLine p c)
    set L := c3_affineLine p c k
    have hunion : (Finset.range (k + 1)).biUnion (c3_affineLine p c) = U ∪ L := by
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    have hcard_u : (U ∪ L).card + (U ∩ L).card = U.card + L.card :=
      Finset.card_union_add_card_inter U L
    have hL_card : L.card = p := c3_affineLine_card p hp c k
    have hinter : (U ∩ L).card ≤ k := by
      calc
        (U ∩ L).card = ((Finset.range k).biUnion (fun i => c3_affineLine p c i ∩ L)).card := by
          rw [Finset.biUnion_inter]
        _ ≤ ∑ i ∈ Finset.range k, (c3_affineLine p c i ∩ L).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.range k, 1 := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact c3_affineLine_inter_card_le_one p hp c i k (Finset.mem_range.mp hi) hkp
        _ = k := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hunion]
    have hstep : U.card + p ≤ (U ∪ L).card + k := by omega
    have hquad : k * (k - 1) + 2 * k = (k + 1) * k := by
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        ring
    have hmul : 2 * ((k + 1) * p) = 2 * (k * p) + 2 * p := by ring
    simp only [Nat.add_sub_cancel]
    omega

lemma c3_toy_affine_lines_surviving_le (p : ℕ) (hp : p.Prime) (c : ℕ → ℕ) :
    ((Finset.univ : Finset (Fin p × Fin p)).filter (fun x =>
      ∀ j : Fin p, (x.1.val + j.val * x.2.val + c j.val) % p ≠ 0)).card
      ≤ p * (p - 1) / 2 := by
  set S := (Finset.univ : Finset (Fin p × Fin p)).filter (fun x =>
    ∀ j : Fin p, (x.1.val + j.val * x.2.val + c j.val) % p ≠ 0)
  set U := (Finset.range p).biUnion (c3_affineLine p c)
  have hdisj : Disjoint S U := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxS hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨k, hk, hxL⟩
    have hne := (Finset.mem_filter.mp hxS).2 ⟨k, Finset.mem_range.mp hk⟩
    exact hne (Finset.mem_filter.mp hxL).2
  have hsum_le : S.card + U.card ≤ p * p := by
    calc
      S.card + U.card = (S ∪ U).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin p × Fin p)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = p * p := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hU_ge : 2 * (p * p) ≤ 2 * U.card + p * (p - 1) :=
    c3_biUnion_affineLine_card_ge p hp c p le_rfl
  have h2S : S.card * 2 ≤ p * (p - 1) := by omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr h2S

def c3_excess (q : ℕ → ℕ) (m k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, ((q (m + j + 1) - q (m + j)) - (q (m + 1) - q m))

lemma c3_convex_trajectory_eq (q : ℕ → ℕ) (hmono : StrictMono q)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) (m k : ℕ) :
    q (m + k) = q m + k * (q (m + 1) - q m) + c3_excess q m k := by
  induction k with
  | zero =>
    simp only [add_zero, zero_mul, c3_excess, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    have hstep_le : q (m + 1) - q m ≤ q (m + k + 1) - q (m + k) :=
      c1_diff_mono q hconv (Nat.le_add_right m k)
    have hlt : q (m + k) < q (m + k + 1) := hmono (Nat.lt_succ_self (m + k))
    have hsum : c3_excess q m (k + 1) =
        c3_excess q m k + ((q (m + k + 1) - q (m + k)) - (q (m + 1) - q m)) := by
      simp only [c3_excess, Finset.sum_range_succ]
    have hq_succ : q (m + (k + 1)) = q (m + k) + (q (m + k + 1) - q (m + k)) := by
      rw [← Nat.add_assoc]
      omega
    rw [hq_succ, ih, hsum, Nat.succ_mul]
    omega

lemma c3_convex_prime_mod_ne_zero (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime) (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (m p k : ℕ) (hp : p.Prime) (hlt : p < q m) :
    (q m % p + k * ((q (m + 1) - q m) % p) + c3_excess q m k) % p ≠ 0 := by
  have hmod : (q m % p + k * ((q (m + 1) - q m) % p) + c3_excess q m k) % p =
      q (m + k) % p := by
    rw [c3_convex_trajectory_eq q hmono hconv m k]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hmod]
  intro h0
  have hdvd : p ∣ q (m + k) := Nat.dvd_of_mod_eq_zero h0
  rcases (hprime (m + k)).eq_one_or_self_of_dvd p hdvd with h1 | h2
  · exact hp.ne_one h1
  · have hle : q m ≤ q (m + k) := hmono.monotone (Nat.le_add_right m k)
    omega

lemma c3_excess_omits_residue_mod_prime (q : ℕ → ℕ) (hmono : StrictMono q)
    (hprime : ∀ n, (q n).Prime) (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (m p i : ℕ) (hp : p.Prime) (hlt : p < q m) :
    ∃ r < p, ∀ t : ℕ, c3_excess q m (i + t * p) % p ≠ r := by
  refine ⟨(p - (q m + i * (q (m + 1) - q m)) % p) % p, Nat.mod_lt _ hp.pos, ?_⟩
  intro t heq
  have htraj := c3_convex_trajectory_eq q hmono hconv m (i + t * p)
  have hval : q (m + (i + t * p)) =
      (q m + i * (q (m + 1) - q m)) + c3_excess q m (i + t * p) +
        t * (q (m + 1) - q m) * p := by
    rw [htraj]; ring
  have hmod0 : q (m + (i + t * p)) % p = 0 := by
    rw [hval, Nat.add_mul_mod_self_right, Nat.add_mod, heq, Nat.add_mod_mod]
    have hr : (q m + i * (q (m + 1) - q m)) % p < p := Nat.mod_lt _ hp.pos
    rw [Nat.add_sub_cancel' (le_of_lt hr), Nat.mod_self]
  have hdvd : p ∣ q (m + (i + t * p)) := Nat.dvd_of_mod_eq_zero hmod0
  rcases (hprime (m + (i + t * p))).eq_one_or_self_of_dvd p hdvd with h1 | h2
  · exact hp.ne_one h1
  · have hle : q m ≤ q (m + (i + t * p)) := hmono.monotone (Nat.le_add_right m _)
    omega

lemma c3_two_slope_surviving_le (p : ℕ) (hp : p.Prime) (i j : ℕ) (hij : i < j) (hjp : j < p)
    (A B : Finset (Fin p)) :
    ((Finset.univ : Finset (Fin p × Fin p)).filter (fun x =>
      ⟨(x.1.val + i * x.2.val) % p, Nat.mod_lt _ hp.pos⟩ ∉ A ∧
      ⟨(x.1.val + j * x.2.val) % p, Nat.mod_lt _ hp.pos⟩ ∉ B)).card
      ≤ (p - A.card) * (p - B.card) := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : Fin p × Fin p → Fin p × Fin p := fun x =>
    (⟨(x.1.val + i * x.2.val) % p, Nat.mod_lt _ hp.pos⟩,
     ⟨(x.1.val + j * x.2.val) % p, Nat.mod_lt _ hp.pos⟩)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have h1v : (x.1.val + i * x.2.val) % p = (y.1.val + i * y.2.val) % p :=
      congrArg (fun z : Fin p × Fin p => z.1.val) hxy
    have h2v : (x.1.val + j * x.2.val) % p = (y.1.val + j * y.2.val) % p :=
      congrArg (fun z : Fin p × Fin p => z.2.val) hxy
    have h1z : ((x.1.val + i * x.2.val : ℕ) : ZMod p) = ((y.1.val + i * y.2.val : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h1v
    have h2z : ((x.1.val + j * x.2.val : ℕ) : ZMod p) = ((y.1.val + j * y.2.val : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h2v
    push_cast at h1z h2z
    have hdiff : ((j : ZMod p) - (i : ZMod p)) * ((x.2.val : ZMod p) - (y.2.val : ZMod p)) = 0 := by
      linear_combination h2z - h1z
    have hji_ne : (j : ZMod p) - (i : ZMod p) ≠ 0 := by
      intro h0
      have hcast : ((j - i : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (le_of_lt hij)]
        exact h0
      have hdvd : p ∣ j - i := (ZMod.natCast_eq_zero_iff (j - i) p).mp hcast
      have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hdvd
      omega
    have hx2z : (x.2.val : ZMod p) = (y.2.val : ZMod p) := by
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact absurd h1 hji_ne
      · exact sub_eq_zero.mp h2
    have hx1z : (x.1.val : ZMod p) = (y.1.val : ZMod p) := by
      have hsub : (x.1.val : ZMod p) - (y.1.val : ZMod p) = 0 := by
        linear_combination h1z - (i : ZMod p) * (sub_eq_zero.mpr hx2z)
      exact sub_eq_zero.mp hsub
    have hx2 : x.2 = y.2 := by
      ext
      have hv := congrArg ZMod.val hx2z
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt x.2.isLt,
        Nat.mod_eq_of_lt y.2.isLt] at hv
      exact hv
    have hx1 : x.1 = y.1 := by
      ext
      have hv := congrArg ZMod.val hx1z
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt x.1.isLt,
        Nat.mod_eq_of_lt y.1.isLt] at hv
      exact hv
    exact Prod.ext hx1 hx2
  set S := (Finset.univ : Finset (Fin p × Fin p)).filter (fun x =>
    ⟨(x.1.val + i * x.2.val) % p, Nat.mod_lt _ hp.pos⟩ ∉ A ∧
    ⟨(x.1.val + j * x.2.val) % p, Nat.mod_lt _ hp.pos⟩ ∉ B)
  have himg_sub : S.image φ ⊆ Aᶜ ×ˢ Bᶜ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hx'.1, Finset.mem_compl.mpr hx'.2⟩
  calc
    S.card = (S.image φ).card := (Finset.card_image_of_injective S hφ_inj).symm
    _ ≤ (Aᶜ ×ˢ Bᶜ).card := Finset.card_le_card himg_sub
    _ = Aᶜ.card * Bᶜ.card := Finset.card_product Aᶜ Bᶜ
    _ = (p - A.card) * (p - B.card) := by
        rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin]

lemma c3_diff_even_of_pos (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (n : ℕ) (hn : 1 ≤ n) : 2 ∣ q (n + 1) - q n := by
  have h2lt : 2 < q n := by
    have h0 : 2 ≤ q 0 := (hprime 0).two_le
    have hlt : q 0 < q n := hmono (by omega)
    omega
  have h2lt' : 2 < q (n + 1) := lt_trans h2lt (hmono (Nat.lt_succ_self n))
  have hodd1 : q n % 2 = 1 := by
    rcases (hprime n).eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hodd2 : q (n + 1) % 2 = 1 := by
    rcases (hprime (n + 1)).eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hle : q n ≤ q (n + 1) := le_of_lt (hmono (Nat.lt_succ_self n))
  omega

lemma c3_activeDiffs_card_le (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (N X : ℕ) : (c2_activeDiffs q N X).card ≤ X / 2 + 1 := by
  set E := (Finset.Icc 1 X).filter (fun D => 2 ∣ D)
  have hsub : c2_activeDiffs q N X ⊆ insert (q 1 - q 0) E := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨k, hk, rfl⟩
    have hk' := Finset.mem_filter.mp hk
    by_cases hk0 : k = 0
    · subst hk0
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hk'.2⟩, ?_⟩)
      · exact Nat.sub_pos_of_lt (hmono (Nat.lt_succ_self k))
      · exact c3_diff_even_of_pos q hmono hprime k (by omega)
  calc
    (c2_activeDiffs q N X).card ≤ (insert (q 1 - q 0) E).card := Finset.card_le_card hsub
    _ ≤ E.card + 1 := Finset.card_insert_le _ _
    _ = X / 2 + 1 := by rw [c6_card_multiples_Icc X 2 (by omega)]

lemma c3_diff_mono (q : ℕ → ℕ) (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) :
    Monotone (fun n => q (n + 1) - q n) :=
  monotone_nat_of_le_succ hconv

lemma c3_ap_value (q : ℕ → ℕ) (hmono : StrictMono q) (m D : ℕ) :
    ∀ k, (∀ j < k, q (m + j + 1) - q (m + j) = D) → q (m + k) = q m + k * D := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [add_zero, zero_mul]
  | succ k ih =>
    intro hstep
    have hprev : q (m + k) = q m + k * D :=
      ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hlast : q (m + k + 1) - q (m + k) = D := hstep k (Nat.lt_succ_self k)
    have hlt : q (m + k) < q (m + k + 1) := hmono (Nat.lt_succ_self (m + k))
    have hadd : q (m + (k + 1)) = q (m + k) + D := by
      rw [← Nat.add_assoc]
      omega
    rw [hadd, hprev, Nat.succ_mul]
    omega

lemma c4_toy_quad_run_hits_zero_mod_prime
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (m d a p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpa : ¬ p ∣ a) (hlt : p < q m)
    (hquad : ∀ k < p, q (m + k) = q m + k * d + a * (k * (k - 1)))
    (r : ℤ) (hr : ((p : ℤ) ∣ r ^ 2 - (((d : ℤ) - (a : ℤ)) ^ 2 - 4 * (a : ℤ) * (q m : ℤ)))) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide) h2dvd
    have hge := hp.two_le
    omega
  have hane : (a : ZMod p) ≠ 0 := by
    intro h
    exact hpa ((ZMod.natCast_eq_zero_iff a p).mp h)
  have h2ane : (2 * (a : ZMod p)) ≠ 0 := mul_ne_zero h2ne hane
  let k_zmod : ZMod p := ((r : ZMod p) - ((d : ZMod p) - (a : ZMod p))) * (2 * (a : ZMod p))⁻¹
  let k : ℕ := k_zmod.val
  have hk_lt : k < p := ZMod.val_lt k_zmod
  have hk_cast : (k : ZMod p) = k_zmod := ZMod.natCast_zmod_val k_zmod
  have hlin : (2 * (a : ZMod p) * (k : ZMod p) + (d : ZMod p) - (a : ZMod p)) = (r : ZMod p) := by
    rw [hk_cast]
    dsimp only [k_zmod]
    have hmul : 2 * (a : ZMod p) * (((r : ZMod p) - ((d : ZMod p) - (a : ZMod p))) * (2 * (a : ZMod p))⁻¹) =
        (r : ZMod p) - ((d : ZMod p) - (a : ZMod p)) := by
      rw [mul_left_comm, mul_inv_cancel₀ h2ane, mul_one]
    rw [hmul]
    ring
  have hq_nat := hquad k hk_lt
  have hkk : (k : ℤ) * ((k - 1 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    cases k with
    | zero => simp
    | succ k' =>
      push_cast
      ring
  have hq_int : (q (m + k) : ℤ) = (q m : ℤ) + (k : ℤ) * (d : ℤ) + (a : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) := by
    have h1 : ((q (m + k) : ℕ) : ℤ) = ((q m + k * d + a * (k * (k - 1)) : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hq_nat
    push_cast at h1
    rw [hkk] at h1
    exact h1
  have hid : 4 * (a : ℤ) * (q (m + k) : ℤ) =
      (2 * (a : ℤ) * (k : ℤ) + (d : ℤ) - (a : ℤ)) ^ 2 -
      (((d : ℤ) - (a : ℤ)) ^ 2 - 4 * (a : ℤ) * (q m : ℤ)) := by
    rw [hq_int]
    ring
  have hdvd_zmod : ((4 * (a : ℤ) * (q (m + k) : ℤ) : ℤ) : ZMod p) = 0 := by
    have hr0 : ((r ^ 2 - (((d : ℤ) - (a : ℤ)) ^ 2 - 4 * (a : ℤ) * (q m : ℤ)) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr
    rw [hid]
    push_cast at hr0 ⊢
    rw [hlin]
    exact hr0
  have hdvd_nat : p ∣ 4 * a * q (m + k) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at hdvd_zmod ⊢
    exact hdvd_zmod
  have h4ndvd : ¬ p ∣ 4 := by
    intro h4
    have h2 : p ∣ 2 * 2 := by simpa using h4
    rcases hp.dvd_mul.mp h2 with h | h <;> {
      have hle := Nat.le_of_dvd (by decide) h
      have hge := hp.two_le
      omega
    }
  have hp_dvd_q : p ∣ q (m + k) := by
    rcases hp.dvd_mul.mp hdvd_nat with h4a | hq
    · rcases hp.dvd_mul.mp h4a with h4 | ha
      · exact False.elim (h4ndvd h4)
      · exact False.elim (hpa ha)
    · exact hq
  rcases (hprime (m + k)).eq_one_or_self_of_dvd p hp_dvd_q with h1 | heq
  · exact hp.ne_one h1
  · have hle : q m ≤ q (m + k) := hmono.monotone (Nat.le_add_right m k)
    omega

lemma c4_quad_run_inert_primes_and_not_square
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (m d a L : ℕ) (_ha : 1 ≤ a)
    (hquad : ∀ k < L, q (m + k) = q m + k * d + a * (k * (k - 1))) :
    (∀ p, p.Prime → p ≠ 2 → ¬ p ∣ a → p < q m → p ≤ L →
      ∀ r : ℤ, ¬ ((p : ℤ) ∣ r ^ 2 - (((d : ℤ) - (a : ℤ)) ^ 2 - 4 * (a : ℤ) * (q m : ℤ)))) ∧
    ((∃ p, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ a ∧ p < q m ∧ p ≤ L) →
      ∀ s : ℤ, (((d : ℤ) - (a : ℤ)) ^ 2 - 4 * (a : ℤ) * (q m : ℤ)) ≠ s ^ 2) := by
  have h1 : ∀ p, p.Prime → p ≠ 2 → ¬ p ∣ a → p < q m → p ≤ L →
      ∀ r : ℤ, ¬ ((p : ℤ) ∣ r ^ 2 - (((d : ℤ) - (a : ℤ)) ^ 2 - 4 * (a : ℤ) * (q m : ℤ))) := by
    intro p hp hp2 hpa hlt hpL r hr
    exact c4_toy_quad_run_hits_zero_mod_prime q hmono hprime m d a p hp hp2 hpa hlt
      (fun k hk => hquad k (lt_of_lt_of_le hk hpL)) r hr
  refine ⟨h1, ?_⟩
  rintro ⟨p, hp, hp2, hpa, hlt, hpL⟩ s hs
  apply h1 p hp hp2 hpa hlt hpL s
  rw [hs, sub_self]
  exact dvd_zero _

lemma c4_exists_odd_prime_not_dvd_le
    (a k : ℕ) (ha : 1 ≤ a) (hk : 2 * a < c5_primorial k) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ a ∧ p ≤ c5_nthPrime k := by
  have hndiv : ¬ c5_primorial k ∣ 2 * a := by
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  rcases c3_exists_prime_le_not_dvd_of_not_primorial_dvd k (2 * a) hndiv with ⟨i, hik, hni⟩
  refine ⟨c5_nthPrime i, c5_nthPrime_prime i, ?_, ?_, c5_nthPrime_strictMono.monotone hik⟩
  · intro h2
    apply hni
    rw [h2]
    exact dvd_mul_right 2 a
  · intro hda
    exact hni (dvd_mul_of_dvd_right hda 2)

lemma c4_quad_run_no_square_disc_of_primorial
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (m d a k L : ℕ) (ha : 1 ≤ a) (hk : 2 * a < c5_primorial k)
    (hpm : c5_nthPrime k < q m) (hpL : c5_nthPrime k ≤ L)
    (hquad : ∀ j < L, q (m + j) = q m + j * d + a * (j * (j - 1))) :
    ∀ s : ℤ, (((d : ℤ) - (a : ℤ)) ^ 2 - 4 * (a : ℤ) * (q m : ℤ)) ≠ s ^ 2 := by
  rcases c4_exists_odd_prime_not_dvd_le a k ha hk with ⟨p, hp, hp2, hpa, hple⟩
  exact (c4_quad_run_inert_primes_and_not_square q hmono hprime m d a L ha hquad).2
    ⟨p, hp, hp2, hpa, lt_of_le_of_lt hple hpm, le_trans hple hpL⟩

lemma c4_quad_value_of_const_second_diff
    (q : ℕ → ℕ) (hmono : StrictMono q) (m a L : ℕ)
    (hstep : ∀ j < L, q (m + j + 2) - q (m + j + 1) = (q (m + j + 1) - q (m + j)) + 2 * a) :
    ∀ k ≤ L + 1, q (m + k) = q m + k * (q (m + 1) - q m) + a * (k * (k - 1)) := by
  have hd : ∀ j ≤ L, q (m + j + 1) - q (m + j) = (q (m + 1) - q m) + j * (2 * a) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hrL : r < L := Nat.lt_of_succ_le hr
      have h1 := hstep r hrL
      have h2 := ih (Nat.le_of_lt hrL)
      have h3 : m + (r + 1) = m + r + 1 := by omega
      have h4 : m + (r + 1) + 1 = m + r + 2 := by omega
      rw [h4, h3, h1, h2]
      ring
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hr
    have hrL : r ≤ L := Nat.le_of_succ_le_succ hr
    have hqr := ih (Nat.le_succ_of_le hrL)
    have hdr := hd r hrL
    have hle : q (m + r) ≤ q (m + r + 1) := hmono.monotone (Nat.le_succ (m + r))
    have hadd : q (m + (r + 1)) = q (m + r) + (q (m + r + 1) - q (m + r)) := by
      have hidx : m + (r + 1) = m + r + 1 := by omega
      rw [hidx]
      omega
    have hsq : (r + 1) * r = r * (r - 1) + 2 * r := by
      cases r with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel]
        ring
    rw [hadd, hdr, hqr]
    simp only [Nat.add_sub_cancel]
    rw [hsq]
    ring

lemma c4_const_second_diff_inert_primes
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (m a L : ℕ) (ha : 1 ≤ a)
    (hstep : ∀ j < L, q (m + j + 2) - q (m + j + 1) = (q (m + j + 1) - q (m + j)) + 2 * a) :
    (∀ p, p.Prime → p ≠ 2 → ¬ p ∣ a → p < q m → p ≤ L + 2 →
      ∀ r : ℤ, ¬ ((p : ℤ) ∣ r ^ 2 -
        ((((q (m + 1) - q m : ℕ) : ℤ) - (a : ℤ)) ^ 2 - 4 * (a : ℤ) * (q m : ℤ)))) ∧
    ((∃ p, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ a ∧ p < q m ∧ p ≤ L + 2) →
      ∀ s : ℤ, ((((q (m + 1) - q m : ℕ) : ℤ) - (a : ℤ)) ^ 2 - 4 * (a : ℤ) * (q m : ℤ)) ≠ s ^ 2) := by
  have hquad : ∀ k < L + 2, q (m + k) = q m + k * (q (m + 1) - q m) + a * (k * (k - 1)) := by
    intro k hk
    exact c4_quad_value_of_const_second_diff q hmono m a L hstep k (Nat.lt_succ_iff.mp hk)
  exact c4_quad_run_inert_primes_and_not_square q hmono hprime m (q (m + 1) - q m) a (L + 2) ha hquad

lemma c4_prod_primes_dvd
    (T : Finset ℕ) (d : ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ∣ d) :
    (∏ p ∈ T, p) ∣ d := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_pr : p.Prime := (hT p (Finset.mem_insert_self p s)).1
    have hp_dvd : p ∣ d := (hT p (Finset.mem_insert_self p s)).2
    have hs_dvd : (∏ q ∈ s, q) ∣ d := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp_pr.coprime_iff_not_dvd]
      intro hdvd
      rcases (hp_pr.prime.dvd_finset_prod_iff _).mp hdvd with ⟨q, hqs, hpq⟩
      have hq_pr : q.Prime := (hT q (Finset.mem_insert_of_mem hqs)).1
      rcases hq_pr.eq_one_or_self_of_dvd p hpq with h1 | heq
      · exact hp_pr.ne_one h1
      · exact hp (heq ▸ hqs)
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd

lemma c4_gallagher_larger_sieve
    (A S : Finset ℕ) (X : ℕ) (hX : 1 ≤ X)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ X) (hS : ∀ p ∈ S, p.Prime)
    (hAne : A.Nonempty) :
    (A.card : ℝ) ^ 2 * ∑ p ∈ S, Real.log p / ((A.image (· % p)).card : ℝ) ≤
      (A.card : ℝ) * ∑ p ∈ S, Real.log p +
      (A.card : ℝ) * ((A.card : ℝ) - 1) * Real.log X := by
  classical
  have hlogp_nonneg : ∀ p ∈ S, 0 ≤ Real.log (p : ℝ) := by
    intro p hp
    apply Real.log_nonneg
    have h2 : (2 : ℕ) ≤ p := (hS p hp).two_le
    exact_mod_cast (by omega : 1 ≤ p)
  have hstep1 : ∀ p ∈ S,
      (A.card : ℝ) ^ 2 * (Real.log (p : ℝ) / ((A.image (· % p)).card : ℝ)) ≤
      ∑ a ∈ A, ∑ b ∈ A, if a % p = b % p then Real.log (p : ℝ) else 0 := by
    intro p hp
    let R := A.image (· % p)
    have hR_pos : (0 : ℝ) < (R.card : ℝ) := by
      exact_mod_cast (hAne.image (· % p)).card_pos
    have hfib_sum : ∑ c ∈ R, ((A.filter (fun a => a % p = c)).card : ℝ) = (A.card : ℝ) := by
      have hnat : A.card = ∑ c ∈ R, (A.filter (fun a => a % p = c)).card :=
        Finset.card_eq_sum_card_fiberwise (f := (· % p)) (s := A) (t := R)
          (fun a ha => Finset.mem_image_of_mem _ ha)
      exact_mod_cast hnat.symm
    have hcs : (A.card : ℝ) ^ 2 ≤
        (R.card : ℝ) * ∑ c ∈ R, ((A.filter (fun a => a % p = c)).card : ℝ) ^ 2 := by
      rw [← hfib_sum]
      exact sq_sum_le_card_mul_sum_sq
    have hdiv : (A.card : ℝ) ^ 2 / (R.card : ℝ) ≤
        ∑ c ∈ R, ((A.filter (fun a => a % p = c)).card : ℝ) ^ 2 :=
      (div_le_iff₀ hR_pos).mpr (by linarith)
    have hpair : ∑ c ∈ R, ((A.filter (fun a => a % p = c)).card : ℝ) ^ 2 =
        ∑ a ∈ A, ∑ b ∈ A, if a % p = b % p then (1 : ℝ) else 0 := by
      have h1 : ∀ a ∈ A, (∑ b ∈ A, if a % p = b % p then (1 : ℝ) else 0) =
          ((A.filter (fun b => b % p = a % p)).card : ℝ) := by
        intro a _
        rw [Finset.sum_boole]
        congr 2
        ext b
        simp only [Finset.mem_filter, eq_comm]
      rw [Finset.sum_congr rfl h1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := (· % p)) (s := A) (t := R)
        (fun a ha => Finset.mem_image_of_mem _ ha)]
      apply Finset.sum_congr rfl
      intro c _
      have hconst : ∑ x ∈ A.filter (fun a => a % p = c),
          ((A.filter (fun b => b % p = x % p)).card : ℝ) =
          ∑ _x ∈ A.filter (fun a => a % p = c), ((A.filter (fun b => b % p = c)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, sq]
    have hmul : (A.card : ℝ) ^ 2 * (Real.log (p : ℝ) / (R.card : ℝ)) ≤
        (∑ a ∈ A, ∑ b ∈ A, if a % p = b % p then (1 : ℝ) else 0) * Real.log (p : ℝ) := by
      have heq : (A.card : ℝ) ^ 2 * (Real.log (p : ℝ) / (R.card : ℝ)) =
          ((A.card : ℝ) ^ 2 / (R.card : ℝ)) * Real.log (p : ℝ) := by ring
      rw [heq, ← hpair]
      exact mul_le_mul_of_nonneg_right hdiv (hlogp_nonneg p hp)
    calc (A.card : ℝ) ^ 2 * (Real.log (p : ℝ) / (R.card : ℝ))
        ≤ (∑ a ∈ A, ∑ b ∈ A, if a % p = b % p then (1 : ℝ) else 0) * Real.log (p : ℝ) := hmul
      _ = ∑ a ∈ A, ∑ b ∈ A, if a % p = b % p then Real.log (p : ℝ) else 0 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _
          split_ifs <;> ring
  have hsum1 : (A.card : ℝ) ^ 2 * ∑ p ∈ S, Real.log (p : ℝ) / ((A.image (· % p)).card : ℝ) ≤
      ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, if a % p = b % p then Real.log (p : ℝ) else 0 := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ S, (A.card : ℝ) ^ 2 * (Real.log (p : ℝ) / ((A.image (· % p)).card : ℝ))
        ≤ ∑ p ∈ S, ∑ a ∈ A, ∑ b ∈ A, if a % p = b % p then Real.log (p : ℝ) else 0 :=
          Finset.sum_le_sum hstep1
      _ = ∑ a ∈ A, ∑ p ∈ S, ∑ b ∈ A, if a % p = b % p then Real.log (p : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, if a % p = b % p then Real.log (p : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
  have hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      (∑ p ∈ S, if a % p = b % p then Real.log (p : ℝ) else 0) ≤ Real.log (X : ℝ) := by
    intro a ha b hb hab
    let d := max a b - min a b
    have hd_pos : 1 ≤ d := by
      dsimp only [d]
      omega
    have hd_le : d ≤ X := by
      have ha' := hA a ha
      have hb' := hA b hb
      dsimp only [d]
      omega
    let T := S.filter (fun p => p ∣ d)
    have hle_T : (∑ p ∈ S, if a % p = b % p then Real.log (p : ℝ) else 0) ≤
        ∑ p ∈ T, Real.log (p : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with hmod hdvd
      · exact le_rfl
      · exfalso
        apply hdvd
        have hsub : p ∣ max a b - min a b := by
          rcases le_total a b with hle | hle
          · rw [max_eq_right hle, min_eq_left hle]
            exact (Nat.modEq_iff_dvd' hle).mp hmod
          · rw [max_eq_left hle, min_eq_right hle]
            exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
        exact hsub
      · exact hlogp_nonneg p hp
      · exact le_rfl
    have hprod_dvd : (∏ p ∈ T, p) ∣ d :=
      c4_prod_primes_dvd T d (fun p hp =>
        ⟨hS p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
    have hprod_pos : 0 < ∏ p ∈ T, p := by
      apply Finset.prod_pos
      intro p hp
      exact (hS p (Finset.mem_filter.mp hp).1).pos
    have hprod_le_X : ∏ p ∈ T, p ≤ X := le_trans (Nat.le_of_dvd (by omega) hprod_dvd) hd_le
    have hlog_eq : ∑ p ∈ T, Real.log (p : ℝ) = Real.log ((∏ p ∈ T, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (hS p (Finset.mem_filter.mp hp).1).ne_zero
    calc (∑ p ∈ S, if a % p = b % p then Real.log (p : ℝ) else 0)
        ≤ ∑ p ∈ T, Real.log (p : ℝ) := hle_T
      _ = Real.log ((∏ p ∈ T, p : ℕ) : ℝ) := hlog_eq
      _ ≤ Real.log (X : ℝ) := by
          apply Real.log_le_log (by exact_mod_cast hprod_pos)
          exact_mod_cast hprod_le_X
  have hsum2 : (∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, if a % p = b % p then Real.log (p : ℝ) else 0) ≤
      (A.card : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) +
      (A.card : ℝ) * ((A.card : ℝ) - 1) * Real.log (X : ℝ) := by
    have hinner : ∀ a ∈ A,
        (∑ b ∈ A, ∑ p ∈ S, if a % p = b % p then Real.log (p : ℝ) else 0) ≤
        (∑ p ∈ S, Real.log (p : ℝ)) + ((A.card : ℝ) - 1) * Real.log (X : ℝ) := by
      intro a ha
      rw [← Finset.add_sum_erase _ _ ha]
      have hdiag : (∑ p ∈ S, if a % p = a % p then Real.log (p : ℝ) else 0) =
          ∑ p ∈ S, Real.log (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro p _
        simp only [ite_true]
      rw [hdiag]
      have herase : (∑ b ∈ A.erase a, ∑ p ∈ S, if a % p = b % p then Real.log (p : ℝ) else 0) ≤
          ∑ _b ∈ A.erase a, Real.log (X : ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        exact hoff a ha b (Finset.mem_of_mem_erase hb) (Ne.symm (Finset.ne_of_mem_erase hb))
      have hcard_erase : ((A.erase a).card : ℝ) = (A.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem ha]
        have hpos : 1 ≤ A.card := hAne.card_pos
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at herase
      linarith
    calc (∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, if a % p = b % p then Real.log (p : ℝ) else 0)
        ≤ ∑ _a ∈ A, ((∑ p ∈ S, Real.log (p : ℝ)) + ((A.card : ℝ) - 1) * Real.log (X : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = (A.card : ℝ) * ((∑ p ∈ S, Real.log (p : ℝ)) + ((A.card : ℝ) - 1) * Real.log (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (A.card : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) +
          (A.card : ℝ) * ((A.card : ℝ) - 1) * Real.log (X : ℝ) := by ring
  exact le_trans hsum1 hsum2

lemma c4_gallagher_card_bound_of_occ_le
    (A S : Finset ℕ) (X : ℕ) (hX : 1 ≤ X)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ X) (hS : ∀ p ∈ S, p.Prime)
    (hAne : A.Nonempty) (f : ℕ → ℝ)
    (hf_pos : ∀ p ∈ S, 0 < f p)
    (hf_occ : ∀ p ∈ S, ((A.image (· % p)).card : ℝ) ≤ f p) :
    (A.card : ℝ) * ((∑ p ∈ S, Real.log (p : ℝ) / f p) - Real.log (X : ℝ)) ≤
      (∑ p ∈ S, Real.log (p : ℝ)) - Real.log (X : ℝ) := by
  have hgal := c4_gallagher_larger_sieve A S X hX hA hS hAne
  have hsum_le : ∑ p ∈ S, Real.log (p : ℝ) / f p ≤
      ∑ p ∈ S, Real.log (p : ℝ) / ((A.image (· % p)).card : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := by
      apply Real.log_nonneg
      have h2 : (2 : ℕ) ≤ p := (hS p hp).two_le
      exact_mod_cast (by omega : 1 ≤ p)
    have hcard_pos : (0 : ℝ) < ((A.image (· % p)).card : ℝ) := by
      exact_mod_cast (hAne.image (· % p)).card_pos
    exact div_le_div_of_nonneg_left hlog_nn hcard_pos (hf_occ p hp)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast hAne.card_pos
  have hA_sq_nn : (0 : ℝ) ≤ (A.card : ℝ) ^ 2 := sq_nonneg _
  have hmul : (A.card : ℝ) ^ 2 * ∑ p ∈ S, Real.log (p : ℝ) / f p ≤
      (A.card : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) +
      (A.card : ℝ) * ((A.card : ℝ) - 1) * Real.log (X : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hsum_le hA_sq_nn) hgal
  nlinarith

lemma c4_gallagher_for_strictMono_primes
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (N : ℕ) (hN : 1 ≤ N) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (N : ℝ) ^ 2 * ∑ p ∈ S, Real.log (p : ℝ) / ((((Finset.range N).image q).image (· % p)).card : ℝ) ≤
      (N : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) +
      (N : ℝ) * ((N : ℝ) - 1) * Real.log (q N : ℝ) := by
  let A := (Finset.range N).image q
  have hcard : A.card = N := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  have hX : 1 ≤ q N := (hprime N).one_le
  have hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ q N := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
    refine ⟨(hprime k).one_le, ?_⟩
    exact hmono.monotone (le_of_lt (Finset.mem_range.mp hk))
  have hgal := c4_gallagher_larger_sieve A S (q N) hX hA hS hAne
  rwa [hcard] at hgal

lemma c4_fiber_card_lt_prime
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (_hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (D p N : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ D) (hN : p < q N) :
    ((Finset.Ico N (N + p)).filter (fun n => q (n + 1) - q n = D)).card < p := by
  have hle : ((Finset.Ico N (N + p)).filter (fun n => q (n + 1) - q n = D)).card ≤ p := by
    calc ((Finset.Ico N (N + p)).filter (fun n => q (n + 1) - q n = D)).card
        ≤ (Finset.Ico N (N + p)).card := Finset.card_filter_le _ _
      _ = p := by rw [Nat.card_Ico]; omega
  by_contra hge
  have hcard : ((Finset.Ico N (N + p)).filter (fun n => q (n + 1) - q n = D)).card = p := by
    omega
  have heq : (Finset.Ico N (N + p)).filter (fun n => q (n + 1) - q n = D) = Finset.Ico N (N + p) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcard, Nat.card_Ico]; omega)
  have hall : ∀ j < p, q (N + j + 1) - q (N + j) = D := by
    intro j hj
    have hmem : N + j ∈ (Finset.Ico N (N + p)).filter (fun n => q (n + 1) - q n = D) := by
      rw [heq, Finset.mem_Ico]
      omega
    exact (Finset.mem_filter.mp hmem).2
  have : Fact p.Prime := ⟨hp⟩
  have hDne : (D : ZMod p) ≠ 0 := by
    intro h
    exact hndvd ((ZMod.natCast_eq_zero_iff D p).mp h)
  let kz : ZMod p := -(q N : ZMod p) * (D : ZMod p)⁻¹
  let k : ℕ := kz.val
  have hk_lt : k < p := ZMod.val_lt kz
  have hqk : q (N + k) = q N + k * D :=
    c3_ap_value q hmono N D k (fun j hj => hall j (lt_trans hj hk_lt))
  have hdvd : p ∣ q (N + k) := by
    rw [hqk, ← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp only [kz]
    rw [mul_assoc, inv_mul_cancel₀ hDne, mul_one]
    exact add_neg_cancel _
  rcases (hprime (N + k)).eq_one_or_self_of_dvd p hdvd with h1 | hpeq
  · exact hp.ne_one h1
  · have hqle : q N ≤ q (N + k) := hmono.monotone (Nat.le_add_right N k)
    omega

lemma c4_fiber_card_lt_prime_Ico
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (D p M N : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ D) (hM : p < q M) :
    ((Finset.Ico M N).filter (fun n => q (n + 1) - q n = D)).card < p := by
  let F := (Finset.Ico M N).filter (fun n => q (n + 1) - q n = D)
  change F.card < p
  by_cases hne : F.Nonempty
  · let a := F.min' hne
    let b := F.max' hne
    have ha_mem : a ∈ F := Finset.min'_mem F hne
    have hb_mem : b ∈ F := Finset.max'_mem F hne
    have ha_ge : M ≤ a := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha_mem).1).1
    have ha_eq : q (a + 1) - q a = D := (Finset.mem_filter.mp ha_mem).2
    have hb_eq : q (b + 1) - q b = D := (Finset.mem_filter.mp hb_mem).2
    have hsub_Icc : F ⊆ Finset.Ico a (b + 1) := by
      intro x hx
      rw [Finset.mem_Ico]
      exact ⟨Finset.min'_le F x hx, Nat.lt_succ_of_le (Finset.le_max' F x hx)⟩
    by_contra hge
    have hcard_ge : p ≤ F.card := by omega
    have hlen : p ≤ b + 1 - a := by
      have h1 : F.card ≤ (Finset.Ico a (b + 1)).card := Finset.card_le_card hsub_Icc
      rw [Nat.card_Ico] at h1
      omega
    have hsub_run : Finset.Ico a (a + p) ⊆
        (Finset.Ico a (a + p)).filter (fun n => q (n + 1) - q n = D) := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨hx, ?_⟩
      rw [Finset.mem_Ico] at hx
      have hdm := c3_diff_mono q hconv
      have h1 : D ≤ q (x + 1) - q x := ha_eq ▸ hdm hx.1
      have h2 : q (x + 1) - q x ≤ D := hb_eq ▸ hdm (by omega : x ≤ b)
      omega
    have hcard_p : p ≤ ((Finset.Ico a (a + p)).filter (fun n => q (n + 1) - q n = D)).card := by
      have h1 := Finset.card_le_card hsub_run
      rw [Nat.card_Ico] at h1
      omega
    have hlt_p := c4_fiber_card_lt_prime q hmono hprime hconv D p a hp hndvd
      (lt_of_lt_of_le hM (hmono.monotone ha_ge))
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact hp.pos

lemma c4_activeDiffs_filter_dvd_card_le
    (q : ℕ → ℕ) (hmono : StrictMono q) (N X m : ℕ) (hm : 1 ≤ m) :
    ((c2_activeDiffs q N X).filter (fun D => m ∣ D)).card ≤ X / m := by
  have hsub : (c2_activeDiffs q N X).filter (fun D => m ∣ D) ⊆
      (Finset.Icc 1 (X / m)).image (fun t => m * t) := by
    intro D hD
    rw [Finset.mem_filter] at hD
    rcases hD with ⟨hact, ⟨t, rfl⟩⟩
    dsimp only [c2_activeDiffs] at hact
    rcases Finset.mem_image.mp hact with ⟨k, hk, hkeq⟩
    have hpos : 0 < m * t := by
      rw [← hkeq]
      have hlt : q k < q (k + 1) := hmono (Nat.lt_succ_self k)
      omega
    have hleX : m * t ≤ X := by
      rw [← hkeq]
      exact (Finset.mem_filter.mp hk).2
    have ht_ge : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at hpos
      · exact ht
    have ht_le : t ≤ X / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hleX)
    rw [Finset.mem_image]
    exact ⟨t, Finset.mem_Icc.mpr ⟨ht_ge, ht_le⟩, rfl⟩
  calc ((c2_activeDiffs q N X).filter (fun D => m ∣ D)).card
      ≤ ((Finset.Icc 1 (X / m)).image (fun t => m * t)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (X / m)).card := Finset.card_image_le
    _ = X / m := by rw [Nat.card_Icc, Nat.add_sub_cancel]

lemma c4_uncond_linear_diff_bound
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) :
    n ≤ 3 * (q (n + 1) - q n) + 7 := by
  let X := q (n + 1) - q n
  let N := n + 1
  have hq0 : 2 ≤ q 0 := (hprime 0).two_le
  have hq4 : 5 < q 4 := by
    have h1 : q 0 < q 1 := hmono (by decide)
    have h2 : q 1 < q 2 := hmono (by decide)
    have h3 : q 2 < q 3 := hmono (by decide)
    have h4 : q 3 < q 4 := hmono (by decide)
    omega
  have hP0 : c5_primorial 0 = 2 := c3_primorial_zero
  have hp0 : c5_nthPrime 0 = 2 := c5_nthPrime_zero
  have hp1_le : c5_nthPrime 1 ≤ 4 := by
    have h := c2_nthPrime_succ_le_two_mul 0
    rw [hp0] at h
    exact h
  have hval1 : c5_nthPrime 1 = 3 := by
    have hpr1 : (c5_nthPrime 1).Prime := c5_nthPrime_prime 1
    have hlt1 : 2 < c5_nthPrime 1 := hp0 ▸ c5_nthPrime_strictMono (by decide : 0 < 1)
    have hne4 : c5_nthPrime 1 ≠ 4 := fun h => by rw [h] at hpr1; exact absurd hpr1 (by decide)
    omega
  have hp2 : c5_nthPrime 2 ≤ 5 := by
    have hpr2 : (c5_nthPrime 2).Prime := c5_nthPrime_prime 2
    have hlt2 : 3 < c5_nthPrime 2 := hval1 ▸ c5_nthPrime_strictMono (by decide : 1 < 2)
    have hle2 : c5_nthPrime 2 ≤ 6 := by
      have h := c2_nthPrime_succ_le_two_mul 1
      rw [hval1] at h
      exact h
    have hne4 : c5_nthPrime 2 ≠ 4 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
    have hne6 : c5_nthPrime 2 ≠ 6 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
    omega
  have hP1 : c5_primorial 1 = 6 := by
    rw [c5_primorial_succ 0, hP0, hval1]
  let A_tail := (Finset.range N).filter (fun k => q (k + 1) - q k ≤ X ∧ c5_primorial 2 ∣ q (k + 1) - q k)
  let A_head := (Finset.Ico 4 N).filter (fun k => q (k + 1) - q k ≤ X ∧ ¬ c5_primorial 2 ∣ q (k + 1) - q k)
  have htail_card : A_tail.card ≤ 4 * (X / 6) := by
    have h := c3_primorial_tail_card_le q hmono hprime hconv 1 N X
    rw [hP1] at h
    exact h
  have hhead_card : A_head.card ≤ 4 * (c2_activeDiffs q N X).card := by
    have hmaps : ∀ k ∈ A_head, q (k + 1) - q k ∈ c2_activeDiffs q N X := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      dsimp only [c2_activeDiffs]
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1.2, hk.2.1⟩, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ D ∈ c2_activeDiffs q N X, (A_head.filter (fun k => q (k + 1) - q k = D)).card
        ≤ ∑ _D ∈ c2_activeDiffs q N X, 4 := by
          apply Finset.sum_le_sum
          intro D _
          by_cases hdiv : c5_primorial 2 ∣ D
          · have hempty : A_head.filter (fun k => q (k + 1) - q k = D) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro k hk heq
              exact (Finset.mem_filter.mp hk).2.2 (heq.symm ▸ hdiv)
            rw [hempty, Finset.card_empty]
            omega
          · rcases c3_exists_prime_le_not_dvd_of_not_primorial_dvd 2 D hdiv with ⟨i, hi, hni⟩
            have hpi_le : c5_nthPrime i ≤ 5 := le_trans (c5_nthPrime_strictMono.monotone hi) hp2
            have hsub : A_head.filter (fun k => q (k + 1) - q k = D) ⊆
                (Finset.Ico 4 N).filter (fun k => q (k + 1) - q k = D) := by
              intro k hk
              rw [Finset.mem_filter] at hk ⊢
              exact ⟨(Finset.mem_filter.mp hk.1).1, hk.2⟩
            have hlt := c4_fiber_card_lt_prime_Ico q hmono hprime hconv D (c5_nthPrime i) 4 N
              (c5_nthPrime_prime i) hni (lt_of_le_of_lt hpi_le hq4)
            have hle := Finset.card_le_card hsub
            omega
      _ = (c2_activeDiffs q N X).card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 4 * (c2_activeDiffs q N X).card := mul_comm _ _
  have hact_card : (c2_activeDiffs q N X).card ≤ X / 2 + 1 :=
    c3_activeDiffs_card_le q hmono hprime N X
  have hcover : Finset.range N ⊆ Finset.range 4 ∪ (A_tail ∪ A_head) := by
    intro k hk
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hk4 : k < 4
    · exact Or.inl (Finset.mem_range.mpr hk4)
    · right
      have hkle : q (k + 1) - q k ≤ X := by
        rw [Finset.mem_range] at hk
        exact c3_diff_mono q hconv (by omega : k ≤ n)
      by_cases hdiv : c5_primorial 2 ∣ q (k + 1) - q k
      · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hkle, hdiv⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hk⟩, hkle, hdiv⟩)
  have hN_le : N ≤ 4 + A_tail.card + A_head.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (Finset.range 4) (A_tail ∪ A_head)
    have h3 := Finset.card_union_le A_tail A_head
    rw [Finset.card_range] at h1
    rw [Finset.card_range] at h2
    omega
  omega

lemma c4_uncond_quadratic_lower_bound
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) :
    n * (n - 1) ≤ 6 * q n + 14 * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hdiff := c4_uncond_linear_diff_bound q hmono hprime hconv k
    have hle : q k ≤ q (k + 1) := hmono.monotone (Nat.le_succ k)
    have hstep : 6 * q (k + 1) = 6 * q k + 6 * (q (k + 1) - q k) := by omega
    have hsq : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel]
        ring
    simp only [Nat.add_sub_cancel]
    omega

lemma c4_uncond_quadratic_lower_bound_real
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / 6 - 15 / (6 * (n : ℝ)) ≤ (q n : ℝ) / (n : ℝ) ^ 2 := by
  have hnat := c4_uncond_quadratic_lower_bound q hmono hprime hconv n
  have hsq : n * n ≤ 6 * q n + 15 * n := by
    have hmul : n * (n - 1) + n = n * n := by
      cases n with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  have hreal : (n : ℝ) ^ 2 ≤ 6 * (q n : ℝ) + 15 * (n : ℝ) := by
    have hcast : ((n * n : ℕ) : ℝ) ≤ ((6 * q n + 15 * n : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at hcast
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hdiff : (q n : ℝ) / (n : ℝ) ^ 2 - (1 / 6 - 15 / (6 * (n : ℝ))) =
      (6 * (q n : ℝ) + 15 * (n : ℝ) - (n : ℝ) ^ 2) / (6 * (n : ℝ) ^ 2) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (6 * (q n : ℝ) + 15 * (n : ℝ) - (n : ℝ) ^ 2) / (6 * (n : ℝ) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  linarith

lemma c4_uncond_linear_diff_bound_two
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) :
    n ≤ 2 * (q (n + 1) - q n) + 5 := by
  let X := q (n + 1) - q n
  let N := n + 1
  have hq0 : 2 ≤ q 0 := (hprime 0).two_le
  have hq4 : 5 < q 4 := by
    have h1 : q 0 < q 1 := hmono (by decide)
    have h2 : q 1 < q 2 := hmono (by decide)
    have h3 : q 2 < q 3 := hmono (by decide)
    have h4 : q 3 < q 4 := hmono (by decide)
    omega
  have hP0 : c5_primorial 0 = 2 := c3_primorial_zero
  have hp0 : c5_nthPrime 0 = 2 := c5_nthPrime_zero
  have hval1 : c5_nthPrime 1 = 3 := by
    have hpr1 : (c5_nthPrime 1).Prime := c5_nthPrime_prime 1
    have hlt1 : 2 < c5_nthPrime 1 := hp0 ▸ c5_nthPrime_strictMono (by decide : 0 < 1)
    have hle1 : c5_nthPrime 1 ≤ 4 := by
      have h := c2_nthPrime_succ_le_two_mul 0
      rw [hp0] at h
      exact h
    have hne4 : c5_nthPrime 1 ≠ 4 := fun h => by rw [h] at hpr1; exact absurd hpr1 (by decide)
    omega
  have hp2 : c5_nthPrime 2 ≤ 5 := by
    have hpr2 : (c5_nthPrime 2).Prime := c5_nthPrime_prime 2
    have hlt2 : 3 < c5_nthPrime 2 := hval1 ▸ c5_nthPrime_strictMono (by decide : 1 < 2)
    have hle2 : c5_nthPrime 2 ≤ 6 := by
      have h := c2_nthPrime_succ_le_two_mul 1
      rw [hval1] at h
      exact h
    have hne4 : c5_nthPrime 2 ≠ 4 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
    have hne6 : c5_nthPrime 2 ≠ 6 := fun h => by rw [h] at hpr2; exact absurd hpr2 (by decide)
    omega
  have hP1 : c5_primorial 1 = 6 := by
    rw [c5_primorial_succ 0, hP0, hval1]
  let A_tail := (Finset.range N).filter (fun k => q (k + 1) - q k ≤ X ∧ c5_primorial 2 ∣ q (k + 1) - q k)
  let A_head := (Finset.Ico 4 N).filter (fun k => q (k + 1) - q k ≤ X ∧ ¬ c5_primorial 2 ∣ q (k + 1) - q k)
  have htail_card : A_tail.card ≤ 4 * (X / 6) := by
    have h := c3_primorial_tail_card_le q hmono hprime hconv 1 N X
    rw [hP1] at h
    exact h
  have hhead_card : A_head.card ≤ 2 * (c2_activeDiffs q N X).card +
      2 * ((c2_activeDiffs q N X).filter (fun D => 6 ∣ D)).card := by
    have hmaps : ∀ k ∈ A_head, q (k + 1) - q k ∈ c2_activeDiffs q N X := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      dsimp only [c2_activeDiffs]
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1.2, hk.2.1⟩, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hpt : ∀ D ∈ c2_activeDiffs q N X,
        (A_head.filter (fun k => q (k + 1) - q k = D)).card ≤ 2 + if 6 ∣ D then 2 else 0 := by
      intro D _
      by_cases hdiv30 : c5_primorial 2 ∣ D
      · have hempty : A_head.filter (fun k => q (k + 1) - q k = D) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k hk heq
          exact (Finset.mem_filter.mp hk).2.2 (heq.symm ▸ hdiv30)
        rw [hempty, Finset.card_empty]
        omega
      · by_cases hdiv6 : 6 ∣ D
        · rcases c3_exists_prime_le_not_dvd_of_not_primorial_dvd 2 D hdiv30 with ⟨i, hi, hni⟩
          have hpi_le : c5_nthPrime i ≤ 5 := le_trans (c5_nthPrime_strictMono.monotone hi) hp2
          have hsub : A_head.filter (fun k => q (k + 1) - q k = D) ⊆
              (Finset.Ico 4 N).filter (fun k => q (k + 1) - q k = D) := by
            intro k hk
            rw [Finset.mem_filter] at hk ⊢
            exact ⟨(Finset.mem_filter.mp hk.1).1, hk.2⟩
          have hlt := c4_fiber_card_lt_prime_Ico q hmono hprime hconv D (c5_nthPrime i) 4 N
            (c5_nthPrime_prime i) hni (lt_of_le_of_lt hpi_le hq4)
          have hle := Finset.card_le_card hsub
          simp only [if_pos hdiv6]
          omega
        · have hndivP1 : ¬ c5_primorial 1 ∣ D := by rwa [hP1]
          rcases c3_exists_prime_le_not_dvd_of_not_primorial_dvd 1 D hndivP1 with ⟨i, hi, hni⟩
          have hpi_le : c5_nthPrime i ≤ 3 := by
            have h := c5_nthPrime_strictMono.monotone hi
            omega
          have hsub : A_head.filter (fun k => q (k + 1) - q k = D) ⊆
              (Finset.Ico 4 N).filter (fun k => q (k + 1) - q k = D) := by
            intro k hk
            rw [Finset.mem_filter] at hk ⊢
            exact ⟨(Finset.mem_filter.mp hk.1).1, hk.2⟩
          have hlt := c4_fiber_card_lt_prime_Ico q hmono hprime hconv D (c5_nthPrime i) 4 N
            (c5_nthPrime_prime i) hni (by omega)
          have hle := Finset.card_le_card hsub
          simp only [if_neg hdiv6]
          omega
    calc ∑ D ∈ c2_activeDiffs q N X, (A_head.filter (fun k => q (k + 1) - q k = D)).card
        ≤ ∑ D ∈ c2_activeDiffs q N X, (2 + if 6 ∣ D then 2 else 0) := Finset.sum_le_sum hpt
      _ = ∑ _D ∈ c2_activeDiffs q N X, 2 +
          ∑ D ∈ c2_activeDiffs q N X, (if 6 ∣ D then 2 else 0) := Finset.sum_add_distrib
      _ = 2 * (c2_activeDiffs q N X).card +
          2 * ((c2_activeDiffs q N X).filter (fun D => 6 ∣ D)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.sum_filter,
            Finset.sum_const, smul_eq_mul, mul_comm ((_ : Finset ℕ).card) 2]
  have hact6_card : ((c2_activeDiffs q N X).filter (fun D => 6 ∣ D)).card ≤ X / 6 := by
    have hsub : (c2_activeDiffs q N X).filter (fun D => 6 ∣ D) ⊆
        (Finset.Icc 1 (X / 6)).image (fun t => 6 * t) := by
      intro D hD
      rw [Finset.mem_filter] at hD
      rcases hD with ⟨hact, ⟨t, rfl⟩⟩
      dsimp only [c2_activeDiffs] at hact
      rcases Finset.mem_image.mp hact with ⟨k, hk, hkeq⟩
      have hpos : 0 < 6 * t := by
        rw [← hkeq]
        have hlt : q k < q (k + 1) := hmono (Nat.lt_succ_self k)
        omega
      have hleX : 6 * t ≤ X := by
        rw [← hkeq]
        exact (Finset.mem_filter.mp hk).2
      rw [Finset.mem_image]
      exact ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    calc ((c2_activeDiffs q N X).filter (fun D => 6 ∣ D)).card
        ≤ ((Finset.Icc 1 (X / 6)).image (fun t => 6 * t)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (X / 6)).card := Finset.card_image_le
      _ = X / 6 := by rw [Nat.card_Icc]; omega
  have hact_card : (c2_activeDiffs q N X).card ≤ X / 2 + 1 :=
    c3_activeDiffs_card_le q hmono hprime N X
  have hcover : Finset.range N ⊆ Finset.range 4 ∪ (A_tail ∪ A_head) := by
    intro k hk
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hk4 : k < 4
    · exact Or.inl (Finset.mem_range.mpr hk4)
    · right
      have hkle : q (k + 1) - q k ≤ X := by
        rw [Finset.mem_range] at hk
        exact c3_diff_mono q hconv (by omega : k ≤ n)
      by_cases hdiv : c5_primorial 2 ∣ q (k + 1) - q k
      · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hkle, hdiv⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hk⟩, hkle, hdiv⟩)
  have hN_le : N ≤ 4 + A_tail.card + A_head.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (Finset.range 4) (A_tail ∪ A_head)
    have h3 := Finset.card_union_le A_tail A_head
    rw [Finset.card_range] at h1
    rw [Finset.card_range] at h2
    omega
  omega

lemma c4_uncond_quadratic_lower_bound_quarter
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) / 4 - 11 / (4 * (n : ℝ)) ≤ (q n : ℝ) / (n : ℝ) ^ 2 := by
  have hnat : ∀ m : ℕ, m * (m - 1) ≤ 4 * q m + 10 * m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hdiff := c4_uncond_linear_diff_bound_two q hmono hprime hconv k
      have hle : q k ≤ q (k + 1) := hmono.monotone (Nat.le_succ k)
      have hstep : 4 * q (k + 1) = 4 * q k + 4 * (q (k + 1) - q k) := by omega
      have hsq : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ j =>
          simp only [Nat.add_sub_cancel]
          ring
      simp only [Nat.add_sub_cancel]
      omega
  have hsq : n * n ≤ 4 * q n + 11 * n := by
    have hmul : n * (n - 1) + n = n * n := by
      cases n with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
    have h1 := hnat n
    omega
  have hreal : (n : ℝ) ^ 2 ≤ 4 * (q n : ℝ) + 11 * (n : ℝ) := by
    have hcast : ((n * n : ℕ) : ℝ) ≤ ((4 * q n + 11 * n : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at hcast
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hdiff : (q n : ℝ) / (n : ℝ) ^ 2 - (1 / 4 - 11 / (4 * (n : ℝ))) =
      (4 * (q n : ℝ) + 11 * (n : ℝ) - (n : ℝ) ^ 2) / (4 * (n : ℝ) ^ 2) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (4 * (q n : ℝ) + 11 * (n : ℝ) - (n : ℝ) ^ 2) / (4 * (n : ℝ) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  linarith

lemma c4_uncond_linear_diff_bound_23_15
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) :
    15 * n ≤ 23 * (q (n + 1) - q n) + 75 := by
  let X := q (n + 1) - q n
  let N := n + 1
  have hq0 : 2 ≤ q 0 := (hprime 0).two_le
  have hq1 : 3 ≤ q 1 := by
    have h := hmono (by decide : 0 < 1)
    omega
  have hq2 : 5 ≤ q 2 := by
    have h := hmono (by decide : 1 < 2)
    have hne4 : q 2 ≠ 4 := fun heq => absurd (heq ▸ hprime 2) (by decide)
    omega
  have hq3 : 7 ≤ q 3 := by
    have h := hmono (by decide : 2 < 3)
    have hne6 : q 3 ≠ 6 := fun heq => absurd (heq ▸ hprime 3) (by decide)
    omega
  have hq4 : 7 < q 4 := lt_of_le_of_lt hq3 (hmono (by decide : 3 < 4))
  have hP0 : c5_primorial 0 = 2 := c3_primorial_zero
  have hp0 : c5_nthPrime 0 = 2 := c5_nthPrime_zero
  have hval1 : c5_nthPrime 1 = 3 := by
    have hpr1 : (c5_nthPrime 1).Prime := c5_nthPrime_prime 1
    have hlt1 : 2 < c5_nthPrime 1 := hp0 ▸ c5_nthPrime_strictMono (by decide : 0 < 1)
    have hle1 : c5_nthPrime 1 ≤ 4 := by
      have h := c2_nthPrime_succ_le_two_mul 0
      rw [hp0] at h
      exact h
    have hne4 : c5_nthPrime 1 ≠ 4 := fun h => absurd (h ▸ hpr1) (by decide)
    omega
  have hval2 : c5_nthPrime 2 = 5 := by
    have hpr2 : (c5_nthPrime 2).Prime := c5_nthPrime_prime 2
    have hlt2 : 3 < c5_nthPrime 2 := hval1 ▸ c5_nthPrime_strictMono (by decide : 1 < 2)
    have hle2 : c5_nthPrime 2 ≤ 6 := by
      have h := c2_nthPrime_succ_le_two_mul 1
      rw [hval1] at h
      exact h
    have hne4 : c5_nthPrime 2 ≠ 4 := fun h => absurd (h ▸ hpr2) (by decide)
    have hne6 : c5_nthPrime 2 ≠ 6 := fun h => absurd (h ▸ hpr2) (by decide)
    omega
  have hval3 : c5_nthPrime 3 = 7 := by
    have hpr3 : (c5_nthPrime 3).Prime := c5_nthPrime_prime 3
    have hlt3 : 5 < c5_nthPrime 3 := hval2 ▸ c5_nthPrime_strictMono (by decide : 2 < 3)
    have hle3 : c5_nthPrime 3 ≤ 10 := by
      have h := c2_nthPrime_succ_le_two_mul 2
      rw [hval2] at h
      exact h
    have hne6 : c5_nthPrime 3 ≠ 6 := fun h => absurd (h ▸ hpr3) (by decide)
    have hne8 : c5_nthPrime 3 ≠ 8 := fun h => absurd (h ▸ hpr3) (by decide)
    have hne9 : c5_nthPrime 3 ≠ 9 := fun h => absurd (h ▸ hpr3) (by decide)
    have hne10 : c5_nthPrime 3 ≠ 10 := fun h => absurd (h ▸ hpr3) (by decide)
    omega
  have hP1 : c5_primorial 1 = 6 := by rw [c5_primorial_succ 0, hP0, hval1]
  have hP2 : c5_primorial 2 = 30 := by rw [c5_primorial_succ 1, hP1, hval2]
  let A_tail := (Finset.range N).filter (fun k => q (k + 1) - q k ≤ X ∧ c5_primorial 3 ∣ q (k + 1) - q k)
  let A_head := (Finset.Ico 4 N).filter (fun k => q (k + 1) - q k ≤ X ∧ ¬ c5_primorial 3 ∣ q (k + 1) - q k)
  have htail_card : A_tail.card ≤ 4 * (X / 30) := by
    have h := c3_primorial_tail_card_le q hmono hprime hconv 2 N X
    rw [hP2] at h
    exact h
  have hhead_card : A_head.card ≤ 2 * (c2_activeDiffs q N X).card +
      2 * ((c2_activeDiffs q N X).filter (fun D => 6 ∣ D)).card +
      2 * ((c2_activeDiffs q N X).filter (fun D => 30 ∣ D)).card := by
    have hmaps : ∀ k ∈ A_head, q (k + 1) - q k ∈ c2_activeDiffs q N X := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      dsimp only [c2_activeDiffs]
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1.2, hk.2.1⟩, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hpt : ∀ D ∈ c2_activeDiffs q N X,
        (A_head.filter (fun k => q (k + 1) - q k = D)).card ≤
          2 + (if 6 ∣ D then 2 else 0) + (if 30 ∣ D then 2 else 0) := by
      intro D _
      by_cases hdiv210 : c5_primorial 3 ∣ D
      · have hempty : A_head.filter (fun k => q (k + 1) - q k = D) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k hk heq
          exact (Finset.mem_filter.mp hk).2.2 (heq.symm ▸ hdiv210)
        rw [hempty, Finset.card_empty]
        omega
      · have hsub : A_head.filter (fun k => q (k + 1) - q k = D) ⊆
            (Finset.Ico 4 N).filter (fun k => q (k + 1) - q k = D) := by
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          exact ⟨(Finset.mem_filter.mp hk.1).1, hk.2⟩
        have hle := Finset.card_le_card hsub
        by_cases hdiv30 : 30 ∣ D
        · have hdiv6 : 6 ∣ D := dvd_trans (by decide : 6 ∣ 30) hdiv30
          rcases c3_exists_prime_le_not_dvd_of_not_primorial_dvd 3 D hdiv210 with ⟨i, hi, hni⟩
          have hpi_le : c5_nthPrime i ≤ 7 := hval3 ▸ c5_nthPrime_strictMono.monotone hi
          have hlt := c4_fiber_card_lt_prime_Ico q hmono hprime hconv D (c5_nthPrime i) 4 N
            (c5_nthPrime_prime i) hni (lt_of_le_of_lt hpi_le hq4)
          simp only [hdiv6, hdiv30, ite_true]
          omega
        · by_cases hdiv6 : 6 ∣ D
          · have hndivP2 : ¬ c5_primorial 2 ∣ D := by rwa [hP2]
            rcases c3_exists_prime_le_not_dvd_of_not_primorial_dvd 2 D hndivP2 with ⟨i, hi, hni⟩
            have hpi_le : c5_nthPrime i ≤ 5 := hval2 ▸ c5_nthPrime_strictMono.monotone hi
            have hlt := c4_fiber_card_lt_prime_Ico q hmono hprime hconv D (c5_nthPrime i) 4 N
              (c5_nthPrime_prime i) hni (by omega)
            simp only [hdiv6, hdiv30, ite_true, ite_false]
            omega
          · have hndivP1 : ¬ c5_primorial 1 ∣ D := by rwa [hP1]
            rcases c3_exists_prime_le_not_dvd_of_not_primorial_dvd 1 D hndivP1 with ⟨i, hi, hni⟩
            have hpi_le : c5_nthPrime i ≤ 3 := hval1 ▸ c5_nthPrime_strictMono.monotone hi
            have hlt := c4_fiber_card_lt_prime_Ico q hmono hprime hconv D (c5_nthPrime i) 4 N
              (c5_nthPrime_prime i) hni (by omega)
            simp only [hdiv6, hdiv30, ite_false]
            omega
    calc ∑ D ∈ c2_activeDiffs q N X, (A_head.filter (fun k => q (k + 1) - q k = D)).card
        ≤ ∑ D ∈ c2_activeDiffs q N X,
            (2 + (if 6 ∣ D then 2 else 0) + (if 30 ∣ D then 2 else 0)) := Finset.sum_le_sum hpt
      _ = ∑ _D ∈ c2_activeDiffs q N X, 2 +
          ∑ D ∈ c2_activeDiffs q N X, (if 6 ∣ D then 2 else 0) +
          ∑ D ∈ c2_activeDiffs q N X, (if 30 ∣ D then 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 2 * (c2_activeDiffs q N X).card +
          2 * ((c2_activeDiffs q N X).filter (fun D => 6 ∣ D)).card +
          2 * ((c2_activeDiffs q N X).filter (fun D => 30 ∣ D)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm,
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm ((_ : Finset ℕ).card) 2,
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm ((_ : Finset ℕ).card) 2]
  have hact6 := c4_activeDiffs_filter_dvd_card_le q hmono N X 6 (by decide)
  have hact30 := c4_activeDiffs_filter_dvd_card_le q hmono N X 30 (by decide)
  have hact_card : (c2_activeDiffs q N X).card ≤ X / 2 + 1 :=
    c3_activeDiffs_card_le q hmono hprime N X
  have hcover : Finset.range N ⊆ Finset.range 4 ∪ (A_tail ∪ A_head) := by
    intro k hk
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hk4 : k < 4
    · exact Or.inl (Finset.mem_range.mpr hk4)
    · right
      have hkle : q (k + 1) - q k ≤ X := by
        rw [Finset.mem_range] at hk
        exact c3_diff_mono q hconv (by omega : k ≤ n)
      by_cases hdiv : c5_primorial 3 ∣ q (k + 1) - q k
      · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hkle, hdiv⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hk⟩, hkle, hdiv⟩)
  have hN_le : N ≤ 4 + A_tail.card + A_head.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (Finset.range 4) (A_tail ∪ A_head)
    have h3 := Finset.card_union_le A_tail A_head
    rw [Finset.card_range] at h1
    rw [Finset.card_range] at h2
    omega
  omega

lemma c4_uncond_quadratic_lower_bound_15_46
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) (hn : 1 ≤ n) :
    (15 : ℝ) / 46 - 165 / (46 * (n : ℝ)) ≤ (q n : ℝ) / (n : ℝ) ^ 2 := by
  have hnat : ∀ m : ℕ, 15 * (m * (m - 1)) ≤ 46 * q m + 150 * m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hdiff := c4_uncond_linear_diff_bound_23_15 q hmono hprime hconv k
      have hle : q k ≤ q (k + 1) := hmono.monotone (Nat.le_succ k)
      have hstep : 46 * q (k + 1) = 46 * q k + 46 * (q (k + 1) - q k) := by omega
      have hsq : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ j =>
          simp only [Nat.add_sub_cancel]
          ring
      simp only [Nat.add_sub_cancel]
      omega
  have hsq : 15 * (n * n) ≤ 46 * q n + 165 * n := by
    have hmul : n * (n - 1) + n = n * n := by
      cases n with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
    have h1 := hnat n
    omega
  have hreal : 15 * (n : ℝ) ^ 2 ≤ 46 * (q n : ℝ) + 165 * (n : ℝ) := by
    have hcast : ((15 * (n * n) : ℕ) : ℝ) ≤ ((46 * q n + 165 * n : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at hcast
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hdiff : (q n : ℝ) / (n : ℝ) ^ 2 - (15 / 46 - 165 / (46 * (n : ℝ))) =
      (46 * (q n : ℝ) + 165 * (n : ℝ) - 15 * (n : ℝ) ^ 2) / (46 * (n : ℝ) ^ 2) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (46 * (q n : ℝ) + 165 * (n : ℝ) - 15 * (n : ℝ) ^ 2) / (46 * (n : ℝ) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  linarith

lemma c4_eventually_div_sq_ge_32_100
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) :
    ∀ᶠ n : ℕ in Filter.atTop, (32 : ℝ) / 100 ≤ (q n : ℝ) / (n : ℝ) ^ 2 := by
  rw [Filter.eventually_atTop]
  refine ⟨600, fun n hn => ?_⟩
  have hlb := c4_uncond_quadratic_lower_bound_15_46 q hmono hprime hconv n (by omega)
  have hn_real : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 46 * (n : ℝ) := by linarith
  have herr : (165 : ℝ) / (46 * (n : ℝ)) ≤ 15 / 46 - 32 / 100 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

lemma c4_target_of_activeDiffs_sublinear
    (h_main : ∀ q : ℕ → ℕ, StrictMono q →
      (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
      ∀ K : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ N : ℕ, K * (c2_activeDiffs q N X).card ≤ X) :
    True ↔ ∀ q : ℕ → ℕ, StrictMono q →
      (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
      Filter.Tendsto (fun n : ℕ => (q n : ℝ) / n ^ 2) Filter.atTop Filter.atTop := by
  constructor
  · intro _ q hmono hq
    exact c3_target_of_activeDiffs_sublinear q hmono (fun n => (hq n).1) (fun n => (hq n).2)
      (h_main q hmono hq)
  · intro _
    trivial

lemma c4_gallagher_quad_regime_occ_bound
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (N : ℕ) (hN : 1 ≤ N) (C : ℝ) (hC : 0 < C)
    (hqN : (q N : ℝ) ≤ C * (N : ℝ) ^ 2)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, Real.log (p : ℝ) / ((((Finset.range N).image q).image (· % p)).card : ℝ) ≤
      (∑ p ∈ S, Real.log (p : ℝ)) / (N : ℝ) + Real.log (C * (N : ℝ) ^ 2) := by
  have hgal := c4_gallagher_for_strictMono_primes q hmono hprime N hN S hS
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hqN_pos : (0 : ℝ) < (q N : ℝ) := by exact_mod_cast (hprime N).pos
  have hlog_le : Real.log (q N : ℝ) ≤ Real.log (C * (N : ℝ) ^ 2) :=
    Real.log_le_log hqN_pos hqN
  have hlog_nn : 0 ≤ Real.log (q N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hprime N).one_le)
  have h1 : (N : ℝ) ^ 2 *
      ∑ p ∈ S, Real.log (p : ℝ) / ((((Finset.range N).image q).image (· % p)).card : ℝ) ≤
      (N : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) + (N : ℝ) ^ 2 * Real.log (C * (N : ℝ) ^ 2) := by
    nlinarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hdiv : ((N : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) + (N : ℝ) ^ 2 * Real.log (C * (N : ℝ) ^ 2)) / (N : ℝ) ^ 2 =
      (∑ p ∈ S, Real.log (p : ℝ)) / (N : ℝ) + Real.log (C * (N : ℝ) ^ 2) := by
    field_simp
  rw [← hdiv, le_div_iff₀ hN2_pos]
  linarith

lemma c4_strictMono_prime_ge_add_two
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime) (k : ℕ) :
    k + 2 ≤ q k := by
  induction k with
  | zero => exact (hprime 0).two_le
  | succ m ih =>
    have hlt : q m < q (m + 1) := hmono (Nat.lt_succ_self m)
    omega

lemma c4_primorial_dvd_of_forall_nthPrime_dvd
    (k D : ℕ) (h : ∀ j ≤ k, c5_nthPrime j ∣ D) :
    c5_primorial k ∣ D := by
  induction k with
  | zero =>
    rw [c3_primorial_zero, ← c5_nthPrime_zero]
    exact h 0 le_rfl
  | succ r ih =>
    rw [c5_primorial_succ r]
    have h1 : c5_primorial r ∣ D := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    have h2 : c5_nthPrime (r + 1) ∣ D := h (r + 1) le_rfl
    exact (c3_primorial_coprime_nthPrime_succ r).mul_dvd_of_dvd_of_dvd h1 h2

lemma c5_sharp_fiber_card_le_prime_sub_two
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (D p M N : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ D) (hqM : p < q M) :
    ((Finset.Ico M N).filter (fun n => q (n + 1) - q n = D)).card ≤ p - 2 := by
  set F := (Finset.Ico M N).filter (fun n => q (n + 1) - q n = D)
  by_cases hp2 : p = 2
  · subst hp2
    have hFempty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      have hmem := Finset.mem_filter.mp hn
      have hMn : M ≤ n := (Finset.mem_Ico.mp hmem.1).1
      have hqn_gt : 2 < q n := lt_of_lt_of_le hqM (hmono.monotone hMn)
      have hqn1_gt : 2 < q (n + 1) := lt_trans hqn_gt (hmono (Nat.lt_succ_self n))
      have hodd1 : q n % 2 = 1 := by
        have h2 : ¬ 2 ∣ q n := by
          intro h2
          rcases (hprime n).eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
        omega
      have hodd2 : q (n + 1) % 2 = 1 := by
        have h2 : ¬ 2 ∣ q (n + 1) := by
          intro h2
          rcases (hprime (n + 1)).eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
        omega
      have hlt : q n < q (n + 1) := hmono (Nat.lt_succ_self n)
      apply hndvd
      rw [← hmem.2]
      omega
    simp only [hFempty, Finset.card_empty, Nat.zero_le]
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    by_contra hlt
    have hcard : p - 1 ≤ F.card := by omega
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    let a := F.min' hne
    let b := F.max' hne
    have ha_mem : a ∈ F := Finset.min'_mem F hne
    have hb_mem : b ∈ F := Finset.max'_mem F hne
    have ha_eq : q (a + 1) - q a = D := (Finset.mem_filter.mp ha_mem).2
    have hb_eq : q (b + 1) - q b = D := (Finset.mem_filter.mp hb_mem).2
    have hMa : M ≤ a := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha_mem).1).1
    have hsub : F ⊆ Finset.Icc a b := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le F x hx, Finset.le_max' F x hx⟩
    have hcard_le : F.card ≤ b + 1 - a := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      exact h1
    have hab : a + (p - 2) ≤ b := by
      have : a ≤ b := Finset.min'_le F b hb_mem
      omega
    have hd_mono := c3_diff_mono q hconv
    have hdiff_const : ∀ j, j ≤ p - 2 → q (a + j + 1) - q (a + j) = D := by
      intro j hj
      have h1 : q (a + 1) - q a ≤ q (a + j + 1) - q (a + j) := hd_mono (by omega)
      have h2 : q (a + j + 1) - q (a + j) ≤ q (b + 1) - q b := hd_mono (by omega)
      omega
    have hq_lin : ∀ j < p, q (a + j) = q a + j * D := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hdiff_const k (by omega)
        have hle : q (a + k) ≤ q (a + k + 1) := le_of_lt (hmono (Nat.lt_succ_self (a + k)))
        have : a + (k + 1) = a + k + 1 := by omega
        rw [this]
        have : (k + 1) * D = k * D + D := by ring
        omega
    have : Fact p.Prime := ⟨hp⟩
    have hDz : (D : ZMod p) ≠ 0 := by
      intro h0
      exact hndvd ((ZMod.natCast_eq_zero_iff D p).mp h0)
    let j : ℕ := (-(q a : ZMod p) * (D : ZMod p)⁻¹).val
    have hj_lt : j < p := ZMod.val_lt _
    have hj_cast : (j : ZMod p) = -(q a : ZMod p) * (D : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
    have hdiv_zmod : ((q a + j * D : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [hj_cast, mul_assoc, inv_mul_cancel₀ hDz, mul_one]
      exact add_neg_cancel (q a : ZMod p)
    have hdvd : p ∣ q (a + j) := by
      rw [hq_lin j hj_lt]
      exact (ZMod.natCast_eq_zero_iff (q a + j * D) p).mp hdiv_zmod
    have hp_lt_qaj : p < q (a + j) := by
      have h1 : q M ≤ q a := hmono.monotone hMa
      have h2 : q a ≤ q (a + j) := hmono.monotone (Nat.le_add_right a j)
      omega
    rcases (hprime (a + j)).eq_one_or_self_of_dvd p hdvd with h1 | h2
    · exact hp.ne_one h1
    · omega

lemma c5_toy_no_eventually_const_second_diff
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (N₀ a : ℕ)
    (hconst : ∀ n ≥ N₀, q (n + 2) - q (n + 1) = (q (n + 1) - q n) + a) :
    False := by
  let M := N₀ + 1
  have h1 : 2 ∣ q (M + 1) - q M := c3_diff_even_of_pos q hmono hprime M (by omega)
  have h2 : 2 ∣ q (M + 2) - q (M + 1) := c3_diff_even_of_pos q hmono hprime (M + 1) (by omega)
  have hstepM : q (M + 2) - q (M + 1) = (q (M + 1) - q M) + a := hconst M (by omega)
  have ha_even : 2 ∣ a := by
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    refine ⟨k2 - k1, ?_⟩
    omega
  rcases ha_even with ⟨b, rfl⟩
  have hstep : ∀ j < q M, q (M + j + 2) - q (M + j + 1) = (q (M + j + 1) - q (M + j)) + 2 * b := by
    intro j _
    exact hconst (M + j) (by omega)
  have hquad := c4_quad_value_of_const_second_diff q hmono M b (q M) hstep (q M) (by omega)
  have hdvd : q M ∣ q (M + q M) := by
    rw [hquad]
    refine ⟨1 + (q (M + 1) - q M) + b * (q M - 1), ?_⟩
    ring
  have hpos : 0 < q M := (hprime M).pos
  have hlt : q M < q (M + q M) := hmono (by omega)
  rcases (hprime (M + q M)).eq_one_or_self_of_dvd (q M) hdvd with h | h
  · exact (hprime M).ne_one h
  · omega

lemma c5_toy_delta02_mod3_forced_jump
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) (hqn : 3 < q n)
    (hstep : (q (n + 2) - q (n + 1)) - (q (n + 1) - q n) = 0 ∨
             (q (n + 2) - q (n + 1)) - (q (n + 1) - q n) = 2)
    (h3 : ¬ 3 ∣ (q (n + 1) - q n)) :
    q (n + 2) - q (n + 1) = (q (n + 1) - q n) + 2 := by
  have hle := c5_sharp_fiber_card_le_prime_sub_two q hmono hprime hconv
    (q (n + 1) - q n) 3 n (n + 2) (by decide) h3 hqn
  have hne : q (n + 2) - q (n + 1) ≠ q (n + 1) - q n := by
    intro heq
    have hsub : ({n, n + 1} : Finset ℕ) ⊆
        (Finset.Ico n (n + 2)).filter (fun k => q (k + 1) - q k = q (n + 1) - q n) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heq⟩
    have hcard : 2 ≤ ((Finset.Ico n (n + 2)).filter
        (fun k => q (k + 1) - q k = q (n + 1) - q n)).card := by
      calc 2 = ({n, n + 1} : Finset ℕ).card := by
            rw [Finset.card_pair (by omega)]
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hc := hconv n
  omega

lemma c5_toy_delta02_mod3_double_jump
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) (hqn : 3 < q n)
    (hstep1 : (q (n + 2) - q (n + 1)) - (q (n + 1) - q n) = 0 ∨
              (q (n + 2) - q (n + 1)) - (q (n + 1) - q n) = 2)
    (hstep2 : (q (n + 3) - q (n + 2)) - (q (n + 2) - q (n + 1)) = 0 ∨
              (q (n + 3) - q (n + 2)) - (q (n + 2) - q (n + 1)) = 2)
    (hmod : (q (n + 1) - q n) % 3 = 2) :
    q (n + 3) - q (n + 2) = (q (n + 1) - q n) + 4 ∧ 3 ∣ (q (n + 3) - q (n + 2)) := by
  have h1 := c5_toy_delta02_mod3_forced_jump q hmono hprime hconv n hqn hstep1 (by omega)
  have hqn1 : 3 < q (n + 1) := lt_trans hqn (hmono (Nat.lt_succ_self n))
  have h3_n1 : ¬ 3 ∣ (q (n + 1 + 1) - q (n + 1)) := by
    change ¬ 3 ∣ (q (n + 2) - q (n + 1))
    omega
  have hstep2' : (q (n + 1 + 2) - q (n + 1 + 1)) - (q (n + 1 + 1) - q (n + 1)) = 0 ∨
                 (q (n + 1 + 2) - q (n + 1 + 1)) - (q (n + 1 + 1) - q (n + 1)) = 2 := hstep2
  have h2 := c5_toy_delta02_mod3_forced_jump q hmono hprime hconv (n + 1) hqn1 hstep2' h3_n1
  change q (n + 3) - q (n + 2) = (q (n + 2) - q (n + 1)) + 2 at h2
  omega

lemma c5_monotone_window_sum_le
    (d : ℕ → ℕ) (hd : Monotone d) (L M : ℕ) (hL : 1 ≤ L) :
    ∑ n ∈ Finset.range M, (d (n + L) - d n) ≤ L * d (M + L - 1) := by
  have htel : ∀ m, (∑ n ∈ Finset.range m, (d (n + L) - d n)) +
      ∑ n ∈ Finset.range L, d n = ∑ n ∈ Finset.range L, d (m + n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : d m + ∑ n ∈ Finset.range L, d (m + 1 + n) =
          (∑ n ∈ Finset.range L, d (m + n)) + d (m + L) := by
        have h1 : ∑ n ∈ Finset.range (L + 1), d (m + n) =
            (∑ n ∈ Finset.range L, d (m + n)) + d (m + L) := Finset.sum_range_succ _ L
        have h2 : ∑ n ∈ Finset.range (L + 1), d (m + n) =
            d m + ∑ n ∈ Finset.range L, d (m + 1 + n) := by
          rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          congr 1
          omega
        omega
      have hle : d m ≤ d (m + L) := hd (Nat.le_add_right m L)
      omega
  have hsum_le : ∑ n ∈ Finset.range M, (d (n + L) - d n) ≤
      ∑ n ∈ Finset.range L, d (M + n) := by
    have := htel M
    omega
  calc ∑ n ∈ Finset.range M, (d (n + L) - d n)
      ≤ ∑ n ∈ Finset.range L, d (M + n) := hsum_le
    _ ≤ ∑ _n ∈ Finset.range L, d (M + L - 1) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : n < L := Finset.mem_range.mp hn
        exact hd (by omega)
    _ = L * d (M + L - 1) := by simp

lemma c5_window_low_curvature_card_ge
    (q : ℕ → ℕ) (_hmono : StrictMono q)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (L M B : ℕ) (hL : 1 ≤ L) (_hM : 1 ≤ M)
    (hsum : 2 * L * (q (M + L) - q (M + L - 1)) ≤ M * B) :
    M ≤ 2 * ((Finset.range M).filter (fun n =>
      (q (n + L + 1) - q (n + L)) - (q (n + 1) - q n) ≤ B)).card := by
  let d : ℕ → ℕ := fun n => q (n + 1) - q n
  have hd : Monotone d := c3_diff_mono q hconv
  have htel : ∑ n ∈ Finset.range M, (d (n + L) - d n) ≤ L * d (M + L - 1) :=
    c5_monotone_window_sum_le d hd L M hL
  have hML : M + L - 1 + 1 = M + L := by omega
  have hdML : d (M + L - 1) = q (M + L) - q (M + L - 1) := by
    show q (M + L - 1 + 1) - q (M + L - 1) = q (M + L) - q (M + L - 1)
    rw [hML]
  rw [hdML] at htel
  set Good := (Finset.range M).filter (fun n => d (n + L) - d n ≤ B)
  set Bad := (Finset.range M).filter (fun n => ¬ (d (n + L) - d n ≤ B))
  have hdisj : Disjoint Good Bad := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : Good ∪ Bad = Finset.range M := by
    ext x
    simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]
    tauto
  have hpart : Good.card + Bad.card = M := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hbad_sum : Bad.card * (B + 1) ≤ ∑ n ∈ Bad, (d (n + L) - d n) := by
    calc Bad.card * (B + 1) = ∑ _n ∈ Bad, (B + 1) := by simp
      _ ≤ ∑ n ∈ Bad, (d (n + L) - d n) := by
          apply Finset.sum_le_sum
          intro n hn
          have hgt := (Finset.mem_filter.mp hn).2
          omega
  have hbad_le : ∑ n ∈ Bad, (d (n + L) - d n) ≤ ∑ n ∈ Finset.range M, (d (n + L) - d n) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2bad : 2 * Bad.card * (B + 1) ≤ M * B := by
    have h1 : Bad.card * (B + 1) ≤ L * (q (M + L) - q (M + L - 1)) :=
      le_trans hbad_sum (le_trans hbad_le htel)
    nlinarith
  have h2bad_le : 2 * Bad.card ≤ M := by
    by_cases hB : B = 0
    · subst hB
      omega
    · nlinarith
  have hGood : M ≤ 2 * Good.card := by omega
  exact hGood

lemma c5_quad_bound_gives_low_curvature_windows
    (q : ℕ → ℕ) (hmono : StrictMono q)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (L M C : ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hquad : q (2 * M + L - 1) ≤ C * M ^ 2) :
    M ≤ 2 * ((Finset.range M).filter (fun n =>
      (q (n + L + 1) - q (n + L)) - (q (n + 1) - q n) ≤ 2 * C * L)).card := by
  let d : ℕ → ℕ := fun n => q (n + 1) - q n
  have hd : Monotone d := c3_diff_mono q hconv
  have htelesc : ∀ k, q (M + L - 1 + k) = q (M + L - 1) + ∑ j ∈ Finset.range k, d (M + L - 1 + j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hle : q (M + L - 1 + k) ≤ q (M + L - 1 + k + 1) :=
        le_of_lt (hmono (Nat.lt_succ_self _))
      have hidx : M + L - 1 + (k + 1) = M + L - 1 + k + 1 := by omega
      rw [hidx]
      have hd_eq : d (M + L - 1 + k) = q (M + L - 1 + k + 1) - q (M + L - 1 + k) := rfl
      omega
  have hdiff_le : M * (q (M + L) - q (M + L - 1)) ≤ q (2 * M + L - 1) := by
    have h1 := htelesc M
    have hidx : M + L - 1 + M = 2 * M + L - 1 := by omega
    rw [hidx] at h1
    have h2 : M * d (M + L - 1) ≤ ∑ j ∈ Finset.range M, d (M + L - 1 + j) := by
      calc M * d (M + L - 1) = ∑ _j ∈ Finset.range M, d (M + L - 1) := by simp
        _ ≤ ∑ j ∈ Finset.range M, d (M + L - 1 + j) := by
            apply Finset.sum_le_sum
            intro j _
            exact hd (Nat.le_add_right _ _)
    have hML : M + L - 1 + 1 = M + L := by omega
    have hdML : d (M + L - 1) = q (M + L) - q (M + L - 1) := by
      show q (M + L - 1 + 1) - q (M + L - 1) = q (M + L) - q (M + L - 1)
      rw [hML]
    rw [hdML] at h2
    omega
  have hbound : q (M + L) - q (M + L - 1) ≤ C * M := by
    have h1 : M * (q (M + L) - q (M + L - 1)) ≤ M * (C * M) := by
      have : C * M ^ 2 = M * (C * M) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hsum : 2 * L * (q (M + L) - q (M + L - 1)) ≤ M * (2 * C * L) := by
    have h1 : 2 * L * (q (M + L) - q (M + L - 1)) ≤ 2 * L * (C * M) :=
      Nat.mul_le_mul_left (2 * L) hbound
    have h2 : 2 * L * (C * M) = M * (2 * C * L) := by ring
    omega
  exact c5_window_low_curvature_card_ge q hmono hconv L M (2 * C * L) hL hM hsum

lemma c5_zero_curv_forces_dvd_three
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) (hqn : 3 < q n)
    (heq : q (n + 2) - q (n + 1) = q (n + 1) - q n) :
    3 ∣ (q (n + 1) - q n) := by
  by_contra h3
  have hle := c5_sharp_fiber_card_le_prime_sub_two q hmono hprime hconv
    (q (n + 1) - q n) 3 n (n + 2) (by decide) h3 hqn
  have hsub : ({n, n + 1} : Finset ℕ) ⊆
      (Finset.Ico n (n + 2)).filter (fun k => q (k + 1) - q k = q (n + 1) - q n) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heq⟩
  have hcard : 2 ≤ ((Finset.Ico n (n + 2)).filter
      (fun k => q (k + 1) - q k = q (n + 1) - q n)).card := by
    calc 2 = ({n, n + 1} : Finset ℕ).card := by
          rw [Finset.card_pair (by omega)]
      _ ≤ _ := Finset.card_le_card hsub
  omega

lemma c5_zero_curv_forces_dvd_six
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n : ℕ) (hn : 1 ≤ n) (hqn : 3 < q n)
    (heq : q (n + 2) - q (n + 1) = q (n + 1) - q n) :
    6 ∣ (q (n + 1) - q n) := by
  have h2 : 2 ∣ (q (n + 1) - q n) := c3_diff_even_of_pos q hmono hprime n hn
  have h3 : 3 ∣ (q (n + 1) - q n) := c5_zero_curv_forces_dvd_three q hmono hprime hconv n hqn heq
  rcases h2 with ⟨a, ha⟩
  rcases h3 with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  omega

lemma c5_window_nonzero_curv_card_bound
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n L B : ℕ) (hn : 1 ≤ n)
    (hwin : (q (n + L + 1) - q (n + L)) - (q (n + 1) - q n) ≤ B) :
    2 * ((Finset.range L).filter (fun j =>
      q (n + j + 2) - q (n + j + 1) ≠ q (n + j + 1) - q (n + j))).card ≤ B := by
  let d : ℕ → ℕ := fun k => q (k + 1) - q k
  have hd : Monotone d := c3_diff_mono q hconv
  have htel : ∀ k, d (n + k) - d n = ∑ j ∈ Finset.range k, (d (n + j + 1) - d (n + j)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : d n ≤ d (n + k) := hd (Nat.le_add_right n k)
      have h2 : d (n + k) ≤ d (n + k + 1) := hd (Nat.le_succ (n + k))
      have hidx : n + (k + 1) = n + k + 1 := by omega
      rw [hidx]
      omega
  set NZ := (Finset.range L).filter (fun j => d (n + j + 1) ≠ d (n + j))
  have h2le : 2 * NZ.card ≤ ∑ j ∈ NZ, (d (n + j + 1) - d (n + j)) := by
    calc 2 * NZ.card = ∑ _j ∈ NZ, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ NZ, (d (n + j + 1) - d (n + j)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hne : d (n + j + 1) ≠ d (n + j) := (Finset.mem_filter.mp hj).2
          have hle : d (n + j) ≤ d (n + j + 1) := hd (Nat.le_succ (n + j))
          have hev1 : 2 ∣ d (n + j) := c3_diff_even_of_pos q hmono hprime (n + j) (by omega)
          have hev2 : 2 ∣ d (n + j + 1) := c3_diff_even_of_pos q hmono hprime (n + j + 1) (by omega)
          rcases hev1 with ⟨k1, hk1⟩
          rcases hev2 with ⟨k2, hk2⟩
          omega
  have hsub : ∑ j ∈ NZ, (d (n + j + 1) - d (n + j)) ≤
      ∑ j ∈ Finset.range L, (d (n + j + 1) - d (n + j)) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_eq : ∑ j ∈ Finset.range L, (d (n + j + 1) - d (n + j)) = d (n + L) - d n :=
    (htel L).symm
  have hgoal : 2 * NZ.card ≤ B := by
    have : d (n + L) - d n ≤ B := hwin
    omega
  exact hgoal

lemma c5_window_dvd_three_count_ge
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n L B : ℕ) (hn : 1 ≤ n) (hqn : 3 < q n)
    (hwin : (q (n + L + 1) - q (n + L)) - (q (n + 1) - q n) ≤ B) :
    2 * L ≤ 2 * ((Finset.range L).filter (fun j => 3 ∣ (q (n + j + 1) - q (n + j)))).card + B := by
  have hnz := c5_window_nonzero_curv_card_bound q hmono hprime hconv n L B hn hwin
  set Z := (Finset.range L).filter (fun j =>
    q (n + j + 2) - q (n + j + 1) = q (n + j + 1) - q (n + j))
  set NZ := (Finset.range L).filter (fun j =>
    q (n + j + 2) - q (n + j + 1) ≠ q (n + j + 1) - q (n + j))
  have hdisj : Disjoint Z NZ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : Z ∪ NZ = Finset.range L := by
    ext x
    simp only [Z, NZ, Finset.mem_union, Finset.mem_filter]
    tauto
  have hpart : Z.card + NZ.card = L := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hsub : Z ⊆ (Finset.range L).filter (fun j => 3 ∣ (q (n + j + 1) - q (n + j))) := by
    intro j hj
    have hmem := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
    have hqnj : 3 < q (n + j) := lt_of_lt_of_le hqn (hmono.monotone (Nat.le_add_right n j))
    exact c5_zero_curv_forces_dvd_three q hmono hprime hconv (n + j) hqnj hmem.2
  have hcard_le : Z.card ≤ ((Finset.range L).filter (fun j => 3 ∣ (q (n + j + 1) - q (n + j)))).card :=
    Finset.card_le_card hsub
  omega

lemma c5_window_dvd_six_count_ge
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n L B : ℕ) (hn : 1 ≤ n) (hqn : 3 < q n)
    (hwin : (q (n + L + 1) - q (n + L)) - (q (n + 1) - q n) ≤ B) :
    2 * L ≤ 2 * ((Finset.range L).filter (fun j => 6 ∣ (q (n + j + 1) - q (n + j)))).card + B := by
  have h3 := c5_window_dvd_three_count_ge q hmono hprime hconv n L B hn hqn hwin
  have hsub : (Finset.range L).filter (fun j => 3 ∣ (q (n + j + 1) - q (n + j))) ⊆
      (Finset.range L).filter (fun j => 6 ∣ (q (n + j + 1) - q (n + j))) := by
    intro j hj
    have hmem := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
    have h2 : 2 ∣ (q (n + j + 1) - q (n + j)) :=
      c3_diff_even_of_pos q hmono hprime (n + j) (by omega)
    rcases h2 with ⟨a, ha⟩
    rcases hmem.2 with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    omega
  have hcard := Finset.card_le_card hsub
  omega

lemma c5_const_run_forces_dvd_prime
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (m r p : ℕ) (hp : p.Prime) (hpr : p ≤ r + 2) (hqm : p < q m)
    (hrun : ∀ t < r, q (m + t + 2) - q (m + t + 1) = q (m + t + 1) - q (m + t)) :
    p ∣ (q (m + 1) - q m) := by
  have heq : ∀ t ≤ r, q (m + t + 1) - q (m + t) = q (m + 1) - q m := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hrun k (by omega)
      have h2 := ih (by omega)
      have hidx1 : m + (k + 1) + 1 = m + k + 2 := by omega
      have hidx2 : m + (k + 1) = m + k + 1 := by omega
      rw [hidx1, hidx2, h1, h2]
  by_contra hndvd
  have hle := c5_sharp_fiber_card_le_prime_sub_two q hmono hprime hconv
    (q (m + 1) - q m) p m (m + r + 1) hp hndvd hqm
  have hsub : Finset.Ico m (m + r + 1) ⊆
      (Finset.Ico m (m + r + 1)).filter (fun k => q (k + 1) - q k = q (m + 1) - q m) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    refine Finset.mem_filter.mpr ⟨hk, ?_⟩
    have hkt := heq (k - m) (by omega)
    have hidx : m + (k - m) = k := by omega
    rw [hidx] at hkt
    exact hkt
  have hcard : r + 1 ≤ ((Finset.Ico m (m + r + 1)).filter
      (fun k => q (k + 1) - q k = q (m + 1) - q m)).card := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h1
    omega
  omega

lemma c5_const_run_forces_primorial_dvd
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (m r : ℕ) (hqm : r + 2 < q m)
    (hrun : ∀ t < r, q (m + t + 2) - q (m + t + 1) = q (m + t + 1) - q (m + t)) :
    (∏ p ∈ (Finset.Icc 2 (r + 2)).filter Nat.Prime, p) ∣ (q (m + 1) - q m) := by
  apply c4_prod_primes_dvd
  intro p hp
  have hmem := Finset.mem_filter.mp hp
  have hbounds := Finset.mem_Icc.mp hmem.1
  refine ⟨hmem.2, c5_const_run_forces_dvd_prime q hmono hprime hconv m r p hmem.2 hbounds.2 (by omega) hrun⟩

lemma c5_low_curv_window_exists_primorial_dvd
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n L B r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hqn : r + 2 < q n)
    (hwin : (q (n + L + 1) - q (n + L)) - (q (n + 1) - q n) ≤ B)
    (hL : (B / 2 + 1) * r ≤ L) :
    ∃ m ∈ Finset.Ico n (n + L),
      (∏ p ∈ (Finset.Icc 2 (r + 2)).filter Nat.Prime, p) ∣ (q (m + 1) - q m) := by
  have hnz := c5_window_nonzero_curv_card_bound q hmono hprime hconv n L B hn hwin
  set NZ := (Finset.range L).filter (fun j =>
    q (n + j + 2) - q (n + j + 1) ≠ q (n + j + 1) - q (n + j))
  have hK : NZ.card ≤ B / 2 := by omega
  have hex : ∃ i < B / 2 + 1, ∀ t < r, i * r + t ∉ NZ := by
    by_contra hall
    have hinj : ∀ i < B / 2 + 1, ∃ t < r, i * r + t ∈ NZ := by
      intro i hi
      by_contra hnone
      apply hall
      exact ⟨i, hi, fun t ht hmem => hnone ⟨t, ht, hmem⟩⟩
    let f : ℕ → ℕ := fun i =>
      if h : i < B / 2 + 1 then i * r + Classical.choose (hinj i h) else 0
    have hf_mem : ∀ i ∈ Finset.range (B / 2 + 1), f i ∈ NZ := by
      intro i hi
      have hi' : i < B / 2 + 1 := Finset.mem_range.mp hi
      simp only [f, hi', ↓reduceDIte]
      exact (Classical.choose_spec (hinj i hi')).2
    have hf_inj : Set.InjOn f (Finset.range (B / 2 + 1) : Set ℕ) := by
      intro i1 hi1 i2 hi2 hfeq
      have h1 : i1 < B / 2 + 1 := Finset.mem_range.mp hi1
      have h2 : i2 < B / 2 + 1 := Finset.mem_range.mp hi2
      simp only [f, h1, h2, ↓reduceDIte] at hfeq
      have ht1 : Classical.choose (hinj i1 h1) < r := (Classical.choose_spec (hinj i1 h1)).1
      have ht2 : Classical.choose (hinj i2 h2) < r := (Classical.choose_spec (hinj i2 h2)).1
      rcases lt_trichotomy i1 i2 with hlt | heq | hgt
      · nlinarith
      · exact heq
      · nlinarith
    have hcard : B / 2 + 1 ≤ NZ.card := by
      calc B / 2 + 1 = (Finset.range (B / 2 + 1)).card := (Finset.card_range _).symm
        _ = ((Finset.range (B / 2 + 1)).image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ NZ.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
    omega
  rcases hex with ⟨i, hi, hblock⟩
  refine ⟨n + i * r, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, ?_⟩, ?_⟩
  · have : (i + 1) * r ≤ (B / 2 + 1) * r := Nat.mul_le_mul_right r (by omega)
    nlinarith
  · have hqm : r + 2 < q (n + i * r) :=
      lt_of_lt_of_le hqn (hmono.monotone (Nat.le_add_right n (i * r)))
    apply c5_const_run_forces_primorial_dvd q hmono hprime hconv (n + i * r) r hqm
    intro t ht
    have hnot := hblock t ht
    have hltL : i * r + t < L := by
      have : (i + 1) * r ≤ (B / 2 + 1) * r := Nat.mul_le_mul_right r (by omega)
      nlinarith
    have hidx1 : n + i * r + t + 2 = n + (i * r + t) + 2 := by omega
    have hidx2 : n + i * r + t + 1 = n + (i * r + t) + 1 := by omega
    have hidx3 : n + i * r + t = n + (i * r + t) := by omega
    rw [hidx1, hidx2, hidx3]
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltL, hne⟩)

lemma c5_low_curv_window_primorial_le_end_diff
    (q : ℕ → ℕ) (hmono : StrictMono q) (hprime : ∀ n, (q n).Prime)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (n L B r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hqn : r + 2 < q n)
    (hwin : (q (n + L + 1) - q (n + L)) - (q (n + 1) - q n) ≤ B)
    (hL : (B / 2 + 1) * r ≤ L) :
    (∏ p ∈ (Finset.Icc 2 (r + 2)).filter Nat.Prime, p) ≤ q (n + L + 1) - q (n + L) := by
  obtain ⟨m, hm, hdvd⟩ :=
    c5_low_curv_window_exists_primorial_dvd q hmono hprime hconv n L B r hn hr hqn hwin hL
  have hm_lt : m < n + L := (Finset.mem_Ico.mp hm).2
  have hpos : 0 < q (m + 1) - q m := by
    have : q m < q (m + 1) := hmono (by omega)
    omega
  have hle1 : (∏ p ∈ (Finset.Icc 2 (r + 2)).filter Nat.Prime, p) ≤ q (m + 1) - q m :=
    Nat.le_of_dvd hpos hdvd
  have hle2 : q (m + 1) - q m ≤ q (n + L + 1) - q (n + L) :=
    c3_diff_mono q hconv (by omega)
  exact le_trans hle1 hle2

lemma c5_target_of_no_dense_low_curvature_windows
    (h_dual : ∀ q : ℕ → ℕ, StrictMono q →
      (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
      ∀ C : ℕ, 1 ≤ C → ∃ L : ℕ, 1 ≤ L ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀,
        2 * ((Finset.range M).filter (fun n =>
          (q (n + L + 1) - q (n + L)) - (q (n + 1) - q n) ≤ 2 * C * L)).card < M) :
    Erdos455.Target := by
  simp only [true_iff]
  intro q hmono hpc
  have hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n := fun n => (hpc n).2
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_gt b
  let C : ℕ := 9 * (K + 1)
  have hC : 1 ≤ C := by omega
  obtain ⟨L, hL, M₀, hM₀⟩ := h_dual q hmono hpc C hC
  refine ⟨2 * max M₀ L + L + 2, fun N hN => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact Nat.cast_pos.mpr this
  have hqN_real : (q N : ℝ) < (K : ℝ) * (N : ℝ) ^ 2 := by
    have h1 : (q N : ℝ) / (N : ℝ) ^ 2 < (K : ℝ) := lt_trans hlt hK
    have hsq : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
    exact (div_lt_iff₀ hsq).mp h1
  have hqN_nat : q N ≤ (K + 1) * N ^ 2 := by
    have hcast : ((q N : ℕ) : ℝ) ≤ (((K + 1) * N ^ 2 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact Nat.cast_le.mp hcast
  let M : ℕ := (N + 1 - L) / 2
  have hM_ge_M₀ : M₀ ≤ M := by
    have : max M₀ L ≤ M := by omega
    exact le_trans (le_max_left M₀ L) this
  have hL_le_M : L ≤ M := by
    have : max M₀ L ≤ M := by omega
    exact le_trans (le_max_right M₀ L) this
  have hM_pos : 1 ≤ M := by omega
  have hidx_le : 2 * M + L - 1 ≤ N := by omega
  have hN_le : N ≤ 3 * M := by omega
  have hquad : q (2 * M + L - 1) ≤ C * M ^ 2 := by
    have h1 : q (2 * M + L - 1) ≤ q N := hmono.monotone hidx_le
    have h2 : N ^ 2 ≤ (3 * M) ^ 2 := Nat.pow_le_pow_left hN_le 2
    have h3 : (K + 1) * N ^ 2 ≤ (K + 1) * (3 * M) ^ 2 := Nat.mul_le_mul_left (K + 1) h2
    have h4 : (K + 1) * (3 * M) ^ 2 = C * M ^ 2 := by
      dsimp only [C]
      ring
    omega
  have hdense := c5_quad_bound_gives_low_curvature_windows q hmono hconv L M C hL hM_pos hquad
  have hsparse := hM₀ M hM_ge_M₀
  omega

lemma c5_quad_bound_gives_diff_bound
    (q : ℕ → ℕ) (hmono : StrictMono q)
    (hconv : ∀ n, q (n + 2) - q (n + 1) ≥ q (n + 1) - q n)
    (L M C : ℕ) (hM : 1 ≤ M)
    (hquad : q (2 * M + L - 1) ≤ C * M ^ 2) :
    2 * L * (q (M + L) - q (M + L - 1)) ≤ M * (2 * C * L) := by
  let d : ℕ → ℕ := fun n => q (n + 1) - q n
  have hd : Monotone d := c3_diff_mono q hconv
  have htelesc : ∀ k, q (M + L - 1 + k) = q (M + L - 1) + ∑ j ∈ Finset.range k, d (M + L - 1 + j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hle : q (M + L - 1 + k) ≤ q (M + L - 1 + k + 1) :=
        le_of_lt (hmono (Nat.lt_succ_self _))
      have hidx : M + L - 1 + (k + 1) = M + L - 1 + k + 1 := by omega
      rw [hidx]
      have hd_eq : d (M + L - 1 + k) = q (M + L - 1 + k + 1) - q (M + L - 1 + k) := rfl
      omega
  have hdiff_le : M * (q (M + L) - q (M + L - 1)) ≤ q (2 * M + L - 1) := by
    have h1 := htelesc M
    have hidx : M + L - 1 + M = 2 * M + L - 1 := by omega
    rw [hidx] at h1
    have h2 : M * d (M + L - 1) ≤ ∑ j ∈ Finset.range M, d (M + L - 1 + j) := by
      calc M * d (M + L - 1) = ∑ _j ∈ Finset.range M, d (M + L - 1) := by simp
        _ ≤ ∑ j ∈ Finset.range M, d (M + L - 1 + j) := by
            apply Finset.sum_le_sum
            intro j _
            exact hd (Nat.le_add_right _ _)
    have hML : M + L - 1 + 1 = M + L := by omega
    have hdML : d (M + L - 1) = q (M + L) - q (M + L - 1) := by
      show q (M + L - 1 + 1) - q (M + L - 1) = q (M + L) - q (M + L - 1)
      rw [hML]
    rw [hdML] at h2
    omega
  have hbound : q (M + L) - q (M + L - 1) ≤ C * M := by
    have h1 : M * (q (M + L) - q (M + L - 1)) ≤ M * (C * M) := by
      have : C * M ^ 2 = M * (C * M) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have h1 : 2 * L * (q (M + L) - q (M + L - 1)) ≤ 2 * L * (C * M) :=
    Nat.mul_le_mul_left (2 * L) hbound
  have h2 : 2 * L * (C * M) = M * (2 * C * L) := by ring
  omega
