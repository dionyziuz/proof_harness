import Mathlib

/-!
# Erdős Problem #264 Part (ii) — Is `n!` an Irrationality Sequence? (`∑ 1/(n! + b_n)`): Tail-Denominator Freezing, Moment-Integral Linear Forms & `p`-adic Shift Calculus (Standalone Verified Library)

Standalone Mathlib-only formalization of **63 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche for **Erdős Problem #264 Part (ii)**:

> Is $a_n = n!$ an irrationality sequence (i.e. for every bounded integer perturbation $b_n$ with
> $n! + b_n > 0$, is $\sum_{n} \frac{1}{n! + b_n}$ irrational)?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional Irrationality Criteria (`c1_irrational_of_long_zero_runs`,
   `c1_irrational_of_eventually_zero`, `c1_irrational_of_lcm_bound`, `c3_irrational_of_linear_forms`):**
   Establishes unconditional irrationality of `∑ 1/(n! + b_n)` whenever `b_n` has arbitrarily long
   zero runs, is eventually zero, or satisfies the LCM growth bound, plus a general linear-forms criterion.
2. **Tail-Denominator Prime-Power Freezing & Exact Step Bounds (`c3_tail_den_factorization_frozen`,
   `c3_rat_tail_den_lower_bound`, `c5_exact_tail_den_step_bounds`, `c5_tail_num_prime_val_bound`):**
   Proves that if `∑ 1/(n! + b_n)` is rational, the prime-power factorization of tail denominators
   freezes for all large primes and obeys exact valuation step bounds.
3. **Moment-Integral Representation & `p`-adic Shift Partial Sums (`c3_inv_factorial_add_eq_integral`,
   `c3_moment_integral_partial_sum`, `c5_general_padic_shift_partial_sum`).**
-/

set_option linter.unusedVariables false

lemma c1_not_int_of_pos_lt_one {x : ℝ} (hpos : 0 < x) (hlt : x < 1) :
    ∀ k : ℤ, (k : ℝ) ≠ x := by
  intro k hk
  have h0 : (0 : ℝ) < (k : ℝ) := hk.symm ▸ hpos
  have h1 : (k : ℝ) < (1 : ℝ) := hk.symm ▸ hlt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
  omega

lemma c1_irrational_of_mul_sub_in_unit_interval (S : ℝ)
    (h : ∀ q : ℕ, 0 < q → ∃ M : ℤ, 0 < (q : ℝ) * S - (M : ℝ) ∧ (q : ℝ) * S - (M : ℝ) < 1) :
    Irrational S := by
  intro ⟨r, hr⟩
  have hq : 0 < r.den := r.pos
  obtain ⟨M, hpos, hlt⟩ := h r.den hq
  have hmul : (r.den : ℝ) * S = (r.num : ℝ) := by
    rw [← hr]
    have hq_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
    rw [Rat.cast_def]
    field_simp [hq_ne]
  have hsub : (r.den : ℝ) * S - (M : ℝ) = ((r.num - M : ℤ) : ℝ) := by
    rw [hmul, Int.cast_sub]
  exact c1_not_int_of_pos_lt_one hpos hlt (r.num - M) hsub.symm

lemma c1_irrational_of_exists_mul_sub_in_unit_interval (S : ℝ)
    (h : ∀ q : ℕ, 0 < q → ∃ D : ℕ, ∃ M : ℤ,
      0 < ((q * D : ℕ) : ℝ) * S - (M : ℝ) ∧ ((q * D : ℕ) : ℝ) * S - (M : ℝ) < 1) :
    Irrational S := by
  intro ⟨r, hr⟩
  have hq : 0 < r.den := r.pos
  obtain ⟨D, M, hpos, hlt⟩ := h r.den hq
  have hmul : ((r.den * D : ℕ) : ℝ) * S = ((r.num * (D : ℤ) : ℤ) : ℝ) := by
    rw [← hr]
    have hq_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
    rw [Rat.cast_def]
    push_cast
    field_simp [hq_ne]
  have hsub : ((r.den * D : ℕ) : ℝ) * S - (M : ℝ) = ((r.num * (D : ℤ) - M : ℤ) : ℝ) := by
    rw [hmul, Int.cast_sub]
  exact c1_not_int_of_pos_lt_one hpos hlt (r.num * (D : ℤ) - M) hsub.symm

lemma c1_int_mul_inv_of_dvd (d : ℤ) (D : ℕ) (hd : d ≠ 0) (hdvd : d ∣ (D : ℤ)) :
    ∃ m : ℤ, (D : ℝ) * ((1 : ℝ) / (d : ℝ)) = (m : ℝ) := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hkR : (D : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hk
  rw [hkR]
  field_simp [hdR]

lemma c1_int_sum_of_dvd_denoms (f : ℕ → ℤ) (N D : ℕ)
    (hne : ∀ n < N, f n ≠ 0) (hdvd : ∀ n < N, f n ∣ (D : ℤ)) :
    ∃ M : ℤ, (D : ℝ) * (∑ n ∈ Finset.range N, (1 : ℝ) / (f n : ℝ)) = (M : ℝ) := by
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ N ih =>
    obtain ⟨M0, hM0⟩ := ih (fun n hn => hne n (by omega)) (fun n hn => hdvd n (by omega))
    obtain ⟨m, hm⟩ := c1_int_mul_inv_of_dvd (f N) D (hne N (by omega)) (hdvd N (by omega))
    refine ⟨M0 + m, ?_⟩
    rw [Finset.sum_range_succ, mul_add, hM0, hm]
    push_cast
    ring

lemma c1_bdd_exists_nat_bound (b : ℕ → ℤ)
    (h_above : BddAbove (Set.range b)) (h_below : BddBelow (Set.range b)) :
    ∃ B : ℕ, ∀ n : ℕ, |b n| ≤ (B : ℤ) := by
  obtain ⟨U, hU⟩ := h_above
  obtain ⟨L, hL⟩ := h_below
  refine ⟨max U.natAbs L.natAbs, fun n => ?_⟩
  have h1 : b n ≤ U := hU ⟨n, rfl⟩
  have h2 : L ≤ b n := hL ⟨n, rfl⟩
  rw [abs_le]
  constructor <;> omega

lemma c1_factorial_ge_self (n : ℕ) : n ≤ n.factorial := by
  cases n with
  | zero => simp
  | succ k => exact Nat.self_le_factorial (k + 1)

lemma c1_factorial_ge_mul_two_pow (N k : ℕ) (hN : 1 ≤ N) :
    N.factorial * 2 ^ k ≤ (N + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : N + (k + 1) = (N + k) + 1 := by omega
    rw [hadd, Nat.factorial_succ, pow_succ]
    have h1 : 2 ≤ N + k + 1 := by omega
    calc N.factorial * (2 ^ k * 2)
        = 2 * (N.factorial * 2 ^ k) := by ring
      _ ≤ (N + k + 1) * (N + k).factorial := Nat.mul_le_mul h1 ih

lemma c1_factorial_add_ge_half (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ)) (n : ℕ) (hn : 2 * B ≤ n) :
    (n.factorial : ℝ) / 2 ≤ ((n.factorial : ℤ) : ℝ) + (b n : ℝ) := by
  have hfac : 2 * B ≤ n.factorial := le_trans hn (c1_factorial_ge_self n)
  have hbn : -(B : ℤ) ≤ b n := (abs_le.mp (hB n)).1
  have hfacR : (2 : ℝ) * (B : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast hfac
  have hbnR : -(B : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hbn
  push_cast
  linarith

lemma c1_factorial_add_pos (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ)) (n : ℕ) (hn : 2 * B + 1 ≤ n) :
    (0 : ℝ) < ((n.factorial : ℤ) : ℝ) + (b n : ℝ) := by
  have h1 : (n.factorial : ℝ) / 2 ≤ ((n.factorial : ℤ) : ℝ) + (b n : ℝ) :=
    c1_factorial_add_ge_half b B hB n (by omega)
  have h2 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  linarith

lemma c1_inv_factorial_add_le (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ)) (n : ℕ) (hn : 2 * B ≤ n) :
    (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)) ≤ (2 : ℝ) / (n.factorial : ℝ) := by
  have hhalf : (n.factorial : ℝ) / 2 ≤ ((n.factorial : ℤ) : ℝ) + (b n : ℝ) :=
    c1_factorial_add_ge_half b B hB n hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hden_pos : (0 : ℝ) < ((n.factorial : ℤ) : ℝ) + (b n : ℝ) := by linarith
  rw [div_le_div_iff₀ hden_pos hfac_pos]
  linarith

lemma c1_inv_factorial_summable :
    Summable (fun n : ℕ => (1 : ℝ) / (n.factorial : ℝ)) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial 1
  simpa using h

lemma c1_summable_inv_factorial_add (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ)) :
    Summable (fun n : ℕ => (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) := by
  have hdom : Summable (fun n : ℕ => (2 : ℝ) / (n.factorial : ℝ)) := by
    have h := c1_inv_factorial_summable.mul_left (2 : ℝ)
    refine h.congr (fun n => ?_)
    ring
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * B + 1)] with n hn
  have hpos : (0 : ℝ) < ((n.factorial : ℤ) : ℝ) + (b n : ℝ) :=
    c1_factorial_add_pos b B hB n hn
  have hle : (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)) ≤ (2 : ℝ) / (n.factorial : ℝ) :=
    c1_inv_factorial_add_le b B hB n (by omega)
  rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hpos)]
  exact hle

lemma c1_tsum_split_range (f : ℕ → ℝ) (hf : Summable f) (N : ℕ) :
    (∑' n : ℕ, f n) = (∑ n ∈ Finset.range N, f n) + ∑' k : ℕ, f (N + k) := by
  have h := hf.sum_add_tsum_nat_add N
  simpa [add_comm] using h.symm

lemma c1_tail_pos (b : ℕ → ℤ) (B : ℕ) (hB : ∀ n, |b n| ≤ (B : ℤ))
    (N : ℕ) (hN : 2 * B + 1 ≤ N) :
    (0 : ℝ) < ∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ)) := by
  have hsum_all : Summable (fun n : ℕ => (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) :=
    c1_summable_inv_factorial_add b B hB
  have hsum_tail : Summable (fun k : ℕ => (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) := by
    have h := (summable_nat_add_iff N).mpr hsum_all
    refine h.congr (fun k => ?_)
    simp [Nat.add_comm]
  have hnonneg : ∀ k : ℕ, (0 : ℝ) ≤ (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ)) := by
    intro k
    exact le_of_lt (div_pos zero_lt_one (c1_factorial_add_pos b B hB (N + k) (by omega)))
  have h0 : (0 : ℝ) < (1 : ℝ) / ((((N + 0).factorial : ℤ) : ℝ) + (b (N + 0) : ℝ)) :=
    div_pos zero_lt_one (c1_factorial_add_pos b B hB (N + 0) (by omega))
  exact lt_of_lt_of_le h0 (hsum_tail.le_tsum 0 (fun k _ => hnonneg k))

lemma c1_tail_le_four_div_factorial (b : ℕ → ℤ) (B : ℕ) (hB : ∀ n, |b n| ≤ (B : ℤ))
    (N : ℕ) (hN : 2 * B + 1 ≤ N) :
    (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) ≤
      (4 : ℝ) / (N.factorial : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hsum_tail : Summable (fun k : ℕ => (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) := by
    have h := (summable_nat_add_iff N).mpr (c1_summable_inv_factorial_add b B hB)
    refine h.congr (fun k => ?_)
    simp [Nat.add_comm]
  have hgeom : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdom : Summable (fun k : ℕ => ((2 : ℝ) / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ k) :=
    hgeom.mul_left ((2 : ℝ) / (N.factorial : ℝ))
  have hpt : ∀ k : ℕ,
      (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ)) ≤
        ((2 : ℝ) / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ k := by
    intro k
    have h1 : (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ)) ≤
        (2 : ℝ) / ((N + k).factorial : ℝ) :=
      c1_inv_factorial_add_le b B hB (N + k) (by omega)
    have h2 : (N.factorial : ℝ) * (2 : ℝ) ^ k ≤ ((N + k).factorial : ℝ) := by
      exact_mod_cast c1_factorial_ge_mul_two_pow N k hN1
    have hpos1 : (0 : ℝ) < (N.factorial : ℝ) * (2 : ℝ) ^ k :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (pow_pos (by norm_num) k)
    have hpos2 : (0 : ℝ) < ((N + k).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (N + k))
    have h3 : (2 : ℝ) / ((N + k).factorial : ℝ) ≤ (2 : ℝ) / ((N.factorial : ℝ) * (2 : ℝ) ^ k) := by
      rw [div_le_div_iff₀ hpos2 hpos1]
      linarith
    have h4 : (2 : ℝ) / ((N.factorial : ℝ) * (2 : ℝ) ^ k) =
        ((2 : ℝ) / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ k := by
      rw [one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
    linarith
  have hle : (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) ≤
      ∑' k : ℕ, ((2 : ℝ) / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ k :=
    hsum_tail.tsum_le_tsum hpt hdom
  have hsum_geom : (∑' k : ℕ, ((1 : ℝ) / 2) ^ k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [tsum_mul_left, hsum_geom] at hle
  have hcalc : (2 : ℝ) / (N.factorial : ℝ) * 2 = (4 : ℝ) / (N.factorial : ℝ) := by ring
  linarith

lemma c1_tail_ge_inv_factorial_add (b : ℕ → ℤ) (B : ℕ) (hB : ∀ n, |b n| ≤ (B : ℤ))
    (N : ℕ) (hN : 2 * B + 1 ≤ N) :
    (1 : ℝ) / ((N.factorial : ℝ) + (B : ℝ)) ≤
      ∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ)) := by
  have hsum_tail : Summable (fun k : ℕ => (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) := by
    have h := (summable_nat_add_iff N).mpr (c1_summable_inv_factorial_add b B hB)
    refine h.congr (fun k => ?_)
    simp [Nat.add_comm]
  have hnonneg : ∀ k : ℕ, (0 : ℝ) ≤ (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ)) :=
    fun k => le_of_lt (div_pos zero_lt_one (c1_factorial_add_pos b B hB (N + k) (by omega)))
  have h0_le : (1 : ℝ) / ((((N + 0).factorial : ℤ) : ℝ) + (b (N + 0) : ℝ)) ≤
      ∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ)) :=
    hsum_tail.le_tsum 0 (fun k _ => hnonneg k)
  have hbN : (b N : ℝ) ≤ (B : ℝ) := by exact_mod_cast (abs_le.mp (hB N)).2
  have hpos1 : (0 : ℝ) < ((N.factorial : ℤ) : ℝ) + (b N : ℝ) :=
    c1_factorial_add_pos b B hB N hN
  have hpos2 : (0 : ℝ) < (N.factorial : ℝ) + (B : ℝ) := by
    have : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith
  have hterm : (1 : ℝ) / ((N.factorial : ℝ) + (B : ℝ)) ≤
      (1 : ℝ) / (((N.factorial : ℤ) : ℝ) + (b N : ℝ)) := by
    rw [div_le_div_iff₀ hpos2 hpos1]
    push_cast
    linarith
  simpa using le_trans hterm h0_le

lemma c1_irrational_of_common_denom_bound (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ))
    (hne : ∀ n, (n.factorial : ℤ) + b n ≠ 0)
    (hden : ∀ q : ℕ, 0 < q → ∃ N : ℕ, ∃ D : ℕ,
      2 * B + 1 ≤ N ∧
      0 < D ∧
      (∀ n < N, ((n.factorial : ℤ) + b n) ∣ (D : ℤ)) ∧
      4 * q * D < N.factorial) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) := by
  refine c1_irrational_of_exists_mul_sub_in_unit_interval _ (fun q hq => ?_)
  obtain ⟨N, D, hN, hD, hdvd, hlt⟩ := hden q hq
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) :=
    c1_summable_inv_factorial_add b B hB
  have hsplit := c1_tsum_split_range _ hsum N
  have hdvd_qD : ∀ n < N, ((n.factorial : ℤ) + b n) ∣ ((q * D : ℕ) : ℤ) := by
    intro n hn
    have h1 := hdvd n hn
    push_cast
    exact dvd_mul_of_dvd_right h1 (q : ℤ)
  obtain ⟨M, hM⟩ := c1_int_sum_of_dvd_denoms (fun n => (n.factorial : ℤ) + b n) N (q * D)
    (fun n _ => hne n) hdvd_qD
  have hM' : ((q * D : ℕ) : ℝ) *
      (∑ n ∈ Finset.range N, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) = (M : ℝ) := by
    simpa [Int.cast_add] using hM
  refine ⟨D, M, ?_, ?_⟩
  · have hsub : ((q * D : ℕ) : ℝ) *
        (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) =
        ((q * D : ℕ) : ℝ) *
          (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) := by
      rw [hsplit, mul_add, hM']
      ring
    rw [hsub]
    have hqD_pos : (0 : ℝ) < ((q * D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hD)
    exact mul_pos hqD_pos (c1_tail_pos b B hB N hN)
  · have hsub : ((q * D : ℕ) : ℝ) *
        (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) =
        ((q * D : ℕ) : ℝ) *
          (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) := by
      rw [hsplit, mul_add, hM']
      ring
    rw [hsub]
    have hqD_nonneg : (0 : ℝ) ≤ ((q * D : ℕ) : ℝ) := Nat.cast_nonneg _
    have htail := c1_tail_le_four_div_factorial b B hB N hN
    have h1 : ((q * D : ℕ) : ℝ) *
        (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) ≤
        ((q * D : ℕ) : ℝ) * ((4 : ℝ) / (N.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left htail hqD_nonneg
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hltR : (4 : ℝ) * (q : ℝ) * (D : ℝ) < (N.factorial : ℝ) := by
      have h : ((4 * q * D : ℕ) : ℝ) < (N.factorial : ℝ) := by exact_mod_cast hlt
      simpa [Nat.cast_mul, mul_assoc] using h
    have h2 : ((q * D : ℕ) : ℝ) * ((4 : ℝ) / (N.factorial : ℝ)) < 1 := by
      rw [Nat.cast_mul]
      rw [mul_div_assoc', div_lt_one hfac_pos]
      linarith
    linarith

lemma c1_euler_irrational :
    Irrational (∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ)) := by
  have h := c1_irrational_of_common_denom_bound (fun _ => (0 : ℤ)) 0
    (fun _ => by simp)
    (fun n => by
      simp only [add_zero]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (fun q hq => by
      refine ⟨4 * q + 1, (4 * q).factorial, by omega, Nat.factorial_pos _, ?_, ?_⟩
      · intro n hn
        simp only [add_zero]
        exact Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial (by omega))
      · rw [Nat.factorial_succ]
        have hpos : 0 < (4 * q).factorial := Nat.factorial_pos (4 * q)
        nlinarith)
  simpa using h

lemma c1_rat_denom_lower_bound_v2 (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ))
    (hne : ∀ n, (n.factorial : ℤ) + b n ≠ 0)
    (r : ℚ)
    (hr : (r : ℝ) = ∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)))
    (N D : ℕ) (hN : 2 * B + 1 ≤ N) (hD : 0 < D)
    (hdvd : ∀ n < N, ((n.factorial : ℤ) + b n) ∣ (D : ℤ)) :
    N.factorial ≤ 4 * r.den * D := by
  by_contra hnot
  have hlt : 4 * r.den * D < N.factorial := Nat.lt_of_not_ge hnot
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) :=
    c1_summable_inv_factorial_add b B hB
  have hsplit := c1_tsum_split_range _ hsum N
  have hdvd_qD : ∀ n < N, ((n.factorial : ℤ) + b n) ∣ ((r.den * D : ℕ) : ℤ) := by
    intro n hn
    push_cast
    exact dvd_mul_of_dvd_right (hdvd n hn) (r.den : ℤ)
  obtain ⟨M, hM⟩ := c1_int_sum_of_dvd_denoms (fun n => (n.factorial : ℤ) + b n) N (r.den * D)
    (fun n _ => hne n) hdvd_qD
  have hM' : ((r.den * D : ℕ) : ℝ) *
      (∑ n ∈ Finset.range N, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) = (M : ℝ) := by
    simpa [Int.cast_add] using hM
  have hsub : ((r.den * D : ℕ) : ℝ) *
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) =
      ((r.den * D : ℕ) : ℝ) *
        (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) := by
    rw [hsplit, mul_add, hM']
    ring
  have hpos : 0 < ((r.den * D : ℕ) : ℝ) *
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) := by
    rw [hsub]
    exact mul_pos (Nat.cast_pos.mpr (Nat.mul_pos r.pos hD)) (c1_tail_pos b B hB N hN)
  have hlt1 : ((r.den * D : ℕ) : ℝ) *
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) < 1 := by
    rw [hsub]
    have htail := c1_tail_le_four_div_factorial b B hB N hN
    have h1 : ((r.den * D : ℕ) : ℝ) *
        (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) ≤
        ((r.den * D : ℕ) : ℝ) * ((4 : ℝ) / (N.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hltR : (4 : ℝ) * (r.den : ℝ) * (D : ℝ) < (N.factorial : ℝ) := by
      have h : ((4 * r.den * D : ℕ) : ℝ) < (N.factorial : ℝ) := by exact_mod_cast hlt
      simpa [Nat.cast_mul, mul_assoc] using h
    have h2 : ((r.den * D : ℕ) : ℝ) * ((4 : ℝ) / (N.factorial : ℝ)) < 1 := by
      rw [Nat.cast_mul, mul_div_assoc', div_lt_one hfac_pos]
      linarith
    linarith
  have hmul : ((r.den * D : ℕ) : ℝ) *
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) =
      ((r.num * (D : ℤ) : ℤ) : ℝ) := by
    rw [← hr]
    have hq_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp r.pos)
    rw [Rat.cast_def]
    push_cast
    field_simp [hq_ne]
  have hint : ((r.num * (D : ℤ) - M : ℤ) : ℝ) =
      ((r.den * D : ℕ) : ℝ) *
        (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) := by
    rw [hmul, Int.cast_sub]
  exact c1_not_int_of_pos_lt_one hpos hlt1 (r.num * (D : ℤ) - M) hint

lemma c1_rat_denom_lower_bound (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ))
    (hne : ∀ n, (n.factorial : ℤ) + b n ≠ 0)
    (r : ℚ)
    (hr : (r : ℝ) = ∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)))
    (N D : ℕ) (hN : 2 * B + 1 ≤ N) (hD : 0 < D)
    (hdvd : ∀ n < N, ((n.factorial : ℤ) + b n) ∣ (D : ℤ)) :
    N.factorial ≤ 4 * r.den * D := by
  by_contra hlt
  push_neg at hlt
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) :=
    c1_summable_inv_factorial_add b B hB
  have hsplit := c1_tsum_split_range _ hsum N
  have hdvd_qD : ∀ n < N, ((n.factorial : ℤ) + b n) ∣ ((r.den * D : ℕ) : ℤ) := by
    intro n hn
    push_cast
    exact dvd_mul_of_dvd_right (hdvd n hn) (r.den : ℤ)
  obtain ⟨M, hM⟩ := c1_int_sum_of_dvd_denoms (fun n => (n.factorial : ℤ) + b n) N (r.den * D)
    (fun n _ => hne n) hdvd_qD
  have hM' : ((r.den * D : ℕ) : ℝ) *
      (∑ n ∈ Finset.range N, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) = (M : ℝ) := by
    simpa [Int.cast_add] using hM
  have hsub : ((r.den * D : ℕ) : ℝ) *
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) =
      ((r.den * D : ℕ) : ℝ) *
        (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) := by
    rw [hsplit, mul_add, hM']
    ring
  have hpos : 0 < ((r.den * D : ℕ) : ℝ) *
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) := by
    rw [hsub]
    exact mul_pos (Nat.cast_pos.mpr (Nat.mul_pos r.pos hD)) (c1_tail_pos b B hB N hN)
  have hlt1 : ((r.den * D : ℕ) : ℝ) *
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) < 1 := by
    rw [hsub]
    have htail := c1_tail_le_four_div_factorial b B hB N hN
    have h1 : ((r.den * D : ℕ) : ℝ) *
        (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) ≤
        ((r.den * D : ℕ) : ℝ) * ((4 : ℝ) / (N.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hltR : (4 : ℝ) * (r.den : ℝ) * (D : ℝ) < (N.factorial : ℝ) := by
      have h : ((4 * r.den * D : ℕ) : ℝ) < (N.factorial : ℝ) := by exact_mod_cast hlt
      simpa [Nat.cast_mul, mul_assoc] using h
    have h2 : ((r.den * D : ℕ) : ℝ) * ((4 : ℝ) / (N.factorial : ℝ)) < 1 := by
      rw [Nat.cast_mul, mul_div_assoc', div_lt_one hfac_pos]
      linarith
    linarith
  have hmul : ((r.den * D : ℕ) : ℝ) *
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) =
      ((r.num * (D : ℤ) : ℤ) : ℝ) := by
    rw [← hr]
    have hq_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp r.pos)
    rw [Rat.cast_def]
    push_cast
    field_simp [hq_ne]
  have hint : ((r.num * (D : ℤ) - M : ℤ) : ℝ) =
      ((r.den * D : ℕ) : ℝ) *
        (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) - (M : ℝ) := by
    rw [hmul, Int.cast_sub]
  exact c1_not_int_of_pos_lt_one hpos hlt1 (r.num * (D : ℤ) - M) hint

lemma c1_perturbation_diff_le (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ)) (n : ℕ) (hn : 2 * B + 1 ≤ n) :
    |(1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)) - (1 : ℝ) / (n.factorial : ℝ)| ≤
      (2 * (B : ℝ)) / ((n.factorial : ℝ) ^ 2) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hden_pos : (0 : ℝ) < ((n.factorial : ℤ) : ℝ) + (b n : ℝ) :=
    c1_factorial_add_pos b B hB n hn
  have hhalf : (n.factorial : ℝ) / 2 ≤ ((n.factorial : ℤ) : ℝ) + (b n : ℝ) :=
    c1_factorial_add_ge_half b B hB n (by omega)
  have hcast : ((n.factorial : ℤ) : ℝ) = (n.factorial : ℝ) := by simp
  have hden_pos' : (0 : ℝ) < (n.factorial : ℝ) + (b n : ℝ) := by rwa [hcast] at hden_pos
  have hhalf' : (n.factorial : ℝ) / 2 ≤ (n.factorial : ℝ) + (b n : ℝ) := by rwa [hcast] at hhalf
  rw [hcast]
  have hdiff : (1 : ℝ) / ((n.factorial : ℝ) + (b n : ℝ)) - (1 : ℝ) / (n.factorial : ℝ) =
      -(b n : ℝ) / (((n.factorial : ℝ) + (b n : ℝ)) * (n.factorial : ℝ)) := by
    field_simp [ne_of_gt hfac_pos, ne_of_gt hden_pos']
    ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos hden_pos' hfac_pos)]
  have hb_abs : |(b n : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB n
  have hprod_pos : (0 : ℝ) < ((n.factorial : ℝ) + (b n : ℝ)) * (n.factorial : ℝ) :=
    mul_pos hden_pos' hfac_pos
  have hsq_pos : (0 : ℝ) < (n.factorial : ℝ) ^ 2 := sq_pos_of_pos hfac_pos
  rw [div_le_div_iff₀ hprod_pos hsq_pos]
  have hmul_le : |(b n : ℝ)| * (n.factorial : ℝ) ^ 2 ≤ (B : ℝ) * (n.factorial : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hb_abs (le_of_lt hsq_pos)
  have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hstep : (n.factorial : ℝ) ^ 2 ≤
      2 * (((n.factorial : ℝ) + (b n : ℝ)) * (n.factorial : ℝ)) := by
    nlinarith
  have hmul_ge : (B : ℝ) * (n.factorial : ℝ) ^ 2 ≤
      2 * (B : ℝ) * (((n.factorial : ℝ) + (b n : ℝ)) * (n.factorial : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hstep hB_nonneg
    linarith
  linarith

lemma c1_irrational_of_rat_approx (S : ℝ)
    (h : ∀ q : ℕ, 0 < q → ∃ p : ℤ, ∃ d : ℕ, 0 < d ∧
      0 < |S - (p : ℝ) / (d : ℝ)| ∧ |S - (p : ℝ) / (d : ℝ)| < (1 : ℝ) / ((q : ℝ) * (d : ℝ))) :
    Irrational S := by
  intro ⟨r, hr⟩
  obtain ⟨p, d, hd, hpos, hlt⟩ := h r.den r.pos
  have hq_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hqd_pos : (0 : ℝ) < (r.den : ℝ) * (d : ℝ) := mul_pos hq_pos hd_pos
  have hdiff : S - (p : ℝ) / (d : ℝ) =
      (((r.num * (d : ℤ) - p * (r.den : ℤ) : ℤ) : ℝ)) / ((r.den : ℝ) * (d : ℝ)) := by
    rw [← hr, Rat.cast_def]
    push_cast
    field_simp [ne_of_gt hq_pos, ne_of_gt hd_pos]
  rw [hdiff, abs_div, abs_of_pos hqd_pos] at hpos hlt
  have hnum_pos : (0 : ℝ) < |((r.num * (d : ℤ) - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    have := mul_pos hpos hqd_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hqd_pos)] at this
  have hnum_lt : |((r.num * (d : ℤ) - p * (r.den : ℤ) : ℤ) : ℝ)| < 1 := by
    exact (div_lt_div_iff_of_pos_right hqd_pos).mp hlt
  have hne0 : (r.num * (d : ℤ) - p * (r.den : ℤ)) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hnum_pos
    exact lt_irrefl 0 hnum_pos
  have hge1 : (1 : ℤ) ≤ |r.num * (d : ℤ) - p * (r.den : ℤ)| := by
    have hpos_int : (0 : ℤ) < |r.num * (d : ℤ) - p * (r.den : ℤ)| := abs_pos.mpr hne0
    omega
  have hge1R : (1 : ℝ) ≤ |((r.num * (d : ℤ) - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast hge1
  linarith

lemma c1_gcd_factorial_add_const_dvd (n : ℕ) (c d : ℤ)
    (h1 : d ∣ (n.factorial : ℤ) + c) (h2 : d ∣ ((n + 1).factorial : ℤ) + c) :
    d ∣ (n : ℤ) * c := by
  have hmul : d ∣ ((n + 1 : ℕ) : ℤ) * ((n.factorial : ℤ) + c) := dvd_mul_of_dvd_right h1 _
  have hsub : d ∣ ((n + 1 : ℕ) : ℤ) * ((n.factorial : ℤ) + c) - (((n + 1).factorial : ℤ) + c) :=
    dvd_sub hmul h2
  have heq : ((n + 1 : ℕ) : ℤ) * ((n.factorial : ℤ) + c) - (((n + 1).factorial : ℤ) + c) =
      (n : ℤ) * c := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rwa [heq] at hsub

lemma c1_irrational_add_rat_iff (q : ℚ) (x : ℝ) :
    Irrational ((q : ℝ) + x) ↔ Irrational x := by
  constructor
  · intro h ⟨r, hr⟩
    exact h ⟨q + r, by push_cast; rw [hr]⟩
  · intro h ⟨r, hr⟩
    exact h ⟨r - q, by push_cast; linarith⟩

lemma c1_irrational_iff_tail_irrational (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ)) (N : ℕ) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) ↔
    Irrational (∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ))) := by
  have hsplit := c1_tsum_split_range _ (c1_summable_inv_factorial_add b B hB) N
  rw [hsplit]
  set q : ℚ := ∑ n ∈ Finset.range N, (1 : ℚ) / (((n.factorial : ℤ) : ℚ) + (b n : ℚ))
  have hq : (q : ℝ) = ∑ n ∈ Finset.range N, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)) := by
    simp [q]
  rw [← hq]
  exact c1_irrational_add_rat_iff q _

lemma c1_prod_natAbs_pos (f : ℕ → ℤ) (N : ℕ) (hne : ∀ n < N, f n ≠ 0) :
    0 < ∏ n ∈ Finset.range N, (f n).natAbs := by
  refine Finset.prod_pos (fun n hn => ?_)
  exact Int.natAbs_pos.mpr (hne n (Finset.mem_range.mp hn))

lemma c1_dvd_prod_natAbs (f : ℕ → ℤ) (N k : ℕ) (hk : k < N) :
    f k ∣ ((∏ n ∈ Finset.range N, (f n).natAbs : ℕ) : ℤ) := by
  have h1 : (f k).natAbs ∣ ∏ n ∈ Finset.range N, (f n).natAbs :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
  have h2 : ((f k).natAbs : ℤ) ∣ ((∏ n ∈ Finset.range N, (f n).natAbs : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr h1
  exact dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) h2

lemma c1_irrational_of_long_zero_runs (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ))
    (hne : ∀ n, (n.factorial : ℤ) + b n ≠ 0)
    (hruns : ∀ q : ℕ, 0 < q → ∃ N₀ N : ℕ,
      N₀ < N ∧
      2 * B + 1 ≤ N ∧
      (∀ n, N₀ ≤ n → n < N → b n = 0) ∧
      4 * q * (∏ k ∈ Finset.range N₀, ((k.factorial : ℤ) + b k).natAbs) < N) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) := by
  refine c1_irrational_of_common_denom_bound b B hB hne (fun q hq => ?_)
  obtain ⟨N₀, N, hltN, hN, hzero, hbound⟩ := hruns q hq
  set D₀ : ℕ := ∏ k ∈ Finset.range N₀, ((k.factorial : ℤ) + b k).natAbs
  refine ⟨N, D₀ * (N - 1).factorial, hN, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (c1_prod_natAbs_pos _ N₀ (fun n _ => hne n)) (Nat.factorial_pos _)
  · intro n hn
    by_cases hlt : n < N₀
    · have hd1 : ((n.factorial : ℤ) + b n) ∣ (D₀ : ℤ) := c1_dvd_prod_natAbs _ N₀ n hlt
      push_cast
      exact dvd_mul_of_dvd_left hd1 _
    · have hge : N₀ ≤ n := Nat.le_of_not_lt hlt
      rw [hzero n hge hn, add_zero]
      have hd2 : n.factorial ∣ (N - 1).factorial := Nat.factorial_dvd_factorial (by omega)
      push_cast
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd2) _
  · have hN1 : N = (N - 1) + 1 := by omega
    conv_rhs => rw [hN1, Nat.factorial_succ]
    have hfac_pos : 0 < (N - 1).factorial := Nat.factorial_pos (N - 1)
    have hmul : 4 * q * D₀ * (N - 1).factorial < N * (N - 1).factorial :=
      Nat.mul_lt_mul_of_pos_right hbound hfac_pos
    have hrew : 4 * q * (D₀ * (N - 1).factorial) = 4 * q * D₀ * (N - 1).factorial := by ring
    have hN2 : N - 1 + 1 = N := by omega
    rw [hrew, hN2]
    exact hmul

lemma c1_irrational_of_eventually_zero (b : ℕ → ℤ)
    (hne : ∀ n, (n.factorial : ℤ) + b n ≠ 0)
    (hev : ∃ N₀ : ℕ, ∀ n ≥ N₀, b n = 0) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := hev
  have hB_ex : ∃ B : ℕ, ∀ n : ℕ, |b n| ≤ (B : ℤ) := by
    refine ⟨(Finset.range N₀).sup (fun n => (b n).natAbs), fun n => ?_⟩
    by_cases h : n < N₀
    · have hle : (b n).natAbs ≤ (Finset.range N₀).sup (fun k => (b k).natAbs) :=
        Finset.le_sup (f := fun k => (b k).natAbs) (Finset.mem_range.mpr h)
      have hleZ : ((b n).natAbs : ℤ) ≤ (((Finset.range N₀).sup (fun k => (b k).natAbs) : ℕ) : ℤ) := by
        exact_mod_cast hle
      have habs : |b n| = ((b n).natAbs : ℤ) := Int.abs_eq_natAbs (b n)
      omega
    · rw [hN₀ n (Nat.le_of_not_lt h), abs_zero]
      exact Nat.cast_nonneg _
  obtain ⟨B, hB⟩ := hB_ex
  refine c1_irrational_of_long_zero_runs b B hB hne (fun q _ => ?_)
  let D₀ : ℕ := ∏ k ∈ Finset.range N₀, ((k.factorial : ℤ) + b k).natAbs
  refine ⟨N₀, max (max (N₀ + 1) (2 * B + 1)) (4 * q * D₀ + 1), by omega, by omega, ?_, ?_⟩
  · intro n hn _
    exact hN₀ n hn
  · change 4 * q * D₀ < max (max (N₀ + 1) (2 * B + 1)) (4 * q * D₀ + 1)
    omega

lemma c1_lcm_natAbs_pos (f : ℕ → ℤ) (N : ℕ) (hne : ∀ n < N, f n ≠ 0) :
    0 < (Finset.range N).lcm (fun n => (f n).natAbs) := by
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨n, hn, hfn⟩ := h0
  exact hne n (Finset.mem_range.mp hn) (Int.natAbs_eq_zero.mp hfn)

lemma c1_dvd_lcm_natAbs (f : ℕ → ℤ) (N k : ℕ) (hk : k < N) :
    f k ∣ (((Finset.range N).lcm (fun n => (f n).natAbs) : ℕ) : ℤ) := by
  have h1 : (f k).natAbs ∣ (Finset.range N).lcm (fun n => (f n).natAbs) :=
    Finset.dvd_lcm (Finset.mem_range.mpr hk)
  have h2 : ((f k).natAbs : ℤ) ∣ (((Finset.range N).lcm (fun n => (f n).natAbs) : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr h1
  exact dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) h2

lemma c1_lcm_dvd_prod_natAbs (f : ℕ → ℤ) (N : ℕ) :
    (Finset.range N).lcm (fun n => (f n).natAbs) ∣ ∏ n ∈ Finset.range N, (f n).natAbs := by
  refine Finset.lcm_dvd (fun n hn => ?_)
  exact Finset.dvd_prod_of_mem _ hn

lemma c1_irrational_of_lcm_bound (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ))
    (hne : ∀ n, (n.factorial : ℤ) + b n ≠ 0)
    (hlcm : ∀ q : ℕ, 0 < q → ∃ N : ℕ,
      2 * B + 1 ≤ N ∧
      4 * q * (Finset.range N).lcm (fun n => ((n.factorial : ℤ) + b n).natAbs) < N.factorial) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) := by
  refine c1_irrational_of_common_denom_bound b B hB hne (fun q hq => ?_)
  obtain ⟨N, hN, hlt⟩ := hlcm q hq
  refine ⟨N, (Finset.range N).lcm (fun n => ((n.factorial : ℤ) + b n).natAbs), hN, ?_, ?_, hlt⟩
  · exact c1_lcm_natAbs_pos _ N (fun n _ => hne n)
  · intro n hn
    exact c1_dvd_lcm_natAbs _ N n hn

lemma c1_rat_lcm_lower_bound (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ))
    (hne : ∀ n, (n.factorial : ℤ) + b n ≠ 0)
    (r : ℚ)
    (hr : (r : ℝ) = ∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)))
    (N : ℕ) (hN : 2 * B + 1 ≤ N) :
    N.factorial ≤ 4 * r.den * (Finset.range N).lcm (fun n => ((n.factorial : ℤ) + b n).natAbs) := by
  exact c1_rat_denom_lower_bound_v2 b B hB hne r hr N
    ((Finset.range N).lcm (fun n => ((n.factorial : ℤ) + b n).natAbs)) hN
    (c1_lcm_natAbs_pos _ N (fun n _ => hne n))
    (fun n hn => c1_dvd_lcm_natAbs _ N n hn)

lemma c1_partial_sum_error_bounds (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ)) (N : ℕ) (hN : 2 * B + 1 ≤ N) :
    (1 : ℝ) / ((N.factorial : ℝ) + (B : ℝ)) ≤
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) -
        (∑ n ∈ Finset.range N, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) ∧
    (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) -
        (∑ n ∈ Finset.range N, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) ≤
      (4 : ℝ) / (N.factorial : ℝ) := by
  have hsplit := c1_tsum_split_range _ (c1_summable_inv_factorial_add b B hB) N
  have hsub : (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) -
      (∑ n ∈ Finset.range N, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) =
      ∑' k : ℕ, (1 : ℝ) / ((((N + k).factorial : ℤ) : ℝ) + (b (N + k) : ℝ)) := by
    linarith
  rw [hsub]
  exact ⟨c1_tail_ge_inv_factorial_add b B hB N hN, c1_tail_le_four_div_factorial b B hB N hN⟩

lemma c1_gcd_factorial_add_general_dvd (b : ℕ → ℤ) (n m : ℕ) (hnm : n ≤ m) (d : ℤ)
    (h1 : d ∣ (n.factorial : ℤ) + b n) (h2 : d ∣ (m.factorial : ℤ) + b m) :
    d ∣ ((m.factorial / n.factorial : ℕ) : ℤ) * b n - b m := by
  have hdvd_fac : n.factorial ∣ m.factorial := Nat.factorial_dvd_factorial hnm
  have hmul_fac : (m.factorial / n.factorial) * n.factorial = m.factorial :=
    Nat.div_mul_cancel hdvd_fac
  have hmul : d ∣ ((m.factorial / n.factorial : ℕ) : ℤ) * ((n.factorial : ℤ) + b n) :=
    dvd_mul_of_dvd_right h1 _
  have hsub : d ∣ ((m.factorial / n.factorial : ℕ) : ℤ) * ((n.factorial : ℤ) + b n) -
      ((m.factorial : ℤ) + b m) := dvd_sub hmul h2
  have hfacZ : ((m.factorial / n.factorial : ℕ) : ℤ) * (n.factorial : ℤ) = (m.factorial : ℤ) := by
    exact_mod_cast hmul_fac
  have heq : ((m.factorial / n.factorial : ℕ) : ℤ) * ((n.factorial : ℤ) + b n) -
      ((m.factorial : ℤ) + b m) =
      ((m.factorial / n.factorial : ℕ) : ℤ) * b n - b m := by
    linarith
  rwa [heq] at hsub

lemma c1_coprime_factorial_add_one (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Nat.Coprime k (n.factorial + 1) := by
  have hdvd : k ∣ n.factorial := Nat.dvd_factorial hk1 hkn
  refine Nat.coprime_of_dvd' (fun p hp hpk hpf => ?_)
  have hp_fac : p ∣ n.factorial := dvd_trans hpk hdvd
  have hp_one : p ∣ 1 := (Nat.dvd_add_right hp_fac).mp hpf
  exact absurd (Nat.le_of_dvd zero_lt_one hp_one) (by have := hp.two_le; omega)

lemma c2_toy_lcm_barrier_const_one (N : ℕ) (hN : 5 ≤ N) :
    N.factorial < (Finset.range N).lcm (fun n => ((n.factorial : ℤ) + 1).natAbs) := by
  set L := (Finset.range N).lcm (fun n => ((n.factorial : ℤ) + 1).natAbs)
  have hL_pos : 0 < L := by
    apply c1_lcm_natAbs_pos (fun n => (n.factorial : ℤ) + 1) N
    intro n _
    positivity
  have h1_mem : N - 2 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have h2_mem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have ha_eq : (((N - 2).factorial : ℤ) + 1).natAbs = (N - 2).factorial + 1 := by
    have : (((N - 2).factorial : ℤ) + 1) = (((N - 2).factorial + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  have hb_eq : (((N - 1).factorial : ℤ) + 1).natAbs = (N - 1).factorial + 1 := by
    have : (((N - 1).factorial : ℤ) + 1) = (((N - 1).factorial + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  have ha_dvd : (N - 2).factorial + 1 ∣ L := by
    rw [← ha_eq]
    exact Finset.dvd_lcm h1_mem
  have hb_dvd : (N - 1).factorial + 1 ∣ L := by
    rw [← hb_eq]
    exact Finset.dvd_lcm h2_mem
  have hcop : Nat.Coprime ((N - 2).factorial + 1) ((N - 1).factorial + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd ((N - 2).factorial + 1) ((N - 1).factorial + 1)
    have hd1 : (d : ℤ) ∣ ((N - 2).factorial : ℤ) + 1 := by
      have : d ∣ (N - 2).factorial + 1 := Nat.gcd_dvd_left _ _
      exact_mod_cast this
    have hd2 : (d : ℤ) ∣ (((N - 2 + 1).factorial : ℤ) + 1) := by
      have hsub : N - 2 + 1 = N - 1 := by omega
      rw [hsub]
      have : d ∣ (N - 1).factorial + 1 := Nat.gcd_dvd_right _ _
      exact_mod_cast this
    have hd_nm2 : d ∣ N - 2 := by
      have h := c1_gcd_factorial_add_const_dvd (N - 2) 1 (d : ℤ) hd1 hd2
      rw [mul_one] at h
      exact_mod_cast h
    have hcop_nm2 : Nat.Coprime (N - 2) ((N - 2).factorial + 1) :=
      c1_coprime_factorial_add_one (N - 2) (N - 2) (by omega) le_rfl
    exact Nat.eq_one_of_dvd_one (hcop_nm2.gcd_eq_one ▸ Nat.dvd_gcd hd_nm2 (Nat.gcd_dvd_left _ _))
  have hmul_dvd : ((N - 2).factorial + 1) * ((N - 1).factorial + 1) ∣ L :=
    hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
  have hmul_le : ((N - 2).factorial + 1) * ((N - 1).factorial + 1) ≤ L :=
    Nat.le_of_dvd hL_pos hmul_dvd
  have haux : ∀ k : ℕ, k + 5 ≤ (k + 3).factorial := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.factorial_succ]
      nlinarith
  have hN_le : N ≤ (N - 2).factorial := by
    have h := haux (N - 5)
    have h1 : N - 5 + 5 = N := by omega
    have h2 : N - 5 + 3 = N - 2 := by omega
    rw [h1, h2] at h
    exact h
  have hfac : N.factorial = N * (N - 1).factorial := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, Nat.factorial_succ]
    congr 1
    omega
  have hlt : N * (N - 1).factorial < ((N - 2).factorial + 1) * ((N - 1).factorial + 1) := by
    have hpos : 0 < (N - 1).factorial := Nat.factorial_pos _
    nlinarith
  omega

lemma c2_low_band_int (b : ℕ → ℤ) (N n : ℕ)
    (hne : (n.factorial : ℤ) + b n ≠ 0)
    (hle : ((n.factorial : ℤ) + b n).natAbs ≤ N) :
    ∃ m : ℤ, ((N.factorial : ℤ) : ℝ) *
      ((1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) = (m : ℝ) := by
  have hdvd_nat : ((n.factorial : ℤ) + b n).natAbs ∣ N.factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hne) hle
  have hdvd_int : ((n.factorial : ℤ) + b n) ∣ (N.factorial : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hdvd_nat
  obtain ⟨m, hm⟩ := c1_int_mul_inv_of_dvd ((n.factorial : ℤ) + b n) N.factorial hne hdvd_int
  refine ⟨m, ?_⟩
  simpa only [Int.cast_natCast, Int.cast_add] using hm

lemma c2_high_band_frac_err (b : ℕ → ℤ) (B : ℕ) (hB : ∀ n, |b n| ≤ (B : ℤ))
    (K M : ℕ) (hK : 2 * B + 1 ≤ K) :
    |∑ k ∈ Finset.range M,
      ((1 : ℝ) / ((((K + k).factorial : ℤ) : ℝ) + (b (K + k) : ℝ)) -
       (1 : ℝ) / ((K + k).factorial : ℝ))| ≤
      (4 * (B : ℝ)) / ((K.factorial : ℝ) ^ 2) := by
  have hK_pos : (0 : ℝ) < (K.factorial : ℝ) := by positivity
  have hterm : ∀ k ∈ Finset.range M,
      |(1 : ℝ) / ((((K + k).factorial : ℤ) : ℝ) + (b (K + k) : ℝ)) -
       (1 : ℝ) / ((K + k).factorial : ℝ)| ≤
      ((2 * (B : ℝ)) / ((K.factorial : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ k := by
    intro k _
    have hKk : 2 * B + 1 ≤ K + k := by omega
    have h1 := c1_perturbation_diff_le b B hB (K + k) hKk
    have hfac_nat : K.factorial * 2 ^ k ≤ (K + k).factorial :=
      c1_factorial_ge_mul_two_pow K k (by omega)
    have hfac : (K.factorial : ℝ) * (2 : ℝ) ^ k ≤ ((K + k).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hsq : (K.factorial : ℝ) ^ 2 * (2 : ℝ) ^ k ≤ ((K + k).factorial : ℝ) ^ 2 := by
      have hsq1 : ((K.factorial : ℝ) * (2 : ℝ) ^ k) ^ 2 ≤ ((K + k).factorial : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfac 2
      have hsq2 : (K.factorial : ℝ) ^ 2 * (2 : ℝ) ^ k ≤ ((K.factorial : ℝ) * (2 : ℝ) ^ k) ^ 2 := by
        have : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (K.factorial : ℝ)]
      linarith
    have h2 : (2 * (B : ℝ)) / (((K + k).factorial : ℝ) ^ 2) ≤
        (2 * (B : ℝ)) / ((K.factorial : ℝ) ^ 2 * (2 : ℝ) ^ k) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    have h3 : (2 * (B : ℝ)) / ((K.factorial : ℝ) ^ 2 * (2 : ℝ) ^ k) =
        ((2 * (B : ℝ)) / ((K.factorial : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
    linarith
  have hgeom : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hdiv : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
    linarith
  calc |∑ k ∈ Finset.range M,
          ((1 : ℝ) / ((((K + k).factorial : ℤ) : ℝ) + (b (K + k) : ℝ)) -
           (1 : ℝ) / ((K + k).factorial : ℝ))|
      ≤ ∑ k ∈ Finset.range M,
          |(1 : ℝ) / ((((K + k).factorial : ℤ) : ℝ) + (b (K + k) : ℝ)) -
           (1 : ℝ) / ((K + k).factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range M, ((2 * (B : ℝ)) / ((K.factorial : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum hterm
    _ = ((2 * (B : ℝ)) / ((K.factorial : ℝ) ^ 2)) * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * (B : ℝ)) / ((K.factorial : ℝ) ^ 2)) * 2 := by
        apply mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (4 * (B : ℝ)) / ((K.factorial : ℝ) ^ 2) := by ring

lemma c3_sub_unit_frac_gcd_dvd_sq (r : ℚ) (d : ℕ) (hd : 0 < d) :
    r.den * d ∣ (r - (1 : ℚ) / (d : ℚ)).den * (Nat.gcd r.den d) ^ 2 := by
  set c := Nat.gcd r.den d
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right r.den hd
  set q' := r.den / c
  set d' := d / c
  have hq'_mul : c * q' = r.den := Nat.mul_div_cancel' (Nat.gcd_dvd_left r.den d)
  have hd'_mul : c * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right r.den d)
  have hcop_qd : Nat.Coprime q' d' := Nat.coprime_div_gcd_div_gcd hc_pos
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd r.pos (Nat.gcd_dvd_left r.den d)) hc_pos
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right r.den d)) hc_pos
  set s := r - (1 : ℚ) / (d : ℚ)
  set N_num : ℤ := r.num * (d' : ℤ) - (q' : ℤ)
  set D_den : ℕ := c * q' * d'
  have hD_pos : 0 < D_den := Nat.mul_pos (Nat.mul_pos hc_pos hq'_pos) hd'_pos
  have hs_eq : (s.num : ℚ) / (s.den : ℚ) = (N_num : ℚ) / (D_den : ℚ) := by
    rw [Rat.num_div_den]
    change r - (1 : ℚ) / (d : ℚ) = _
    rw [← Rat.num_div_den r]
    have h1 : (r.den : ℚ) = (c : ℚ) * (q' : ℚ) := by exact_mod_cast hq'_mul.symm
    have h2 : (d : ℚ) = (c : ℚ) * (d' : ℚ) := by exact_mod_cast hd'_mul.symm
    have h3 : (D_den : ℚ) = (c : ℚ) * (q' : ℚ) * (d' : ℚ) := by
      simp only [D_den, Nat.cast_mul]
    have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hq'_ne : (q' : ℚ) ≠ 0 := by exact_mod_cast hq'_pos.ne'
    have hd'_ne : (d' : ℚ) ≠ 0 := by exact_mod_cast hd'_pos.ne'
    rw [h1, h2, h3]
    simp only [N_num, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
  have hcross_q : (s.num : ℚ) * (D_den : ℚ) = (N_num : ℚ) * (s.den : ℚ) := by
    have hs_ne : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.pos.ne'
    have hD_ne : (D_den : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    exact (div_eq_div_iff hs_ne hD_ne).mp hs_eq
  have hcross_z : s.num * (D_den : ℤ) = N_num * (s.den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_nat : s.num.natAbs * D_den = N_num.natAbs * s.den := by
    have h := congrArg Int.natAbs hcross_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hcop_q_N : Nat.Coprime q' N_num.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpq hpN => ?_
    have hpq_z : (p : ℤ) ∣ (q' : ℤ) := Int.natCast_dvd_natCast.mpr hpq
    have hpN_z : (p : ℤ) ∣ N_num := Int.natCast_dvd.mpr hpN
    have hpmul : (p : ℤ) ∣ r.num * (d' : ℤ) := by
      have : r.num * (d' : ℤ) = N_num + (q' : ℤ) := by simp only [N_num]; ring
      rw [this]
      exact dvd_add hpN_z hpq_z
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpmul with hpr | hpd
    · have hpr_n : p ∣ r.num.natAbs := Int.natCast_dvd.mp hpr
      have hpr_den : p ∣ r.den := dvd_trans hpq ⟨c, by linarith⟩
      exact hp.not_dvd_one (r.reduced ▸ Nat.dvd_gcd hpr_n hpr_den)
    · have hpd_n : p ∣ d' := Int.natCast_dvd_natCast.mp hpd
      exact hp.not_dvd_one (hcop_qd ▸ Nat.dvd_gcd hpq hpd_n)
  have hcop_d_N : Nat.Coprime d' N_num.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpd hpN => ?_
    have hpd_z : (p : ℤ) ∣ (d' : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hpN_z : (p : ℤ) ∣ N_num := Int.natCast_dvd.mpr hpN
    have hpq_z : (p : ℤ) ∣ (q' : ℤ) := by
      have : (q' : ℤ) = r.num * (d' : ℤ) - N_num := by simp only [N_num]; ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hpd_z r.num) hpN_z
    have hpq_n : p ∣ q' := Int.natCast_dvd_natCast.mp hpq_z
    exact hp.not_dvd_one (hcop_qd ▸ Nat.dvd_gcd hpq_n hpd)
  have hcop_qd_N : Nat.Coprime (q' * d') N_num.natAbs := hcop_q_N.mul_left hcop_d_N
  have hdvd_mul : q' * d' ∣ N_num.natAbs * s.den := by
    rw [← hcross_nat]
    exact ⟨s.num.natAbs * c, by simp only [D_den]; ring⟩
  have hqd_dvd_s : q' * d' ∣ s.den := hcop_qd_N.dvd_of_dvd_mul_left hdvd_mul
  have hlhs : r.den * d = (q' * d') * c ^ 2 := by
    rw [← hq'_mul, ← hd'_mul]; ring
  rw [hlhs]
  exact Nat.mul_dvd_mul_right hqd_dvd_s (c ^ 2)

lemma c3_sub_unit_frac_den_dvd_lcm (r : ℚ) (d : ℕ) (hd : 0 < d) :
    (r - (1 : ℚ) / (d : ℚ)).den ∣ Nat.lcm r.den d := by
  set c := Nat.gcd r.den d
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right r.den hd
  set q' := r.den / c
  set d' := d / c
  have hq'_mul : c * q' = r.den := Nat.mul_div_cancel' (Nat.gcd_dvd_left r.den d)
  have hd'_mul : c * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right r.den d)
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd r.pos (Nat.gcd_dvd_left r.den d)) hc_pos
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right r.den d)) hc_pos
  set s := r - (1 : ℚ) / (d : ℚ)
  set N_num : ℤ := r.num * (d' : ℤ) - (q' : ℤ)
  set D_den : ℕ := c * q' * d'
  have hD_pos : 0 < D_den := Nat.mul_pos (Nat.mul_pos hc_pos hq'_pos) hd'_pos
  have hD_eq_lcm : D_den = Nat.lcm r.den d := by
    apply Nat.eq_of_mul_eq_mul_left hc_pos
    have hlcm := Nat.gcd_mul_lcm r.den d
    change c * D_den = c * Nat.lcm r.den d
    rw [hlcm, ← hq'_mul, ← hd'_mul]
    simp only [D_den]
    ring
  have hs_eq : (s.num : ℚ) / (s.den : ℚ) = (N_num : ℚ) / (D_den : ℚ) := by
    rw [Rat.num_div_den]
    change r - (1 : ℚ) / (d : ℚ) = _
    rw [← Rat.num_div_den r]
    have h1 : (r.den : ℚ) = (c : ℚ) * (q' : ℚ) := by exact_mod_cast hq'_mul.symm
    have h2 : (d : ℚ) = (c : ℚ) * (d' : ℚ) := by exact_mod_cast hd'_mul.symm
    have h3 : (D_den : ℚ) = (c : ℚ) * (q' : ℚ) * (d' : ℚ) := by
      simp only [D_den, Nat.cast_mul]
    have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc_pos.ne'
    have hq'_ne : (q' : ℚ) ≠ 0 := by exact_mod_cast hq'_pos.ne'
    have hd'_ne : (d' : ℚ) ≠ 0 := by exact_mod_cast hd'_pos.ne'
    rw [h1, h2, h3]
    simp only [N_num, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
  have hcross_q : (s.num : ℚ) * (D_den : ℚ) = (N_num : ℚ) * (s.den : ℚ) := by
    have hs_ne : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.pos.ne'
    have hD_ne : (D_den : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    exact (div_eq_div_iff hs_ne hD_ne).mp hs_eq
  have hcross_z : s.num * (D_den : ℤ) = N_num * (s.den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_nat : s.num.natAbs * D_den = N_num.natAbs * s.den := by
    have h := congrArg Int.natAbs hcross_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd : s.den ∣ s.num.natAbs * D_den := ⟨N_num.natAbs, by rw [hcross_nat, mul_comm]⟩
  rw [← hD_eq_lcm]
  exact s.reduced.symm.dvd_of_dvd_mul_left hdvd

lemma c3_tail_den_prime_pow_iff (b : ℕ → ℤ) (B : ℕ) (hB : ∀ n, |b n| ≤ (B : ℤ))
    (p n : ℕ) (hp : Nat.Prime p) (hBp : B < p) (hpn : p ≤ n) (hb : b n ≠ 0)
    (r : ℚ) (k : ℕ) :
    p ^ k ∣ (r - (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)).den ↔ p ^ k ∣ r.den := by
  have hle_fac : n ≤ n.factorial := Nat.self_le_factorial n
  have hB_lt_fac : (B : ℤ) < (n.factorial : ℤ) := by exact_mod_cast (show B < n.factorial by omega)
  have hbn_ge : -(B : ℤ) ≤ b n := (abs_le.mp (hB n)).1
  have hpos_z : (0 : ℤ) < (n.factorial : ℤ) + b n := by omega
  set d : ℕ := ((n.factorial : ℤ) + b n).toNat
  have hd_cast : (d : ℤ) = (n.factorial : ℤ) + b n := Int.toNat_of_nonneg (le_of_lt hpos_z)
  have hd_pos : 0 < d := by omega
  have hd_q : (((n.factorial : ℤ) + b n : ℤ) : ℚ) = (d : ℚ) := by
    rw [← hd_cast]; norm_cast
  rw [hd_q]
  have hcop_pd : Nat.Coprime p d := by
    rw [hp.coprime_iff_not_dvd]
    intro hpd
    have hpd_z : (p : ℤ) ∣ (n.factorial : ℤ) + b n := by
      rw [← hd_cast]; exact Int.natCast_dvd_natCast.mpr hpd
    have hpfac_z : (p : ℤ) ∣ (n.factorial : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hpn)
    have hpbn_z : (p : ℤ) ∣ b n := by
      have : b n = ((n.factorial : ℤ) + b n) - (n.factorial : ℤ) := by ring
      rw [this]
      exact dvd_sub hpd_z hpfac_z
    have hpbn_n : p ∣ (b n).natAbs := Int.natCast_dvd.mp hpbn_z
    have hbn_pos : 0 < (b n).natAbs := Int.natAbs_pos.mpr hb
    have hp_le : p ≤ (b n).natAbs := Nat.le_of_dvd hbn_pos hpbn_n
    have hbn_le_B : (b n).natAbs ≤ B := by
      have h1 : ((b n).natAbs : ℤ) ≤ (B : ℤ) := by
        simpa only [Int.natCast_natAbs] using hB n
      exact_mod_cast h1
    omega
  constructor
  · intro hpk
    set s := r - (1 : ℚ) / (d : ℚ)
    have hstep := c3_sub_unit_frac_gcd_dvd_sq (-s) d hd_pos
    have hneg_s : (-s).den = s.den := Rat.den_neg_eq_den s
    have hneg_r : (-s - (1 : ℚ) / (d : ℚ)).den = r.den := by
      have hEq : -s - (1 : ℚ) / (d : ℚ) = -r := by simp only [s]; ring
      rw [hEq, Rat.den_neg_eq_den]
    rw [hneg_s, hneg_r] at hstep
    have hdvd : p ^ k ∣ r.den * (Nat.gcd s.den d) ^ 2 :=
      dvd_trans (dvd_mul_of_dvd_left hpk d) hstep
    have hcop_g : Nat.Coprime p (Nat.gcd s.den d) :=
      hcop_pd.coprime_dvd_right (Nat.gcd_dvd_right s.den d)
    exact (hcop_g.pow k 2).dvd_of_dvd_mul_right hdvd
  · intro hpk
    have hstep := c3_sub_unit_frac_gcd_dvd_sq r d hd_pos
    have hdvd : p ^ k ∣ (r - (1 : ℚ) / (d : ℚ)).den * (Nat.gcd r.den d) ^ 2 :=
      dvd_trans (dvd_mul_of_dvd_left hpk d) hstep
    have hcop_g : Nat.Coprime p (Nat.gcd r.den d) :=
      hcop_pd.coprime_dvd_right (Nat.gcd_dvd_right r.den d)
    exact (hcop_g.pow k 2).dvd_of_dvd_mul_right hdvd

lemma c3_tail_den_prime_pow_frozen_range (b : ℕ → ℤ) (B : ℕ) (hB : ∀ n, |b n| ≤ (B : ℤ))
    (p N : ℕ) (hp : Nat.Prime p) (hBp : B < p) (hpN : p ≤ N)
    (hb : ∀ n, N ≤ n → b n ≠ 0) (r : ℚ) (k m : ℕ) :
    p ^ k ∣ (r - ∑ j ∈ Finset.range m, (1 : ℚ) / ((((N + j).factorial : ℤ) + b (N + j) : ℤ) : ℚ)).den ↔
      p ^ k ∣ r.den := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← sub_sub]
    have hstep := c3_tail_den_prime_pow_iff b B hB p (N + m) hp hBp (by omega)
      (hb (N + m) (by omega))
      (r - ∑ j ∈ Finset.range m, (1 : ℚ) / ((((N + j).factorial : ℤ) + b (N + j) : ℤ) : ℚ)) k
    exact hstep.trans ih

lemma c3_tail_den_prime_pow_frozen_from_prime (b : ℕ → ℤ) (B : ℕ) (hB : ∀ n, |b n| ≤ (B : ℤ))
    (p m : ℕ) (hp : Nat.Prime p) (hBp : B < p) (hpm : p ≤ m)
    (hb : ∀ n, p ≤ n → b n ≠ 0) (r : ℚ) (k : ℕ) :
    p ^ k ∣ (r - ∑ n ∈ Finset.range m, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)).den ↔
      p ^ k ∣ (r - ∑ n ∈ Finset.range p, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)).den := by
  have hsplit :
      ∑ n ∈ Finset.range m, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ) =
        (∑ n ∈ Finset.range p, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)) +
        ∑ j ∈ Finset.range (m - p),
          (1 : ℚ) / ((((p + j).factorial : ℤ) + b (p + j) : ℤ) : ℚ) := by
    have hm : m = p + (m - p) := by omega
    conv_lhs => rw [hm, Finset.sum_range_add]
  rw [hsplit, ← sub_sub]
  exact c3_tail_den_prime_pow_frozen_range b B hB p p hp hBp le_rfl hb
    (r - ∑ n ∈ Finset.range p, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)) k (m - p)

lemma c3_tail_den_factorization_frozen (b : ℕ → ℤ) (B : ℕ) (hB : ∀ n, |b n| ≤ (B : ℤ))
    (p m : ℕ) (hp : Nat.Prime p) (hBp : B < p) (hpm : p ≤ m)
    (hb : ∀ n, p ≤ n → b n ≠ 0) (r : ℚ) :
    (r - ∑ n ∈ Finset.range m, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)).den.factorization p =
      (r - ∑ n ∈ Finset.range p, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)).den.factorization p := by
  set sm := r - ∑ n ∈ Finset.range m, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)
  set sp := r - ∑ n ∈ Finset.range p, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)
  have hsm : sm.den ≠ 0 := sm.pos.ne'
  have hsp : sp.den ≠ 0 := sp.pos.ne'
  have hiff : ∀ k : ℕ, k ≤ sm.den.factorization p ↔ k ≤ sp.den.factorization p := by
    intro k
    rw [← hp.pow_dvd_iff_le_factorization hsm, ← hp.pow_dvd_iff_le_factorization hsp]
    exact c3_tail_den_prime_pow_frozen_from_prime b B hB p m hp hBp hpm hb r k
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

lemma c3_prime_dvd_sub_unit_of_not_dvd (r : ℚ) (d p : ℕ)
    (hd : 0 < d) (hp : Nat.Prime p) (hpd : p ∣ d) (hpr : ¬ p ∣ r.den) :
    p ∣ (r - (1 : ℚ) / (d : ℚ)).den := by
  have hstep := c3_sub_unit_frac_gcd_dvd_sq r d hd
  have h1 : p ∣ (r - (1 : ℚ) / (d : ℚ)).den * (Nat.gcd r.den d) ^ 2 :=
    dvd_trans (dvd_mul_of_dvd_right hpd r.den) hstep
  have hcop_r : Nat.Coprime p r.den := hp.coprime_iff_not_dvd.mpr hpr
  have hcop_g : Nat.Coprime p (Nat.gcd r.den d) :=
    hcop_r.coprime_dvd_right (Nat.gcd_dvd_left r.den d)
  exact (hcop_g.pow_right 2).dvd_of_dvd_mul_right h1

lemma c3_prime_gt_of_dvd_factorial_add (n B p : ℕ) (b : ℤ)
    (hp : Nat.Prime p) (hBp : B < p) (hb_le : |b| ≤ (B : ℤ)) (hb_ne : b ≠ 0)
    (hdvd : p ∣ ((n.factorial : ℤ) + b).natAbs) :
    n < p := by
  by_contra h
  have hpn : p ≤ n := by omega
  have hpd_z : (p : ℤ) ∣ (n.factorial : ℤ) + b := Int.natCast_dvd.mpr hdvd
  have hpfac_z : (p : ℤ) ∣ (n.factorial : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hpn)
  have hpbn_z : (p : ℤ) ∣ b := by
    have : b = ((n.factorial : ℤ) + b) - (n.factorial : ℤ) := by ring
    rw [this]
    exact dvd_sub hpd_z hpfac_z
  have hpbn_n : p ∣ b.natAbs := Int.natCast_dvd.mp hpbn_z
  have hbn_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb_ne
  have hp_le : p ≤ b.natAbs := Nat.le_of_dvd hbn_pos hpbn_n
  have hbn_le_B : b.natAbs ≤ B := by
    have h1 : (b.natAbs : ℤ) ≤ (B : ℤ) := by
      simpa only [Int.natCast_natAbs] using hb_le
    exact_mod_cast h1
  omega

lemma c3_rat_den_ge_of_pos_le_inv (r : ℚ) (M : ℕ)
    (hpos : (0 : ℝ) < (r : ℝ)) (hle : (r : ℝ) ≤ (1 : ℝ) / (M : ℝ)) :
    M ≤ r.den := by
  by_cases hM : M = 0
  · subst hM; exact Nat.zero_le _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hr_pos_q : (0 : ℚ) < r := by exact_mod_cast hpos
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr_pos_q
  have hnum_ge : (1 : ℝ) ≤ (r.num : ℝ) := by exact_mod_cast hnum_pos
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  have h1 : (1 : ℝ) / (r.den : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by
    calc (1 : ℝ) / (r.den : ℝ) ≤ (r.num : ℝ) / (r.den : ℝ) := by
          exact div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
      _ = (r : ℝ) := hr_eq.symm
      _ ≤ (1 : ℝ) / (M : ℝ) := hle
  have h2 : (M : ℝ) ≤ (r.den : ℝ) := by
    rwa [one_div_le_one_div hden_pos hM_pos] at h1
  exact_mod_cast h2

lemma c3_rat_tail_den_lower_bound (b : ℕ → ℤ) (B : ℕ) (hB : ∀ n, |b n| ≤ (B : ℤ))
    (r : ℚ) (hr : (r : ℝ) = ∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)))
    (N : ℕ) (hN : 2 * B + 1 ≤ N) :
    N.factorial ≤
      4 * (r - ∑ n ∈ Finset.range N, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)).den := by
  set s : ℚ := r - ∑ n ∈ Finset.range N, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)
  have hs_real : (s : ℝ) =
      (∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) -
      ∑ n ∈ Finset.range N, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)) := by
    simp only [s, Rat.cast_sub, hr, Rat.cast_sum, Rat.cast_div, Rat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    rfl
  have hbounds := c1_partial_sum_error_bounds b B hB N hN
  rw [← hs_real] at hbounds
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hbounds.1
  have hs_pos_q : (0 : ℚ) < s := by exact_mod_cast hs_pos
  have hnum_pos : (0 : ℤ) < s.num := Rat.num_pos.mpr hs_pos_q
  have hnum_ge : (1 : ℝ) ≤ (s.num : ℝ) := by exact_mod_cast hnum_pos
  have hden_pos : (0 : ℝ) < (s.den : ℝ) := by exact_mod_cast s.pos
  have hs_eq : (s : ℝ) = (s.num : ℝ) / (s.den : ℝ) := Rat.cast_def s
  have h1 : (1 : ℝ) / (s.den : ℝ) ≤ (4 : ℝ) / (N.factorial : ℝ) := by
    calc (1 : ℝ) / (s.den : ℝ) ≤ (s.num : ℝ) / (s.den : ℝ) :=
          div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
      _ = (s : ℝ) := hs_eq.symm
      _ ≤ (4 : ℝ) / (N.factorial : ℝ) := hbounds.2
  have h2 : (N.factorial : ℝ) ≤ (4 : ℝ) * (s.den : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hden_pos) (le_of_lt hfac_pos))
    have hL : (1 : ℝ) / (s.den : ℝ) * ((s.den : ℝ) * (N.factorial : ℝ)) = (N.factorial : ℝ) := by
      field_simp
    have hR : (4 : ℝ) / (N.factorial : ℝ) * ((s.den : ℝ) * (N.factorial : ℝ)) =
        (4 : ℝ) * (s.den : ℝ) := by
      field_simp
    linarith
  exact_mod_cast h2

lemma c3_inv_factorial_add_eq_integral (n : ℕ) (b : ℤ)
    (hpos : (0 : ℤ) < (n.factorial : ℤ) + b) :
    (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b : ℝ)) =
      ∫ x in (0 : ℝ)..1, x ^ (((n.factorial : ℤ) + b).toNat - 1) := by
  set m := ((n.factorial : ℤ) + b).toNat - 1
  have hm_pos : 0 < ((n.factorial : ℤ) + b).toNat := by omega
  have hm_succ : m + 1 = ((n.factorial : ℤ) + b).toNat := by omega
  rw [integral_pow]
  rw [one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  have hcast : ((m : ℝ) + 1) = ((n.factorial : ℤ) : ℝ) + (b : ℝ) := by
    have h1 : ((m + 1 : ℕ) : ℤ) = (n.factorial : ℤ) + b := by
      rw [hm_succ, Int.toNat_of_nonneg (le_of_lt hpos)]
    have h2 : ((m + 1 : ℕ) : ℝ) = ((n.factorial : ℤ) : ℝ) + (b : ℝ) := by
      exact_mod_cast h1
    simpa only [Nat.cast_add, Nat.cast_one] using h2
  rw [hcast]

lemma c3_moment_integral_partial_sum (b : ℕ → ℤ) (N : ℕ)
    (hpos : ∀ n < N, (0 : ℤ) < (n.factorial : ℤ) + b n) :
    (∑ n ∈ Finset.range N, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) =
      ∫ x in (0 : ℝ)..1, ∑ n ∈ Finset.range N, x ^ (((n.factorial : ℤ) + b n).toNat - 1) := by
  have hint : ∀ n ∈ Finset.range N,
      IntervalIntegrable (fun x : ℝ => x ^ (((n.factorial : ℤ) + b n).toNat - 1))
        MeasureTheory.volume (0 : ℝ) 1 := by
    intro n _
    exact (continuous_pow (((n.factorial : ℤ) + b n).toNat - 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun n hn => ?_
  exact c3_inv_factorial_add_eq_integral n (b n) (hpos n (Finset.mem_range.mp hn))

lemma c3_toy_mid_band_sq_lt_factorial (N : ℕ) (hN : 5 ≤ N) :
    ((N / 2 + 1).factorial) ^ 2 < N.factorial := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h5 : N = 5
    · subst h5; norm_num [Nat.factorial]
    · by_cases h6 : N = 6
      · subst h6; norm_num [Nat.factorial]
      · have h7 : 7 ≤ N := by omega
        set k := N - 2
        have hk5 : 5 ≤ k := by omega
        have hkN : k < N := by omega
        have hNk : N = k + 2 := by omega
        have hih := ih k hkN hk5
        rw [hNk]
        have hdiv : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
        have hstep : ((k / 2 + 1) + 1).factorial ^ 2 =
            (k / 2 + 2) ^ 2 * (k / 2 + 1).factorial ^ 2 := by
          rw [Nat.factorial_succ, mul_pow]
        have hrhs : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
        rw [hdiv, hstep, hrhs]
        have hquad : (k / 2 + 2) ^ 2 < (k + 2) * (k + 1) := by
          have hm_le : k / 2 + 2 ≤ k := by omega
          have hsq : (k / 2 + 2) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hm_le 2
          nlinarith
        have hfac_pos : 0 < (k / 2 + 1).factorial ^ 2 := by positivity
        have h1 : (k / 2 + 2) ^ 2 * (k / 2 + 1).factorial ^ 2 <
            (k + 2) * (k + 1) * (k / 2 + 1).factorial ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hquad hfac_pos
        have h2 : (k + 2) * (k + 1) * (k / 2 + 1).factorial ^ 2 <
            (k + 2) * (k + 1) * k.factorial :=
          Nat.mul_lt_mul_of_pos_left hih (by positivity)
        exact lt_trans h1 h2

lemma c3_irrational_of_linear_forms (S : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ P Q : ℤ, 0 < |(Q : ℝ) * S - (P : ℝ)| ∧ |(Q : ℝ) * S - (P : ℝ)| < ε) :
    Irrational S := by
  intro ⟨r, hr⟩
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have hden_ne : (r.den : ℝ) ≠ 0 := hden_pos.ne'
  rcases h ((1 : ℝ) / (r.den : ℝ)) (by positivity) with ⟨P, Q, hpos, hlt⟩
  rw [← hr, Rat.cast_def] at hpos hlt
  have hmul_pos : 0 < |(Q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (P : ℝ)| * (r.den : ℝ) :=
    mul_pos hpos hden_pos
  have hmul_lt : |(Q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (P : ℝ)| * (r.den : ℝ) <
      (1 : ℝ) / (r.den : ℝ) * (r.den : ℝ) :=
    mul_lt_mul_of_pos_right hlt hden_pos
  have hrew : |(Q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (P : ℝ)| * (r.den : ℝ) =
      ((|Q * r.num - P * (r.den : ℤ)| : ℤ) : ℝ) := by
    have h1 : |(Q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (P : ℝ)| * (r.den : ℝ) =
        |((Q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (P : ℝ)) * (r.den : ℝ)| := by
      rw [abs_mul, abs_of_pos hden_pos]
    rw [h1, Int.cast_abs]
    congr 1
    push_cast
    field_simp
  have hone : (1 : ℝ) / (r.den : ℝ) * (r.den : ℝ) = 1 := by field_simp
  rw [hrew] at hmul_pos hmul_lt
  rw [hone] at hmul_lt
  set z : ℤ := Q * r.num - P * (r.den : ℤ)
  have hz_pos : (0 : ℤ) < |z| := by exact_mod_cast hmul_pos
  have hz_lt : |z| < (1 : ℤ) := by exact_mod_cast hmul_lt
  omega

lemma c4_toy_three_quarters_sq_ge_exp_factorial (N : ℕ) (hN : 12 ≤ N) :
    2 ^ (N - 12) * (N + 1) * N.factorial ≤ (((3 * N + 3) / 4).factorial) ^ 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h16 : N < 16
    · interval_cases N <;> norm_num [Nat.factorial]
    · push_neg at h16
      have hM : 12 ≤ N - 4 := by omega
      have hlt : N - 4 < N := by omega
      have hIH := ih (N - 4) hlt hM
      set M := N - 4 with hM_def
      have hN_eq : N = M + 4 := by omega
      rw [hN_eq] at *
      set K := (3 * M + 3) / 4 with hK_def
      have hK_step : (3 * (M + 4) + 3) / 4 = K + 3 := by omega
      rw [hK_step]
      have hK_ge : 9 ≤ K := by omega
      have h4K : 3 * M ≤ 4 * K := by omega
      have h1 : 2 * (M + 5) ≤ 3 * (K + 3) := by omega
      have h2 : 2 * (M + 4) ≤ 3 * (K + 2) := by omega
      have h3 : 2 * (M + 3) ≤ 3 * (K + 2) := by omega
      have h4 : 2 * (M + 2) ≤ 3 * (K + 1) := by omega
      have h81 : 81 ≤ (K + 3) * (K + 1) := by nlinarith
      have hstep : 16 * (M + 5) * (M + 4) * (M + 3) * (M + 2) ≤
          ((K + 3) * (K + 2) * (K + 1)) ^ 2 := by
        have hm12 : (2 * (M + 5)) * (2 * (M + 4)) ≤ (3 * (K + 3)) * (3 * (K + 2)) :=
          Nat.mul_le_mul h1 h2
        have hm34 : (2 * (M + 3)) * (2 * (M + 2)) ≤ (3 * (K + 2)) * (3 * (K + 1)) :=
          Nat.mul_le_mul h3 h4
        have hm1234 := Nat.mul_le_mul hm12 hm34
        have hstep1 : 16 * (M + 5) * (M + 4) * (M + 3) * (M + 2) ≤
            81 * ((K + 3) * (K + 1)) * (K + 2) ^ 2 := by
          linarith
        have hstep2 : 81 * ((K + 3) * (K + 1)) * (K + 2) ^ 2 ≤
            ((K + 3) * (K + 1)) * ((K + 3) * (K + 1)) * (K + 2) ^ 2 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h81)
        calc 16 * (M + 5) * (M + 4) * (M + 3) * (M + 2)
            ≤ 81 * ((K + 3) * (K + 1)) * (K + 2) ^ 2 := hstep1
          _ ≤ ((K + 3) * (K + 1)) * ((K + 3) * (K + 1)) * (K + 2) ^ 2 := hstep2
          _ = ((K + 3) * (K + 2) * (K + 1)) ^ 2 := by ring
      have hpow : 2 ^ (M + 4 - 12) = 16 * 2 ^ (M - 12) := by
        have : M + 4 - 12 = (M - 12) + 4 := by omega
        rw [this, pow_add]
        ring
      have hfacM : (M + 4).factorial = (M + 4) * (M + 3) * (M + 2) * (M + 1) * M.factorial := by
        simp only [Nat.factorial_succ]
        ring
      have hfacK : (K + 3).factorial = (K + 3) * (K + 2) * (K + 1) * K.factorial := by
        simp only [Nat.factorial_succ]
        ring
      calc 2 ^ (M + 4 - 12) * (M + 4 + 1) * (M + 4).factorial
          = (16 * (M + 5) * (M + 4) * (M + 3) * (M + 2)) * (2 ^ (M - 12) * (M + 1) * M.factorial) := by
            rw [hpow, hfacM]; ring
        _ ≤ ((K + 3) * (K + 2) * (K + 1)) ^ 2 * (K.factorial) ^ 2 :=
            Nat.mul_le_mul hstep hIH
        _ = ((K + 3).factorial) ^ 2 := by
            rw [hfacK]; ring

lemma c4_four_mul_le_factorial (N : ℕ) (hN : 5 ≤ N) :
    4 * N * (N + 1) ≤ N.factorial := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    have hquad : k + 2 ≤ k * (k + 1) := by nlinarith
    have h1 : 4 * (k + 1) * (k + 2) ≤ (k + 1) * (4 * k * (k + 1)) := by
      calc 4 * (k + 1) * (k + 2)
          ≤ 4 * (k + 1) * (k * (k + 1)) := Nat.mul_le_mul_left _ hquad
        _ = (k + 1) * (4 * k * (k + 1)) := by ring
    exact le_trans h1 (Nat.mul_le_mul_left (k + 1) ih)

lemma c5_rat_div_coprime_dvd (W d : ℕ) (a : ℤ) (q : ℚ)
    (hd : 0 < d) (hcop : Nat.Coprime W d) (hdvd : (W : ℤ) ∣ a)
    (hq : q = (a : ℚ) / (d : ℚ)) :
    Nat.Coprime W q.den ∧ (W : ℤ) ∣ q.num := by
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hqden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hrat : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (d : ℚ) := by
    rw [Rat.num_div_den, hq]
  have hmul_q : (q.num : ℚ) * (d : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    exact (div_eq_div_iff hqden_ne hd_ne).mp hrat
  have hmul_z : q.num * (d : ℤ) = a * (q.den : ℤ) := by
    exact_mod_cast hmul_q
  have hden_dvd : q.den ∣ d := by
    have h1 : q.den ∣ (a * (q.den : ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left q.den a.natAbs
    rw [← hmul_z, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact q.reduced.symm.dvd_of_dvd_mul_left h1
  refine ⟨hcop.coprime_dvd_right hden_dvd, ?_⟩
  have hW_mul : (W : ℤ) ∣ q.num * (d : ℤ) := by
    rw [hmul_z]
    exact dvd_mul_of_dvd_left hdvd (q.den : ℤ)
  have hcop_z : IsCoprime (W : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  exact hcop_z.dvd_of_dvd_mul_right hW_mul

lemma c5_rat_sum_coprime_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ) (W : ℕ)
    (hf : ∀ i ∈ s, Nat.Coprime W (f i).den ∧ (W : ℤ) ∣ (f i).num) :
    Nat.Coprime W (∑ i ∈ s, f i).den ∧ (W : ℤ) ∣ (∑ i ∈ s, f i).num := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Rat.den_zero, Rat.num_zero]
    exact ⟨Nat.coprime_one_right W, dvd_zero (W : ℤ)⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    set q1 : ℚ := f a
    set q2 : ℚ := ∑ i ∈ s, f i
    have hd : 0 < q1.den * q2.den := Nat.mul_pos q1.den_pos q2.den_pos
    have hcop : Nat.Coprime W (q1.den * q2.den) := hfa.1.mul_right hfs.1
    have hdvd : (W : ℤ) ∣ q1.num * (q2.den : ℤ) + q2.num * (q1.den : ℤ) :=
      dvd_add (dvd_mul_of_dvd_left hfa.2 _) (dvd_mul_of_dvd_left hfs.2 _)
    have hq : q1 + q2 = ((q1.num * (q2.den : ℤ) + q2.num * (q1.den : ℤ) : ℤ) : ℚ) /
        ((q1.den * q2.den : ℕ) : ℚ) := by
      have h1 : (q1.den : ℚ) ≠ 0 := by exact_mod_cast q1.den_nz
      have h2 : (q2.den : ℚ) ≠ 0 := by exact_mod_cast q2.den_nz
      calc
        q1 + q2 = (q1.num : ℚ) / (q1.den : ℚ) + (q2.num : ℚ) / (q2.den : ℚ) := by
          rw [Rat.num_div_den, Rat.num_div_den]
        _ = ((q1.num : ℚ) * (q2.den : ℚ) + (q1.den : ℚ) * (q2.num : ℚ)) /
            ((q1.den : ℚ) * (q2.den : ℚ)) := div_add_div _ _ h1 h2
        _ = ((q1.num * (q2.den : ℤ) + q2.num * (q1.den : ℤ) : ℤ) : ℚ) /
            ((q1.den * q2.den : ℕ) : ℚ) := by
          push_cast
          ring
    exact c5_rat_div_coprime_dvd W (q1.den * q2.den)
      (q1.num * (q2.den : ℤ) + q2.num * (q1.den : ℤ)) (q1 + q2) hd hcop hdvd hq

lemma c5_toy_padic_shift_const_one (N M : ℕ) (_hNM : N ≤ M) :
    let q : ℚ := ∑ n ∈ Finset.Ico N M, ((1 : ℚ) / ((n.factorial + 1 : ℕ) : ℚ) - 1)
    Nat.Coprime N.factorial q.den ∧ (N.factorial : ℤ) ∣ q.num := by
  intro q
  refine c5_rat_sum_coprime_dvd (Finset.Ico N M)
    (fun n => (1 : ℚ) / ((n.factorial + 1 : ℕ) : ℚ) - 1) N.factorial ?_
  intro n hn
  have hNn : N ≤ n := (Finset.mem_Ico.mp hn).1
  have hd : 0 < n.factorial + 1 := Nat.succ_pos _
  have hcop : Nat.Coprime N.factorial (n.factorial + 1) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpN hpn1
    have hp_le_N : p ≤ N := (hp.dvd_factorial).mp hpN
    have hp_dvd_nf : p ∣ n.factorial := hp.dvd_factorial.mpr (le_trans hp_le_N hNn)
    have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_right hp_dvd_nf).mp hpn1
    exact hp.not_dvd_one hp_dvd_one
  have hdvd : (N.factorial : ℤ) ∣ -(n.factorial : ℤ) :=
    dvd_neg.mpr (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial hNn))
  have hq : (1 : ℚ) / ((n.factorial + 1 : ℕ) : ℚ) - 1 =
      ((-(n.factorial : ℤ) : ℤ) : ℚ) / ((n.factorial + 1 : ℕ) : ℚ) := by
    have hne : ((n.factorial + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp [hne]
    ring
  exact c5_rat_div_coprime_dvd N.factorial (n.factorial + 1) (-(n.factorial : ℤ))
    ((1 : ℚ) / ((n.factorial + 1 : ℕ) : ℚ) - 1) hd hcop hdvd hq

lemma c5_general_padic_shift_partial_sum (b : ℕ → ℤ) (B N M W : ℕ)
    (_hNM : N ≤ M) (hW_dvd : W ∣ N.factorial)
    (hW_primes : ∀ p : ℕ, Nat.Prime p → p ∣ W → B < p)
    (hb_ne : ∀ n ∈ Finset.Ico N M, b n ≠ 0)
    (hb_le : ∀ n ∈ Finset.Ico N M, |b n| ≤ (B : ℤ))
    (hpos : ∀ n ∈ Finset.Ico N M, (0 : ℤ) < (n.factorial : ℤ) + b n) :
    let L : ℕ := (Finset.Icc 1 B).lcm id
    let q : ℚ := ∑ n ∈ Finset.Ico N M,
      ((L : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ) - (((L : ℤ) / b n : ℤ) : ℚ))
    Nat.Coprime W q.den ∧ (W : ℤ) ∣ q.num := by
  intro L q
  refine c5_rat_sum_coprime_dvd (Finset.Ico N M)
    (fun n => (L : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ) - (((L : ℤ) / b n : ℤ) : ℚ)) W ?_
  intro n hn
  have hNn : N ≤ n := (Finset.mem_Ico.mp hn).1
  have hbn_ne : b n ≠ 0 := hb_ne n hn
  have hbn_le : |b n| ≤ (B : ℤ) := hb_le n hn
  have hpos_n : (0 : ℤ) < (n.factorial : ℤ) + b n := hpos n hn
  set d : ℕ := ((n.factorial : ℤ) + b n).natAbs
  have hd_cast : (d : ℤ) = (n.factorial : ℤ) + b n := Int.natAbs_of_nonneg (le_of_lt hpos_n)
  have hd_pos : 0 < d := by omega
  have hbn_abs_pos : 1 ≤ (b n).natAbs := Int.natAbs_pos.mpr hbn_ne
  have hbn_abs_le : (b n).natAbs ≤ B := by
    have : ((b n).natAbs : ℤ) ≤ (B : ℤ) := by
      simpa [Int.natCast_natAbs] using hbn_le
    exact_mod_cast this
  have hbn_mem : (b n).natAbs ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hbn_abs_pos, hbn_abs_le⟩
  have hbn_dvd_L_nat : (b n).natAbs ∣ L := Finset.dvd_lcm hbn_mem
  have hbn_dvd_L : b n ∣ (L : ℤ) := Int.dvd_natCast.mpr hbn_dvd_L_nat
  have hc_mul : ((L : ℤ) / b n) * b n = (L : ℤ) := Int.ediv_mul_cancel hbn_dvd_L
  have hcop : Nat.Coprime W d := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpW hpd
    have hBp : B < p := hW_primes p hp hpW
    have hpN : p ∣ N.factorial := dvd_trans hpW hW_dvd
    have hp_le_n : p ≤ n := le_trans (hp.dvd_factorial.mp hpN) hNn
    have hlt : n < p := c3_prime_gt_of_dvd_factorial_add n B p (b n) hp hBp hbn_le hbn_ne hpd
    omega
  have hW_dvd_nf : W ∣ n.factorial := dvd_trans hW_dvd (Nat.factorial_dvd_factorial hNn)
  have hdvd : (W : ℤ) ∣ -(((L : ℤ) / b n) * (n.factorial : ℤ)) :=
    dvd_neg.mpr (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hW_dvd_nf) _)
  have hq : (L : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ) - (((L : ℤ) / b n : ℤ) : ℚ) =
      ((-(((L : ℤ) / b n) * (n.factorial : ℤ)) : ℤ) : ℚ) / (d : ℚ) := by
    have hd_q : (d : ℚ) = ((n.factorial : ℤ) + b n : ℤ) := by exact_mod_cast hd_cast
    have hne : ((n.factorial : ℚ) + (b n : ℚ)) ≠ 0 := by
      have hne0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      rw [hd_q] at hne0
      simpa using hne0
    have hc_mul_q : ((((L : ℤ) / b n : ℤ) : ℚ) * (b n : ℚ)) = (L : ℚ) := by
      exact_mod_cast hc_mul
    rw [hd_q]
    push_cast
    field_simp [hne]
    rw [← hc_mul_q]
    ring
  exact c5_rat_div_coprime_dvd W d (-(((L : ℤ) / b n) * (n.factorial : ℤ)))
    ((L : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ) - (((L : ℤ) / b n : ℤ) : ℚ))
    hd_pos hcop hdvd hq

lemma c5_exact_tail_den_step_bounds (b : ℕ → ℤ) (B : ℕ)
    (hB : ∀ n, |b n| ≤ (B : ℤ)) (r : ℚ)
    (hr : (r : ℝ) = ∑' n : ℕ, (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)))
    (m : ℕ) (hm : max (2 * B + 2) 5 ≤ m) :
    let r_m : ℚ := r - ∑ n ∈ Finset.range m, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)
    let r_succ : ℚ := r - ∑ n ∈ Finset.range (m + 1), (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)
    let d_m : ℕ := ((m.factorial : ℤ) + b m).natAbs
    let g_m : ℕ := Nat.gcd r_m.den d_m
    (r_succ.den * g_m ∣ r_m.den * d_m ∧ r_m.den * d_m ∣ r_succ.den * g_m ^ 2) ∧
    (0 < r_m.num * (d_m : ℤ) - (r_m.den : ℤ) ∧
     (r_m.den : ℤ) ≤ ((m + 2 : ℕ) : ℤ) * (r_m.num * (d_m : ℤ) - (r_m.den : ℤ))) := by
  intro r_m r_succ d_m g_m
  have hmB : 2 * B + 2 ≤ m := le_trans (le_max_left _ _) hm
  have hm5 : 5 ≤ m := le_trans (le_max_right _ _) hm
  have hfact_m : 4 * m * (m + 1) ≤ m.factorial := c4_four_mul_le_factorial m hm5
  have hB_lt_mf : B < m.factorial := by nlinarith
  have hterm_pos : ∀ n, m ≤ n → (0 : ℤ) < (n.factorial : ℤ) + b n := by
    intro n hn
    have hnf : m.factorial ≤ n.factorial :=
      Nat.le_of_dvd (Nat.factorial_pos n) (Nat.factorial_dvd_factorial hn)
    have hbn : -(B : ℤ) ≤ b n := (abs_le.mp (hB n)).1
    omega
  have hd_cast : (d_m : ℤ) = (m.factorial : ℤ) + b m :=
    Int.natAbs_of_nonneg (le_of_lt (hterm_pos m le_rfl))
  have hd_pos : 0 < d_m := by
    have := hterm_pos m le_rfl
    omega
  have hr_succ_eq : r_succ = r_m - (1 : ℚ) / (d_m : ℚ) := by
    have hd_q : (d_m : ℚ) = ((m.factorial : ℤ) + b m : ℤ) := by exact_mod_cast hd_cast
    rw [hd_q]
    dsimp only [r_m, r_succ]
    rw [Finset.sum_range_succ]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h1 : r_succ.den ∣ Nat.lcm r_m.den d_m := by
      rw [hr_succ_eq]
      exact c3_sub_unit_frac_den_dvd_lcm r_m d_m hd_pos
    have h2 : r_succ.den * g_m ∣ Nat.lcm r_m.den d_m * g_m := mul_dvd_mul_right h1 g_m
    have h3 : Nat.lcm r_m.den d_m * g_m = r_m.den * d_m := by
      rw [mul_comm]
      exact Nat.gcd_mul_lcm r_m.den d_m
    rwa [h3] at h2
  · rw [hr_succ_eq]
    exact c3_sub_unit_frac_gcd_dvd_sq r_m d_m hd_pos
  · have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) :=
      c1_summable_inv_factorial_add b B hB
    have hsplit := c1_tsum_split_range
      (fun n : ℕ => (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ))) hsumm (m + 1)
    have hr_succ_real : (r_succ : ℝ) =
        ∑' k : ℕ, (1 : ℝ) / ((((m + 1 + k).factorial : ℤ) : ℝ) + (b (m + 1 + k) : ℝ)) := by
      have hsum_cast : ((∑ n ∈ Finset.range (m + 1),
          (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ) : ℚ) : ℝ) =
          ∑ n ∈ Finset.range (m + 1), (1 : ℝ) / (((n.factorial : ℤ) : ℝ) + (b n : ℝ)) := by
        push_cast
        rfl
      dsimp only [r_succ]
      rw [Rat.cast_sub, hsum_cast, hr, hsplit]
      ring
    have htail_summ : Summable (fun k : ℕ =>
        (1 : ℝ) / ((((m + 1 + k).factorial : ℤ) : ℝ) + (b (m + 1 + k) : ℝ))) :=
      hsumm.comp_injective (add_right_injective (m + 1))
    have htail_nonneg : ∀ k : ℕ,
        0 ≤ (1 : ℝ) / ((((m + 1 + k).factorial : ℤ) : ℝ) + (b (m + 1 + k) : ℝ)) := by
      intro k
      have hp : (0 : ℝ) < (((m + 1 + k).factorial : ℤ) : ℝ) + (b (m + 1 + k) : ℝ) := by
        exact_mod_cast hterm_pos (m + 1 + k) (by omega)
      exact div_nonneg zero_le_one (le_of_lt hp)
    have hfirst_le : (1 : ℝ) / ((((m + 1).factorial : ℤ) : ℝ) + (b (m + 1) : ℝ)) ≤ (r_succ : ℝ) := by
      rw [hr_succ_real]
      simpa using htail_summ.le_tsum 0 (fun k _ => htail_nonneg k)
    have hden1_pos : (0 : ℝ) < (((m + 1).factorial : ℤ) : ℝ) + (b (m + 1) : ℝ) := by
      exact_mod_cast hterm_pos (m + 1) (by omega)
    have hden1_le : (((m + 1).factorial : ℤ) : ℝ) + (b (m + 1) : ℝ) ≤
        ((m + 1).factorial : ℝ) + (B : ℝ) := by
      have hbm1 : (b (m + 1) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (abs_le.mp (hB (m + 1))).2
      push_cast
      linarith
    have hinv_le : (1 : ℝ) / (((m + 1).factorial : ℝ) + (B : ℝ)) ≤ (r_succ : ℝ) :=
      le_trans (one_div_le_one_div_of_le hden1_pos hden1_le) hfirst_le
    have hdenB_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) + (B : ℝ) := by positivity
    have hr_succ_pos : (0 : ℝ) < (r_succ : ℝ) := lt_of_lt_of_le (one_div_pos.mpr hdenB_pos) hinv_le
    have hr_succ_frac : (r_succ : ℝ) =
        ((r_m.num * (d_m : ℤ) - (r_m.den : ℤ) : ℤ) : ℝ) / ((r_m.den : ℝ) * (d_m : ℝ)) := by
      have hrm_ne : (r_m.den : ℚ) ≠ 0 := by exact_mod_cast r_m.den_nz
      have hdm_ne : (d_m : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hq : r_succ = ((r_m.num * (d_m : ℤ) - (r_m.den : ℤ) : ℤ) : ℚ) /
          ((r_m.den * d_m : ℕ) : ℚ) := by
        rw [hr_succ_eq]
        conv_lhs => rw [← Rat.num_div_den r_m]
        rw [div_sub_div _ _ hrm_ne hdm_ne]
        push_cast
        ring
      rw [hq]
      push_cast
      rfl
    have hprod_pos : (0 : ℝ) < (r_m.den : ℝ) * (d_m : ℝ) := by
      have h1 : (0 : ℝ) < (r_m.den : ℝ) := by exact_mod_cast r_m.den_pos
      have h2 : (0 : ℝ) < (d_m : ℝ) := by exact_mod_cast hd_pos
      exact mul_pos h1 h2
    have hnum_pos_r : (0 : ℝ) < ((r_m.num * (d_m : ℤ) - (r_m.den : ℤ) : ℤ) : ℝ) := by
      rw [hr_succ_frac] at hr_succ_pos
      exact (div_pos_iff_of_pos_right hprod_pos).mp hr_succ_pos
    have hnum_pos : 0 < r_m.num * (d_m : ℤ) - (r_m.den : ℤ) := by exact_mod_cast hnum_pos_r
    refine ⟨hnum_pos, ?_⟩
    have hstep_nat : (m + 1).factorial + B ≤ (m + 2) * d_m := by
      have hbm : -(B : ℤ) ≤ b m := (abs_le.mp (hB m)).1
      have hdm_ge : (m.factorial : ℤ) - (B : ℤ) ≤ (d_m : ℤ) := by omega
      have hfact_succ : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      have hB_mul : (m + 3) * B ≤ m.factorial := by nlinarith
      have hstep_z : (((m + 1).factorial + B : ℕ) : ℤ) ≤ ((m + 2 : ℕ) : ℤ) * (d_m : ℤ) := by
        have h1 : (((m + 1).factorial : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (m.factorial : ℤ) := by
          exact_mod_cast hfact_succ
        have h2 : (((m + 3 : ℕ) : ℤ) * (B : ℤ)) ≤ (m.factorial : ℤ) := by
          exact_mod_cast hB_mul
        push_cast at h1 h2 ⊢
        nlinarith
      exact_mod_cast hstep_z
    have hstep_r : ((m + 1).factorial : ℝ) + (B : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * (d_m : ℝ) := by
      exact_mod_cast hstep_nat
    have hinv2 : (1 : ℝ) / (((m + 2 : ℕ) : ℝ) * (d_m : ℝ)) ≤ (r_succ : ℝ) :=
      le_trans (one_div_le_one_div_of_le hdenB_pos hstep_r) hinv_le
    rw [hr_succ_frac] at hinv2
    have hm2d_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * (d_m : ℝ) := by positivity
    have hcross := (div_le_div_iff₀ hm2d_pos hprod_pos).mp hinv2
    have hdm_r_pos : (0 : ℝ) < (d_m : ℝ) := by exact_mod_cast hd_pos
    have hineq_r : (r_m.den : ℝ) ≤
        ((m + 2 : ℕ) : ℝ) * ((r_m.num * (d_m : ℤ) - (r_m.den : ℤ) : ℤ) : ℝ) := by
      nlinarith
    exact_mod_cast hineq_r

lemma c5_tail_num_prime_val_bound (b : ℕ → ℤ) (B p m : ℕ)
    (_hB : ∀ n, |b n| ≤ (B : ℤ)) (hp : Nat.Prime p) (_hBp : B < p)
    (_hpm : p ≤ m) (_hb : ∀ n, p ≤ n → b n ≠ 0) (r : ℚ)
    (hpos : ∀ n, (0 : ℤ) < (n.factorial : ℤ) + b n) :
    let r_m : ℚ := r - ∑ n ∈ Finset.range m, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)
    let r_succ : ℚ := r - ∑ n ∈ Finset.range (m + 1), (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)
    ¬ ((p : ℤ) ∣ r_m.num ∧ (p : ℤ) ∣ r_succ.num) := by
  intro r_m r_succ ⟨hpm_num, hps_num⟩
  have hpm_abs : p ∣ r_m.num.natAbs := Int.natCast_dvd.mp hpm_num
  have hps_abs : p ∣ r_succ.num.natAbs := Int.natCast_dvd.mp hps_num
  have hnot_m : ¬ p ∣ r_m.den := by
    intro h
    exact hp.not_dvd_one (r_m.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpm_abs h)
  have hnot_s : ¬ p ∣ r_succ.den := by
    intro h
    exact hp.not_dvd_one (r_succ.reduced.gcd_eq_one ▸ Nat.dvd_gcd hps_abs h)
  set d_m : ℕ := ((m.factorial : ℤ) + b m).natAbs
  have hd_cast : (d_m : ℤ) = (m.factorial : ℤ) + b m := Int.natAbs_of_nonneg (le_of_lt (hpos m))
  have hd_pos : 0 < d_m := by
    have := hpos m
    omega
  have hdiff : r_m - r_succ = (1 : ℚ) / (d_m : ℚ) := by
    have hd_q : (d_m : ℚ) = ((m.factorial : ℤ) + b m : ℤ) := by exact_mod_cast hd_cast
    rw [hd_q]
    dsimp only [r_m, r_succ]
    rw [Finset.sum_range_succ]
    ring
  have hdm_ne : (d_m : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hrm_ne : (r_m.den : ℚ) ≠ 0 := by exact_mod_cast r_m.den_nz
  have hrs_ne : (r_succ.den : ℚ) ≠ 0 := by exact_mod_cast r_succ.den_nz
  have hrat : ((r_m.num : ℚ) / (r_m.den : ℚ)) - ((r_succ.num : ℚ) / (r_succ.den : ℚ)) =
      (1 : ℚ) / (d_m : ℚ) := by
    rw [Rat.num_div_den, Rat.num_div_den, hdiff]
  have hmul_q : ((r_m.num : ℚ) * (r_succ.den : ℚ) - (r_succ.num : ℚ) * (r_m.den : ℚ)) * (d_m : ℚ) =
      (r_m.den : ℚ) * (r_succ.den : ℚ) := by
    field_simp [hrm_ne, hrs_ne, hdm_ne] at hrat
    linarith
  have hmul_z : (r_m.num * (r_succ.den : ℤ) - r_succ.num * (r_m.den : ℤ)) * (d_m : ℤ) =
      (r_m.den : ℤ) * (r_succ.den : ℤ) := by
    exact_mod_cast hmul_q
  have hp_dvd_lhs : (p : ℤ) ∣ (r_m.num * (r_succ.den : ℤ) - r_succ.num * (r_m.den : ℤ)) * (d_m : ℤ) :=
    dvd_mul_of_dvd_left (dvd_sub (dvd_mul_of_dvd_left hpm_num _) (dvd_mul_of_dvd_left hps_num _)) _
  rw [hmul_z] at hp_dvd_lhs
  have hp_dvd_nat : p ∣ r_m.den * r_succ.den := by
    exact_mod_cast hp_dvd_lhs
  rcases hp.dvd_mul.mp hp_dvd_nat with hm_d | hs_d
  · exact hnot_m hm_d
  · exact hnot_s hs_d
