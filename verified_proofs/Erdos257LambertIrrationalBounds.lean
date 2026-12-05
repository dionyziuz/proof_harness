import Mathlib

/-!
# Erdős Problem #257 — Generalized Lambert Series `∑_{n ∈ A} 1/(2^n - 1)`: Divisor-Count Tail Calculus & Rational Shift-Cancellation Bounds

Standalone Mathlib-only formalization of **63 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #257 (Erdős, 1948 / 1980)**:

> Let $A \subseteq \mathbb{N}$ be an infinite set. Is $\sum_{n \in A} \frac{1}{2^n - 1}$ irrational?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Generalized Lambert-Series & Divisor-Count Foundation (`c1_summable_lambert_nat`,
   `c2_lambert_geom_eq`, `c2_summable_divTerm_prod`, `c3_divCount_le`, `c3_tsum_nat_div_pow_two`):**
   Summability, geometric-series expansion, and positive-set reduction (`c2_target_of_pos_sets`).
2. **Shift-Cancellation & Divisibility Tail Calculus (`c2_two_pow_mul_tsum_divCount`,
   `c2_divTail_split_dvd`, `c2_divTail_diff_ne_int_of_isolated`, `c4_divTail_mul_dvd`,
   `c4_exists_pow_sub_one_dvd`, `c5_divTail_add_mul_dvd`, `c5_divTail_sub_int_of_rat`,
   `c5_divTail_R_sub_int_of_rat`, `c5_sum_j_dvd_gcd_le`):**
   Exact integer-shift cancellation criteria for rationality of generalized Lambert tails,
   modular inverse existence, and gcd-sum / divisor-power bounds (`c3_divisors_card_pow_le`).
-/

namespace Erdos257

def Target : Prop :=
  ∀ (A : Set ℕ), A.Infinite → Irrational (∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1))

end Erdos257

set_option linter.unusedVariables false

lemma c1_two_pow_sub_one_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
  linarith

lemma c1_two_pow_sub_one_ge {n : ℕ} (hn : 0 < n) : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n - 1 := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

lemma c1_lambert_term_le {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / ((2 : ℝ) ^ n - 1) ≤ 2 * ((1 / 2 : ℝ) ^ n) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := c1_two_pow_sub_one_pos hn
  have hge : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n - 1 := c1_two_pow_sub_one_ge hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have h1 : (1 : ℝ) / ((2 : ℝ) ^ n - 1) ≤ (1 : ℝ) / (2 : ℝ) ^ (n - 1) :=
    one_div_le_one_div_of_le hpow hge
  have h2 : (1 : ℝ) / (2 : ℝ) ^ (n - 1) = 2 * ((1 / 2 : ℝ) ^ n) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, one_div, inv_pow, pow_succ]
      ring
  linarith

lemma c1_summable_lambert_nat :
    Summable (fun n : ℕ => if 0 < n then (1 : ℝ) / ((2 : ℝ) ^ n - 1) else 0) := by
  have hdom : Summable (fun n : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_two).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
  · split_ifs with h
    · exact div_nonneg (by norm_num) (le_of_lt (c1_two_pow_sub_one_pos h))
    · exact le_rfl
  · split_ifs with h
    · exact c1_lambert_term_le h
    · positivity

noncomputable def c1_lambertTerm (n : ℕ) : ℝ :=
  if 0 < n then (1 : ℝ) / ((2 : ℝ) ^ n - 1) else 0

lemma c1_summable_lambert_indicator (A : Set ℕ) :
    Summable (A.indicator c1_lambertTerm) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) c1_summable_lambert_nat
  · by_cases hA : n ∈ A
    · simp only [Set.indicator_of_mem hA, c1_lambertTerm]
      split_ifs with h0
      · exact div_nonneg (by norm_num) (le_of_lt (c1_two_pow_sub_one_pos h0))
      · exact le_rfl
    · simp only [Set.indicator_of_notMem hA, le_rfl]
  · by_cases hA : n ∈ A
    · simp only [Set.indicator_of_mem hA, c1_lambertTerm, le_rfl]
    · simp only [Set.indicator_of_notMem hA]
      split_ifs with h0
      · exact div_nonneg (by norm_num) (le_of_lt (c1_two_pow_sub_one_pos h0))
      · exact le_rfl

lemma c1_tsum_subtype_eq_indicator (A : Set ℕ) :
    (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) =
      ∑' n : ℕ, A.indicator c1_lambertTerm n := by
  rw [tsum_subtype A (fun n : ℕ => (1 : ℝ) / ((2 : ℝ) ^ n - 1))]
  congr 1
  ext n
  by_cases hA : n ∈ A
  · simp only [Set.indicator_of_mem hA, c1_lambertTerm]
    by_cases h0 : 0 < n
    · simp only [h0, ↓reduceIte]
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
  · simp only [Set.indicator_of_notMem hA]

lemma c1_irrational_of_approx_int {x : ℝ}
    (h : ∀ b : ℕ, 0 < b → ∃ (D : ℕ) (m : ℤ), 0 < |(D : ℝ) * x - m| ∧ |(D : ℝ) * x - m| < 1 / (b : ℝ)) :
    Irrational x := by
  rw [irrational_iff_ne_rational]
  intro a b hb hxeq
  have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  obtain ⟨D, m, hpos, hlt⟩ := h b.natAbs hb_pos
  have hb_cast : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hb_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  set k : ℤ := (D : ℤ) * a - b * m
  have hprod : (b : ℝ) * ((D : ℝ) * x - m) = (k : ℝ) := by
    rw [hxeq]
    simp only [k]
    push_cast
    field_simp [hb_ne]
  have habs_eq : |(k : ℝ)| = |(b : ℝ)| * |(D : ℝ) * x - m| := by
    rw [← abs_mul, hprod]
  have habs_pos : (0 : ℝ) < |(k : ℝ)| := by
    rw [habs_eq]
    exact mul_pos (abs_pos.mpr hb_ne) hpos
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at habs_pos
    exact lt_irrefl 0 habs_pos
  have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hlt1 : |(k : ℝ)| < 1 := by
    rw [habs_eq, ← hb_cast]
    have hb_rpos : (0 : ℝ) < (b.natAbs : ℝ) := Nat.cast_pos.mpr hb_pos
    calc (b.natAbs : ℝ) * |(D : ℝ) * x - m|
        < (b.natAbs : ℝ) * (1 / (b.natAbs : ℝ)) := mul_lt_mul_of_pos_left hlt hb_rpos
      _ = 1 := by field_simp
  linarith

lemma c1_irrational_of_pos_approx_int {x : ℝ}
    (h : ∀ b : ℕ, 0 < b → ∃ (D : ℕ) (m : ℤ), 0 < (D : ℝ) * x - m ∧ (D : ℝ) * x - m < 1 / (b : ℝ)) :
    Irrational x := by
  refine c1_irrational_of_approx_int (fun b hb => ?_)
  obtain ⟨D, m, hpos, hlt⟩ := h b hb
  refine ⟨D, m, ?_, ?_⟩
  · rwa [abs_of_pos hpos]
  · rwa [abs_of_pos hpos]

lemma c2_tsum_erase_zero (A : Set ℕ) :
    (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) =
      ∑' (n : ↑(A \ {0})), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1) := by
  rw [c1_tsum_subtype_eq_indicator A, c1_tsum_subtype_eq_indicator (A \ {0})]
  congr 1
  ext n
  by_cases h0 : 0 < n
  · have hne : n ≠ 0 := Nat.ne_of_gt h0
    by_cases hA : n ∈ A
    · have hAs : n ∈ A \ {0} := ⟨hA, by simp [hne]⟩
      simp only [Set.indicator_of_mem hA, Set.indicator_of_mem hAs]
    · have hAs : n ∉ A \ {0} := fun h => hA h.1
      simp only [Set.indicator_of_notMem hA, Set.indicator_of_notMem hAs]
  · have hn0 : n = 0 := by omega
    subst hn0
    have hAs : (0 : ℕ) ∉ A \ {0} := fun h => h.2 (Set.mem_singleton 0)
    simp only [Set.indicator_of_notMem hAs]
    by_cases hA : (0 : ℕ) ∈ A
    · simp [Set.indicator_of_mem hA, c1_lambertTerm]
    · simp [Set.indicator_of_notMem hA]

lemma c2_target_of_pos_sets
    (h_pos : ∀ (A : Set ℕ), A.Infinite → (∀ n ∈ A, 0 < n) →
      Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1))) :
    True ↔ ∀ (A : Set ℕ), A.Infinite →
      Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  constructor
  · intro _ A hA
    rw [c2_tsum_erase_zero A]
    refine h_pos (A \ {0}) (hA.sdiff (Set.finite_singleton 0)) ?_
    intro n hn
    exact Nat.pos_of_ne_zero (by simpa [Set.mem_sdiff] using hn.2)
  · intro _
    trivial

noncomputable def c3_divCount (A : Set ℕ) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 m).filter (fun d => d ∈ A ∧ d ∣ m)).card

lemma c3_divCount_le (A : Set ℕ) (m : ℕ) : c3_divCount A m ≤ m := by
  classical
  unfold c3_divCount
  calc ((Finset.Icc 1 m).filter (fun d => d ∈ A ∧ d ∣ m)).card
      ≤ (Finset.Icc 1 m).card := Finset.card_filter_le _ _
    _ = m := by simp

lemma c3_divCount_zero (A : Set ℕ) : c3_divCount A 0 = 0 := by
  classical
  unfold c3_divCount
  simp

lemma c3_divCount_pos_of_mem (A : Set ℕ) {n : ℕ} (hn : n ∈ A) (hpos : 0 < n) :
    0 < c3_divCount A n := by
  classical
  unfold c3_divCount
  rw [Finset.card_pos]
  refine ⟨n, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, le_rfl⟩, hn, dvd_refl n⟩

lemma c2_nat_le_pow_two_half (m : ℕ) : (m : ℝ) / (2 : ℝ) ^ m ≤ 4 * ((3 / 4 : ℝ) ^ m) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpow]
  have hr : (4 : ℝ) * ((3 / 4 : ℝ) ^ m) * (2 : ℝ) ^ m = 4 * ((3 / 2 : ℝ) ^ m) := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [hr]
  clear hpow hr
  induction m with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2 : (4 : ℝ) * ((3 / 2 : ℝ) ^ k * (3 / 2 : ℝ)) =
        4 * (3 / 2 : ℝ) ^ k + 2 * (3 / 2 : ℝ) ^ k := by ring
    linarith

lemma c2_summable_nat_div_pow_two :
    Summable (fun m : ℕ => (m : ℝ) / (2 : ℝ) ^ m) := by
  have hgeom : Summable (fun m : ℕ => (4 : ℝ) * ((3 / 4 : ℝ) ^ m)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun m => by positivity) c2_nat_le_pow_two_half hgeom

lemma c3_summable_divCount (A : Set ℕ) :
    Summable (fun m : ℕ => (c3_divCount A m : ℝ) / (2 : ℝ) ^ m) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) c2_summable_nat_div_pow_two
  exact div_le_div_of_nonneg_right (by exact_mod_cast c3_divCount_le A m) (by positivity)

lemma c3_tsum_nat_div_pow_two : (∑' k : ℕ, (k : ℝ) / (2 : ℝ) ^ k) = 2 := by
  have hs : Summable (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k) := c2_summable_nat_div_pow_two
  have h1 := hs.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_div, zero_add] at h1
  have h2 : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
      fun k : ℕ => (1 / 2 : ℝ) * ((k : ℝ) / (2 : ℝ) ^ k) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    ext k
    push_cast
    rw [pow_succ, one_div, inv_pow]
    ring
  rw [h2] at h1
  have hs1 : Summable (fun k : ℕ => (1 / 2 : ℝ) * ((k : ℝ) / (2 : ℝ) ^ k)) := hs.mul_left (1 / 2)
  have hs2 : Summable (fun k : ℕ => (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k)) :=
    summable_geometric_two.mul_left (1 / 2)
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, tsum_geometric_two] at h1
  linarith

lemma c3_tsum_shifted_nat_div_pow_two (M L : ℕ) :
    (∑' k : ℕ, ((M + L + 1 + k : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1 + k)) =
      ((M + L + 2 : ℕ) : ℝ) / (2 : ℝ) ^ L := by
  have hrew : (fun k : ℕ => ((M + L + 1 + k : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1 + k)) =
      fun k : ℕ => (((M + L + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1)) * ((1 / 2 : ℝ) ^ k) +
        (1 / (2 : ℝ) ^ (L + 1)) * ((k : ℝ) / (2 : ℝ) ^ k) := by
    ext k
    push_cast
    rw [pow_add, one_div, inv_pow]
    ring
  rw [hrew]
  have hs1 : Summable (fun k : ℕ => (((M + L + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1)) * ((1 / 2 : ℝ) ^ k)) :=
    summable_geometric_two.mul_left _
  have hs2 : Summable (fun k : ℕ => (1 / (2 : ℝ) ^ (L + 1)) * ((k : ℝ) / (2 : ℝ) ^ k)) :=
    c2_summable_nat_div_pow_two.mul_left _
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, tsum_geometric_two, c3_tsum_nat_div_pow_two]
  push_cast
  rw [pow_succ]
  ring

noncomputable def c4_divTerm (A : Set ℕ) (m n : ℕ) : ℝ := by
  classical
  exact if n ∈ A ∧ 0 < n ∧ 0 < m ∧ n ∣ m then (1 : ℝ) / (2 : ℝ) ^ m else 0

lemma c4_divTerm_nonneg (A : Set ℕ) (m n : ℕ) : 0 ≤ c4_divTerm A m n := by
  classical
  unfold c4_divTerm
  split_ifs
  · positivity
  · exact le_rfl

lemma c4_tsum_divTerm_over_n (A : Set ℕ) (m : ℕ) :
    (∑' n : ℕ, c4_divTerm A m n) = (c3_divCount A m : ℝ) / (2 : ℝ) ^ m := by
  classical
  by_cases hm : m = 0
  · subst hm
    simp [c4_divTerm, c3_divCount_zero]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hsupp : ∀ n ∉ Finset.Icc 1 m, c4_divTerm A m n = 0 := by
      intro n hn
      unfold c4_divTerm
      split_ifs with h
      · exfalso
        apply hn
        rw [Finset.mem_Icc]
        exact ⟨by omega, Nat.le_of_dvd hm_pos h.2.2.2⟩
      · rfl
    rw [tsum_eq_sum hsupp]
    unfold c4_divTerm c3_divCount
    have hsum : (∑ n ∈ Finset.Icc 1 m,
        if n ∈ A ∧ 0 < n ∧ 0 < m ∧ n ∣ m then (1 : ℝ) / (2 : ℝ) ^ m else 0) =
      ∑ n ∈ (Finset.Icc 1 m).filter (fun d => d ∈ A ∧ d ∣ m), (1 : ℝ) / (2 : ℝ) ^ m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : 0 < n := by
        rw [Finset.mem_Icc] at hn
        omega
      by_cases hA : n ∈ A <;> by_cases hd : n ∣ m <;> simp [hA, hd, hn1, hm_pos]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div]

lemma c4_summable_divTerm_over_n (A : Set ℕ) (m : ℕ) :
    Summable (fun n : ℕ => c4_divTerm A m n) := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.Icc 1 m) (fun n hn => ?_)
  unfold c4_divTerm
  split_ifs with h
  · exfalso
    apply hn
    rw [Finset.mem_Icc]
    exact ⟨by omega, Nat.le_of_dvd h.2.2.1 h.2.2.2⟩
  · rfl

lemma c5_tsum_le_tsum {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) (h : ∀ k, f k ≤ g k) :
    (∑' k : ℕ, f k) ≤ ∑' k : ℕ, g k := by
  have hnonneg : 0 ≤ ∑' k : ℕ, (g k - f k) := tsum_nonneg (fun k => sub_nonneg.mpr (h k))
  rw [hg.tsum_sub hf] at hnonneg
  linarith

lemma c5_summable_divCount_shift (A : Set ℕ) (N : ℕ) :
    Summable (fun k : ℕ => (c3_divCount A (N + k) : ℝ) / (2 : ℝ) ^ (N + k)) := by
  have hdom : Summable (fun k : ℕ => ((N + k : ℕ) : ℝ) / (2 : ℝ) ^ (N + k)) := by
    have hrew : (fun k : ℕ => ((N + k : ℕ) : ℝ) / (2 : ℝ) ^ (N + k)) =
        fun k : ℕ => ((N : ℝ) / (2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k) +
          (1 / (2 : ℝ) ^ N) * ((k : ℝ) / (2 : ℝ) ^ k) := by
      ext k
      push_cast
      rw [pow_add, one_div, inv_pow]
      ring
    rw [hrew]
    exact (summable_geometric_two.mul_left _).add (c2_summable_nat_div_pow_two.mul_left _)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
  exact div_le_div_of_nonneg_right (by exact_mod_cast c3_divCount_le A (N + k)) (by positivity)

lemma c5_tsum_divCount_split (A : Set ℕ) (N : ℕ) :
    (∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m) =
      (∑ i ∈ Finset.range N, (c3_divCount A i : ℝ) / (2 : ℝ) ^ i) +
        ∑' k : ℕ, (c3_divCount A (N + k) : ℝ) / (2 : ℝ) ^ (N + k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep := (c5_summable_divCount_shift A n).tsum_eq_zero_add
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [hstep]
    simp only [add_zero]
    congr 1
    congr 1
    ext k
    have heq : n + (k + 1) = n + 1 + k := by omega
    rw [heq]

lemma c5_summable_shifted_nat_div_pow_two (M L : ℕ) :
    Summable (fun k : ℕ => ((M + L + 1 + k : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1 + k)) := by
  have hrew : (fun k : ℕ => ((M + L + 1 + k : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1 + k)) =
      fun k : ℕ => (((M + L + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1)) * ((1 / 2 : ℝ) ^ k) +
        (1 / (2 : ℝ) ^ (L + 1)) * ((k : ℝ) / (2 : ℝ) ^ k) := by
    ext k
    push_cast
    rw [pow_add, one_div, inv_pow]
    ring
  rw [hrew]
  exact (summable_geometric_two.mul_left _).add (c2_summable_nat_div_pow_two.mul_left _)

lemma c5_summable_divCount_tail (A : Set ℕ) (M L : ℕ) :
    Summable (fun k : ℕ => (c3_divCount A (M + L + 1 + k) : ℝ) / (2 : ℝ) ^ (L + 1 + k)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (c5_summable_shifted_nat_div_pow_two M L)
  exact div_le_div_of_nonneg_right (by exact_mod_cast c3_divCount_le A (M + L + 1 + k)) (by positivity)

noncomputable def c2_divCount (A : Set ℕ) (m : ℕ) : ℕ :=
  letI := Classical.decPred (· ∈ A)
  ((Finset.Icc 1 m).filter (fun d => d ∈ A ∧ d ∣ m)).card

lemma c2_divCount_zero (A : Set ℕ) : c2_divCount A 0 = 0 := by
  unfold c2_divCount
  simp

lemma c2_lambert_geom_eq (n : ℕ) (hn : 0 < n) :
    (1 : ℝ) / ((2 : ℝ) ^ n - 1) = ∑' k : ℕ, ((1 : ℝ) / (2 : ℝ) ^ n) ^ (k + 1) := by
  have h2n : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by linarith
  have hr_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ n := by positivity
  have hr_lt : (1 : ℝ) / (2 : ℝ) ^ n < 1 := by
    rw [div_lt_one h2n_pos]
    exact h2n
  have hgeom := tsum_geometric_of_lt_one hr_nonneg hr_lt
  have hshift : (∑' k : ℕ, ((1 : ℝ) / (2 : ℝ) ^ n) ^ (k + 1)) =
      ((1 : ℝ) / (2 : ℝ) ^ n) * ∑' k : ℕ, ((1 : ℝ) / (2 : ℝ) ^ n) ^ k := by
    rw [← tsum_mul_left]
    congr 1
    ext k
    ring
  rw [hshift, hgeom]
  have hsub : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  have h1sub : 1 - (1 : ℝ) / (2 : ℝ) ^ n ≠ 0 := by linarith
  field_simp

lemma c2_summable_divTerm_prod (A : Set ℕ) :
    Summable (Function.uncurry (c4_divTerm A)) := by
  change Summable (fun p : ℕ × ℕ => c4_divTerm A p.1 p.2)
  rw [summable_prod_of_nonneg (fun p => c4_divTerm_nonneg A p.1 p.2)]
  refine ⟨fun m => c4_summable_divTerm_over_n A m, ?_⟩
  have hfun : (fun m : ℕ => ∑' n : ℕ, c4_divTerm A m n) =
      fun m : ℕ => (c3_divCount A m : ℝ) / (2 : ℝ) ^ m := by
    ext m
    exact c4_tsum_divTerm_over_n A m
  rw [hfun]
  exact c3_summable_divCount A

lemma c2_exists_pow_two_mul_odd (d : ℕ) (hd : 0 < d) :
    ∃ u q0 : ℕ, 0 < q0 ∧ Odd q0 ∧ d = 2 ^ u * q0 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h2 : 2 ∣ d
    · rcases h2 with ⟨d', rfl⟩
      have hd'_pos : 0 < d' := by omega
      have hd'_lt : d' < 2 * d' := by omega
      rcases ih d' hd'_lt hd'_pos with ⟨u, q0, hq0, hodd, heq⟩
      refine ⟨u + 1, q0, hq0, hodd, ?_⟩
      rw [heq, pow_succ']
      ring
    · refine ⟨0, d, hd, ?_, by simp⟩
      rw [Nat.odd_iff]
      omega

lemma c2_pow_sub_one_dvd (t Δ : ℕ) (h : t ∣ Δ) : 2 ^ t - 1 ∣ 2 ^ Δ - 1 := by
  rcases h with ⟨r, rfl⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ (t * r) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
    have h12 : 1 ≤ 2 ^ (t * r) * 2 ^ t := Nat.mul_pos h1 h2
    have hsplit : 2 ^ (t * (r + 1)) - 1 =
        (2 ^ (t * r) - 1) * 2 ^ t + (2 ^ t - 1) := by
      rw [Nat.mul_add, mul_one, pow_add]
      zify [h1, h2, h12]
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

noncomputable def c2_divTail (A : Set ℕ) (M : ℕ) : ℝ :=
  ∑' j : ℕ, (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)

lemma c2_summable_divTail (A : Set ℕ) (M : ℕ) :
    Summable (fun j : ℕ => (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) := by
  have h := c5_summable_divCount_tail A M 0
  have heq : (fun j : ℕ => (c3_divCount A (M + 0 + 1 + j) : ℝ) / (2 : ℝ) ^ (0 + 1 + j)) =
      (fun j : ℕ => (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) := by
    ext j
    have h1 : M + 0 + 1 + j = M + 1 + j := by omega
    have h2 : 0 + 1 + j = j + 1 := by omega
    rw [h1, h2]
  rw [← heq]
  exact h

lemma c2_divTail_nonneg (A : Set ℕ) (M : ℕ) : 0 ≤ c2_divTail A M := by
  unfold c2_divTail
  exact tsum_nonneg (fun j => by positivity)

lemma c2_two_pow_mul_tsum_divCount (A : Set ℕ) (M : ℕ) :
    (2 : ℝ) ^ M * (∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m) =
      ((∑ i ∈ Finset.range (M + 1), c3_divCount A i * 2 ^ (M - i) : ℕ) : ℝ) +
        c2_divTail A M := by
  rw [c5_tsum_divCount_split A (M + 1), mul_add]
  congr 1
  · rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ i * (2 : ℝ) ^ (M - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
    rw [hpow]
    field_simp
  · unfold c2_divTail
    rw [← tsum_mul_left]
    congr 1
    ext j
    have hpow : (2 : ℝ) ^ (M + 1 + j) = (2 : ℝ) ^ M * (2 : ℝ) ^ (j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
    have h2j : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    rw [hpow]
    field_simp

lemma c2_divCount_split_dvd (A : Set ℕ) (Δ m : ℕ) :
    c3_divCount A m = c3_divCount {a ∈ A | a ∣ Δ} m + c3_divCount {a ∈ A | ¬ (a ∣ Δ)} m := by
  classical
  unfold c3_divCount
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 m).filter (fun d => d ∈ A ∧ d ∣ m)) (p := fun d => d ∣ Δ)
  rw [← h]
  congr 1
  · congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    tauto
  · congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    tauto

lemma c2_divCount_dvd_shift (A : Set ℕ) (Δ m : ℕ) (hm : 0 < m) :
    c3_divCount {a ∈ A | a ∣ Δ} (m + Δ) = c3_divCount {a ∈ A | a ∣ Δ} m := by
  classical
  unfold c3_divCount
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hd1, _⟩, ⟨hdA, hdΔ⟩, hdmΔ⟩
    have hdm : d ∣ m := (Nat.dvd_add_left hdΔ).mp hdmΔ
    exact ⟨⟨hd1, Nat.le_of_dvd hm hdm⟩, ⟨hdA, hdΔ⟩, hdm⟩
  · rintro ⟨⟨hd1, hdm_le⟩, ⟨hdA, hdΔ⟩, hdm⟩
    exact ⟨⟨hd1, by omega⟩, ⟨hdA, hdΔ⟩, dvd_add hdm hdΔ⟩

lemma c2_divTail_split_dvd (A : Set ℕ) (Δ M : ℕ) :
    c2_divTail A M = c2_divTail {a ∈ A | a ∣ Δ} M + c2_divTail {a ∈ A | ¬ (a ∣ Δ)} M := by
  unfold c2_divTail
  rw [← (c2_summable_divTail {a ∈ A | a ∣ Δ} M).tsum_add
      (c2_summable_divTail {a ∈ A | ¬ (a ∣ Δ)} M)]
  congr 1
  ext j
  rw [c2_divCount_split_dvd A Δ (M + 1 + j), Nat.cast_add, add_div]

lemma c2_divTail_dvd_shift (A : Set ℕ) (Δ M : ℕ) :
    c2_divTail {a ∈ A | a ∣ Δ} (M + Δ) = c2_divTail {a ∈ A | a ∣ Δ} M := by
  unfold c2_divTail
  congr 1
  ext j
  have hEq : M + Δ + 1 + j = (M + 1 + j) + Δ := by omega
  rw [hEq, c2_divCount_dvd_shift A Δ (M + 1 + j) (by omega)]

lemma c2_divCount_eq_one_of_unique (B : Set ℕ) (m d₀ : ℕ)
    (hd0_ge : 1 ≤ d₀) (hd0_le : d₀ ≤ m) (hd0_mem : d₀ ∈ B) (hd0_dvd : d₀ ∣ m)
    (huniq : ∀ d : ℕ, 1 ≤ d → d ≤ m → d ∈ B → d ∣ m → d = d₀) :
    c3_divCount B m = 1 := by
  unfold c3_divCount
  rw [← Finset.card_singleton d₀]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd1, hdm⟩, hdB, hddvd⟩
    exact huniq d hd1 hdm hdB hddvd
  · rintro rfl
    exact ⟨⟨hd0_ge, hd0_le⟩, hd0_mem, hd0_dvd⟩

lemma c2_divTail_succ (B : Set ℕ) (M : ℕ) :
    c2_divTail B M = (c3_divCount B (M + 1) : ℝ) / 2 + c2_divTail B (M + 1) / 2 := by
  unfold c2_divTail
  rw [(c2_summable_divTail B M).tsum_eq_zero_add]
  congr 1
  · simp
  · rw [← tsum_div_const]
    congr 1
    ext j
    have h1 : M + 1 + (j + 1) = M + 1 + 1 + j := by omega
    rw [h1, pow_succ, div_div]

lemma c2_divTail_le_of_vanish (B : Set ℕ) (M L : ℕ)
    (hvan : ∀ j < L, c3_divCount B (M + 1 + j) = 0) :
    c2_divTail B M ≤ ((M + L + 2 : ℕ) : ℝ) / (2 : ℝ) ^ L := by
  unfold c2_divTail
  rw [← (c2_summable_divTail B M).sum_add_tsum_nat_add L]
  have hsum0 : (∑ j ∈ Finset.range L, (c3_divCount B (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hvan j (Finset.mem_range.mp hj)]
    simp
  rw [hsum0, zero_add]
  have hshift : (∑' k : ℕ, (c3_divCount B (M + 1 + (k + L)) : ℝ) / (2 : ℝ) ^ (k + L + 1)) =
      ∑' k : ℕ, (c3_divCount B (M + L + 1 + k) : ℝ) / (2 : ℝ) ^ (L + 1 + k) := by
    congr 1
    ext k
    have h1 : M + 1 + (k + L) = M + L + 1 + k := by omega
    have h2 : k + L + 1 = L + 1 + k := by omega
    rw [h1, h2]
  rw [hshift, ← c3_tsum_shifted_nat_div_pow_two M L]
  refine c5_tsum_le_tsum (c5_summable_divCount_tail B M L)
    (c5_summable_shifted_nat_div_pow_two M L) fun k => ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (c3_divCount_le B (M + L + 1 + k))) (by positivity)

lemma c2_linear_lt_pow_two (n : ℕ) (hn : 12 ≤ n) : 8 * (4 * n + 1) < 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 12 ≤ m
    · have ihm := ih hm
      have h32 : 32 ≤ 2 ^ m := by
        have h12 : 2 ^ 12 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
        omega
      rw [pow_succ]
      omega
    · have hm11 : m = 11 := by omega
      subst hm11
      decide

lemma c2_ne_int_of_mem_neg_one_zero {x : ℝ} (h1 : -1 < x) (h2 : x < 0) (k : ℤ) :
    x ≠ (k : ℝ) := by
  intro hx
  rw [hx] at h1 h2
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < (0 : ℤ) := by exact_mod_cast h2
  omega

lemma c2_divTail_diff_ne_int_of_isolated (B : Set ℕ) (N Δ : ℕ)
    (h256 : 256 ≤ N) (hΔ_pos : 0 < Δ) (h4Δ : 4 * Δ ≤ N)
    (hN_one : c3_divCount B N = 1)
    (hmid : ∀ m : ℕ, N < m → m < 2 * N → c3_divCount B m = 0) :
    ∀ k : ℤ, c2_divTail B (N - 1 + Δ) - c2_divTail B (N - 1) ≠ (k : ℝ) := by
  have hM1 : N - 1 + 1 = N := by omega
  have htail_N : c2_divTail B N < (1 : ℝ) / 8 := by
    have hle := c2_divTail_le_of_vanish B N (N - 1)
      (fun j hj => hmid (N + 1 + j) (by omega) (by omega))
    have hlin := c2_linear_lt_pow_two (N - 1) (by omega)
    have hbound : 8 * (N + (N - 1) + 2) < 2 ^ (N - 1) := by omega
    have hboundR : (8 : ℝ) * ((N + (N - 1) + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (N - 1) := by
      exact_mod_cast hbound
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
    have hdiv : ((N + (N - 1) + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (N - 1) < (1 : ℝ) / 8 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      linarith
    linarith
  have htail_M_low : (1 : ℝ) / 2 ≤ c2_divTail B (N - 1) := by
    rw [c2_divTail_succ B (N - 1), hM1, hN_one]
    have hnn := c2_divTail_nonneg B N
    norm_num
    linarith
  have htail_M_high : c2_divTail B (N - 1) < (9 : ℝ) / 16 := by
    rw [c2_divTail_succ B (N - 1), hM1, hN_one]
    norm_num
    linarith
  have htail_MD_low : (0 : ℝ) ≤ c2_divTail B (N - 1 + Δ) := c2_divTail_nonneg B (N - 1 + Δ)
  have htail_MD_high : c2_divTail B (N - 1 + Δ) < (1 : ℝ) / 8 := by
    have hle := c2_divTail_le_of_vanish B (N - 1 + Δ) (N - Δ)
      (fun j hj => hmid (N - 1 + Δ + 1 + j) (by omega) (by omega))
    have hlin := c2_linear_lt_pow_two (N - Δ) (by omega)
    have hbound : 8 * (N - 1 + Δ + (N - Δ) + 2) < 2 ^ (N - Δ) := by omega
    have hboundR : (8 : ℝ) * ((N - 1 + Δ + (N - Δ) + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (N - Δ) := by
      exact_mod_cast hbound
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (N - Δ) := by positivity
    have hdiv : ((N - 1 + Δ + (N - Δ) + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (N - Δ) < (1 : ℝ) / 8 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      linarith
    linarith
  intro k
  exact c2_ne_int_of_mem_neg_one_zero (by linarith) (by linarith) k

lemma c3_divisors_card_pow_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (m.divisors.card) ^ k ≤ C * m := by
  have hpow2 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]
      omega
  refine ⟨(k ^ k) ^ (2 ^ k), Nat.pow_pos (Nat.pow_pos (by omega)), ?_⟩
  intro m hm
  have hm0 : m ≠ 0 := by omega
  rw [Nat.card_divisors hm0, ← Finset.prod_pow]
  have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hm0).symm
  have hfac : ∀ p ∈ m.primeFactors,
      (m.factorization p + 1) ^ k ≤
        (if p < 2 ^ k then k ^ k else 1) * p ^ (m.factorization p) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hp_prime.two_le
    set e := m.factorization p
    split_ifs with hlt
    · set q := e / k
      have he : e + 1 ≤ k * (q + 1) := by
        have hmod : e % k < k := Nat.mod_lt e (by omega)
        have hdiv : k * q + e % k = e := Nat.div_add_mod e k
        rw [mul_add, mul_one]
        omega
      have hq : q + 1 ≤ 2 ^ q := hpow2 q
      have h1 : e + 1 ≤ k * 2 ^ q := le_trans he (Nat.mul_le_mul_left k hq)
      have h2 : (e + 1) ^ k ≤ (k * 2 ^ q) ^ k := Nat.pow_le_pow_left h1 k
      rw [mul_pow, ← pow_mul] at h2
      have hqk : q * k ≤ e := Nat.div_mul_le_self e k
      have h3 : 2 ^ (q * k) ≤ p ^ e :=
        le_trans (Nat.pow_le_pow_right (by omega) hqk) (Nat.pow_le_pow_left hp2 e)
      exact le_trans h2 (Nat.mul_le_mul_left (k ^ k) h3)
    · rw [one_mul]
      have hge : 2 ^ k ≤ p := by omega
      have h1 : (e + 1) ^ k ≤ (2 ^ e) ^ k := Nat.pow_le_pow_left (hpow2 e) k
      rw [← pow_mul, mul_comm, pow_mul] at h1
      exact le_trans h1 (Nat.pow_le_pow_left hge e)
  calc
    ∏ p ∈ m.primeFactors, (m.factorization p + 1) ^ k
        ≤ ∏ p ∈ m.primeFactors, ((if p < 2 ^ k then k ^ k else 1) * p ^ (m.factorization p)) :=
      Finset.prod_le_prod hfac
    _ = (∏ p ∈ m.primeFactors, if p < 2 ^ k then k ^ k else 1) *
          ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
      Finset.prod_mul_distrib
    _ ≤ (k ^ k) ^ (2 ^ k) * m := by
      rw [← hm_eq]
      apply Nat.mul_le_mul_right
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hsub : m.primeFactors.filter (· < 2 ^ k) ⊆ Finset.range (2 ^ k) := by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      have hcard : (m.primeFactors.filter (· < 2 ^ k)).card ≤ 2 ^ k := by
        simpa using Finset.card_le_card hsub
      exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hcard

lemma c4_le_two_pow_sub_one (g : ℕ) (hg : 1 ≤ g) : (g : ℝ) ≤ (2 : ℝ) ^ g - 1 := by
  have hnat : g + 1 ≤ 2 ^ g := by
    induction g with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · have h1 := ih (by omega)
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
  have hreal : ((g + 1 : ℕ) : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith

lemma c4_divTail_mul_dvd (A : Set ℕ) (Δ u : ℕ) :
    c2_divTail {a ∈ A | a ∣ Δ} (u * Δ) = c2_divTail {a ∈ A | a ∣ Δ} 0 := by
  induction u with
  | zero => simp only [zero_mul]
  | succ k ih =>
    rw [Nat.succ_mul, c2_divTail_dvd_shift, ih]

lemma c4_divTail_zero_eq_tsum (A : Set ℕ) :
    c2_divTail A 0 = ∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m := by
  have h := c2_two_pow_mul_tsum_divCount A 0
  simp only [pow_zero, one_mul, Finset.range_one, Finset.sum_singleton, c3_divCount_zero,
    zero_mul, Nat.cast_zero, zero_add] at h
  exact h.symm

lemma c4_tsum_inv_two_pow_mul (g : ℕ) (hg : 0 < g) :
    (∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ ((k + 1) * g)) = 1 / ((2 : ℝ) ^ g - 1) := by
  rw [c2_lambert_geom_eq g hg]
  congr 1
  ext k
  rw [one_div, one_div, inv_pow, ← pow_mul, mul_comm]

lemma c4_exists_pow_sub_one_dvd (q : ℕ) (hq_pos : 0 < q) (hq_odd : Odd q) :
    ∃ Δ : ℕ, 0 < Δ ∧ q ∣ 2 ^ Δ - 1 := by
  refine ⟨Nat.totient q, Nat.totient_pos.mpr hq_pos, ?_⟩
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
  have hmod : 2 ^ Nat.totient q ≡ 1 [MOD q] := Nat.ModEq.pow_totient hcop
  have hge : 1 ≤ 2 ^ Nat.totient q := Nat.one_le_pow _ _ (by norm_num)
  exact (Nat.modEq_iff_dvd' hge).mp hmod.symm

lemma c4_card_filter_Icc_le_trunc (R : Set ℕ) [DecidablePred (· ∈ R)]
    (hR_pos : ∀ b ∈ R, 0 < b)
    (hsum : Summable (R.indicator (fun b : ℕ => (1 : ℝ) / (b : ℝ))))
    (M X : ℕ) :
    (((Finset.Icc 1 X).filter (· ∈ R)).card : ℝ) ≤
      (M : ℝ) + (X : ℝ) * (∑' b : ℕ, (R ∩ Set.Ioi M).indicator (fun b : ℕ => (1 : ℝ) / (b : ℝ)) b) := by
  set S := (Finset.Icc 1 X).filter (· ∈ R)
  have hsplit : S.card = (S.filter (· ≤ M)).card + (S.filter (fun b => ¬ (b ≤ M))).card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hsmall : (S.filter (· ≤ M)).card ≤ M := by
    have hsub : S.filter (· ≤ M) ⊆ Finset.Icc 1 M := by
      intro b hb
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      exact ⟨hb.1.1.1, hb.2⟩
    calc (S.filter (· ≤ M)).card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
      _ = M := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have hbig_le : ((S.filter (fun b => ¬ (b ≤ M))).card : ℝ) ≤
      (X : ℝ) * ∑ b ∈ S.filter (fun b => ¬ (b ≤ M)), (1 : ℝ) / (b : ℝ) := by
    have hcard_eq : ((S.filter (fun b => ¬ (b ≤ M))).card : ℝ) =
        ∑ _b ∈ S.filter (fun b => ¬ (b ≤ M)), (1 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    simp only [S, Finset.mem_filter, Finset.mem_Icc, not_le] at hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hR_pos b hb.1.2
    have hb_le : (b : ℝ) ≤ (X : ℝ) := by exact_mod_cast hb.1.1.2
    rw [mul_one_div, le_div_iff₀ hb_pos]
    linarith
  have hsum_tail : Summable ((R ∩ Set.Ioi M).indicator (fun b : ℕ => (1 : ℝ) / (b : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum
    · by_cases hb : b ∈ R ∩ Set.Ioi M
      · rw [Set.indicator_of_mem hb]; positivity
      · rw [Set.indicator_of_notMem hb]
    · by_cases hb : b ∈ R ∩ Set.Ioi M
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb.1]
      · rw [Set.indicator_of_notMem hb]
        by_cases hR : b ∈ R
        · rw [Set.indicator_of_mem hR]; positivity
        · rw [Set.indicator_of_notMem hR]
  have hfin_le_tsum : ∑ b ∈ S.filter (fun b => ¬ (b ≤ M)), (1 : ℝ) / (b : ℝ) ≤
      ∑' b : ℕ, (R ∩ Set.Ioi M).indicator (fun b : ℕ => (1 : ℝ) / (b : ℝ)) b := by
    have heq : ∑ b ∈ S.filter (fun b => ¬ (b ≤ M)), (1 : ℝ) / (b : ℝ) =
        ∑ b ∈ S.filter (fun b => ¬ (b ≤ M)),
          (R ∩ Set.Ioi M).indicator (fun b : ℕ => (1 : ℝ) / (b : ℝ)) b := by
      apply Finset.sum_congr rfl
      intro b hb
      simp only [S, Finset.mem_filter, not_le] at hb
      have hmem : b ∈ R ∩ Set.Ioi M := ⟨hb.1.2, hb.2⟩
      rw [Set.indicator_of_mem hmem]
    rw [heq]
    refine hsum_tail.sum_le_tsum _ (fun b _ => ?_)
    by_cases hb : b ∈ R ∩ Set.Ioi M
    · rw [Set.indicator_of_mem hb]; positivity
    · rw [Set.indicator_of_notMem hb]
  have hX_nonneg : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hsmall_r : ((S.filter (· ≤ M)).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsmall
  have hsplit_r : (S.card : ℝ) =
      ((S.filter (· ≤ M)).card : ℝ) + ((S.filter (fun b => ¬ (b ≤ M))).card : ℝ) := by
    exact_mod_cast hsplit
  nlinarith

lemma c4_lambert_tail_le (R : Set ℕ) (b₀ : ℕ) (hb₀ : 1 ≤ b₀) (hR : ∀ b ∈ R, b₀ ≤ b) :
    (∑' b : ℕ, R.indicator c1_lambertTerm b) ≤ 4 / (2 : ℝ) ^ b₀ := by
  have hsum_shift : Summable ((Set.Ici b₀).indicator (fun b : ℕ => 2 * ((1 / 2 : ℝ) ^ b))) := by
    have h2 : Summable (fun b : ℕ => 2 * ((1 / 2 : ℝ) ^ b)) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) h2
    · by_cases h : b ∈ Set.Ici b₀
      · rw [Set.indicator_of_mem h]; positivity
      · rw [Set.indicator_of_notMem h]
    · by_cases h : b ∈ Set.Ici b₀
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; positivity
  have hle : (∑' b : ℕ, R.indicator c1_lambertTerm b) ≤
      ∑' b : ℕ, (Set.Ici b₀).indicator (fun b : ℕ => 2 * ((1 / 2 : ℝ) ^ b)) b := by
    apply Summable.tsum_le_tsum _ (c1_summable_lambert_indicator R) hsum_shift
    intro b
    by_cases hb : b ∈ R
    · have hge_le : b₀ ≤ b := hR b hb
      have hge : b ∈ Set.Ici b₀ := hge_le
      rw [Set.indicator_of_mem hb, Set.indicator_of_mem hge]
      unfold c1_lambertTerm
      have hb_pos : 0 < b := by omega
      simp only [hb_pos, ↓reduceIte]
      exact c1_lambert_term_le hb_pos
    · rw [Set.indicator_of_notMem hb]
      by_cases hge : b ∈ Set.Ici b₀
      · rw [Set.indicator_of_mem hge]; positivity
      · rw [Set.indicator_of_notMem hge]
  have heq : (∑' b : ℕ, (Set.Ici b₀).indicator (fun b : ℕ => 2 * ((1 / 2 : ℝ) ^ b)) b) =
      ∑' k : ℕ, 2 * ((1 / 2 : ℝ) ^ (b₀ + k)) := by
    rw [← hsum_shift.sum_add_tsum_nat_add b₀]
    have hzero : (∑ i ∈ Finset.range b₀,
        (Set.Ici b₀).indicator (fun b : ℕ => 2 * ((1 / 2 : ℝ) ^ b)) i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hlt : i < b₀ := Finset.mem_range.mp hi
      have hnot : i ∉ Set.Ici b₀ := by simp only [Set.mem_Ici, not_le]; exact hlt
      exact Set.indicator_of_notMem hnot _
    rw [hzero, zero_add]
    congr 1
    ext k
    have hmem : k + b₀ ∈ Set.Ici b₀ := Nat.le_add_left b₀ k
    rw [Set.indicator_of_mem hmem, add_comm]
  have hval : (∑' k : ℕ, 2 * ((1 / 2 : ℝ) ^ (b₀ + k))) = 4 / (2 : ℝ) ^ b₀ := by
    have hfactor : (fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ (b₀ + k))) =
        fun k : ℕ => (2 * (1 / 2 : ℝ) ^ b₀) * ((1 / 2 : ℝ) ^ k) := by
      ext k; rw [pow_add]; ring
    rw [hfactor, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    have h2 : (1 / 2 : ℝ) ^ b₀ = 1 / (2 : ℝ) ^ b₀ := by rw [one_div, inv_pow, one_div]
    rw [h2]
    ring
  linarith

lemma c4_exists_tail_lt {f : ℕ → ℝ} (hf : Summable f) (hnn : ∀ n, 0 ≤ f n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, (∑' n : ℕ, (Set.Ioi M).indicator f n) < δ := by
  have htend := hf.hasSum.tendsto_sum_nat
  have hlt : (∑' n : ℕ, f n) - δ < ∑' n : ℕ, f n := by linarith
  have hev : ∀ᶠ N in Filter.atTop, (∑' n : ℕ, f n) - δ < ∑ i ∈ Finset.range N, f i :=
    (tendsto_order.mp htend).1 _ hlt
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hN1 : (∑' n : ℕ, f n) - δ < ∑ i ∈ Finset.range (N + 1), f i := hN (N + 1) (Nat.le_succ N)
  have hsplit := hf.sum_add_tsum_nat_add (N + 1)
  have hsum_ind : Summable ((Set.Ioi N).indicator f) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hf
    · by_cases h : n ∈ Set.Ioi N
      · rw [Set.indicator_of_mem h]; exact hnn n
      · rw [Set.indicator_of_notMem h]
    · by_cases h : n ∈ Set.Ioi N
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact hnn n
  have hind_eq : (∑' n : ℕ, (Set.Ioi N).indicator f n) = ∑' k : ℕ, f (k + (N + 1)) := by
    rw [← hsum_ind.sum_add_tsum_nat_add (N + 1)]
    have hzero : (∑ i ∈ Finset.range (N + 1), (Set.Ioi N).indicator f i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hlt' : i < N + 1 := Finset.mem_range.mp hi
      have hnot : i ∉ Set.Ioi N := by simp only [Set.mem_Ioi, not_lt]; omega
      exact Set.indicator_of_notMem hnot _
    rw [hzero, zero_add]
    congr 1
    ext k
    have hmem : k + (N + 1) ∈ Set.Ioi N := by simp only [Set.mem_Ioi]; omega
    exact Set.indicator_of_mem hmem _
  linarith

lemma c5_divTail_add_mul_dvd (A : Set ℕ) (c Δ u : ℕ) :
    c2_divTail {a ∈ A | a ∣ Δ} (c + u * Δ) = c2_divTail {a ∈ A | a ∣ Δ} c := by
  induction u with
  | zero => simp only [zero_mul, add_zero]
  | succ u ih =>
    have hadd : c + (u + 1) * Δ = (c + u * Δ) + Δ := by ring
    rw [hadd, c2_divTail_dvd_shift, ih]

lemma c5_divTail_sub_int_of_rat (A : Set ℕ) (r : ℚ) (c q₀ Δ₀ : ℕ)
    (hq0_pos : 0 < q₀) (hden : r.den = 2 ^ c * q₀) (hdvd0 : q₀ ∣ 2 ^ Δ₀ - 1)
    (hr : ∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m = (r : ℝ))
    (M Δ : ℕ) (hMc : c ≤ M) (hΔ : Δ₀ ∣ Δ) :
    ∃ k : ℤ, c2_divTail A (M + Δ) - c2_divTail A M = (k : ℝ) := by
  have hdvd_pow : 2 ^ Δ₀ - 1 ∣ 2 ^ Δ - 1 := by
    rcases hΔ with ⟨k, rfl⟩
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ Δ₀) 1 k
  rcases dvd_trans hdvd0 hdvd_pow with ⟨t, ht⟩
  have h1 := c2_two_pow_mul_tsum_divCount A M
  have h2 := c2_two_pow_mul_tsum_divCount A (M + Δ)
  rw [hr] at h1 h2
  set S₁ : ℕ := ∑ i ∈ Finset.range (M + 1), c3_divCount A i * 2 ^ (M - i)
  set S₂ : ℕ := ∑ i ∈ Finset.range (M + Δ + 1), c3_divCount A i * 2 ^ (M + Δ - i)
  have hpow_ge : 1 ≤ 2 ^ Δ := Nat.one_le_pow Δ 2 (by omega)
  have hpow_sub : ((2 : ℝ) ^ Δ - 1) = (q₀ : ℝ) * (t : ℝ) := by
    have hcast : ((2 ^ Δ - 1 : ℕ) : ℝ) = (2 : ℝ) ^ Δ - 1 := by
      rw [Nat.cast_sub hpow_ge]; push_cast; rfl
    rw [← hcast, ht]; push_cast; rfl
  have hpow_M : (2 : ℝ) ^ M = (2 : ℝ) ^ c * (2 : ℝ) ^ (M - c) := by
    rw [← pow_add, Nat.add_sub_of_le hMc]
  have hden_cast : (r.den : ℝ) = (2 : ℝ) ^ c * (q₀ : ℝ) := by
    rw [hden]; push_cast; rfl
  have hr_mul : ((2 : ℝ) ^ (M + Δ) - (2 : ℝ) ^ M) * (r : ℝ) =
      (r.num : ℝ) * ((2 : ℝ) ^ (M - c) * (t : ℝ)) := by
    have hdiff : (2 : ℝ) ^ (M + Δ) - (2 : ℝ) ^ M = (2 : ℝ) ^ M * ((2 : ℝ) ^ Δ - 1) := by
      rw [pow_add]; ring
    rw [hdiff, hpow_M, hpow_sub, Rat.cast_def, hden_cast]
    have hq0_ne : (q₀ : ℝ) ≠ 0 := by positivity
    have h2c_ne : (2 : ℝ) ^ c ≠ 0 := by positivity
    field_simp [hq0_ne, h2c_ne]
  refine ⟨r.num * (2 ^ (M - c) * t : ℕ) + (S₁ : ℤ) - (S₂ : ℤ), ?_⟩
  push_cast
  linarith

lemma c5_divTail_R_sub_int_of_rat (A : Set ℕ) (r : ℚ) (c q₀ Δ₀ : ℕ)
    (hq0_pos : 0 < q₀) (hden : r.den = 2 ^ c * q₀) (hdvd0 : q₀ ∣ 2 ^ Δ₀ - 1)
    (hr : ∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m = (r : ℝ))
    (Δ u : ℕ) (hΔ : Δ₀ ∣ Δ) :
    ∃ k : ℤ, c2_divTail {a ∈ A | ¬ (a ∣ Δ)} (c + u * Δ) -
      c2_divTail {a ∈ A | ¬ (a ∣ Δ)} c = (k : ℝ) := by
  obtain ⟨k, hk⟩ := c5_divTail_sub_int_of_rat A r c q₀ Δ₀ hq0_pos hden hdvd0 hr
    c (u * Δ) le_rfl (dvd_mul_of_dvd_right hΔ u)
  refine ⟨k, ?_⟩
  have hsplit1 := c2_divTail_split_dvd A Δ (c + u * Δ)
  have hsplit0 := c2_divTail_split_dvd A Δ c
  have hper := c5_divTail_add_mul_dvd A c Δ u
  linarith

lemma c5_exists_mul_mod_eq_one {a m : ℕ} (hcop : Nat.Coprime a m) (hm : 1 < m) :
    ∃ inv : ℕ, (a * inv) % m = 1 := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨hm⟩
  have hu : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).2 hcop
  rcases hu with ⟨u, hu⟩
  refine ⟨(u⁻¹ : (ZMod m)ˣ).val.val, ?_⟩
  have h1 : ((a * (u⁻¹ : (ZMod m)ˣ).val.val : ℕ) : ZMod m) = (1 : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ← hu, Units.mul_inv]
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_one] at h2
  exact h2

lemma c5_sum_j_dvd_gcd_le (c g J : ℕ) (hg : 1 ≤ g) :
    (∑ j ∈ (Finset.range J).filter (fun j => g ∣ c + 1 + j),
      (1 : ℝ) / (2 : ℝ) ^ (j + 1)) ≤ (2 : ℝ) ^ c / (g : ℝ) := by
  set r₀ := g - c % g
  have hg_pos : 0 < g := by omega
  have hmod_lt : c % g < g := Nat.mod_lt c hg_pos
  have hr0_pos : 1 ≤ r₀ := by omega
  have hr0_le : r₀ ≤ g := Nat.sub_le g (c % g)
  have hg_dvd_cr0 : g ∣ c + r₀ := by
    refine ⟨c / g + 1, ?_⟩
    have := Nat.div_add_mod c g
    rw [mul_add, mul_one]
    omega
  set S := (Finset.range J).filter (fun j => g ∣ c + 1 + j)
  let φ : ℕ → ℕ := fun j => (j + 1 - r₀) / g
  have hφ_eq : ∀ j ∈ S, j + 1 = r₀ + φ j * g := by
    intro j hj
    simp only [S, Finset.mem_filter] at hj
    have hr0_le_j1 : r₀ ≤ j + 1 := by
      rcases hj.2 with ⟨q, hq⟩
      have hdiv := Nat.div_add_mod c g
      have hq_gt : c / g < q := by
        by_contra hle
        have hle' : q ≤ c / g := by omega
        have hmul : g * q ≤ g * (c / g) := Nat.mul_le_mul_left g hle'
        omega
      have hmul : g * (c / g + 1) ≤ g * q := Nat.mul_le_mul_left g (by omega)
      rw [mul_add, mul_one] at hmul
      omega
    have hdvd : g ∣ j + 1 - r₀ := by
      have hsub : (c + 1 + j) - (c + r₀) = j + 1 - r₀ := by omega
      rw [← hsub]
      exact Nat.dvd_sub hj.2 hg_dvd_cr0
    have hmul := Nat.div_mul_cancel hdvd
    dsimp only [φ]
    omega
  have hinj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, φ j₁ = φ j₂ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := hφ_eq j₁ hj₁
    have h2 := hφ_eq j₂ hj₂
    rw [heq] at h1
    omega
  have hrew : (∑ j ∈ S, (1 : ℝ) / (2 : ℝ) ^ (j + 1)) =
      ∑ k ∈ S.image φ, (1 : ℝ) / (2 : ℝ) ^ (r₀ + k * g) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hφ_eq j hj]
  have hterm_eq : ∀ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (r₀ + k * g) =
      (2 : ℝ) ^ (g - r₀) * ((1 : ℝ) / (2 : ℝ) ^ ((k + 1) * g)) := by
    intro k
    have hexp : (k + 1) * g = (g - r₀) + (r₀ + k * g) := by
      have : (k + 1) * g = g + k * g := by ring
      omega
    have hpow : (2 : ℝ) ^ ((k + 1) * g) = (2 : ℝ) ^ (g - r₀) * (2 : ℝ) ^ (r₀ + k * g) := by
      rw [hexp, pow_add]
    rw [hpow]
    have hne : (2 : ℝ) ^ (g - r₀) ≠ 0 := by positivity
    field_simp [hne]
  have hsumm : Summable (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ ((k + 1) * g)) := by
    have h1 : (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ ((k + 1) * g)) =
        fun k : ℕ => ((1 : ℝ) / (2 : ℝ) ^ g) ^ (k + 1) := by
      ext k
      rw [one_div_pow, ← pow_mul, mul_comm]
    rw [h1]
    have hlt1 : (1 : ℝ) / (2 : ℝ) ^ g < 1 := by
      have h2g : (1 : ℝ) < (2 : ℝ) ^ g := by
        have : 2 ≤ 2 ^ g := by
          calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ g := Nat.pow_le_pow_right (by omega) hg
        exact_mod_cast (by omega : 1 < 2 ^ g)
      rw [div_lt_one (by positivity)]; exact h2g
    have hgeom := summable_geometric_of_lt_one (by positivity) hlt1
    exact hgeom.comp_injective (fun a b h => Nat.succ.inj h)
  have hsumm_r0 : Summable (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (r₀ + k * g)) := by
    have hfun : (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (r₀ + k * g)) =
        fun k : ℕ => (2 : ℝ) ^ (g - r₀) * ((1 : ℝ) / (2 : ℝ) ^ ((k + 1) * g)) := by
      ext k; exact hterm_eq k
    rw [hfun]
    exact hsumm.mul_left _
  calc (∑ j ∈ S, (1 : ℝ) / (2 : ℝ) ^ (j + 1))
      = ∑ k ∈ S.image φ, (1 : ℝ) / (2 : ℝ) ^ (r₀ + k * g) := hrew
    _ ≤ ∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (r₀ + k * g) :=
        hsumm_r0.sum_le_tsum (S.image φ) (fun k _ => by positivity)
    _ = ∑' k : ℕ, (2 : ℝ) ^ (g - r₀) * ((1 : ℝ) / (2 : ℝ) ^ ((k + 1) * g)) := by
        congr 1; ext k; exact hterm_eq k
    _ = (2 : ℝ) ^ (g - r₀) * ∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ ((k + 1) * g) := tsum_mul_left
    _ = (2 : ℝ) ^ (g - r₀) * (1 / ((2 : ℝ) ^ g - 1)) := by
        rw [c4_tsum_inv_two_pow_mul g hg_pos]
    _ = (2 : ℝ) ^ (g - r₀) / ((2 : ℝ) ^ g - 1) := by ring
    _ ≤ (2 : ℝ) ^ c / (g : ℝ) := by
        have hgr : g - r₀ ≤ c := by
          have : c % g ≤ c := Nat.mod_le c g
          omega
        have hnum : (2 : ℝ) ^ (g - r₀) ≤ (2 : ℝ) ^ c :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgr
        have hden : (g : ℝ) ≤ (2 : ℝ) ^ g - 1 := c4_le_two_pow_sub_one g hg
        have hg_r : (0 : ℝ) < (g : ℝ) := by positivity
        have h2g_pos : (0 : ℝ) < (2 : ℝ) ^ g - 1 := by linarith
        rw [div_le_div_iff₀ h2g_pos hg_r]
        exact mul_le_mul hnum hden (by positivity) (by positivity)
