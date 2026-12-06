import Mathlib

/-!
# Erdős Problem #257 — Universal Irrationality of Generalized Lambert Series `∑_{a ∈ A} 1/(2^a - 1)` & No-Go Barrier Lemmas

Standalone Mathlib-only formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, `14` cycles) for **Erdős Problem #257 (Erdős, 1948 / 1980)**:

> Let $A \subseteq \mathbb{N}$ be an infinite set. Is $\sum_{n \in A} \frac{1}{2^n - 1}$ irrational?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Universal Convergent-Reciprocal Irrationality Theorem (`c13_irrational_of_pos_summable_inv`):**
   Proves unconditionally via periodic shift-averaging that for **every infinite set $A \subseteq \mathbb{N}^+$ with $\sum_{a \in A} 1/a < \infty$**, $\sum_{a \in A} \frac{1}{2^a - 1} \notin \mathbb{Q}$.
2. **Exact Reduction to Divergent-Reciprocal Core (`c13_target_iff_open_gap`, `c13_target_iff_divTail_open_gap`, `c13_lambert_tsum_eq_divTail_zero`).**
3. **Formal No-Go Barrier Lemmas (Cycle 14):** 8 verified barrier lemmas formalizing the shift-averaging and `0 ∈ A` obstructions.
-/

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

lemma c6_card_good_shifts_nat (b₀ Δ c Q : ℕ) (hb₀ : 0 < b₀) (hΔ : 0 < Δ) (hndvd : ¬ b₀ ∣ Δ) :
    let b₀' := b₀ / Nat.gcd b₀ Δ
    let U := Q * b₀'
    U ≤ 2 * ((Finset.Icc 1 U).filter (fun u =>
      ∃ j ∈ Finset.range (3 * b₀ / 4), b₀ ∣ c + u * Δ + (j + 1))).card := by
  intro b₀' U
  set g₀ := Nat.gcd b₀ Δ with hg₀_def
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left Δ hb₀
  have hg₀_dvd_b : g₀ ∣ b₀ := Nat.gcd_dvd_left b₀ Δ
  have hg₀_dvd_Δ : g₀ ∣ Δ := Nat.gcd_dvd_right b₀ Δ
  have hb₀_eq : g₀ * b₀' = b₀ := Nat.mul_div_cancel' hg₀_dvd_b
  set Δ' := Δ / g₀ with hΔ'_def
  have hΔ_eq : g₀ * Δ' = Δ := Nat.mul_div_cancel' hg₀_dvd_Δ
  have hb₀'_gt1 : 1 < b₀' := by
    by_contra hle
    have hb₀'_le : b₀' ≤ 1 := Nat.not_lt.mp hle
    rcases Nat.eq_zero_or_pos b₀' with h0 | hpos
    · rw [h0, mul_zero] at hb₀_eq; omega
    · have h1 : b₀' = 1 := Nat.le_antisymm hb₀'_le hpos
      rw [h1, mul_one] at hb₀_eq
      rw [hb₀_eq] at hg₀_dvd_Δ
      exact hndvd hg₀_dvd_Δ
  have hcop : Nat.Coprime Δ' b₀' := (Nat.coprime_div_gcd_div_gcd hg₀_pos).symm
  obtain ⟨inv, hinv⟩ := c5_exists_mul_mod_eq_one hcop hb₀'_gt1
  set M_cnt := 3 * b₀' / 4
  have hM_lt : M_cnt < b₀' := by omega
  have hb₀'_le_twoM : b₀' ≤ 2 * M_cnt := by omega
  set r₀ := g₀ - c % g₀
  have hr₀_pos : 1 ≤ r₀ := by
    have : c % g₀ < g₀ := Nat.mod_lt c hg₀_pos
    omega
  have hr₀_le : r₀ ≤ g₀ := Nat.sub_le g₀ (c % g₀)
  have hg₀_dvd_cr : g₀ ∣ c + r₀ := by
    have hmod : (c + r₀) % g₀ = 0 := by
      have h1 : c % g₀ < g₀ := Nat.mod_lt c hg₀_pos
      have h2 : c + r₀ = g₀ * (c / g₀) + g₀ := by
        have hdiv := Nat.div_add_mod c g₀
        omega
      rw [h2, show g₀ * (c / g₀) + g₀ = g₀ * (c / g₀ + 1) by ring]
      exact Nat.mul_mod_right g₀ _
    exact Nat.dvd_of_mod_eq_zero hmod
  set t₀ := (c + r₀) / g₀
  have ht₀_eq : g₀ * t₀ = c + r₀ := Nat.mul_div_cancel' hg₀_dvd_cr
  let rem : ℕ × ℕ → ℕ := fun p => ((b₀' - (t₀ + p.1) % b₀') * inv) % b₀'
  let a : ℕ × ℕ → ℕ := fun p => if rem p = 0 then b₀' else rem p
  let f : ℕ × ℕ → ℕ := fun p => a p + p.2 * b₀'
  have hf_mod : ∀ p : ℕ × ℕ, f p % b₀' = rem p := by
    intro p
    have hrem_lt : rem p < b₀' := Nat.mod_lt _ (by omega)
    dsimp only [f, a]
    rw [Nat.add_mul_mod_self_right]
    split_ifs with h0
    · rw [Nat.mod_self, h0]
    · exact Nat.mod_eq_of_lt hrem_lt
  have hf_dvd : ∀ p : ℕ × ℕ, b₀' ∣ t₀ + p.1 + f p * Δ' := by
    intro p
    apply Nat.dvd_of_mod_eq_zero
    set x := (t₀ + p.1) % b₀'
    have hx_lt : x < b₀' := Nat.mod_lt _ (by omega)
    have hstep1 : (f p * Δ') % b₀' = (b₀' - x) % b₀' := by
      calc (f p * Δ') % b₀'
          = ((f p % b₀') * (Δ' % b₀')) % b₀' := Nat.mul_mod _ _ _
        _ = (rem p * (Δ' % b₀')) % b₀' := by rw [hf_mod p]
        _ = (((b₀' - x) * inv) % b₀' * (Δ' % b₀')) % b₀' := rfl
        _ = (((b₀' - x) * inv) * Δ') % b₀' := (Nat.mul_mod _ _ _).symm
        _ = ((b₀' - x) * (Δ' * inv)) % b₀' := by ring_nf
        _ = (((b₀' - x) % b₀') * ((Δ' * inv) % b₀')) % b₀' := Nat.mul_mod _ _ _
        _ = (((b₀' - x) % b₀') * 1) % b₀' := by rw [hinv]
        _ = (b₀' - x) % b₀' := by rw [mul_one, Nat.mod_mod]
    calc (t₀ + p.1 + f p * Δ') % b₀'
        = ((t₀ + p.1) % b₀' + (f p * Δ') % b₀') % b₀' := Nat.add_mod _ _ _
      _ = (x + (b₀' - x) % b₀') % b₀' := by rw [hstep1]
      _ = (x % b₀' + (b₀' - x) % b₀') % b₀' := by rw [Nat.mod_eq_of_lt hx_lt]
      _ = (x + (b₀' - x)) % b₀' := (Nat.add_mod _ _ _).symm
      _ = b₀' % b₀' := by rw [Nat.add_sub_of_le (le_of_lt hx_lt)]
      _ = 0 := Nat.mod_self b₀'
  set S := (Finset.Icc 1 U).filter (fun u =>
    ∃ j ∈ Finset.range (3 * b₀ / 4), b₀ ∣ c + u * Δ + (j + 1))
  have hmaps : Set.MapsTo f ↑(Finset.range M_cnt ×ˢ Finset.range Q) ↑S := by
    intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    have ha_pos : 1 ≤ a p := by
      dsimp only [a]; split_ifs with h0 <;> omega
    have ha_le : a p ≤ b₀' := by
      have hrem_lt : rem p < b₀' := Nat.mod_lt _ (by omega)
      dsimp only [a]; split_ifs with h0 <;> omega
    refine ⟨⟨?_, ?_⟩, r₀ + p.1 * g₀ - 1, ?_, ?_⟩
    · dsimp only [f]; omega
    · have hp2 : p.2 + 1 ≤ Q := hp.2
      calc a p + p.2 * b₀' ≤ b₀' + p.2 * b₀' := Nat.add_le_add_right ha_le _
        _ = (p.2 + 1) * b₀' := by ring
        _ ≤ Q * b₀' := Nat.mul_le_mul_right b₀' hp2
    · have h2 : r₀ + p.1 * g₀ ≤ (p.1 + 1) * g₀ := by
        calc r₀ + p.1 * g₀ ≤ g₀ + p.1 * g₀ := Nat.add_le_add_right hr₀_le _
          _ = (p.1 + 1) * g₀ := by ring
      have h3 : (p.1 + 1) * g₀ ≤ M_cnt * g₀ := Nat.mul_le_mul_right g₀ hp.1
      have h4 : 4 * (M_cnt * g₀) ≤ 3 * b₀ := by
        have hM4 : 4 * M_cnt ≤ 3 * b₀' := by omega
        calc 4 * (M_cnt * g₀) = (4 * M_cnt) * g₀ := by ring
          _ ≤ (3 * b₀') * g₀ := Nat.mul_le_mul_right g₀ hM4
          _ = 3 * (g₀ * b₀') := by ring
          _ = 3 * b₀ := by rw [hb₀_eq]
      have h5 : M_cnt * g₀ ≤ 3 * b₀ / 4 := by omega
      omega
    · have h1 : r₀ + p.1 * g₀ - 1 + 1 = r₀ + p.1 * g₀ := by omega
      rw [h1]
      have heq : c + f p * Δ + (r₀ + p.1 * g₀) = g₀ * (t₀ + p.1 + f p * Δ') := by
        have hsum : c + r₀ = g₀ * t₀ := ht₀_eq.symm
        calc c + f p * Δ + (r₀ + p.1 * g₀)
            = (c + r₀) + p.1 * g₀ + f p * (g₀ * Δ') := by rw [hΔ_eq]; ring
          _ = g₀ * t₀ + p.1 * g₀ + f p * (g₀ * Δ') := by rw [hsum]
          _ = g₀ * (t₀ + p.1 + f p * Δ') := by ring
      rw [heq, ← hb₀_eq]
      exact mul_dvd_mul_left g₀ (hf_dvd p)
  have hinj : Set.InjOn f ↑(Finset.range M_cnt ×ˢ Finset.range Q) := by
    intro p hp q hq hfeq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
    have ha_pos : ∀ r : ℕ × ℕ, 1 ≤ a r := by intro r; dsimp only [a]; split_ifs <;> omega
    have ha_le : ∀ r : ℕ × ℕ, a r ≤ b₀' := by
      intro r; have := Nat.mod_lt ((b₀' - (t₀ + r.1) % b₀') * inv) (show 0 < b₀' by omega)
      dsimp only [a, rem]; split_ifs <;> omega
    have hp2 : p.2 = q.2 := by
      have hdiv : ∀ r : ℕ × ℕ, (f r - 1) / b₀' = r.2 := by
        intro r
        have hsub : f r - 1 = (a r - 1) + r.2 * b₀' := by
          dsimp only [f]; have := ha_pos r; omega
        rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by have := ha_pos r; have := ha_le r; omega), zero_add]
      rw [← hdiv p, ← hdiv q, hfeq]
    have hp1 : p.1 = q.1 := by
      have hdp := hf_dvd p
      have hdq := hf_dvd q
      rw [hfeq] at hdp
      rcases le_total p.1 q.1 with hle | hle
      · have hsub : b₀' ∣ (t₀ + q.1 + f q * Δ') - (t₀ + p.1 + f q * Δ') := Nat.dvd_sub hdq hdp
        have heqsub : (t₀ + q.1 + f q * Δ') - (t₀ + p.1 + f q * Δ') = q.1 - p.1 := by omega
        rw [heqsub] at hsub
        have hzero := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
        omega
      · have hsub : b₀' ∣ (t₀ + p.1 + f q * Δ') - (t₀ + q.1 + f q * Δ') := Nat.dvd_sub hdp hdq
        have heqsub : (t₀ + p.1 + f q * Δ') - (t₀ + q.1 + f q * Δ') = p.1 - q.1 := by omega
        rw [heqsub] at hsub
        have hzero := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
        omega
    exact Prod.ext hp1 hp2
  have hcard : (Finset.range M_cnt ×ˢ Finset.range Q).card ≤ S.card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  calc U = Q * b₀' := rfl
    _ ≤ Q * (2 * M_cnt) := Nat.mul_le_mul_left Q hb₀'_le_twoM
    _ = 2 * (M_cnt * Q) := by ring
    _ ≤ 2 * S.card := Nat.mul_le_mul_left 2 hcard

lemma c6_card_Icc_dvd_linear (b Δ U m : ℕ) (hb : 0 < b) (hΔ : 0 < Δ) :
    let g := Nat.gcd b Δ
    let b' := b / g
    (¬ g ∣ m → ((Finset.Icc 1 U).filter (fun u => b ∣ m + u * Δ)).card = 0) ∧
    ((Finset.Icc 1 U).filter (fun u => b ∣ m + u * Δ)).card ≤ U / b' + 1 := by
  intro g b'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Δ hb
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_left b Δ
  have hg_dvd_Δ : g ∣ Δ := Nat.gcd_dvd_right b Δ
  have hb_eq : g * b' = b := Nat.mul_div_cancel' hg_dvd_b
  set Δ' := Δ / g
  have hΔ_eq : g * Δ' = Δ := Nat.mul_div_cancel' hg_dvd_Δ
  have hb'_pos : 0 < b' := by
    rcases Nat.eq_zero_or_pos b' with h0 | hpos
    · rw [h0, mul_zero] at hb_eq; omega
    · exact hpos
  have hcop : Nat.Coprime b' Δ' := Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · intro hndvd
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hdvd
    have h1 : g ∣ m + u * Δ := dvd_trans hg_dvd_b hdvd
    have h2 : g ∣ u * Δ := dvd_mul_of_dvd_right hg_dvd_Δ u
    exact hndvd ((Nat.dvd_add_left h2).mp h1)
  · set S := (Finset.Icc 1 U).filter (fun u => b ∣ m + u * Δ)
    let φ : ℕ → ℕ := fun u => (u - 1) / b'
    have hmaps : Set.MapsTo φ ↑S ↑(Finset.range (U / b' + 1)) := by
      intro u hu
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu
      simp only [Finset.mem_coe, Finset.mem_range, φ]
      have h1 : (u - 1) / b' ≤ U / b' := Nat.div_le_div_right (by omega)
      omega
    have hinj : Set.InjOn φ ↑S := by
      have hle_eq : ∀ u₁ u₂ : ℕ, u₁ ∈ S → u₂ ∈ S → u₁ ≤ u₂ → φ u₁ = φ u₂ → u₁ = u₂ := by
        intro u₁ u₂ hu₁ hu₂ hle hφ
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hu₁ hu₂
        have hdvd_sub : b ∣ (m + u₂ * Δ) - (m + u₁ * Δ) := Nat.dvd_sub hu₂.2 hu₁.2
        have hsub_eq : (m + u₂ * Δ) - (m + u₁ * Δ) = (u₂ - u₁) * Δ := by
          have : u₁ * Δ ≤ u₂ * Δ := Nat.mul_le_mul_right Δ hle
          calc (m + u₂ * Δ) - (m + u₁ * Δ) = u₂ * Δ - u₁ * Δ := by omega
            _ = (u₂ - u₁) * Δ := (Nat.sub_mul u₂ u₁ Δ).symm
        rw [hsub_eq, ← hb_eq, ← hΔ_eq] at hdvd_sub
        have hdvd_g : g * b' ∣ g * ((u₂ - u₁) * Δ') := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hdvd_sub
        have hdvd_b' : b' ∣ (u₂ - u₁) * Δ' := (mul_dvd_mul_iff_left (by omega : g ≠ 0)).mp hdvd_g
        have hdvd_diff : b' ∣ u₂ - u₁ := hcop.dvd_of_dvd_mul_right hdvd_b'
        have hdm1 := Nat.div_add_mod (u₁ - 1) b'
        have hdm2 := Nat.div_add_mod (u₂ - 1) b'
        have hm1 : (u₁ - 1) % b' < b' := Nat.mod_lt _ hb'_pos
        have hm2 : (u₂ - 1) % b' < b' := Nat.mod_lt _ hb'_pos
        dsimp only [φ] at hφ
        rw [hφ] at hdm1
        have hlt : u₂ - u₁ < b' := by omega
        have hz : u₂ - u₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt
        omega
      intro u₁ hu₁ u₂ hu₂ hφ
      rcases le_total u₁ u₂ with hle | hle
      · exact hle_eq u₁ u₂ hu₁ hu₂ hle hφ
      · exact (hle_eq u₂ u₁ hu₂ hu₁ hle hφ.symm).symm
    have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
    simpa only [Finset.card_range] using hcard

lemma c6_nat_add_one_div_two_pow_le (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) ≤ ((3 : ℝ) / 4) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | m
    · norm_num
    · have hstep : ((m + 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 2 + 1) ≤
          ((3 : ℝ) / 4) * (((m + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1 + 1)) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1 + 1) := by positivity
        rw [pow_succ, div_mul_eq_div_div]
        have hlin : ((m + 2 + 1 : ℕ) : ℝ) / 2 ≤ (3 : ℝ) / 4 * ((m + 1 + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        calc ((m + 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1 + 1) / 2
            = (((m + 2 + 1 : ℕ) : ℝ) / 2) / (2 : ℝ) ^ (m + 1 + 1) := by ring
          _ ≤ ((3 : ℝ) / 4 * ((m + 1 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (m + 1 + 1) :=
              div_le_div_of_nonneg_right hlin (le_of_lt hpos)
          _ = (3 : ℝ) / 4 * (((m + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1 + 1)) := by ring
      calc ((m + 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 2 + 1)
          ≤ ((3 : ℝ) / 4) * (((m + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1 + 1)) := hstep
        _ ≤ ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ((3 : ℝ) / 4) ^ (m + 1 + 1) := by rw [← pow_succ']

lemma c6_sum_inv_two_pow_le_one (J : ℕ) :
    (∑ j ∈ Finset.range J, (1 : ℝ) / (2 : ℝ) ^ (j + 1)) ≤ 1 := by
  have h1 : (∑ j ∈ Finset.range J, (1 : ℝ) / (2 : ℝ) ^ (j + 1)) =
      1 - 1 / (2 : ℝ) ^ J := by
    induction J with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
      ring
  rw [h1]
  have hnn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ J := by positivity
  linarith

lemma c6_divTail_split (R : Set ℕ) (M J : ℕ) :
    c2_divTail R M =
      (∑ j ∈ Finset.range J, (c3_divCount R (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) +
      (∑' k : ℕ, (c3_divCount R (M + J + 1 + k) : ℝ) / (2 : ℝ) ^ (J + 1 + k)) := by
  unfold c2_divTail
  have hsum : Summable (fun j : ℕ => (c3_divCount R (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) := by
    have h0 := c5_summable_divCount_tail R M 0
    convert h0 using 1
    ext j
    have h1 : M + 1 + j = M + 0 + 1 + j := by omega
    have h2 : j + 1 = 0 + 1 + j := by omega
    rw [h1, h2]
  rw [← hsum.sum_add_tsum_nat_add J]
  congr 1
  congr 1
  ext k
  have h1 : M + 1 + (k + J) = M + J + 1 + k := by omega
  have h2 : k + J + 1 = J + 1 + k := by omega
  rw [h1, h2]

lemma c6_card_Icc_dvd_le_div (b X : ℕ) (hb : 0 < b) :
    ((Finset.Icc 1 X).filter (fun m => b ∣ m)).card ≤ X / b := by
  set S := (Finset.Icc 1 X).filter (fun m => b ∣ m)
  have hmaps : Set.MapsTo (fun m => m / b) ↑S ↑(Finset.Icc 1 (X / b)) := by
    intro m hm
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hpos : 1 ≤ m / b := Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) hb
    exact ⟨hpos, Nat.div_le_div_right hm.1.2⟩
  have hinj : Set.InjOn (fun m => m / b) ↑S := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    dsimp only at heq
    have h1 : b * (m₁ / b) = m₁ := Nat.mul_div_cancel' hm₁.2
    have h2 : b * (m₂ / b) = m₂ := Nat.mul_div_cancel' hm₂.2
    rw [← h1, ← h2, heq]
  have hcard := Finset.card_le_card_of_injOn (fun m => m / b) hmaps hinj
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcard

lemma c6_tsum_tail_divCount_le (R : Set ℕ) (c Δ U u : ℕ) (hu : u ≤ U) :
    (∑' k : ℕ, (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) / (2 : ℝ) ^ (U + 1 + k)) ≤
      4 * ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U := by
  have hterm : ∀ k : ℕ,
      (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) / (2 : ℝ) ^ (U + 1 + k) ≤
        ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U * ((3 : ℝ) / 4) ^ k := by
    intro k
    have hdc_le : c3_divCount R (c + u * Δ + U + 1 + k) ≤ c + u * Δ + U + 1 + k :=
      c3_divCount_le R _
    have hlin_nat : c + u * Δ + U + 1 + k ≤ (c + Δ + 1) * (U + k + 1) := by
      have h1 : c ≤ c * (U + k + 1) := Nat.le_mul_of_pos_right c (by omega)
      have h2 : u * Δ ≤ Δ * (U + k + 1) := by
        calc u * Δ ≤ U * Δ := Nat.mul_le_mul_right Δ hu
          _ = Δ * U := mul_comm U Δ
          _ ≤ Δ * (U + k + 1) := Nat.mul_le_mul_left Δ (by omega)
      calc c + u * Δ + U + 1 + k
          ≤ c * (U + k + 1) + Δ * (U + k + 1) + 1 * (U + k + 1) := by omega
        _ = (c + Δ + 1) * (U + k + 1) := by ring
    have hlin_real : (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) ≤
        ((c + Δ + 1 : ℕ) : ℝ) * ((U + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hdc_le hlin_nat
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (U + 1 + k) := by positivity
    have hpow_eq : (2 : ℝ) ^ (U + 1 + k) = (2 : ℝ) ^ (U + k + 1) := by ring_nf
    calc (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) / (2 : ℝ) ^ (U + 1 + k)
        ≤ (((c + Δ + 1 : ℕ) : ℝ) * ((U + k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (U + k + 1) := by
          rw [← hpow_eq]; exact div_le_div_of_nonneg_right hlin_real (le_of_lt hpos)
      _ = ((c + Δ + 1 : ℕ) : ℝ) * (((U + k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (U + k + 1)) := by ring
      _ ≤ ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ (U + k) :=
          mul_le_mul_of_nonneg_left (c6_nat_add_one_div_two_pow_le (U + k)) (by positivity)
      _ = ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U * ((3 : ℝ) / 4) ^ k := by
          rw [pow_add]; ring
  have hsum_lhs : Summable (fun k : ℕ =>
      (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) / (2 : ℝ) ^ (U + 1 + k)) :=
    c5_summable_divCount_tail R (c + u * Δ) U
  have hsum_geom : Summable (fun k : ℕ => ((3 : ℝ) / 4) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_rhs : Summable (fun k : ℕ =>
      ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U * ((3 : ℝ) / 4) ^ k) :=
    hsum_geom.mul_left _
  calc (∑' k : ℕ, (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) / (2 : ℝ) ^ (U + 1 + k))
      ≤ ∑' k : ℕ, ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U * ((3 : ℝ) / 4) ^ k :=
        hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U * (∑' k : ℕ, ((3 : ℝ) / 4) ^ k) :=
        tsum_mul_left
    _ = ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U * (1 - (3 : ℝ) / 4)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 4 * ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U := by norm_num; ring

lemma c6_divCount_split_le_gt (R : Set ℕ) (M₁ m : ℕ) :
    c3_divCount R m = c3_divCount (R ∩ Set.Iic M₁) m + c3_divCount (R ∩ Set.Ioi M₁) m := by
  classical
  have hcard_eq : ∀ (B : Set ℕ),
      c3_divCount B m = ((Finset.Icc 1 m).filter (fun d => d ∈ B ∧ d ∣ m)).card := by
    intro B
    unfold c3_divCount
    congr 1
  rw [hcard_eq R, hcard_eq (R ∩ Set.Iic M₁), hcard_eq (R ∩ Set.Ioi M₁)]
  have hunion : (Finset.Icc 1 m).filter (fun d => d ∈ R ∧ d ∣ m) =
      (Finset.Icc 1 m).filter (fun d => d ∈ R ∩ Set.Iic M₁ ∧ d ∣ m) ∪
      (Finset.Icc 1 m).filter (fun d => d ∈ R ∩ Set.Ioi M₁ ∧ d ∣ m) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro ⟨h1, h2, h3⟩
      rcases le_or_gt d M₁ with hle | hgt
      · left; exact ⟨h1, ⟨h2, hle⟩, h3⟩
      · right; exact ⟨h1, ⟨h2, hgt⟩, h3⟩
    · rintro (⟨h1, ⟨h2, _⟩, h3⟩ | ⟨h1, ⟨h2, _⟩, h3⟩)
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, h3⟩
  have hdisj : Disjoint
      ((Finset.Icc 1 m).filter (fun d => d ∈ R ∩ Set.Iic M₁ ∧ d ∣ m))
      ((Finset.Icc 1 m).filter (fun d => d ∈ R ∩ Set.Ioi M₁ ∧ d ∣ m)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_filter, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi] at hd1 hd2
    omega
  rw [hunion]
  convert Finset.card_union_of_disjoint hdisj

lemma c6_sum_divCount_Icc_le (B : Set ℕ) (hB_pos : ∀ b ∈ B, 0 < b)
    (hsum : Summable (B.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))) (X : ℕ) :
    (∑ m ∈ Finset.Icc 1 X, (c3_divCount B m : ℝ)) ≤
      (X : ℝ) * (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b) := by
  classical
  set S_B := (Finset.Icc 1 X).filter (fun b => b ∈ B)
  have hterm : ∀ m ∈ Finset.Icc 1 X,
      (c3_divCount B m : ℝ) = ∑ b ∈ S_B, if b ∣ m then (1 : ℝ) else 0 := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hset : (Finset.Icc 1 m).filter (fun d => d ∈ B ∧ d ∣ m) = S_B.filter (fun b => b ∣ m) := by
      ext d
      simp only [S_B, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨⟨h1, le_trans h2 hm.2⟩, h3⟩, h4⟩
      · intro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
        exact ⟨⟨h1, Nat.le_of_dvd (by omega) h4⟩, h3, h4⟩
    have hc : c3_divCount B m = (S_B.filter (fun b => b ∣ m)).card := by
      rw [← hset]
      unfold c3_divCount
      congr 1
    rw [hc, Finset.sum_boole]
  calc (∑ m ∈ Finset.Icc 1 X, (c3_divCount B m : ℝ))
      = ∑ m ∈ Finset.Icc 1 X, ∑ b ∈ S_B, if b ∣ m then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl hterm
    _ = ∑ b ∈ S_B, ∑ m ∈ Finset.Icc 1 X, if b ∣ m then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ b ∈ S_B, (((Finset.Icc 1 X).filter (fun m => b ∣ m)).card : ℝ) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.sum_boole]
    _ ≤ ∑ b ∈ S_B, (X : ℝ) * ((1 : ℝ) / (b : ℝ)) := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        simp only [S_B, Finset.mem_filter, Finset.mem_Icc] at hb
        have hb_pos : 0 < b := hB_pos b hb.2
        have h1 : (((Finset.Icc 1 X).filter (fun m => b ∣ m)).card : ℝ) ≤ ((X / b : ℕ) : ℝ) := by
          exact_mod_cast c6_card_Icc_dvd_le_div b X hb_pos
        have h2 : ((X / b : ℕ) : ℝ) ≤ (X : ℝ) / (b : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hb_pos : (0 : ℝ) < (b : ℝ))]
          exact_mod_cast Nat.div_mul_le_self X b
        calc (((Finset.Icc 1 X).filter (fun m => b ∣ m)).card : ℝ)
            ≤ ((X / b : ℕ) : ℝ) := h1
          _ ≤ (X : ℝ) / (b : ℝ) := h2
          _ = (X : ℝ) * ((1 : ℝ) / (b : ℝ)) := by ring
    _ = (X : ℝ) * ∑ b ∈ S_B, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b hb => ?_)
        simp only [S_B, Finset.mem_filter] at hb
        rw [Set.indicator_of_mem hb.2]
    _ ≤ (X : ℝ) * (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsum.sum_le_tsum S_B (fun n _ => Set.indicator_apply_nonneg (fun _ => by positivity))

lemma c6_sum_divTail_hi_le (R : Set ℕ) (hR_pos : ∀ b ∈ R, 0 < b)
    (hsum : Summable (R.indicator (fun b : ℕ => (1 : ℝ) / (b : ℝ))))
    (c Δ M₁ U : ℕ) (hΔ : 0 < Δ) (hU : 0 < U) :
    (∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range U,
        (c3_divCount (R ∩ Set.Ioi M₁) (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) ≤
      (((c + Δ + 2) * U : ℕ) : ℝ) *
        (∑' b : ℕ, (R ∩ Set.Ioi M₁).indicator (fun n => (1 : ℝ) / (n : ℝ)) b) := by
  set B := R ∩ Set.Ioi M₁
  have hB_pos : ∀ b ∈ B, 0 < b := fun b hb => hR_pos b hb.1
  have hsum_B : Summable (B.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun n => Set.indicator_apply_nonneg (fun _ => by positivity))
      (fun n => ?_) hsum
    by_cases hn : n ∈ B
    · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn.1]
    · rw [Set.indicator_of_notMem hn]
      exact Set.indicator_apply_nonneg (fun _ => by positivity)
  rw [Finset.sum_comm]
  have hper_j : ∀ j ∈ Finset.range U,
      (∑ u ∈ Finset.Icc 1 U, (c3_divCount B (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) ≤
        ((((c + Δ + 2) * U : ℕ) : ℝ) *
          (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b)) *
        ((1 : ℝ) / (2 : ℝ) ^ (j + 1)) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [← Finset.sum_div]
    let ψ : ℕ → ℕ := fun u => c + u * Δ + 1 + j
    have hinj : Set.InjOn ψ ↑(Finset.Icc 1 U) := by
      intro u₁ _ u₂ _ hψ
      dsimp only [ψ] at hψ
      have hmul : u₁ * Δ = u₂ * Δ := by omega
      exact Nat.eq_of_mul_eq_mul_right hΔ hmul
    have hsub : (Finset.Icc 1 U).image ψ ⊆ Finset.Icc 1 ((c + Δ + 2) * U) := by
      intro m hm
      simp only [Finset.mem_image, Finset.mem_Icc] at hm
      rcases hm with ⟨u, ⟨hu1, hu2⟩, rfl⟩
      simp only [Finset.mem_Icc, ψ]
      constructor
      · omega
      · have h1 : c ≤ c * U := Nat.le_mul_of_pos_right c hU
        have h2 : u * Δ ≤ Δ * U := by
          calc u * Δ ≤ U * Δ := Nat.mul_le_mul_right Δ hu2
            _ = Δ * U := mul_comm U Δ
        have h3 : 1 + j ≤ 2 * U := by omega
        calc c + u * Δ + 1 + j ≤ c * U + Δ * U + 2 * U := by omega
          _ = (c + Δ + 2) * U := by ring
    have hsum_le : (∑ u ∈ Finset.Icc 1 U, (c3_divCount B (c + u * Δ + 1 + j) : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 ((c + Δ + 2) * U), (c3_divCount B m : ℝ) := by
      rw [← Finset.sum_image (f := fun m => (c3_divCount B m : ℝ)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hbound : (∑ u ∈ Finset.Icc 1 U, (c3_divCount B (c + u * Δ + 1 + j) : ℝ)) ≤
        (((c + Δ + 2) * U : ℕ) : ℝ) *
          (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b) :=
      le_trans hsum_le (c6_sum_divCount_Icc_le B hB_pos hsum_B ((c + Δ + 2) * U))
    calc (∑ u ∈ Finset.Icc 1 U, (c3_divCount B (c + u * Δ + 1 + j) : ℝ)) / (2 : ℝ) ^ (j + 1)
        ≤ ((((c + Δ + 2) * U : ℕ) : ℝ) *
            (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b)) / (2 : ℝ) ^ (j + 1) :=
          div_le_div_of_nonneg_right hbound (by positivity)
      _ = ((((c + Δ + 2) * U : ℕ) : ℝ) *
            (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b)) *
          ((1 : ℝ) / (2 : ℝ) ^ (j + 1)) := by ring
  calc (∑ j ∈ Finset.range U, ∑ u ∈ Finset.Icc 1 U,
          (c3_divCount B (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1))
      ≤ ∑ j ∈ Finset.range U,
          ((((c + Δ + 2) * U : ℕ) : ℝ) *
            (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b)) *
          ((1 : ℝ) / (2 : ℝ) ^ (j + 1)) := Finset.sum_le_sum hper_j
    _ = ((((c + Δ + 2) * U : ℕ) : ℝ) *
          (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b)) *
        (∑ j ∈ Finset.range U, (1 : ℝ) / (2 : ℝ) ^ (j + 1)) := by rw [← Finset.mul_sum]
    _ ≤ ((((c + Δ + 2) * U : ℕ) : ℝ) *
          (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b)) * 1 := by
        apply mul_le_mul_of_nonneg_left (c6_sum_inv_two_pow_le_one U)
        apply mul_nonneg (by positivity)
        exact tsum_nonneg (fun n => Set.indicator_apply_nonneg (fun _ => by positivity))
    _ = (((c + Δ + 2) * U : ℕ) : ℝ) *
          (∑' b : ℕ, B.indicator (fun n => (1 : ℝ) / (n : ℝ)) b) := mul_one _

lemma c6_divTail_nonneg (R : Set ℕ) (M : ℕ) : 0 ≤ c2_divTail R M := by
  unfold c2_divTail
  exact tsum_nonneg (fun j => by positivity)

lemma c6_divTail_le_two_pow_mul_zero (R : Set ℕ) (c : ℕ) :
    c2_divTail R c ≤ (2 : ℝ) ^ c * c2_divTail R 0 := by
  have hsp := c6_divTail_split R 0 c
  have hfin_nn : 0 ≤ ∑ j ∈ Finset.range c, (c3_divCount R (0 + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have htail_eq :
      (∑' k : ℕ, (c3_divCount R (0 + c + 1 + k) : ℝ) / (2 : ℝ) ^ (c + 1 + k)) =
        (1 / (2 : ℝ) ^ c) * c2_divTail R c := by
    unfold c2_divTail
    rw [← tsum_mul_left]
    congr 1
    ext k
    have h1 : 0 + c + 1 + k = c + 1 + k := by omega
    rw [h1, show c + 1 + k = c + (k + 1) by omega, pow_add]
    ring
  rw [htail_eq] at hsp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have hle : (1 / (2 : ℝ) ^ c) * c2_divTail R c ≤ c2_divTail R 0 := by linarith
  calc c2_divTail R c = (2 : ℝ) ^ c * ((1 / (2 : ℝ) ^ c) * c2_divTail R c) := by field_simp
    _ ≤ (2 : ℝ) ^ c * c2_divTail R 0 := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)

lemma c8_divTail_ge_of_dvd (R : Set ℕ) (M j b₀ : ℕ)
    (hb₀_mem : b₀ ∈ R) (hb₀_pos : 0 < b₀) (hdvd : b₀ ∣ M + 1 + j) :
    (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ c2_divTail R M := by
  have hle : b₀ ≤ M + 1 + j := Nat.le_of_dvd (by omega) hdvd
  have h1 : 1 ≤ c3_divCount R (M + 1 + j) := by
    unfold c3_divCount
    refine Finset.card_pos.mpr ⟨b₀, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hb₀_pos, hle⟩, hb₀_mem, hdvd⟩
  have hterm : (1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ (c3_divCount R (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1) := by
    gcongr
    exact_mod_cast h1
  refine le_trans hterm ?_
  unfold c2_divTail
  exact (c2_summable_divTail R M).le_tsum j (fun k _ => by positivity)

lemma c8_sum_divTail_lo_le (R : Set ℕ) (hR_pos : ∀ b ∈ R, 0 < b)
    (hsum : Summable (R.indicator (fun b : ℕ => (1 : ℝ) / (b : ℝ))))
    (c Δ M₁ U : ℕ) (hΔ : 0 < Δ) (_hU : 0 < U) :
    (∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range U,
      (c3_divCount (R ∩ Set.Iic M₁) (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) ≤
    (2 : ℝ) ^ c * (U : ℝ) * (∑' b : ℕ, R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b) +
      (2 : ℝ) ^ c * (M₁ : ℝ) := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 M₁).filter (fun b => b ∈ R)
  have hcnt : ∀ m : ℕ, 0 < m →
      (c3_divCount (R ∩ Set.Iic M₁) m : ℝ) = ∑ b ∈ S, if b ∣ m then (1 : ℝ) else 0 := by
    intro m hm
    have hcard : c3_divCount (R ∩ Set.Iic M₁) m = (S.filter (fun b => b ∣ m)).card := by
      unfold c3_divCount
      congr 1
      ext b
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Iic]
      constructor
      · rintro ⟨⟨hb1, _⟩, ⟨hbR, hbM⟩, hdvd⟩
        exact ⟨⟨⟨hb1, hbM⟩, hbR⟩, hdvd⟩
      · rintro ⟨⟨⟨hb1, hbM⟩, hbR⟩, hdvd⟩
        exact ⟨⟨hb1, Nat.le_of_dvd hm hdvd⟩, ⟨hbR, hbM⟩, hdvd⟩
    rw [hcard, Finset.card_filter]
    push_cast
    rfl
  have hrew : (∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range U,
      (c3_divCount (R ∩ Set.Iic M₁) (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) =
      ∑ b ∈ S, ∑ j ∈ Finset.range U,
        (((Finset.Icc 1 U).filter (fun u => b ∣ c + 1 + j + u * Δ)).card : ℝ) /
          (2 : ℝ) ^ (j + 1) := by
    have hstep1 : (∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range U,
        (c3_divCount (R ∩ Set.Iic M₁) (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) =
        ∑ u ∈ Finset.Icc 1 U, ∑ b ∈ S, ∑ j ∈ Finset.range U,
          (if b ∣ c + 1 + j + u * Δ then (1 : ℝ) else 0) / (2 : ℝ) ^ (j + 1) := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      trans (∑ j ∈ Finset.range U, ∑ b ∈ S,
          (if b ∣ c + 1 + j + u * Δ then (1 : ℝ) else 0) / (2 : ℝ) ^ (j + 1))
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hcnt (c + u * Δ + 1 + j) (by omega), Finset.sum_div]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        have heq : c + u * Δ + 1 + j = c + 1 + j + u * Δ := by omega
        rw [heq]
      · exact Finset.sum_comm
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_div, Finset.card_filter]
    push_cast
    rfl
  rw [hrew]
  have hterm : ∀ b ∈ S,
      (∑ j ∈ Finset.range U,
        (((Finset.Icc 1 U).filter (fun u => b ∣ c + 1 + j + u * Δ)).card : ℝ) /
          (2 : ℝ) ^ (j + 1)) ≤
      (2 : ℝ) ^ c * (U : ℝ) * ((1 : ℝ) / (b : ℝ)) + (2 : ℝ) ^ c := by
    intro b hbS
    have hbR : b ∈ R := (Finset.mem_filter.mp hbS).2
    have hb_pos : 0 < b := hR_pos b hbR
    let g : ℕ := b.gcd Δ
    let b' : ℕ := b / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Δ hb_pos
    have hg_dvd : g ∣ b := Nat.gcd_dvd_left b Δ
    have hbg : b' * g = b := Nat.div_mul_cancel hg_dvd
    have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb_pos hg_dvd) hg_pos
    have hbgR : (b' : ℝ) * (g : ℝ) = (b : ℝ) := by exact_mod_cast hbg
    have hgR_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hb'R_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb'_pos
    have hgR_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hfilt : (∑ j ∈ Finset.range U,
        (((Finset.Icc 1 U).filter (fun u => b ∣ c + 1 + j + u * Δ)).card : ℝ) /
          (2 : ℝ) ^ (j + 1)) =
        ∑ j ∈ (Finset.range U).filter (fun j => g ∣ c + 1 + j),
          (((Finset.Icc 1 U).filter (fun u => b ∣ c + 1 + j + u * Δ)).card : ℝ) /
            (2 : ℝ) ^ (j + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs with hgj
      · rfl
      · have h0 := (c6_card_Icc_dvd_linear b Δ U (c + 1 + j) hb_pos hΔ).1 hgj
        rw [h0]
        simp only [Nat.cast_zero, zero_div]
    rw [hfilt]
    have hle1 : (∑ j ∈ (Finset.range U).filter (fun j => g ∣ c + 1 + j),
        (((Finset.Icc 1 U).filter (fun u => b ∣ c + 1 + j + u * Δ)).card : ℝ) /
          (2 : ℝ) ^ (j + 1)) ≤
        ∑ j ∈ (Finset.range U).filter (fun j => g ∣ c + 1 + j),
          ((U : ℝ) / (b' : ℝ) + 1) * ((1 : ℝ) / (2 : ℝ) ^ (j + 1)) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hcard_nat := (c6_card_Icc_dvd_linear b Δ U (c + 1 + j) hb_pos hΔ).2
      have hcard_real : (((Finset.Icc 1 U).filter (fun u => b ∣ c + 1 + j + u * Δ)).card : ℝ) ≤
          (U : ℝ) / (b' : ℝ) + 1 := by
        have h1 : (((Finset.Icc 1 U).filter (fun u => b ∣ c + 1 + j + u * Δ)).card : ℝ) ≤
            ((U / b' : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
        have h2 : ((U / b' : ℕ) : ℝ) ≤ (U : ℝ) / (b' : ℝ) := Nat.cast_div_le
        linarith
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
      calc
        (((Finset.Icc 1 U).filter (fun u => b ∣ c + 1 + j + u * Δ)).card : ℝ) /
            (2 : ℝ) ^ (j + 1)
          ≤ ((U : ℝ) / (b' : ℝ) + 1) / (2 : ℝ) ^ (j + 1) :=
            div_le_div_of_nonneg_right hcard_real hpow_pos.le
        _ = ((U : ℝ) / (b' : ℝ) + 1) * ((1 : ℝ) / (2 : ℝ) ^ (j + 1)) := by ring
    refine le_trans hle1 ?_
    rw [← Finset.mul_sum]
    have hsumj := c5_sum_j_dvd_gcd_le c g U hg_pos
    have hcoeff_nn : 0 ≤ (U : ℝ) / (b' : ℝ) + 1 := by positivity
    have hle2 : ((U : ℝ) / (b' : ℝ) + 1) *
        (∑ j ∈ (Finset.range U).filter (fun j => g ∣ c + 1 + j), (1 : ℝ) / (2 : ℝ) ^ (j + 1)) ≤
        ((U : ℝ) / (b' : ℝ) + 1) * ((2 : ℝ) ^ c / (g : ℝ)) :=
      mul_le_mul_of_nonneg_left hsumj hcoeff_nn
    refine le_trans hle2 ?_
    have hdiv_le : (2 : ℝ) ^ c / (g : ℝ) ≤ (2 : ℝ) ^ c :=
      div_le_self (by positivity) hgR_ge1
    have hmul_eq : (U : ℝ) / (b' : ℝ) * ((2 : ℝ) ^ c / (g : ℝ)) =
        (2 : ℝ) ^ c * (U : ℝ) * ((1 : ℝ) / (b : ℝ)) := by
      rw [← hbgR]
      field_simp
    calc
      ((U : ℝ) / (b' : ℝ) + 1) * ((2 : ℝ) ^ c / (g : ℝ))
        = (U : ℝ) / (b' : ℝ) * ((2 : ℝ) ^ c / (g : ℝ)) + (2 : ℝ) ^ c / (g : ℝ) := by ring
      _ = (2 : ℝ) ^ c * (U : ℝ) * ((1 : ℝ) / (b : ℝ)) + (2 : ℝ) ^ c / (g : ℝ) := by rw [hmul_eq]
      _ ≤ (2 : ℝ) ^ c * (U : ℝ) * ((1 : ℝ) / (b : ℝ)) + (2 : ℝ) ^ c := by linarith
  have hsum_le : (∑ b ∈ S, ∑ j ∈ Finset.range U,
      (((Finset.Icc 1 U).filter (fun u => b ∣ c + 1 + j + u * Δ)).card : ℝ) /
        (2 : ℝ) ^ (j + 1)) ≤
      ∑ b ∈ S, ((2 : ℝ) ^ c * (U : ℝ) * ((1 : ℝ) / (b : ℝ)) + (2 : ℝ) ^ c) :=
    Finset.sum_le_sum hterm
  refine le_trans hsum_le ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)]
  have hS_inv : (∑ b ∈ S, (1 : ℝ) / (b : ℝ)) ≤
      ∑' b : ℕ, R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b := by
    have hS_eq : (∑ b ∈ S, (1 : ℝ) / (b : ℝ)) =
        ∑ b ∈ S, R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [Set.indicator_of_mem (Finset.mem_filter.mp hb).2]
    rw [hS_eq]
    exact hsum.sum_le_tsum S (fun n _ => Set.indicator_nonneg (fun _ _ => by positivity) n)
  have hS_card : (S.card : ℝ) ≤ (M₁ : ℝ) := by
    have h1 : S.card ≤ (Finset.Icc 1 M₁).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at h1
    have h2 : S.card ≤ M₁ := by omega
    exact_mod_cast h2
  have h1 : (2 : ℝ) ^ c * (U : ℝ) * (∑ b ∈ S, (1 : ℝ) / (b : ℝ)) ≤
      (2 : ℝ) ^ c * (U : ℝ) * (∑' b : ℕ, R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b) :=
    mul_le_mul_of_nonneg_left hS_inv (by positivity)
  have h2 : (2 : ℝ) ^ c * (S.card : ℝ) ≤ (2 : ℝ) ^ c * (M₁ : ℝ) :=
    mul_le_mul_of_nonneg_left hS_card (by positivity)
  linarith

lemma c8_sum_divTail_lt_quarter (R : Set ℕ) (hR_pos : ∀ b ∈ R, 0 < b)
    (hsum : Summable (R.indicator (fun b : ℕ => (1 : ℝ) / (b : ℝ))))
    (c Δ b₀' : ℕ) (hΔ : 0 < Δ) (hb₀' : 0 < b₀')
    (hsmall : (2 : ℝ) ^ c * (∑' b : ℕ, R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b) < 1 / 16) :
    ∃ Q : ℕ, 0 < Q ∧
      (∑ u ∈ Finset.Icc 1 (Q * b₀'), c2_divTail R (c + u * Δ)) < ((Q * b₀' : ℕ) : ℝ) / 4 := by
  have hδ1 : (0 : ℝ) < 1 / (16 * ((c + Δ + 2 : ℕ) : ℝ)) := by positivity
  have hnn : ∀ n : ℕ, 0 ≤ R.indicator (fun k : ℕ => (1 : ℝ) / (k : ℝ)) n :=
    fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  obtain ⟨M₁, hM₁⟩ := c4_exists_tail_lt hsum hnn hδ1
  have hM₁' : (∑' b : ℕ, (R ∩ Set.Ioi M₁).indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b) <
      1 / (16 * ((c + Δ + 2 : ℕ) : ℝ)) := by
    have hind : (fun b : ℕ => (R ∩ Set.Ioi M₁).indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b) =
        (Set.Ioi M₁).indicator (R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))) := by
      ext b
      rw [Set.indicator_indicator, Set.inter_comm]
    rw [hind]
    exact hM₁
  have hδ2 : (0 : ℝ) < 1 / (64 * ((c + Δ + 1 : ℕ) : ℝ)) := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hδ2 (by norm_num : ((3 : ℝ) / 4) < 1)
  let Q : ℕ := max (max 1 N₀) (16 * 2 ^ c * M₁ + 1)
  have hQ_pos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 N₀) (le_max_left _ _))
  refine ⟨Q, hQ_pos, ?_⟩
  let U : ℕ := Q * b₀'
  have hQ_le_U : Q ≤ U := Nat.le_mul_of_pos_right Q hb₀'
  have hU_pos : 0 < U := lt_of_lt_of_le hQ_pos hQ_le_U
  have hU_Rpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU_pos
  have hN₀_le_U : N₀ ≤ U := le_trans (le_trans (le_max_right 1 N₀) (le_max_left _ _)) hQ_le_U
  have hpow_lt : ((3 : ℝ) / 4) ^ U < 1 / (64 * ((c + Δ + 1 : ℕ) : ℝ)) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN₀_le_U) hN₀
  have hM₁_lt_U : 16 * 2 ^ c * M₁ < U :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hQ_le_U)
  have hM₁_real : (2 : ℝ) ^ c * (M₁ : ℝ) < (U : ℝ) / 16 := by
    have hcast : ((16 * 2 ^ c * M₁ : ℕ) : ℝ) < (U : ℝ) := by exact_mod_cast hM₁_lt_U
    push_cast at hcast
    linarith
  have hsplit : (∑ u ∈ Finset.Icc 1 U, c2_divTail R (c + u * Δ)) =
      (∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range U,
        (c3_divCount (R ∩ Set.Iic M₁) (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) +
      (∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range U,
        (c3_divCount (R ∩ Set.Ioi M₁) (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) +
      (∑ u ∈ Finset.Icc 1 U, ∑' k : ℕ,
        (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) / (2 : ℝ) ^ (U + 1 + k)) := by
    have h1 : (∑ u ∈ Finset.Icc 1 U, c2_divTail R (c + u * Δ)) =
        (∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range U,
          (c3_divCount R (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) +
        (∑ u ∈ Finset.Icc 1 U, ∑' k : ℕ,
          (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) / (2 : ℝ) ^ (U + 1 + k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      exact c6_divTail_split R (c + u * Δ) U
    rw [h1]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [c6_divCount_split_le_gt R M₁ (c + u * Δ + 1 + j)]
    push_cast
    ring
  rw [hsplit]
  have hlo : (∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range U,
      (c3_divCount (R ∩ Set.Iic M₁) (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) <
      (U : ℝ) / 16 + (U : ℝ) / 16 := by
    have hle := c8_sum_divTail_lo_le R hR_pos hsum c Δ M₁ U hΔ hU_pos
    have h1 : (2 : ℝ) ^ c * (U : ℝ) *
        (∑' b : ℕ, R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b) < (U : ℝ) / 16 := by
      have hmul := mul_lt_mul_of_pos_right hsmall hU_Rpos
      linarith
    linarith
  have hhi : (∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range U,
      (c3_divCount (R ∩ Set.Ioi M₁) (c + u * Δ + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) <
      (U : ℝ) / 16 := by
    have hle := c6_sum_divTail_hi_le R hR_pos hsum c Δ M₁ U hΔ hU_pos
    have hmul : (((c + Δ + 2) * U : ℕ) : ℝ) *
        (∑' b : ℕ, (R ∩ Set.Ioi M₁).indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b) <
        (U : ℝ) / 16 := by
      have hpos : (0 : ℝ) < (((c + Δ + 2) * U : ℕ) : ℝ) := by positivity
      have hlt := mul_lt_mul_of_pos_left hM₁' hpos
      have heq : (((c + Δ + 2) * U : ℕ) : ℝ) * (1 / (16 * ((c + Δ + 2 : ℕ) : ℝ))) = (U : ℝ) / 16 := by
        push_cast
        field_simp
      linarith
    linarith
  have htail : (∑ u ∈ Finset.Icc 1 U, ∑' k : ℕ,
      (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) / (2 : ℝ) ^ (U + 1 + k)) < (U : ℝ) / 16 := by
    have h1 : (∑ u ∈ Finset.Icc 1 U, ∑' k : ℕ,
        (c3_divCount R (c + u * Δ + U + 1 + k) : ℝ) / (2 : ℝ) ^ (U + 1 + k)) ≤
        ∑ _u ∈ Finset.Icc 1 U, (4 * ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U) := by
      refine Finset.sum_le_sum (fun u hu => ?_)
      exact c6_tsum_tail_divCount_le R c Δ U u (Finset.mem_Icc.mp hu).2
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    have hcard : U + 1 - 1 = U := by omega
    rw [hcard] at h1
    have hterm_lt : 4 * ((c + Δ + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ U < 1 / 16 := by
      have hpos : (0 : ℝ) < 4 * ((c + Δ + 1 : ℕ) : ℝ) := by positivity
      have hlt := mul_lt_mul_of_pos_left hpow_lt hpos
      have heq : 4 * ((c + Δ + 1 : ℕ) : ℝ) * (1 / (64 * ((c + Δ + 1 : ℕ) : ℝ))) = 1 / 16 := by
        field_simp
        ring
      linarith
    have hmul := mul_lt_mul_of_pos_left hterm_lt hU_Rpos
    linarith
  linarith

lemma probe_c6_sig : True := by
  have h1 := @c6_card_good_shifts_nat
  trace_state
  trivial

lemma probe_check_c4 : True := by
  have h1 := @c4_divTail_zero_eq_tsum
  have h2 := @c4_lambert_tail_le
  trace_state
  trivial

lemma probe_divTerm_def : True := by
  have h1 := @c4_divTerm
  have h2 := @c2_summable_divTerm_prod
  have h3 := @c1_lambertTerm
  trace_state
  trivial

lemma probe_defs (A : Set ℕ) (m n : ℕ) :
    c4_divTerm A m n = c4_divTerm A m n ∧ c1_lambertTerm n = c1_lambertTerm n := by
  dsimp only [c4_divTerm, c1_lambertTerm]
  trace_state
  exact ⟨rfl, rfl⟩

lemma c9_divTail_ge_one_of_good_shift (R : Set ℕ) (c Δ u b₀ j : ℕ)
    (hb₀_mem : b₀ ∈ R) (hb₀_pos : 0 < b₀)
    (hdvd : b₀ ∣ c + u * Δ + 1 + j)
    (hlt : c2_divTail R c < (1 : ℝ) / (2 : ℝ) ^ (j + 1))
    (hint : ∃ k : ℤ, c2_divTail R (c + u * Δ) - c2_divTail R c = (k : ℝ)) :
    (1 : ℝ) ≤ c2_divTail R (c + u * Δ) := by
  have hge := c8_divTail_ge_of_dvd R (c + u * Δ) j b₀ hb₀_mem hb₀_pos hdvd
  obtain ⟨k, hk⟩ := hint
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_zpos : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk_ge1 : (1 : ℤ) ≤ k := by omega
  have hk_rge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hnn : 0 ≤ c2_divTail R c := c6_divTail_nonneg R c
  linarith

lemma c9_exists_Delta_R_b0 (A : Set ℕ) (hA_inf : A.Infinite)
    (hA_pos : ∀ a ∈ A, 0 < a)
    (hsum : Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))))
    (c Δ₀ : ℕ) (hΔ₀ : 0 < Δ₀) (Nmin : ℕ) :
    ∃ Δ b₀ : ℕ, 0 < Δ ∧ Δ₀ ∣ Δ ∧
      b₀ ∈ {a ∈ A | ¬ a ∣ Δ} ∧
      (∀ b ∈ {a ∈ A | ¬ a ∣ Δ}, b₀ ≤ b) ∧
      Nmin < b₀ ∧
      (2 : ℝ) ^ c *
        (∑' b : ℕ, {a ∈ A | ¬ a ∣ Δ}.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) b) <
        1 / 16 := by
  classical
  let f : ℕ → ℝ := A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by
    by_cases hn : n ∈ A
    · simp only [f, Set.indicator_of_mem hn]
      positivity
    · simp only [f, Set.indicator_of_notMem hn]
      exact le_rfl
  have hδ : (0 : ℝ) < 1 / (16 * (2 : ℝ) ^ c) := by positivity
  obtain ⟨M, hM⟩ := c4_exists_tail_lt hsum hf_nn hδ
  let N₀ : ℕ := max M Nmin
  let Δ : ℕ := Δ₀ * N₀.factorial
  have hΔ_pos : 0 < Δ := Nat.mul_pos hΔ₀ (Nat.factorial_pos N₀)
  have hΔ₀_dvd : Δ₀ ∣ Δ := dvd_mul_right Δ₀ N₀.factorial
  let R : Set ℕ := {a ∈ A | ¬ a ∣ Δ}
  have hR_gt : ∀ b ∈ R, N₀ < b := by
    intro b ⟨hbA, hb_ndvd⟩
    by_contra hle
    have hb_le : b ≤ N₀ := Nat.le_of_not_lt hle
    have hb_dvd_fac : b ∣ N₀.factorial := Nat.dvd_factorial (hA_pos b hbA) hb_le
    exact hb_ndvd (dvd_mul_of_dvd_right hb_dvd_fac Δ₀)
  have hfin_dvd : {n : ℕ | n ∣ Δ}.Finite := by
    apply (Set.finite_Iic Δ).subset
    intro n hn
    exact Nat.le_of_dvd hΔ_pos hn
  have hR_inf : R.Infinite := by
    have hdiff : (A \ {n : ℕ | n ∣ Δ}).Infinite := hA_inf.diff hfin_dvd
    exact hdiff
  have hR_ne : ∃ b, b ∈ R := hR_inf.nonempty
  let b₀ : ℕ := Nat.find hR_ne
  have hb₀_mem : b₀ ∈ R := Nat.find_spec hR_ne
  have hb₀_min : ∀ b ∈ R, b₀ ≤ b := fun b hb => Nat.find_min' hR_ne hb
  have hb₀_gt : Nmin < b₀ := lt_of_le_of_lt (le_max_right M Nmin) (hR_gt b₀ hb₀_mem)
  have hle_ind : ∀ n : ℕ, R.indicator (fun k : ℕ => (1 : ℝ) / (k : ℝ)) n ≤
      (Set.Ioi M).indicator f n := by
    intro n
    by_cases hn : n ∈ R
    · have hnA : n ∈ A := hn.1
      have hnM : n ∈ Set.Ioi M := lt_of_le_of_lt (le_max_left M Nmin) (hR_gt n hn)
      simp only [Set.indicator_of_mem hn, Set.indicator_of_mem hnM, f, Set.indicator_of_mem hnA]
      exact le_rfl
    · simp only [Set.indicator_of_notMem hn]
      by_cases hnM : n ∈ Set.Ioi M
      · simp only [Set.indicator_of_mem hnM]
        exact hf_nn n
      · simp only [Set.indicator_of_notMem hnM]
        exact le_rfl
  have hR_nn : ∀ n : ℕ, 0 ≤ R.indicator (fun k : ℕ => (1 : ℝ) / (k : ℝ)) n := by
    intro n
    by_cases hn : n ∈ R
    · simp only [Set.indicator_of_mem hn]
      positivity
    · simp only [Set.indicator_of_notMem hn]
      exact le_rfl
  have hsum_Ioi : Summable ((Set.Ioi M).indicator f) := hsum.indicator (Set.Ioi M)
  have hsum_R : Summable (R.indicator (fun k : ℕ => (1 : ℝ) / (k : ℝ))) :=
    Summable.of_nonneg_of_le hR_nn hle_ind hsum_Ioi
  have htsum_le : (∑' b : ℕ, R.indicator (fun k : ℕ => (1 : ℝ) / (k : ℝ)) b) ≤
      ∑' n : ℕ, (Set.Ioi M).indicator f n :=
    hsum_R.tsum_le_tsum hle_ind hsum_Ioi
  have htsum_lt : (∑' b : ℕ, R.indicator (fun k : ℕ => (1 : ℝ) / (k : ℝ)) b) <
      1 / (16 * (2 : ℝ) ^ c) := lt_of_le_of_lt htsum_le hM
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have hmul : (2 : ℝ) ^ c * (∑' b : ℕ, R.indicator (fun k : ℕ => (1 : ℝ) / (k : ℝ)) b) <
      (2 : ℝ) ^ c * (1 / (16 * (2 : ℝ) ^ c)) :=
    mul_lt_mul_of_pos_left htsum_lt hpow_pos
  have hsimp : (2 : ℝ) ^ c * (1 / (16 * (2 : ℝ) ^ c)) = 1 / 16 := by
    field_simp
  refine ⟨Δ, b₀, hΔ_pos, hΔ₀_dvd, hb₀_mem, hb₀_min, hb₀_gt, ?_⟩
  linarith

lemma c9_factor_two_pow_odd (q : ℕ) (hq : 0 < q) :
    ∃ c q₀ : ℕ, 0 < q₀ ∧ Odd q₀ ∧ q = 2 ^ c * q₀ := by
  induction q using Nat.strong_induction_on with
  | h n ih =>
    by_cases heven : Even n
    · obtain ⟨k, hk⟩ := heven
      have hk_pos : 0 < k := by omega
      have hk_lt : k < n := by omega
      obtain ⟨c, q₀, hq0_pos, hq0_odd, hkeq⟩ := ih k hk_lt hk_pos
      refine ⟨c + 1, q₀, hq0_pos, hq0_odd, ?_⟩
      rw [pow_succ', mul_assoc, ← hkeq]
      omega
    · refine ⟨0, n, hq, Nat.not_even_iff_odd.mp heven, ?_⟩
      simp only [pow_zero, one_mul]

lemma c9_two_pow_mul_four_div_lt (c b₀ j : ℕ) (hj : j + c + 4 ≤ b₀) :
    (2 : ℝ) ^ c * (4 / (2 : ℝ) ^ b₀) < (1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
  have hlt : (2 : ℝ) ^ (c + 2 + (j + 1)) < (2 : ℝ) ^ b₀ :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have h22 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  have hpow : (2 : ℝ) ^ c * 4 * (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (c + 2 + (j + 1)) := by
    rw [h22, ← pow_add (2 : ℝ) c 2, ← pow_add (2 : ℝ) (c + 2) (j + 1)]
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ b₀ := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have h1 : (2 : ℝ) ^ c * 4 * (2 : ℝ) ^ (j + 1) < (2 : ℝ) ^ b₀ := by
    rw [hpow]
    exact hlt
  have hmul : (2 : ℝ) ^ c * (4 / (2 : ℝ) ^ b₀) * (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ b₀ =
      (2 : ℝ) ^ c * 4 * (2 : ℝ) ^ (j + 1) := by
    calc (2 : ℝ) ^ c * (4 / (2 : ℝ) ^ b₀) * (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ b₀
        = (2 : ℝ) ^ c * (4 / (2 : ℝ) ^ b₀ * (2 : ℝ) ^ b₀) * (2 : ℝ) ^ (j + 1) := by ring
      _ = (2 : ℝ) ^ c * 4 * (2 : ℝ) ^ (j + 1) := by rw [div_mul_cancel₀ (4 : ℝ) (ne_of_gt hpos1)]
  have h2 : (2 : ℝ) ^ c * (4 / (2 : ℝ) ^ b₀) * (2 : ℝ) ^ (j + 1) < 1 := by
    nlinarith
  have hcancel : (1 : ℝ) / (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 1) = 1 :=
    div_mul_cancel₀ (1 : ℝ) (ne_of_gt hpos2)
  nlinarith

lemma c9_j_bound_of_b0_gt (c b₀ j : ℕ) (hb₀ : 4 * c + 20 < b₀)
    (hj : j ∈ Finset.range (3 * b₀ / 4)) : j + c + 4 ≤ b₀ := by
  have hj_lt : j < 3 * b₀ / 4 := Finset.mem_range.mp hj
  omega

lemma c9_small_of_divTail_le (R : Set ℕ) (c b₀ : ℕ)
    (hb₀ : 4 * c + 20 < b₀)
    (hle : c2_divTail R c ≤ (2 : ℝ) ^ c * (4 / (2 : ℝ) ^ b₀)) :
    ∀ j ∈ Finset.range (3 * b₀ / 4), c2_divTail R c < (1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
  intro j hj
  exact lt_of_le_of_lt hle
    (c9_two_pow_mul_four_div_lt c b₀ j (c9_j_bound_of_b0_gt c b₀ j hb₀ hj))

lemma c9_b0_div_gcd_ge_two (b₀ Δ : ℕ) (hb₀ : 0 < b₀) (hndvd : ¬ b₀ ∣ Δ) :
    2 ≤ b₀ / b₀.gcd Δ := by
  have hgcd_dvd : b₀.gcd Δ ∣ b₀ := Nat.gcd_dvd_left b₀ Δ
  have hgcd_pos : 0 < b₀.gcd Δ := Nat.gcd_pos_of_pos_left Δ hb₀
  have hmul : b₀.gcd Δ * (b₀ / b₀.gcd Δ) = b₀ := Nat.mul_div_cancel' hgcd_dvd
  by_contra hlt
  have hq_pos : 0 < b₀ / b₀.gcd Δ := Nat.div_pos (Nat.le_of_dvd hb₀ hgcd_dvd) hgcd_pos
  have hq_eq : b₀ / b₀.gcd Δ = 1 := by omega
  rw [hq_eq, mul_one] at hmul
  have hdvd : b₀ ∣ Δ := by
    rw [← hmul]
    exact Nat.gcd_dvd_right b₀ Δ
  exact hndvd hdvd

lemma c9_sum_divTail_ge_half (R : Set ℕ) (b₀ Δ c Q : ℕ)
    (hb₀_mem : b₀ ∈ R) (hb₀_pos : 0 < b₀) (hΔ_pos : 0 < Δ) (hndvd : ¬ b₀ ∣ Δ)
    (hsmall : ∀ j ∈ Finset.range (3 * b₀ / 4), c2_divTail R c < (1 : ℝ) / (2 : ℝ) ^ (j + 1))
    (hint : ∀ u ∈ Finset.Icc 1 (Q * (b₀ / b₀.gcd Δ)),
      ∃ k : ℤ, c2_divTail R (c + u * Δ) - c2_divTail R c = (k : ℝ)) :
    ((Q * (b₀ / b₀.gcd Δ) : ℕ) : ℝ) / 2 ≤
      ∑ u ∈ Finset.Icc 1 (Q * (b₀ / b₀.gcd Δ)), c2_divTail R (c + u * Δ) := by
  let b₀' := b₀ / b₀.gcd Δ
  let U := Q * b₀'
  let S := (Finset.Icc 1 U).filter
    (fun u => ∃ j ∈ Finset.range (3 * b₀ / 4), b₀ ∣ c + u * Δ + (j + 1))
  have hcard : U ≤ 2 * S.card := c6_card_good_shifts_nat b₀ Δ c Q hb₀_pos hΔ_pos hndvd
  have hS_sub : S ⊆ Finset.Icc 1 U := Finset.filter_subset _ _
  have hge1 : ∀ u ∈ S, (1 : ℝ) ≤ c2_divTail R (c + u * Δ) := by
    intro u hu
    have hu_mem : u ∈ Finset.Icc 1 U := hS_sub hu
    have hu_prop : ∃ j ∈ Finset.range (3 * b₀ / 4), b₀ ∣ c + u * Δ + (j + 1) :=
      (Finset.mem_filter.mp hu).2
    obtain ⟨j, hj_mem, hdvd⟩ := hu_prop
    have hdvd' : b₀ ∣ c + u * Δ + 1 + j := by
      have heq : c + u * Δ + 1 + j = c + u * Δ + (j + 1) := by omega
      rw [heq]
      exact hdvd
    exact c9_divTail_ge_one_of_good_shift R c Δ u b₀ j hb₀_mem hb₀_pos hdvd'
      (hsmall j hj_mem) (hint u hu_mem)
  have hsum_S : (S.card : ℝ) ≤ ∑ u ∈ S, c2_divTail R (c + u * Δ) := by
    calc (S.card : ℝ) = ∑ _u ∈ S, (1 : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ S, c2_divTail R (c + u * Δ) := Finset.sum_le_sum hge1
  have hsum_le : ∑ u ∈ S, c2_divTail R (c + u * Δ) ≤
      ∑ u ∈ Finset.Icc 1 U, c2_divTail R (c + u * Δ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hS_sub
    intro u _ _
    exact c6_divTail_nonneg R (c + u * Δ)
  have hcard_r : (U : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hcard
  linarith

lemma c9_contradiction_from_bounds (R : Set ℕ) (b₀ Δ c Q : ℕ)
    (hb₀_mem : b₀ ∈ R) (hb₀_pos : 0 < b₀) (hΔ_pos : 0 < Δ) (hndvd : ¬ b₀ ∣ Δ)
    (hQ_pos : 0 < Q)
    (hsmall : ∀ j ∈ Finset.range (3 * b₀ / 4), c2_divTail R c < (1 : ℝ) / (2 : ℝ) ^ (j + 1))
    (hint : ∀ u ∈ Finset.Icc 1 (Q * (b₀ / b₀.gcd Δ)),
      ∃ k : ℤ, c2_divTail R (c + u * Δ) - c2_divTail R c = (k : ℝ))
    (hupper : ∑ u ∈ Finset.Icc 1 (Q * (b₀ / b₀.gcd Δ)), c2_divTail R (c + u * Δ) <
      ((Q * (b₀ / b₀.gcd Δ) : ℕ) : ℝ) / 4) :
    False := by
  have hlower := c9_sum_divTail_ge_half R b₀ Δ c Q hb₀_mem hb₀_pos hΔ_pos hndvd hsmall hint
  have hb₀'_ge : 2 ≤ b₀ / b₀.gcd Δ := c9_b0_div_gcd_ge_two b₀ Δ hb₀_pos hndvd
  have hU_pos : (0 : ℝ) < ((Q * (b₀ / b₀.gcd Δ) : ℕ) : ℝ) := by
    have hnat : 0 < Q * (b₀ / b₀.gcd Δ) := Nat.mul_pos hQ_pos (by omega)
    exact_mod_cast hnat
  linarith

lemma c11_exists_rat_pos_den {x : ℝ} (h : ¬ Irrational x) :
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧ x = (p : ℝ) / (q : ℝ) := by
  unfold Irrational at h
  push_neg at h
  rcases h with ⟨r, rfl⟩
  refine ⟨r.num, r.den, r.den_pos, ?_⟩
  rw [Rat.cast_def]

lemma probe_sig_b : True := by
  have h_ex := @c9_exists_Delta_R_b0
  have h_fac := @c9_factor_two_pow_odd
  have h_sm := @c9_small_of_divTail_le
  have h_ge := @c9_sum_divTail_ge_half
  have h_contra := @c9_contradiction_from_bounds
  have h_c2 := @c6_divTail_le_two_pow_mul_zero
  trace_state
  trivial

lemma c11_rat_pos_den {x : ℝ} (h : ¬ Irrational x) :
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧ x = (p : ℝ) / (q : ℝ) := by
  rw [Irrational, Set.mem_range, not_not] at h
  rcases h with ⟨r, rfl⟩
  refine ⟨r.num, r.den, r.den_pos, ?_⟩
  rw [Rat.cast_def]

lemma p_c8_sum_divTail_lt_quarter : True := by
  have h := @c8_sum_divTail_lt_quarter
  trace_state
  trivial

lemma p_c9_exists_Delta_R_b0 : True := by
  have h := @c9_exists_Delta_R_b0
  trace_state
  trivial

lemma p_c9_contradiction_from_bounds : True := by
  have h := @c9_contradiction_from_bounds
  trace_state
  trivial

lemma p2_c9_exists_Delta_R_b0 : True := by
  have h := @c9_exists_Delta_R_b0
  trace_state
  trivial

lemma p2_c9_contradiction_from_bounds : True := by
  have h := @c9_contradiction_from_bounds
  trace_state
  trivial

lemma probe_unfold_defs (A : Set ℕ) (m n : ℕ) :
    c1_lambertTerm n = c1_lambertTerm n ∧ c4_divTerm A m n = c4_divTerm A m n := by
  dsimp only [c1_lambertTerm, c4_divTerm]
  trace_state
  exact ⟨rfl, rfl⟩

lemma c12_tsum_divTerm_over_m (A : Set ℕ) (n : ℕ) :
    (∑' m : ℕ, c4_divTerm A m n) = A.indicator c1_lambertTerm n := by
  by_cases hA : n ∈ A
  · by_cases hn : 0 < n
    · rw [Set.indicator_of_mem hA]
      unfold c1_lambertTerm
      rw [if_pos hn, ← c4_tsum_inv_two_pow_mul n hn]
      have hinj : Function.Injective (fun k : ℕ => (k + 1) * n) := by
        intro k1 k2 h
        have h' : k1 + 1 = k2 + 1 := Nat.eq_of_mul_eq_mul_right hn h
        omega
      have hsupp : Function.support (fun m : ℕ => c4_divTerm A m n) ⊆
          Set.range (fun k : ℕ => (k + 1) * n) := by
        intro m hm
        simp only [Function.mem_support, ne_eq] at hm
        unfold c4_divTerm at hm
        by_cases hc : n ∈ A ∧ 0 < n ∧ 0 < m ∧ n ∣ m
        · rcases hc.2.2.2 with ⟨q, hq⟩
          have hq_pos : 0 < q := by
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · simp only [mul_zero] at hq; omega
            · exact hqp
          refine ⟨q - 1, ?_⟩
          dsimp only
          have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq_pos
          rw [hq1, mul_comm, ← hq]
        · rw [if_neg hc] at hm
          exact False.elim (hm rfl)
      rw [← hinj.tsum_eq hsupp]
      congr 1
      funext k
      unfold c4_divTerm
      rw [if_pos ⟨hA, hn, Nat.mul_pos (Nat.succ_pos k) hn, dvd_mul_left n (k + 1)⟩]
    · rw [Set.indicator_of_mem hA]
      unfold c1_lambertTerm
      rw [if_neg hn]
      have hzero : ∀ m : ℕ, c4_divTerm A m n = 0 := by
        intro m; unfold c4_divTerm; rw [if_neg (fun h => hn h.2.1)]
      simp only [hzero, tsum_zero]
  · rw [Set.indicator_of_notMem hA]
    have hzero : ∀ m : ℕ, c4_divTerm A m n = 0 := by
      intro m; unfold c4_divTerm; rw [if_neg (fun h => hA h.1)]
    simp only [hzero, tsum_zero]

def c12_OpenCoreProp : Prop :=
  ∀ (A : Set ℕ), A.Infinite → (∀ n ∈ A, 0 < n) →
    ¬ Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))) →
    Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1))

lemma c13_lambert_tsum_eq_divTail_zero (A : Set ℕ) :
    (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) = c2_divTail A 0 := by
  rw [c1_tsum_subtype_eq_indicator]
  simp_rw [← c12_tsum_divTerm_over_m A]
  have hprod := c2_summable_divTerm_prod A
  have hm : ∀ m, Summable (fun n => c4_divTerm A m n) := fun m => c4_summable_divTerm_over_n A m
  have hn : ∀ n, Summable (fun m => c4_divTerm A m n) := fun n =>
    hprod.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hcomm := Summable.tsum_comm' hprod hm hn
  rw [hcomm]
  simp_rw [c4_tsum_divTerm_over_n A]
  rw [c4_divTail_zero_eq_tsum]

theorem c13_irrational_of_pos_summable_inv (A : Set ℕ) (hA : A.Infinite)
    (hpos : ∀ n ∈ A, 0 < n)
    (hsum : Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))) :
    Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  by_contra hrat
  rw [Irrational, not_not] at hrat
  rcases hrat with ⟨r, hr⟩
  have hsum_r : ∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m = (r : ℝ) := by
    rw [← c4_divTail_zero_eq_tsum A, ← c13_lambert_tsum_eq_divTail_zero A, hr]
  obtain ⟨c, q₀, hq₀_pos, hq₀_odd, hden⟩ :=
    c9_factor_two_pow_odd r.den (Nat.pos_of_ne_zero r.den_nz)
  obtain ⟨Δ₀, hΔ₀_pos, hdvd0⟩ := c4_exists_pow_sub_one_dvd q₀ hq₀_pos hq₀_odd
  obtain ⟨Δ, b₀, hΔ_pos, hΔ_dvd, hb₀_mem, hR_ge, hb₀_gt, hsmall_sum⟩ :=
    c9_exists_Delta_R_b0 A hA hpos hsum c Δ₀ hΔ₀_pos (4 * c + 20)
  set R : Set ℕ := {a ∈ A | ¬ a ∣ Δ}
  have hb₀_pos : 0 < b₀ := hpos b₀ hb₀_mem.1
  have hb₀_ndvd : ¬ b₀ ∣ Δ := hb₀_mem.2
  have hR_pos : ∀ b ∈ R, 0 < b := fun b hb => hpos b hb.1
  have hR_sum : Summable (R.indicator (fun b : ℕ => (1 : ℝ) / (b : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_) hsum
    · by_cases hb : b ∈ R
      · rw [Set.indicator_of_mem hb]
        positivity
      · rw [Set.indicator_of_notMem hb]
    · by_cases hb : b ∈ R
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb.1]
      · rw [Set.indicator_of_notMem hb]
        by_cases hbA : b ∈ A
        · rw [Set.indicator_of_mem hbA]
          positivity
        · rw [Set.indicator_of_notMem hbA]
  have hdiv_c_le : c2_divTail R c ≤ (2 : ℝ) ^ c * c2_divTail R 0 := by
    rw [c4_divTail_zero_eq_tsum R]
    have h2 := c2_two_pow_mul_tsum_divCount R c
    have hnn : (0 : ℝ) ≤ ((∑ i ∈ Finset.range (c + 1), c3_divCount R i * 2 ^ (c - i) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hdiv_zero_le : c2_divTail R 0 ≤ 4 / (2 : ℝ) ^ b₀ := by
    rw [← c13_lambert_tsum_eq_divTail_zero R, c1_tsum_subtype_eq_indicator R]
    exact c4_lambert_tail_le R b₀ (by omega) hR_ge
  have hdiv_le : c2_divTail R c ≤ (2 : ℝ) ^ c * (4 / (2 : ℝ) ^ b₀) :=
    le_trans hdiv_c_le (mul_le_mul_of_nonneg_left hdiv_zero_le (by positivity))
  have hsmall : ∀ j ∈ Finset.range (3 * b₀ / 4), c2_divTail R c < (1 : ℝ) / (2 : ℝ) ^ (j + 1) :=
    c9_small_of_divTail_le R c b₀ hb₀_gt hdiv_le
  have hb₀'_ge2 : 2 ≤ b₀ / b₀.gcd Δ := c9_b0_div_gcd_ge_two b₀ Δ hb₀_pos hb₀_ndvd
  obtain ⟨Q, hQ_pos, hupper⟩ :=
    c8_sum_divTail_lt_quarter R hR_pos hR_sum c Δ (b₀ / b₀.gcd Δ) hΔ_pos (by omega) hsmall_sum
  have hint : ∀ u ∈ Finset.Icc 1 (Q * (b₀ / b₀.gcd Δ)),
      ∃ k : ℤ, c2_divTail R (c + u * Δ) - c2_divTail R c = (k : ℝ) :=
    fun u _ => c5_divTail_R_sub_int_of_rat A r c q₀ Δ₀ hq₀_pos hden hdvd0 hsum_r Δ u hΔ_dvd
  exact c9_contradiction_from_bounds R b₀ Δ c Q hb₀_mem hb₀_pos hΔ_pos hb₀_ndvd hQ_pos hsmall hint hupper

lemma c13_target_of_open_gap (h_open : c12_OpenCoreProp) :
    True ↔ ∀ (A : Set ℕ), A.Infinite →
      Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  apply c2_target_of_pos_sets
  intro A hA hpos
  by_cases hsum : Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))
  · exact c13_irrational_of_pos_summable_inv A hA hpos hsum
  · exact h_open A hA hpos hsum

lemma c13_target_iff_open_gap :
    (True ↔ ∀ (A : Set ℕ), A.Infinite →
      Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1))) ↔ c12_OpenCoreProp := by
  constructor
  · intro h A hA _ _
    exact (h.mp trivial) A hA
  · exact c13_target_of_open_gap

lemma c13_infinite_of_not_summable_indicator {f : ℕ → ℝ} (A : Set ℕ)
    (hns : ¬ Summable (A.indicator f)) : A.Infinite := by
  intro hfin
  apply hns
  refine summable_of_ne_finset_zero (s := hfin.toFinset) ?_
  intro n hn
  have hnot : n ∉ A := fun hmem => hn (hfin.mem_toFinset.mpr hmem)
  exact Set.indicator_of_notMem hnot f

def c13_DivTailOpenCoreProp : Prop :=
  ∀ (A : Set ℕ), (∀ n ∈ A, 0 < n) →
    ¬ Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))) →
    Irrational (c2_divTail A 0)

lemma c13_openCore_iff_divTail : c12_OpenCoreProp ↔ c13_DivTailOpenCoreProp := by
  constructor
  · intro h A hpos hns
    rw [← c13_lambert_tsum_eq_divTail_zero A]
    exact h A (c13_infinite_of_not_summable_indicator A hns) hpos hns
  · intro h A _ hpos hns
    rw [c13_lambert_tsum_eq_divTail_zero A]
    exact h A hpos hns

lemma c13_target_iff_divTail_open_gap :
    (True ↔ ∀ (A : Set ℕ), A.Infinite →
      Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1))) ↔ c13_DivTailOpenCoreProp :=
  c13_target_iff_open_gap.trans c13_openCore_iff_divTail

lemma probe_c3_def : True := by
  have _ := @c3_divCount
  trivial

lemma c14_lambert_tsum_sdiff_zero (A : Set ℕ) :
    (∑' (n : (A \ {0} : Set ℕ)), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) =
    ∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1) := by
  rw [tsum_subtype (A \ {0}) (fun n : ℕ => (1 : ℝ) / ((2 : ℝ) ^ n - 1)),
      tsum_subtype A (fun n : ℕ => (1 : ℝ) / ((2 : ℝ) ^ n - 1))]
  apply tsum_congr
  intro n
  by_cases h0 : n = 0
  · subst h0
    have hnot : (0 : ℕ) ∉ (A \ {0} : Set ℕ) := fun h => h.2 rfl
    rw [Set.indicator_of_notMem hnot]
    by_cases hA : (0 : ℕ) ∈ A
    · rw [Set.indicator_of_mem hA, pow_zero, sub_self, div_zero]
    · rw [Set.indicator_of_notMem hA]
  · by_cases hA : n ∈ A
    · have hmem : n ∈ (A \ {0} : Set ℕ) := ⟨hA, h0⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hA]
    · have hnot : n ∉ (A \ {0} : Set ℕ) := fun h => hA h.1
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hA]

lemma c14_summable_inv_sdiff_zero (A : Set ℕ)
    (hsum : Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))) :
    Summable ((A \ {0} : Set ℕ).indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))) := by
  have heq : (A \ {0} : Set ℕ).indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) =
      A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
    funext n
    by_cases h0 : n = 0
    · subst h0
      have hnot : (0 : ℕ) ∉ (A \ {0} : Set ℕ) := fun h => h.2 rfl
      rw [Set.indicator_of_notMem hnot]
      by_cases hA : (0 : ℕ) ∈ A
      · rw [Set.indicator_of_mem hA, Nat.cast_zero, div_zero]
      · rw [Set.indicator_of_notMem hA]
    · by_cases hA : n ∈ A
      · have hmem : n ∈ (A \ {0} : Set ℕ) := ⟨hA, h0⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hA]
      · have hnot : n ∉ (A \ {0} : Set ℕ) := fun h => hA h.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hA]
  rw [heq]
  exact hsum

theorem c14_irrational_of_summable_inv (A : Set ℕ) (hA : A.Infinite)
    (hsum : Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))) :
    Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  rw [← c14_lambert_tsum_sdiff_zero A]
  exact c13_irrational_of_pos_summable_inv (A \ {0})
    (hA.sdiff (Set.finite_singleton 0))
    (fun n hn => Nat.pos_of_ne_zero hn.2)
    (c14_summable_inv_sdiff_zero A hsum)

theorem c14_irrational_divTail_zero_of_summable_inv (A : Set ℕ) (hA : A.Infinite)
    (hsum : Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))) :
    Irrational (c2_divTail A 0) := by
  rw [← c13_lambert_tsum_eq_divTail_zero A]
  exact c14_irrational_of_summable_inv A hA hsum

theorem c14_irrational_tsum_divCount_of_summable_inv (A : Set ℕ) (hA : A.Infinite)
    (hsum : Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))) :
    Irrational (∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m) := by
  rw [← c4_divTail_zero_eq_tsum A]
  exact c14_irrational_divTail_zero_of_summable_inv A hA hsum

lemma c14_not_summable_filter_not_dvd (A : Set ℕ) (Δ : ℕ) (hΔ : 0 < Δ)
    (hns : ¬ Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))) :
    ¬ Summable ({a ∈ A | ¬ a ∣ Δ}.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))) := by
  intro hR
  apply hns
  have hD_sub : {a ∈ A | a ∣ Δ} ⊆ (Δ.divisors : Set ℕ) := by
    intro a ha
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨ha.2, hΔ.ne'⟩
  have hD_fin : ({a ∈ A | a ∣ Δ} : Set ℕ).Finite :=
    (Finset.finite_toSet Δ.divisors).subset hD_sub
  have hD : Summable ({a ∈ A | a ∣ Δ}.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))) := by
    refine summable_of_ne_finset_zero (s := hD_fin.toFinset) ?_
    intro n hn
    have hnot : n ∉ ({a ∈ A | a ∣ Δ} : Set ℕ) := by
      intro hmem
      exact hn ((Set.Finite.mem_toFinset hD_fin).mpr hmem)
    exact Set.indicator_of_notMem hnot _
  have hsum : Summable (fun n : ℕ =>
      {a ∈ A | ¬ a ∣ Δ}.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) n +
      {a ∈ A | a ∣ Δ}.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) n) := hR.add hD
  refine hsum.congr ?_
  intro n
  by_cases hA : n ∈ A
  · by_cases hd : n ∣ Δ
    · have h1 : n ∉ ({a ∈ A | ¬ a ∣ Δ} : Set ℕ) := fun h => h.2 hd
      have h2 : n ∈ ({a ∈ A | a ∣ Δ} : Set ℕ) := ⟨hA, hd⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hA, zero_add]
    · have h1 : n ∈ ({a ∈ A | ¬ a ∣ Δ} : Set ℕ) := ⟨hA, hd⟩
      have h2 : n ∉ ({a ∈ A | a ∣ Δ} : Set ℕ) := fun h => hd h.2
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem hA, add_zero]
  · have h1 : n ∉ ({a ∈ A | ¬ a ∣ Δ} : Set ℕ) := fun h => hA h.1
    have h2 : n ∉ ({a ∈ A | a ∣ Δ} : Set ℕ) := fun h => hA h.1
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem hA, add_zero]

lemma c14_exists_finset_sum_inv_ge (R : Set ℕ)
    (hns : ¬ Summable (R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))) (M : ℝ) :
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ R ∧ M ≤ ∑ b ∈ F, (1 : ℝ) / (b : ℝ) := by
  classical
  have hnn : ∀ n : ℕ, 0 ≤ R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) n := by
    intro n
    by_cases hn : n ∈ R
    · rw [Set.indicator_of_mem hn]
      positivity
    · rw [Set.indicator_of_notMem hn]
  by_contra h
  have hlt : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ R → ∑ b ∈ F, (1 : ℝ) / (b : ℝ) ≤ M := by
    intro F hF
    exact le_of_not_ge (fun hge => h ⟨F, hF, hge⟩)
  apply hns
  refine summable_of_sum_le hnn (c := M) ?_
  intro s
  let F := s.filter (fun n => n ∈ R)
  have hsub : (↑F : Set ℕ) ⊆ R := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_filter] at hn
    exact hn.2
  have heq1 : ∑ i ∈ F, R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) i =
      ∑ i ∈ s, R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) i := by
    refine Finset.sum_subset (Finset.filter_subset _ s) ?_
    intro n hns_mem hnF
    have hnot : n ∉ R := fun hnR => hnF (Finset.mem_filter.mpr ⟨hns_mem, hnR⟩)
    exact Set.indicator_of_notMem hnot _
  have heq2 : ∑ i ∈ F, R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)) i =
      ∑ b ∈ F, (1 : ℝ) / (b : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro b hb
    exact Set.indicator_of_mem (Finset.mem_filter.mp hb).2 _
  rw [← heq1, heq2]
  exact hlt F hsub

lemma c14_exists_pos_finset_sum_inv_ge (R : Set ℕ)
    (hns : ¬ Summable (R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ)))) (M : ℝ) :
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ R ∧ (∀ b ∈ F, 0 < b) ∧
      M ≤ ∑ b ∈ F, (1 : ℝ) / (b : ℝ) := by
  obtain ⟨F, hFR, hM⟩ := c14_exists_finset_sum_inv_ge R hns M
  refine ⟨F.erase 0, ?_, ?_, ?_⟩
  · intro b hb
    exact hFR (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hb)))
  · intro b hb
    exact Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hb)
  · have heq : ∑ b ∈ F.erase 0, (1 : ℝ) / (b : ℝ) = ∑ b ∈ F, (1 : ℝ) / (b : ℝ) := by
      refine Finset.sum_subset (Finset.erase_subset 0 F) ?_
      intro b hb hnot
      have hb0 : b = 0 := by
        by_contra hne
        exact hnot (Finset.mem_erase.mpr ⟨hne, hb⟩)
      rw [hb0, Nat.cast_zero, div_zero]
    rw [heq]
    exact hM

lemma c14_divTail_ge_sum_range (R : Set ℕ) (M L : ℕ) :
    ∑ j ∈ Finset.range L, (c3_divCount R (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1) ≤
      c2_divTail R M := by
  induction L generalizing M with
  | zero =>
    rw [Finset.sum_range_zero]
    exact c2_divTail_nonneg R M
  | succ L ih =>
    rw [Finset.sum_range_succ', c2_divTail_succ R M]
    have h0 : (c3_divCount R (M + 1 + 0) : ℝ) / (2 : ℝ) ^ (0 + 1) =
        (c3_divCount R (M + 1) : ℝ) / 2 := by
      simp only [add_zero, zero_add, pow_one]
    have hrest : ∑ j ∈ Finset.range L, (c3_divCount R (M + 1 + (j + 1)) : ℝ) / (2 : ℝ) ^ (j + 1 + 1) =
        (∑ j ∈ Finset.range L, (c3_divCount R ((M + 1) + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hidx : M + 1 + (j + 1) = M + 1 + 1 + j := by omega
      rw [hidx, pow_succ, div_div]
    rw [h0, hrest]
    have hih := ih (M + 1)
    linarith

lemma c14_divTail_ge_inv_pow_sum_range (R : Set ℕ) (M Δ : ℕ) :
    (∑ j ∈ Finset.range Δ, (c3_divCount R (M + 1 + j) : ℝ)) / (2 : ℝ) ^ Δ ≤
      c2_divTail R M := by
  refine le_trans ?_ (c14_divTail_ge_sum_range R M Δ)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro j hj
  have hjlt : j < Δ := Finset.mem_range.mp hj
  have hle : j + 1 ≤ Δ := by omega
  have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ Δ :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hpow

lemma c14_sum_Icc_sum_range_eq_Ico (f : ℕ → ℝ) (c Δ U : ℕ) :
    ∑ u ∈ Finset.Icc 1 U, ∑ j ∈ Finset.range Δ, f (c + u * Δ + 1 + j) =
      ∑ m ∈ Finset.Ico (c + Δ + 1) (c + (U + 1) * Δ + 1), f m := by
  induction U with
  | zero =>
    have h1 : Finset.Icc 1 0 = ∅ := by decide
    have h2 : Finset.Ico (c + Δ + 1) (c + (0 + 1) * Δ + 1) = ∅ := by
      rw [Finset.Ico_eq_empty_iff]
      omega
    rw [h1, h2, Finset.sum_empty, Finset.sum_empty]
  | succ U ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ U + 1), ih]
    have hsplit : ∑ m ∈ Finset.Ico (c + Δ + 1) (c + (U + 1 + 1) * Δ + 1), f m =
        (∑ m ∈ Finset.Ico (c + Δ + 1) (c + (U + 1) * Δ + 1), f m) +
        ∑ m ∈ Finset.Ico (c + (U + 1) * Δ + 1) (c + (U + 1 + 1) * Δ + 1), f m := by
      symm
      exact Finset.sum_Ico_consecutive f (by nlinarith) (by nlinarith)
    rw [hsplit]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : c + (U + 1 + 1) * Δ + 1 - (c + (U + 1) * Δ + 1) = Δ := by
      have : (U + 1 + 1) * Δ = (U + 1) * Δ + Δ := by ring
      omega
    rw [hsub]

lemma c14_card_multiples_Ico_ge (c Δ U b : ℕ) (hb : 0 < b) :
    U * Δ / b ≤ ((Finset.Ico (c + Δ + 1) (c + (U + 1) * Δ + 1)).filter (fun m => b ∣ m)).card := by
  let g : ℕ → ℕ := fun t => ((c + Δ) / b + 1 + t) * b
  have hinj : Set.InjOn g (Finset.range (U * Δ / b) : Set ℕ) := by
    intro t₁ _ t₂ _ h
    dsimp [g] at h
    have h1 := Nat.eq_of_mul_eq_mul_right hb h
    omega
  have hmaps : Set.MapsTo g (Finset.range (U * Δ / b) : Set ℕ)
      (((Finset.Ico (c + Δ + 1) (c + (U + 1) * Δ + 1)).filter (fun m => b ∣ m)) : Set ℕ) := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_range] at ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    dsimp [g]
    refine ⟨⟨?_, ?_⟩, dvd_mul_left b _⟩
    · have h1 : c + Δ < ((c + Δ) / b + 1) * b := by
        rw [mul_comm]
        exact Nat.lt_mul_div_succ (c + Δ) hb
      have h2 : ((c + Δ) / b + 1) * b ≤ ((c + Δ) / b + 1 + t) * b :=
        Nat.mul_le_mul_right b (by omega)
      omega
    · have h1 : (c + Δ) / b * b ≤ c + Δ := Nat.div_mul_le_self (c + Δ) b
      have h2 : (t + 1) * b ≤ (U * Δ / b) * b := Nat.mul_le_mul_right b (by omega)
      have h3 : (U * Δ / b) * b ≤ U * Δ := Nat.div_mul_le_self (U * Δ) b
      have h4 : ((c + Δ) / b + 1 + t) * b = (c + Δ) / b * b + (t + 1) * b := by ring
      have h5 : (U + 1) * Δ = U * Δ + Δ := by ring
      omega
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  simpa only [Finset.card_range] using hcard

lemma c14_sum_Ico_card_filter_eq_sum_card_filter (I F : Finset ℕ) :
    ∑ m ∈ I, ((F.filter (fun b => b ∣ m)).card : ℝ) =
      ∑ b ∈ F, ((I.filter (fun m => b ∣ m)).card : ℝ) := by
  have hnat : ∑ m ∈ I, (F.filter (fun b => b ∣ m)).card =
      ∑ b ∈ F, (I.filter (fun m => b ∣ m)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  exact_mod_cast hnat

lemma c14_card_filter_dvd_le_divCount (R : Set ℕ) (F : Finset ℕ)
    (hFR : (↑F : Set ℕ) ⊆ R) (m : ℕ) (hm : 0 < m) :
    (F.filter (fun b => b ∣ m)).card ≤ c3_divCount R m := by
  classical
  unfold c3_divCount
  refine Finset.card_le_card ?_
  intro b hb
  rw [Finset.mem_filter] at hb
  rw [Finset.mem_filter]
  refine ⟨?_, hFR (Finset.mem_coe.mpr hb.1), hb.2⟩
  rw [Finset.mem_Icc]
  rcases hb.2 with ⟨k, hk⟩
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hk
    omega
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    omega
  have hle : b * 1 ≤ b * k := Nat.mul_le_mul_left b (by omega)
  rw [mul_one, ← hk] at hle
  exact ⟨by omega, hle⟩

lemma c14_sum_divTail_ge_sum_Ico_divCount (R : Set ℕ) (c Δ U : ℕ) :
    (∑ m ∈ Finset.Ico (c + Δ + 1) (c + (U + 1) * Δ + 1), (c3_divCount R m : ℝ)) / (2 : ℝ) ^ Δ ≤
      ∑ u ∈ Finset.Icc 1 U, c2_divTail R (c + u * Δ) := by
  rw [← c14_sum_Icc_sum_range_eq_Ico (fun m => (c3_divCount R m : ℝ)) c Δ U, Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro u _
  exact c14_divTail_ge_inv_pow_sum_range R (c + u * Δ) Δ

lemma c14_nat_div_ge_real_div_sub_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have hlt : a < (a / b + 1) * b := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ a hb
  have hltR : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by
    exact_mod_cast hlt
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdiv : (a : ℝ) / (b : ℝ) < ((a / b : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hbR).mpr hltR
  linarith

lemma c14_sum_Ico_divCount_ge_finset (R : Set ℕ) (F : Finset ℕ)
    (hFR : (↑F : Set ℕ) ⊆ R) (hFpos : ∀ b ∈ F, 0 < b) (c Δ U : ℕ) :
    (U : ℝ) * (Δ : ℝ) * (∑ b ∈ F, (1 : ℝ) / (b : ℝ)) - (F.card : ℝ) ≤
      ∑ m ∈ Finset.Ico (c + Δ + 1) (c + (U + 1) * Δ + 1), (c3_divCount R m : ℝ) := by
  let I := Finset.Ico (c + Δ + 1) (c + (U + 1) * Δ + 1)
  have hstep1 : ∑ m ∈ I, ((F.filter (fun b => b ∣ m)).card : ℝ) ≤
      ∑ m ∈ I, (c3_divCount R m : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro m hm
    have hm_pos : 0 < m := by
      have hge := (Finset.mem_Ico.mp hm).1
      omega
    exact Nat.cast_le.mpr (c14_card_filter_dvd_le_divCount R F hFR m hm_pos)
  have hstep2 : ∑ b ∈ F, ((U : ℝ) * (Δ : ℝ) / (b : ℝ) - 1) ≤
      ∑ b ∈ F, ((I.filter (fun m => b ∣ m)).card : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro b hb
    have hb_pos : 0 < b := hFpos b hb
    have h1 : ((U * Δ : ℕ) : ℝ) / (b : ℝ) - 1 ≤ ((U * Δ / b : ℕ) : ℝ) :=
      c14_nat_div_ge_real_div_sub_one (U * Δ) b hb_pos
    have h2 : ((U * Δ / b : ℕ) : ℝ) ≤ ((I.filter (fun m => b ∣ m)).card : ℝ) :=
      Nat.cast_le.mpr (c14_card_multiples_Ico_ge c Δ U b hb_pos)
    rw [Nat.cast_mul] at h1
    exact le_trans h1 h2
  have hstep3 : ∑ b ∈ F, ((U : ℝ) * (Δ : ℝ) / (b : ℝ) - 1) =
      (U : ℝ) * (Δ : ℝ) * (∑ b ∈ F, (1 : ℝ) / (b : ℝ)) - (F.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro b _
    ring
  rw [← hstep3]
  refine le_trans hstep2 ?_
  rw [← c14_sum_Ico_card_filter_eq_sum_card_filter I F]
  exact hstep1

lemma c14_avg_divTail_ge_of_finset (R : Set ℕ) (F : Finset ℕ)
    (hFR : (↑F : Set ℕ) ⊆ R) (hFpos : ∀ b ∈ F, 0 < b) (c Δ U : ℕ) (hU : 0 < U) :
    ((Δ : ℝ) * (∑ b ∈ F, (1 : ℝ) / (b : ℝ)) - (F.card : ℝ) / (U : ℝ)) / (2 : ℝ) ^ Δ ≤
      (∑ u ∈ Finset.Icc 1 U, c2_divTail R (c + u * Δ)) / (U : ℝ) := by
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  have hmain := le_trans
    (div_le_div_of_nonneg_right (c14_sum_Ico_divCount_ge_finset R F hFR hFpos c Δ U) h2_pos.le)
    (c14_sum_divTail_ge_sum_Ico_divCount R c Δ U)
  have hdiv := div_le_div_of_nonneg_right hmain hU_pos.le
  refine le_trans ?_ hdiv
  have hU_ne : (U : ℝ) ≠ 0 := hU_pos.ne'
  have heq : (((U : ℝ) * (Δ : ℝ) * (∑ b ∈ F, (1 : ℝ) / (b : ℝ)) - (F.card : ℝ)) / (2 : ℝ) ^ Δ) / (U : ℝ) =
      ((Δ : ℝ) * (∑ b ∈ F, (1 : ℝ) / (b : ℝ)) - (F.card : ℝ) / (U : ℝ)) / (2 : ℝ) ^ Δ := by
    field_simp [hU_ne]
  rw [heq]

theorem c14_periodic_avg_divTail_unbounded (A : Set ℕ)
    (hns : ¬ Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))))
    (c Δ : ℕ) (hΔ : 0 < Δ) (M : ℝ) :
    ∃ U₀ : ℕ, ∀ U : ℕ, U₀ ≤ U →
      M ≤ (∑ u ∈ Finset.Icc 1 U, c2_divTail {a ∈ A | ¬ a ∣ Δ} (c + u * Δ)) / (U : ℝ) := by
  let R : Set ℕ := {a ∈ A | ¬ a ∣ Δ}
  have hR_ns : ¬ Summable (R.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))) :=
    c14_not_summable_filter_not_dvd A Δ hΔ hns
  let M' : ℝ := max M 0 + 1
  obtain ⟨F, hFR, hFpos, hFsum⟩ :=
    c14_exists_pos_finset_sum_inv_ge R hR_ns (M' * (2 : ℝ) ^ Δ)
  refine ⟨F.card + 1, ?_⟩
  intro U hU_ge
  have hU_pos : 0 < U := by omega
  have havg := c14_avg_divTail_ge_of_finset R F hFR hFpos c Δ U hU_pos
  refine le_trans ?_ havg
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  rw [le_div_iff₀ h2_pos]
  have h2_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ Δ :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hΔ_ge_one : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hsum_nn : 0 ≤ ∑ b ∈ F, (1 : ℝ) / (b : ℝ) :=
    Finset.sum_nonneg (fun b _ => by positivity)
  have hmul : ∑ b ∈ F, (1 : ℝ) / (b : ℝ) ≤ (Δ : ℝ) * ∑ b ∈ F, (1 : ℝ) / (b : ℝ) := by
    nlinarith
  have hcard_le : (F.card : ℝ) / (U : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hU_pos)]
    exact_mod_cast (by omega : F.card ≤ U)
  have hM_le : M + 1 ≤ M' := by
    dsimp [M']
    linarith [le_max_left M (0 : ℝ)]
  nlinarith

theorem c14_periodic_avg_divTail_tendsto_atTop (A : Set ℕ)
    (hns : ¬ Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))))
    (c Δ : ℕ) (hΔ : 0 < Δ) :
    Filter.Tendsto
      (fun U : ℕ =>
        (∑ u ∈ Finset.Icc 1 U, c2_divTail {a ∈ A | ¬ a ∣ Δ} (c + u * Δ)) / (U : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  exact c14_periodic_avg_divTail_unbounded A hns c Δ hΔ

theorem c14_not_avg_divTail_lt_quarter (A : Set ℕ)
    (hns : ¬ Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))))
    (c Δ : ℕ) (hΔ : 0 < Δ) :
    ∃ U₀ : ℕ, ∀ U : ℕ, U₀ ≤ U →
      (U : ℝ) / 4 ≤ ∑ u ∈ Finset.Icc 1 U, c2_divTail {a ∈ A | ¬ a ∣ Δ} (c + u * Δ) := by
  obtain ⟨U₀, hU₀⟩ := c14_periodic_avg_divTail_unbounded A hns c Δ hΔ (1 / 4)
  refine ⟨max U₀ 1, ?_⟩
  intro U hU
  have hU_pos : (0 : ℝ) < (U : ℝ) := by
    exact_mod_cast (by omega : 0 < U)
  have hbound := hU₀ U (le_trans (le_max_left U₀ 1) hU)
  have hmul := (le_div_iff₀ hU_pos).mp hbound
  linarith

theorem c14_not_forall_avg_divTail_lt (A : Set ℕ)
    (hns : ¬ Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))))
    (c Δ : ℕ) (hΔ : 0 < Δ) (C : ℝ) :
    ¬ ∀ U : ℕ, 0 < U →
      (∑ u ∈ Finset.Icc 1 U, c2_divTail {a ∈ A | ¬ a ∣ Δ} (c + u * Δ)) / (U : ℝ) < C := by
  intro hall
  obtain ⟨U₀, hU₀⟩ := c14_periodic_avg_divTail_unbounded A hns c Δ hΔ C
  have hlt := hall (max U₀ 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right U₀ 1))
  have hge := hU₀ (max U₀ 1) (le_max_left U₀ 1)
  linarith

theorem c14_not_eventually_sum_divTail_lt_quarter (A : Set ℕ)
    (hns : ¬ Summable (A.indicator (fun n : ℕ => (1 : ℝ) / (n : ℝ))))
    (c Δ : ℕ) (hΔ : 0 < Δ) :
    ¬ ∃ U₀ : ℕ, ∀ U : ℕ, U₀ ≤ U →
      ∑ u ∈ Finset.Icc 1 U, c2_divTail {a ∈ A | ¬ a ∣ Δ} (c + u * Δ) < (U : ℝ) / 4 := by
  rintro ⟨U₁, hU₁⟩
  obtain ⟨U₀, hU₀⟩ := c14_not_avg_divTail_lt_quarter A hns c Δ hΔ
  have hge := hU₀ (max U₀ U₁) (le_max_left U₀ U₁)
  have hlt := hU₁ (max U₀ U₁) (le_max_right U₀ U₁)
  linarith
