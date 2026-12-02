import Mathlib

/-!
# Erdős Problem #789 — Unconditional Korsky-Class `Ω(√(n log log n / log n))` Lower Bound & Petridis Small-Doubling Dichotomy

Standalone, Mathlib-only Lean 4 formalization of **140 kernel-verified declarations**
(`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
proved across 5 tranches (`25` cycles, `69%` Headwall) in the autonomous `proof_harness` campaign on
**Erdős Problem #789**.

## Headline Verified Theorems Included
- **Upper Bound (`O(√n)`):** `c2_subsetSumThreshold_sq_le` (`h(n)^2 ≤ 6n`) and
  `c2_subsetSumThreshold_isBigO_sqrt`.
- **Classical Straus (`Ω(n^{1/3})`) & Post-Choi (`Ω(√(n / log n))`) Bounds:**
  `c2_subsetSumThreshold_ge_cbrt`, `c14_selection_beats_cbrt`, and
  `c15_sqrt_div_log_isBigO_subsetSumThreshold`.
- **Unconditional Korsky-Class Jump (`Ω(√(n · log log n / log n))`, Beating `√(n / log n)`):**
  `c22_korsky_sqrt_loglog_lower` and `c22_beats_sqrt_div_log` (matching the modern Korsky
  world-record order of magnitude unconditionally in Lean 4!).
- **Petridis Induction & Small-Doubling Sharp `Ω(√n)` Dichotomy:**
  `c23_petridis_induction`, `c23_petridis_iter_sum_card`,
  `c25_additive_energy_dichotomy_small_doubling`, `c25_shift_invariant_reduction_target`, and
  `c25_target_of_high_doubling_low_corank_core` (closing sharp `Ω(√n)` unconditionally for all
  low-height, effective-corank `b ≥ log₂ m`, and small-doubling sets).

> **Honest Status:** The full Erdős #789 conjecture `h(n) = Θ(√n)` remains open on the residual
> high-doubling, low-corank (`b = 1`), height `m^{Ω(m)}` core. All 140 theorems below are
> unconditionally proved in Lean 4 against Mathlib only.
-/

set_option linter.unusedVariables false

namespace Erdos789

/-- Every `n`-element set `A ⊆ ℤ` contains an `m`-element subset `B` whose equal-sum nonempty
subsets must have equal cardinality. -/
def IsSubsetSumSeparatingCard (n m : ℕ) : Prop :=
  ∀ (A : Finset ℤ),
    A.card = n →
      ∃ B ⊆ A, m ≤ B.card ∧
        ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
          ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

/-- Maximum separating-subset size guaranteed in every `n`-element subset of `ℤ`. -/
noncomputable def subsetSumThreshold (n : ℕ) : ℕ :=
  sSup {m | IsSubsetSumSeparatingCard n m}

end Erdos789


lemma c1_card_powersetCard_sum_ge (B : Finset ℤ) (k : ℕ) (hk : k ≤ B.card) :
    k * (B.card - k) + 1 ≤ ((B.powersetCard k).image (fun T => ∑ z ∈ T, z)).card := by
  induction hn : B.card generalizing B k with
  | zero =>
    have hB : B = ∅ := Finset.card_eq_zero.mp hn
    subst hB
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  | succ m ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp
    by_cases hkm : k = m + 1
    · subst hkm
      have hpc : B.powersetCard (m + 1) = {B} := by
        rw [← hn, Finset.powersetCard_self]
      rw [hpc]
      simp
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    let x := B.max' hBne
    have hxB : x ∈ B := Finset.max'_mem B hBne
    let B' := B.erase x
    have hB'card : B'.card = m := by
      rw [Finset.card_erase_of_mem hxB, hn]
      omega
    have hih := ih B' k (by omega) hB'card
    obtain ⟨T0, hT0sub, hT0card⟩ := Finset.exists_subset_card_eq (s := B') (n := k) (by omega)
    have hne_pc : (B'.powersetCard k).Nonempty :=
      ⟨T0, Finset.mem_powersetCard.mpr ⟨hT0sub, hT0card⟩⟩
    obtain ⟨Tmax, hTmax_mem, hTmax_max⟩ :=
      Finset.exists_max_image (B'.powersetCard k) (fun T => ∑ z ∈ T, z) hne_pc
    have hTmax_sub : Tmax ⊆ B' := (Finset.mem_powersetCard.mp hTmax_mem).1
    have hTmax_card : Tmax.card = k := (Finset.mem_powersetCard.mp hTmax_mem).2
    let S' := (B'.powersetCard k).image (fun T => ∑ z ∈ T, z)
    let E := Tmax.image (fun y => (∑ z ∈ Tmax, z) - y + x)
    have hS'_sub : S' ⊆ (B.powersetCard k).image (fun T => ∑ z ∈ T, z) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨T, hT, rfl⟩
      exact Finset.mem_image.mpr ⟨T, Finset.powersetCard_mono (Finset.erase_subset x B) hT, rfl⟩
    have hE_sub : E ⊆ (B.powersetCard k).image (fun T => ∑ z ∈ T, z) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
      refine Finset.mem_image.mpr ⟨insert x (Tmax.erase y), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hxB
          · exact Finset.erase_subset x B (hTmax_sub (Finset.mem_of_mem_erase hz'))
        · have hx_not : x ∉ Tmax.erase y := fun hx' =>
            (Finset.notMem_erase x B) (hTmax_sub (Finset.mem_of_mem_erase hx'))
          rw [Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hy, hTmax_card]
          omega
      · have hx_not : x ∉ Tmax.erase y := fun hx' =>
          (Finset.notMem_erase x B) (hTmax_sub (Finset.mem_of_mem_erase hx'))
        rw [Finset.sum_insert hx_not, Finset.sum_erase_eq_sub hy]
        omega
    have hdisj : Disjoint S' E := by
      rw [Finset.disjoint_left]
      intro s hsS hsE
      rcases Finset.mem_image.mp hsS with ⟨T, hT, rfl⟩
      rcases Finset.mem_image.mp hsE with ⟨y, hy, hyeq⟩
      have hle : ∑ z ∈ T, z ≤ ∑ z ∈ Tmax, z := hTmax_max T hT
      have hyB' : y ∈ B' := hTmax_sub hy
      have hyB : y ∈ B := Finset.mem_of_mem_erase hyB'
      have hy_ne : y ≠ x := Finset.ne_of_mem_erase hyB'
      have hy_le : y ≤ x := Finset.le_max' B y hyB
      have hy_lt : y < x := lt_of_le_of_ne hy_le hy_ne
      omega
    have hE_card : E.card = k := by
      rw [Finset.card_image_of_injective]
      · exact hTmax_card
      · intro u v huv
        dsimp only at huv
        omega
    have hunion : (S' ∪ E).card ≤ ((B.powersetCard k).image (fun T => ∑ z ∈ T, z)).card :=
      Finset.card_le_card (Finset.union_subset hS'_sub hE_sub)
    rw [Finset.card_union_of_disjoint hdisj, hE_card] at hunion
    have hS'_ge : k * (m - k) + 1 ≤ S'.card := hih
    have harith : k * (m + 1 - k) + 1 = k * (m - k) + 1 + k := by
      have : m + 1 - k = (m - k) + 1 := by omega
      rw [this, mul_add, mul_one]
      omega
    omega

lemma c1_sum_Icc_id (m : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    linarith

lemma c1_sum_k_mul_sub (m : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 m, (k * (m - k) + 1) = m ^ 3 + 5 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hsplit : ∑ k ∈ Finset.Icc 1 m, (k * (m + 1 - k) + 1) =
        ∑ k ∈ Finset.Icc 1 m, (k * (m - k) + 1) + ∑ k ∈ Finset.Icc 1 m, k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, mul_add, mul_one]
      omega
    rw [hsplit]
    have hlin := c1_sum_Icc_id m
    have hlast : (m + 1) * (m + 1 - (m + 1)) + 1 = 1 := by simp
    rw [hlast]
    nlinarith

lemma c1_separating_subset_Icc_sq_le (n : ℕ) (B : Finset ℤ)
    (hBsub : B ⊆ Finset.Icc (1 : ℤ) (n : ℤ))
    (hsep : ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) :
    B.card ^ 2 ≤ 6 * n := by
  set m := B.card with hm_def
  by_cases hm0 : m = 0
  · simp [hm0]
  let f : ℕ → Finset ℤ := fun k => (B.powersetCard k).image (fun T => ∑ z ∈ T, z)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 m) : Set ℕ) f := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (f k₁) (f k₂)
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨T₂, hT₂, hsum⟩
    have hT₁sub : T₁ ⊆ B := (Finset.mem_powersetCard.mp hT₁).1
    have hT₁card : T₁.card = k₁ := (Finset.mem_powersetCard.mp hT₁).2
    have hT₂sub : T₂ ⊆ B := (Finset.mem_powersetCard.mp hT₂).1
    have hT₂card : T₂.card = k₂ := (Finset.mem_powersetCard.mp hT₂).2
    have hk₁pos : 1 ≤ k₁ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hk₁)).1
    have hk₂pos : 1 ≤ k₂ := (Finset.mem_Icc.mp (Finset.mem_coe.mp hk₂)).1
    have hT₁ne : T₁.Nonempty := Finset.card_pos.mp (by omega)
    have hT₂ne : T₂.Nonempty := Finset.card_pos.mp (by omega)
    have hcard_eq := hsep T₁ hT₁sub T₂ hT₂sub hT₂ne hT₁ne hsum.symm
    exact hne (by omega)
  have hsub_Icc : (Finset.Icc 1 m).biUnion f ⊆ Finset.Icc (1 : ℤ) ((m : ℤ) * (n : ℤ)) := by
    intro s hs
    rcases Finset.mem_biUnion.mp hs with ⟨k, hk, hsk⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    rcases Finset.mem_image.mp hsk with ⟨T, hT, rfl⟩
    have hTsub : T ⊆ B := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.mem_Icc]
    constructor
    · have h1 : ∑ _z ∈ T, (1 : ℤ) ≤ ∑ z ∈ T, z :=
        Finset.sum_le_sum (fun z hz => (Finset.mem_Icc.mp (hBsub (hTsub hz))).1)
      simp only [Finset.sum_const, hTcard, nsmul_eq_mul, mul_one] at h1
      omega
    · have h2 : ∑ z ∈ T, z ≤ ∑ _z ∈ T, (n : ℤ) :=
        Finset.sum_le_sum (fun z hz => (Finset.mem_Icc.mp (hBsub (hTsub hz))).2)
      simp only [Finset.sum_const, hTcard, nsmul_eq_mul] at h2
      have hkn : (k : ℤ) * (n : ℤ) ≤ (m : ℤ) * (n : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) (by positivity)
      exact le_trans h2 hkn
  have hcard_le : ((Finset.Icc 1 m).biUnion f).card ≤ (Finset.Icc (1 : ℤ) ((m : ℤ) * (n : ℤ))).card :=
    Finset.card_le_card hsub_Icc
  rw [Finset.card_biUnion hdisj] at hcard_le
  have hIcc_card : (Finset.Icc (1 : ℤ) ((m : ℤ) * (n : ℤ))).card = m * n := by
    rw [Int.card_Icc]
    omega
  rw [hIcc_card] at hcard_le
  have hsum_ge : ∑ k ∈ Finset.Icc 1 m, (k * (m - k) + 1) ≤ ∑ k ∈ Finset.Icc 1 m, (f k).card := by
    refine Finset.sum_le_sum ?_
    intro k hk
    have hkm : k ≤ B.card := (Finset.mem_Icc.mp hk).2
    exact c1_card_powersetCard_sum_ge B k hkm
  have h6 := c1_sum_k_mul_sub m
  have hcube : m ^ 3 + 5 * m ≤ 6 * (m * n) := by omega
  have hmpos : 0 < m := by omega
  nlinarith

lemma c1_isSubsetSumSeparatingCard_zero (n : ℕ) :
    Erdos789.IsSubsetSumSeparatingCard n 0 := by
  intro A _hA
  refine ⟨∅, Finset.empty_subset A, Nat.zero_le _, ?_⟩
  intro T _hT S hS hSne
  exact False.elim (hSne.ne_empty (Finset.subset_empty.mp hS))

lemma c1_isSubsetSumSeparatingCard_sq_le (n m : ℕ)
    (hm : Erdos789.IsSubsetSumSeparatingCard n m) :
    m ^ 2 ≤ 6 * n := by
  have hAcard : (Finset.Icc (1 : ℤ) (n : ℤ)).card = n := by
    rw [Int.card_Icc]
    omega
  obtain ⟨B, hBsub, hmB, hsep⟩ := hm (Finset.Icc (1 : ℤ) (n : ℤ)) hAcard
  have hBsq := c1_separating_subset_Icc_sq_le n B hBsub hsep
  have hm_sq : m ^ 2 ≤ B.card ^ 2 := Nat.pow_le_pow_left hmB 2
  exact le_trans hm_sq hBsq

lemma c2_natAbs_sum_le {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma c2_det_natAbs_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ Nat.factorial n * B ^ n := by
  rw [Matrix.det_apply]
  calc (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natAbs :=
        c2_natAbs_sum_le Finset.univ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natAbs =
            (∏ i : Fin n, M (σ i) i).natAbs := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign]
        have hprod : (∏ i : Fin n, M (σ i) i).natAbs = ∏ i : Fin n, (M (σ i) i).natAbs := by
          clear hsign
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
        rw [hprod]
        calc ∏ i : Fin n, (M (σ i) i).natAbs
            ≤ ∏ _i : Fin n, B := Finset.prod_le_prod fun i _ => hM (σ i) i
          _ = B ^ n := by simp
    _ = Nat.factorial n * B ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          smul_eq_mul]

lemma c2_subsetSumThreshold_sq_le (n : ℕ) :
    (Erdos789.subsetSumThreshold n) ^ 2 ≤ 6 * n := by
  have hne : {m | Erdos789.IsSubsetSumSeparatingCard n m}.Nonempty :=
    ⟨0, c1_isSubsetSumSeparatingCard_zero n⟩
  have hbdd : BddAbove {m | Erdos789.IsSubsetSumSeparatingCard n m} := by
    refine ⟨6 * n, fun m hm => ?_⟩
    have hsq := c1_isSubsetSumSeparatingCard_sq_le n m hm
    nlinarith
  have hmem : Erdos789.subsetSumThreshold n ∈ {m | Erdos789.IsSubsetSumSeparatingCard n m} :=
    Nat.sSup_mem hne hbdd
  exact c1_isSubsetSumSeparatingCard_sq_le n _ hmem

lemma c2_subsetSumThreshold_isBigO_sqrt :
    (fun n : ℕ => (Erdos789.subsetSumThreshold n : ℝ)) =O[Filter.atTop]
      fun n : ℕ => Real.sqrt (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt 6) ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
  refine Real.le_sqrt_of_sq_le ?_
  exact_mod_cast c2_subsetSumThreshold_sq_le n

lemma c2_isTheta_of_upper_and_lower
    (h_lower : ∃ C N₀ : ℕ, ∀ n ≥ N₀, n ≤ C * (Erdos789.subsetSumThreshold n) ^ 2) :
    (fun n : ℕ => (Erdos789.subsetSumThreshold n : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ => Real.sqrt (n : ℝ) := by
  refine ⟨c2_subsetSumThreshold_isBigO_sqrt, ?_⟩
  rcases h_lower with ⟨C, N₀, hC⟩
  refine Asymptotics.IsBigO.of_bound (Real.sqrt (C : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (n : ℝ) ≤ (C : ℝ) * (Erdos789.subsetSumThreshold n : ℝ) ^ 2 := by
    exact_mod_cast hC n hn
  calc Real.sqrt (n : ℝ)
      ≤ Real.sqrt ((C : ℝ) * (Erdos789.subsetSumThreshold n : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (C : ℝ) * Real.sqrt ((Erdos789.subsetSumThreshold n : ℝ) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg C) _
    _ = Real.sqrt (C : ℝ) * (Erdos789.subsetSumThreshold n : ℝ) := by
        rw [Real.sqrt_sq (Nat.cast_nonneg _)]

lemma c2_mod_window_card (m p : ℕ) (hm : 1 ≤ m) :
    p ≤ m * (m + 1) * ((Finset.Ico 1 p).filter (fun r => p ≤ (m + 1) * r ∧ m * r < p)).card
      + m * (m + 1) := by
  by_cases hp0 : p = 0
  · subst hp0; exact Nat.zero_le _
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
  have hm_pos : 0 < m := by omega
  set J := (Finset.Ico 1 p).filter (fun r => p ≤ (m + 1) * r ∧ m * r < p)
  have hmod1 : (m + 1) * (p / (m + 1)) + p % (m + 1) = p := Nat.div_add_mod p (m + 1)
  have hlt1 : p % (m + 1) < m + 1 := Nat.mod_lt p (Nat.succ_pos m)
  have hmod2 : m * ((p - 1) / m) + (p - 1) % m = p - 1 := Nat.div_add_mod (p - 1) m
  have hlt2 : (p - 1) % m < m := Nat.mod_lt (p - 1) hm_pos
  have hsub : Finset.Icc (p / (m + 1) + 1) ((p - 1) / m) ⊆ J := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    simp only [J, Finset.mem_filter, Finset.mem_Ico]
    have hlow : p < (m + 1) * (p / (m + 1) + 1) := by
      rw [Nat.mul_succ]; omega
    have hmr : m * r < p := by
      have : m * r ≤ m * ((p - 1) / m) := Nat.mul_le_mul_left m hr.2
      omega
    have hlowr : p ≤ (m + 1) * r := by
      have : (m + 1) * (p / (m + 1) + 1) ≤ (m + 1) * r := Nat.mul_le_mul_left (m + 1) hr.1
      omega
    have hr1 : 1 ≤ r := Nat.le_trans (Nat.le_add_left 1 (p / (m + 1))) hr.1
    have hrl : r < p := by
      have : r ≤ m * r := Nat.le_mul_of_pos_left r hm_pos
      omega
    exact ⟨⟨hr1, hrl⟩, hlowr, hmr⟩
  have hcard : (p - 1) / m + 1 - (p / (m + 1) + 1) ≤ J.card := by
    calc (p - 1) / m + 1 - (p / (m + 1) + 1)
        = (Finset.Icc (p / (m + 1) + 1) ((p - 1) / m)).card := (Nat.card_Icc _ _).symm
      _ ≤ J.card := Finset.card_le_card hsub
  have h1 : (p - 1) / m ≤ J.card + p / (m + 1) := by omega
  have h2 : p ≤ m * ((p - 1) / m) + m := by omega
  have h3 : (m + 1) * (p / (m + 1)) ≤ p := by omega
  have h1m : m * (m + 1) * ((p - 1) / m) ≤ m * (m + 1) * J.card + m * (m + 1) * (p / (m + 1)) := by
    have h := Nat.mul_le_mul_left (m * (m + 1)) h1
    have hrhs : m * (m + 1) * (J.card + p / (m + 1)) =
        m * (m + 1) * J.card + m * (m + 1) * (p / (m + 1)) := by ring
    rwa [hrhs] at h
  have h2m : (m + 1) * p ≤ m * (m + 1) * ((p - 1) / m) + m * (m + 1) := by
    have h := Nat.mul_le_mul_left (m + 1) h2
    have hrhs : (m + 1) * (m * ((p - 1) / m) + m) = m * (m + 1) * ((p - 1) / m) + m * (m + 1) := by ring
    rwa [hrhs] at h
  have h3m : m * (m + 1) * (p / (m + 1)) ≤ m * p := by
    have h := Nat.mul_le_mul_left m h3
    have hlhs : m * ((m + 1) * (p / (m + 1))) = m * (m + 1) * (p / (m + 1)) := by ring
    rwa [hlhs] at h
  have hp_split : (m + 1) * p = m * p + p := by ring
  omega

lemma c2_mod_mul_filter_card (p : ℕ) (hp : Nat.Prime p) (a : ℤ) (ha : ¬ ((p : ℤ) ∣ a))
    (J : Finset ℕ) (hJ : J ⊆ Finset.Ico 1 p) :
    ((Finset.Ico 1 p).filter (fun t : ℕ => (((t : ℤ) * a) % (p : ℤ)).toNat ∈ J)).card = J.card := by
  let f : ℕ → ℕ := fun t => (((t : ℤ) * a) % (p : ℤ)).toNat
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmaps : ∀ t ∈ Finset.Ico 1 p, f t ∈ Finset.Ico 1 p := by
    intro t ht
    simp only [Finset.mem_Ico] at ht ⊢
    dsimp only [f]
    have hnn : 0 ≤ ((t : ℤ) * a) % (p : ℤ) := Int.emod_nonneg _ hp_ne
    have hlt : ((t : ℤ) * a) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp_pos
    have hne0 : ((t : ℤ) * a) % (p : ℤ) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ (t : ℤ) * a := Int.dvd_of_emod_eq_zero h0
      have ht_dvd : (p : ℤ) ∣ (t : ℤ) := (hp_prime.dvd_or_dvd hdvd).resolve_right ha
      have ht_nat : p ∣ t := Int.natCast_dvd_natCast.mp ht_dvd
      have hle : p ≤ t := Nat.le_of_dvd (by omega) ht_nat
      omega
    have hpos : 0 < ((t : ℤ) * a) % (p : ℤ) := lt_of_le_of_ne hnn (Ne.symm hne0)
    exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn f (Finset.Ico 1 p : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
    dsimp only [f] at heq
    have hnn1 : 0 ≤ ((t₁ : ℤ) * a) % (p : ℤ) := Int.emod_nonneg _ hp_ne
    have hnn2 : 0 ≤ ((t₂ : ℤ) * a) % (p : ℤ) := Int.emod_nonneg _ hp_ne
    have hmod : ((t₁ : ℤ) * a) ≡ ((t₂ : ℤ) * a) [ZMOD (p : ℤ)] := by
      change ((t₁ : ℤ) * a) % (p : ℤ) = ((t₂ : ℤ) * a) % (p : ℤ)
      have hcast : (((((t₁ : ℤ) * a) % (p : ℤ)).toNat : ℤ)) =
          (((((t₂ : ℤ) * a) % (p : ℤ)).toNat : ℤ)) := by exact_mod_cast heq
      omega
    have hdvd : (p : ℤ) ∣ ((t₂ : ℤ) - (t₁ : ℤ)) * a := by
      have h1 : (p : ℤ) ∣ (t₂ : ℤ) * a - (t₁ : ℤ) * a := Int.modEq_iff_dvd.mp hmod
      have h2 : (t₂ : ℤ) * a - (t₁ : ℤ) * a = ((t₂ : ℤ) - (t₁ : ℤ)) * a := by ring
      rwa [h2] at h1
    have hdvd_t : (p : ℤ) ∣ (t₂ : ℤ) - (t₁ : ℤ) := (hp_prime.dvd_or_dvd hdvd).resolve_right ha
    have ht1_lt : (t₁ : ℤ) < (p : ℤ) := by exact_mod_cast ht₁.2
    have ht2_lt : (t₂ : ℤ) < (p : ℤ) := by exact_mod_cast ht₂.2
    rcases hdvd_t with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hlt | hgt <;> nlinarith
    rw [hk0, mul_zero] at hk
    omega
  have himg_eq : (Finset.Ico 1 p).image f = Finset.Ico 1 p := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
      exact hmaps t ht
    · rw [Finset.card_image_of_injOn hinj]
  have hfilt_img : ((Finset.Ico 1 p).filter (fun t : ℕ => f t ∈ J)).image f = J := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨t, ⟨_, hft⟩, rfl⟩; exact hft
    · intro hr
      have hr' : r ∈ (Finset.Ico 1 p).image f := by rw [himg_eq]; exact hJ hr
      rcases Finset.mem_image.mp hr' with ⟨t, ht, rfl⟩
      exact ⟨t, ⟨ht, hr⟩, rfl⟩
  calc ((Finset.Ico 1 p).filter (fun t : ℕ => (((t : ℤ) * a) % (p : ℤ)).toNat ∈ J)).card
      = (((Finset.Ico 1 p).filter (fun t : ℕ => f t ∈ J)).image f).card := by
          symm
          exact Finset.card_image_of_injOn (hinj.mono (by
            intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter] at ht ⊢
            exact ht.1))
    _ = J.card := by rw [hfilt_img]

lemma c2_mod_window_separating (m p t : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) (B : Finset ℤ)
    (hBcard : B.card ≤ m)
    (hB : ∀ b ∈ B, p ≤ (m + 1) * (((t : ℤ) * b) % (p : ℤ)).toNat ∧
      m * (((t : ℤ) * b) % (p : ℤ)).toNat < p) :
    ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  let r : ℤ → ℕ := fun b => (((t : ℤ) * b) % (p : ℤ)).toNat
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  have hp_ne : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
  intro T hTB S hSB hS hT hsum
  have hbound : ∀ X : Finset ℤ, X ⊆ B → X.Nonempty →
      X.card * p ≤ (m + 1) * ∑ x ∈ X, r x ∧ m * ∑ x ∈ X, r x < X.card * p ∧ ∑ x ∈ X, r x < p := by
    intro X hXB hX
    have hXcard : X.card ≤ m := (Finset.card_le_card hXB).trans hBcard
    have hlow : X.card * p ≤ (m + 1) * ∑ x ∈ X, r x := by
      rw [Finset.mul_sum]
      calc X.card * p = ∑ _x ∈ X, p := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ X, (m + 1) * r x := Finset.sum_le_sum fun x hx => (hB x (hXB hx)).1
    have hhi : m * ∑ x ∈ X, r x < X.card * p := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ X, m * r x < ∑ _x ∈ X, p :=
            Finset.sum_lt_sum_of_nonempty hX fun x hx => (hB x (hXB hx)).2
        _ = X.card * p := by simp only [Finset.sum_const, smul_eq_mul]
    have hltp : ∑ x ∈ X, r x < p := by nlinarith
    exact ⟨hlow, hhi, hltp⟩
  obtain ⟨hTlow, hThi, hTlt⟩ := hbound T hTB hT
  obtain ⟨hSlow, hShi, hSlt⟩ := hbound S hSB hS
  have hmod_sum : ∀ X : Finset ℤ, (p : ℤ) ∣ ((∑ x ∈ X, r x : ℕ) : ℤ) - (t : ℤ) * ∑ x ∈ X, x := by
    intro X
    have h1 : (p : ℤ) ∣ ∑ x ∈ X, ((r x : ℤ) - (t : ℤ) * x) := by
      refine Finset.dvd_sum fun x _ => ?_
      have hnn : 0 ≤ ((t : ℤ) * x) % (p : ℤ) := Int.emod_nonneg _ hp_ne
      have hr_eq : (r x : ℤ) = ((t : ℤ) * x) % (p : ℤ) := by
        simp only [r]
        omega
      rw [hr_eq]
      exact Int.modEq_iff_dvd.mp (Int.mod_modEq ((t : ℤ) * x) (p : ℤ)).symm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    simpa only [Nat.cast_sum] using h1
  have hdvd_eq : (p : ℤ) ∣ ((∑ a ∈ T, r a : ℕ) : ℤ) - ((∑ b ∈ S, r b : ℕ) : ℤ) := by
    have h1 := hmod_sum T
    have h2 := hmod_sum S
    have hsub := dvd_sub h1 h2
    have heq : (((∑ a ∈ T, r a : ℕ) : ℤ) - (t : ℤ) * ∑ a ∈ T, a) -
        (((∑ b ∈ S, r b : ℕ) : ℤ) - (t : ℤ) * ∑ b ∈ S, b) =
        ((∑ a ∈ T, r a : ℕ) : ℤ) - ((∑ b ∈ S, r b : ℕ) : ℤ) := by
      rw [hsum]
      ring
    rwa [heq] at hsub
  have hreq : ∑ a ∈ T, r a = ∑ b ∈ S, r b := by
    have hTlt_z : ((∑ a ∈ T, r a : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hTlt
    have hSlt_z : ((∑ b ∈ S, r b : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hSlt
    rcases hdvd_eq with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hlt | hgt <;> nlinarith
    rw [hk0, mul_zero] at hk
    omega
  have hTle : T.card ≤ m := (Finset.card_le_card hTB).trans hBcard
  have hSle : S.card ≤ m := (Finset.card_le_card hSB).trans hBcard
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : m * S.card * p < (m + 1) * T.card * p := by nlinarith
    nlinarith
  · have h1 : m * T.card * p < (m + 1) * S.card * p := by nlinarith
    nlinarith

lemma c2_subsetSumThreshold_ge_cbrt (n m : ℕ) (hmn : m ^ 3 ≤ n) :
    m ≤ Erdos789.subsetSumThreshold n := by
  have hbdd : BddAbove {k | Erdos789.IsSubsetSumSeparatingCard n k} := by
    refine ⟨6 * n, fun k hk => ?_⟩
    have hsq := c1_isSubsetSumSeparatingCard_sq_le n k hk
    nlinarith
  refine le_csSup hbdd ?_
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · have hm0' : m = 0 := by omega
    rw [hm0']
    exact c1_isSubsetSumSeparatingCard_zero n
  · intro A hA
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨a, ha⟩
    refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp, ?_⟩
    intro T hT S hS hSne hTne _
    have hT1 : T = {a} := (Finset.subset_singleton_iff.mp hT).resolve_left hTne.ne_empty
    have hS1 : S = {a} := (Finset.subset_singleton_iff.mp hS).resolve_left hSne.ne_empty
    rw [hT1, hS1]
  · intro A hA
    set A' := A.erase 0
    have hA'sub : A' ⊆ A := Finset.erase_subset 0 A
    have hA'card_ge : n - 1 ≤ A'.card := by
      by_cases h0 : (0 : ℤ) ∈ A
      · rw [Finset.card_erase_of_mem h0]; omega
      · have h_eq : A' = A := by
          ext x
          simp only [A', Finset.mem_erase]
          exact ⟨fun h => h.2, fun hx => ⟨fun hxeq => h0 (hxeq ▸ hx), hx⟩⟩
        rw [h_eq]; omega
    have hA'card_le : A'.card ≤ n := by
      have := Finset.card_le_card hA'sub
      omega
    have hA'card_lb : (m - 1) * m * (m + 1) + 1 ≤ A'.card := by
      have hcube : (m - 1) * m * (m + 1) + 2 ≤ m ^ 3 := by
        have h1 : (m - 1) * (m + 1) + 1 = m ^ 2 := by
          zify [show 1 ≤ m by omega]
          ring
        nlinarith
      omega
    let M := max (A'.sup Int.natAbs) (n * m * (m + 1)) + 1
    obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes M
    have hp_ge1 : 1 ≤ p := hp.one_le
    have hp_gt_prod : n * m * (m + 1) < p := by
      have : n * m * (m + 1) < M := by omega
      omega
    set J := (Finset.Ico 1 p).filter (fun r => p ≤ (m + 1) * r ∧ m * r < p)
    have hJsub : J ⊆ Finset.Ico 1 p := Finset.filter_subset _ _
    have hJcard : p ≤ m * (m + 1) * J.card + m * (m + 1) :=
      c2_mod_window_card m p (by omega)
    have hsum_eq : ∑ t ∈ Finset.Ico 1 p,
        (A'.filter (fun a => (((t : ℤ) * a) % (p : ℤ)).toNat ∈ J)).card = A'.card * J.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ a ∈ A', ∑ t ∈ Finset.Ico 1 p,
          (if (((t : ℤ) * a) % (p : ℤ)).toNat ∈ J then 1 else 0) = J.card := by
        intro a ha
        rw [← Finset.card_filter]
        have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
        have ha_abs_lt : a.natAbs < p := by
          have hle : a.natAbs ≤ A'.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) ha
          omega
        have ha_ndvd : ¬ ((p : ℤ) ∣ a) := by
          intro hdvd
          rcases hdvd with ⟨k, hk⟩
          have h1 : p ∣ a.natAbs := ⟨k.natAbs, by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]⟩
          have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne
          have hle : p ≤ a.natAbs := Nat.le_of_dvd hpos h1
          omega
        exact c2_mod_mul_filter_card p hp a ha_ndvd J hJsub
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hstrict : (p - 1) * (m - 1) < A'.card * J.card := by
      have hmul : m * (m + 1) * ((p - 1) * (m - 1)) < m * (m + 1) * (A'.card * J.card) := by
        have hstep0 : m * (m + 1) * ((p - 1) * (m - 1)) ≤ m * (m + 1) * (p * (m - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
        have hstep1 : A'.card * p ≤ m * (m + 1) * (A'.card * J.card) + A'.card * (m * (m + 1)) := by
          have h := Nat.mul_le_mul_left A'.card hJcard
          have hrhs : A'.card * (m * (m + 1) * J.card + m * (m + 1)) =
              m * (m + 1) * (A'.card * J.card) + A'.card * (m * (m + 1)) := by ring
          rwa [hrhs] at h
        have hstep2 : A'.card * (m * (m + 1)) < p := by
          have : A'.card * (m * (m + 1)) ≤ n * (m * (m + 1)) := Nat.mul_le_mul_right _ hA'card_le
          have hassoc : n * (m * (m + 1)) = n * m * (m + 1) := by ring
          omega
        have hstep3 : m * (m + 1) * (p * (m - 1)) + p ≤ A'.card * p := by
          have h := Nat.mul_le_mul_right p hA'card_lb
          have hlhs : ((m - 1) * m * (m + 1) + 1) * p = m * (m + 1) * (p * (m - 1)) + p := by ring
          rwa [hlhs] at h
        omega
      exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
    have hex_t : ∃ t ∈ Finset.Ico 1 p,
        m ≤ (A'.filter (fun a => (((t : ℤ) * a) % (p : ℤ)).toNat ∈ J)).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ t ∈ Finset.Ico 1 p,
          (A'.filter (fun a => (((t : ℤ) * a) % (p : ℤ)).toNat ∈ J)).card ≤
          ∑ _t ∈ Finset.Ico 1 p, (m - 1) :=
        Finset.sum_le_sum fun t ht => by
          have := hall t ht
          omega
      rw [hsum_eq, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hle
      omega
    rcases hex_t with ⟨t, _, ht_card⟩
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq ht_card
    refine ⟨B, hBsub.trans ((Finset.filter_subset _ _).trans hA'sub), by omega, ?_⟩
    refine c2_mod_window_separating m p t (by omega) hp_ge1 B (by omega) ?_
    intro b hb
    have hb' := Finset.mem_filter.mp (hBsub hb)
    exact (Finset.mem_filter.mp hb'.2).2

lemma c2_subsetSumThreshold_cube_gt (n : ℕ) :
    n < (Erdos789.subsetSumThreshold n + 1) ^ 3 := by
  by_contra h
  have hle : (Erdos789.subsetSumThreshold n + 1) ^ 3 ≤ n := Nat.le_of_not_lt h
  have hge := c2_subsetSumThreshold_ge_cbrt n (Erdos789.subsetSumThreshold n + 1) hle
  omega

lemma c2_cbrt_isBigO_subsetSumThreshold :
    (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      fun n : ℕ => (Erdos789.subsetSumThreshold n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h1 : 1 ≤ Erdos789.subsetSumThreshold n := c2_subsetSumThreshold_ge_cbrt n 1 (by omega)
  have hcube : (n : ℝ) ≤ ((Erdos789.subsetSumThreshold n + 1 : ℕ) : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast le_of_lt (c2_subsetSumThreshold_cube_gt n)
  have hle : ((Erdos789.subsetSumThreshold n + 1 : ℕ) : ℝ) ≤
      2 * (Erdos789.subsetSumThreshold n : ℝ) := by
    have : Erdos789.subsetSumThreshold n + 1 ≤ 2 * Erdos789.subsetSumThreshold n := by omega
    exact_mod_cast this
  have hnn_n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnn_h : (0 : ℝ) ≤ (Erdos789.subsetSumThreshold n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn_n _), Real.norm_of_nonneg hnn_h]
  calc (n : ℝ) ^ ((1 : ℝ) / 3)
      ≤ (((Erdos789.subsetSumThreshold n + 1 : ℕ) : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hnn_n hcube (by norm_num)
    _ = ((Erdos789.subsetSumThreshold n + 1 : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
    _ ≤ 2 * (Erdos789.subsetSumThreshold n : ℝ) := hle

lemma c2_lower_of_separating_exists
    (h_sep : ∃ C N₀ : ℕ, 0 < C ∧ ∀ n ≥ N₀, ∀ A : Finset ℤ, A.card = n →
      ∃ B ⊆ A, n ≤ C * B.card ^ 2 ∧
        ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
          ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) :
    ∃ C N₀ : ℕ, ∀ n ≥ N₀, n ≤ C * (Erdos789.subsetSumThreshold n) ^ 2 := by
  rcases h_sep with ⟨C, N₀, hCpos, hsep⟩
  refine ⟨4 * C, max N₀ 1, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hh1 : 1 ≤ Erdos789.subsetSumThreshold n :=
    c2_subsetSumThreshold_ge_cbrt n 1 (by omega)
  set m := Nat.sqrt (n / C)
  have hm_sep : Erdos789.IsSubsetSumSeparatingCard n m := by
    intro A hA
    obtain ⟨B, hBA, hBn, hBsep⟩ := hsep n hn0 A hA
    have hmsq : m ^ 2 ≤ B.card ^ 2 := by
      have h1 : m * m ≤ n / C := Nat.sqrt_le (n / C)
      have h2 : C * (n / C) ≤ n := Nat.mul_div_le n C
      have h3 : n / C ≤ B.card ^ 2 := by nlinarith
      nlinarith
    have hmle : m ≤ B.card := by nlinarith
    exact ⟨B, hBA, hmle, hBsep⟩
  have hbdd : BddAbove {k | Erdos789.IsSubsetSumSeparatingCard n k} := by
    refine ⟨6 * n, fun k hk => ?_⟩
    have hsq := c1_isSubsetSumSeparatingCard_sq_le n k hk
    nlinarith
  have hm_le_h : m ≤ Erdos789.subsetSumThreshold n := le_csSup hbdd hm_sep
  have hlt_sq : n / C < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (n / C)
  have hdiv : C * (n / C) + n % C = n := Nat.div_add_mod n C
  have hmod : n % C < C := Nat.mod_lt n hCpos
  have hn_lt : n < C * ((m + 1) * (m + 1)) := by nlinarith
  have hsq_le : (m + 1) * (m + 1) ≤ 4 * (Erdos789.subsetSumThreshold n) ^ 2 := by nlinarith
  nlinarith

lemma c2_subsetSumThreshold_lower_setup (p : ℕ) (hp : Nat.Prime p) (r : ℤ)
    (hr : ¬ ((p : ℤ) ∣ r)) (B : Finset ℤ) (hBcard : B.card ≤ p)
    (hBmod : ∀ b ∈ B, b ≡ r [ZMOD (p : ℤ)]) :
    ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  intro T hTB S hSB hS hT hsum
  have hdvd_sum : ∀ X : Finset ℤ, X ⊆ B → (p : ℤ) ∣ (X.card : ℤ) * r - ∑ x ∈ X, x := by
    intro X hXB
    have h1 : (p : ℤ) ∣ ∑ x ∈ X, (r - x) :=
      Finset.dvd_sum fun x hx => Int.modEq_iff_dvd.mp (hBmod x (hXB hx))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have h1 := hdvd_sum T hTB
  have h2 := hdvd_sum S hSB
  have hdvd_mul : (p : ℤ) ∣ ((T.card : ℤ) - (S.card : ℤ)) * r := by
    have hsub := dvd_sub h1 h2
    have heq : ((T.card : ℤ) * r - ∑ a ∈ T, a) - ((S.card : ℤ) * r - ∑ b ∈ S, b) =
        ((T.card : ℤ) - (S.card : ℤ)) * r := by
      rw [hsum]
      ring
    rwa [heq] at hsub
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_card : (p : ℤ) ∣ (T.card : ℤ) - (S.card : ℤ) :=
    (hp_prime.dvd_or_dvd hdvd_mul).resolve_right hr
  have hTle : T.card ≤ p := (Finset.card_le_card hTB).trans hBcard
  have hSle : S.card ≤ p := (Finset.card_le_card hSB).trans hBcard
  have hTpos : 0 < T.card := Finset.Nonempty.card_pos hT
  have hSpos : 0 < S.card := Finset.Nonempty.card_pos hS
  rcases hdvd_card with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hlt | hgt <;> nlinarith
  rw [hk0, mul_zero] at hk
  omega

lemma c2_separating_of_prime_nondiv (p m : ℕ) (hp : Nat.Prime p) (hm : m ≤ p)
    (A : Finset ℤ)
    (hcard : (p - 1) * (m - 1) < (A.filter (fun a => ¬ ((p : ℤ) ∣ a))).card) :
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
        ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  set A_nz := A.filter (fun a => ¬ ((p : ℤ) ∣ a))
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
  have hmaps : ∀ a ∈ A_nz, (a % (p : ℤ)).toNat ∈ Finset.Ico 1 p := by
    intro a ha
    have hndvd : ¬ ((p : ℤ) ∣ a) := (Finset.mem_filter.mp ha).2
    have hnn : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a hp_ne
    have hlt : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a hp_pos
    have hne0 : a % (p : ℤ) ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
    simp only [Finset.mem_Ico]
    omega
  have hsum_eq : ∑ r ∈ Finset.Ico 1 p,
      (A_nz.filter (fun a => (a % (p : ℤ)).toNat = r)).card = A_nz.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, ha, _⟩; exact ha
      · intro ha; exact ⟨(a % (p : ℤ)).toNat, hmaps a ha, ha, rfl⟩
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => hne ?_
      exact (Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2
  have hex_r : ∃ r ∈ Finset.Ico 1 p,
      m ≤ (A_nz.filter (fun a => (a % (p : ℤ)).toNat = r)).card := by
    by_contra hall
    push_neg at hall
    have hle : ∑ r ∈ Finset.Ico 1 p,
        (A_nz.filter (fun a => (a % (p : ℤ)).toNat = r)).card ≤
        ∑ _r ∈ Finset.Ico 1 p, (m - 1) :=
      Finset.sum_le_sum fun r hr => by
        have := hall r hr
        omega
    rw [hsum_eq, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hle
    omega
  rcases hex_r with ⟨r, hr, hrcard⟩
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrcard
  refine ⟨B, hBsub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), hBcard, ?_⟩
  have hr_Ico : 1 ≤ r ∧ r < p := Finset.mem_Ico.mp hr
  have hr_ndvd : ¬ ((p : ℤ) ∣ (r : ℤ)) := by
    intro hdvd
    have h1 : p ∣ r := Int.natCast_dvd_natCast.mp hdvd
    have hle : p ≤ r := Nat.le_of_dvd (by omega) h1
    omega
  refine c2_subsetSumThreshold_lower_setup p hp (r : ℤ) hr_ndvd B (by omega) ?_
  intro b hb
  have hb' := (Finset.mem_filter.mp (hBsub hb)).2
  have hnn : 0 ≤ b % (p : ℤ) := Int.emod_nonneg b hp_ne
  have hmod_eq : b % (p : ℤ) = (r : ℤ) := by omega
  have h1 : b ≡ b % (p : ℤ) [ZMOD (p : ℤ)] := (Int.mod_modEq b (p : ℤ)).symm
  rwa [hmod_eq] at h1

lemma c2_exists_prime_many_nondiv (P : Finset ℕ) (hPne : P.Nonempty)
    (L k : ℕ) (hL : 1 ≤ L)
    (hPprime : ∀ p ∈ P, Nat.Prime p) (hPge : ∀ p ∈ P, L ≤ p)
    (A' : Finset ℤ) (hAnz : ∀ a ∈ A', a ≠ 0) (hAht : ∀ a ∈ A', a.natAbs < L ^ k) :
    ∃ p ∈ P, A'.card * (P.card - (k - 1)) ≤
      P.card * (A'.filter (fun a => ¬ ((p : ℤ) ∣ a))).card := by
  have hdiv_bound : ∀ a ∈ A', (P.filter (fun p : ℕ => (p : ℤ) ∣ a)).card ≤ k - 1 := by
    intro a ha
    set D := P.filter (fun p : ℕ => (p : ℤ) ∣ a)
    have hprod_dvd : ∏ p ∈ D, p ∣ a.natAbs := by
      refine Finset.prod_primes_dvd a.natAbs
        (fun p hp => Nat.prime_iff.mp (hPprime p (Finset.mem_filter.mp hp).1)) ?_
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨q, hq⟩
      exact ⟨q.natAbs, by rw [hq, Int.natAbs_mul, Int.natAbs_natCast]⟩
    have hprod_le : ∏ p ∈ D, p ≤ a.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (hAnz a ha)) hprod_dvd
    have hpow_le : L ^ D.card ≤ ∏ p ∈ D, p := by
      calc L ^ D.card = ∏ _p ∈ D, L := (Finset.prod_const L).symm
        _ ≤ ∏ p ∈ D, p :=
            Finset.prod_le_prod (fun p hp => hPge p (Finset.mem_filter.mp hp).1)
    have hpow_lt : L ^ D.card < L ^ k := lt_of_le_of_lt (hpow_le.trans hprod_le) (hAht a ha)
    have hlt : D.card < k := by
      by_contra hge
      push Not at hge
      have : L ^ k ≤ L ^ D.card := Nat.pow_le_pow_right hL hge
      omega
    omega
  have hsum_dvd : ∑ p ∈ P, (A'.filter (fun a => (p : ℤ) ∣ a)).card ≤ A'.card * (k - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A', ∑ p ∈ P, (if (p : ℤ) ∣ a then 1 else 0)
        = ∑ a ∈ A', (P.filter (fun p : ℕ => (p : ℤ) ∣ a)).card := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.card_filter]
      _ ≤ ∑ _a ∈ A', (k - 1) := Finset.sum_le_sum hdiv_bound
      _ = A'.card * (k - 1) := by simp only [Finset.sum_const, smul_eq_mul]
  have hsum_ndvd : A'.card * (P.card - (k - 1)) ≤
      ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ a))).card := by
    have hcomp : ∑ p ∈ P, (A'.filter (fun a => (p : ℤ) ∣ a)).card +
        ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ a))).card = P.card * A'.card := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ p ∈ P, (A'.filter (fun a => (p : ℤ) ∣ a)).card +
          (A'.filter (fun a => ¬ ((p : ℤ) ∣ a))).card = A'.card := by
        intro p _
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        have hpt : ∀ a ∈ A', (if (p : ℤ) ∣ a then 1 else 0) +
            (if ¬ ((p : ℤ) ∣ a) then 1 else 0) = 1 := fun a _ => by split_ifs <;> omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    by_cases hPk : k - 1 ≤ P.card
    · have hmul : A'.card * (P.card - (k - 1)) + A'.card * (k - 1) = P.card * A'.card := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hPk, mul_comm]
      omega
    · have h0 : P.card - (k - 1) = 0 := by omega
      rw [h0, mul_zero]
      exact Nat.zero_le _
  by_contra hall
  push Not at hall
  have h1 : P.card * ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ a))).card <
      ∑ _p ∈ P, A'.card * (P.card - (k - 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hPne fun p hp => hall p hp
  rw [Finset.sum_const, smul_eq_mul] at h1
  have h2 : P.card * (A'.card * (P.card - (k - 1))) ≤
      P.card * ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ a))).card :=
    Nat.mul_le_mul_left P.card hsum_ndvd
  omega

lemma c2_separating_of_bounded_height_primes (P : Finset ℕ) (hPne : P.Nonempty)
    (L U k m : ℕ) (hL : 1 ≤ L) (hmL : m ≤ L)
    (hPprime : ∀ p ∈ P, Nat.Prime p) (hPge : ∀ p ∈ P, L ≤ p) (hPle : ∀ p ∈ P, p ≤ U)
    (A : Finset ℤ) (hAht : ∀ a ∈ A, a.natAbs < L ^ k)
    (hcount : P.card * ((U - 1) * (m - 1)) < (A.erase 0).card * (P.card - (k - 1))) :
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
        ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  set A' := A.erase 0
  have hAnz : ∀ a ∈ A', a ≠ 0 := fun a ha => (Finset.mem_erase.mp ha).1
  have hA'ht : ∀ a ∈ A', a.natAbs < L ^ k := fun a ha => hAht a (Finset.erase_subset 0 A ha)
  obtain ⟨p, hpP, hpcount⟩ :=
    c2_exists_prime_many_nondiv P hPne L k hL hPprime hPge A' hAnz hA'ht
  have hp_prime : Nat.Prime p := hPprime p hpP
  have hp_ge : L ≤ p := hPge p hpP
  have hp_le : p ≤ U := hPle p hpP
  have hlt_mul : P.card * ((p - 1) * (m - 1)) <
      P.card * (A'.filter (fun a => ¬ ((p : ℤ) ∣ a))).card := by
    have h1 : (p - 1) * (m - 1) ≤ (U - 1) * (m - 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hp_le 1)
    have h2 : P.card * ((p - 1) * (m - 1)) ≤ P.card * ((U - 1) * (m - 1)) :=
      Nat.mul_le_mul_left _ h1
    omega
  have hlt : (p - 1) * (m - 1) < (A'.filter (fun a => ¬ ((p : ℤ) ∣ a))).card :=
    lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _)
  obtain ⟨B, hBsub, hBcard, hBsep⟩ :=
    c2_separating_of_prime_nondiv p m hp_prime (hmL.trans hp_ge) A' hlt
  exact ⟨B, hBsub.trans (Finset.erase_subset 0 A), hBcard, hBsep⟩

lemma c2_separating_of_sum_hom {α : Type*} [DecidableEq α] [AddCommMonoid α]
    (B : Finset ℤ) (φ : ℤ → α) (hinj : Set.InjOn φ (B : Set ℤ))
    (hhom : ∀ T ⊆ B, ∀ S ⊆ B, ∑ a ∈ T, a = ∑ b ∈ S, b →
      ∑ a ∈ T, φ a = ∑ b ∈ S, φ b)
    (hsep : ∀ T' ⊆ B.image φ, ∀ S' ⊆ B.image φ, S'.Nonempty → T'.Nonempty →
      ∑ x ∈ T', x = ∑ y ∈ S', y → T'.card = S'.card) :
    ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  intro T hTB S hSB hS hT hsum
  have hinjT : Set.InjOn φ (T : Set ℤ) := hinj.mono (Finset.coe_subset.mpr hTB)
  have hinjS : Set.InjOn φ (S : Set ℤ) := hinj.mono (Finset.coe_subset.mpr hSB)
  have hcardT : (T.image φ).card = T.card := Finset.card_image_of_injOn hinjT
  have hcardS : (S.image φ).card = S.card := Finset.card_image_of_injOn hinjS
  have hsum_img : ∑ x ∈ T.image φ, x = ∑ y ∈ S.image φ, y := by
    rw [Finset.sum_image (fun x hx y hy hxy => hinjT hx hy hxy),
        Finset.sum_image (fun x hx y hy hxy => hinjS hx hy hxy)]
    exact hhom T hTB S hSB hsum
  have hEq := hsep (T.image φ) (Finset.image_subset_image hTB)
    (S.image φ) (Finset.image_subset_image hSB) (hS.image φ) (hT.image φ) hsum_img
  omega

lemma c2_card_multiples_le (p M : ℕ) (hp : 0 < p) (A : Finset ℤ)
    (hA : ∀ a ∈ A, a.natAbs ≤ M) :
    (A.filter (fun a => (p : ℤ) ∣ a)).card ≤ 2 * (M / p) + 1 := by
  set K := Finset.Icc (-(M / p : ℤ)) (M / p : ℤ)
  have hsub : A.filter (fun a => (p : ℤ) ∣ a) ⊆ K.image (fun k => k * (p : ℤ)) := by
    intro a ha
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    rcases (Finset.mem_filter.mp ha).2 with ⟨k, hk⟩
    have habs : a.natAbs ≤ M := hA a haA
    have hmul : k.natAbs * p ≤ M := by
      have : a.natAbs = p * k.natAbs := by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
      nlinarith
    have hkle : k.natAbs ≤ M / p := (Nat.le_div_iff_mul_le hp).mpr hmul
    refine Finset.mem_image.mpr ⟨k, ?_, by rw [hk, mul_comm]⟩
    simp only [K, Finset.mem_Icc]
    have h1 : -(k.natAbs : ℤ) ≤ k ∧ k ≤ (k.natAbs : ℤ) := by
      rcases Int.natAbs_eq k with h | h <;> omega
    have h2 : (k.natAbs : ℤ) ≤ ((M / p : ℕ) : ℤ) := by exact_mod_cast hkle
    omega
  calc (A.filter (fun a => (p : ℤ) ∣ a)).card
      ≤ (K.image (fun k => k * (p : ℤ))).card := Finset.card_le_card hsub
    _ ≤ K.card := Finset.card_image_le
    _ = 2 * (M / p) + 1 := by
        simp only [K, Int.card_Icc]
        omega

lemma c2_separating_of_poly_height (n m M : ℕ) (hm : 2 ≤ m)
    (hcount : (2 * m - 1) * (m - 1) + 2 * (M / m) + 1 < n)
    (A : Finset ℤ) (hAcard : A.card = n) (hAht : ∀ a ∈ A, a.natAbs ≤ M) :
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
        ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hdiv_le : (A.filter (fun a => (p : ℤ) ∣ a)).card ≤ 2 * (M / m) + 1 := by
    have h1 := c2_card_multiples_le p M hp.pos A hAht
    have h2 : M / p ≤ M / m := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hsplit : (A.filter (fun a => (p : ℤ) ∣ a)).card +
      (A.filter (fun a => ¬ ((p : ℤ) ∣ a))).card = A.card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have hpt : ∀ a ∈ A, (if (p : ℤ) ∣ a then 1 else 0) +
        (if ¬ ((p : ℤ) ∣ a) then 1 else 0) = 1 := fun a _ => by split_ifs <;> omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
  have hlt : (p - 1) * (m - 1) < (A.filter (fun a => ¬ ((p : ℤ) ∣ a))).card := by
    have hpm : (p - 1) * (m - 1) ≤ (2 * m - 1) * (m - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact c2_separating_of_prime_nondiv p m hp (by omega) A hlt

def c2_IsDissociated (D : Finset ℤ) : Prop :=
  ∀ T ⊆ D, ∀ S ⊆ D, ∑ a ∈ T, a = ∑ b ∈ S, b → T = S

lemma c2_dissociated_separating (D : Finset ℤ) (hD : c2_IsDissociated D) :
    ∀ T ⊆ D, ∀ S ⊆ D, S.Nonempty → T.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  intro T hT S hS _ _ hsum
  rw [hD T hT S hS hsum]

lemma c2_exists_maximal_dissociated (A : Finset ℤ) :
    ∃ D ⊆ A, c2_IsDissociated D ∧
      ∀ a ∈ A, ∃ P ⊆ D, ∃ N ⊆ D, Disjoint P N ∧ a = ∑ x ∈ P, x - ∑ y ∈ N, y := by
  classical
  set F := A.powerset.filter c2_IsDissociated
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset A, ?_⟩⟩
    intro T hT S hS _
    rw [Finset.subset_empty.mp hT, Finset.subset_empty.mp hS]
  obtain ⟨D, hDF, hDmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hDA : D ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hDF).1
  have hDdis : c2_IsDissociated D := (Finset.mem_filter.mp hDF).2
  refine ⟨D, hDA, hDdis, fun a ha => ?_⟩
  by_cases haD : a ∈ D
  · exact ⟨{a}, Finset.singleton_subset_iff.mpr haD, ∅, Finset.empty_subset D,
      Finset.disjoint_empty_right _, by simp⟩
  · have hnotdis : ¬ c2_IsDissociated (insert a D) := by
      intro hdis
      have hmem : insert a D ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hDA), hdis⟩
      have hle := hDmax (insert a D) hmem
      rw [Finset.card_insert_of_notMem haD] at hle
      omega
    unfold c2_IsDissociated at hnotdis
    push Not at hnotdis
    obtain ⟨T, hT, S, hS, hsum, hne⟩ := hnotdis
    set T' := T \ S
    set S' := S \ T
    have hT'sub : T' ⊆ insert a D := Finset.sdiff_subset.trans hT
    have hS'sub : S' ⊆ insert a D := Finset.sdiff_subset.trans hS
    have hdisj : Disjoint T' S' := disjoint_sdiff_sdiff
    have hsum' : ∑ x ∈ T', x = ∑ y ∈ S', y := by
      have hdis1 : Disjoint T' (T ∩ S) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hdis2 : Disjoint S' (S ∩ T) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      have hU1 : T' ∪ (T ∩ S) = T := by
        ext x
        simp only [T', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hU2 : S' ∪ (S ∩ T) = S := by
        ext x
        simp only [S', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have h1 : ∑ x ∈ T', x + ∑ x ∈ T ∩ S, x = ∑ x ∈ T, x := by
        rw [← Finset.sum_union hdis1, hU1]
      have h2 : ∑ y ∈ S', y + ∑ y ∈ S ∩ T, y = ∑ y ∈ S, y := by
        rw [← Finset.sum_union hdis2, hU2]
      rw [Finset.inter_comm] at h2
      omega
    have hne' : T' ≠ S' := by
      intro heq
      have hTS : T' = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)
      have hST : S' = ∅ := heq ▸ hTS
      exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hTS)
        (Finset.sdiff_eq_empty_iff_subset.mp hST))
    by_cases haT' : a ∈ T'
    · have haS' : a ∉ S' := Finset.disjoint_left.mp hdisj haT'
      have hS'D : S' ⊆ D := by
        intro x hx
        have := hS'sub hx
        simp only [Finset.mem_insert] at this
        rcases this with rfl | hxD
        · exact absurd hx haS'
        · exact hxD
      have hT'eD : T'.erase a ⊆ D := by
        intro x hx
        have h1 := hT'sub (Finset.mem_erase.mp hx).2
        simp only [Finset.mem_insert] at h1
        exact h1.resolve_left (Finset.mem_erase.mp hx).1
      have hdisj2 : Disjoint S' (T'.erase a) :=
        hdisj.symm.mono_right (Finset.erase_subset a T')
      have hsplit : a + ∑ x ∈ T'.erase a, x = ∑ x ∈ T', x := Finset.add_sum_erase T' id haT'
      refine ⟨S', hS'D, T'.erase a, hT'eD, hdisj2, ?_⟩
      omega
    · have haS' : a ∈ S' := by
        by_contra haS'
        have hT'D : T' ⊆ D := fun x hx => (Finset.mem_insert.mp (hT'sub hx)).resolve_left
          (fun h => haT' (h ▸ hx))
        have hS'D : S' ⊆ D := fun x hx => (Finset.mem_insert.mp (hS'sub hx)).resolve_left
          (fun h => haS' (h ▸ hx))
        exact hne' (hDdis T' hT'D S' hS'D hsum')
      have hT'D : T' ⊆ D := fun x hx => (Finset.mem_insert.mp (hT'sub hx)).resolve_left
        (fun h => haT' (h ▸ hx))
      have hS'eD : S'.erase a ⊆ D := fun x hx =>
        (Finset.mem_insert.mp (hS'sub (Finset.mem_erase.mp hx).2)).resolve_left
          (Finset.mem_erase.mp hx).1
      have hdisj2 : Disjoint T' (S'.erase a) :=
        hdisj.mono_right (Finset.erase_subset a S')
      have hsplit : a + ∑ y ∈ S'.erase a, y = ∑ y ∈ S', y := Finset.add_sum_erase S' id haS'
      refine ⟨T', hT'D, S'.erase a, hS'eD, hdisj2, ?_⟩
      omega

lemma c2_exists_sign_repr (A : Finset ℤ) :
    ∃ D ⊆ A, c2_IsDissociated D ∧
      ∃ (e : Fin D.card ≃ D),
        ∀ a ∈ A, ∃ f : Fin D.card → ℤ,
          (∀ i : Fin D.card, (f i).natAbs ≤ 1) ∧
          ∑ i : Fin D.card, f i * (e i : ℤ) = a := by
  classical
  obtain ⟨D, hDA, hDdis, hrepr⟩ := c2_exists_maximal_dissociated A
  have hcard : Fintype.card D = D.card := Fintype.card_coe D
  let e : Fin D.card ≃ D := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨D, hDA, hDdis, e, fun a ha => ?_⟩
  obtain ⟨P, hPD, N, hND, hdisj, ha_eq⟩ := hrepr a ha
  let f : Fin D.card → ℤ := fun i =>
    if (e i : ℤ) ∈ P then 1 else if (e i : ℤ) ∈ N then -1 else 0
  refine ⟨f, fun i => ?_, ?_⟩
  · dsimp only [f]
    split_ifs <;> decide
  · have hsum_eq : ∑ i : Fin D.card, f i * (e i : ℤ) =
        ∑ x ∈ D, (if x ∈ P then (1 : ℤ) else if x ∈ N then -1 else 0) * x := by
      rw [← Finset.sum_coe_sort D (fun x => (if x ∈ P then (1 : ℤ) else if x ∈ N then -1 else 0) * x)]
      exact Fintype.sum_equiv e _ _ (fun i => rfl)
    rw [hsum_eq]
    have hsplit : ∀ x ∈ D,
        (if x ∈ P then (1 : ℤ) else if x ∈ N then -1 else 0) * x =
        (if x ∈ P then x else 0) - (if x ∈ N then x else 0) := by
      intro x _
      by_cases hxP : x ∈ P
      · have hxN : x ∉ N := Finset.disjoint_left.mp hdisj hxP
        simp [hxP, hxN]
      · by_cases hxN : x ∈ N
        · simp [hxP, hxN]
        · simp [hxP, hxN]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hP : ∑ x ∈ D, (if x ∈ P then x else 0) = ∑ x ∈ P, x := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hPD]
    have hN : ∑ x ∈ D, (if x ∈ N then x else 0) = ∑ x ∈ N, x := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hND]
    rw [hP, hN, ha_eq]

lemma c2_separating_of_phi_nondiv_primes (P : Finset ℕ) (hPne : P.Nonempty)
    (L U k m : ℕ) (hL : 1 ≤ L) (hmL : m ≤ L)
    (hPprime : ∀ p ∈ P, Nat.Prime p) (hPge : ∀ p ∈ P, L ≤ p) (hPle : ∀ p ∈ P, p ≤ U)
    (A A' : Finset ℤ) (hA'sub : A' ⊆ A) (φ : ℤ → ℤ)
    (hhom : ∀ T ⊆ A, ∀ S ⊆ A, ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b)
    (hAnz : ∀ a ∈ A', φ a ≠ 0) (hAht : ∀ a ∈ A', (φ a).natAbs < L ^ k)
    (hcount : P.card * ((U - 1) * (m - 1)) < A'.card * (P.card - (k - 1))) :
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
        ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  have hdiv_bound : ∀ a ∈ A', (P.filter (fun p : ℕ => (p : ℤ) ∣ φ a)).card ≤ k - 1 := by
    intro a ha
    set D := P.filter (fun p : ℕ => (p : ℤ) ∣ φ a)
    have hprod_dvd : ∏ p ∈ D, p ∣ (φ a).natAbs := by
      refine Finset.prod_primes_dvd (φ a).natAbs
        (fun p hp => Nat.prime_iff.mp (hPprime p (Finset.mem_filter.mp hp).1)) ?_
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨q, hq⟩
      exact ⟨q.natAbs, by rw [hq, Int.natAbs_mul, Int.natAbs_natCast]⟩
    have hprod_le : ∏ p ∈ D, p ≤ (φ a).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (hAnz a ha)) hprod_dvd
    have hpow_le : L ^ D.card ≤ ∏ p ∈ D, p := by
      calc L ^ D.card = ∏ _p ∈ D, L := (Finset.prod_const L).symm
        _ ≤ ∏ p ∈ D, p :=
            Finset.prod_le_prod (fun p hp => hPge p (Finset.mem_filter.mp hp).1)
    have hpow_lt : L ^ D.card < L ^ k := lt_of_le_of_lt (hpow_le.trans hprod_le) (hAht a ha)
    have hlt : D.card < k := by
      by_contra hge
      push Not at hge
      have : L ^ k ≤ L ^ D.card := Nat.pow_le_pow_right hL hge
      omega
    omega
  have hsum_dvd : ∑ p ∈ P, (A'.filter (fun a => (p : ℤ) ∣ φ a)).card ≤ A'.card * (k - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A', ∑ p ∈ P, (if (p : ℤ) ∣ φ a then 1 else 0)
        = ∑ a ∈ A', (P.filter (fun p : ℕ => (p : ℤ) ∣ φ a)).card := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.card_filter]
      _ ≤ ∑ _a ∈ A', (k - 1) := Finset.sum_le_sum hdiv_bound
      _ = A'.card * (k - 1) := by simp only [Finset.sum_const, smul_eq_mul]
  have hsum_ndvd : A'.card * (P.card - (k - 1)) ≤
      ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    have hcomp : ∑ p ∈ P, (A'.filter (fun a => (p : ℤ) ∣ φ a)).card +
        ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card = P.card * A'.card := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ p ∈ P, (A'.filter (fun a => (p : ℤ) ∣ φ a)).card +
          (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card = A'.card := by
        intro p _
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        have hpt : ∀ a ∈ A', (if (p : ℤ) ∣ φ a then 1 else 0) +
            (if ¬ ((p : ℤ) ∣ φ a) then 1 else 0) = 1 := fun a _ => by split_ifs <;> omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    by_cases hPk : k - 1 ≤ P.card
    · have hmul : A'.card * (P.card - (k - 1)) + A'.card * (k - 1) = P.card * A'.card := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hPk, mul_comm]
      omega
    · have h0 : P.card - (k - 1) = 0 := by omega
      rw [h0, mul_zero]
      exact Nat.zero_le _
  have hex_p : ∃ p ∈ P, A'.card * (P.card - (k - 1)) ≤
      P.card * (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    by_contra hall
    push Not at hall
    have h1 : P.card * ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card <
        ∑ _p ∈ P, A'.card * (P.card - (k - 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty hPne fun p hp => hall p hp
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h2 : P.card * (A'.card * (P.card - (k - 1))) ≤
        P.card * ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card :=
      Nat.mul_le_mul_left P.card hsum_ndvd
    omega
  obtain ⟨p, hpP, hpcount⟩ := hex_p
  have hp : Nat.Prime p := hPprime p hpP
  have hp_ge : L ≤ p := hPge p hpP
  have hp_le : p ≤ U := hPle p hpP
  have hlt_mul : P.card * ((p - 1) * (m - 1)) <
      P.card * (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    have h1 : (p - 1) * (m - 1) ≤ (U - 1) * (m - 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hp_le 1)
    have h2 : P.card * ((p - 1) * (m - 1)) ≤ P.card * ((U - 1) * (m - 1)) :=
      Nat.mul_le_mul_left _ h1
    omega
  have hlt : (p - 1) * (m - 1) < (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card :=
    lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _)
  set A_nz := A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
  have hmaps : ∀ a ∈ A_nz, (φ a % (p : ℤ)).toNat ∈ Finset.Ico 1 p := by
    intro a ha
    have hndvd : ¬ ((p : ℤ) ∣ φ a) := (Finset.mem_filter.mp ha).2
    have hnn : 0 ≤ φ a % (p : ℤ) := Int.emod_nonneg _ hp_ne
    have hltp : φ a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp_pos
    have hne0 : φ a % (p : ℤ) ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
    simp only [Finset.mem_Ico]
    omega
  have hsum_eq : ∑ r ∈ Finset.Ico 1 p,
      (A_nz.filter (fun a => (φ a % (p : ℤ)).toNat = r)).card = A_nz.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, ha, _⟩; exact ha
      · intro ha; exact ⟨(φ a % (p : ℤ)).toNat, hmaps a ha, ha, rfl⟩
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => hne ?_
      exact (Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2
  have hex_r : ∃ r ∈ Finset.Ico 1 p,
      m ≤ (A_nz.filter (fun a => (φ a % (p : ℤ)).toNat = r)).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ r ∈ Finset.Ico 1 p,
        (A_nz.filter (fun a => (φ a % (p : ℤ)).toNat = r)).card ≤
        ∑ _r ∈ Finset.Ico 1 p, (m - 1) :=
      Finset.sum_le_sum fun r hr => by
        have := hall r hr
        omega
    rw [hsum_eq, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hle
    omega
  obtain ⟨r, hr, hrcard⟩ := hex_r
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrcard
  have hBA : B ⊆ A := hBsub.trans ((Finset.filter_subset _ _).trans
    ((Finset.filter_subset _ _).trans hA'sub))
  refine ⟨B, hBA, hBcard, ?_⟩
  intro T hTB S hSB hSne hTne hsum
  have hphi_sum : ∑ a ∈ T, φ a = ∑ b ∈ S, φ b :=
    hhom T (hTB.trans hBA) S (hSB.trans hBA) hsum
  have hr_Ico : 1 ≤ r ∧ r < p := Finset.mem_Ico.mp hr
  have hr_ndvd : ¬ ((p : ℤ) ∣ (r : ℤ)) := by
    intro hdvd
    have h1 : p ∣ r := Int.natCast_dvd_natCast.mp hdvd
    have hle : p ≤ r := Nat.le_of_dvd (by omega) h1
    omega
  have hdvd_sum : ∀ X : Finset ℤ, X ⊆ B → (p : ℤ) ∣ (X.card : ℤ) * (r : ℤ) - ∑ x ∈ X, φ x := by
    intro X hXB
    have h1 : (p : ℤ) ∣ ∑ x ∈ X, ((r : ℤ) - φ x) := by
      refine Finset.dvd_sum fun x hx => ?_
      have hx' := (Finset.mem_filter.mp (hBsub (hXB hx))).2
      have hnn : 0 ≤ φ x % (p : ℤ) := Int.emod_nonneg _ hp_ne
      have hmod_eq : φ x % (p : ℤ) = (r : ℤ) := by omega
      have hmod : φ x ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
        have h2 : φ x ≡ φ x % (p : ℤ) [ZMOD (p : ℤ)] := (Int.mod_modEq (φ x) (p : ℤ)).symm
        rwa [hmod_eq] at h2
      exact Int.modEq_iff_dvd.mp hmod
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have h1 := hdvd_sum T hTB
  have h2 := hdvd_sum S hSB
  have hdvd_mul : (p : ℤ) ∣ ((T.card : ℤ) - (S.card : ℤ)) * (r : ℤ) := by
    have hsub := dvd_sub h1 h2
    have heq : ((T.card : ℤ) * (r : ℤ) - ∑ a ∈ T, φ a) -
        ((S.card : ℤ) * (r : ℤ) - ∑ b ∈ S, φ b) =
        ((T.card : ℤ) - (S.card : ℤ)) * (r : ℤ) := by
      rw [hphi_sum]
      ring
    rwa [heq] at hsub
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_card : (p : ℤ) ∣ (T.card : ℤ) - (S.card : ℤ) :=
    (hp_prime.dvd_or_dvd hdvd_mul).resolve_right hr_ndvd
  have hTle : T.card ≤ p := ((Finset.card_le_card hTB).trans (by omega : B.card ≤ m)).trans (hmL.trans hp_ge)
  have hSle : S.card ≤ p := ((Finset.card_le_card hSB).trans (by omega : B.card ≤ m)).trans (hmL.trans hp_ge)
  have hTpos : 0 < T.card := Finset.Nonempty.card_pos hTne
  have hSpos : 0 < S.card := Finset.Nonempty.card_pos hSne
  rcases hdvd_card with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hq0
    rcases lt_or_gt_of_ne hq0 with hlt | hgt <;> nlinarith
  rw [hq0, mul_zero] at hq
  omega

lemma c2_separating_of_phi_nondiv_primes_bounded (P : Finset ℕ) (hPne : P.Nonempty)
    (L U k m : ℕ) (hL : 1 ≤ L) (hmL : m ≤ L)
    (hPprime : ∀ p ∈ P, Nat.Prime p) (hPge : ∀ p ∈ P, L ≤ p) (hPle : ∀ p ∈ P, p ≤ U)
    (A A' : Finset ℤ) (hA'sub : A' ⊆ A) (φ : ℤ → ℤ)
    (hhom : ∀ T ⊆ A, ∀ S ⊆ A, T.card ≤ m → S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b)
    (hAnz : ∀ a ∈ A', φ a ≠ 0) (hAht : ∀ a ∈ A', (φ a).natAbs < L ^ k)
    (hcount : P.card * ((U - 1) * (m - 1)) < A'.card * (P.card - (k - 1))) :
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
        ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  have hdiv_bound : ∀ a ∈ A', (P.filter (fun p : ℕ => (p : ℤ) ∣ φ a)).card ≤ k - 1 := by
    intro a ha
    set D := P.filter (fun p : ℕ => (p : ℤ) ∣ φ a)
    have hprod_dvd : ∏ p ∈ D, p ∣ (φ a).natAbs := by
      refine Finset.prod_primes_dvd (φ a).natAbs
        (fun p hp => Nat.prime_iff.mp (hPprime p (Finset.mem_filter.mp hp).1)) ?_
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨q, hq⟩
      exact ⟨q.natAbs, by rw [hq, Int.natAbs_mul, Int.natAbs_natCast]⟩
    have hprod_le : ∏ p ∈ D, p ≤ (φ a).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (hAnz a ha)) hprod_dvd
    have hpow_le : L ^ D.card ≤ ∏ p ∈ D, p := by
      calc L ^ D.card = ∏ _p ∈ D, L := (Finset.prod_const L).symm
        _ ≤ ∏ p ∈ D, p :=
            Finset.prod_le_prod (fun p hp => hPge p (Finset.mem_filter.mp hp).1)
    have hpow_lt : L ^ D.card < L ^ k := lt_of_le_of_lt (hpow_le.trans hprod_le) (hAht a ha)
    have hlt : D.card < k := by
      by_contra hge
      push Not at hge
      have : L ^ k ≤ L ^ D.card := Nat.pow_le_pow_right hL hge
      omega
    omega
  have hsum_dvd : ∑ p ∈ P, (A'.filter (fun a => (p : ℤ) ∣ φ a)).card ≤ A'.card * (k - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A', ∑ p ∈ P, (if (p : ℤ) ∣ φ a then 1 else 0)
        = ∑ a ∈ A', (P.filter (fun p : ℕ => (p : ℤ) ∣ φ a)).card := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.card_filter]
      _ ≤ ∑ _a ∈ A', (k - 1) := Finset.sum_le_sum hdiv_bound
      _ = A'.card * (k - 1) := by simp only [Finset.sum_const, smul_eq_mul]
  have hsum_ndvd : A'.card * (P.card - (k - 1)) ≤
      ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    have hcomp : ∑ p ∈ P, (A'.filter (fun a => (p : ℤ) ∣ φ a)).card +
        ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card = P.card * A'.card := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ p ∈ P, (A'.filter (fun a => (p : ℤ) ∣ φ a)).card +
          (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card = A'.card := by
        intro p _
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        have hpt : ∀ a ∈ A', (if (p : ℤ) ∣ φ a then 1 else 0) +
            (if ¬ ((p : ℤ) ∣ φ a) then 1 else 0) = 1 := fun a _ => by split_ifs <;> omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    by_cases hPk : k - 1 ≤ P.card
    · have hmul : A'.card * (P.card - (k - 1)) + A'.card * (k - 1) = P.card * A'.card := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hPk, mul_comm]
      omega
    · have h0 : P.card - (k - 1) = 0 := by omega
      rw [h0, mul_zero]
      exact Nat.zero_le _
  have hex_p : ∃ p ∈ P, A'.card * (P.card - (k - 1)) ≤
      P.card * (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    by_contra hall
    push Not at hall
    have h1 : P.card * ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card <
        ∑ _p ∈ P, A'.card * (P.card - (k - 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty hPne fun p hp => hall p hp
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h2 : P.card * (A'.card * (P.card - (k - 1))) ≤
        P.card * ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card :=
      Nat.mul_le_mul_left P.card hsum_ndvd
    omega
  obtain ⟨p, hpP, hpcount⟩ := hex_p
  have hp : Nat.Prime p := hPprime p hpP
  have hp_ge : L ≤ p := hPge p hpP
  have hp_le : p ≤ U := hPle p hpP
  have hlt_mul : P.card * ((p - 1) * (m - 1)) <
      P.card * (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    have h1 : (p - 1) * (m - 1) ≤ (U - 1) * (m - 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hp_le 1)
    have h2 : P.card * ((p - 1) * (m - 1)) ≤ P.card * ((U - 1) * (m - 1)) :=
      Nat.mul_le_mul_left _ h1
    omega
  have hlt : (p - 1) * (m - 1) < (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card :=
    lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _)
  set A_nz := A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
  have hmaps : ∀ a ∈ A_nz, (φ a % (p : ℤ)).toNat ∈ Finset.Ico 1 p := by
    intro a ha
    have hndvd : ¬ ((p : ℤ) ∣ φ a) := (Finset.mem_filter.mp ha).2
    have hnn : 0 ≤ φ a % (p : ℤ) := Int.emod_nonneg _ hp_ne
    have hltp : φ a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp_pos
    have hne0 : φ a % (p : ℤ) ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
    simp only [Finset.mem_Ico]
    omega
  have hsum_eq : ∑ r ∈ Finset.Ico 1 p,
      (A_nz.filter (fun a => (φ a % (p : ℤ)).toNat = r)).card = A_nz.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, ha, _⟩; exact ha
      · intro ha; exact ⟨(φ a % (p : ℤ)).toNat, hmaps a ha, ha, rfl⟩
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => hne ?_
      exact (Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2
  have hex_r : ∃ r ∈ Finset.Ico 1 p,
      m ≤ (A_nz.filter (fun a => (φ a % (p : ℤ)).toNat = r)).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ r ∈ Finset.Ico 1 p,
        (A_nz.filter (fun a => (φ a % (p : ℤ)).toNat = r)).card ≤
        ∑ _r ∈ Finset.Ico 1 p, (m - 1) :=
      Finset.sum_le_sum fun r hr => by
        have := hall r hr
        omega
    rw [hsum_eq, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hle
    omega
  obtain ⟨r, hr, hrcard⟩ := hex_r
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrcard
  have hBA : B ⊆ A := hBsub.trans ((Finset.filter_subset _ _).trans
    ((Finset.filter_subset _ _).trans hA'sub))
  refine ⟨B, hBA, hBcard, ?_⟩
  intro T hTB S hSB hSne hTne hsum
  have hTle_m : T.card ≤ m := (Finset.card_le_card hTB).trans (by omega)
  have hSle_m : S.card ≤ m := (Finset.card_le_card hSB).trans (by omega)
  have hphi_sum : ∑ a ∈ T, φ a = ∑ b ∈ S, φ b :=
    hhom T (hTB.trans hBA) S (hSB.trans hBA) hTle_m hSle_m hsum
  have hr_Ico : 1 ≤ r ∧ r < p := Finset.mem_Ico.mp hr
  have hr_ndvd : ¬ ((p : ℤ) ∣ (r : ℤ)) := by
    intro hdvd
    have h1 : p ∣ r := Int.natCast_dvd_natCast.mp hdvd
    have hle : p ≤ r := Nat.le_of_dvd (by omega) h1
    omega
  have hdvd_sum : ∀ X : Finset ℤ, X ⊆ B → (p : ℤ) ∣ (X.card : ℤ) * (r : ℤ) - ∑ x ∈ X, φ x := by
    intro X hXB
    have h1 : (p : ℤ) ∣ ∑ x ∈ X, ((r : ℤ) - φ x) := by
      refine Finset.dvd_sum fun x hx => ?_
      have hx' := (Finset.mem_filter.mp (hBsub (hXB hx))).2
      have hnn : 0 ≤ φ x % (p : ℤ) := Int.emod_nonneg _ hp_ne
      have hmod_eq : φ x % (p : ℤ) = (r : ℤ) := by omega
      have hmod : φ x ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
        have h2 : φ x ≡ φ x % (p : ℤ) [ZMOD (p : ℤ)] := (Int.mod_modEq (φ x) (p : ℤ)).symm
        rwa [hmod_eq] at h2
      exact Int.modEq_iff_dvd.mp hmod
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have h1 := hdvd_sum T hTB
  have h2 := hdvd_sum S hSB
  have hdvd_mul : (p : ℤ) ∣ ((T.card : ℤ) - (S.card : ℤ)) * (r : ℤ) := by
    have hsub := dvd_sub h1 h2
    have heq : ((T.card : ℤ) * (r : ℤ) - ∑ a ∈ T, φ a) -
        ((S.card : ℤ) * (r : ℤ) - ∑ b ∈ S, φ b) =
        ((T.card : ℤ) - (S.card : ℤ)) * (r : ℤ) := by
      rw [hphi_sum]
      ring
    rwa [heq] at hsub
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_card : (p : ℤ) ∣ (T.card : ℤ) - (S.card : ℤ) :=
    (hp_prime.dvd_or_dvd hdvd_mul).resolve_right hr_ndvd
  have hTle : T.card ≤ p := hTle_m.trans (hmL.trans hp_ge)
  have hSle : S.card ≤ p := hSle_m.trans (hmL.trans hp_ge)
  have hTpos : 0 < T.card := Finset.Nonempty.card_pos hTne
  have hSpos : 0 < S.card := Finset.Nonempty.card_pos hSne
  rcases hdvd_card with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hq0
    rcases lt_or_gt_of_ne hq0 with hlt | hgt <;> nlinarith
  rw [hq0, mul_zero] at hq
  omega

lemma c2_exists_nonzero_combination {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A' : Finset ℤ) (v : ι → ℤ → ℤ)
    (hnondeg : ∀ a ∈ A', ∃ j ∈ s, v j a ≠ 0) :
    ∃ S ∈ s.powerset, A'.card ≤ 2 * (A'.filter (fun a => ∑ j ∈ S, v j a ≠ 0)).card := by
  have hper_a : ∀ a ∈ A', s.powerset.card ≤
      2 * (s.powerset.filter (fun S => ∑ j ∈ S, v j a ≠ 0)).card := by
    intro a ha
    obtain ⟨j₀, hj₀, hvne⟩ := hnondeg a ha
    let flip : Finset ι → Finset ι := fun S => if j₀ ∈ S then S.erase j₀ else insert j₀ S
    have hflip_mem : ∀ S ∈ s.powerset, flip S ∈ s.powerset := by
      intro S hS
      have hSs : S ⊆ s := Finset.mem_powerset.mp hS
      refine Finset.mem_powerset.mpr ?_
      dsimp only [flip]
      split_ifs
      · exact (Finset.erase_subset j₀ S).trans hSs
      · exact Finset.insert_subset hj₀ hSs
    have hflip_invol : ∀ S, flip (flip S) = S := by
      intro S
      dsimp only [flip]
      by_cases h : j₀ ∈ S
      · simp [h, Finset.insert_erase h]
      · simp [h, Finset.erase_insert h]
    have hflip_inj : Set.InjOn flip (s.powerset : Set (Finset ι)) := by
      intro S₁ _ S₂ _ heq
      have := congrArg flip heq
      rwa [hflip_invol, hflip_invol] at this
    have hflip_zero : ∀ S ∈ s.powerset.filter (fun S => ∑ j ∈ S, v j a = 0),
        flip S ∈ s.powerset.filter (fun S => ∑ j ∈ S, v j a ≠ 0) := by
      intro S hS
      have hSp : S ∈ s.powerset := (Finset.mem_filter.mp hS).1
      have hS0 : ∑ j ∈ S, v j a = 0 := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨hflip_mem S hSp, ?_⟩
      dsimp only [flip]
      split_ifs with h
      · have hsum := Finset.add_sum_erase S (fun j => v j a) h
        omega
      · rw [Finset.sum_insert h]
        omega
    have hle : (s.powerset.filter (fun S => ∑ j ∈ S, v j a = 0)).card ≤
        (s.powerset.filter (fun S => ∑ j ∈ S, v j a ≠ 0)).card := by
      calc (s.powerset.filter (fun S => ∑ j ∈ S, v j a = 0)).card
          = ((s.powerset.filter (fun S => ∑ j ∈ S, v j a = 0)).image flip).card :=
              (Finset.card_image_of_injOn (hflip_inj.mono (by
                intro S hS
                exact (Finset.mem_filter.mp hS).1))).symm
        _ ≤ (s.powerset.filter (fun S => ∑ j ∈ S, v j a ≠ 0)).card := by
              refine Finset.card_le_card ?_
              intro T hT
              rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
              exact hflip_zero S hS
    have hpart : (s.powerset.filter (fun S => ∑ j ∈ S, v j a = 0)).card +
        (s.powerset.filter (fun S => ∑ j ∈ S, v j a ≠ 0)).card = s.powerset.card := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      have hpt : ∀ S ∈ s.powerset, (if ∑ j ∈ S, v j a = 0 then 1 else 0) +
          (if ∑ j ∈ S, v j a ≠ 0 then 1 else 0) = 1 := fun S _ => by split_ifs <;> omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hsum_ge : A'.card * s.powerset.card ≤
      2 * ∑ S ∈ s.powerset, (A'.filter (fun a => ∑ j ∈ S, v j a ≠ 0)).card := by
    have hswap : ∑ S ∈ s.powerset, (A'.filter (fun a => ∑ j ∈ S, v j a ≠ 0)).card =
        ∑ a ∈ A', (s.powerset.filter (fun S => ∑ j ∈ S, v j a ≠ 0)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc A'.card * s.powerset.card
        = ∑ _a ∈ A', s.powerset.card := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A', 2 * (s.powerset.filter (fun S => ∑ j ∈ S, v j a ≠ 0)).card :=
          Finset.sum_le_sum hper_a
  have hPne : s.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset s⟩
  by_contra hall
  push Not at hall
  have hlt : 2 * ∑ S ∈ s.powerset, (A'.filter (fun a => ∑ j ∈ S, v j a ≠ 0)).card <
      ∑ _S ∈ s.powerset, A'.card := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hPne fun S hS => hall S hS
  rw [Finset.sum_const, smul_eq_mul] at hlt
  have hcomm : s.powerset.card * A'.card = A'.card * s.powerset.card := mul_comm _ _
  omega

lemma c3_exists_pivot_cols (r d : ℕ) (M : Matrix (Fin r) (Fin d) ℚ)
    (hrow : LinearIndependent ℚ (fun k : Fin r => fun i : Fin d => M k i)) :
    ∃ ι : Fin r ↪ Fin d, (M.submatrix id ι).det ≠ 0 := by
  have hMT_inj : Function.Injective M.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hlin : ∑ k : Fin r, v k • (fun i : Fin d => M k i) = 0 := by
      ext i
      have hi : (M.transpose.mulVec v) i = 0 := congr_fun hv i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hi
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
    exact funext (Fintype.linearIndependent_iff.mp hrow v hlin)
  have hrank_T : M.transpose.rank = r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hMT_inj, Module.finrank_fin_fun]
  have hrank : M.rank = r := by
    rw [← Matrix.rank_transpose, hrank_T]
  have hrange_top : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  let cols : Set (Fin r → ℚ) := Set.range (fun j : Fin d => fun k : Fin r => M k j)
  have hspan : Submodule.span ℚ cols = ⊤ := by
    rw [← hrange_top]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro _ ⟨v, rfl⟩
      have hEq : M.mulVecLin v = ∑ j : Fin d, v j • (fun k : Fin r => M k j) := by
        ext k
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hEq]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨B, hBsub, hBspan, hBindep⟩ := exists_linearIndependent ℚ cols
  have hBtop : Submodule.span ℚ B = ⊤ := hBspan.trans hspan
  have hBfin : B.Finite := Set.Finite.subset (Set.finite_range _) hBsub
  let sB : Finset (Fin r → ℚ) := hBfin.toFinset
  let eSet : sB ≃ B :=
    { toFun := fun x => ⟨x.1, (Set.Finite.mem_toFinset hBfin).mp x.2⟩
      invFun := fun x => ⟨x.1, (Set.Finite.mem_toFinset hBfin).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBindep' : LinearIndependent ℚ (fun x : sB => (x : Fin r → ℚ)) :=
    hBindep.comp eSet eSet.injective
  have hRange_sB : Set.range (fun x : sB => (x : Fin r → ℚ)) = B := by
    ext v
    simp [sB]
  have hBcard : sB.card = r := by
    have hb : Module.Basis sB ℚ (Fin r → ℚ) :=
      Module.Basis.mk hBindep' (by rw [hRange_sB, hBtop])
    have hfr := Module.finrank_eq_card_basis hb
    rw [Module.finrank_fin_fun] at hfr
    simpa [Fintype.card_coe] using hfr.symm
  let eB : Fin r ≃ sB :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hBcard)).symm
  have hcol_ex : ∀ j : Fin r, ∃ c : Fin d, (fun k : Fin r => M k c) = (eB j : Fin r → ℚ) := by
    intro j
    have hm : (eB j : Fin r → ℚ) ∈ B := (Set.Finite.mem_toFinset hBfin).mp (eB j).2
    exact hBsub hm
  choose f hf using hcol_ex
  have hfinj : Function.Injective f := by
    intro j1 j2 hEq
    have h1 : (eB j1 : Fin r → ℚ) = (eB j2 : Fin r → ℚ) := by rw [← hf j1, ← hf j2, hEq]
    exact eB.injective (Subtype.ext h1)
  refine ⟨⟨f, hfinj⟩, ?_⟩
  have hli : LinearIndependent ℚ (fun j : Fin r => fun k : Fin r => M.submatrix id f k j) := by
    have hEq : (fun j : Fin r => fun k : Fin r => M.submatrix id f k j) =
        (fun x : sB => (x : Fin r → ℚ)) ∘ eB := by
      ext j k
      simpa [Matrix.submatrix_apply] using congr_fun (hf j) k
    rw [hEq]
    exact hBindep'.comp eB eB.injective
  intro hdet
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hlin : ∑ j : Fin r, v j • (fun k : Fin r => M.submatrix id f k j) = 0 := by
    ext k
    have hk := congr_fun hMv k
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk
  exact hv0 (funext (Fintype.linearIndependent_iff.mp hli v hlin))

lemma c3_four_pow_le_primes_pow (N : ℕ) (hN : 1 ≤ N) :
    4 ^ N ≤ (2 * N + 1) * (2 * N) ^ ((Finset.Icc 1 (2 * N)).filter Nat.Prime).card := by
  have h2Npos : 0 < 2 * N := by omega
  have h4 : 4 ^ N = ∑ k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) k := by
    rw [Nat.sum_range_choose, show 2 ^ (2 * N) = (2 ^ 2) ^ N by rw [← pow_mul]]
    norm_num
  have hsum_le : ∑ k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) k ≤
      (2 * N + 1) * Nat.choose (2 * N) N := by
    calc ∑ k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) k
        ≤ ∑ _k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) N := by
          apply Finset.sum_le_sum
          intro k _
          have hm := Nat.choose_le_middle k (2 * N)
          simpa [show 2 * N / 2 = N by omega] using hm
      _ = (2 * N + 1) * Nat.choose (2 * N) N := by simp
  have hchoose_pos : 0 < Nat.choose (2 * N) N := Nat.choose_pos (by omega)
  have hchoose_dvd_fac : Nat.choose (2 * N) N ∣ (2 * N).factorial := by
    have hcm := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
    refine ⟨N.factorial * (2 * N - N).factorial, ?_⟩
    rw [← hcm, mul_assoc]
  have hchoose_le : Nat.choose (2 * N) N ≤
      (2 * N) ^ ((Finset.Icc 1 (2 * N)).filter Nat.Prime).card := by
    have hfac := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hchoose_pos)
    have hsub : (Nat.choose (2 * N) N).factorization.support ⊆
        (Finset.Icc 1 (2 * N)).filter Nat.Prime := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      rcases hp with ⟨hp_prime, hp_dvd, _⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_prime.one_le, hp_prime.dvd_factorial.mp (hp_dvd.trans hchoose_dvd_fac)⟩, hp_prime⟩
    calc Nat.choose (2 * N) N
        = ∏ p ∈ (Nat.choose (2 * N) N).factorization.support,
            p ^ ((Nat.choose (2 * N) N).factorization p) := hfac.symm
      _ ≤ ∏ _p ∈ (Nat.choose (2 * N) N).factorization.support, (2 * N) :=
          Finset.prod_le_prod (fun p _ => Nat.pow_factorization_choose_le h2Npos)
      _ = (2 * N) ^ (Nat.choose (2 * N) N).factorization.support.card := by simp
      _ ≤ (2 * N) ^ ((Finset.Icc 1 (2 * N)).filter Nat.Prime).card :=
          Nat.pow_le_pow_right h2Npos (Finset.card_le_card hsub)
  calc 4 ^ N
      = ∑ k ∈ Finset.range (2 * N + 1), Nat.choose (2 * N) k := h4
    _ ≤ (2 * N + 1) * Nat.choose (2 * N) N := hsum_le
    _ ≤ (2 * N + 1) * (2 * N) ^ ((Finset.Icc 1 (2 * N)).filter Nat.Prime).card :=
        Nat.mul_le_mul_left _ hchoose_le

lemma c3_chebyshev_primes_lower (m : ℕ) (hm : 4 ≤ m) :
    9 * m ≤ ((Finset.Icc m (2 * (20 * m * (Nat.log 2 m + 1)))).filter Nat.Prime).card := by
  set L := Nat.log 2 m with hL_def
  set N := 20 * m * (L + 1) with hN_def
  have hLge : 2 ≤ L := by
    have : 2 ^ 2 ≤ m := by omega
    exact Nat.le_log_of_pow_le (by omega) this
  have hmlt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hsucc_le_pow : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
  have hL1_le_m : L + 1 ≤ m := (hsucc_le_pow L).trans (Nat.pow_log_le_self 2 (by omega))
  have h41_le : 41 ≤ 2 ^ (2 * (L + 1)) := by
    have h6 : 6 ≤ 2 * (L + 1) := by omega
    calc 41 ≤ 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (2 * (L + 1)) := Nat.pow_le_pow_right (by omega) h6
  have h2N1_le : 2 * N + 1 ≤ 2 ^ (4 * (L + 1)) := by
    have h1 : 2 * N + 1 ≤ 41 * (m * m) := by
      have hmul : 40 * m * (L + 1) ≤ 40 * m * m := Nat.mul_le_mul_left (40 * m) hL1_le_m
      nlinarith
    have h2 : m * m ≤ 2 ^ (2 * (L + 1)) := by
      calc m * m ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul hmlt.le hmlt.le
        _ = 2 ^ (2 * (L + 1)) := by rw [← pow_add, two_mul]
    calc 2 * N + 1 ≤ 41 * (m * m) := h1
      _ ≤ 2 ^ (2 * (L + 1)) * 2 ^ (2 * (L + 1)) := Nat.mul_le_mul h41_le h2
      _ = 2 ^ (4 * (L + 1)) := by rw [← pow_add]; congr 1; omega
  have h2N_le : 2 * N ≤ 2 ^ (4 * (L + 1)) := le_trans (Nat.le_succ _) h2N1_le
  set π2N := ((Finset.Icc 1 (2 * N)).filter Nat.Prime).card
  have hpow : 2 ^ (2 * N) ≤ 2 ^ (4 * (L + 1) * (π2N + 1)) := by
    have h4N := c3_four_pow_le_primes_pow N (by nlinarith)
    have h4eq : 4 ^ N = 2 ^ (2 * N) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4eq] at h4N
    calc 2 ^ (2 * N) ≤ (2 * N + 1) * (2 * N) ^ π2N := h4N
      _ ≤ 2 ^ (4 * (L + 1)) * (2 ^ (4 * (L + 1))) ^ π2N :=
          Nat.mul_le_mul h2N1_le (Nat.pow_le_pow_left h2N_le π2N)
      _ = 2 ^ (4 * (L + 1) * (π2N + 1)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have hexp : 2 * N ≤ 4 * (L + 1) * (π2N + 1) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hπ2N_ge : 10 * m ≤ π2N + 1 := by
    have hmul : 4 * (L + 1) * (10 * m) ≤ 4 * (L + 1) * (π2N + 1) := by
      calc 4 * (L + 1) * (10 * m) = 2 * N := by rw [hN_def]; ring
        _ ≤ 4 * (L + 1) * (π2N + 1) := hexp
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hsub : (Finset.Icc 1 (2 * N)).filter Nat.Prime ⊆
      (Finset.Icc 1 (m - 1)).filter Nat.Prime ∪ (Finset.Icc m (2 * N)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    by_cases hpm : p < m
    · left; exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hcard_le : π2N ≤ ((Finset.Icc 1 (m - 1)).filter Nat.Prime).card +
      ((Finset.Icc m (2 * N)).filter Nat.Prime).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsmall : ((Finset.Icc 1 (m - 1)).filter Nat.Prime).card ≤ m - 1 := by
    calc ((Finset.Icc 1 (m - 1)).filter Nat.Prime).card
        ≤ (Finset.Icc 1 (m - 1)).card := Finset.card_filter_le _ _
      _ = m - 1 := by simp
  omega

lemma c4_separating_of_prime_nondiv_mod_p (m p : ℕ) (hp : Nat.Prime p) (hmp : m < p)
    (A : Finset ℤ) (hAp : m * p ≤ (A.filter (fun a => ¬ ((p : ℤ) ∣ a))).card) :
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨∅, Finset.empty_subset A, rfl, fun T hT S hS _ => ?_⟩
    rw [Finset.subset_empty.mp hT, Finset.subset_empty.mp hS]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hp_pos : 0 < p := hp.pos
    let Ap : Finset ℤ := A.filter (fun a => ¬ ((p : ℤ) ∣ a))
    let R : Finset ℤ := Finset.Ico (1 : ℤ) (p : ℤ)
    have hRcard : R.card = p - 1 := by
      simp only [R, Int.card_Ico]
      omega
    have hmaps : ∀ a ∈ Ap, a % (p : ℤ) ∈ R := by
      intro a ha
      have hndiv : ¬ ((p : ℤ) ∣ a) := (Finset.mem_filter.mp ha).2
      have hge : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (by omega)
      have hlt : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a (by omega)
      have hne : a % (p : ℤ) ≠ 0 := fun h0 => hndiv (Int.dvd_of_emod_eq_zero h0)
      simp only [R, Finset.mem_Ico]
      omega
    have hlt_card : R.card * (m - 1) < Ap.card := by
      rw [hRcard]
      have h1 : (p - 1) * (m - 1) < m * p := by
        calc (p - 1) * (m - 1) ≤ (p - 1) * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
          _ < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
          _ = m * p := mul_comm p m
      exact lt_of_lt_of_le h1 hAp
    obtain ⟨r, hrR, hrcard⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt_card
    have hm_le : m ≤ (Ap.filter (fun a => a % (p : ℤ) = r)).card := by omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hm_le
    refine ⟨B, hBsub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), hBcard, ?_⟩
    intro T hT S hS hsum
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hrR).1
    have hr2 : r < (p : ℤ) := (Finset.mem_Ico.mp hrR).2
    have hr_ndiv : ¬ ((p : ℤ) ∣ r) := by
      intro ⟨k, hk⟩
      have hk_pos : 0 < k := by nlinarith
      nlinarith
    have hBmod : ∀ b ∈ B, b ≡ r [ZMOD (p : ℤ)] := by
      intro b hb
      have hfb := Finset.mem_filter.mp (hBsub hb)
      show b % (p : ℤ) = r % (p : ℤ)
      rw [hfb.2, Int.emod_eq_of_lt (by omega) hr2]
    have hTmod : ∑ a ∈ T, a ≡ (T.card : ℤ) * r [ZMOD (p : ℤ)] := by
      have h1 : ∑ a ∈ T, a ≡ ∑ _a ∈ T, r [ZMOD (p : ℤ)] :=
        Int.ModEq.sum (fun a ha => hBmod a (hT ha))
      simpa only [Finset.sum_const, nsmul_eq_mul] using h1
    have hSmod : ∑ b ∈ S, b ≡ (S.card : ℤ) * r [ZMOD (p : ℤ)] := by
      have h1 : ∑ b ∈ S, b ≡ ∑ _b ∈ S, r [ZMOD (p : ℤ)] :=
        Int.ModEq.sum (fun b hb => hBmod b (hS hb))
      simpa only [Finset.sum_const, nsmul_eq_mul] using h1
    have hTSmod : (T.card : ℤ) * r ≡ (S.card : ℤ) * r [ZMOD (p : ℤ)] :=
      hTmod.symm.trans (hsum ▸ hSmod)
    have hdvd_mul : (p : ℤ) ∣ ((T.card : ℤ) - (S.card : ℤ)) * r := by
      have hsub := Int.ModEq.dvd hTSmod.symm
      simpa only [sub_mul] using hsub
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd_diff : (p : ℤ) ∣ (T.card : ℤ) - (S.card : ℤ) :=
      (hp_int.dvd_or_dvd hdvd_mul).resolve_right hr_ndiv
    have hTle : T.card ≤ m := hBcard ▸ Finset.card_le_card hT
    have hSle : S.card ≤ m := hBcard ▸ Finset.card_le_card hS
    rcases hdvd_diff with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    subst hk0
    simp only [mul_zero, sub_eq_zero, Nat.cast_inj] at hk
    exact hk

def c4_ResidualPrimeDivGap : Prop :=
  ∃ C N₀ : ℕ, 0 < C ∧ ∀ n ≥ N₀, ∀ m : ℕ, 4 ≤ m → C * m ^ 2 ≤ n →
    ∀ A : Finset ℤ, A.card = n →
      (∀ p : ℕ, Nat.Prime p → m < p → p ≤ 2 * m →
        (A.filter (fun a => ¬ ((p : ℤ) ∣ a))).card < m * p) →
      ∃ B ⊆ A, B.card = m ∧
        ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
          ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

lemma c4_target_of_open_gap (h_gap : c4_ResidualPrimeDivGap) :
    (fun n => (Erdos789.subsetSumThreshold n : ℝ)) =Θ[Filter.atTop] fun n => Real.sqrt n := by
  obtain ⟨C, N₀, hC, hgap⟩ := h_gap
  apply c2_isTheta_of_upper_and_lower
  apply c2_lower_of_separating_exists
  refine ⟨4 * C, max N₀ (16 * C), by positivity, ?_⟩
  intro n hn A hA
  let m : ℕ := Nat.sqrt (n / C)
  have h16 : 16 ≤ n / C := by
    rw [Nat.le_div_iff_mul_le hC]
    exact le_trans (le_max_right _ _) hn
  have hm4 : 4 ≤ m := by
    change 4 ≤ Nat.sqrt (n / C)
    rw [Nat.le_sqrt]
    omega
  have hCm2 : C * m ^ 2 ≤ n := by
    have hmsq : m ^ 2 ≤ n / C := by
      simpa only [sq] using Nat.sqrt_le (n / C)
    exact le_trans (Nat.mul_le_mul_left C hmsq) (Nat.mul_div_le n C)
  have hn_le : n ≤ 4 * C * m ^ 2 := by
    have hlt : n / C < (m + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt (n / C)
    have hdiv_le : n / C + 1 ≤ (m + 1) ^ 2 := Nat.succ_le_of_lt hlt
    have hn_lt : n < C * (n / C + 1) := by
      have hmod := Nat.div_add_mod n C
      have hmlt := Nat.mod_lt n hC
      nlinarith
    have hsq : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    nlinarith
  by_cases hall : ∀ p : ℕ, Nat.Prime p → m < p → p ≤ 2 * m →
      (A.filter (fun a => ¬ ((p : ℤ) ∣ a))).card < m * p
  · obtain ⟨B, hBsub, hBcard, hBsep⟩ :=
      hgap n (le_trans (le_max_left _ _) hn) m hm4 hCm2 A hA hall
    refine ⟨B, hBsub, ?_, hBsep⟩
    rw [hBcard]
    exact hn_le
  · push Not at hall
    obtain ⟨p, hp, hmp, _, hAp⟩ := hall
    obtain ⟨B, hBsub, hBcard, hBsep⟩ :=
      c4_separating_of_prime_nondiv_mod_p m p hp hmp A hAp
    refine ⟨B, hBsub, ?_, fun T hT S hS _ _ hsum => hBsep T hT S hS hsum⟩
    rw [hBcard]
    exact hn_le

lemma c5_separating_of_phi_mod_p (m p : ℕ) (hp : Nat.Prime p) (hmp : m < p)
    (A' : Finset ℤ) (φ : ℤ → ℤ)
    (hhom : ∀ T ⊆ A', ∀ S ⊆ A', Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b)
    (hcard : (p - 1) * m ≤ (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card) :
    ∃ B ⊆ A', B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  have : Fact p.Prime := ⟨hp⟩
  let A_nd : Finset ℤ := A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))
  let R : Finset (ZMod p) := Finset.univ.erase 0
  have hRcard : R.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
  have hmaps : ∀ a ∈ A_nd, (φ a : ZMod p) ∈ R := by
    intro a ha
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    have hnd : ¬ ((p : ℤ) ∣ φ a) := (Finset.mem_filter.mp ha).2
    intro h0
    exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd (φ a) p).mp h0)
  have hRne : R.Nonempty := by
    rw [← Finset.card_pos, hRcard]
    have := hp.two_le
    omega
  have hmul : R.card * m ≤ A_nd.card := by
    rw [hRcard]; exact hcard
  obtain ⟨r, hrR, hrcard⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps hRne hmul
  have hr0 : r ≠ 0 := (Finset.mem_erase.mp hrR).1
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrcard
  have hBA' : B ⊆ A' := by
    intro b hb
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hBsub hb)).1).1
  have hBmod : ∀ b ∈ B, (φ b : ZMod p) = r := by
    intro b hb
    exact (Finset.mem_filter.mp (hBsub hb)).2
  refine ⟨B, hBA', hBcard, ?_⟩
  intro T hTB S hSB hsum
  let T' : Finset ℤ := T \ S
  let S' : Finset ℤ := S \ T
  have hT'B : T' ⊆ B := fun x hx => hTB (Finset.mem_sdiff.mp hx).1
  have hS'B : S' ⊆ B := fun x hx => hSB (Finset.mem_sdiff.mp hx).1
  have hdisj : Disjoint T' S' := by
    rw [Finset.disjoint_left]
    intro x hxT hxS
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_sdiff.mp hxS).1
  have hcardsum : T'.card + S'.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hBcard]
    exact Finset.card_le_card (Finset.union_subset hT'B hS'B)
  have hsum' : ∑ a ∈ T', a = ∑ b ∈ S', b := by
    have h1 : ∑ a ∈ T', a + ∑ a ∈ T ∩ S, a = ∑ a ∈ T, a := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
    have h2 : ∑ b ∈ S', b + ∑ b ∈ S ∩ T, b = ∑ b ∈ S, b := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2
    linarith
  have hphi : ∑ a ∈ T', φ a = ∑ b ∈ S', φ b :=
    hhom T' (hT'B.trans hBA') S' (hS'B.trans hBA') hdisj hcardsum hsum'
  have hphi_zmod : ((∑ a ∈ T', φ a : ℤ) : ZMod p) = ((∑ b ∈ S', φ b : ℤ) : ZMod p) :=
    congrArg (Int.cast : ℤ → ZMod p) hphi
  rw [Int.cast_sum, Int.cast_sum] at hphi_zmod
  have hT'z : ∑ a ∈ T', (φ a : ZMod p) = (T'.card : ZMod p) * r := by
    rw [Finset.sum_congr rfl (fun a ha => hBmod a (hT'B ha)), Finset.sum_const, nsmul_eq_mul]
  have hS'z : ∑ b ∈ S', (φ b : ZMod p) = (S'.card : ZMod p) * r := by
    rw [Finset.sum_congr rfl (fun b hb => hBmod b (hS'B hb)), Finset.sum_const, nsmul_eq_mul]
  rw [hT'z, hS'z] at hphi_zmod
  have hcard_zmod : (T'.card : ZMod p) = (S'.card : ZMod p) := mul_right_cancel₀ hr0 hphi_zmod
  have hT'lt : T'.card < p := lt_of_le_of_lt (by omega) hmp
  have hS'lt : S'.card < p := lt_of_le_of_lt (by omega) hmp
  have hcard' : T'.card = S'.card := by
    have hval := congrArg ZMod.val hcard_zmod
    rwa [ZMod.val_natCast_of_lt hT'lt, ZMod.val_natCast_of_lt hS'lt] at hval
  have hTdecomp : T'.card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
  have hSdecomp : S'.card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
  rw [Finset.inter_comm] at hSdecomp
  omega

lemma c6_cramer_orth_basis (r d m : ℕ) (M : Matrix (Fin r) (Fin d) ℤ)
    (hM : ∀ k i, (M k i).natAbs ≤ m)
    (ι : Fin r ↪ Fin d) (hdet : (M.submatrix id ι).det ≠ 0) :
    ∃ (w : {q : Fin d // q ∉ Set.range ι} → Fin d → ℤ),
      (∀ q k, ∑ i, M k i * w q i = 0) ∧
      (∀ q i, (w q i).natAbs ≤ r.factorial * m ^ r) ∧
      (∀ e : Fin d → ℤ, (∀ k, ∑ i, M k i * e i = 0) →
        ∃ (Δ : ℤ), Δ ≠ 0 ∧ ∀ i, Δ * e i = ∑ q, e q.1 * w q i) := by
  classical
  let A : Matrix (Fin r) (Fin r) ℤ := M.submatrix id ι
  let Δ : ℤ := A.det
  have hΔ : Δ ≠ 0 := hdet
  let b : {q : Fin d // q ∉ Set.range ι} → Fin r → ℤ := fun q k => M k q.1
  let x : {q : Fin d // q ∉ Set.range ι} → Fin r → ℤ := fun q => A.cramer (b q)
  let w : {q : Fin d // q ∉ Set.range ι} → Fin d → ℤ := fun q i =>
    if h : i ∈ Set.range ι then -(x q (Classical.choose h))
    else if i = q.1 then Δ
    else 0
  have hw_piv : ∀ q (j : Fin r), w q (ι j) = -(x q j) := by
    intro q j
    have hmem : ι j ∈ Set.range ι := ⟨j, rfl⟩
    simp only [w, hmem, ↓reduceDIte]
    have hch : Classical.choose hmem = j := ι.injective (Classical.choose_spec hmem)
    rw [hch]
  have hw_self : ∀ q, w q q.1 = Δ := by
    intro q
    simp only [w, q.2, ↓reduceDIte, ↓reduceIte]
  have hw_other : ∀ q i, i ∉ Set.range ι → i ≠ q.1 → w q i = 0 := by
    intro q i hi hne
    simp only [w, hi, hne, ↓reduceDIte, ↓reduceIte]
  have horth : ∀ q k, ∑ i, M k i * w q i = 0 := by
    intro q k
    let S : Finset (Fin d) := insert q.1 (Finset.univ.image ι)
    have hsub : ∑ i : Fin d, M k i * w q i = ∑ i ∈ S, M k i * w q i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hiS
      have hne : i ≠ q.1 := by
        intro h
        exact hiS (h ▸ Finset.mem_insert_self q.1 _)
      have hnr : i ∉ Set.range ι := by
        intro ⟨j, hj⟩
        apply hiS
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      rw [hw_other q i hnr hne, mul_zero]
    rw [hsub]
    have hq_not_img : q.1 ∉ Finset.univ.image ι := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact q.2 ⟨j, hj⟩
    rw [Finset.sum_insert hq_not_img, hw_self q]
    rw [Finset.sum_image (fun a _ b _ hab => ι.injective hab)]
    have hcram : ∑ j : Fin r, M k (ι j) * x q j = Δ * M k q.1 := by
      have hmc := congr_fun (Matrix.mulVec_cramer A (b q)) k
      simpa [Matrix.mulVec, dotProduct, A, x, b, Δ] using hmc
    have hneg : ∑ j : Fin r, M k (ι j) * w q (ι j) = -(∑ j : Fin r, M k (ι j) * x q j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_piv q j, mul_neg]
    rw [hneg, hcram]
    ring
  have hbound : ∀ q i, (w q i).natAbs ≤ r.factorial * m ^ r := by
    intro q i
    by_cases h : i ∈ Set.range ι
    · rcases h with ⟨j, rfl⟩
      rw [hw_piv q j, Int.natAbs_neg]
      have hx_det : x q j = (A.updateCol j (b q)).det := Matrix.cramer_apply A (b q) j
      rw [hx_det]
      apply c2_det_natAbs_le
      intro k l
      by_cases hlj : l = j
      · subst hlj
        simp only [Matrix.updateCol_self, b]
        exact hM k q.1
      · simp only [Matrix.updateCol_ne hlj, A, Matrix.submatrix_apply, id_eq]
        exact hM k (ι l)
    · by_cases hiq : i = q.1
      · subst hiq
        rw [hw_self q]
        apply c2_det_natAbs_le
        intro k l
        exact hM k (ι l)
      · rw [hw_other q i h hiq, Int.natAbs_zero]
        exact Nat.zero_le _
  refine ⟨w, horth, hbound, ?_⟩
  intro e he
  refine ⟨Δ, hΔ, ?_⟩
  let u : Fin d → ℤ := fun i => Δ * e i - ∑ q, e q.1 * w q i
  have hu_nonpiv : ∀ i, i ∉ Set.range ι → u i = 0 := by
    intro i hi
    let q0 : {q : Fin d // q ∉ Set.range ι} := ⟨i, hi⟩
    have hsum : ∑ q : {q : Fin d // q ∉ Set.range ι}, e q.1 * w q i = e i * Δ := by
      rw [Finset.sum_eq_single q0]
      · exact congrArg (e i * ·) (hw_self q0)
      · intro q _ hqne
        have hne : i ≠ q.1 := fun h => hqne (Subtype.ext h.symm)
        rw [hw_other q i hi hne, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ q0) hnot
    dsimp only [u]
    rw [hsum]
    ring
  have hu_orth : ∀ k, ∑ i, M k i * u i = 0 := by
    intro k
    have hexp : ∑ i : Fin d, M k i * u i =
        Δ * (∑ i : Fin d, M k i * e i) -
        ∑ q : {q : Fin d // q ∉ Set.range ι}, e q.1 * (∑ i : Fin d, M k i * w q i) := by
      have h1 : ∑ i : Fin d, M k i * u i =
          (∑ i : Fin d, M k i * (Δ * e i)) -
          (∑ i : Fin d, M k i * (∑ q, e q.1 * w q i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [u]
        ring
      rw [h1]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, he k, mul_zero, zero_sub]
    have hz : ∑ q : {q : Fin d // q ∉ Set.range ι}, e q.1 * (∑ i : Fin d, M k i * w q i) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [horth q k, mul_zero]
    rw [hz, neg_zero]
  let v : Fin r → ℤ := fun j => u (ι j)
  have hAv : A.mulVec v = 0 := by
    ext k
    have hsub : ∑ i : Fin d, M k i * u i = ∑ i ∈ Finset.univ.image ι, M k i * u i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hiimg
      have hnr : i ∉ Set.range ι := by
        intro ⟨j, hj⟩
        exact hiimg (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      rw [hu_nonpiv i hnr, mul_zero]
    have hsum_img : ∑ i ∈ Finset.univ.image ι, M k i * u i = ∑ j : Fin r, M k (ι j) * u (ι j) :=
      Finset.sum_image (fun a _ b _ hab => ι.injective hab)
    have hk := hu_orth k
    rw [hsub, hsum_img] at hk
    simpa [Matrix.mulVec, dotProduct, A, v] using hk
  have hadj : (A.adjugate * A).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul] at hadj
  have hv0 : ∀ j : Fin r, u (ι j) = 0 := by
    intro j
    have hj := congr_fun hadj j
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left hΔ
  intro i
  have hui : u i = 0 := by
    by_cases h : i ∈ Set.range ι
    · rcases h with ⟨j, rfl⟩
      exact hv0 j
    · exact hu_nonpiv i h
  exact sub_eq_zero.mp hui

lemma c7_prod_primes_le_four_pow (n : ℕ) :
    ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n ≤ 2
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hnnp : ¬ Nat.Prime n := by
          intro hp
          have h2dvd : 2 ∣ n := ⟨k, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
        have hsub : (Finset.Icc 1 n).filter Nat.Prime = (Finset.Icc 1 (n - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have hpeq : p = n := by omega
            exact hnnp (hpeq ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        have hih := ih (n - 1) (by omega)
        calc ∏ p ∈ (Finset.Icc 1 (n - 1)).filter Nat.Prime, p
            ≤ 4 ^ (n - 1) := hih
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      · have hsplit : (Finset.Icc 1 n).filter Nat.Prime =
            (Finset.Icc 1 (k + 1)).filter Nat.Prime ∪ (Finset.Icc (k + 2) n).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hpk : p ≤ k + 1
            · left; exact ⟨⟨h1, hpk⟩, hp⟩
            · right; exact ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (k + 1)).filter Nat.Prime)
            ((Finset.Icc (k + 2) n).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
          omega
        rw [hsplit, Finset.prod_union hdisj]
        have hpart1 : ∏ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, p ≤ 4 ^ (k + 1) :=
          ih (k + 1) (by omega)
        have hchoose_pos : 0 < n.choose k := Nat.choose_pos (by omega)
        have hdvd : (∏ p ∈ (Finset.Icc (k + 2) n).filter Nat.Prime, p) ∣ n.choose k := by
          refine Finset.prod_primes_dvd (n.choose k) (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
          intro p hp
          rw [Finset.mem_filter, Finset.mem_Icc] at hp
          have hfac : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
            have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
            linarith
          have hp_dvd_n : p ∣ n.factorial := hp.2.dvd_factorial.mpr hp.1.2
          rw [← hfac] at hp_dvd_n
          rcases hp.2.dvd_mul.mp hp_dvd_n with h1 | h2
          · exact h1
          · rcases hp.2.dvd_mul.mp h2 with h2a | h2b
            · have := hp.2.dvd_factorial.mp h2a; omega
            · have := hp.2.dvd_factorial.mp h2b; omega
        have hpart2_le_choose : ∏ p ∈ (Finset.Icc (k + 2) n).filter Nat.Prime, p ≤ n.choose k :=
          Nat.le_of_dvd hchoose_pos hdvd
        have hchoose_le : n.choose k ≤ 4 ^ k := by
          have hsum : ∑ j ∈ Finset.range (n + 1), n.choose j = 2 ^ n := Nat.sum_range_choose n
          have hsymm : n.choose (k + 1) = n.choose k := by
            have h := Nat.choose_symm (show k ≤ n by omega)
            have hsub' : n - k = k + 1 := by omega
            rw [hsub'] at h
            exact h
          have hmem1 : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have hmem2 : k + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          have hpair : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hle_sum : ∑ j ∈ ({k, k + 1} : Finset ℕ), n.choose j ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
            Finset.sum_le_sum_of_subset hpair
          rw [Finset.sum_pair (by omega : k ≠ k + 1), hsymm, hsum] at hle_sum
          have hpow : 2 ^ n = 2 * 4 ^ k := by
            rw [hk, pow_succ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            ring
          omega
        calc (∏ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Icc (k + 2) n).filter Nat.Prime, p)
            ≤ 4 ^ (k + 1) * 4 ^ k := Nat.mul_le_mul hpart1 (hpart2_le_choose.trans hchoose_le)
          _ = 4 ^ n := by rw [← pow_add]; congr 1; omega

lemma c7_aux_pow_eight (s : ℕ) (hs : 12 ≤ s) : (s + 1) ^ 8 ≤ 8 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h45 : 4 * (k + 2) ≤ 5 * (k + 1) := by omega
    have hpow : (4 * (k + 2)) ^ 8 ≤ (5 * (k + 1)) ^ 8 := Nat.pow_le_pow_left h45 8
    rw [mul_pow, mul_pow] at hpow
    have h58 : 5 ^ 8 ≤ 8 * 4 ^ 8 := by norm_num
    have h1 : 4 ^ 8 * (k + 2) ^ 8 ≤ 4 ^ 8 * (8 * (k + 1) ^ 8) := by
      calc 4 ^ 8 * (k + 2) ^ 8 ≤ 5 ^ 8 * (k + 1) ^ 8 := hpow
        _ ≤ (8 * 4 ^ 8) * (k + 1) ^ 8 := Nat.mul_le_mul_right _ h58
        _ = 4 ^ 8 * (8 * (k + 1) ^ 8) := by ring
    have h2 : (k + 2) ^ 8 ≤ 8 * (k + 1) ^ 8 := Nat.le_of_mul_le_mul_left h1 (by positivity)
    calc (k + 1 + 1) ^ 8 = (k + 2) ^ 8 := rfl
      _ ≤ 8 * (k + 1) ^ 8 := h2
      _ ≤ 8 * 8 ^ k := Nat.mul_le_mul_left 8 ih
      _ = 8 ^ (k + 1) := by rw [pow_succ']

lemma c7_aux_linear_le_pow2 (m : ℕ) (hm : 16 ≤ m) : 16 * m + 1 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    omega

def c7_HighRankLargeHeightGap : Prop :=
  ∃ C M₀ : ℕ, ∀ m ≥ M₀, ∀ A : Finset ℤ, C * m ^ 2 ≤ A.card →
    (∀ D ⊆ A, c2_IsDissociated D → D.card < m) →
    (∀ A' ⊆ A, 32 * m ^ 2 ≤ A'.card → ∀ φ : ℤ → ℤ,
      (∀ T ⊆ A', ∀ S ⊆ A', Disjoint T S → T.card + S.card ≤ m →
        ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b) →
      ∃ a ∈ A', φ a = 0 ∨ 2 ^ m < (φ a).natAbs ^ 4) →
    ∃ B ⊆ A, B.card = m ∧ ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

lemma c7_le_subsetSumThreshold (n m : ℕ) (h : Erdos789.IsSubsetSumSeparatingCard n m) :
    m ≤ Erdos789.subsetSumThreshold n := by
  unfold Erdos789.subsetSumThreshold
  refine le_csSup ?_ h
  refine ⟨n, ?_⟩
  intro k hk
  let A : Finset ℤ := (Finset.range n).map ⟨Nat.cast, Nat.cast_injective⟩
  have hAcard : A.card = n := by
    rw [Finset.card_map, Finset.card_range]
  obtain ⟨B, hBA, hkB, _⟩ := hk A hAcard
  exact hkB.trans ((Finset.card_le_card hBA).trans hAcard.le)

lemma c7_factorial_le_pow (r m : ℕ) (hrm : r ≤ m) : r.factorial ≤ m ^ r := by
  induction r with
  | zero => simp only [Nat.factorial_zero, pow_zero, le_refl]
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul hrm (ih (by omega))

lemma c8_toy_siegel_kernel_vector (r d m H : ℕ) (M : Matrix (Fin r) (Fin d) ℤ)
    (hM : ∀ k i, (M k i).natAbs ≤ m)
    (hcard : (2 * d * m * H + 1) ^ r < (H + 1) ^ d) :
    ∃ w : Fin d → ℤ, w ≠ 0 ∧ (∀ i, (w i).natAbs ≤ H) ∧
      ∀ k : Fin r, ∑ i : Fin d, M k i * w i = 0 := by
  let S : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (0 : ℤ) (H : ℤ))
  let B : ℤ := ((d * m * H : ℕ) : ℤ)
  let T : Finset (Fin r → ℤ) := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-B) B)
  let f : (Fin d → ℤ) → (Fin r → ℤ) := fun x k => ∑ i : Fin d, M k i * x i
  have hmaps : Set.MapsTo f S T := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hx ⊢
    intro k
    rw [Finset.mem_Icc]
    have habs : |∑ i : Fin d, M k i * x i| ≤ B := by
      calc |∑ i : Fin d, M k i * x i|
          ≤ ∑ i : Fin d, |M k i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |M k i| * |x i| := by
            congr 1; ext i; exact abs_mul _ _
        _ ≤ ∑ _i : Fin d, (m : ℤ) * (H : ℤ) := by
            apply Finset.sum_le_sum
            intro i _
            have hxi := Finset.mem_Icc.mp (hx i)
            have h1 : |M k i| ≤ (m : ℤ) := by
              have := hM k i
              have hnat : |M k i| = ((M k i).natAbs : ℤ) := Int.abs_eq_natAbs (M k i)
              rw [hnat]; exact_mod_cast this
            have h2 : |x i| ≤ (H : ℤ) := abs_le.mpr ⟨by omega, hxi.2⟩
            exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg m)
        _ = (d : ℤ) * ((m : ℤ) * (H : ℤ)) := by simp
        _ = B := by simp only [B]; push_cast; ring
    exact abs_le.mp habs
  have hScard : S.card = (H + 1) ^ d := by
    simp only [S, Fintype.card_piFinset, Int.card_Icc, sub_zero, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have h1 : (H : ℤ) + 1 = ((H + 1 : ℕ) : ℤ) := by omega
    rw [h1, Int.toNat_natCast]
  have hTcard : T.card = (2 * d * m * H + 1) ^ r := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have h1 : B + 1 - -B = ((2 * d * m * H + 1 : ℕ) : ℤ) := by
      simp only [B]; push_cast; ring
    rw [h1, Int.toNat_natCast]
  have hlt : T.card < S.card := by rw [hTcard, hScard]; exact hcard
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  refine ⟨fun i => x i - y i, ?_, ?_, ?_⟩
  · intro h0
    apply hxy
    funext i
    have hi : x i - y i = 0 := congrFun h0 i
    omega
  · intro i
    rw [Fintype.mem_piFinset] at hx hy
    have hxi := Finset.mem_Icc.mp (hx i)
    have hyi := Finset.mem_Icc.mp (hy i)
    dsimp only
    omega
  · intro k
    have hk : f x k = f y k := congrFun hfxy k
    simp only [f] at hk
    calc ∑ i : Fin d, M k i * (x i - y i)
        = ∑ i : Fin d, (M k i * x i - M k i * y i) := by
            congr 1; ext i; ring
      _ = (∑ i : Fin d, M k i * x i) - ∑ i : Fin d, M k i * y i := Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hk

lemma c8_toy_siegel_beats_cramer (M : Matrix (Fin 15) (Fin 60) ℤ)
    (hM : ∀ k i, (M k i).natAbs ≤ 64) :
    ∃ w : Fin 60 → ℤ, w ≠ 0 ∧ (∀ k, ∑ i, M k i * w i = 0) ∧
      (60 * (Finset.univ.sup (fun i => (w i).natAbs))) ^ 4 ≤ 2 ^ 64 := by
  have h1 : 2 * 60 * 64 * 31 + 1 ≤ 2 ^ 18 := by decide
  have h2 : 1 < 2 := by decide
  have h3 : 18 * 15 < 5 * 60 := by decide
  have h4 : (2 ^ 5 : ℕ) = 31 + 1 := by decide
  have hcard : (2 * 60 * 64 * 31 + 1) ^ 15 < (31 + 1) ^ 60 := by
    calc (2 * 60 * 64 * 31 + 1) ^ 15
        ≤ (2 ^ 18) ^ 15 := Nat.pow_le_pow_left h1 15
      _ = 2 ^ (18 * 15) := (Nat.pow_mul 2 18 15).symm
      _ < 2 ^ (5 * 60) := Nat.pow_lt_pow_right h2 h3
      _ = (2 ^ 5) ^ 60 := Nat.pow_mul 2 5 60
      _ = (31 + 1) ^ 60 := by rw [h4]
  obtain ⟨w, hw0, hwH, hMw⟩ := c8_toy_siegel_kernel_vector 15 60 64 31 M hM hcard
  refine ⟨w, hw0, hMw, ?_⟩
  have hsup : Finset.univ.sup (fun i => (w i).natAbs) ≤ 31 :=
    Finset.sup_le (fun i _ => hwH i)
  have hmul : 60 * Finset.univ.sup (fun i => (w i).natAbs) ≤ 2 ^ 11 := by omega
  have h5 : 11 * 4 ≤ 64 := by decide
  calc (60 * Finset.univ.sup (fun i => (w i).natAbs)) ^ 4
      ≤ (2 ^ 11) ^ 4 := Nat.pow_le_pow_left hmul 4
    _ = 2 ^ (11 * 4) := (Nat.pow_mul 2 11 4).symm
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h5

lemma c9_primes_Ioc_lower (m : ℕ) (hm : 16 ≤ m) :
    13 * m ≤ Nat.log 2 m * ((Finset.Ioc m (64 * m)).filter Nat.Prime).card := by
  set L : ℕ := Nat.log 2 m
  set s : ℕ := L / 2
  have hL4 : 4 ≤ L := by
    have h16 : 2 ^ 4 ≤ m := by omega
    exact Nat.le_log_of_pow_le (by omega) h16
  have hs2 : 2 ≤ s := by omega
  have h2L_le_m : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hL7_le_2L : L + 7 ≤ 2 ^ L := by
    have haux : ∀ k, 4 ≤ k → k + 7 ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ n ih =>
        by_cases hn : 4 ≤ n
        · have hih := ih hn
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
          omega
        · have : n = 3 := by omega
          subst this
          omega
    exact haux L hL4
  set Pm : Finset ℕ := (Finset.Icc 1 m).filter Nat.Prime
  set P64 : Finset ℕ := (Finset.Icc 1 (64 * m)).filter Nat.Prime
  set Pioc : Finset ℕ := (Finset.Ioc m (64 * m)).filter Nat.Prime
  have hs_Pm : s * Pm.card ≤ 3 * m := by
    set Plo : Finset ℕ := Pm.filter (fun p => p ≤ 2 ^ s)
    set Phi : Finset ℕ := Pm.filter (fun p => ¬ p ≤ 2 ^ s)
    have hsplit : Plo.card + Phi.card = Pm.card :=
      Finset.card_filter_add_card_filter_not (s := Pm) (p := fun p => p ≤ 2 ^ s)
    have hlo_card : Plo.card ≤ 2 ^ s := by
      have hsub : Plo ⊆ Finset.Icc 1 (2 ^ s) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpPm, hple⟩
        rcases Finset.mem_filter.mp hpPm with ⟨hpIcc, _⟩
        rw [Finset.mem_Icc] at hpIcc ⊢
        exact ⟨hpIcc.1, hple⟩
      calc Plo.card ≤ (Finset.Icc 1 (2 ^ s)).card := Finset.card_le_card hsub
        _ = 2 ^ s := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hs_lo : s * Plo.card ≤ m := by
      have hs_lt : s ≤ 2 ^ s := Nat.le_of_lt Nat.lt_two_pow_self
      calc s * Plo.card ≤ s * 2 ^ s := Nat.mul_le_mul_left s hlo_card
        _ ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) hs_lt
        _ = 2 ^ (2 * s) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ m := h2L_le_m
    have hs_hi : s * Phi.card ≤ 2 * m := by
      have hprod_le : (2 ^ s) ^ Phi.card ≤ ∏ p ∈ Phi, p := by
        calc (2 ^ s) ^ Phi.card = ∏ _p ∈ Phi, 2 ^ s := by simp only [Finset.prod_const]
          _ ≤ ∏ p ∈ Phi, p := by
              refine Finset.prod_le_prod' fun p hp => ?_
              have hp' := (Finset.mem_filter.mp hp).2
              omega
      have hprod_sub : ∏ p ∈ Phi, p ≤ ∏ p ∈ Pm, p := by
        have hsdiff := Finset.prod_sdiff (f := fun p : ℕ => p) (Finset.filter_subset (fun p => ¬ p ≤ 2 ^ s) Pm)
        have hone : 1 ≤ ∏ p ∈ Pm \ Phi, p :=
          Finset.one_le_prod fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.one_le
        rw [← hsdiff]
        exact Nat.le_mul_of_pos_left _ hone
      have h4m : ∏ p ∈ Pm, p ≤ 4 ^ m := c7_prod_primes_le_four_pow m
      have hpow_le : 2 ^ (s * Phi.card) ≤ 2 ^ (2 * m) := by
        calc 2 ^ (s * Phi.card) = (2 ^ s) ^ Phi.card := by rw [pow_mul]
          _ ≤ ∏ p ∈ Phi, p := hprod_le
          _ ≤ ∏ p ∈ Pm, p := hprod_sub
          _ ≤ 4 ^ m := h4m
          _ = 2 ^ (2 * m) := by
              have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
              rw [h4, ← pow_mul]
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
    rw [← hsplit, mul_add]
    omega
  have hPm_bound : 2 * L * Pm.card ≤ 15 * m := by
    have h2L_5s : 2 * L ≤ 5 * s := by omega
    calc 2 * L * Pm.card ≤ 5 * s * Pm.card := Nat.mul_le_mul_right Pm.card h2L_5s
      _ = 5 * (s * Pm.card) := by ring
      _ ≤ 5 * (3 * m) := Nat.mul_le_mul_left 5 hs_Pm
      _ = 15 * m := by omega
  have hP64_lower : 64 * m ≤ (L + 7) * (P64.card + 1) := by
    have hcheb := c3_four_pow_le_primes_pow (32 * m) (by omega)
    have h64_eq : 2 * (32 * m) = 64 * m := by omega
    rw [h64_eq] at hcheb
    have h64_pow : 64 * m + 1 ≤ 2 ^ (L + 7) := by
      have h26 : 64 * 2 ^ (L + 1) = 2 ^ (L + 7) := by
        have : (64 : ℕ) = 2 ^ 6 := by norm_num
        rw [this, ← pow_add]
        congr 1
        omega
      omega
    have h2pow : 2 ^ (64 * m) ≤ 2 ^ ((L + 7) * (P64.card + 1)) := by
      calc 2 ^ (64 * m) = 4 ^ (32 * m) := by
            have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
            rw [h4, ← pow_mul]
            congr 1
            omega
        _ ≤ (64 * m + 1) * (64 * m) ^ P64.card := hcheb
        _ ≤ 2 ^ (L + 7) * (2 ^ (L + 7)) ^ P64.card :=
            Nat.mul_le_mul h64_pow (Nat.pow_le_pow_left (by omega) P64.card)
        _ = 2 ^ ((L + 7) * (P64.card + 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2pow
  have hP64_eq : P64.card = Pm.card + Pioc.card := by
    have hdisj : Disjoint Pm Pioc := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter, Finset.mem_Icc] at hp1
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp2
      omega
    have hunion : P64 = Pm ∪ Pioc := by
      ext p
      simp only [P64, Pm, Pioc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hL7_3L : L + 7 ≤ 3 * L := by omega
  have hL7_m : L + 7 ≤ m := le_trans hL7_le_2L h2L_le_m
  have hterm1 : 2 * (L + 7) * Pm.card ≤ 45 * m := by
    calc 2 * (L + 7) * Pm.card ≤ 2 * (3 * L) * Pm.card :=
          Nat.mul_le_mul_right Pm.card (Nat.mul_le_mul_left 2 hL7_3L)
      _ = 3 * (2 * L * Pm.card) := by ring
      _ ≤ 3 * (15 * m) := Nat.mul_le_mul_left 3 hPm_bound
      _ = 45 * m := by omega
  have hterm3 : 2 * (L + 7) * Pioc.card ≤ 6 * (L * Pioc.card) := by
    calc 2 * (L + 7) * Pioc.card ≤ 2 * (3 * L) * Pioc.card :=
          Nat.mul_le_mul_right Pioc.card (Nat.mul_le_mul_left 2 hL7_3L)
      _ = 6 * (L * Pioc.card) := by ring
  have h128 : 128 * m ≤ 2 * (L + 7) * (Pm.card + Pioc.card + 1) := by
    rw [← hP64_eq]
    calc 128 * m = 2 * (64 * m) := by omega
      _ ≤ 2 * ((L + 7) * (P64.card + 1)) := Nat.mul_le_mul_left 2 hP64_lower
      _ = 2 * (L + 7) * (P64.card + 1) := by rw [mul_assoc]
  have hexp : 2 * (L + 7) * (Pm.card + Pioc.card + 1) =
      2 * (L + 7) * Pm.card + 2 * (L + 7) * Pioc.card + 2 * (L + 7) := by ring
  rw [hexp] at h128
  omega

lemma c10_natAbs_sum_le {α : Type} (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Int.natAbs_zero, le_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

lemma c10_siegel_low_height_of_large_codim
    (r d m : ℕ) (hm : 16 ≤ m) (hd : d < m) (hcodim : Nat.log 2 m ≤ d - r)
    (M : Matrix (Fin r) (Fin d) ℤ) (hM : ∀ k i, (M k i).natAbs ≤ m) :
    ∃ w : Fin d → ℤ, w ≠ 0 ∧ (∀ i, (w i).natAbs ≤ 2 ^ (3 * m)) ∧ (∀ k, ∑ i, M k i * w i = 0) := by
  let L := Nat.log 2 m
  have hL4 : 4 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hdm_lt : 2 * d * m < 2 ^ (3 * L) := by
    have h1 : d * m < 2 ^ (L + 1) * 2 ^ (L + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt (lt_trans hd hm_lt) hm_lt
    have h2 : 2 * d * m < 2 ^ (2 * L + 3) := by
      have hpow : 2 * (2 ^ (L + 1) * 2 ^ (L + 1)) = 2 ^ (2 * L + 3) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      calc 2 * d * m = 2 * (d * m) := by ring
        _ < 2 * (2 ^ (L + 1) * 2 ^ (L + 1)) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = 2 ^ (2 * L + 3) := hpow
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
  let H := 2 ^ (3 * m)
  have hH_pos : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hbase : 2 * d * m * H + 1 ≤ 2 ^ (3 * L) * H := by
    have h1 : 2 * d * m * H + 1 ≤ (2 * d * m + 1) * H := by nlinarith
    have h2 : 2 * d * m + 1 ≤ 2 ^ (3 * L) := hdm_lt
    exact le_trans h1 (Nat.mul_le_mul_right H h2)
  have hr_lt_d : r < d := by omega
  have hr_lt_m : r < m := lt_trans hr_lt_d hd
  have hexp_lt : 3 * L * r < 3 * m * (d - r) := by
    have h1 : L * r < m * L := by
      rw [mul_comm m L]
      exact Nat.mul_lt_mul_of_pos_left hr_lt_m (by omega)
    have h2 : m * L ≤ m * (d - r) := Nat.mul_le_mul_left m hcodim
    calc 3 * L * r = 3 * (L * r) := by ring
      _ < 3 * (m * (d - r)) := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) (by omega)
      _ = 3 * m * (d - r) := by ring
  have hpow_lt : 2 ^ (3 * L * r) < H ^ (d - r) := by
    change 2 ^ (3 * L * r) < (2 ^ (3 * m)) ^ (d - r)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) hexp_lt
  have hcard : (2 * d * m * H + 1) ^ r < (H + 1) ^ d := by
    calc (2 * d * m * H + 1) ^ r
        ≤ (2 ^ (3 * L) * H) ^ r := Nat.pow_le_pow_left hbase r
      _ = 2 ^ (3 * L * r) * H ^ r := by rw [mul_pow, ← pow_mul]
      _ < H ^ (d - r) * H ^ r :=
          Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos (by omega))
      _ = H ^ d := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hr_lt_d)]
      _ ≤ (H + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ H) d
  exact c8_toy_siegel_kernel_vector r d m H M hM hcard

lemma c10_primes_Ioc16_lower (m : ℕ) (hm : 64 ≤ m) :
    m ≤ 2 * Nat.log 2 m * ((Finset.Ioc m (16 * m)).filter Nat.Prime).card := by
  classical
  let L := Nat.log 2 m
  have hL6 : 6 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2L_le : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  let k := L / 2
  have hk3 : 3 ≤ k := by omega
  have h2k_le : 2 * k ≤ L := by omega
  have h2L_5k : 2 * L ≤ 5 * k := by omega
  let Pm := (Finset.Icc 1 m).filter Nat.Prime
  let P16 := (Finset.Icc 1 (16 * m)).filter Nat.Prime
  let PIoc := (Finset.Ioc m (16 * m)).filter Nat.Prime
  have hsplit_16 : P16.card = Pm.card + PIoc.card := by
    have hunion : P16 = Pm ∪ PIoc := by
      ext p
      simp only [P16, Pm, PIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint Pm PIoc := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Pm, PIoc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hk_Pm : k * Pm.card ≤ 3 * m := by
    let S1 := (Finset.Icc 1 (2 ^ k)).filter Nat.Prime
    let S2 := (Finset.Ioc (2 ^ k) m).filter Nat.Prime
    have hPm_sub : Pm ⊆ S1 ∪ S2 := by
      intro p hp
      simp only [Pm, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      by_cases hpk : p ≤ 2 ^ k
      · exact Or.inl ⟨⟨hp.1.1, hpk⟩, hp.2⟩
      · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hPm_le : Pm.card ≤ S1.card + S2.card :=
      le_trans (Finset.card_le_card hPm_sub) (Finset.card_union_le S1 S2)
    have hS1_le : S1.card ≤ 2 ^ k := by
      calc S1.card ≤ (Finset.Icc 1 (2 ^ k)).card := Finset.card_filter_le _ _
        _ = 2 ^ k := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hk_S1 : k * S1.card ≤ m := by
      have hk_pow : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
      calc k * S1.card ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hk_pow hS1_le
        _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) h2k_le
        _ ≤ m := h2L_le
    have hS2_sub : S2 ⊆ Pm := by
      intro p hp
      simp only [S2, Pm, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hS2_prod : 2 ^ (k * S2.card) ≤ 2 ^ (2 * m) := by
      calc 2 ^ (k * S2.card)
          = (2 ^ k) ^ S2.card := by rw [pow_mul]
        _ = ∏ _p ∈ S2, 2 ^ k := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S2, p := by
            apply Finset.prod_le_prod
            intro p hp
            exact le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        _ ≤ ∏ p ∈ Pm, p := Finset.prod_le_prod_of_subset_of_one_le' hS2_sub (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
        _ ≤ 4 ^ m := c7_prod_primes_le_four_pow m
        _ = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hk_S2 : k * S2.card ≤ 2 * m := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hS2_prod
    calc k * Pm.card ≤ k * (S1.card + S2.card) := Nat.mul_le_mul_left k hPm_le
      _ = k * S1.card + k * S2.card := Nat.mul_add k S1.card S2.card
      _ ≤ m + 2 * m := Nat.add_le_add hk_S1 hk_S2
      _ = 3 * m := by ring
  have h2L_Pm : 2 * L * Pm.card ≤ 15 * m := by
    calc 2 * L * Pm.card ≤ 5 * k * Pm.card := Nat.mul_le_mul_right Pm.card h2L_5k
      _ = 5 * (k * Pm.card) := by ring
      _ ≤ 5 * (3 * m) := Nat.mul_le_mul_left 5 hk_Pm
      _ = 15 * m := by ring
  have h15m_le : 15 * m ≤ (L + 5) * P16.card := by
    have hcheb := c3_four_pow_le_primes_pow (8 * m) (by omega)
    have h16m_eq : 2 * (8 * m) = 16 * m := by ring
    rw [h16m_eq] at hcheb
    have hlin : 16 * m + 1 ≤ 2 ^ m := c7_aux_linear_le_pow2 m (by omega)
    have h16m_pow : 16 * m ≤ 2 ^ (L + 5) := by
      have : 16 * 2 ^ (L + 1) = 2 ^ (L + 5) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
        congr 1; omega
      nlinarith
    have h2pow : 2 ^ (16 * m) ≤ 2 ^ (m + (L + 5) * P16.card) := by
      calc 2 ^ (16 * m)
          = 4 ^ (8 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
        _ ≤ (16 * m + 1) * (16 * m) ^ P16.card := hcheb
        _ ≤ 2 ^ m * (2 ^ (L + 5)) ^ P16.card := Nat.mul_le_mul hlin (Nat.pow_le_pow_left h16m_pow _)
        _ = 2 ^ (m + (L + 5) * P16.card) := by rw [← pow_mul, ← pow_add]
    have hexp : 16 * m ≤ m + (L + 5) * P16.card := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2pow
    omega
  have hmain : (L + 5) * m ≤ (L + 5) * (2 * L * PIoc.card) := by
    have h1 : 2 * L * (15 * m) ≤ 2 * L * ((L + 5) * (Pm.card + PIoc.card)) := by
      rw [← hsplit_16]
      exact Nat.mul_le_mul_left (2 * L) h15m_le
    have h2 : (L + 5) * (2 * L * Pm.card) ≤ (L + 5) * (15 * m) :=
      Nat.mul_le_mul_left (L + 5) h2L_Pm
    have h3 : (L + 5) * m + (L + 5) * (15 * m) ≤ 2 * L * (15 * m) := by nlinarith
    have h4 : 2 * L * ((L + 5) * (Pm.card + PIoc.card)) =
        (L + 5) * (2 * L * Pm.card) + (L + 5) * (2 * L * PIoc.card) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hmain (by omega)

lemma c11_low_height_separating_sqrt (m : ℕ) (hm : 64 ≤ m) (A' : Finset ℤ)
    (hcard : 32 * m ^ 2 ≤ A'.card) (φ : ℤ → ℤ)
    (hhom : ∀ T ⊆ A', ∀ S ⊆ A', Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b)
    (hpos : ∀ a ∈ A', φ a ≠ 0 ∧ (φ a).natAbs ^ 4 ≤ 2 ^ m) :
    ∃ B ⊆ A', B.card = m ∧ ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  let P : Finset ℕ := (Finset.Ioc m (16 * m)).filter Nat.Prime
  let L : ℕ := Nat.log 2 m
  have hLpos : 0 < L := Nat.log_pos (by omega) (by omega)
  have h2L : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hP_lb : m ≤ 2 * L * P.card := c10_primes_Ioc16_lower m hm
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.card_empty, mul_zero] at hP_lb
    omega
  have hprod_dvd : ∀ (s : Finset ℕ) (n : ℕ),
      (∀ p ∈ s, Nat.Prime p ∧ p ∣ n) → (∏ p ∈ s, p) ∣ n := by
    intro s n
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, one_dvd]
    | @insert q s hqs ih =>
      intro hmem
      rw [Finset.prod_insert hqs]
      have hq := hmem q (Finset.mem_insert_self q s)
      have hs := ih (fun p hp => hmem p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right (fun p hp =>
          (Nat.coprime_primes hq.1 (hmem p (Finset.mem_insert_of_mem hp)).1).mpr
            (fun heq => hqs (heq ▸ hp)))
      exact hcop.mul_dvd_of_dvd_of_dvd hq.2 hs
  have hgood : ∀ a ∈ A', P.card ≤ 2 * (P.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ φ a))).card := by
    intro a ha
    let K : Finset ℕ := P.filter (fun p : ℕ => (p : ℤ) ∣ φ a)
    have hK_prod_dvd : (∏ p ∈ K, p) ∣ (φ a).natAbs := by
      apply hprod_dvd
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp2 := Finset.mem_filter.mp hp1.1
      exact ⟨hp2.2, Int.ofNat_dvd_left.mp hp1.2⟩
    have hna_pos : 0 < (φ a).natAbs := Int.natAbs_pos.mpr (hpos a ha).1
    have hK_prod_le : ∏ p ∈ K, p ≤ (φ a).natAbs := Nat.le_of_dvd hna_pos hK_prod_dvd
    have h2L_le_prod : (2 ^ L) ^ K.card ≤ ∏ p ∈ K, p := by
      calc (2 ^ L) ^ K.card
          = ∏ _p ∈ K, 2 ^ L := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ K, p := Finset.prod_le_prod (fun p hp => by
            have hpm : m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
            omega)
    have hpow_le : 2 ^ (4 * L * K.card) ≤ 2 ^ m := by
      calc 2 ^ (4 * L * K.card)
          = ((2 ^ L) ^ K.card) ^ 4 := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (∏ p ∈ K, p) ^ 4 := Nat.pow_le_pow_left h2L_le_prod 4
        _ ≤ (φ a).natAbs ^ 4 := Nat.pow_le_pow_left hK_prod_le 4
        _ ≤ 2 ^ m := (hpos a ha).2
    have h4LK : 4 * L * K.card ≤ m :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
    have h2K_le_P : 2 * K.card ≤ P.card := by
      have h1 : (2 * L) * (2 * K.card) ≤ (2 * L) * P.card := by
        calc (2 * L) * (2 * K.card) = 4 * L * K.card := by ring
          _ ≤ m := h4LK
          _ ≤ 2 * L * P.card := hP_lb
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hsplit : K.card + (P.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ φ a))).card = P.card :=
      Finset.card_filter_add_card_filter_not (s := P) (p := fun p : ℕ => (p : ℤ) ∣ φ a)
    omega
  have hsum : A'.card * P.card ≤
      2 * ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    calc A'.card * P.card
        = ∑ _a ∈ A', P.card := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A', 2 * (P.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ φ a))).card :=
          Finset.sum_le_sum hgood
      _ = 2 * ∑ a ∈ A', (P.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ φ a))).card := by
          rw [← Finset.mul_sum]
      _ = 2 * ∑ p ∈ P, (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  have hex : ∃ p ∈ P, A'.card ≤ 2 * (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    by_contra h
    push Not at h
    have hlt : ∑ p ∈ P, 2 * (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card <
        ∑ _p ∈ P, A'.card :=
      Finset.sum_lt_sum_of_nonempty hPne (fun p hp => h p hp)
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm P.card A'.card] at hlt
    omega
  obtain ⟨p, hpP, hpA⟩ := hex
  have hp_mem := Finset.mem_filter.mp hpP
  have hp_Ioc := Finset.mem_Ioc.mp hp_mem.1
  have hp_prime : Nat.Prime p := hp_mem.2
  have hmp : m < p := hp_Ioc.1
  have hp_ub : p ≤ 16 * m := hp_Ioc.2
  have hfilt_ge : (p - 1) * m ≤ (A'.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    have h1 : 2 * ((p - 1) * m) ≤ 32 * m ^ 2 := by
      have hp1 : p - 1 ≤ 16 * m := by omega
      calc 2 * ((p - 1) * m) = 2 * (p - 1) * m := by ring
        _ ≤ 2 * (16 * m) * m :=
            Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hp1)
        _ = 32 * m ^ 2 := by ring
    omega
  obtain ⟨B, hBA, hBcard, hBsep⟩ := c5_separating_of_phi_mod_p m p hp_prime hmp A' φ hhom hfilt_ge
  exact ⟨B, hBA, hBcard, fun T hTB S hSB _ _ hsumTS => hBsep T hTB S hSB hsumTS⟩

lemma c11_target_of_high_rank_gap (h_gap : c7_HighRankLargeHeightGap) :
    (fun n : ℕ => (Erdos789.subsetSumThreshold n : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ => Real.sqrt (n : ℝ) := by
  apply c2_isTheta_of_upper_and_lower
  obtain ⟨C₀, M₀, hgap⟩ := h_gap
  let C₁ : ℕ := max C₀ 1
  let M₁ : ℕ := max M₀ 64
  have hC₁pos : 0 < C₁ := by omega
  have hC₀le : C₀ ≤ C₁ := le_max_left _ _
  refine ⟨4 * C₁, C₁ * M₁ ^ 2, fun n hn => ?_⟩
  let m : ℕ := Nat.sqrt (n / C₁)
  have hM₁_sq : M₁ ^ 2 ≤ n / C₁ :=
    (Nat.le_div_iff_mul_le hC₁pos).mpr (by rw [mul_comm]; exact hn)
  have hM₁_le_m : M₁ ≤ m := Nat.le_sqrt.mpr (by simpa only [sq] using hM₁_sq)
  have hm64 : 64 ≤ m := le_trans (le_max_right _ _) hM₁_le_m
  have hmM₀ : M₀ ≤ m := le_trans (le_max_left _ _) hM₁_le_m
  have hm_sq_le : C₀ * m ^ 2 ≤ n := by
    have h1 : m ^ 2 ≤ n / C₁ := by simpa only [sq] using Nat.sqrt_le (n / C₁)
    calc C₀ * m ^ 2 ≤ C₁ * m ^ 2 := Nat.mul_le_mul_right _ hC₀le
      _ ≤ C₁ * (n / C₁) := Nat.mul_le_mul_left _ h1
      _ ≤ n := Nat.mul_div_le n C₁
  have hn_le : n ≤ 4 * C₁ * m ^ 2 := by
    have h1 : n / C₁ < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (n / C₁)
    have h2 : n / C₁ + 1 ≤ (m + 1) * (m + 1) := h1
    have h3 : n < C₁ * (n / C₁ + 1) := Nat.lt_mul_div_succ n hC₁pos
    have h4 : (m + 1) * (m + 1) ≤ (2 * m) * (2 * m) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc n ≤ C₁ * (n / C₁ + 1) := Nat.le_of_lt h3
      _ ≤ C₁ * ((m + 1) * (m + 1)) := Nat.mul_le_mul_left _ h2
      _ ≤ C₁ * ((2 * m) * (2 * m)) := Nat.mul_le_mul_left _ h4
      _ = 4 * C₁ * m ^ 2 := by ring
  have hsep : Erdos789.IsSubsetSumSeparatingCard n m := by
    intro A hAcard
    by_cases hdiss : ∃ D ⊆ A, c2_IsDissociated D ∧ m ≤ D.card
    · obtain ⟨D, hDA, hDdiss, hDcard⟩ := hdiss
      exact ⟨D, hDA, hDcard, c2_dissociated_separating D hDdiss⟩
    · push Not at hdiss
      by_cases hlow : ∃ A' ⊆ A, 32 * m ^ 2 ≤ A'.card ∧ ∃ φ : ℤ → ℤ,
          (∀ T ⊆ A', ∀ S ⊆ A', Disjoint T S → T.card + S.card ≤ m →
            ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b) ∧
          (∀ a ∈ A', φ a ≠ 0 ∧ (φ a).natAbs ^ 4 ≤ 2 ^ m)
      · obtain ⟨A', hA'A, hA'card, φ, hhom, hpos⟩ := hlow
        obtain ⟨B, hBA', hBcard, hBsep⟩ :=
          c11_low_height_separating_sqrt m hm64 A' hA'card φ hhom hpos
        exact ⟨B, Finset.Subset.trans hBA' hA'A, by omega, hBsep⟩
      · have hnolow : ∀ A' ⊆ A, 32 * m ^ 2 ≤ A'.card → ∀ φ : ℤ → ℤ,
            (∀ T ⊆ A', ∀ S ⊆ A', Disjoint T S → T.card + S.card ≤ m →
              ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b) →
            ∃ a ∈ A', φ a = 0 ∨ 2 ^ m < (φ a).natAbs ^ 4 := by
          intro A' hA'A hA'card φ hhom
          by_contra h
          push Not at h
          exact hlow ⟨A', hA'A, hA'card, φ, hhom, h⟩
        have hAcard_ge : C₀ * m ^ 2 ≤ A.card := by omega
        obtain ⟨B, hBA, hBcard, hBsep⟩ := hgap m hmM₀ A hAcard_ge hdiss hnolow
        exact ⟨B, hBA, by omega, hBsep⟩
  have hm_le_h : m ≤ Erdos789.subsetSumThreshold n := c7_le_subsetSumThreshold n m hsep
  calc n ≤ 4 * C₁ * m ^ 2 := hn_le
    _ ≤ 4 * C₁ * (Erdos789.subsetSumThreshold n) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_le_h 2)

lemma c11_exists_prime_many_vec_nondiv {s : ℕ} (P : Finset ℕ) (hPne : P.Nonempty)
    (A₀ : Finset ℤ) (Φ : Fin s → ℤ → ℤ)
    (hgood : ∀ a ∈ A₀, P.card ≤ 2 * (P.filter (fun p : ℕ => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card) :
    ∃ p ∈ P, A₀.card ≤ 2 * (A₀.filter (fun a => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card := by
  have hsum : A₀.card * P.card ≤
      2 * ∑ p ∈ P, (A₀.filter (fun a => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card := by
    calc A₀.card * P.card
        = ∑ _a ∈ A₀, P.card := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A₀, 2 * (P.filter (fun p : ℕ => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card :=
          Finset.sum_le_sum hgood
      _ = 2 * ∑ a ∈ A₀, (P.filter (fun p : ℕ => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card := by
          rw [← Finset.mul_sum]
      _ = 2 * ∑ p ∈ P, (A₀.filter (fun a => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card := by
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  by_contra h
  push Not at h
  have hlt : ∑ p ∈ P, 2 * (A₀.filter (fun a => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card <
      ∑ _p ∈ P, A₀.card :=
    Finset.sum_lt_sum_of_nonempty hPne (fun p hp => h p hp)
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm P.card A₀.card] at hlt
  omega

lemma c12_exists_comb_many_nondiv {s : ℕ} (p : ℕ) (hp : 2 ≤ p)
    (A₁ : Finset ℤ) (Φ : Fin s → ℤ → ℤ)
    (hgood : ∀ a ∈ A₁, ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a)) :
    ∃ c : Fin s → ℕ,
      A₁.card ≤ 2 * (A₁.filter (fun a => ¬ ((p : ℤ) ∣ ∑ j : Fin s, (c j : ℤ) * Φ j a))).card := by
  haveI : NeZero p := ⟨by omega⟩
  let U : Finset (Fin s → ZMod p) := Finset.univ
  have hUne : U.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  have hpoint : ∀ a ∈ A₁,
      U.card ≤ 2 * (U.filter (fun c => ∑ j : Fin s, c j * (Φ j a : ZMod p) ≠ 0)).card := by
    intro a ha
    rcases hgood a ha with ⟨j₀, hj₀⟩
    have hv₀ : (Φ j₀ a : ZMod p) ≠ 0 := by
      intro h0
      exact hj₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd (Φ j₀ a) p).mp h0)
    let g : (Fin s → ZMod p) → (Fin s → ZMod p) := fun c => Function.update c j₀ (c j₀ + 1)
    have hginj : Function.Injective g := by
      intro c₁ c₂ h
      funext j
      by_cases hj : j = j₀
      · subst hj
        have h0 : g c₁ j = g c₂ j := congrFun h j
        simp only [g, Function.update_self] at h0
        exact add_right_cancel h0
      · have h1 : g c₁ j = g c₂ j := congrFun h j
        simp only [g, Function.update_of_ne hj] at h1
        exact h1
    have hsum : ∀ c : Fin s → ZMod p,
        ∑ j : Fin s, g c j * (Φ j a : ZMod p) =
          (∑ j : Fin s, c j * (Φ j a : ZMod p)) + (Φ j₀ a : ZMod p) := by
      intro c
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have herase : ∑ x ∈ Finset.univ.erase j₀, g c x * (Φ x a : ZMod p) =
          ∑ x ∈ Finset.univ.erase j₀, c x * (Φ x a : ZMod p) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [g, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [herase]
      simp only [g, Function.update_self]
      ring
    have hmaps : Set.MapsTo g
        ((U.filter (fun c => ¬ (∑ j : Fin s, c j * (Φ j a : ZMod p) ≠ 0))) : Set (Fin s → ZMod p))
        ((U.filter (fun c => ∑ j : Fin s, c j * (Φ j a : ZMod p) ≠ 0)) : Set (Fin s → ZMod p)) := by
      intro c hc
      simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
      simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsum c, hc, zero_add]
      exact hv₀
    have hle : (U.filter (fun c => ¬ (∑ j : Fin s, c j * (Φ j a : ZMod p) ≠ 0))).card ≤
        (U.filter (fun c => ∑ j : Fin s, c j * (Φ j a : ZMod p) ≠ 0)).card :=
      Finset.card_le_card_of_injOn g hmaps hginj.injOn
    have htot := Finset.card_filter_add_card_filter_not
      (s := U) (p := fun c => ∑ j : Fin s, c j * (Φ j a : ZMod p) ≠ 0)
    omega
  let F : (Fin s → ZMod p) → ℕ :=
    fun c => (A₁.filter (fun a => ∑ j : Fin s, c j * (Φ j a : ZMod p) ≠ 0)).card
  obtain ⟨c₀, _, hc₀max⟩ := Finset.exists_max_image U F hUne
  have hsum_eq : ∑ c ∈ U, F c =
      ∑ a ∈ A₁, (U.filter (fun c => ∑ j : Fin s, c j * (Φ j a : ZMod p) ≠ 0)).card := by
    simp only [F, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_le : ∑ c ∈ U, F c ≤ U.card * F c₀ := by
    calc ∑ c ∈ U, F c ≤ ∑ _c ∈ U, F c₀ := Finset.sum_le_sum (fun c hc => hc₀max c hc)
      _ = U.card * F c₀ := by rw [Finset.sum_const, smul_eq_mul]
  have hlower : A₁.card * U.card ≤ 2 * ∑ c ∈ U, F c := by
    rw [hsum_eq, Finset.mul_sum]
    calc A₁.card * U.card = ∑ _a ∈ A₁, U.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A₁, 2 * (U.filter (fun c => ∑ j : Fin s, c j * (Φ j a : ZMod p) ≠ 0)).card :=
          Finset.sum_le_sum hpoint
  have hcard_le : A₁.card ≤ 2 * F c₀ := by
    have hmul : U.card * A₁.card ≤ U.card * (2 * F c₀) := by
      calc U.card * A₁.card = A₁.card * U.card := mul_comm _ _
        _ ≤ 2 * ∑ c ∈ U, F c := hlower
        _ ≤ 2 * (U.card * F c₀) := Nat.mul_le_mul_left 2 hsum_le
        _ = U.card * (2 * F c₀) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hUne.card_pos
  refine ⟨fun j => (c₀ j).val, ?_⟩
  have hfilt : A₁.filter (fun a => ¬ ((p : ℤ) ∣ ∑ j : Fin s, (((c₀ j).val : ℕ) : ℤ) * Φ j a)) =
      A₁.filter (fun a => ∑ j : Fin s, c₀ j * (Φ j a : ZMod p) ≠ 0) := by
    apply Finset.filter_congr
    intro a _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast : ((∑ j : Fin s, (((c₀ j).val : ℕ) : ℤ) * Φ j a : ℤ) : ZMod p) =
        ∑ j : Fin s, c₀ j * (Φ j a : ZMod p) := by
      rw [Int.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast]
  rw [hfilt]
  exact hcard_le

lemma c12_low_height_family_separating {s : ℕ} (m : ℕ) (hm : 16 ≤ m)
    (A₀ : Finset ℤ) (hcard : 256 * m ^ 2 ≤ A₀.card) (Φ : Fin s → ℤ → ℤ)
    (hhom : ∀ j, ∀ T ⊆ A₀, ∀ S ⊆ A₀, Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, Φ j a = ∑ b ∈ S, Φ j b)
    (hht : ∀ a ∈ A₀, ∃ j, Φ j a ≠ 0 ∧ (Φ j a).natAbs ≤ 2 ^ (6 * m)) :
    ∃ B ⊆ A₀, m ≤ B.card ∧
      ∀ T ⊆ B, ∀ S ⊆ B, T.Nonempty → S.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  let P : Finset ℕ := (Finset.Ioc m (64 * m)).filter Nat.Prime
  let L : ℕ := Nat.log 2 m
  have hL4 : 4 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
  have hP_lo : 13 * m ≤ L * P.card := c9_primes_Ioc_lower m hm
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.card_empty, mul_zero] at hP_lo
    omega
  have hgoodP : ∀ a ∈ A₀,
      P.card ≤ 2 * (P.filter (fun p : ℕ => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card := by
    intro a ha
    rcases hht a ha with ⟨j₀, hj₀_ne, hj₀_le⟩
    let K : Finset ℕ := P.filter (fun p : ℕ => (p : ℤ) ∣ Φ j₀ a)
    have hKdvd : (∏ p ∈ K, p) ∣ (Φ j₀ a).natAbs := by
      apply Finset.prod_primes_dvd
      · intro p hp
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.prime
      · intro p hp
        exact Int.natCast_dvd.mp (Finset.mem_filter.mp hp).2
    have hKprod_le : ∏ p ∈ K, p ≤ 2 ^ (6 * m) :=
      le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hj₀_ne) hKdvd) hj₀_le
    have h2L_le_m : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
    have h2LK_le : 2 ^ (L * K.card) ≤ ∏ p ∈ K, p := by
      calc 2 ^ (L * K.card) = (2 ^ L) ^ K.card := by rw [pow_mul]
        _ = ∏ _p ∈ K, 2 ^ L := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ K, p := by
          apply Finset.prod_le_prod'
          intro p hp
          have hpm : m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
          omega
    have hLK_le : L * K.card ≤ 6 * m :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (le_trans h2LK_le hKprod_le)
    have h2K_le_P : 2 * K.card ≤ P.card := by
      have hmul : L * (2 * K.card) ≤ L * P.card := by
        calc L * (2 * K.card) = 2 * (L * K.card) := by ring
          _ ≤ 2 * (6 * m) := Nat.mul_le_mul_left 2 hLK_le
          _ ≤ 13 * m := by omega
          _ ≤ L * P.card := hP_lo
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hsub : P.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ Φ j₀ a)) ⊆
        P.filter (fun p : ℕ => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a)) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, j₀, hp.2⟩
    have htot := Finset.card_filter_add_card_filter_not
      (s := P) (p := fun p : ℕ => (p : ℤ) ∣ Φ j₀ a)
    have hle_sub := Finset.card_le_card hsub
    change K.card + (P.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ Φ j₀ a))).card = P.card at htot
    omega
  obtain ⟨p, hpP, hA₁card⟩ := c11_exists_prime_many_vec_nondiv P hPne A₀ Φ hgoodP
  have hpIoc : p ∈ Finset.Ioc m (64 * m) := (Finset.mem_filter.mp hpP).1
  have hp : Nat.Prime p := (Finset.mem_filter.mp hpP).2
  have hmp : m < p := (Finset.mem_Ioc.mp hpIoc).1
  have hp_le : p ≤ 64 * m := (Finset.mem_Ioc.mp hpIoc).2
  let A₁ : Finset ℤ := A₀.filter (fun a => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))
  obtain ⟨c, hc⟩ := c12_exists_comb_many_nondiv p hp.two_le A₁ Φ
    (fun a ha => (Finset.mem_filter.mp ha).2)
  let φ : ℤ → ℤ := fun a => ∑ j : Fin s, (c j : ℤ) * Φ j a
  have hsubA : A₁.filter (fun a => ¬ ((p : ℤ) ∣ φ a)) ⊆ A₀.filter (fun a => ¬ ((p : ℤ) ∣ φ a)) := by
    intro a ha
    simp only [A₁, Finset.mem_filter] at ha ⊢
    exact ⟨ha.1.1, ha.2⟩
  have hA₀_le : A₀.card ≤ 4 * (A₀.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    have hle := Finset.card_le_card hsubA
    change A₁.card ≤ 2 * (A₁.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card at hc
    change A₀.card ≤ 2 * A₁.card at hA₁card
    omega
  have hpm_le : (p - 1) * m ≤ (A₀.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
    have hmul : 4 * ((p - 1) * m) ≤ 4 * (A₀.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
      have h1 : (p - 1) * m ≤ 64 * m * m := Nat.mul_le_mul_right m (by omega)
      calc 4 * ((p - 1) * m) ≤ 4 * (64 * m * m) := Nat.mul_le_mul_left 4 h1
        _ = 256 * m ^ 2 := by ring
        _ ≤ A₀.card := hcard
        _ ≤ 4 * (A₀.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := hA₀_le
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hhom_φ : ∀ T ⊆ A₀, ∀ S ⊆ A₀, Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b := by
    intro T hT S hS hdisj hts hsum
    simp only [φ]
    rw [Finset.sum_comm, Finset.sum_comm (s := S)]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, ← Finset.mul_sum, hhom j T hT S hS hdisj hts hsum]
  obtain ⟨B, hBA₀, hBcard, hBsep⟩ :=
    c5_separating_of_phi_mod_p m p hp hmp A₀ φ hhom_φ hpm_le
  exact ⟨B, hBA₀, by omega, fun T hT S hS _ _ hsum => hBsep T hT S hS hsum⟩

lemma c12_siegel_nonzero_on_subspace (r b d m : ℕ) (hm : 16 ≤ m) (hd : d < m)
    (hb : Nat.log 2 m ≤ b) (hrb : r + b ≤ d)
    (M : Matrix (Fin r) (Fin d) ℤ) (B : Matrix (Fin b) (Fin d) ℤ)
    (hM : ∀ k i, (M k i).natAbs ≤ m)
    (J : Finset (Fin d)) (hJ : J.card = r + b)
    (hJ_inj : ∀ u : Fin d → ℚ, (∀ i, i ∉ J → u i = 0) →
      (M.map (Int.cast : ℤ → ℚ)).mulVec u = 0 →
      (B.map (Int.cast : ℤ → ℚ)).mulVec u = 0 → u = 0) :
    ∃ w : Fin d → ℤ, (∀ i, (w i).natAbs ≤ 2 ^ (3 * m)) ∧
      M.mulVec w = 0 ∧ B.mulVec w ≠ 0 := by
  let H : ℕ := 2 ^ (3 * m)
  let L : ℕ := Nat.log 2 m
  have hL4 : 4 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
  have hb_pos : 0 < b := by omega
  have hm_lt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have h2m2 : 2 * m ^ 2 ≤ 2 ^ (3 * L) := by
    have hsq : m ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hm_lt (by omega)
    have h1 : 2 * m ^ 2 ≤ 2 ^ (2 * L + 3) := by
      calc 2 * m ^ 2 ≤ 2 * (2 ^ (L + 1)) ^ 2 := Nat.mul_le_mul_left 2 (le_of_lt hsq)
        _ = 2 ^ (2 * L + 3) := by ring
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow_le : (2 * m ^ 2) ^ r ≤ H ^ b := by
    calc (2 * m ^ 2) ^ r ≤ (2 ^ (3 * L)) ^ r := Nat.pow_le_pow_left h2m2 r
      _ = 2 ^ (3 * L * r) := by rw [← pow_mul]
      _ ≤ 2 ^ (3 * m * b) := by
        apply Nat.pow_le_pow_right (by omega)
        have h1 : L * r ≤ b * m := Nat.mul_le_mul hb (by omega)
        nlinarith
      _ = H ^ b := by simp only [H, ← pow_mul, mul_assoc]
  have hstep : 2 * d * m * H + 1 ≤ 2 * m ^ 2 * (H + 1) := by
    have hdm : d * m ≤ m ^ 2 := by nlinarith
    have h1 : 2 * d * m * H ≤ 2 * m ^ 2 * H := by nlinarith
    have h2 : 1 ≤ 2 * m ^ 2 := by nlinarith
    linarith
  have hcard_lt : (2 * d * m * H + 1) ^ r * (H + 1) ^ (d - (r + b)) < (H + 1) ^ d := by
    have hpart : (2 * d * m * H + 1) ^ r < (H + 1) ^ (r + b) := by
      have hHb : H ^ b < (H + 1) ^ b := Nat.pow_lt_pow_left (Nat.lt_succ_self H) (by omega)
      calc (2 * d * m * H + 1) ^ r
          ≤ (2 * m ^ 2 * (H + 1)) ^ r := Nat.pow_le_pow_left hstep r
        _ = (2 * m ^ 2) ^ r * (H + 1) ^ r := mul_pow _ _ _
        _ ≤ H ^ b * (H + 1) ^ r := Nat.mul_le_mul_right _ hpow_le
        _ < (H + 1) ^ b * (H + 1) ^ r := Nat.mul_lt_mul_of_pos_right hHb (Nat.pow_pos (Nat.succ_pos H))
        _ = (H + 1) ^ (r + b) := by rw [mul_comm, ← pow_add]
    calc (2 * d * m * H + 1) ^ r * (H + 1) ^ (d - (r + b))
        < (H + 1) ^ (r + b) * (H + 1) ^ (d - (r + b)) :=
          Nat.mul_lt_mul_of_pos_right hpart (Nat.pow_pos (Nat.succ_pos H))
      _ = (H + 1) ^ (r + b + (d - (r + b))) := by rw [← pow_add]
      _ = (H + 1) ^ d := by rw [Nat.add_sub_cancel' hrb]
  let Jc : Finset (Fin d) := Finset.univ \ J
  have hJc_card : Jc.card = d - (r + b) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hJ]
  let N : ℕ := d * m * H
  have hsum_bound : ∀ (x : Fin d → Fin (H + 1)) (k : Fin r),
      (∑ i : Fin d, M k i * ((x i).val : ℤ)).natAbs ≤ N := by
    intro x k
    calc (∑ i : Fin d, M k i * ((x i).val : ℤ)).natAbs
        ≤ ∑ i : Fin d, (M k i * ((x i).val : ℤ)).natAbs := c10_natAbs_sum_le Finset.univ _
      _ = ∑ i : Fin d, (M k i).natAbs * (x i).val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ ∑ _i : Fin d, m * H := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul (hM k i) (Nat.le_of_lt_succ (x i).isLt)
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
  let f : (Fin d → Fin (H + 1)) →
      (Fin r → Fin (2 * N + 1)) × ({i : Fin d // i ∈ Jc} → Fin (H + 1)) :=
    fun x =>
      (fun k =>
        ⟨((∑ i : Fin d, M k i * ((x i).val : ℤ)) + (N : ℤ)).toNat, by
          have hbnd := hsum_bound x k
          omega⟩,
       fun i => x i.1)
  have hcard_f : Fintype.card
      ((Fin r → Fin (2 * N + 1)) × ({i : Fin d // i ∈ Jc} → Fin (H + 1))) <
      Fintype.card (Fin d → Fin (H + 1)) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe, hJc_card]
    have h2N : 2 * N + 1 = 2 * d * m * H + 1 := by simp only [N]; ring
    rw [h2N]
    exact hcard_lt
  obtain ⟨x₁, x₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_f
  let w : Fin d → ℤ := fun i => ((x₁ i).val : ℤ) - ((x₂ i).val : ℤ)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hne
    funext i
    have hi : w i = 0 := congrFun hw0 i
    apply Fin.ext
    dsimp only [w] at hi
    omega
  have hw_bd : ∀ i, (w i).natAbs ≤ H := by
    intro i
    have h1 := Nat.le_of_lt_succ (x₁ i).isLt
    have h2 := Nat.le_of_lt_succ (x₂ i).isLt
    dsimp only [w]
    omega
  have hMw : M.mulVec w = 0 := by
    ext k
    have hk : (f x₁).1 k = (f x₂).1 k := congrFun (congrArg Prod.fst hfeq) k
    have hval : ((f x₁).1 k).val = ((f x₂).1 k).val := congrArg Fin.val hk
    dsimp only [f] at hval
    have hb1 := hsum_bound x₁ k
    have hb2 := hsum_bound x₂ k
    have hseq : (∑ i : Fin d, M k i * ((x₁ i).val : ℤ)) =
        (∑ i : Fin d, M k i * ((x₂ i).val : ℤ)) := by omega
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, w]
    calc ∑ i : Fin d, M k i * (((x₁ i).val : ℤ) - ((x₂ i).val : ℤ))
        = ∑ i : Fin d, (M k i * ((x₁ i).val : ℤ) - M k i * ((x₂ i).val : ℤ)) := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ = (∑ i : Fin d, M k i * ((x₁ i).val : ℤ)) - (∑ i : Fin d, M k i * ((x₂ i).val : ℤ)) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hseq
  have hw_Jc : ∀ i, i ∉ J → w i = 0 := by
    intro i hi
    have hiJc : i ∈ Jc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hx : (f x₁).2 ⟨i, hiJc⟩ = (f x₂).2 ⟨i, hiJc⟩ :=
      congrFun (congrArg Prod.snd hfeq) ⟨i, hiJc⟩
    dsimp only [f] at hx
    dsimp only [w]
    rw [hx, sub_self]
  have hBw : B.mulVec w ≠ 0 := by
    intro hBw0
    let u : Fin d → ℚ := fun i => (w i : ℚ)
    have huJc : ∀ i, i ∉ J → u i = 0 := by
      intro i hi
      simp only [u, hw_Jc i hi, Int.cast_zero]
    have hMu : (M.map (Int.cast : ℤ → ℚ)).mulVec u = 0 := by
      ext k
      have hk : (M.mulVec w) k = 0 := congrFun hMw k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, u]
      have hcast : ∑ i : Fin d, (M k i : ℚ) * (w i : ℚ) = ((∑ i : Fin d, M k i * w i : ℤ) : ℚ) := by
        rw [Int.cast_sum]
        apply Finset.sum_congr rfl
        intro i _; rw [Int.cast_mul]
      rw [hcast]
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Int.cast_eq_zero] using hk
    have hBu : (B.map (Int.cast : ℤ → ℚ)).mulVec u = 0 := by
      ext k
      have hk : (B.mulVec w) k = 0 := congrFun hBw0 k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, u]
      have hcast : ∑ i : Fin d, (B k i : ℚ) * (w i : ℚ) = ((∑ i : Fin d, B k i * w i : ℤ) : ℚ) := by
        rw [Int.cast_sum]
        apply Finset.sum_congr rfl
        intro i _; rw [Int.cast_mul]
      rw [hcast]
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Int.cast_eq_zero] using hk
    have hu0 : u = 0 := hJ_inj u huJc hMu hBu
    apply hw_ne
    funext i
    have hi : u i = 0 := congrFun hu0 i
    simpa only [u, Pi.zero_apply, Int.cast_eq_zero] using hi
  exact ⟨w, hw_bd, hMw, hBw⟩

lemma c13_extract_int_row_basis {d : ℕ} (S : Finset (Fin d → ℤ)) :
    ∃ (r : ℕ) (M : Matrix (Fin r) (Fin d) ℤ),
      r ≤ d ∧ (∀ k, M k ∈ S) ∧
      LinearIndependent ℚ (fun k : Fin r => fun i : Fin d => (M k i : ℚ)) ∧
      ∀ v ∈ S, (fun i : Fin d => (v i : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun k : Fin r => fun i : Fin d => (M k i : ℚ))) := by
  classical
  let f : (Fin d → ℤ) → (Fin d → ℚ) := fun v i => (v i : ℚ)
  let F : Finset (Finset (Fin d → ℤ)) :=
    S.powerset.filter (fun B => LinearIndependent ℚ (fun x : B => f x.1))
  have hEmpty_mem : (∅ : Finset (Fin d → ℤ)) ∈ F := by
    rw [Finset.mem_filter]
    refine ⟨Finset.empty_mem_powerset S, ?_⟩
    have : IsEmpty (∅ : Finset (Fin d → ℤ)) := ⟨fun x => by
      have hx := x.2
      simp only [Finset.notMem_empty] at hx⟩
    exact linearIndependent_empty_type
  obtain ⟨B, hBF, hBmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hEmpty_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hBF
  obtain ⟨hBS, hBli⟩ := hBF
  let r : ℕ := B.card
  let e : B ≃ Fin r := B.equivFin
  let M : Matrix (Fin r) (Fin d) ℤ := fun k i => (e.symm k).1 i
  have hM_mem : ∀ k, M k ∈ S := fun k => hBS (e.symm k).2
  have hM_li : LinearIndependent ℚ (fun k : Fin r => fun i : Fin d => (M k i : ℚ)) := by
    change LinearIndependent ℚ ((fun x : B => f x.1) ∘ e.symm)
    exact hBli.comp e.symm e.symm.injective
  have hr_le : r ≤ d := by
    have hcard := hM_li.fintype_card_le_finrank
    simpa only [Fintype.card_fin, Module.finrank_fin_fun] using hcard
  have hrange : Set.range (fun k : Fin r => fun i : Fin d => (M k i : ℚ)) =
      Set.range (fun x : B => f x.1) := by
    change Set.range ((fun x : B => f x.1) ∘ e.symm) = Set.range (fun x : B => f x.1)
    exact e.symm.surjective.range_comp _
  refine ⟨r, M, hr_le, hM_mem, hM_li, ?_⟩
  intro v hvS
  rw [hrange]
  by_contra hv_not_span
  have hv_notB : v ∉ B := by
    intro hvB
    apply hv_not_span
    exact Submodule.subset_span ⟨⟨v, hvB⟩, rfl⟩
  let B' : Finset (Fin d → ℤ) := insert v B
  have hB'li : LinearIndependent ℚ (fun x : B' => f x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : g ⟨v, Finset.mem_insert_self v B⟩ • f v +
        ∑ x : B, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 = 0 := by
      have h1 : ∑ x : B', g x • f x.1 =
          ∑ x ∈ B'.attach, g x • f x.1 := rfl
      have h2 : ∑ x ∈ B'.attach, g x • f x.1 =
          ∑ a ∈ B', if h : a ∈ B' then g ⟨a, h⟩ • f a else 0 := by
        rw [← Finset.sum_attach (s := B') (f := fun a => if h : a ∈ B' then g ⟨a, h⟩ • f a else 0)]
        refine Finset.sum_congr rfl ?_
        intro x _
        simp only [x.2, ↓reduceDIte]
      have h3 : ∑ a ∈ B', (if h : a ∈ B' then g ⟨a, h⟩ • f a else 0) =
          g ⟨v, Finset.mem_insert_self v B⟩ • f v +
          ∑ a ∈ B, if h : a ∈ B' then g ⟨a, h⟩ • f a else 0 := by
        change ∑ a ∈ insert v B, (if h : a ∈ B' then g ⟨a, h⟩ • f a else 0) = _
        rw [Finset.sum_insert hv_notB]
        simp only [Finset.mem_insert_self, ↓reduceDIte, B']
      have h4 : ∑ a ∈ B, (if h : a ∈ B' then g ⟨a, h⟩ • f a else 0) =
          ∑ x : B, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1 := by
        rw [← Finset.sum_attach (s := B)]
        refine Finset.sum_congr rfl ?_
        intro x _
        have hxB' : x.1 ∈ B' := Finset.mem_insert_of_mem x.2
        simp only [hxB', ↓reduceDIte]
      rw [← h4, ← h3, ← h2, ← h1]
      exact hg
    have hgv : g ⟨v, Finset.mem_insert_self v B⟩ = 0 := by
      by_contra hgv0
      apply hv_not_span
      change f v ∈ Submodule.span ℚ (Set.range (fun x : B => f x.1))
      have hfv : f v = ∑ x : B,
          (-(g ⟨v, Finset.mem_insert_self v B⟩)⁻¹ * g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) • f x.1 := by
        have hneg : g ⟨v, Finset.mem_insert_self v B⟩ • f v =
            -(∑ x : B, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • f x.1) :=
          eq_neg_of_add_eq_zero_left hsplit
        have hmul := congrArg (fun u => (g ⟨v, Finset.mem_insert_self v B⟩)⁻¹ • u) hneg
        simp only [inv_smul_smul₀ hgv0, smul_neg, Finset.smul_sum, smul_smul] at hmul
        rw [hmul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [← neg_smul, neg_mul]
      rw [hfv]
      refine Submodule.sum_mem _ ?_
      intro x _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    rw [hgv, zero_smul, zero_add] at hsplit
    have hBzero : ∀ x : B, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ = 0 :=
      (Fintype.linearIndependent_iff.mp hBli) _ hsplit
    intro x
    rcases Finset.mem_insert.mp x.2 with hxv | hxB
    · have hx_eq : x = ⟨v, Finset.mem_insert_self v B⟩ := Subtype.ext hxv
      rw [hx_eq]
      exact hgv
    · exact hBzero ⟨x.1, hxB⟩
  have hB'mem : B' ∈ F := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset hvS hBS, hB'li⟩
  have hle := hBmax B' hB'mem
  have hcardB' : B'.card = B.card + 1 := Finset.card_insert_of_notMem hv_notB
  omega

lemma c13_dot_zero_of_mem_row_span {r d : ℕ} (M : Matrix (Fin r) (Fin d) ℤ)
    (w v : Fin d → ℤ)
    (hw : ∀ k : Fin r, ∑ i : Fin d, M k i * w i = 0)
    (hv : (fun i : Fin d => (v i : ℚ)) ∈
      Submodule.span ℚ (Set.range (fun k : Fin r => fun i : Fin d => (M k i : ℚ)))) :
    ∑ i : Fin d, v i * w i = 0 := by
  let L : (Fin d → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun u => ∑ i : Fin d, u i * (w i : ℚ)
      map_add' := fun u₁ u₂ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hker : Submodule.span ℚ (Set.range (fun k : Fin r => fun i : Fin d => (M k i : ℚ))) ≤
      LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change ∑ i : Fin d, (M k i : ℚ) * (w i : ℚ) = 0
    have hk : ((∑ i : Fin d, M k i * w i : ℤ) : ℚ) = 0 := by
      rw [hw k]
      simp only [Int.cast_zero]
    simpa only [Int.cast_sum, Int.cast_mul] using hk
  have hv0 : L (fun i : Fin d => (v i : ℚ)) = 0 := hker hv
  change ∑ i : Fin d, (v i : ℚ) * (w i : ℚ) = 0 at hv0
  have hcast : ((∑ i : Fin d, v i * w i : ℤ) : ℚ) = 0 := by
    simpa only [Int.cast_sum, Int.cast_mul] using hv0
  exact Int.cast_eq_zero.mp hcast

lemma c13_toy_real_interval_separating (m : ℕ) (_hm : 2 ≤ m) (X : ℤ) (hX : 0 < X)
    (B : Finset ℤ) (hB : B.card = m) (φ : ℤ → ℤ)
    (hhom : ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b →
      ∑ a ∈ T, φ a = ∑ b ∈ S, φ b)
    (hband : ∀ a ∈ B, X ≤ φ a ∧ (m : ℤ) * φ a < ((m : ℤ) + 1) * X) :
    ∀ T ⊆ B, ∀ S ⊆ B, T.Nonempty → S.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  have hnotlt : ∀ U ⊆ B, ∀ V ⊆ B, Disjoint U V →
      ∑ a ∈ U, φ a = ∑ b ∈ V, φ b → ¬ U.card < V.card := by
    intro U hUB V hVB hUV hφUV hlt
    have hcard_le : U.card + V.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hUV, ← hB]
      exact Finset.card_le_card (Finset.union_subset hUB hVB)
    have hV_lb : (V.card : ℤ) * X ≤ ∑ b ∈ V, φ b := by
      calc (V.card : ℤ) * X = ∑ _b ∈ V, X := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ V, φ b := Finset.sum_le_sum (fun b hb => (hband b (hVB hb)).1)
    by_cases hU : U.Nonempty
    · have hU_ub : (m : ℤ) * ∑ a ∈ U, φ a < (U.card : ℤ) * (((m : ℤ) + 1) * X) := by
        calc (m : ℤ) * ∑ a ∈ U, φ a
            = ∑ a ∈ U, (m : ℤ) * φ a := by rw [Finset.mul_sum]
          _ < ∑ _a ∈ U, (((m : ℤ) + 1) * X) :=
              Finset.sum_lt_sum_of_nonempty hU (fun a ha => (hband a (hUB ha)).2)
          _ = (U.card : ℤ) * (((m : ℤ) + 1) * X) := by simp only [Finset.sum_const, nsmul_eq_mul]
      have hV_lb' : (V.card : ℤ) * ((m : ℤ) * X) ≤ (m : ℤ) * ∑ b ∈ V, φ b := by
        have hm0 : (0 : ℤ) ≤ (m : ℤ) := by omega
        nlinarith
      have hkey : (U.card : ℤ) * ((m : ℤ) + 1) ≤ (V.card : ℤ) * (m : ℤ) := by
        have hU_le : (U.card : ℤ) + 1 ≤ (V.card : ℤ) := by omega
        have hUm : (U.card : ℤ) ≤ (m : ℤ) := by omega
        nlinarith
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      simp only [Finset.sum_empty, Finset.card_empty] at hφUV hlt
      have hVpos : (1 : ℤ) ≤ (V.card : ℤ) := by omega
      nlinarith
  intro T hTB S hSB _hT _hS hsum
  let T' : Finset ℤ := T \ S
  let S' : Finset ℤ := S \ T
  have hT'_sub : T' ⊆ B := Finset.sdiff_subset.trans hTB
  have hS'_sub : S' ⊆ B := Finset.sdiff_subset.trans hSB
  have hdisj : Disjoint T' S' := Finset.disjoint_left.mpr (fun x hxT hxS =>
    (Finset.mem_sdiff.mp hxT).2 (Finset.mem_sdiff.mp hxS).1)
  have hT_split : ∑ a ∈ T', a + ∑ a ∈ T ∩ S, a = ∑ a ∈ T, a := by
    have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := S)) (f := fun a : ℤ => a)
    have hs : T \ (T ∩ S) = T' := Finset.sdiff_inter_self_left T S
    rw [hs] at h
    exact h
  have hS_split : ∑ b ∈ S', b + ∑ b ∈ T ∩ S, b = ∑ b ∈ S, b := by
    have h := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := T) (s₂ := S)) (f := fun b : ℤ => b)
    have hs : S \ (T ∩ S) = S' := Finset.sdiff_inter_self_right S T
    rw [hs] at h
    exact h
  have hsum' : ∑ a ∈ T', a = ∑ b ∈ S', b := by linarith
  have hφ' : ∑ a ∈ T', φ a = ∑ b ∈ S', φ b := hhom T' hT'_sub S' hS'_sub hdisj hsum'
  have h1 : ¬ T'.card < S'.card := hnotlt T' hT'_sub S' hS'_sub hdisj hφ'
  have h2 : ¬ S'.card < T'.card := hnotlt S' hS'_sub T' hT'_sub hdisj.symm hφ'.symm
  have hcardT : T'.card + (T ∩ S).card = T.card := Finset.card_sdiff_add_card_inter T S
  have hcardS : S'.card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
  rw [Finset.inter_comm] at hcardS
  omega

lemma c13_pigeonhole_real_interval_separating (m k : ℕ) (hm : 2 ≤ m) (hk : 0 < k)
    (A : Finset ℤ) (hA : k * m ≤ A.card) (φ : ℤ → ℤ)
    (hhom : ∀ T ⊆ A, ∀ S ⊆ A, Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b)
    (X : Fin k → ℤ) (hX : ∀ j : Fin k, 0 < X j)
    (hcover : ∀ a ∈ A, ∃ j : Fin k, X j ≤ φ a ∧ (m : ℤ) * φ a < ((m : ℤ) + 1) * X j) :
    ∃ B ⊆ A, B.card = m ∧ ∀ T ⊆ B, ∀ S ⊆ B, T.Nonempty → S.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  let bucket : Fin k → Finset ℤ :=
    fun j => A.filter (fun a => X j ≤ φ a ∧ (m : ℤ) * φ a < ((m : ℤ) + 1) * X j)
  have hsub : A ⊆ Finset.univ.biUnion bucket := by
    intro a ha
    rw [Finset.mem_biUnion]
    obtain ⟨j, hj⟩ := hcover a ha
    exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨ha, hj⟩⟩
  have hsum_ge : k * m ≤ ∑ j : Fin k, (bucket j).card := by
    calc k * m ≤ A.card := hA
      _ ≤ (Finset.univ.biUnion bucket).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin k, (bucket j).card := Finset.card_biUnion_le
  have hex : ∃ j : Fin k, m ≤ (bucket j).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j : Fin k, (bucket j).card < ∑ _j : Fin k, m := by
      refine Finset.sum_lt_sum_of_nonempty ?_ (fun j _ => hall j)
      exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hconst : ∑ _j : Fin k, m = k * m := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨j, hj⟩ := hex
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hj
  have hBA : B ⊆ A := hBsub.trans (Finset.filter_subset _ _)
  refine ⟨B, hBA, hBcard, ?_⟩
  refine c13_toy_real_interval_separating m hm (X j) (hX j) B hBcard φ ?_ ?_
  · intro T hTB S hSB hdisj hsum
    have hcard_le : T.card + S.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hBcard]
      exact Finset.card_le_card (Finset.union_subset hTB hSB)
    exact hhom T (hTB.trans hBA) S (hSB.trans hBA) hdisj hcard_le hsum
  · intro a ha
    exact (Finset.mem_filter.mp (hBsub ha)).2

lemma c13_effective_corank_reduction (m : ℕ) (hm : 16 ≤ m) (A : Finset ℤ)
    (hcard : 256 * m ^ 2 ≤ A.card) :
    (∃ B ⊆ A, B.card = m ∧ ∀ T ⊆ B, ∀ S ⊆ B, T.Nonempty → S.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) ∨
    ∃ (d r : ℕ) (x : Fin d → ℤ) (σ : ℤ → Fin d → ℤ)
      (M : Matrix (Fin r) (Fin d) ℤ) (A_bad : Finset ℤ),
      d < m ∧ r ≤ d ∧ A_bad ⊆ A ∧ A.card < A_bad.card + 256 * m ^ 2 ∧
      (∀ k i, (M k i).natAbs ≤ m) ∧
      (∀ a ∈ A_bad, (∀ i, (σ a i).natAbs ≤ 1) ∧ ∑ i : Fin d, σ a i * x i = a) ∧
      (∀ T ⊆ A_bad, ∀ S ⊆ A_bad, Disjoint T S → T.card + S.card ≤ m →
        ∑ a ∈ T, a = ∑ b ∈ S, b →
        (fun i : Fin d => ((∑ a ∈ T, σ a i - ∑ b ∈ S, σ b i : ℤ) : ℚ)) ∈
          Submodule.span ℚ (Set.range (fun k : Fin r => fun i : Fin d => (M k i : ℚ)))) ∧
      ∀ (b : ℕ) (hrb : r + b ≤ d) (B : Matrix (Fin b) (Fin d) ℤ),
        (∀ j, ∃ a ∈ A_bad, B j = σ a) →
        (∃ J : Finset (Fin d), J.card = r + b ∧
          ∀ u : Fin d → ℚ, (∀ i, i ∉ J → u i = 0) →
            (M.map (Int.cast : ℤ → ℚ)).mulVec u = 0 →
            (B.map (Int.cast : ℤ → ℚ)).mulVec u = 0 → u = 0) →
        b < Nat.log 2 m := by
  classical
  obtain ⟨D, hDA, hDdiss, e, hrepr⟩ := c2_exists_sign_repr A
  by_cases hDcard : m ≤ D.card
  · left
    obtain ⟨B, hBD, hBcard⟩ := Finset.exists_subset_card_eq hDcard
    refine ⟨B, hBD.trans hDA, hBcard, ?_⟩
    intro T hT S hS hTne hSne hsum
    exact c2_dissociated_separating D hDdiss T (hT.trans hBD) S (hS.trans hBD) hSne hTne hsum
  push Not at hDcard
  let d : ℕ := D.card
  have hd : d < m := hDcard
  let x : Fin d → ℤ := fun i => (e i : ℤ)
  let σ : ℤ → Fin d → ℤ := fun a =>
    if h : a ∈ A then Classical.choose (hrepr a h) else 0
  have hσ_abs : ∀ a ∈ A, ∀ i : Fin d, (σ a i).natAbs ≤ 1 := by
    intro a ha
    have hspec := Classical.choose_spec (hrepr a ha)
    simpa only [σ, ha, ↓reduceDIte] using hspec.1
  have hσ_sum : ∀ a ∈ A, ∑ i : Fin d, σ a i * x i = a := by
    intro a ha
    have hspec := Classical.choose_spec (hrepr a ha)
    simpa only [σ, x, ha, ↓reduceDIte] using hspec.2
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))
  let S_rel : Finset (Fin d → ℤ) := box.filter (fun v =>
    ∃ T ⊆ A, ∃ S ⊆ A, Disjoint T S ∧ T.card + S.card ≤ m ∧
      ∑ a ∈ T, a = ∑ b ∈ S, b ∧ v = fun i => ∑ a ∈ T, σ a i - ∑ b ∈ S, σ b i)
  have hrel_mem : ∀ T ⊆ A, ∀ S ⊆ A, Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b →
      (fun i : Fin d => ∑ a ∈ T, σ a i - ∑ b ∈ S, σ b i) ∈ S_rel := by
    intro T hT S hS hTS hcardTS hsumTS
    rw [Finset.mem_filter]
    refine ⟨?_, T, hT, S, hS, hTS, hcardTS, hsumTS, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : (∑ a ∈ T, σ a i).natAbs ≤ T.card := by
      calc (∑ a ∈ T, σ a i).natAbs
          ≤ ∑ a ∈ T, (σ a i).natAbs := c10_natAbs_sum_le T (fun a => σ a i)
        _ ≤ ∑ _a ∈ T, 1 := Finset.sum_le_sum (fun a ha => hσ_abs a (hT ha) i)
        _ = T.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (∑ b ∈ S, σ b i).natAbs ≤ S.card := by
      calc (∑ b ∈ S, σ b i).natAbs
          ≤ ∑ b ∈ S, (σ b i).natAbs := c10_natAbs_sum_le S (fun b => σ b i)
        _ ≤ ∑ _b ∈ S, 1 := Finset.sum_le_sum (fun b hb => hσ_abs b (hS hb) i)
        _ = S.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have h3 : (∑ a ∈ T, σ a i - ∑ b ∈ S, σ b i).natAbs ≤ m := by
      have hsub := Int.natAbs_sub_le (∑ a ∈ T, σ a i) (∑ b ∈ S, σ b i)
      omega
    omega
  obtain ⟨r, M, hrd, hM_mem, _hM_li, hM_span⟩ := c13_extract_int_row_basis S_rel
  have hM_abs : ∀ k i, (M k i).natAbs ≤ m := by
    intro k i
    have hk := (Finset.mem_filter.mp (hM_mem k)).1
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
    omega
  let H : ℕ := 2 ^ (3 * m)
  let W_low : Finset (Fin d → ℤ) :=
    (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(H : ℤ)) (H : ℤ))).filter
      (fun w => M.mulVec w = 0)
  let A_good : Finset ℤ := A.filter (fun a => ∃ w ∈ W_low, ∑ i : Fin d, w i * σ a i ≠ 0)
  let A_bad : Finset ℤ := A.filter (fun a => ¬ ∃ w ∈ W_low, ∑ i : Fin d, w i * σ a i ≠ 0)
  have hsplit : A_good.card + A_bad.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A)
      (p := fun a => ∃ w ∈ W_low, ∑ i : Fin d, w i * σ a i ≠ 0)
  by_cases hgood_big : 256 * m ^ 2 ≤ A_good.card
  · left
    let s : ℕ := W_low.card
    let eW : W_low ≃ Fin s := W_low.equivFin
    let Φ : Fin s → ℤ → ℤ := fun j a => ∑ i : Fin d, (eW.symm j).1 i * σ a i
    have hA_good_sub : A_good ⊆ A := Finset.filter_subset _ _
    have hΦ_hom : ∀ j : Fin s, ∀ T ⊆ A_good, ∀ S ⊆ A_good, Disjoint T S → T.card + S.card ≤ m →
        ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, Φ j a = ∑ b ∈ S, Φ j b := by
      intro j T hT S hS hTS hcardTS hsumTS
      let v : Fin d → ℤ := fun i => ∑ a ∈ T, σ a i - ∑ b ∈ S, σ b i
      have hv_span := hM_span v (hrel_mem T (hT.trans hA_good_sub) S (hS.trans hA_good_sub) hTS hcardTS hsumTS)
      have hw_orth : ∀ k : Fin r, ∑ i : Fin d, M k i * (eW.symm j).1 i = 0 := by
        intro k
        have hmul := (Finset.mem_filter.mp (eW.symm j).2).2
        have hk := congrFun hmul k
        simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using hk
      have hdot := c13_dot_zero_of_mem_row_span M (eW.symm j).1 v hw_orth hv_span
      have hdiff : ∑ a ∈ T, Φ j a - ∑ b ∈ S, Φ j b = 0 := by
        have h1 : ∑ a ∈ T, Φ j a - ∑ b ∈ S, Φ j b = ∑ i : Fin d, v i * (eW.symm j).1 i := by
          calc ∑ a ∈ T, Φ j a - ∑ b ∈ S, Φ j b
              = (∑ a ∈ T, ∑ i : Fin d, (eW.symm j).1 i * σ a i) -
                (∑ b ∈ S, ∑ i : Fin d, (eW.symm j).1 i * σ b i) := rfl
            _ = (∑ i : Fin d, ∑ a ∈ T, (eW.symm j).1 i * σ a i) -
                (∑ i : Fin d, ∑ b ∈ S, (eW.symm j).1 i * σ b i) := by
                rw [Finset.sum_comm (s := T), Finset.sum_comm (s := S)]
            _ = ∑ i : Fin d, ((∑ a ∈ T, (eW.symm j).1 i * σ a i) -
                (∑ b ∈ S, (eW.symm j).1 i * σ b i)) := (Finset.sum_sub_distrib _ _).symm
            _ = ∑ i : Fin d, v i * (eW.symm j).1 i := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                simp only [v, sub_mul, Finset.sum_mul]
                congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        rw [h1, hdot]
      exact sub_eq_zero.mp hdiff
    have hΦ_ht : ∀ a ∈ A_good, ∃ j : Fin s, Φ j a ≠ 0 ∧ (Φ j a).natAbs ≤ 2 ^ (6 * m) := by
      intro a ha
      obtain ⟨w, hwW, hwa⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨eW ⟨w, hwW⟩, ?_, ?_⟩
      · simpa only [Φ, Equiv.symm_apply_apply] using hwa
      · have hw_abs : ∀ i : Fin d, (w i).natAbs ≤ H := by
          intro i
          have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hwW).1 i)
          omega
        have hsum_le : (Φ (eW ⟨w, hwW⟩) a).natAbs ≤ d * H := by
          simp only [Φ, Equiv.symm_apply_apply]
          calc (∑ i : Fin d, w i * σ a i).natAbs
              ≤ ∑ i : Fin d, (w i * σ a i).natAbs := c10_natAbs_sum_le _ _
            _ ≤ ∑ _i : Fin d, H := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [Int.natAbs_mul]
                calc (w i).natAbs * (σ a i).natAbs
                    ≤ H * 1 := Nat.mul_le_mul (hw_abs i) (hσ_abs a (hA_good_sub ha) i)
                  _ = H := mul_one _
            _ = d * H := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hd_le : d ≤ 2 ^ (3 * m) := by
          have h1 : m < 2 ^ m := Nat.lt_two_pow_self
          have h2 : 2 ^ m ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        calc (Φ (eW ⟨w, hwW⟩) a).natAbs
            ≤ d * 2 ^ (3 * m) := hsum_le
          _ ≤ 2 ^ (3 * m) * 2 ^ (3 * m) := Nat.mul_le_mul_right _ hd_le
          _ = 2 ^ (6 * m) := by rw [← pow_add]; congr 1; omega
    obtain ⟨B₀, hB₀A, hB₀card, hB₀sep⟩ :=
      c12_low_height_family_separating m hm A_good hgood_big Φ hΦ_hom hΦ_ht
    obtain ⟨B, hBB₀, hBcard⟩ := Finset.exists_subset_card_eq hB₀card
    refine ⟨B, hBB₀.trans (hB₀A.trans hA_good_sub), hBcard, ?_⟩
    intro T hT S hS hTne hSne hsum
    exact hB₀sep T (hT.trans hBB₀) S (hS.trans hBB₀) hTne hSne hsum
  · right
    push Not at hgood_big
    have hA_bad_sub : A_bad ⊆ A := Finset.filter_subset _ _
    refine ⟨d, r, x, σ, M, A_bad, hd, hrd, hA_bad_sub, by omega, hM_abs, ?_, ?_, ?_⟩
    · intro a ha
      exact ⟨hσ_abs a (hA_bad_sub ha), hσ_sum a (hA_bad_sub ha)⟩
    · intro T hT S hS hTS hcardTS hsumTS
      exact hM_span _ (hrel_mem T (hT.trans hA_bad_sub) S (hS.trans hA_bad_sub) hTS hcardTS hsumTS)
    · intro b hrb B hB_rows ⟨J, hJcard, hJ_inj⟩
      by_contra hblt
      push Not at hblt
      obtain ⟨w, hw_abs, hwM, hwB⟩ :=
        c12_siegel_nonzero_on_subspace r b d m hm hd hblt hrb M B hM_abs J hJcard hJ_inj
      have hwW : w ∈ W_low := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => ?_, hwM⟩
        rw [Finset.mem_Icc]
        have hi := hw_abs i
        dsimp only [H]
        omega
      have hne_j : ∃ j : Fin b, (B.mulVec w) j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hwB (funext hall)
      obtain ⟨j, hj⟩ := hne_j
      obtain ⟨a, ha_bad, hBj⟩ := hB_rows j
      have hwa : ∑ i : Fin d, w i * σ a i ≠ 0 := by
        have heq : ∑ i : Fin d, w i * σ a i = (B.mulVec w) j := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hBj, mul_comm]
        rw [heq]
        exact hj
      exact (Finset.mem_filter.mp ha_bad).2 ⟨w, hwW, hwa⟩

lemma _probe_def (n m : ℕ) : Erdos789.IsSubsetSumSeparatingCard n m ↔ Erdos789.IsSubsetSumSeparatingCard n m := by dsimp only [Erdos789.IsSubsetSumSeparatingCard]; rfl

lemma c14_selection_beats_cbrt (m n : ℕ) (hm : 4 ≤ m)
    (hn : 160 * m ^ 2 * (Nat.log 2 m + 1) + 1 ≤ n) :
    m ≤ Erdos789.subsetSumThreshold n := by
  apply c7_le_subsetSumThreshold
  intro A hA
  obtain ⟨D, hDA, hD_diss, e, hrepr⟩ := c2_exists_sign_repr A
  by_cases hDm : m ≤ D.card
  · obtain ⟨B, hBD, hBcard⟩ := Finset.exists_subset_card_eq hDm
    refine ⟨B, hBD.trans hDA, le_of_eq hBcard.symm, ?_⟩
    intro T hT S hS hSne hTne hsum
    exact c2_dissociated_separating D hD_diss T (hT.trans hBD) S (hS.trans hBD) hSne hTne hsum
  · push Not at hDm
    let d : ℕ := D.card
    let x : Fin d → ℤ := fun i => (e i : ℤ)
    let σ : ℤ → Fin d → ℤ := fun a =>
      if h : a ∈ A then Classical.choose (hrepr a h) else 0
    have hσ : ∀ a (ha : a ∈ A), (∀ i : Fin d, (σ a i).natAbs ≤ 1) ∧ ∑ i : Fin d, σ a i * x i = a := by
      intro a ha
      simp only [σ, dite_eq_left, ha]
      exact Classical.choose_spec (hrepr a ha)
    let A₀ : Finset ℤ := A.erase 0
    have hA₀_sub : A₀ ⊆ A := Finset.erase_subset 0 A
    have hA₀_card : 160 * m ^ 2 * (Nat.log 2 m + 1) ≤ A₀.card := by
      have h1 : A.card - 1 ≤ A₀.card := Finset.pred_card_le_card_erase
      omega
    have hA₀_nz : ∀ a ∈ A₀, a ≠ 0 := fun a ha => (Finset.mem_erase.mp ha).1
    let Box : Finset (Fin d → ℤ) :=
      Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))
    let S_rel : Finset (Fin d → ℤ) := Box.filter (fun v => ∑ i : Fin d, v i * x i = 0)
    obtain ⟨r, M, hrd, hM_mem, hM_ind, hM_span⟩ := c13_extract_int_row_basis S_rel
    have hM_bound : ∀ k i, (M k i).natAbs ≤ m := by
      intro k i
      have hk := Finset.mem_filter.mp (hM_mem k)
      have hki := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hk.1) i)
      omega
    have hM_orth_x : ∀ k : Fin r, ∑ i : Fin d, M k i * x i = 0 := by
      intro k
      exact (Finset.mem_filter.mp (hM_mem k)).2
    have hM_ind_q : LinearIndependent ℚ (fun k : Fin r => fun i : Fin d => (M.map (Int.cast : ℤ → ℚ)) k i) :=
      hM_ind
    obtain ⟨ι, hdet_q⟩ := c3_exists_pivot_cols r d (M.map (Int.cast : ℤ → ℚ)) hM_ind_q
    have hdet : (M.submatrix id ι).det ≠ 0 := by
      intro h0
      apply hdet_q
      have hsub : (M.map (Int.cast : ℤ → ℚ)).submatrix id ι =
          (Int.castRingHom ℚ).mapMatrix (M.submatrix id ι) := by
        ext k l; rfl
      rw [hsub, ← RingHom.map_det, h0, map_zero]
    obtain ⟨w, hw_orth, hw_bound, hw_span⟩ := c6_cramer_orth_basis r d m M hM_bound ι hdet
    let Idx := {q : Fin d // q ∉ Set.range ι}
    let s : ℕ := Fintype.card Idx
    let eIdx : Fin s ≃ Idx := (Fintype.equivFin Idx).symm
    let Φ : Fin s → ℤ → ℤ := fun j a => ∑ i : Fin d, σ a i * w (eIdx j) i
    obtain ⟨Δ, hΔ_nz, hΔ_eq⟩ := hw_span x hM_orth_x
    have hΦ_exists_nz : ∀ a ∈ A₀, ∃ j : Fin s, Φ j a ≠ 0 := by
      intro a ha
      by_contra hall
      push Not at hall
      have hsum_zero : Δ * a = 0 := by
        have hrepr_a := (hσ a (hA₀_sub ha)).2
        calc Δ * a = Δ * ∑ i : Fin d, σ a i * x i := by rw [hrepr_a]
          _ = ∑ i : Fin d, σ a i * (Δ * x i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _; ring
          _ = ∑ i : Fin d, σ a i * ∑ q : Idx, x q.1 * w q i := by
              apply Finset.sum_congr rfl
              intro i _; rw [hΔ_eq i]
          _ = ∑ q : Idx, x q.1 * ∑ i : Fin d, σ a i * w q i := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro q _
              apply Finset.sum_congr rfl
              intro i _; ring
          _ = 0 := by
              apply Finset.sum_eq_zero
              intro q _
              have hq := hall (eIdx.symm q)
              simp only [Φ, Equiv.apply_symm_apply] at hq
              rw [hq, mul_zero]
      exact mul_ne_zero hΔ_nz (hA₀_nz a ha) hsum_zero
    have hΦ_bound : ∀ j : Fin s, ∀ a ∈ A₀, (Φ j a).natAbs ≤ m ^ (2 * m) := by
      intro j a ha
      have hσ_abs := (hσ a (hA₀_sub ha)).1
      have hfac : r.factorial ≤ m ^ r := c7_factorial_le_pow r m (by omega)
      calc (Φ j a).natAbs
          ≤ ∑ i : Fin d, (σ a i * w (eIdx j) i).natAbs := c10_natAbs_sum_le _ _
        _ ≤ ∑ _i : Fin d, (r.factorial * m ^ r) := by
            apply Finset.sum_le_sum
            intro i _
            rw [Int.natAbs_mul]
            calc (σ a i).natAbs * (w (eIdx j) i).natAbs
                ≤ 1 * (r.factorial * m ^ r) := Nat.mul_le_mul (hσ_abs i) (hw_bound (eIdx j) i)
              _ = r.factorial * m ^ r := one_mul _
        _ = d * (r.factorial * m ^ r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ m * (m ^ r * m ^ r) := by
            exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hfac)
        _ = m ^ (2 * r + 1) := by
            rw [← pow_add, show r + r = 2 * r by omega, pow_succ']
        _ ≤ m ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    let N := 40 * m * (Nat.log 2 m + 1)
    let P : Finset ℕ := (Finset.Ioc m N).filter Nat.Prime
    have hP_ge : 4 * m ≤ P.card := by
      have hcheb := c3_chebyshev_primes_lower m hm
      have hN_eq : 2 * (20 * m * (Nat.log 2 m + 1)) = N := by simp only [N]; ring
      rw [hN_eq] at hcheb
      have hsub : (Finset.Icc m N).filter Nat.Prime ⊆ insert m P := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        by_cases hpm : p = m
        · rw [hpm]; exact Finset.mem_insert_self m P
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨by omega, hp.1.2⟩, hp.2⟩)
      have hle : ((Finset.Icc m N).filter Nat.Prime).card ≤ P.card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le m P)
      omega
    have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
    have hgood_P : ∀ a ∈ A₀, P.card ≤ 2 * (P.filter (fun p : ℕ => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card := by
      intro a ha
      obtain ⟨j₀, hj₀⟩ := hΦ_exists_nz a ha
      let K := P.filter (fun p : ℕ => (p : ℤ) ∣ Φ j₀ a)
      have hK_le : K.card ≤ 2 * m := by
        by_contra hgt
        push Not at hgt
        have hprod_dvd : (∏ p ∈ K, p) ∣ (Φ j₀ a).natAbs := by
          apply Finset.prod_primes_dvd
          · intro p hp
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.prime
          · intro p hp
            have hdvd := (Finset.mem_filter.mp hp).2
            exact Int.ofNat_dvd_left.mp hdvd
        have hprod_le : ∏ p ∈ K, p ≤ (Φ j₀ a).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hj₀) hprod_dvd
        have hprod_ge : (m + 1) ^ K.card ≤ ∏ p ∈ K, p := by
          calc (m + 1) ^ K.card = ∏ _p ∈ K, (m + 1) := by rw [Finset.prod_const]
            _ ≤ ∏ p ∈ K, p := by
                apply Finset.prod_le_prod
                intro p hp
                have hpP := (Finset.mem_filter.mp hp).1
                have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1
                omega
        have hpow_lt : m ^ (2 * m) < (m + 1) ^ K.card := by
          calc m ^ (2 * m) < m ^ K.card := Nat.pow_lt_pow_right (by omega) hgt
            _ ≤ (m + 1) ^ K.card := Nat.pow_le_pow_left (by omega) K.card
        have hbd := hΦ_bound j₀ a ha
        omega
      have hK_eq : K.card = (P.filter (fun p : ℕ => (p : ℤ) ∣ Φ j₀ a)).card := rfl
      have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun p : ℕ => (p : ℤ) ∣ Φ j₀ a)
      have hsub_nd : P.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ Φ j₀ a)) ⊆
          P.filter (fun p : ℕ => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a)) := by
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, j₀, hp.2⟩
      have hcard_nd := Finset.card_le_card hsub_nd
      omega
    obtain ⟨p, hpP, hA₁_card⟩ := c11_exists_prime_many_vec_nondiv P hP_ne A₀ Φ hgood_P
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hpP).2
    have hp_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1
    have hmp : m < p := hp_Ioc.1
    have hpN : p ≤ N := hp_Ioc.2
    let A₁ := A₀.filter (fun a => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))
    have hA₁_good : ∀ a ∈ A₁, ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a) :=
      fun a ha => (Finset.mem_filter.mp ha).2
    obtain ⟨c, hA₂_card⟩ := c12_exists_comb_many_nondiv p (by omega) A₁ Φ hA₁_good
    let φ : ℤ → ℤ := fun a => ∑ j : Fin s, (c j : ℤ) * Φ j a
    have hφ_hom : ∀ T ⊆ A₀, ∀ S ⊆ A₀, Disjoint T S → T.card + S.card ≤ m →
        ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b := by
      intro T hT S hS _hdisj hTS_card hTS_sum
      let v : Fin d → ℤ := fun i => ∑ a ∈ T, σ a i - ∑ b ∈ S, σ b i
      have hv_rel : v ∈ S_rel := by
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_Icc]
          have hT_abs : (∑ a ∈ T, σ a i).natAbs ≤ T.card := by
            calc (∑ a ∈ T, σ a i).natAbs ≤ ∑ a ∈ T, (σ a i).natAbs := c10_natAbs_sum_le _ _
              _ ≤ ∑ _a ∈ T, 1 := Finset.sum_le_sum (fun a ha => (hσ a (hA₀_sub (hT ha))).1 i)
              _ = T.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          have hS_abs : (∑ b ∈ S, σ b i).natAbs ≤ S.card := by
            calc (∑ b ∈ S, σ b i).natAbs ≤ ∑ b ∈ S, (σ b i).natAbs := c10_natAbs_sum_le _ _
              _ ≤ ∑ _b ∈ S, 1 := Finset.sum_le_sum (fun b hb => (hσ b (hA₀_sub (hS hb))).1 i)
              _ = S.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          have hv_abs : (v i).natAbs ≤ m := by
            calc (v i).natAbs ≤ (∑ a ∈ T, σ a i).natAbs + (∑ b ∈ S, σ b i).natAbs := Int.natAbs_sub_le _ _
              _ ≤ T.card + S.card := Nat.add_le_add hT_abs hS_abs
              _ ≤ m := hTS_card
          omega
        · simp only [v, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := T), Finset.sum_comm (s := Finset.univ) (t := S)]
          have h1 : ∑ a ∈ T, ∑ i : Fin d, σ a i * x i = ∑ a ∈ T, a :=
            Finset.sum_congr rfl (fun a ha => (hσ a (hA₀_sub (hT ha))).2)
          have h2 : ∑ b ∈ S, ∑ i : Fin d, σ b i * x i = ∑ b ∈ S, b :=
            Finset.sum_congr rfl (fun b hb => (hσ b (hA₀_sub (hS hb))).2)
          rw [h1, h2, hTS_sum, sub_self]
      have hΦ_eq : ∀ j : Fin s, ∑ a ∈ T, Φ j a = ∑ b ∈ S, Φ j b := by
        intro j
        have h0 := c13_dot_zero_of_mem_row_span M (w (eIdx j)) v (hw_orth (eIdx j)) (hM_span v hv_rel)
        simp only [v, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul] at h0
        rw [Finset.sum_comm (s := Finset.univ) (t := T), Finset.sum_comm (s := Finset.univ) (t := S)] at h0
        change (∑ a ∈ T, Φ j a) - (∑ b ∈ S, Φ j b) = 0 at h0
        omega
      simp only [φ]
      rw [Finset.sum_comm (s := T), Finset.sum_comm (s := S)]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← Finset.mul_sum, hΦ_eq j]
    have hfilt_sub : A₁.filter (fun a => ¬ ((p : ℤ) ∣ φ a)) ⊆
        A₀.filter (fun a => ¬ ((p : ℤ) ∣ φ a)) := by
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      exact ⟨(Finset.mem_filter.mp ha.1).1, ha.2⟩
    have hcard_final : (p - 1) * m ≤ (A₀.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by
      have hA₁_eq : A₁.card = (A₀.filter (fun a => ∃ j : Fin s, ¬ ((p : ℤ) ∣ Φ j a))).card := rfl
      have hA₂_eq : (A₁.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card =
          (A₁.filter (fun a => ¬ ((p : ℤ) ∣ ∑ j : Fin s, (c j : ℤ) * Φ j a))).card := rfl
      have hsub := Finset.card_le_card hfilt_sub
      have h1 : A₀.card ≤ 4 * (A₀.filter (fun a => ¬ ((p : ℤ) ∣ φ a))).card := by omega
      have h2 : 4 * ((p - 1) * m) ≤ A₀.card := by
        calc 4 * ((p - 1) * m) ≤ 4 * (N * m) :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right m (by omega))
          _ = 160 * m ^ 2 * (Nat.log 2 m + 1) := by simp only [N]; ring
          _ ≤ A₀.card := hA₀_card
      omega
    obtain ⟨B, hBA₀, hBcard, hBsep⟩ :=
      c5_separating_of_phi_mod_p m p hp_prime hmp A₀ φ hφ_hom hcard_final
    refine ⟨B, hBA₀.trans hA₀_sub, le_of_eq hBcard.symm, ?_⟩
    intro T hT S hS _ _ hsum
    exact hBsep T hT S hS hsum

lemma c14_dyadic_scale_dichotomy (m : ℕ) (_hm : 2 ≤ m) (A₀ : Finset ℤ)
    (φ : ℤ → ℤ) (hφ_nz : ∀ a ∈ A₀, φ a ≠ 0)
    (hhom : ∀ T ⊆ A₀, ∀ S ⊆ A₀, Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b) :
    (∃ B ⊆ A₀, B.card = m ∧ ∀ T ⊆ B, ∀ S ⊆ B, T.Nonempty → S.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) ∨
    ((A₀.image (fun a => (decide (0 < φ a), Nat.log 2 (φ a).natAbs))).card < 4 * m) := by
  let I : Finset (Bool × ℕ) := A₀.image (fun a => (decide (0 < φ a), Nat.log 2 (φ a).natAbs))
  by_cases hcard : 4 * m ≤ I.card
  · left
    let key : Bool × ℕ → Bool × Bool := fun p => (p.1, decide (p.2 % 2 = 0))
    let bucket : Bool × Bool → Finset (Bool × ℕ) := fun c => I.filter (fun p => key p = c)
    have hsub_u : I ⊆ Finset.univ.biUnion bucket := by
      intro p hp
      rw [Finset.mem_biUnion]
      exact ⟨key p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hsum_ge : 4 * m ≤ ∑ c : Bool × Bool, (bucket c).card := by
      calc 4 * m ≤ I.card := hcard
        _ ≤ (Finset.univ.biUnion bucket).card := Finset.card_le_card hsub_u
        _ ≤ ∑ c : Bool × Bool, (bucket c).card := Finset.card_biUnion_le
    have hex_c : ∃ c : Bool × Bool, m ≤ (bucket c).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ c : Bool × Bool, (bucket c).card < ∑ _c : Bool × Bool, m :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hall c)
      have hcard_u : ∑ _c : Bool × Bool, m = 4 * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul]
      omega
    obtain ⟨⟨sgn, par⟩, hc_ge⟩ := hex_c
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hc_ge
    have hJ_ex : ∀ p ∈ J, ∃ a ∈ A₀, (decide (0 < φ a), Nat.log 2 (φ a).natAbs) = p := by
      intro p hp
      have hpI : p ∈ I := (Finset.mem_filter.mp (hJsub hp)).1
      exact Finset.mem_image.mp hpI
    let rep : Bool × ℕ → ℤ := fun p =>
      if h : p ∈ J then Classical.choose (hJ_ex p h) else 0
    have hrep : ∀ p (hp : p ∈ J),
        rep p ∈ A₀ ∧ (decide (0 < φ (rep p)), Nat.log 2 (φ (rep p)).natAbs) = p := by
      intro p hp
      simp only [rep, dite_eq_left, hp]
      exact Classical.choose_spec (hJ_ex p hp)
    let B : Finset ℤ := J.image rep
    have hBA₀ : B ⊆ A₀ := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨p, hpJ, rfl⟩
      exact (hrep p hpJ).1
    have hrep_inj : Set.InjOn rep J := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have h1 := (hrep p₁ hp₁).2
      have h2 := (hrep p₂ hp₂).2
      rw [hEq] at h1
      exact h1.symm.trans h2
    have hBcard : B.card = m := by
      rw [Finset.card_image_of_injOn hrep_inj, hJcard]
    have hB_key : ∀ a ∈ B, key (decide (0 < φ a), Nat.log 2 (φ a).natAbs) = (sgn, par) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨p, hpJ, rfl⟩
      rw [(hrep p hpJ).2]
      exact (Finset.mem_filter.mp (hJsub hpJ)).2
    have hB_inj_log : ∀ a₁ ∈ B, ∀ a₂ ∈ B,
        Nat.log 2 (φ a₁).natAbs = Nat.log 2 (φ a₂).natAbs → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ hlog
      rcases Finset.mem_image.mp ha₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨p₂, hp₂, rfl⟩
      have h1 := (hrep p₁ hp₁).2
      have h2 := (hrep p₂ hp₂).2
      have hk1 : key p₁ = (sgn, par) := (Finset.mem_filter.mp (hJsub hp₁)).2
      have hk2 : key p₂ = (sgn, par) := (Finset.mem_filter.mp (hJsub hp₂)).2
      have hp_snd : p₁.2 = p₂.2 := by
        have h12 : Nat.log 2 (φ (rep p₁)).natAbs = p₁.2 := congrArg Prod.snd h1
        have h22 : Nat.log 2 (φ (rep p₂)).natAbs = p₂.2 := congrArg Prod.snd h2
        omega
      have hp_fst : p₁.1 = p₂.1 := (congrArg Prod.fst hk1).trans (congrArg Prod.fst hk2).symm
      have hp_eq : p₁ = p₂ := Prod.ext hp_fst hp_snd
      rw [hp_eq]
    have hB_par : ∀ a₁ ∈ B, ∀ a₂ ∈ B,
        Nat.log 2 (φ a₁).natAbs % 2 = Nat.log 2 (φ a₂).natAbs % 2 := by
      intro a₁ ha₁ a₂ ha₂
      have hk1 := congrArg Prod.snd (hB_key a₁ ha₁)
      have hk2 := congrArg Prod.snd (hB_key a₂ ha₂)
      have hEq : decide (Nat.log 2 (φ a₁).natAbs % 2 = 0) =
          decide (Nat.log 2 (φ a₂).natAbs % 2 = 0) := hk1.trans hk2.symm
      have hiff : (Nat.log 2 (φ a₁).natAbs % 2 = 0) ↔ (Nat.log 2 (φ a₂).natAbs % 2 = 0) := by
        constructor
        · intro h1; exact of_decide_eq_true (hEq.symm.trans (decide_eq_true h1))
        · intro h2; exact of_decide_eq_true (hEq.trans (decide_eq_true h2))
      omega
    refine ⟨B, hBA₀, hBcard, ?_⟩
    intro T hT S hS _hTne _hSne hsum
    let T' : Finset ℤ := T \ S
    let S' : Finset ℤ := S \ T
    have hT'B : T' ⊆ B := Finset.sdiff_subset.trans hT
    have hS'B : S' ⊆ B := Finset.sdiff_subset.trans hS
    have hdisj : Disjoint T' S' := disjoint_sdiff_sdiff
    have hTS_card : T'.card + S'.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hBcard]
      exact Finset.card_le_card (Finset.union_subset hT'B hS'B)
    have hsum' : ∑ a ∈ T', a = ∑ b ∈ S', b := by
      have hT_split : ∑ a ∈ T', a + ∑ a ∈ T ∩ S, a = ∑ a ∈ T, a := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
      have hS_split : ∑ b ∈ S', b + ∑ b ∈ S ∩ T, b = ∑ b ∈ S, b := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
      have hTS_inter : ∑ a ∈ T ∩ S, a = ∑ b ∈ S ∩ T, b := by rw [Finset.inter_comm]
      omega
    have hφ_eq : ∑ a ∈ T', φ a = ∑ b ∈ S', φ b :=
      hhom T' (hT'B.trans hBA₀) S' (hS'B.trans hBA₀) hdisj hTS_card hsum'
    have habs_eq : ∑ a ∈ T', (φ a).natAbs = ∑ b ∈ S', (φ b).natAbs := by
      cases hsgn : sgn with
      | true =>
        have hpos : ∀ a ∈ B, φ a = ((φ a).natAbs : ℤ) := by
          intro a ha
          have hk := congrArg Prod.fst (hB_key a ha)
          rw [hsgn] at hk
          have h0 : 0 < φ a := of_decide_eq_true hk
          omega
        have h1 : ∑ a ∈ T', φ a = ((∑ a ∈ T', (φ a).natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl (fun a ha => hpos a (hT'B ha))
        have h2 : ∑ b ∈ S', φ b = ((∑ b ∈ S', (φ b).natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl (fun b hb => hpos b (hS'B hb))
        omega
      | false =>
        have hneg : ∀ a ∈ B, φ a = -((φ a).natAbs : ℤ) := by
          intro a ha
          have hk := congrArg Prod.fst (hB_key a ha)
          rw [hsgn] at hk
          have h0 : ¬ (0 < φ a) := of_decide_eq_false hk
          have hnz := hφ_nz a (hBA₀ ha)
          omega
        have h1 : ∑ a ∈ T', φ a = -((∑ a ∈ T', (φ a).natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun a ha => hneg a (hT'B ha))
        have h2 : ∑ b ∈ S', φ b = -((∑ b ∈ S', (φ b).natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun b hb => hneg b (hS'B hb))
        omega
    have hgeom : ∀ (q c : ℕ), 3 * (∑ j ∈ Finset.range q, 2 ^ (2 * j + c + 1)) < 2 * 2 ^ (2 * q + c) := by
      intro q c
      induction q with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
        exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      | succ q ih =>
        rw [Finset.sum_range_succ, mul_add]
        have h1 : 2 ^ (2 * q + c + 1) = 2 * 2 ^ (2 * q + c) := by rw [pow_succ]; ring
        have h2 : 2 ^ (2 * (q + 1) + c) = 4 * 2 ^ (2 * q + c) := by
          rw [show 2 * (q + 1) + c = (2 * q + c) + 2 by omega, pow_add]; ring
        omega
    have hcontra : ∀ (X Y : Finset ℤ) (x₀ : ℤ), X ⊆ B → Y ⊆ B → x₀ ∈ X →
        (∀ b ∈ Y, Nat.log 2 (φ b).natAbs + 2 ≤ Nat.log 2 (φ x₀).natAbs) →
        ∑ a ∈ X, (φ a).natAbs ≠ ∑ b ∈ Y, (φ b).natAbs := by
      intro X Y x₀ hX hY hx₀ hY_lt hEq
      let k₀ : ℕ := Nat.log 2 (φ x₀).natAbs
      let q : ℕ := k₀ / 2
      let c : ℕ := k₀ % 2
      have hk₀_eq : k₀ = 2 * q + c := by omega
      have hX_lb : 2 ^ k₀ ≤ ∑ a ∈ X, (φ a).natAbs := by
        calc 2 ^ k₀ ≤ (φ x₀).natAbs :=
              Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr (hφ_nz x₀ (hBA₀ (hX hx₀))))
          _ ≤ ∑ a ∈ X, (φ a).natAbs :=
              Finset.single_le_sum (f := fun a => (φ a).natAbs) (fun _ _ => Nat.zero_le _) hx₀
      let f : ℤ → ℕ := fun b => Nat.log 2 (φ b).natAbs / 2
      have hf_inj : Set.InjOn f Y := by
        intro b₁ hb₁ b₂ hb₂ hfEq
        have hpar := hB_par b₁ (hY hb₁) b₂ (hY hb₂)
        have hlogEq : Nat.log 2 (φ b₁).natAbs = Nat.log 2 (φ b₂).natAbs := by
          simp only [f] at hfEq
          omega
        exact hB_inj_log b₁ (hY hb₁) b₂ (hY hb₂) hlogEq
      have hf_sub : Y.image f ⊆ Finset.range q := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨b, hbY, rfl⟩
        rw [Finset.mem_range]
        have hlt := hY_lt b hbY
        simp only [f]
        omega
      have hY_ub : ∑ b ∈ Y, (φ b).natAbs ≤ ∑ j ∈ Finset.range q, 2 ^ (2 * j + c + 1) := by
        calc ∑ b ∈ Y, (φ b).natAbs
            ≤ ∑ b ∈ Y, 2 ^ (2 * f b + c + 1) := by
              apply Finset.sum_le_sum
              intro b hbY
              have hpar := hB_par b (hY hbY) x₀ (hX hx₀)
              have hkb : Nat.log 2 (φ b).natAbs = 2 * f b + c := by
                simp only [f, c, k₀]
                omega
              have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (φ b).natAbs
              rw [hkb] at hlt
              omega
          _ = ∑ j ∈ Y.image f, 2 ^ (2 * j + c + 1) :=
              (Finset.sum_image (f := fun j => 2 ^ (2 * j + c + 1)) hf_inj).symm
          _ ≤ ∑ j ∈ Finset.range q, 2 ^ (2 * j + c + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hf_sub (fun _ _ _ => Nat.zero_le _)
      have hstrict := hgeom q c
      rw [← hk₀_eq] at hstrict
      omega
    have hU_empty : T' ∪ S' = ∅ := by
      by_contra hne
      have hU_ne : (T' ∪ S').Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨x₀, hx₀U, hx₀_max⟩ :=
        Finset.exists_max_image (T' ∪ S') (fun a => Nat.log 2 (φ a).natAbs) hU_ne
      rcases Finset.mem_union.mp hx₀U with hx₀T | hx₀S
      · have hS'_lt : ∀ b ∈ S', Nat.log 2 (φ b).natAbs + 2 ≤ Nat.log 2 (φ x₀).natAbs := by
          intro b hbS
          have hle := hx₀_max b (Finset.mem_union_right T' hbS)
          have hne_b : b ≠ x₀ := fun h =>
            Finset.disjoint_left.mp hdisj hx₀T (h ▸ hbS)
          have hlog_ne : Nat.log 2 (φ b).natAbs ≠ Nat.log 2 (φ x₀).natAbs :=
            fun h => hne_b (hB_inj_log b (hS'B hbS) x₀ (hT'B hx₀T) h)
          have hpar := hB_par b (hS'B hbS) x₀ (hT'B hx₀T)
          omega
        exact hcontra T' S' x₀ hT'B hS'B hx₀T hS'_lt habs_eq
      · have hT'_lt : ∀ a ∈ T', Nat.log 2 (φ a).natAbs + 2 ≤ Nat.log 2 (φ x₀).natAbs := by
          intro a haT
          have hle := hx₀_max a (Finset.mem_union_left S' haT)
          have hne_a : a ≠ x₀ := fun h =>
            Finset.disjoint_left.mp hdisj haT (h ▸ hx₀S)
          have hlog_ne : Nat.log 2 (φ a).natAbs ≠ Nat.log 2 (φ x₀).natAbs :=
            fun h => hne_a (hB_inj_log a (hT'B haT) x₀ (hS'B hx₀S) h)
          have hpar := hB_par a (hT'B haT) x₀ (hS'B hx₀S)
          omega
        exact hcontra S' T' x₀ hS'B hT'B hx₀S hT'_lt habs_eq.symm
    have hT'_empty : T' = ∅ := (Finset.union_eq_empty.mp hU_empty).1
    have hS'_empty : S' = ∅ := (Finset.union_eq_empty.mp hU_empty).2
    have hT_sub_S : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hT'_empty
    have hS_sub_T : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hS'_empty
    exact congrArg Finset.card (Finset.Subset.antisymm hT_sub_S hS_sub_T)
  · right
    exact Nat.lt_of_not_le hcard

lemma c15_sqrt_div_log_isBigO_subsetSumThreshold :
    (fun n : ℕ => Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (Erdos789.subsetSumThreshold n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨64, Filter.eventually_atTop.2 ⟨65536, fun n hn => ?_⟩⟩
  set L : ℕ := Nat.log 2 n + 1
  set m : ℕ := Nat.sqrt ((n - 1) / (160 * L))
  have hlog_ge : 16 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
    omega
  have hlin : 2560 * L ≤ n - 1 := by
    have hpow : ∀ k, 16 ≤ k → 2560 * (k + 1) ≤ 2 ^ k - 1 := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => omega
      | succ k hk ih =>
        have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have hmul : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
    have h2le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h1 := hpow (Nat.log 2 n) hlog_ge
    omega
  have hm4 : 4 ≤ m := by
    rw [Nat.le_sqrt]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hm_le_n : m ≤ n := by
    have hsq : m ^ 2 ≤ (n - 1) / (160 * L) := by
      simpa only [sq] using Nat.sqrt_le ((n - 1) / (160 * L))
    have hdiv : (n - 1) / (160 * L) ≤ n := le_trans (Nat.div_le_self _ _) (by omega)
    have h1 : m ≤ m ^ 2 := by nlinarith
    omega
  have hthresh : m ≤ Erdos789.subsetSumThreshold n := by
    refine c14_selection_beats_cbrt m n hm4 ?_
    have hlogm : Nat.log 2 m + 1 ≤ L := Nat.add_le_add_right (Nat.log_mono_right hm_le_n) 1
    have hsq : m ^ 2 ≤ (n - 1) / (160 * L) := by
      simpa only [sq] using Nat.sqrt_le ((n - 1) / (160 * L))
    have hprod : 160 * m ^ 2 * (Nat.log 2 m + 1) ≤ n - 1 :=
      calc 160 * m ^ 2 * (Nat.log 2 m + 1)
          ≤ 160 * m ^ 2 * L := Nat.mul_le_mul_left _ hlogm
        _ = m ^ 2 * (160 * L) := by ring
        _ ≤ ((n - 1) / (160 * L)) * (160 * L) := Nat.mul_le_mul_right _ hsq
        _ ≤ n - 1 := Nat.div_mul_le_self (n - 1) (160 * L)
    omega
  have hn_le_nat : n ≤ 640 * L * m ^ 2 := by
    have hlt : (n - 1) / (160 * L) < (m + 1) ^ 2 := by
      simpa only [sq] using Nat.lt_succ_sqrt ((n - 1) / (160 * L))
    have hstep1 : (n - 1) / (160 * L) + 1 ≤ (m + 1) ^ 2 := hlt
    have hstep2 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    have hstep3 : n ≤ ((n - 1) / (160 * L) + 1) * (160 * L) := by
      have hmod := Nat.div_add_mod (n - 1) (160 * L)
      have hrem := Nat.mod_lt (n - 1) (show 0 < 160 * L by omega)
      have hmul : ((n - 1) / (160 * L) + 1) * (160 * L) =
          160 * L * ((n - 1) / (160 * L)) + 160 * L := by ring
      omega
    calc n ≤ ((n - 1) / (160 * L) + 1) * (160 * L) := hstep3
      _ ≤ (4 * m ^ 2) * (160 * L) := Nat.mul_le_mul_right _ (le_trans hstep1 hstep2)
      _ = 640 * L * m ^ 2 := by ring
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hL_le : (L : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have h2le : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog2_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2le
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hL_nat : (L : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
      have : L ≤ 2 * Nat.log 2 n := by omega
      exact_mod_cast this
    nlinarith
  have hdiv_le : (n : ℝ) / Real.log (n : ℝ) ≤ (64 * (m : ℝ)) ^ 2 := by
    rw [div_le_iff₀ hlog_pos]
    have hn_r : (n : ℝ) ≤ 640 * (L : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast hn_le_nat
    have hm2_nn : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
    nlinarith
  have hsqrt_le : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ 64 * (m : ℝ) := by
    calc Real.sqrt ((n : ℝ) / Real.log (n : ℝ))
        ≤ Real.sqrt ((64 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hdiv_le
      _ = 64 * (m : ℝ) := Real.sqrt_sq (by positivity)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hm_cast : (m : ℝ) ≤ (Erdos789.subsetSumThreshold n : ℝ) := by exact_mod_cast hthresh
  linarith

lemma c15_siegel_exp_ineq (r b b₀ d m : ℕ) (hm : 4 ≤ m) (hd : d < m)
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hrb : r + b ≤ d) :
    (2 * d * m * m ^ (3 * m / b₀ + 1) + 1) ^ r < (m ^ (3 * m / b₀ + 1) + 1) ^ (r + b) := by
  set H : ℕ := m ^ (3 * m / b₀ + 1)
  have hH_pos : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hbase : 2 * d * m * H + 1 ≤ m ^ 3 * H := by
    have h1 : 2 * d * m + 1 ≤ m ^ 3 := by
      have hm2 : 4 * m ^ 2 ≤ m ^ 3 := by
        calc 4 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hm
          _ = m ^ 3 := by ring
      have h2dm : 2 * d * m ≤ 2 * m ^ 2 := by
        calc 2 * d * m ≤ 2 * m * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
          _ = 2 * m ^ 2 := by ring
      nlinarith
    have h2 : 2 * d * m * H + 1 ≤ (2 * d * m + 1) * H := by nlinarith
    exact le_trans h2 (Nat.mul_le_mul_right H h1)
  have hexp : 3 * r < b * (3 * m / b₀ + 1) := by
    have hdiv : 3 * m < b₀ * (3 * m / b₀ + 1) := by
      have hmod := Nat.div_add_mod (3 * m) b₀
      have hrem := Nat.mod_lt (3 * m) hb₀
      nlinarith
    have hmul : b₀ * (3 * m / b₀ + 1) ≤ b * (3 * m / b₀ + 1) := Nat.mul_le_mul_right _ hb
    omega
  have hpow_lt : m ^ (3 * r) < H ^ b := by
    calc m ^ (3 * r)
        < m ^ (b * (3 * m / b₀ + 1)) := Nat.pow_lt_pow_right (by omega) hexp
      _ = H ^ b := by rw [mul_comm, pow_mul]
  calc (2 * d * m * H + 1) ^ r
      ≤ (m ^ 3 * H) ^ r := Nat.pow_le_pow_left hbase r
    _ = m ^ (3 * r) * H ^ r := by rw [mul_pow, ← pow_mul]
    _ < H ^ b * H ^ r := Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos hH_pos)
    _ = H ^ (r + b) := by rw [← pow_add, add_comm]
    _ ≤ (H + 1) ^ (r + b) := Nat.pow_le_pow_left (by omega) _

lemma c15_aux_log_sqrt_le (X : ℕ) (hX : 256 ≤ X) :
    4 * (1 + (Nat.log 2 X + 1) * (1 + Nat.sqrt X)) ≤ 3 * X := by
  set L : ℕ := Nat.log 2 X
  set s : ℕ := Nat.sqrt X
  by_cases h512 : X < 512
  · have hL : L = 8 := by
      have h1 : 8 ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by omega)
      have h2 : L < 9 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).2 (by omega)
      omega
    by_cases h361 : X < 361
    · have hs : s ≤ 18 := by
        have hlt : s < 19 := Nat.sqrt_lt'.2 (by omega)
        omega
      rw [hL]; omega
    · have hs : s ≤ 22 := by
        have hlt : s < 23 := Nat.sqrt_lt'.2 (by omega)
        omega
      rw [hL]; omega
  · have hL9 : 9 ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by omega)
    have hpow : ∀ k, 9 ≤ k → 33 * (k + 1) ^ 2 ≤ 9 * 2 ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => omega
      | succ k hk ih =>
        have hsq : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        nlinarith
    have h2X : 2 ^ L ≤ X := Nat.pow_log_le_self 2 (by omega)
    have h33 : 33 * (L + 1) ^ 2 ≤ 9 * X := le_trans (hpow L hL9) (Nat.mul_le_mul_left 9 h2X)
    have hs2 : s ^ 2 ≤ X := by simpa only [sq] using Nat.sqrt_le X
    have hLHS : 1 + (L + 1) * (1 + s) ≤ (L + 1) * (s + 2) := by nlinarith
    have hquad : (4 * ((L + 1) * (s + 2))) ^ 2 ≤ (3 * X) ^ 2 := by
      have hs2_bd : (s + 2) ^ 2 ≤ 2 * X + 8 := by nlinarith
      have h16 : 16 * (2 * X + 8) ≤ 33 * X := by omega
      calc (4 * ((L + 1) * (s + 2))) ^ 2
          = (L + 1) ^ 2 * (16 * (s + 2) ^ 2) := by ring
        _ ≤ (L + 1) ^ 2 * (16 * (2 * X + 8)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs2_bd)
        _ ≤ (L + 1) ^ 2 * (33 * X) := Nat.mul_le_mul_left _ h16
        _ = (33 * (L + 1) ^ 2) * X := by ring
        _ ≤ (9 * X) * X := Nat.mul_le_mul_right _ h33
        _ = (3 * X) ^ 2 := by ring
    have h4 : 4 * ((L + 1) * (s + 2)) ≤ 3 * X := by nlinarith
    omega

lemma c16_powerset_weight_sum {β : Type*} [DecidableEq β] (Q : Finset β) (M : ℕ) (hM : 1 ≤ M) :
    ∑ S ∈ Q.powerset, (M - 1) ^ (Q.card - S.card) = M ^ Q.card := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert x Q hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert x Q).card = Q.card + 1 := Finset.card_insert_of_notMem hx
      have h1 : ∑ S ∈ Q.powerset, (M - 1) ^ ((insert x Q).card - S.card) =
          (M - 1) * ∑ S ∈ Q.powerset, (M - 1) ^ (Q.card - S.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSle : S.card ≤ Q.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [hcard, show Q.card + 1 - S.card = (Q.card - S.card) + 1 by omega, pow_succ, mul_comm]
      have h2 : ∑ S ∈ Q.powerset.image (insert x), (M - 1) ^ ((insert x Q).card - S.card) =
          ∑ S ∈ Q.powerset, (M - 1) ^ (Q.card - S.card) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
          rw [hcard, Finset.card_insert_of_notMem hxS]
          simp only [Nat.add_sub_add_right]
        · intro S₁ hS₁ S₂ hS₂ hEq
          have hx1 : x ∉ S₁ := fun h => hx (Finset.mem_powerset.mp hS₁ h)
          have hx2 : x ∉ S₂ := fun h => hx (Finset.mem_powerset.mp hS₂ h)
          have hEq' := congrArg (fun T => T.erase x) hEq
          simp only [Finset.erase_insert hx1, Finset.erase_insert hx2] at hEq'
          exact hEq'
      rw [h1, h2, ih, hcard, pow_succ]
      have hM' : (M - 1) + 1 = M := by omega
      calc (M - 1) * M ^ Q.card + M ^ Q.card
          = ((M - 1) + 1) * M ^ Q.card := by ring
        _ = M * M ^ Q.card := by rw [hM']
        _ = M ^ Q.card * M := by ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x T))

lemma c17_exists_single_hom_many_nonzero {s : ℕ} (A₀ : Finset ℤ) (Φ : Fin s → ℤ → ℤ)
    (hgood : ∀ a ∈ A₀, ∃ j : Fin s, Φ j a ≠ 0) :
    ∃ S : Finset (Fin s), A₀.card ≤ 2 * (A₀.filter (fun a => ∑ j ∈ S, Φ j a ≠ 0)).card := by
  let U : Finset (Finset (Fin s)) := Finset.univ
  have hper_a : ∀ a ∈ A₀,
      U.card ≤ 2 * (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).card := by
    intro a ha
    obtain ⟨j₀, hj₀⟩ := hgood a ha
    let flip : Finset (Fin s) → Finset (Fin s) :=
      fun S => if j₀ ∈ S then S.erase j₀ else insert j₀ S
    have hflip_inv : ∀ S, flip (flip S) = S := by
      intro S
      by_cases hj : j₀ ∈ S
      · simp only [flip, hj, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
          Finset.insert_erase]
      · simp only [flip, hj, ↓reduceIte, Finset.mem_insert, true_or]
        exact Finset.erase_insert hj
    have hflip_or : ∀ S, (∑ j ∈ S, Φ j a ≠ 0) ∨ (∑ j ∈ flip S, Φ j a ≠ 0) := by
      intro S
      by_cases hS : ∑ j ∈ S, Φ j a = 0
      · right
        by_cases hj : j₀ ∈ S
        · simp only [flip, hj, ↓reduceIte]
          have hadd := Finset.add_sum_erase S (fun j => Φ j a) hj
          omega
        · simp only [flip, hj, ↓reduceIte, Finset.sum_insert hj]
          omega
      · left; exact hS
    have hsub : U ⊆ U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0) ∪
        (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).image flip := by
      intro S _
      rcases hflip_or S with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨flip S, ?_, hflip_inv S⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    calc U.card
        ≤ (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0) ∪
            (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).image flip).card := Finset.card_le_card hsub
      _ ≤ (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).card +
            ((U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).image flip).card := Finset.card_union_le _ _
      _ ≤ (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).card +
            (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).card := by omega
  have hsum : A₀.card * U.card ≤
      ∑ S ∈ U, 2 * (A₀.filter (fun a => ∑ j ∈ S, Φ j a ≠ 0)).card := by
    calc A₀.card * U.card
        = ∑ _a ∈ A₀, U.card := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ A₀, 2 * (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).card :=
          Finset.sum_le_sum hper_a
      _ = 2 * ∑ a ∈ A₀, (U.filter (fun S => ∑ j ∈ S, Φ j a ≠ 0)).card := by
          rw [Finset.mul_sum]
      _ = 2 * ∑ S ∈ U, (A₀.filter (fun a => ∑ j ∈ S, Φ j a ≠ 0)).card := by
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ S ∈ U, 2 * (A₀.filter (fun a => ∑ j ∈ S, Φ j a ≠ 0)).card := by
          rw [Finset.mul_sum]
  by_contra hno
  push Not at hno
  have hlt : ∑ S ∈ U, 2 * (A₀.filter (fun a => ∑ j ∈ S, Φ j a ≠ 0)).card <
      ∑ _S ∈ U, A₀.card := by
    refine Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.mem_univ _⟩ ?_
    intro S _
    exact hno S
  simp only [Finset.sum_const, smul_eq_mul] at hlt
  rw [mul_comm] at hlt
  omega

lemma c17_val_sum_lower_of_fiber_bound {α : Type*} [DecidableEq α]
    (A₁ : Finset α) (f : α → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hfiber : ∀ v : ℕ, (A₁.filter (fun a => f a = v)).card ≤ M) :
    A₁.card ^ 2 ≤ 2 * M * (∑ a ∈ A₁, f a) + M * A₁.card := by
  set q := A₁.card / M
  set r := A₁.card % M
  have hdiv : M * q + r = A₁.card := Nat.div_add_mod A₁.card M
  have hr : r < M := Nat.mod_lt A₁.card (by omega)
  have hgauss : ∀ k : ℕ, 2 * ∑ t ∈ Finset.Icc 1 k, t = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, mul_zero,
        zero_mul]
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      nlinarith
  have hswap : ∑ t ∈ Finset.Icc 1 q, (A₁.filter (fun a => t ≤ f a)).card ≤ ∑ a ∈ A₁, f a := by
    have h1 : ∑ t ∈ Finset.Icc 1 q, (A₁.filter (fun a => t ≤ f a)).card =
        ∑ a ∈ A₁, ((Finset.Icc 1 q).filter (fun t => t ≤ f a)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_le_sum fun a _ => ?_
    calc ((Finset.Icc 1 q).filter (fun t => t ≤ f a)).card
        ≤ (Finset.Icc 1 (f a)).card := by
          refine Finset.card_le_card fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
          omega
      _ = f a := by simp only [Nat.card_Icc]; omega
  have htail : ∀ t : ℕ, A₁.card ≤ t * M + (A₁.filter (fun a => t ≤ f a)).card := by
    intro t
    have hpart := (Finset.card_filter_add_card_filter_not (s := A₁) (p := fun a => t ≤ f a)).symm
    have hlow : (A₁.filter (fun a => ¬ t ≤ f a)).card ≤ t * M := by
      have hsub : A₁.filter (fun a => ¬ t ≤ f a) ⊆
          (Finset.range t).biUnion (fun v => A₁.filter (fun a => f a = v)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range] at ha ⊢
        exact ⟨f a, by omega, ha.1, rfl⟩
      calc (A₁.filter (fun a => ¬ t ≤ f a)).card
          ≤ ((Finset.range t).biUnion (fun v => A₁.filter (fun a => f a = v))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ v ∈ Finset.range t, (A₁.filter (fun a => f a = v)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ Finset.range t, M := Finset.sum_le_sum fun v _ => hfiber v
        _ = t * M := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  have hsum : q * A₁.card ≤ (∑ t ∈ Finset.Icc 1 q, t) * M + ∑ a ∈ A₁, f a := by
    calc q * A₁.card
        = ∑ _t ∈ Finset.Icc 1 q, A₁.card := by
          simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
      _ ≤ ∑ t ∈ Finset.Icc 1 q, (t * M + (A₁.filter (fun a => t ≤ f a)).card) :=
          Finset.sum_le_sum fun t _ => htail t
      _ = (∑ t ∈ Finset.Icc 1 q, t) * M + ∑ t ∈ Finset.Icc 1 q, (A₁.filter (fun a => t ≤ f a)).card := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (∑ t ∈ Finset.Icc 1 q, t) * M + ∑ a ∈ A₁, f a := Nat.add_le_add_left hswap _
  have h2sum : 2 * (q * A₁.card) ≤ q * (q + 1) * M + 2 * ∑ a ∈ A₁, f a := by
    have hg := hgauss q
    nlinarith
  have hMsum : 2 * M * (q * A₁.card) ≤ M * (q * (q + 1) * M) + 2 * M * ∑ a ∈ A₁, f a := by
    have := Nat.mul_le_mul_left M h2sum
    linarith
  have hrr : r * r ≤ M * r := Nat.mul_le_mul_right r (le_of_lt hr)
  set x := M * q
  have hMsum' : 2 * x * A₁.card ≤ x * x + M * x + 2 * M * ∑ a ∈ A₁, f a := by
    have hEq1 : 2 * M * (q * A₁.card) = 2 * x * A₁.card := by ring
    have hEq2 : M * (q * (q + 1) * M) = x * x + M * x := by ring
    omega
  nlinarith

lemma c17_separating_of_phi_padic_fiber (m p v : ℕ) (_hm : 2 ≤ m) (hp : Nat.Prime p) (hpm : m < p)
    (A₁ : Finset ℤ) (φ : ℤ → ℤ) (hφ_nz : ∀ a ∈ A₁, φ a ≠ 0)
    (hhom : ∀ T ⊆ A₁, ∀ S ⊆ A₁, Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b)
    (hcard : (p - 1) * m ≤ (A₁.filter (fun a => (φ a).natAbs.factorization p = v)).card) :
    ∃ B ⊆ A₁, B.card = m ∧ ∀ T ⊆ B, ∀ S ⊆ B, ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  let F : Finset ℤ := A₁.filter (fun a => (φ a).natAbs.factorization p = v)
  let ψ : ℤ → ℤ := fun a => φ a / ((p : ℤ) ^ v)
  have hpv_ne : (p : ℤ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hmul_ψ : ∀ a ∈ F, (p : ℤ) ^ v * ψ a = φ a := by
    intro a ha
    have hv : (φ a).natAbs.factorization p = v := (Finset.mem_filter.mp ha).2
    have hdvd_nat : p ^ v ∣ (φ a).natAbs := by
      rw [← hv]
      exact Nat.ordProj_dvd (φ a).natAbs p
    have hdvd_int : (p : ℤ) ^ v ∣ φ a := by
      have h1 : ((p ^ v : ℕ) : ℤ) ∣ φ a := Int.natCast_dvd.mpr hdvd_nat
      simpa only [Nat.cast_pow] using h1
    exact Int.mul_ediv_cancel' hdvd_int
  have hnot_dvd : ∀ a ∈ F, ¬ ((p : ℤ) ∣ ψ a) := by
    intro a ha hdvd
    have haA : a ∈ A₁ := (Finset.mem_filter.mp ha).1
    have hv : (φ a).natAbs.factorization p = v := (Finset.mem_filter.mp ha).2
    have hna : (φ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hφ_nz a haA)
    obtain ⟨k, hk⟩ := hdvd
    have hdiv1 : (p : ℤ) ^ (v + 1) ∣ φ a := by
      refine ⟨k, ?_⟩
      calc φ a = (p : ℤ) ^ v * ψ a := (hmul_ψ a ha).symm
        _ = (p : ℤ) ^ v * ((p : ℤ) * k) := by rw [hk]
        _ = (p : ℤ) ^ (v + 1) * k := by ring
    have hdiv_nat : p ^ (v + 1) ∣ (φ a).natAbs := by
      have h1 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ φ a := by
        simpa only [Nat.cast_pow] using hdiv1
      exact Int.natCast_dvd.mp h1
    have hle : v + 1 ≤ (φ a).natAbs.factorization p :=
      (hp.pow_dvd_iff_le_factorization hna).mp hdiv_nat
    omega
  have hhom_F : ∀ T ⊆ F, ∀ S ⊆ F, Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, ψ a = ∑ b ∈ S, ψ b := by
    intro T hT S hS hdisj hcs heq
    have hφ_eq : ∑ a ∈ T, φ a = ∑ b ∈ S, φ b :=
      hhom T (hT.trans (Finset.filter_subset _ _)) S (hS.trans (Finset.filter_subset _ _))
        hdisj hcs heq
    have hT_eq : (p : ℤ) ^ v * ∑ a ∈ T, ψ a = ∑ a ∈ T, φ a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha => hmul_ψ a (hT ha)
    have hS_eq : (p : ℤ) ^ v * ∑ b ∈ S, ψ b = ∑ b ∈ S, φ b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => hmul_ψ b (hS hb)
    exact mul_left_cancel₀ hpv_ne (by rw [hT_eq, hS_eq, hφ_eq])
  have hfilt : F.filter (fun a => ¬ ((p : ℤ) ∣ ψ a)) = F :=
    Finset.filter_true_of_mem hnot_dvd
  have hcard_F : (p - 1) * m ≤ (F.filter (fun a => ¬ ((p : ℤ) ∣ ψ a))).card := by
    rw [hfilt]
    exact hcard
  obtain ⟨B, hBF, hBcard, hBsep⟩ := c5_separating_of_phi_mod_p m p hp hpm F ψ hhom_F hcard_F
  exact ⟨B, hBF.trans (Finset.filter_subset _ _), hBcard, hBsep⟩

lemma c17_two_pow_le_prod_primes_Ioc16_sq (X : ℕ) (hX : 64 ≤ X) :
    2 ^ X ≤ (∏ p ∈ (Finset.Ioc X (16 * X)).filter Nat.Prime, p) ^ 2 := by
  let P := (Finset.Ioc X (16 * X)).filter Nat.Prime
  have hpi : X ≤ 2 * Nat.log 2 X * P.card := c10_primes_Ioc16_lower X hX
  have hlog : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hprod : 2 ^ (Nat.log 2 X * P.card) ≤ ∏ p ∈ P, p := by
    calc 2 ^ (Nat.log 2 X * P.card)
        = (2 ^ Nat.log 2 X) ^ P.card := by rw [pow_mul]
      _ = ∏ _p ∈ P, 2 ^ Nat.log 2 X := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hXp : X < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          omega
  calc 2 ^ X
      ≤ 2 ^ (2 * Nat.log 2 X * P.card) := Nat.pow_le_pow_right (by omega) hpi
    _ = (2 ^ (Nat.log 2 X * P.card)) ^ 2 := by
        rw [← pow_mul]
        congr 1
        ring
    _ ≤ (∏ p ∈ P, p) ^ 2 := Nat.pow_le_pow_left hprod 2

lemma c18_separating_of_single_hom_multishell (m K B : ℕ) (hm : 64 ≤ m) (hK : 1 ≤ K)
    (A₁ : Finset ℤ) (φ : ℤ → ℤ)
    (hφ_nz : ∀ a ∈ A₁, φ a ≠ 0) (hφ_bound : ∀ a ∈ A₁, (φ a).natAbs ≤ 2 ^ B)
    (hhom : ∀ T ⊆ A₁, ∀ S ⊆ A₁, Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b)
    (hcap : 4 * 16 ^ K * m ^ 2 ≤ A₁.card)
    (hbeat : 256 * m * B < K * A₁.card) :
    ∃ B_set ⊆ A₁, B_set.card = m ∧ ∀ T ⊆ B_set, ∀ S ⊆ B_set,
      T.Nonempty → S.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  by_contra hno
  have hfiber_lt : ∀ p v : ℕ, Nat.Prime p → m < p →
      (A₁.filter (fun a => (φ a).natAbs.factorization p = v)).card < (p - 1) * m := by
    intro p v hp hpm
    by_contra hge
    push Not at hge
    obtain ⟨B_set, hBsub, hBcard, hBsep⟩ :=
      c17_separating_of_phi_padic_fiber m p v (by omega) hp hpm A₁ φ hφ_nz hhom hge
    exact hno ⟨B_set, hBsub, hBcard, fun T hT S hS _ _ hsum => hBsep T hT S hS hsum⟩
  let P : ℕ → Finset ℕ := fun k => (Finset.Ioc (16 ^ k * m) (16 * (16 ^ k * m))).filter Nat.Prime
  let D : ℕ → ℕ := fun k => 64 * 16 ^ k * m ^ 2
  let E : ℕ → ℕ := fun k => A₁.card ^ 2 / D k
  let prodVal : ℕ := ∏ a ∈ A₁, (φ a).natAbs
  have hA₁_pos : 0 < A₁.card := by
    have h16 : 1 ≤ 16 ^ K := Nat.one_le_pow K 16 (by omega)
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
    have hpos : 1 ≤ 4 * 16 ^ K * m ^ 2 := by nlinarith
    omega
  have hprod_pos : 0 < prodVal :=
    Finset.prod_pos (fun a ha => Int.natAbs_pos.mpr (hφ_nz a ha))
  have hprod_ne : prodVal ≠ 0 := Nat.ne_of_gt hprod_pos
  have hprod_le : prodVal ≤ 2 ^ (B * A₁.card) := by
    calc prodVal = ∏ a ∈ A₁, (φ a).natAbs := rfl
      _ ≤ ∏ _a ∈ A₁, 2 ^ B := Finset.prod_le_prod (fun a ha => hφ_bound a ha)
      _ = (2 ^ B) ^ A₁.card := Finset.prod_const (2 ^ B)
      _ = 2 ^ (B * A₁.card) := by rw [← Nat.pow_mul]
  have hD_le_A : ∀ k ∈ Finset.range K, D k ≤ A₁.card := by
    intro k hk
    have hk' : k + 1 ≤ K := Finset.mem_range.mp hk
    have h16_le : 16 ^ (k + 1) ≤ 16 ^ K := Nat.pow_le_pow_right (by omega) hk'
    calc D k = 4 * 16 ^ (k + 1) * m ^ 2 := by dsimp only [D]; rw [pow_succ]; ring
      _ ≤ 4 * 16 ^ K * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) (Nat.mul_le_mul_left 4 h16_le)
      _ ≤ A₁.card := hcap
  have hD_pos : ∀ k : ℕ, 0 < D k := by
    intro k
    have h16 : 0 < 16 ^ k := Nat.pow_pos (by omega)
    have hm2 : 0 < m ^ 2 := Nat.pow_pos (by omega)
    dsimp only [D]
    exact Nat.mul_pos (Nat.mul_pos (by omega) h16) hm2
  have hE_pos : ∀ k ∈ Finset.range K, 1 ≤ E k := by
    intro k hk
    have hDA : D k ≤ A₁.card := hD_le_A k hk
    have hDA2 : D k ≤ A₁.card ^ 2 := by
      calc D k = D k * 1 := (Nat.mul_one _).symm
        _ ≤ A₁.card * A₁.card := Nat.mul_le_mul hDA hA₁_pos
        _ = A₁.card ^ 2 := (sq _).symm
    exact Nat.div_pos hDA2 (hD_pos k)
  have hE_le_val : ∀ k ∈ Finset.range K, ∀ p ∈ P k, E k ≤ prodVal.factorization p := by
    intro k hk p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_Ioc := Finset.mem_Ioc.mp hp_mem.1
    have hp_prime : Nat.Prime p := hp_mem.2
    have h16k_pos : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by omega)
    have hpm : m < p := by
      have hm_le : m ≤ 16 ^ k * m := by
        calc m = 1 * m := (Nat.one_mul m).symm
          _ ≤ 16 ^ k * m := Nat.mul_le_mul_right m h16k_pos
      omega
    let M : ℕ := 16 ^ (k + 1) * m ^ 2
    have hM_pos : 1 ≤ M := by
      have h16' : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow (k + 1) 16 (by omega)
      have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
      exact Nat.mul_pos h16' hm2
    have hfib : ∀ v : ℕ, (A₁.filter (fun a => (φ a).natAbs.factorization p = v)).card ≤ M := by
      intro v
      have hlt := hfiber_lt p v hp_prime hpm
      have hp_le : p ≤ 16 ^ (k + 1) * m := by
        have h16eq : 16 * (16 ^ k * m) = 16 ^ (k + 1) * m := by rw [pow_succ]; ring
        omega
      have hpm_le : (p - 1) * m ≤ M := by
        calc (p - 1) * m ≤ p * m := Nat.mul_le_mul_right m (Nat.sub_le p 1)
          _ ≤ (16 ^ (k + 1) * m) * m := Nat.mul_le_mul_right m hp_le
          _ = M := by dsimp only [M]; ring
      omega
    have hsum_lb := c17_val_sum_lower_of_fiber_bound A₁
      (fun a => (φ a).natAbs.factorization p) M hM_pos hfib
    have hDM : D k = 4 * M := by dsimp only [D, M]; rw [pow_succ]; ring
    have h2M_le_A : 2 * M ≤ A₁.card := by
      have hDA := hD_le_A k hk
      omega
    have h2MA_le : 2 * M * A₁.card ≤ A₁.card ^ 2 := by
      calc 2 * M * A₁.card ≤ A₁.card * A₁.card := Nat.mul_le_mul_right A₁.card h2M_le_A
        _ = A₁.card ^ 2 := (sq _).symm
    have hA2_le : A₁.card ^ 2 ≤ D k * (∑ a ∈ A₁, (φ a).natAbs.factorization p) := by
      rw [hDM]
      have h2 : 2 * A₁.card ^ 2 ≤
          4 * M * (∑ a ∈ A₁, (φ a).natAbs.factorization p) + 2 * M * A₁.card := by
        linarith
      linarith
    have hfac_prod : prodVal.factorization p = ∑ a ∈ A₁, (φ a).natAbs.factorization p := by
      have hfp := Nat.factorization_prod (S := A₁) (g := fun a => (φ a).natAbs)
        (fun a ha => Int.natAbs_ne_zero.mpr (hφ_nz a ha))
      change (∏ a ∈ A₁, (φ a).natAbs).factorization p = _
      rw [hfp, Finsupp.finsetSum_apply]
    rw [hfac_prod]
    exact Nat.div_le_of_le_mul hA2_le
  have hP_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ∀ q : ℕ, q ∈ P k₁ → q ∉ P k₂ := by
    intro k₁ k₂ hne q hq₁ hq₂
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 16 ^ (k₁ + 1) ≤ 16 ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
      have hle : 16 * (16 ^ k₁ * m) ≤ 16 ^ k₂ * m := by
        calc 16 * (16 ^ k₁ * m) = 16 ^ (k₁ + 1) * m := by rw [pow_succ]; ring
          _ ≤ 16 ^ k₂ * m := Nat.mul_le_mul_right m hpow
      omega
    · have hpow : 16 ^ (k₂ + 1) ≤ 16 ^ k₁ := Nat.pow_le_pow_right (by omega) hgt
      have hle : 16 * (16 ^ k₂ * m) ≤ 16 ^ k₁ * m := by
        calc 16 * (16 ^ k₂ * m) = 16 ^ (k₂ + 1) * m := by rw [pow_succ]; ring
          _ ≤ 16 ^ k₁ * m := Nat.mul_le_mul_right m hpow
      omega
  let Q : ℕ := ∏ k ∈ Finset.range K, (∏ p ∈ P k, p) ^ E k
  have hPk_ne : ∀ k : ℕ, (∏ p ∈ P k, p) ≠ 0 := by
    intro k
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => (Finset.mem_filter.mp hp).2.ne_zero)
  have hQ_ne : Q ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero (E k) (hPk_ne k))
  have hQ_dvd : Q ∣ prodVal := by
    rw [← Nat.factorization_le_iff_dvd hQ_ne hprod_ne]
    intro q
    have hQfac : Q.factorization q = ∑ k ∈ Finset.range K,
        E k * (∑ p ∈ P k, p.factorization q) := by
      have h1 := Nat.factorization_prod (S := Finset.range K)
        (g := fun k => (∏ p ∈ P k, p) ^ E k) (fun k _ => pow_ne_zero (E k) (hPk_ne k))
      change (∏ k ∈ Finset.range K, (∏ p ∈ P k, p) ^ E k).factorization q = _
      rw [h1, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      congr 1
      have h2 := Nat.factorization_prod (S := P k) (g := fun p => p)
        (fun p hp => (Finset.mem_filter.mp hp).2.ne_zero)
      rw [h2, Finsupp.finsetSum_apply]
    rw [hQfac]
    have hinner : ∀ k : ℕ, ∑ p ∈ P k, p.factorization q = if q ∈ P k then 1 else 0 := by
      intro k
      by_cases hqk : q ∈ P k
      · simp only [hqk, ↓reduceIte]
        rw [Finset.sum_eq_single q]
        · exact (Finset.mem_filter.mp hqk).2.factorization_self
        · intro p hp hpq
          rw [(Finset.mem_filter.mp hp).2.factorization, Finsupp.single_apply]
          simp only [hpq, ↓reduceIte]
        · intro hnot; exact False.elim (hnot hqk)
      · simp only [hqk, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro p hp
        have hpq : p ≠ q := fun heq => hqk (heq ▸ hp)
        rw [(Finset.mem_filter.mp hp).2.factorization, Finsupp.single_apply]
        simp only [hpq, ↓reduceIte]
    simp_rw [hinner]
    by_cases hex : ∃ k ∈ Finset.range K, q ∈ P k
    · obtain ⟨k₀, hk₀, hqk₀⟩ := hex
      rw [Finset.sum_eq_single k₀]
      · simp only [hqk₀, ↓reduceIte, Nat.mul_one]
        exact hE_le_val k₀ hk₀ q hqk₀
      · intro k _ hk_ne
        have hnot : q ∉ P k := hP_disj k₀ k hk_ne.symm q hqk₀
        simp only [hnot, ↓reduceIte, Nat.mul_zero]
      · intro hnot; exact False.elim (hnot hk₀)
    · push Not at hex
      have hzero : ∑ k ∈ Finset.range K, E k * (if q ∈ P k then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hnot : q ∉ P k := hex k hk
        simp only [hnot, ↓reduceIte, Nat.mul_zero]
      rw [hzero]
      exact Nat.zero_le _
  have hQ_le : Q ≤ prodVal := Nat.le_of_dvd hprod_pos hQ_dvd
  have hpow_le : 2 ^ (∑ k ∈ Finset.range K, 16 ^ k * m * E k) ≤ 2 ^ (2 * B * A₁.card) := by
    calc 2 ^ (∑ k ∈ Finset.range K, 16 ^ k * m * E k)
        = ∏ k ∈ Finset.range K, 2 ^ (16 ^ k * m * E k) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = ∏ k ∈ Finset.range K, (2 ^ (16 ^ k * m)) ^ E k := by
          apply Finset.prod_congr rfl; intro k _; rw [Nat.pow_mul]
      _ ≤ ∏ k ∈ Finset.range K, ((∏ p ∈ P k, p) ^ 2) ^ E k := by
          apply Finset.prod_le_prod
          intro k _
          have h16k : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by omega)
          have hXk : 64 ≤ 16 ^ k * m := by
            calc 64 ≤ m := hm
              _ = 1 * m := (Nat.one_mul m).symm
              _ ≤ 16 ^ k * m := Nat.mul_le_mul_right m h16k
          exact Nat.pow_le_pow_left (c17_two_pow_le_prod_primes_Ioc16_sq (16 ^ k * m) hXk) (E k)
      _ = ∏ k ∈ Finset.range K, ((∏ p ∈ P k, p) ^ E k) ^ 2 := by
          apply Finset.prod_congr rfl; intro k _; rw [← Nat.pow_mul, ← Nat.pow_mul, mul_comm 2 (E k)]
      _ = Q ^ 2 := by rw [Finset.prod_pow]
      _ ≤ prodVal ^ 2 := Nat.pow_le_pow_left hQ_le 2
      _ ≤ (2 ^ (B * A₁.card)) ^ 2 := Nat.pow_le_pow_left hprod_le 2
      _ = 2 ^ (2 * B * A₁.card) := by rw [← Nat.pow_mul]; congr 1; ring
  have hexp_le : ∑ k ∈ Finset.range K, 16 ^ k * m * E k ≤ 2 * B * A₁.card :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
  have hterm_lb : ∀ k ∈ Finset.range K, A₁.card ^ 2 ≤ 128 * m * (16 ^ k * m * E k) := by
    intro k hk
    have hEk : 1 ≤ E k := hE_pos k hk
    have hrem : A₁.card ^ 2 % D k < D k := Nat.mod_lt _ (hD_pos k)
    have hdiv : D k * E k + A₁.card ^ 2 % D k = A₁.card ^ 2 := Nat.div_add_mod (A₁.card ^ 2) (D k)
    have hDk_le : D k ≤ D k * E k := by
      calc D k = D k * 1 := (Nat.mul_one _).symm
        _ ≤ D k * E k := Nat.mul_le_mul_left (D k) hEk
    have h2DE : A₁.card ^ 2 ≤ 2 * (D k * E k) := by omega
    calc A₁.card ^ 2 ≤ 2 * (D k * E k) := h2DE
      _ = 128 * m * (16 ^ k * m * E k) := by dsimp only [D]; ring
  have hsum_lb : K * A₁.card ^ 2 ≤ (256 * m * B) * A₁.card := by
    calc K * A₁.card ^ 2 = ∑ _k ∈ Finset.range K, A₁.card ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K, 128 * m * (16 ^ k * m * E k) :=
          Finset.sum_le_sum hterm_lb
      _ = 128 * m * (∑ k ∈ Finset.range K, 16 ^ k * m * E k) := by
          rw [Finset.mul_sum]
      _ ≤ 128 * m * (2 * B * A₁.card) := Nat.mul_le_mul_left (128 * m) hexp_le
      _ = (256 * m * B) * A₁.card := by ring
  have hfinal : K * A₁.card ≤ 256 * m * B := by
    apply Nat.le_of_mul_le_mul_right _ hA₁_pos
    calc K * A₁.card * A₁.card = K * A₁.card ^ 2 := by ring
      _ ≤ (256 * m * B) * A₁.card := hsum_lb
  omega

lemma c18_log32_mul_pow16_le (L : ℕ) (hL : 1 ≤ L) :
    Nat.log 32 L * 16 ^ (Nat.log 32 L) ≤ L := by
  set K := Nat.log 32 L
  have hK2 : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
  calc K * 16 ^ K ≤ 2 ^ K * 16 ^ K := Nat.mul_le_mul_right (16 ^ K) hK2
    _ = (2 * 16) ^ K := (Nat.mul_pow 2 16 K).symm
    _ = 32 ^ K := by norm_num
    _ ≤ L := Nat.pow_log_le_self 32 (by omega)

lemma c19_cramer_sum_bound (m d s : ℕ) (hm : 4 ≤ m) (hd : d < m) (hs : s ≤ d)
    (v : Fin s → Fin d → ℤ) (hv : ∀ j i, (v j i).natAbs ≤ d.factorial * m ^ d)
    (c : Fin d → ℤ) (hc : ∀ i, (c i).natAbs ≤ 1) (S : Finset (Fin s)) :
    (∑ j ∈ S, ∑ i : Fin d, c i * v j i).natAbs ≤ 2 ^ (8 * m * (Nat.log 2 m + 1)) := by
  have hS_card : S.card ≤ m := by
    have h1 : S.card ≤ Fintype.card (Fin s) := Finset.card_le_univ S
    rw [Fintype.card_fin] at h1
    omega
  have hinner : ∀ j ∈ S, (∑ i : Fin d, c i * v j i).natAbs ≤ d * (d.factorial * m ^ d) := by
    intro j _
    calc (∑ i : Fin d, c i * v j i).natAbs
        ≤ ∑ i : Fin d, (c i * v j i).natAbs := c10_natAbs_sum_le Finset.univ _
      _ ≤ ∑ _i : Fin d, (d.factorial * m ^ d) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [Int.natAbs_mul]
          calc (c i).natAbs * (v j i).natAbs
              ≤ 1 * (d.factorial * m ^ d) := Nat.mul_le_mul (hc i) (hv j i)
            _ = d.factorial * m ^ d := Nat.one_mul _
      _ = d * (d.factorial * m ^ d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfac : d.factorial ≤ m ^ d := c7_factorial_le_pow d m (Nat.le_of_lt hd)
  have hmlog : m ≤ 2 ^ (Nat.log 2 m + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) m)
  calc (∑ j ∈ S, ∑ i : Fin d, c i * v j i).natAbs
      ≤ ∑ j ∈ S, (∑ i : Fin d, c i * v j i).natAbs := c10_natAbs_sum_le S _
    _ ≤ ∑ _j ∈ S, (d * (d.factorial * m ^ d)) := Finset.sum_le_sum hinner
    _ = S.card * (d * (d.factorial * m ^ d)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ m * (m * (m ^ d * m ^ d)) := by
        refine Nat.mul_le_mul hS_card ?_
        refine Nat.mul_le_mul (Nat.le_of_lt hd) ?_
        exact Nat.mul_le_mul hfac (le_refl _)
    _ = m ^ (2 * d + 2) := by ring
    _ ≤ m ^ (8 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2 ^ (Nat.log 2 m + 1)) ^ (8 * m) := Nat.pow_le_pow_left hmlog (8 * m)
    _ = 2 ^ (8 * m * (Nat.log 2 m + 1)) := by rw [← pow_mul, mul_comm]

lemma c19_korsky_log_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      let f := Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      let m := Nat.floor (f / 2048)
      2 ^ 32 ≤ m ∧
      ((Nat.log 2 m : ℝ) + 1 ≤ 3 * Real.log (n : ℝ)) ∧
      (Real.log (Real.log (n : ℝ)) ≤ 16 * (Nat.log 32 (Nat.log 2 m) : ℝ)) ∧
      (f ≤ 4096 * (m : ℝ)) := by
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.exp_one_gt_d9])
    calc Real.log (2 : ℝ) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
    have h4 : Real.exp 1 ≤ (4 : ℝ) := le_of_lt (by linarith [Real.exp_one_lt_d9])
    have h1 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (4 : ℝ) := Real.log_le_log (Real.exp_pos 1) h4
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have h_ll : ∀ᶠ n : ℕ in Filter.atTop, (100 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (Filter.eventually_ge_atTop (100 : ℝ))
  have h_l : ∀ᶠ n : ℕ in Filter.atTop, (100 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (100 : ℝ))
  have h_y : ∀ᶠ n : ℕ in Filter.atTop, (2 ^ 40 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (2 ^ 40 : ℝ))
  have h_lpow : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo] with n hn
    have hnonneg : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hnonneg] at hn
    exact le_trans (le_abs_self _) hn
  filter_upwards [h_ll, h_l, h_y, h_lpow, Filter.eventually_ge_atTop 2] with n hll hl hy hlpow hn2
  dsimp only
  set f := Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) with hf_def
  set m := Nat.floor (f / 2048) with hm_def
  set y := (n : ℝ) ^ (1 / 4 : ℝ) with hy_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hl_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hy_pos : (0 : ℝ) < y := by positivity
  have hy4 : y ^ 4 = (n : ℝ) := by
    rw [hy_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have h_y_le : y ≤ f / 2048 := by
    have hsq : (2048 * y) ^ 2 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hl_pos]
      have h1 : (2048 * y) ^ 2 * Real.log (n : ℝ) ≤ (2048 ^ 2) * y ^ 3 := by
        have : (2048 * y) ^ 2 * Real.log (n : ℝ) ≤ (2048 * y) ^ 2 * y :=
          mul_le_mul_of_nonneg_left hlpow (sq_nonneg _)
        linarith
      have h2 : (2048 ^ 2 : ℝ) * y ^ 3 ≤ y ^ 4 := by
        have h2048 : (2048 ^ 2 : ℝ) ≤ y := by linarith [hy]
        have : (2048 ^ 2 : ℝ) * y ^ 3 ≤ y * y ^ 3 :=
          mul_le_mul_of_nonneg_right h2048 (by positivity)
        linarith
      have h3 : (n : ℝ) ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith
      linarith
    have h2048y : 2048 * y ≤ f := by
      rw [hf_def]
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  have hm_ge : 2 ^ 32 ≤ m := by
    rw [hm_def]
    refine Nat.le_floor ?_
    push_cast
    linarith
  have hm_pos : 0 < m := by omega
  have hf_le_4096m : f ≤ 4096 * (m : ℝ) := by
    have hlt : f / 2048 < (m : ℝ) + 1 := Nat.lt_floor_add_one (f / 2048)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    linarith
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    have hll_le_l : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hl_pos]
    have hfrac : Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 :=
      (div_le_one hl_pos).2 hll_le_l
    have hsq_n : (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ (n : ℝ) := by
        rw [mul_div_assoc]
        nlinarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      nlinarith
    have hf_le_n : f ≤ (n : ℝ) := by
      rw [hf_def]
      exact Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg n, hsq_n⟩
    have hm_le_f : (m : ℝ) ≤ f / 2048 := Nat.floor_le (by linarith)
    linarith
  have hlog2m_upper : (Nat.log 2 m : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by
    have hpow_nat : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hpow_r : (2 : ℝ) ^ Nat.log 2 m ≤ (n : ℝ) := by
      have h1 : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpow_nat
      push_cast at h1
      linarith
    have hlog_ineq : (Nat.log 2 m : ℝ) * Real.log (2 : ℝ) ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m) hpow_r
      rwa [Real.log_pow] at h
    nlinarith
  have hll_le_16K : Real.log (Real.log (n : ℝ)) ≤ 16 * (Nat.log 32 (Nat.log 2 m) : ℝ) := by
    set L := Nat.log 2 m with hL_def
    set K := Nat.log 32 L with hK_def
    have hL_ge_32 : 32 ≤ L := by
      rw [hL_def]
      exact Nat.le_log_of_pow_le (by omega) hm_ge
    have hK_ge_1 : 1 ≤ K := by
      rw [hK_def]
      exact Nat.le_log_of_pow_le (by omega) (by omega)
    have hm_ge_y2 : y / 2 ≤ (m : ℝ) := by
      have hlt : f / 2048 < (m : ℝ) + 1 := Nat.lt_floor_add_one (f / 2048)
      linarith
    have hm_lt_pow : (m : ℝ) < (2 : ℝ) ^ (L + 1) := by
      have hnat : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) m
      exact_mod_cast hnat
    have hlogy2 : Real.log (y / 2) ≤ ((L : ℝ) + 1) * Real.log (2 : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < y / 2) (le_trans hm_ge_y2 (le_of_lt hm_lt_pow))
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hlogy : Real.log y = (1 / 4 : ℝ) * Real.log (n : ℝ) := by
      rw [hy_def, Real.log_rpow hn_pos]
    have hlogy_div : Real.log (y / 2) = (1 / 4 : ℝ) * Real.log (n : ℝ) - Real.log (2 : ℝ) := by
      rw [Real.log_div (ne_of_gt hy_pos) (by norm_num), hlogy]
    have hL_lower : (1 / 8 : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ) := by
      have hL1 : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
      have : ((L : ℝ) + 1) * Real.log (2 : ℝ) ≤ (L : ℝ) + 1 := by nlinarith
      linarith
    have hL_lt_32 : (L : ℝ) < (32 : ℝ) ^ (K + 1) := by
      have hnat : L < 32 ^ (K + 1) := Nat.lt_pow_succ_log_self (by omega) L
      exact_mod_cast hnat
    have hlogL_upper : Real.log (L : ℝ) ≤ 10 * (K : ℝ) := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by
        have : 0 < L := by omega
        exact_mod_cast this
      have h := Real.log_le_log hL_pos (le_of_lt hL_lt_32)
      rw [Real.log_pow] at h
      push_cast at h
      have hlog32 : Real.log (32 : ℝ) = 5 * Real.log (2 : ℝ) := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_1
      nlinarith
    have hlogL_lower : Real.log (Real.log (n : ℝ)) - 3 ≤ Real.log (L : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 8 : ℝ) * Real.log (n : ℝ)) hL_lower
      have hsplit : Real.log ((1 / 8 : ℝ) * Real.log (n : ℝ)) =
          Real.log (Real.log (n : ℝ)) - 3 * Real.log (2 : ℝ) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hl_pos), one_div, Real.log_inv,
          show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        push_cast
        ring
      linarith
    linarith
  exact ⟨hm_ge, hlog2m_upper, hll_le_16K, hf_le_4096m⟩

lemma _t0 : True := by
  have h := @c6_cramer_orth_basis
  trace_state
  trivial

lemma _t1 : True := by
  have h := @c7_le_subsetSumThreshold
  trace_state
  trivial

lemma _t2 : True := by
  have h := @c13_extract_int_row_basis
  trace_state
  trivial

lemma _t3 : True := by
  have h := @c13_dot_zero_of_mem_row_span
  trace_state
  trivial

lemma _t4 : True := by
  have h := @c17_exists_single_hom_many_nonzero
  trace_state
  trivial

lemma _t5 : True := by
  have h := @c18_separating_of_single_hom_multishell
  trace_state
  trivial

lemma _t6 : True := by
  have h := @c18_log32_mul_pow16_le
  trace_state
  trivial

lemma _t7 : True := by
  have h := @c19_cramer_sum_bound
  trace_state
  trivial

lemma _t8 : True := by
  have h := @c19_korsky_log_bounds
  trace_state
  trivial

lemma _check_def (n m : ℕ) : Erdos789.IsSubsetSumSeparatingCard n m → True := by
  intro h
  unfold Erdos789.IsSubsetSumSeparatingCard at h
  trace_state
  trivial

lemma c21_nonzero_minor_of_li {r d : ℕ} (M : Matrix (Fin r) (Fin d) ℤ)
    (hli : LinearIndependent ℚ (fun i : Fin r => fun j : Fin d => (M i j : ℚ))) :
    ∃ ι : Fin r ↪ Fin d, (M.submatrix id ι).det ≠ 0 := by
  let Mq : Matrix (Fin r) (Fin d) ℚ := M.map (Int.castRingHom ℚ)
  have hcol_span : Submodule.span ℚ (Set.range (fun j : Fin d => fun i : Fin r => Mq i j)) = ⊤ := by
    have hinj : Function.Injective Mq.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hsum : ∑ i : Fin r, v i • (fun j : Fin d => (M i j : ℚ)) = 0 := by
        ext j
        have hj := congr_fun hv j
        simpa only [Mq, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul,
          dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, Pi.zero_apply] using hj
      have hv0 := Fintype.linearIndependent_iff.mp hli v hsum
      ext i
      exact hv0 i
    have hrkT : Mq.transpose.rank = r := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have hrk : Mq.rank = r := by
      rw [← Matrix.rank_transpose, hrkT]
    have hrange : LinearMap.range Mq.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      exact hrk
    rw [Matrix.range_mulVecLin] at hrange
    exact hrange
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℚ (Set.range (fun j : Fin d => fun i : Fin r => Mq i j))
  rw [hcol_span] at hs_span
  let b : Module.Basis s ℚ (Fin r → ℚ) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact hs_span.ge)
  have : Fintype s := Set.Finite.fintype (Set.Finite.subset (Set.finite_range _) hs_sub)
  have hcard : Fintype.card s = r := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose : ∀ i : Fin r, ∃ j : Fin d, (fun k : Fin r => Mq k j) = (e i : Fin r → ℚ) := fun i =>
    hs_sub (e i).property
  let f : Fin r → Fin d := fun i => Classical.choose (hchoose i)
  have hf_eq : ∀ i : Fin r, (fun k : Fin r => Mq k (f i)) = (e i : Fin r → ℚ) := fun i =>
    Classical.choose_spec (hchoose i)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    apply e.injective
    apply Subtype.ext
    rw [← hf_eq i₁, ← hf_eq i₂, h]
  let ι : Fin r ↪ Fin d := ⟨f, hf_inj⟩
  refine ⟨ι, ?_⟩
  intro hdet0
  have hqdet0 : (Mq.submatrix id ι).det = 0 := by
    have hmap : Mq.submatrix id ι = (M.submatrix id ι).map (Int.castRingHom ℚ) := by
      ext i j; rfl
    rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hqdet0
  have hli_f : LinearIndependent ℚ (fun j : Fin r => fun i : Fin r => Mq i (ι j)) := by
    have h1 : (fun j : Fin r => fun i : Fin r => Mq i (ι j)) = (fun j : Fin r => (e j : Fin r → ℚ)) := by
      ext j i
      exact congr_fun (hf_eq j) i
    rw [h1]
    exact hs_li.comp e e.injective
  have hsum : ∑ j : Fin r, v j • (fun i : Fin r => Mq i (ι j)) = 0 := by
    ext i
    have hi := congr_fun hv_mul i
    simpa only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, mul_comm] using hi
  have hv0 := Fintype.linearIndependent_iff.mp hli_f v hsum
  apply hv_ne
  ext j
  exact hv0 j

lemma c22_cramer_hom_on_sign_repr (m d r s : ℕ) (A : Finset ℤ) (eD : Fin d → ℤ)
    (c : ℤ → Fin d → ℤ) (hc_abs : ∀ a ∈ A, ∀ i, (c a i).natAbs ≤ 1)
    (hc_sum : ∀ a ∈ A, ∑ i, c a i * eD i = a)
    (M : Matrix (Fin r) (Fin d) ℤ)
    (hspan : ∀ u : Fin d → ℤ, (∀ i, (u i).natAbs ≤ m) → (∑ i, u i * eD i = 0) →
      (fun i => (u i : ℚ)) ∈ Submodule.span ℚ
        (Set.range fun k : Fin r => fun i : Fin d => (M k i : ℚ)))
    (v : Fin s → Fin d → ℤ) (horth : ∀ j k, ∑ i, M k i * v j i = 0)
    (S_idx : Finset (Fin s)) :
    let φ : ℤ → ℤ := fun a => ∑ j ∈ S_idx, ∑ i, c a i * v j i
    ∀ T ⊆ A, ∀ S ⊆ A, T.card + S.card ≤ m → ∑ a ∈ T, a = ∑ b ∈ S, b →
      ∑ a ∈ T, φ a = ∑ b ∈ S, φ b := by
  intro φ T hTA S hSA hcard hsum
  let u : Fin d → ℤ := fun i => (∑ a ∈ T, c a i) - (∑ b ∈ S, c b i)
  have hu_abs : ∀ i, (u i).natAbs ≤ m := by
    intro i
    have hT : (∑ a ∈ T, c a i).natAbs ≤ T.card := by
      calc (∑ a ∈ T, c a i).natAbs
          ≤ ∑ a ∈ T, (c a i).natAbs := c10_natAbs_sum_le T (fun a => c a i)
        _ ≤ ∑ _a ∈ T, 1 := Finset.sum_le_sum (fun a ha => hc_abs a (hTA ha) i)
        _ = T.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have hS : (∑ b ∈ S, c b i).natAbs ≤ S.card := by
      calc (∑ b ∈ S, c b i).natAbs
          ≤ ∑ b ∈ S, (c b i).natAbs := c10_natAbs_sum_le S (fun b => c b i)
        _ ≤ ∑ _b ∈ S, 1 := Finset.sum_le_sum (fun b hb => hc_abs b (hSA hb) i)
        _ = S.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
    calc (u i).natAbs
        ≤ (∑ a ∈ T, c a i).natAbs + (∑ b ∈ S, c b i).natAbs := Int.natAbs_sub_le _ _
      _ ≤ T.card + S.card := Nat.add_le_add hT hS
      _ ≤ m := hcard
  have hu_zero : ∑ i, u i * eD i = 0 := by
    have h1 : ∑ i, (∑ a ∈ T, c a i) * eD i = ∑ a ∈ T, a := by
      calc ∑ i, (∑ a ∈ T, c a i) * eD i
          = ∑ i, ∑ a ∈ T, c a i * eD i := Finset.sum_congr rfl (fun i _ => Finset.sum_mul _ _ _)
        _ = ∑ a ∈ T, ∑ i, c a i * eD i := Finset.sum_comm
        _ = ∑ a ∈ T, a := Finset.sum_congr rfl (fun a ha => hc_sum a (hTA ha))
    have h2 : ∑ i, (∑ b ∈ S, c b i) * eD i = ∑ b ∈ S, b := by
      calc ∑ i, (∑ b ∈ S, c b i) * eD i
          = ∑ i, ∑ b ∈ S, c b i * eD i := Finset.sum_congr rfl (fun i _ => Finset.sum_mul _ _ _)
        _ = ∑ b ∈ S, ∑ i, c b i * eD i := Finset.sum_comm
        _ = ∑ b ∈ S, b := Finset.sum_congr rfl (fun b hb => hc_sum b (hSA hb))
    have h3 : ∑ i, u i * eD i =
        (∑ i, (∑ a ∈ T, c a i) * eD i) - (∑ i, (∑ b ∈ S, c b i) * eD i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [u]
      ring
    rw [h3, h1, h2, hsum, sub_self]
  have hu_span := hspan u hu_abs hu_zero
  have hsub : ∑ a ∈ T, φ a - ∑ b ∈ S, φ b = 0 := by
    have hTφ : ∑ a ∈ T, φ a = ∑ j ∈ S_idx, ∑ i, (∑ a ∈ T, c a i) * v j i := by
      calc ∑ a ∈ T, ∑ j ∈ S_idx, ∑ i, c a i * v j i
          = ∑ j ∈ S_idx, ∑ a ∈ T, ∑ i, c a i * v j i := Finset.sum_comm
        _ = ∑ j ∈ S_idx, ∑ i, ∑ a ∈ T, c a i * v j i :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ j ∈ S_idx, ∑ i, (∑ a ∈ T, c a i) * v j i :=
            Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm))
    have hSφ : ∑ b ∈ S, φ b = ∑ j ∈ S_idx, ∑ i, (∑ b ∈ S, c b i) * v j i := by
      calc ∑ b ∈ S, ∑ j ∈ S_idx, ∑ i, c b i * v j i
          = ∑ j ∈ S_idx, ∑ b ∈ S, ∑ i, c b i * v j i := Finset.sum_comm
        _ = ∑ j ∈ S_idx, ∑ i, ∑ b ∈ S, c b i * v j i :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ j ∈ S_idx, ∑ i, (∑ b ∈ S, c b i) * v j i :=
            Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm))
    rw [hTφ, hSφ, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [← Finset.sum_sub_distrib]
    have hrew : ∑ i, ((∑ a ∈ T, c a i) * v j i - (∑ b ∈ S, c b i) * v j i) = ∑ i, u i * v j i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [u]
      ring
    rw [hrew]
    exact c13_dot_zero_of_mem_row_span M (v j) u (horth j) hu_span
  exact sub_eq_zero.mp hsub

lemma c22_cramer_single_hom_of_small_diss (m d : ℕ) (hm : 4 ≤ m) (hd : d < m)
    (A : Finset ℤ) (eD : Fin d → ℤ)
    (hrepr : ∀ a ∈ A, ∃ f : Fin d → ℤ, (∀ i, (f i).natAbs ≤ 1) ∧ ∑ i, f i * eD i = a) :
    ∃ (A₁ : Finset ℤ) (φ : ℤ → ℤ), A₁ ⊆ A ∧ A.card - 1 ≤ 2 * A₁.card ∧
      (∀ a ∈ A₁, φ a ≠ 0) ∧ (∀ a ∈ A₁, (φ a).natAbs ≤ 2 ^ (8 * m * (Nat.log 2 m + 1))) ∧
      (∀ T ⊆ A₁, ∀ S ⊆ A₁, T.card + S.card ≤ m → ∑ a ∈ T, a = ∑ b ∈ S, b →
        ∑ a ∈ T, φ a = ∑ b ∈ S, φ b) := by
  classical
  let A₀ : Finset ℤ := A.erase 0
  have hA₀_card : A.card - 1 ≤ A₀.card := Finset.pred_card_le_card_erase
  by_cases hA₀ : A₀ = ∅
  · refine ⟨∅, fun _ => 0, Finset.empty_subset A, ?_, ?_, ?_, ?_⟩
    · rw [hA₀, Finset.card_empty] at hA₀_card
      omega
    · intro a ha; exact (Finset.notMem_empty a ha).elim
    · intro a ha; exact (Finset.notMem_empty a ha).elim
    · intro T hT S hS _ _
      rw [Finset.subset_empty.mp hT, Finset.subset_empty.mp hS]
  · let c : ℤ → Fin d → ℤ := fun a =>
      if ha : a ∈ A then Classical.choose (hrepr a ha) else fun _ => 0
    have hc_abs : ∀ a ∈ A, ∀ i, (c a i).natAbs ≤ 1 := by
      intro a ha
      dsimp only [c]
      simp only [ha, ↓reduceDIte]
      exact (Classical.choose_spec (hrepr a ha)).1
    have hc_sum : ∀ a ∈ A, ∑ i, c a i * eD i = a := by
      intro a ha
      dsimp only [c]
      simp only [ha, ↓reduceDIte]
      exact (Classical.choose_spec (hrepr a ha)).2
    let Rel : Finset (Fin d → ℤ) :=
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun u => ∑ i, u i * eD i = 0)
    have hmem_Rel : ∀ u : Fin d → ℤ, u ∈ Rel ↔ (∀ i, (u i).natAbs ≤ m) ∧ ∑ i, u i * eD i = 0 := by
      intro u
      simp only [Rel, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨fun i => by have := h1 i; omega, h2⟩
      · intro ⟨h1, h2⟩
        exact ⟨fun i => by have := h1 i; omega, h2⟩
    obtain ⟨r, M, hrd, hM_mem, hli, hspan_Rel⟩ := c13_extract_int_row_basis Rel
    have hM_abs : ∀ k i, (M k i).natAbs ≤ m := fun k => ((hmem_Rel (M k)).mp (hM_mem k)).1
    have hM_zero : ∀ k, ∑ i, M k i * eD i = 0 := fun k => ((hmem_Rel (M k)).mp (hM_mem k)).2
    obtain ⟨ι, hdet⟩ := c21_nonzero_minor_of_li M hli
    obtain ⟨w, hw_orth, hw_abs, hw_repr⟩ := c6_cramer_orth_basis r d m M hM_abs ι hdet
    let s : ℕ := Fintype.card {q : Fin d // q ∉ Set.range ι}
    let eqv : Fin s ≃ {q : Fin d // q ∉ Set.range ι} := (Fintype.equivFin _).symm
    have hs : s ≤ d := by
      calc s = Fintype.card {q : Fin d // q ∉ Set.range ι} := rfl
        _ ≤ Fintype.card (Fin d) := Fintype.card_subtype_le _
        _ = d := Fintype.card_fin d
    let v : Fin s → Fin d → ℤ := fun j => w (eqv j)
    have hv_orth : ∀ j k, ∑ i, M k i * v j i = 0 := fun j k => hw_orth (eqv j) k
    have hv_abs : ∀ j i, (v j i).natAbs ≤ d.factorial * m ^ d := by
      intro j i
      calc (v j i).natAbs ≤ r.factorial * m ^ r := hw_abs (eqv j) i
        _ ≤ d.factorial * m ^ d :=
            Nat.mul_le_mul (Nat.factorial_le hrd) (Nat.pow_le_pow_right (by omega) hrd)
    obtain ⟨Δ, hΔ, heD⟩ := hw_repr eD hM_zero
    let Φ : Fin s → ℤ → ℤ := fun j a => ∑ i, c a i * v j i
    have hgood : ∀ a ∈ A₀, ∃ j : Fin s, Φ j a ≠ 0 := by
      intro a ha₀
      have haA : a ∈ A := Finset.mem_of_mem_erase ha₀
      have ha_ne : a ≠ 0 := Finset.ne_of_mem_erase ha₀
      by_contra hnone
      push Not at hnone
      have hmul0 : Δ * a = 0 := by
        calc Δ * a = Δ * ∑ i, c a i * eD i := by rw [hc_sum a haA]
          _ = ∑ i, c a i * (Δ * eD i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
          _ = ∑ i, c a i * ∑ j : Fin s, eD (eqv j).1 * v j i := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [heD i, ← Equiv.sum_comp eqv]
          _ = ∑ i, ∑ j : Fin s, eD (eqv j).1 * (c a i * v j i) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = ∑ j : Fin s, ∑ i, eD (eqv j).1 * (c a i * v j i) := Finset.sum_comm
          _ = ∑ j : Fin s, eD (eqv j).1 * Φ j a := by
              refine Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)
          _ = 0 := Finset.sum_eq_zero (fun j _ => by rw [hnone j, mul_zero])
      exact mul_ne_zero hΔ ha_ne hmul0
    obtain ⟨S_idx, hS_card⟩ := c17_exists_single_hom_many_nonzero A₀ Φ hgood
    let φ : ℤ → ℤ := fun a => ∑ j ∈ S_idx, Φ j a
    let A₁ : Finset ℤ := A₀.filter (fun a => φ a ≠ 0)
    have hA₁A : A₁ ⊆ A := (Finset.filter_subset _ A₀).trans (Finset.erase_subset 0 A)
    refine ⟨A₁, φ, hA₁A, le_trans hA₀_card hS_card, ?_, ?_, ?_⟩
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro a ha
      exact c19_cramer_sum_bound m d s hm hd hs v hv_abs (c a) (hc_abs a (hA₁A ha)) S_idx
    · intro T hT S hS hcard hsum
      have hspan : ∀ u : Fin d → ℤ, (∀ i, (u i).natAbs ≤ m) → (∑ i, u i * eD i = 0) →
          (fun i => (u i : ℚ)) ∈ Submodule.span ℚ
            (Set.range fun k : Fin r => fun i : Fin d => (M k i : ℚ)) :=
        fun u hu1 hu2 => hspan_Rel u ((hmem_Rel u).mpr ⟨hu1, hu2⟩)
      exact c22_cramer_hom_on_sign_repr m d r s A eD c hc_abs hc_sum M hspan v hv_orth S_idx
        T (hT.trans hA₁A) S (hS.trans hA₁A) hcard hsum

lemma c22_korsky_sqrt_loglog_lower (m n : ℕ) (hm : 2 ^ 32 ≤ m)
    (hn : 8192 * m ^ 2 * (Nat.log 2 m + 1) + 1 ≤ Nat.log 32 (Nat.log 2 m) * (n - 1)) :
    m ≤ Erdos789.subsetSumThreshold n := by
  apply c7_le_subsetSumThreshold
  intro A hA
  obtain ⟨D, hDA, hDdiss, eD, hrepr⟩ := c2_exists_sign_repr A
  by_cases hmD : m ≤ D.card
  · obtain ⟨B, hBD, hBcard⟩ := Finset.exists_subset_card_eq hmD
    refine ⟨B, hBD.trans hDA, hBcard.ge, ?_⟩
    intro T hTB S hSB hSne hTne hsum
    exact c2_dissociated_separating D hDdiss T (hTB.trans hBD) S (hSB.trans hBD) hSne hTne hsum
  · have hd : D.card < m := Nat.lt_of_not_ge hmD
    obtain ⟨A₁, φ, hA₁A, hA₁card, hφ_nz, hφ_bound, hφ_hom⟩ :=
      c22_cramer_single_hom_of_small_diss m D.card (by omega) hd A (fun i => (eD i : ℤ)) hrepr
    let L : ℕ := Nat.log 2 m
    let K : ℕ := Nat.log 32 L
    let B : ℕ := 8 * m * (L + 1)
    let N : ℕ := m ^ 2 * (L + 1)
    have hL32 : 32 ≤ L := Nat.le_log_of_pow_le (by norm_num) hm
    have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by omega : 32 ^ 1 ≤ L)
    have hKA₁ : 8192 * N + 1 ≤ 2 * (K * A₁.card) := by
      calc 8192 * N + 1
          = 8192 * m ^ 2 * (L + 1) + 1 := by dsimp only [N]; ring
        _ ≤ K * (n - 1) := hn
        _ = K * (A.card - 1) := by rw [hA]
        _ ≤ K * (2 * A₁.card) := Nat.mul_le_mul_left K hA₁card
        _ = 2 * (K * A₁.card) := by ring
    have hbeat : 256 * m * B < K * A₁.card := by
      have hBeq : 256 * m * B = 2048 * N := by
        dsimp only [B, N]; ring
      rw [hBeq]
      omega
    have hcap : 4 * 16 ^ K * m ^ 2 ≤ A₁.card := by
      have hcap2 : 2 * K * (4 * 16 ^ K * m ^ 2) ≤ 2 * K * A₁.card := by
        calc 2 * K * (4 * 16 ^ K * m ^ 2)
            = 8 * m ^ 2 * (K * 16 ^ K) := by ring
          _ ≤ 8 * m ^ 2 * L := Nat.mul_le_mul_left _ (c18_log32_mul_pow16_le L (by omega))
          _ ≤ 8 * m ^ 2 * (L + 1) := Nat.mul_le_mul_left _ (Nat.le_succ L)
          _ = 8 * N := by dsimp only [N]; ring
          _ ≤ 8192 * N + 1 := by omega
          _ ≤ 2 * (K * A₁.card) := hKA₁
          _ = 2 * K * A₁.card := by ring
      exact Nat.le_of_mul_le_mul_left hcap2 (Nat.mul_pos (by norm_num) hK1)
    obtain ⟨B_set, hBA₁, hBcard, hBsep⟩ :=
      c18_separating_of_single_hom_multishell m K B (by omega) hK1 A₁ φ hφ_nz hφ_bound
        (fun T hT S hS _ hcard hsum => hφ_hom T hT S hS hcard hsum) hcap hbeat
    refine ⟨B_set, hBA₁.trans hA₁A, hBcard.ge, ?_⟩
    intro T hT S hS hSne hTne hsum
    exact hBsep T hT S hS hTne hSne hsum

lemma c22_beats_sqrt_div_log :
    (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      =O[Filter.atTop] fun n : ℕ => (Erdos789.subsetSumThreshold n : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4096, ?_⟩
  have hlog_gt1 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  have hcomb := (c19_korsky_log_bounds.and hlog_gt1).and (Filter.eventually_ge_atTop 2)
  refine hcomb.mono ?_
  intro n ⟨⟨hkorsky, hlog1⟩, hn2⟩
  dsimp only at hkorsky
  set f : ℝ := Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
  set m : ℕ := ⌊f / 2048⌋₊
  rcases hkorsky with ⟨hm, hL_real, hK_real, hf_le⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlog1
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
  have hrad_nonneg : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hloglog_pos)) (le_of_lt hlog_pos)
  have hf_nonneg : 0 ≤ f := Real.sqrt_nonneg _
  have hm_le : (m : ℝ) ≤ f / 2048 := Nat.floor_le (div_nonneg hf_nonneg (by norm_num))
  have h2048m : 2048 * (m : ℝ) ≤ f := by linarith
  have hsq : (2048 * (m : ℝ)) ^ 2 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    calc (2048 * (m : ℝ)) ^ 2 ≤ f ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2048m 2
      _ = (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := Real.sq_sqrt hrad_nonneg
  have hmul : 4194304 * (m : ℝ) ^ 2 * Real.log (n : ℝ) ≤
      (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have h1 := (le_div_iff₀ hlog_pos).mp hsq
    linarith
  have hn_cast : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n - 1) := by omega
    exact_mod_cast hnat
  have hchain : 4194304 * (m : ℝ) ^ 2 * ((Nat.log 2 m : ℝ) + 1) ≤
      96 * ((Nat.log 32 (Nat.log 2 m) * (n - 1) : ℕ) : ℝ) := by
    have h1 : 4194304 * (m : ℝ) ^ 2 * ((Nat.log 2 m : ℝ) + 1) ≤
        3 * (4194304 * (m : ℝ) ^ 2 * Real.log (n : ℝ)) := by
      have hm2_nn : 0 ≤ 4194304 * (m : ℝ) ^ 2 := by positivity
      calc 4194304 * (m : ℝ) ^ 2 * ((Nat.log 2 m : ℝ) + 1)
          ≤ 4194304 * (m : ℝ) ^ 2 * (3 * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hL_real hm2_nn
        _ = 3 * (4194304 * (m : ℝ) ^ 2 * Real.log (n : ℝ)) := by ring
    have h2 : (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        32 * ((Nat.log 32 (Nat.log 2 m) * (n - 1) : ℕ) : ℝ) := by
      calc (n : ℝ) * Real.log (Real.log (n : ℝ))
          ≤ (n : ℝ) * (16 * (Nat.log 32 (Nat.log 2 m) : ℝ)) :=
            mul_le_mul_of_nonneg_left hK_real (Nat.cast_nonneg n)
        _ ≤ (2 * ((n - 1 : ℕ) : ℝ)) * (16 * (Nat.log 32 (Nat.log 2 m) : ℝ)) :=
            mul_le_mul_of_nonneg_right hn_cast (by positivity)
        _ = 32 * ((Nat.log 32 (Nat.log 2 m) * (n - 1) : ℕ) : ℝ) := by
            push_cast; ring
    linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * ((Nat.log 2 m : ℝ) + 1) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hL1 : (1 : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 m)]
    nlinarith
  have hn_ineq_real : ((8192 * m ^ 2 * (Nat.log 2 m + 1) + 1 : ℕ) : ℝ) ≤
      ((Nat.log 32 (Nat.log 2 m) * (n - 1) : ℕ) : ℝ) := by
    push_cast at hchain ⊢
    linarith
  have hn_ineq : 8192 * m ^ 2 * (Nat.log 2 m + 1) + 1 ≤ Nat.log 32 (Nat.log 2 m) * (n - 1) := by
    exact_mod_cast hn_ineq_real
  have hthresh : m ≤ Erdos789.subsetSumThreshold n :=
    c22_korsky_sqrt_loglog_lower m n hm hn_ineq
  have hthresh_real : (m : ℝ) ≤ (Erdos789.subsetSumThreshold n : ℝ) := by exact_mod_cast hthresh
  rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

lemma c22_toy_b1_nonmodular_interval_separating (m : ℕ) (L R : ℤ) (B : Finset ℤ)
    (hBcard : B.card ≤ m) (hL : 0 < L) (hLR : L ≤ R)
    (hgap : ((m - 1 : ℕ) : ℤ) * (R - L) < L)
    (hmem : ∀ x ∈ B, L ≤ x ∧ x ≤ R) :
    ∀ T ⊆ B, ∀ S ⊆ B, T.Nonempty → S.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  have hlt : ∀ U ⊆ B, ∀ V ⊆ B, U.card < V.card → ∑ a ∈ U, a < ∑ b ∈ V, b := by
    intro U hUB V hVB hUV
    have hVle : V.card ≤ m := le_trans (Finset.card_le_card hVB) hBcard
    have hU_le : ∑ a ∈ U, a ≤ (U.card : ℤ) * R := by
      calc ∑ a ∈ U, a ≤ ∑ _a ∈ U, R := Finset.sum_le_sum (fun a ha => (hmem a (hUB ha)).2)
        _ = (U.card : ℤ) * R := by rw [Finset.sum_const, nsmul_eq_mul]
    have hV_ge : (V.card : ℤ) * L ≤ ∑ b ∈ V, b := by
      calc (V.card : ℤ) * L = ∑ _b ∈ V, L := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ V, b := Finset.sum_le_sum (fun b hb => (hmem b (hVB hb)).1)
    have hU1 : (U.card : ℤ) + 1 ≤ (V.card : ℤ) := by omega
    have hUm : (U.card : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by omega
    have hstep1 : (U.card : ℤ) * (R - L) ≤ ((m - 1 : ℕ) : ℤ) * (R - L) :=
      mul_le_mul_of_nonneg_right hUm (sub_nonneg.mpr hLR)
    have hstep2 : ((U.card : ℤ) + 1) * L ≤ (V.card : ℤ) * L :=
      mul_le_mul_of_nonneg_right hU1 (le_of_lt hL)
    linarith
  intro T hTB S hSB _hTne _hSne hsum
  rcases lt_trichotomy T.card S.card with h1 | h2 | h3
  · exact absurd hsum (ne_of_lt (hlt T hTB S hSB h1))
  · exact h2
  · exact absurd hsum.symm (ne_of_lt (hlt S hSB T hTB h3))

lemma c22_toy_b1_nonmodular_dyadic_band (m : ℕ) (X : ℤ) (hm : 1 ≤ m) (hX : 1 ≤ X)
    (A : Finset ℤ) (hband : ∀ a ∈ A, X ≤ a ∧ a < 2 * X) (hcard : m ^ 2 ≤ A.card) :
    ∃ B ⊆ A, B.card = m ∧ ∀ T ⊆ B, ∀ S ⊆ B, T.Nonempty → S.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  let X₀ : ℕ := X.toNat
  have hX₀_cast : (X₀ : ℤ) = X := Int.toNat_of_nonneg (by omega)
  have hX₀_pos : 0 < X₀ := by omega
  let bucket : ℤ → ℕ := fun a => ((a - X).toNat * m) / X₀
  have hmaps : ∀ a ∈ A, bucket a ∈ Finset.range m := by
    intro a ha
    rw [Finset.mem_range]
    have hax := hband a ha
    have hsub_lt : (a - X).toNat < X₀ := by omega
    have hmul_lt : (a - X).toNat * m < m * X₀ := by
      calc (a - X).toNat * m < X₀ * m := Nat.mul_lt_mul_of_pos_right hsub_lt (by omega)
        _ = m * X₀ := Nat.mul_comm X₀ m
    exact (Nat.div_lt_iff_lt_mul hX₀_pos).mpr hmul_lt
  have hpig : (Finset.range m).card * (m - 1) < A.card := by
    rw [Finset.card_range]
    have h1 : m * (m - 1) < m * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : m * m = m ^ 2 := by ring
    omega
  obtain ⟨j, hj_mem, hj_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hpig
  have hm_le : m ≤ (A.filter (fun a => bucket a = j)).card := by omega
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hm_le
  have hBA : B ⊆ A := hB_sub.trans (Finset.filter_subset _ A)
  refine ⟨B, hBA, hB_card, ?_⟩
  let f : ℤ → ℤ := fun x => (m : ℤ) * x
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hm_ne : (m : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hm_ne hxy
  let B' : Finset ℤ := B.image f
  have hB'_card : B'.card = m := by
    rw [Finset.card_image_of_injective B hf_inj, hB_card]
  let L : ℤ := ((m + j : ℕ) : ℤ) * X
  let R : ℤ := ((m + j + 1 : ℕ) : ℤ) * X - 1
  have hL : 0 < L := by
    dsimp only [L]
    have hmj : (1 : ℤ) ≤ ((m + j : ℕ) : ℤ) := by omega
    nlinarith
  have hLR : L ≤ R := by
    dsimp only [L, R]
    push_cast
    nlinarith
  have hgap : ((m - 1 : ℕ) : ℤ) * (R - L) < L := by
    have hRL : R - L = X - 1 := by
      dsimp only [L, R]
      push_cast
      ring
    rw [hRL]
    dsimp only [L]
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hm1]
    push_cast
    nlinarith
  have hB'_mem : ∀ y ∈ B', L ≤ y ∧ y ≤ R := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxB, rfl⟩
    have hxF := hB_sub hxB
    rw [Finset.mem_filter] at hxF
    have hax := hband x hxF.1
    have hbj : ((x - X).toNat * m) / X₀ = j := hxF.2
    have hlo_nat : j * X₀ ≤ (x - X).toNat * m := by
      rw [← hbj]
      exact Nat.div_mul_le_self _ _
    have hhi_nat : (x - X).toNat * m < (j + 1) * X₀ := by
      apply (Nat.div_lt_iff_lt_mul hX₀_pos).mp
      omega
    have hsub_cast : ((x - X).toNat : ℤ) = x - X := Int.toNat_of_nonneg (by omega)
    have hlo_int : (j : ℤ) * X ≤ (x - X) * (m : ℤ) := by
      have h := Int.ofNat_le.mpr hlo_nat
      push_cast at h
      rw [hX₀_cast, hsub_cast] at h
      exact h
    have hhi_int : (x - X) * (m : ℤ) < ((j : ℤ) + 1) * X := by
      have h := Int.ofNat_lt.mpr hhi_nat
      push_cast at h
      rw [hX₀_cast, hsub_cast] at h
      exact h
    dsimp only [f, L, R]
    push_cast
    constructor <;> linarith
  have hsep' := c22_toy_b1_nonmodular_interval_separating m L R B' (le_of_eq hB'_card) hL hLR hgap hB'_mem
  intro T hTB S hSB hTne hSne hsum
  have hTi_sub : T.image f ⊆ B' := Finset.image_subset_image hTB
  have hSi_sub : S.image f ⊆ B' := Finset.image_subset_image hSB
  have hsum' : ∑ y ∈ T.image f, y = ∑ y ∈ S.image f, y := by
    rw [Finset.sum_image (fun x _ y _ h => hf_inj h), Finset.sum_image (fun x _ y _ h => hf_inj h)]
    dsimp only [f]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
  have hcard' := hsep' (T.image f) hTi_sub (S.image f) hSi_sub (hTne.image f) (hSne.image f) hsum'
  rw [Finset.card_image_of_injective T hf_inj, Finset.card_image_of_injective S hf_inj] at hcard'
  exact hcard'

lemma c22_toy_b1_divisor_adversary_beats_primes (m X : ℕ) (hm : 1 ≤ m) (hX : 1 ≤ X)
    (A : Finset ℤ)
    (Q : ℤ) (hQ : Q = ∏ p ∈ (Finset.Ioc m (4 * m)).filter Nat.Prime, (p : ℤ))
    (hA_struct : ∀ a ∈ A, ∃ k : ℕ, X ≤ k ∧ k < 2 * X ∧ a = Q * (k : ℤ))
    (hcard : m ^ 2 ≤ A.card) :
    (∀ p ∈ (Finset.Ioc m (4 * m)).filter Nat.Prime, ∀ a ∈ A, (p : ℤ) ∣ a) ∧
    (∃ B ⊆ A, B.card = m ∧ ∀ T ⊆ B, ∀ S ⊆ B, T.Nonempty → S.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) := by
  constructor
  · intro p hp a ha
    rcases hA_struct a ha with ⟨k, _, _, rfl⟩
    rw [hQ]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ)) hp) (k : ℤ)
  · have hQ_pos : 0 < Q := by
      rw [hQ]
      exact Finset.prod_pos (fun p hp => by
        have hp' : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hp_pos : 0 < p := Nat.Prime.pos hp'
        exact_mod_cast hp_pos)
    have hQ_ge1 : 1 ≤ Q := by omega
    have hQX : 1 ≤ Q * (X : ℤ) := by
      have hX1 : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast hX
      nlinarith
    have hband : ∀ a ∈ A, Q * (X : ℤ) ≤ a ∧ a < 2 * (Q * (X : ℤ)) := by
      intro a ha
      rcases hA_struct a ha with ⟨k, hk1, hk2, rfl⟩
      have hk1' : (X : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
      have hk2' : (k : ℤ) < 2 * (X : ℤ) := by exact_mod_cast hk2
      constructor <;> nlinarith
    exact c22_toy_b1_nonmodular_dyadic_band m (Q * (X : ℤ)) hm hQX A hband hcard

def c22_OpenB1CoreProp : Prop :=
  ∃ C M₀ : ℕ, 16 ≤ M₀ ∧ 1 ≤ C ∧
    ∀ (m : ℕ), M₀ ≤ m →
      ∀ (d r : ℕ) (x : Fin d → ℤ) (σ : ℤ → Fin d → ℤ)
        (M : Matrix (Fin r) (Fin d) ℤ) (A_bad : Finset ℤ),
        d < m → r ≤ d → C * m ^ 2 ≤ A_bad.card →
        (∀ (k : Fin r) (i : Fin d), (M k i).natAbs ≤ m) →
        (∀ a ∈ A_bad, (∀ (i : Fin d), (σ a i).natAbs ≤ 1) ∧ ∑ i, σ a i * x i = a) →
        (∀ T ⊆ A_bad, ∀ S ⊆ A_bad, Disjoint T S → T.card + S.card ≤ m →
          ∑ a ∈ T, a = ∑ b ∈ S, b →
          (fun i => ((∑ a ∈ T, σ a i - ∑ b ∈ S, σ b i : ℤ) : ℚ)) ∈
            Submodule.span ℚ (Set.range fun k : Fin r => fun i : Fin d => (M k i : ℚ))) →
        (∀ (b : ℕ), r + b ≤ d → ∀ (B : Matrix (Fin b) (Fin d) ℤ),
          (∀ j : Fin b, ∃ a ∈ A_bad, B j = σ a) →
          (∃ J : Finset (Fin d), J.card = r + b ∧
            ∀ (u : Fin d → ℚ), (∀ i ∉ J, u i = 0) →
              (M.map (Int.cast : ℤ → ℚ)).mulVec u = 0 →
              (B.map (Int.cast : ℤ → ℚ)).mulVec u = 0 → u = 0) →
          b < Nat.log 2 m) →
        ∃ B ⊆ A_bad, B.card = m ∧
          ∀ T ⊆ B, ∀ S ⊆ B, T.Nonempty → S.Nonempty →
            ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

def c23_addFinset (X Y : Finset ℤ) : Finset ℤ :=
  (X ×ˢ Y).image (fun p => p.1 + p.2)

def c23_iterSum (A : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | k + 1 => c23_addFinset (c23_iterSum A k) A

lemma c23_mem_addFinset {X Y : Finset ℤ} {z : ℤ} :
    z ∈ c23_addFinset X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x + y = z := by
  simp only [c23_addFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, hxy⟩; exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩; exact ⟨x, y, ⟨hx, hy⟩, hxy⟩

lemma c23_addFinset_assoc (X Y Z : Finset ℤ) :
    c23_addFinset (c23_addFinset X Y) Z = c23_addFinset X (c23_addFinset Y Z) := by
  ext w
  simp only [c23_mem_addFinset]
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y + z, ⟨y, hy, z, hz, rfl⟩, by ring⟩
  · rintro ⟨x, hx, v, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, z, hz, by ring⟩

lemma c23_addFinset_singleton_zero (X : Finset ℤ) :
    c23_addFinset X {0} = X := by
  ext w
  simp only [c23_mem_addFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, rfl, rfl⟩; simpa using hx
  · intro hw; exact ⟨w, hw, 0, rfl, by ring⟩

lemma c23_addFinset_empty_right (X : Finset ℤ) :
    c23_addFinset X ∅ = ∅ := by
  ext w
  simp only [c23_mem_addFinset, Finset.notMem_empty, false_and, exists_false, and_false]

lemma c23_addFinset_insert_right (X C : Finset ℤ) (c : ℤ) :
    c23_addFinset X (insert c C) = c23_addFinset X C ∪ X.image (· + c) := by
  ext w
  simp only [c23_mem_addFinset, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, y, rfl | hy, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl ⟨x, hx, y, hy, rfl⟩
  · rintro (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, hx, y, Or.inr hy, rfl⟩
    · exact ⟨x, hx, c, Or.inl rfl, rfl⟩

lemma c23_addFinset_union_left (U V A : Finset ℤ) :
    c23_addFinset (U ∪ V) A = c23_addFinset U A ∪ c23_addFinset V A := by
  ext w
  simp only [c23_mem_addFinset, Finset.mem_union]
  constructor
  · rintro ⟨u, hu | hv, a, ha, rfl⟩
    · exact Or.inl ⟨u, hu, a, ha, rfl⟩
    · exact Or.inr ⟨u, hv, a, ha, rfl⟩
  · rintro (⟨u, hu, a, ha, rfl⟩ | ⟨v, hv, a, ha, rfl⟩)
    · exact ⟨u, Or.inl hu, a, ha, rfl⟩
    · exact ⟨v, Or.inr hv, a, ha, rfl⟩

lemma c23_addFinset_image_add_left (X A : Finset ℤ) (c : ℤ) :
    c23_addFinset (X.image (· + c)) A = (c23_addFinset X A).image (· + c) := by
  ext w
  simp only [c23_mem_addFinset, Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨x, hx, rfl⟩, a, ha, rfl⟩
    exact ⟨x + a, ⟨x, hx, a, ha, rfl⟩, by ring⟩
  · rintro ⟨u, ⟨x, hx, a, ha, rfl⟩, rfl⟩
    exact ⟨x + c, ⟨x, hx, rfl⟩, a, ha, by ring⟩

lemma c23_card_le_addFinset_right {X Y : Finset ℤ} (hX : X.Nonempty) :
    Y.card ≤ (c23_addFinset X Y).card := by
  rcases hX with ⟨x₀, hx₀⟩
  have hinj : Set.InjOn (fun y : ℤ => x₀ + y) (Y : Set ℤ) := by
    intro y₁ _ y₂ _ h
    exact add_left_cancel h
  have hsub : Y.image (fun y => x₀ + y) ⊆ c23_addFinset X Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact c23_mem_addFinset.mpr ⟨x₀, hx₀, y, hy, rfl⟩
  calc Y.card = (Y.image (fun y => x₀ + y)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (c23_addFinset X Y).card := Finset.card_le_card hsub

lemma c23_petridis_induction (A X C : Finset ℤ) (hXA : X ⊆ A)
    (hmin : ∀ Z ⊆ A, (c23_addFinset X A).card * Z.card ≤ (c23_addFinset Z A).card * X.card) :
    (c23_addFinset (c23_addFinset X C) A).card * X.card ≤
      (c23_addFinset X A).card * (c23_addFinset X C).card := by
  induction C using Finset.induction_on with
  | empty =>
    rw [c23_addFinset_empty_right]
    simp only [c23_addFinset, Finset.empty_product, Finset.image_empty, Finset.card_empty,
      zero_mul, mul_zero, le_refl]
  | @insert c C' _hc ih =>
    set U := c23_addFinset X C'
    set V := X.image (· + c)
    set Z := X.filter (fun x => x + c ∈ U)
    have hUV : c23_addFinset X (insert c C') = U ∪ V := c23_addFinset_insert_right X C' c
    have hVcard : V.card = X.card :=
      Finset.card_image_of_injOn (fun _ _ _ _ h => add_right_cancel h)
    have hZimg : Z.image (· + c) = U ∩ V := by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter, Z, V]
      constructor
      · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
        exact ⟨hxc, x, hx, rfl⟩
      · rintro ⟨hyU, x, hx, rfl⟩
        exact ⟨x, ⟨hx, hyU⟩, rfl⟩
    have hInter_card : (U ∩ V).card = Z.card := by
      rw [← hZimg]
      exact Finset.card_image_of_injOn (fun _ _ _ _ h => add_right_cancel h)
    have hcard_UV : (U ∪ V).card + Z.card = U.card + X.card := by
      rw [← hInter_card, ← hVcard]
      exact Finset.card_union_add_card_inter U V
    have hVA : c23_addFinset V A = (c23_addFinset X A).image (· + c) :=
      c23_addFinset_image_add_left X A c
    have hVA_card : (c23_addFinset V A).card = (c23_addFinset X A).card := by
      rw [hVA]
      exact Finset.card_image_of_injOn (fun _ _ _ _ h => add_right_cancel h)
    have hZA_sub : (c23_addFinset Z A).image (· + c) ⊆
        c23_addFinset U A ∩ c23_addFinset V A := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      rcases c23_mem_addFinset.mp hy with ⟨z, hz, a, ha, rfl⟩
      rcases Finset.mem_filter.mp hz with ⟨hzX, hzcU⟩
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact c23_mem_addFinset.mpr ⟨z + c, hzcU, a, ha, by ring⟩
      · exact c23_mem_addFinset.mpr ⟨z + c, Finset.mem_image.mpr ⟨z, hzX, rfl⟩, a, ha, by ring⟩
    have hZA_le : (c23_addFinset Z A).card ≤ (c23_addFinset U A ∩ c23_addFinset V A).card := by
      calc (c23_addFinset Z A).card
          = ((c23_addFinset Z A).image (· + c)).card :=
            (Finset.card_image_of_injOn (fun _ _ _ _ h => add_right_cancel h)).symm
        _ ≤ (c23_addFinset U A ∩ c23_addFinset V A).card := Finset.card_le_card hZA_sub
    have hUnionA : (c23_addFinset U A ∪ c23_addFinset V A).card + (c23_addFinset Z A).card ≤
        (c23_addFinset U A).card + (c23_addFinset X A).card := by
      have h1 := Finset.card_union_add_card_inter (c23_addFinset U A) (c23_addFinset V A)
      rw [hVA_card] at h1
      omega
    have hZmin : (c23_addFinset X A).card * Z.card ≤ (c23_addFinset Z A).card * X.card :=
      hmin Z (Finset.Subset.trans (Finset.filter_subset _ X) hXA)
    rw [hUV, c23_addFinset_union_left]
    have hstep :
        (c23_addFinset U A ∪ c23_addFinset V A).card * X.card +
          (c23_addFinset X A).card * Z.card ≤
        (c23_addFinset X A).card * (U ∪ V).card +
          (c23_addFinset X A).card * Z.card := by
      calc (c23_addFinset U A ∪ c23_addFinset V A).card * X.card +
            (c23_addFinset X A).card * Z.card
          ≤ (c23_addFinset U A ∪ c23_addFinset V A).card * X.card +
              (c23_addFinset Z A).card * X.card := Nat.add_le_add_left hZmin _
        _ = ((c23_addFinset U A ∪ c23_addFinset V A).card +
              (c23_addFinset Z A).card) * X.card := by rw [Nat.add_mul]
        _ ≤ ((c23_addFinset U A).card + (c23_addFinset X A).card) * X.card :=
              Nat.mul_le_mul_right X.card hUnionA
        _ = (c23_addFinset U A).card * X.card + (c23_addFinset X A).card * X.card := by
              rw [Nat.add_mul]
        _ ≤ (c23_addFinset X A).card * U.card + (c23_addFinset X A).card * X.card :=
              Nat.add_le_add_right ih _
        _ = (c23_addFinset X A).card * (U.card + X.card) := by rw [Nat.mul_add]
        _ = (c23_addFinset X A).card * ((U ∪ V).card + Z.card) := by rw [hcard_UV]
        _ = (c23_addFinset X A).card * (U ∪ V).card +
              (c23_addFinset X A).card * Z.card := by rw [Nat.mul_add]
    exact Nat.le_of_add_le_add_right hstep

lemma c23_petridis_iter_sum_card (A : Finset ℤ) (K k : ℕ) (hA : A.Nonempty)
    (hK : (c23_addFinset A A).card ≤ K * A.card) :
    (c23_iterSum A k).card ≤ K ^ k * A.card := by
  let S : Finset (Finset ℤ) := A.powerset.filter Finset.Nonempty
  have hS : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl A), hA⟩⟩
  obtain ⟨X, hXS, hXmin⟩ :=
    Finset.exists_min_image S (fun Z => ((c23_addFinset Z A).card : ℚ) / (Z.card : ℚ)) hS
  have hXA : X ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hXS).1
  have hXne : X.Nonempty := (Finset.mem_filter.mp hXS).2
  have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
  have hmin : ∀ Z ⊆ A, (c23_addFinset X A).card * Z.card ≤ (c23_addFinset Z A).card * X.card := by
    intro Z hZA
    by_cases hZne : Z.Nonempty
    · have hZS : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZA, hZne⟩
      have hq := hXmin Z hZS
      have hXq : (0 : ℚ) < (X.card : ℚ) := Nat.cast_pos.mpr hXpos
      have hZq : (0 : ℚ) < (Z.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hZne)
      rw [div_le_div_iff₀ hXq hZq] at hq
      exact_mod_cast hq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hZne]
      simp only [Finset.card_empty, mul_zero, zero_le]
  have hXA_le : (c23_addFinset X A).card ≤ K * X.card := by
    have h1 := hmin A (Finset.Subset.refl A)
    have h2 : (c23_addFinset X A).card * A.card ≤ (K * X.card) * A.card := by
      calc (c23_addFinset X A).card * A.card
          ≤ (c23_addFinset A A).card * X.card := h1
        _ ≤ (K * A.card) * X.card := Nat.mul_le_mul_right X.card hK
        _ = (K * X.card) * A.card := by ring
    exact Nat.le_of_mul_le_mul_right h2 (Finset.card_pos.mpr hA)
  have hind : ∀ j : ℕ, (c23_addFinset X (c23_iterSum A j)).card ≤ K ^ j * X.card := by
    intro j
    induction j with
    | zero =>
      simp only [c23_iterSum, c23_addFinset_singleton_zero, pow_zero, one_mul, le_refl]
    | succ j ih =>
      have hstep :
          (c23_addFinset X (c23_iterSum A (j + 1))).card * X.card ≤
            (K ^ (j + 1) * X.card) * X.card := by
        calc (c23_addFinset X (c23_iterSum A (j + 1))).card * X.card
            = (c23_addFinset (c23_addFinset X (c23_iterSum A j)) A).card * X.card := by
              rw [c23_iterSum, ← c23_addFinset_assoc]
          _ ≤ (c23_addFinset X A).card * (c23_addFinset X (c23_iterSum A j)).card :=
              c23_petridis_induction A X (c23_iterSum A j) hXA hmin
          _ ≤ (K * X.card) * (K ^ j * X.card) := Nat.mul_le_mul hXA_le ih
          _ = (K ^ (j + 1) * X.card) * X.card := by ring
      exact Nat.le_of_mul_le_mul_right hstep hXpos
  calc (c23_iterSum A k).card
      ≤ (c23_addFinset X (c23_iterSum A k)).card := c23_card_le_addFinset_right hXne
    _ ≤ K ^ k * X.card := hind k
    _ ≤ K ^ k * A.card := Nat.mul_le_mul_left _ (Finset.card_le_card hXA)

lemma c24_pow_mul_descFactorial_le (d k j : ℕ) (hjk : j ≤ k) (hkd : k ≤ d) :
    d ^ j * k.descFactorial j ≤ k ^ j * d.descFactorial j := by
  induction j with
  | zero => simp only [pow_zero, Nat.descFactorial_zero, mul_one, le_refl]
  | succ j ih =>
    have hjk' : j ≤ k := Nat.le_of_succ_le hjk
    have hstep : d * (k - j) ≤ k * (d - j) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm d k]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right j hkd) (k * d)
    calc d ^ (j + 1) * k.descFactorial (j + 1)
        = (d * (k - j)) * (d ^ j * k.descFactorial j) := by
            rw [pow_succ, Nat.descFactorial_succ]; ring
      _ ≤ (k * (d - j)) * (k ^ j * d.descFactorial j) :=
            Nat.mul_le_mul hstep (ih hjk')
      _ = k ^ (j + 1) * d.descFactorial (j + 1) := by
            rw [pow_succ, Nat.descFactorial_succ]; ring

lemma c24_pow_le_pow_mul_choose (d k : ℕ) (hkd : k ≤ d) :
    d ^ k ≤ k ^ k * d.choose k := by
  have h1 := c24_pow_mul_descFactorial_le d k k le_rfl hkd
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : d ^ k * k.factorial ≤ (k ^ k * d.choose k) * k.factorial := by
    calc d ^ k * k.factorial
        ≤ k ^ k * (k.factorial * d.choose k) := h1
      _ = (k ^ k * d.choose k) * k.factorial := by ring
  exact Nat.le_of_mul_le_mul_right h2 (Nat.factorial_pos k)

lemma c24_sum_mem_iterSum (A T : Finset ℤ) (hTA : T ⊆ A) :
    T.sum id ∈ c23_iterSum A T.card := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, c23_iterSum, Finset.mem_singleton]
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, c23_iterSum, c23_mem_addFinset]
    have hSA : S ⊆ A := fun x hx => hTA (Finset.mem_insert_of_mem hx)
    have haA : a ∈ A := hTA (Finset.mem_insert_self a S)
    exact ⟨S.sum id, ih hSA, a, haA, by simp only [id_eq]; ring⟩

lemma c24_dissociated_card_le_of_small_doubling (A D : Finset ℤ) (K : ℕ)
    (hA : A.Nonempty) (hK_pos : 1 ≤ K)
    (hK : (c23_addFinset A A).card ≤ K * A.card)
    (hDA : D ⊆ A) (hD : c2_IsDissociated D) :
    D.card < 2 * K * (Nat.log 2 A.card + 1) := by
  set k := Nat.log 2 A.card + 1
  have hk_pos : 1 ≤ k := Nat.succ_pos _
  have hlt : A.card < 2 ^ k := Nat.lt_pow_succ_log_self (by omega : 1 < 2) A.card
  by_contra hge
  push Not at hge
  have hkd : k ≤ D.card := by
    calc k = 1 * k := (one_mul k).symm
      _ ≤ (2 * K) * k := Nat.mul_le_mul_right k (by omega)
      _ ≤ D.card := hge
  have hmaps : Set.MapsTo (fun T : Finset ℤ => T.sum id) (D.powersetCard k : Set (Finset ℤ))
      (c23_iterSum A k : Set ℤ) := by
    intro T hT
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    rw [Finset.mem_coe, ← hT.2]
    exact c24_sum_mem_iterSum A T (hT.1.trans hDA)
  have hinj : Set.InjOn (fun T : Finset ℤ => T.sum id) (D.powersetCard k : Set (Finset ℤ)) := by
    intro T₁ hT₁ T₂ hT₂ hsum
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
    exact hD T₁ hT₁.1 T₂ hT₂.1 hsum
  have hchoose_le : D.card.choose k ≤ K ^ k * A.card := by
    calc D.card.choose k
        = (D.powersetCard k).card := (Finset.card_powersetCard k D).symm
      _ ≤ (c23_iterSum A k).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ K ^ k * A.card := c23_petridis_iter_sum_card A K k hA hK
  have h1 : (2 * K * k) ^ k ≤ k ^ k * (K ^ k * A.card) := by
    calc (2 * K * k) ^ k
        ≤ D.card ^ k := Nat.pow_le_pow_left hge k
      _ ≤ k ^ k * D.card.choose k := c24_pow_le_pow_mul_choose D.card k hkd
      _ ≤ k ^ k * (K ^ k * A.card) := Nat.mul_le_mul_left (k ^ k) hchoose_le
  have h2 : (k ^ k * K ^ k) * 2 ^ k ≤ (k ^ k * K ^ k) * A.card := by
    calc (k ^ k * K ^ k) * 2 ^ k
        = (2 * K * k) ^ k := by rw [mul_pow, mul_pow]; ring
      _ ≤ k ^ k * (K ^ k * A.card) := h1
      _ = (k ^ k * K ^ k) * A.card := by ring
  have hpos : 0 < k ^ k * K ^ k := Nat.mul_pos (Nat.pow_pos hk_pos) (Nat.pow_pos hK_pos)
  have h3 : 2 ^ k ≤ A.card := Nat.le_of_mul_le_mul_left h2 hpos
  omega

lemma c24_factorial_le_pow (r m : ℕ) (hrm : r ≤ m) : r.factorial ≤ m ^ r := by
  induction r with
  | zero => simp only [Nat.factorial_zero, pow_zero, le_refl]
  | succ r ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul hrm (ih (Nat.le_of_succ_le hrm))

lemma c24_natAbs_sum_le {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Int.natAbs_zero, le_refl]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

lemma c24_cramer_single_hom_of_small_diss_d (m d : ℕ) (hm : 1 ≤ m) (hd : d < m)
    (A : Finset ℤ) (eD : Fin d → ℤ)
    (hrepr : ∀ a ∈ A, ∃ f : Fin d → ℤ, (∀ i, (f i).natAbs ≤ 1) ∧ ∑ i, f i * eD i = a) :
    ∃ (A₁ : Finset ℤ) (φ : ℤ → ℤ),
      A₁ ⊆ A ∧
      A.card - 1 ≤ 2 * A₁.card ∧
      (∀ a ∈ A₁, φ a ≠ 0) ∧
      (∀ a ∈ A₁, (φ a).natAbs ≤ 2 ^ (2 * (d + 1) * (Nat.log 2 m + 1))) ∧
      (∀ T ⊆ A₁, ∀ S ⊆ A₁, T.card + S.card ≤ m →
        ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b) := by
  classical
  let c : ℤ → Fin d → ℤ := fun a => if h : a ∈ A then Classical.choose (hrepr a h) else 0
  have hc_abs : ∀ a ∈ A, ∀ i, (c a i).natAbs ≤ 1 := by
    intro a ha i
    simp only [c, dite_eq_left, ha]
    exact (Classical.choose_spec (hrepr a ha)).1 i
  have hc_sum : ∀ a ∈ A, ∑ i, c a i * eD i = a := by
    intro a ha
    simp only [c, dite_eq_left, ha]
    exact (Classical.choose_spec (hrepr a ha)).2
  let S_rel : Finset (Fin d → ℤ) :=
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
      (fun u => ∑ i, u i * eD i = 0)
  have hmem_rel : ∀ u : Fin d → ℤ,
      u ∈ S_rel ↔ (∀ i, (u i).natAbs ≤ m) ∧ ∑ i, u i * eD i = 0 := by
    intro u
    simp only [S_rel, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by have := h1 i; omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => by have := h1 i; omega, h2⟩
  obtain ⟨r, M, hrd, hM_mem, hli, hM_span⟩ := c13_extract_int_row_basis S_rel
  have hM_abs : ∀ k i, (M k i).natAbs ≤ m := fun k => ((hmem_rel (M k)).mp (hM_mem k)).1
  have hM_zero : ∀ k, ∑ i, M k i * eD i = 0 := fun k => ((hmem_rel (M k)).mp (hM_mem k)).2
  have hspan : ∀ u : Fin d → ℤ, (∀ i, (u i).natAbs ≤ m) → ∑ i, u i * eD i = 0 →
      (fun i => (u i : ℚ)) ∈ Submodule.span ℚ (Set.range fun k : Fin r => fun i : Fin d => (M k i : ℚ)) :=
    fun u hu1 hu2 => hM_span u ((hmem_rel u).mpr ⟨hu1, hu2⟩)
  obtain ⟨ι, hdet⟩ := c21_nonzero_minor_of_li M hli
  obtain ⟨w, hw_orth, hw_bound, hw_repr⟩ := c6_cramer_orth_basis r d m M hM_abs ι hdet
  let Q := {q : Fin d // q ∉ Set.range ι}
  let s := Fintype.card Q
  have hs_le : s ≤ d := by
    simpa only [s, Fintype.card_fin] using Fintype.card_subtype_le (fun q : Fin d => q ∉ Set.range ι)
  let eQ : Q ≃ Fin s := Fintype.equivFin Q
  let v : Fin s → Fin d → ℤ := fun j => w (eQ.symm j)
  have hv_orth : ∀ j k, ∑ i, M k i * v j i = 0 := fun j k => hw_orth (eQ.symm j) k
  have hv_bound : ∀ j i, (v j i).natAbs ≤ r.factorial * m ^ r := fun j i => hw_bound (eQ.symm j) i
  let A₀ : Finset ℤ := A.filter (fun a => a ≠ 0)
  have hA₀_card : A.card - 1 ≤ A₀.card := by
    have hsub : A ⊆ insert 0 A₀ := by
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact Finset.mem_insert_self 0 A₀
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hx0⟩)
    have h1 : A.card ≤ (insert 0 A₀).card := Finset.card_le_card hsub
    have h2 : (insert 0 A₀).card ≤ A₀.card + 1 := Finset.card_insert_le 0 A₀
    omega
  have h_nz : ∀ a ∈ A₀, ∃ j : Fin s, ∑ i, c a i * v j i ≠ 0 := by
    intro a ha
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
    by_contra hall
    push Not at hall
    obtain ⟨Δ, hΔ, hΔ_eq⟩ := hw_repr eD hM_zero
    have hΔa : Δ * a = 0 := by
      calc Δ * a
          = Δ * ∑ i, c a i * eD i := by rw [hc_sum a haA]
        _ = ∑ i, c a i * (Δ * eD i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i, c a i * ∑ q : Q, eD q.1 * w q i := by
              refine Finset.sum_congr rfl fun i _ => by rw [hΔ_eq i]
        _ = ∑ i, ∑ q : Q, eD q.1 * (c a i * w q i) := by
              refine Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ q : Q, ∑ i, eD q.1 * (c a i * w q i) := Finset.sum_comm
        _ = ∑ q : Q, eD q.1 * ∑ i, c a i * w q i := by
              refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ q : Q, eD q.1 * 0 := by
              refine Finset.sum_congr rfl fun q _ => by
                have hq := hall (eQ q)
                simp only [v, Equiv.symm_apply_apply] at hq
                rw [hq]
        _ = 0 := by simp only [mul_zero, Finset.sum_const_zero]
    exact (mul_eq_zero.mp hΔa).elim hΔ ha0
  obtain ⟨S_idx, hS_card⟩ := c17_exists_single_hom_many_nonzero A₀ (fun j a => ∑ i, c a i * v j i) h_nz
  let φ : ℤ → ℤ := fun a => ∑ j ∈ S_idx, ∑ i, c a i * v j i
  let A₁ : Finset ℤ := A₀.filter (fun a => φ a ≠ 0)
  refine ⟨A₁, φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.filter_subset _ A₀).trans (Finset.filter_subset _ A)
  · exact le_trans hA₀_card hS_card
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a ha
    have haA : a ∈ A := ((Finset.filter_subset _ A₀).trans (Finset.filter_subset _ A)) ha
    have hinner : ∀ j : Fin s, (∑ i : Fin d, c a i * v j i).natAbs ≤ d * (r.factorial * m ^ r) := by
      intro j
      calc (∑ i : Fin d, c a i * v j i).natAbs
          ≤ ∑ i : Fin d, (c a i * v j i).natAbs := c24_natAbs_sum_le _ _
        _ ≤ ∑ _i : Fin d, (r.factorial * m ^ r) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Int.natAbs_mul]
              calc (c a i).natAbs * (v j i).natAbs
                  ≤ 1 * (r.factorial * m ^ r) := Nat.mul_le_mul (hc_abs a haA i) (hv_bound j i)
                _ = r.factorial * m ^ r := one_mul _
        _ = d * (r.factorial * m ^ r) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hphi_le1 : (φ a).natAbs ≤ S_idx.card * (d * (r.factorial * m ^ r)) := by
      calc (∑ j ∈ S_idx, ∑ i : Fin d, c a i * v j i).natAbs
          ≤ ∑ j ∈ S_idx, (∑ i : Fin d, c a i * v j i).natAbs := c24_natAbs_sum_le _ _
        _ ≤ ∑ _j ∈ S_idx, (d * (r.factorial * m ^ r)) := Finset.sum_le_sum fun j _ => hinner j
        _ = S_idx.card * (d * (r.factorial * m ^ r)) := by
              simp only [Finset.sum_const, smul_eq_mul]
    have hS_le : S_idx.card ≤ m :=
      le_trans (Finset.card_le_univ S_idx) (by rw [Fintype.card_fin]; exact le_trans hs_le (le_of_lt hd))
    have hrf : r.factorial ≤ m ^ d :=
      le_trans (c24_factorial_le_pow r m (le_trans hrd (le_of_lt hd))) (Nat.pow_le_pow_right hm hrd)
    have hmr : m ^ r ≤ m ^ d := Nat.pow_le_pow_right hm hrd
    have hphi_le2 : (φ a).natAbs ≤ m ^ (2 * d + 2) := by
      calc (φ a).natAbs
          ≤ S_idx.card * (d * (r.factorial * m ^ r)) := hphi_le1
        _ ≤ m * (m * (m ^ d * m ^ d)) :=
              Nat.mul_le_mul hS_le (Nat.mul_le_mul (le_of_lt hd) (Nat.mul_le_mul hrf hmr))
        _ = m ^ (2 * d + 2) := by
              rw [show 2 * d + 2 = 1 + (1 + (d + d)) by omega, pow_add, pow_add, pow_add, pow_one]
    have hmlt : m ≤ 2 ^ (Nat.log 2 m + 1) :=
      le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) m)
    calc (φ a).natAbs
        ≤ m ^ (2 * d + 2) := hphi_le2
      _ ≤ (2 ^ (Nat.log 2 m + 1)) ^ (2 * d + 2) := Nat.pow_le_pow_left hmlt _
      _ = 2 ^ ((Nat.log 2 m + 1) * (2 * d + 2)) := (pow_mul 2 _ _).symm
      _ = 2 ^ (2 * (d + 1) * (Nat.log 2 m + 1)) := by congr 1; ring
  · intro T hT S hS hTS hsum
    have hA₁A : A₁ ⊆ A := (Finset.filter_subset _ A₀).trans (Finset.filter_subset _ A)
    exact c22_cramer_hom_on_sign_repr m d r s A eD c hc_abs hc_sum M hspan v hv_orth S_idx
      T (hT.trans hA₁A) S (hS.trans hA₁A) hTS hsum

lemma c25_log_card_le_three_mul (C₀ m : ℕ) (hC₀ : 1 ≤ C₀) (hm : C₀ ≤ m) :
    Nat.log 2 (C₀ * m ^ 2) + 1 ≤ 3 * (Nat.log 2 m + 1) := by
  have hm1 : 1 ≤ m := le_trans hC₀ hm
  have hN_ne : C₀ * m ^ 2 ≠ 0 := by positivity
  have hlt1 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hle1 : C₀ * m ^ 2 ≤ m ^ 3 := by
    calc C₀ * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hm
      _ = m ^ 3 := by ring
  have hlt2 : m ^ 3 < (2 ^ (Nat.log 2 m + 1)) ^ 3 :=
    Nat.pow_lt_pow_left hlt1 (by omega)
  have hlt : C₀ * m ^ 2 < 2 ^ (3 * (Nat.log 2 m + 1)) := by
    calc C₀ * m ^ 2 ≤ m ^ 3 := hle1
      _ < (2 ^ (Nat.log 2 m + 1)) ^ 3 := hlt2
      _ = 2 ^ (3 * (Nat.log 2 m + 1)) := by rw [← pow_mul, mul_comm]
  have hlog : Nat.log 2 (C₀ * m ^ 2) < 3 * (Nat.log 2 m + 1) := by
    by_contra hge
    push Not at hge
    have hpow := le_trans (Nat.pow_le_pow_right (by omega) hge) (Nat.pow_log_le_self 2 hN_ne)
    omega
  omega

def c25_K0 (m : ℕ) : ℕ := m / (48 * (Nat.log 2 m + 1) ^ 2)

def c25_d0 (m : ℕ) : ℕ := m / (8 * (Nat.log 2 m + 1))

lemma c25_pow_ge_quad (k : ℕ) (hk : 14 ≤ k) : 48 * (k + 1) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    nlinarith

lemma c25_K0_pos (m : ℕ) (hm : 16384 ≤ m) : 1 ≤ c25_K0 m := by
  unfold c25_K0
  have hlog : 14 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) (by omega)
  have h1 : 48 * (Nat.log 2 m + 1) ^ 2 ≤ 2 ^ (Nat.log 2 m) := c25_pow_ge_quad _ hlog
  have h2 : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
  exact (Nat.le_div_iff_mul_le (by positivity)).2 (by linarith)

lemma c25_small_doubling_exp_le (m d : ℕ) (hm : 65 ≤ m)
    (hd : d < 2 * c25_K0 m * (Nat.log 2 (65 * m ^ 2) + 1)) :
    8 * (d + 1) * (Nat.log 2 m + 1) ≤ m := by
  have hlog : Nat.log 2 (65 * m ^ 2) + 1 ≤ 3 * (Nat.log 2 m + 1) :=
    c25_log_card_le_three_mul 65 m (by omega) hm
  have hd1 : d + 1 ≤ 2 * c25_K0 m * (3 * (Nat.log 2 m + 1)) :=
    le_trans hd (Nat.mul_le_mul_left _ hlog)
  calc 8 * (d + 1) * (Nat.log 2 m + 1)
      ≤ 8 * (2 * c25_K0 m * (3 * (Nat.log 2 m + 1))) * (Nat.log 2 m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hd1)
    _ = c25_K0 m * (48 * (Nat.log 2 m + 1) ^ 2) := by ring
    _ ≤ m := Nat.div_mul_le_self m (48 * (Nat.log 2 m + 1) ^ 2)

lemma c25_d0_exp_le (m d : ℕ) (hd : d < c25_d0 m) :
    8 * (d + 1) * (Nat.log 2 m + 1) ≤ m := by
  have hd1 : d + 1 ≤ c25_d0 m := hd
  calc 8 * (d + 1) * (Nat.log 2 m + 1)
      = (d + 1) * (8 * (Nat.log 2 m + 1)) := by ring
    _ ≤ c25_d0 m * (8 * (Nat.log 2 m + 1)) := Nat.mul_le_mul_right _ hd1
    _ ≤ m := Nat.div_mul_le_self m (8 * (Nat.log 2 m + 1))

lemma c25_separating_of_small_diss_dim (m : ℕ) (hm : 64 ≤ m) (A : Finset ℤ)
    (hA : 65 * m ^ 2 ≤ A.card)
    (hD_small : ∀ D ⊆ A, c2_IsDissociated D →
      8 * (D.card + 1) * (Nat.log 2 m + 1) ≤ m) :
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  obtain ⟨D, hDA, hD_diss, eD, hrepr⟩ := c2_exists_sign_repr A
  have hexp : 8 * (D.card + 1) * (Nat.log 2 m + 1) ≤ m := hD_small D hDA hD_diss
  have hd_lt : D.card < m := by
    have h1 : 1 ≤ Nat.log 2 m + 1 := by omega
    nlinarith
  obtain ⟨A₁, φ, hA₁A, hA₁_card, hφ_ne, hφ_bound, hφ_hom⟩ :=
    c24_cramer_single_hom_of_small_diss_d m D.card (by omega) hd_lt A (fun i => (eD i : ℤ)) hrepr
  have hA₁_32 : 32 * m ^ 2 ≤ A₁.card := by
    have hm2 : 1 ≤ m ^ 2 := by nlinarith
    omega
  have hpos : ∀ a ∈ A₁, φ a ≠ 0 ∧ (φ a).natAbs ^ 4 ≤ 2 ^ m := by
    intro a ha
    refine ⟨hφ_ne a ha, ?_⟩
    calc (φ a).natAbs ^ 4
        ≤ (2 ^ (2 * (D.card + 1) * (Nat.log 2 m + 1))) ^ 4 :=
          Nat.pow_le_pow_left (hφ_bound a ha) 4
      _ = 2 ^ (8 * (D.card + 1) * (Nat.log 2 m + 1)) := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hexp
  have hhom : ∀ T ⊆ A₁, ∀ S ⊆ A₁, Disjoint T S → T.card + S.card ≤ m →
      ∑ a ∈ T, a = ∑ b ∈ S, b → ∑ a ∈ T, φ a = ∑ b ∈ S, φ b :=
    fun T hT S hS _hdisj hlen hsum => hφ_hom T hT S hS hlen hsum
  obtain ⟨B, hBA₁, hBcard, hBsep⟩ :=
    c11_low_height_separating_sqrt m hm A₁ hA₁_32 φ hhom hpos
  exact ⟨B, Finset.Subset.trans hBA₁ hA₁A, hBcard, hBsep⟩

lemma c25_separating_of_small_doubling_general (m K : ℕ) (hm : 64 ≤ m) (hK_pos : 1 ≤ K)
    (A : Finset ℤ) (hA : 65 * m ^ 2 ≤ A.card)
    (hK : (c23_addFinset A A).card ≤ K * A.card)
    (hbudget : 16 * K * (Nat.log 2 A.card + 1) * (Nat.log 2 m + 1) ≤ m) :
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  apply c25_separating_of_small_diss_dim m hm A hA
  intro D hDA hD_diss
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by nlinarith)
  have hD_lt : D.card < 2 * K * (Nat.log 2 A.card + 1) :=
    c24_dissociated_card_le_of_small_doubling A D K hA_ne hK_pos hK hDA hD_diss
  have hD1 : D.card + 1 ≤ 2 * K * (Nat.log 2 A.card + 1) := hD_lt
  calc 8 * (D.card + 1) * (Nat.log 2 m + 1)
      ≤ 8 * (2 * K * (Nat.log 2 A.card + 1)) * (Nat.log 2 m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hD1)
    _ = 16 * K * (Nat.log 2 A.card + 1) * (Nat.log 2 m + 1) := by ring
    _ ≤ m := hbudget

lemma c25_additive_energy_dichotomy_small_doubling (m : ℕ) (hm : 16384 ≤ m)
    (A : Finset ℤ) (hA : A.card = 65 * m ^ 2) :
    (∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) ∨
    (c25_K0 m * A.card < (c23_addFinset A A).card ∧
      ∃ D ⊆ A, c2_IsDissociated D ∧ c25_d0 m ≤ D.card ∧ D.card < m) := by
  by_cases hK : (c23_addFinset A A).card ≤ c25_K0 m * A.card
  · left
    apply c25_separating_of_small_diss_dim m (by omega) A (by omega)
    intro D hDA hD_diss
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by nlinarith)
    have hK_pos : 1 ≤ c25_K0 m := c25_K0_pos m hm
    have hD_lt := c24_dissociated_card_le_of_small_doubling A D (c25_K0 m) hA_ne hK_pos hK hDA hD_diss
    rw [hA] at hD_lt
    exact c25_small_doubling_exp_le m D.card (by omega) hD_lt
  · have hK_gt : c25_K0 m * A.card < (c23_addFinset A A).card := by omega
    by_cases hbig : ∃ D ⊆ A, c2_IsDissociated D ∧ m ≤ D.card
    · left
      obtain ⟨D, hDA, hD_diss, hDm⟩ := hbig
      obtain ⟨B, hBD, hBcard⟩ := Finset.exists_subset_card_eq hDm
      refine ⟨B, Finset.Subset.trans hBD hDA, hBcard, ?_⟩
      intro T hTB S hSB hS hT hsum
      exact c2_dissociated_separating D hD_diss T (Finset.Subset.trans hTB hBD)
        S (Finset.Subset.trans hSB hBD) hS hT hsum
    · by_cases hmid : ∃ D ⊆ A, c2_IsDissociated D ∧ c25_d0 m ≤ D.card
      · right
        obtain ⟨D, hDA, hD_diss, hD_ge⟩ := hmid
        have hD_lt : D.card < m := by
          by_contra hge
          exact hbig ⟨D, hDA, hD_diss, by omega⟩
        exact ⟨hK_gt, D, hDA, hD_diss, hD_ge, hD_lt⟩
      · left
        apply c25_separating_of_small_diss_dim m (by omega) A (by omega)
        intro D hDA hD_diss
        have hD_lt : D.card < c25_d0 m := by
          by_contra hge
          exact hmid ⟨D, hDA, hD_diss, by omega⟩
        exact c25_d0_exp_le m D.card hD_lt

lemma c25_separating_of_small_doubling (m : ℕ) (hm : 16384 ≤ m)
    (A : Finset ℤ) (hA : A.card = 65 * m ^ 2)
    (hK : (c23_addFinset A A).card ≤ c25_K0 m * A.card) :
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  rcases c25_additive_energy_dichotomy_small_doubling m hm A hA with hsep | ⟨hK_gt, _⟩
  · exact hsep
  · omega

lemma c25_hereditary_high_doubling_of_no_separating (m : ℕ) (hm : 16384 ≤ m)
    (A : Finset ℤ)
    (hno : ¬ ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) :
    (∀ A₁ ⊆ A, 65 * m ^ 2 ≤ A₁.card → ∀ K, 1 ≤ K →
      16 * K * (Nat.log 2 A₁.card + 1) * (Nat.log 2 m + 1) ≤ m →
      K * A₁.card < (c23_addFinset A₁ A₁).card) ∧
    (∀ A₁ ⊆ A, 65 * m ^ 2 ≤ A₁.card →
      ∃ D ⊆ A₁, c2_IsDissociated D ∧ c25_d0 m ≤ D.card ∧ D.card < m) ∧
    (∀ D ⊆ A, c2_IsDissociated D → D.card < m) := by
  have hlt_all : ∀ D ⊆ A, c2_IsDissociated D → D.card < m := by
    intro D hDA hD_diss
    by_contra hge
    have hDm : m ≤ D.card := by omega
    obtain ⟨B, hBD, hBcard⟩ := Finset.exists_subset_card_eq hDm
    refine hno ⟨B, Finset.Subset.trans hBD hDA, hBcard, ?_⟩
    intro T hTB S hSB hS hT hsum
    exact c2_dissociated_separating D hD_diss T (Finset.Subset.trans hTB hBD)
      S (Finset.Subset.trans hSB hBD) hS hT hsum
  refine ⟨?_, ?_, hlt_all⟩
  · intro A₁ hA₁A hA₁_card K hK_pos hbudget
    by_contra hle
    have hK : (c23_addFinset A₁ A₁).card ≤ K * A₁.card := by omega
    obtain ⟨B, hBA₁, hBcard, hBsep⟩ :=
      c25_separating_of_small_doubling_general m K (by omega) hK_pos A₁ hA₁_card hK hbudget
    exact hno ⟨B, Finset.Subset.trans hBA₁ hA₁A, hBcard, hBsep⟩
  · intro A₁ hA₁A hA₁_card
    by_contra hnone
    have hD_small : ∀ D ⊆ A₁, c2_IsDissociated D → 8 * (D.card + 1) * (Nat.log 2 m + 1) ≤ m := by
      intro D hDA₁ hD_diss
      have hD_lt_m : D.card < m := hlt_all D (Finset.Subset.trans hDA₁ hA₁A) hD_diss
      have hD_lt_d0 : D.card < c25_d0 m := by
        by_contra hge
        exact hnone ⟨D, hDA₁, hD_diss, by omega, hD_lt_m⟩
      exact c25_d0_exp_le m D.card hD_lt_d0
    obtain ⟨B, hBA₁, hBcard, hBsep⟩ :=
      c25_separating_of_small_diss_dim m (by omega) A₁ hA₁_card hD_small
    exact hno ⟨B, Finset.Subset.trans hBA₁ hA₁A, hBcard, hBsep⟩

def c25_addEnergy (A : Finset ℤ) : ℕ :=
  ∑ s ∈ c23_addFinset A A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2

lemma c25_card_pow_four_le_addFinset_mul_energy (A : Finset ℤ) :
    A.card ^ 4 ≤ (c23_addFinset A A).card * c25_addEnergy A := by
  have hsum : ∑ s ∈ c23_addFinset A A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card = A.card ^ 2 := by
    rw [← Finset.card_biUnion]
    · have hEq : (c23_addFinset A A).biUnion (fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)) = A ×ˢ A := by
        ext ⟨x, y⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, c23_mem_addFinset]
        constructor
        · rintro ⟨_, _, hxy, _⟩; exact hxy
        · intro ⟨hx, hy⟩; exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, ⟨hx, hy⟩, rfl⟩
      rw [hEq, Finset.card_product, sq]
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  have hcs_int :
      (∑ s ∈ c23_addFinset A A, (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card : ℤ)) ^ 2 ≤
      ((c23_addFinset A A).card : ℤ) *
        ∑ s ∈ c23_addFinset A A, (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs :
      (∑ s ∈ c23_addFinset A A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card) ^ 2 ≤
      (c23_addFinset A A).card *
        ∑ s ∈ c23_addFinset A A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ^ 2 := by
    exact_mod_cast hcs_int
  rw [hsum] at hcs
  calc A.card ^ 4 = (A.card ^ 2) ^ 2 := by ring
    _ ≤ (c23_addFinset A A).card * c25_addEnergy A := hcs

lemma c25_addEnergy_le_card_cube (A : Finset ℤ) :
    c25_addEnergy A ≤ A.card ^ 3 := by
  have hle_each : ∀ s ∈ c23_addFinset A A,
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card ≤ A.card := by
    intro s _
    have hinj : Set.InjOn (Prod.fst : ℤ × ℤ → ℤ)
        (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)) : Set (ℤ × ℤ)) := by
      intro p hp q hq hfst
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext hfst (by omega)
    have hmap : ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).image Prod.fst ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    calc ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card
        = (((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ A.card := Finset.card_le_card hmap
  have hsum : ∑ s ∈ c23_addFinset A A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card = A.card ^ 2 := by
    rw [← Finset.card_biUnion]
    · have hEq : (c23_addFinset A A).biUnion (fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)) = A ×ˢ A := by
        ext ⟨x, y⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, c23_mem_addFinset]
        constructor
        · rintro ⟨_, _, hxy, _⟩; exact hxy
        · intro ⟨hx, hy⟩; exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, ⟨hx, hy⟩, rfl⟩
      rw [hEq, Finset.card_product, sq]
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  calc c25_addEnergy A
      = ∑ s ∈ c23_addFinset A A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card *
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card := by
        unfold c25_addEnergy
        exact Finset.sum_congr rfl (fun _ _ => sq _)
    _ ≤ ∑ s ∈ c23_addFinset A A, A.card *
          ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card :=
        Finset.sum_le_sum (fun s hs => Nat.mul_le_mul_right _ (hle_each s hs))
    _ = A.card * ∑ s ∈ c23_addFinset A A, ((A ×ˢ A).filter (fun p => p.1 + p.2 = s)).card :=
        (Finset.mul_sum _ _ _).symm
    _ = A.card * A.card ^ 2 := by rw [hsum]
    _ = A.card ^ 3 := by ring

lemma c25_card_cube_le_mul_energy_of_small_doubling (A : Finset ℤ) (K : ℕ)
    (hK : (c23_addFinset A A).card ≤ K * A.card) :
    A.card ^ 3 ≤ K * c25_addEnergy A := by
  by_cases h0 : A.card = 0
  · simp only [h0, zero_pow (by omega : 3 ≠ 0), Nat.zero_le]
  · have hpos : 0 < A.card := Nat.pos_of_ne_zero h0
    have h1 : A.card * A.card ^ 3 ≤ A.card * (K * c25_addEnergy A) := by
      calc A.card * A.card ^ 3 = A.card ^ 4 := by ring
        _ ≤ (c23_addFinset A A).card * c25_addEnergy A :=
          c25_card_pow_four_le_addFinset_mul_energy A
        _ ≤ (K * A.card) * c25_addEnergy A := Nat.mul_le_mul_right _ hK
        _ = A.card * (K * c25_addEnergy A) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hpos

lemma c25_separating_of_mul_left (q : ℤ) (hq : q ≠ 0) (B : Finset ℤ)
    (hsep : ∀ T ⊆ B.image (q * ·), ∀ S ⊆ B.image (q * ·), S.Nonempty → T.Nonempty →
      ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) :
    ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  intro T hTB S hSB hS hT hsum
  have hinj : Function.Injective (fun x : ℤ => q * x) := mul_right_injective₀ hq
  have hT_img : T.image (q * ·) ⊆ B.image (q * ·) := Finset.image_subset_image hTB
  have hS_img : S.image (q * ·) ⊆ B.image (q * ·) := Finset.image_subset_image hSB
  have hsum_img : ∑ a ∈ T.image (q * ·), a = ∑ b ∈ S.image (q * ·), b := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.sum_image (fun x _ y _ h => hinj h),
      ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  have hcard_eq := hsep (T.image (q * ·)) hT_img (S.image (q * ·)) hS_img
    (hS.image _) (hT.image _) hsum_img
  rw [Finset.card_image_of_injective T hinj, Finset.card_image_of_injective S hinj] at hcard_eq
  exact hcard_eq

def c25_OpenHighDoublingB1Core : Prop :=
  ∀ m, 16384 ≤ m → ∀ A : Finset ℤ, A.card = 65 * m ^ 2 →
    c25_K0 m * A.card < (c23_addFinset A A).card →
    (∃ D ⊆ A, c2_IsDissociated D ∧ c25_d0 m ≤ D.card ∧ D.card < m) →
    (∀ D ⊆ A, c2_IsDissociated D → D.card < m) →
    ∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

lemma c25_shift_invariant_reduction_target (h_core : c25_OpenHighDoublingB1Core) :
    (fun n : ℕ => (Erdos789.subsetSumThreshold n : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ => Real.sqrt (n : ℝ) := by
  apply c2_isTheta_of_upper_and_lower
  refine ⟨260, 65 * 16384 ^ 2, ?_⟩
  intro n hn
  set m := Nat.sqrt (n / 65)
  have hm : 16384 ≤ m := Nat.le_sqrt.2 (by omega)
  have h65m2 : 65 * m ^ 2 ≤ n := by
    have hsq : m ^ 2 ≤ n / 65 := by
      simpa [sq] using Nat.sqrt_le (n / 65)
    have hmul : 65 * m ^ 2 ≤ 65 * (n / 65) := Nat.mul_le_mul_left 65 hsq
    have hdiv : 65 * (n / 65) ≤ n := Nat.mul_div_le n 65
    omega
  have hm_le : m ≤ Erdos789.subsetSumThreshold n := by
    apply c7_le_subsetSumThreshold n m
    intro A hAn
    have hA_ge : 65 * m ^ 2 ≤ A.card := by omega
    obtain ⟨A₀, hA₀A, hA₀_card⟩ := Finset.exists_subset_card_eq hA_ge
    rcases c25_additive_energy_dichotomy_small_doubling m hm A₀ hA₀_card with
      ⟨B, hBA₀, hBcard, hBsep⟩ | ⟨hK_gt, hD_band⟩
    · exact ⟨B, Finset.Subset.trans hBA₀ hA₀A, by omega, hBsep⟩
    · by_cases hbig : ∃ D ⊆ A₀, c2_IsDissociated D ∧ m ≤ D.card
      · obtain ⟨D, hDA₀, hD_diss, hDm⟩ := hbig
        obtain ⟨B, hBD, hBcard⟩ := Finset.exists_subset_card_eq hDm
        refine ⟨B, Finset.Subset.trans (Finset.Subset.trans hBD hDA₀) hA₀A, by omega, ?_⟩
        intro T hTB S hSB hS hT hsum
        exact c2_dissociated_separating D hD_diss T (Finset.Subset.trans hTB hBD)
          S (Finset.Subset.trans hSB hBD) hS hT hsum
      · have hlt : ∀ D ⊆ A₀, c2_IsDissociated D → D.card < m := by
          intro D hDA₀ hD_diss
          by_contra hge
          exact hbig ⟨D, hDA₀, hD_diss, by omega⟩
        obtain ⟨B, hBA₀, hBcard, hBsep⟩ := h_core m hm A₀ hA₀_card hK_gt hD_band hlt
        exact ⟨B, Finset.Subset.trans hBA₀ hA₀A, by omega, hBsep⟩
  have hn_lt : n / 65 < (m + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (n / 65)
  have hn_le_m : n ≤ 260 * m ^ 2 := by
    have h1 : n < 65 * (n / 65 + 1) := by omega
    have h2 : n / 65 + 1 ≤ (m + 1) ^ 2 := by omega
    have h3 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    nlinarith
  have hm2_le : m ^ 2 ≤ (Erdos789.subsetSumThreshold n) ^ 2 := Nat.pow_le_pow_left hm_le 2
  nlinarith

lemma c25_combined_small_doubling_and_corank_dichotomy (m : ℕ) (hm : 16384 ≤ m)
    (A : Finset ℤ) (hA : 321 * m ^ 2 ≤ A.card) :
    (∃ B ⊆ A, B.card = m ∧
      ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) ∨
    ∃ (d r : ℕ) (x : Fin d → ℤ) (σ : ℤ → Fin d → ℤ) (M : Matrix (Fin r) (Fin d) ℤ) (A₀ : Finset ℤ),
      d < m ∧ r ≤ d ∧ A₀ ⊆ A ∧ A₀.card = 65 * m ^ 2 ∧
      c25_K0 m * A₀.card < (c23_addFinset A₀ A₀).card ∧
      (∃ D ⊆ A₀, c2_IsDissociated D ∧ c25_d0 m ≤ D.card ∧ D.card < m) ∧
      (∀ D ⊆ A₀, c2_IsDissociated D → D.card < m) ∧
      (∀ k i, (M k i).natAbs ≤ m) ∧
      (∀ a ∈ A₀, (∀ i, (σ a i).natAbs ≤ 1) ∧ ∑ i : Fin d, σ a i * x i = a) ∧
      (∀ T ⊆ A₀, ∀ S ⊆ A₀, Disjoint T S → T.card + S.card ≤ m → ∑ a ∈ T, a = ∑ b ∈ S, b →
        (fun i : Fin d => ((∑ a ∈ T, σ a i - ∑ b ∈ S, σ b i : ℤ) : ℚ)) ∈
          Submodule.span ℚ (Set.range (fun k : Fin r => fun i : Fin d => (M k i : ℚ)))) ∧
      ∀ (b : ℕ) (_hrb : r + b ≤ d) (B : Matrix (Fin b) (Fin d) ℤ),
        (∀ j, ∃ a ∈ A₀, B j = σ a) →
        (∃ J : Finset (Fin d), J.card = r + b ∧ ∀ u : Fin d → ℚ, (∀ i, i ∉ J → u i = 0) →
          (M.map (Int.cast : ℤ → ℚ)).mulVec u = 0 → (B.map (Int.cast : ℤ → ℚ)).mulVec u = 0 → u = 0) →
        b < Nat.log 2 m := by
  have h256 : 256 * m ^ 2 ≤ A.card := by omega
  rcases c13_effective_corank_reduction m (by omega) A h256 with
    ⟨B, hBA, hBcard, hBsep⟩ | ⟨d, r, x, σ, M, A_bad, hd, hrd, hAbadA, hAbad_card, hM, hσ, hrel, hcorank⟩
  · exact Or.inl ⟨B, hBA, hBcard, fun T hT S hS hS_ne hT_ne hsum => hBsep T hT S hS hT_ne hS_ne hsum⟩
  · have hAbad_ge : 65 * m ^ 2 ≤ A_bad.card := by omega
    obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq hAbad_ge
    rcases c25_additive_energy_dichotomy_small_doubling m hm A₀ hA₀_card with
      ⟨B, hBA₀, hBcard, hBsep⟩ | ⟨hK_gt, hD_band⟩
    · exact Or.inl ⟨B, Finset.Subset.trans hBA₀ (Finset.Subset.trans hA₀_sub hAbadA), hBcard, hBsep⟩
    · by_cases hbig : ∃ D ⊆ A₀, c2_IsDissociated D ∧ m ≤ D.card
      · obtain ⟨D, hDA₀, hD_diss, hDm⟩ := hbig
        obtain ⟨B, hBD, hBcard⟩ := Finset.exists_subset_card_eq hDm
        refine Or.inl ⟨B, Finset.Subset.trans hBD (Finset.Subset.trans hDA₀ (Finset.Subset.trans hA₀_sub hAbadA)), hBcard, ?_⟩
        intro T hTB S hSB hS hT hsum
        exact c2_dissociated_separating D hD_diss T (Finset.Subset.trans hTB hBD)
          S (Finset.Subset.trans hSB hBD) hS hT hsum
      · have hlt : ∀ D ⊆ A₀, c2_IsDissociated D → D.card < m := by
          intro D hDA₀ hD_diss
          by_contra hge
          exact hbig ⟨D, hDA₀, hD_diss, by omega⟩
        refine Or.inr ⟨d, r, x, σ, M, A₀, hd, hrd, Finset.Subset.trans hA₀_sub hAbadA,
          hA₀_card, hK_gt, hD_band, hlt, hM, ?_, ?_, ?_⟩
        · intro a ha
          exact hσ a (hA₀_sub ha)
        · intro T hT S hS hdisj hlen hsum
          exact hrel T (Finset.Subset.trans hT hA₀_sub) S (Finset.Subset.trans hS hA₀_sub) hdisj hlen hsum
        · intro b hrb B hB hJ
          exact hcorank b hrb B (fun j => let ⟨a, ha, hBa⟩ := hB j; ⟨a, hA₀_sub ha, hBa⟩) hJ

def c25_OpenHighDoublingLowCorankCore : Prop :=
  ∀ m, 16384 ≤ m →
    ∀ (d r : ℕ) (x : Fin d → ℤ) (σ : ℤ → Fin d → ℤ) (M : Matrix (Fin r) (Fin d) ℤ) (A₀ : Finset ℤ),
      d < m → r ≤ d → A₀.card = 65 * m ^ 2 →
      c25_K0 m * A₀.card < (c23_addFinset A₀ A₀).card →
      (∃ D ⊆ A₀, c2_IsDissociated D ∧ c25_d0 m ≤ D.card ∧ D.card < m) →
      (∀ D ⊆ A₀, c2_IsDissociated D → D.card < m) →
      (∀ k i, (M k i).natAbs ≤ m) →
      (∀ a ∈ A₀, (∀ i, (σ a i).natAbs ≤ 1) ∧ ∑ i : Fin d, σ a i * x i = a) →
      (∀ T ⊆ A₀, ∀ S ⊆ A₀, Disjoint T S → T.card + S.card ≤ m → ∑ a ∈ T, a = ∑ b ∈ S, b →
        (fun i : Fin d => ((∑ a ∈ T, σ a i - ∑ b ∈ S, σ b i : ℤ) : ℚ)) ∈
          Submodule.span ℚ (Set.range (fun k : Fin r => fun i : Fin d => (M k i : ℚ)))) →
      (∀ (b : ℕ) (_hrb : r + b ≤ d) (B : Matrix (Fin b) (Fin d) ℤ),
        (∀ j, ∃ a ∈ A₀, B j = σ a) →
        (∃ J : Finset (Fin d), J.card = r + b ∧ ∀ u : Fin d → ℚ, (∀ i, i ∉ J → u i = 0) →
          (M.map (Int.cast : ℤ → ℚ)).mulVec u = 0 → (B.map (Int.cast : ℤ → ℚ)).mulVec u = 0 → u = 0) →
        b < Nat.log 2 m) →
      ∃ B ⊆ A₀, B.card = m ∧
        ∀ T ⊆ B, ∀ S ⊆ B, S.Nonempty → T.Nonempty → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

lemma c25_open_low_corank_of_open_high_doubling (h : c25_OpenHighDoublingB1Core) :
    c25_OpenHighDoublingLowCorankCore := by
  intro m hm _d _r _x _σ _M A₀ _hd _hrd hA₀ hK hD hlt _hM _hσ _hrel _hcorank
  exact h m hm A₀ hA₀ hK hD hlt

lemma c25_target_of_high_doubling_low_corank_core (h_core : c25_OpenHighDoublingLowCorankCore) :
    (fun n : ℕ => (Erdos789.subsetSumThreshold n : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ => Real.sqrt (n : ℝ) := by
  apply c2_isTheta_of_upper_and_lower
  refine ⟨1284, 321 * 16384 ^ 2, ?_⟩
  intro n hn
  set m := Nat.sqrt (n / 321)
  have hm : 16384 ≤ m := Nat.le_sqrt.2 (by omega)
  have h321m2 : 321 * m ^ 2 ≤ n := by
    have hsq : m ^ 2 ≤ n / 321 := by
      simpa [sq] using Nat.sqrt_le (n / 321)
    have hmul : 321 * m ^ 2 ≤ 321 * (n / 321) := Nat.mul_le_mul_left 321 hsq
    have hdiv : 321 * (n / 321) ≤ n := Nat.mul_div_le n 321
    omega
  have hm_le : m ≤ Erdos789.subsetSumThreshold n := by
    apply c7_le_subsetSumThreshold n m
    intro A hAn
    have hA_ge : 321 * m ^ 2 ≤ A.card := by omega
    rcases c25_combined_small_doubling_and_corank_dichotomy m hm A hA_ge with
      ⟨B, hBA, hBcard, hBsep⟩ | ⟨d, r, x, σ, M, A₀, hd, hrd, hA₀A, hA₀_card, hK_gt, hD_band, hlt, hM, hσ, hrel, hcorank⟩
    · exact ⟨B, hBA, by omega, hBsep⟩
    · obtain ⟨B, hBA₀, hBcard, hBsep⟩ :=
        h_core m hm d r x σ M A₀ hd hrd hA₀_card hK_gt hD_band hlt hM hσ hrel hcorank
      exact ⟨B, Finset.Subset.trans hBA₀ hA₀A, by omega, hBsep⟩
  have hn_lt : n / 321 < (m + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (n / 321)
  have hn_le_m : n ≤ 1284 * m ^ 2 := by
    have h1 : n < 321 * (n / 321 + 1) := by omega
    have h2 : n / 321 + 1 ≤ (m + 1) ^ 2 := by omega
    have h3 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
    nlinarith
  have hm2_le : m ^ 2 ≤ (Erdos789.subsetSumThreshold n) ^ 2 := Nat.pow_le_pow_left hm_le 2
  nlinarith

lemma c25_addFinset_mul_left_card (q : ℤ) (hq : q ≠ 0) (X Y : Finset ℤ) :
    (c23_addFinset (X.image (q * ·)) (Y.image (q * ·))).card = (c23_addFinset X Y).card := by
  have hinj : Function.Injective (fun z : ℤ => q * z) := mul_right_injective₀ hq
  have hEq : c23_addFinset (X.image (q * ·)) (Y.image (q * ·)) =
      (c23_addFinset X Y).image (q * ·) := by
    ext z
    simp only [c23_mem_addFinset, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, mul_add q x y⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨q * x, ⟨x, hx, rfl⟩, q * y, ⟨y, hy, rfl⟩, (mul_add q x y).symm⟩
  rw [hEq, Finset.card_image_of_injective _ hinj]
