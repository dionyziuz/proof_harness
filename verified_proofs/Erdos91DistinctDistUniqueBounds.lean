import Mathlib

/-!
# Erdős Problem #91 — Unconditional >2/3 Lower Density & Consecutive-Pair Non-Uniqueness of Distinct-Distance Minimizers (Standalone Verified Library)

Standalone Mathlib-only formalization of **278 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 15 autonomous
proving cycles (Slot 2 Deep-Dive) for **Erdős Problem #91 (Erdős, 1986)**:

> Suppose $A \subset \mathbb{R}^2$ has $|A| = n$ and minimizes the number of distinct distances
> between points in $A$. Prove that for all sufficiently large $n$ there are at least two
> non-similar minimizing sets (`¬ Erdos91.UniqueMinimizer n`).

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Pure-`ℕ` 3-Prime Eisenstein Norm Sieve & Dodecagon Upper Bound (`c13_three_mul_minDist_lt_eventually`):**
   Using a pure-`ℕ` 3-prime (`2, 3, 5`) Eisenstein norm density bound (`c12_eisenNorm_card_le`) and an
   integer dodecagon embedding (`c12_dodecPts_card_ge`, `c12_dodec_norm_le`, `c13_dodec_distinctDistances_le`),
   proves unconditionally that `3 * minimalDistinctDistances n + 1 < n` for all sufficiently large `n`.
2. **Unconditional Flat-Step Non-Uniqueness (`c15_not_unique_at_flat_step_eventually`):**
   Combining `c13_three_mul_minDist_lt_eventually` with flat-step deletion rigidity (`c7_*`) and
   convex-position bisector incidence bounds (`c8_*`, `c10_card_le_three_mul_card_of_no_middle`), proves
   unconditionally that every sufficiently large flat step `g(n) = g(n+1)` admits two non-similar minimizers.
3. **Unconditional `> 2/3` Lower Density & Infinitely Many Consecutive Non-Unique Pairs
   (`c15_two_thirds_density_not_unique`, `c15_unique_minimizer_subset_card_lt_third`,
   `c15_frequently_two_consecutive_not_unique`, `c15_two_consecutive_not_unique_set_infinite`):**
   Upgrades the Tranche-1 flat-step result to unconditional `> 2/3` asymptotic lower density of non-unique `n`,
   windowed non-uniqueness, and infinitely many consecutive pairs `(n, n+1)` both having non-unique minimizers.
4. **Exact Jump-Step Reduction (`c15_target_iff_jump_steps`, `c15_target_of_jump_steps_uncond`):**
   Formally proves that Erdős Problem #91 is equivalent to unconditional non-uniqueness at jump steps
   `g(n) < g(n+1)`.
-/

open scoped Classical

noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

noncomputable def distinctDistances {X : Type*} [MetricSpace X] (points : Finset X) : ℕ :=
  (distanceSet points).card

namespace EuclideanGeometry

noncomputable def minimalDistinctDistances (n : ℕ) : ℕ :=
  sInf {(distinctDistances points : ℝ) | (points : Finset (EuclideanSpace ℝ (Fin 2))) (_ : points.card = n)}

end EuclideanGeometry

namespace Erdos91

open Finset EuclideanGeometry Filter

noncomputable def IsOptimal (A : Finset (EuclideanSpace ℝ (Fin 2))) (n : ℕ) : Prop :=
  A.card = n ∧ distinctDistances A = minimalDistinctDistances n

def DilationEquivSimilar (A B : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2), (f '' (A : Set _)) = (B : Set _)

def UniqueMinimizer (n : ℕ) : Prop :=
  ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), IsOptimal A n → IsOptimal B n → DilationEquivSimilar A B

def Target : Prop :=
  ∀ᶠ n : ℕ in atTop, ¬ UniqueMinimizer n

end Erdos91

set_option linter.unusedVariables false

lemma c1_sum_dist_sq_erase (B : Finset (EuclideanSpace ℝ (Fin 2))) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ B) :
    ∑ x ∈ B, ∑ y ∈ B, dist x y ^ 2 =
      2 * (∑ x ∈ B, dist p x ^ 2) + ∑ x ∈ B.erase p, ∑ y ∈ B.erase p, dist x y ^ 2 := by
  rw [← Finset.add_sum_erase _ _ hp]
  have hinner : ∀ x ∈ B.erase p,
      ∑ y ∈ B, dist x y ^ 2 = dist p x ^ 2 + ∑ y ∈ B.erase p, dist x y ^ 2 := by
    intro x _
    rw [← Finset.add_sum_erase _ _ hp, dist_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hpp : ∑ x ∈ B.erase p, dist p x ^ 2 = ∑ x ∈ B, dist p x ^ 2 := by
    rw [← Finset.add_sum_erase _ _ hp]
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [hpp]
  ring

lemma c1_dilation_image_finset (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (h : Erdos91.DilationEquivSimilar A B) :
    ∃ f : DilationEquiv (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      A.image (fun x => f x) = B := by
  classical
  rcases h with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  apply Finset.coe_injective
  rw [Finset.coe_image]
  exact hf

lemma c1_dilation_ratio_one_of_eq_diam (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : DilationEquiv (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (himg : A.image (fun x => f x) = B)
    (D : ℝ) (hD : 0 < D)
    (hA_le : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (hB_le : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ D)
    (hA_ex : ∃ u ∈ A, ∃ v ∈ A, dist u v = D)
    (hB_ex : ∃ u ∈ B, ∃ v ∈ B, dist u v = D) :
    (Dilation.ratio f : ℝ) = 1 := by
  rcases hA_ex with ⟨u, hu, v, hv, huv⟩
  rcases hB_ex with ⟨u', hu', v', hv', huv'⟩
  have hfu : f u ∈ B := by rw [← himg]; exact Finset.mem_image_of_mem _ hu
  have hfv : f v ∈ B := by rw [← himg]; exact Finset.mem_image_of_mem _ hv
  have hle1 : (Dilation.ratio f : ℝ) * D ≤ D := by
    have := hB_le (f u) hfu (f v) hfv
    rwa [Dilation.dist_eq, huv] at this
  rw [← himg] at hu' hv'
  rcases Finset.mem_image.mp hu' with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hv' with ⟨b, hb, rfl⟩
  have hge1 : D ≤ (Dilation.ratio f : ℝ) * D := by
    have hratio_nonneg : (0 : ℝ) ≤ (Dilation.ratio f : ℝ) := NNReal.coe_nonneg _
    calc D = dist (f a) (f b) := huv'.symm
      _ = (Dilation.ratio f : ℝ) * dist a b := Dilation.dist_eq f a b
      _ ≤ (Dilation.ratio f : ℝ) * D :=
          mul_le_mul_of_nonneg_left (hA_le a ha b hb) hratio_nonneg
  nlinarith

lemma c1_sum_dist_sq_eq_of_isom (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : DilationEquiv (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (himg : A.image (fun x => f x) = B)
    (hratio : (Dilation.ratio f : ℝ) = 1) :
    ∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2 = ∑ x ∈ B, ∑ y ∈ B, dist x y ^ 2 := by
  have hinj : Function.Injective (fun x => f x) := f.injective
  rw [← himg, Finset.sum_image (fun x _ y _ h => hinj h)]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_image (fun y _ z _ h => hinj h)]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [Dilation.dist_eq, hratio, one_mul]

lemma c1_parallel_axis (B : Finset (EuclideanSpace ℝ (Fin 2))) (hB : B.Nonempty)
    (p : EuclideanSpace ℝ (Fin 2)) :
    let μ : EuclideanSpace ℝ (Fin 2) := ((B.card : ℝ)⁻¹) • ∑ x ∈ B, x
    ∑ x ∈ B, dist p x ^ 2 = (B.card : ℝ) * dist p μ ^ 2 + ∑ x ∈ B, dist x μ ^ 2 := by
  intro μ
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hB).ne'
  have hsum_zero : ∑ x ∈ B, (x - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [μ, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
  have h_expand : ∀ x ∈ B, dist p x ^ 2 =
      dist p μ ^ 2 - 2 * @inner ℝ _ _ (p - μ) (x - μ) + dist x μ ^ 2 := by
    intro x _
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hpx : p - x = (p - μ) - (x - μ) := by abel
    rw [hpx, norm_sub_sq_real]
  rw [Finset.sum_congr rfl h_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hsum_zero, inner_zero_right]
  ring

lemma c1_distanceSet_mono {A B : Finset (EuclideanSpace ℝ (Fin 2))} (h : A ⊆ B) :
    distanceSet A ⊆ distanceSet B := by
  unfold distanceSet
  exact Finset.image_subset_image (Finset.offDiag_mono h)

lemma c1_distinctDistances_mono {A B : Finset (EuclideanSpace ℝ (Fin 2))} (h : A ⊆ B) :
    distinctDistances A ≤ distinctDistances B := by
  unfold distinctDistances
  exact Finset.card_le_card (c1_distanceSet_mono h)

lemma c1_minimalDistinctDistances_le {A : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hcard : A.card = n) :
    EuclideanGeometry.minimalDistinctDistances n ≤ distinctDistances A := by
  unfold EuclideanGeometry.minimalDistinctDistances
  exact Nat.sInf_le ⟨A, hcard, rfl⟩

lemma c1_exists_finset_card (n : ℕ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n := by
  classical
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun k =>
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (k : ℝ) else 0)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 : (f a) 0 = (f b) 0 := congrArg (fun v => v 0) hab
    simpa [f] using h0
  refine ⟨(Finset.range n).image f, ?_⟩
  rw [Finset.card_image_of_injective _ hf, Finset.card_range]

def c2_goodMod (m : ℕ) : Bool :=
  (m % 4 != 2) &&
  (m % 9 == 0 || m % 9 == 1 || m % 9 == 3 || m % 9 == 4 || m % 9 == 7) &&
  (m % 5 != 0 || m % 25 == 0)

lemma c2_exists_optimal (n : ℕ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n ∧ distinctDistances A = EuclideanGeometry.minimalDistinctDistances n := by
  let S : Set ℕ := {x | ∃ points : Finset (EuclideanSpace ℝ (Fin 2)),
    ∃ (_ : points.card = n), distinctDistances points = x}
  have hne : S.Nonempty := by
    obtain ⟨A, hA⟩ := c1_exists_finset_card n
    exact ⟨distinctDistances A, A, hA, rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  rcases hmem with ⟨A, hcard, hdist⟩
  refine ⟨A, hcard, ?_⟩
  have heq : EuclideanGeometry.minimalDistinctDistances n = sInf S := by
    dsimp [EuclideanGeometry.minimalDistinctDistances, S]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, Nat.cast_inj]
  rw [heq]
  exact hdist

lemma c2_minimalDistinctDistances_mono_step (n : ℕ) :
    EuclideanGeometry.minimalDistinctDistances n ≤
      EuclideanGeometry.minimalDistinctDistances (n + 1) := by
  obtain ⟨B, hBcard, hBdist⟩ := c2_exists_optimal (n + 1)
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hne
  have hcard : (B.erase p).card = n := by
    rw [Finset.card_erase_of_mem hp, hBcard]
    omega
  calc EuclideanGeometry.minimalDistinctDistances n
      ≤ distinctDistances (B.erase p) := c1_minimalDistinctDistances_le hcard
    _ ≤ distinctDistances B := c1_distinctDistances_mono (Finset.erase_subset p B)
    _ = EuclideanGeometry.minimalDistinctDistances (n + 1) := hBdist

lemma c2_goodMod_card_900 :
    ((Finset.range 900).filter (fun r => c2_goodMod r)).card ≤ 315 := by
  let A4 : Finset ℕ := (Finset.range 4).filter (fun r => r != 2)
  let A9 : Finset ℕ := (Finset.range 9).filter (fun r => r == 0 || r == 1 || r == 3 || r == 4 || r == 7)
  let A25 : Finset ℕ := (Finset.range 25).filter (fun r => r % 5 != 0 || r == 0)
  have hA4 : A4.card = 3 := by decide
  have hA9 : A9.card = 5 := by decide
  have hA25 : A25.card = 21 := by decide
  have hcard_prod : ((A4 ×ˢ A9) ×ˢ A25).card = 315 := by
    rw [Finset.card_product, Finset.card_product, hA4, hA9, hA25]
  rw [← hcard_prod]
  refine Finset.card_le_card_of_injOn (fun r => ((r % 4, r % 9), r % 25)) ?_ ?_
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    unfold c2_goodMod at hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hr
    simp only [Finset.mem_coe, Finset.mem_product, A4, A9, A25, Finset.mem_filter, Finset.mem_range,
      Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
    refine ⟨⟨⟨by omega, hr.2.1.1⟩, ⟨by omega, hr.2.1.2⟩⟩, ⟨by omega, ?_⟩⟩
    rcases hr.2.2 with h5 | h25
    · left; omega
    · right; omega
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have h4 : r₁ % 4 = r₂ % 4 := congrArg (fun x => x.1.1) heq
    have h9 : r₁ % 9 = r₂ % 9 := congrArg (fun x => x.1.2) heq
    have h25 : r₁ % 25 = r₂ % 25 := congrArg (fun x => x.2) heq
    omega

lemma c2_goodMod_card_range (N : ℕ) :
    ((Finset.range N).filter (fun m => c2_goodMod m)).card ≤ 315 * (N / 900 + 1) := by
  have hprod : ((Finset.range (N / 900 + 1)) ×ˢ
      ((Finset.range 900).filter (fun r => c2_goodMod r))).card ≤ 315 * (N / 900 + 1) := by
    rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ c2_goodMod_card_900
  refine le_trans ?_ hprod
  refine Finset.card_le_card_of_injOn (fun m => (m / 900, m % 900)) ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    refine ⟨by omega, by omega, ?_⟩
    have hmod : c2_goodMod (m % 900) = c2_goodMod m := by
      unfold c2_goodMod
      have h4 : (m % 900) % 4 = m % 4 := by omega
      have h9 : (m % 900) % 9 = m % 9 := by omega
      have h5 : (m % 900) % 5 = m % 5 := by omega
      have h25 : (m % 900) % 25 = m % 25 := by omega
      rw [h4, h9, h5, h25]
    rw [hmod]
    exact hm.2
  · intro m₁ _ m₂ _ heq
    have hq : m₁ / 900 = m₂ / 900 := congrArg Prod.fst heq
    have hr : m₁ % 900 = m₂ % 900 := congrArg Prod.snd heq
    omega

lemma c2_circle_inter_at_most_two (μ c₀ : EuclideanSpace ℝ (Fin 2)) (hne : c₀ ≠ μ)
    (R t : ℝ) (F : Finset (EuclideanSpace ℝ (Fin 2)))
    (hμ : ∀ q ∈ F, dist q μ = R) (hc : ∀ q ∈ F, dist q c₀ = t) : F.card ≤ 2 := by
  by_contra hgt
  have hgt' : 2 < F.card := Nat.lt_of_not_le hgt
  rcases Finset.two_lt_card.mp hgt' with ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h13, h23⟩
  have hsq : ∀ p q : EuclideanSpace ℝ (Fin 2),
      dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_eq]
    have hnn : 0 ≤ ∑ i : Fin 2, dist (p i) (q i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rw [Real.sq_sqrt hnn, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  set a : ℝ := c₀ 0 - μ 0
  set b : ℝ := c₀ 1 - μ 1
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_cases h0 : a = 0
    · have h1 : b ≠ 0 := by
        intro h1
        apply hne
        ext i
        fin_cases i
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero h1
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      linarith
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero h0
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      linarith
  have hML : ∀ q ∈ F,
      2 * (a * (q 0 - μ 0) + b * (q 1 - μ 1)) = R ^ 2 + a ^ 2 + b ^ 2 - t ^ 2 ∧
      (a * (q 0 - μ 0) + b * (q 1 - μ 1)) ^ 2 + (-b * (q 0 - μ 0) + a * (q 1 - μ 1)) ^ 2 =
        (a ^ 2 + b ^ 2) * R ^ 2 := by
    intro q hq
    have h1 : (q 0 - μ 0) ^ 2 + (q 1 - μ 1) ^ 2 = R ^ 2 := by rw [← hsq, hμ q hq]
    have h2 : (q 0 - c₀ 0) ^ 2 + (q 1 - c₀ 1) ^ 2 = t ^ 2 := by rw [← hsq, hc q hq]
    have hsub1 : q 0 - c₀ 0 = (q 0 - μ 0) - a := by dsimp [a]; ring
    have hsub2 : q 1 - c₀ 1 = (q 1 - μ 1) - b := by dsimp [b]; ring
    rw [hsub1, hsub2] at h2
    exact ⟨by linear_combination h1 - h2, by linear_combination (a ^ 2 + b ^ 2) * h1⟩
  obtain ⟨hM1, hL1⟩ := hML q₁ hq₁
  obtain ⟨hM2, hL2⟩ := hML q₂ hq₂
  obtain ⟨hM3, hL3⟩ := hML q₃ hq₃
  set M₁ : ℝ := a * (q₁ 0 - μ 0) + b * (q₁ 1 - μ 1)
  set M₂ : ℝ := a * (q₂ 0 - μ 0) + b * (q₂ 1 - μ 1)
  set M₃ : ℝ := a * (q₃ 0 - μ 0) + b * (q₃ 1 - μ 1)
  set L₁ : ℝ := -b * (q₁ 0 - μ 0) + a * (q₁ 1 - μ 1)
  set L₂ : ℝ := -b * (q₂ 0 - μ 0) + a * (q₂ 1 - μ 1)
  set L₃ : ℝ := -b * (q₃ 0 - μ 0) + a * (q₃ 1 - μ 1)
  have hM12 : M₁ = M₂ := by linarith
  have hM13 : M₁ = M₃ := by linarith
  have hsq12 : L₁ ^ 2 = L₂ ^ 2 := by linear_combination hL1 - hL2 - (M₁ + M₂) * hM12
  have hsq13 : L₁ ^ 2 = L₃ ^ 2 := by linear_combination hL1 - hL3 - (M₁ + M₃) * hM13
  have hpair : L₁ = L₂ ∨ L₁ = L₃ ∨ L₂ = L₃ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq12 with h | h
    · exact Or.inl h
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq13 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (by linarith))
  have hcontra : ∀ p q : EuclideanSpace ℝ (Fin 2), p ≠ q →
      a * (p 0 - μ 0) + b * (p 1 - μ 1) = a * (q 0 - μ 0) + b * (q 1 - μ 1) →
      -b * (p 0 - μ 0) + a * (p 1 - μ 1) = -b * (q 0 - μ 0) + a * (q 1 - μ 1) → False := by
    intro p q hpq hM hL
    have hx : (a ^ 2 + b ^ 2) * (p 0 - q 0) = 0 := by linear_combination a * hM - b * hL
    have hy : (a ^ 2 + b ^ 2) * (p 1 - q 1) = 0 := by linear_combination b * hM + a * hL
    have hne0 : a ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hab
    have hx0 : p 0 = q 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hne0)
    have hy0 : p 1 = q 1 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hne0)
    apply hpq
    ext i
    fin_cases i
    · exact hx0
    · exact hy0
  rcases hpair with h | h | h
  · exact hcontra q₁ q₂ h12 hM12 h
  · exact hcontra q₁ q₃ h13 hM13 h
  · exact hcontra q₂ q₃ h23 (by linarith) h

lemma c2_circle_distinctDistances_lower (C : Finset (EuclideanSpace ℝ (Fin 2)))
    (μ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (hR : 0 < R)
    (hC : ∀ q ∈ C, dist q μ = R) (hcard : 1 ≤ C.card) :
    C.card - 1 ≤ 2 * distinctDistances C := by
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := hne
  have hc₀_ne : c₀ ≠ μ := by
    intro h
    have hd : dist c₀ μ = R := hC c₀ hc₀
    rw [h, dist_self] at hd
    linarith
  have herase : (C.erase c₀).card = C.card - 1 := Finset.card_erase_of_mem hc₀
  rw [← herase]
  have hmaps : ∀ q ∈ C.erase c₀, dist c₀ q ∈ distanceSet C := by
    intro q hq
    have hq_ne : q ≠ c₀ := (Finset.mem_erase.mp hq).1
    have hqC : q ∈ C := (Finset.mem_erase.mp hq).2
    dsimp [distanceSet]
    exact Finset.mem_image.mpr ⟨(c₀, q), Finset.mem_offDiag.mpr ⟨hc₀, hqC, hq_ne.symm⟩, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hle : ∑ t ∈ distanceSet C, ({q ∈ C.erase c₀ | dist c₀ q = t}).card ≤
      ∑ _t ∈ distanceSet C, 2 := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    refine c2_circle_inter_at_most_two μ c₀ hc₀_ne R t _ ?_ ?_
    · intro q hq
      exact hC q (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
    · intro q hq
      rw [dist_comm]
      exact (Finset.mem_filter.mp hq).2
  refine le_trans hle ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

lemma c2_hex_form_goodMod (x y : ℤ) :
    c2_goodMod (x * x + x * y + y * y).toNat = true := by
  have h4 : 4 * (x * x + x * y + y * y) = (2 * x + y) ^ 2 + 3 * y ^ 2 := by ring
  have hnn : 0 ≤ x * x + x * y + y * y := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
  set q : ℕ := (x * x + x * y + y * y).toNat
  have hq : (q : ℤ) = x * x + x * y + y * y := Int.toNat_of_nonneg hnn
  have hquad_mod : ∀ m : ℤ,
      (x * x + x * y + y * y) % m =
        ((x % m) * (x % m) + (x % m) * (y % m) + (y % m) * (y % m)) % m := by
    intro m
    have hx : m * (x / m) + x % m = x := Int.mul_ediv_add_emod x m
    have hy : m * (y / m) + y % m = y := Int.mul_ediv_add_emod y m
    have hsplit : x * x + x * y + y * y =
        (x % m) * (x % m) + (x % m) * (y % m) + (y % m) * (y % m) +
        m * (m * (x / m) * (x / m) + 2 * (x / m) * (x % m) + m * (x / m) * (y / m) +
             (x / m) * (y % m) + (y / m) * (x % m) + m * (y / m) * (y / m) +
             2 * (y / m) * (y % m)) := by
      conv_lhs => rw [← hx, ← hy]
      ring
    rw [hsplit, Int.add_mul_emod_self_left]
  have hmod4 : q % 4 ≠ 2 := by
    have hdec : ∀ a b : Fin 4, (a.1 * a.1 + a.1 * b.1 + b.1 * b.1) % 4 ≠ 2 := by decide
    have hx4 : 0 ≤ x % 4 ∧ x % 4 < 4 := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
    have hy4 : 0 ≤ y % 4 ∧ y % 4 < 4 := ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
    have h1 := hquad_mod 4
    rw [← hq] at h1
    set a : ℕ := (x % 4).toNat
    set b : ℕ := (y % 4).toNat
    have ha : (a : ℤ) = x % 4 := Int.toNat_of_nonneg hx4.1
    have hb : (b : ℤ) = y % 4 := Int.toNat_of_nonneg hy4.1
    have h2 : (a * a + a * b + b * b) % 4 ≠ 2 := hdec ⟨a, by omega⟩ ⟨b, by omega⟩
    have h3 : ((q % 4 : ℕ) : ℤ) = (((a * a + a * b + b * b) % 4 : ℕ) : ℤ) := by
      push_cast
      rw [ha, hb]
      exact h1
    omega
  have hmod9 : q % 9 = 0 ∨ q % 9 = 1 ∨ q % 9 = 3 ∨ q % 9 = 4 ∨ q % 9 = 7 := by
    have hdec : ∀ a b : Fin 9,
        let r := (a.1 * a.1 + a.1 * b.1 + b.1 * b.1) % 9
        r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 7 := by decide
    have hx9 : 0 ≤ x % 9 ∧ x % 9 < 9 := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
    have hy9 : 0 ≤ y % 9 ∧ y % 9 < 9 := ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
    have h1 := hquad_mod 9
    rw [← hq] at h1
    set a : ℕ := (x % 9).toNat
    set b : ℕ := (y % 9).toNat
    have ha : (a : ℤ) = x % 9 := Int.toNat_of_nonneg hx9.1
    have hb : (b : ℤ) = y % 9 := Int.toNat_of_nonneg hy9.1
    have h2 := hdec ⟨a, by omega⟩ ⟨b, by omega⟩
    dsimp at h2
    have h3 : ((q % 9 : ℕ) : ℤ) = (((a * a + a * b + b * b) % 9 : ℕ) : ℤ) := by
      push_cast
      rw [ha, hb]
      exact h1
    omega
  have hmod25 : q % 5 ≠ 0 ∨ q % 25 = 0 := by
    by_cases h5 : q % 5 = 0
    · right
      have hdec : ∀ a b : Fin 5, (a.1 * a.1 + 3 * b.1 * b.1) % 5 = 0 → a.1 = 0 ∧ b.1 = 0 := by
        decide
      set u0 : ℤ := 2 * x + y
      have hu5 : 0 ≤ u0 % 5 ∧ u0 % 5 < 5 := ⟨Int.emod_nonneg u0 (by omega), Int.emod_lt_of_pos u0 (by omega)⟩
      have hv5 : 0 ≤ y % 5 ∧ y % 5 < 5 := ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
      have hsplit5 : u0 ^ 2 + 3 * y ^ 2 =
          (u0 % 5) * (u0 % 5) + 3 * (y % 5) * (y % 5) +
          5 * (5 * (u0 / 5) * (u0 / 5) + 2 * (u0 / 5) * (u0 % 5) +
               15 * (y / 5) * (y / 5) + 6 * (y / 5) * (y % 5)) := by
        have hdu : 5 * (u0 / 5) + u0 % 5 = u0 := Int.mul_ediv_add_emod u0 5
        have hdy : 5 * (y / 5) + y % 5 = y := Int.mul_ediv_add_emod y 5
        conv_lhs => rw [← hdu, ← hdy]
        ring
      have hmod5 : (u0 ^ 2 + 3 * y ^ 2) % 5 =
          ((u0 % 5) * (u0 % 5) + 3 * (y % 5) * (y % 5)) % 5 := by
        rw [hsplit5, Int.add_mul_emod_self_left]
      have h5z : (u0 ^ 2 + 3 * y ^ 2) % 5 = 0 := by
        have h4q : u0 ^ 2 + 3 * y ^ 2 = 4 * (q : ℤ) := by rw [hq, h4]
        omega
      set a : ℕ := (u0 % 5).toNat
      set b : ℕ := (y % 5).toNat
      have ha : (a : ℤ) = u0 % 5 := Int.toNat_of_nonneg hu5.1
      have hb : (b : ℤ) = y % 5 := Int.toNat_of_nonneg hv5.1
      have h3z : (((a * a + 3 * b * b) % 5 : ℕ) : ℤ) = 0 := by
        push_cast
        rw [ha, hb, ← hmod5, h5z]
      have h3 : (a * a + 3 * b * b) % 5 = 0 := Int.ofNat_eq_zero.mp h3z
      have hab : a = 0 ∧ b = 0 := hdec ⟨a, by omega⟩ ⟨b, by omega⟩ h3
      have hu : 5 ∣ u0 := Int.dvd_of_emod_eq_zero (by omega)
      have hv : 5 ∣ y := Int.dvd_of_emod_eq_zero (by omega)
      rcases hu with ⟨u, hu⟩
      rcases hv with ⟨v, hv⟩
      have h25 : 4 * (q : ℤ) = 25 * (u ^ 2 + 3 * v ^ 2) := by
        have h4q : 4 * (q : ℤ) = u0 ^ 2 + 3 * y ^ 2 := by rw [hq, h4]
        rw [h4q, hu, hv]; ring
      omega
    · exact Or.inl h5
  unfold c2_goodMod
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨⟨hmod4, by tauto⟩, hmod25⟩

lemma c2_hex_form_le_sq (x y M : ℤ) (hx1 : -M ≤ x) (hx2 : x ≤ M)
    (hy1 : -M ≤ y) (hy2 : y ≤ M) (hxy1 : -M ≤ x + y) (hxy2 : x + y ≤ M) :
    x * x + x * y + y * y ≤ M * M := by
  by_cases hxy : 0 ≤ x * y
  · nlinarith [sq_nonneg (x + y), mul_nonneg (show 0 ≤ M - (x + y) by omega) (show 0 ≤ M + (x + y) by omega)]
  · by_cases h1 : 0 ≤ x
    · have h2 : y ≤ 0 := by nlinarith
      by_cases h3 : 0 ≤ x + y
      · nlinarith [mul_nonneg (show 0 ≤ M - x by omega) (show 0 ≤ M + x by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ M - y by omega) (show 0 ≤ M + y by omega)]
    · have h2 : 0 ≤ y := by nlinarith
      by_cases h3 : 0 ≤ x + y
      · nlinarith [mul_nonneg (show 0 ≤ M - y by omega) (show 0 ≤ M + y by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ M - x by omega) (show 0 ≤ M + x by omega)]

def c3_hexToZ (k : ℕ) (t : Fin 3 × Fin k × Fin k) : ℤ × ℤ :=
  let i : ℤ := (t.2.1 : ℕ)
  let j : ℤ := (t.2.2 : ℕ)
  if t.1.1 = 0 then (i + 1 - j, j)
  else if t.1.1 = 1 then (-(i + 1), i + 1 - j)
  else (j, -(i + 1))

lemma c3_hexToZ_bounds (k : ℕ) (t : Fin 3 × Fin k × Fin k) :
    -(k : ℤ) ≤ (c3_hexToZ k t).1 ∧ (c3_hexToZ k t).1 ≤ (k : ℤ) ∧
    -(k : ℤ) ≤ (c3_hexToZ k t).2 ∧ (c3_hexToZ k t).2 ≤ (k : ℤ) ∧
    -(k : ℤ) ≤ (c3_hexToZ k t).1 + (c3_hexToZ k t).2 ∧
    (c3_hexToZ k t).1 + (c3_hexToZ k t).2 ≤ (k : ℤ) := by
  rcases t with ⟨⟨c, hc⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩
  dsimp only [c3_hexToZ]
  split_ifs <;> dsimp only <;> omega

lemma c3_hexToZ_inj (k : ℕ) : Function.Injective (c3_hexToZ k) := by
  rintro ⟨⟨c₁, hc₁⟩, ⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨c₂, hc₂⟩, ⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ heq
  change (if c₁ = 0 then ((i₁ : ℤ) + 1 - (j₁ : ℤ), (j₁ : ℤ))
    else if c₁ = 1 then (-((i₁ : ℤ) + 1), (i₁ : ℤ) + 1 - (j₁ : ℤ))
    else ((j₁ : ℤ), -((i₁ : ℤ) + 1))) =
    (if c₂ = 0 then ((i₂ : ℤ) + 1 - (j₂ : ℤ), (j₂ : ℤ))
    else if c₂ = 1 then (-((i₂ : ℤ) + 1), (i₂ : ℤ) + 1 - (j₂ : ℤ))
    else ((j₂ : ℤ), -((i₂ : ℤ) + 1))) at heq
  split_ifs at heq <;> simp only [Prod.mk.injEq] at heq
  all_goals
    first
    | omega
    | (refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega)

lemma c3_exists_hex_finset (k : ℕ) :
    ∃ H : Finset (EuclideanSpace ℝ (Fin 2)),
      H.card = 3 * (k * k) ∧
      ∀ d ∈ distanceSet H, ∃ q : ℕ, q ≤ 4 * (k * k) ∧ c2_goodMod q = true ∧ d = Real.sqrt q := by
  let emb : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun p =>
    WithLp.toLp 2 ![(p.1 : ℝ) + (p.2 : ℝ) / 2, (Real.sqrt 3 / 2) * (p.2 : ℝ)]
  have hdist_sq : ∀ p q : ℤ × ℤ, dist (emb p) (emb q) ^ 2 =
      (((p.1 - q.1) * (p.1 - q.1) + (p.1 - q.1) * (p.2 - q.2) +
        (p.2 - q.2) * (p.2 - q.2) : ℤ) : ℝ) := by
    intro p q
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Fin.sum_univ_two, emb, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Real.dist_eq, sq_abs]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    push_cast
    linear_combination ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 / 4 * h3
  have hemb_inj : Function.Injective emb := by
    intro p q h
    have hd : dist (emb p) (emb q) ^ 2 = 0 := by rw [h, dist_self]; norm_num
    rw [hdist_sq] at hd
    have hZ : (p.1 - q.1) * (p.1 - q.1) + (p.1 - q.1) * (p.2 - q.2) +
        (p.2 - q.2) * (p.2 - q.2) = 0 := Int.cast_eq_zero.mp hd
    have h4 : (2 * (p.1 - q.1) + (p.2 - q.2)) ^ 2 + 3 * (p.2 - q.2) ^ 2 = 0 := by linarith
    have hy0 : (p.2 - q.2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * (p.1 - q.1) + (p.2 - q.2)), sq_nonneg (p.2 - q.2)]
    have hy : p.2 - q.2 = 0 := sq_eq_zero_iff.mp hy0
    have hx0 : (2 * (p.1 - q.1) + (p.2 - q.2)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * (p.1 - q.1) + (p.2 - q.2))]
    have hx : 2 * (p.1 - q.1) + (p.2 - q.2) = 0 := sq_eq_zero_iff.mp hx0
    exact Prod.ext (by omega) (by omega)
  let f : Fin 3 × Fin k × Fin k → EuclideanSpace ℝ (Fin 2) := fun t => emb (c3_hexToZ k t)
  have hf_inj : Function.Injective f := hemb_inj.comp (c3_hexToZ_inj k)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin]
  · intro d hd
    simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag] at hd
    rcases hd with ⟨⟨u, v⟩, ⟨hu, hv, _⟩, rfl⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu hv
    rcases hu with ⟨t₁, rfl⟩
    rcases hv with ⟨t₂, rfl⟩
    have hp := c3_hexToZ_bounds k t₁
    have hq := c3_hexToZ_bounds k t₂
    set dx : ℤ := (c3_hexToZ k t₁).1 - (c3_hexToZ k t₂).1
    set dy : ℤ := (c3_hexToZ k t₁).2 - (c3_hexToZ k t₂).2
    set Q : ℤ := dx * dx + dx * dy + dy * dy
    have hQ_nn : 0 ≤ Q := by
      have : 4 * Q = (2 * dx + dy) ^ 2 + 3 * dy ^ 2 := by ring
      nlinarith [sq_nonneg (2 * dx + dy), sq_nonneg dy]
    have hQ_le : Q ≤ (2 * (k : ℤ)) * (2 * (k : ℤ)) :=
      c2_hex_form_le_sq dx dy (2 * (k : ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨Q.toNat, ?_, c2_hex_form_goodMod dx dy, ?_⟩
    · have h1 : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg hQ_nn
      have h2 : (4 * (k * k) : ℤ) = (2 * (k : ℤ)) * (2 * (k : ℤ)) := by push_cast; ring
      omega
    · have hsq : dist (emb (c3_hexToZ k t₁)) (emb (c3_hexToZ k t₂)) ^ 2 = (Q.toNat : ℝ) := by
        rw [hdist_sq (c3_hexToZ k t₁) (c3_hexToZ k t₂)]
        have h1 : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg hQ_nn
        exact_mod_cast h1.symm
      rw [← hsq, Real.sqrt_sq dist_nonneg]

lemma c3_hex_lattice_upper_bound (m : ℕ) (hm : 25000 ≤ m) :
    2 * EuclideanGeometry.minimalDistinctDistances m + 3 < m := by
  set s := (m / 3).sqrt
  set k := s + 1
  have hm3 : m / 3 < k * k := by
    simpa [s, k] using Nat.lt_succ_sqrt (m / 3)
  have hm_le : m ≤ 3 * (k * k) := by omega
  obtain ⟨H, hHcard, hHdist⟩ := c3_exists_hex_finset k
  obtain ⟨H', hH'sub, hH'card⟩ := Finset.exists_subset_card_eq (hHcard.symm ▸ hm_le)
  have hmin_le : EuclideanGeometry.minimalDistinctDistances m ≤ distinctDistances H :=
    (c1_minimalDistinctDistances_le hH'card).trans (c1_distinctDistances_mono hH'sub)
  have hsub : distanceSet H ⊆
      ((Finset.range (4 * (k * k) + 1)).filter (fun q => c2_goodMod q)).image (fun q : ℕ => Real.sqrt q) := by
    intro d hd
    obtain ⟨q, hq_le, hq_good, rfl⟩ := hHdist d hd
    refine Finset.mem_image.mpr ⟨q, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hq_good⟩
  have hcard_le : distinctDistances H ≤ 315 * ((4 * (k * k) + 1) / 900 + 1) := by
    calc distinctDistances H = (distanceSet H).card := rfl
      _ ≤ (((Finset.range (4 * (k * k) + 1)).filter (fun q => c2_goodMod q)).image (fun q : ℕ => Real.sqrt q)).card :=
        Finset.card_le_card hsub
      _ ≤ ((Finset.range (4 * (k * k) + 1)).filter (fun q => c2_goodMod q)).card :=
        Finset.card_image_le
      _ ≤ 315 * ((4 * (k * k) + 1) / 900 + 1) := c2_goodMod_card_range (4 * (k * k) + 1)
  have hs91 : 91 ≤ s := by
    have h91 : 91 * 91 ≤ m / 3 := by omega
    exact Nat.le_sqrt.mpr h91
  have hs_sq : s * s ≤ m / 3 := Nat.sqrt_le (m / 3)
  have hss : 91 * s ≤ s * s := Nat.mul_le_mul_right s hs91
  have hk2 : k * k = s * s + 2 * s + 1 := by
    dsimp only [k]
    ring
  set q := (4 * (k * k) + 1) / 900
  have hq : 900 * q ≤ 4 * (k * k) + 1 := Nat.mul_div_le (4 * (k * k) + 1) 900
  omega

lemma c3_exists_flat_step (N : ℕ) (hN : 25000 ≤ N) :
    ∃ n, N ≤ n ∧ n < 2 * N ∧
      EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1) := by
  by_contra h
  push Not at h
  have hstep : ∀ t, t ≤ N →
      EuclideanGeometry.minimalDistinctDistances N + t ≤
      EuclideanGeometry.minimalDistinctDistances (N + t) := by
    intro t
    induction t with
    | zero => intro _; simp only [add_zero, le_refl]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hmono := c2_minimalDistinctDistances_mono_step (N + t)
      have hne := h (N + t) (by omega) (by omega)
      have hadd : N + (t + 1) = (N + t) + 1 := by omega
      rw [hadd]
      omega
  have hN_le := hstep N (le_refl N)
  have h2N : N + N = 2 * N := by omega
  rw [h2N] at hN_le
  have hub := c3_hex_lattice_upper_bound (2 * N) (by omega)
  omega

noncomputable def c3_hexEmbed (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ) + (p.2 : ℝ) / 2, (Real.sqrt 3 / 2) * (p.2 : ℝ)]

lemma c3_hexEmbed_dist_sq (p q : ℤ × ℤ) :
    dist (c3_hexEmbed p) (c3_hexEmbed q) ^ 2 =
      (((p.1 - q.1) * (p.1 - q.1) + (p.1 - q.1) * (p.2 - q.2) +
        (p.2 - q.2) * (p.2 - q.2) : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, c3_hexEmbed, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Real.dist_eq, sq_abs]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 / 4 * h3

lemma c3_hexEmbed_inj : Function.Injective c3_hexEmbed := by
  intro p q h
  have hd : dist (c3_hexEmbed p) (c3_hexEmbed q) ^ 2 = 0 := by rw [h, dist_self]; norm_num
  rw [c3_hexEmbed_dist_sq] at hd
  have hZ : (p.1 - q.1) * (p.1 - q.1) + (p.1 - q.1) * (p.2 - q.2) +
      (p.2 - q.2) * (p.2 - q.2) = 0 := Int.cast_eq_zero.mp hd
  have h4 : (2 * (p.1 - q.1) + (p.2 - q.2)) ^ 2 + 3 * (p.2 - q.2) ^ 2 = 0 := by linarith
  have hsq1 : 0 ≤ (2 * (p.1 - q.1) + (p.2 - q.2)) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (p.2 - q.2) ^ 2 := sq_nonneg _
  have hy0 : (p.2 - q.2) ^ 2 = 0 := by nlinarith
  have hy : p.2 - q.2 = 0 := sq_eq_zero_iff.mp hy0
  have hx0 : (2 * (p.1 - q.1) + (p.2 - q.2)) ^ 2 = 0 := by nlinarith
  have hx : 2 * (p.1 - q.1) + (p.2 - q.2) = 0 := sq_eq_zero_iff.mp hx0
  exact Prod.ext (by omega) (by omega)

lemma c4_exists_diam_pair (P : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : 2 ≤ P.card) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ 0 < dist a b ∧ ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ dist a b := by
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hne : (P ×ˢ P).Nonempty := Finset.Nonempty.product hPne hPne
  obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ :=
    Finset.exists_max_image (P ×ˢ P) (fun q => dist q.1 q.2) hne
  rw [Finset.mem_product] at hab_mem
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hpos_uv : 0 < dist u v := dist_pos.mpr huv
  have hle_uv : dist u v ≤ dist a b := hab_max (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)
  have hpos : 0 < dist a b := lt_of_lt_of_le hpos_uv hle_uv
  have hab : a ≠ b := dist_pos.mp hpos
  refine ⟨a, hab_mem.1, b, hab_mem.2, hab, hpos, fun x hx y hy => ?_⟩
  exact hab_max (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)

lemma c4_all_similar_implies_cocircular
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : 4 ≤ P.card)
    (a b : EuclideanSpace ℝ (Fin 2)) (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hpos : 0 < dist a b) (hmax : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ dist a b)
    (hsim : ∀ p ∈ (P.erase a).erase b, ∀ q ∈ (P.erase a).erase b,
      Erdos91.DilationEquivSimilar (P.erase p) (P.erase q)) :
    ∃ (μ : EuclideanSpace ℝ (Fin 2)) (R : ℝ), 0 < R ∧
      ∀ q ∈ (P.erase a).erase b, dist q μ = R := by
  let C := (P.erase a).erase b
  have hb_erase : b ∈ P.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hC_card : C.card = P.card - 2 := by
    have h1 : (P.erase a).card = P.card - 1 := Finset.card_erase_of_mem ha
    have h2 : C.card = (P.erase a).card - 1 := Finset.card_erase_of_mem hb_erase
    omega
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hCne
  have hp₀_b : p₀ ≠ b := (Finset.mem_erase.mp hp₀).1
  have hp₀_ea : p₀ ∈ P.erase a := (Finset.mem_erase.mp hp₀).2
  have hp₀_a : p₀ ≠ a := (Finset.mem_erase.mp hp₀_ea).1
  have hp₀_P : p₀ ∈ P := (Finset.mem_erase.mp hp₀_ea).2
  have ha_p₀ : a ∈ P.erase p₀ := Finset.mem_erase.mpr ⟨hp₀_a.symm, ha⟩
  have hb_p₀ : b ∈ P.erase p₀ := Finset.mem_erase.mpr ⟨hp₀_b.symm, hb⟩
  let μ : EuclideanSpace ℝ (Fin 2) := (P.card : ℝ)⁻¹ • ∑ x ∈ P, x
  have hdist : ∀ q ∈ C, dist q μ = dist p₀ μ := by
    intro q hq
    have hq_b : q ≠ b := (Finset.mem_erase.mp hq).1
    have hq_ea : q ∈ P.erase a := (Finset.mem_erase.mp hq).2
    have hq_a : q ≠ a := (Finset.mem_erase.mp hq_ea).1
    have hq_P : q ∈ P := (Finset.mem_erase.mp hq_ea).2
    have ha_q : a ∈ P.erase q := Finset.mem_erase.mpr ⟨hq_a.symm, ha⟩
    have hb_q : b ∈ P.erase q := Finset.mem_erase.mpr ⟨hq_b.symm, hb⟩
    obtain ⟨f, himg⟩ := c1_dilation_image_finset (P.erase q) (P.erase p₀) (hsim q hq p₀ hp₀)
    have hratio : (Dilation.ratio f : ℝ) = 1 :=
      c1_dilation_ratio_one_of_eq_diam (P.erase q) (P.erase p₀) f himg (dist a b) hpos
        (fun x hx y hy => hmax x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
        (fun x hx y hy => hmax x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
        ⟨a, ha_q, b, hb_q, rfl⟩ ⟨a, ha_p₀, b, hb_p₀, rfl⟩
    have hsum_er := c1_sum_dist_sq_eq_of_isom (P.erase q) (P.erase p₀) f himg hratio
    have hq_er := c1_sum_dist_sq_erase P hq_P
    have hp₀_er := c1_sum_dist_sq_erase P hp₀_P
    have hsum_pt : ∑ x ∈ P, dist q x ^ 2 = ∑ x ∈ P, dist p₀ x ^ 2 := by linarith
    have hpa_q := c1_parallel_axis P hPne q
    have hpa_p₀ := c1_parallel_axis P hPne p₀
    dsimp only at hpa_q hpa_p₀
    have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : dist q μ ^ 2 = dist p₀ μ ^ 2 := by nlinarith
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have h12 : 0 < dist q₁ q₂ := dist_pos.mpr hne
  have htri : dist q₁ q₂ ≤ dist q₁ μ + dist μ q₂ := dist_triangle q₁ μ q₂
  rw [dist_comm μ q₂, hdist q₁ hq₁, hdist q₂ hq₂] at htri
  exact ⟨μ, dist p₀ μ, by linarith, hdist⟩

lemma c4_exists_two_nonsimilar_at_flat_step
    (n : ℕ) (hn : 25000 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
             EuclideanGeometry.minimalDistinctDistances (n + 1)) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
      Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧
      ¬ Erdos91.DilationEquivSimilar A B := by
  obtain ⟨P, hPcard, hPdist⟩ := c2_exists_optimal (n + 1)
  obtain ⟨a, ha, b, hb, hab, hpos, hmax⟩ := c4_exists_diam_pair P (by omega)
  by_contra h
  push_neg at h
  have hopt_erase : ∀ p ∈ P, Erdos91.IsOptimal (P.erase p) n := by
    intro p hp
    have hcard_er : (P.erase p).card = n := by
      rw [Finset.card_erase_of_mem hp, hPcard]
      omega
    refine ⟨hcard_er, le_antisymm ?_ (c1_minimalDistinctDistances_le hcard_er)⟩
    exact (c1_distinctDistances_mono (Finset.erase_subset p P)).trans_eq (hPdist.trans hflat.symm)
  have hsim : ∀ p ∈ (P.erase a).erase b, ∀ q ∈ (P.erase a).erase b,
      Erdos91.DilationEquivSimilar (P.erase p) (P.erase q) := by
    intro p hp q hq
    have hpP : p ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hqP : q ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
    exact h (P.erase p) (P.erase q) (hopt_erase p hpP) (hopt_erase q hqP)
  obtain ⟨μ, R, hR, hC⟩ :=
    c4_all_similar_implies_cocircular P (by omega) a b ha hb hab hpos hmax hsim
  let C := (P.erase a).erase b
  have hb_erase : b ∈ P.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hC_card : C.card = n - 1 := by
    have h1 : (P.erase a).card = n := by rw [Finset.card_erase_of_mem ha, hPcard]; omega
    have h2 : C.card = (P.erase a).card - 1 := Finset.card_erase_of_mem hb_erase
    omega
  have hC_sub : C ⊆ P := (Finset.erase_subset b (P.erase a)).trans (Finset.erase_subset a P)
  have hlow : C.card - 1 ≤ 2 * distinctDistances C :=
    c2_circle_distinctDistances_lower C μ R hR hC (by omega)
  have hmono : distinctDistances C ≤ distinctDistances P := c1_distinctDistances_mono hC_sub
  have hup : 2 * EuclideanGeometry.minimalDistinctDistances (n + 1) + 3 < n + 1 :=
    c3_hex_lattice_upper_bound (n + 1) (by omega)
  omega

lemma c4_not_unique_at_flat_step
    (n : ℕ) (hn : 25000 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
             EuclideanGeometry.minimalDistinctDistances (n + 1)) :
    ¬ Erdos91.UniqueMinimizer n := by
  intro huniq
  obtain ⟨A, B, hA, hB, hnsim⟩ := c4_exists_two_nonsimilar_at_flat_step n hn hflat
  exact hnsim (huniq A B hA hB)

lemma c4_not_unique_in_dyadic (N : ℕ) (hN : 25000 ≤ N) :
    ∃ n, N ≤ n ∧ n < 2 * N ∧ ¬ Erdos91.UniqueMinimizer n := by
  obtain ⟨n, hNn, hn2N, hflat⟩ := c3_exists_flat_step N hN
  exact ⟨n, hNn, hn2N, c4_not_unique_at_flat_step n (le_trans hN hNn) hflat⟩

lemma c4_frequently_not_unique :
    ∃ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hNn, _, hnu⟩ := c4_not_unique_in_dyadic (max N 25000) (le_max_right N 25000)
  exact ⟨n, le_trans (le_max_left N 25000) hNn, hnu⟩

lemma c4_not_eventually_unique :
    ¬ (∀ᶠ n : ℕ in Filter.atTop, Erdos91.UniqueMinimizer n) := by
  intro hev
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨n, hNn, _, hnu⟩ := c4_not_unique_in_dyadic (max N 25000) (le_max_right N 25000)
  exact hnu (hN n (le_trans (le_max_left N 25000) hNn))

open Classical in
lemma c5_probe_target_type :
    ((∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True) =
      ((∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True) :=
  rfl

lemma c5_probe_dilation_dist_eq
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (f x) (f y) = (Dilation.ratio f : ℝ) * dist x y :=
  Dilation.dist_eq f x y

open Classical in
lemma c5_probe_distinctDistances (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    distinctDistances A = (distanceSet A).card := rfl

open Classical in
lemma c5_probe_isOptimal (A : Finset (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    Erdos91.IsOptimal A n ↔
      A.card = n ∧ distinctDistances A = EuclideanGeometry.minimalDistinctDistances n := by
  unfold Erdos91.IsOptimal
  rfl

open Classical in
lemma c5_probe_uniqueMinimizer (n : ℕ) :
    Erdos91.UniqueMinimizer n ↔
      ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        Erdos91.IsOptimal A n → Erdos91.IsOptimal B n → Erdos91.DilationEquivSimilar A B := by
  unfold Erdos91.UniqueMinimizer
  rfl

open Classical in
lemma c5_dilation_sum_dist_sq
    (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2)) :
    ∑ x ∈ A.image f, ∑ y ∈ A.image f, dist x y ^ 2 =
      (Dilation.ratio f : ℝ) ^ 2 * ∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2 := by
  rw [Finset.sum_image (fun x _ y _ h => f.injective h)]
  have hinner : ∀ x ∈ A,
      ∑ y ∈ A.image f, dist (f x) y ^ 2 =
        (Dilation.ratio f : ℝ) ^ 2 * ∑ y ∈ A, dist x y ^ 2 := by
    intro x _
    rw [Finset.sum_image (fun y₁ _ y₂ _ h => f.injective h)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Dilation.dist_eq, mul_pow]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

open Classical in
lemma c5_dilation_sum_dist_pow
    (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ∑ x ∈ A.image f, ∑ y ∈ A.image f, dist x y ^ k =
      (Dilation.ratio f : ℝ) ^ k * ∑ x ∈ A, ∑ y ∈ A, dist x y ^ k := by
  rw [Finset.sum_image (fun x _ y _ h => f.injective h)]
  have hinner : ∀ x ∈ A,
      ∑ y ∈ A.image f, dist (f x) y ^ k =
        (Dilation.ratio f : ℝ) ^ k * ∑ y ∈ A, dist x y ^ k := by
    intro x _
    rw [Finset.sum_image (fun y₁ _ y₂ _ h => f.injective h)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [Dilation.dist_eq, mul_pow]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

open Classical in
lemma c5_dilation_diam_eq
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (himg : A.image f = B)
    (dA dB : ℝ)
    (hdA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = dA ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dA)
    (hdB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, dist b₁ b₂ = dB ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ dB) :
    dB = (Dilation.ratio f : ℝ) * dA := by
  rcases hdA with ⟨a₁, ha₁, a₂, ha₂, hdistA, hmaxA⟩
  rcases hdB with ⟨b₁, hb₁, b₂, hb₂, hdistB, hmaxB⟩
  apply le_antisymm
  · rw [← himg] at hb₁ hb₂
    rcases Finset.mem_image.mp hb₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨x₂, hx₂, rfl⟩
    rw [← hdistB, Dilation.dist_eq]
    exact mul_le_mul_of_nonneg_left (hmaxA x₁ hx₁ x₂ hx₂) (NNReal.coe_nonneg _)
  · have hfa₁ : f a₁ ∈ B := by rw [← himg]; exact Finset.mem_image_of_mem f ha₁
    have hfa₂ : f a₂ ∈ B := by rw [← himg]; exact Finset.mem_image_of_mem f ha₂
    have hle := hmaxB (f a₁) hfa₁ (f a₂) hfa₂
    rw [Dilation.dist_eq, hdistA] at hle
    exact hle

open Classical in
lemma c5_moment_ratio_eq_of_image
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (himg : A.image f = B)
    (dA dB : ℝ)
    (hdA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = dA ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dA)
    (hdB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, dist b₁ b₂ = dB ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ dB) :
    dB ^ 2 * (∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2) =
      dA ^ 2 * (∑ x ∈ B, ∑ y ∈ B, dist x y ^ 2) := by
  have hd : dB = (Dilation.ratio f : ℝ) * dA :=
    c5_dilation_diam_eq A B f himg dA dB hdA hdB
  have hS : ∑ x ∈ B, ∑ y ∈ B, dist x y ^ 2 =
      (Dilation.ratio f : ℝ) ^ 2 * ∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2 := by
    rw [← himg]
    exact c5_dilation_sum_dist_sq A f
  rw [hd, hS]
  ring

open Classical in
lemma c5_diam_pair_card_eq_of_image
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (himg : A.image f = B)
    (dA dB : ℝ)
    (hdA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = dA ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dA)
    (hdB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, dist b₁ b₂ = dB ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ dB) :
    ((A ×ˢ A).filter (fun p => dist p.1 p.2 = dA)).card =
      ((B ×ˢ B).filter (fun p => dist p.1 p.2 = dB)).card := by
  have hd : dB = (Dilation.ratio f : ℝ) * dA :=
    c5_dilation_diam_eq A B f himg dA dB hdA hdB
  have hr : (Dilation.ratio f : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Dilation.ratio_ne_zero f)
  refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hpdist⟩
    rcases Finset.mem_product.mp hpAB with ⟨hp1, hp2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩
    · rw [← himg]
      exact ⟨Finset.mem_image_of_mem f hp1, Finset.mem_image_of_mem f hp2⟩
    · rw [Dilation.dist_eq, hpdist, hd]
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.1 = p₂.1 := f.injective (congrArg Prod.fst heq)
    have h2 : p₁.2 = p₂.2 := f.injective (congrArg Prod.snd heq)
    exact Prod.ext h1 h2
  · rintro ⟨q₁, q₂⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hqB, hqdist⟩
    rcases Finset.mem_product.mp hqB with ⟨hq1, hq2⟩
    rw [← himg] at hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨a₂, ha₂, rfl⟩
    refine ⟨(a₁, a₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, ?_⟩, rfl⟩
    dsimp only at hqdist
    rw [Dilation.dist_eq, hd] at hqdist
    exact mul_left_cancel₀ hr hqdist

open Classical in
lemma c5_not_similar_of_moment_ratio_ne
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (dA dB : ℝ)
    (hdA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = dA ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dA)
    (hdB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, dist b₁ b₂ = dB ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ dB)
    (hne : dB ^ 2 * (∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2) ≠
           dA ^ 2 * (∑ x ∈ B, ∑ y ∈ B, dist x y ^ 2)) :
    ¬ Erdos91.DilationEquivSimilar A B := by
  intro hsim
  rcases c1_dilation_image_finset A B hsim with ⟨f, himg⟩
  exact hne (c5_moment_ratio_eq_of_image A B f himg dA dB hdA hdB)

open Classical in
lemma c5_not_similar_of_pow_moment_ratio_ne
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (dA dB : ℝ) (k : ℕ)
    (hdA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = dA ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dA)
    (hdB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, dist b₁ b₂ = dB ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ dB)
    (hne : dB ^ k * (∑ x ∈ A, ∑ y ∈ A, dist x y ^ k) ≠
           dA ^ k * (∑ x ∈ B, ∑ y ∈ B, dist x y ^ k)) :
    ¬ Erdos91.DilationEquivSimilar A B := by
  intro hsim
  rcases c1_dilation_image_finset A B hsim with ⟨f, himg⟩
  have hd : dB = (Dilation.ratio f : ℝ) * dA :=
    c5_dilation_diam_eq A B f himg dA dB hdA hdB
  have hS : ∑ x ∈ B, ∑ y ∈ B, dist x y ^ k =
      (Dilation.ratio f : ℝ) ^ k * ∑ x ∈ A, ∑ y ∈ A, dist x y ^ k := by
    rw [← himg]
    exact c5_dilation_sum_dist_pow A f k
  apply hne
  rw [hd, hS, mul_pow]
  ring

open Classical in
lemma c5_not_similar_of_diam_pair_card_ne
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (dA dB : ℝ)
    (hdA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = dA ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dA)
    (hdB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, dist b₁ b₂ = dB ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ dB)
    (hne : ((A ×ˢ A).filter (fun p => dist p.1 p.2 = dA)).card ≠
           ((B ×ˢ B).filter (fun p => dist p.1 p.2 = dB)).card) :
    ¬ Erdos91.DilationEquivSimilar A B := by
  intro hsim
  rcases c1_dilation_image_finset A B hsim with ⟨f, himg⟩
  exact hne (c5_diam_pair_card_eq_of_image A B f himg dA dB hdA hdB)

open Classical in
lemma c5_dilation_min_dist_eq
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (himg : A.image f = B)
    (mA mB : ℝ)
    (hmA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ dist a₁ a₂ = mA ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → mA ≤ dist x y)
    (hmB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ dist b₁ b₂ = mB ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → mB ≤ dist x y) :
    mB = (Dilation.ratio f : ℝ) * mA := by
  rcases hmA with ⟨a₁, ha₁, a₂, ha₂, hneA, hdistA, hminA⟩
  rcases hmB with ⟨b₁, hb₁, b₂, hb₂, hneB, hdistB, hminB⟩
  apply le_antisymm
  · have hfa₁ : f a₁ ∈ B := by rw [← himg]; exact Finset.mem_image_of_mem f ha₁
    have hfa₂ : f a₂ ∈ B := by rw [← himg]; exact Finset.mem_image_of_mem f ha₂
    have hne' : f a₁ ≠ f a₂ := fun h => hneA (f.injective h)
    have hle := hminB (f a₁) hfa₁ (f a₂) hfa₂ hne'
    rw [Dilation.dist_eq, hdistA] at hle
    exact hle
  · rw [← himg] at hb₁ hb₂
    rcases Finset.mem_image.mp hb₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨x₂, hx₂, rfl⟩
    have hne' : x₁ ≠ x₂ := fun h => hneB (congrArg f h)
    rw [← hdistB, Dilation.dist_eq]
    exact mul_le_mul_of_nonneg_left (hminA x₁ hx₁ x₂ hx₂ hne') (NNReal.coe_nonneg _)

open Classical in
lemma c5_not_similar_of_diam_min_ratio_ne
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (dA dB mA mB : ℝ)
    (hdA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = dA ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dA)
    (hdB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, dist b₁ b₂ = dB ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ dB)
    (hmA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ dist a₁ a₂ = mA ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → mA ≤ dist x y)
    (hmB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ dist b₁ b₂ = mB ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → mB ≤ dist x y)
    (hne : dB * mA ≠ dA * mB) :
    ¬ Erdos91.DilationEquivSimilar A B := by
  intro hsim
  rcases c1_dilation_image_finset A B hsim with ⟨f, himg⟩
  have hd := c5_dilation_diam_eq A B f himg dA dB hdA hdB
  have hm := c5_dilation_min_dist_eq A B f himg mA mB hmA hmB
  apply hne
  rw [hd, hm]
  ring

open Classical in
lemma c5_self_dilation_ratio_one
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : 2 ≤ A.card)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (himg : A.image f = A) :
    (Dilation.ratio f : ℝ) = 1 := by
  rcases c4_exists_diam_pair A hcard with ⟨a, ha, b, hb, _, hpos, hmax⟩
  have hd : dist a b = (Dilation.ratio f : ℝ) * dist a b :=
    c5_dilation_diam_eq A A f himg (dist a b) (dist a b)
      ⟨a, ha, b, hb, rfl, hmax⟩ ⟨a, ha, b, hb, rfl, hmax⟩
  have hne : dist a b ≠ 0 := ne_of_gt hpos
  have hmul : (Dilation.ratio f : ℝ) * dist a b = 1 * dist a b := by linarith
  exact mul_right_cancel₀ hne hmul

open Classical in
lemma c5_self_dilation_preserves_point_sum_sq
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : 2 ≤ A.card)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (himg : A.image f = A) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ y ∈ A, dist (f x) y ^ 2 = ∑ y ∈ A, dist x y ^ 2 := by
  have hr : (Dilation.ratio f : ℝ) = 1 := c5_self_dilation_ratio_one A hcard f himg
  conv_lhs => rw [← himg]
  rw [Finset.sum_image (fun y₁ _ y₂ _ h => f.injective h)]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [Dilation.dist_eq, hr, one_mul]

open Classical in
lemma c5_mem_distanceSet
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) :
    d ∈ distanceSet A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y = d := by
  unfold distanceSet
  simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩
    exact ⟨x, hx, y, hy, hne, rfl⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    exact ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩

open Classical in
lemma c5_dilation_distanceSet_image
    (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2)) :
    distanceSet (A.image f) = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) := by
  ext r
  rw [c5_mem_distanceSet, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (congrArg f h)
    refine ⟨dist x y, (c5_mem_distanceSet A (dist x y)).mpr ⟨x, hx, y, hy, hxy, rfl⟩, ?_⟩
    exact (Dilation.dist_eq f x y).symm
  · rintro ⟨d, hd, rfl⟩
    rcases (c5_mem_distanceSet A d).mp hd with ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨f x, Finset.mem_image_of_mem f hx, f y, Finset.mem_image_of_mem f hy,
      fun h => hxy (f.injective h), ?_⟩
    exact Dilation.dist_eq f x y

open Classical in
lemma c5_dilation_distinctDistances_eq
    (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2)) :
    distinctDistances (A.image f) = distinctDistances A := by
  change (distanceSet (A.image f)).card = (distanceSet A).card
  rw [c5_dilation_distanceSet_image A f]
  have hr : (Dilation.ratio f : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Dilation.ratio_ne_zero f)
  exact Finset.card_image_of_injective _ (mul_right_injective₀ hr)

open Classical in
lemma c5_dilation_dist_pair_card_eq
    (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (d : ℝ) :
    ((A ×ˢ A).filter (fun p => dist p.1 p.2 = d)).card =
      (((A.image f) ×ˢ (A.image f)).filter
        (fun p => dist p.1 p.2 = (Dilation.ratio f : ℝ) * d)).card := by
  have hr : (Dilation.ratio f : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Dilation.ratio_ne_zero f)
  refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpA, hpdist⟩
    rcases Finset.mem_product.mp hpA with ⟨hp1, hp2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem f hp1, Finset.mem_image_of_mem f hp2⟩, ?_⟩
    rw [Dilation.dist_eq, hpdist]
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (f.injective (congrArg Prod.fst heq)) (f.injective (congrArg Prod.snd heq))
  · rintro ⟨q₁, q₂⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hqA, hqdist⟩
    rcases Finset.mem_product.mp hqA with ⟨hq1, hq2⟩
    rcases Finset.mem_image.mp hq1 with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨a₂, ha₂, rfl⟩
    refine ⟨(a₁, a₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, ?_⟩, rfl⟩
    dsimp only at hqdist
    rw [Dilation.dist_eq] at hqdist
    exact mul_left_cancel₀ hr hqdist

open Classical in
lemma c5_dilation_sum_mult_pow
    (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ∑ d ∈ distanceSet (A.image f),
        (((A.image f ×ˢ A.image f).filter (fun p => dist p.1 p.2 = d)).card) ^ k =
      ∑ d ∈ distanceSet A,
        (((A ×ˢ A).filter (fun p => dist p.1 p.2 = d)).card) ^ k := by
  rw [c5_dilation_distanceSet_image A f]
  have hr : (Dilation.ratio f : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Dilation.ratio_ne_zero f)
  rw [Finset.sum_image (fun x _ y _ h => mul_right_injective₀ hr h)]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [← c5_dilation_dist_pair_card_eq A f d]

open Classical in
lemma c5_not_similar_of_mult_moment_ne
    (A B : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (hne : ∑ d ∈ distanceSet A,
        (((A ×ˢ A).filter (fun p => dist p.1 p.2 = d)).card) ^ k ≠
      ∑ d ∈ distanceSet B,
        (((B ×ˢ B).filter (fun p => dist p.1 p.2 = d)).card) ^ k) :
    ¬ Erdos91.DilationEquivSimilar A B := by
  intro hsim
  rcases c1_dilation_image_finset A B hsim with ⟨f, himg⟩
  apply hne
  rw [← himg]
  exact (c5_dilation_sum_mult_pow A f k).symm

open Classical in
lemma c5_not_similar_of_min_pair_card_ne
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (mA mB : ℝ)
    (hmA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ dist a₁ a₂ = mA ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → mA ≤ dist x y)
    (hmB : ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ dist b₁ b₂ = mB ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → mB ≤ dist x y)
    (hne : ((A ×ˢ A).filter (fun p => dist p.1 p.2 = mA)).card ≠
           ((B ×ˢ B).filter (fun p => dist p.1 p.2 = mB)).card) :
    ¬ Erdos91.DilationEquivSimilar A B := by
  intro hsim
  rcases c1_dilation_image_finset A B hsim with ⟨f, himg⟩
  have hm := c5_dilation_min_dist_eq A B f himg mA mB hmA hmB
  have hcard := c5_dilation_dist_pair_card_eq A f mA
  rw [himg, ← hm] at hcard
  exact hne hcard

open Classical in
lemma c5_star_hub_card_le_two
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (hd : d ∈ distanceSet P) :
    (P.filter (fun p => d ∉ distanceSet (P.erase p))).card ≤ 2 := by
  rcases (c5_mem_distanceSet P d).mp hd with ⟨x, hx, y, hy, hxy, hdxy⟩
  have hsub : P.filter (fun p => d ∉ distanceSet (P.erase p)) ⊆ ({x, y} : Finset _) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hnot⟩
    by_contra hne
    have hpx : p ≠ x := fun h => hne (by rw [h]; exact Finset.mem_insert_self x {y})
    have hpy : p ≠ y := fun h => hne (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hx' : x ∈ P.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpx, hx⟩
    have hy' : y ∈ P.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpy, hy⟩
    exact hnot ((c5_mem_distanceSet (P.erase p) d).mpr ⟨x, hx', y, hy', hxy, hdxy⟩)
  have htwo : ({x, y} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 2 := by
    have h1 := Finset.card_insert_le x ({y} : Finset (EuclideanSpace ℝ (Fin 2)))
    rw [Finset.card_singleton] at h1
    omega
  exact (Finset.card_le_card hsub).trans htwo

open Classical in
lemma c5_card_distance_preserving_erase_ge
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    P.card ≤
      (P.filter (fun p => distanceSet (P.erase p) = distanceSet P)).card +
        2 * distinctDistances P := by
  let good := P.filter (fun p => distanceSet (P.erase p) = distanceSet P)
  let bad := (distanceSet P).biUnion (fun d => P.filter (fun p => d ∉ distanceSet (P.erase p)))
  have hbad : bad.card ≤ 2 * distinctDistances P := by
    calc
      bad.card ≤ ∑ d ∈ distanceSet P, (P.filter (fun p => d ∉ distanceSet (P.erase p))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ distanceSet P, 2 := by
        refine Finset.sum_le_sum ?_
        intro d hd
        exact c5_star_hub_card_le_two P d hd
      _ = (distanceSet P).card * 2 := by
        rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * distinctDistances P := by
        change (distanceSet P).card * 2 = 2 * (distanceSet P).card
        omega
  have hcov : P ⊆ good ∪ bad := by
    intro p hp
    by_cases hmem : p ∈ bad
    · exact Finset.mem_union_right good hmem
    · refine Finset.mem_union_left bad (Finset.mem_filter.mpr ⟨hp, ?_⟩)
      refine Finset.Subset.antisymm (c1_distanceSet_mono (Finset.erase_subset p P)) ?_
      intro d hd
      by_contra hnot
      apply hmem
      exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hp, hnot⟩⟩
  have hle : P.card ≤ good.card + bad.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le good bad)
  change P.card ≤ good.card + 2 * distinctDistances P
  omega

open Classical in
lemma c5_exists_distance_preserving_erase
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (h : 2 * distinctDistances P < P.card) :
    ∃ p ∈ P, distanceSet (P.erase p) = distanceSet P := by
  have hge := c5_card_distance_preserving_erase_ge P
  have hpos : 0 < (P.filter (fun p => distanceSet (P.erase p) = distanceSet P)).card := by omega
  rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
  rcases Finset.mem_filter.mp hp with ⟨hpP, hpeq⟩
  exact ⟨p, hpP, hpeq⟩

open Classical in
lemma c5_optimal_card_distance_preserving_erase_ge_four
    (m : ℕ) (hm : 25000 ≤ m)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : Erdos91.IsOptimal P m) :
    4 ≤ (P.filter (fun p => distanceSet (P.erase p) = distanceSet P)).card := by
  have hub := c3_hex_lattice_upper_bound m hm
  have hge := c5_card_distance_preserving_erase_ge P
  have hcard : P.card = m := hP.1
  have hopt : distinctDistances P = EuclideanGeometry.minimalDistinctDistances m := hP.2
  omega

open Classical in
lemma c5_distinctDistances_lower_sq
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    P.card - 2 ≤ 2 * distinctDistances P ^ 2 := by
  by_cases hcard : P.card < 2
  · omega
  · have h2 : 2 ≤ P.card := by omega
    rcases c4_exists_diam_pair P h2 with ⟨a, ha, b, hb, hab, _, _⟩
    let Q := (P.erase a).erase b
    have hb' : b ∈ P.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hQcard : Q.card = P.card - 2 := by
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
      omega
    have hcov : Q ⊆ (distanceSet P ×ˢ distanceSet P).biUnion
        (fun rs => Q.filter (fun q => dist q a = rs.1 ∧ dist q b = rs.2)) := by
      intro q hq
      have hqb : q ≠ b := (Finset.mem_erase.mp hq).1
      have hqPa : q ∈ P.erase a := (Finset.mem_erase.mp hq).2
      have hqa : q ≠ a := (Finset.mem_erase.mp hqPa).1
      have hqP : q ∈ P := (Finset.mem_erase.mp hqPa).2
      have hda : dist q a ∈ distanceSet P :=
        (c5_mem_distanceSet P (dist q a)).mpr ⟨q, hqP, a, ha, hqa, rfl⟩
      have hdb : dist q b ∈ distanceSet P :=
        (c5_mem_distanceSet P (dist q b)).mpr ⟨q, hqP, b, hb, hqb, rfl⟩
      exact Finset.mem_biUnion.mpr
        ⟨(dist q a, dist q b), Finset.mem_product.mpr ⟨hda, hdb⟩,
          Finset.mem_filter.mpr ⟨hq, ⟨rfl, rfl⟩⟩⟩
    have hbound : Q.card ≤ 2 * distinctDistances P ^ 2 := by
      calc
        Q.card ≤ ((distanceSet P ×ˢ distanceSet P).biUnion
            (fun rs => Q.filter (fun q => dist q a = rs.1 ∧ dist q b = rs.2))).card :=
          Finset.card_le_card hcov
        _ ≤ ∑ rs ∈ distanceSet P ×ˢ distanceSet P,
              (Q.filter (fun q => dist q a = rs.1 ∧ dist q b = rs.2)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _rs ∈ distanceSet P ×ˢ distanceSet P, 2 := by
          refine Finset.sum_le_sum ?_
          intro rs _
          exact c2_circle_inter_at_most_two a b hab.symm rs.1 rs.2 _
            (fun q hq => (Finset.mem_filter.mp hq).2.1)
            (fun q hq => (Finset.mem_filter.mp hq).2.2)
        _ = (distanceSet P ×ˢ distanceSet P).card * 2 := by
          rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * distinctDistances P ^ 2 := by
          rw [Finset.card_product]
          change (distanceSet P).card * (distanceSet P).card * 2 = 2 * (distanceSet P).card ^ 2
          ring
    omega

lemma c5_minimalDistinctDistances_mono {m n : ℕ} (h : m ≤ n) :
    EuclideanGeometry.minimalDistinctDistances m ≤
      EuclideanGeometry.minimalDistinctDistances n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (c2_minimalDistinctDistances_mono_step _)

open Classical in
lemma c5_minimalDistinctDistances_lower_sq (n : ℕ) :
    n - 2 ≤ 2 * EuclideanGeometry.minimalDistinctDistances n ^ 2 := by
  rcases c2_exists_optimal n with ⟨P, hcard, hopt⟩
  have hsq := c5_distinctDistances_lower_sq P
  rw [hcard, hopt] at hsq
  exact hsq

open Classical in
lemma c5_minimalDistinctDistances_unbounded (M : ℕ) :
    ∃ n : ℕ, M < EuclideanGeometry.minimalDistinctDistances n := by
  refine ⟨2 * M ^ 2 + 3, ?_⟩
  have hsq := c5_minimalDistinctDistances_lower_sq (2 * M ^ 2 + 3)
  by_contra hle
  push Not at hle
  have hpow : EuclideanGeometry.minimalDistinctDistances (2 * M ^ 2 + 3) ^ 2 ≤ M ^ 2 :=
    Nat.pow_le_pow_left hle 2
  omega

open Classical in
lemma c5_exists_jump_step_above (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) := by
  by_contra h
  push Not at h
  have hconst : ∀ k : ℕ,
      EuclideanGeometry.minimalDistinctDistances (N + k) =
        EuclideanGeometry.minimalDistinctDistances N := by
    intro k
    induction k with
    | zero => simp only [add_zero]
    | succ k ih =>
      have hle1 : EuclideanGeometry.minimalDistinctDistances (N + k) ≤
          EuclideanGeometry.minimalDistinctDistances (N + k + 1) :=
        c2_minimalDistinctDistances_mono_step (N + k)
      have hle2 : EuclideanGeometry.minimalDistinctDistances (N + k + 1) ≤
          EuclideanGeometry.minimalDistinctDistances (N + k) :=
        h (N + k) (Nat.le_add_right N k)
      have hadd : N + (k + 1) = N + k + 1 := by omega
      rw [hadd]
      omega
  rcases c5_minimalDistinctDistances_unbounded
      (EuclideanGeometry.minimalDistinctDistances N) with ⟨m, hm⟩
  have hle : EuclideanGeometry.minimalDistinctDistances m ≤
      EuclideanGeometry.minimalDistinctDistances (N + m) :=
    c5_minimalDistinctDistances_mono (Nat.le_add_left m N)
  rw [hconst m] at hle
  omega

open Classical in
lemma c5_frequently_jump_step :
    ∃ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) := by
  rw [Filter.frequently_atTop]
  exact c5_exists_jump_step_above

open Classical in
lemma c5_card_jump_steps_Ico_le (a m : ℕ) :
    ((Finset.Ico a (a + m)).filter (fun k =>
      EuclideanGeometry.minimalDistinctDistances k <
        EuclideanGeometry.minimalDistinctDistances (k + 1))).card ≤
      EuclideanGeometry.minimalDistinctDistances (a + m) -
        EuclideanGeometry.minimalDistinctDistances a := by
  induction m with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, Nat.zero_le]
  | succ m ih =>
    have hIco : Finset.Ico a (a + (m + 1)) = insert (a + m) (Finset.Ico a (a + m)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + m ∉ Finset.Ico a (a + m) := by
      simp only [Finset.mem_Ico]
      omega
    have hmono1 : EuclideanGeometry.minimalDistinctDistances a ≤
        EuclideanGeometry.minimalDistinctDistances (a + m) :=
      c5_minimalDistinctDistances_mono (Nat.le_add_right a m)
    have hstep : EuclideanGeometry.minimalDistinctDistances (a + m) ≤
        EuclideanGeometry.minimalDistinctDistances (a + m + 1) :=
      c2_minimalDistinctDistances_mono_step (a + m)
    have hadd : a + (m + 1) = a + m + 1 := by omega
    rw [hIco, Finset.filter_insert]
    split_ifs with hlt
    · have hnotmem' : a + m ∉ (Finset.Ico a (a + m)).filter (fun k =>
          EuclideanGeometry.minimalDistinctDistances k <
            EuclideanGeometry.minimalDistinctDistances (k + 1)) :=
        fun h => hnotmem (Finset.mem_of_mem_filter _ h)
      rw [Finset.card_insert_of_notMem hnotmem', hadd]
      omega
    · rw [hadd]
      omega

open Classical in
lemma c5_eventually_not_unique_iff_jump_steps :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔
      (∀ᶠ n : ℕ in Filter.atTop,
        EuclideanGeometry.minimalDistinctDistances n <
          EuclideanGeometry.minimalDistinctDistances (n + 1) →
            ¬ Erdos91.UniqueMinimizer n) := by
  constructor
  · intro h
    filter_upwards [h] with n hn _
    exact hn
  · intro h
    rw [Filter.eventually_atTop] at h ⊢
    rcases h with ⟨N, hN⟩
    refine ⟨max N 25000, ?_⟩
    intro n hn
    have hstep := c2_minimalDistinctDistances_mono_step n
    rcases eq_or_lt_of_le hstep with hflat | hjump
    · exact c4_not_unique_at_flat_step n (le_trans (le_max_right N 25000) hn) hflat
    · exact hN n (le_trans (le_max_left N 25000) hn) hjump

open Classical in
lemma c5_optimal_not_cocircular
    (m : ℕ) (hm : 25000 ≤ m)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : Erdos91.IsOptimal P m)
    (μ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (hR : 0 < R) :
    ¬ (∀ q ∈ P, dist q μ = R) := by
  intro hC
  have hcard : 1 ≤ P.card := by have := hP.1; omega
  have hlow := c2_circle_distinctDistances_lower P μ R hR hC hcard
  have hub := c3_hex_lattice_upper_bound m hm
  have h1 : P.card = m := hP.1
  have h2 : distinctDistances P = EuclideanGeometry.minimalDistinctDistances m := hP.2
  omega

open Classical in
lemma c5_sum_dist_sq_insert
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∉ S) :
    ∑ x ∈ insert z S, ∑ y ∈ insert z S, dist x y ^ 2 =
      (∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2) + 2 * ∑ a ∈ S, dist z a ^ 2 := by
  rw [Finset.sum_insert hz]
  rw [Finset.sum_insert hz]
  have h0 : dist z z ^ 2 = 0 := by rw [dist_self]; norm_num
  rw [h0, zero_add]
  have hinner : ∑ x ∈ S, ∑ y ∈ insert z S, dist x y ^ 2 =
      (∑ x ∈ S, dist z x ^ 2) + ∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2 := by
    have h1 : ∀ x ∈ S, ∑ y ∈ insert z S, dist x y ^ 2 =
        dist z x ^ 2 + ∑ y ∈ S, dist x y ^ 2 := by
      intro x _
      rw [Finset.sum_insert hz, dist_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  rw [hinner]
  ring

open Classical in
lemma c5_sum_dist_sq_swap
    (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A) (hq : q ∉ A) :
    (∑ x ∈ insert q (A.erase p), ∑ y ∈ insert q (A.erase p), dist x y ^ 2) +
        2 * ∑ a ∈ A.erase p, dist p a ^ 2 =
      (∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2) +
        2 * ∑ a ∈ A.erase p, dist q a ^ 2 := by
  have hp' : p ∉ A.erase p := Finset.notMem_erase p A
  have hq' : q ∉ A.erase p := fun h => hq (Finset.mem_of_mem_erase h)
  have hA := c5_sum_dist_sq_insert (A.erase p) p hp'
  rw [Finset.insert_erase hp] at hA
  have hB := c5_sum_dist_sq_insert (A.erase p) q hq'
  linarith

open Classical in
lemma c5_jump_step_extension_maximal
    (n : ℕ)
    (hjump : EuclideanGeometry.minimalDistinctDistances n <
             EuclideanGeometry.minimalDistinctDistances (n + 1))
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (hA : Erdos91.IsOptimal A n)
    (q : EuclideanSpace ℝ (Fin 2)) (hq : q ∉ A) :
    ∃ a ∈ A, dist q a ∉ distanceSet A := by
  by_contra h
  push Not at h
  have hsub : distanceSet (insert q A) ⊆ distanceSet A := by
    intro d hd
    rcases (c5_mem_distanceSet (insert q A) d).mp hd with ⟨x, hx, y, hy, hxy, rfl⟩
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · rcases Finset.mem_insert.mp hy with rfl | hyA
      · exact absurd rfl hxy
      · exact h y hyA
    · rcases Finset.mem_insert.mp hy with rfl | hyA
      · rw [dist_comm]
        exact h x hxA
      · exact (c5_mem_distanceSet A (dist x y)).mpr ⟨x, hxA, y, hyA, hxy, rfl⟩
  have hle1 : distinctDistances (insert q A) ≤ distinctDistances A :=
    Finset.card_le_card hsub
  have hcard : (insert q A).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hq, hA.1]
  have hle2 : EuclideanGeometry.minimalDistinctDistances (n + 1) ≤ distinctDistances (insert q A) :=
    c1_minimalDistinctDistances_le hcard
  have hopt : distinctDistances A = EuclideanGeometry.minimalDistinctDistances n := hA.2
  omega

open Classical in
lemma c5_jump_step_strict_distinctDistances_of_ssubset
    (n : ℕ)
    (hjump : EuclideanGeometry.minimalDistinctDistances n <
             EuclideanGeometry.minimalDistinctDistances (n + 1))
    (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : Erdos91.IsOptimal A n) (hss : A ⊂ B) :
    distinctDistances A < distinctDistances B := by
  rcases Finset.exists_of_ssubset hss with ⟨q, hqB, hqA⟩
  have hsub : insert q A ⊆ B := Finset.insert_subset hqB hss.subset
  have hcard : (insert q A).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hqA, hA.1]
  have hle1 : EuclideanGeometry.minimalDistinctDistances (n + 1) ≤ distinctDistances (insert q A) :=
    c1_minimalDistinctDistances_le hcard
  have hle2 : distinctDistances (insert q A) ≤ distinctDistances B :=
    c1_distinctDistances_mono hsub
  have hopt : distinctDistances A = EuclideanGeometry.minimalDistinctDistances n := hA.2
  omega

open Classical in
lemma c5_isOptimal_of_swap_distanceSet_subset
    (n : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (hA : Erdos91.IsOptimal A n)
    (p q : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A) (hq : q ∉ A)
    (hdist : ∀ a ∈ A.erase p, dist q a ∈ distanceSet A) :
    Erdos91.IsOptimal (insert q (A.erase p)) n := by
  have hq' : q ∉ A.erase p := fun h => hq (Finset.mem_of_mem_erase h)
  have hcard : (insert q (A.erase p)).card = n := by
    rw [Finset.card_insert_of_notMem hq', Finset.card_erase_of_mem hp]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨p, hp⟩
    have hAc : A.card = n := hA.1
    omega
  have hsub : distanceSet (insert q (A.erase p)) ⊆ distanceSet A := by
    intro d hd
    rcases (c5_mem_distanceSet (insert q (A.erase p)) d).mp hd with ⟨x, hx, y, hy, hxy, rfl⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact hdist y hy'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · rw [dist_comm]
        exact hdist x hx'
      · exact (c5_mem_distanceSet A (dist x y)).mpr
          ⟨x, Finset.mem_of_mem_erase hx', y, Finset.mem_of_mem_erase hy', hxy, rfl⟩
  have hle1 : distinctDistances (insert q (A.erase p)) ≤ distinctDistances A :=
    Finset.card_le_card hsub
  have hle2 : EuclideanGeometry.minimalDistinctDistances n ≤
      distinctDistances (insert q (A.erase p)) :=
    c1_minimalDistinctDistances_le hcard
  have hopt : distinctDistances A = EuclideanGeometry.minimalDistinctDistances n := hA.2
  refine ⟨hcard, ?_⟩
  omega

open Classical in
lemma c5_not_unique_of_swap_same_diam_sum_ne
    (n : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (hA : Erdos91.IsOptimal A n)
    (p q : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A) (hq : q ∉ A)
    (hdist : ∀ a ∈ A.erase p, dist q a ∈ distanceSet A)
    (D : ℝ) (hD : 0 < D)
    (hdA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = D ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (hdB : ∃ b₁ ∈ insert q (A.erase p), ∃ b₂ ∈ insert q (A.erase p),
      dist b₁ b₂ = D ∧ ∀ x ∈ insert q (A.erase p), ∀ y ∈ insert q (A.erase p), dist x y ≤ D)
    (hsum_ne : ∑ a ∈ A.erase p, dist q a ^ 2 ≠ ∑ a ∈ A.erase p, dist p a ^ 2) :
    ¬ Erdos91.UniqueMinimizer n := by
  have hB : Erdos91.IsOptimal (insert q (A.erase p)) n :=
    c5_isOptimal_of_swap_distanceSet_subset n A hA p q hp hq hdist
  have hswap := c5_sum_dist_sq_swap A p q hp hq
  have hne : D ^ 2 * (∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2) ≠
      D ^ 2 * (∑ x ∈ insert q (A.erase p), ∑ y ∈ insert q (A.erase p), dist x y ^ 2) := by
    intro heq
    have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hD)
    have hS : ∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2 =
        ∑ x ∈ insert q (A.erase p), ∑ y ∈ insert q (A.erase p), dist x y ^ 2 :=
      mul_left_cancel₀ hD2 heq
    apply hsum_ne
    linarith
  have hnsim : ¬ Erdos91.DilationEquivSimilar A (insert q (A.erase p)) :=
    c5_not_similar_of_moment_ratio_ne A (insert q (A.erase p)) D D hdA hdB hne
  intro huniq
  exact hnsim (huniq A (insert q (A.erase p)) hA hB)

open Classical in
lemma c5_not_unique_of_swap_card_le_moment_ne
    (n : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (hA : Erdos91.IsOptimal A n)
    (p q : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A) (hq : q ∉ A)
    (hcard_le : distinctDistances (insert q (A.erase p)) ≤ distinctDistances A)
    (dA dB : ℝ)
    (hdA : ∃ a₁ ∈ A, ∃ a₂ ∈ A, dist a₁ a₂ = dA ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dA)
    (hdB : ∃ b₁ ∈ insert q (A.erase p), ∃ b₂ ∈ insert q (A.erase p),
      dist b₁ b₂ = dB ∧ ∀ x ∈ insert q (A.erase p), ∀ y ∈ insert q (A.erase p), dist x y ≤ dB)
    (hne : dB ^ 2 * (∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2) ≠
           dA ^ 2 * (∑ x ∈ insert q (A.erase p), ∑ y ∈ insert q (A.erase p), dist x y ^ 2)) :
    ¬ Erdos91.UniqueMinimizer n := by
  have hq' : q ∉ A.erase p := fun h => hq (Finset.mem_of_mem_erase h)
  have hcard : (insert q (A.erase p)).card = n := by
    rw [Finset.card_insert_of_notMem hq', Finset.card_erase_of_mem hp]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨p, hp⟩
    have hAc : A.card = n := hA.1
    omega
  have hle2 : EuclideanGeometry.minimalDistinctDistances n ≤
      distinctDistances (insert q (A.erase p)) :=
    c1_minimalDistinctDistances_le hcard
  have hopt : distinctDistances A = EuclideanGeometry.minimalDistinctDistances n := hA.2
  have hB : Erdos91.IsOptimal (insert q (A.erase p)) n := ⟨hcard, by omega⟩
  have hnsim : ¬ Erdos91.DilationEquivSimilar A (insert q (A.erase p)) :=
    c5_not_similar_of_moment_ratio_ne A (insert q (A.erase p)) dA dB hdA hdB hne
  intro huniq
  exact hnsim (huniq A (insert q (A.erase p)) hA hB)

lemma c5_dist_sq_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma c5_no_equidistant_four
    (a b c e : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (hd : 0 < d)
    (hab : dist a b = d) (hac : dist a c = d) (hae : dist a e = d)
    (hbc : dist b c = d) (hbe : dist b e = d) (hce : dist c e = d) :
    False := by
  set u0 : ℝ := b 0 - a 0
  set u1 : ℝ := b 1 - a 1
  set v0 : ℝ := c 0 - a 0
  set v1 : ℝ := c 1 - a 1
  set w0 : ℝ := e 0 - a 0
  set w1 : ℝ := e 1 - a 1
  have hu : u0 ^ 2 + u1 ^ 2 = d ^ 2 := by
    have h := c5_dist_sq_fin2 b a
    rw [dist_comm, hab] at h
    linarith
  have hv : v0 ^ 2 + v1 ^ 2 = d ^ 2 := by
    have h := c5_dist_sq_fin2 c a
    rw [dist_comm, hac] at h
    linarith
  have hw : w0 ^ 2 + w1 ^ 2 = d ^ 2 := by
    have h := c5_dist_sq_fin2 e a
    rw [dist_comm, hae] at h
    linarith
  have hbc2 : (u0 - v0) ^ 2 + (u1 - v1) ^ 2 = d ^ 2 := by
    have h := c5_dist_sq_fin2 b c
    rw [hbc] at h
    have h0 : u0 - v0 = b 0 - c 0 := by ring
    have h1 : u1 - v1 = b 1 - c 1 := by ring
    rw [h0, h1]
    linarith
  have hbe2 : (u0 - w0) ^ 2 + (u1 - w1) ^ 2 = d ^ 2 := by
    have h := c5_dist_sq_fin2 b e
    rw [hbe] at h
    have h0 : u0 - w0 = b 0 - e 0 := by ring
    have h1 : u1 - w1 = b 1 - e 1 := by ring
    rw [h0, h1]
    linarith
  have hce2 : (v0 - w0) ^ 2 + (v1 - w1) ^ 2 = d ^ 2 := by
    have h := c5_dist_sq_fin2 c e
    rw [hce] at h
    have h0 : v0 - w0 = c 0 - e 0 := by ring
    have h1 : v1 - w1 = c 1 - e 1 := by ring
    rw [h0, h1]
    linarith
  have huv : u0 * v0 + u1 * v1 = d ^ 2 / 2 := by linarith
  have huw : u0 * w0 + u1 * w1 = d ^ 2 / 2 := by linarith
  have hvw : v0 * w0 + v1 * w1 = d ^ 2 / 2 := by linarith
  have hgram :
      (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) * (w0 ^ 2 + w1 ^ 2) +
        2 * (u0 * v0 + u1 * v1) * (v0 * w0 + v1 * w1) * (u0 * w0 + u1 * w1) -
        (u0 ^ 2 + u1 ^ 2) * (v0 * w0 + v1 * w1) ^ 2 -
        (v0 ^ 2 + v1 ^ 2) * (u0 * w0 + u1 * w1) ^ 2 -
        (w0 ^ 2 + w1 ^ 2) * (u0 * v0 + u1 * v1) ^ 2 = 0 := by
    ring
  rw [hu, hv, hw, huv, huw, hvw] at hgram
  have hd6 : d ^ 6 = 0 := by linarith
  have hpos : 0 < d ^ 6 := pow_pos hd 6
  linarith

open Classical in
lemma c5_probe_distinctDistances_eq
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    distinctDistances A = (distanceSet A).card := by
  rfl

open Classical in
lemma c5_probe_isOptimal_def
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    Erdos91.IsOptimal A n ↔
      A.card = n ∧ distinctDistances A = EuclideanGeometry.minimalDistinctDistances n := by
  rfl

lemma c5_probe_eucl (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma c6_distanceSet_erase_subset (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) :
    distanceSet (P.erase u) ⊆ distanceSet P := by
  intro d hd
  rw [c5_mem_distanceSet] at hd ⊢
  rcases hd with ⟨x, hx, y, hy, hxy, rfl⟩
  exact ⟨x, Finset.mem_of_mem_erase hx, y, Finset.mem_of_mem_erase hy, hxy, rfl⟩

lemma c6_minimalDistinctDistances_le (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanGeometry.minimalDistinctDistances A.card ≤ distinctDistances A := by
  exact Nat.sInf_le ⟨A, rfl, rfl⟩

lemma c6_isOptimal_of_distinctDistances_le (n : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : A.card = n)
    (hle : distinctDistances A ≤ EuclideanGeometry.minimalDistinctDistances n) :
    Erdos91.IsOptimal A n := by
  rw [c5_probe_isOptimal_def]
  refine ⟨hcard, le_antisymm hle ?_⟩
  simpa [hcard] using c6_minimalDistinctDistances_le A

noncomputable def c6_pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

lemma c6_pt_apply_zero (x y : ℝ) : c6_pt x y 0 = x := rfl

lemma c6_pt_apply_one (x y : ℝ) : c6_pt x y 1 = y := rfl

lemma c6_pt_ne_of_zero {x1 y1 x2 y2 : ℝ} (h : x1 ≠ x2) : c6_pt x1 y1 ≠ c6_pt x2 y2 := by
  intro heq
  exact h (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) heq)

lemma c6_pt_ne_of_one {x1 y1 x2 y2 : ℝ} (h : y1 ≠ y2) : c6_pt x1 y1 ≠ c6_pt x2 y2 := by
  intro heq
  exact h (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) heq)

lemma c6_dist_eq_of_sq {p q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (hd : 0 ≤ d)
    (hsq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = d ^ 2) : dist p q = d := by
  have h1 : dist p q ^ 2 = d ^ 2 := by rw [c5_dist_sq_fin2, hsq]
  have h2 : 0 ≤ dist p q := dist_nonneg
  nlinarith

noncomputable def c6_p0 : EuclideanSpace ℝ (Fin 2) := c6_pt 0 0

noncomputable def c6_p1 : EuclideanSpace ℝ (Fin 2) := c6_pt 6 0

noncomputable def c6_p2 : EuclideanSpace ℝ (Fin 2) := c6_pt 3 (3 * Real.sqrt 3)

noncomputable def c6_p3 : EuclideanSpace ℝ (Fin 2) := c6_pt 3 (-(3 * Real.sqrt 3))

noncomputable def c6_p4 : EuclideanSpace ℝ (Fin 2) := c6_pt 3 (Real.sqrt 3)

lemma c6_sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma c6_sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma c6_two_sqrt3_lt_six : 2 * Real.sqrt 3 < 6 := by nlinarith [c6_sqrt3_pos, c6_sqrt3_sq]

lemma c6_six_lt_four_sqrt3 : 6 < 4 * Real.sqrt 3 := by nlinarith [c6_sqrt3_pos, c6_sqrt3_sq]

lemma c6_four_sqrt3_lt_six_sqrt3 : 4 * Real.sqrt 3 < 6 * Real.sqrt 3 := by linarith [c6_sqrt3_pos]

lemma c6_p0_ne_p1 : c6_p0 ≠ c6_p1 := c6_pt_ne_of_zero (by norm_num)

lemma c6_p0_ne_p2 : c6_p0 ≠ c6_p2 := c6_pt_ne_of_zero (by norm_num)

lemma c6_p0_ne_p3 : c6_p0 ≠ c6_p3 := c6_pt_ne_of_zero (by norm_num)

lemma c6_p0_ne_p4 : c6_p0 ≠ c6_p4 := c6_pt_ne_of_zero (by norm_num)

lemma c6_p1_ne_p2 : c6_p1 ≠ c6_p2 := c6_pt_ne_of_zero (by norm_num)

lemma c6_p1_ne_p3 : c6_p1 ≠ c6_p3 := c6_pt_ne_of_zero (by norm_num)

lemma c6_p1_ne_p4 : c6_p1 ≠ c6_p4 := c6_pt_ne_of_zero (by norm_num)

lemma c6_p2_ne_p3 : c6_p2 ≠ c6_p3 := c6_pt_ne_of_one (by linarith [c6_sqrt3_pos])

lemma c6_p2_ne_p4 : c6_p2 ≠ c6_p4 := c6_pt_ne_of_one (by linarith [c6_sqrt3_pos])

lemma c6_p3_ne_p4 : c6_p3 ≠ c6_p4 := c6_pt_ne_of_one (by linarith [c6_sqrt3_pos])

lemma c6_d01 : dist c6_p0 c6_p1 = 6 := by
  apply c6_dist_eq_of_sq (by norm_num)
  simp only [c6_p0, c6_p1, c6_pt_apply_zero, c6_pt_apply_one]; norm_num

lemma c6_d02 : dist c6_p0 c6_p2 = 6 := by
  apply c6_dist_eq_of_sq (by norm_num)
  simp only [c6_p0, c6_p2, c6_pt_apply_zero, c6_pt_apply_one]
  nlinarith [c6_sqrt3_sq]

lemma c6_d12 : dist c6_p1 c6_p2 = 6 := by
  apply c6_dist_eq_of_sq (by norm_num)
  simp only [c6_p1, c6_p2, c6_pt_apply_zero, c6_pt_apply_one]
  nlinarith [c6_sqrt3_sq]

lemma c6_d03 : dist c6_p0 c6_p3 = 6 := by
  apply c6_dist_eq_of_sq (by norm_num)
  simp only [c6_p0, c6_p3, c6_pt_apply_zero, c6_pt_apply_one]
  nlinarith [c6_sqrt3_sq]

lemma c6_d13 : dist c6_p1 c6_p3 = 6 := by
  apply c6_dist_eq_of_sq (by norm_num)
  simp only [c6_p1, c6_p3, c6_pt_apply_zero, c6_pt_apply_one]
  nlinarith [c6_sqrt3_sq]

lemma c6_d23 : dist c6_p2 c6_p3 = 6 * Real.sqrt 3 := by
  apply c6_dist_eq_of_sq (by linarith [c6_sqrt3_pos])
  simp only [c6_p2, c6_p3, c6_pt_apply_zero, c6_pt_apply_one]
  nlinarith [c6_sqrt3_sq]

lemma c6_d04 : dist c6_p0 c6_p4 = 2 * Real.sqrt 3 := by
  apply c6_dist_eq_of_sq (by linarith [c6_sqrt3_pos])
  simp only [c6_p0, c6_p4, c6_pt_apply_zero, c6_pt_apply_one]
  nlinarith [c6_sqrt3_sq]

lemma c6_d14 : dist c6_p1 c6_p4 = 2 * Real.sqrt 3 := by
  apply c6_dist_eq_of_sq (by linarith [c6_sqrt3_pos])
  simp only [c6_p1, c6_p4, c6_pt_apply_zero, c6_pt_apply_one]
  nlinarith [c6_sqrt3_sq]

lemma c6_d24 : dist c6_p2 c6_p4 = 2 * Real.sqrt 3 := by
  apply c6_dist_eq_of_sq (by linarith [c6_sqrt3_pos])
  simp only [c6_p2, c6_p4, c6_pt_apply_zero, c6_pt_apply_one]
  nlinarith [c6_sqrt3_sq]

lemma c6_d34 : dist c6_p3 c6_p4 = 4 * Real.sqrt 3 := by
  apply c6_dist_eq_of_sq (by linarith [c6_sqrt3_pos])
  simp only [c6_p3, c6_p4, c6_pt_apply_zero, c6_pt_apply_one]
  nlinarith [c6_sqrt3_sq]

noncomputable def c6_P5 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {c6_p0, c6_p1, c6_p2, c6_p3, c6_p4}

noncomputable def c6_A4 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {c6_p0, c6_p1, c6_p2, c6_p4}

noncomputable def c6_B4 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {c6_p0, c6_p1, c6_p2, c6_p3}

lemma c6_P5_card : c6_P5.card = 5 := by
  unfold c6_P5
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact c6_p3_ne_p4
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨c6_p2_ne_p3, c6_p2_ne_p4⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨c6_p1_ne_p2, c6_p1_ne_p3, c6_p1_ne_p4⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨c6_p0_ne_p1, c6_p0_ne_p2, c6_p0_ne_p3, c6_p0_ne_p4⟩

lemma c6_A4_card : c6_A4.card = 4 := by
  unfold c6_A4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact c6_p2_ne_p4
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨c6_p1_ne_p2, c6_p1_ne_p4⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨c6_p0_ne_p1, c6_p0_ne_p2, c6_p0_ne_p4⟩

lemma c6_P5_erase_p3 : c6_P5.erase c6_p3 = c6_A4 := by
  ext x
  simp only [c6_P5, c6_A4, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (hne rfl).elim
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨c6_p0_ne_p3, Or.inl rfl⟩
    · exact ⟨c6_p1_ne_p3, Or.inr (Or.inl rfl)⟩
    · exact ⟨c6_p2_ne_p3, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨c6_p3_ne_p4.symm, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

lemma c6_P5_erase_p4 : c6_P5.erase c6_p4 = c6_B4 := by
  ext x
  simp only [c6_P5, c6_B4, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact (hne rfl).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨c6_p0_ne_p4, Or.inl rfl⟩
    · exact ⟨c6_p1_ne_p4, Or.inr (Or.inl rfl)⟩
    · exact ⟨c6_p2_ne_p4, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨c6_p3_ne_p4, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

lemma c6_distanceSet_A4 : distanceSet c6_A4 = {2 * Real.sqrt 3, 6} := by
  ext d
  rw [c5_mem_distanceSet]
  simp only [c6_A4, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim
      | exact Or.inr c6_d01
      | exact Or.inr (by rw [dist_comm]; exact c6_d01)
      | exact Or.inr c6_d02
      | exact Or.inr (by rw [dist_comm]; exact c6_d02)
      | exact Or.inr c6_d12
      | exact Or.inr (by rw [dist_comm]; exact c6_d12)
      | exact Or.inl c6_d04
      | exact Or.inl (by rw [dist_comm]; exact c6_d04)
      | exact Or.inl c6_d14
      | exact Or.inl (by rw [dist_comm]; exact c6_d14)
      | exact Or.inl c6_d24
      | exact Or.inl (by rw [dist_comm]; exact c6_d24)
  · rintro (rfl | rfl)
    · exact ⟨c6_p0, Or.inl rfl, c6_p4, Or.inr (Or.inr (Or.inr rfl)), c6_p0_ne_p4, c6_d04⟩
    · exact ⟨c6_p0, Or.inl rfl, c6_p1, Or.inr (Or.inl rfl), c6_p0_ne_p1, c6_d01⟩

lemma c6_distanceSet_B4 : distanceSet c6_B4 = {6, 6 * Real.sqrt 3} := by
  ext d
  rw [c5_mem_distanceSet]
  simp only [c6_B4, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim
      | exact Or.inl c6_d01
      | exact Or.inl (by rw [dist_comm]; exact c6_d01)
      | exact Or.inl c6_d02
      | exact Or.inl (by rw [dist_comm]; exact c6_d02)
      | exact Or.inl c6_d12
      | exact Or.inl (by rw [dist_comm]; exact c6_d12)
      | exact Or.inl c6_d03
      | exact Or.inl (by rw [dist_comm]; exact c6_d03)
      | exact Or.inl c6_d13
      | exact Or.inl (by rw [dist_comm]; exact c6_d13)
      | exact Or.inr c6_d23
      | exact Or.inr (by rw [dist_comm]; exact c6_d23)
  · rintro (rfl | rfl)
    · exact ⟨c6_p0, Or.inl rfl, c6_p1, Or.inr (Or.inl rfl), c6_p0_ne_p1, c6_d01⟩
    · exact ⟨c6_p2, Or.inr (Or.inr (Or.inl rfl)), c6_p3, Or.inr (Or.inr (Or.inr rfl)),
        c6_p2_ne_p3, c6_d23⟩

lemma c6_distanceSet_P5 :
    distanceSet c6_P5 = {2 * Real.sqrt 3, 6, 4 * Real.sqrt 3, 6 * Real.sqrt 3} := by
  ext d
  rw [c5_mem_distanceSet]
  simp only [c6_P5, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim
      | exact Or.inr (Or.inl c6_d01)
      | exact Or.inr (Or.inl (by rw [dist_comm]; exact c6_d01))
      | exact Or.inr (Or.inl c6_d02)
      | exact Or.inr (Or.inl (by rw [dist_comm]; exact c6_d02))
      | exact Or.inr (Or.inl c6_d12)
      | exact Or.inr (Or.inl (by rw [dist_comm]; exact c6_d12))
      | exact Or.inr (Or.inl c6_d03)
      | exact Or.inr (Or.inl (by rw [dist_comm]; exact c6_d03))
      | exact Or.inr (Or.inl c6_d13)
      | exact Or.inr (Or.inl (by rw [dist_comm]; exact c6_d13))
      | exact Or.inr (Or.inr (Or.inr c6_d23))
      | exact Or.inr (Or.inr (Or.inr (by rw [dist_comm]; exact c6_d23)))
      | exact Or.inl c6_d04
      | exact Or.inl (by rw [dist_comm]; exact c6_d04)
      | exact Or.inl c6_d14
      | exact Or.inl (by rw [dist_comm]; exact c6_d14)
      | exact Or.inl c6_d24
      | exact Or.inl (by rw [dist_comm]; exact c6_d24)
      | exact Or.inr (Or.inr (Or.inl c6_d34))
      | exact Or.inr (Or.inr (Or.inl (by rw [dist_comm]; exact c6_d34)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨c6_p0, Or.inl rfl, c6_p4, Or.inr (Or.inr (Or.inr (Or.inr rfl))), c6_p0_ne_p4, c6_d04⟩
    · exact ⟨c6_p0, Or.inl rfl, c6_p1, Or.inr (Or.inl rfl), c6_p0_ne_p1, c6_d01⟩
    · exact ⟨c6_p3, Or.inr (Or.inr (Or.inr (Or.inl rfl))), c6_p4,
        Or.inr (Or.inr (Or.inr (Or.inr rfl))), c6_p3_ne_p4, c6_d34⟩
    · exact ⟨c6_p2, Or.inr (Or.inr (Or.inl rfl)), c6_p3,
        Or.inr (Or.inr (Or.inr (Or.inl rfl))), c6_p2_ne_p3, c6_d23⟩

lemma c6_distinctDistances_A4 : distinctDistances c6_A4 = 2 := by
  rw [c5_probe_distinctDistances_eq, c6_distanceSet_A4, Finset.card_pair]
  linarith [c6_two_sqrt3_lt_six]

lemma c6_distinctDistances_B4 : distinctDistances c6_B4 = 2 := by
  rw [c5_probe_distinctDistances_eq, c6_distanceSet_B4, Finset.card_pair]
  linarith [c6_six_lt_four_sqrt3, c6_four_sqrt3_lt_six_sqrt3]

lemma c6_distinctDistances_P5 : distinctDistances c6_P5 = 4 := by
  rw [c5_probe_distinctDistances_eq, c6_distanceSet_P5]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; linarith [c6_four_sqrt3_lt_six_sqrt3]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> linarith [c6_six_lt_four_sqrt3, c6_four_sqrt3_lt_six_sqrt3]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [c6_two_sqrt3_lt_six, c6_six_lt_four_sqrt3, c6_four_sqrt3_lt_six_sqrt3]

lemma c6_not_similar_A4_B4 : ¬ Erdos91.DilationEquivSimilar c6_A4 c6_B4 := by
  apply c5_not_similar_of_diam_pair_card_ne c6_A4 c6_B4 6 (6 * Real.sqrt 3)
  · refine ⟨c6_p0, by simp [c6_A4], c6_p1, by simp [c6_A4], c6_d01, fun x hx y hy => ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp only [dist_self]; norm_num
    · have hd : dist x y ∈ distanceSet c6_A4 :=
        (c5_mem_distanceSet c6_A4 _).2 ⟨x, hx, y, hy, hxy, rfl⟩
      rw [c6_distanceSet_A4] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h | h <;> linarith [c6_two_sqrt3_lt_six]
  · refine ⟨c6_p2, by simp [c6_B4], c6_p3, by simp [c6_B4], c6_d23, fun x hx y hy => ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp only [dist_self]; linarith [c6_sqrt3_pos]
    · have hd : dist x y ∈ distanceSet c6_B4 :=
        (c5_mem_distanceSet c6_B4 _).2 ⟨x, hx, y, hy, hxy, rfl⟩
      rw [c6_distanceSet_B4] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h | h <;> linarith [c6_six_lt_four_sqrt3, c6_four_sqrt3_lt_six_sqrt3]
  · have hA_ge : 3 ≤ ((c6_A4 ×ˢ c6_A4).filter (fun p => dist p.1 p.2 = 6)).card := by
      have hsub : ({(c6_p0, c6_p1), (c6_p1, c6_p0), (c6_p0, c6_p2)} :
          Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ⊆
          (c6_A4 ×ˢ c6_A4).filter (fun p => dist p.1 p.2 = 6) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rw [Finset.mem_filter, Finset.mem_product]
        rcases hp with rfl | rfl | rfl
        · exact ⟨⟨by simp [c6_A4], by simp [c6_A4]⟩, c6_d01⟩
        · exact ⟨⟨by simp [c6_A4], by simp [c6_A4]⟩, by rw [dist_comm]; exact c6_d01⟩
        · exact ⟨⟨by simp [c6_A4], by simp [c6_A4]⟩, c6_d02⟩
      have hcard3 : ({(c6_p0, c6_p1), (c6_p1, c6_p0), (c6_p0, c6_p2)} :
          Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
          intro h; exact (c6_p0_ne_p1 h.symm).elim
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
          exact ⟨fun h _ => c6_p0_ne_p1 h, fun _ h => c6_p1_ne_p2 h⟩
      calc 3 = _ := hcard3.symm
        _ ≤ _ := Finset.card_le_card hsub
    have hB_eq : ((c6_B4 ×ˢ c6_B4).filter (fun p => dist p.1 p.2 = 6 * Real.sqrt 3)) =
        {(c6_p2, c6_p3), (c6_p3, c6_p2)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, c6_B4, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hdist⟩
        have hlt : (6 : ℝ) < 6 * Real.sqrt 3 := by
          linarith [c6_six_lt_four_sqrt3, c6_four_sqrt3_lt_six_sqrt3]
        have hpos : (0 : ℝ) < 6 * Real.sqrt 3 := by linarith [c6_sqrt3_pos]
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        all_goals first
          | exact Or.inl ⟨rfl, rfl⟩
          | exact Or.inr ⟨rfl, rfl⟩
          | (rw [dist_self] at hdist; linarith)
          | (rw [c6_d01] at hdist; linarith)
          | (rw [dist_comm, c6_d01] at hdist; linarith)
          | (rw [c6_d02] at hdist; linarith)
          | (rw [dist_comm, c6_d02] at hdist; linarith)
          | (rw [c6_d12] at hdist; linarith)
          | (rw [dist_comm, c6_d12] at hdist; linarith)
          | (rw [c6_d03] at hdist; linarith)
          | (rw [dist_comm, c6_d03] at hdist; linarith)
          | (rw [c6_d13] at hdist; linarith)
          | (rw [dist_comm, c6_d13] at hdist; linarith)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩, c6_d23⟩
        · exact ⟨⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl))⟩,
            by rw [dist_comm]; exact c6_d23⟩
    have hB_card : ((c6_B4 ×ˢ c6_B4).filter (fun p => dist p.1 p.2 = 6 * Real.sqrt 3)).card = 2 := by
      rw [hB_eq, Finset.card_pair]
      intro h
      exact c6_p2_ne_p3 (congrArg Prod.fst h)
    omega

lemma c7_not_distanceSet_insert_subset_of_jump_step
    {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hcard : A.card = n)
    (hopt : distinctDistances A = EuclideanGeometry.minimalDistinctDistances n)
    (hjump : EuclideanGeometry.minimalDistinctDistances n <
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (hx : x ∉ A) :
    ¬ distanceSet (insert x A) ⊆ distanceSet A := by
  intro hsub
  have hle1 : distinctDistances (insert x A) ≤ distinctDistances A :=
    Finset.card_le_card hsub
  have hcard' : (insert x A).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hx, hcard]
  have hle2 : EuclideanGeometry.minimalDistinctDistances (n + 1) ≤
      distinctDistances (insert x A) :=
    c1_minimalDistinctDistances_le hcard'
  omega

lemma c7_exists_new_dist_of_jump_step
    {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hcard : A.card = n)
    (hopt : distinctDistances A = EuclideanGeometry.minimalDistinctDistances n)
    (hjump : EuclideanGeometry.minimalDistinctDistances n <
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (hx : x ∉ A) :
    ∃ y ∈ A, dist x y ∉ distanceSet A := by
  by_contra hall
  push Not at hall
  apply c7_not_distanceSet_insert_subset_of_jump_step hcard hopt hjump hx
  intro d hd
  simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists] at hd
  rcases hd with ⟨a, b, ⟨ha, hb, hne⟩, rfl⟩
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact False.elim (hne rfl)
    · exact hall b hb
  · rcases hb with rfl | hb
    · rw [dist_comm]
      exact hall a ha
    · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, rfl⟩

lemma c7_exists_flat_step_of_lt_half
    {N : ℕ}
    (hbound : ∀ n ≥ N, 2 * EuclideanGeometry.minimalDistinctDistances n < n)
    (hmono : ∀ n, EuclideanGeometry.minimalDistinctDistances n ≤
      EuclideanGeometry.minimalDistinctDistances (n + 1)) :
    ∀ M ≥ N, ∃ n, M ≤ n ∧ n ≤ 2 * M + 2 ∧
      EuclideanGeometry.minimalDistinctDistances (n + 1) =
        EuclideanGeometry.minimalDistinctDistances n := by
  intro M hMN
  by_contra hno
  push Not at hno
  have hstep : ∀ k ≤ M + 3,
      EuclideanGeometry.minimalDistinctDistances M + k ≤
        EuclideanGeometry.minimalDistinctDistances (M + k) := by
    intro k hk
    induction k with
    | zero => simp only [add_zero, le_refl]
    | succ k ih =>
      have hne : EuclideanGeometry.minimalDistinctDistances (M + k) ≠
          EuclideanGeometry.minimalDistinctDistances (M + k + 1) :=
        Ne.symm (hno (M + k) (by omega) (by omega))
      have hle : EuclideanGeometry.minimalDistinctDistances (M + k) ≤
          EuclideanGeometry.minimalDistinctDistances (M + k + 1) :=
        hmono (M + k)
      have hih := ih (by omega)
      have heq : M + (k + 1) = M + k + 1 := by omega
      rw [heq]
      omega
  have hbig := hstep (M + 3) (le_refl _)
  have hlt := hbound (2 * M + 3) (by omega)
  have heq : M + (M + 3) = 2 * M + 3 := by omega
  rw [heq] at hbig
  omega

noncomputable def c7_pairCount (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : ℕ :=
  ((A ×ˢ A).filter (fun p => dist p.1 p.2 = d)).card

lemma c7_distanceSet_eq_image_of_dilation
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (hf : ⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2))) = (B : Set (EuclideanSpace ℝ (Fin 2)))) :
    distanceSet B = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) := by
  have hmem : ∀ x ∈ A, f x ∈ B := by
    intro x hx
    have hfx : f x ∈ (⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2)))) := ⟨x, hx, rfl⟩
    rw [hf] at hfx
    exact hfx
  have hpre : ∀ y ∈ B, ∃ x ∈ A, f x = y := by
    intro y hy
    have hy' : y ∈ (⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [hf]
      exact hy
    rcases hy' with ⟨x, hx, hxy⟩
    exact ⟨x, hx, hxy⟩
  ext d
  simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨b₁, b₂, ⟨hb₁, hb₂, hne⟩, rfl⟩
    rcases hpre b₁ hb₁ with ⟨a₁, ha₁, rfl⟩
    rcases hpre b₂ hb₂ with ⟨a₂, ha₂, rfl⟩
    refine ⟨dist a₁ a₂, ⟨a₁, a₂, ⟨ha₁, ha₂, ?_⟩, rfl⟩, ?_⟩
    · intro heq
      exact hne (congrArg f heq)
    · exact (Dilation.dist_eq f a₁ a₂).symm
  · rintro ⟨d', ⟨a₁, a₂, ⟨ha₁, ha₂, hne⟩, rfl⟩, rfl⟩
    refine ⟨f a₁, f a₂, ⟨hmem a₁ ha₁, hmem a₂ ha₂, ?_⟩, Dilation.dist_eq f a₁ a₂⟩
    exact fun heq => hne (f.injective heq)

lemma c7_pairCount_eq_of_dilation
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (hf : ⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2))) = (B : Set (EuclideanSpace ℝ (Fin 2))))
    (d : ℝ) :
    c7_pairCount A d = c7_pairCount B ((Dilation.ratio f : ℝ) * d) := by
  have hmem : ∀ x ∈ A, f x ∈ B := by
    intro x hx
    have hfx : f x ∈ (⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2)))) := ⟨x, hx, rfl⟩
    rw [hf] at hfx
    exact hfx
  have hpre : ∀ y ∈ B, ∃ x ∈ A, f x = y := by
    intro y hy
    have hy' : y ∈ (⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [hf]
      exact hy
    rcases hy' with ⟨x, hx, hxy⟩
    exact ⟨x, hx, hxy⟩
  have hr : (Dilation.ratio f : ℝ) ≠ 0 :=
    (NNReal.coe_pos.mpr (Dilation.ratio_pos f)).ne'
  unfold c7_pairCount
  refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hmem p.1 hp.1.1, hmem p.2 hp.1.2⟩, by rw [Dilation.dist_eq, hp.2]⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (f.injective h.1) (f.injective h.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    rcases hpre q.1 hq.1.1 with ⟨a₁, ha₁, hfa₁⟩
    rcases hpre q.2 hq.1.2 with ⟨a₂, ha₂, hfa₂⟩
    refine ⟨(a₁, a₂), ?_, Prod.ext hfa₁ hfa₂⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨ha₁, ha₂⟩, ?_⟩
    apply mul_left_cancel₀ hr
    rw [← Dilation.dist_eq f a₁ a₂, hfa₁, hfa₂, hq.2]

noncomputable def c7_diamPairCount (A : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  if h : (distanceSet A).Nonempty then
    ((A ×ˢ A).filter (fun p => dist p.1 p.2 = (distanceSet A).max' h)).card
  else 0

lemma c7_diamPairCount_eq_of_similar
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsim : Erdos91.DilationEquivSimilar A B) :
    c7_diamPairCount A = c7_diamPairCount B := by
  rcases hsim with ⟨f, hf⟩
  have hdist : distanceSet B = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) :=
    c7_distanceSet_eq_image_of_dilation f hf
  have hr : 0 < (Dilation.ratio f : ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos f)
  unfold c7_diamPairCount
  by_cases hA : (distanceSet A).Nonempty
  · have hB : (distanceSet B).Nonempty := by
      rw [hdist]
      exact hA.image _
    rw [dite_eq_left hA, dite_eq_left hB]
    have hmax : (distanceSet B).max' hB = (Dilation.ratio f : ℝ) * (distanceSet A).max' hA := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ ?_
        intro d hd
        rw [hdist, Finset.mem_image] at hd
        rcases hd with ⟨d', hd', rfl⟩
        exact mul_le_mul_of_nonneg_left (Finset.le_max' _ _ hd') hr.le
      · refine Finset.le_max' _ _ ?_
        rw [hdist]
        exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hA)
    rw [hmax]
    exact c7_pairCount_eq_of_dilation f hf ((distanceSet A).max' hA)
  · have hB : ¬ (distanceSet B).Nonempty := by
      rw [hdist]
      intro hne
      rcases hne with ⟨y, hy⟩
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, _⟩
      exact hA ⟨x, hx⟩
    rw [dite_eq_right hA, dite_eq_right hB]

lemma c7_not_similar_of_diamPairCount_ne
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (_hA : (distanceSet A).Nonempty) (_hB : (distanceSet B).Nonempty)
    (hne : c7_diamPairCount A ≠ c7_diamPairCount B) :
    ¬ Erdos91.DilationEquivSimilar A B :=
  fun hsim => hne (c7_diamPairCount_eq_of_similar hsim)

noncomputable def c7_minPairCount (A : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  if h : (distanceSet A).Nonempty then
    ((A ×ˢ A).filter (fun p => dist p.1 p.2 = (distanceSet A).min' h)).card
  else 0

lemma c7_minPairCount_eq_of_similar
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsim : Erdos91.DilationEquivSimilar A B) :
    c7_minPairCount A = c7_minPairCount B := by
  rcases hsim with ⟨f, hf⟩
  have hdist : distanceSet B = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) :=
    c7_distanceSet_eq_image_of_dilation f hf
  have hr : 0 < (Dilation.ratio f : ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos f)
  unfold c7_minPairCount
  by_cases hA : (distanceSet A).Nonempty
  · have hB : (distanceSet B).Nonempty := by
      rw [hdist]
      exact hA.image _
    rw [dite_eq_left hA, dite_eq_left hB]
    have hmin : (distanceSet B).min' hB = (Dilation.ratio f : ℝ) * (distanceSet A).min' hA := by
      apply le_antisymm
      · refine Finset.min'_le _ _ ?_
        rw [hdist]
        exact Finset.mem_image_of_mem _ (Finset.min'_mem _ hA)
      · refine Finset.le_min' _ _ _ ?_
        intro d hd
        rw [hdist, Finset.mem_image] at hd
        rcases hd with ⟨d', hd', rfl⟩
        exact mul_le_mul_of_nonneg_left (Finset.min'_le _ _ hd') hr.le
    rw [hmin]
    exact c7_pairCount_eq_of_dilation f hf ((distanceSet A).min' hA)
  · have hB : ¬ (distanceSet B).Nonempty := by
      rw [hdist]
      intro hne
      rcases hne with ⟨y, hy⟩
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, _⟩
      exact hA ⟨x, hx⟩
    rw [dite_eq_right hA, dite_eq_right hB]

lemma c7_not_similar_of_minPairCount_ne
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (_hA : (distanceSet A).Nonempty) (_hB : (distanceSet B).Nonempty)
    (hne : c7_minPairCount A ≠ c7_minPairCount B) :
    ¬ Erdos91.DilationEquivSimilar A B :=
  fun hsim => hne (c7_minPairCount_eq_of_similar hsim)

noncomputable def c7_multiplicityMultiset
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Multiset ℕ :=
  (distanceSet A).val.map (c7_pairCount A)

lemma c7_multiplicityMultiset_eq_of_similar
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsim : Erdos91.DilationEquivSimilar A B) :
    c7_multiplicityMultiset A = c7_multiplicityMultiset B := by
  rcases hsim with ⟨f, hf⟩
  have hdist : distanceSet B = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) :=
    c7_distanceSet_eq_image_of_dilation f hf
  have hr : (Dilation.ratio f : ℝ) ≠ 0 :=
    (NNReal.coe_pos.mpr (Dilation.ratio_pos f)).ne'
  have hinj : Function.Injective (fun d : ℝ => (Dilation.ratio f : ℝ) * d) :=
    mul_right_injective₀ hr
  have hval : (distanceSet B).val =
      (distanceSet A).val.map (fun d => (Dilation.ratio f : ℝ) * d) := by
    rw [hdist, Finset.image_val]
    exact Multiset.Nodup.dedup (Multiset.Nodup.map hinj (distanceSet A).nodup)
  unfold c7_multiplicityMultiset
  rw [hval, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro d _
  exact c7_pairCount_eq_of_dilation f hf d

lemma c7_not_similar_of_multiplicityMultiset_ne
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hne : c7_multiplicityMultiset A ≠ c7_multiplicityMultiset B) :
    ¬ Erdos91.DilationEquivSimilar A B :=
  fun hsim => hne (c7_multiplicityMultiset_eq_of_similar hsim)

lemma c7_target_of_jump_step_not_unique
    (hjump : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ¬ Erdos91.UniqueMinimizer n) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True :=
  iff_true_intro (c5_eventually_not_unique_iff_jump_steps.mpr hjump)

lemma c7_target_of_jump_step_multiplicity_ne
    (hsep : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧
        c7_multiplicityMultiset A ≠ c7_multiplicityMultiset B) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  refine c7_target_of_jump_step_not_unique (hsep.mono ?_)
  intro n hn hlt huniq
  rcases hn hlt with ⟨A, B, hA, hB, hne⟩
  exact c7_not_similar_of_multiplicityMultiset_ne hne (huniq A B hA hB)

lemma c7_target_of_jump_step_diam_ne
    (hsep : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧
        c7_diamPairCount A ≠ c7_diamPairCount B) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  refine c7_target_of_jump_step_not_unique (hsep.mono ?_)
  intro n hn hlt huniq
  rcases hn hlt with ⟨A, B, hA, hB, hne⟩
  exact hne (c7_diamPairCount_eq_of_similar (huniq A B hA hB))

lemma c7_target_of_jump_step_min_ne
    (hsep : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧
        c7_minPairCount A ≠ c7_minPairCount B) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  refine c7_target_of_jump_step_not_unique (hsep.mono ?_)
  intro n hn hlt huniq
  rcases hn hlt with ⟨A, B, hA, hB, hne⟩
  exact hne (c7_minPairCount_eq_of_similar (huniq A B hA hB))

lemma c7_pos_of_mem_distanceSet
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hd : d ∈ distanceSet A) : 0 < d := by
  simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists] at hd
  rcases hd with ⟨a, b, ⟨_, _, hne⟩, rfl⟩
  exact dist_pos.mpr hne

lemma c7_two_le_pairCount_of_mem_distanceSet
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hd : d ∈ distanceSet A) : 2 ≤ c7_pairCount A d := by
  simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists] at hd
  rcases hd with ⟨a, b, ⟨ha, hb, hne⟩, rfl⟩
  have hsub : ({(a, b), (b, a)} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ⊆
      (A ×ˢ A).filter (fun p => dist p.1 p.2 = dist a b) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, Finset.mem_product]
    rcases hp with rfl | rfl
    · exact ⟨⟨ha, hb⟩, rfl⟩
    · exact ⟨⟨hb, ha⟩, dist_comm b a⟩
  have hpair : ({(a, b), (b, a)} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).card = 2 := by
    rw [Finset.card_pair]
    intro heq
    exact hne (Prod.mk.inj heq).1
  have hle : ({(a, b), (b, a)} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).card ≤
      c7_pairCount A (dist a b) :=
    Finset.card_le_card hsub
  omega

lemma c7_distanceSet_nonempty_of_two_le
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card) :
    (distanceSet A).Nonempty := by
  have hgt : 1 < A.card := by omega
  rcases Finset.one_lt_card.mp hgt with ⟨a, ha, b, hb, hne⟩
  exact ⟨dist a b, Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, rfl⟩⟩

lemma c7_finset_eq_image_of_dilation
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (hf : ⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2))) = (B : Set (EuclideanSpace ℝ (Fin 2)))) :
    B = A.image f := by
  ext y
  rw [Finset.mem_image, ← Finset.mem_coe, ← hf, Set.mem_image]
  simp only [Finset.mem_coe]

lemma c7_dilation_ratio_eq_one_of_distanceSet_eq
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : (distanceSet A).Nonempty)
    (hdist : distanceSet A = distanceSet B)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (hf : ⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2))) = (B : Set (EuclideanSpace ℝ (Fin 2)))) :
    (Dilation.ratio f : ℝ) = 1 := by
  have himg : distanceSet B = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) :=
    c7_distanceSet_eq_image_of_dilation f hf
  have hr : 0 < (Dilation.ratio f : ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos f)
  have hB : (distanceSet B).Nonempty := hdist ▸ hA
  have hmax : (distanceSet B).max' hB = (Dilation.ratio f : ℝ) * (distanceSet A).max' hA := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ ?_
      intro d hd
      rw [himg, Finset.mem_image] at hd
      rcases hd with ⟨d', hd', rfl⟩
      exact mul_le_mul_of_nonneg_left (Finset.le_max' _ _ hd') hr.le
    · refine Finset.le_max' _ _ ?_
      rw [himg]
      exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hA)
  have hmax_eq : (distanceSet B).max' hB = (distanceSet A).max' hA := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ (fun d hd => Finset.le_max' _ _ (hdist.symm ▸ hd))
    · exact Finset.max'_le _ _ _ (fun d hd => Finset.le_max' _ _ (hdist ▸ hd))
  have hpos : 0 < (distanceSet A).max' hA :=
    c7_pos_of_mem_distanceSet (Finset.max'_mem _ hA)
  have hmul : (Dilation.ratio f : ℝ) * (distanceSet A).max' hA =
      1 * (distanceSet A).max' hA := by
    rw [one_mul, ← hmax, hmax_eq]
  exact mul_right_cancel₀ hpos.ne' hmul

lemma c7_dist_eq_of_distanceSet_eq
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : (distanceSet A).Nonempty)
    (hdist : distanceSet A = distanceSet B)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (hf : ⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2))) = (B : Set (EuclideanSpace ℝ (Fin 2))))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (f x) (f y) = dist x y := by
  rw [Dilation.dist_eq, c7_dilation_ratio_eq_one_of_distanceSet_eq hA hdist f hf, one_mul]

noncomputable def c7_starCount
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (a : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : ℕ :=
  (A.filter (fun b => dist a b = d)).card

lemma c7_starCount_eq_of_dilation
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (hf : ⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2))) = (B : Set (EuclideanSpace ℝ (Fin 2))))
    (a : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    c7_starCount A a d = c7_starCount B (f a) ((Dilation.ratio f : ℝ) * d) := by
  have hmem : ∀ x ∈ A, f x ∈ B := by
    intro x hx
    have hfx : f x ∈ (⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2)))) := ⟨x, hx, rfl⟩
    rw [hf] at hfx
    exact hfx
  have hpre : ∀ y ∈ B, ∃ x ∈ A, f x = y := by
    intro y hy
    have hy' : y ∈ (⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [hf]
      exact hy
    rcases hy' with ⟨x, hx, hxy⟩
    exact ⟨x, hx, hxy⟩
  have hr : (Dilation.ratio f : ℝ) ≠ 0 :=
    (NNReal.coe_pos.mpr (Dilation.ratio_pos f)).ne'
  unfold c7_starCount
  refine Finset.card_bij (fun b _ => f b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hmem b hb.1, by rw [Dilation.dist_eq, hb.2]⟩
  · intro b₁ _ b₂ _ h
    exact f.injective h
  · intro y hy
    simp only [Finset.mem_filter] at hy
    rcases hpre y hy.1 with ⟨b, hb, hfb⟩
    refine ⟨b, ?_, hfb⟩
    simp only [Finset.mem_filter]
    refine ⟨hb, ?_⟩
    apply mul_left_cancel₀ hr
    rw [← Dilation.dist_eq f a b, hfb, hy.2]

noncomputable def c7_diamDeg
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (a : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  if h : (distanceSet A).Nonempty then
    c7_starCount A a ((distanceSet A).max' h)
  else 0

noncomputable def c7_diamDegMultiset
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Multiset ℕ :=
  A.val.map (c7_diamDeg A)

lemma c7_diamDegMultiset_eq_of_similar
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsim : Erdos91.DilationEquivSimilar A B) :
    c7_diamDegMultiset A = c7_diamDegMultiset B := by
  rcases hsim with ⟨f, hf⟩
  have hBimg : B = A.image f := c7_finset_eq_image_of_dilation f hf
  have hval : B.val = A.val.map f := by
    rw [hBimg, Finset.image_val]
    exact Multiset.Nodup.dedup (Multiset.Nodup.map f.injective A.nodup)
  have hdist : distanceSet B = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) :=
    c7_distanceSet_eq_image_of_dilation f hf
  have hr : 0 < (Dilation.ratio f : ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos f)
  unfold c7_diamDegMultiset
  rw [hval, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro a _
  change c7_diamDeg A a = c7_diamDeg B (f a)
  unfold c7_diamDeg
  by_cases hA : (distanceSet A).Nonempty
  · have hB : (distanceSet B).Nonempty := by
      rw [hdist]
      exact hA.image _
    rw [dite_eq_left hA, dite_eq_left hB]
    have hmax : (distanceSet B).max' hB = (Dilation.ratio f : ℝ) * (distanceSet A).max' hA := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ ?_
        intro d hd
        rw [hdist, Finset.mem_image] at hd
        rcases hd with ⟨d', hd', rfl⟩
        exact mul_le_mul_of_nonneg_left (Finset.le_max' _ _ hd') hr.le
      · refine Finset.le_max' _ _ ?_
        rw [hdist]
        exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hA)
    rw [hmax]
    exact c7_starCount_eq_of_dilation f hf a ((distanceSet A).max' hA)
  · have hB : ¬ (distanceSet B).Nonempty := by
      rw [hdist]
      intro hne
      rcases hne with ⟨y, hy⟩
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, _⟩
      exact hA ⟨x, hx⟩
    rw [dite_eq_right hA, dite_eq_right hB]

lemma c7_not_similar_of_diamDegMultiset_ne
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hne : c7_diamDegMultiset A ≠ c7_diamDegMultiset B) :
    ¬ Erdos91.DilationEquivSimilar A B :=
  fun hsim => hne (c7_diamDegMultiset_eq_of_similar hsim)

noncomputable def c7_minDeg
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (a : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  if h : (distanceSet A).Nonempty then
    c7_starCount A a ((distanceSet A).min' h)
  else 0

noncomputable def c7_minDegMultiset
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Multiset ℕ :=
  A.val.map (c7_minDeg A)

lemma c7_minDegMultiset_eq_of_similar
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsim : Erdos91.DilationEquivSimilar A B) :
    c7_minDegMultiset A = c7_minDegMultiset B := by
  rcases hsim with ⟨f, hf⟩
  have hBimg : B = A.image f := c7_finset_eq_image_of_dilation f hf
  have hval : B.val = A.val.map f := by
    rw [hBimg, Finset.image_val]
    exact Multiset.Nodup.dedup (Multiset.Nodup.map f.injective A.nodup)
  have hdist : distanceSet B = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) :=
    c7_distanceSet_eq_image_of_dilation f hf
  have hr : 0 < (Dilation.ratio f : ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos f)
  unfold c7_minDegMultiset
  rw [hval, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro a _
  change c7_minDeg A a = c7_minDeg B (f a)
  unfold c7_minDeg
  by_cases hA : (distanceSet A).Nonempty
  · have hB : (distanceSet B).Nonempty := by
      rw [hdist]
      exact hA.image _
    rw [dite_eq_left hA, dite_eq_left hB]
    have hmin : (distanceSet B).min' hB = (Dilation.ratio f : ℝ) * (distanceSet A).min' hA := by
      apply le_antisymm
      · refine Finset.min'_le _ _ ?_
        rw [hdist]
        exact Finset.mem_image_of_mem _ (Finset.min'_mem _ hA)
      · refine Finset.le_min' _ _ _ ?_
        intro d hd
        rw [hdist, Finset.mem_image] at hd
        rcases hd with ⟨d', hd', rfl⟩
        exact mul_le_mul_of_nonneg_left (Finset.min'_le _ _ hd') hr.le
    rw [hmin]
    exact c7_starCount_eq_of_dilation f hf a ((distanceSet A).min' hA)
  · have hB : ¬ (distanceSet B).Nonempty := by
      rw [hdist]
      intro hne
      rcases hne with ⟨y, hy⟩
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, _⟩
      exact hA ⟨x, hx⟩
    rw [dite_eq_right hA, dite_eq_right hB]

lemma c7_not_similar_of_minDegMultiset_ne
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hne : c7_minDegMultiset A ≠ c7_minDegMultiset B) :
    ¬ Erdos91.DilationEquivSimilar A B :=
  fun hsim => hne (c7_minDegMultiset_eq_of_similar hsim)

lemma c7_sum_pairCount_eq_offDiag_card
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∑ d ∈ distanceSet A, c7_pairCount A d = A.offDiag.card := by
  have hfilter : ∀ d ∈ distanceSet A,
      c7_pairCount A d = (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
    intro d hd
    have hpos : 0 < d := c7_pos_of_mem_distanceSet hd
    unfold c7_pairCount
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdist⟩
      refine ⟨⟨h1, h2, ?_⟩, hdist⟩
      intro heq
      rw [heq, dist_self] at hdist
      linarith
    · rintro ⟨⟨h1, h2, _⟩, hdist⟩
      exact ⟨⟨h1, h2⟩, hdist⟩
  rw [Finset.sum_congr rfl hfilter]
  have hdisj : (distanceSet A : Set ℝ).PairwiseDisjoint
      (fun d => A.offDiag.filter (fun p => dist p.1 p.2 = d)) := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.symm.trans hp2.2)
  have hunion : (distanceSet A).biUnion
      (fun d => A.offDiag.filter (fun p => dist p.1 p.2 = d)) = A.offDiag := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _⟩
      exact hp
    · intro hp
      exact ⟨dist p.1 p.2, Finset.mem_image_of_mem _ hp, hp, rfl⟩
  rw [← Finset.card_biUnion hdisj, hunion]

lemma c7_exists_dense_distance
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card) :
    ∃ d ∈ distanceSet A, A.offDiag.card ≤ distinctDistances A * c7_pairCount A d := by
  by_contra hno
  push Not at hno
  have hne : (distanceSet A).Nonempty := c7_distanceSet_nonempty_of_two_le hcard
  have hlt : ∑ d ∈ distanceSet A, distinctDistances A * c7_pairCount A d <
      ∑ _d ∈ distanceSet A, A.offDiag.card :=
    Finset.sum_lt_sum_of_nonempty hne hno
  rw [← Finset.mul_sum, c7_sum_pairCount_eq_offDiag_card, Finset.sum_const, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

lemma c7_target_of_jump_step_diamDeg_ne
    (hsep : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧
        c7_diamDegMultiset A ≠ c7_diamDegMultiset B) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  refine c7_target_of_jump_step_not_unique (hsep.mono ?_)
  intro n hn hlt huniq
  rcases hn hlt with ⟨A, B, hA, hB, hne⟩
  exact c7_not_similar_of_diamDegMultiset_ne hne (huniq A B hA hB)

lemma c7_target_of_jump_step_minDeg_ne
    (hsep : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧
        c7_minDegMultiset A ≠ c7_minDegMultiset B) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  refine c7_target_of_jump_step_not_unique (hsep.mono ?_)
  intro n hn hlt huniq
  rcases hn hlt with ⟨A, B, hA, hB, hne⟩
  exact c7_not_similar_of_minDegMultiset_ne hne (huniq A B hA hB)

lemma c7_self_dilation_ratio_eq_one
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (hf : ⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2))) = (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    (Dilation.ratio f : ℝ) = 1 :=
  c7_dilation_ratio_eq_one_of_distanceSet_eq (c7_distanceSet_nonempty_of_two_le hcard) rfl f hf

lemma c7_self_dilation_is_isometry
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card)
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵈ EuclideanSpace ℝ (Fin 2))
    (hf : ⇑f '' (A : Set (EuclideanSpace ℝ (Fin 2))) = (A : Set (EuclideanSpace ℝ (Fin 2))))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (f x) (f y) = dist x y :=
  c7_dist_eq_of_distanceSet_eq (c7_distanceSet_nonempty_of_two_le hcard) rfl f hf x y

noncomputable def c7_normSpectrum
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (ℝ × ℕ) :=
  if h : (distanceSet A).Nonempty then
    (distanceSet A).image (fun d => (d / (distanceSet A).max' h, c7_pairCount A d))
  else ∅

lemma c7_normSpectrum_eq_of_similar
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsim : Erdos91.DilationEquivSimilar A B) :
    c7_normSpectrum A = c7_normSpectrum B := by
  rcases hsim with ⟨f, hf⟩
  have hdist : distanceSet B = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) :=
    c7_distanceSet_eq_image_of_dilation f hf
  have hr : 0 < (Dilation.ratio f : ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos f)
  unfold c7_normSpectrum
  by_cases hA : (distanceSet A).Nonempty
  · have hB : (distanceSet B).Nonempty := by
      rw [hdist]
      exact hA.image _
    rw [dite_eq_left hA, dite_eq_left hB]
    have hmax : (distanceSet B).max' hB = (Dilation.ratio f : ℝ) * (distanceSet A).max' hA := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ ?_
        intro d hd
        rw [hdist, Finset.mem_image] at hd
        rcases hd with ⟨d', hd', rfl⟩
        exact mul_le_mul_of_nonneg_left (Finset.le_max' _ _ hd') hr.le
      · refine Finset.le_max' _ _ ?_
        rw [hdist]
        exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hA)
    rw [hmax, hdist, Finset.image_image]
    refine Finset.image_congr ?_
    intro d _
    simp only [Function.comp_apply]
    rw [mul_div_mul_left _ _ hr.ne', c7_pairCount_eq_of_dilation f hf d]
  · have hB : ¬ (distanceSet B).Nonempty := by
      rw [hdist]
      intro hne
      rcases hne with ⟨y, hy⟩
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, _⟩
      exact hA ⟨x, hx⟩
    rw [dite_eq_right hA, dite_eq_right hB]

lemma c7_not_similar_of_normSpectrum_ne
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hne : c7_normSpectrum A ≠ c7_normSpectrum B) :
    ¬ Erdos91.DilationEquivSimilar A B :=
  fun hsim => hne (c7_normSpectrum_eq_of_similar hsim)

lemma c7_target_of_jump_step_normSpectrum_ne
    (hsep : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧
        c7_normSpectrum A ≠ c7_normSpectrum B) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  refine c7_target_of_jump_step_not_unique (hsep.mono ?_)
  intro n hn hlt huniq
  rcases hn hlt with ⟨A, B, hA, hB, hne⟩
  exact c7_not_similar_of_normSpectrum_ne hne (huniq A B hA hB)

noncomputable def c7_vertexStarProfile
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (a : EuclideanSpace ℝ (Fin 2)) : Multiset ℕ :=
  (distanceSet A).val.map (c7_starCount A a)

noncomputable def c7_vertexStarProfileMultiset
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Multiset (Multiset ℕ) :=
  A.val.map (c7_vertexStarProfile A)

lemma c7_vertexStarProfileMultiset_eq_of_similar
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsim : Erdos91.DilationEquivSimilar A B) :
    c7_vertexStarProfileMultiset A = c7_vertexStarProfileMultiset B := by
  rcases hsim with ⟨f, hf⟩
  have hBimg : B = A.image f := c7_finset_eq_image_of_dilation f hf
  have hBval : B.val = A.val.map f := by
    rw [hBimg, Finset.image_val]
    exact Multiset.Nodup.dedup (Multiset.Nodup.map f.injective A.nodup)
  have hdist : distanceSet B = (distanceSet A).image (fun d => (Dilation.ratio f : ℝ) * d) :=
    c7_distanceSet_eq_image_of_dilation f hf
  have hr : (Dilation.ratio f : ℝ) ≠ 0 :=
    (NNReal.coe_pos.mpr (Dilation.ratio_pos f)).ne'
  have hinj : Function.Injective (fun d : ℝ => (Dilation.ratio f : ℝ) * d) :=
    mul_right_injective₀ hr
  have hdval : (distanceSet B).val =
      (distanceSet A).val.map (fun d => (Dilation.ratio f : ℝ) * d) := by
    rw [hdist, Finset.image_val]
    exact Multiset.Nodup.dedup (Multiset.Nodup.map hinj (distanceSet A).nodup)
  unfold c7_vertexStarProfileMultiset
  rw [hBval, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro a _
  change c7_vertexStarProfile A a = c7_vertexStarProfile B (f a)
  unfold c7_vertexStarProfile
  rw [hdval, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro d _
  exact c7_starCount_eq_of_dilation f hf a d

lemma c7_not_similar_of_vertexStarProfileMultiset_ne
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hne : c7_vertexStarProfileMultiset A ≠ c7_vertexStarProfileMultiset B) :
    ¬ Erdos91.DilationEquivSimilar A B :=
  fun hsim => hne (c7_vertexStarProfileMultiset_eq_of_similar hsim)

lemma c7_target_of_jump_step_vertexStarProfile_ne
    (hsep : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        Erdos91.IsOptimal A n ∧ Erdos91.IsOptimal B n ∧
        c7_vertexStarProfileMultiset A ≠ c7_vertexStarProfileMultiset B) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  refine c7_target_of_jump_step_not_unique (hsep.mono ?_)
  intro n hn hlt huniq
  rcases hn hlt with ⟨A, B, hA, hB, hne⟩
  exact c7_not_similar_of_vertexStarProfileMultiset_ne hne (huniq A B hA hB)

lemma c7_distanceSet_mono
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (hsub : A ⊆ B) :
    distanceSet A ⊆ distanceSet B := by
  intro d hd
  simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists] at hd ⊢
  rcases hd with ⟨a, b, ⟨ha, hb, hne⟩, rfl⟩
  exact ⟨a, b, ⟨hsub ha, hsub hb, hne⟩, rfl⟩

lemma c7_distinctDistances_eq_add_sdiff
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (hsub : A ⊆ B) :
    distinctDistances B = distinctDistances A + (distanceSet B \ distanceSet A).card := by
  have hdsub : distanceSet A ⊆ distanceSet B := c7_distanceSet_mono hsub
  have hunion : distanceSet A ∪ (distanceSet B \ distanceSet A) = distanceSet B := by
    ext d
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hdsub h
      · exact h
    · intro h
      by_cases ha : d ∈ distanceSet A
      · exact Or.inl ha
      · exact Or.inr ⟨h, ha⟩
  have hdisj : Disjoint (distanceSet A) (distanceSet B \ distanceSet A) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd1 hd2
    simp only [Finset.mem_sdiff] at hd2
    exact hd2.2 hd1
  unfold distinctDistances
  calc
    (distanceSet B).card = (distanceSet A ∪ (distanceSet B \ distanceSet A)).card := by
      rw [hunion]
    _ = (distanceSet A).card + (distanceSet B \ distanceSet A).card :=
      Finset.card_union_of_disjoint hdisj

lemma c7_jump_gap_le_new_distances
    {n m : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos91.IsOptimal A n) (hBcard : B.card = m) (hsub : A ⊆ B) :
    EuclideanGeometry.minimalDistinctDistances m - EuclideanGeometry.minimalDistinctDistances n ≤
      (distanceSet B \ distanceSet A).card := by
  have hle : EuclideanGeometry.minimalDistinctDistances m ≤ distinctDistances B :=
    c1_minimalDistinctDistances_le hBcard
  have heq : distinctDistances B = distinctDistances A + (distanceSet B \ distanceSet A).card :=
    c7_distinctDistances_eq_add_sdiff hsub
  have hAopt : distinctDistances A = EuclideanGeometry.minimalDistinctDistances n := hA.2
  omega

lemma c7_pairCount_erase_add_two_mul_starCount
    {B : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hp : p ∈ B) (hd : 0 < d) :
    c7_pairCount (B.erase p) d + 2 * c7_starCount B p d = c7_pairCount B d := by
  let S0 := (B.erase p ×ˢ B.erase p).filter (fun q => dist q.1 q.2 = d)
  let S1 := (B.filter (fun y => dist p y = d)).image (fun y => (p, y))
  let S2 := (B.filter (fun x => dist x p = d)).image (fun x => (x, p))
  let S := (B ×ˢ B).filter (fun q => dist q.1 q.2 = d)
  have hdisj12 : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq1 hq2
    simp only [S1, S2, Finset.mem_image, Finset.mem_filter] at hq1 hq2
    rcases hq1 with ⟨y, ⟨_, hpy⟩, rfl⟩
    rcases hq2 with ⟨x, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨_, hy⟩
    rw [← hy, dist_self] at hpy
    linarith
  have hdisj0 : Disjoint S0 (S1 ∪ S2) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq0 hq12
    simp only [S0, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hq0
    simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hq12
    rcases hq12 with ⟨y, _, rfl⟩ | ⟨x, _, rfl⟩
    · exact hq0.1.1.1 rfl
    · exact hq0.1.2.1 rfl
  have hunion : S0 ∪ (S1 ∪ S2) = S := by
    ext q
    simp only [S0, S1, S2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro (⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, hdq⟩ | ⟨y, ⟨hy, hpy⟩, rfl⟩ | ⟨x, ⟨hx, hxp⟩, rfl⟩)
      · exact ⟨⟨h1, h2⟩, hdq⟩
      · exact ⟨⟨hp, hy⟩, hpy⟩
      · exact ⟨⟨hx, hp⟩, hxp⟩
    · rintro ⟨⟨h1, h2⟩, hdq⟩
      by_cases hq1 : q.1 = p
      · refine Or.inr (Or.inl ⟨q.2, ⟨h2, ?_⟩, Prod.ext hq1.symm rfl⟩)
        rw [← hq1]
        exact hdq
      · by_cases hq2 : q.2 = p
        · refine Or.inr (Or.inr ⟨q.1, ⟨h1, ?_⟩, Prod.ext rfl hq2.symm⟩)
          rw [← hq2]
          exact hdq
        · exact Or.inl ⟨⟨⟨hq1, h1⟩, ⟨hq2, h2⟩⟩, hdq⟩
  have hcard_union : (S0 ∪ (S1 ∪ S2)).card = S0.card + (S1.card + S2.card) := by
    rw [Finset.card_union_of_disjoint hdisj0, Finset.card_union_of_disjoint hdisj12]
  rw [hunion] at hcard_union
  have hS0 : S0.card = c7_pairCount (B.erase p) d := rfl
  have hS1 : S1.card = c7_starCount B p d :=
    Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2)
  have hS2 : S2.card = c7_starCount B p d := by
    change ((B.filter (fun x => dist x p = d)).image (fun x => (x, p))).card = c7_starCount B p d
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => (Prod.mk.inj h).1)]
    unfold c7_starCount
    congr 1
    ext x
    simp only [Finset.mem_filter, dist_comm]
  change c7_pairCount (B.erase p) d + 2 * c7_starCount B p d = S.card
  omega

lemma c7_pairCount_eq_sum_starCount
    (B : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) :
    c7_pairCount B d = ∑ p ∈ B, c7_starCount B p d := by
  have hdisj : (B : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      (fun a => (B.filter (fun b => dist a b = d)).image (fun b => (a, b))) := by
    intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro q hq1 hq2
    simp only [Finset.mem_image, Finset.mem_filter] at hq1 hq2
    rcases hq1 with ⟨b₁, _, rfl⟩
    rcases hq2 with ⟨b₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hunion : B.biUnion (fun a => (B.filter (fun b => dist a b = d)).image (fun b => (a, b))) =
      (B ×ˢ B).filter (fun q => dist q.1 q.2 = d) := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩
      exact ⟨⟨ha, hb⟩, hab⟩
    · rintro ⟨⟨h1, h2⟩, hdq⟩
      exact ⟨q.1, h1, q.2, ⟨h2, hdq⟩, Prod.ext rfl rfl⟩
  unfold c7_pairCount
  rw [← hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl ?_
  intro a _
  exact Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).2)

lemma c7_erase_isOptimal_and_distanceSet_eq_of_flat_step
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hB : Erdos91.IsOptimal B (n + 1))
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (hp : p ∈ B) :
    Erdos91.IsOptimal (B.erase p) n ∧ distanceSet (B.erase p) = distanceSet B := by
  have hcard : (B.erase p).card = n := by
    rw [Finset.card_erase_of_mem hp, hB.1]
    omega
  have hsub : distanceSet (B.erase p) ⊆ distanceSet B :=
    c7_distanceSet_mono (Finset.erase_subset p B)
  have hle1 : distinctDistances (B.erase p) ≤ distinctDistances B :=
    Finset.card_le_card hsub
  have hle2 : EuclideanGeometry.minimalDistinctDistances n ≤ distinctDistances (B.erase p) :=
    c1_minimalDistinctDistances_le hcard
  have hcard_eq : distinctDistances (B.erase p) = EuclideanGeometry.minimalDistinctDistances n := by
    rw [hB.2, ← hflat] at hle1
    omega
  have hdset : distanceSet (B.erase p) = distanceSet B :=
    Finset.eq_of_subset_of_card_le hsub (by
      change distinctDistances B ≤ distinctDistances (B.erase p)
      rw [hB.2, ← hflat, hcard_eq])
  exact ⟨⟨hcard, hcard_eq⟩, hdset⟩

lemma c7_starCount_eq_of_flat_step_unique
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hn : 2 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (huniq : Erdos91.UniqueMinimizer n)
    (hB : Erdos91.IsOptimal B (n + 1))
    (hp : p ∈ B) (hq : q ∈ B) (hd : 0 < d) :
    c7_starCount B p d = c7_starCount B q d := by
  have hEp := c7_erase_isOptimal_and_distanceSet_eq_of_flat_step hB hflat hp
  have hEq := c7_erase_isOptimal_and_distanceSet_eq_of_flat_step hB hflat hq
  have hsim : Erdos91.DilationEquivSimilar (B.erase p) (B.erase q) :=
    huniq (B.erase p) (B.erase q) hEp.1 hEq.1
  rcases hsim with ⟨f, hf⟩
  have hne : (distanceSet (B.erase p)).Nonempty :=
    c7_distanceSet_nonempty_of_two_le (by rw [hEp.1.1]; omega)
  have hdist_eq : distanceSet (B.erase p) = distanceSet (B.erase q) :=
    hEp.2.trans hEq.2.symm
  have hr1 : (Dilation.ratio f : ℝ) = 1 :=
    c7_dilation_ratio_eq_one_of_distanceSet_eq hne hdist_eq f hf
  have hpc : c7_pairCount (B.erase p) d = c7_pairCount (B.erase q) d := by
    have h := c7_pairCount_eq_of_dilation f hf d
    rw [hr1, one_mul] at h
    exact h
  have hp_sum := c7_pairCount_erase_add_two_mul_starCount hp hd
  have hq_sum := c7_pairCount_erase_add_two_mul_starCount hq hd
  omega

lemma c7_not_unique_at_flat_step_of_starCount_ne
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hn : 2 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (hB : Erdos91.IsOptimal B (n + 1))
    (hp : p ∈ B) (hq : q ∈ B) (hd : 0 < d)
    (hne : c7_starCount B p d ≠ c7_starCount B q d) :
    ¬ Erdos91.UniqueMinimizer n :=
  fun huniq => hne (c7_starCount_eq_of_flat_step_unique hn hflat huniq hB hp hq hd)

lemma c7_starCount_pos_of_flat_step_unique
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hn : 2 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (huniq : Erdos91.UniqueMinimizer n)
    (hB : Erdos91.IsOptimal B (n + 1))
    (hp : p ∈ B) (hd : d ∈ distanceSet B) :
    1 ≤ c7_starCount B p d := by
  have hpos : 0 < d := c7_pos_of_mem_distanceSet hd
  have htwo : 2 ≤ c7_pairCount B d := c7_two_le_pairCount_of_mem_distanceSet hd
  have hsum : c7_pairCount B d = (n + 1) * c7_starCount B p d := by
    rw [c7_pairCount_eq_sum_starCount]
    have hcongr : ∑ q ∈ B, c7_starCount B q d = ∑ _q ∈ B, c7_starCount B p d :=
      Finset.sum_congr rfl (fun q hq =>
        c7_starCount_eq_of_flat_step_unique hn hflat huniq hB hq hp hpos)
    rw [hcongr, Finset.sum_const, smul_eq_mul, hB.1]
  by_contra h0
  have hz : c7_starCount B p d = 0 := by omega
  rw [hz, mul_zero] at hsum
  omega

lemma c7_card_add_one_le_pairCount_of_flat_step_unique
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hn : 2 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (huniq : Erdos91.UniqueMinimizer n)
    (hB : Erdos91.IsOptimal B (n + 1))
    (hd : d ∈ distanceSet B) :
    n + 1 ≤ c7_pairCount B d := by
  have hneB : B.Nonempty := Finset.card_pos.mp (by rw [hB.1]; omega)
  rcases hneB with ⟨p₀, hp₀⟩
  have hpos : 0 < d := c7_pos_of_mem_distanceSet hd
  have hge1 : 1 ≤ c7_starCount B p₀ d :=
    c7_starCount_pos_of_flat_step_unique hn hflat huniq hB hp₀ hd
  have hsum : c7_pairCount B d = (n + 1) * c7_starCount B p₀ d := by
    rw [c7_pairCount_eq_sum_starCount]
    have hcongr : ∑ q ∈ B, c7_starCount B q d = ∑ _q ∈ B, c7_starCount B p₀ d :=
      Finset.sum_congr rfl (fun q hq =>
        c7_starCount_eq_of_flat_step_unique hn hflat huniq hB hq hp₀ hpos)
    rw [hcongr, Finset.sum_const, smul_eq_mul, hB.1]
  calc
    n + 1 = (n + 1) * 1 := (Nat.mul_one (n + 1)).symm
    _ ≤ (n + 1) * c7_starCount B p₀ d := Nat.mul_le_mul_left (n + 1) hge1
    _ = c7_pairCount B d := hsum.symm

lemma c7_distinctDistances_mul_le_offDiag_of_flat_step_unique
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (huniq : Erdos91.UniqueMinimizer n)
    (hB : Erdos91.IsOptimal B (n + 1)) :
    distinctDistances B * (n + 1) ≤ B.offDiag.card := by
  have hsum : ∑ _d ∈ distanceSet B, (n + 1) ≤ ∑ d ∈ distanceSet B, c7_pairCount B d :=
    Finset.sum_le_sum (fun d hd =>
      c7_card_add_one_le_pairCount_of_flat_step_unique hn hflat huniq hB hd)
  rw [Finset.sum_const, smul_eq_mul, c7_sum_pairCount_eq_offDiag_card] at hsum
  exact hsum

lemma c7_diamDeg_eq_of_flat_step_unique
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hn : 2 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (huniq : Erdos91.UniqueMinimizer n)
    (hB : Erdos91.IsOptimal B (n + 1))
    (hp : p ∈ B) (hq : q ∈ B) :
    c7_diamDeg B p = c7_diamDeg B q := by
  have hne : (distanceSet B).Nonempty :=
    c7_distanceSet_nonempty_of_two_le (by rw [hB.1]; omega)
  unfold c7_diamDeg
  rw [dite_eq_left hne, dite_eq_left hne]
  exact c7_starCount_eq_of_flat_step_unique hn hflat huniq hB hp hq
    (c7_pos_of_mem_distanceSet (Finset.max'_mem _ hne))

lemma c7_minDeg_eq_of_flat_step_unique
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hn : 2 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (huniq : Erdos91.UniqueMinimizer n)
    (hB : Erdos91.IsOptimal B (n + 1))
    (hp : p ∈ B) (hq : q ∈ B) :
    c7_minDeg B p = c7_minDeg B q := by
  have hne : (distanceSet B).Nonempty :=
    c7_distanceSet_nonempty_of_two_le (by rw [hB.1]; omega)
  unfold c7_minDeg
  rw [dite_eq_left hne, dite_eq_left hne]
  exact c7_starCount_eq_of_flat_step_unique hn hflat huniq hB hp hq
    (c7_pos_of_mem_distanceSet (Finset.min'_mem _ hne))

lemma c7_vertexStarProfile_eq_of_flat_step_unique
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hn : 2 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (huniq : Erdos91.UniqueMinimizer n)
    (hB : Erdos91.IsOptimal B (n + 1))
    (hp : p ∈ B) (hq : q ∈ B) :
    c7_vertexStarProfile B p = c7_vertexStarProfile B q := by
  unfold c7_vertexStarProfile
  refine Multiset.map_congr rfl ?_
  intro d hd
  exact c7_starCount_eq_of_flat_step_unique hn hflat huniq hB hp hq
    (c7_pos_of_mem_distanceSet hd)

lemma c7_not_unique_at_flat_step_of_vertexStarProfile_ne
    {n : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hn : 2 ≤ n)
    (hflat : EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1))
    (hB : Erdos91.IsOptimal B (n + 1))
    (hp : p ∈ B) (hq : q ∈ B)
    (hne : c7_vertexStarProfile B p ≠ c7_vertexStarProfile B q) :
    ¬ Erdos91.UniqueMinimizer n :=
  fun huniq => hne (c7_vertexStarProfile_eq_of_flat_step_unique hn hflat huniq hB hp hq)

lemma c8_dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

lemma c8_not_strict_convex_comb_of_dist_le
    {p a c q : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hac : a ≠ c)
    (h0 : p 0 = t * a 0 + (1 - t) * c 0)
    (h1 : p 1 = t * a 1 + (1 - t) * c 1)
    (ha : dist a q ≤ dist p q) (hc : dist c q ≤ dist p q) :
    False := by
  have ha2 : dist a q ^ 2 ≤ dist p q ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ha 2
  have hc2 : dist c q ^ 2 ≤ dist p q ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hc 2
  rw [c8_dist_sq_eq, c8_dist_sq_eq] at ha2 hc2
  have hne : (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 > 0 := by
    by_contra hle
    push Not at hle
    have h0' : a 0 = c 0 := by nlinarith
    have h1' : a 1 = c 1 := by nlinarith
    apply hac
    ext i
    fin_cases i
    · change a 0 = c 0; exact h0'
    · change a 1 = c 1; exact h1'
  have hid :
      t * ((a 0 - q 0) ^ 2 + (a 1 - q 1) ^ 2) +
        (1 - t) * ((c 0 - q 0) ^ 2 + (c 1 - q 1) ^ 2) -
        ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) =
      t * (1 - t) * ((a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2) := by
    rw [h0, h1]
    ring
  nlinarith [mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hne]

lemma c8_bisector_inj
    {a b q r : EuclideanSpace ℝ (Fin 2)}
    (hqr : q ≠ r)
    (ha : dist a q = dist a r)
    (hb : dist b q = dist b r)
    (hf : (-(r 1 - q 1)) * a 0 + (r 0 - q 0) * a 1 =
          (-(r 1 - q 1)) * b 0 + (r 0 - q 0) * b 1) :
    a = b := by
  have hdpos : 0 < (r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have hx : r 0 - q 0 = 0 := by nlinarith
    have hy : r 1 - q 1 = 0 := by nlinarith
    apply hqr
    ext i
    fin_cases i
    · change q 0 = r 0; linarith
    · change q 1 = r 1; linarith
  have ha2 : dist a q ^ 2 = dist a r ^ 2 := by rw [ha]
  have hb2 : dist b q ^ 2 = dist b r ^ 2 := by rw [hb]
  rw [c8_dist_sq_eq, c8_dist_sq_eq] at ha2 hb2
  have horth : (r 0 - q 0) * (b 0 - a 0) + (r 1 - q 1) * (b 1 - a 1) = 0 := by
    linarith
  have hpar : (-(r 1 - q 1)) * (b 0 - a 0) + (r 0 - q 0) * (b 1 - a 1) = 0 := by
    linarith
  have h0 : ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2) * (b 0 - a 0) = 0 := by
    linear_combination (r 0 - q 0) * horth - (r 1 - q 1) * hpar
  have h1 : ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2) * (b 1 - a 1) = 0 := by
    linear_combination (r 1 - q 1) * horth + (r 0 - q 0) * hpar
  have h0' : b 0 - a 0 = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hdpos)
  have h1' : b 1 - a 1 = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hdpos)
  ext i
  fin_cases i
  · change a 0 = b 0; linarith
  · change a 1 = b 1; linarith

lemma c8_bisector_middle_convex_comb
    {a b c q r : EuclideanSpace ℝ (Fin 2)}
    (hqr : q ≠ r)
    (ha : dist a q = dist a r)
    (hb : dist b q = dist b r)
    (hc : dist c q = dist c r)
    (hab : (-(r 1 - q 1)) * a 0 + (r 0 - q 0) * a 1 <
           (-(r 1 - q 1)) * b 0 + (r 0 - q 0) * b 1)
    (hbc : (-(r 1 - q 1)) * b 0 + (r 0 - q 0) * b 1 <
           (-(r 1 - q 1)) * c 0 + (r 0 - q 0) * c 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ a ≠ c ∧
      b 0 = t * a 0 + (1 - t) * c 0 ∧
      b 1 = t * a 1 + (1 - t) * c 1 := by
  have hdpos : 0 < (r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have hx : r 0 - q 0 = 0 := by nlinarith
    have hy : r 1 - q 1 = 0 := by nlinarith
    apply hqr
    ext i
    fin_cases i
    · change q 0 = r 0; linarith
    · change q 1 = r 1; linarith
  have ha2 : dist a q ^ 2 = dist a r ^ 2 := by rw [ha]
  have hb2 : dist b q ^ 2 = dist b r ^ 2 := by rw [hb]
  have hc2 : dist c q ^ 2 = dist c r ^ 2 := by rw [hc]
  rw [c8_dist_sq_eq, c8_dist_sq_eq] at ha2 hb2 hc2
  have hba_orth : (r 0 - q 0) * (b 0 - a 0) + (r 1 - q 1) * (b 1 - a 1) = 0 := by
    linarith
  have hca_orth : (r 0 - q 0) * (c 0 - a 0) + (r 1 - q 1) * (c 1 - a 1) = 0 := by
    linarith
  set fa : ℝ := (-(r 1 - q 1)) * a 0 + (r 0 - q 0) * a 1
  set fb : ℝ := (-(r 1 - q 1)) * b 0 + (r 0 - q 0) * b 1
  set fc : ℝ := (-(r 1 - q 1)) * c 0 + (r 0 - q 0) * c 1
  have hfac : 0 < fc - fa := by linarith
  have hba0 : ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2) * (b 0 - a 0) =
      (-(r 1 - q 1)) * (fb - fa) := by
    dsimp only [fa, fb]
    linear_combination (r 0 - q 0) * hba_orth
  have hca0 : ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2) * (c 0 - a 0) =
      (-(r 1 - q 1)) * (fc - fa) := by
    dsimp only [fa, fc]
    linear_combination (r 0 - q 0) * hca_orth
  have hba1 : ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2) * (b 1 - a 1) =
      (r 0 - q 0) * (fb - fa) := by
    dsimp only [fa, fb]
    linear_combination (r 1 - q 1) * hba_orth
  have hca1 : ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2) * (c 1 - a 1) =
      (r 0 - q 0) * (fc - fa) := by
    dsimp only [fa, fc]
    linear_combination (r 1 - q 1) * hca_orth
  have hzero0 : (fc - fa) * (b 0 - a 0) - (fb - fa) * (c 0 - a 0) = 0 := by
    have hmul : ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2) *
        ((fc - fa) * (b 0 - a 0) - (fb - fa) * (c 0 - a 0)) = 0 := by
      linear_combination (fc - fa) * hba0 - (fb - fa) * hca0
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdpos)
  have hzero1 : (fc - fa) * (b 1 - a 1) - (fb - fa) * (c 1 - a 1) = 0 := by
    have hmul : ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2) *
        ((fc - fa) * (b 1 - a 1) - (fb - fa) * (c 1 - a 1)) = 0 := by
      linear_combination (fc - fa) * hba1 - (fb - fa) * hca1
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdpos)
  refine ⟨(fc - fb) / (fc - fa), ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) hfac
  · rw [div_lt_one hfac]; linarith
  · intro heq
    subst heq
    linarith
  · field_simp [ne_of_gt hfac]
    linarith
  · field_simp [ne_of_gt hfac]
    linarith

lemma c8_bisector_card_le_two_of_no_middle
    {B : Finset (EuclideanSpace ℝ (Fin 2))}
    {q r : EuclideanSpace ℝ (Fin 2)} (hqr : q ≠ r)
    (hno : ∀ p a c : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      p ∈ B → a ∈ B → c ∈ B → 0 < t → t < 1 → a ≠ c →
      p 0 = t * a 0 + (1 - t) * c 0 → p 1 = t * a 1 + (1 - t) * c 1 → False) :
    (B.filter (fun x => dist x q = dist x r)).card ≤ 2 := by
  by_contra hgt
  have hlt : 2 < (B.filter (fun x => dist x q = dist x r)).card := by omega
  rcases Finset.two_lt_card.mp hlt with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  simp only [Finset.mem_filter] at ha hb hc
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => (-(r 1 - q 1)) * p 0 + (r 0 - q 0) * p 1
  have hfab : f a ≠ f b := fun h => hab (c8_bisector_inj hqr ha.2 hb.2 h)
  have hfac : f a ≠ f c := fun h => hac (c8_bisector_inj hqr ha.2 hc.2 h)
  have hfbc : f b ≠ f c := fun h => hbc (c8_bisector_inj hqr hb.2 hc.2 h)
  have hstep : ∀ x y z : EuclideanSpace ℝ (Fin 2),
      x ∈ B → y ∈ B → z ∈ B →
      dist x q = dist x r → dist y q = dist y r → dist z q = dist z r →
      f x < f y → f y < f z → False := by
    intro x y z hx hy hz hxq hyq hzq hxy hyz
    rcases c8_bisector_middle_convex_comb hqr hxq hyq hzq hxy hyz with
      ⟨t, ht0, ht1, hxz, h0, h1⟩
    exact hno y x z t hy hx hz ht0 ht1 hxz h0 h1
  rcases lt_or_gt_of_ne hfab with h1 | h1
  · rcases lt_or_gt_of_ne hfbc with h2 | h2
    · exact hstep a b c ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 h1 h2
    · rcases lt_or_gt_of_ne hfac with h3 | h3
      · exact hstep a c b ha.1 hc.1 hb.1 ha.2 hc.2 hb.2 h3 h2
      · exact hstep c a b hc.1 ha.1 hb.1 hc.2 ha.2 hb.2 h3 h1
  · rcases lt_or_gt_of_ne hfac with h2 | h2
    · exact hstep b a c hb.1 ha.1 hc.1 hb.2 ha.2 hc.2 h1 h2
    · rcases lt_or_gt_of_ne hfbc with h3 | h3
      · exact hstep b c a hb.1 hc.1 ha.1 hb.2 hc.2 ha.2 h3 h2
      · exact hstep c b a hc.1 hb.1 ha.1 hc.2 hb.2 ha.2 h3 h1

lemma c8_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have h : (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact_mod_cast h

lemma c8_not_mem_convexHull_erase_of_max_dist
    {B : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hmax : ∀ x ∈ B, dist x q ≤ dist p q) :
    p ∉ convexHull ℝ ((B.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | (p 0 - q 0) * (x 0 - q 0) + (p 1 - q 1) * (x 1 - q 1) <
         (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change (p 0 - q 0) * ((a • x + b • y) 0 - q 0) + (p 1 - q 1) * ((a • x + b • y) 1 - q 1) <
           (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx' : (p 0 - q 0) * (x 0 - q 0) + (p 1 - q 1) * (x 1 - q 1) <
               (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := hx
    have hy' : (p 0 - q 0) * (y 0 - q 0) + (p 1 - q 1) * (y 1 - q 1) <
               (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := hy
    have hlin :
        (p 0 - q 0) * (a * x 0 + b * y 0 - q 0) + (p 1 - q 1) * (a * x 1 + b * y 1 - q 1) =
        a * ((p 0 - q 0) * (x 0 - q 0) + (p 1 - q 1) * (x 1 - q 1)) +
        b * ((p 0 - q 0) * (y 0 - q 0) + (p 1 - q 1) * (y 1 - q 1)) := by
      calc
        (p 0 - q 0) * (a * x 0 + b * y 0 - q 0) + (p 1 - q 1) * (a * x 1 + b * y 1 - q 1)
            = a * ((p 0 - q 0) * (x 0 - q 0) + (p 1 - q 1) * (x 1 - q 1)) +
              b * ((p 0 - q 0) * (y 0 - q 0) + (p 1 - q 1) * (y 1 - q 1)) +
              (a + b - 1) * ((p 0 - q 0) * q 0 + (p 1 - q 1) * q 1) := by ring
        _ = a * ((p 0 - q 0) * (x 0 - q 0) + (p 1 - q 1) * (x 1 - q 1)) +
            b * ((p 0 - q 0) * (y 0 - q 0) + (p 1 - q 1) * (y 1 - q 1)) := by
            rw [hab]; ring
    rw [hlin]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := mul_lt_mul_of_pos_left hx' ha_pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
      have h3 : a * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) + b * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) =
          (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
        rw [← add_mul, hab, one_mul]
      linarith
  have hsub : ((B.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_erase] at hx
    rcases hx with ⟨hxp, hxB⟩
    have hle : dist x q ^ 2 ≤ dist p q ^ 2 := pow_le_pow_left₀ dist_nonneg (hmax x hxB) 2
    rw [c8_dist_sq_eq, c8_dist_sq_eq] at hle
    have hpos : 0 < (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 := by
      by_contra hle0
      push Not at hle0
      have h0 : x 0 = p 0 := by nlinarith
      have h1 : x 1 = p 1 := by nlinarith
      apply hxp
      ext i
      fin_cases i
      · change x 0 = p 0; exact h0
      · change x 1 = p 1; exact h1
    change (p 0 - q 0) * (x 0 - q 0) + (p 1 - q 1) * (x 1 - q 1) <
           (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
    nlinarith
  intro hp_mem
  have hpS : p ∈ S := convexHull_min hsub hconv hp_mem
  change (p 0 - q 0) * (p 0 - q 0) + (p 1 - q 1) * (p 1 - q 1) <
         (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 at hpS
  nlinarith

lemma c8_no_middle_of_convex_position
    {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hconv : ∀ p ∈ B, p ∉ convexHull ℝ ((B.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ p a c : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      p ∈ B → a ∈ B → c ∈ B → 0 < t → t < 1 → a ≠ c →
      p 0 = t * a 0 + (1 - t) * c 0 → p 1 = t * a 1 + (1 - t) * c 1 → False := by
  intro p a c t hp ha hc ht0 ht1 hac h0 h1
  have hpeq : p = t • a + (1 - t) • c := by
    ext i
    fin_cases i
    · change p 0 = (t • a + (1 - t) • c) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact h0
    · change p 1 = (t • a + (1 - t) • c) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact h1
  have hap : a ≠ p := by
    intro h
    apply hac
    subst h
    ext i
    fin_cases i
    · change a 0 = c 0; nlinarith
    · change a 1 = c 1; nlinarith
  have hcp : c ≠ p := by
    intro h
    apply hac
    subst h
    ext i
    fin_cases i
    · change a 0 = c 0; nlinarith
    · change a 1 = c 1; nlinarith
  have ha' : a ∈ convexHull ℝ ((B.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, ha⟩))
  have hc' : c ∈ convexHull ℝ ((B.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hcp, hc⟩))
  have hmem : t • a + (1 - t) • c ∈
      convexHull ℝ ((B.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
    convex_convexHull ℝ _ ha' hc' (le_of_lt ht0) (by linarith) (by ring)
  rw [← hpeq] at hmem
  exact hconv p hp hmem

lemma c8_target_of_open_gap
    (h_gap : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ Erdos91.UniqueMinimizer n) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    exact Filter.eventually_atTop.mpr h_gap

lemma c9_eisenstein_mod25 {k : ℕ} {x y : ℤ} (h : (k : ℤ) = x ^ 2 + x * y + y ^ 2) :
    ¬ (k % 5 = 0 ∧ k % 25 ≠ 0) := by
  have h5 : ∀ a b : Fin 5, (a.1 * a.1 + a.1 * b.1 + b.1 * b.1) % 5 = 0 → a.1 = 0 ∧ b.1 = 0 := by
    decide
  rintro ⟨hk5, hk25⟩
  have hx0 := Int.emod_nonneg x (by norm_num : (5 : ℤ) ≠ 0)
  have hx1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 5)
  have hy0 := Int.emod_nonneg y (by norm_num : (5 : ℤ) ≠ 0)
  have hy1 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 5)
  let a : Fin 5 := ⟨(x % 5).toNat, by omega⟩
  let b : Fin 5 := ⟨(y % 5).toNat, by omega⟩
  have ha : (a.1 : ℤ) = x % 5 := by dsimp [a]; omega
  have hb : (b.1 : ℤ) = y % 5 := by dsimp [b]; omega
  have hq : (x ^ 2 + x * y + y ^ 2) % 5 =
      ((x % 5) ^ 2 + (x % 5) * (y % 5) + (y % 5) ^ 2) % 5 := by
    simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hab5 : (a.1 * a.1 + a.1 * b.1 + b.1 * b.1) % 5 = 0 := by
    have hz : (((a.1 * a.1 + a.1 * b.1 + b.1 * b.1) % 5 : ℕ) : ℤ) = 0 := by
      push_cast
      rw [ha, hb]
      have : (x % 5) * (x % 5) + (x % 5) * (y % 5) + (y % 5) * (y % 5) =
          (x % 5) ^ 2 + (x % 5) * (y % 5) + (y % 5) ^ 2 := by ring
      rw [this, ← hq, ← h]
      omega
    exact_mod_cast hz
  obtain ⟨ha0, hb0⟩ := h5 a b hab5
  obtain ⟨x', hx'⟩ : ∃ x' : ℤ, x = 5 * x' := ⟨x / 5, by omega⟩
  obtain ⟨y', hy'⟩ : ∃ y' : ℤ, y = 5 * y' := ⟨y / 5, by omega⟩
  have hk25' : (k : ℤ) = 25 * (x' ^ 2 + x' * y' + y' ^ 2) := by rw [h, hx', hy']; ring
  omega

lemma c9_eisenstein_mod121 {k : ℕ} {x y : ℤ} (h : (k : ℤ) = x ^ 2 + x * y + y ^ 2) :
    ¬ (k % 11 = 0 ∧ k % 121 ≠ 0) := by
  have h11 : ∀ a b : Fin 11, (a.1 * a.1 + a.1 * b.1 + b.1 * b.1) % 11 = 0 → a.1 = 0 ∧ b.1 = 0 := by
    decide
  rintro ⟨hk11, hk121⟩
  have hx0 := Int.emod_nonneg x (by norm_num : (11 : ℤ) ≠ 0)
  have hx1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 11)
  have hy0 := Int.emod_nonneg y (by norm_num : (11 : ℤ) ≠ 0)
  have hy1 := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 11)
  let a : Fin 11 := ⟨(x % 11).toNat, by omega⟩
  let b : Fin 11 := ⟨(y % 11).toNat, by omega⟩
  have ha : (a.1 : ℤ) = x % 11 := by dsimp [a]; omega
  have hb : (b.1 : ℤ) = y % 11 := by dsimp [b]; omega
  have hq : (x ^ 2 + x * y + y ^ 2) % 11 =
      ((x % 11) ^ 2 + (x % 11) * (y % 11) + (y % 11) ^ 2) % 11 := by
    simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hab11 : (a.1 * a.1 + a.1 * b.1 + b.1 * b.1) % 11 = 0 := by
    have hz : (((a.1 * a.1 + a.1 * b.1 + b.1 * b.1) % 11 : ℕ) : ℤ) = 0 := by
      push_cast
      rw [ha, hb]
      have : (x % 11) * (x % 11) + (x % 11) * (y % 11) + (y % 11) * (y % 11) =
          (x % 11) ^ 2 + (x % 11) * (y % 11) + (y % 11) ^ 2 := by ring
      rw [this, ← hq, ← h]
      omega
    exact_mod_cast hz
  obtain ⟨ha0, hb0⟩ := h11 a b hab11
  obtain ⟨x', hx'⟩ : ∃ x' : ℤ, x = 11 * x' := ⟨x / 11, by omega⟩
  obtain ⟨y', hy'⟩ : ∃ y' : ℤ, y = 11 * y' := ⟨y / 11, by omega⟩
  have hk121' : (k : ℤ) = 121 * (x' ^ 2 + x' * y' + y' ^ 2) := by rw [h, hx', hy']; ring
  omega

lemma c9_eisenstein_mod16 {k : ℕ} {x y : ℤ} (h : (k : ℤ) = x ^ 2 + x * y + y ^ 2) :
    k % 4 ≠ 2 ∧ k % 16 ≠ 8 := by
  have h2_fin : ∀ a b : Fin 2, (a.1 * a.1 + a.1 * b.1 + b.1 * b.1) % 2 = 0 → a.1 = 0 ∧ b.1 = 0 := by
    decide
  have heven : ∀ a b : ℤ, (a ^ 2 + a * b + b ^ 2) % 2 = 0 → a % 2 = 0 ∧ b % 2 = 0 := by
    intro a b hab
    have ha0 := Int.emod_nonneg a (by norm_num : (2 : ℤ) ≠ 0)
    have ha1 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 2)
    have hb0 := Int.emod_nonneg b (by norm_num : (2 : ℤ) ≠ 0)
    have hb1 := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 2)
    let fa : Fin 2 := ⟨(a % 2).toNat, by omega⟩
    let fb : Fin 2 := ⟨(b % 2).toNat, by omega⟩
    have hfa : (fa.1 : ℤ) = a % 2 := by dsimp [fa]; omega
    have hfb : (fb.1 : ℤ) = b % 2 := by dsimp [fb]; omega
    have hq : (a ^ 2 + a * b + b ^ 2) % 2 =
        ((a % 2) ^ 2 + (a % 2) * (b % 2) + (b % 2) ^ 2) % 2 := by
      simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
    have hfin : (fa.1 * fa.1 + fa.1 * fb.1 + fb.1 * fb.1) % 2 = 0 := by
      have hz : (((fa.1 * fa.1 + fa.1 * fb.1 + fb.1 * fb.1) % 2 : ℕ) : ℤ) = 0 := by
        push_cast; rw [hfa, hfb]
        have : (a % 2) * (a % 2) + (a % 2) * (b % 2) + (b % 2) * (b % 2) =
            (a % 2) ^ 2 + (a % 2) * (b % 2) + (b % 2) ^ 2 := by ring
        rw [this, ← hq]; exact hab
      exact_mod_cast hz
    obtain ⟨h1, h2⟩ := h2_fin fa fb hfin
    omega
  have h4 : ∀ a b : ℤ, (a ^ 2 + a * b + b ^ 2) % 4 ≠ 2 := by
    intro a b hab
    obtain ⟨ha, hb⟩ := heven a b (by omega)
    obtain ⟨a', rfl⟩ : ∃ a' : ℤ, a = 2 * a' := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b' : ℤ, b = 2 * b' := ⟨b / 2, by omega⟩
    have : (2 * a') ^ 2 + (2 * a') * (2 * b') + (2 * b') ^ 2 = 4 * (a' ^ 2 + a' * b' + b' ^ 2) := by ring
    omega
  have hm4 : k % 4 ≠ 2 := by
    have := h4 x y
    omega
  have hm16 : k % 16 ≠ 8 := by
    intro h8
    obtain ⟨hx, hy⟩ := heven x y (by omega)
    obtain ⟨x', hx'⟩ : ∃ x' : ℤ, x = 2 * x' := ⟨x / 2, by omega⟩
    obtain ⟨y', hy'⟩ : ∃ y' : ℤ, y = 2 * y' := ⟨y / 2, by omega⟩
    have hk4 : (k : ℤ) = 4 * (x' ^ 2 + x' * y' + y' ^ 2) := by rw [h, hx', hy']; ring
    exact h4 x' y' (by omega)
  exact ⟨hm4, hm16⟩

lemma c10_eisenstein_mod3 {k : ℕ} {x y : ℤ} (h : (k : ℤ) = x ^ 2 + x * y + y ^ 2) :
    k % 3 ≠ 2 := by
  have h1 : (k : ℤ) = (x - y) ^ 2 + 3 * (x * y) := by rw [h]; ring
  set r : ℤ := (x - y) % 3
  set q : ℤ := (x - y) / 3
  have hxy : x - y = 3 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hmod : (k : ℤ) = r ^ 2 + 3 * (3 * q ^ 2 + 2 * q * r + x * y) := by
    rw [h1, hxy]; ring
  rcases hr with hr | hr | hr <;> rw [hr] at hmod <;> omega

lemma c10_eisenstein_div3 {k : ℕ} {x y : ℤ} (h : (k : ℤ) = x ^ 2 + x * y + y ^ 2)
    (hk : k % 3 = 0) :
    ∃ x' y' : ℤ, ((k / 3 : ℕ) : ℤ) = x' ^ 2 + x' * y' + y' ^ 2 := by
  have h1 : (k : ℤ) = (x - y) ^ 2 + 3 * (x * y) := by rw [h]; ring
  set r : ℤ := (x - y) % 3
  set q : ℤ := (x - y) / 3
  have hxy : x - y = 3 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hmod : (k : ℤ) = r ^ 2 + 3 * (3 * q ^ 2 + 2 * q * r + x * y) := by
    rw [h1, hxy]; ring
  have hr0 : r = 0 := by
    rcases hr with hr | hr | hr
    · exact hr
    · rw [hr] at hmod; omega
    · rw [hr] at hmod; omega
  have hx : x = y + 3 * q := by omega
  refine ⟨y + q, q, ?_⟩
  have h3 : (k : ℤ) = 3 * ((y + q) ^ 2 + (y + q) * q + q ^ 2) := by rw [h, hx]; ring
  have hdiv : (k : ℤ) = 3 * ((k / 3 : ℕ) : ℤ) := by omega
  linarith

lemma c10_eisenstein_mod27 {k : ℕ} {x y : ℤ} (h : (k : ℤ) = x ^ 2 + x * y + y ^ 2) :
    k % 3 ≠ 2 ∧ k % 9 ≠ 6 ∧ k % 27 ≠ 18 := by
  refine ⟨c10_eisenstein_mod3 h, ?_, ?_⟩
  · intro h9
    have hk3 : k % 3 = 0 := by omega
    obtain ⟨x', y', h'⟩ := c10_eisenstein_div3 h hk3
    have hbad : (k / 3) % 3 = 2 := by omega
    exact c10_eisenstein_mod3 h' hbad
  · intro h27
    have hk3 : k % 3 = 0 := by omega
    obtain ⟨x1, y1, h1⟩ := c10_eisenstein_div3 h hk3
    have hk9 : (k / 3) % 3 = 0 := by omega
    obtain ⟨x2, y2, h2⟩ := c10_eisenstein_div3 h1 hk9
    have hbad : (k / 3 / 3) % 3 = 2 := by omega
    exact c10_eisenstein_mod3 h2 hbad

lemma c10_sum_star_sq_le_three_mul_offDiag
    {B : Finset (EuclideanSpace ℝ (Fin 2))} {D : Finset ℝ}
    (hno : ∀ p a c : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      p ∈ B → a ∈ B → c ∈ B → 0 < t → t < 1 → a ≠ c →
      p 0 = t * a 0 + (1 - t) * c 0 → p 1 = t * a 1 + (1 - t) * c 1 → False) :
    ∑ p ∈ B, ∑ d ∈ D, ((B.erase p).filter (fun q => dist p q = d)).card ^ 2 ≤
      3 * B.offDiag.card := by
  let star : EuclideanSpace ℝ (Fin 2) → ℝ → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun p d => (B.erase p).filter (fun q => dist p q = d)
  have hsq : ∀ p d, (star p d).card ^ 2 = (star p d).card + (star p d).offDiag.card := by
    intro p d
    rw [Finset.offDiag_card]
    have hle : (star p d).card ≤ (star p d).card * (star p d).card := Nat.le_mul_self _
    have hpow : (star p d).card ^ 2 = (star p d).card * (star p d).card := sq _
    omega
  have h1 : ∑ p ∈ B, ∑ d ∈ D, (star p d).card ≤ B.offDiag.card := by
    have hsub : ∀ p ∈ B, ∑ d ∈ D, (star p d).card ≤ (B.erase p).card := by
      intro p _
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro q hq
        simp only [Finset.mem_biUnion, star, Finset.mem_filter] at hq
        rcases hq with ⟨_, _, hqp, _⟩
        exact hqp
      · intro d1 _ d2 _ hne
        change Disjoint (star p d1) (star p d2)
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [star, Finset.mem_filter] at hq1 hq2
        exact hne (hq1.2.symm.trans hq2.2)
    calc
      ∑ p ∈ B, ∑ d ∈ D, (star p d).card ≤ ∑ p ∈ B, (B.erase p).card := Finset.sum_le_sum hsub
      _ = ∑ p ∈ B, (B.card - 1) := Finset.sum_congr rfl (fun p hp => Finset.card_erase_of_mem hp)
      _ = B.card * (B.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = B.offDiag.card := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have h2 : ∑ p ∈ B, ∑ d ∈ D, (star p d).offDiag.card ≤ 2 * B.offDiag.card := by
    have hinner : ∀ p ∈ B, ∑ d ∈ D, (star p d).offDiag.card ≤
        (B.offDiag.filter (fun qr => dist p qr.1 = dist p qr.2)).card := by
      intro p _
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro qr hqr
        simp only [Finset.mem_biUnion, Finset.mem_offDiag, star, Finset.mem_filter,
          Finset.mem_erase] at hqr ⊢
        rcases hqr with ⟨d, _, ⟨⟨_, hqB⟩, hdq⟩, ⟨⟨_, hrB⟩, hdr⟩, hne⟩
        exact ⟨⟨hqB, hrB, hne⟩, hdq.trans hdr.symm⟩
      · intro d1 _ d2 _ hne
        change Disjoint (star p d1).offDiag (star p d2).offDiag
        rw [Finset.disjoint_left]
        intro qr h1 h2
        simp only [Finset.mem_offDiag, star, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    have hswap : ∑ p ∈ B, (B.offDiag.filter (fun qr => dist p qr.1 = dist p qr.2)).card =
        ∑ qr ∈ B.offDiag, (B.filter (fun p => dist p qr.1 = dist p qr.2)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hbis : ∀ qr ∈ B.offDiag, (B.filter (fun p => dist p qr.1 = dist p qr.2)).card ≤ 2 := by
      intro qr hqr
      simp only [Finset.mem_offDiag] at hqr
      exact c8_bisector_card_le_two_of_no_middle hqr.2.2 hno
    calc
      ∑ p ∈ B, ∑ d ∈ D, (star p d).offDiag.card
          ≤ ∑ p ∈ B, (B.offDiag.filter (fun qr => dist p qr.1 = dist p qr.2)).card :=
            Finset.sum_le_sum hinner
      _ = ∑ qr ∈ B.offDiag, (B.filter (fun p => dist p qr.1 = dist p qr.2)).card := hswap
      _ ≤ ∑ _qr ∈ B.offDiag, 2 := Finset.sum_le_sum hbis
      _ = 2 * B.offDiag.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    ∑ p ∈ B, ∑ d ∈ D, (star p d).card ^ 2
        = ∑ p ∈ B, ∑ d ∈ D, ((star p d).card + (star p d).offDiag.card) :=
          Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun d _ => hsq p d))
    _ = (∑ p ∈ B, ∑ d ∈ D, (star p d).card) +
        (∑ p ∈ B, ∑ d ∈ D, (star p d).offDiag.card) := by
          simp_rw [Finset.sum_add_distrib]
    _ ≤ B.offDiag.card + 2 * B.offDiag.card := add_le_add h1 h2
    _ = 3 * B.offDiag.card := by omega

lemma c10_card_le_three_mul_card_of_no_middle
    {B : Finset (EuclideanSpace ℝ (Fin 2))} {D : Finset ℝ}
    (hD : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y ∈ D)
    (hno : ∀ p a c : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      p ∈ B → a ∈ B → c ∈ B → 0 < t → t < 1 → a ≠ c →
      p 0 = t * a 0 + (1 - t) * c 0 → p 1 = t * a 1 + (1 - t) * c 1 → False) :
    B.card ≤ 3 * D.card + 1 := by
  by_cases hB : B.card ≤ 1
  · omega
  have hB2 : 2 ≤ B.card := by omega
  let star : EuclideanSpace ℝ (Fin 2) → ℝ → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun p d => (B.erase p).filter (fun q => dist p q = d)
  have hsum_eq : ∑ x ∈ B ×ˢ D, (star x.1 x.2).card = B.offDiag.card := by
    rw [Finset.sum_product]
    have hinner : ∀ p ∈ B, ∑ d ∈ D, (star p d).card = (B.erase p).card := by
      intro p hp
      rw [← Finset.card_biUnion]
      · congr 1
        ext q
        simp only [Finset.mem_biUnion, star, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨_, _, ⟨hqp, hqB⟩, _⟩
          exact ⟨hqp, hqB⟩
        · rintro ⟨hqp, hqB⟩
          exact ⟨dist p q, hD p hp q hqB (Ne.symm hqp), ⟨hqp, hqB⟩, rfl⟩
      · intro d1 _ d2 _ hne
        change Disjoint (star p d1) (star p d2)
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [star, Finset.mem_filter] at hq1 hq2
        exact hne (hq1.2.symm.trans hq2.2)
    calc
      ∑ p ∈ B, ∑ d ∈ D, (star p d).card = ∑ p ∈ B, (B.erase p).card := Finset.sum_congr rfl hinner
      _ = ∑ p ∈ B, (B.card - 1) := Finset.sum_congr rfl (fun p hp => Finset.card_erase_of_mem hp)
      _ = B.card * (B.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = B.offDiag.card := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hcs := c8_sq_sum_le_card_mul_sum_sq (B ×ˢ D) (fun x => (star x.1 x.2).card)
  rw [hsum_eq, Finset.card_product, Finset.sum_product] at hcs
  have hub := c10_sum_star_sq_le_three_mul_offDiag (D := D) hno
  have hle : B.offDiag.card ^ 2 ≤ (B.card * D.card) * (3 * B.offDiag.card) :=
    le_trans hcs (Nat.mul_le_mul_left _ hub)
  have hoff : B.offDiag.card = B.card * (B.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hoff_pos : 0 < B.offDiag.card := by
    rw [hoff]
    exact Nat.mul_pos (by omega) (by omega)
  have hstep1 : B.offDiag.card ≤ 3 * B.card * D.card := by
    have : B.offDiag.card * B.offDiag.card ≤ (3 * B.card * D.card) * B.offDiag.card := by
      calc
        B.offDiag.card * B.offDiag.card = B.offDiag.card ^ 2 := (sq _).symm
        _ ≤ (B.card * D.card) * (3 * B.offDiag.card) := hle
        _ = (3 * B.card * D.card) * B.offDiag.card := by ring
    exact Nat.le_of_mul_le_mul_right this hoff_pos
  rw [hoff] at hstep1
  have hstep2 : B.card - 1 ≤ 3 * D.card := by
    have : B.card * (B.card - 1) ≤ B.card * (3 * D.card) := by
      calc
        B.card * (B.card - 1) ≤ 3 * B.card * D.card := hstep1
        _ = B.card * (3 * D.card) := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  omega

lemma c10_dodec_norm_le {m : ℕ} {a b : ℤ}
    (ha : |a| ≤ 4 * (m : ℤ)) (hb : |b| ≤ 4 * (m : ℤ)) (hab : |a + b| ≤ 4 * (m : ℤ))
    (h1 : |2 * a + b| ≤ 7 * (m : ℤ)) (h2 : |a + 2 * b| ≤ 7 * (m : ℤ))
    (h3 : |a - b| ≤ 7 * (m : ℤ)) :
    a ^ 2 + a * b + b ^ 2 ≤ 13 * (m : ℤ) ^ 2 := by
  have ha' : -(4 * (m : ℤ)) ≤ a ∧ a ≤ 4 * (m : ℤ) := abs_le.mp ha
  have hb' : -(4 * (m : ℤ)) ≤ b ∧ b ≤ 4 * (m : ℤ) := abs_le.mp hb
  have hab' : -(4 * (m : ℤ)) ≤ a + b ∧ a + b ≤ 4 * (m : ℤ) := abs_le.mp hab
  have h1' : -(7 * (m : ℤ)) ≤ 2 * a + b ∧ 2 * a + b ≤ 7 * (m : ℤ) := abs_le.mp h1
  have h2' : -(7 * (m : ℤ)) ≤ a + 2 * b ∧ a + 2 * b ≤ 7 * (m : ℤ) := abs_le.mp h2
  have h3' : -(7 * (m : ℤ)) ≤ a - b ∧ a - b ≤ 7 * (m : ℤ) := abs_le.mp h3
  by_cases hbm : |b| ≤ (m : ℤ)
  · have := abs_le.mp hbm
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  by_cases ham : |a| ≤ (m : ℤ)
  · have := abs_le.mp ham
    nlinarith [sq_nonneg (a + 2 * b), sq_nonneg a]
  by_cases habm : |a + b| ≤ (m : ℤ)
  · have := abs_le.mp habm
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have hbm' : (m : ℤ) < b ∨ b < -(m : ℤ) := by
    rw [not_le, lt_abs] at hbm; omega
  have ham' : (m : ℤ) < a ∨ a < -(m : ℤ) := by
    rw [not_le, lt_abs] at ham; omega
  have habm' : (m : ℤ) < a + b ∨ a + b < -(m : ℤ) := by
    rw [not_le, lt_abs] at habm; omega
  rcases ham' with ha1 | ha1 <;> rcases hbm' with hb1 | hb1 <;> rcases habm' with hc1 | hc1
  · nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℤ) - (a + b) by omega)
      (show 0 ≤ a + b + 3 * (m : ℤ) by omega),
      mul_nonneg (show 0 ≤ a - (m : ℤ) by omega) (show 0 ≤ b - (m : ℤ) by omega)]
  · omega
  · nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℤ) - a by omega)
      (show 0 ≤ a + 3 * (m : ℤ) by omega),
      mul_nonneg (show 0 ≤ a + b - (m : ℤ) by omega) (show 0 ≤ -b - (m : ℤ) by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℤ) + b by omega)
      (show 0 ≤ -b + 3 * (m : ℤ) by omega),
      mul_nonneg (show 0 ≤ -(a + b) - (m : ℤ) by omega) (show 0 ≤ a - (m : ℤ) by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℤ) - b by omega)
      (show 0 ≤ b + 3 * (m : ℤ) by omega),
      mul_nonneg (show 0 ≤ a + b - (m : ℤ) by omega) (show 0 ≤ -a - (m : ℤ) by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℤ) + a by omega)
      (show 0 ≤ -a + 3 * (m : ℤ) by omega),
      mul_nonneg (show 0 ≤ -(a + b) - (m : ℤ) by omega) (show 0 ≤ b - (m : ℤ) by omega)]
  · omega
  · nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℤ) + (a + b) by omega)
      (show 0 ≤ -(a + b) + 3 * (m : ℤ) by omega),
      mul_nonneg (show 0 ≤ -a - (m : ℤ) by omega) (show 0 ≤ -b - (m : ℤ) by omega)]

lemma c10_eisenstein_diff_norm_le {a1 b1 a2 b2 M : ℤ}
    (h1 : a1 ^ 2 + a1 * b1 + b1 ^ 2 ≤ M) (h2 : a2 ^ 2 + a2 * b2 + b2 ^ 2 ≤ M) :
    (a1 - a2) ^ 2 + (a1 - a2) * (b1 - b2) + (b1 - b2) ^ 2 ≤ 4 * M := by
  have hnonneg : 0 ≤ (a1 + a2) ^ 2 + (a1 + a2) * (b1 + b2) + (b1 + b2) ^ 2 := by
    have h4 : 4 * ((a1 + a2) ^ 2 + (a1 + a2) * (b1 + b2) + (b1 + b2) ^ 2) =
        (2 * (a1 + a2) + (b1 + b2)) ^ 2 + 3 * (b1 + b2) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * (a1 + a2) + (b1 + b2)), sq_nonneg (b1 + b2)]
  have hpar : ((a1 - a2) ^ 2 + (a1 - a2) * (b1 - b2) + (b1 - b2) ^ 2) +
      ((a1 + a2) ^ 2 + (a1 + a2) * (b1 + b2) + (b1 + b2) ^ 2) =
      2 * (a1 ^ 2 + a1 * b1 + b1 ^ 2) + 2 * (a2 ^ 2 + a2 * b2 + b2 ^ 2) := by ring
  linarith

lemma c10_crt_inj_1306800 {a b : ℕ}
    (hq : a / 1306800 = b / 1306800)
    (h27 : a % 27 = b % 27) (h16 : a % 16 = b % 16)
    (h25 : a % 25 = b % 25) (h121 : a % 121 = b % 121) : a = b := by
  have hc1 : Nat.Coprime 27 16 := by norm_num
  have hc2 : Nat.Coprime (27 * 16) 25 := by norm_num
  have hc3 : Nat.Coprime (27 * 16 * 25) 121 := by norm_num
  have m12 : a ≡ b [MOD (27 * 16)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc1).mp ⟨h27, h16⟩
  have m123 : a ≡ b [MOD (27 * 16 * 25)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc2).mp ⟨m12, h25⟩
  have m1234 : a ≡ b [MOD (27 * 16 * 25 * 121)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc3).mp ⟨m123, h121⟩
  have hM : 27 * 16 * 25 * 121 = 1306800 := by norm_num
  rw [hM] at m1234
  have hr : a % 1306800 = b % 1306800 := m1234
  rw [← Nat.div_add_mod a 1306800, ← Nat.div_add_mod b 1306800, hq, hr]

def c10_hexPts (m : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(4 * (m : ℤ))) (4 * (m : ℤ)) ×ˢ Finset.Icc (-(4 * (m : ℤ))) (4 * (m : ℤ))).filter
    (fun p => |p.1 + p.2| ≤ 4 * (m : ℤ))

lemma c10_hexPts_card (m : ℕ) :
    (c10_hexPts m).card = 48 * m ^ 2 + 12 * m + 1 := by
  let M : ℤ := 4 * (m : ℤ)
  have hpart : c10_hexPts m = (Finset.Icc (-M) M).biUnion
      (fun b => (Finset.Icc (max (-M) (-M - b)) (min M (M - b))).image (fun a => (a, b))) := by
    ext ⟨a, b⟩
    simp only [c10_hexPts, M, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq, abs_le, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hab1, hab2⟩
      exact ⟨b, ⟨hb1, hb2⟩, a, ⟨⟨ha1, by omega⟩, ⟨ha2, by omega⟩⟩, rfl, rfl⟩
    · rintro ⟨b', ⟨hb1, hb2⟩, a', ⟨⟨ha1, hab1⟩, ⟨ha2, hab2⟩⟩, rfl, rfl⟩
      exact ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, by omega, by omega⟩
  have hcard : (c10_hexPts m).card =
      ∑ b ∈ Finset.Icc (-M) M, (Finset.Icc (max (-M) (-M - b)) (min M (M - b))).card := by
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    · intro b1 _ b2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).2.symm
  have hslice : ∀ b ∈ Finset.Icc (-M) M,
      (Finset.Icc (max (-M) (-M - b)) (min M (M - b))).card = (2 * M + 1 - |b|).toNat := by
    intro b hb
    simp only [Finset.mem_Icc] at hb
    rw [Int.card_Icc]
    congr 1
    by_cases h0 : 0 ≤ b
    · rw [abs_of_nonneg h0, max_eq_left (by omega), min_eq_right (by omega)]; omega
    · rw [abs_of_neg (by omega), max_eq_right (by omega), min_eq_left (by omega)]; omega
  have hsplit : Finset.Icc (-M) M =
      Finset.Icc (-M) (-1) ∪ insert 0 (Finset.Icc 1 M) := by
    ext b
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]
    omega
  have hdisj1 : Disjoint (Finset.Icc (-M) (-1)) (insert 0 (Finset.Icc 1 M)) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2
    omega
  have h0not : (0 : ℤ) ∉ Finset.Icc 1 M := by
    simp only [Finset.mem_Icc]; omega
  have hneg_eq : ∑ b ∈ Finset.Icc (-M) (-1), (2 * M + 1 - |b|).toNat =
      ∑ b ∈ Finset.Icc 1 M, (2 * M + 1 - |b|).toNat := by
    refine Finset.sum_bij (fun b _ => -b) ?_ ?_ ?_ ?_
    · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
    · intro _ _ _ _ h; omega
    · intro b hb; refine ⟨-b, ?_, by omega⟩; simp only [Finset.mem_Icc] at hb ⊢; omega
    · intro b _; rw [abs_neg]
  have hpos_eq : ∑ b ∈ Finset.Icc 1 M, (2 * M + 1 - |b|).toNat =
      ∑ k ∈ Finset.range (4 * m), (8 * m - k) := by
    refine Finset.sum_bij (fun b _ => (b - 1).toNat) ?_ ?_ ?_ ?_
    · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range, M] at hb ⊢; omega
    · intro b1 hb1 b2 hb2 h; simp only [Finset.mem_Icc] at hb1 hb2; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨(k : ℤ) + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc, M]; omega
    · intro b hb
      simp only [Finset.mem_Icc, M] at hb
      have habs : |b| = b := abs_of_nonneg (by omega)
      rw [habs]; omega
  have hsum_range : 2 * ∑ k ∈ Finset.range (4 * m), (8 * m - k) = 48 * m ^ 2 + 4 * m := by
    have hsplit_sum : ∑ k ∈ Finset.range (4 * m), (8 * m - k) =
        ∑ k ∈ Finset.range (4 * m), (4 * m + (4 * m - k)) :=
      Finset.sum_congr rfl (fun k hk => by simp only [Finset.mem_range] at hk; omega)
    rw [hsplit_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have htri : 2 * ∑ k ∈ Finset.range (4 * m), (4 * m - k) = (4 * m) * (4 * m + 1) := by
      have hgen : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, (n - k) = n * (n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ']
          simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
          have : 2 * ((∑ u ∈ Finset.range r, (r - u)) + (r + 1)) =
              2 * (∑ u ∈ Finset.range r, (r - u)) + 2 * (r + 1) := by ring
          rw [this, ih]; ring
      exact hgen (4 * m)
    have : 2 * (4 * m * (4 * m) + ∑ k ∈ Finset.range (4 * m), (4 * m - k)) =
        2 * (4 * m * (4 * m)) + 2 * ∑ k ∈ Finset.range (4 * m), (4 * m - k) := by ring
    rw [this, htri]; ring
  rw [hcard, Finset.sum_congr rfl hslice, hsplit, Finset.sum_union hdisj1,
    Finset.sum_insert h0not, hneg_eq, hpos_eq]
  have h0val : (2 * M + 1 - |(0 : ℤ)|).toNat = 8 * m + 1 := by
    simp only [M, abs_zero]; omega
  rw [h0val]
  omega

def c10_s27 : Finset ℕ :=
  (Finset.range 27).filter (fun r => r % 3 ≠ 2 ∧ r % 9 ≠ 6 ∧ r % 27 ≠ 18)

def c10_s16 : Finset ℕ :=
  (Finset.range 16).filter (fun r => r % 4 ≠ 2 ∧ r % 16 ≠ 8)

lemma c10_mem_s27 {k : ℕ} (h : k % 3 ≠ 2 ∧ k % 9 ≠ 6 ∧ k % 27 ≠ 18) : k % 27 ∈ c10_s27 := by
  simp only [c10_s27, Finset.mem_filter, Finset.mem_range]
  omega

lemma c10_mem_s16 {k : ℕ} (h : k % 4 ≠ 2 ∧ k % 16 ≠ 8) : k % 16 ∈ c10_s16 := by
  simp only [c10_s16, Finset.mem_filter, Finset.mem_range]
  omega

lemma c10_tri_card (m : ℕ) :
    2 * (((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 + p.2 < m)).card =
      m * (m + 1) := by
  have hsum : ∀ n : ℕ, 2 * ∑ u ∈ Finset.range n, (n - u) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have : 2 * ((∑ u ∈ Finset.range k, (k - u)) + (k + 1)) =
          2 * (∑ u ∈ Finset.range k, (k - u)) + 2 * (k + 1) := by ring
      rw [this, ih]
      ring
  let T : Finset (ℕ × ℕ) := ((Finset.range m) ×ˢ (Finset.range m)).filter (fun p => p.1 + p.2 < m)
  have hpart : T = (Finset.range m).biUnion (fun u => (Finset.range (m - u)).image (fun v => (u, v))) := by
    ext ⟨u, v⟩
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, _⟩, huv⟩
      exact ⟨u, hu, v, by omega, rfl, rfl⟩
    · rintro ⟨u', hu', v', hv', rfl, rfl⟩
      exact ⟨⟨hu', by omega⟩, by omega⟩
  have hcard : T.card = ∑ u ∈ Finset.range m, (m - u) := by
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
    · intro u1 _ u2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  change 2 * T.card = m * (m + 1)
  rw [hcard, hsum m]

noncomputable def c10_eisensteinPt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  c6_pt ((p.1 : ℝ) + (p.2 : ℝ) / 2) (Real.sqrt 3 / 2 * (p.2 : ℝ))

lemma c10_eisensteinPt_apply0 (p : ℤ × ℤ) :
    c10_eisensteinPt p 0 = (p.1 : ℝ) + (p.2 : ℝ) / 2 := by
  simp only [c10_eisensteinPt, c6_pt]; rfl

lemma c10_eisensteinPt_apply1 (p : ℤ × ℤ) :
    c10_eisensteinPt p 1 = Real.sqrt 3 / 2 * (p.2 : ℝ) := by
  simp only [c10_eisensteinPt, c6_pt]; rfl

lemma c10_eisensteinPt_inj : Function.Injective c10_eisensteinPt := by
  intro p q h
  have h0 : c10_eisensteinPt p 0 = c10_eisensteinPt q 0 := congrArg (fun v => v 0) h
  have h1 : c10_eisensteinPt p 1 = c10_eisensteinPt q 1 := congrArg (fun v => v 1) h
  rw [c10_eisensteinPt_apply0, c10_eisensteinPt_apply0] at h0
  rw [c10_eisensteinPt_apply1, c10_eisensteinPt_apply1] at h1
  have hsqrt : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hb_real : (p.2 : ℝ) = (q.2 : ℝ) := mul_left_cancel₀ (ne_of_gt hsqrt) h1
  have hb : p.2 = q.2 := Int.cast_injective hb_real
  have ha_real : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
  have ha : p.1 = q.1 := Int.cast_injective ha_real
  exact Prod.ext ha hb

lemma c10_eisensteinPt_dist_sq (p q : ℤ × ℤ) :
    dist (c10_eisensteinPt p) (c10_eisensteinPt q) ^ 2 =
      (((p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 : ℤ) : ℝ) := by
  rw [c8_dist_sq_eq, c10_eisensteinPt_apply0, c10_eisensteinPt_apply0,
    c10_eisensteinPt_apply1, c10_eisensteinPt_apply1]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  nlinarith [hsq3]

lemma c10_target_of_jump_steps
    (h_jump : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ¬ Erdos91.UniqueMinimizer n) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  exact ⟨fun _ => trivial, fun _ => c5_eventually_not_unique_iff_jump_steps.mpr h_jump⟩

def c10_dodecPts (m : ℕ) : Finset (ℤ × ℤ) :=
  (c10_hexPts m).filter (fun p =>
    |2 * p.1 + p.2| ≤ 7 * (m : ℤ) ∧
    |p.1 + 2 * p.2| ≤ 7 * (m : ℤ) ∧
    |p.1 - p.2| ≤ 7 * (m : ℤ))

def c10_s25 : Finset ℕ :=
  Finset.range 25 \ ((Finset.Icc 1 4).image (fun j => 5 * j))

def c10_s121 : Finset ℕ :=
  Finset.range 121 \ ((Finset.Icc 1 10).image (fun j => 11 * j))

lemma c10_s25_card : c10_s25.card = 21 := by
  have hsub : (Finset.Icc 1 4).image (fun j => 5 * j) ⊆ Finset.range 25 := by
    intro r hr
    simp only [Finset.mem_image, Finset.mem_Icc] at hr
    rcases hr with ⟨j, ⟨_, hj2⟩, rfl⟩
    simp only [Finset.mem_range]; omega
  have hcard : ((Finset.Icc 1 4).image (fun j => 5 * j)).card = 4 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    simp only [Nat.card_Icc]
  rw [c10_s25, Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]

lemma c10_s121_card : c10_s121.card = 111 := by
  have hsub : (Finset.Icc 1 10).image (fun j => 11 * j) ⊆ Finset.range 121 := by
    intro r hr
    simp only [Finset.mem_image, Finset.mem_Icc] at hr
    rcases hr with ⟨j, ⟨_, hj2⟩, rfl⟩
    simp only [Finset.mem_range]; omega
  have hcard : ((Finset.Icc 1 10).image (fun j => 11 * j)).card = 10 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    simp only [Nat.card_Icc]
  rw [c10_s121, Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]

lemma c10_mem_s25 {k : ℕ} (h : ¬ (k % 5 = 0 ∧ k % 25 ≠ 0)) : k % 25 ∈ c10_s25 := by
  simp only [c10_s25, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
  refine ⟨by omega, ?_⟩
  rintro ⟨j, ⟨hj1, hj2⟩, hj⟩
  exact h ⟨by omega, by omega⟩

lemma c10_mem_s121 {k : ℕ} (h : ¬ (k % 11 = 0 ∧ k % 121 ≠ 0)) : k % 121 ∈ c10_s121 := by
  simp only [c10_s121, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
  refine ⟨by omega, ?_⟩
  rintro ⟨j, ⟨hj1, hj2⟩, hj⟩
  exact h ⟨by omega, by omega⟩

def c11_isEisenNorm (m : ℕ) : Prop :=
  ∃ a b : ℤ, (m : ℤ) = a ^ 2 + a * b + b ^ 2

lemma c11_eisenNorm_div3 {m : ℕ} (hm : c11_isEisenNorm m) (h3 : m % 3 = 0) :
    c11_isEisenNorm (m / 3) := by
  rcases hm with ⟨a, b, hab⟩
  set q := (a - b) / 3
  set r := (a - b) % 3
  have hab_sub : a - b = 3 * q + r := by omega
  have h1 : a ^ 2 + a * b + b ^ 2 = 3 * (b ^ 2 + 3 * b * q + b * r + 3 * q ^ 2 + 2 * q * r) + r ^ 2 := by
    have ha : a = b + 3 * q + r := by omega
    rw [ha]; ring
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hr0 : r = 0 := by
    rcases hr with h | h | h
    · exact h
    · rw [h] at h1; omega
    · rw [h] at h1; omega
  refine ⟨b + q, q, ?_⟩
  have h2 : a ^ 2 + a * b + b ^ 2 = 3 * ((b + q) ^ 2 + (b + q) * q + q ^ 2) := by
    rw [hr0] at h1; linarith
  omega

lemma c11_eisenNorm_div5 {m : ℕ} (hm : c11_isEisenNorm m) (h5 : m % 5 = 0) :
    m % 25 = 0 ∧ c11_isEisenNorm (m / 25) := by
  rcases hm with ⟨a, b, hab⟩
  set x := (2 * a + b) % 5
  set qx := (2 * a + b) / 5
  set y := b % 5
  set qy := b / 5
  have h4m : 4 * (m : ℤ) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by
    rw [hab]; ring
  have hx_eq : 2 * a + b = 5 * qx + x := by omega
  have hy_eq : b = 5 * qy + y := by omega
  have hmod : 4 * (m : ℤ) =
      5 * (5 * qx ^ 2 + 2 * qx * x + 15 * qy ^ 2 + 6 * qy * y) + (x ^ 2 + 3 * y ^ 2) := by
    rw [h4m, hx_eq, hy_eq]; ring
  have h5xy : (x ^ 2 + 3 * y ^ 2) % 5 = 0 := by omega
  have hx_r : (x = 0 ∧ x ^ 2 % 5 = 0) ∨ ((x = 1 ∨ x = 4) ∧ x ^ 2 % 5 = 1) ∨
      ((x = 2 ∨ x = 3) ∧ x ^ 2 % 5 = 4) := by
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases this with h | h | h | h | h <;> rw [h] <;> decide
  have hy_r : (y = 0 ∧ (3 * y ^ 2) % 5 = 0) ∨ ((y = 1 ∨ y = 4) ∧ (3 * y ^ 2) % 5 = 3) ∨
      ((y = 2 ∨ y = 3) ∧ (3 * y ^ 2) % 5 = 2) := by
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases this with h | h | h | h | h <;> rw [h] <;> decide
  have hxy0 : x = 0 ∧ y = 0 := by
    rcases hx_r with ⟨hx0, hx1⟩ | ⟨_, hx1⟩ | ⟨_, hx1⟩ <;>
      rcases hy_r with ⟨hy0, hy1⟩ | ⟨_, hy1⟩ | ⟨_, hy1⟩
    · exact ⟨hx0, hy0⟩
    all_goals omega
  set qa := a / 5
  set qb := b / 5
  have ha5 : a = 5 * qa := by omega
  have hb5 : b = 5 * qb := by omega
  have h25 : (m : ℤ) = 25 * (qa ^ 2 + qa * qb + qb ^ 2) := by
    rw [hab, ha5, hb5]; ring
  refine ⟨by omega, qa, qb, ?_⟩
  omega

lemma c11_card_mod_le {S : Finset ℕ} {M d r : ℕ}
    (hS : ∀ m ∈ S, m ≤ M ∧ m % d = r) :
    S.card ≤ M / d + 1 := by
  have hinj : Set.InjOn (fun m => m / d) (S : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' := (hS x hx).2
    have hy' := (hS y hy).2
    rw [← Nat.div_add_mod x d, ← Nat.div_add_mod y d, hxy, hx', hy']
  have himg : S.image (fun m => m / d) ⊆ Finset.range (M / d + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
    rw [Finset.mem_range]
    have hdiv : m / d ≤ M / d := Nat.div_le_div_right (hS m hm).1
    omega
  have h1 := Finset.card_image_of_injOn hinj
  have h2 := Finset.card_le_card himg
  rw [Finset.card_range] at h2
  omega

lemma c11_card_le_of_pos_le {S : Finset ℕ} {M : ℕ} (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ M) :
    S.card ≤ M := by
  have hsub : S ⊆ Finset.Icc 1 M := by
    intro m hm
    rw [Finset.mem_Icc]
    exact hS m hm
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hle
  omega

lemma c12_eisenNorm_mod3 {m : ℕ} (hm : c11_isEisenNorm m) : m % 3 ≠ 2 := by
  rcases hm with ⟨a, b, h⟩
  exact c10_eisenstein_mod3 h

lemma c12_eisenNorm_card_cop30 {S : Finset ℕ} {M : ℕ}
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ M ∧ c11_isEisenNorm m ∧
      m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 0) :
    1500 * S.card ≤ 200 * M + 6000 := by
  let S1 := S.filter (fun m => m % 30 = 1)
  let S7 := S.filter (fun m => m % 30 = 7)
  let S13 := S.filter (fun m => m % 30 = 13)
  let S19 := S.filter (fun m => m % 30 = 19)
  have hsub : S ⊆ ((S1 ∪ S7) ∪ S13) ∪ S19 := by
    intro m hm
    rcases hS m hm with ⟨_, _, hE, h2, h3, h5⟩
    have hm3 : m % 3 ≠ 2 := c12_eisenNorm_mod3 hE
    have hcases : m % 30 = 1 ∨ m % 30 = 7 ∨ m % 30 = 13 ∨ m % 30 = 19 := by omega
    rcases hcases with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hm, h⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hm, h⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hm, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h⟩)
  have hcard : S.card ≤ S1.card + S7.card + S13.card + S19.card := by
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le ((S1 ∪ S7) ∪ S13) S19
    have h2 := Finset.card_union_le (S1 ∪ S7) S13
    have h3 := Finset.card_union_le S1 S7
    omega
  have hc1 : S1.card ≤ M / 30 + 1 := c11_card_mod_le (fun m hm =>
    ⟨(hS m (Finset.mem_filter.mp hm).1).2.1, (Finset.mem_filter.mp hm).2⟩)
  have hc7 : S7.card ≤ M / 30 + 1 := c11_card_mod_le (fun m hm =>
    ⟨(hS m (Finset.mem_filter.mp hm).1).2.1, (Finset.mem_filter.mp hm).2⟩)
  have hc13 : S13.card ≤ M / 30 + 1 := c11_card_mod_le (fun m hm =>
    ⟨(hS m (Finset.mem_filter.mp hm).1).2.1, (Finset.mem_filter.mp hm).2⟩)
  have hc19 : S19.card ≤ M / 30 + 1 := c11_card_mod_le (fun m hm =>
    ⟨(hS m (Finset.mem_filter.mp hm).1).2.1, (Finset.mem_filter.mp hm).2⟩)
  omega

lemma c12_eisenNorm_card_cop25 {S : Finset ℕ} {M : ℕ}
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ M ∧ c11_isEisenNorm m ∧ m % 2 ≠ 0 ∧ m % 5 ≠ 0) :
    1500 * S.card ≤ 301 * M + 13500000 := by
  induction M using Nat.strong_induction_on generalizing S with
  | h M ih =>
    by_cases hM : M < 9000
    · have hle : S.card ≤ M := c11_card_le_of_pos_le (fun m hm =>
        ⟨(hS m hm).1, (hS m hm).2.1⟩)
      omega
    · let S0 := S.filter (fun m => m % 3 = 0)
      let S1 := S.filter (fun m => m % 3 ≠ 0)
      have hsplit : S.card = S0.card + S1.card := by
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro x hx0 hx1
          exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx0).2
        have hunion : S0 ∪ S1 = S := by
          ext x
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hS1 : 1500 * S1.card ≤ 200 * M + 6000 := by
        apply c12_eisenNorm_card_cop30
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmS, hm3⟩
        rcases hS m hmS with ⟨h1, h2, hE, h2n, h5n⟩
        exact ⟨h1, h2, hE, h2n, hm3, h5n⟩
      let T := S0.image (fun m => m / 3)
      have hcard0 : S0.card = T.card := by
        symm
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        dsimp only at hxy
        have hx3 := (Finset.mem_filter.mp hx).2
        have hy3 := (Finset.mem_filter.mp hy).2
        omega
      have hT : 1500 * T.card ≤ 301 * (M / 3) + 13500000 := by
        apply ih (M / 3) (by omega)
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨m, hm0, rfl⟩
        rcases Finset.mem_filter.mp hm0 with ⟨hmS, hm3⟩
        rcases hS m hmS with ⟨h1, h2, hE, h2n, h5n⟩
        exact ⟨by omega, by omega, c11_eisenNorm_div3 hE hm3, by omega, by omega⟩
      omega

lemma c12_eisenNorm_div2 {m : ℕ} (hm : c11_isEisenNorm m) (h2 : m % 2 = 0) :
    m % 4 = 0 ∧ c11_isEisenNorm (m / 4) := by
  rcases hm with ⟨a, b, h⟩
  set x : ℤ := a / 2
  set y : ℤ := b / 2
  have ha0 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb0 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : a % 2 = 0 ∧ b % 2 = 0 := by
    rcases ha0 with ha | ha <;> rcases hb0 with hb | hb
    · exact ⟨ha, hb⟩
    · exfalso
      have hae : a = 2 * x := by omega
      have hbe : b = 2 * y + 1 := by omega
      have heq : (m : ℤ) = 2 * (2 * x ^ 2 + 2 * x * y + x + 2 * y ^ 2 + 2 * y) + 1 := by
        rw [h, hae, hbe]; ring
      omega
    · exfalso
      have hae : a = 2 * x + 1 := by omega
      have hbe : b = 2 * y := by omega
      have heq : (m : ℤ) = 2 * (2 * x ^ 2 + 2 * x + 2 * x * y + y + 2 * y ^ 2) + 1 := by
        rw [h, hae, hbe]; ring
      omega
    · exfalso
      have hae : a = 2 * x + 1 := by omega
      have hbe : b = 2 * y + 1 := by omega
      have heq : (m : ℤ) = 2 * (2 * x ^ 2 + 3 * x + 2 * x * y + 3 * y + 2 * y ^ 2 + 1) + 1 := by
        rw [h, hae, hbe]; ring
      omega
  have ha2 : a = 2 * x := by omega
  have hb2 : b = 2 * y := by omega
  have h4 : (m : ℤ) = 4 * (x ^ 2 + x * y + y ^ 2) := by
    rw [h, ha2, hb2]; ring
  have hm4 : m % 4 = 0 := by omega
  refine ⟨hm4, x, y, ?_⟩
  have hdiv : (4 : ℤ) * ((m / 4 : ℕ) : ℤ) = (m : ℤ) := by
    exact_mod_cast (by omega : 4 * (m / 4) = m)
  linarith

lemma c12_eisenNorm_card_cop5 {S : Finset ℕ} {M : ℕ}
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ M ∧ c11_isEisenNorm m ∧ m % 5 ≠ 0) :
    4500 * S.card ≤ 1208 * M + 60750000000 := by
  induction M using Nat.strong_induction_on generalizing S with
  | h M ih =>
    by_cases hM : M < 13500000
    · have hle : S.card ≤ M := c11_card_le_of_pos_le (fun m hm =>
        ⟨(hS m hm).1, (hS m hm).2.1⟩)
      omega
    · let S0 := S.filter (fun m => m % 2 = 0)
      let S1 := S.filter (fun m => m % 2 ≠ 0)
      have hsplit : S.card = S0.card + S1.card := by
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro x hx0 hx1
          exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx0).2
        have hunion : S0 ∪ S1 = S := by
          ext x
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hS1 : 1500 * S1.card ≤ 301 * M + 13500000 := by
        apply c12_eisenNorm_card_cop25
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmS, hm2⟩
        rcases hS m hmS with ⟨h1, h2, hE, h5n⟩
        exact ⟨h1, h2, hE, hm2, h5n⟩
      let T := S0.image (fun m => m / 4)
      have hcard0 : S0.card = T.card := by
        symm
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        dsimp only at hxy
        rcases Finset.mem_filter.mp hx with ⟨hxS, hx2⟩
        rcases Finset.mem_filter.mp hy with ⟨hyS, hy2⟩
        have hx4 := (c12_eisenNorm_div2 (hS x hxS).2.2.1 hx2).1
        have hy4 := (c12_eisenNorm_div2 (hS y hyS).2.2.1 hy2).1
        omega
      have hT : 4500 * T.card ≤ 1208 * (M / 4) + 60750000000 := by
        apply ih (M / 4) (by omega)
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨m, hm0, rfl⟩
        rcases Finset.mem_filter.mp hm0 with ⟨hmS, hm2⟩
        rcases hS m hmS with ⟨h1, h2, hE, h5n⟩
        rcases c12_eisenNorm_div2 hE hm2 with ⟨hm4, hE4⟩
        exact ⟨by omega, by omega, hE4, by omega⟩
      omega

lemma c12_eisenNorm_card_le_4500 {S : Finset ℕ} {M : ℕ}
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ M ∧ c11_isEisenNorm m) :
    4500 * S.card ≤ 1275 * M + 17100000000000 := by
  induction M using Nat.strong_induction_on generalizing S with
  | h M ih =>
    by_cases hM : M < 3800000000
    · have hle : S.card ≤ M := c11_card_le_of_pos_le (fun m hm =>
        ⟨(hS m hm).1, (hS m hm).2.1⟩)
      omega
    · let S0 := S.filter (fun m => m % 5 = 0)
      let S1 := S.filter (fun m => m % 5 ≠ 0)
      have hsplit : S.card = S0.card + S1.card := by
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro x hx0 hx1
          exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx0).2
        have hunion : S0 ∪ S1 = S := by
          ext x
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hS1 : 4500 * S1.card ≤ 1208 * M + 60750000000 := by
        apply c12_eisenNorm_card_cop5
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmS, hm5⟩
        rcases hS m hmS with ⟨h1, h2, hE⟩
        exact ⟨h1, h2, hE, hm5⟩
      let T := S0.image (fun m => m / 25)
      have hcard0 : S0.card = T.card := by
        symm
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        dsimp only at hxy
        rcases Finset.mem_filter.mp hx with ⟨hxS, hx5⟩
        rcases Finset.mem_filter.mp hy with ⟨hyS, hy5⟩
        have hx25 := (c11_eisenNorm_div5 (hS x hxS).2.2 hx5).1
        have hy25 := (c11_eisenNorm_div5 (hS y hyS).2.2 hy5).1
        omega
      have hT : 4500 * T.card ≤ 1275 * (M / 25) + 17100000000000 := by
        apply ih (M / 25) (by omega)
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨m, hm0, rfl⟩
        rcases Finset.mem_filter.mp hm0 with ⟨hmS, hm5⟩
        rcases hS m hmS with ⟨h1, h2, hE⟩
        rcases c11_eisenNorm_div5 hE hm5 with ⟨hm25, hE25⟩
        exact ⟨by omega, by omega, hE25⟩
      omega

lemma c12_eisenNorm_card_le {S : Finset ℕ} {M : ℕ}
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ M ∧ c11_isEisenNorm m) :
    60 * S.card ≤ 17 * M + 228000000000 := by
  have h := c12_eisenNorm_card_le_4500 hS
  omega

lemma c12_tri_inj_card_le {S : Finset (ℤ × ℤ)} {m : ℕ} {f : ℤ × ℤ → ℕ × ℕ}
    (hinj : Set.InjOn f S)
    (hmap : ∀ p ∈ S, (f p).1 + (f p).2 < m) :
    2 * S.card ≤ m * (m + 1) := by
  let T := ((Finset.range m) ×ˢ (Finset.range m)).filter (fun q => q.1 + q.2 < m)
  have hsub : S.image f ⊆ T := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hlt := hmap p hp
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hlt⟩
  have hcard : S.card ≤ T.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hT : 2 * T.card = m * (m + 1) := c10_tri_card m
  omega

lemma c12_dodecPts_card_ge (m : ℕ) : 45 * m ^ 2 ≤ (c10_dodecPts m).card := by
  let H := c10_hexPts m
  let C1 := H.filter (fun p => 7 * (m : ℤ) < 2 * p.1 + p.2)
  let C2 := H.filter (fun p => 2 * p.1 + p.2 < -(7 * (m : ℤ)))
  let C3 := H.filter (fun p => 7 * (m : ℤ) < p.1 + 2 * p.2)
  let C4 := H.filter (fun p => p.1 + 2 * p.2 < -(7 * (m : ℤ)))
  let C5 := H.filter (fun p => 7 * (m : ℤ) < p.1 - p.2)
  let C6 := H.filter (fun p => p.1 - p.2 < -(7 * (m : ℤ)))
  have hH_mem : ∀ p ∈ H, |p.1| ≤ 4 * (m : ℤ) ∧ |p.2| ≤ 4 * (m : ℤ) ∧ |p.1 + p.2| ≤ 4 * (m : ℤ) := by
    intro p hp
    simp only [H, c10_hexPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact ⟨abs_le.mpr hp.1.1, abs_le.mpr hp.1.2, hp.2⟩
  have hsub : H ⊆ (((((c10_dodecPts m ∪ C1) ∪ C2) ∪ C3) ∪ C4) ∪ C5) ∪ C6 := by
    intro p hp
    by_cases h1 : 7 * (m : ℤ) < 2 * p.1 + p.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, h1⟩))))))
    by_cases h2 : 2 * p.1 + p.2 < -(7 * (m : ℤ))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)))))
    by_cases h3 : 7 * (m : ℤ) < p.1 + 2 * p.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h3⟩))))
    by_cases h4 : p.1 + 2 * p.2 < -(7 * (m : ℤ))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h4⟩)))
    by_cases h5 : 7 * (m : ℤ) < p.1 - p.2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h5⟩))
    by_cases h6 : p.1 - p.2 < -(7 * (m : ℤ))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h6⟩)
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)))))
    simp only [c10_dodecPts, Finset.mem_filter]
    exact ⟨hp, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩,
      abs_le.mpr ⟨by omega, by omega⟩⟩
  have hc1 : 2 * C1.card ≤ m * (m + 1) := by
    apply c12_tri_inj_card_le (f := fun p => ((4 * (m : ℤ) - p.1).toNat, (4 * (m : ℤ) - p.1 - p.2).toNat))
    · intro p hp q hq heq
      rcases Finset.mem_filter.mp hp with ⟨hpH, _⟩
      rcases Finset.mem_filter.mp hq with ⟨hqH, _⟩
      have hpB := hH_mem p hpH; have hqB := hH_mem q hqH
      have hpa := abs_le.mp hpB.1; have hpab := abs_le.mp hpB.2.2
      have hqa := abs_le.mp hqB.1; have hqab := abs_le.mp hqB.2.2
      have e1 : (4 * (m : ℤ) - p.1).toNat = (4 * (m : ℤ) - q.1).toNat := congrArg Prod.fst heq
      have e2 : (4 * (m : ℤ) - p.1 - p.2).toNat = (4 * (m : ℤ) - q.1 - q.2).toNat := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpH, hlt⟩
      have hpB := hH_mem p hpH
      have hpa := abs_le.mp hpB.1; have hpab := abs_le.mp hpB.2.2
      omega
  have hc2 : 2 * C2.card ≤ m * (m + 1) := by
    apply c12_tri_inj_card_le (f := fun p => ((4 * (m : ℤ) + p.1).toNat, (4 * (m : ℤ) + p.1 + p.2).toNat))
    · intro p hp q hq heq
      rcases Finset.mem_filter.mp hp with ⟨hpH, _⟩
      rcases Finset.mem_filter.mp hq with ⟨hqH, _⟩
      have hpB := hH_mem p hpH; have hqB := hH_mem q hqH
      have hpa := abs_le.mp hpB.1; have hpab := abs_le.mp hpB.2.2
      have hqa := abs_le.mp hqB.1; have hqab := abs_le.mp hqB.2.2
      have e1 : (4 * (m : ℤ) + p.1).toNat = (4 * (m : ℤ) + q.1).toNat := congrArg Prod.fst heq
      have e2 : (4 * (m : ℤ) + p.1 + p.2).toNat = (4 * (m : ℤ) + q.1 + q.2).toNat := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpH, hlt⟩
      have hpB := hH_mem p hpH
      have hpa := abs_le.mp hpB.1; have hpab := abs_le.mp hpB.2.2
      omega
  have hc3 : 2 * C3.card ≤ m * (m + 1) := by
    apply c12_tri_inj_card_le (f := fun p => ((4 * (m : ℤ) - p.2).toNat, (4 * (m : ℤ) - p.1 - p.2).toNat))
    · intro p hp q hq heq
      rcases Finset.mem_filter.mp hp with ⟨hpH, _⟩
      rcases Finset.mem_filter.mp hq with ⟨hqH, _⟩
      have hpB := hH_mem p hpH; have hqB := hH_mem q hqH
      have hpb := abs_le.mp hpB.2.1; have hpab := abs_le.mp hpB.2.2
      have hqb := abs_le.mp hqB.2.1; have hqab := abs_le.mp hqB.2.2
      have e1 : (4 * (m : ℤ) - p.2).toNat = (4 * (m : ℤ) - q.2).toNat := congrArg Prod.fst heq
      have e2 : (4 * (m : ℤ) - p.1 - p.2).toNat = (4 * (m : ℤ) - q.1 - q.2).toNat := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpH, hlt⟩
      have hpB := hH_mem p hpH
      have hpb := abs_le.mp hpB.2.1; have hpab := abs_le.mp hpB.2.2
      omega
  have hc4 : 2 * C4.card ≤ m * (m + 1) := by
    apply c12_tri_inj_card_le (f := fun p => ((4 * (m : ℤ) + p.2).toNat, (4 * (m : ℤ) + p.1 + p.2).toNat))
    · intro p hp q hq heq
      rcases Finset.mem_filter.mp hp with ⟨hpH, _⟩
      rcases Finset.mem_filter.mp hq with ⟨hqH, _⟩
      have hpB := hH_mem p hpH; have hqB := hH_mem q hqH
      have hpb := abs_le.mp hpB.2.1; have hpab := abs_le.mp hpB.2.2
      have hqb := abs_le.mp hqB.2.1; have hqab := abs_le.mp hqB.2.2
      have e1 : (4 * (m : ℤ) + p.2).toNat = (4 * (m : ℤ) + q.2).toNat := congrArg Prod.fst heq
      have e2 : (4 * (m : ℤ) + p.1 + p.2).toNat = (4 * (m : ℤ) + q.1 + q.2).toNat := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpH, hlt⟩
      have hpB := hH_mem p hpH
      have hpb := abs_le.mp hpB.2.1; have hpab := abs_le.mp hpB.2.2
      omega
  have hc5 : 2 * C5.card ≤ m * (m + 1) := by
    apply c12_tri_inj_card_le (f := fun p => ((4 * (m : ℤ) - p.1).toNat, (4 * (m : ℤ) + p.2).toNat))
    · intro p hp q hq heq
      rcases Finset.mem_filter.mp hp with ⟨hpH, _⟩
      rcases Finset.mem_filter.mp hq with ⟨hqH, _⟩
      have hpB := hH_mem p hpH; have hqB := hH_mem q hqH
      have hpa := abs_le.mp hpB.1; have hpb := abs_le.mp hpB.2.1
      have hqa := abs_le.mp hqB.1; have hqb := abs_le.mp hqB.2.1
      have e1 : (4 * (m : ℤ) - p.1).toNat = (4 * (m : ℤ) - q.1).toNat := congrArg Prod.fst heq
      have e2 : (4 * (m : ℤ) + p.2).toNat = (4 * (m : ℤ) + q.2).toNat := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpH, hlt⟩
      have hpB := hH_mem p hpH
      have hpa := abs_le.mp hpB.1; have hpb := abs_le.mp hpB.2.1
      omega
  have hc6 : 2 * C6.card ≤ m * (m + 1) := by
    apply c12_tri_inj_card_le (f := fun p => ((4 * (m : ℤ) + p.1).toNat, (4 * (m : ℤ) - p.2).toNat))
    · intro p hp q hq heq
      rcases Finset.mem_filter.mp hp with ⟨hpH, _⟩
      rcases Finset.mem_filter.mp hq with ⟨hqH, _⟩
      have hpB := hH_mem p hpH; have hqB := hH_mem q hqH
      have hpa := abs_le.mp hpB.1; have hpb := abs_le.mp hpB.2.1
      have hqa := abs_le.mp hqB.1; have hqb := abs_le.mp hqB.2.1
      have e1 : (4 * (m : ℤ) + p.1).toNat = (4 * (m : ℤ) + q.1).toNat := congrArg Prod.fst heq
      have e2 : (4 * (m : ℤ) - p.2).toNat = (4 * (m : ℤ) - q.2).toNat := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpH, hlt⟩
      have hpB := hH_mem p hpH
      have hpa := abs_le.mp hpB.1; have hpb := abs_le.mp hpB.2.1
      omega
  have hHcard : H.card = 48 * m ^ 2 + 12 * m + 1 := c10_hexPts_card m
  have hle0 := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (((((c10_dodecPts m ∪ C1) ∪ C2) ∪ C3) ∪ C4) ∪ C5) C6
  have hu2 := Finset.card_union_le ((((c10_dodecPts m ∪ C1) ∪ C2) ∪ C3) ∪ C4) C5
  have hu3 := Finset.card_union_le (((c10_dodecPts m ∪ C1) ∪ C2) ∪ C3) C4
  have hu4 := Finset.card_union_le ((c10_dodecPts m ∪ C1) ∪ C2) C3
  have hu5 := Finset.card_union_le (c10_dodecPts m ∪ C1) C2
  have hu6 := Finset.card_union_le (c10_dodecPts m) C1
  have hsq : m * (m + 1) = m ^ 2 + m := by ring
  omega

lemma c12_dodec_norm_le {m : ℕ} {p : ℤ × ℤ} (hp : p ∈ c10_dodecPts m) :
    p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ 13 * (m : ℤ) ^ 2 := by
  simp only [c10_dodecPts, c10_hexPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  exact c10_dodec_norm_le (abs_le.mpr hp.1.1.1) (abs_le.mpr hp.1.1.2) hp.1.2 hp.2.1 hp.2.2.1 hp.2.2.2

lemma c12_dodec_diff_norm {m : ℕ} {p q : ℤ × ℤ}
    (hp : p ∈ c10_dodecPts m) (hq : q ∈ c10_dodecPts m) (hne : p ≠ q) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 52 * m ^ 2 ∧ c11_isEisenNorm k ∧
      dist (c10_eisensteinPt p) (c10_eisensteinPt q) ^ 2 = (k : ℝ) := by
  set a : ℤ := p.1 - q.1
  set b : ℤ := p.2 - q.2
  have hpos : 0 < a ^ 2 + a * b + b ^ 2 := by
    by_contra hle
    have h4 : 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
    have hb0 : b = 0 := by nlinarith
    have ha0 : a = 0 := by nlinarith
    exact hne (Prod.ext (by omega) (by omega))
  have hle : a ^ 2 + a * b + b ^ 2 ≤ 52 * (m : ℤ) ^ 2 := by
    have hdiff := c10_eisenstein_diff_norm_le (c12_dodec_norm_le hp) (c12_dodec_norm_le hq)
    linarith
  let k : ℕ := (a ^ 2 + a * b + b ^ 2).toNat
  have hk_eq : (k : ℤ) = a ^ 2 + a * b + b ^ 2 := Int.toNat_of_nonneg (by omega)
  refine ⟨k, ?_, ?_, ⟨a, b, hk_eq⟩, ?_⟩
  · omega
  · have hle' : (k : ℤ) ≤ ((52 * m ^ 2 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hle'
  · rw [c10_eisensteinPt_dist_sq]
    have hcast : ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) = (k : ℝ) := by
      rw [← hk_eq]
      norm_cast
    simpa only [a, b] using hcast

lemma c13_dodec_distinctDistances_le (m : ℕ) :
    60 * distinctDistances ((c10_dodecPts m).image c10_eisensteinPt) ≤
      17 * (52 * m ^ 2) + 228000000000 := by
  let A : Finset (EuclideanSpace ℝ (Fin 2)) := (c10_dodecPts m).image c10_eisensteinPt
  let D : Finset ℝ := distanceSet A
  let g : ℝ → ℕ := fun d => Nat.floor (d ^ 2)
  have hd_prop : ∀ d ∈ D, 0 ≤ d ∧ 1 ≤ g d ∧ g d ≤ 52 * m ^ 2 ∧
      c11_isEisenNorm (g d) ∧ d ^ 2 = ((g d : ℕ) : ℝ) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨x, y⟩, hpair, rfl⟩
    rw [Finset.mem_offDiag] at hpair
    rcases hpair with ⟨hx, hy, hne⟩
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h => hne (congrArg c10_eisensteinPt h)
    rcases c12_dodec_diff_norm hp hq hpq with ⟨k, hk1, hk2, hke, hdist⟩
    have hg : g (dist (c10_eisensteinPt p) (c10_eisensteinPt q)) = k := by
      show Nat.floor (dist (c10_eisensteinPt p) (c10_eisensteinPt q) ^ 2) = k
      rw [hdist, Nat.floor_natCast]
    exact ⟨dist_nonneg, hg ▸ hk1, hg ▸ hk2, hg ▸ hke, hg ▸ hdist⟩
  have hinj : Set.InjOn g (D : Set ℝ) := by
    intro d1 hd1 d2 hd2 hEq
    have h1 := hd_prop d1 hd1
    have h2 := hd_prop d2 hd2
    have hsq : d1 ^ 2 = d2 ^ 2 := by
      rw [h1.2.2.2.2, h2.2.2.2.2, hEq]
    nlinarith [h1.1, h2.1]
  have hcard : (D.image g).card = D.card := Finset.card_image_of_injOn hinj
  have hS : ∀ k ∈ D.image g, 1 ≤ k ∧ k ≤ 52 * m ^ 2 ∧ c11_isEisenNorm k := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
    have h := hd_prop d hd
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hle := c12_eisenNorm_card_le hS
  rw [hcard] at hle
  exact hle

lemma c13_three_mul_minDist_lt_eventually :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → 3 * EuclideanGeometry.minimalDistinctDistances n + 1 < n := by
  refine ⟨45 * 200000 ^ 2, ?_⟩
  intro n hn
  let k : ℕ := Nat.sqrt (n / 45)
  let m : ℕ := k + 1
  have hk_ge : 200000 ≤ k := by
    rw [Nat.le_sqrt]
    omega
  have h45k2 : 45 * k ^ 2 ≤ n := by
    have hsq : k * k ≤ n / 45 := Nat.sqrt_le (n / 45)
    have h1 : k ^ 2 ≤ n / 45 := by nlinarith
    omega
  have hn_le : n ≤ 45 * m ^ 2 := by
    have hlt : n / 45 < m * m := Nat.lt_succ_sqrt (n / 45)
    have h1 : n / 45 + 1 ≤ m ^ 2 := by nlinarith
    omega
  let B : Finset (EuclideanSpace ℝ (Fin 2)) := (c10_dodecPts m).image c10_eisensteinPt
  have hB_card : n ≤ B.card := by
    have hinj : B.card = (c10_dodecPts m).card :=
      Finset.card_image_of_injective _ c10_eisensteinPt_inj
    have hge := c12_dodecPts_card_ge m
    omega
  rcases Finset.exists_subset_card_eq hB_card with ⟨A, hAB, hAcard⟩
  have hmin_le : EuclideanGeometry.minimalDistinctDistances n ≤ distinctDistances A := by
    exact Nat.sInf_le ⟨A, hAcard, rfl⟩
  have hsub_le : distinctDistances A ≤ distinctDistances B := by
    apply Finset.card_le_card
    apply Finset.image_subset_image
    intro p hp
    rw [Finset.mem_offDiag] at hp ⊢
    exact ⟨hAB hp.1, hAB hp.2.1, hp.2.2⟩
  have hB_le : 60 * distinctDistances B ≤ 17 * (52 * m ^ 2) + 228000000000 :=
    c13_dodec_distinctDistances_le m
  have h60 : 60 * EuclideanGeometry.minimalDistinctDistances n ≤ 884 * (k + 1) ^ 2 + 228000000000 := by
    have hm_eq : m = k + 1 := rfl
    rw [hm_eq] at hB_le
    omega
  have hkk : 200000 * k ≤ k ^ 2 := by nlinarith
  have hk2 : 40000000000 ≤ k ^ 2 := by nlinarith
  have h20 : 60 * EuclideanGeometry.minimalDistinctDistances n + 20 < 20 * n := by
    nlinarith [hk_ge, h45k2, h60, hkk, hk2]
  omega

lemma probe_isopt (n : ℕ) (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (h1 : B.card = n) (h2 : distinctDistances B = EuclideanGeometry.minimalDistinctDistances n) :
    Erdos91.IsOptimal B n := by
  exact ⟨h1, h2⟩

lemma probe_diamdeg_pos (B : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
    (h : 0 < c7_diamDeg B p) : 0 < c7_diamDeg B p := h

lemma c15_exists_flat_step_in_window :
    ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M →
      ∃ n : ℕ, M ≤ n ∧ n ≤ 2 * M ∧
        EuclideanGeometry.minimalDistinctDistances n =
          EuclideanGeometry.minimalDistinctDistances (n + 1) := by
  obtain ⟨N0, hN0⟩ := c13_three_mul_minDist_lt_eventually
  refine ⟨max 2 N0, fun M hM => ?_⟩
  have hM2ge : 2 ≤ M := le_trans (le_max_left _ _) hM
  have hMN0 : N0 ≤ M := le_trans (le_max_right _ _) hM
  by_contra hno
  have hstep : ∀ k : ℕ, k ≤ M →
      EuclideanGeometry.minimalDistinctDistances M + k ≤
        EuclideanGeometry.minimalDistinctDistances (M + k) := by
    intro k hk
    induction k with
    | zero => simp only [Nat.add_zero, le_refl]
    | succ k ih =>
      have hk' : k ≤ M := Nat.le_of_succ_le hk
      have hih := ih hk'
      have hne : EuclideanGeometry.minimalDistinctDistances (M + k) ≠
          EuclideanGeometry.minimalDistinctDistances (M + k + 1) := by
        intro heq
        exact hno ⟨M + k, Nat.le_add_right M k, by omega, heq⟩
      have hle : EuclideanGeometry.minimalDistinctDistances (M + k) ≤
          EuclideanGeometry.minimalDistinctDistances (M + k + 1) :=
        c5_minimalDistinctDistances_mono (by omega)
      have hadd : M + (k + 1) = M + k + 1 := by omega
      rw [hadd]
      omega
  have hM2 := hstep M le_rfl
  have hlt := hN0 (2 * M) (by omega)
  have heq : M + M = 2 * M := by omega
  rw [heq] at hM2
  omega

theorem c15_not_unique_at_flat_step_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n =
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ¬ Erdos91.UniqueMinimizer n := by
  obtain ⟨N0, hN0⟩ := c13_three_mul_minDist_lt_eventually
  rw [Filter.eventually_atTop]
  refine ⟨max 2 N0, fun n hn hflat huniq => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨B, hBcard, hBdist⟩ := c2_exists_optimal (n + 1)
  have hBopt : Erdos91.IsOptimal B (n + 1) := ⟨hBcard, hBdist⟩
  have h1lt : 1 < B.card := by omega
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := Finset.one_lt_card.mp h1lt
  have hne : (distanceSet B).Nonempty :=
    ⟨dist x0 y0, (c5_mem_distanceSet B (dist x0 y0)).mpr ⟨x0, hx0, y0, hy0, hxy0, rfl⟩⟩
  set d := (distanceSet B).max' hne
  have hd_mem : d ∈ distanceSet B := Finset.max'_mem (distanceSet B) hne
  have hd_pos : 0 < d := c7_pos_of_mem_distanceSet hd_mem
  have hd_max : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ d := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      rw [dist_self]
      exact le_of_lt hd_pos
    · exact Finset.le_max' (distanceSet B) (dist x y)
        ((c5_mem_distanceSet B (dist x y)).mpr ⟨x, hx, y, hy, hxy, rfl⟩)
  have hconv : ∀ p ∈ B, p ∉ convexHull ℝ
      ((B.erase p : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp
    have hsc : 1 ≤ c7_starCount B p d :=
      c7_starCount_pos_of_flat_step_unique hn2 hflat huniq hBopt hp hd_mem
    have hpos : 0 < c7_starCount B p d := by omega
    dsimp only [c7_starCount] at hpos
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter] at hq
    have hqB : q ∈ B := hq.1
    have hpq : dist p q = d := hq.2
    exact c8_not_mem_convexHull_erase_of_max_dist (q := q) (fun x hx => by
      rw [hpq]
      exact hd_max x hx q hqB)
  have hno := c8_no_middle_of_convex_position hconv
  have hD : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y ∈ distanceSet B :=
    fun x hx y hy hxy => (c5_mem_distanceSet B (dist x y)).mpr ⟨x, hx, y, hy, hxy, rfl⟩
  have hle : B.card ≤ 3 * (distanceSet B).card + 1 :=
    c10_card_le_three_mul_card_of_no_middle hD hno
  have hcardD : (distanceSet B).card = EuclideanGeometry.minimalDistinctDistances (n + 1) := by
    rw [← c5_probe_distinctDistances_eq B, hBdist]
  have hlt := hN0 n hnN0
  omega

theorem c15_exists_not_unique_in_window :
    ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M →
      ∃ n : ℕ, M ≤ n ∧ n ≤ 2 * M ∧ ¬ Erdos91.UniqueMinimizer n := by
  obtain ⟨N0, hN0⟩ := c15_exists_flat_step_in_window
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp c15_not_unique_at_flat_step_eventually
  refine ⟨max N0 N1, fun M hM => ?_⟩
  obtain ⟨n, hMn, hn2M, hflat⟩ := hN0 M (le_trans (le_max_left _ _) hM)
  exact ⟨n, hMn, hn2M, hN1 n (le_trans (le_max_right _ _) (le_trans hM hMn)) hflat⟩

theorem c15_frequently_not_unique :
    ∃ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n := by
  obtain ⟨N0, hN0⟩ := c15_exists_not_unique_in_window
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨n, hMn, _, hnu⟩ := hN0 (max M N0) (le_max_right _ _)
  exact ⟨n, le_trans (le_max_left _ _) hMn, hnu⟩

theorem c15_target_of_jump_steps_uncond
    (h_jump : ∀ᶠ n : ℕ in Filter.atTop,
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) →
      ¬ Erdos91.UniqueMinimizer n) :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔ True := by
  refine (iff_true _).mpr ?_
  filter_upwards [c15_not_unique_at_flat_step_eventually, h_jump] with n hflat hjump
  rcases Nat.eq_or_lt_of_le (c5_minimalDistinctDistances_mono (Nat.le_succ n)) with heq | hlt
  · exact hflat heq
  · exact hjump hlt

theorem c15_two_thirds_density_not_unique :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∃ S : Finset ℕ, S ⊆ Finset.Ico N0 N ∧
        (∀ n ∈ S, ¬ Erdos91.UniqueMinimizer n) ∧
        2 * N + 1 < 3 * S.card + 3 * N0 := by
  obtain ⟨N1, hN1⟩ := c13_three_mul_minDist_lt_eventually
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp c15_not_unique_at_flat_step_eventually
  set N0 := max N1 N2
  have hN1N0 : N1 ≤ N0 := le_max_left _ _
  have hN2N0 : N2 ≤ N0 := le_max_right _ _
  refine ⟨N0, fun N hN => ?_⟩
  let P : ℕ → Prop := fun n =>
    EuclideanGeometry.minimalDistinctDistances n =
      EuclideanGeometry.minimalDistinctDistances (n + 1)
  have hflat_add : ∀ k : ℕ,
      k + EuclideanGeometry.minimalDistinctDistances N0 ≤
        ((Finset.Ico N0 (N0 + k)).filter P).card +
          EuclideanGeometry.minimalDistinctDistances (N0 + k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, zero_add, Finset.Ico_self, Finset.filter_empty, Finset.card_empty,
        le_refl]
    | succ k ih =>
      have hadd : N0 + (k + 1) = (N0 + k) + 1 := by omega
      rw [hadd, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right N0 k)]
      have hnotmem : N0 + k ∉ Finset.Ico N0 (N0 + k) := by
        simp only [Finset.mem_Ico]
        omega
      have hmono : EuclideanGeometry.minimalDistinctDistances (N0 + k) ≤
          EuclideanGeometry.minimalDistinctDistances (N0 + k + 1) :=
        c5_minimalDistinctDistances_mono (by omega)
      rw [Finset.filter_insert]
      by_cases hP : P (N0 + k)
      · simp only [hP, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
        dsimp only [P] at hP
        omega
      · simp only [hP, ↓reduceIte]
        dsimp only [P] at hP
        omega
  refine ⟨(Finset.Ico N0 N).filter P, Finset.filter_subset _ _, ?_, ?_⟩
  · intro n hn
    obtain ⟨hnIco, hnP⟩ := Finset.mem_filter.mp hn
    have hnN0 : N0 ≤ n := (Finset.mem_Ico.mp hnIco).1
    exact hN2 n (le_trans hN2N0 hnN0) hnP
  · have hk := hflat_add (N - N0)
    have hsub : N0 + (N - N0) = N := by omega
    rw [hsub] at hk
    have hlt := hN1 N (le_trans hN1N0 hN)
    omega

theorem c15_exists_not_unique_in_half_window :
    ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M →
      ∃ n : ℕ, M ≤ n ∧ 2 * n < 3 * M ∧ ¬ Erdos91.UniqueMinimizer n := by
  obtain ⟨N1, hN1⟩ := c13_three_mul_minDist_lt_eventually
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp c15_not_unique_at_flat_step_eventually
  refine ⟨max N1 N2, fun M hM => ?_⟩
  have hMN1 : N1 ≤ M := le_trans (le_max_left _ _) hM
  have hMN2 : N2 ≤ M := le_trans (le_max_right _ _) hM
  have hflat_ex : ∃ n : ℕ, M ≤ n ∧ n < M + M / 2 ∧
      EuclideanGeometry.minimalDistinctDistances n =
        EuclideanGeometry.minimalDistinctDistances (n + 1) := by
    by_contra hno
    have hstep : ∀ k : ℕ, k ≤ M / 2 →
        EuclideanGeometry.minimalDistinctDistances M + k ≤
          EuclideanGeometry.minimalDistinctDistances (M + k) := by
      intro k hk
      induction k with
      | zero => simp only [Nat.add_zero, le_refl]
      | succ k ih =>
        have hk' : k ≤ M / 2 := Nat.le_of_succ_le hk
        have hih := ih hk'
        have hne : EuclideanGeometry.minimalDistinctDistances (M + k) ≠
            EuclideanGeometry.minimalDistinctDistances (M + k + 1) := by
          intro heq
          exact hno ⟨M + k, Nat.le_add_right M k, by omega, heq⟩
        have hle : EuclideanGeometry.minimalDistinctDistances (M + k) ≤
            EuclideanGeometry.minimalDistinctDistances (M + k + 1) :=
          c5_minimalDistinctDistances_mono (by omega)
        have hadd : M + (k + 1) = M + k + 1 := by omega
        rw [hadd]
        omega
    have hML := hstep (M / 2) le_rfl
    have hlt := hN1 (M + M / 2) (by omega)
    omega
  obtain ⟨n, hMn, hnlt, hflat⟩ := hflat_ex
  exact ⟨n, hMn, by omega, hN2 n (le_trans hMN2 hMn) hflat⟩

theorem c15_unique_minimizer_subset_card_lt_third :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Ico N0 N →
        (∀ n ∈ S, Erdos91.UniqueMinimizer n) →
        3 * S.card + 1 < N := by
  obtain ⟨N1, hN1⟩ := c13_three_mul_minDist_lt_eventually
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp c15_not_unique_at_flat_step_eventually
  set N0 := max N1 N2
  have hN1N0 : N1 ≤ N0 := le_max_left _ _
  have hN2N0 : N2 ≤ N0 := le_max_right _ _
  refine ⟨N0, fun N hN S hSub hS => ?_⟩
  let J : ℕ → Prop := fun n =>
    EuclideanGeometry.minimalDistinctDistances n <
      EuclideanGeometry.minimalDistinctDistances (n + 1)
  have hjump_le : ∀ k : ℕ,
      ((Finset.Ico N0 (N0 + k)).filter J).card +
        EuclideanGeometry.minimalDistinctDistances N0 ≤
          EuclideanGeometry.minimalDistinctDistances (N0 + k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, zero_add,
        le_refl]
    | succ k ih =>
      have hadd : N0 + (k + 1) = (N0 + k) + 1 := by omega
      rw [hadd, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right N0 k)]
      have hnotmem : N0 + k ∉ Finset.Ico N0 (N0 + k) := by
        simp only [Finset.mem_Ico]
        omega
      have hmono : EuclideanGeometry.minimalDistinctDistances (N0 + k) ≤
          EuclideanGeometry.minimalDistinctDistances (N0 + k + 1) :=
        c5_minimalDistinctDistances_mono (by omega)
      rw [Finset.filter_insert]
      by_cases hJ : J (N0 + k)
      · simp only [hJ, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
        dsimp only [J] at hJ
        omega
      · simp only [hJ, ↓reduceIte]
        omega
  have hSsub : S ⊆ (Finset.Ico N0 N).filter J := by
    intro n hn
    have hnIco : n ∈ Finset.Ico N0 N := hSub hn
    have hnN0 : N0 ≤ n := (Finset.mem_Ico.mp hnIco).1
    refine Finset.mem_filter.mpr ⟨hnIco, ?_⟩
    rcases Nat.eq_or_lt_of_le (c5_minimalDistinctDistances_mono (Nat.le_succ n)) with heq | hlt
    · exact False.elim (hN2 n (le_trans hN2N0 hnN0) heq (hS n hn))
    · exact hlt
  have hScard : S.card ≤ ((Finset.Ico N0 N).filter J).card := Finset.card_le_card hSsub
  have hk := hjump_le (N - N0)
  have hsub : N0 + (N - N0) = N := by omega
  rw [hsub] at hk
  have hlt := hN1 N (le_trans hN1N0 hN)
  omega

theorem c15_eventually_unique_implies_jump :
    ∀ᶠ n : ℕ in Filter.atTop,
      Erdos91.UniqueMinimizer n →
      EuclideanGeometry.minimalDistinctDistances n <
        EuclideanGeometry.minimalDistinctDistances (n + 1) := by
  filter_upwards [c15_not_unique_at_flat_step_eventually] with n hflat huniq
  rcases Nat.eq_or_lt_of_le (c5_minimalDistinctDistances_mono (Nat.le_succ n)) with heq | hlt
  · exact False.elim (hflat heq huniq)
  · exact hlt

theorem c15_exists_two_consecutive_not_unique_in_window :
    ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M →
      ∃ n : ℕ, M ≤ n ∧ n + 1 < 3 * M ∧
        ¬ Erdos91.UniqueMinimizer n ∧ ¬ Erdos91.UniqueMinimizer (n + 1) := by
  obtain ⟨N1, hN1⟩ := c13_three_mul_minDist_lt_eventually
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp c15_not_unique_at_flat_step_eventually
  refine ⟨max N1 N2, fun M hM => ?_⟩
  have hMN1 : N1 ≤ M := le_trans (le_max_left _ _) hM
  have hMN2 : N2 ≤ M := le_trans (le_max_right _ _) hM
  have hconsec : ∃ n : ℕ, M ≤ n ∧ n + 1 < 3 * M ∧
      EuclideanGeometry.minimalDistinctDistances n =
        EuclideanGeometry.minimalDistinctDistances (n + 1) ∧
      EuclideanGeometry.minimalDistinctDistances (n + 1) =
        EuclideanGeometry.minimalDistinctDistances (n + 2) := by
    by_contra hno
    have hstep : ∀ k : ℕ, k ≤ M →
        EuclideanGeometry.minimalDistinctDistances M + k ≤
          EuclideanGeometry.minimalDistinctDistances (M + 2 * k) := by
      intro k hk
      induction k with
      | zero => simp only [Nat.mul_zero, Nat.add_zero, le_refl]
      | succ k ih =>
        have hk' : k ≤ M := Nat.le_of_succ_le hk
        have hih := ih hk'
        have hle1 : EuclideanGeometry.minimalDistinctDistances (M + 2 * k) ≤
            EuclideanGeometry.minimalDistinctDistances (M + 2 * k + 1) :=
          c5_minimalDistinctDistances_mono (by omega)
        have hle2 : EuclideanGeometry.minimalDistinctDistances (M + 2 * k + 1) ≤
            EuclideanGeometry.minimalDistinctDistances (M + 2 * k + 2) :=
          c5_minimalDistinctDistances_mono (by omega)
        have hnotboth : ¬ (EuclideanGeometry.minimalDistinctDistances (M + 2 * k) =
              EuclideanGeometry.minimalDistinctDistances (M + 2 * k + 1) ∧
            EuclideanGeometry.minimalDistinctDistances (M + 2 * k + 1) =
              EuclideanGeometry.minimalDistinctDistances (M + 2 * k + 2)) := by
          intro hpair
          exact hno ⟨M + 2 * k, by omega, by omega, hpair.1, hpair.2⟩
        have hadd : M + 2 * (k + 1) = M + 2 * k + 2 := by omega
        rw [hadd]
        omega
    have h3M := hstep M le_rfl
    have hlt := hN1 (3 * M) (by omega)
    have heq : M + 2 * M = 3 * M := by omega
    rw [heq] at h3M
    omega
  obtain ⟨n, hMn, hnlt, hflat1, hflat2⟩ := hconsec
  have hnu1 : ¬ Erdos91.UniqueMinimizer n := hN2 n (le_trans hMN2 hMn) hflat1
  have hflat2' : EuclideanGeometry.minimalDistinctDistances (n + 1) =
      EuclideanGeometry.minimalDistinctDistances (n + 1 + 1) := hflat2
  have hnu2 : ¬ Erdos91.UniqueMinimizer (n + 1) := hN2 (n + 1) (by omega) hflat2'
  exact ⟨n, hMn, hnlt, hnu1, hnu2⟩

theorem c15_frequently_two_consecutive_not_unique :
    ∃ᶠ n : ℕ in Filter.atTop,
      ¬ Erdos91.UniqueMinimizer n ∧ ¬ Erdos91.UniqueMinimizer (n + 1) := by
  obtain ⟨N0, hN0⟩ := c15_exists_two_consecutive_not_unique_in_window
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨n, hMn, _, hnu1, hnu2⟩ := hN0 (max M N0) (le_max_right _ _)
  exact ⟨n, le_trans (le_max_left _ _) hMn, hnu1, hnu2⟩

theorem c15_target_iff_jump_steps :
    (∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos91.UniqueMinimizer n) ↔
      ∀ᶠ n : ℕ in Filter.atTop,
        EuclideanGeometry.minimalDistinctDistances n <
          EuclideanGeometry.minimalDistinctDistances (n + 1) →
        ¬ Erdos91.UniqueMinimizer n := by
  constructor
  · intro h
    filter_upwards [h] with n hn _
    exact hn
  · intro h_jump
    exact (c15_target_of_jump_steps_uncond h_jump).mpr trivial

theorem c15_not_eventually_unique :
    ¬ ∀ᶠ n : ℕ in Filter.atTop, Erdos91.UniqueMinimizer n := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  obtain ⟨n, hn, hnu⟩ := Filter.frequently_atTop.mp c15_frequently_not_unique N
  exact hnu (hN n hn)

theorem c15_not_unique_set_infinite :
    Set.Infinite {n : ℕ | ¬ Erdos91.UniqueMinimizer n} := by
  intro hfin
  let F : Finset ℕ := hfin.toFinset
  obtain ⟨n, hn, hnu⟩ := Filter.frequently_atTop.mp c15_frequently_not_unique (F.sup id + 1)
  have hmem : n ∈ F := hfin.mem_toFinset.mpr hnu
  have hle : id n ≤ F.sup id := Finset.le_sup (f := id) hmem
  dsimp only [id] at hle
  omega

theorem c15_unique_minimizer_card_le_third_plus_const :
    ∃ C : ℕ, ∀ N : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range N →
      (∀ n ∈ S, Erdos91.UniqueMinimizer n) →
      3 * S.card ≤ N + C := by
  obtain ⟨N0, hN0⟩ := c15_unique_minimizer_subset_card_lt_third
  refine ⟨3 * N0, fun N S hSub hS => ?_⟩
  by_cases hN : N0 ≤ N
  · let S1 : Finset ℕ := S.filter (fun n => n < N0)
    let S2 : Finset ℕ := S.filter (fun n => N0 ≤ n)
    have hsubU : S ⊆ S1 ∪ S2 := by
      intro x hx
      rw [Finset.mem_union]
      by_cases hlt : x < N0
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hlt⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, by omega⟩)
    have hcardS : S.card ≤ S1.card + S2.card :=
      le_trans (Finset.card_le_card hsubU) (Finset.card_union_le S1 S2)
    have hS1_sub : S1 ⊆ Finset.range N0 :=
      fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have hS1_card : S1.card ≤ N0 := by
      have h := Finset.card_le_card hS1_sub
      rw [Finset.card_range] at h
      exact h
    have hS2_sub : S2 ⊆ Finset.Ico N0 N :=
      fun x hx => Finset.mem_Ico.mpr
        ⟨(Finset.mem_filter.mp hx).2, Finset.mem_range.mp (hSub (Finset.mem_filter.mp hx).1)⟩
    have hS2_uniq : ∀ n ∈ S2, Erdos91.UniqueMinimizer n :=
      fun n hn => hS n (Finset.mem_filter.mp hn).1
    have hS2_card := hN0 N hN S2 hS2_sub hS2_uniq
    omega
  · have hS_card : S.card ≤ N := by
      have h := Finset.card_le_card hSub
      rw [Finset.card_range] at h
      exact h
    omega

theorem c15_exists_strictly_increasing_not_unique_seq :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, ¬ Erdos91.UniqueMinimizer (f k) := by
  have hex : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ ¬ Erdos91.UniqueMinimizer n := by
    intro m
    obtain ⟨n, hn, hnu⟩ := Filter.frequently_atTop.mp c15_frequently_not_unique (m + 1)
    exact ⟨n, by omega, hnu⟩
  let g : ℕ → ℕ := fun m => Classical.choose (hex m)
  have hg_gt : ∀ m : ℕ, m < g m := fun m => (Classical.choose_spec (hex m)).1
  have hg_nu : ∀ m : ℕ, ¬ Erdos91.UniqueMinimizer (g m) :=
    fun m => (Classical.choose_spec (hex m)).2
  let f : ℕ → ℕ := fun k => Nat.rec (g 0) (fun _ prev => g prev) k
  have hf_succ : ∀ k : ℕ, f (k + 1) = g (f k) := fun _ => rfl
  have hf_lt : ∀ k : ℕ, f k < f (k + 1) := fun k => by
    rw [hf_succ k]
    exact hg_gt (f k)
  have hf_mono : StrictMono f := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases h : a = b
      · subst h
        exact hf_lt a
      · exact lt_trans (ih (by omega)) (hf_lt b)
  refine ⟨f, hf_mono, fun k => ?_⟩
  cases k with
  | zero => exact hg_nu 0
  | succ k =>
    rw [hf_succ k]
    exact hg_nu (f k)

theorem c15_two_consecutive_not_unique_set_infinite :
    Set.Infinite {n : ℕ | ¬ Erdos91.UniqueMinimizer n ∧ ¬ Erdos91.UniqueMinimizer (n + 1)} := by
  intro hfin
  let F : Finset ℕ := hfin.toFinset
  obtain ⟨n, hn, hnu⟩ :=
    Filter.frequently_atTop.mp c15_frequently_two_consecutive_not_unique (F.sup id + 1)
  have hmem : n ∈ F := hfin.mem_toFinset.mpr hnu
  have hle : id n ≤ F.sup id := Finset.le_sup (f := id) hmem
  dsimp only [id] at hle
  omega
