import Mathlib

/-!
# Erdős Problem #91 — Non-Uniqueness of Distinct-Distance Minimizers on Flat Steps, Hexagonal Lattice Bound & Similarity-Invariant Moment Calculus

Standalone Mathlib-only formalization of **82 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #91 (Erdős, 1987)**:

> Suppose $A \subset \mathbb{R}^2$ has $|A| = n$ and minimizes the number of distinct distances
> between points in $A$. Prove that for all sufficiently large $n$ there are at least two
> non-similar minimizing sets (`¬ Erdos91.UniqueMinimizer n`).

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional Non-Uniqueness at Every Flat Step (`c4_not_unique_at_flat_step`,
   `c4_not_unique_in_dyadic`, `c4_frequently_not_unique`, `c4_not_eventually_unique`):**
   Using a pure-`ℕ` mod-900 hexagonal-lattice upper bound (`c3_hex_lattice_upper_bound`:
   `2 * minimalDistinctDistances m + 3 < m` for `m ≥ 25000`), parallel-axis moment invariance
   (`c1_parallel_axis`, `c1_sum_dist_sq_erase`), and the circle lower bound
   (`c2_circle_distinctDistances_lower`), proves unconditionally that:
   - Every flat step `g(n) = g(n+1)` with `n ≥ 25000` admits two non-similar optimal `n`-sets;
   - Every dyadic interval `[N, 2N)` (`N ≥ 25000`) contains a non-unique `n`;
   - Non-uniqueness holds infinitely often (`∃ᶠ n in atTop, ¬ UniqueMinimizer n`).
2. **Exact Jump-Step Reduction (`c5_eventually_not_unique_iff_jump_steps`,
   `c5_card_jump_steps_Ico_le`, `c5_jump_step_extension_maximal`, `c5_optimal_not_cocircular`):**
   Reduces the full conjecture to jump steps `g(n) < g(n+1)` and proves optimal large sets are
   never cocircular.
3. **Similarity-Invariant Moment & Swap Calculus (`c5_not_similar_of_moment_ratio_ne`,
   `c5_not_similar_of_diam_pair_card_ne`, `c5_not_similar_of_mult_moment_ne`,
   `c5_not_unique_of_swap_same_diam_sum_ne`).**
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
