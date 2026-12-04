import Mathlib

/-!
# Erdős Problem #100 — Separated-Distances Planar Diameter Bounds, Kanold `n^{3/4}` & Bisector-Cone Framework

Standalone Mathlib-only formalization of **71 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #100**:

> Let $A \subset \mathbb{R}^2$ be a finite set of $n$ points whose distinct pairwise distances
> differ by at least $1$ (`DistancesSeparated A`). Must $\operatorname{diam}(A) > C n$ for some
> absolute constant $C > 0$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Separated-Distance Packing & Erdős (1946) $\sqrt{n}$ Distinct Distances**
   (`c1_posDistances_card_le_diam`, `c1_two_circle_inter_card_le_two`,
   `c2_erdos_sqrt_distinct_distances`).
2. **Kanold's $\Omega(n^{3/4})$ Diameter Theorem**
   (`c1_kanold_pair_bound`, `c2_kanold_diam_pow_four`, `c2_kanold_rpow_three_fourths`,
   `c4_kanold_dmin_lower_bound`): proves $\operatorname{diam}(A) \ge c n^{3/4}$ unconditionally.
3. **Hyperbola & Exact Bisector-Cone Exclusion + Midpoint Lipschitz / Slab-Trap Framework**
   (`c2_hyperbola_exact_exclusion`, `c2_bisector_forbidden_wedge`, `c2_bisector_forbidden_cone`,
   `c4_exact_bisector_cone_exclusion`, `c5_aligned_pair_cone_bound`,
   `c5_aligned_pair_midpoint_lipschitz`, `c5_two_aligned_pairs_slab_trap`,
   `c5_toy_shifted_columns_height_bound`, `c5_exists_slope_bucket_interval`).
-/

namespace Erdos100

/-- If two distances in A differ, they differ by at least 1. -/
def DistancesSeparated (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
    dist p₁ q₁ ≠ dist p₂ q₂ →
    |dist p₁ q₁ - dist p₂ q₂| ≥ 1

end Erdos100

set_option linter.unusedVariables false


lemma c1_card_le_of_one_separated (S : Finset ℝ) (D : ℝ)
    (hD : 0 ≤ D)
    (hlo : ∀ x ∈ S, (1 : ℝ) ≤ x)
    (hhi : ∀ x ∈ S, x ≤ D)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) ≤ |x - y|) :
    (S.card : ℝ) ≤ D := by
  induction S using Finset.strongInduction generalizing D with
  | H S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨m, hmS, hmax⟩ := S.exists_max_image id hne
      have hm_le : m ≤ D := hhi m hmS
      have hcard : S.card = (S.erase m).card + 1 := (Finset.card_erase_add_one hmS).symm
      by_cases he : (S.erase m).Nonempty
      · have hsub : S.erase m ⊂ S := Finset.erase_ssubset hmS
        have hhi' : ∀ x ∈ S.erase m, x ≤ m - 1 := by
          intro x hx
          have hxS : x ∈ S := Finset.mem_of_mem_erase hx
          have hne_xm : x ≠ m := Finset.ne_of_mem_erase hx
          have hxm : x ≤ m := hmax x hxS
          have hsep' := hsep x hxS m hmS hne_xm
          rw [abs_of_nonpos (sub_nonpos.mpr hxm)] at hsep'
          linarith
        have hm1_nonneg : 0 ≤ m - 1 := by
          obtain ⟨y, hy⟩ := he
          have hy1 : 1 ≤ y := hlo y (Finset.mem_of_mem_erase hy)
          have hym : y ≤ m - 1 := hhi' y hy
          linarith
        have hrec := ih (S.erase m) hsub (m - 1) hm1_nonneg
          (fun x hx => hlo x (Finset.mem_of_mem_erase hx))
          hhi'
          (fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        rw [hcard]
        push_cast
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [hcard, he, Finset.card_empty]
        have hm1 : 1 ≤ m := hlo m hmS
        push_cast
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      simpa using hD

lemma c1_card_le_of_one_separated_interval (S : Finset ℝ) (a b : ℝ)
    (hab : a ≤ b)
    (hlo : ∀ x ∈ S, a ≤ x)
    (hhi : ∀ x ∈ S, x ≤ b)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) ≤ |x - y|) :
    (S.card : ℝ) ≤ b - a + 1 := by
  let T : Finset ℝ := S.image (fun x => x - a + 1)
  have hcard : T.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    linarith
  rw [← hcard]
  apply c1_card_le_of_one_separated T (b - a + 1) (by linarith)
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have := hlo x hx
    linarith
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have := hhi x hx
    linarith
  · intro z₁ hz₁ z₂ hz₂ hne
    rcases Finset.mem_image.mp hz₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨x₂, hx₂, rfl⟩
    have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
    have h := hsep x₁ hx₁ x₂ hx₂ hxne
    have heq : (x₁ - a + 1) - (x₂ - a + 1) = x₁ - x₂ := by ring
    rw [heq]
    exact h

lemma c1_dist_ge_one {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) :
    (1 : ℝ) ≤ dist p q := by
  have hpos : 0 < dist p q := dist_pos.mpr hne
  have hneq : dist p q ≠ dist p p := by
    rw [dist_self]
    exact ne_of_gt hpos
  have hsep := hA p q p p hp hq hp hp hneq
  rw [dist_self, sub_zero, abs_of_pos hpos] at hsep
  exact hsep

lemma c1_dist_le_diam {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) :
    dist p q ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq

lemma c1_one_le_diam {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) (hcard : 2 ≤ A.card) :
    (1 : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : 1 < A.card := by omega
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp h1
  exact le_trans (c1_dist_ge_one hA hp hq hne) (c1_dist_le_diam hp hq)

lemma c1_dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma c1_posDistances_card_le_diam {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) :
    ((((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => dist pq.1 pq.2)).card : ℝ) ≤
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  let S := ((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => dist pq.1 pq.2)
  change (S.card : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  apply c1_card_le_of_one_separated S
    (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))))
    Metric.diam_nonneg
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨p, q⟩, hpq, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hpq
    exact c1_dist_ge_one hA hpq.1.1 hpq.1.2 hpq.2
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨p, q⟩, hpq, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hpq
    exact c1_dist_le_diam hpq.1.1 hpq.1.2
  · intro r₁ hr₁ r₂ hr₂ hne
    rcases Finset.mem_image.mp hr₁ with ⟨⟨p₁, q₁⟩, hpq₁, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨⟨p₂, q₂⟩, hpq₂, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hpq₁ hpq₂
    exact hA p₁ q₁ p₂ q₂ hpq₁.1.1 hpq₁.1.2 hpq₂.1.1 hpq₂.1.2 hne

lemma c1_target_of_linear_posDistances
    (h_gap : ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop,
      ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
        A.card = n → Erdos100.DistancesSeparated A →
          ((((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => dist pq.1 pq.2)).card : ℝ) >
            C * (n : ℝ)) :
    True ↔ ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop,
      ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
        A.card = n → Erdos100.DistancesSeparated A →
          Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) > C * (n : ℝ) := by
  constructor
  · intro _
    rcases h_gap with ⟨C, hC, hEv⟩
    refine ⟨C, hC, hEv.mono fun n hn A hcard hsep => ?_⟩
    exact lt_of_lt_of_le (hn A hcard hsep) (c1_posDistances_card_le_diam hsep)
  · intro _
    trivial

lemma c1_abs_coord_sub_le_dist (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  have hsq : (p i - q i) ^ 2 ≤ dist p q ^ 2 := by
    rw [c1_dist_sq_eq]
    fin_cases i
    · dsimp
      linarith [sq_nonneg (p 1 - q 1)]
    · dsimp
      linarith [sq_nonneg (p 0 - q 0)]
  have habs : |p i - q i| ^ 2 ≤ dist p q ^ 2 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (p i - q i), dist_nonneg (x := p) (y := q)]

lemma c1_not_three_roots_quadratic {A B C t₁ t₂ t₃ : ℝ} (hA : A ≠ 0)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (h1 : A * t₁ ^ 2 + B * t₁ + C = 0)
    (h2 : A * t₂ ^ 2 + B * t₂ + C = 0)
    (h3 : A * t₃ ^ 2 + B * t₃ + C = 0) : False := by
  have h12' : (t₁ - t₂) * (A * (t₁ + t₂) + B) = 0 := by
    linear_combination h1 - h2
  have h13' : (t₁ - t₃) * (A * (t₁ + t₃) + B) = 0 := by
    linear_combination h1 - h3
  have hs12 : A * (t₁ + t₂) + B = 0 :=
    (mul_eq_zero.mp h12').resolve_left (sub_ne_zero.mpr h12)
  have hs13 : A * (t₁ + t₃) + B = 0 :=
    (mul_eq_zero.mp h13').resolve_left (sub_ne_zero.mpr h13)
  have hdiff : A * (t₂ - t₃) = 0 := by
    linear_combination hs12 - hs13
  exact (mul_eq_zero.mp hdiff).elim hA (sub_ne_zero.mpr h23)

lemma c1_two_circle_inter_card_le_two
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) (r₁ r₂ : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ x ∈ S, dist x p = r₁ ∧ dist x q = r₂) :
    S.card ≤ 2 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hlt
  let a : ℝ := 2 * (q 0 - p 0)
  let b : ℝ := 2 * (q 1 - p 1)
  let c : ℝ := r₁ ^ 2 - r₂ ^ 2 - p 0 ^ 2 - p 1 ^ 2 + q 0 ^ 2 + q 1 ^ 2
  have hlin : ∀ u ∈ S, a * u 0 + b * u 1 = c := by
    intro u hu
    have h1 := c1_dist_sq_eq u p
    have h2 := c1_dist_sq_eq u q
    rw [(hS u hu).1] at h1
    rw [(hS u hu).2] at h2
    dsimp only [a, b, c]
    linarith
  have hcirc : ∀ u ∈ S, (u 0 - p 0) ^ 2 + (u 1 - p 1) ^ 2 = r₁ ^ 2 := by
    intro u hu
    have h1 := c1_dist_sq_eq u p
    rw [(hS u hu).1] at h1
    exact h1.symm
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    apply hpq
    ext i
    fin_cases i
    · dsimp; dsimp only [a] at h; linarith
    · dsimp; dsimp only [b] at h; linarith
  have hquad_pos : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases hab with ha | hb
    · positivity
    · positivity
  rcases hab with ha | hb
  · have hcoord_ne : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u 1 ≠ v 1 := by
      intro u hu v hv huv heq
      apply huv
      ext i
      fin_cases i
      · dsimp
        have hu_l := hlin u hu
        have hv_l := hlin v hv
        have h0 : a * (u 0 - v 0) = 0 := by linear_combination hu_l - hv_l - b * heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha)
      · exact heq
    have hqeq : ∀ u ∈ S,
        (a ^ 2 + b ^ 2) * (u 1) ^ 2 +
          (-2 * b * (c - a * p 0) - 2 * a ^ 2 * p 1) * (u 1) +
          ((c - a * p 0) ^ 2 + a ^ 2 * p 1 ^ 2 - a ^ 2 * r₁ ^ 2) = 0 := by
      intro u hu
      have hl := hlin u hu
      have hc := hcirc u hu
      have hau0 : a * u 0 - a * p 0 = (c - a * p 0) - b * u 1 := by linarith
      have hsq : (a * u 0 - a * p 0) ^ 2 + a ^ 2 * (u 1 - p 1) ^ 2 = a ^ 2 * r₁ ^ 2 := by
        linear_combination a ^ 2 * hc
      rw [hau0] at hsq
      linarith
    exact c1_not_three_roots_quadratic hquad_pos
      (hcoord_ne x hx y hy hxy) (hcoord_ne x hx z hz hxz) (hcoord_ne y hy z hz hyz)
      (hqeq x hx) (hqeq y hy) (hqeq z hz)
  · have hcoord_ne : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u 0 ≠ v 0 := by
      intro u hu v hv huv heq
      apply huv
      ext i
      fin_cases i
      · exact heq
      · dsimp
        have hu_l := hlin u hu
        have hv_l := hlin v hv
        have h1 : b * (u 1 - v 1) = 0 := by linear_combination hu_l - hv_l - a * heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hb)
    have hqeq : ∀ u ∈ S,
        (a ^ 2 + b ^ 2) * (u 0) ^ 2 +
          (-2 * a * (c - b * p 1) - 2 * b ^ 2 * p 0) * (u 0) +
          ((c - b * p 1) ^ 2 + b ^ 2 * p 0 ^ 2 - b ^ 2 * r₁ ^ 2) = 0 := by
      intro u hu
      have hl := hlin u hu
      have hc := hcirc u hu
      have hbu1 : b * u 1 - b * p 1 = (c - b * p 1) - a * u 0 := by linarith
      have hsq : b ^ 2 * (u 0 - p 0) ^ 2 + (b * u 1 - b * p 1) ^ 2 = b ^ 2 * r₁ ^ 2 := by
        linear_combination b ^ 2 * hc
      rw [hbu1] at hsq
      linarith
    exact c1_not_three_roots_quadratic hquad_pos
      (hcoord_ne x hx y hy hxy) (hcoord_ne x hx z hz hxz) (hcoord_ne y hy z hz hyz)
      (hqeq x hx) (hqeq y hy) (hqeq z hz)

lemma c1_cell_bounds {D t : ℝ} {m : ℕ} (hD : 0 < D) (hm : 0 < m)
    (ht0 : 0 ≤ t) (htD : t ≤ D) :
    let k : ℕ := min (m - 1) ⌊(t / D) * (m : ℝ)⌋₊
    (k : ℝ) * (D / (m : ℝ)) ≤ t ∧ t ≤ ((k : ℝ) + 1) * (D / (m : ℝ)) := by
  intro k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hDm_pos : 0 < D / (m : ℝ) := div_pos hD hm_pos
  have hval_nn : 0 ≤ (t / D) * (m : ℝ) := mul_nonneg (div_nonneg ht0 (le_of_lt hD)) (le_of_lt hm_pos)
  have hk_le : (k : ℝ) ≤ (t / D) * (m : ℝ) := by
    have h1 : k ≤ ⌊(t / D) * (m : ℝ)⌋₊ := Nat.min_le_right _ _
    exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le hval_nn)
  have hle_k1 : (t / D) * (m : ℝ) ≤ (k : ℝ) + 1 := by
    by_cases hcmp : ⌊(t / D) * (m : ℝ)⌋₊ ≤ m - 1
    · have hk_eq : k = ⌊(t / D) * (m : ℝ)⌋₊ := Nat.min_eq_right hcmp
      rw [hk_eq]
      exact le_of_lt (Nat.lt_floor_add_one _)
    · push_neg at hcmp
      have hk_eq : k = m - 1 := Nat.min_eq_left (le_of_lt hcmp)
      rw [hk_eq]
      have hk1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hm)]
        push_cast
        ring
      rw [hk1]
      have htD' : t / D ≤ 1 := (div_le_one hD).mpr htD
      nlinarith
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt hDm_pos)
    have hsimp : (t / D) * (m : ℝ) * (D / (m : ℝ)) = t := by
      field_simp [ne_of_gt hD, ne_of_gt hm_pos]
    linarith
  · have hmul := mul_le_mul_of_nonneg_right hle_k1 (le_of_lt hDm_pos)
    have hsimp : (t / D) * (m : ℝ) * (D / (m : ℝ)) = t := by
      field_simp [ne_of_gt hD, ne_of_gt hm_pos]
    linarith

lemma c1_kanold_pair_bound {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    (A.card : ℝ) - 2 ≤
      2 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) * (2 * dist p q + 1) := by
  let D := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  let B := (A.erase p).erase q
  have hq_erase : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hBcard : B.card + 2 = A.card := by
    have h1 : B.card + 1 = (A.erase p).card := Finset.card_erase_add_one hq_erase
    have h2 : (A.erase p).card + 1 = A.card := Finset.card_erase_add_one hp
    omega
  have hBmem : ∀ x ∈ B, x ∈ A ∧ x ≠ p ∧ x ≠ q := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    exact ⟨hx.2.2, hx.2.1, hx.1⟩
  let Rp := B.image (fun x => dist x p)
  have hRp_le : (Rp.card : ℝ) ≤ D := by
    apply c1_card_le_of_one_separated Rp D Metric.diam_nonneg
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      exact c1_dist_ge_one hA (hBmem x hx).1 hp (hBmem x hx).2.1
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      exact c1_dist_le_diam (hBmem x hx).1 hp
    · intro r₁ hr₁ r₂ hr₂ hne
      rcases Finset.mem_image.mp hr₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨x₂, hx₂, rfl⟩
      exact hA x₁ p x₂ p (hBmem x₁ hx₁).1 hp (hBmem x₂ hx₂).1 hp hne
  have hfiber_bound : ∀ r₁ ∈ Rp,
      ((B.filter (fun x => dist x p = r₁)).card : ℝ) ≤ 2 * (2 * dist p q + 1) := by
    intro r₁ _hr₁
    let F₁ := B.filter (fun x => dist x p = r₁)
    let Rq := F₁.image (fun x => dist x q)
    have hRq_le : (Rq.card : ℝ) ≤ 2 * dist p q + 1 := by
      have hsub := c1_card_le_of_one_separated_interval Rq (r₁ - dist p q) (r₁ + dist p q)
        (by linarith [dist_nonneg (x := p) (y := q)])
        (by
          intro r₂ hr₂
          rcases Finset.mem_image.mp hr₂ with ⟨x, hx, rfl⟩
          have hxp : dist x p = r₁ := (Finset.mem_filter.mp hx).2
          have htri : dist x p ≤ dist x q + dist q p := dist_triangle x q p
          rw [dist_comm q p] at htri
          linarith)
        (by
          intro r₂ hr₂
          rcases Finset.mem_image.mp hr₂ with ⟨x, hx, rfl⟩
          have hxp : dist x p = r₁ := (Finset.mem_filter.mp hx).2
          have htri : dist x q ≤ dist x p + dist p q := dist_triangle x p q
          linarith)
        (by
          intro r₂ hr₂ r₃ hr₃ hne
          rcases Finset.mem_image.mp hr₂ with ⟨x₂, hx₂, rfl⟩
          rcases Finset.mem_image.mp hr₃ with ⟨x₃, hx₃, rfl⟩
          have hx₂A : x₂ ∈ A := (hBmem x₂ (Finset.mem_filter.mp hx₂).1).1
          have hx₃A : x₃ ∈ A := (hBmem x₃ (Finset.mem_filter.mp hx₃).1).1
          exact hA x₂ q x₃ q hx₂A hq hx₃A hq hne)
      linarith
    have hF₁_sum : F₁.card = ∑ r₂ ∈ Rq, (F₁.filter (fun x => dist x q = r₂)).card := by
      exact Finset.card_eq_sum_card_fiberwise (f := fun x => dist x q)
        (fun x hx => Finset.mem_image_of_mem _ hx)
    have hF₁_le : F₁.card ≤ ∑ _r₂ ∈ Rq, 2 := by
      rw [hF₁_sum]
      apply Finset.sum_le_sum
      intro r₂ _
      apply c1_two_circle_inter_card_le_two hpq r₁ r₂
      intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨(Finset.mem_filter.mp hx.1).2, hx.2⟩
    have hF₁_cast : (F₁.card : ℝ) ≤ 2 * (Rq.card : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hF₁_le
      simp only [Finset.sum_const, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h
      linarith
    linarith
  have hB_sum : B.card = ∑ r₁ ∈ Rp, (B.filter (fun x => dist x p = r₁)).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := fun x => dist x p)
      (fun x hx => Finset.mem_image_of_mem _ hx)
  have hB_cast : (B.card : ℝ) ≤ (Rp.card : ℝ) * (2 * (2 * dist p q + 1)) := by
    rw [hB_sum, Nat.cast_sum]
    calc ∑ r₁ ∈ Rp, ((B.filter (fun x => dist x p = r₁)).card : ℝ)
        ≤ ∑ _r₁ ∈ Rp, (2 * (2 * dist p q + 1)) := Finset.sum_le_sum hfiber_bound
      _ = (Rp.card : ℝ) * (2 * (2 * dist p q + 1)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 ≤ 2 * (2 * dist p q + 1) := by linarith [dist_nonneg (x := p) (y := q)]
  have hB_D : (B.card : ℝ) ≤ D * (2 * (2 * dist p q + 1)) :=
    le_trans hB_cast (mul_le_mul_of_nonneg_right hRp_le hpos)
  have hcard_eq : (B.card : ℝ) = (A.card : ℝ) - 2 := by
    have := congrArg (Nat.cast (R := ℝ)) hBcard
    push_cast at this
    linarith
  linarith

lemma c1_bounded_pinned_mult_diam_ge {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) {M : ℕ}
    (hmult : ∀ r : ℝ, ((A.erase p).filter (fun x => dist x p = r)).card ≤ M) :
    (A.card : ℝ) - 1 ≤ (M : ℝ) * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  let B := A.erase p
  let Rp := B.image (fun x => dist x p)
  have hRp_le : (Rp.card : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply c1_card_le_of_one_separated Rp
      (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) Metric.diam_nonneg
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      exact c1_dist_ge_one hA (Finset.mem_of_mem_erase hx) hp (Finset.ne_of_mem_erase hx)
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      exact c1_dist_le_diam (Finset.mem_of_mem_erase hx) hp
    · intro r₁ hr₁ r₂ hr₂ hne
      rcases Finset.mem_image.mp hr₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨x₂, hx₂, rfl⟩
      exact hA x₁ p x₂ p (Finset.mem_of_mem_erase hx₁) hp (Finset.mem_of_mem_erase hx₂) hp hne
  have hBsum : B.card = ∑ r ∈ Rp, (B.filter (fun x => dist x p = r)).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := fun x => dist x p)
      (fun x hx => Finset.mem_image_of_mem _ hx)
  have hBle : B.card ≤ Rp.card * M := by
    rw [hBsum]
    calc ∑ r ∈ Rp, (B.filter (fun x => dist x p = r)).card
        ≤ ∑ _r ∈ Rp, M := Finset.sum_le_sum (fun r _ => hmult r)
      _ = Rp.card * M := by simp only [Finset.sum_const, smul_eq_mul]
  have hBcard : B.card + 1 = A.card := Finset.card_erase_add_one hp
  have hBcast : (A.card : ℝ) - 1 ≤ (Rp.card : ℝ) * (M : ℝ) := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hBle
    have h2 := congrArg (Nat.cast (R := ℝ)) hBcard
    push_cast at h1 h2
    linarith
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

lemma c2_erdos_sqrt_distinct_distances {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : 2 ≤ A.card) :
    let S := ((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => dist pq.1 pq.2)
    A.card - 2 ≤ 2 * S.card ^ 2 := by
  intro S
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  let B := (A.erase p).erase q
  have hq_erase : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hBcard : B.card + 2 = A.card := by
    have h1 : B.card + 1 = (A.erase p).card := Finset.card_erase_add_one hq_erase
    have h2 : (A.erase p).card + 1 = A.card := Finset.card_erase_add_one hp
    omega
  have hBmem : ∀ x ∈ B, x ∈ A ∧ x ≠ p ∧ x ≠ q := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    exact ⟨hx.2.2, hx.2.1, hx.1⟩
  have hmaps : ∀ x ∈ B, (dist x p, dist x q) ∈ S ×ˢ S := by
    intro x hx
    rw [Finset.mem_product]
    constructor
    · exact Finset.mem_image.mpr
        ⟨(x, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hBmem x hx).1, hp⟩, (hBmem x hx).2.1⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨(x, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hBmem x hx).1, hq⟩, (hBmem x hx).2.2⟩, rfl⟩
  have hsum : B.card = ∑ r ∈ S ×ˢ S, (B.filter (fun x => (dist x p, dist x q) = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hle : B.card ≤ ∑ _r ∈ S ×ˢ S, 2 := by
    rw [hsum]
    apply Finset.sum_le_sum
    intro r _
    apply c1_two_circle_inter_card_le_two hpq r.1 r.2
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Prod.mk.inj hx.2
  simp only [Finset.sum_const, Finset.card_product, smul_eq_mul] at hle
  have hsq : S.card * S.card = S.card ^ 2 := by ring
  omega

lemma c1_exists_close_pair {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (hm : 0 < m) (hcard : m * m < A.card) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧
      dist p q ^ 2 ≤ 2 * (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) / (m : ℝ)) ^ 2 := by
  let D := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  have hA2 : 1 < A.card := by nlinarith
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hD0 : D = 0
  · obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp hA2
    refine ⟨p, hp, q, hq, hne, ?_⟩
    have hd_le : dist p q ≤ 0 := by
      simpa [D, hD0] using c1_dist_le_diam hp hq
    have hd_eq : dist p q = 0 := le_antisymm hd_le dist_nonneg
    simp [D, hD0, hd_eq]
  · have hD : 0 < D := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hD0)
    obtain ⟨px, hpx, hminx⟩ := A.exists_min_image (fun p => p 0) hAne
    obtain ⟨py, hpy, hminy⟩ := A.exists_min_image (fun p => p 1) hAne
    let ix : EuclideanSpace ℝ (Fin 2) → ℕ := fun p => min (m - 1) ⌊((p 0 - px 0) / D) * (m : ℝ)⌋₊
    let iy : EuclideanSpace ℝ (Fin 2) → ℕ := fun p => min (m - 1) ⌊((p 1 - py 1) / D) * (m : ℝ)⌋₊
    let f : EuclideanSpace ℝ (Fin 2) → Fin m × Fin m := fun p =>
      (⟨ix p, by dsimp only [ix]; omega⟩, ⟨iy p, by dsimp only [iy]; omega⟩)
    have hlt_univ : (Finset.univ : Finset (Fin m × Fin m)).card < A.card := by
      simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hcard
    obtain ⟨p, hp, q, hq, hne, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hlt_univ (fun _ _ => Finset.mem_univ _)
    refine ⟨p, hp, q, hq, hne, ?_⟩
    have hbounds0 : ∀ u ∈ A, 0 ≤ u 0 - px 0 ∧ u 0 - px 0 ≤ D := by
      intro u hu
      have hle : px 0 ≤ u 0 := hminx u hu
      have habs : |u 0 - px 0| ≤ dist u px := c1_abs_coord_sub_le_dist u px 0
      have hd : dist u px ≤ D := c1_dist_le_diam hu hpx
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at habs
      exact ⟨sub_nonneg.mpr hle, le_trans habs hd⟩
    have hbounds1 : ∀ u ∈ A, 0 ≤ u 1 - py 1 ∧ u 1 - py 1 ≤ D := by
      intro u hu
      have hle : py 1 ≤ u 1 := hminy u hu
      have habs : |u 1 - py 1| ≤ dist u py := c1_abs_coord_sub_le_dist u py 1
      have hd : dist u py ≤ D := c1_dist_le_diam hu hpy
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at habs
      exact ⟨sub_nonneg.mpr hle, le_trans habs hd⟩
    have hfeq0 : ix p = ix q := congrArg (fun z => z.1.val) hfeq
    have hfeq1 : iy p = iy q := congrArg (fun z => z.2.val) hfeq
    have hp0 : (ix p : ℝ) * (D / (m : ℝ)) ≤ p 0 - px 0 ∧
        p 0 - px 0 ≤ ((ix p : ℝ) + 1) * (D / (m : ℝ)) :=
      c1_cell_bounds hD hm (hbounds0 p hp).1 (hbounds0 p hp).2
    have hq0 : (ix q : ℝ) * (D / (m : ℝ)) ≤ q 0 - px 0 ∧
        q 0 - px 0 ≤ ((ix q : ℝ) + 1) * (D / (m : ℝ)) :=
      c1_cell_bounds hD hm (hbounds0 q hq).1 (hbounds0 q hq).2
    rw [hfeq0] at hp0
    have hp1 : (iy p : ℝ) * (D / (m : ℝ)) ≤ p 1 - py 1 ∧
        p 1 - py 1 ≤ ((iy p : ℝ) + 1) * (D / (m : ℝ)) :=
      c1_cell_bounds hD hm (hbounds1 p hp).1 (hbounds1 p hp).2
    have hq1 : (iy q : ℝ) * (D / (m : ℝ)) ≤ q 1 - py 1 ∧
        q 1 - py 1 ≤ ((iy q : ℝ) + 1) * (D / (m : ℝ)) :=
      c1_cell_bounds hD hm (hbounds1 q hq).1 (hbounds1 q hq).2
    rw [hfeq1] at hp1
    have hdiff0 : (p 0 - q 0) ^ 2 ≤ (D / (m : ℝ)) ^ 2 := by
      have h1 : -(D / (m : ℝ)) ≤ p 0 - q 0 := by linarith
      have h2 : p 0 - q 0 ≤ D / (m : ℝ) := by linarith
      nlinarith
    have hdiff1 : (p 1 - q 1) ^ 2 ≤ (D / (m : ℝ)) ^ 2 := by
      have h1 : -(D / (m : ℝ)) ≤ p 1 - q 1 := by linarith
      have h2 : p 1 - q 1 ≤ D / (m : ℝ) := by linarith
      nlinarith
    rw [c1_dist_sq_eq]
    linarith

lemma c1_packing_dmin_sq_le {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {d : ℝ} (hd : 0 ≤ d) (hcard : 2 ≤ A.card)
    (hmin : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → d ≤ dist p q) :
    (A.card : ℝ) * d ^ 2 ≤ 8 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := by
  let m : ℕ := Nat.sqrt (A.card - 1)
  have hm_pos : 0 < m := by
    have h2 : 1 ≤ Nat.sqrt (A.card - 1) := by
      rw [Nat.le_sqrt]
      omega
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one h2
  have hm_lt : m * m < A.card := by
    have hsq : m * m ≤ A.card - 1 := Nat.sqrt_le (A.card - 1)
    omega
  have hn_le : A.card ≤ 4 * (m * m) := by
    have hlt : A.card - 1 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (A.card - 1)
    have h4 : (m + 1) * (m + 1) ≤ 4 * (m * m) := by nlinarith
    omega
  obtain ⟨p, hp, q, hq, hne, hdist_sq⟩ := c1_exists_close_pair hm_pos hm_lt
  have hd_le : d ≤ dist p q := hmin p hp q hq hne
  have hd_sq : d ^ 2 ≤ dist p q ^ 2 := by nlinarith
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmd_sq : (m : ℝ) ^ 2 * d ^ 2 ≤ 2 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := by
    have htmp : d ^ 2 ≤ 2 * (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) / (m : ℝ)) ^ 2 :=
      le_trans hd_sq hdist_sq
    have hmul := mul_le_mul_of_nonneg_left htmp (sq_nonneg (m : ℝ))
    have hsimp :
        (m : ℝ) ^ 2 * (2 * (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) / (m : ℝ)) ^ 2) =
          2 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := by
      field_simp [ne_of_gt hm_rpos]
    linarith
  have hn_real : (A.card : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr hn_le
    push_cast at this
    nlinarith
  nlinarith [sq_nonneg d]

lemma c1_packing_card_le_eight_diam_sq {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) (hcard : 2 ≤ A.card) :
    (A.card : ℝ) ≤ 8 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := by
  have h := c1_packing_dmin_sq_le (d := 1) (by norm_num) hcard
    (fun p hp q hq hne => c1_dist_ge_one hA hp hq hne)
  simpa using h

noncomputable def c1_posDistances (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ℝ :=
  ((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => dist pq.1 pq.2)

lemma c1_mem_posDistances {A : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ} :
    r ∈ c1_posDistances A ↔ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q = r := by
  unfold c1_posDistances
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨⟨hp, hq⟩, hne⟩, hr⟩
    exact ⟨p, hp, q, hq, hne, hr⟩
  · rintro ⟨p, hp, q, hq, hne, hr⟩
    exact ⟨p, q, ⟨⟨hp, hq⟩, hne⟩, hr⟩

lemma c2_bisector_forbidden_wedge {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A) :
    dist x p = dist x q ∨
    dist x p + dist x q ≤
      |(2 * x 0 - p 0 - q 0) * (q 0 - p 0) + (2 * x 1 - p 1 - q 1) * (q 1 - p 1)| := by
  by_cases hne : dist x p = dist x q
  · exact Or.inl hne
  · right
    have hsep : (1 : ℝ) ≤ |dist x p - dist x q| := hA x p x q hx hp hx hq hne
    have hsum : 0 ≤ dist x p + dist x q := add_nonneg dist_nonneg dist_nonneg
    have h1 : dist x p + dist x q ≤ (dist x p + dist x q) * |dist x p - dist x q| := by
      nlinarith only [hsep, hsum]
    have h2 : (dist x p + dist x q) * |dist x p - dist x q| = |dist x p ^ 2 - dist x q ^ 2| := by
      rw [← abs_of_nonneg hsum, ← abs_mul]
      congr 1
      ring
    have hsq : dist x p ^ 2 - dist x q ^ 2 =
        (2 * x 0 - p 0 - q 0) * (q 0 - p 0) + (2 * x 1 - p 1 - q 1) * (q 1 - p 1) := by
      rw [c1_dist_sq_eq, c1_dist_sq_eq]
      ring
    linarith [h1, h2, congrArg abs hsq]

lemma c2_target_of_intermediate_regime
    (h_open : ∃ C₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
        A.card = n → Erdos100.DistancesSeparated A →
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q → C₀ < dist p q) →
        (∀ B ⊆ A, ∀ r : ℝ, 0 ≤ r → 2 ≤ B.card →
          (∀ p ∈ B, ∀ q ∈ B, p ≠ q → r ≤ dist p q) →
          (B.card : ℝ) * r ^ 2 < c₁ * (n : ℝ) ^ 2) →
        C₂ * (n : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → Erdos100.DistancesSeparated A →
      C * (n : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases h_open with ⟨C₀, hC₀, c₁, hc₁, C₂, hC₂, hEv⟩
  rcases Filter.eventually_atTop.mp hEv with ⟨N₀, hN₀⟩
  refine ⟨min (1 / (4 * (2 * C₀ + 1))) (min (Real.sqrt (c₁ / 8)) C₂), ?_, ?_⟩
  · refine lt_min (by positivity) (lt_min ?_ hC₂)
    exact Real.sqrt_pos.mpr (by positivity)
  · refine Filter.eventually_atTop.mpr ⟨max N₀ 4, ?_⟩
    intro n hn A hcard hA
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by linarith
    have hD_nonneg : (0 : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
      Metric.diam_nonneg
    by_cases h1 : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → C₀ < dist p q
    · by_cases h2 : ∀ B ⊆ A, ∀ r : ℝ, 0 ≤ r → 2 ≤ B.card →
          (∀ p ∈ B, ∀ q ∈ B, p ≠ q → r ≤ dist p q) →
          (B.card : ℝ) * r ^ 2 < c₁ * (n : ℝ) ^ 2
      · have hopenA := hN₀ n hn0 A hcard hA h1 h2
        have hC_le : min (1 / (4 * (2 * C₀ + 1))) (min (Real.sqrt (c₁ / 8)) C₂) ≤ C₂ :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        nlinarith only [hopenA, hC_le, hn_nonneg]
      · push Not at h2
        rcases h2 with ⟨B, hBA, r, hr, hBcard, hBmin, hBbig⟩
        have hpack := c1_packing_dmin_sq_le hr hBcard hBmin
        have hmono : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ≤
            Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
          Metric.diam_mono (Finset.coe_subset.mpr hBA) A.finite_toSet.isBounded
        have hDB_nonneg : (0 : ℝ) ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) :=
          Metric.diam_nonneg
        have hDsq : (c₁ / 8) * (n : ℝ) ^ 2 ≤
            Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := by
          nlinarith only [hpack, hBbig, hmono, hDB_nonneg, hD_nonneg]
        have hsqrt_sq : (Real.sqrt (c₁ / 8) * (n : ℝ)) ^ 2 = (c₁ / 8) * (n : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hsqrt_le : Real.sqrt (c₁ / 8) * (n : ℝ) ≤
            Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
          have h0 : 0 ≤ Real.sqrt (c₁ / 8) * (n : ℝ) := by positivity
          nlinarith only [hDsq, hsqrt_sq, h0, hD_nonneg]
        have hC_le : min (1 / (4 * (2 * C₀ + 1))) (min (Real.sqrt (c₁ / 8)) C₂) ≤
            Real.sqrt (c₁ / 8) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        nlinarith only [hsqrt_le, hC_le, hn_nonneg]
    · push Not at h1
      rcases h1 with ⟨p, hp, q, hq, hpq, hdist⟩
      have hkan := c1_kanold_pair_bound hA hp hq hpq
      rw [hcard] at hkan
      have hpos : (0 : ℝ) < 4 * (2 * C₀ + 1) := by positivity
      have hmul : (n : ℝ) ≤ 4 * (2 * C₀ + 1) * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
        nlinarith only [hkan, hdist, hn4, hD_nonneg]
      have hdiv : 1 / (4 * (2 * C₀ + 1)) * (n : ℝ) ≤
          Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [one_div, inv_mul_le_iff₀ hpos]
        exact hmul
      have hC_le : min (1 / (4 * (2 * C₀ + 1))) (min (Real.sqrt (c₁ / 8)) C₂) ≤
          1 / (4 * (2 * C₀ + 1)) := min_le_left _ _
      nlinarith only [hdiv, hC_le, hn_nonneg]

lemma c2_finset_real_exists_small_gap {S : Finset ℝ} (hS : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ u ∈ S, ∃ v ∈ S,
      a < b ∧ u < v ∧ ((S.card : ℝ) - 1) * (v - u) ≤ b - a := by
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let k : ℕ := S.card - 1
  have hk_pos : 0 < k := by omega
  have hk_lt : k < S.card := by omega
  have h0_lt : 0 < S.card := by omega
  let a : ℝ := e ⟨0, h0_lt⟩
  let b : ℝ := e ⟨k, hk_lt⟩
  have ha : a ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, h0_lt⟩
  have hb : b ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨k, hk_lt⟩
  have hab : a < b := e.strictMono (by exact Fin.mk_lt_mk.mpr hk_pos)
  let f : ℕ → ℝ := fun i => if h : i < S.card then e ⟨i, h⟩ else 0
  have hsum : ∑ i ∈ Finset.range k, (f (i + 1) - f i) = b - a := by
    rw [Finset.sum_range_sub]
    simp only [f, hk_lt, h0_lt, ↓reduceDIte, a, b]
  have hex : ∃ i ∈ Finset.range k, (k : ℝ) * (f (i + 1) - f i) ≤ b - a := by
    by_contra h
    push Not at h
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk_pos⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne h
    have hlhs : ∑ _i ∈ Finset.range k, (b - a) = (k : ℝ) * (b - a) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrhs : ∑ i ∈ Finset.range k, (k : ℝ) * (f (i + 1) - f i) = (k : ℝ) * (b - a) := by
      rw [← Finset.mul_sum, hsum]
    linarith
  rcases hex with ⟨i, hi, hle⟩
  have hi_lt : i < k := Finset.mem_range.mp hi
  have hi1_lt : i + 1 < S.card := by omega
  have hi0_lt : i < S.card := by omega
  refine ⟨a, ha, b, hb, e ⟨i, hi0_lt⟩, Finset.orderEmbOfFin_mem S rfl ⟨i, hi0_lt⟩,
    e ⟨i + 1, hi1_lt⟩, Finset.orderEmbOfFin_mem S rfl ⟨i + 1, hi1_lt⟩, hab, ?_, ?_⟩
  · exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  · have hfi : f i = e ⟨i, hi0_lt⟩ := by simp only [f, hi0_lt, ↓reduceDIte]
    have hfi1 : f (i + 1) = e ⟨i + 1, hi1_lt⟩ := by simp only [f, hi1_lt, ↓reduceDIte]
    have hk_eq : (k : ℝ) = (S.card : ℝ) - 1 := by
      have : k + 1 = S.card := by omega
      have hcast : ((k + 1 : ℕ) : ℝ) = (S.card : ℝ) := congrArg Nat.cast this
      push_cast at hcast
      linarith
    rw [hfi, hfi1, hk_eq] at hle
    exact hle

lemma c2_toy_product_diam_ge {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {X Y : Finset ℝ}
    (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card)
    (hprod : ∀ x ∈ X, ∀ y ∈ Y, ∃ p ∈ A, p 0 = x ∧ p 1 = y) :
    2 * ((X.card : ℝ) - 1) * ((Y.card : ℝ) - 1) <
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases c2_finset_real_exists_small_gap hX with
    ⟨xlo, hxlo, xhi, hxhi, x1, hx1, x2, hx2, hxlt, hdx_pos, hdx_le⟩
  rcases c2_finset_real_exists_small_gap hY with
    ⟨ylo, hylo, yhi, hyhi, y1, hy1, y2, hy2, hylt, hdy_pos, hdy_le⟩
  let Hx : ℝ := xhi - xlo
  let Hy : ℝ := yhi - ylo
  let dx : ℝ := x2 - x1
  let dy : ℝ := y2 - y1
  have hHx_pos : 0 < Hx := sub_pos.mpr hxlt
  have hHy_pos : 0 < Hy := sub_pos.mpr hylt
  have hdx_gt : 0 < dx := sub_pos.mpr hdx_pos
  have hdy_gt : 0 < dy := sub_pos.mpr hdy_pos
  have hXc1 : (1 : ℝ) ≤ (X.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX
    linarith
  have hYc1 : (1 : ℝ) ≤ (Y.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY
    linarith
  have h_Hy_dx : 2 * Hy < dx ^ 2 := by
    rcases hprod x1 hx1 ylo hylo with ⟨p, hp, hp0, hp1⟩
    rcases hprod x2 hx2 ylo hylo with ⟨q, hq, hq0, hq1⟩
    rcases hprod x1 hx1 yhi hyhi with ⟨z, hz, hz0, hz1⟩
    have hdzp_sq : dist z p ^ 2 = Hy ^ 2 := by
      rw [c1_dist_sq_eq, hz0, hz1, hp0, hp1]
      dsimp only [Hy]
      ring
    have hdzp : dist z p = Hy := by
      have h0 : 0 ≤ dist z p := dist_nonneg
      nlinarith only [hdzp_sq, h0, hHy_pos]
    have hdzq_sq : dist z q ^ 2 = dx ^ 2 + Hy ^ 2 := by
      rw [c1_dist_sq_eq, hz0, hz1, hq0, hq1]
      dsimp only [dx, Hy]
      ring
    have hdzq_gt : Hy < dist z q := by
      have h0 : 0 ≤ dist z q := dist_nonneg
      nlinarith only [hdzq_sq, h0, hHy_pos, hdx_gt]
    have hne : dist z p ≠ dist z q := by linarith
    rcases c2_bisector_forbidden_wedge hA hp hq hz with heq | hwedge
    · exact absurd heq hne
    · have hinner : (2 * z 0 - p 0 - q 0) * (q 0 - p 0) +
          (2 * z 1 - p 1 - q 1) * (q 1 - p 1) = -(dx ^ 2) := by
        rw [hz0, hz1, hp0, hp1, hq0, hq1]
        dsimp only [dx]
        ring
      rw [hinner, abs_neg, abs_of_nonneg (sq_nonneg dx)] at hwedge
      linarith
  have h_Hx_dy : 2 * Hx < dy ^ 2 := by
    rcases hprod xlo hxlo y1 hy1 with ⟨p, hp, hp0, hp1⟩
    rcases hprod xlo hxlo y2 hy2 with ⟨q, hq, hq0, hq1⟩
    rcases hprod xhi hxhi y1 hy1 with ⟨z, hz, hz0, hz1⟩
    have hdzp_sq : dist z p ^ 2 = Hx ^ 2 := by
      rw [c1_dist_sq_eq, hz0, hz1, hp0, hp1]
      dsimp only [Hx]
      ring
    have hdzp : dist z p = Hx := by
      have h0 : 0 ≤ dist z p := dist_nonneg
      nlinarith only [hdzp_sq, h0, hHx_pos]
    have hdzq_sq : dist z q ^ 2 = Hx ^ 2 + dy ^ 2 := by
      rw [c1_dist_sq_eq, hz0, hz1, hq0, hq1]
      dsimp only [Hx, dy]
      ring
    have hdzq_gt : Hx < dist z q := by
      have h0 : 0 ≤ dist z q := dist_nonneg
      nlinarith only [hdzq_sq, h0, hHx_pos, hdy_gt]
    have hne : dist z p ≠ dist z q := by linarith
    rcases c2_bisector_forbidden_wedge hA hp hq hz with heq | hwedge
    · exact absurd heq hne
    · have hinner : (2 * z 0 - p 0 - q 0) * (q 0 - p 0) +
          (2 * z 1 - p 1 - q 1) * (q 1 - p 1) = -(dy ^ 2) := by
        rw [hz0, hz1, hp0, hp1, hq0, hq1]
        dsimp only [dy]
        ring
      rw [hinner, abs_neg, abs_of_nonneg (sq_nonneg dy)] at hwedge
      linarith
  have hHx_sq : 2 * ((X.card : ℝ) - 1) ^ 2 * Hy < Hx ^ 2 := by
    have hdx_le' : ((X.card : ℝ) - 1) * dx ≤ Hx := hdx_le
    have h1 : ((X.card : ℝ) - 1) ^ 2 * dx ^ 2 ≤ Hx ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hdx_le' 2
    have h2 : ((X.card : ℝ) - 1) ^ 2 * (2 * Hy) < ((X.card : ℝ) - 1) ^ 2 * dx ^ 2 :=
      mul_lt_mul_of_pos_left h_Hy_dx (by positivity)
    linarith
  have hHy_sq : 2 * ((Y.card : ℝ) - 1) ^ 2 * Hx < Hy ^ 2 := by
    have hdy_le' : ((Y.card : ℝ) - 1) * dy ≤ Hy := hdy_le
    have h1 : ((Y.card : ℝ) - 1) ^ 2 * dy ^ 2 ≤ Hy ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hdy_le' 2
    have h2 : ((Y.card : ℝ) - 1) ^ 2 * (2 * Hx) < ((Y.card : ℝ) - 1) ^ 2 * dy ^ 2 :=
      mul_lt_mul_of_pos_left h_Hx_dy (by positivity)
    linarith
  have hprod_lt : (2 * ((X.card : ℝ) - 1) ^ 2 * Hy) * (2 * ((Y.card : ℝ) - 1) ^ 2 * Hx) <
      Hx ^ 2 * Hy ^ 2 :=
    mul_lt_mul'' hHx_sq hHy_sq (by positivity) (by positivity)
  have hcancel : (2 * ((X.card : ℝ) - 1) * ((Y.card : ℝ) - 1)) ^ 2 < Hx * Hy := by
    have hpos : 0 < Hx * Hy := mul_pos hHx_pos hHy_pos
    have hrew1 : (2 * ((X.card : ℝ) - 1) ^ 2 * Hy) * (2 * ((Y.card : ℝ) - 1) ^ 2 * Hx) =
        (2 * ((X.card : ℝ) - 1) * ((Y.card : ℝ) - 1)) ^ 2 * (Hx * Hy) := by ring
    have hrew2 : Hx ^ 2 * Hy ^ 2 = (Hx * Hy) * (Hx * Hy) := by ring
    rw [hrew1, hrew2] at hprod_lt
    exact lt_of_mul_lt_mul_right hprod_lt (le_of_lt hpos)
  have hHx_diam : Hx ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    rcases hprod xlo hxlo ylo hylo with ⟨p, hp, hp0, _⟩
    rcases hprod xhi hxhi ylo hylo with ⟨q, hq, hq0, _⟩
    have h1 : |q 0 - p 0| ≤ dist q p := c1_abs_coord_sub_le_dist q p 0
    have h2 : dist q p ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := c1_dist_le_diam hq hp
    rw [hq0, hp0, abs_of_pos hHx_pos] at h1
    exact le_trans h1 h2
  have hHy_diam : Hy ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    rcases hprod xlo hxlo ylo hylo with ⟨p, hp, _, hp1⟩
    rcases hprod xlo hxlo yhi hyhi with ⟨q, hq, _, hq1⟩
    have h1 : |q 1 - p 1| ≤ dist q p := c1_abs_coord_sub_le_dist q p 1
    have h2 : dist q p ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := c1_dist_le_diam hq hp
    rw [hq1, hp1, abs_of_pos hHy_pos] at h1
    exact le_trans h1 h2
  have hD_nonneg : (0 : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
  have hHxHy_le : Hx * Hy ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := by
    rw [sq]
    exact mul_le_mul hHx_diam hHy_diam (le_of_lt hHy_pos) hD_nonneg
  have hsq_lt : (2 * ((X.card : ℝ) - 1) * ((Y.card : ℝ) - 1)) ^ 2 <
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := lt_of_lt_of_le hcancel hHxHy_le
  have hLHS_pos : 0 ≤ 2 * ((X.card : ℝ) - 1) * ((Y.card : ℝ) - 1) := by positivity
  nlinarith only [hsq_lt, hD_nonneg, hLHS_pos]

lemma c2_monotone_chain_card_le {G : Finset (EuclideanSpace ℝ (Fin 2))}
    {d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D)
    (hsep : ∀ u ∈ G, ∀ v ∈ G, u ≠ v → d ≤ dist u v)
    (hdiam : ∀ u ∈ G, ∀ v ∈ G, dist u v ≤ D)
    (ξ η s : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hiso : ∀ u v, dist u v ^ 2 = (ξ u - ξ v) ^ 2 + (η u - η v) ^ 2)
    (σξ ση : ℝ) (hσξ : σξ = 1 ∨ σξ = -1) (hση : ση = 1 ∨ ση = -1)
    (hmonoξ : ∀ u ∈ G, ∀ v ∈ G, s u ≤ s v → σξ * ξ u ≤ σξ * ξ v)
    (hmonoη : ∀ u ∈ G, ∀ v ∈ G, s u ≤ s v → ση * η u ≤ ση * η v) :
    (G.card : ℝ) ≤ 2 * D / d + 1 := by
  by_cases hG : G.Nonempty
  · let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => σξ * ξ z + ση * η z
    have hdist_le : ∀ u v, dist u v ≤ |ξ u - ξ v| + |η u - η v| := by
      intro u v
      have hsq : dist u v ^ 2 = |ξ u - ξ v| ^ 2 + |η u - η v| ^ 2 := by
        rw [hiso u v, sq_abs, sq_abs]
      have h0 : 0 ≤ dist u v := dist_nonneg
      have h1 : 0 ≤ |ξ u - ξ v| := abs_nonneg _
      have h2 : 0 ≤ |η u - η v| := abs_nonneg _
      nlinarith only [hsq, h0, h1, h2]
    have hcoord_le : ∀ u v, |ξ u - ξ v| ≤ dist u v ∧ |η u - η v| ≤ dist u v := by
      intro u v
      have hsq : dist u v ^ 2 = |ξ u - ξ v| ^ 2 + |η u - η v| ^ 2 := by
        rw [hiso u v, sq_abs, sq_abs]
      have h0 : 0 ≤ dist u v := dist_nonneg
      have h1 : 0 ≤ |ξ u - ξ v| := abs_nonneg _
      have h2 : 0 ≤ |η u - η v| := abs_nonneg _
      exact ⟨by nlinarith only [hsq, h0, h1, h2], by nlinarith only [hsq, h0, h1, h2]⟩
    have hφ_sep : ∀ u ∈ G, ∀ v ∈ G, u ≠ v → d ≤ |φ u - φ v| := by
      intro u hu v hv huv
      have hduv : d ≤ dist u v := hsep u hu v hv huv
      have htri := hdist_le u v
      have hσξ_abs : ∀ t : ℝ, 0 ≤ σξ * t → σξ * t = |t| := by
        intro t ht
        rcases hσξ with rfl | rfl
        · rw [one_mul] at ht ⊢; exact (abs_of_nonneg ht).symm
        · rw [neg_one_mul] at ht ⊢
          have ht0 : t ≤ 0 := by linarith
          rw [abs_of_nonpos ht0]
      have hση_abs : ∀ t : ℝ, 0 ≤ ση * t → ση * t = |t| := by
        intro t ht
        rcases hση with rfl | rfl
        · rw [one_mul] at ht ⊢; exact (abs_of_nonneg ht).symm
        · rw [neg_one_mul] at ht ⊢
          have ht0 : t ≤ 0 := by linarith
          rw [abs_of_nonpos ht0]
      rcases le_total (s u) (s v) with hle | hle
      · have h1 : 0 ≤ σξ * (ξ v - ξ u) := by linarith [hmonoξ u hu v hv hle]
        have h2 : 0 ≤ ση * (η v - η u) := by linarith [hmonoη u hu v hv hle]
        have hdiff : φ v - φ u = |ξ v - ξ u| + |η v - η u| := by
          have : φ v - φ u = σξ * (ξ v - ξ u) + ση * (η v - η u) := by dsimp only [φ]; ring
          rw [this, hσξ_abs _ h1, hση_abs _ h2]
        have hsym : |ξ u - ξ v| = |ξ v - ξ u| := abs_sub_comm _ _
        have hsym2 : |η u - η v| = |η v - η u| := abs_sub_comm _ _
        have habs : |φ u - φ v| = φ v - φ u := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [abs_nonneg (ξ v - ξ u), abs_nonneg (η v - η u)])]
        linarith
      · have h1 : 0 ≤ σξ * (ξ u - ξ v) := by linarith [hmonoξ v hv u hu hle]
        have h2 : 0 ≤ ση * (η u - η v) := by linarith [hmonoη v hv u hu hle]
        have hdiff : φ u - φ v = |ξ u - ξ v| + |η u - η v| := by
          have : φ u - φ v = σξ * (ξ u - ξ v) + ση * (η u - η v) := by dsimp only [φ]; ring
          rw [this, hσξ_abs _ h1, hση_abs _ h2]
        have habs : |φ u - φ v| = φ u - φ v :=
          abs_of_nonneg (by linarith [abs_nonneg (ξ u - ξ v), abs_nonneg (η u - η v)])
        linarith
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => φ z / d
    let T : Finset ℝ := G.image f
    have hTne : T.Nonempty := hG.image f
    let a : ℝ := T.min' hTne
    let b : ℝ := T.max' hTne
    have hab : a ≤ b := Finset.min'_le T b (Finset.max'_mem T hTne)
    have ha_mem : a ∈ T := Finset.min'_mem T hTne
    have hb_mem : b ∈ T := Finset.max'_mem T hTne
    rcases Finset.mem_image.mp ha_mem with ⟨zmin, hzmin, hfzmin⟩
    rcases Finset.mem_image.mp hb_mem with ⟨zmax, hzmax, hfzmax⟩
    have hinj : Set.InjOn f G := by
      intro u hu v hv huv
      by_contra hne
      have h1 := hφ_sep u hu v hv hne
      have h2 : φ u = φ v := by
        dsimp only [f] at huv
        exact (div_left_inj' (ne_of_gt hd)).mp huv
      rw [h2, sub_self, abs_zero] at h1
      linarith
    have hcardT : T.card = G.card := Finset.card_image_of_injOn hinj
    have hTsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 : ℝ) ≤ |x - y| := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hxy (congrArg f h)
      have h1 := hφ_sep u hu v hv huv
      have hsub : φ u / d - φ v / d = (φ u - φ v) / d := by ring
      rw [show f u - f v = (φ u - φ v) / d from hsub, abs_div, abs_of_pos hd]
      exact (one_le_div hd).mpr h1
    have hbound := c1_card_le_of_one_separated_interval T a b hab
      (fun x hx => Finset.min'_le T x hx) (fun x hx => Finset.le_max' T x hx) hTsep
    have hba : b - a ≤ 2 * D / d := by
      rw [← hfzmax, ← hfzmin]
      have hdiff : f zmax - f zmin = (φ zmax - φ zmin) / d := by dsimp only [f]; ring
      rw [hdiff]
      have hnum : φ zmax - φ zmin ≤ 2 * D := by
        have h1 : φ zmax - φ zmin = σξ * (ξ zmax - ξ zmin) + ση * (η zmax - η zmin) := by
          dsimp only [φ]; ring
        have h2 : σξ * (ξ zmax - ξ zmin) ≤ |ξ zmax - ξ zmin| := by
          rcases hσξ with rfl | rfl
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        have h3 : ση * (η zmax - η zmin) ≤ |η zmax - η zmin| := by
          rcases hση with rfl | rfl
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        have h4 := hcoord_le zmax zmin
        have h5 := hdiam zmax hzmax zmin hzmin
        linarith
      exact div_le_div_of_nonneg_right hnum (le_of_lt hd)
    rw [hcardT] at hbound
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hG, Finset.card_empty, Nat.cast_zero]
    positivity

lemma c2_hyperbola_fiber_card_le {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {d : ℝ} (hd : 0 < d) (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ dist u v)
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) (δ : ℝ) :
    ((S.filter (fun z => dist z p - dist z q = δ)).card : ℝ) ≤
      4 * Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d + 2 := by
  let F := S.filter (fun z => dist z p - dist z q = δ)
  let d₀ : ℝ := dist p q
  have hd₀ : 0 < d₀ := dist_pos.mpr hpq
  have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀
  let u₀ : ℝ := (q 0 - p 0) / d₀
  let u₁ : ℝ := (q 1 - p 1) / d₀
  have hu_norm : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    have hsq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = d₀ ^ 2 := by
      dsimp only [d₀]
      rw [c1_dist_sq_eq p q]
      ring
    dsimp only [u₀, u₁]
    field_simp [hd₀_ne]
    exact hsq
  let m₀ : ℝ := (p 0 + q 0) / 2
  let m₁ : ℝ := (p 1 + q 1) / 2
  let ξ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (z 0 - m₀) * u₀ + (z 1 - m₁) * u₁
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => -(z 0 - m₀) * u₁ + (z 1 - m₁) * u₀
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => dist z p + dist z q
  have hiso : ∀ z₁ z₂, dist z₁ z₂ ^ 2 = (ξ z₁ - ξ z₂) ^ 2 + (η z₁ - η z₂) ^ 2 := by
    intro z₁ z₂
    rw [c1_dist_sq_eq z₁ z₂]
    have h : (ξ z₁ - ξ z₂) ^ 2 + (η z₁ - η z₂) ^ 2 =
        ((z₁ 0 - z₂ 0) ^ 2 + (z₁ 1 - z₂ 1) ^ 2) * (u₀ ^ 2 + u₁ ^ 2) := by
      dsimp only [ξ, η]
      ring
    rw [h, hu_norm, mul_one]
  have hξ_id : ∀ z ∈ F, 2 * d₀ * ξ z = δ * s z := by
    intro z hz
    have hδ : dist z p - dist z q = δ := (Finset.mem_filter.mp hz).2
    have h1 : 2 * d₀ * ξ z =
        (2 * z 0 - p 0 - q 0) * (q 0 - p 0) + (2 * z 1 - p 1 - q 1) * (q 1 - p 1) := by
      dsimp only [ξ, m₀, m₁, u₀, u₁]
      field_simp [hd₀_ne]
      ring
    have h2 : dist z p ^ 2 - dist z q ^ 2 =
        (2 * z 0 - p 0 - q 0) * (q 0 - p 0) + (2 * z 1 - p 1 - q 1) * (q 1 - p 1) := by
      rw [c1_dist_sq_eq z p, c1_dist_sq_eq z q]
      ring
    have h3 : dist z p ^ 2 - dist z q ^ 2 = δ * s z := by
      dsimp only [s]
      rw [← hδ]
      ring
    linarith [h1, h2, h3]
  have hη_sq_id : ∀ z ∈ F, 4 * d₀ ^ 2 * η z ^ 2 = (d₀ ^ 2 - δ ^ 2) * (s z ^ 2 - d₀ ^ 2) := by
    intro z hz
    have hδ : dist z p - dist z q = δ := (Finset.mem_filter.mp hz).2
    have hsum_sq : ξ z ^ 2 + η z ^ 2 = (z 0 - m₀) ^ 2 + (z 1 - m₁) ^ 2 := by
      have h : ξ z ^ 2 + η z ^ 2 = ((z 0 - m₀) ^ 2 + (z 1 - m₁) ^ 2) * (u₀ ^ 2 + u₁ ^ 2) := by
        dsimp only [ξ, η]; ring
      rw [h, hu_norm, mul_one]
    have hpar : 4 * ((z 0 - m₀) ^ 2 + (z 1 - m₁) ^ 2) =
        2 * dist z p ^ 2 + 2 * dist z q ^ 2 - d₀ ^ 2 := by
      rw [c1_dist_sq_eq z p, c1_dist_sq_eq z q]
      have hd0sq : d₀ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := c1_dist_sq_eq p q
      rw [hd0sq]
      dsimp only [m₀, m₁]
      ring
    have hident : 2 * dist z p ^ 2 + 2 * dist z q ^ 2 = s z ^ 2 + δ ^ 2 := by
      dsimp only [s]
      rw [← hδ]
      ring
    have hξz := hξ_id z hz
    have h4 : 4 * d₀ ^ 2 * (ξ z ^ 2 + η z ^ 2) = d₀ ^ 2 * (s z ^ 2 + δ ^ 2 - d₀ ^ 2) := by
      calc 4 * d₀ ^ 2 * (ξ z ^ 2 + η z ^ 2)
          = d₀ ^ 2 * (4 * ((z 0 - m₀) ^ 2 + (z 1 - m₁) ^ 2)) := by rw [hsum_sq]; ring
        _ = d₀ ^ 2 * (s z ^ 2 + δ ^ 2 - d₀ ^ 2) := by rw [hpar, hident]
    have hξsq : 4 * d₀ ^ 2 * ξ z ^ 2 = δ ^ 2 * s z ^ 2 := by
      calc 4 * d₀ ^ 2 * ξ z ^ 2 = (2 * d₀ * ξ z) ^ 2 := by ring
        _ = (δ * s z) ^ 2 := by rw [hξz]
        _ = δ ^ 2 * s z ^ 2 := by ring
    have hfinal : d₀ ^ 2 * (s z ^ 2 + δ ^ 2 - d₀ ^ 2) - δ ^ 2 * s z ^ 2 =
        (d₀ ^ 2 - δ ^ 2) * (s z ^ 2 - d₀ ^ 2) := by ring
    linarith [h4, hξsq, hfinal]
  have hδ_le : ∀ z ∈ F, δ ^ 2 ≤ d₀ ^ 2 := by
    intro z hz
    have hδ : dist z p - dist z q = δ := (Finset.mem_filter.mp hz).2
    have h1 : δ ≤ d₀ := by
      have htri := dist_triangle z q p
      rw [dist_comm q p] at htri
      linarith
    have h2 : -d₀ ≤ δ := by
      have htri := dist_triangle z p q
      linarith
    nlinarith only [h1, h2]
  let Fpos := F.filter (fun z => 0 ≤ η z)
  let Fneg := F.filter (fun z => ¬ (0 ≤ η z))
  have hdisj : Disjoint Fpos Fneg := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact (Finset.mem_filter.mp hz2).2 (Finset.mem_filter.mp hz1).2
  have hunion : Fpos ∪ Fneg = F := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Fpos, Fneg]
    tauto
  have hsplit : Fpos.card + Fneg.card = F.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let σξ : ℝ := if 0 ≤ δ then 1 else -1
  have hσξ : σξ = 1 ∨ σξ = -1 := by
    dsimp only [σξ]; split_ifs <;> simp
  have hmonoξ : ∀ u ∈ F, ∀ v ∈ F, s u ≤ s v → σξ * ξ u ≤ σξ * ξ v := by
    intro u hu v hv hsv
    have huξ := hξ_id u hu
    have hvξ := hξ_id v hv
    dsimp only [σξ]
    split_ifs with hδ0
    · nlinarith only [huξ, hvξ, hsv, hd₀, hδ0]
    · have hδ_neg : δ < 0 := not_le.mp hδ0
      nlinarith only [huξ, hvξ, hsv, hd₀, hδ_neg]
  have hη_sq_mono : ∀ u ∈ F, ∀ v ∈ F, s u ≤ s v → η u ^ 2 ≤ η v ^ 2 := by
    intro u hu v hv hsv
    have h1 := hη_sq_id u hu
    have h2 := hη_sq_id v hv
    have h3 : 0 ≤ d₀ ^ 2 - δ ^ 2 := sub_nonneg.mpr (hδ_le u hu)
    have hsu : 0 ≤ s u := add_nonneg dist_nonneg dist_nonneg
    have hsq : s u ^ 2 ≤ s v ^ 2 := by nlinarith only [hsu, hsv]
    have hprod_nonneg : 0 ≤ (d₀ ^ 2 - δ ^ 2) * (s v ^ 2 - s u ^ 2) :=
      mul_nonneg h3 (sub_nonneg.mpr hsq)
    have hdiff : 4 * d₀ ^ 2 * (η v ^ 2 - η u ^ 2) =
        (d₀ ^ 2 - δ ^ 2) * (s v ^ 2 - s u ^ 2) := by linarith
    have hpos : 0 < 4 * d₀ ^ 2 := by positivity
    nlinarith only [hprod_nonneg, hdiff, hpos]
  have hD : 0 ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
  have hpos_card : (Fpos.card : ℝ) ≤
      2 * Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d + 1 := by
    refine c2_monotone_chain_card_le hd hD ?_ ?_ ξ η s hiso σξ 1 hσξ (Or.inl rfl) ?_ ?_
    · intro u hu v hv huv
      exact hsep u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 huv
    · intro u hu v hv
      exact c1_dist_le_diam (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    · intro u hu v hv hsv
      exact hmonoξ u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hsv
    · intro u hu v hv hsv
      have hu0 : 0 ≤ η u := (Finset.mem_filter.mp hu).2
      have hv0 : 0 ≤ η v := (Finset.mem_filter.mp hv).2
      have hsq := hη_sq_mono u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hsv
      nlinarith only [hu0, hv0, hsq]
  have hneg_card : (Fneg.card : ℝ) ≤
      2 * Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d + 1 := by
    refine c2_monotone_chain_card_le hd hD ?_ ?_ ξ η s hiso σξ (-1) hσξ (Or.inr rfl) ?_ ?_
    · intro u hu v hv huv
      exact hsep u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 huv
    · intro u hu v hv
      exact c1_dist_le_diam (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    · intro u hu v hv hsv
      exact hmonoξ u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hsv
    · intro u hu v hv hsv
      have hu0 : η u < 0 := not_le.mp (Finset.mem_filter.mp hu).2
      have hv0 : η v < 0 := not_le.mp (Finset.mem_filter.mp hv).2
      have hsq := hη_sq_mono u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hsv
      nlinarith only [hu0, hv0, hsq]
  have hcard_cast : (F.card : ℝ) = (Fpos.card : ℝ) + (Fneg.card : ℝ) := by
    exact_mod_cast hsplit.symm
  have hsum_div : 2 * Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d +
      2 * Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d =
      4 * Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d := by ring
  change (F.card : ℝ) ≤ 4 * Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d + 2
  linarith [hcard_cast, hpos_card, hneg_card, hsum_div]

lemma c2_erdos100_of_intermediate_regime
    (h_open : ∃ C₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
        A.card = n → Erdos100.DistancesSeparated A →
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q → C₀ < dist p q) →
        (∀ B ⊆ A, ∀ r : ℝ, 0 ≤ r → 2 ≤ B.card →
          (∀ p ∈ B, ∀ q ∈ B, p ≠ q → r ≤ dist p q) →
          (B.card : ℝ) * r ^ 2 < c₁ * (n : ℝ) ^ 2) →
        C₂ * (n : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    True ↔ ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → Erdos100.DistancesSeparated A →
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) > C * (n : ℝ) := by
  refine iff_of_true trivial ?_
  rcases c2_target_of_intermediate_regime h_open with ⟨C, hC, hEv⟩
  rcases Filter.eventually_atTop.mp hEv with ⟨N, hN⟩
  refine ⟨C / 2, by positivity, Filter.eventually_atTop.mpr ⟨max N 1, ?_⟩⟩
  intro n hn A hcard hA
  have h1 := hN n (le_trans (le_max_left _ _) hn) A hcard hA
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hge1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast (by omega : 0 < n)
  nlinarith only [h1, hC, hn_pos]

lemma c2_bisector_card_le {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {d : ℝ} (hd : 0 < d) (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d ≤ dist u v)
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    ((S.filter (fun z => dist z p = dist z q)).card : ℝ) ≤
      Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d + 1 := by
  let F := S.filter (fun z => dist z p = dist z q)
  by_cases hF : F.Nonempty
  · let d₀ : ℝ := dist p q
    have hd₀ : 0 < d₀ := dist_pos.mpr hpq
    have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀
    let u₀ : ℝ := (q 0 - p 0) / d₀
    let u₁ : ℝ := (q 1 - p 1) / d₀
    have hu_norm : u₀ ^ 2 + u₁ ^ 2 = 1 := by
      have hsq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = d₀ ^ 2 := by
        dsimp only [d₀]
        rw [c1_dist_sq_eq p q]
        ring
      dsimp only [u₀, u₁]
      field_simp [hd₀_ne]
      exact hsq
    let m₀ : ℝ := (p 0 + q 0) / 2
    let m₁ : ℝ := (p 1 + q 1) / 2
    let ξ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (z 0 - m₀) * u₀ + (z 1 - m₁) * u₁
    let η : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => -(z 0 - m₀) * u₁ + (z 1 - m₁) * u₀
    have hξ0 : ∀ z ∈ F, ξ z = 0 := by
      intro z hz
      have heq : dist z p = dist z q := (Finset.mem_filter.mp hz).2
      have h1 : 2 * d₀ * ξ z =
          (2 * z 0 - p 0 - q 0) * (q 0 - p 0) + (2 * z 1 - p 1 - q 1) * (q 1 - p 1) := by
        dsimp only [ξ, m₀, m₁, u₀, u₁]
        field_simp [hd₀_ne]
        ring
      have h2 : dist z p ^ 2 - dist z q ^ 2 =
          (2 * z 0 - p 0 - q 0) * (q 0 - p 0) + (2 * z 1 - p 1 - q 1) * (q 1 - p 1) := by
        rw [c1_dist_sq_eq z p, c1_dist_sq_eq z q]
        ring
      have h3 : 2 * d₀ * ξ z = 0 := by rw [h1, ← h2, heq, sub_self]
      have h2d0 : 2 * d₀ ≠ 0 := by positivity
      exact (mul_eq_zero.mp h3).resolve_left h2d0
    have hiso : ∀ u ∈ F, ∀ v ∈ F, dist u v = |η u - η v| := by
      intro u hu v hv
      have hsq : dist u v ^ 2 = (η u - η v) ^ 2 := by
        rw [c1_dist_sq_eq u v]
        have h : (ξ u - ξ v) ^ 2 + (η u - η v) ^ 2 =
            ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) * (u₀ ^ 2 + u₁ ^ 2) := by
          dsimp only [ξ, η]; ring
        rw [hu_norm, mul_one, hξ0 u hu, hξ0 v hv, sub_self, zero_pow two_ne_zero, zero_add] at h
        exact h.symm
      have hsq' : dist u v ^ 2 = |η u - η v| ^ 2 := by rw [hsq, sq_abs]
      have h0 : 0 ≤ dist u v := dist_nonneg
      have h1 : 0 ≤ |η u - η v| := abs_nonneg _
      nlinarith only [hsq', h0, h1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => η z / d
    let T : Finset ℝ := F.image f
    have hTne : T.Nonempty := hF.image f
    let a : ℝ := T.min' hTne
    let b : ℝ := T.max' hTne
    have hab : a ≤ b := Finset.min'_le T b (Finset.max'_mem T hTne)
    have ha_mem : a ∈ T := Finset.min'_mem T hTne
    have hb_mem : b ∈ T := Finset.max'_mem T hTne
    rcases Finset.mem_image.mp ha_mem with ⟨zmin, hzmin, hfzmin⟩
    rcases Finset.mem_image.mp hb_mem with ⟨zmax, hzmax, hfzmax⟩
    have hinj : Set.InjOn f F := by
      intro u hu v hv huv
      by_contra hne
      have h1 : d ≤ dist u v :=
        hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hne
      have h2 : η u = η v := (div_left_inj' (ne_of_gt hd)).mp huv
      rw [hiso u hu v hv, h2, sub_self, abs_zero] at h1
      linarith
    have hcardT : T.card = F.card := Finset.card_image_of_injOn hinj
    have hTsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 : ℝ) ≤ |x - y| := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hxy (congrArg f h)
      have h1 : d ≤ |η u - η v| := by
        rw [← hiso u hu v hv]
        exact hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
      have hsub : f u - f v = (η u - η v) / d := by dsimp only [f]; ring
      rw [hsub, abs_div, abs_of_pos hd]
      exact (one_le_div hd).mpr h1
    have hbound := c1_card_le_of_one_separated_interval T a b hab
      (fun x hx => Finset.min'_le T x hx) (fun x hx => Finset.le_max' T x hx) hTsep
    have hba : b - a ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d := by
      rw [← hfzmax, ← hfzmin]
      have hdiff : f zmax - f zmin = (η zmax - η zmin) / d := by dsimp only [f]; ring
      rw [hdiff]
      have hnum : η zmax - η zmin ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) := by
        calc η zmax - η zmin ≤ |η zmax - η zmin| := le_abs_self _
          _ = dist zmax zmin := (hiso zmax hzmax zmin hzmin).symm
          _ ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) :=
            c1_dist_le_diam (Finset.mem_filter.mp hzmax).1 (Finset.mem_filter.mp hzmin).1
      exact div_le_div_of_nonneg_right hnum (le_of_lt hd)
    rw [hcardT] at hbound
    change (F.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d + 1
    linarith [hbound, hba]
  · change (F.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) / d + 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
    have hD : 0 ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
    positivity

lemma c2_bisector_forbidden_cone {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A) :
    dist x p = dist x q ∨
    |-(x 0 - (p 0 + q 0) / 2) * (q 1 - p 1) + (x 1 - (p 1 + q 1) / 2) * (q 0 - p 0)| ≤
      dist p q * |(x 0 - (p 0 + q 0) / 2) * (q 0 - p 0) + (x 1 - (p 1 + q 1) / 2) * (q 1 - p 1)| := by
  rcases c2_bisector_forbidden_wedge hA hp hq hx with heq | hwedge
  · exact Or.inl heq
  · right
    let C : ℝ := -(x 0 - (p 0 + q 0) / 2) * (q 1 - p 1) + (x 1 - (p 1 + q 1) / 2) * (q 0 - p 0)
    have hC_p : C ^ 2 ≤ dist p q ^ 2 * dist x p ^ 2 := by
      rw [c1_dist_sq_eq p q, c1_dist_sq_eq x p]
      have hlag : ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) - C ^ 2 =
          ((x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1)) ^ 2 := by
        dsimp only [C]; ring
      nlinarith only [hlag, sq_nonneg ((x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1))]
    have hC_q : C ^ 2 ≤ dist p q ^ 2 * dist x q ^ 2 := by
      rw [c1_dist_sq_eq p q, c1_dist_sq_eq x q]
      have hlag : ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * ((x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2) - C ^ 2 =
          ((x 0 - q 0) * (q 0 - p 0) + (x 1 - q 1) * (q 1 - p 1)) ^ 2 := by
        dsimp only [C]; ring
      nlinarith only [hlag, sq_nonneg ((x 0 - q 0) * (q 0 - p 0) + (x 1 - q 1) * (q 1 - p 1))]
    have hle_p : |C| ≤ dist p q * dist x p := by
      have hsq : |C| ^ 2 ≤ (dist p q * dist x p) ^ 2 := by rw [sq_abs, mul_pow]; exact hC_p
      have h0 : 0 ≤ |C| := abs_nonneg _
      have h1 : 0 ≤ dist p q * dist x p := mul_nonneg dist_nonneg dist_nonneg
      nlinarith only [hsq, h0, h1]
    have hle_q : |C| ≤ dist p q * dist x q := by
      have hsq : |C| ^ 2 ≤ (dist p q * dist x q) ^ 2 := by rw [sq_abs, mul_pow]; exact hC_q
      have h0 : 0 ≤ |C| := abs_nonneg _
      have h1 : 0 ≤ dist p q * dist x q := mul_nonneg dist_nonneg dist_nonneg
      nlinarith only [hsq, h0, h1]
    have h2inner : (2 * x 0 - p 0 - q 0) * (q 0 - p 0) + (2 * x 1 - p 1 - q 1) * (q 1 - p 1) =
        2 * ((x 0 - (p 0 + q 0) / 2) * (q 0 - p 0) + (x 1 - (p 1 + q 1) / 2) * (q 1 - p 1)) := by
      ring
    rw [h2inner, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hwedge
    have hd0 : 0 ≤ dist p q := dist_nonneg
    have hmul : dist p q * (dist x p + dist x q) ≤
        dist p q * (2 * |(x 0 - (p 0 + q 0) / 2) * (q 0 - p 0) +
          (x 1 - (p 1 + q 1) / 2) * (q 1 - p 1)|) :=
      mul_le_mul_of_nonneg_left hwedge hd0
    change |C| ≤ dist p q * |(x 0 - (p 0 + q 0) / 2) * (q 0 - p 0) +
      (x 1 - (p 1 + q 1) / 2) * (q 1 - p 1)|
    linarith [hle_p, hle_q, hmul]

lemma c2_bisector_strip_card_le {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → d ≤ dist u v)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q)
    {w : ℝ} (hw : 0 ≤ w) :
    ((A.filter (fun z =>
      |(z 0 - (p 0 + q 0) / 2) * (q 0 - p 0) + (z 1 - (p 1 + q 1) / 2) * (q 1 - p 1)| ≤
        w * dist p q)).card : ℝ) ≤
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) / d +
      32 * w ^ 2 * (1 + dist p q ^ 2) / d ^ 2 + 2 := by
  let d₀ : ℝ := dist p q
  have hd₀ : 0 < d₀ := dist_pos.mpr hpq
  have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀
  let m₀ : ℝ := (p 0 + q 0) / 2
  let m₁ : ℝ := (p 1 + q 1) / 2
  let Sw := A.filter (fun z =>
    |(z 0 - m₀) * (q 0 - p 0) + (z 1 - m₁) * (q 1 - p 1)| ≤ w * d₀)
  let Sbis := Sw.filter (fun z => dist z p = dist z q)
  let Soff := Sw.filter (fun z => dist z p ≠ dist z q)
  have hdisj : Disjoint Sbis Soff := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact (Finset.mem_filter.mp hz2).2 (Finset.mem_filter.mp hz1).2
  have hunion : Sbis ∪ Soff = Sw := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Sbis, Soff]
    tauto
  have hsplit : Sbis.card + Soff.card = Sw.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbis_sub : Sbis ⊆ A.filter (fun z => dist z p = dist z q) := by
    intro z hz
    have hz1 := Finset.mem_filter.mp hz
    have hz2 := Finset.mem_filter.mp hz1.1
    exact Finset.mem_filter.mpr ⟨hz2.1, hz1.2⟩
  have hbis_card : (Sbis.card : ℝ) ≤
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) / d + 1 := by
    have hle : (Sbis.card : ℝ) ≤ ((A.filter (fun z => dist z p = dist z q)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hbis_sub
    exact le_trans hle (c2_bisector_card_le hd hsep hpq)
  have hoff_card : (Soff.card : ℝ) ≤ 32 * w ^ 2 * (1 + d₀ ^ 2) / d ^ 2 + 1 := by
    by_cases h2 : 2 ≤ Soff.card
    · let u₀ : ℝ := (q 0 - p 0) / d₀
      let u₁ : ℝ := (q 1 - p 1) / d₀
      have hu_norm : u₀ ^ 2 + u₁ ^ 2 = 1 := by
        have hsq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = d₀ ^ 2 := by
          dsimp only [d₀]
          rw [c1_dist_sq_eq p q]
          ring
        dsimp only [u₀, u₁]
        field_simp [hd₀_ne]
        exact hsq
      let ξ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (z 0 - m₀) * u₀ + (z 1 - m₁) * u₁
      let η : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => -(z 0 - m₀) * u₁ + (z 1 - m₁) * u₀
      have hiso : ∀ z₁ z₂, dist z₁ z₂ ^ 2 = (ξ z₁ - ξ z₂) ^ 2 + (η z₁ - η z₂) ^ 2 := by
        intro z₁ z₂
        rw [c1_dist_sq_eq z₁ z₂]
        have h : (ξ z₁ - ξ z₂) ^ 2 + (η z₁ - η z₂) ^ 2 =
            ((z₁ 0 - z₂ 0) ^ 2 + (z₁ 1 - z₂ 1) ^ 2) * (u₀ ^ 2 + u₁ ^ 2) := by
          dsimp only [ξ, η]; ring
        rw [h, hu_norm, mul_one]
      have hcoords : ∀ z ∈ Soff, |ξ z| ≤ w ∧ |η z| ≤ w * d₀ := by
        intro z hz
        have hz1 := Finset.mem_filter.mp hz
        have hz2 := Finset.mem_filter.mp hz1.1
        have hzA : z ∈ A := hz2.1
        have hstrip : |(z 0 - m₀) * (q 0 - p 0) + (z 1 - m₁) * (q 1 - p 1)| ≤ w * d₀ := hz2.2
        have hne : dist z p ≠ dist z q := hz1.2
        have hξ_scale : d₀ * ξ z = (z 0 - m₀) * (q 0 - p 0) + (z 1 - m₁) * (q 1 - p 1) := by
          dsimp only [ξ, u₀, u₁]; field_simp [hd₀_ne]
        have hη_scale : d₀ * η z = -(z 0 - m₀) * (q 1 - p 1) + (z 1 - m₁) * (q 0 - p 0) := by
          dsimp only [η, u₀, u₁]; field_simp [hd₀_ne]
        have hξ_le : |ξ z| ≤ w := by
          have h1 : d₀ * |ξ z| ≤ w * d₀ := by
            have hmul_eq : d₀ * |ξ z| = |d₀ * ξ z| := by rw [abs_mul, abs_of_pos hd₀]
            rw [hmul_eq, hξ_scale]
            exact hstrip
          nlinarith only [h1, hd₀]
        have hη_le : |η z| ≤ w * d₀ := by
          rcases c2_bisector_forbidden_cone hA hp hq hzA with heq | hcone
          · exact absurd heq hne
          · have h1 : d₀ * |η z| ≤ d₀ * (w * d₀) := by
              have hmul_eq : d₀ * |η z| = |d₀ * η z| := by rw [abs_mul, abs_of_pos hd₀]
              rw [hmul_eq, hη_scale]
              exact le_trans hcone (mul_le_mul_of_nonneg_left hstrip (le_of_lt hd₀))
            nlinarith only [h1, hd₀]
        exact ⟨hξ_le, hη_le⟩
      have hR_nonneg : 0 ≤ 2 * w * Real.sqrt (1 + d₀ ^ 2) := by positivity
      have hdiam_off : Metric.diam (Soff : Set (EuclideanSpace ℝ (Fin 2))) ≤
          2 * w * Real.sqrt (1 + d₀ ^ 2) := by
        refine Metric.diam_le_of_forall_dist_le hR_nonneg ?_
        intro u hu v hv
        have hu' := hcoords u (Finset.mem_coe.mp hu)
        have hv' := hcoords v (Finset.mem_coe.mp hv)
        have huξ := abs_le.mp hu'.1
        have hvξ := abs_le.mp hv'.1
        have huη := abs_le.mp hu'.2
        have hvη := abs_le.mp hv'.2
        have hξsq : (ξ u - ξ v) ^ 2 ≤ 4 * w ^ 2 := by
          nlinarith only [huξ.1, huξ.2, hvξ.1, hvξ.2]
        have hηsq : (η u - η v) ^ 2 ≤ 4 * w ^ 2 * d₀ ^ 2 := by
          nlinarith only [huη.1, huη.2, hvη.1, hvη.2]
        have hsq : dist u v ^ 2 ≤ (2 * w * Real.sqrt (1 + d₀ ^ 2)) ^ 2 := by
          have hrhs : (2 * w * Real.sqrt (1 + d₀ ^ 2)) ^ 2 = 4 * w ^ 2 * (1 + d₀ ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            ring
          rw [hiso u v, hrhs]
          linarith
        have hd_nonneg : 0 ≤ dist u v := dist_nonneg
        nlinarith only [hsq, hd_nonneg, hR_nonneg]
      have hdiam_sq : Metric.diam (Soff : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ≤
          4 * w ^ 2 * (1 + d₀ ^ 2) := by
        have hDoff : 0 ≤ Metric.diam (Soff : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
        have h1 : Metric.diam (Soff : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ≤
            (2 * w * Real.sqrt (1 + d₀ ^ 2)) ^ 2 := by
          nlinarith only [hdiam_off, hDoff, hR_nonneg]
        have hrhs : (2 * w * Real.sqrt (1 + d₀ ^ 2)) ^ 2 = 4 * w ^ 2 * (1 + d₀ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        linarith
      have hsep_off : ∀ u ∈ Soff, ∀ v ∈ Soff, u ≠ v → d ≤ dist u v := by
        intro u hu v hv huv
        exact hsep u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
          v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 huv
      have hpack := c1_packing_dmin_sq_le (le_of_lt hd) h2 hsep_off
      have hmul : (Soff.card : ℝ) * d ^ 2 ≤ 32 * w ^ 2 * (1 + d₀ ^ 2) := by linarith
      have hdiv : (Soff.card : ℝ) ≤ 32 * w ^ 2 * (1 + d₀ ^ 2) / d ^ 2 :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < d ^ 2)).mpr hmul
      linarith
    · have hle1 : (Soff.card : ℝ) ≤ 1 := by
        exact_mod_cast (by omega : Soff.card ≤ 1)
      have hpos : 0 ≤ 32 * w ^ 2 * (1 + d₀ ^ 2) / d ^ 2 := by positivity
      linarith
  have hcard_cast : (Sw.card : ℝ) = (Sbis.card : ℝ) + (Soff.card : ℝ) := by
    exact_mod_cast hsplit.symm
  change (Sw.card : ℝ) ≤
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) / d +
    32 * w ^ 2 * (1 + d₀ ^ 2) / d ^ 2 + 2
  linarith [hcard_cast, hbis_card, hoff_card]

lemma c2_bisector_open_strip_empty {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A) :
    dist x p = dist x q ∨
    dist p q ≤
      |(2 * x 0 - p 0 - q 0) * (q 0 - p 0) + (2 * x 1 - p 1 - q 1) * (q 1 - p 1)| := by
  rcases c2_bisector_forbidden_wedge hA hp hq hx with heq | hwedge
  · exact Or.inl heq
  · right
    have htri : dist p q ≤ dist x p + dist x q := by
      calc dist p q ≤ dist p x + dist x q := dist_triangle p x q
        _ = dist x p + dist x q := by rw [dist_comm p x]
    exact le_trans htri hwedge

lemma c2_bisector_unit_strip_card_le {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → d ≤ dist u v)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    ((A.filter (fun z =>
      |(z 0 - (p 0 + q 0) / 2) * (q 0 - p 0) + (z 1 - (p 1 + q 1) / 2) * (q 1 - p 1)| <
        dist p q / 2)).card : ℝ) ≤
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) / d + 1 := by
  have hsub : A.filter (fun z =>
      |(z 0 - (p 0 + q 0) / 2) * (q 0 - p 0) + (z 1 - (p 1 + q 1) / 2) * (q 1 - p 1)| <
        dist p q / 2) ⊆ A.filter (fun z => dist z p = dist z q) := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hz'.1, ?_⟩
    rcases c2_bisector_open_strip_empty hA hp hq hz'.1 with heq | hge
    · exact heq
    · exfalso
      have h2 : (2 * z 0 - p 0 - q 0) * (q 0 - p 0) + (2 * z 1 - p 1 - q 1) * (q 1 - p 1) =
          2 * ((z 0 - (p 0 + q 0) / 2) * (q 0 - p 0) + (z 1 - (p 1 + q 1) / 2) * (q 1 - p 1)) := by
        ring
      rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hge
      linarith [hz'.2]
  have hle : ((A.filter (fun z =>
      |(z 0 - (p 0 + q 0) / 2) * (q 0 - p 0) + (z 1 - (p 1 + q 1) / 2) * (q 1 - p 1)| <
        dist p q / 2)).card : ℝ) ≤
      ((A.filter (fun z => dist z p = dist z q)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hle (c2_bisector_card_le hd hsep hpq)

lemma c2_kanold_diam_pow_four {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) (hcard : 2 ≤ A.card) :
    (A.card : ℝ) * ((A.card : ℝ) - 2) ^ 2 ≤
      288 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 4 := by
  let P := (A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2)
  have hPne : P.Nonempty := by
    rcases Finset.one_lt_card.mp (by omega : 1 < A.card) with ⟨p, hp, q, hq, hpq⟩
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩⟩
  rcases Finset.exists_min_image P (fun pq => dist pq.1 pq.2) hPne with ⟨⟨p, q⟩, hpq_mem, hmin⟩
  have hpq_mem' := Finset.mem_filter.mp hpq_mem
  have hp : p ∈ A := (Finset.mem_product.mp hpq_mem'.1).1
  have hq : q ∈ A := (Finset.mem_product.mp hpq_mem'.1).2
  have hpq : p ≠ q := hpq_mem'.2
  let d : ℝ := dist p q
  have hd1 : (1 : ℝ) ≤ d := c1_dist_ge_one hA hp hq hpq
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hsep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → d ≤ dist u v := by
    intro u hu v hv huv
    exact hmin (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩)
  have hpack := c1_packing_dmin_sq_le hd0 hcard hsep
  have hkan := c1_kanold_pair_bound hA hp hq hpq
  have hD : 0 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
  have hkan' : (A.card : ℝ) - 2 ≤ 6 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) * d := by
    nlinarith only [hkan, hd1, hD]
  have hn2 : (0 : ℝ) ≤ (A.card : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hsq : ((A.card : ℝ) - 2) ^ 2 ≤
      36 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 * d ^ 2 := by
    have h1 : ((A.card : ℝ) - 2) ^ 2 ≤
        (6 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) * d) ^ 2 :=
      pow_le_pow_left₀ hn2 hkan' 2
    have hrew : (6 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) * d) ^ 2 =
        36 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 * d ^ 2 := by ring
    linarith
  have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hmul : (A.card : ℝ) * ((A.card : ℝ) - 2) ^ 2 ≤
      36 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 * ((A.card : ℝ) * d ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hsq hn0
    have hrew : (A.card : ℝ) * (36 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 * d ^ 2) =
        36 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 * ((A.card : ℝ) * d ^ 2) := by ring
    linarith
  have hDsq : 0 ≤ 36 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hpack hDsq
  have hrew2 : 36 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 *
      (8 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2) =
      288 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 4 := by ring
  linarith

lemma c2_hyperbola_exact_exclusion {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A) :
    dist x p = dist x q ∨
    4 * (-(x 0 - (p 0 + q 0) / 2) * (q 1 - p 1) + (x 1 - (p 1 + q 1) / 2) * (q 0 - p 0)) ^ 2 ≤
      (dist p q ^ 2 - 1) *
        (4 * ((x 0 - (p 0 + q 0) / 2) * (q 0 - p 0) + (x 1 - (p 1 + q 1) / 2) * (q 1 - p 1)) ^ 2 -
          dist p q ^ 2) := by
  by_cases hne : dist x p = dist x q
  · exact Or.inl hne
  · right
    let d₀ : ℝ := dist p q
    let δ : ℝ := dist x p - dist x q
    let s : ℝ := dist x p + dist x q
    let P : ℝ := (x 0 - (p 0 + q 0) / 2) * (q 0 - p 0) + (x 1 - (p 1 + q 1) / 2) * (q 1 - p 1)
    let C : ℝ := -(x 0 - (p 0 + q 0) / 2) * (q 1 - p 1) + (x 1 - (p 1 + q 1) / 2) * (q 0 - p 0)
    have hsep : (1 : ℝ) ≤ |δ| := hA x p x q hx hp hx hq hne
    have hδ1 : (1 : ℝ) ≤ δ ^ 2 := by
      have h1 : (1 : ℝ) ^ 2 ≤ |δ| ^ 2 := pow_le_pow_left₀ (by norm_num) hsep 2
      rw [sq_abs] at h1
      linarith
    have hδ_le : δ ^ 2 ≤ d₀ ^ 2 := by
      have h1 : δ ≤ d₀ := by
        have htri := dist_triangle x q p
        rw [dist_comm q p] at htri
        dsimp only [δ, d₀]
        linarith
      have h2 : -d₀ ≤ δ := by
        have htri := dist_triangle x p q
        dsimp only [δ, d₀]
        linarith
      nlinarith only [h1, h2]
    have hd₀_le_s : d₀ ≤ s := by
      have htri := dist_triangle p x q
      rw [dist_comm p x] at htri
      exact htri
    have hs_sq : d₀ ^ 2 ≤ s ^ 2 := by
      have hd0 : 0 ≤ d₀ := dist_nonneg
      nlinarith only [hd₀_le_s, hd0]
    have h2P : 2 * P = δ * s := by
      have h1 : dist x p ^ 2 - dist x q ^ 2 = 2 * P := by
        rw [c1_dist_sq_eq x p, c1_dist_sq_eq x q]
        dsimp only [P]
        ring
      have h2 : dist x p ^ 2 - dist x q ^ 2 = δ * s := by
        dsimp only [δ, s]
        ring
      linarith
    have h4Psq : 4 * P ^ 2 = δ ^ 2 * s ^ 2 := by
      calc 4 * P ^ 2 = (2 * P) ^ 2 := by ring
        _ = (δ * s) ^ 2 := by rw [h2P]
        _ = δ ^ 2 * s ^ 2 := by ring
    have h4Csq : 4 * C ^ 2 = (d₀ ^ 2 - δ ^ 2) * (s ^ 2 - d₀ ^ 2) := by
      have hsum : 4 * P ^ 2 + 4 * C ^ 2 =
          d₀ ^ 2 * (2 * dist x p ^ 2 + 2 * dist x q ^ 2 - d₀ ^ 2) := by
        have hd0sq : d₀ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := c1_dist_sq_eq p q
        rw [c1_dist_sq_eq x p, c1_dist_sq_eq x q, hd0sq]
        dsimp only [P, C]
        ring
      have hident : 2 * dist x p ^ 2 + 2 * dist x q ^ 2 = s ^ 2 + δ ^ 2 := by
        dsimp only [s, δ]
        ring
      rw [hident, h4Psq] at hsum
      have halg : d₀ ^ 2 * (s ^ 2 + δ ^ 2 - d₀ ^ 2) - δ ^ 2 * s ^ 2 =
          (d₀ ^ 2 - δ ^ 2) * (s ^ 2 - d₀ ^ 2) := by ring
      linarith
    have ha0 : 0 ≤ d₀ ^ 2 - δ ^ 2 := sub_nonneg.mpr hδ_le
    have ha1 : d₀ ^ 2 - δ ^ 2 ≤ d₀ ^ 2 - 1 := by linarith
    have hb0 : 0 ≤ s ^ 2 - d₀ ^ 2 := sub_nonneg.mpr hs_sq
    have hb1 : s ^ 2 - d₀ ^ 2 ≤ 4 * P ^ 2 - d₀ ^ 2 := by
      have hssq : s ^ 2 ≤ δ ^ 2 * s ^ 2 := by nlinarith only [hδ1, sq_nonneg s]
      linarith
    have hmul : (d₀ ^ 2 - δ ^ 2) * (s ^ 2 - d₀ ^ 2) ≤ (d₀ ^ 2 - 1) * (4 * P ^ 2 - d₀ ^ 2) :=
      mul_le_mul ha1 hb1 hb0 (by linarith)
    change 4 * C ^ 2 ≤ (d₀ ^ 2 - 1) * (4 * P ^ 2 - d₀ ^ 2)
    linarith

lemma c2_exists_dense_ball {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAne : A.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ b ∈ A, (A.card : ℝ) * r ^ 2 ≤
      ((A.filter (fun x => dist x b < r)).card : ℝ) *
        (8 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 + r ^ 2) := by
  let ℱ := A.powerset.filter (fun B => ∀ u ∈ B, ∀ v ∈ B, u ≠ v → r ≤ dist u v)
  have hℱne : ℱ.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), ?_⟩⟩
    intro u hu
    exact absurd hu (Finset.notMem_empty u)
  rcases Finset.exists_max_image ℱ Finset.card hℱne with ⟨B, hBmem, hBmax⟩
  have hBmem' := Finset.mem_filter.mp hBmem
  have hBA : B ⊆ A := Finset.mem_powerset.mp hBmem'.1
  have hBsep : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → r ≤ dist u v := hBmem'.2
  have hcov : ∀ x ∈ A, ∃ b ∈ B, dist x b < r := by
    intro x hx
    by_contra h
    push Not at h
    have hxB : x ∉ B := by
      intro hxB
      have h1 := h x hxB
      rw [dist_self] at h1
      linarith
    have hins : insert x B ∈ ℱ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hx, hBA⟩), ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huB
      · rcases Finset.mem_insert.mp hv with rfl | hvB
        · exact absurd rfl huv
        · exact h v hvB
      · rcases Finset.mem_insert.mp hv with rfl | hvB
        · rw [dist_comm]; exact h u huB
        · exact hBsep u huB v hvB huv
    have hle := hBmax (insert x B) hins
    rw [Finset.card_insert_of_notMem hxB] at hle
    omega
  have hBne : B.Nonempty := by
    rcases hAne with ⟨x, hx⟩
    rcases hcov x hx with ⟨b, hb, _⟩
    exact ⟨b, hb⟩
  rcases Finset.exists_max_image B (fun b => (A.filter (fun x => dist x b < r)).card) hBne with
    ⟨b, hbB, hbmax⟩
  have hsub : A ⊆ B.biUnion (fun c => A.filter (fun x => dist x c < r)) := by
    intro x hx
    rcases hcov x hx with ⟨c, hcB, hdist⟩
    exact Finset.mem_biUnion.mpr ⟨c, hcB, Finset.mem_filter.mpr ⟨hx, hdist⟩⟩
  have hcard_le : A.card ≤ B.card * (A.filter (fun x => dist x b < r)).card := by
    calc A.card ≤ (B.biUnion (fun c => A.filter (fun x => dist x c < r))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ c ∈ B, (A.filter (fun x => dist x c < r)).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ B, (A.filter (fun x => dist x b < r)).card :=
          Finset.sum_le_sum (fun c hc => hbmax c hc)
      _ = B.card * (A.filter (fun x => dist x b < r)).card := by
          simp only [Finset.sum_const, smul_eq_mul]
  have hBpack : (B.card : ℝ) * r ^ 2 ≤
      8 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 + r ^ 2 := by
    have hDA : 0 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
    by_cases h2 : 2 ≤ B.card
    · have hpack := c1_packing_dmin_sq_le (le_of_lt hr) h2 hBsep
      have hmono : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ≤
          Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
        Metric.diam_mono (Finset.coe_subset.mpr hBA) A.finite_toSet.isBounded
      have hDB : 0 ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
      nlinarith only [hpack, hmono, hDA, hDB, sq_nonneg r]
    · have hle1 : (B.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : B.card ≤ 1)
      nlinarith only [hle1, hDA, sq_nonneg r]
  refine ⟨b, hBA hbB, ?_⟩
  have hcard_r : (A.card : ℝ) ≤ (B.card : ℝ) * ((A.filter (fun x => dist x b < r)).card : ℝ) := by
    exact_mod_cast hcard_le
  have h1 : (A.card : ℝ) * r ^ 2 ≤
      ((A.filter (fun x => dist x b < r)).card : ℝ) * ((B.card : ℝ) * r ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hcard_r (sq_nonneg r)
    linarith
  have h2 : ((A.filter (fun x => dist x b < r)).card : ℝ) * ((B.card : ℝ) * r ^ 2) ≤
      ((A.filter (fun x => dist x b < r)).card : ℝ) *
        (8 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 + r ^ 2) :=
    mul_le_mul_of_nonneg_left hBpack (Nat.cast_nonneg _)
  exact le_trans h1 h2

lemma c2_kanold_rpow_three_fourths {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) (hcard : 4 ≤ A.card) :
    (A.card : ℝ) ^ ((3 : ℝ) / 4) / 6 ≤
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h4 := c2_kanold_diam_pow_four hA (by omega : 2 ≤ A.card)
  have hn4 : (4 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
  have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hD0 : 0 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
  have hcube : (A.card : ℝ) ^ 3 ≤
      1152 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 4 := by
    have hsub : (A.card : ℝ) / 2 ≤ (A.card : ℝ) - 2 := by linarith
    have hsq : ((A.card : ℝ) / 2) ^ 2 ≤ ((A.card : ℝ) - 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsub 2
    have hmul := mul_le_mul_of_nonneg_left hsq hn0
    have hrew : (A.card : ℝ) * ((A.card : ℝ) / 2) ^ 2 = (A.card : ℝ) ^ 3 / 4 := by ring
    linarith
  have hpow : ((A.card : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (A.card : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hlhs4 : ((A.card : ℝ) ^ ((3 : ℝ) / 4) / 6) ^ (4 : ℕ) ≤
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ (4 : ℕ) := by
    rw [div_pow, hpow]
    have h64 : (6 : ℝ) ^ (4 : ℕ) = 1296 := by norm_num
    rw [h64]
    have hD4 : 0 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 4 := by positivity
    linarith
  by_contra hlt
  push Not at hlt
  have hstrict : Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ (4 : ℕ) <
      ((A.card : ℝ) ^ ((3 : ℝ) / 4) / 6) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hlt hD0 (by norm_num)
  linarith

lemma probe_ds (A : Finset (EuclideanSpace ℝ (Fin 2))) (h : Erdos100.DistancesSeparated A) : True := by
  unfold Erdos100.DistancesSeparated at h
  trace_state
  trivial

lemma c3_slab_height_bound {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A)
    (hdot0 : 0 ≤ (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1))
    (hdot1 : (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) ≤ dist p q ^ 2) :
    dist x p = dist x q ∨ dist x p + dist x q ≤ dist p q ^ 2 := by
  by_cases heq : dist x p = dist x q
  · exact Or.inl heq
  · right
    have hsep : (1 : ℝ) ≤ |dist x p - dist x q| := hA x p x q hx hp hx hq heq
    have hdiff : dist x q ^ 2 - dist x p ^ 2 =
        dist p q ^ 2 - 2 * ((x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1)) := by
      rw [c1_dist_sq_eq x q, c1_dist_sq_eq x p, c1_dist_sq_eq p q]
      ring
    have hxp0 : 0 ≤ dist x p := dist_nonneg
    have hxq0 : 0 ≤ dist x q := dist_nonneg
    rcases le_or_gt (dist x p) (dist x q) with hle | hlt
    · have habs : |dist x p - dist x q| = dist x q - dist x p := by
        rw [abs_of_nonpos (by linarith)]
        ring
      nlinarith
    · have habs : |dist x p - dist x q| = dist x p - dist x q :=
        abs_of_pos (by linarith)
      nlinarith

lemma c3_slab_perp_height_bound {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A)
    (hdot0 : 0 ≤ (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1))
    (hdot1 : (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) ≤ dist p q ^ 2) :
    dist x p = dist x q ∨
      2 * |(x 0 - p 0) * (q 1 - p 1) - (x 1 - p 1) * (q 0 - p 0)| ≤ dist p q ^ 3 := by
  rcases c3_slab_height_bound hA hp hq hx hdot0 hdot1 with heq | hsum
  · exact Or.inl heq
  · right
    set cross := (x 0 - p 0) * (q 1 - p 1) - (x 1 - p 1) * (q 0 - p 0)
    have hcs1 : cross ^ 2 ≤ dist x p ^ 2 * dist p q ^ 2 := by
      have hid : dist x p ^ 2 * dist p q ^ 2 - cross ^ 2 =
          ((x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1)) ^ 2 := by
        rw [c1_dist_sq_eq x p, c1_dist_sq_eq p q]
        ring
      nlinarith [sq_nonneg ((x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1))]
    have hcs2 : cross ^ 2 ≤ dist x q ^ 2 * dist p q ^ 2 := by
      have hcross2 : cross = (x 0 - q 0) * (q 1 - p 1) - (x 1 - q 1) * (q 0 - p 0) := by
        ring
      have hid : dist x q ^ 2 * dist p q ^ 2 - cross ^ 2 =
          ((x 0 - q 0) * (q 0 - p 0) + (x 1 - q 1) * (q 1 - p 1)) ^ 2 := by
        rw [hcross2, c1_dist_sq_eq x q, c1_dist_sq_eq p q]
        ring
      nlinarith [sq_nonneg ((x 0 - q 0) * (q 0 - p 0) + (x 1 - q 1) * (q 1 - p 1))]
    have hxp0 : 0 ≤ dist x p := dist_nonneg
    have hxq0 : 0 ≤ dist x q := dist_nonneg
    have hpq0 : 0 ≤ dist p q := dist_nonneg
    have habs1 : |cross| ≤ dist x p * dist p q := by
      by_contra hlt
      have hgt : dist x p * dist p q < |cross| := lt_of_not_ge hlt
      nlinarith [sq_abs cross, abs_nonneg cross, mul_nonneg hxp0 hpq0]
    have habs2 : |cross| ≤ dist x q * dist p q := by
      by_contra hlt
      have hgt : dist x q * dist p q < |cross| := lt_of_not_ge hlt
      nlinarith [sq_abs cross, abs_nonneg cross, mul_nonneg hxq0 hpq0]
    nlinarith

lemma c3_rotated_slab_midpoint {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {u v w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (hdot0 : 0 ≤ (w 0 - u 0) * (v 0 - u 0) + (w 1 - u 1) * (v 1 - u 1))
    (hdot1 : (w 0 - u 0) * (v 0 - u 0) + (w 1 - u 1) * (v 1 - u 1) ≤ dist u v ^ 2)
    (hperp : dist u v ^ 3 < 2 * |(w 0 - u 0) * (v 1 - u 1) - (w 1 - u 1) * (v 0 - u 0)|) :
    2 * ((w 0 - u 0) * (v 0 - u 0) + (w 1 - u 1) * (v 1 - u 1)) = dist u v ^ 2 := by
  rcases c3_slab_perp_height_bound hA hu hv hw hdot0 hdot1 with heq | hle
  · have hsq : dist w u ^ 2 = dist w v ^ 2 := by rw [heq]
    have hid : dist w v ^ 2 - dist w u ^ 2 =
        dist u v ^ 2 - 2 * ((w 0 - u 0) * (v 0 - u 0) + (w 1 - u 1) * (v 1 - u 1)) := by
      rw [c1_dist_sq_eq w v, c1_dist_sq_eq w u, c1_dist_sq_eq u v]
      ring
    linarith
  · linarith

lemma c3_short_pair_slab_pure_bisector {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A) (hxp : x ≠ p) (hxq : x ≠ q)
    (hshort : dist p q ^ 2 < 2)
    (hdot0 : 0 ≤ (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1))
    (hdot1 : (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) ≤ dist p q ^ 2) :
    dist x p = dist x q := by
  rcases c3_slab_height_bound hA hp hq hx hdot0 hdot1 with heq | hsum
  · exact heq
  · have h1 : (1 : ℝ) ≤ dist x p := by
      have hne : dist x p ≠ dist x x := by
        rw [dist_self]
        exact ne_of_gt (dist_pos.mpr hxp)
      have h := hA x p x x hx hp hx hx hne
      rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
      exact h
    have h2 : (1 : ℝ) ≤ dist x q := by
      have hne : dist x q ≠ dist x x := by
        rw [dist_self]
        exact ne_of_gt (dist_pos.mpr hxq)
      have h := hA x q x x hx hq hx hx hne
      rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h
      exact h
    linarith

lemma c3_slab_midpoint_ball_bound {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A)
    (hdot0 : 0 ≤ (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1))
    (hdot1 : (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) ≤ dist p q ^ 2) :
    dist x p = dist x q ∨ 2 * dist x ((2 : ℝ)⁻¹ • (p + q)) ≤ dist p q ^ 2 := by
  rcases c3_slab_height_bound hA hp hq hx hdot0 hdot1 with heq | hsum
  · exact Or.inl heq
  · right
    have htri : 2 * dist x ((2 : ℝ)⁻¹ • (p + q)) ≤ dist x p + dist x q := by
      have hvec : (2 : ℝ) • (x - (2 : ℝ)⁻¹ • (p + q)) = (x - p) + (x - q) := by
        rw [smul_sub, smul_smul]
        have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
        rw [h2, one_smul, show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, add_smul, one_smul]
        abel
      have hnorm : ‖(2 : ℝ) • (x - (2 : ℝ)⁻¹ • (p + q))‖ ≤ ‖x - p‖ + ‖x - q‖ := by
        rw [hvec]
        exact norm_add_le (x - p) (x - q)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hnorm
      simpa only [dist_eq_norm] using hnorm
    linarith

lemma c3_horizontal_slab_midpoint {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) {u v w : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (hy : u 1 = v 1) (huv : u 0 < v 0) (hw1 : u 0 ≤ w 0) (hw2 : w 0 ≤ v 0)
    (hsep : (v 0 - u 0) ^ 2 / 2 < |w 1 - u 1|) :
    w 0 = (u 0 + v 0) / 2 := by
  have huv_sq : dist u v ^ 2 = (v 0 - u 0) ^ 2 := by
    rw [c1_dist_sq_eq u v, hy]
    ring
  have hdot : (w 0 - u 0) * (v 0 - u 0) + (w 1 - u 1) * (v 1 - u 1) =
      (w 0 - u 0) * (v 0 - u 0) := by
    rw [hy]
    ring
  have hdot0 : 0 ≤ (w 0 - u 0) * (v 0 - u 0) + (w 1 - u 1) * (v 1 - u 1) := by
    rw [hdot]
    nlinarith
  have hdot1 : (w 0 - u 0) * (v 0 - u 0) + (w 1 - u 1) * (v 1 - u 1) ≤ dist u v ^ 2 := by
    rw [hdot, huv_sq]
    nlinarith
  rcases c3_slab_height_bound hA hu hv hw hdot0 hdot1 with heq | hsum
  · have hsq : dist w u ^ 2 = dist w v ^ 2 := by rw [heq]
    rw [c1_dist_sq_eq w u, c1_dist_sq_eq w v, hy] at hsq
    nlinarith
  · have h1 : |w 1 - u 1| ≤ dist w u := c1_abs_coord_sub_le_dist w u 1
    have h2 : |w 1 - v 1| ≤ dist w v := c1_abs_coord_sub_le_dist w v 1
    rw [← hy] at h2
    linarith

lemma c3_toy_three_parallel_lines_exclusion {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A)
    {p₁ p₂ p₃ q₁ q₂ r : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ A) (hp₂ : p₂ ∈ A) (hp₃ : p₃ ∈ A) (hq₁ : q₁ ∈ A) (hq₂ : q₂ ∈ A) (hr : r ∈ A)
    {y₁ y₂ y₃ g : ℝ}
    (hy : p₁ 1 = y₁ ∧ p₂ 1 = y₁ ∧ p₃ 1 = y₁ ∧ q₁ 1 = y₂ ∧ q₂ 1 = y₂ ∧ r 1 = y₃)
    (hord : p₁ 0 < p₂ 0 ∧ p₂ 0 < p₃ 0 ∧ p₂ 0 - p₁ 0 ≤ g ∧ p₃ 0 - p₂ 0 ≤ g)
    (hint : p₁ 0 ≤ q₁ 0 ∧ q₁ 0 ≤ p₂ 0 ∧ p₂ 0 ≤ q₂ 0 ∧ q₂ 0 ≤ p₃ 0 ∧ q₁ 0 ≤ r 0 ∧ r 0 ≤ q₂ 0)
    (hsep : g ^ 2 / 2 < |y₂ - y₁| ∧ g ^ 2 / 2 < |y₃ - y₁| ∧ g ^ 2 / 2 < |y₃ - y₂|) :
    False := by
  rcases hy with ⟨hp₁y, hp₂y, hp₃y, hq₁y, hq₂y, hry⟩
  rcases hord with ⟨hp₁₂, hp₂₃, hg₁, hg₂⟩
  rcases hint with ⟨hq₁l, hq₁r, hq₂l, hq₂r, hrl, hrr⟩
  rcases hsep with ⟨hs₂₁, hs₃₁, hs₃₂⟩
  have hq₁_mid : q₁ 0 = (p₁ 0 + p₂ 0) / 2 :=
    c3_horizontal_slab_midpoint hA hp₁ hp₂ hq₁ (by linarith) hp₁₂ hq₁l hq₁r
      (by rw [hq₁y, hp₁y]; nlinarith)
  have hq₂_mid : q₂ 0 = (p₂ 0 + p₃ 0) / 2 :=
    c3_horizontal_slab_midpoint hA hp₂ hp₃ hq₂ (by linarith) hp₂₃ hq₂l hq₂r
      (by rw [hq₂y, hp₂y]; nlinarith)
  have hq₁₂ : q₁ 0 < q₂ 0 := by linarith
  have hq_gap : q₂ 0 - q₁ 0 ≤ g := by linarith
  have hr_mid : r 0 = (q₁ 0 + q₂ 0) / 2 :=
    c3_horizontal_slab_midpoint hA hq₁ hq₂ hr (by linarith) hq₁₂ hrl hrr
      (by rw [hry, hq₁y]; nlinarith)
  rcases le_total (r 0) (p₂ 0) with hrp | hrp
  · have hr_mid1 : r 0 = (p₁ 0 + p₂ 0) / 2 :=
      c3_horizontal_slab_midpoint hA hp₁ hp₂ hr (by linarith) hp₁₂ (by linarith) hrp
        (by rw [hry, hp₁y]; nlinarith)
    linarith
  · have hr_mid2 : r 0 = (p₂ 0 + p₃ 0) / 2 :=
      c3_horizontal_slab_midpoint hA hp₂ hp₃ hr (by linarith) hp₂₃ hrp (by linarith)
        (by rw [hry, hp₂y]; nlinarith)
    linarith

lemma c3_many_close_pairs {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : 2 ≤ A.card) {δ : ℝ} (hδ : 0 < δ)
    (hscale : 16 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ≤ (A.card : ℝ) * δ ^ 2) :
    A.card ≤ 2 * (A.filter (fun p => ∃ q ∈ A, q ≠ p ∧ dist p q ≤ δ)).card := by
  classical
  let F : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    A.powerset.filter (fun S => ∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ < dist u v)
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset A, ?_⟩⟩
    intro u hu
    exact False.elim (Finset.notMem_empty u hu)
  obtain ⟨B, hBF, hBmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hBmem := Finset.mem_filter.mp hBF
  have hBA : B ⊆ A := Finset.mem_powerset.mp hBmem.1
  have hBsep : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → δ < dist u v := hBmem.2
  have hBhalf : 2 * B.card ≤ A.card := by
    by_cases hB2 : 2 ≤ B.card
    · have hpack := c1_packing_dmin_sq_le (le_of_lt hδ) hB2
        (fun u hu v hv huv => le_of_lt (hBsep u hu v hv huv))
      have hdiam_le : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ≤
          Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
        Metric.diam_mono (Finset.coe_subset.mpr hBA) A.finite_toSet.isBounded
      have hdiamB0 : 0 ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
      have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have hreal : 2 * (B.card : ℝ) ≤ (A.card : ℝ) := by
        nlinarith [sq_nonneg (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) -
          Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))))]
      exact_mod_cast hreal
    · omega
  have hsdiff_sub : A \ B ⊆ A.filter (fun p => ∃ q ∈ A, q ≠ p ∧ dist p q ≤ δ) := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpA, hpB⟩
    refine Finset.mem_filter.mpr ⟨hpA, ?_⟩
    by_contra hno
    have hgt : ∀ q ∈ A, q ≠ p → δ < dist p q := by
      intro q hq hqp
      by_contra hle
      exact hno ⟨q, hq, hqp, le_of_not_gt hle⟩
    have hinsF : insert p B ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hpA hBA), ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huB <;>
        rcases Finset.mem_insert.mp hv with rfl | hvB
      · exact False.elim (huv rfl)
      · exact hgt v (hBA hvB) (Ne.symm huv)
      · rw [dist_comm]
        exact hgt u (hBA huB) huv
      · exact hBsep u huB v hvB huv
    have hle := hBmax (insert p B) hinsF
    rw [Finset.card_insert_of_notMem hpB] at hle
    omega
  have hcard_le : (A \ B).card ≤ (A.filter (fun p => ∃ q ∈ A, q ≠ p ∧ dist p q ≤ δ)).card :=
    Finset.card_le_card hsdiff_sub
  have hcard_sdiff : (A \ B).card + B.card = A.card := Finset.card_sdiff_add_card_eq_card hBA
  omega

lemma c3_exists_close_pair_matching {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : 2 ≤ A.card) {δ : ℝ} (hδ : 0 < δ)
    (hscale : 16 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ≤ (A.card : ℝ) * δ ^ 2) :
    ∃ M : Finset (Finset (EuclideanSpace ℝ (Fin 2))),
      (∀ e ∈ M, e ⊆ A ∧ e.card = 2 ∧ ∀ u ∈ e, ∀ v ∈ e, dist u v ≤ δ) ∧
      (M : Set (Finset (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint id ∧
      A.card ≤ 4 * M.card := by
  classical
  let E : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    (A.powersetCard 2).filter (fun e => ∀ u ∈ e, ∀ v ∈ e, dist u v ≤ δ)
  let F : Finset (Finset (Finset (EuclideanSpace ℝ (Fin 2)))) :=
    E.powerset.filter (fun M => (M : Set (Finset (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint id)
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, ?_⟩⟩
    intro a ha
    exact False.elim (Finset.notMem_empty a (Finset.mem_coe.mp ha))
  obtain ⟨M, hMF, hMmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hMmem := Finset.mem_filter.mp hMF
  have hME : M ⊆ E := Finset.mem_powerset.mp hMmem.1
  have hMdisj : (M : Set (Finset (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint id := hMmem.2
  have hMprop : ∀ e ∈ M, e ⊆ A ∧ e.card = 2 ∧ ∀ u ∈ e, ∀ v ∈ e, dist u v ≤ δ := by
    intro e he
    have heE := Finset.mem_filter.mp (hME he)
    rcases Finset.mem_powersetCard.mp heE.1 with ⟨heA, he2⟩
    exact ⟨heA, he2, heE.2⟩
  let U : Finset (EuclideanSpace ℝ (Fin 2)) := M.biUnion id
  have hUA : U ⊆ A := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, heM, hxe⟩
    exact (hMprop e heM).1 hxe
  have hUcard : U.card = 2 * M.card := by
    rw [Finset.card_biUnion (fun a ha b hb hab => hMdisj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)]
    have hsum : ∑ e ∈ M, (id e).card = ∑ _e ∈ M, 2 := by
      refine Finset.sum_congr rfl ?_
      intro e he
      exact (hMprop e he).2.1
    rw [hsum, Finset.sum_const, smul_eq_mul]
    ring
  let I : Finset (EuclideanSpace ℝ (Fin 2)) := A \ U
  have hIsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → δ < dist u v := by
    intro u hu v hv huv
    by_contra hle
    have hdist : dist u v ≤ δ := le_of_not_gt hle
    rcases Finset.mem_sdiff.mp hu with ⟨huA, huU⟩
    rcases Finset.mem_sdiff.mp hv with ⟨hvA, hvU⟩
    let e₀ : Finset (EuclideanSpace ℝ (Fin 2)) := {u, v}
    have he₀E : e₀ ∈ E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair huv⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact huA
        · rw [Finset.mem_singleton.mp hx']
          exact hvA
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [dist_self]; exact le_of_lt hδ
          · rw [Finset.mem_singleton.mp hy']; exact hdist
        · rw [Finset.mem_singleton.mp hx']
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · rw [dist_comm]; exact hdist
          · rw [Finset.mem_singleton.mp hy', dist_self]; exact le_of_lt hδ
    have he₀_disj : ∀ e ∈ M, Disjoint e₀ e := by
      intro e heM
      rw [Finset.disjoint_left]
      intro x hxe₀ hxe
      have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨e, heM, hxe⟩
      rcases Finset.mem_insert.mp hxe₀ with rfl | hx'
      · exact huU hxU
      · rw [Finset.mem_singleton.mp hx'] at hxU
        exact hvU hxU
    have he₀_notMem : e₀ ∉ M := by
      intro hmem
      exact huU (Finset.mem_biUnion.mpr ⟨e₀, hmem, Finset.mem_insert_self u {v}⟩)
    have hinsF : insert e₀ M ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he₀E hME), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haM <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbM
      · exact False.elim (hab rfl)
      · exact he₀_disj b hbM
      · exact (he₀_disj a haM).symm
      · exact hMdisj (Finset.mem_coe.mpr haM) (Finset.mem_coe.mpr hbM) hab
    have hmax := hMmax (insert e₀ M) hinsF
    rw [Finset.card_insert_of_notMem he₀_notMem] at hmax
    omega
  have hIhalf : 2 * I.card ≤ A.card := by
    by_cases hI2 : 2 ≤ I.card
    · have hpack := c1_packing_dmin_sq_le (le_of_lt hδ) hI2
        (fun u hu v hv huv => le_of_lt (hIsep u hu v hv huv))
      have hIA : I ⊆ A := Finset.sdiff_subset
      have hdiam_le : Metric.diam (I : Set (EuclideanSpace ℝ (Fin 2))) ≤
          Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
        Metric.diam_mono (Finset.coe_subset.mpr hIA) A.finite_toSet.isBounded
      have hdiamI0 : 0 ≤ Metric.diam (I : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
      have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have hreal : 2 * (I.card : ℝ) ≤ (A.card : ℝ) := by
        nlinarith [sq_nonneg (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) -
          Metric.diam (I : Set (EuclideanSpace ℝ (Fin 2))))]
      exact_mod_cast hreal
    · omega
  have hcard_sdiff : I.card + U.card = A.card := Finset.card_sdiff_add_card_eq_card hUA
  refine ⟨M, hMprop, hMdisj, ?_⟩
  omega

lemma c3_exists_minimal_anticoncentrated {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A) (hcard : 2 ≤ A.card) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 12)
    (hfail : Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) < c * (A.card : ℝ)) :
    ∃ B ⊆ A, 4 ≤ B.card ∧ Erdos100.DistancesSeparated B ∧
      Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) < c * (B.card : ℝ) ∧
      (1 : ℝ) < (6 * c) ^ 4 * (B.card : ℝ) ∧
      (∀ S ⊆ B, 2 ≤ S.card → S ≠ B →
        c * (S.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  let F : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    A.powerset.filter (fun S =>
      2 ≤ S.card ∧ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) < c * (S.card : ℝ))
  have hFne : F.Nonempty :=
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl A), hcard, hfail⟩⟩
  obtain ⟨B, hBF, hBmin⟩ := Finset.exists_min_image F Finset.card hFne
  have hBmem := Finset.mem_filter.mp hBF
  have hBA : B ⊆ A := Finset.mem_powerset.mp hBmem.1
  have hB2 : 2 ≤ B.card := hBmem.2.1
  have hBfail : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) < c * (B.card : ℝ) := hBmem.2.2
  have hBsep : Erdos100.DistancesSeparated B := by
    intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hne
    exact hA p₁ q₁ p₂ q₂ (hBA hp₁) (hBA hq₁) (hBA hp₂) (hBA hq₂) hne
  have hdiam1 : (1 : ℝ) ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) :=
    c1_one_le_diam hBsep hB2
  have hBnonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg B.card
  have hB12 : (12 : ℝ) < (B.card : ℝ) := by nlinarith
  have hB4 : 4 ≤ B.card := by
    have hB4r : (4 : ℝ) ≤ (B.card : ℝ) := by linarith
    exact_mod_cast hB4r
  have hkan : (B.card : ℝ) * ((B.card : ℝ) - 2) ^ 2 ≤
      288 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ^ 4 :=
    c2_kanold_diam_pow_four hBsep hB2
  have hDpos : 0 ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
  have hDpow : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ^ 4 < (c * (B.card : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ hBfail hDpos (by norm_num)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by linarith
  have hB3pos : (0 : ℝ) < (B.card : ℝ) ^ 3 := pow_pos hBpos 3
  have hhalf : (B.card : ℝ) ^ 3 ≤ 4 * ((B.card : ℝ) * ((B.card : ℝ) - 2) ^ 2) := by
    nlinarith [sq_nonneg ((B.card : ℝ) - 4)]
  have hpoly : (B.card : ℝ) ^ 3 < (6 * c) ^ 4 * (B.card : ℝ) ^ 4 := by
    have h1 : (B.card : ℝ) ^ 3 < 1152 * (c * (B.card : ℝ)) ^ 4 := by linarith
    have hc4pos : 0 < c ^ 4 * (B.card : ℝ) ^ 4 := by positivity
    have h2 : (6 * c) ^ 4 * (B.card : ℝ) ^ 4 - 1152 * (c * (B.card : ℝ)) ^ 4 =
        144 * (c ^ 4 * (B.card : ℝ) ^ 4) := by ring
    linarith
  have hbig : (1 : ℝ) < (6 * c) ^ 4 * (B.card : ℝ) := by
    by_contra hle
    have hle' : (6 * c) ^ 4 * (B.card : ℝ) ≤ 1 := le_of_not_gt hle
    have hmul : ((6 * c) ^ 4 * (B.card : ℝ)) * (B.card : ℝ) ^ 3 ≤ 1 * (B.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hle' (le_of_lt hB3pos)
    have heq : ((6 * c) ^ 4 * (B.card : ℝ)) * (B.card : ℝ) ^ 3 =
        (6 * c) ^ 4 * (B.card : ℝ) ^ 4 := by ring
    linarith
  refine ⟨B, hBA, hB4, hBsep, hBfail, hbig, ?_⟩
  intro S hSB hS2 hSne
  by_contra hlt
  have hSlt : Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) < c * (S.card : ℝ) :=
    lt_of_not_ge hlt
  have hSF : S ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hSB.trans hBA), hS2, hSlt⟩
  have hmin := hBmin S hSF
  have hss : S ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hSB, hSne⟩
  have hltcard : S.card < B.card := Finset.card_lt_card hss
  omega

lemma c3_minimal_anticoncentrated_ball_bound {B : Finset (EuclideanSpace ℝ (Fin 2))}
    {c : ℝ} (hanti : ∀ S ⊆ B, 2 ≤ S.card → S ≠ B →
      c * (S.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))))
    (b : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (hr_small : 2 * r < Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2)))) :
    let S := B.filter (fun x => dist x b ≤ r)
    S.card ≤ 1 ∨ c * (S.card : ℝ) ≤ 2 * r := by
  intro S
  by_cases hS2 : 2 ≤ S.card
  · right
    have hSB : S ⊆ B := Finset.filter_subset _ B
    have hSdiam : Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * r := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
      intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      calc dist x y ≤ dist x b + dist b y := dist_triangle x b y
        _ = dist x b + dist y b := by rw [dist_comm b y]
        _ ≤ r + r := add_le_add hx' hy'
        _ = 2 * r := by ring
    have hSne : S ≠ B := by
      intro heq
      rw [heq] at hSdiam
      linarith
    exact le_trans (hanti S hSB hS2 hSne) hSdiam
  · left
    omega

lemma c3_target_of_minimal_anticoncentrated_false
    (h_no_min : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 12 ∧
      ∀ B : Finset (EuclideanSpace ℝ (Fin 2)),
        4 ≤ B.card →
        Erdos100.DistancesSeparated B →
        Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) < c * (B.card : ℝ) →
        (1 : ℝ) < (6 * c) ^ 4 * (B.card : ℝ) →
        (∀ S ⊆ B, 2 ≤ S.card → S ≠ B →
          c * (S.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        False) :
    True ↔ ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → Erdos100.DistancesSeparated A →
        Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) > C * (n : ℝ) := by
  constructor
  · intro _
    rcases h_no_min with ⟨c, hc0, hc1, hno⟩
    refine ⟨c / 2, by linarith, Filter.eventually_atTop.mpr ⟨2, ?_⟩⟩
    intro n hn A hcard hA
    have hge : c * (n : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
      by_contra hlt
      have hfail : Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) < c * (A.card : ℝ) := by
        rw [hcard]
        exact lt_of_not_ge hlt
      have hcard2 : 2 ≤ A.card := by omega
      obtain ⟨B, _, hB4, hBsep, hBfail, hBbig, hBanti⟩ :=
        c3_exists_minimal_anticoncentrated hA hcard2 hc0 hc1 hfail
      exact hno B hB4 hBsep hBfail hBbig hBanti
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt_half : c / 2 * (n : ℝ) < c * (n : ℝ) := by nlinarith
    exact lt_of_lt_of_le hlt_half hge
  · intro _
    trivial

lemma c3_minimal_anticoncentrated_close_slab_dichotomy
    {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB : Erdos100.DistancesSeparated B) (hcard : 4 ≤ B.card)
    {c : ℝ} (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    (hfail : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) < c * (B.card : ℝ))
    (hanti : ∀ S ⊆ B, 2 ≤ S.card → S ≠ B →
      c * (S.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ δ > (0 : ℝ),
      (B.card : ℝ) * δ ^ 2 = 16 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ∧
      B.card ≤ 2 * (B.filter (fun p => ∃ q ∈ B, q ≠ p ∧ dist p q ≤ δ)).card ∧
      (∀ b : EuclideanSpace ℝ (Fin 2),
        2 * (B.filter (fun x => dist x b ≤ δ ^ 2)).card ≤ B.card) ∧
      (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ δ → ∀ x ∈ B,
        0 ≤ (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) →
        (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) ≤ dist p q ^ 2 →
        dist x p = dist x q ∨ dist x p ≤ δ ^ 2) := by
  classical
  set D : ℝ := Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2)))
  have hB2 : 2 ≤ B.card := by omega
  have hD1 : (1 : ℝ) ≤ D := c1_one_le_diam hB hB2
  have hDpos : 0 < D := by linarith
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
  set δ : ℝ := 4 * D / Real.sqrt (B.card : ℝ)
  have hsqrt_pos : 0 < Real.sqrt (B.card : ℝ) := Real.sqrt_pos.mpr hBpos
  have hδpos : 0 < δ := by positivity
  have hδsq : δ ^ 2 = 16 * D ^ 2 / (B.card : ℝ) := by
    dsimp [δ]
    rw [div_pow, Real.sq_sqrt (le_of_lt hBpos)]
    ring
  have hscale_eq : (B.card : ℝ) * δ ^ 2 = 16 * D ^ 2 := by
    rw [hδsq, mul_div_cancel₀ _ (ne_of_gt hBpos)]
  have hclose : B.card ≤ 2 * (B.filter (fun p => ∃ q ∈ B, q ≠ p ∧ dist p q ≤ δ)).card :=
    c3_many_close_pairs hB2 hδpos (le_of_eq hscale_eq.symm)
  have hball_half : ∀ b : EuclideanSpace ℝ (Fin 2),
      2 * (B.filter (fun x => dist x b ≤ δ ^ 2)).card ≤ B.card := by
    intro b
    have h2δ2_lt_D : 2 * δ ^ 2 < D := by
      have hmul : (B.card : ℝ) * (2 * δ ^ 2) < (B.card : ℝ) * D := by
        have h1 : (B.card : ℝ) * (2 * δ ^ 2) = 32 * D ^ 2 := by linarith
        nlinarith
      exact lt_of_mul_lt_mul_left hmul (le_of_lt hBpos)
    have hbound := c3_minimal_anticoncentrated_ball_bound hanti b (sq_nonneg δ) h2δ2_lt_D
    rcases hbound with hle1 | hcle
    · omega
    · have hreal : 2 * ((B.filter (fun x => dist x b ≤ δ ^ 2)).card : ℝ) ≤ (B.card : ℝ) := by
        have hmul : (B.card : ℝ) * (c * ((B.filter (fun x => dist x b ≤ δ ^ 2)).card : ℝ)) ≤
            32 * D ^ 2 := by
          have h1 : (B.card : ℝ) * (2 * δ ^ 2) = 32 * D ^ 2 := by linarith
          nlinarith [mul_le_mul_of_nonneg_left hcle (le_of_lt hBpos)]
        have hlt_c : 32 * D ^ 2 ≤ c * (B.card : ℝ) ^ 2 / 2 := by
          have hDsq : D ^ 2 < c ^ 2 * (B.card : ℝ) ^ 2 := by
            have : D ^ 2 < (c * (B.card : ℝ)) ^ 2 :=
              pow_lt_pow_left₀ hfail (le_of_lt hDpos) (by norm_num)
            linarith [show (c * (B.card : ℝ)) ^ 2 = c ^ 2 * (B.card : ℝ) ^ 2 by ring]
          have hBn2 : 0 < (B.card : ℝ) ^ 2 := sq_pos_of_pos hBpos
          nlinarith
        have hcbpos : 0 < c * (B.card : ℝ) := mul_pos hc0 hBpos
        nlinarith
      exact_mod_cast hreal
  refine ⟨δ, hδpos, hscale_eq, hclose, hball_half, ?_⟩
  intro p hp q hq hpq x hx hdot0 hdot1
  rcases c3_slab_height_bound hB hp hq hx hdot0 hdot1 with heq | hsum
  · exact Or.inl heq
  · right
    have hxq0 : 0 ≤ dist x q := dist_nonneg
    have hpq0 : 0 ≤ dist p q := dist_nonneg
    have hsq : dist p q ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hpq0 hpq 2
    linarith

lemma c3_target_of_close_slab_dichotomy_false
    (h_no_cfg : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 64 ∧
      ∀ B : Finset (EuclideanSpace ℝ (Fin 2)),
        4 ≤ B.card →
        Erdos100.DistancesSeparated B →
        Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) < c * (B.card : ℝ) →
        (1 : ℝ) < (6 * c) ^ 4 * (B.card : ℝ) →
        (∀ S ⊆ B, 2 ≤ S.card → S ≠ B →
          c * (S.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        (∃ δ > (0 : ℝ),
          (B.card : ℝ) * δ ^ 2 = 16 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ∧
          B.card ≤ 2 * (B.filter (fun p => ∃ q ∈ B, q ≠ p ∧ dist p q ≤ δ)).card ∧
          (∀ b : EuclideanSpace ℝ (Fin 2),
            2 * (B.filter (fun x => dist x b ≤ δ ^ 2)).card ≤ B.card) ∧
          (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ δ → ∀ x ∈ B,
            0 ≤ (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) →
            (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) ≤ dist p q ^ 2 →
            dist x p = dist x q ∨ dist x p ≤ δ ^ 2)) →
        False) :
    True ↔ ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → Erdos100.DistancesSeparated A →
        Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) > C * (n : ℝ) := by
  apply c3_target_of_minimal_anticoncentrated_false
  rcases h_no_cfg with ⟨c, hc0, hc64, hno⟩
  refine ⟨c, hc0, by linarith, ?_⟩
  intro B hB4 hBsep hBfail hBbig hBanti
  exact hno B hB4 hBsep hBfail hBbig hBanti
    (c3_minimal_anticoncentrated_close_slab_dichotomy hBsep hB4 hc0 hc64 hBfail hBanti)

lemma c3_bisectors_inter_unique {p₁ q₁ p₂ q₂ x y : EuclideanSpace ℝ (Fin 2)}
    (hcross : (q₁ 0 - p₁ 0) * (q₂ 1 - p₂ 1) - (q₁ 1 - p₁ 1) * (q₂ 0 - p₂ 0) ≠ 0)
    (hx1 : dist x p₁ = dist x q₁) (hx2 : dist x p₂ = dist x q₂)
    (hy1 : dist y p₁ = dist y q₁) (hy2 : dist y p₂ = dist y q₂) :
    x = y := by
  have hx1sq : dist x p₁ ^ 2 = dist x q₁ ^ 2 := by rw [hx1]
  have hy1sq : dist y p₁ ^ 2 = dist y q₁ ^ 2 := by rw [hy1]
  have hx2sq : dist x p₂ ^ 2 = dist x q₂ ^ 2 := by rw [hx2]
  have hy2sq : dist y p₂ ^ 2 = dist y q₂ ^ 2 := by rw [hy2]
  rw [c1_dist_sq_eq x p₁, c1_dist_sq_eq x q₁] at hx1sq
  rw [c1_dist_sq_eq y p₁, c1_dist_sq_eq y q₁] at hy1sq
  rw [c1_dist_sq_eq x p₂, c1_dist_sq_eq x q₂] at hx2sq
  rw [c1_dist_sq_eq y p₂, c1_dist_sq_eq y q₂] at hy2sq
  have hlin1 : (x 0 - y 0) * (q₁ 0 - p₁ 0) + (x 1 - y 1) * (q₁ 1 - p₁ 1) = 0 := by
    linear_combination (hx1sq - hy1sq) / 2
  have hlin2 : (x 0 - y 0) * (q₂ 0 - p₂ 0) + (x 1 - y 1) * (q₂ 1 - p₂ 1) = 0 := by
    linear_combination (hx2sq - hy2sq) / 2
  have hdet0 :
      ((q₁ 0 - p₁ 0) * (q₂ 1 - p₂ 1) - (q₁ 1 - p₁ 1) * (q₂ 0 - p₂ 0)) * (x 0 - y 0) = 0 := by
    linear_combination (q₂ 1 - p₂ 1) * hlin1 - (q₁ 1 - p₁ 1) * hlin2
  have hdet1 :
      ((q₁ 0 - p₁ 0) * (q₂ 1 - p₂ 1) - (q₁ 1 - p₁ 1) * (q₂ 0 - p₂ 0)) * (x 1 - y 1) = 0 := by
    linear_combination (q₁ 0 - p₁ 0) * hlin2 - (q₂ 0 - p₂ 0) * hlin1
  have hx0 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_left hcross)
  have hx1' : x 1 = y 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdet1).resolve_left hcross)
  ext i
  fin_cases i
  · simpa using hx0
  · simpa using hx1'

lemma c3_nonparallel_slab_intersection_card_le_one {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos100.DistancesSeparated A)
    {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hd₁ : dist p₁ q₁ ≤ δ) (hd₂ : dist p₂ q₂ ≤ δ)
    (hcross : (q₁ 0 - p₁ 0) * (q₂ 1 - p₂ 1) - (q₁ 1 - p₁ 1) * (q₂ 0 - p₂ 0) ≠ 0) :
    let S := A.filter (fun x =>
      0 ≤ (x 0 - p₁ 0) * (q₁ 0 - p₁ 0) + (x 1 - p₁ 1) * (q₁ 1 - p₁ 1) ∧
      (x 0 - p₁ 0) * (q₁ 0 - p₁ 0) + (x 1 - p₁ 1) * (q₁ 1 - p₁ 1) ≤ dist p₁ q₁ ^ 2 ∧
      0 ≤ (x 0 - p₂ 0) * (q₂ 0 - p₂ 0) + (x 1 - p₂ 1) * (q₂ 1 - p₂ 1) ∧
      (x 0 - p₂ 0) * (q₂ 0 - p₂ 0) + (x 1 - p₂ 1) * (q₂ 1 - p₂ 1) ≤ dist p₂ q₂ ^ 2 ∧
      δ ^ 2 < dist x p₁ ∧ δ ^ 2 < dist x p₂)
    S.card ≤ 1 := by
  intro S
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  rcases Finset.mem_filter.mp hx with ⟨hxA, hx10, hx11, hx20, hx21, hxf1, hxf2⟩
  rcases Finset.mem_filter.mp hy with ⟨hyA, hy10, hy11, hy20, hy21, hyf1, hyf2⟩
  have hsq1 : dist p₁ q₁ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ dist_nonneg hd₁ 2
  have hsq2 : dist p₂ q₂ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ dist_nonneg hd₂ 2
  have hx_eq1 : dist x p₁ = dist x q₁ := by
    rcases c3_slab_height_bound hA hp₁ hq₁ hxA hx10 hx11 with heq | hsum
    · exact heq
    · have : 0 ≤ dist x q₁ := dist_nonneg
      linarith
  have hx_eq2 : dist x p₂ = dist x q₂ := by
    rcases c3_slab_height_bound hA hp₂ hq₂ hxA hx20 hx21 with heq | hsum
    · exact heq
    · have : 0 ≤ dist x q₂ := dist_nonneg
      linarith
  have hy_eq1 : dist y p₁ = dist y q₁ := by
    rcases c3_slab_height_bound hA hp₁ hq₁ hyA hy10 hy11 with heq | hsum
    · exact heq
    · have : 0 ≤ dist y q₁ := dist_nonneg
      linarith
  have hy_eq2 : dist y p₂ = dist y q₂ := by
    rcases c3_slab_height_bound hA hp₂ hq₂ hyA hy20 hy21 with heq | hsum
    · exact heq
    · have : 0 ≤ dist y q₂ := dist_nonneg
      linarith
  exact c3_bisectors_inter_unique hcross hx_eq1 hx_eq2 hy_eq1 hy_eq2

lemma c3_minimal_anticoncentrated_close_matching_dichotomy
    {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB : Erdos100.DistancesSeparated B) (hcard : 4 ≤ B.card)
    {c : ℝ} (hc0 : 0 < c) (hc64 : c ≤ 1 / 64)
    (hfail : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) < c * (B.card : ℝ))
    (hanti : ∀ S ⊆ B, 2 ≤ S.card → S ≠ B →
      c * (S.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ δ > (0 : ℝ),
      (B.card : ℝ) * δ ^ 2 = 16 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ∧
      (∃ M : Finset (Finset (EuclideanSpace ℝ (Fin 2))),
        (∀ e ∈ M, e ⊆ B ∧ e.card = 2 ∧ ∀ u ∈ e, ∀ v ∈ e, dist u v ≤ δ) ∧
        (M : Set (Finset (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint id ∧
        B.card ≤ 4 * M.card) ∧
      (∀ b : EuclideanSpace ℝ (Fin 2),
        2 * (B.filter (fun x => dist x b ≤ δ ^ 2)).card ≤ B.card) ∧
      (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ δ → ∀ x ∈ B,
        0 ≤ (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) →
        (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) ≤ dist p q ^ 2 →
        dist x p = dist x q ∨ dist x p ≤ δ ^ 2) := by
  obtain ⟨δ, hδpos, hscale_eq, _, hball_half, hslab⟩ :=
    c3_minimal_anticoncentrated_close_slab_dichotomy hB hcard hc0 hc64 hfail hanti
  have hB2 : 2 ≤ B.card := by omega
  have hmatch := c3_exists_close_pair_matching hB2 hδpos (le_of_eq hscale_eq.symm)
  exact ⟨δ, hδpos, hscale_eq, hmatch, hball_half, hslab⟩

lemma c3_bisector_collinear_three {p q x y z : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q)
    (hx : dist x p = dist x q) (hy : dist y p = dist y q) (hz : dist z p = dist z q) :
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0 := by
  have hxsq : dist x p ^ 2 = dist x q ^ 2 := by rw [hx]
  have hysq : dist y p ^ 2 = dist y q ^ 2 := by rw [hy]
  have hzsq : dist z p ^ 2 = dist z q ^ 2 := by rw [hz]
  rw [c1_dist_sq_eq x p, c1_dist_sq_eq x q] at hxsq
  rw [c1_dist_sq_eq y p, c1_dist_sq_eq y q] at hysq
  rw [c1_dist_sq_eq z p, c1_dist_sq_eq z q] at hzsq
  have hlin1 : (y 0 - x 0) * (q 0 - p 0) + (y 1 - x 1) * (q 1 - p 1) = 0 := by
    linear_combination (hysq - hxsq) / 2
  have hlin2 : (z 0 - x 0) * (q 0 - p 0) + (z 1 - x 1) * (q 1 - p 1) = 0 := by
    linear_combination (hzsq - hxsq) / 2
  have hdet0 :
      ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) * (q 0 - p 0) = 0 := by
    linear_combination (z 1 - x 1) * hlin1 - (y 1 - x 1) * hlin2
  have hdet1 :
      ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) * (q 1 - p 1) = 0 := by
    linear_combination (y 0 - x 0) * hlin2 - (z 0 - x 0) * hlin1
  have hne : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hpq
    ext i
    fin_cases i
    · simpa using (sub_eq_zero.mp h.1).symm
    · simpa using (sub_eq_zero.mp h.2).symm
  rcases hne with h0 | h1
  · exact (mul_eq_zero.mp hdet0).resolve_right h0
  · exact (mul_eq_zero.mp hdet1).resolve_right h1

lemma c3_target_of_close_matching_dichotomy_false
    (h_no_cfg : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 64 ∧
      ∀ B : Finset (EuclideanSpace ℝ (Fin 2)),
        4 ≤ B.card →
        Erdos100.DistancesSeparated B →
        Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) < c * (B.card : ℝ) →
        (1 : ℝ) < (6 * c) ^ 4 * (B.card : ℝ) →
        (∀ S ⊆ B, 2 ≤ S.card → S ≠ B →
          c * (S.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        (∃ δ > (0 : ℝ),
          (B.card : ℝ) * δ ^ 2 = 16 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ^ 2 ∧
          (∃ M : Finset (Finset (EuclideanSpace ℝ (Fin 2))),
            (∀ e ∈ M, e ⊆ B ∧ e.card = 2 ∧ ∀ u ∈ e, ∀ v ∈ e, dist u v ≤ δ) ∧
            (M : Set (Finset (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint id ∧
            B.card ≤ 4 * M.card) ∧
          (∀ b : EuclideanSpace ℝ (Fin 2),
            2 * (B.filter (fun x => dist x b ≤ δ ^ 2)).card ≤ B.card) ∧
          (∀ p ∈ B, ∀ q ∈ B, dist p q ≤ δ → ∀ x ∈ B,
            0 ≤ (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) →
            (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1) ≤ dist p q ^ 2 →
            dist x p = dist x q ∨ dist x p ≤ δ ^ 2)) →
        False) :
    True ↔ ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → Erdos100.DistancesSeparated A →
        Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) > C * (n : ℝ) := by
  apply c3_target_of_minimal_anticoncentrated_false
  rcases h_no_cfg with ⟨c, hc0, hc64, hno⟩
  refine ⟨c, hc0, by linarith, ?_⟩
  intro B hB4 hBsep hBfail hBbig hBanti
  exact hno B hB4 hBsep hBfail hBbig hBanti
    (c3_minimal_anticoncentrated_close_matching_dichotomy hBsep hB4 hc0 hc64 hBfail hBanti)

lemma c4_kanold_dmin_lower_bound
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : Erdos100.DistancesSeparated A)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    (A.card : ℝ) - 2 ≤
      2 * (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) + 1) * (2 * dist p q + 1) := by
  have h1 := c1_kanold_pair_bound hA hp hq hpq
  have hd : 0 ≤ dist p q := dist_nonneg
  nlinarith

lemma c4_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma c4_exact_bisector_cone_exclusion
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : Erdos100.DistancesSeparated A)
    {p q x : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A)
    (hxp : x ≠ p) (hxq : x ≠ q) :
    dist x p = dist x q ∨
      (2 * x 0 - p 0 - q 0) ^ 2 + (2 * x 1 - p 1 - q 1) ^ 2 ≤
        ((2 * x 0 - p 0 - q 0) * (q 0 - p 0) + (2 * x 1 - p 1 - q 1) * (q 1 - p 1)) ^ 2 := by
  have _ := hxp
  have _ := hxq
  by_cases heq : dist x p = dist x q
  · exact Or.inl heq
  · right
    have hsep : (1 : ℝ) ≤ |dist x p - dist x q| := hA x p x q hx hp hx hq heq
    have hsep_sq : (1 : ℝ) ≤ (dist x p - dist x q) ^ 2 := by
      rcases abs_cases (dist x p - dist x q) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith
    have hr2 : dist x p ^ 2 = (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 := c4_dist_sq_eq x p
    have hs2 : dist x q ^ 2 = (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2 := c4_dist_sq_eq x q
    have hr0 : 0 ≤ dist x p := dist_nonneg
    have hs0 : 0 ≤ dist x q := dist_nonneg
    have hcs_sq : ((x 0 - p 0) * (x 0 - q 0) + (x 1 - p 1) * (x 1 - q 1)) ^ 2 ≤
        (dist x p * dist x q) ^ 2 := by
      rw [mul_pow, hr2, hs2]
      nlinarith [sq_nonneg ((x 0 - p 0) * (x 1 - q 1) - (x 1 - p 1) * (x 0 - q 0))]
    have hcs : (x 0 - p 0) * (x 0 - q 0) + (x 1 - p 1) * (x 1 - q 1) ≤ dist x p * dist x q := by
      by_contra hle
      have hgt : dist x p * dist x q < (x 0 - p 0) * (x 0 - q 0) + (x 1 - p 1) * (x 1 - q 1) :=
        lt_of_not_ge hle
      have hnonneg : 0 ≤ dist x p * dist x q := mul_nonneg hr0 hs0
      nlinarith
    have hsum : (2 * x 0 - p 0 - q 0) ^ 2 + (2 * x 1 - p 1 - q 1) ^ 2 ≤
        (dist x p + dist x q) ^ 2 := by
      nlinarith
    have hdiff : (2 * x 0 - p 0 - q 0) * (q 0 - p 0) + (2 * x 1 - p 1 - q 1) * (q 1 - p 1) =
        dist x p ^ 2 - dist x q ^ 2 := by
      linarith [hr2, hs2]
    rw [hdiff]
    have hfac : (dist x p ^ 2 - dist x q ^ 2) ^ 2 =
        (dist x p + dist x q) ^ 2 * (dist x p - dist x q) ^ 2 := by ring
    rw [hfac]
    nlinarith [sq_nonneg (dist x p + dist x q)]

lemma c4_target_of_exact_cone_anticoncentrated_false
    (h_no_cfg : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 32 ∧
      ∀ B : Finset (EuclideanSpace ℝ (Fin 2)),
        4 ≤ B.card → Erdos100.DistancesSeparated B →
        Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ≤ c * (B.card : ℝ) →
        (∀ S ⊆ B, 2 ≤ S.card → S ≠ B →
          c * (S.card : ℝ) ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin 2)))) →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q →
          (B.card : ℝ) - 2 ≤ 2 * (Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) + 1) * (2 * dist p q + 1)) →
        (∀ p ∈ B, ∀ q ∈ B, ∀ x ∈ B, x ≠ p → x ≠ q →
          dist x p = dist x q ∨
          (2 * x 0 - p 0 - q 0) ^ 2 + (2 * x 1 - p 1 - q 1) ^ 2 ≤
            ((2 * x 0 - p 0 - q 0) * (q 0 - p 0) + (2 * x 1 - p 1 - q 1) * (q 1 - p 1)) ^ 2) →
        False) :
    True ↔ ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → Erdos100.DistancesSeparated A →
        Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) > C * (n : ℝ) := by
  obtain ⟨c, hc0, hc32, hno⟩ := h_no_cfg
  refine c3_target_of_minimal_anticoncentrated_false ⟨c, hc0, by linarith, ?_⟩
  intro B hcard hB hdiam _hbig hanti
  exact hno B hcard hB (le_of_lt hdiam) hanti
    (fun p hp q hq hpq => c4_kanold_dmin_lower_bound hB hp hq hpq)
    (fun p hp q hq x hx hxp hxq => c4_exact_bisector_cone_exclusion hB hp hq hx hxp hxq)

lemma c5_aligned_pair_cone_bound
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : Erdos100.DistancesSeparated A)
    {p q x : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) (hx : x ∈ A)
    (hxp : x ≠ p) (hxq : x ≠ q) (hneq : dist x p ≠ dist x q)
    {u₀ u₁ δ : ℝ} (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (_hδ : 0 ≤ δ)
    (hpar : |(q 0 - p 0) * u₀ + (q 1 - p 1) * u₁| ≤ δ)
    (hperp : |-(q 0 - p 0) * u₁ + (q 1 - p 1) * u₀| ≤ 1 / 2) :
    |-(2 * x 0 - p 0 - q 0) * u₁ + (2 * x 1 - p 1 - q 1) * u₀| ≤
      2 * δ * |(2 * x 0 - p 0 - q 0) * u₀ + (2 * x 1 - p 1 - q 1) * u₁| := by
  have hcone :
      (2 * x 0 - p 0 - q 0) ^ 2 + (2 * x 1 - p 1 - q 1) ^ 2 ≤
        ((2 * x 0 - p 0 - q 0) * (q 0 - p 0) + (2 * x 1 - p 1 - q 1) * (q 1 - p 1)) ^ 2 :=
    (c4_exact_bisector_cone_exclusion hA hp hq hx hxp hxq).resolve_left hneq
  set w₀ : ℝ := 2 * x 0 - p 0 - q 0
  set w₁ : ℝ := 2 * x 1 - p 1 - q 1
  set v₀ : ℝ := q 0 - p 0
  set v₁ : ℝ := q 1 - p 1
  set Wpar : ℝ := w₀ * u₀ + w₁ * u₁
  set Wperp : ℝ := -w₀ * u₁ + w₁ * u₀
  set Vpar : ℝ := v₀ * u₀ + v₁ * u₁
  set Vperp : ℝ := -v₀ * u₁ + v₁ * u₀
  have hnorm : Wpar ^ 2 + Wperp ^ 2 = w₀ ^ 2 + w₁ ^ 2 := by
    linear_combination (w₀ ^ 2 + w₁ ^ 2) * hu
  have hdot : Wpar * Vpar + Wperp * Vperp = w₀ * v₀ + w₁ * v₁ := by
    linear_combination (w₀ * v₀ + w₁ * v₁) * hu
  have hsq : Wperp ^ 2 ≤ (Wpar * Vpar + Wperp * Vperp) ^ 2 := by
    nlinarith [sq_nonneg Wpar]
  have habs : |Wperp| ≤ |Wpar * Vpar + Wperp * Vperp| := sq_le_sq.mp hsq
  have htri : |Wpar * Vpar + Wperp * Vperp| ≤ |Wpar| * |Vpar| + |Wperp| * |Vperp| := by
    calc
      |Wpar * Vpar + Wperp * Vperp| ≤ |Wpar * Vpar| + |Wperp * Vperp| := abs_add_le _ _
      _ = |Wpar| * |Vpar| + |Wperp| * |Vperp| := by rw [abs_mul, abs_mul]
  have h1 : |Wpar| * |Vpar| ≤ |Wpar| * δ := mul_le_mul_of_nonneg_left hpar (abs_nonneg Wpar)
  have h2 : |Wperp| * |Vperp| ≤ |Wperp| * (1 / 2) :=
    mul_le_mul_of_nonneg_left hperp (abs_nonneg Wperp)
  linarith

lemma c5_aligned_dot_ne_zero
    {v₁₀ v₁₁ v₂₀ v₂₁ u₀ u₁ : ℝ}
    (hu : u₀ ^ 2 + u₁ ^ 2 = 1)
    (hd1 : (1 : ℝ) ≤ v₁₀ ^ 2 + v₁₁ ^ 2)
    (hd2 : (1 : ℝ) ≤ v₂₀ ^ 2 + v₂₁ ^ 2)
    (hperp1 : |-v₁₀ * u₁ + v₁₁ * u₀| ≤ 1 / 2)
    (hperp2 : |-v₂₀ * u₁ + v₂₁ * u₀| ≤ 1 / 2) :
    v₁₀ * v₂₀ + v₁₁ * v₂₁ ≠ 0 := by
  have hnorm1 : (v₁₀ * u₀ + v₁₁ * u₁) ^ 2 + (-v₁₀ * u₁ + v₁₁ * u₀) ^ 2 = v₁₀ ^ 2 + v₁₁ ^ 2 := by
    linear_combination (v₁₀ ^ 2 + v₁₁ ^ 2) * hu
  have hnorm2 : (v₂₀ * u₀ + v₂₁ * u₁) ^ 2 + (-v₂₀ * u₁ + v₂₁ * u₀) ^ 2 = v₂₀ ^ 2 + v₂₁ ^ 2 := by
    linear_combination (v₂₀ ^ 2 + v₂₁ ^ 2) * hu
  have hdot : (v₁₀ * u₀ + v₁₁ * u₁) * (v₂₀ * u₀ + v₂₁ * u₁) +
      (-v₁₀ * u₁ + v₁₁ * u₀) * (-v₂₀ * u₁ + v₂₁ * u₀) = v₁₀ * v₂₀ + v₁₁ * v₂₁ := by
    linear_combination (v₁₀ * v₂₀ + v₁₁ * v₂₁) * hu
  have hp1 : (-v₁₀ * u₁ + v₁₁ * u₀) ^ 2 ≤ 1 / 4 := by
    have ⟨hl, hr⟩ := abs_le.mp hperp1
    nlinarith
  have hp2 : (-v₂₀ * u₁ + v₂₁ * u₀) ^ 2 ≤ 1 / 4 := by
    have ⟨hl, hr⟩ := abs_le.mp hperp2
    nlinarith
  have ha1 : (3 / 4 : ℝ) ≤ (v₁₀ * u₀ + v₁₁ * u₁) ^ 2 := by linarith
  have ha2 : (3 / 4 : ℝ) ≤ (v₂₀ * u₀ + v₂₁ * u₁) ^ 2 := by linarith
  intro h0
  have hsum : (v₁₀ * u₀ + v₁₁ * u₁) * (v₂₀ * u₀ + v₂₁ * u₁) =
      -((-v₁₀ * u₁ + v₁₁ * u₀) * (-v₂₀ * u₁ + v₂₁ * u₀)) := by linarith
  have hsq : ((v₁₀ * u₀ + v₁₁ * u₁) * (v₂₀ * u₀ + v₂₁ * u₁)) ^ 2 =
      ((-v₁₀ * u₁ + v₁₁ * u₀) * (-v₂₀ * u₁ + v₂₁ * u₀)) ^ 2 := by
    rw [hsum]; ring
  have hge : (9 / 16 : ℝ) ≤ ((v₁₀ * u₀ + v₁₁ * u₁) * (v₂₀ * u₀ + v₂₁ * u₁)) ^ 2 := by
    have hm := mul_le_mul ha1 ha2 (by norm_num) (by linarith)
    linarith [show ((v₁₀ * u₀ + v₁₁ * u₁) * (v₂₀ * u₀ + v₂₁ * u₁)) ^ 2 =
      (v₁₀ * u₀ + v₁₁ * u₁) ^ 2 * (v₂₀ * u₀ + v₂₁ * u₁) ^ 2 by ring]
  have hle : ((-v₁₀ * u₁ + v₁₁ * u₀) * (-v₂₀ * u₁ + v₂₁ * u₀)) ^ 2 ≤ (1 / 16 : ℝ) := by
    have hm := mul_le_mul hp1 hp2 (sq_nonneg _) (by norm_num)
    linarith [show ((-v₁₀ * u₁ + v₁₁ * u₀) * (-v₂₀ * u₁ + v₂₁ * u₀)) ^ 2 =
      (-v₁₀ * u₁ + v₁₁ * u₀) ^ 2 * (-v₂₀ * u₁ + v₂₁ * u₀) ^ 2 by ring]
  linarith

lemma c5_abs_lipschitz_shift {Mpar Mperp Vpar Vperp δ : ℝ} (hδ : 0 ≤ δ)
    (hpar : |Vpar| ≤ δ) (hperp : |Vperp| ≤ 1 / 2)
    (hcone : |Mperp + Vperp| ≤ 2 * δ * |Mpar + Vpar|) :
    |Mperp| ≤ 2 * δ * |Mpar| + 2 * δ ^ 2 + 1 / 2 := by
  have h1 : |Mperp| ≤ |Mperp + Vperp| + |Vperp| := by
    have h := abs_sub (Mperp + Vperp) Vperp
    have heq : Mperp + Vperp - Vperp = Mperp := by ring
    rw [heq] at h
    exact h
  have h2 : |Mpar + Vpar| ≤ |Mpar| + |Vpar| := abs_add_le Mpar Vpar
  have h3 : 2 * δ * |Mpar + Vpar| ≤ 2 * δ * (|Mpar| + |Vpar|) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 2 * δ * |Vpar| ≤ 2 * δ * δ :=
    mul_le_mul_of_nonneg_left hpar (by linarith)
  linarith [show 2 * δ * δ = 2 * δ ^ 2 by ring]

lemma c5_aligned_pair_midpoint_lipschitz
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : Erdos100.DistancesSeparated A)
    {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
    (hdisj : p₂ ≠ p₁ ∧ p₂ ≠ q₁ ∧ q₂ ≠ p₁ ∧ q₂ ≠ q₁)
    {u₀ u₁ δ : ℝ} (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (hδ : 0 ≤ δ)
    (hpar₁ : |(q₁ 0 - p₁ 0) * u₀ + (q₁ 1 - p₁ 1) * u₁| ≤ δ)
    (hperp₁ : |-(q₁ 0 - p₁ 0) * u₁ + (q₁ 1 - p₁ 1) * u₀| ≤ 1 / 2)
    (hpar₂ : |(q₂ 0 - p₂ 0) * u₀ + (q₂ 1 - p₂ 1) * u₁| ≤ δ)
    (hperp₂ : |-(q₂ 0 - p₂ 0) * u₁ + (q₂ 1 - p₂ 1) * u₀| ≤ 1 / 2) :
    |-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀| ≤
      2 * δ * |(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₀ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₁| +
        2 * δ ^ 2 + 1 / 2 := by
  have hd1 : (1 : ℝ) ≤ (q₁ 0 - p₁ 0) ^ 2 + (q₁ 1 - p₁ 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ dist p₁ q₁ := c1_dist_ge_one hA hp₁ hq₁ hpq₁
    have h2 : dist p₁ q₁ ^ 2 = (p₁ 0 - q₁ 0) ^ 2 + (p₁ 1 - q₁ 1) ^ 2 := c4_dist_sq_eq p₁ q₁
    have h3 : (1 : ℝ) ≤ dist p₁ q₁ ^ 2 := by nlinarith
    linarith [show (q₁ 0 - p₁ 0) ^ 2 + (q₁ 1 - p₁ 1) ^ 2 = (p₁ 0 - q₁ 0) ^ 2 + (p₁ 1 - q₁ 1) ^ 2 by ring]
  have hd2 : (1 : ℝ) ≤ (q₂ 0 - p₂ 0) ^ 2 + (q₂ 1 - p₂ 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ dist p₂ q₂ := c1_dist_ge_one hA hp₂ hq₂ hpq₂
    have h2 : dist p₂ q₂ ^ 2 = (p₂ 0 - q₂ 0) ^ 2 + (p₂ 1 - q₂ 1) ^ 2 := c4_dist_sq_eq p₂ q₂
    have h3 : (1 : ℝ) ≤ dist p₂ q₂ ^ 2 := by nlinarith
    linarith [show (q₂ 0 - p₂ 0) ^ 2 + (q₂ 1 - p₂ 1) ^ 2 = (p₂ 0 - q₂ 0) ^ 2 + (p₂ 1 - q₂ 1) ^ 2 by ring]
  have hdot_ne : (q₁ 0 - p₁ 0) * (q₂ 0 - p₂ 0) + (q₁ 1 - p₁ 1) * (q₂ 1 - p₂ 1) ≠ 0 :=
    c5_aligned_dot_ne_zero hu hd1 hd2 hperp₁ hperp₂
  by_cases hneq1 : dist p₂ p₁ ≠ dist p₂ q₁
  · have hcone := c5_aligned_pair_cone_bound hA hp₁ hq₁ hp₂ hdisj.1 hdisj.2.1 hneq1 hu hδ hpar₁ hperp₁
    have h1 : -(2 * p₂ 0 - p₁ 0 - q₁ 0) * u₁ + (2 * p₂ 1 - p₁ 1 - q₁ 1) * u₀ =
        (-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀) +
          -(-(q₂ 0 - p₂ 0) * u₁ + (q₂ 1 - p₂ 1) * u₀) := by ring
    have h2 : (2 * p₂ 0 - p₁ 0 - q₁ 0) * u₀ + (2 * p₂ 1 - p₁ 1 - q₁ 1) * u₁ =
        ((p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₀ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₁) +
          -((q₂ 0 - p₂ 0) * u₀ + (q₂ 1 - p₂ 1) * u₁) := by ring
    rw [h1, h2] at hcone
    exact c5_abs_lipschitz_shift hδ (by rwa [abs_neg]) (by rwa [abs_neg]) hcone
  · have heq1 : dist p₂ p₁ = dist p₂ q₁ := not_ne_iff.mp hneq1
    have hneq2 : dist q₂ p₁ ≠ dist q₂ q₁ := by
      intro heq2
      have hs1 : (p₂ 0 - p₁ 0) ^ 2 + (p₂ 1 - p₁ 1) ^ 2 = (p₂ 0 - q₁ 0) ^ 2 + (p₂ 1 - q₁ 1) ^ 2 := by
        rw [← c4_dist_sq_eq p₂ p₁, ← c4_dist_sq_eq p₂ q₁, heq1]
      have hs2 : (q₂ 0 - p₁ 0) ^ 2 + (q₂ 1 - p₁ 1) ^ 2 = (q₂ 0 - q₁ 0) ^ 2 + (q₂ 1 - q₁ 1) ^ 2 := by
        rw [← c4_dist_sq_eq q₂ p₁, ← c4_dist_sq_eq q₂ q₁, heq2]
      have hzero : 2 * ((q₁ 0 - p₁ 0) * (q₂ 0 - p₂ 0) + (q₁ 1 - p₁ 1) * (q₂ 1 - p₂ 1)) = 0 := by
        linear_combination hs2 - hs1
      exact hdot_ne (by linarith)
    have hcone := c5_aligned_pair_cone_bound hA hp₁ hq₁ hq₂ hdisj.2.2.1 hdisj.2.2.2 hneq2 hu hδ hpar₁ hperp₁
    have h1 : -(2 * q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (2 * q₂ 1 - p₁ 1 - q₁ 1) * u₀ =
        (-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀) +
          (-(q₂ 0 - p₂ 0) * u₁ + (q₂ 1 - p₂ 1) * u₀) := by ring
    have h2 : (2 * q₂ 0 - p₁ 0 - q₁ 0) * u₀ + (2 * q₂ 1 - p₁ 1 - q₁ 1) * u₁ =
        ((p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₀ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₁) +
          ((q₂ 0 - p₂ 0) * u₀ + (q₂ 1 - p₂ 1) * u₁) := by ring
    rw [h1, h2] at hcone
    exact c5_abs_lipschitz_shift hδ hpar₂ hperp₂ hcone

lemma c5_two_aligned_pairs_slab_trap
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : Erdos100.DistancesSeparated A)
    {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
    (hdisj : p₂ ≠ p₁ ∧ p₂ ≠ q₁ ∧ q₂ ≠ p₁ ∧ q₂ ≠ q₁)
    (huniq : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist x p₁ = dist x q₁ → dist x p₂ = dist x q₂ →
      dist y p₁ = dist y q₁ → dist y p₂ = dist y q₂ → x = y)
    {u₀ u₁ δ W : ℝ} (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (hδ : 0 ≤ δ) (hW : 0 ≤ W)
    (hpar₁ : |(q₁ 0 - p₁ 0) * u₀ + (q₁ 1 - p₁ 1) * u₁| ≤ δ)
    (hperp₁ : |-(q₁ 0 - p₁ 0) * u₁ + (q₁ 1 - p₁ 1) * u₀| ≤ 1 / 2)
    (hpar₂ : |(q₂ 0 - p₂ 0) * u₀ + (q₂ 1 - p₂ 1) * u₁| ≤ δ)
    (hperp₂ : |-(q₂ 0 - p₂ 0) * u₁ + (q₂ 1 - p₂ 1) * u₀| ≤ 1 / 2)
    (hmid : |(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₀ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₁| ≤ 2 * W) :
    (A.filter (fun x =>
      |(2 * x 0 - p₁ 0 - q₁ 0) * u₀ + (2 * x 1 - p₁ 1 - q₁ 1) * u₁| ≤ 2 * W ∧
      12 * δ * W + 2 * δ ^ 2 + 1 <
        |-(2 * x 0 - p₁ 0 - q₁ 0) * u₁ + (2 * x 1 - p₁ 1 - q₁ 1) * u₀|)).card ≤ 1 := by
  have hMperp :
      |-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀| ≤
        4 * δ * W + 2 * δ ^ 2 + 1 / 2 := by
    have hlip := c5_aligned_pair_midpoint_lipschitz hA hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hdisj
      hu hδ hpar₁ hperp₁ hpar₂ hperp₂
    have hmul : 2 * δ * |(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₀ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₁| ≤
        2 * δ * (2 * W) := mul_le_mul_of_nonneg_left hmid (by linarith)
    linarith
  have hδW : 0 ≤ δ * W := mul_nonneg hδ hW
  have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hbis : ∀ x ∈ A,
      |(2 * x 0 - p₁ 0 - q₁ 0) * u₀ + (2 * x 1 - p₁ 1 - q₁ 1) * u₁| ≤ 2 * W →
      12 * δ * W + 2 * δ ^ 2 + 1 <
        |-(2 * x 0 - p₁ 0 - q₁ 0) * u₁ + (2 * x 1 - p₁ 1 - q₁ 1) * u₀| →
      dist x p₁ = dist x q₁ ∧ dist x p₂ = dist x q₂ := by
    intro x hx hxpar hxperp
    have hxp₁ : x ≠ p₁ := by
      intro heq
      rw [heq] at hxperp
      have h1 : -(2 * p₁ 0 - p₁ 0 - q₁ 0) * u₁ + (2 * p₁ 1 - p₁ 1 - q₁ 1) * u₀ =
          -(-(q₁ 0 - p₁ 0) * u₁ + (q₁ 1 - p₁ 1) * u₀) := by ring
      rw [h1, abs_neg] at hxperp
      linarith
    have hxq₁ : x ≠ q₁ := by
      intro heq
      rw [heq] at hxperp
      have h1 : -(2 * q₁ 0 - p₁ 0 - q₁ 0) * u₁ + (2 * q₁ 1 - p₁ 1 - q₁ 1) * u₀ =
          -(q₁ 0 - p₁ 0) * u₁ + (q₁ 1 - p₁ 1) * u₀ := by ring
      rw [h1] at hxperp
      linarith
    have hxp₂ : x ≠ p₂ := by
      intro heq
      rw [heq] at hxperp
      have h1 : -(2 * p₂ 0 - p₁ 0 - q₁ 0) * u₁ + (2 * p₂ 1 - p₁ 1 - q₁ 1) * u₀ =
          (-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀) -
            (-(q₂ 0 - p₂ 0) * u₁ + (q₂ 1 - p₂ 1) * u₀) := by ring
      rw [h1] at hxperp
      have htri := abs_sub
        (-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀)
        (-(q₂ 0 - p₂ 0) * u₁ + (q₂ 1 - p₂ 1) * u₀)
      linarith
    have hxq₂ : x ≠ q₂ := by
      intro heq
      rw [heq] at hxperp
      have h1 : -(2 * q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (2 * q₂ 1 - p₁ 1 - q₁ 1) * u₀ =
          (-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀) +
            (-(q₂ 0 - p₂ 0) * u₁ + (q₂ 1 - p₂ 1) * u₀) := by ring
      rw [h1] at hxperp
      have htri := abs_add_le
        (-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀)
        (-(q₂ 0 - p₂ 0) * u₁ + (q₂ 1 - p₂ 1) * u₀)
      linarith
    have hbis1 : dist x p₁ = dist x q₁ := by
      by_contra hneq
      have hc := c5_aligned_pair_cone_bound hA hp₁ hq₁ hx hxp₁ hxq₁ hneq hu hδ hpar₁ hperp₁
      have hm : 2 * δ * |(2 * x 0 - p₁ 0 - q₁ 0) * u₀ + (2 * x 1 - p₁ 1 - q₁ 1) * u₁| ≤
          2 * δ * (2 * W) := mul_le_mul_of_nonneg_left hxpar (by linarith)
      linarith
    have hbis2 : dist x p₂ = dist x q₂ := by
      by_contra hneq
      have hc := c5_aligned_pair_cone_bound hA hp₂ hq₂ hx hxp₂ hxq₂ hneq hu hδ hpar₂ hperp₂
      have h2par : (2 * x 0 - p₂ 0 - q₂ 0) * u₀ + (2 * x 1 - p₂ 1 - q₂ 1) * u₁ =
          ((2 * x 0 - p₁ 0 - q₁ 0) * u₀ + (2 * x 1 - p₁ 1 - q₁ 1) * u₁) -
            ((p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₀ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₁) := by ring
      have h2perp : -(2 * x 0 - p₁ 0 - q₁ 0) * u₁ + (2 * x 1 - p₁ 1 - q₁ 1) * u₀ =
          (-(2 * x 0 - p₂ 0 - q₂ 0) * u₁ + (2 * x 1 - p₂ 1 - q₂ 1) * u₀) +
            (-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀) := by ring
      have hW2par : |(2 * x 0 - p₂ 0 - q₂ 0) * u₀ + (2 * x 1 - p₂ 1 - q₂ 1) * u₁| ≤ 4 * W := by
        rw [h2par]
        have htri := abs_sub
          ((2 * x 0 - p₁ 0 - q₁ 0) * u₀ + (2 * x 1 - p₁ 1 - q₁ 1) * u₁)
          ((p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₀ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₁)
        linarith
      have hW2perp : |-(2 * x 0 - p₁ 0 - q₁ 0) * u₁ + (2 * x 1 - p₁ 1 - q₁ 1) * u₀| ≤
          |-(2 * x 0 - p₂ 0 - q₂ 0) * u₁ + (2 * x 1 - p₂ 1 - q₂ 1) * u₀| +
            |-(p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0) * u₁ + (p₂ 1 + q₂ 1 - p₁ 1 - q₁ 1) * u₀| := by
        rw [h2perp]
        exact abs_add_le _ _
      have hm : 2 * δ * |(2 * x 0 - p₂ 0 - q₂ 0) * u₀ + (2 * x 1 - p₂ 1 - q₂ 1) * u₁| ≤
          2 * δ * (4 * W) := mul_le_mul_of_nonneg_left hW2par (by linarith)
      linarith
    exact ⟨hbis1, hbis2⟩
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  have hxb := hbis x hx.1 hx.2.1 hx.2.2
  have hyb := hbis y hy.1 hy.2.1 hy.2.2
  exact huniq x y hxb.1 hxb.2 hyb.1 hyb.2

lemma c5_toy_shifted_columns_height_bound
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : Erdos100.DistancesSeparated A)
    {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
    (hdisj : p₂ ≠ p₁ ∧ p₂ ≠ q₁ ∧ q₂ ≠ p₁ ∧ q₂ ≠ q₁)
    (hcross : (q₁ 0 - p₁ 0) * (q₂ 1 - p₂ 1) - (q₁ 1 - p₁ 1) * (q₂ 0 - p₂ 0) ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hpar₁ : |q₁ 0 - p₁ 0| ≤ δ) (hperp₁ : |q₁ 1 - p₁ 1| ≤ 1 / 2)
    (hpar₂ : |q₂ 0 - p₂ 0| ≤ δ) (hperp₂ : |q₂ 1 - p₂ 1| ≤ 1 / 2)
    (hmid : |p₂ 0 + q₂ 0 - p₁ 0 - q₁ 0| ≤ 2 * δ) :
    (A.filter (fun x =>
      |2 * x 0 - p₁ 0 - q₁ 0| ≤ 2 * δ ∧
      14 * δ ^ 2 + 1 < |2 * x 1 - p₁ 1 - q₁ 1|)).card ≤ 1 := by
  have h := c5_two_aligned_pairs_slab_trap hA hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hdisj
    (fun x y hx1 hx2 hy1 hy2 => c3_bisectors_inter_unique hcross hx1 hx2 hy1 hy2)
    (u₀ := 1) (u₁ := 0) (δ := δ) (W := δ) (by norm_num) hδ hδ
    (by simpa only [mul_one, mul_zero, add_zero] using hpar₁)
    (by simpa only [mul_one, mul_zero, zero_add] using hperp₁)
    (by simpa only [mul_one, mul_zero, add_zero] using hpar₂)
    (by simpa only [mul_one, mul_zero, zero_add] using hperp₂)
    (by simpa only [mul_one, mul_zero, add_zero] using hmid)
  have hfilt :
      A.filter (fun x =>
        |2 * x 0 - p₁ 0 - q₁ 0| ≤ 2 * δ ∧ 14 * δ ^ 2 + 1 < |2 * x 1 - p₁ 1 - q₁ 1|) =
      A.filter (fun x =>
        |(2 * x 0 - p₁ 0 - q₁ 0) * 1 + (2 * x 1 - p₁ 1 - q₁ 1) * 0| ≤ 2 * δ ∧
        12 * δ * δ + 2 * δ ^ 2 + 1 <
          |-(2 * x 0 - p₁ 0 - q₁ 0) * 0 + (2 * x 1 - p₁ 1 - q₁ 1) * 1|) := by
    refine Finset.filter_congr ?_
    intro x _
    have h1 : (2 * x 0 - p₁ 0 - q₁ 0) * 1 + (2 * x 1 - p₁ 1 - q₁ 1) * 0 =
        2 * x 0 - p₁ 0 - q₁ 0 := by ring
    have h2 : -(2 * x 0 - p₁ 0 - q₁ 0) * 0 + (2 * x 1 - p₁ 1 - q₁ 1) * 1 =
        2 * x 1 - p₁ 1 - q₁ 1 := by ring
    have h3 : 12 * δ * δ + 2 * δ ^ 2 + 1 = 14 * δ ^ 2 + 1 := by ring
    rw [h1, h2, h3]
  rw [hfilt]
  exact h

lemma c5_exists_slope_bucket_interval {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| ≤ 1) :
    ∃ j : Fin (2 * m),
      |r - (((2 * (j : ℕ) + 1 : ℝ) / (2 * (m : ℝ))) - 1)| ≤ 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have ⟨hr1, hr2⟩ := abs_le.mp hr
  set t : ℝ := (r + 1) * (m : ℝ)
  have ht0 : 0 ≤ t := mul_nonneg (by linarith) (le_of_lt hm_pos)
  have ht2m : t ≤ (2 * m : ℕ) := by
    have : (r + 1) * (m : ℝ) ≤ 2 * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hm_pos)
    push_cast
    linarith
  by_cases hlt : t < (2 * m : ℕ)
  · set k : ℕ := Nat.floor t
    have hk_lt : k < 2 * m := (Nat.floor_lt ht0).mpr hlt
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
    have hlt_k1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    rw [abs_le]
    have hdiff : r - (((2 * (k : ℝ) + 1) / (2 * (m : ℝ))) - 1) =
        (t - ((k : ℝ) + 1 / 2)) / (m : ℝ) := by
      dsimp only [t]
      field_simp [ne_of_gt hm_pos]
      ring
    rw [hdiff]
    constructor
    · rw [le_div_iff₀ hm_pos]
      have h1 : -(1 / (2 * (m : ℝ))) * (m : ℝ) = -(1 / 2 : ℝ) := by
        field_simp [ne_of_gt hm_pos]
      linarith
    · rw [div_le_iff₀ hm_pos]
      have h1 : (1 / (2 * (m : ℝ))) * (m : ℝ) = (1 / 2 : ℝ) := by
        field_simp [ne_of_gt hm_pos]
      linarith
  · have hteq : t = (2 * m : ℕ) := le_antisymm ht2m (not_lt.mp hlt)
    have hreq : r = 1 := by
      have : (r + 1) * (m : ℝ) = 2 * (m : ℝ) := by
        dsimp only [t] at hteq
        push_cast at hteq
        exact hteq
      nlinarith
    have hk_lt : 2 * m - 1 < 2 * m := Nat.sub_lt (by omega) Nat.zero_lt_one
    refine ⟨⟨2 * m - 1, hk_lt⟩, ?_⟩
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast
      ring
    have hdiff : r - (((2 * ((2 * m - 1 : ℕ) : ℝ) + 1) / (2 * (m : ℝ))) - 1) =
        1 / (2 * (m : ℝ)) := by
      rw [hreq, hcast]
      field_simp [ne_of_gt hm_pos]
      ring
    rw [hdiff, abs_of_nonneg (by positivity)]

noncomputable def c5_bucket_slope (m : ℕ) (j : Fin (2 * m)) : ℝ :=
  ((2 * (j : ℕ) + 1 : ℝ) / (2 * (m : ℝ))) - 1

noncomputable def c5_bucket_u0 (m : ℕ) (idx : Bool × Fin (2 * m)) : ℝ :=
  let s := c5_bucket_slope m idx.2
  if idx.1 then s / Real.sqrt (1 + s ^ 2) else 1 / Real.sqrt (1 + s ^ 2)

noncomputable def c5_bucket_u1 (m : ℕ) (idx : Bool × Fin (2 * m)) : ℝ :=
  let s := c5_bucket_slope m idx.2
  if idx.1 then 1 / Real.sqrt (1 + s ^ 2) else s / Real.sqrt (1 + s ^ 2)

lemma c5_bucket_unit_norm (m : ℕ) (idx : Bool × Fin (2 * m)) :
    c5_bucket_u0 m idx ^ 2 + c5_bucket_u1 m idx ^ 2 = 1 := by
  dsimp only [c5_bucket_u0, c5_bucket_u1]
  set s : ℝ := c5_bucket_slope m idx.2
  have hpos : (0 : ℝ) < 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  cases idx.1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [div_pow, div_pow, one_pow, hsq, ← add_div, div_self (ne_of_gt hpos)]
  · rw [div_pow, div_pow, one_pow, hsq, ← add_div, add_comm, div_self (ne_of_gt hpos)]
