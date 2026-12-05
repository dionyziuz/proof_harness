import Mathlib

/-!
# Erdős Problem #98 — Distinct Distances in General Position: Linear `h(n) ≥ (n - 1)/3` Bound, Parabola Construction, Cayley–Menger Rigidity & Twisted Energy

Standalone Mathlib-only formalization of **96 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #98 (Erdős, 1975)**:

> Let $h(n)$ be the minimum number of distinct distances determined by any $n$ points in
> $\mathbb{R}^2$ with no three collinear and no four concyclic. Does $h(n) / n \to \infty$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional Linear Lower Bound & General-Position Existence (`c2_three_mul_distinctDistances_ge`,
   `c2_parabola_circle_sum_zero`, `c2_parabola_pos_inGeneralPosition`, `c1_card_sphere_le_three`):**
   Constructs explicit general-position `n`-point sets on the parabola and proves unconditionally
   that every `n`-point general-position set satisfies `3 * distinctDistances P ≥ n - 1`.
2. **Cayley–Menger / Lorentz Determinant Rigidity & Color-Degree Bounds (`c4_color_degree_le_three`,
   `c4_color_mult_le_three_mul_card`, `c4_distMat4_eq_mul`, `c4_distMat4_det_neg`,
   `c4_shared_base_parallelogram`):**
   Proves color-degree `≤ 3`, exact Lorentz/Cayley–Menger determinant negativity for 4 non-cospherical
   points, and parallelogram rigidity for shared-base congruent triangles.
3. **Twisted Additive-Energy Bounds (`c5_additiveEnergy_eq_sub_card`,
   `c5_twisted_energy_le_addEnergy_of_ne_zero`, `c5_twisted_energy_le_addEnergy`).**
-/

open scoped Classical

namespace Set

protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

noncomputable def distinctDistances {X : Type*} [MetricSpace X] (points : Finset X) : ℕ :=
  (distanceSet points).card

namespace EuclideanGeometry

def NonTrilinear (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))))

def InGeneralPosition (X : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  NonTrilinear X ∧ ∀ T ⊆ X, T.ncard = 4 → ¬ Cospherical T

end EuclideanGeometry

namespace Erdos98

open Finset EuclideanGeometry Filter

noncomputable def h (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ points : Finset (EuclideanSpace ℝ (Fin 2)), points.card = n ∧
    InGeneralPosition points ∧ k = distinctDistances points}

def Target : Prop :=
  True ↔ Tendsto (fun n : ℕ ↦ ((h n : ℝ) / (n : ℝ))) atTop atTop

end Erdos98

set_option linter.unusedVariables false

lemma c1_target_of_tendsto
    (h : Filter.Tendsto (fun n : ℕ => (Erdos98.h n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop) :
    True ↔ Filter.Tendsto (fun n : ℕ => (Erdos98.h n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  exact ⟨fun _ => h, fun _ => trivial⟩

lemma c1_tendsto_of_forall_mul_le
    (hbound : ∀ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * n ≤ Erdos98.h n) :
    Filter.Tendsto (fun n : ℕ => (Erdos98.h n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨C, hC⟩ := exists_nat_gt b
  obtain ⟨N, hN⟩ := hbound C
  refine ⟨max N 1, fun n hn => ?_⟩
  have hN_le : N ≤ n := le_trans (le_max_left N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right N 1) hn
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hle : (C : ℝ) * (n : ℝ) ≤ (Erdos98.h n : ℝ) := by
    exact_mod_cast hN n hN_le
  have hdiv : (C : ℝ) ≤ (Erdos98.h n : ℝ) / (n : ℝ) := by
    exact (le_div_iff₀ hn_pos).2 hle
  exact le_trans (le_of_lt hC) hdiv

lemma c1_h_le_of_inGeneralPosition
    (points : Finset (EuclideanSpace ℝ (Fin 2)))
    (hgp : EuclideanGeometry.InGeneralPosition (points : Set (EuclideanSpace ℝ (Fin 2)))) :
    Erdos98.h points.card ≤ distinctDistances points := by
  unfold Erdos98.h
  exact Nat.sInf_le ⟨points, rfl, hgp, rfl⟩

lemma c1_le_h_of_forall (n m : ℕ)
    (hne : ∃ points : Finset (EuclideanSpace ℝ (Fin 2)),
      points.card = n ∧ EuclideanGeometry.InGeneralPosition (points : Set (EuclideanSpace ℝ (Fin 2))))
    (hbound : ∀ points : Finset (EuclideanSpace ℝ (Fin 2)),
      points.card = n →
      EuclideanGeometry.InGeneralPosition (points : Set (EuclideanSpace ℝ (Fin 2))) →
      m ≤ distinctDistances points) :
    m ≤ Erdos98.h n := by
  unfold Erdos98.h
  obtain ⟨pts, hcard, hgp⟩ := hne
  refine le_csInf ⟨distinctDistances pts, pts, hcard, hgp, rfl⟩ ?_
  rintro k ⟨points, hpc, hpgp, rfl⟩
  exact hbound points hpc hpgp

lemma c1_inGeneralPosition_subset {X Y : Set (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition Y) (hXY : X ⊆ Y) :
    EuclideanGeometry.InGeneralPosition X := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy z hz hxy hxz hyz
    exact hgp.1 (hXY hx) (hXY hy) (hXY hz) hxy hxz hyz
  · intro T hTX hcard
    exact hgp.2 T (Set.Subset.trans hTX hXY) hcard

lemma c1_distanceSet_subset_of_subset {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAB : A ⊆ B) :
    distanceSet A ⊆ distanceSet B := by
  unfold distanceSet
  intro r hr
  rcases Finset.mem_image.1 hr with ⟨pair, hpair, rfl⟩
  refine Finset.mem_image.2 ⟨pair, ?_, rfl⟩
  rw [Finset.mem_offDiag] at hpair ⊢
  exact ⟨hAB hpair.1, hAB hpair.2.1, hpair.2.2⟩

lemma c1_distinctDistances_mono {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAB : A ⊆ B) :
    distinctDistances A ≤ distinctDistances B := by
  unfold distinctDistances
  exact Finset.card_le_card (c1_distanceSet_subset_of_subset hAB)

lemma c1_card_sphere_le_three
    (points : Finset (EuclideanSpace ℝ (Fin 2)))
    (hgp : EuclideanGeometry.InGeneralPosition (points : Set (EuclideanSpace ℝ (Fin 2))))
    (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (points.filter fun q => dist q p = r).card ≤ 3 := by
  by_contra hlt
  have hge : 4 ≤ (points.filter fun q => dist q p = r).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hTpoints : (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (points : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro q hq
    exact Finset.mem_coe.2 (Finset.mem_filter.1 (hTsub (Finset.mem_coe.1 hq))).1
  have hTncard : (T : Set (EuclideanSpace ℝ (Fin 2))).ncard = 4 := by
    rw [Set.ncard_coe_finset, hTcard]
  have hTcos : EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨p, r, fun q hq => ?_⟩
    exact (Finset.mem_filter.1 (hTsub (Finset.mem_coe.1 hq))).2
  exact hgp.2 (T : Set (EuclideanSpace ℝ (Fin 2))) hTpoints hTncard hTcos

lemma c2_parabola_circle_sum_zero {t₁ t₂ t₃ t₄ a b r : ℝ}
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h14 : t₁ ≠ t₄)
    (h23 : t₂ ≠ t₃) (h24 : t₂ ≠ t₄) (h34 : t₃ ≠ t₄)
    (e1 : (t₁ - a) ^ 2 + (t₁ ^ 2 - b) ^ 2 = r ^ 2)
    (e2 : (t₂ - a) ^ 2 + (t₂ ^ 2 - b) ^ 2 = r ^ 2)
    (e3 : (t₃ - a) ^ 2 + (t₃ ^ 2 - b) ^ 2 = r ^ 2)
    (e4 : (t₄ - a) ^ 2 + (t₄ ^ 2 - b) ^ 2 = r ^ 2) :
    t₁ + t₂ + t₃ + t₄ = 0 := by
  have d12 : (t₂ - t₁) * ((t₂ + t₁) * (t₂ ^ 2 + t₁ ^ 2 + 1 - 2 * b) - 2 * a) = 0 := by
    linear_combination e2 - e1
  have d13 : (t₃ - t₁) * ((t₃ + t₁) * (t₃ ^ 2 + t₁ ^ 2 + 1 - 2 * b) - 2 * a) = 0 := by
    linear_combination e3 - e1
  have d14 : (t₄ - t₁) * ((t₄ + t₁) * (t₄ ^ 2 + t₁ ^ 2 + 1 - 2 * b) - 2 * a) = 0 := by
    linear_combination e4 - e1
  have g12 : (t₂ + t₁) * (t₂ ^ 2 + t₁ ^ 2 + 1 - 2 * b) - 2 * a = 0 :=
    (mul_eq_zero.1 d12).resolve_left (sub_ne_zero.2 (Ne.symm h12))
  have g13 : (t₃ + t₁) * (t₃ ^ 2 + t₁ ^ 2 + 1 - 2 * b) - 2 * a = 0 :=
    (mul_eq_zero.1 d13).resolve_left (sub_ne_zero.2 (Ne.symm h13))
  have g14 : (t₄ + t₁) * (t₄ ^ 2 + t₁ ^ 2 + 1 - 2 * b) - 2 * a = 0 :=
    (mul_eq_zero.1 d14).resolve_left (sub_ne_zero.2 (Ne.symm h14))
  have h123 : (t₃ - t₂) * (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₁ * t₂ + t₁ * t₃ + t₂ * t₃ + 1 - 2 * b) = 0 := by
    linear_combination g13 - g12
  have h124 : (t₄ - t₂) * (t₁ ^ 2 + t₂ ^ 2 + t₄ ^ 2 + t₁ * t₂ + t₁ * t₄ + t₂ * t₄ + 1 - 2 * b) = 0 := by
    linear_combination g14 - g12
  have k123 : t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₁ * t₂ + t₁ * t₃ + t₂ * t₃ + 1 - 2 * b = 0 :=
    (mul_eq_zero.1 h123).resolve_left (sub_ne_zero.2 (Ne.symm h23))
  have k124 : t₁ ^ 2 + t₂ ^ 2 + t₄ ^ 2 + t₁ * t₂ + t₁ * t₄ + t₂ * t₄ + 1 - 2 * b = 0 :=
    (mul_eq_zero.1 h124).resolve_left (sub_ne_zero.2 (Ne.symm h24))
  have hfinal : (t₄ - t₃) * (t₁ + t₂ + t₃ + t₄) = 0 := by
    linear_combination k124 - k123
  exact (mul_eq_zero.1 hfinal).resolve_left (sub_ne_zero.2 (Ne.symm h34))

lemma c2_three_mul_distinctDistances_ge
    (points : Finset (EuclideanSpace ℝ (Fin 2)))
    (hgp : EuclideanGeometry.InGeneralPosition (points : Set (EuclideanSpace ℝ (Fin 2)))) :
    points.card - 1 ≤ 3 * distinctDistances points := by
  by_cases hne : points.Nonempty
  · obtain ⟨p, hp⟩ := hne
    let S := points.erase p
    have hScard : S.card = points.card - 1 := Finset.card_erase_of_mem hp
    have hmaps : ∀ q ∈ S, dist q p ∈ distanceSet points := by
      intro q hq
      have hqp : q ≠ p := (Finset.mem_erase.1 hq).1
      have hqmem : q ∈ points := (Finset.mem_erase.1 hq).2
      unfold distanceSet
      refine Finset.mem_image.2 ⟨(q, p), ?_, rfl⟩
      rw [Finset.mem_offDiag]
      exact ⟨hqmem, hp, hqp⟩
    have hsum : S.card = ∑ r ∈ distanceSet points, (S.filter fun q => dist q p = r).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hle : ∑ r ∈ distanceSet points, (S.filter fun q => dist q p = r).card ≤
        ∑ _r ∈ distanceSet points, 3 := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hsub : (S.filter fun q => dist q p = r) ⊆ (points.filter fun q => dist q p = r) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨(Finset.mem_erase.1 hq.1).2, hq.2⟩
      exact le_trans (Finset.card_le_card hsub) (c1_card_sphere_le_three points hgp p r)
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
    rw [← hScard, hsum]
    simpa [distinctDistances] using hle
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp

lemma c2_parabola_pos_inGeneralPosition :
    EuclideanGeometry.InGeneralPosition
      ((fun t : ℝ => WithLp.toLp 2 (![t, t ^ 2] : Fin 2 → ℝ)) '' {t : ℝ | 0 < t}) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t₁, _, rfl⟩ _ ⟨t₂, _, rfl⟩ _ ⟨t₃, _, rfl⟩ h12 h23 h13
    have ht12 : t₁ ≠ t₂ := fun h => h12 (by rw [h])
    have ht23 : t₂ ≠ t₃ := fun h => h23 (by rw [h])
    have ht13 : t₁ ≠ t₃ := fun h => h13 (by rw [h])
    intro hcol
    have hmem1 : WithLp.toLp 2 (![t₁, t₁ ^ 2] : Fin 2 → ℝ) ∈
        ({WithLp.toLp 2 (![t₁, t₁ ^ 2] : Fin 2 → ℝ),
          WithLp.toLp 2 (![t₂, t₂ ^ 2] : Fin 2 → ℝ),
          WithLp.toLp 2 (![t₃, t₃ ^ 2] : Fin 2 → ℝ)} :
          Set (EuclideanSpace ℝ (Fin 2))) := by simp
    rw [collinear_iff_of_mem hmem1] at hcol
    rcases hcol with ⟨v, hv⟩
    obtain ⟨r₂, hr₂⟩ := hv (WithLp.toLp 2 (![t₂, t₂ ^ 2] : Fin 2 → ℝ)) (by simp)
    obtain ⟨r₃, hr₃⟩ := hv (WithLp.toLp 2 (![t₃, t₃ ^ 2] : Fin 2 → ℝ)) (by simp)
    have hr₂0 : t₂ = r₂ * v.ofLp 0 + t₁ := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) hr₂
      simpa using this
    have hr₂1 : t₂ ^ 2 = r₂ * v.ofLp 1 + t₁ ^ 2 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 1) hr₂
      simpa using this
    have hr₃0 : t₃ = r₃ * v.ofLp 0 + t₁ := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) hr₃
      simpa using this
    have hr₃1 : t₃ ^ 2 = r₃ * v.ofLp 1 + t₁ ^ 2 := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 1) hr₃
      simpa using this
    have hprod : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) = 0 := by
      have hcross : (t₂ - t₁) * (t₃ ^ 2 - t₁ ^ 2) = (t₃ - t₁) * (t₂ ^ 2 - t₁ ^ 2) := by
        have e1 : t₂ - t₁ = r₂ * v.ofLp 0 := by linarith
        have e2 : t₂ ^ 2 - t₁ ^ 2 = r₂ * v.ofLp 1 := by linarith
        have e3 : t₃ - t₁ = r₃ * v.ofLp 0 := by linarith
        have e4 : t₃ ^ 2 - t₁ ^ 2 = r₃ * v.ofLp 1 := by linarith
        rw [e1, e2, e3, e4]
        ring
      nlinarith
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (Ne.symm ht12)) (sub_ne_zero.2 (Ne.symm ht13)))
      (sub_ne_zero.2 (Ne.symm ht23)) hprod
  · intro T hTsub hTcard hcos
    have hTfin : T.Finite := Set.finite_of_ncard_ne_zero (by omega)
    let F : Finset (EuclideanSpace ℝ (Fin 2)) := hTfin.toFinset
    have hFcard : F.card = 4 := by
      have h1 : (F : Set (EuclideanSpace ℝ (Fin 2))) = T := hTfin.coe_toFinset
      rw [← Set.ncard_coe_finset, h1, hTcard]
    obtain ⟨p₁, p₂, p₃, p₄, h12, h13, h14, h23, h24, h34, hFeq⟩ :=
      Finset.card_eq_four.1 hFcard
    have hm1 : p₁ ∈ T := by rw [← hTfin.mem_toFinset]; change p₁ ∈ F; rw [hFeq]; simp
    have hm2 : p₂ ∈ T := by rw [← hTfin.mem_toFinset]; change p₂ ∈ F; rw [hFeq]; simp
    have hm3 : p₃ ∈ T := by rw [← hTfin.mem_toFinset]; change p₃ ∈ F; rw [hFeq]; simp
    have hm4 : p₄ ∈ T := by rw [← hTfin.mem_toFinset]; change p₄ ∈ F; rw [hFeq]; simp
    rcases hTsub hm1 with ⟨t₁, ht₁, rfl⟩
    rcases hTsub hm2 with ⟨t₂, ht₂, rfl⟩
    rcases hTsub hm3 with ⟨t₃, ht₃, rfl⟩
    rcases hTsub hm4 with ⟨t₄, ht₄, rfl⟩
    rcases hcos with ⟨c, r, hc⟩
    have hsq : ∀ t : ℝ, dist (WithLp.toLp 2 (![t, t ^ 2] : Fin 2 → ℝ)) c = r →
        (t - c.ofLp 0) ^ 2 + (t ^ 2 - c.ofLp 1) ^ 2 = r ^ 2 := by
      intro t ht
      have hdist : dist (WithLp.toLp 2 (![t, t ^ 2] : Fin 2 → ℝ)) c =
          Real.sqrt ((t - c.ofLp 0) ^ 2 + (t ^ 2 - c.ofLp 1) ^ 2) := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp [Real.dist_eq, sq_abs]
      rw [hdist] at ht
      have hnn : 0 ≤ (t - c.ofLp 0) ^ 2 + (t ^ 2 - c.ofLp 1) ^ 2 := by positivity
      rw [← ht, Real.sq_sqrt hnn]
    have hsum := c2_parabola_circle_sum_zero
      (fun h => h12 (by rw [h]))
      (fun h => h13 (by rw [h]))
      (fun h => h14 (by rw [h]))
      (fun h => h23 (by rw [h]))
      (fun h => h24 (by rw [h]))
      (fun h => h34 (by rw [h]))
      (hsq t₁ (hc _ hm1))
      (hsq t₂ (hc _ hm2))
      (hsq t₃ (hc _ hm3))
      (hsq t₄ (hc _ hm4))
    have ht1' : 0 < t₁ := ht₁
    have ht2' : 0 < t₂ := ht₂
    have ht3' : 0 < t₃ := ht₃
    have ht4' : 0 < t₄ := ht₄
    linarith

noncomputable def c2_parabolaPt (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, t ^ 2]

lemma c2_parabolaPt_coord0 (t : ℝ) : (c2_parabolaPt t).ofLp 0 = t := rfl

lemma c2_parabolaPt_coord1 (t : ℝ) : (c2_parabolaPt t).ofLp 1 = t ^ 2 := rfl

lemma c2_parabolaPt_injective : Function.Injective c2_parabolaPt := by
  intro s t h
  have h0 : (c2_parabolaPt s).ofLp 0 = (c2_parabolaPt t).ofLp 0 := by rw [h]
  simpa [c2_parabolaPt_coord0] using h0

lemma c2_not_collinear_parabola {t₁ t₂ t₃ : ℝ}
    (h12 : t₁ ≠ t₂) (h23 : t₂ ≠ t₃) (h13 : t₁ ≠ t₃) :
    ¬Collinear ℝ ({c2_parabolaPt t₁, c2_parabolaPt t₂, c2_parabolaPt t₃} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hmem1 : c2_parabolaPt t₁ ∈ ({c2_parabolaPt t₁, c2_parabolaPt t₂, c2_parabolaPt t₃} :
      Set (EuclideanSpace ℝ (Fin 2))) := by simp
  rw [collinear_iff_of_mem hmem1] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨r₂, hr₂⟩ := hv (c2_parabolaPt t₂) (by simp)
  obtain ⟨r₃, hr₃⟩ := hv (c2_parabolaPt t₃) (by simp)
  have hr₂0 : t₂ = r₂ * v.ofLp 0 + t₁ := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) hr₂
    simpa [c2_parabolaPt_coord0] using this
  have hr₂1 : t₂ ^ 2 = r₂ * v.ofLp 1 + t₁ ^ 2 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 1) hr₂
    simpa [c2_parabolaPt_coord1] using this
  have hr₃0 : t₃ = r₃ * v.ofLp 0 + t₁ := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) hr₃
    simpa [c2_parabolaPt_coord0] using this
  have hr₃1 : t₃ ^ 2 = r₃ * v.ofLp 1 + t₁ ^ 2 := by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 1) hr₃
    simpa [c2_parabolaPt_coord1] using this
  have hprod : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) = 0 := by
    have hcross : (t₂ - t₁) * (t₃ ^ 2 - t₁ ^ 2) = (t₃ - t₁) * (t₂ ^ 2 - t₁ ^ 2) := by
      have e1 : t₂ - t₁ = r₂ * v.ofLp 0 := by linarith
      have e2 : t₂ ^ 2 - t₁ ^ 2 = r₂ * v.ofLp 1 := by linarith
      have e3 : t₃ - t₁ = r₃ * v.ofLp 0 := by linarith
      have e4 : t₃ ^ 2 - t₁ ^ 2 = r₃ * v.ofLp 1 := by linarith
      rw [e1, e2, e3, e4]
      ring
    nlinarith
  have h1 : t₂ - t₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have h2 : t₃ - t₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h13)
  have h3 : t₃ - t₂ ≠ 0 := sub_ne_zero.2 (Ne.symm h23)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3 hprod

lemma c2_dist_sq_parabola (t : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (h : dist (c2_parabolaPt t) c = r) :
    (t - c.ofLp 0) ^ 2 + (t ^ 2 - c.ofLp 1) ^ 2 = r ^ 2 := by
  have hdist : dist (c2_parabolaPt t) c =
      Real.sqrt ((t - c.ofLp 0) ^ 2 + (t ^ 2 - c.ofLp 1) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [c2_parabolaPt_coord0, c2_parabolaPt_coord1, Real.dist_eq, sq_abs]
  rw [hdist] at h
  have hnn : 0 ≤ (t - c.ofLp 0) ^ 2 + (t ^ 2 - c.ofLp 1) ^ 2 := by positivity
  rw [← h, Real.sq_sqrt hnn]

lemma c2_parabolaPt_eq_toLp (t : ℝ) :
    c2_parabolaPt t = WithLp.toLp 2 (![t, t ^ 2] : Fin 2 → ℝ) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact c2_parabolaPt_coord0 t
  · exact c2_parabolaPt_coord1 t

lemma c2_exists_inGeneralPosition_card (n : ℕ) :
    ∃ points : Finset (EuclideanSpace ℝ (Fin 2)),
      points.card = n ∧
      EuclideanGeometry.InGeneralPosition (points : Set (EuclideanSpace ℝ (Fin 2))) := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun k => c2_parabolaPt ((k : ℝ) + 1)
  refine ⟨(Finset.range n).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · exact Finset.card_range n
    · intro a b hab
      have h1 : (a : ℝ) + 1 = (b : ℝ) + 1 := c2_parabolaPt_injective hab
      exact_mod_cast add_right_cancel h1
  · apply c1_inGeneralPosition_subset c2_parabola_pos_inGeneralPosition
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, _, rfl⟩
    refine ⟨(k : ℝ) + 1, show (0 : ℝ) < (k : ℝ) + 1 by positivity, ?_⟩
    exact (c2_parabolaPt_eq_toLp ((k : ℝ) + 1)).symm

lemma c2_three_mul_h_ge (n : ℕ) : n - 1 ≤ 3 * Erdos98.h n := by
  have h : (n + 1) / 3 ≤ Erdos98.h n := by
    apply c1_le_h_of_forall n ((n + 1) / 3) (c2_exists_inGeneralPosition_card n)
    intro points hcard hgp
    have h3 := c2_three_mul_distinctDistances_ge points hgp
    rw [hcard] at h3
    omega
  omega

open Classical in
noncomputable def c2_distEnergy (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ((P.offDiag ×ˢ P.offDiag).filter (fun x => dist x.1.1 x.1.2 = dist x.2.1 x.2.2)).card

open Classical in
lemma c2_distEnergy_eq_sum_sq (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    c2_distEnergy P =
      ∑ d ∈ distanceSet P, ((P.offDiag.filter (fun p => dist p.1 p.2 = d)).card) ^ 2 := by
  unfold c2_distEnergy
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) => dist x.1.1 x.1.2)
    (t := distanceSet P)]
  · apply Finset.sum_congr rfl
    intro d _
    have hset :
        ((P.offDiag ×ˢ P.offDiag).filter (fun x => dist x.1.1 x.1.2 = dist x.2.1 x.2.2)).filter
          (fun x => dist x.1.1 x.1.2 = d) =
        (P.offDiag.filter (fun p => dist p.1 p.2 = d)) ×ˢ
          (P.offDiag.filter (fun p => dist p.1 p.2 = d)) := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      grind
    rw [hset, Finset.card_product, sq]
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.1, hx.1.1, rfl⟩)

lemma c2_sq_sum_le_card_mul_sum_sq_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        2 * (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) - 2 * (∑ i ∈ s, (f i : ℤ)) ^ 2 := by
    have hterm : ∀ i ∈ s,
        ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
            ∑ j ∈ s, (f j : ℤ) ^ 2 := by
      intro i _
      have h1 : ∀ j ∈ s,
          ((f i : ℤ) - (f j : ℤ)) ^ 2 =
            (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid :
        ∑ i ∈ s, (2 * (f i : ℤ) * ∑ j ∈ s, (f j : ℤ)) =
          2 * (∑ i ∈ s, (f i : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq, mul_assoc]
    rw [hmid]
    ring
  have hint : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hint

open Classical in
lemma c2_quadruple_energy_cauchy_schwarz (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (P.card * (P.card - 1)) ^ 2 ≤ distinctDistances P * c2_distEnergy P := by
  have hsum :
      ∑ d ∈ distanceSet P, (P.offDiag.filter (fun p => dist p.1 p.2 = d)).card =
        P.card * (P.card - 1) := by
    have hfib := (Finset.card_eq_sum_card_fiberwise
      (s := P.offDiag) (t := distanceSet P)
      (f := fun p => dist p.1 p.2)
      (fun p hp => Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩))).symm
    rw [hfib, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hcs := c2_sq_sum_le_card_mul_sum_sq_nat (distanceSet P)
    (fun d => (P.offDiag.filter (fun p => dist p.1 p.2 = d)).card)
  rw [hsum, ← c2_distEnergy_eq_sum_sq P] at hcs
  exact hcs

open Classical in
noncomputable def c2_additiveEnergy (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)).card

open Classical in
lemma c2_additiveEnergy_le_cube (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    c2_additiveEnergy P ≤ P.card ^ 3 := by
  unfold c2_additiveEnergy
  have hle :
      (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)).card ≤
        ((P ×ˢ P) ×ˢ P).card := by
    refine Finset.card_le_card_of_injOn (fun x => ((x.1.1, x.1.2), x.2.1)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_product] at hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.1.2.1⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      rcases x with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
      rcases y with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
      simp only [Prod.mk.injEq] at hxy
      rcases hxy with ⟨⟨rfl, rfl⟩, rfl⟩
      have hd : d1 = d2 := add_left_cancel (hx.2.symm.trans hy.2)
      subst hd
      rfl
  calc
    (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)).card
        ≤ ((P ×ˢ P) ×ˢ P).card := hle
    _ = P.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring

open Classical in
lemma c2_additiveEnergy_cauchy_schwarz (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    P.card ^ 4 ≤ ((P ×ˢ P).image (fun x => x.1 + x.2)).card * c2_additiveEnergy P := by
  let S := (P ×ˢ P).image (fun x => x.1 + x.2)
  have hsum : ∑ s ∈ S, ((P ×ˢ P).filter (fun x => x.1 + x.2 = s)).card = P.card ^ 2 := by
    have hfib := (Finset.card_eq_sum_card_fiberwise
      (s := P ×ˢ P) (t := S) (f := fun x => x.1 + x.2)
      (fun x hx => Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩))).symm
    rw [hfib, Finset.card_product, sq]
  have hE : c2_additiveEnergy P = ∑ s ∈ S, ((P ×ˢ P).filter (fun x => x.1 + x.2 = s)).card ^ 2 := by
    unfold c2_additiveEnergy
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) => x.1.1 + x.1.2)
      (t := S)]
    · apply Finset.sum_congr rfl
      intro s _
      have hset :
          (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)).filter
            (fun x => x.1.1 + x.1.2 = s) =
          ((P ×ˢ P).filter (fun x => x.1 + x.2 = s)) ×ˢ
            ((P ×ˢ P).filter (fun x => x.1 + x.2 = s)) := by
        ext ⟨p, q⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        grind
      rw [hset, Finset.card_product, sq]
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.1, hx.1.1, rfl⟩)
  have hcs := c2_sq_sum_le_card_mul_sum_sq_nat S
    (fun s => ((P ×ˢ P).filter (fun x => x.1 + x.2 = s)).card)
  rw [hsum, ← hE] at hcs
  have h4 : (P.card ^ 2) ^ 2 = P.card ^ 4 := by ring
  rwa [h4] at hcs

open Classical in
noncomputable def c2_parallelQuadruples (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ((P.offDiag ×ˢ P.offDiag).filter
    (fun x => x.1.1 - x.1.2 = x.2.1 - x.2.2 ∨ x.1.1 - x.1.2 = x.2.2 - x.2.1)).card

open Classical in
noncomputable def c2_rotQuadruplesSet (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
  (P.offDiag ×ˢ P.offDiag).filter
    (fun x => dist x.1.1 x.1.2 = dist x.2.1 x.2.2 ∧
      ¬(x.1.1 - x.1.2 = x.2.1 - x.2.2 ∨ x.1.1 - x.1.2 = x.2.2 - x.2.1))

open Classical in
noncomputable def c2_rotQuadruples (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (c2_rotQuadruplesSet P).card

open Classical in
lemma c2_distEnergy_eq_parallel_add_rot (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    c2_distEnergy P = c2_parallelQuadruples P + c2_rotQuadruples P := by
  unfold c2_distEnergy c2_parallelQuadruples c2_rotQuadruples c2_rotQuadruplesSet
  let S := (P.offDiag ×ˢ P.offDiag).filter (fun x => dist x.1.1 x.1.2 = dist x.2.1 x.2.2)
  let Spar := (P.offDiag ×ˢ P.offDiag).filter
    (fun x => x.1.1 - x.1.2 = x.2.1 - x.2.2 ∨ x.1.1 - x.1.2 = x.2.2 - x.2.1)
  let Srot := (P.offDiag ×ˢ P.offDiag).filter
    (fun x => dist x.1.1 x.1.2 = dist x.2.1 x.2.2 ∧
      ¬(x.1.1 - x.1.2 = x.2.1 - x.2.2 ∨ x.1.1 - x.1.2 = x.2.2 - x.2.1))
  have hdisj : Disjoint Spar Srot := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact h2.2.2 h1.2
  have hunion : S = Spar ∪ Srot := by
    ext x
    simp only [S, Spar, Srot, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hq : x.1.1 - x.1.2 = x.2.1 - x.2.2 ∨ x.1.1 - x.1.2 = x.2.2 - x.2.1
      · exact Or.inl ⟨hx.1, hq⟩
      · exact Or.inr ⟨hx.1, hx.2, hq⟩
    · rintro (⟨hmem, hq⟩ | ⟨hmem, hdist, _⟩)
      · refine ⟨hmem, ?_⟩
        rw [dist_eq_norm, dist_eq_norm]
        rcases hq with hsub | hsub
        · rw [hsub]
        · rw [hsub, ← neg_sub, norm_neg]
      · exact ⟨hmem, hdist⟩
  change S.card = Spar.card + Srot.card
  rw [hunion, Finset.card_union_of_disjoint hdisj]

open Classical in
lemma c2_parallel_quadruples_le_additive_energy (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    c2_parallelQuadruples P ≤ 2 * c2_additiveEnergy P := by
  unfold c2_parallelQuadruples c2_additiveEnergy
  let S1 := (P.offDiag ×ˢ P.offDiag).filter (fun x => x.1.1 - x.1.2 = x.2.1 - x.2.2)
  let S2 := (P.offDiag ×ˢ P.offDiag).filter (fun x => x.1.1 - x.1.2 = x.2.2 - x.2.1)
  let A := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)
  have hunion :
      (P.offDiag ×ˢ P.offDiag).filter
        (fun x => x.1.1 - x.1.2 = x.2.1 - x.2.2 ∨ x.1.1 - x.1.2 = x.2.2 - x.2.1) = S1 ∪ S2 :=
    Finset.filter_or _ _ _
  have h1 : S1.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2))) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_offDiag] at hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_product]
      refine ⟨⟨⟨hx.1.1.1, hx.1.2.2.1⟩, ⟨hx.1.2.1, hx.1.1.2.1⟩⟩, ?_⟩
      exact sub_eq_sub_iff_add_eq_add.mp hx.2
    · intro x _ y _ hxy
      rcases x with ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
      rcases y with ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
      simp only [Prod.mk.injEq] at hxy ⊢
      tauto
  have h2 : S2.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (fun x => ((x.1.1, x.2.1), (x.2.2, x.1.2))) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_offDiag] at hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_product]
      refine ⟨⟨⟨hx.1.1.1, hx.1.2.1⟩, ⟨hx.1.2.2.1, hx.1.1.2.1⟩⟩, ?_⟩
      exact sub_eq_sub_iff_add_eq_add.mp hx.2
    · intro x _ y _ hxy
      rcases x with ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
      rcases y with ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
      simp only [Prod.mk.injEq] at hxy ⊢
      tauto
  calc
    ((P.offDiag ×ˢ P.offDiag).filter
        (fun x => x.1.1 - x.1.2 = x.2.1 - x.2.2 ∨ x.1.1 - x.1.2 = x.2.2 - x.2.1)).card
      = (S1 ∪ S2).card := by rw [hunion]
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ A.card + A.card := Nat.add_le_add h1 h2
    _ = 2 * A.card := by omega

lemma c2_no_three_ap_of_inGeneralPosition
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    {a b c : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hap : a + c = (2 : ℝ) • b) : a = b := by
  by_contra hab
  have hbc : b ≠ c := by
    intro h
    subst h
    have : a + b = b + b := by rw [hap, two_smul]
    exact hab (add_right_cancel this)
  have hac : a ≠ c := by
    intro h
    subst h
    have h2 : (2 : ℝ) • a = (2 : ℝ) • b := by rw [two_smul, hap]
    have h20 : (2 : ℝ) ≠ 0 := by norm_num
    have h3 : a = b := by
      calc
        a = (2 : ℝ)⁻¹ • ((2 : ℝ) • a) := (inv_smul_smul₀ h20 a).symm
        _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • b) := by rw [h2]
        _ = b := inv_smul_smul₀ h20 b
    exact hab h3
  have hnc : ¬Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hgp.1 (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hc) hab hbc hac
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨b, c - b, ?_⟩
  intro p hp
  rcases hp with hp | hp | hp
  · refine ⟨-1, ?_⟩
    rw [hp, vadd_eq_add, neg_one_smul, neg_sub]
    have h1 : a + c = b + b := by rw [hap, two_smul]
    calc
      a = a + c - c := by abel
      _ = b + b - c := by rw [h1]
      _ = b - c + b := by abel
  · exact ⟨0, by rw [hp, vadd_eq_add, zero_smul, zero_add]⟩
  · exact ⟨1, by rw [hp, vadd_eq_add, one_smul, sub_add_cancel]⟩

open Classical in
lemma c2_double_point_unique_sum_rep
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ P) :
    ((P ×ˢ P).filter (fun x => x.1 + x.2 = b + b)).card = 1 := by
  have hset : (P ×ˢ P).filter (fun x => x.1 + x.2 = b + b) = {(b, b)} := by
    ext ⟨a, c⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hc⟩, hsum⟩
      have hap : a + c = (2 : ℝ) • b := by rw [two_smul]; exact hsum
      have hab : a = b := c2_no_three_ap_of_inGeneralPosition hgp ha hb hc hap
      subst hab
      exact ⟨rfl, add_left_cancel hsum⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hb, hb⟩, rfl⟩
  rw [hset, Finset.card_singleton]

lemma c2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma c2_collinear_of_equidistant
    {u v p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
    (h1 : dist p₁ u = dist p₁ v) (h2 : dist p₂ u = dist p₂ v) (h3 : dist p₃ u = dist p₃ v) :
    Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let w0 : ℝ := v.ofLp 0 - u.ofLp 0
  let w1 : ℝ := v.ofLp 1 - u.ofLp 1
  have hw : w0 ^ 2 + w1 ^ 2 ≠ 0 := by
    intro h0
    have hw0 : w0 = 0 := by nlinarith
    have hw1 : w1 = 0 := by nlinarith
    apply huv
    apply PiLp.ext
    intro i
    fin_cases i
    · change u.ofLp 0 = v.ofLp 0
      dsimp [w0] at hw0
      linarith
    · change u.ofLp 1 = v.ofLp 1
      dsimp [w1] at hw1
      linarith
  have horth : ∀ p : EuclideanSpace ℝ (Fin 2), dist p u = dist p v →
      w0 * (p.ofLp 0 - p₁.ofLp 0) + w1 * (p.ofLp 1 - p₁.ofLp 1) = 0 := by
    intro p hp
    have hsq1 : dist p₁ u ^ 2 = dist p₁ v ^ 2 := by rw [h1]
    have hsqp : dist p u ^ 2 = dist p v ^ 2 := by rw [hp]
    rw [c2_dist_sq_eq, c2_dist_sq_eq] at hsq1 hsqp
    dsimp [w0, w1]
    linarith
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₁, WithLp.toLp 2 (![-w1, w0] : Fin 2 → ℝ), ?_⟩
  intro p hp
  have hp_eq : dist p u = dist p v := by
    rcases hp with hp | hp | hp
    · rw [hp]; exact h1
    · rw [hp]; exact h2
    · rw [hp]; exact h3
  have ho := horth p hp_eq
  refine ⟨(-(p.ofLp 0 - p₁.ofLp 0) * w1 + (p.ofLp 1 - p₁.ofLp 1) * w0) / (w0 ^ 2 + w1 ^ 2), ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · change p.ofLp 0 =
      ((-(p.ofLp 0 - p₁.ofLp 0) * w1 + (p.ofLp 1 - p₁.ofLp 1) * w0) / (w0 ^ 2 + w1 ^ 2)) * (-w1) +
        p₁.ofLp 0
    field_simp [hw]
    linear_combination w0 * ho
  · change p.ofLp 1 =
      ((-(p.ofLp 0 - p₁.ofLp 0) * w1 + (p.ofLp 1 - p₁.ofLp 1) * w0) / (w0 ^ 2 + w1 ^ 2)) * w0 +
        p₁.ofLp 1
    field_simp [hw]
    linear_combination w1 * ho

open Classical in
lemma c2_card_bisector_le_two
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    (P.filter (fun p => dist p u = dist p v)).card ≤ 2 := by
  by_contra hgt
  have hlt : 2 < (P.filter (fun p => dist p u = dist p v)).card := by omega
  rcases Finset.two_lt_card.mp hlt with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩
  rw [Finset.mem_filter] at hp₁ hp₂ hp₃
  have hcol := c2_collinear_of_equidistant huv hp₁.2 hp₂.2 hp₃.2
  exact hgp.1 (Finset.mem_coe.mpr hp₁.1) (Finset.mem_coe.mpr hp₂.1) (Finset.mem_coe.mpr hp₃.1)
    h12 h23 h13 hcol

open Classical in
lemma c2_isosceles_count_le
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ((P ×ˢ P.offDiag).filter (fun x => dist x.1 x.2.1 = dist x.1 x.2.2)).card ≤
      2 * (P.card * (P.card - 1)) := by
  let S := (P ×ˢ P.offDiag).filter (fun x => dist x.1 x.2.1 = dist x.1 x.2.2)
  let Sig := P.offDiag.sigma (fun e => P.filter (fun p => dist p e.1 = dist p e.2))
  have hle : S.card ≤ Sig.card := by
    refine Finset.card_le_card_of_injOn (fun x => ⟨x.2, x.1⟩) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
      dsimp only [Sig]
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
      exact ⟨hx.1.2, hx.1.1, hx.2⟩
    · intro x _ y _ h
      rcases x with ⟨p1, e1⟩
      rcases y with ⟨p2, e2⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.2 h.1
  have hSig : Sig.card ≤ 2 * (P.card * (P.card - 1)) := by
    rw [Finset.card_sigma]
    calc
      ∑ e ∈ P.offDiag, (P.filter (fun p => dist p e.1 = dist p e.2)).card
        ≤ ∑ _e ∈ P.offDiag, 2 := by
          apply Finset.sum_le_sum
          intro e he
          rw [Finset.mem_offDiag] at he
          exact c2_card_bisector_le_two P hgp he.2.2
      _ = P.offDiag.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (P.card * (P.card - 1)) := by
          rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one, mul_comm]
  exact hle.trans hSig

def c2_toC (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x.ofLp 0, x.ofLp 1⟩

def c2_ofC (z : ℂ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![z.re, z.im] : Fin 2 → ℝ)

lemma c2_toC_ofC (z : ℂ) : c2_toC (c2_ofC z) = z := by
  apply Complex.ext <;> rfl

lemma c2_ofC_toC (x : EuclideanSpace ℝ (Fin 2)) : c2_ofC (c2_toC x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

lemma c2_toC_injective : Function.Injective c2_toC := by
  intro x y h
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

lemma c2_toC_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    c2_toC (x - y) = c2_toC x - c2_toC y := by
  apply Complex.ext <;> rfl

lemma c2_normSq_toC_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    Complex.normSq (c2_toC x - c2_toC y) = dist x y ^ 2 := by
  rw [c2_dist_sq_eq, Complex.normSq_apply]
  change (x.ofLp 0 - y.ofLp 0) * (x.ofLp 0 - y.ofLp 0) +
      (x.ofLp 1 - y.ofLp 1) * (x.ofLp 1 - y.ofLp 1) =
    (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2
  ring

def c2_sameRotAround (c p q p' q' : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p ≠ p' ∧ dist p c = dist p' c ∧
    (c2_toC p' - c2_toC c) * (c2_toC q - c2_toC c) =
      (c2_toC p - c2_toC c) * (c2_toC q' - c2_toC c)

open Classical in
lemma c2_fixed_center_rotation_energy_le
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    (c : EuclideanSpace ℝ (Fin 2)) :
    (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun x =>
      c2_sameRotAround c x.1.1 x.1.2 x.2.1 x.2.2)).card ≤ 2 * P.card ^ 2 := by
  let S := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun x =>
    c2_sameRotAround c x.1.1 x.1.2 x.2.1 x.2.2)
  let R := (P ×ˢ P).filter (fun y => y.1 ≠ y.2 ∧ dist y.1 c = dist y.2 c)
  have hSR : S.card ≤ (R ×ˢ P).card := by
    refine Finset.card_le_card_of_injOn (fun x => ((x.1.1, x.2.1), x.1.2)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_product] at hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1, hx.2.2.1⟩, hx.1.1.2⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      rcases x with ⟨⟨p1, q1⟩, ⟨p1', q1'⟩⟩
      rcases y with ⟨⟨p2, q2⟩, ⟨p2', q2'⟩⟩
      simp only [Prod.mk.injEq] at hxy
      rcases hxy with ⟨⟨rfl, rfl⟩, rfl⟩
      have hx2 := hx.2
      have hy2 := hy.2
      unfold c2_sameRotAround at hx2 hy2
      have hpc : p1 ≠ c := by
        intro hEq
        have h0 : dist p1' c = 0 := by rw [← hx2.2.1, hEq, dist_self]
        exact hx2.1 (hEq.trans (dist_eq_zero.mp h0).symm)
      have hne : c2_toC p1 - c2_toC c ≠ 0 := sub_ne_zero.mpr (fun h => hpc (c2_toC_injective h))
      have heq : (c2_toC p1 - c2_toC c) * (c2_toC q1' - c2_toC c) =
          (c2_toC p1 - c2_toC c) * (c2_toC q2' - c2_toC c) :=
        hx2.2.2.symm.trans hy2.2.2
      have hsub : c2_toC q1' - c2_toC c = c2_toC q2' - c2_toC c := mul_left_cancel₀ hne heq
      have hq : q1' = q2' := c2_toC_injective (sub_left_inj.mp hsub)
      subst hq
      rfl
  have hR : R.card ≤ 2 * P.card := by
    let Sig := P.sigma (fun p => (P.filter (fun q => dist q c = dist p c)).erase p)
    have hRSig : R.card ≤ Sig.card := by
      refine Finset.card_le_card_of_injOn (fun y => ⟨y.1, y.2⟩) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hy
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter]
        exact ⟨hy.1.1, hy.2.1.symm, hy.1.2, hy.2.2.symm⟩
      · intro y1 _ y2 _ h
        rcases y1 with ⟨a1, b1⟩
        rcases y2 with ⟨a2, b2⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
    have hSig : Sig.card ≤ 2 * P.card := by
      rw [Finset.card_sigma]
      calc
        ∑ p ∈ P, ((P.filter (fun q => dist q c = dist p c)).erase p).card
          ≤ ∑ _p ∈ P, 2 := by
            apply Finset.sum_le_sum
            intro p hp
            have hmem : p ∈ P.filter (fun q => dist q c = dist p c) :=
              Finset.mem_filter.mpr ⟨hp, rfl⟩
            rw [Finset.card_erase_of_mem hmem]
            have h3 := c1_card_sphere_le_three P hgp c (dist p c)
            omega
        _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact hRSig.trans hSig
  calc
    S.card ≤ (R ×ˢ P).card := hSR
    _ = R.card * P.card := Finset.card_product R P
    _ ≤ (2 * P.card) * P.card := Nat.mul_le_mul_right P.card hR
    _ = 2 * P.card ^ 2 := by ring

noncomputable def c2_rotAngle (p q p' q' : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (c2_toC p' - c2_toC q') / (c2_toC p - c2_toC q)

noncomputable def c2_rotCenter (p q p' q' : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  c2_ofC ((c2_toC p' - c2_rotAngle p q p' q' * c2_toC p) / (1 - c2_rotAngle p q p' q'))

lemma c2_rotAngle_ne_one {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hpar : p - q ≠ p' - q') :
    c2_rotAngle p q p' q' ≠ 1 := by
  intro h1
  unfold c2_rotAngle at h1
  have hden : c2_toC p - c2_toC q ≠ 0 :=
    sub_ne_zero.mpr (fun h => hpq (c2_toC_injective h))
  have heq : c2_toC p' - c2_toC q' = c2_toC p - c2_toC q := by
    have hmul := (div_eq_one_iff_eq hden).mp h1
    exact hmul
  rw [← c2_toC_sub, ← c2_toC_sub] at heq
  exact hpar (c2_toC_injective heq).symm

lemma c2_rotAngle_ne_neg_one {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hanti : p - q ≠ q' - p') :
    c2_rotAngle p q p' q' ≠ -1 := by
  intro h1
  unfold c2_rotAngle at h1
  have hden : c2_toC p - c2_toC q ≠ 0 :=
    sub_ne_zero.mpr (fun h => hpq (c2_toC_injective h))
  have hmul : c2_toC p' - c2_toC q' = -1 * (c2_toC p - c2_toC q) :=
    (div_eq_iff hden).mp h1
  have heq : c2_toC p - c2_toC q = c2_toC q' - c2_toC p' := by
    linear_combination hmul
  rw [← c2_toC_sub, ← c2_toC_sub] at heq
  exact hanti (c2_toC_injective heq)

lemma c2_rotAngle_normSq {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hdist : dist p q = dist p' q') :
    Complex.normSq (c2_rotAngle p q p' q') = 1 := by
  unfold c2_rotAngle
  rw [map_div₀, c2_normSq_toC_sub, c2_normSq_toC_sub, hdist]
  have hd : dist p' q' ^ 2 ≠ 0 := by
    rw [← hdist]
    exact pow_ne_zero 2 (dist_ne_zero.mpr hpq)
  exact div_self hd

lemma c2_rotCenter_spec {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hdist : dist p q = dist p' q') (hpar : p - q ≠ p' - q') :
    let c := c2_rotCenter p q p' q'
    let ω := c2_rotAngle p q p' q'
    c2_toC p' - c2_toC c = ω * (c2_toC p - c2_toC c) ∧
    c2_toC q' - c2_toC c = ω * (c2_toC q - c2_toC c) ∧
    dist p c = dist p' c ∧
    dist q c = dist q' c ∧
    (c2_toC p' - c2_toC c) * (c2_toC q - c2_toC c) =
      (c2_toC p - c2_toC c) * (c2_toC q' - c2_toC c) := by
  intro c ω
  have hden : c2_toC p - c2_toC q ≠ 0 :=
    sub_ne_zero.mpr (fun h => hpq (c2_toC_injective h))
  have hω1 : 1 - ω ≠ 0 := sub_ne_zero.mpr (c2_rotAngle_ne_one hpq hpar).symm
  have hω_mul : c2_toC p' - c2_toC q' = ω * (c2_toC p - c2_toC q) := by
    dsimp [ω, c2_rotAngle]
    exact (div_mul_cancel₀ _ hden).symm
  have hc_eq : (1 - ω) * c2_toC c = c2_toC p' - ω * c2_toC p := by
    dsimp [c, c2_rotCenter]
    rw [c2_toC_ofC]
    exact mul_div_cancel₀ _ hω1
  have hp_eq : c2_toC p' - c2_toC c = ω * (c2_toC p - c2_toC c) := by
    linear_combination -hc_eq
  have hq_eq : c2_toC q' - c2_toC c = ω * (c2_toC q - c2_toC c) := by
    linear_combination hp_eq - hω_mul
  have hωn : Complex.normSq ω = 1 := c2_rotAngle_normSq hpq hdist
  have hdp : dist p c = dist p' c := by
    have hsq : dist p' c ^ 2 = dist p c ^ 2 := by
      rw [← c2_normSq_toC_sub, ← c2_normSq_toC_sub, hp_eq, map_mul, hωn, one_mul]
    nlinarith [dist_nonneg (x := p) (y := c), dist_nonneg (x := p') (y := c)]
  have hdq : dist q c = dist q' c := by
    have hsq : dist q' c ^ 2 = dist q c ^ 2 := by
      rw [← c2_normSq_toC_sub, ← c2_normSq_toC_sub, hq_eq, map_mul, hωn, one_mul]
    nlinarith [dist_nonneg (x := q) (y := c), dist_nonneg (x := q') (y := c)]
  refine ⟨hp_eq, hq_eq, hdp, hdq, ?_⟩
  rw [hp_eq, hq_eq]
  ring

lemma c2_rotCenter_eq_of_fst_eq {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hdist : dist p q = dist p' q') (hpar : p - q ≠ p' - q')
    (heq : p = p') :
    p = c2_rotCenter p q p' q' := by
  have hs := c2_rotCenter_spec hpq hdist hpar
  have hω1 : 1 - c2_rotAngle p q p' q' ≠ 0 :=
    sub_ne_zero.mpr (c2_rotAngle_ne_one hpq hpar).symm
  have h0 : (1 - c2_rotAngle p q p' q') * (c2_toC p - c2_toC (c2_rotCenter p q p' q')) = 0 := by
    linear_combination hs.1 + congrArg c2_toC heq
  rcases mul_eq_zero.mp h0 with hbad | hsub
  · exact False.elim (hω1 hbad)
  · exact c2_toC_injective (sub_eq_zero.mp hsub)

open Classical in
lemma c2_rotQuadruples_fiber_le
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    (c : EuclideanSpace ℝ (Fin 2)) :
    ((c2_rotQuadruplesSet P).filter
      (fun x => c2_rotCenter x.1.1 x.1.2 x.2.1 x.2.2 = c)).card ≤ 2 * P.card ^ 2 := by
  let F := (c2_rotQuadruplesSet P).filter
    (fun x => c2_rotCenter x.1.1 x.1.2 x.2.1 x.2.2 = c)
  let Fne := F.filter (fun x => x.1.1 ≠ x.2.1)
  let Feq := F.filter (fun x => x.1.1 = x.2.1)
  have hsplit : F.card = Fne.card + Feq.card := by
    have hdisj : Disjoint Fne Feq := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
    have hun : F = Fne ∪ Feq := by
      ext x
      simp only [Fne, Feq, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hun, Finset.card_union_of_disjoint hdisj]
  by_cases hcP : c ∈ P
  · let P0 := P.erase c
    have hP0_card : P0.card = P.card - 1 := Finset.card_erase_of_mem hcP
    let R0 := (P0 ×ˢ P).filter (fun y => y.1 ≠ y.2 ∧ dist y.1 c = dist y.2 c)
    have hFne_le : Fne.card ≤ (R0 ×ˢ P).card := by
      refine Finset.card_le_card_of_injOn (fun x => ((x.1.1, x.2.1), x.1.2)) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rcases hx with ⟨hxF, hne⟩
        rw [Finset.mem_filter] at hxF
        rcases hxF with ⟨hxRot, hcent⟩
        unfold c2_rotQuadruplesSet at hxRot
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hxRot
        have hspec := c2_rotCenter_spec hxRot.1.1.2.2 hxRot.2.1 (fun h => hxRot.2.2 (Or.inl h))
        rw [hcent] at hspec
        have hpc : x.1.1 ≠ c := by
          intro hEq
          have h0 : dist x.2.1 c = 0 := by rw [← hspec.2.2.1, hEq, dist_self]
          exact hne (hEq.trans (dist_eq_zero.mp h0).symm)
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
          Finset.mem_erase]
        exact ⟨⟨⟨⟨hpc, hxRot.1.1.1⟩, hxRot.1.2.1⟩, hne, hspec.2.2.1⟩, hxRot.1.1.2.1⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        rcases hx with ⟨hxF, hne1⟩
        rcases hy with ⟨hyF, _⟩
        rw [Finset.mem_filter] at hxF hyF
        rcases hxF with ⟨hxRot, hcent1⟩
        rcases hyF with ⟨hyRot, hcent2⟩
        unfold c2_rotQuadruplesSet at hxRot hyRot
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hxRot hyRot
        rcases x with ⟨⟨p1, q1⟩, ⟨p1', q1'⟩⟩
        rcases y with ⟨⟨p2, q2⟩, ⟨p2', q2'⟩⟩
        simp only [Prod.mk.injEq] at hxy
        rcases hxy with ⟨⟨rfl, rfl⟩, rfl⟩
        have hs1 := c2_rotCenter_spec hxRot.1.1.2.2 hxRot.2.1 (fun h => hxRot.2.2 (Or.inl h))
        have hs2 := c2_rotCenter_spec hyRot.1.1.2.2 hyRot.2.1 (fun h => hyRot.2.2 (Or.inl h))
        rw [hcent1] at hs1
        rw [hcent2] at hs2
        have hpc : p1 ≠ c := by
          intro hEq
          have h0 : dist p1' c = 0 := by rw [← hs1.2.2.1, hEq, dist_self]
          exact hne1 (hEq.trans (dist_eq_zero.mp h0).symm)
        have hnz : c2_toC p1 - c2_toC c ≠ 0 :=
          sub_ne_zero.mpr (fun h => hpc (c2_toC_injective h))
        have heq : (c2_toC p1 - c2_toC c) * (c2_toC q1' - c2_toC c) =
            (c2_toC p1 - c2_toC c) * (c2_toC q2' - c2_toC c) :=
          hs1.2.2.2.2.symm.trans hs2.2.2.2.2
        have hq : q1' = q2' := c2_toC_injective (sub_left_inj.mp (mul_left_cancel₀ hnz heq))
        subst hq
        rfl
    have hR0_le : R0.card ≤ 2 * P0.card := by
      let Sig := P0.sigma (fun p => (P.filter (fun q => dist q c = dist p c)).erase p)
      have hRSig : R0.card ≤ Sig.card := by
        refine Finset.card_le_card_of_injOn (fun y => ⟨y.1, y.2⟩) ?_ ?_
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hy
          dsimp only [Sig]
          rw [Finset.mem_coe, Finset.mem_sigma]
          refine ⟨hy.1.1, ?_⟩
          rw [Finset.mem_erase, Finset.mem_filter]
          exact ⟨hy.2.1.symm, hy.1.2, hy.2.2.symm⟩
        · intro y1 _ y2 _ h
          rcases y1 with ⟨a1, b1⟩
          rcases y2 with ⟨a2, b2⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
      have hSig : Sig.card ≤ 2 * P0.card := by
        rw [Finset.card_sigma]
        calc
          ∑ p ∈ P0, ((P.filter (fun q => dist q c = dist p c)).erase p).card
            ≤ ∑ _p ∈ P0, 2 := by
              apply Finset.sum_le_sum
              intro p hp
              have hpP : p ∈ P := Finset.mem_of_mem_erase hp
              have hmem : p ∈ P.filter (fun q => dist q c = dist p c) :=
                Finset.mem_filter.mpr ⟨hpP, rfl⟩
              rw [Finset.card_erase_of_mem hmem]
              have h3 := c1_card_sphere_le_three P hgp c (dist p c)
              omega
          _ = 2 * P0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact hRSig.trans hSig
    have hFeq_le : Feq.card ≤ R0.card := by
      refine Finset.card_le_card_of_injOn (fun x => (x.1.2, x.2.2)) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rcases hx with ⟨hxF, heq⟩
        rw [Finset.mem_filter] at hxF
        rcases hxF with ⟨hxRot, hcent⟩
        unfold c2_rotQuadruplesSet at hxRot
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hxRot
        have hpar : x.1.1 - x.1.2 ≠ x.2.1 - x.2.2 := fun h => hxRot.2.2 (Or.inl h)
        have hs := c2_rotCenter_spec hxRot.1.1.2.2 hxRot.2.1 hpar
        rw [hcent] at hs
        have hpc : x.1.1 = c :=
          (c2_rotCenter_eq_of_fst_eq hxRot.1.1.2.2 hxRot.2.1 hpar heq).trans hcent
        have hqc : x.1.2 ≠ c := by
          intro hq
          exact hxRot.1.1.2.2 (hpc.trans hq.symm)
        have hqq' : x.1.2 ≠ x.2.2 := by
          intro hq
          apply hpar
          rw [heq, hq]
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
        exact ⟨⟨⟨hqc, hxRot.1.1.2.1⟩, hxRot.1.2.2.1⟩, hqq', hs.2.2.2.1⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        rcases hx with ⟨hxF, heq1⟩
        rcases hy with ⟨hyF, heq2⟩
        rw [Finset.mem_filter] at hxF hyF
        rcases hxF with ⟨hxRot, hcent1⟩
        rcases hyF with ⟨hyRot, hcent2⟩
        unfold c2_rotQuadruplesSet at hxRot hyRot
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hxRot hyRot
        have hpar1 : x.1.1 - x.1.2 ≠ x.2.1 - x.2.2 := fun h => hxRot.2.2 (Or.inl h)
        have hpar2 : y.1.1 - y.1.2 ≠ y.2.1 - y.2.2 := fun h => hyRot.2.2 (Or.inl h)
        have hpc1 : x.1.1 = c :=
          (c2_rotCenter_eq_of_fst_eq hxRot.1.1.2.2 hxRot.2.1 hpar1 heq1).trans hcent1
        have hpc2 : y.1.1 = c :=
          (c2_rotCenter_eq_of_fst_eq hyRot.1.1.2.2 hyRot.2.1 hpar2 heq2).trans hcent2
        rcases x with ⟨⟨p1, q1⟩, ⟨p1', q1'⟩⟩
        rcases y with ⟨⟨p2, q2⟩, ⟨p2', q2'⟩⟩
        simp only [Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        dsimp at heq1 heq2 hpc1 hpc2
        subst hpc1
        have hp2 : p2 = p1 := hpc2
        subst hp2
        subst heq1
        subst heq2
        rfl
    have hPpos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨c, hcP⟩
    have hFne_bound : Fne.card ≤ 2 * (P.card - 1) * P.card := by
      calc
        Fne.card ≤ (R0 ×ˢ P).card := hFne_le
        _ = R0.card * P.card := Finset.card_product R0 P
        _ ≤ (2 * P0.card) * P.card := Nat.mul_le_mul_right P.card hR0_le
        _ = 2 * (P.card - 1) * P.card := by rw [hP0_card]
    have hFeq_bound : Feq.card ≤ 2 * (P.card - 1) := by
      calc
        Feq.card ≤ R0.card := hFeq_le
        _ ≤ 2 * P0.card := hR0_le
        _ = 2 * (P.card - 1) := by rw [hP0_card]
    have hmul : 2 * (P.card - 1) * P.card + 2 * (P.card - 1) ≤ 2 * P.card ^ 2 := by
      zify [hPpos]
      nlinarith
    calc
      F.card = Fne.card + Feq.card := hsplit
      _ ≤ 2 * (P.card - 1) * P.card + 2 * (P.card - 1) := Nat.add_le_add hFne_bound hFeq_bound
      _ ≤ 2 * P.card ^ 2 := hmul
  · have hFeq_empty : Feq = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hxF, heq⟩
      rw [Finset.mem_filter] at hxF
      rcases hxF with ⟨hxRot, hcent⟩
      unfold c2_rotQuadruplesSet at hxRot
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hxRot
      have hpar : x.1.1 - x.1.2 ≠ x.2.1 - x.2.2 := fun h => hxRot.2.2 (Or.inl h)
      have hpc : x.1.1 = c :=
        (c2_rotCenter_eq_of_fst_eq hxRot.1.1.2.2 hxRot.2.1 hpar heq).trans hcent
      exact hcP (hpc ▸ hxRot.1.1.1)
    have hsub : Fne ⊆ ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun x =>
        c2_sameRotAround c x.1.1 x.1.2 x.2.1 x.2.2) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hxF, hne⟩
      rw [Finset.mem_filter] at hxF
      rcases hxF with ⟨hxRot, hcent⟩
      unfold c2_rotQuadruplesSet at hxRot
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hxRot
      have hpar : x.1.1 - x.1.2 ≠ x.2.1 - x.2.2 := fun h => hxRot.2.2 (Or.inl h)
      have hs := c2_rotCenter_spec hxRot.1.1.2.2 hxRot.2.1 hpar
      rw [hcent] at hs
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨⟨hxRot.1.1.1, hxRot.1.1.2.1⟩, ⟨hxRot.1.2.1, hxRot.1.2.2.1⟩⟩,
        hne, hs.2.2.1, hs.2.2.2.2⟩
    have hcard_le := (Finset.card_le_card hsub).trans (c2_fixed_center_rotation_energy_le P hgp c)
    change F.card ≤ 2 * P.card ^ 2
    rw [hsplit, hFeq_empty, Finset.card_empty, add_zero]
    exact hcard_le

open Classical in
noncomputable def c2_rotCenters (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  (c2_rotQuadruplesSet P).image (fun x => c2_rotCenter x.1.1 x.1.2 x.2.1 x.2.2)

open Classical in
lemma c2_rotQuadruples_le_centers_mul
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    c2_rotQuadruples P ≤ (c2_rotCenters P).card * (2 * P.card ^ 2) := by
  unfold c2_rotQuadruples
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =>
      c2_rotCenter x.1.1 x.1.2 x.2.1 x.2.2)
    (t := c2_rotCenters P)]
  · calc
      ∑ c ∈ c2_rotCenters P,
          ((c2_rotQuadruplesSet P).filter
            (fun x => c2_rotCenter x.1.1 x.1.2 x.2.1 x.2.2 = c)).card
        ≤ ∑ _c ∈ c2_rotCenters P, (2 * P.card ^ 2) :=
          Finset.sum_le_sum (fun c _ => c2_rotQuadruples_fiber_le P hgp c)
      _ = (c2_rotCenters P).card * (2 * P.card ^ 2) := by
          rw [Finset.sum_const, smul_eq_mul]
  · intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)

open Classical in
noncomputable def c2_twistedAdditiveEnergy
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (ω : ℂ) : ℕ :=
  (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
    (fun x => c2_toC x.2.1 - ω * c2_toC x.1.1 = c2_toC x.2.2 - ω * c2_toC x.1.2)).card

open Classical in
lemma c2_rotAngle_fiber_le_twisted_energy
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (ω : ℂ) :
    ((c2_rotQuadruplesSet P).filter
      (fun x => c2_rotAngle x.1.1 x.1.2 x.2.1 x.2.2 = ω)).card ≤
      c2_twistedAdditiveEnergy P ω := by
  unfold c2_twistedAdditiveEnergy
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx
  rcases hx with ⟨hxRot, hω⟩
  unfold c2_rotQuadruplesSet at hxRot
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hxRot
  have hden : c2_toC x.1.1 - c2_toC x.1.2 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hxRot.1.1.2.2 (c2_toC_injective h))
  unfold c2_rotAngle at hω
  have hmul : c2_toC x.2.1 - c2_toC x.2.2 = ω * (c2_toC x.1.1 - c2_toC x.1.2) :=
    (div_eq_iff hden).mp hω
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product]
  refine ⟨⟨⟨hxRot.1.1.1, hxRot.1.1.2.1⟩, ⟨hxRot.1.2.1, hxRot.1.2.2.1⟩⟩, ?_⟩
  linear_combination hmul

open Classical in
noncomputable def c2_rotAngles (P : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ℂ :=
  (c2_rotQuadruplesSet P).image (fun x => c2_rotAngle x.1.1 x.1.2 x.2.1 x.2.2)

open Classical in
lemma c2_rotQuadruples_le_sum_twisted_energy (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    c2_rotQuadruples P ≤ ∑ ω ∈ c2_rotAngles P, c2_twistedAdditiveEnergy P ω := by
  unfold c2_rotQuadruples
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =>
      c2_rotAngle x.1.1 x.1.2 x.2.1 x.2.2)
    (t := c2_rotAngles P)]
  · exact Finset.sum_le_sum (fun ω _ => c2_rotAngle_fiber_le_twisted_energy P ω)
  · intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)

noncomputable def c2_rotMotion (p q p' q' : EuclideanSpace ℝ (Fin 2)) : ℂ × ℂ :=
  (c2_rotAngle p q p' q', c2_toC p' - c2_rotAngle p q p' q' * c2_toC p)

lemma c2_rotMotion_spec {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (hdist : dist p q = dist p' q')
    (hpar : p - q ≠ p' - q') (hanti : p - q ≠ q' - p') :
    let g := c2_rotMotion p q p' q'
    Complex.normSq g.1 = 1 ∧
    g.1 ≠ 1 ∧
    g.1 ≠ -1 ∧
    c2_ofC (g.1 * c2_toC p + g.2) = p' ∧
    c2_ofC (g.1 * c2_toC q + g.2) = q' := by
  intro g
  have hden : c2_toC p - c2_toC q ≠ 0 :=
    sub_ne_zero.mpr (fun h => hpq (c2_toC_injective h))
  have hω_mul : c2_toC p' - c2_toC q' = g.1 * (c2_toC p - c2_toC q) := by
    dsimp [g, c2_rotMotion, c2_rotAngle]
    exact (div_mul_cancel₀ _ hden).symm
  have hp : g.1 * c2_toC p + g.2 = c2_toC p' := by
    dsimp [g, c2_rotMotion]
    ring
  have hq : g.1 * c2_toC q + g.2 = c2_toC q' := by
    dsimp [g, c2_rotMotion] at hω_mul ⊢
    linear_combination hω_mul
  refine ⟨c2_rotAngle_normSq hpq hdist,
    c2_rotAngle_ne_one hpq hpar,
    c2_rotAngle_ne_neg_one hpq hanti, ?_, ?_⟩
  · rw [hp, c2_ofC_toC]
  · rw [hq, c2_ofC_toC]

open Classical in
noncomputable def c2_rotMotionMult
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (g : ℂ × ℂ) : ℕ :=
  (P.filter (fun p => c2_ofC (g.1 * c2_toC p + g.2) ∈ P)).card

open Classical in
noncomputable def c2_rotMotions (P : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (ℂ × ℂ) :=
  (c2_rotQuadruplesSet P).image (fun x => c2_rotMotion x.1.1 x.1.2 x.2.1 x.2.2)

open Classical in
lemma c2_rotQuadruples_fiber_motion_le
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (g : ℂ × ℂ) :
    ((c2_rotQuadruplesSet P).filter
      (fun x => c2_rotMotion x.1.1 x.1.2 x.2.1 x.2.2 = g)).card ≤
      c2_rotMotionMult P g * (c2_rotMotionMult P g - 1) := by
  let Q := P.filter (fun p => c2_ofC (g.1 * c2_toC p + g.2) ∈ P)
  have hle :
      ((c2_rotQuadruplesSet P).filter
        (fun x => c2_rotMotion x.1.1 x.1.2 x.2.1 x.2.2 = g)).card ≤ Q.offDiag.card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.1.1, x.1.2)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rcases hx with ⟨hxRot, hmg⟩
      unfold c2_rotQuadruplesSet at hxRot
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hxRot
      have hs := c2_rotMotion_spec hxRot.1.1.2.2 hxRot.2.1
        (fun h => hxRot.2.2 (Or.inl h)) (fun h => hxRot.2.2 (Or.inr h))
      rw [hmg] at hs
      rw [Finset.mem_coe, Finset.mem_offDiag]
      refine ⟨Finset.mem_filter.mpr ⟨hxRot.1.1.1, ?_⟩,
        Finset.mem_filter.mpr ⟨hxRot.1.1.2.1, ?_⟩, hxRot.1.1.2.2⟩
      · rw [hs.2.2.2.1]; exact hxRot.1.2.1
      · rw [hs.2.2.2.2]; exact hxRot.1.2.2.1
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      rcases hx with ⟨hxRot, hmg1⟩
      rcases hy with ⟨hyRot, hmg2⟩
      unfold c2_rotQuadruplesSet at hxRot hyRot
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hxRot hyRot
      have hs1 := c2_rotMotion_spec hxRot.1.1.2.2 hxRot.2.1
        (fun h => hxRot.2.2 (Or.inl h)) (fun h => hxRot.2.2 (Or.inr h))
      have hs2 := c2_rotMotion_spec hyRot.1.1.2.2 hyRot.2.1
        (fun h => hyRot.2.2 (Or.inl h)) (fun h => hyRot.2.2 (Or.inr h))
      rw [hmg1] at hs1
      rw [hmg2] at hs2
      rcases x with ⟨⟨p1, q1⟩, ⟨p1', q1'⟩⟩
      rcases y with ⟨⟨p2, q2⟩, ⟨p2', q2'⟩⟩
      simp only [Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      have hp' : p1' = p2' := hs1.2.2.2.1.symm.trans hs2.2.2.2.1
      have hq' : q1' = q2' := hs1.2.2.2.2.symm.trans hs2.2.2.2.2
      subst hp'
      subst hq'
      rfl
  have hcard : Q.offDiag.card = c2_rotMotionMult P g * (c2_rotMotionMult P g - 1) := by
    unfold c2_rotMotionMult
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  exact hcard ▸ hle

open Classical in
lemma c2_rotQuadruples_le_sum_motion_offDiag (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    c2_rotQuadruples P ≤
      ∑ g ∈ c2_rotMotions P, c2_rotMotionMult P g * (c2_rotMotionMult P g - 1) := by
  unfold c2_rotQuadruples
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =>
      c2_rotMotion x.1.1 x.1.2 x.2.1 x.2.2)
    (t := c2_rotMotions P)]
  · exact Finset.sum_le_sum (fun g _ => c2_rotQuadruples_fiber_motion_le P g)
  · intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)

open Classical in
lemma c2_target_of_distEnergy_o_cube
    (hE : ∀ C : ℕ, ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) →
      N ≤ P.card → C * c2_distEnergy P ≤ P.card ^ 3) :
    True ↔ Filter.Tendsto (fun n : ℕ => (Erdos98.h n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  apply c1_target_of_tendsto
  apply c1_tendsto_of_forall_mul_le
  intro C
  rcases hE (4 * C) with ⟨N0, hN0⟩
  refine ⟨max N0 2, fun n hn => ?_⟩
  apply c1_le_h_of_forall n (C * n) (c2_exists_inGeneralPosition_card n)
  intro P hcard hgp
  have hcs := c2_quadruple_energy_cauchy_schwarz P
  have hQ := hN0 P hgp (by omega)
  rw [hcard] at hcs hQ
  have hn2 : 2 ≤ n := by omega
  have hsub : n ≤ 2 * (n - 1) := by omega
  have hsq : n ^ 2 ≤ 4 * (n - 1) ^ 2 := by nlinarith
  have hpow : C * n * n ^ 3 ≤ distinctDistances P * n ^ 3 := by
    calc
      C * n * n ^ 3 = C * n ^ 2 * n ^ 2 := by ring
      _ ≤ C * n ^ 2 * (4 * (n - 1) ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = 4 * C * (n * (n - 1)) ^ 2 := by ring
      _ ≤ 4 * C * (distinctDistances P * c2_distEnergy P) := Nat.mul_le_mul_left _ hcs
      _ = distinctDistances P * (4 * C * c2_distEnergy P) := by ring
      _ ≤ distinctDistances P * n ^ 3 := Nat.mul_le_mul_left _ hQ
  have hpos : 0 < n ^ 3 := by positivity
  exact Nat.le_of_mul_le_mul_right hpow hpos

open Classical in
lemma c2_target_of_additive_and_rot_o_cube
    (hAdd : ∀ C : ℕ, ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) →
      N ≤ P.card → C * c2_additiveEnergy P ≤ P.card ^ 3)
    (hRot : ∀ C : ℕ, ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) →
      N ≤ P.card → C * c2_rotQuadruples P ≤ P.card ^ 3) :
    True ↔ Filter.Tendsto (fun n : ℕ => (Erdos98.h n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  apply c2_target_of_distEnergy_o_cube
  intro C
  rcases hAdd (4 * C) with ⟨N1, hN1⟩
  rcases hRot (2 * C) with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun P hgp hcard => ?_⟩
  have h1 := hN1 P hgp (le_trans (le_max_left N1 N2) hcard)
  have h2 := hN2 P hgp (le_trans (le_max_right N1 N2) hcard)
  have hpar := c2_parallel_quadruples_le_additive_energy P
  have hsplit := c2_distEnergy_eq_parallel_add_rot P
  have h3 : 2 * (C * c2_distEnergy P) ≤ 2 * P.card ^ 3 := by
    calc
      2 * (C * c2_distEnergy P)
          = 2 * C * (c2_parallelQuadruples P + c2_rotQuadruples P) := by rw [hsplit]; ring
      _ = 2 * C * c2_parallelQuadruples P + 2 * C * c2_rotQuadruples P := by ring
      _ ≤ 2 * C * (2 * c2_additiveEnergy P) + 2 * C * c2_rotQuadruples P :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hpar) _
      _ = 4 * C * c2_additiveEnergy P + 2 * C * c2_rotQuadruples P := by ring
      _ ≤ P.card ^ 3 + P.card ^ 3 := Nat.add_le_add h1 h2
      _ = 2 * P.card ^ 3 := by ring
  omega

open Classical in
lemma c2_target_of_additive_and_rotCenters_o_n
    (hAdd : ∀ C : ℕ, ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) →
      N ≤ P.card → C * c2_additiveEnergy P ≤ P.card ^ 3)
    (hCenters : ∀ C : ℕ, ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) →
      N ≤ P.card → C * (c2_rotCenters P).card ≤ P.card) :
    True ↔ Filter.Tendsto (fun n : ℕ => (Erdos98.h n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  apply c2_target_of_additive_and_rot_o_cube hAdd
  intro C
  rcases hCenters (2 * C) with ⟨N, hN⟩
  refine ⟨N, fun P hgp hcard => ?_⟩
  have hc := hN P hgp hcard
  have hrot := c2_rotQuadruples_le_centers_mul P hgp
  calc
    C * c2_rotQuadruples P
        ≤ C * ((c2_rotCenters P).card * (2 * P.card ^ 2)) := Nat.mul_le_mul_left C hrot
    _ = (2 * C * (c2_rotCenters P).card) * P.card ^ 2 := by ring
    _ ≤ P.card * P.card ^ 2 := Nat.mul_le_mul_right (P.card ^ 2) hc
    _ = P.card ^ 3 := by ring

open Classical in
lemma c2_target_of_additive_and_rotMotions_o_cube
    (hAdd : ∀ C : ℕ, ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) →
      N ≤ P.card → C * c2_additiveEnergy P ≤ P.card ^ 3)
    (hMot : ∀ C : ℕ, ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) →
      N ≤ P.card →
      C * (∑ g ∈ c2_rotMotions P, c2_rotMotionMult P g * (c2_rotMotionMult P g - 1)) ≤
        P.card ^ 3) :
    True ↔ Filter.Tendsto (fun n : ℕ => (Erdos98.h n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  apply c2_target_of_additive_and_rot_o_cube hAdd
  intro C
  rcases hMot C with ⟨N, hN⟩
  refine ⟨N, fun P hgp hcard => ?_⟩
  exact (Nat.mul_le_mul_left C (c2_rotQuadruples_le_sum_motion_offDiag P)).trans (hN P hgp hcard)

lemma c3_not_cospherical_four
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    {a b c d center : EuclideanSpace ℝ (Fin 2)} {r2 : ℝ}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hda : dist a center ^ 2 = r2) (hdb : dist b center ^ 2 = r2)
    (hdc : dist c center ^ 2 = r2) (hdd : dist d center ^ 2 = r2) :
    False := by
  have hsub : ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (P : Set _) := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hcard : ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
        Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  apply hgp.2 {a, b, c, d} hsub hcard
  refine ⟨center, Real.sqrt r2, ?_⟩
  intro p hp
  have hsq : dist p center ^ 2 = r2 := by
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  rw [← hsq, Real.sqrt_sq dist_nonneg]

lemma c3_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma c3_cross_ne_zero_of_inGeneralPosition
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b 0 - a 0) * (c 1 - a 1) ≠ (b 1 - a 1) * (c 0 - a 0) := by
  intro hcross
  have hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hgp.1 ha hb hc hab hbc hac
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, ?_⟩
  intro p hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · by_cases h0 : b 0 - a 0 ≠ 0
    · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · change p 0 = (p 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        field_simp [h0]
        ring
      · change p 1 = (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp [h0]
        linarith
    · push_neg at h0
      have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i
        · change a 0 = b 0; linarith
        · change a 1 = b 1; linarith
      refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · change p 0 = (p 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        have hp0 : p 0 - a 0 = 0 := by
          have : (b 1 - a 1) * (p 0 - a 0) = 0 := by rw [← hcross, h0, zero_mul]
          exact (mul_eq_zero.mp this).resolve_left h1
        rw [h0, mul_zero, zero_add]
        linarith
      · change p 1 = (p 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        field_simp [h1]
        ring

lemma c3_target_of_linear_dist_impossible
    (hNoLin : ∀ C : ℕ, ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) →
      N ≤ P.card → C * P.card < distinctDistances P) :
    True ↔ Filter.Tendsto (fun n : ℕ => (Erdos98.h n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := by
  apply c1_target_of_tendsto
  apply c1_tendsto_of_forall_mul_le
  intro C
  obtain ⟨N, hN⟩ := hNoLin C
  refine ⟨N, ?_⟩
  intro n hn
  apply c1_le_h_of_forall n (C * n) (c2_exists_inGeneralPosition_card n)
  intro points hcard hgp
  have hlt := hN points hgp (by omega)
  rw [hcard] at hlt
  omega

def c3_mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

lemma c3_mkPt_zero (x y : ℝ) : c3_mkPt x y 0 = x := rfl

lemma c3_mkPt_one (x y : ℝ) : c3_mkPt x y 1 = y := rfl

lemma c4_probe_api :
    ∀ (M : Matrix (Fin 4) (Fin 4) ℝ), (∃ v ≠ 0, Matrix.mulVec M v = 0) ↔ M.det = 0 :=
  fun M => Matrix.exists_mulVec_eq_zero_iff

lemma c4_probe_dd (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    distinctDistances P = (P.offDiag.image (fun pq => dist pq.1 pq.2)).card := by
  rfl

lemma c4_color_degree_le_three
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) :
    (P.filter (fun q => dist p q = r)).card ≤ 3 := by
  by_contra h
  have h4 : 4 ≤ (P.filter (fun q => dist p q = r)).card := by omega
  set S := P.filter (fun q => dist p q = r)
  have hS0 : 0 < S.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hS0
  have hS1 : 0 < (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hS1
  have hS2 : 0 < ((S.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hS2
  have hS3 : 0 < (((S.erase a).erase b).erase c).card := by
    rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb,
      Finset.card_erase_of_mem ha]; omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hS3
  have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
  have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
  have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
  have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1.symm
  have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1.symm
  have haS : a ∈ S := ha
  have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
  have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  have hdS : d ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
  have hda : dist a p ^ 2 = r ^ 2 := by rw [dist_comm, (Finset.mem_filter.mp haS).2]
  have hdb : dist b p ^ 2 = r ^ 2 := by rw [dist_comm, (Finset.mem_filter.mp hbS).2]
  have hdc : dist c p ^ 2 = r ^ 2 := by rw [dist_comm, (Finset.mem_filter.mp hcS).2]
  have hdd : dist d p ^ 2 = r ^ 2 := by rw [dist_comm, (Finset.mem_filter.mp hdS).2]
  exact c3_not_cospherical_four hgp
    (Finset.mem_filter.mp haS).1 (Finset.mem_filter.mp hbS).1
    (Finset.mem_filter.mp hcS).1 (Finset.mem_filter.mp hdS).1
    hab hac had hbc hbd hcd hda hdb hdc hdd

lemma c4_color_mult_le_three_mul_card
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    {r : ℝ} (hr : 0 < r) :
    (P.offDiag.filter (fun pq => dist pq.1 pq.2 = r)).card ≤ 3 * P.card := by
  have hsub : P.offDiag.filter (fun pq => dist pq.1 pq.2 = r) ⊆
      P.biUnion (fun p => (P.filter (fun q => dist p q = r)).image (fun q => (p, q))) := by
    intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image] at hpq ⊢
    exact ⟨pq.1, hpq.1.1, pq.2, ⟨hpq.1.2.1, hpq.2⟩, rfl⟩
  calc (P.offDiag.filter (fun pq => dist pq.1 pq.2 = r)).card
      ≤ (P.biUnion (fun p => (P.filter (fun q => dist p q = r)).image (fun q => (p, q)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, ((P.filter (fun q => dist p q = r)).image (fun q => (p, q))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, (P.filter (fun q => dist p q = r)).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ ≤ ∑ _p ∈ P, 3 :=
        Finset.sum_le_sum (fun _ _ => c4_color_degree_le_three hgp hr)
    _ = 3 * P.card := by simp only [Finset.sum_const, smul_eq_mul]; ring

lemma c4_exists_heavy_colors_of_linear_dist
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    {C : ℕ} (hC : 1 ≤ C) (hn : 2 ≤ P.card)
    (hlin : distinctDistances P ≤ C * P.card) :
    P.card - 2 ≤ 6 * ((P.offDiag.image (fun pq => dist pq.1 pq.2)).filter
      (fun r => P.card ≤ 2 * C * (P.offDiag.filter (fun pq => dist pq.1 pq.2 = r)).card)).card := by
  set D := P.offDiag.image (fun pq => dist pq.1 pq.2)
  set mult : ℝ → ℕ := fun r => (P.offDiag.filter (fun pq => dist pq.1 pq.2 = r)).card
  set H := D.filter (fun r => P.card ≤ 2 * C * mult r)
  set L := D.filter (fun r => ¬ P.card ≤ 2 * C * mult r)
  have hDcard : D.card = distinctDistances P := rfl
  have hsum_all : ∑ r ∈ D, mult r = P.card * (P.card - 1) := by
    have h1 : P.offDiag.card = ∑ r ∈ D, mult r := by
      simpa only [D, mult] using
        Finset.card_eq_sum_card_image (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist pq.1 pq.2) P.offDiag
    rw [← h1, Finset.offDiag_card]
    zify [hn]
    have h1n : 1 ≤ P.card := by omega
    rw [Nat.cast_sub h1n]
    have hle : P.card ≤ P.card * P.card := Nat.le_mul_self P.card
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hsplit : ∑ r ∈ D, mult r = (∑ r ∈ H, mult r) + (∑ r ∈ L, mult r) := by
    simpa only [H, L] using (Finset.sum_filter_add_sum_filter_not D (fun r => P.card ≤ 2 * C * mult r) mult).symm
  have hH_le : ∑ r ∈ H, mult r ≤ H.card * (3 * P.card) := by
    calc ∑ r ∈ H, mult r
        ≤ ∑ _r ∈ H, (3 * P.card) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrD : r ∈ D := (Finset.mem_filter.mp hr).1
          obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hrD
          exact c4_color_mult_le_three_mul_card hgp (dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2)
      _ = H.card * (3 * P.card) := by simp only [Finset.sum_const, smul_eq_mul]
  have hL_le : 2 * C * (∑ r ∈ L, mult r) ≤ C * P.card * P.card := by
    calc 2 * C * (∑ r ∈ L, mult r)
        = ∑ r ∈ L, (2 * C * mult r) := Finset.mul_sum L mult (2 * C)
      _ ≤ ∑ _r ∈ L, P.card := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hlt : ¬ P.card ≤ 2 * C * mult r := (Finset.mem_filter.mp hr).2
          omega
      _ = L.card * P.card := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ D.card * P.card := Nat.mul_le_mul_right P.card (Finset.card_filter_le D _)
      _ ≤ (C * P.card) * P.card := Nat.mul_le_mul_right P.card (hDcard ▸ hlin)
  have hmul : 2 * C * (P.card * (P.card - 1)) ≤ 2 * C * (H.card * (3 * P.card)) + C * P.card * P.card := by
    have hcomb : P.card * (P.card - 1) ≤ H.card * (3 * P.card) + ∑ r ∈ L, mult r := by omega
    have := Nat.mul_le_mul_left (2 * C) hcomb
    rw [Nat.mul_add] at this
    omega
  have hkey : C * P.card * (P.card - 2) ≤ C * P.card * (6 * H.card) := by
    zify [hn] at hmul ⊢
    have h1n : 1 ≤ P.card := by omega
    rw [Nat.cast_sub h1n] at hmul
    push_cast at hmul ⊢
    nlinarith
  exact Nat.le_of_mul_le_mul_left hkey (by positivity)

def c4_lorentzJ : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, 0, 1], ![0, -2, 0, 0], ![0, 0, -2, 0], ![1, 0, 0, 0]]

def c4_liftMat (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i => ![p i 0 ^ 2 + p i 1 ^ 2, p i 0, p i 1, 1]

lemma c4_lorentzJ_det : Matrix.det c4_lorentzJ = -4 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h0 : c4_lorentzJ 0 0 = 0 := rfl
  have h1 : c4_lorentzJ 0 1 = 0 := rfl
  have h2 : c4_lorentzJ 0 2 = 0 := rfl
  have h3 : c4_lorentzJ 0 3 = 1 := rfl
  rw [h0, h1, h2, h3]
  simp only [mul_zero, zero_mul, zero_add, mul_one, Matrix.det_fin_three, Matrix.submatrix_apply]
  have e00 : c4_lorentzJ (Fin.succ 0) (Fin.succAbove 3 0) = 0 := rfl
  have e01 : c4_lorentzJ (Fin.succ 0) (Fin.succAbove 3 1) = -2 := rfl
  have e02 : c4_lorentzJ (Fin.succ 0) (Fin.succAbove 3 2) = 0 := rfl
  have e10 : c4_lorentzJ (Fin.succ 1) (Fin.succAbove 3 0) = 0 := rfl
  have e11 : c4_lorentzJ (Fin.succ 1) (Fin.succAbove 3 1) = 0 := rfl
  have e12 : c4_lorentzJ (Fin.succ 1) (Fin.succAbove 3 2) = -2 := rfl
  have e20 : c4_lorentzJ (Fin.succ 2) (Fin.succAbove 3 0) = 1 := rfl
  have e21 : c4_lorentzJ (Fin.succ 2) (Fin.succAbove 3 1) = 0 := rfl
  have e22 : c4_lorentzJ (Fin.succ 2) (Fin.succAbove 3 2) = 0 := rfl
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  norm_num

lemma c4_distMat4_eq_mul (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    Matrix.of (fun i j : Fin 4 => dist (p i) (p j) ^ 2) =
      c4_liftMat p * c4_lorentzJ * (c4_liftMat p).transpose := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, c3_dist_sq_eq]
  have hL0 : ∀ k, c4_liftMat p k 0 = p k 0 ^ 2 + p k 1 ^ 2 := fun _ => rfl
  have hL1 : ∀ k, c4_liftMat p k 1 = p k 0 := fun _ => rfl
  have hL2 : ∀ k, c4_liftMat p k 2 = p k 1 := fun _ => rfl
  have hL3 : ∀ k, c4_liftMat p k 3 = 1 := fun _ => rfl
  have j00 : c4_lorentzJ 0 0 = 0 := rfl
  have j01 : c4_lorentzJ 0 1 = 0 := rfl
  have j02 : c4_lorentzJ 0 2 = 0 := rfl
  have j03 : c4_lorentzJ 0 3 = 1 := rfl
  have j10 : c4_lorentzJ 1 0 = 0 := rfl
  have j11 : c4_lorentzJ 1 1 = -2 := rfl
  have j12 : c4_lorentzJ 1 2 = 0 := rfl
  have j13 : c4_lorentzJ 1 3 = 0 := rfl
  have j20 : c4_lorentzJ 2 0 = 0 := rfl
  have j21 : c4_lorentzJ 2 1 = 0 := rfl
  have j22 : c4_lorentzJ 2 2 = -2 := rfl
  have j23 : c4_lorentzJ 2 3 = 0 := rfl
  have j30 : c4_lorentzJ 3 0 = 1 := rfl
  have j31 : c4_lorentzJ 3 1 = 0 := rfl
  have j32 : c4_lorentzJ 3 2 = 0 := rfl
  have j33 : c4_lorentzJ 3 3 = 0 := rfl
  simp only [hL0, hL1, hL2, hL3, j00, j01, j02, j03, j10, j11, j12, j13,
      j20, j21, j22, j23, j30, j31, j32, j33]
  ring

lemma c4_liftMat_det_ne_zero
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hmem : ∀ i, p i ∈ P) (hinj : Function.Injective p) :
    (c4_liftMat p).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow : ∀ i : Fin 4,
      (p i 0 ^ 2 + p i 1 ^ 2) * v 0 + p i 0 * v 1 + p i 1 * v 2 + v 3 = 0 := by
    intro i
    have hi := congr_fun hv_mul i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply] at hi
    have hL0 : c4_liftMat p i 0 = p i 0 ^ 2 + p i 1 ^ 2 := rfl
    have hL1 : c4_liftMat p i 1 = p i 0 := rfl
    have hL2 : c4_liftMat p i 2 = p i 1 := rfl
    have hL3 : c4_liftMat p i 3 = 1 := rfl
    rw [hL0, hL1, hL2, hL3] at hi
    linarith
  have h01 : p 0 ≠ p 1 := fun h => by have := hinj h; omega
  have h02 : p 0 ≠ p 2 := fun h => by have := hinj h; omega
  have h03 : p 0 ≠ p 3 := fun h => by have := hinj h; omega
  have h12 : p 1 ≠ p 2 := fun h => by have := hinj h; omega
  have h13 : p 1 ≠ p 3 := fun h => by have := hinj h; omega
  have h23 : p 2 ≠ p 3 := fun h => by have := hinj h; omega
  by_cases hv0 : v 0 = 0
  · have hlin : ∀ i : Fin 4, p i 0 * v 1 + p i 1 * v 2 + v 3 = 0 := by
      intro i; have := hrow i; rw [hv0] at this; linarith
    have he1 : (p 1 0 - p 0 0) * v 1 + (p 1 1 - p 0 1) * v 2 = 0 := by
      linarith [hlin 0, hlin 1]
    have he2 : (p 2 0 - p 0 0) * v 1 + (p 2 1 - p 0 1) * v 2 = 0 := by
      linarith [hlin 0, hlin 2]
    have hcross := c3_cross_ne_zero_of_inGeneralPosition hgp (hmem 0) (hmem 1) (hmem 2) h01 h02 h12
    have hv1 : v 1 = 0 := by
      have hmul : ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) * v 1 = 0 := by
        linear_combination (p 2 1 - p 0 1) * he1 - (p 1 1 - p 0 1) * he2
      rcases mul_eq_zero.mp hmul with hc | h1
      · exact absurd (sub_eq_zero.mp hc) hcross
      · exact h1
    have hv2 : v 2 = 0 := by
      have hmul : ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) * v 2 = 0 := by
        linear_combination (p 1 0 - p 0 0) * he2 - (p 2 0 - p 0 0) * he1
      rcases mul_eq_zero.mp hmul with hc | h2
      · exact absurd (sub_eq_zero.mp hc) hcross
      · exact h2
    have hv3 : v 3 = 0 := by
      have := hlin 0; rw [hv1, hv2] at this; linarith
    apply hv_ne
    funext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
  · set cx : ℝ := -v 1 / (2 * v 0)
    set cy : ℝ := -v 2 / (2 * v 0)
    set center : EuclideanSpace ℝ (Fin 2) := c3_mkPt cx cy
    set r2 : ℝ := (v 1 ^ 2 + v 2 ^ 2 - 4 * v 0 * v 3) / (4 * v 0 ^ 2)
    have h2v0 : (2 * v 0 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hv0
    have h4v02 : (4 * v 0 ^ 2 : ℝ) ≠ 0 := by positivity
    have hcx : 2 * v 0 * cx = -v 1 := by simp only [cx]; exact mul_div_cancel₀ (-v 1) h2v0
    have hcy : 2 * v 0 * cy = -v 2 := by simp only [cy]; exact mul_div_cancel₀ (-v 2) h2v0
    have hr2 : 4 * v 0 ^ 2 * r2 = v 1 ^ 2 + v 2 ^ 2 - 4 * v 0 * v 3 := by
      simp only [r2]; exact mul_div_cancel₀ _ h4v02
    have hdist : ∀ i : Fin 4, dist (p i) center ^ 2 = r2 := by
      intro i
      apply mul_left_cancel₀ h4v02
      rw [c3_dist_sq_eq, c3_mkPt_zero, c3_mkPt_one, hr2]
      have hi := hrow i
      have hsq : 4 * v 0 ^ 2 * ((p i 0 - cx) ^ 2 + (p i 1 - cy) ^ 2) =
          (2 * v 0 * p i 0 - 2 * v 0 * cx) ^ 2 + (2 * v 0 * p i 1 - 2 * v 0 * cy) ^ 2 := by ring
      rw [hsq, hcx, hcy]
      linear_combination 4 * v 0 * hi
    exact c3_not_cospherical_four hgp (hmem 0) (hmem 1) (hmem 2) (hmem 3)
      h01 h02 h03 h12 h13 h23 (hdist 0) (hdist 1) (hdist 2) (hdist 3)

lemma c4_distMat4_det_neg
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    (p : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hmem : ∀ i, p i ∈ P) (hinj : Function.Injective p) :
    Matrix.det (Matrix.of fun i j : Fin 4 => dist (p i) (p j) ^ 2) < 0 := by
  rw [c4_distMat4_eq_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, c4_lorentzJ_det]
  have hne := c4_liftMat_det_ne_zero hgp p hmem hinj
  have hsq : 0 < (c4_liftMat p).det ^ 2 := sq_pos_of_ne_zero hne
  nlinarith

lemma c4_toC_zero : c2_toC 0 = 0 := by
  have h := c2_toC_sub 0 0
  simp only [sub_self] at h
  exact h

lemma c4_toC_neg (x : EuclideanSpace ℝ (Fin 2)) : c2_toC (-x) = -c2_toC x := by
  have h := c2_toC_sub 0 x
  rw [zero_sub, c4_toC_zero, zero_sub] at h
  exact h

lemma c4_toC_add (x y : EuclideanSpace ℝ (Fin 2)) : c2_toC (x + y) = c2_toC x + c2_toC y := by
  have h := c2_toC_sub x (-y)
  rw [sub_neg_eq_add, c4_toC_neg, sub_neg_eq_add] at h
  exact h

lemma c4_shared_base_parallelogram
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanGeometry.InGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    {v0 v1 v2 v3 : EuclideanSpace ℝ (Fin 2)}
    (h0 : v0 ∈ P) (h1 : v1 ∈ P) (h2 : v2 ∈ P) (h3 : v3 ∈ P)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hd1 : dist v0 v1 = dist v3 v2) (hd2 : dist v0 v2 = dist v3 v1) :
    v0 + v3 = v1 + v2 := by
  set z0 : ℂ := c2_toC v0
  set z1 : ℂ := c2_toC v1
  set z2 : ℂ := c2_toC v2
  set z3 : ℂ := c2_toC v3
  set m : ℂ := (z1 + z2) / 2
  set w : ℂ := (z2 - z1) / 2
  have hw : w ≠ 0 := by
    intro h
    have hsub : z2 - z1 = 0 := by
      have := congr_arg (· * 2) h
      simp only [w, div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), zero_mul] at this
      exact this
    exact h12 (c2_toC_injective (sub_eq_zero.mp hsub).symm)
  set a : ℂ := (z0 - m) / w
  set b : ℂ := (z3 - m) / w
  have h0m : z0 - m = w * a := by simp only [a]; exact (mul_div_cancel₀ _ hw).symm
  have h3m : z3 - m = w * b := by simp only [b]; exact (mul_div_cancel₀ _ hw).symm
  have hz1m : z1 - m = -w := by simp only [m, w]; ring
  have hz2m : z2 - m = w := by simp only [m, w]; ring
  have hz01 : z0 - z1 = w * (a + 1) := by linear_combination h0m - hz1m
  have hz02 : z0 - z2 = w * (a - 1) := by linear_combination h0m - hz2m
  have hz31 : z3 - z1 = w * (b + 1) := by linear_combination h3m - hz1m
  have hz32 : z3 - z2 = w * (b - 1) := by linear_combination h3m - hz2m
  have hw_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have heq1 : Complex.normSq (a + 1) = Complex.normSq (b - 1) := by
    have hmul : Complex.normSq w * Complex.normSq (a + 1) =
        Complex.normSq w * Complex.normSq (b - 1) := by
      rw [← Complex.normSq_mul, ← Complex.normSq_mul, ← hz01, ← hz32,
          c2_normSq_toC_sub, c2_normSq_toC_sub, hd1]
    exact mul_left_cancel₀ (ne_of_gt hw_pos) hmul
  have heq2 : Complex.normSq (a - 1) = Complex.normSq (b + 1) := by
    have hmul : Complex.normSq w * Complex.normSq (a - 1) =
        Complex.normSq w * Complex.normSq (b + 1) := by
      rw [← Complex.normSq_mul, ← Complex.normSq_mul, ← hz02, ← hz31,
          c2_normSq_toC_sub, c2_normSq_toC_sub, hd2]
    exact mul_left_cancel₀ (ne_of_gt hw_pos) hmul
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, add_zero, sub_zero] at heq1 heq2
  have hre : b.re = -a.re := by linarith
  have him_sq : b.im * b.im = a.im * a.im := by nlinarith
  by_cases him : b.im = -a.im
  · have hba : b = -a := by
      apply Complex.ext
      · simp only [Complex.neg_re, hre]
      · simp only [Complex.neg_im, him]
    have hzsum : z0 + z3 = z1 + z2 := by
      rw [hba] at h3m
      have h2m : z0 + z3 = 2 * m := by linear_combination h0m + h3m
      rw [h2m]; simp only [m]; ring
    apply c2_toC_injective
    rw [c4_toC_add, c4_toC_add]
    exact hzsum
  · exfalso
    have him_eq : b.im = a.im := by
      have hfac : (b.im - a.im) * (b.im + a.im) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · linarith
      · exact absurd (by linarith : b.im = -a.im) him
    have ha_im_ne : a.im ≠ 0 := by
      intro h0im
      apply him
      rw [him_eq, h0im, neg_zero]
    set t : ℝ := (Complex.normSq a - 1) / (2 * a.im)
    set cC : ℂ := m + w * (Complex.I * (t : ℂ))
    set center : EuclideanSpace ℝ (Fin 2) := c2_ofC cC
    set r2 : ℝ := Complex.normSq w * (1 + t ^ 2)
    have htc : c2_toC center = cC := c2_toC_ofC cC
    have hd_z1 : dist v1 center ^ 2 = r2 := by
      rw [← c2_normSq_toC_sub, htc]
      have hdiff : z1 - cC = w * (-1 - Complex.I * (t : ℂ)) := by
        simp only [cC]; linear_combination hz1m
      rw [hdiff, Complex.normSq_mul]
      congr 1
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hd_z2 : dist v2 center ^ 2 = r2 := by
      rw [← c2_normSq_toC_sub, htc]
      have hdiff : z2 - cC = w * (1 - Complex.I * (t : ℂ)) := by
        simp only [cC]; linear_combination hz2m
      rw [hdiff, Complex.normSq_mul]
      congr 1
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have ht_eq : 2 * a.im * t = Complex.normSq a - 1 := by
      simp only [t]
      exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha_im_ne)
    have hd_z0 : dist v0 center ^ 2 = r2 := by
      rw [← c2_normSq_toC_sub, htc]
      have hdiff : z0 - cC = w * (a - Complex.I * (t : ℂ)) := by
        simp only [cC]; linear_combination h0m
      rw [hdiff, Complex.normSq_mul]
      congr 1
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at ht_eq ⊢
      linear_combination -ht_eq
    have hd_z3 : dist v3 center ^ 2 = r2 := by
      rw [← c2_normSq_toC_sub, htc]
      have hdiff : z3 - cC = w * (b - Complex.I * (t : ℂ)) := by
        simp only [cC]; linear_combination h3m
      rw [hdiff, Complex.normSq_mul]
      congr 1
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at ht_eq ⊢
      rw [hre, him_eq]
      linear_combination -ht_eq
    exact c3_not_cospherical_four hgp h0 h1 h2 h3 h01 h02 h03 h12 h13 h23 hd_z0 hd_z1 hd_z2 hd_z3

lemma c5_additiveEnergy_eq_sub_card (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    c2_additiveEnergy P =
      (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
        (fun x => c2_toC x.1.1 - c2_toC x.1.2 = c2_toC x.2.1 - c2_toC x.2.2)).card := by
  unfold c2_additiveEnergy
  refine Finset.card_bij (fun x _ => ((x.1.1, x.2.1), (x.2.2, x.1.2))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    refine ⟨⟨⟨hx.1.1.1, hx.1.2.1⟩, ⟨hx.1.2.2, hx.1.1.2⟩⟩, ?_⟩
    have hsub : x.1.1 - x.2.1 = x.2.2 - x.1.2 := by
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hx.2, add_comm])
    rw [← c2_toC_sub, ← c2_toC_sub, hsub]
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rcases x with ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
    rcases y with ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
    simp only [Prod.mk.injEq] at hxy ⊢
    exact ⟨⟨hxy.1.1, hxy.2.2⟩, ⟨hxy.1.2, hxy.2.1⟩⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_product] at hy
    refine ⟨((y.1.1, y.2.2), (y.1.2, y.2.1)), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨hy.1.1.1, hy.1.2.2⟩, ⟨hy.1.1.2, hy.1.2.1⟩⟩, ?_⟩
    have hsub : y.1.1 - y.1.2 = y.2.1 - y.2.2 := by
      apply c2_toC_injective
      rw [c2_toC_sub, c2_toC_sub]
      exact hy.2
    have hadd : y.1.1 + y.2.2 = y.2.1 + y.1.2 := sub_eq_sub_iff_add_eq_add.mp hsub
    rw [hadd, add_comm]

lemma c5_twisted_energy_le_addEnergy_of_ne_zero (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (ω : ℂ) (hω : ω ≠ 0) :
    c2_twistedAdditiveEnergy P ω ≤ c2_additiveEnergy P := by
  classical
  let D : Finset ℂ := (P ×ˢ P).image (fun ab => c2_toC ab.1 - c2_toC ab.2)
  let U : Finset ℂ := D ∪ D.image (fun v => ω * v)
  let f : ℂ → ℕ := fun v => ((P ×ˢ P).filter (fun ab => c2_toC ab.1 - c2_toC ab.2 = v)).card
  let g : ℂ → ℕ := fun v => ((P ×ˢ P).filter (fun ab => ω * (c2_toC ab.1 - c2_toC ab.2) = v)).card
  have htw : c2_twistedAdditiveEnergy P ω = ∑ v ∈ U, f v * g v := by
    unfold c2_twistedAdditiveEnergy
    have hfilt :
        ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun x => c2_toC x.2.1 - ω * c2_toC x.1.1 = c2_toC x.2.2 - ω * c2_toC x.1.2) =
        ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun x => c2_toC x.2.1 - c2_toC x.2.2 = ω * (c2_toC x.1.1 - c2_toC x.1.2)) := by
      ext x
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor <;> intro h <;> linear_combination h
    rw [hfilt]
    have hcard :
        (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun x => c2_toC x.2.1 - c2_toC x.2.2 = ω * (c2_toC x.1.1 - c2_toC x.1.2))).card =
        ∑ v ∈ U, (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun x => c2_toC x.2.1 - c2_toC x.2.2 = v ∧
            ω * (c2_toC x.1.1 - c2_toC x.1.2) = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · intro hx
          refine ⟨c2_toC x.2.1 - c2_toC x.2.2, ?_, hx.1, rfl, hx.2.symm⟩
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨x.2, (Finset.mem_product.mp hx.1).2, rfl⟩)
        · rintro ⟨v, _, hx1, h1, h2⟩
          exact ⟨hx1, h1.trans h2.symm⟩
      · intro v _ w _ hvw
        refine Finset.disjoint_left.mpr ?_
        intro x hxv hxw
        simp only [Finset.mem_filter] at hxv hxw
        exact hvw (hxv.2.1.symm.trans hxw.2.1)
    rw [hcard]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hprod :
        (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun x => c2_toC x.2.1 - c2_toC x.2.2 = v ∧
            ω * (c2_toC x.1.1 - c2_toC x.1.2) = v)) =
        ((P ×ˢ P).filter (fun ab => ω * (c2_toC ab.1 - c2_toC ab.2) = v)) ×ˢ
        ((P ×ˢ P).filter (fun ab => c2_toC ab.1 - c2_toC ab.2 = v)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hprod, Finset.card_product, mul_comm]
  have hadd_f : c2_additiveEnergy P = ∑ v ∈ U, f v ^ 2 := by
    rw [c5_additiveEnergy_eq_sub_card]
    have hcard :
        (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun x => c2_toC x.1.1 - c2_toC x.1.2 = c2_toC x.2.1 - c2_toC x.2.2)).card =
        ∑ v ∈ U, (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun x => c2_toC x.1.1 - c2_toC x.1.2 = v ∧
            c2_toC x.2.1 - c2_toC x.2.2 = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · intro hx
          refine ⟨c2_toC x.1.1 - c2_toC x.1.2, ?_, hx.1, rfl, hx.2.symm⟩
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨x.1, (Finset.mem_product.mp hx.1).1, rfl⟩)
        · rintro ⟨v, _, hx1, h1, h2⟩
          exact ⟨hx1, h1.trans h2.symm⟩
      · intro v _ w _ hvw
        refine Finset.disjoint_left.mpr ?_
        intro x hxv hxw
        simp only [Finset.mem_filter] at hxv hxw
        exact hvw (hxv.2.1.symm.trans hxw.2.1)
    rw [hcard]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hprod :
        (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun x => c2_toC x.1.1 - c2_toC x.1.2 = v ∧
            c2_toC x.2.1 - c2_toC x.2.2 = v)) =
        ((P ×ˢ P).filter (fun ab => c2_toC ab.1 - c2_toC ab.2 = v)) ×ˢ
        ((P ×ˢ P).filter (fun ab => c2_toC ab.1 - c2_toC ab.2 = v)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hprod, Finset.card_product, sq]
  have hadd_g : ∑ v ∈ U, g v ^ 2 = c2_additiveEnergy P := by
    have hsub1 : ∑ v ∈ U, g v ^ 2 = ∑ v ∈ D.image (fun v => ω * v), g v ^ 2 := by
      symm
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro v _ hv
      have h0 : g v = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
        intro ab hab hEq
        apply hv
        exact Finset.mem_image.mpr ⟨c2_toC ab.1 - c2_toC ab.2,
          Finset.mem_image.mpr ⟨ab, hab, rfl⟩, hEq⟩
      simp [h0]
    have hsub2 : ∑ v ∈ U, f v ^ 2 = ∑ v ∈ D, f v ^ 2 := by
      symm
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro v _ hv
      have h0 : f v = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
        intro ab hab hEq
        apply hv
        exact Finset.mem_image.mpr ⟨ab, hab, hEq⟩
      simp [h0]
    rw [hsub1, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hω h)]
    rw [hadd_f, hsub2]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfg : g (ω * v) = f v := by
      dsimp only [f, g]
      congr 1
      ext ab
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      exact ⟨fun h => mul_left_cancel₀ hω h, fun h => congrArg (ω * ·) h⟩
    rw [hfg]
  have hcs : (∑ v ∈ U, f v * g v) ^ 2 ≤ (∑ v ∈ U, f v ^ 2) * ∑ v ∈ U, g v ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq U f g
  rw [← htw, ← hadd_f, hadd_g, ← sq] at hcs
  nlinarith

lemma c5_twisted_energy_le_addEnergy (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    c2_twistedAdditiveEnergy P ζ ≤ c2_additiveEnergy P := by
  have hne : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hζ
    norm_num at hζ
  exact c5_twisted_energy_le_addEnergy_of_ne_zero P ζ hne
