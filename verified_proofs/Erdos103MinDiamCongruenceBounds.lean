import Mathlib

/-!
# Erdős Problem #103 — Minimum-Diameter Separated-Point Congruence Classes, Rigidity Obstructions & Continuous-Flex Bounds

Standalone Mathlib-only formalization of **88 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #103**:

> Let $h(n)$ count the number of pairwise incongruent $1$-separated $n$-point sets in
> $\mathbb{R}^2$ achieving the minimum possible diameter. Is it true that $h(n) \to \infty$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Isometry-Invariant `sqDistSum` & Minimiser Infrastructure** (`c1_le_h_of_finset`,
   `c3_h_eq_top_of_sqDistSum_inj_family`, `c4_congruent_sqDistSum_eq`, `c4_le_h_of_sqDistSum_inj`).
2. **Local Continuous-Flex Sufficiency Theorems (`h n = ⊤`)** (`c4_h_eq_top_of_non_saturated`,
   `c4_h_eq_top_of_rattler`, `c4_h_eq_top_of_non_diam_unit_deg_le_two`, `c4_h_eq_top_of_arc_flex`,
   `c4_h_eq_top_of_unique_diam_partner_and_unit_deg_le_one`).
3. **Rigid-Minimiser Degree & Packing Obstructions** (`c4_saturated_of_rigid`,
   `c4_three_unit_neighbors_of_non_diam`, `c4_two_unit_neighbors_of_unique_diam`,
   `c4_no_four_equidistant_unit_in_R2`, `c5_card_circle_one_separated_le`,
   `c5_sum_dist_sq_centroid`, `c5_sqDistSum_subset_shift`).
-/

namespace Metric

/-- A set `s` is `ε`-separated (non-strict) if distinct points have `edist` at least `ε`. -/
def IsSeparated' {α : Type*} [EMetricSpace α] (ε : ENNReal) (s : Set α) : Prop :=
  s.Pairwise fun x y => ε ≤ edist x y

end Metric

namespace Erdos103

open Filter

def separatedSets (n : ℕ) : Set (Finset (EuclideanSpace ℝ (Fin 2))) :=
  {B | B.card = n ∧ Metric.IsSeparated' 1 (B : Set (EuclideanSpace ℝ (Fin 2)))}

def IsMinimiser (n : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  A ∈ separatedSets n ∧
    IsMinOn (fun B : Finset (EuclideanSpace ℝ (Fin 2)) => Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))))
      (separatedSets n) A

def Congruent (A B : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2), f '' A = B

noncomputable def h (n : ℕ) : ℕ∞ :=
  ⨆ (S : Finset (Finset (EuclideanSpace ℝ (Fin 2))))
    (_ : (∀ A ∈ S, IsMinimiser n A) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B), (S.card : ℕ∞)

end Erdos103

set_option linter.unusedVariables false


lemma c1_le_h_of_finset (n : ℕ) (S : Finset (Finset (EuclideanSpace ℝ (Fin 2))))
    (hmin : ∀ A ∈ S, Erdos103.IsMinimiser n A)
    (hincong : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬Erdos103.Congruent A B) :
    (S.card : ℕ∞) ≤ Erdos103.h n := by
  unfold Erdos103.h
  exact le_iSup_of_le S (le_iSup_of_le ⟨hmin, hincong⟩ le_rfl)

lemma c1_tendsto_h_top_of_forall_exists_finset
    (hgap : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ S : Finset (Finset (EuclideanSpace ℝ (Fin 2))),
        M ≤ S.card ∧
        (∀ A ∈ S, Erdos103.IsMinimiser n A) ∧
        (∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬Erdos103.Congruent A B)) :
    Filter.Tendsto Erdos103.h Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro M
  rcases hgap (M + 1) with ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨S, hcard, hmin, hincong⟩
  have hle := c1_le_h_of_finset n S hmin hincong
  have hlt : (M : ℕ∞) < ((M + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.lt_succ_self M
  exact lt_of_lt_of_le hlt (le_trans (by exact_mod_cast hcard) hle)

lemma c2_h_eq_top_of_forall_nat_le (n : ℕ) (h : ∀ k : ℕ, (k : ℕ∞) ≤ Erdos103.h n) :
    Erdos103.h n = ⊤ := by
  cases hx : Erdos103.h n with
  | top => rfl
  | coe m =>
    have hle := h (m + 1)
    rw [hx] at hle
    have hnat : m + 1 ≤ m := Nat.cast_le.mp hle
    omega

lemma c2_tendsto_h_top_of_eventually_eq_top
    (h : ∀ᶠ n in Filter.atTop, Erdos103.h n = ⊤) :
    Filter.Tendsto Erdos103.h Filter.atTop (nhds ⊤) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro M
  filter_upwards [h] with n hn
  rw [hn]
  exact WithTop.coe_lt_top M

lemma c2_congruent_symm {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : Erdos103.Congruent A B) : Erdos103.Congruent B A := by
  rcases h with ⟨f, hf⟩
  refine ⟨f.symm, ?_⟩
  rw [← hf, Set.image_image]
  simp

lemma c2_congruent_trans {A B C : Finset (EuclideanSpace ℝ (Fin 2))}
    (h1 : Erdos103.Congruent A B) (h2 : Erdos103.Congruent B C) :
    Erdos103.Congruent A C := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  refine ⟨f.trans g, ?_⟩
  change (g ∘ f) '' (A : Set _) = (C : Set _)
  rw [Set.image_comp, hf, hg]

lemma c2_congruent_diam_eq {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : Erdos103.Congruent A B) :
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases h with ⟨f, hf⟩
  rw [← hf, f.isometry.diam_image]

lemma c3_congruent_card_eq {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : Erdos103.Congruent A B) : A.card = B.card := by
  rcases h with ⟨f, hf⟩
  have h1 : (A.image f : Set (EuclideanSpace ℝ (Fin 2))) = (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [Finset.coe_image] using hf
  have h2 : A.image f = B := Finset.coe_injective h1
  rw [← h2, Finset.card_image_of_injective _ f.injective]

lemma c3_congruent_separatedSets {n : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : Erdos103.Congruent A B) (hA : A ∈ Erdos103.separatedSets n) :
    B ∈ Erdos103.separatedSets n := by
  rcases hA with ⟨hcard, hsep⟩
  refine ⟨by rw [← c3_congruent_card_eq h, hcard], ?_⟩
  rcases h with ⟨f, hf⟩
  rw [← hf]
  intro x hx y hy hne
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun heq => hne (congrArg f heq)
  rw [f.isometry.edist_eq]
  exact hsep ha hb hab

lemma c3_isMinimiser_diam_eq {n : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos103.IsMinimiser n A) (hB : Erdos103.IsMinimiser n B) :
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) :=
  le_antisymm (hA.2 hB.1) (hB.2 hA.1)

lemma c3_isSeparated_iff_dist (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Metric.IsSeparated' (1 : ENNReal) (A : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (1 : ℝ) ≤ dist x y := by
  constructor
  · intro h x hx y hy hne
    have h1 : (1 : ENNReal) ≤ edist x y := h hx hy hne
    rw [edist_dist] at h1
    rw [← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h1
  · intro h x hx y hy hne
    have h1 : (1 : ℝ) ≤ dist x y := h x hx y hy hne
    rw [edist_dist, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1

noncomputable def c3_distSet (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ℝ :=
  (A ×ˢ A).image (fun pq => dist pq.1 pq.2)

lemma c3_mem_distSet {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) :
    dist p q ∈ c3_distSet A :=
  Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

lemma c3_congruent_distSet_eq {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : Erdos103.Congruent A B) : c3_distSet A = c3_distSet B := by
  rcases h with ⟨f, hf⟩
  have hmem : ∀ x, x ∈ B ↔ ∃ a ∈ A, f a = x := by
    intro x
    have hx : x ∈ (B : Set _) ↔ x ∈ f '' (A : Set _) := by rw [hf]
    simpa [Set.mem_image] using hx
  ext d
  simp only [c3_distSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    refine ⟨f a, f b, ⟨(hmem (f a)).mpr ⟨a, ha, rfl⟩, (hmem (f b)).mpr ⟨b, hb, rfl⟩⟩, ?_⟩
    exact f.isometry.dist_eq a b
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    rcases (hmem x).mp hx with ⟨a, ha, rfl⟩
    rcases (hmem y).mp hy with ⟨b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, (f.isometry.dist_eq a b).symm⟩

noncomputable def c4_sqDistSum (A : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ A, (dist x y) ^ 2

lemma c4_congruent_sqDistSum_eq {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : Erdos103.Congruent A B) : c4_sqDistSum A = c4_sqDistSum B := by
  rcases h with ⟨f, hf⟩
  have hB : A.image f = B := Finset.coe_injective (by simpa [Finset.coe_image] using hf)
  rw [← hB]
  unfold c4_sqDistSum
  rw [Finset.sum_image (fun x _ y _ hxy => f.injective hxy)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun u _ v _ huv => f.injective huv)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [f.isometry.dist_eq]

lemma c4_sqDistSum_insert {B : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ B) :
    c4_sqDistSum (insert x B) = c4_sqDistSum B + 2 * ∑ q ∈ B, (dist x q) ^ 2 := by
  unfold c4_sqDistSum
  rw [Finset.sum_insert hx]
  rw [Finset.sum_insert hx]
  have hxx : (dist x x) ^ 2 = 0 := by simp
  rw [hxx, zero_add]
  have hinner : ∑ y ∈ B, ∑ z ∈ insert x B, (dist y z) ^ 2 =
      ∑ y ∈ B, ((dist y x) ^ 2 + ∑ z ∈ B, (dist y z) ^ 2) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_insert hx]
  rw [hinner, Finset.sum_add_distrib]
  have hsymm : ∑ y ∈ B, (dist y x) ^ 2 = ∑ q ∈ B, (dist x q) ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [dist_comm]
  rw [hsymm]
  ring

lemma c2_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma c2_sum_apply_fin2 (B : Finset (EuclideanSpace ℝ (Fin 2))) (i : Fin 2) :
    (∑ q ∈ B, q) i = ∑ q ∈ B, q i := by
  induction B using Finset.cons_induction with
  | empty => rfl
  | cons a s h ih => simp only [Finset.sum_cons, PiLp.add_apply, ih]

lemma c2_quadrant_circle_card_le
    (c : EuclideanSpace ℝ (Fin 2)) (r s0 s1 : ℝ) (hr : 0 ≤ r)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) :
    ∀ k : ℕ, ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      Q.card = k →
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → (1 : ℝ) ≤ dist p q) →
      (∀ p ∈ Q, dist p c = r) →
      (∀ p ∈ Q, 0 ≤ s0 * (p 0 - c 0) ∧ 0 ≤ s1 * (p 1 - c 1)) →
      ∀ p0 ∈ Q, (∀ p ∈ Q, s0 * (p0 0 - c 0) ≤ s0 * (p 0 - c 0)) →
      (Q.card : ℝ) - 1 ≤ (r - s0 * (p0 0 - c 0)) + s1 * (p0 1 - c 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Q hcard hsep hcirc hquad p0 hp0 hmin
    have hxy0 : (s0 * (p0 0 - c 0)) ^ 2 + (s1 * (p0 1 - c 1)) ^ 2 = r ^ 2 := by
      have hd := c2_dist_sq_eq p0 c
      rw [hcirc p0 hp0] at hd
      rw [mul_pow, mul_pow, hs0, hs1, one_mul, one_mul, ← hd]
    have hq0 := hquad p0 hp0
    have hx0_le : s0 * (p0 0 - c 0) ≤ r := by
      nlinarith [sq_nonneg (s1 * (p0 1 - c 1))]
    by_cases hne : (Q.erase p0).Nonempty
    · obtain ⟨p1, hp1_mem, hp1_min⟩ :=
        Finset.exists_min_image (Q.erase p0) (fun p => s0 * (p 0 - c 0)) hne
      have hp1Q : p1 ∈ Q := Finset.mem_of_mem_erase hp1_mem
      have hp1_ne : p1 ≠ p0 := Finset.ne_of_mem_erase hp1_mem
      have hcard' : (Q.erase p0).card < k := by
        rw [Finset.card_erase_of_mem hp0, hcard]
        have : 0 < Q.card := Finset.card_pos.mpr ⟨p0, hp0⟩
        omega
      have hIH := ih (Q.erase p0).card hcard' (Q.erase p0) rfl
        (fun p hp q hq hpq => hsep p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq)
        (fun p hp => hcirc p (Finset.mem_of_mem_erase hp))
        (fun p hp => hquad p (Finset.mem_of_mem_erase hp))
        p1 hp1_mem hp1_min
      have hxy1 : (s0 * (p1 0 - c 0)) ^ 2 + (s1 * (p1 1 - c 1)) ^ 2 = r ^ 2 := by
        have hd := c2_dist_sq_eq p1 c
        rw [hcirc p1 hp1Q] at hd
        rw [mul_pow, mul_pow, hs0, hs1, one_mul, one_mul, ← hd]
      have hq1 := hquad p1 hp1Q
      have hx_le : s0 * (p0 0 - c 0) ≤ s0 * (p1 0 - c 0) := hmin p1 hp1Q
      have hy_le : s1 * (p1 1 - c 1) ≤ s1 * (p0 1 - c 1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx_le) (add_nonneg hq1.1 hq0.1)]
      have hdist_sq : 1 ≤ (s0 * (p1 0 - c 0) - s0 * (p0 0 - c 0)) ^ 2 +
          (s1 * (p0 1 - c 1) - s1 * (p1 1 - c 1)) ^ 2 := by
        have h1 : (1 : ℝ) ≤ dist p1 p0 := hsep p1 hp1Q p0 hp0 hp1_ne
        have hd := c2_dist_sq_eq p1 p0
        have h1sq : (1 : ℝ) ≤ dist p1 p0 ^ 2 := by nlinarith
        have hrel : (s0 * (p1 0 - c 0) - s0 * (p0 0 - c 0)) ^ 2 +
            (s1 * (p0 1 - c 1) - s1 * (p1 1 - c 1)) ^ 2 =
            s0 ^ 2 * (p1 0 - p0 0) ^ 2 + s1 ^ 2 * (p1 1 - p0 1) ^ 2 := by ring
        rw [hrel, hs0, hs1, one_mul, one_mul, ← hd]
        exact h1sq
      have hstep : 1 ≤ (s0 * (p1 0 - c 0) - s0 * (p0 0 - c 0)) +
          (s1 * (p0 1 - c 1) - s1 * (p1 1 - c 1)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx_le) (sub_nonneg.mpr hy_le)]
      have hce : ((Q.erase p0).card : ℝ) = (Q.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hp0]
        have hpos : 1 ≤ Q.card := Finset.one_le_card.mpr ⟨p0, hp0⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hQcard : Q.card = 1 := by
        have h0 := Finset.card_erase_of_mem hp0
        rw [hne, Finset.card_empty] at h0
        have hpos : 1 ≤ Q.card := Finset.one_le_card.mpr ⟨p0, hp0⟩
        omega
      rw [hQcard]
      norm_num
      linarith

lemma c2_quadrant_card_le_two_mul_add_one
    (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → (1 : ℝ) ≤ dist p q)
    (c : EuclideanSpace ℝ (Fin 2)) (r s0 s1 : ℝ) (hr : 0 ≤ r)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1)
    (hcirc : ∀ p ∈ Q, dist p c = r)
    (hquad : ∀ p ∈ Q, 0 ≤ s0 * (p 0 - c 0) ∧ 0 ≤ s1 * (p 1 - c 1)) :
    (Q.card : ℝ) ≤ 2 * r + 1 := by
  by_cases hne : Q.Nonempty
  · obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image Q (fun p => s0 * (p 0 - c 0)) hne
    have hbound := c2_quadrant_circle_card_le c r s0 s1 hr hs0 hs1 Q.card Q rfl
      hsep hcirc hquad p0 hp0 hmin
    have hxy0 : (s0 * (p0 0 - c 0)) ^ 2 + (s1 * (p0 1 - c 1)) ^ 2 = r ^ 2 := by
      have hd := c2_dist_sq_eq p0 c
      rw [hcirc p0 hp0] at hd
      rw [mul_pow, mul_pow, hs0, hs1, one_mul, one_mul, ← hd]
    have hq0 := hquad p0 hp0
    have hy0_le : s1 * (p0 1 - c 1) ≤ r := by
      nlinarith [sq_nonneg (s0 * (p0 0 - c 0))]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    linarith

lemma c2_circle_separated_card_le
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (1 : ℝ) ≤ dist p q)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 ≤ r)
    (hcirc : ∀ p ∈ S, dist p c = r) :
    (S.card : ℝ) ≤ 8 * r + 4 := by
  let Qpp := S.filter (fun p => 0 ≤ (1 : ℝ) * (p 0 - c 0) ∧ 0 ≤ (1 : ℝ) * (p 1 - c 1))
  let Qpm := S.filter (fun p => 0 ≤ (1 : ℝ) * (p 0 - c 0) ∧ 0 ≤ (-1 : ℝ) * (p 1 - c 1))
  let Qmp := S.filter (fun p => 0 ≤ (-1 : ℝ) * (p 0 - c 0) ∧ 0 ≤ (1 : ℝ) * (p 1 - c 1))
  let Qmm := S.filter (fun p => 0 ≤ (-1 : ℝ) * (p 0 - c 0) ∧ 0 ≤ (-1 : ℝ) * (p 1 - c 1))
  have hsub : S ⊆ Qpp ∪ Qpm ∪ Qmp ∪ Qmm := by
    intro p hp
    simp only [Finset.mem_union, Qpp, Qpm, Qmp, Qmm, Finset.mem_filter]
    rcases le_total 0 (p 0 - c 0) with hx | hx <;> rcases le_total 0 (p 1 - c 1) with hy | hy
    · left; left; left; exact ⟨hp, by linarith, by linarith⟩
    · left; left; right; exact ⟨hp, by linarith, by linarith⟩
    · left; right; exact ⟨hp, by linarith, by linarith⟩
    · right; exact ⟨hp, by linarith, by linarith⟩
  have hcard : S.card ≤ Qpp.card + Qpm.card + Qmp.card + Qmm.card := by
    calc S.card
        ≤ (Qpp ∪ Qpm ∪ Qmp ∪ Qmm).card := Finset.card_le_card hsub
      _ ≤ (Qpp ∪ Qpm ∪ Qmp).card + Qmm.card := Finset.card_union_le _ _
      _ ≤ ((Qpp ∪ Qpm).card + Qmp.card) + Qmm.card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ ((Qpp.card + Qpm.card) + Qmp.card) + Qmm.card := by
          gcongr; exact Finset.card_union_le _ _
      _ = Qpp.card + Qpm.card + Qmp.card + Qmm.card := by omega
  have hpp : (Qpp.card : ℝ) ≤ 2 * r + 1 :=
    c2_quadrant_card_le_two_mul_add_one Qpp
      (fun p hp q hq hpq => hsep p (Finset.mem_of_mem_filter p hp) q (Finset.mem_of_mem_filter q hq) hpq)
      c r 1 1 hr (by norm_num) (by norm_num)
      (fun p hp => hcirc p (Finset.mem_of_mem_filter p hp))
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hpm : (Qpm.card : ℝ) ≤ 2 * r + 1 :=
    c2_quadrant_card_le_two_mul_add_one Qpm
      (fun p hp q hq hpq => hsep p (Finset.mem_of_mem_filter p hp) q (Finset.mem_of_mem_filter q hq) hpq)
      c r 1 (-1) hr (by norm_num) (by norm_num)
      (fun p hp => hcirc p (Finset.mem_of_mem_filter p hp))
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hmp : (Qmp.card : ℝ) ≤ 2 * r + 1 :=
    c2_quadrant_card_le_two_mul_add_one Qmp
      (fun p hp q hq hpq => hsep p (Finset.mem_of_mem_filter p hp) q (Finset.mem_of_mem_filter q hq) hpq)
      c r (-1) 1 hr (by norm_num) (by norm_num)
      (fun p hp => hcirc p (Finset.mem_of_mem_filter p hp))
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hmm : (Qmm.card : ℝ) ≤ 2 * r + 1 :=
    c2_quadrant_card_le_two_mul_add_one Qmm
      (fun p hp q hq hpq => hsep p (Finset.mem_of_mem_filter p hp) q (Finset.mem_of_mem_filter q hq) hpq)
      c r (-1) (-1) hr (by norm_num) (by norm_num)
      (fun p hp => hcirc p (Finset.mem_of_mem_filter p hp))
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hcardR : (S.card : ℝ) ≤ (Qpp.card : ℝ) + (Qpm.card : ℝ) + (Qmp.card : ℝ) + (Qmm.card : ℝ) := by
    exact_mod_cast hcard
  linarith

lemma c2_diam_minimiser_le_grid {n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : Erdos103.IsMinimiser n A) :
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt n := by
  have h0 : (0 : ℝ) ≤ 2 * Real.sqrt n := by positivity
  by_cases hn : n = 0
  · subst hn
    have hAempty : A = ∅ := Finset.card_eq_zero.mp hA.1.1
    rw [hAempty, Finset.coe_empty, Metric.diam_empty]
    exact h0
  · let m : ℕ := Nat.sqrt (n - 1) + 1
    have hnm : n ≤ m * m := by
      have hlt : n - 1 < m * m := by
        simpa [m, sq] using Nat.lt_succ_sqrt (n - 1)
      omega
    have hm_sq : ((m - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hle : (m - 1) * (m - 1) ≤ n := by
        have hs : Nat.sqrt (n - 1) * Nat.sqrt (n - 1) ≤ n - 1 := Nat.sqrt_le (n - 1)
        have hsub : m - 1 = Nat.sqrt (n - 1) := by omega
        rw [hsub]
        omega
      have hleR : ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      nlinarith
    let f : ℕ × ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun p => WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
    have hf_inj : Function.Injective f := by
      intro p q hpq
      have h0' : (p.1 : ℝ) = (q.1 : ℝ) := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hpq
      have h1' : (p.2 : ℝ) = (q.2 : ℝ) := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hpq
      ext
      · exact Nat.cast_injective h0'
      · exact Nat.cast_injective h1'
    let grid : Finset (EuclideanSpace ℝ (Fin 2)) :=
      ((Finset.range m) ×ˢ (Finset.range m)).image f
    have hgrid_card : grid.card = m * m := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_product, Finset.card_range]
    have hle_grid : n ≤ grid.card := by
      rw [hgrid_card]
      exact hnm
    obtain ⟨G, hG_sub, hG_card⟩ := Finset.exists_subset_card_eq hle_grid
    have hG_sep : Metric.IsSeparated' (1 : ENNReal) (G : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [c3_isSeparated_iff_dist]
      intro x hx y hy hxy
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (hG_sub hx)
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (hG_sub hy)
      have hpq : p ≠ q := fun h => hxy (congr_arg f h)
      have h1sq : (1 : ℝ) ≤ ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := by
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
          rcases lt_or_gt_of_ne h2 with hlt | hgt
          · have : (p.2 : ℝ) + 1 ≤ (q.2 : ℝ) := by exact_mod_cast hlt
            nlinarith [sq_nonneg ((p.1 : ℝ) - (q.1 : ℝ))]
          · have : (q.2 : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast hgt
            nlinarith [sq_nonneg ((p.1 : ℝ) - (q.1 : ℝ))]
        · rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast hlt
            nlinarith [sq_nonneg ((p.2 : ℝ) - (q.2 : ℝ))]
          · have : (q.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hgt
            nlinarith [sq_nonneg ((p.2 : ℝ) - (q.2 : ℝ))]
      have hd : dist (f p) (f q) ^ 2 = ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 :=
        c2_dist_sq_eq (f p) (f q)
      have hdsq : (1 : ℝ) ≤ dist (f p) (f q) ^ 2 := by linarith
      nlinarith [dist_nonneg (x := f p) (y := f q)]
    have hG_mem : G ∈ Erdos103.separatedSets n := ⟨hG_card, hG_sep⟩
    have hG_diam : Metric.diam (G : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt n := by
      apply Metric.diam_le_of_forall_dist_le h0
      intro x hx y hy
      obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_image.mp (hG_sub hx)
      obtain ⟨q, hq_mem, rfl⟩ := Finset.mem_image.mp (hG_sub hy)
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp_mem hq_mem
      have hp1 : (p.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show p.1 ≤ m - 1 by omega)
      have hp2 : (p.2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show p.2 ≤ m - 1 by omega)
      have hq1 : (q.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show q.1 ≤ m - 1 by omega)
      have hq2 : (q.2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show q.2 ≤ m - 1 by omega)
      have hd1 : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) ^ 2 := by
        have ha : 0 ≤ ((m - 1 : ℕ) : ℝ) - ((p.1 : ℝ) - (q.1 : ℝ)) := by
          linarith [Nat.cast_nonneg (α := ℝ) q.1]
        have hb : 0 ≤ ((m - 1 : ℕ) : ℝ) + ((p.1 : ℝ) - (q.1 : ℝ)) := by
          linarith [Nat.cast_nonneg (α := ℝ) p.1]
        nlinarith [mul_nonneg ha hb]
      have hd2 : ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) ^ 2 := by
        have ha : 0 ≤ ((m - 1 : ℕ) : ℝ) - ((p.2 : ℝ) - (q.2 : ℝ)) := by
          linarith [Nat.cast_nonneg (α := ℝ) q.2]
        have hb : 0 ≤ ((m - 1 : ℕ) : ℝ) + ((p.2 : ℝ) - (q.2 : ℝ)) := by
          linarith [Nat.cast_nonneg (α := ℝ) p.2]
        nlinarith [mul_nonneg ha hb]
      have hd : dist (f p) (f q) ^ 2 = ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 :=
        c2_dist_sq_eq (f p) (f q)
      have hsqrt : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hsq : dist (f p) (f q) ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by nlinarith
      nlinarith [dist_nonneg (x := f p) (y := f q), h0]
    exact le_trans (hA.2 hG_mem) hG_diam

lemma c2_sqrt_le_diam_of_separated {n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : A.card = n)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (1 : ℝ) ≤ dist p q) :
    Real.sqrt n ≤ 4 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) + 1 := by
  let D : ℝ := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, Real.sqrt_zero]
    linarith
  · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a0, ha0⟩ := hAne
    let M : ℕ := Nat.floor (4 * D) + 1
    let cell : EuclideanSpace ℝ (Fin 2) → ℕ × ℕ :=
      fun p => (Nat.floor (2 * (p 0 - a0 0 + D)), Nat.floor (2 * (p 1 - a0 1 + D)))
    have hbox : ∀ p ∈ A,
        0 ≤ 2 * (p 0 - a0 0 + D) ∧ 2 * (p 0 - a0 0 + D) ≤ 4 * D ∧
        0 ≤ 2 * (p 1 - a0 1 + D) ∧ 2 * (p 1 - a0 1 + D) ≤ 4 * D := by
      intro p hp
      have hdp : dist p a0 ≤ D :=
        Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp ha0
      have hsq : (p 0 - a0 0) ^ 2 + (p 1 - a0 1) ^ 2 ≤ D ^ 2 := by
        rw [← c2_dist_sq_eq p a0]
        nlinarith [dist_nonneg (x := p) (y := a0)]
      have hx_le : p 0 - a0 0 ≤ D := by nlinarith [sq_nonneg (p 1 - a0 1)]
      have hx_ge : -D ≤ p 0 - a0 0 := by nlinarith [sq_nonneg (p 1 - a0 1)]
      have hy_le : p 1 - a0 1 ≤ D := by nlinarith [sq_nonneg (p 0 - a0 0)]
      have hy_ge : -D ≤ p 1 - a0 1 := by nlinarith [sq_nonneg (p 0 - a0 0)]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have himg_sub : A.image cell ⊆ (Finset.range M) ×ˢ (Finset.range M) := by
      intro c hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      have hb := hbox p hp
      have hMgt : 4 * D < (M : ℝ) := by
        dsimp only [M]
        rw [Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one (4 * D)
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      constructor
      · exact (Nat.floor_lt hb.1).mpr (lt_of_le_of_lt hb.2.1 hMgt)
      · exact (Nat.floor_lt hb.2.2.1).mpr (lt_of_le_of_lt hb.2.2.2 hMgt)
    have hinj : Set.InjOn cell (A : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro p hp q hq heq
      by_contra hne
      have h1 : (1 : ℝ) ≤ dist p q := hsep p hp q hq hne
      have h1sq : (1 : ℝ) ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
        rw [← c2_dist_sq_eq p q]
        nlinarith
      have hbp := hbox p hp
      have hbq := hbox q hq
      have h0eq : Nat.floor (2 * (p 0 - a0 0 + D)) = Nat.floor (2 * (q 0 - a0 0 + D)) :=
        congr_arg Prod.fst heq
      have h1eq : Nat.floor (2 * (p 1 - a0 1 + D)) = Nat.floor (2 * (q 1 - a0 1 + D)) :=
        congr_arg Prod.snd heq
      have hp0_lo : (Nat.floor (2 * (p 0 - a0 0 + D)) : ℝ) ≤ 2 * (p 0 - a0 0 + D) :=
        Nat.floor_le hbp.1
      have hp0_hi : 2 * (p 0 - a0 0 + D) < (Nat.floor (2 * (p 0 - a0 0 + D)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hq0_lo : (Nat.floor (2 * (p 0 - a0 0 + D)) : ℝ) ≤ 2 * (q 0 - a0 0 + D) := by
        rw [h0eq]; exact Nat.floor_le hbq.1
      have hq0_hi : 2 * (q 0 - a0 0 + D) < (Nat.floor (2 * (p 0 - a0 0 + D)) : ℝ) + 1 := by
        rw [h0eq]; exact Nat.lt_floor_add_one _
      have hp1_lo : (Nat.floor (2 * (p 1 - a0 1 + D)) : ℝ) ≤ 2 * (p 1 - a0 1 + D) :=
        Nat.floor_le hbp.2.2.1
      have hp1_hi : 2 * (p 1 - a0 1 + D) < (Nat.floor (2 * (p 1 - a0 1 + D)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hq1_lo : (Nat.floor (2 * (p 1 - a0 1 + D)) : ℝ) ≤ 2 * (q 1 - a0 1 + D) := by
        rw [h1eq]; exact Nat.floor_le hbq.2.2.1
      have hq1_hi : 2 * (q 1 - a0 1 + D) < (Nat.floor (2 * (p 1 - a0 1 + D)) : ℝ) + 1 := by
        rw [h1eq]; exact Nat.lt_floor_add_one _
      have hx_sq : (p 0 - q 0) ^ 2 < 1 / 4 := by nlinarith
      have hy_sq : (p 1 - q 1) ^ 2 < 1 / 4 := by nlinarith
      linarith
    have hcard_le : n ≤ M * M := by
      calc n = A.card := hcard.symm
        _ = (A.image cell).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.range M) ×ˢ (Finset.range M)).card := Finset.card_le_card himg_sub
        _ = M * M := by rw [Finset.card_product, Finset.card_range]
    have hM_le : (M : ℝ) ≤ 4 * D + 1 := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_one]
      have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 4 * D)
      linarith
    have hnsq : (n : ℝ) ≤ (M : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ (M : ℝ) * (M : ℝ) := by exact_mod_cast hcard_le
      nlinarith
    have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    nlinarith [Nat.cast_nonneg (α := ℝ) M]

lemma c2_diam_minimiser_le_succ {n : ℕ}
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos103.IsMinimiser n A)
    (hB : Erdos103.IsMinimiser (n + 1) B) :
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤
      Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by rw [hB.1.1]; omega)
  obtain ⟨x, hx⟩ := hBne
  have hsepB : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → (1 : ℝ) ≤ dist p q :=
    (c3_isSeparated_iff_dist B).mp hB.1.2
  have herase_mem : B.erase x ∈ Erdos103.separatedSets n := by
    refine ⟨?_, ?_⟩
    · rw [Finset.card_erase_of_mem hx, hB.1.1]
      omega
    · rw [c3_isSeparated_iff_dist]
      intro p hp q hq hpq
      exact hsepB p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq
  have hsub : ((B.erase x : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (B : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hp => Finset.mem_of_mem_erase hp
  exact le_trans (hA.2 herase_mem) (Metric.diam_mono hsub B.finite_toSet.isBounded)

lemma c2_collision_le_h_of_erasure_minimisers {n : ℕ}
    {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB_card : B.card = n + 1)
    (hB_sep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → (1 : ℝ) ≤ dist p q)
    (hB_min : ∀ x ∈ B, Erdos103.IsMinimiser n (B.erase x))
    {k : ℕ} (hk : (k : ℝ) * (8 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) + 4) < (n + 1 : ℝ)) :
    (k : ℕ∞) ≤ Erdos103.h n := by
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
    rw [hB_card]
    positivity
  have hB_ne : (B.card : ℝ) ≠ 0 := ne_of_gt hB_pos
  let c : EuclideanSpace ℝ (Fin 2) := ((B.card : ℝ)⁻¹) • ∑ q ∈ B, q
  have hc_coord : ∀ i : Fin 2, (B.card : ℝ) * c i = ∑ q ∈ B, q i := by
    intro i
    change (B.card : ℝ) * ((B.card : ℝ)⁻¹ * (∑ q ∈ B, q) i) = ∑ q ∈ B, q i
    rw [c2_sum_apply_fin2, ← mul_assoc, mul_inv_cancel₀ hB_ne, one_mul]
  have hpara : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∑ q ∈ B, dist x q ^ 2 = (B.card : ℝ) * dist x c ^ 2 + ∑ q ∈ B, dist q c ^ 2 := by
    intro x
    have hcoord : ∀ i : Fin 2,
        ∑ q ∈ B, (x i - q i) ^ 2 =
          (B.card : ℝ) * (x i - c i) ^ 2 + ∑ q ∈ B, (q i - c i) ^ 2 := by
      intro i
      have hexp : ∀ q ∈ B, (x i - q i) ^ 2 =
          (x i - c i) ^ 2 + 2 * (x i - c i) * (c i - q i) + (q i - c i) ^ 2 := fun q _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hzero : ∑ q ∈ B, (c i - q i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc_coord i, sub_self]
      rw [hzero, mul_zero, add_zero]
    simp_rw [c2_dist_sq_eq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcoord 0, hcoord 1]
    ring
  have herase_sq : ∀ x ∈ B,
      c4_sqDistSum (B.erase x) =
        c4_sqDistSum B - 2 * ((B.card : ℝ) * dist x c ^ 2 + ∑ q ∈ B, dist q c ^ 2) := by
    intro x hx
    have hins := c4_sqDistSum_insert (B := B.erase x) (x := x) (Finset.notMem_erase x B)
    rw [Finset.insert_erase hx] at hins
    have hsum : ∑ q ∈ B.erase x, dist x q ^ 2 = ∑ q ∈ B, dist x q ^ 2 := by
      have hadd := Finset.add_sum_erase B (fun q => dist x q ^ 2) hx
      rw [dist_self, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hadd
      exact hadd
    rw [hsum, hpara x] at hins
    linarith
  have hrad_le_diam : ∀ x ∈ B, dist x c ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    have hsub_eq : x - c = ((B.card : ℝ)⁻¹) • ∑ q ∈ B, (x - q) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
        ← mul_smul, inv_mul_cancel₀ hB_ne, one_smul]
    rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hB_pos))]
    have hnorm : ‖∑ q ∈ B, (x - q)‖ ≤ (B.card : ℝ) * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
      calc ‖∑ q ∈ B, (x - q)‖
          ≤ ∑ q ∈ B, ‖x - q‖ := norm_sum_le B (fun q => x - q)
        _ = ∑ q ∈ B, dist x q := by simp only [dist_eq_norm]
        _ ≤ ∑ _q ∈ B, Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
            apply Finset.sum_le_sum
            intro q hq
            exact Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hx hq
        _ = (B.card : ℝ) * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc (B.card : ℝ)⁻¹ * ‖∑ q ∈ B, (x - q)‖
        ≤ (B.card : ℝ)⁻¹ * ((B.card : ℝ) * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2)))) :=
          mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (le_of_lt hB_pos))
      _ = Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hB_ne, one_mul]
  let R : Finset ℝ := B.image (fun x => dist x c)
  have hB_le_R : (B.card : ℝ) ≤ (R.card : ℝ) * (8 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) + 4) := by
    have hpart : B.card = ∑ r ∈ R, (B.filter (fun x => dist x c = r)).card := by
      simpa [R] using (Finset.card_eq_sum_card_image (fun x => dist x c) B)
    have hpartR : (B.card : ℝ) = ∑ r ∈ R, ((B.filter (fun x => dist x c = r)).card : ℝ) := by
      rw [hpart, Nat.cast_sum]
    rw [hpartR]
    calc ∑ r ∈ R, ((B.filter (fun x => dist x c = r)).card : ℝ)
        ≤ ∑ _r ∈ R, (8 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) + 4) := by
          apply Finset.sum_le_sum
          intro r hr
          obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hr
          have hcirc_le := c2_circle_separated_card_le
            (B.filter (fun x => dist x c = dist x0 c))
            (fun p hp q hq hpq => hB_sep p (Finset.mem_of_mem_filter p hp) q (Finset.mem_of_mem_filter q hq) hpq)
            c (dist x0 c) dist_nonneg
            (fun p hp => (Finset.mem_filter.mp hp).2)
          have hle := hrad_le_diam x0 hx0
          linarith
      _ = (R.card : ℝ) * (8 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) + 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hk_le_R : k ≤ R.card := by
    have hDpos : 0 < 8 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) + 4 := by
      have : 0 ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
      linarith
    have hB_cast : (B.card : ℝ) = (n + 1 : ℝ) := by exact_mod_cast hB_card
    have hlt : (k : ℝ) < (R.card : ℝ) := by nlinarith
    exact le_of_lt (by exact_mod_cast hlt)
  have hex : ∀ r : ℝ, r ∈ R → ∃ x ∈ B, dist x c = r := fun r hr => Finset.mem_image.mp hr
  let g : ℝ → Finset (EuclideanSpace ℝ (Fin 2)) := fun r =>
    if hr : r ∈ R then B.erase (Classical.choose (hex r hr)) else ∅
  have hg_mem : ∀ (r : ℝ) (hr : r ∈ R), g r = B.erase (Classical.choose (hex r hr)) := by
    intro r hr
    simp only [g, dif_pos hr]
  have hg_sq_inj : ∀ r1 ∈ R, ∀ r2 ∈ R, c4_sqDistSum (g r1) = c4_sqDistSum (g r2) → r1 = r2 := by
    intro r1 hr1 r2 hr2 heq
    rw [hg_mem r1 hr1, hg_mem r2 hr2] at heq
    have hx1 := Classical.choose_spec (hex r1 hr1)
    have hx2 := Classical.choose_spec (hex r2 hr2)
    rw [herase_sq _ hx1.1, herase_sq _ hx2.1] at heq
    have hsq : dist (Classical.choose (hex r1 hr1)) c ^ 2 =
        dist (Classical.choose (hex r2 hr2)) c ^ 2 := by nlinarith
    rw [hx1.2, hx2.2] at hsq
    have hr1_nn : 0 ≤ r1 := by rw [← hx1.2]; exact dist_nonneg
    have hr2_nn : 0 ≤ r2 := by rw [← hx2.2]; exact dist_nonneg
    nlinarith
  let S : Finset (Finset (EuclideanSpace ℝ (Fin 2))) := R.image g
  have hS_card : S.card = R.card := by
    apply Finset.card_image_of_injOn
    intro r1 hr1 r2 hr2 hEq
    exact hg_sq_inj r1 hr1 r2 hr2 (congr_arg c4_sqDistSum hEq)
  have hS_min : ∀ A ∈ S, Erdos103.IsMinimiser n A := by
    intro A hA
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
    rw [hg_mem r hr]
    exact hB_min _ (Classical.choose_spec (hex r hr)).1
  have hS_incong : ∀ A1 ∈ S, ∀ A2 ∈ S, A1 ≠ A2 → ¬Erdos103.Congruent A1 A2 := by
    intro A1 hA1 A2 hA2 hne hcong
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hA1
    obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hA2
    have hsq := c4_congruent_sqDistSum_eq hcong
    have hr12 := hg_sq_inj r1 hr1 r2 hr2 hsq
    exact hne (congr_arg g hr12)
  have hle := c1_le_h_of_finset n S hS_min hS_incong
  rw [hS_card] at hle
  exact le_trans (by exact_mod_cast hk_le_R) hle

lemma c2_collision_diam_eq_le_h {n : ℕ}
    {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos103.IsMinimiser n A)
    (hB : Erdos103.IsMinimiser (n + 1) B)
    (hdiam : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))))
    {k : ℕ} (hk : (k : ℝ) * (16 * Real.sqrt (n + 1 : ℕ) + 4) < (n + 1 : ℝ)) :
    (k : ℕ∞) ≤ Erdos103.h n := by
  have hB_sep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → (1 : ℝ) ≤ dist p q :=
    (c3_isSeparated_iff_dist B).mp hB.1.2
  have hB_min : ∀ x ∈ B, Erdos103.IsMinimiser n (B.erase x) := by
    intro x hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hx, hB.1.1]
      omega
    · rw [c3_isSeparated_iff_dist]
      intro p hp q hq hpq
      exact hB_sep p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq
    · intro C hC
      have hsub : ((B.erase x : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          (B : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro p hp
        exact Finset.mem_of_mem_erase hp
      have hmono : Metric.diam ((B.erase x : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ≤
          Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) :=
        Metric.diam_mono hsub B.finite_toSet.isBounded
      exact le_trans hmono (hdiam ▸ hA.2 hC)
  have hB_diam : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt (n + 1 : ℕ) :=
    c2_diam_minimiser_le_grid hB
  have hk' : (k : ℝ) * (8 * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) + 4) < (n + 1 : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  exact c2_collision_le_h_of_erasure_minimisers hB.1.1 hB_sep hB_min hk'

lemma c2_sqDistSum_shift_sub
    (S T : Finset (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2))
    (hdisj : Disjoint S T)
    (hdisj_v : Disjoint (S.image (fun x => x + v)) T) :
    c4_sqDistSum (S.image (fun x => x + v) ∪ T) - c4_sqDistSum (S ∪ T) =
      2 * ∑ x ∈ S, ∑ y ∈ T, (dist (x + v) y ^ 2 - dist x y ^ 2) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.image_empty, Finset.empty_union, sub_self, Finset.sum_empty, mul_zero]
  | insert a s ha ih =>
    have hsT : Disjoint s T := Disjoint.mono_left (Finset.subset_insert a s) hdisj
    have hsvT : Disjoint (s.image (fun x => x + v)) T :=
      Disjoint.mono_left (Finset.image_subset_image (Finset.subset_insert a s)) hdisj_v
    have haT : a ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
    have havT : a + v ∉ T := Finset.disjoint_left.mp hdisj_v
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self a s))
    have hav_not_s : a + v ∉ s.image (fun x => x + v) := by
      intro hmem
      obtain ⟨b, hbs, hba⟩ := Finset.mem_image.mp hmem
      have : b = a := add_right_cancel hba
      exact ha (this ▸ hbs)
    have hnot1 : a + v ∉ s.image (fun x => x + v) ∪ T := by
      rw [Finset.mem_union]; push_neg; exact ⟨hav_not_s, havT⟩
    have hnot2 : a ∉ s ∪ T := by
      rw [Finset.mem_union]; push_neg; exact ⟨ha, haT⟩
    have hins1 : (insert a s).image (fun x => x + v) ∪ T =
        insert (a + v) (s.image (fun x => x + v) ∪ T) := by
      rw [Finset.image_insert, Finset.insert_union]
    have hins2 : insert a s ∪ T = insert a (s ∪ T) := Finset.insert_union a s T
    rw [hins1, hins2, c4_sqDistSum_insert hnot1, c4_sqDistSum_insert hnot2]
    rw [Finset.sum_union hsvT, Finset.sum_union hsT]
    have hshift_inj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 2) => x + v) :=
      add_left_injective v
    have hsum_img : ∑ q ∈ s.image (fun x => x + v), dist (a + v) q ^ 2 =
        ∑ x ∈ s, dist a x ^ 2 := by
      rw [Finset.sum_image (fun x _ y _ h => hshift_inj h)]
      apply Finset.sum_congr rfl
      intro x _
      rw [dist_add_right]
    rw [hsum_img, Finset.sum_insert ha]
    have hih := ih hsT hsvT
    have hdiff : ∑ y ∈ T, (dist (a + v) y ^ 2 - dist a y ^ 2) =
        (∑ y ∈ T, dist (a + v) y ^ 2) - ∑ y ∈ T, dist a y ^ 2 :=
      Finset.sum_sub_distrib _ _
    linarith

lemma c2_sqDistSum_eq_sum_sum (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    c4_sqDistSum A = ∑ x ∈ A, ∑ y ∈ A, dist x y ^ 2 := by
  rfl

lemma c3_probe_defs
    {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos103.IsMinimiser n A) :
    A.card = n ∧
    Metric.IsSeparated' (1 : ENNReal) (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  exact ⟨hA.1.1, hA.1.2⟩

lemma c3_isMinimiser_of_diam_le
    {n : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos103.IsMinimiser n A)
    (hcard : B.card = n)
    (hsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (1 : ℝ) ≤ dist x y)
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    Erdos103.IsMinimiser n B := by
  have hBmem : B.card = n ∧ Metric.IsSeparated' (1 : ENNReal) (B : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨hcard, (c3_isSeparated_iff_dist B).mpr hsep⟩
  have hBd : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ≤
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.diam_le_of_forall_dist_le Metric.diam_nonneg (fun x hx y hy => hdiam x hx y hy)
  exact ⟨hBmem, fun C hC => le_trans hBd (hA.2 hC)⟩

lemma c3_h_eq_top_of_sqDistSum_inj_family
    {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (F : ℝ → Finset (EuclideanSpace ℝ (Fin 2)))
    (hmin : ∀ t, 0 < t → t < ε → Erdos103.IsMinimiser n (F t))
    (hinj : ∀ t1 t2, 0 < t1 → t1 < t2 → t2 < ε → c4_sqDistSum (F t1) ≠ c4_sqDistSum (F t2)) :
    Erdos103.h n = ⊤ := by
  classical
  refine c2_h_eq_top_of_forall_nat_le n (fun M => ?_)
  let t : ℕ → ℝ := fun k => ε * ((k : ℝ) + 1) / ((M : ℝ) + 1)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k => by
    dsimp only [t]
    positivity
  have ht_lt : ∀ k ∈ Finset.range M, t k < ε := fun k hk => by
    have hkM : (k : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
    dsimp only [t]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have ht_strict : ∀ k1 k2 : ℕ, k1 < k2 → t k1 < t k2 := fun k1 k2 hlt => by
    have hlt' : (k1 : ℝ) < (k2 : ℝ) := Nat.cast_lt.mpr hlt
    dsimp only [t]
    have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [div_lt_div_iff_of_pos_right hden]
    nlinarith
  have hneq_sq : ∀ k1 ∈ Finset.range M, ∀ k2 ∈ Finset.range M, k1 ≠ k2 →
      c4_sqDistSum (F (t k1)) ≠ c4_sqDistSum (F (t k2)) := by
    intro k1 hk1 k2 hk2 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hinj (t k1) (t k2) (ht_pos k1) (ht_strict k1 k2 hlt) (ht_lt k2 hk2)
    · exact Ne.symm (hinj (t k2) (t k1) (ht_pos k2) (ht_strict k2 k1 hgt) (ht_lt k1 hk1))
  let S : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    (Finset.range M).image (fun k => F (t k))
  have hcard : S.card = M := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k1 hk1 k2 hk2 heq
    by_contra hne
    exact hneq_sq k1 hk1 k2 hk2 hne (congrArg c4_sqDistSum heq)
  have hSmin : ∀ A ∈ S, Erdos103.IsMinimiser n A := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
    exact hmin (t k) (ht_pos k) (ht_lt k hk)
  have hSincong : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬Erdos103.Congruent A B := by
    intro A hA B hB hAB hcong
    rcases Finset.mem_image.mp hA with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨k2, hk2, rfl⟩
    have hne : k1 ≠ k2 := fun h => hAB (by rw [h])
    exact hneq_sq k1 hk1 k2 hk2 hne (c4_congruent_sqDistSum_eq hcong)
  have hle := c1_le_h_of_finset n S hSmin hSincong
  simpa only [hcard] using hle

lemma c3_toy_pinch_hop_beats_local_jamming :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let y1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-12 : ℝ) / 13, (-5 : ℝ) / 13]
    let y2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(12 : ℝ) / 13, (-5 : ℝ) / 13]
    let y3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), (-11 : ℝ) / 13]
    (dist x y1 = 1 ∧ dist x y2 = 1 ∧ dist x y3 = 1) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
      (u 0 * (x 0 - y1 0) + u 1 * (x 1 - y1 1) < 0) ∨
      (u 0 * (x 0 - y2 0) + u 1 * (x 1 - y2 1) < 0) ∨
      (u 0 * (x 0 - y3 0) + u 1 * (x 1 - y3 1) < 0)) ∧
    (dist z x < 1 ∧ 1 < dist z y1 ∧ 1 < dist z y2 ∧ 1 < dist z y3) := by
  intro x y1 y2 y3 z
  have hxy1_sq : dist x y1 ^ 2 = 1 := by
    rw [c2_dist_sq_eq]; dsimp only [x, y1]; norm_num
  have hxy2_sq : dist x y2 ^ 2 = 1 := by
    rw [c2_dist_sq_eq]; dsimp only [x, y2]; norm_num
  have hxy3_sq : dist x y3 ^ 2 = 1 := by
    rw [c2_dist_sq_eq]; dsimp only [x, y3]; norm_num
  have hzx_sq : dist z x ^ 2 < 1 := by
    rw [c2_dist_sq_eq]; dsimp only [z, x]; norm_num
  have hzy1_sq : 1 < dist z y1 ^ 2 := by
    rw [c2_dist_sq_eq]; dsimp only [z, y1]; norm_num
  have hzy2_sq : 1 < dist z y2 ^ 2 := by
    rw [c2_dist_sq_eq]; dsimp only [z, y2]; norm_num
  have hzy3_sq : 1 < dist z y3 ^ 2 := by
    rw [c2_dist_sq_eq]; dsimp only [z, y3]; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · nlinarith [dist_nonneg (x := x) (y := y1)]
  · nlinarith [dist_nonneg (x := x) (y := y2)]
  · nlinarith [dist_nonneg (x := x) (y := y3)]
  · intro u hu
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = 0 := rfl
    have hy10 : y1 0 = -12 / 13 := rfl
    have hy11 : y1 1 = -5 / 13 := rfl
    have hy20 : y2 0 = 12 / 13 := rfl
    have hy21 : y2 1 = -5 / 13 := rfl
    have hy30 : y3 0 = 0 := rfl
    have hy31 : y3 1 = 1 := rfl
    rw [hx0, hx1, hy10, hy11] at h1
    rw [hx0, hx1, hy20, hy21] at h2
    rw [hx0, hx1, hy30, hy31] at h3
    have hu0 : u 0 = 0 := by linarith
    have hu1 : u 1 = 0 := by linarith
    apply hu
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
  · nlinarith [dist_nonneg (x := z) (y := x)]
  · nlinarith [dist_nonneg (x := z) (y := y1)]
  · nlinarith [dist_nonneg (x := z) (y := y2)]
  · nlinarith [dist_nonneg (x := z) (y := y3)]

lemma c3_linear_dist_sq_eq (x y vx vy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist (x + t • vx) (y + t • vy) ^ 2 =
      dist x y ^ 2 +
      2 * t * ((vx 0 - vy 0) * (x 0 - y 0) + (vx 1 - vy 1) * (x 1 - y 1)) +
      t ^ 2 * dist vx vy ^ 2 := by
  rw [c2_dist_sq_eq, c2_dist_sq_eq, c2_dist_sq_eq]
  have h0 : (x + t • vx) 0 - (y + t • vy) 0 = (x 0 - y 0) + t * (vx 0 - vy 0) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 : (x + t • vx) 1 - (y + t • vy) 1 = (x 1 - y 1) + t * (vx 1 - vy 1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [h0, h1]
  ring

lemma c3_exists_pos_forall_mem {α : Type*} (S : Finset α) (P : α → ℝ → Prop)
    (hmono : ∀ a ∈ S, ∀ ⦃ε δ : ℝ⦄, 0 < δ → δ ≤ ε → P a ε → P a δ)
    (hex : ∀ a ∈ S, ∃ ε > 0, P a ε) :
    ∃ ε > 0, ∀ a ∈ S, P a ε := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨1, zero_lt_one, fun a ha => False.elim (Finset.notMem_empty a ha)⟩
  | @insert a S _ha ih =>
    rcases hex a (Finset.mem_insert_self a S) with ⟨ε1, hε1, hP1⟩
    rcases ih
      (fun b hb ε δ hδ hδε hP => hmono b (Finset.mem_insert_of_mem hb) hδ hδε hP)
      (fun b hb => hex b (Finset.mem_insert_of_mem hb)) with ⟨ε2, hε2, hP2⟩
    refine ⟨min ε1 ε2, lt_min hε1 hε2, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact hmono b (Finset.mem_insert_self b S) (lt_min hε1 hε2) (min_le_left _ _) hP1
    · exact hmono b (Finset.mem_insert_of_mem hbS) (lt_min hε1 hε2) (min_le_right _ _) (hP2 b hbS)

lemma c3_arc_dist_sq_sub (x y w : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) (hs : s ^ 2 = 1) :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-s * (x 1 - y 1), s * (x 0 - y 0)]
    let xt : EuclideanSpace ℝ (Fin 2) :=
      y + ((1 - t ^ 2) / (1 + t ^ 2)) • (x - y) + ((2 * t) / (1 + t ^ 2)) • u
    dist xt w ^ 2 - dist x w ^ 2 =
      (4 * t / (1 + t ^ 2)) * (u 0 * (x 0 - w 0) + u 1 * (x 1 - w 1)) +
      (4 * t ^ 2 / (1 + t ^ 2)) * ((x 0 - y 0) * (w 0 - y 0) + (x 1 - y 1) * (w 1 - y 1)) := by
  intro u xt
  rw [c2_dist_sq_eq, c2_dist_sq_eq]
  have hu0 : u 0 = -s * (x 1 - y 1) := rfl
  have hu1 : u 1 = s * (x 0 - y 0) := rfl
  have hxt0 : xt 0 - w 0 =
      y 0 + ((1 - t ^ 2) / (1 + t ^ 2)) * (x 0 - y 0) +
      ((2 * t) / (1 + t ^ 2)) * (-s * (x 1 - y 1)) - w 0 := by
    dsimp only [xt]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu0]
  have hxt1 : xt 1 - w 1 =
      y 1 + ((1 - t ^ 2) / (1 + t ^ 2)) * (x 1 - y 1) +
      ((2 * t) / (1 + t ^ 2)) * (s * (x 0 - y 0)) - w 1 := by
    dsimp only [xt]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu1]
  rw [hxt0, hxt1, hu0, hu1]
  have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  linear_combination 4 * t ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * hs

lemma c3_arc_curvature_ge_half (x y w : EuclideanSpace ℝ (Fin 2))
    (hD : dist x w ≤ dist x y) (h1 : (1 : ℝ) ≤ dist w y) :
    (1 / 2 : ℝ) ≤ (x 0 - y 0) * (w 0 - y 0) + (x 1 - y 1) * (w 1 - y 1) := by
  have hxw : dist x w ^ 2 = (x 0 - w 0) ^ 2 + (x 1 - w 1) ^ 2 := c2_dist_sq_eq x w
  have hxy : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := c2_dist_sq_eq x y
  have hwy : dist w y ^ 2 = (w 0 - y 0) ^ 2 + (w 1 - y 1) ^ 2 := c2_dist_sq_eq w y
  have hsq1 : (1 : ℝ) ≤ dist w y ^ 2 := by nlinarith
  have hsqD : dist x w ^ 2 ≤ dist x y ^ 2 := by nlinarith [dist_nonneg (x := x) (y := w)]
  nlinarith

def c4_test_pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

lemma c4_test_pt_0 (a b : ℝ) : c4_test_pt a b 0 = a := rfl

lemma c4_test_pt_1 (a b : ℝ) : c4_test_pt a b 1 = b := rfl

lemma c4_test_pt_dist_sq (a b c d : ℝ) :
    dist (c4_test_pt a b) (c4_test_pt c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [c2_dist_sq_eq]
  rfl

lemma c4_h_eq_top_of_strict_teleport {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A)
    {p : EuclideanSpace ℝ (Fin 2)} (hpx : p ≠ x)
    (hsep : ∀ z ∈ A.erase x, (1 : ℝ) < dist p z)
    (hdiam : ∀ z ∈ A.erase x, dist p z ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    Erdos103.h n = ⊤ := by
  have hdefs := c3_probe_defs hA
  have hcardA : A.card = n := hdefs.1
  have hsepA : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → (1 : ℝ) ≤ dist u w := by
    intro u hu w hw huw
    have h1 := hdefs.2 hu hw huw
    dsimp only at h1
    rw [edist_dist] at h1
    have h2 : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (dist u w) := by
      simpa only [ENNReal.ofReal_one] using h1
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h2
  set B : Finset (EuclideanSpace ℝ (Fin 2)) := A.erase x
  set v : EuclideanSpace ℝ (Fin 2) := x - p
  set D : ℝ := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  have hBc : B.card + 1 = n := by
    simpa only [B, hcardA] using Finset.card_erase_add_one hx
  have hv_norm : ‖v‖ = dist p x := by
    rw [dist_comm, dist_eq_norm]
  have hdp_pos : 0 < dist p x := dist_pos.mpr hpx
  have hex_sep : ∃ ε₁ > 0, ∀ z ∈ B, ∀ t : ℝ, 0 < t → t < ε₁ → (1 : ℝ) < dist (p + t • v) z := by
    refine c3_exists_pos_forall_mem B (fun z ε => ∀ t : ℝ, 0 < t → t < ε → (1 : ℝ) < dist (p + t • v) z) ?_ ?_
    · intro z _ ε δ _ hδε hP t ht htδ
      exact hP t ht (lt_of_lt_of_le htδ hδε)
    · intro z hz
      have h1z : (1 : ℝ) < dist p z := hsep z hz
      refine ⟨(dist p z - 1) / dist p x, div_pos (sub_pos.mpr h1z) hdp_pos, ?_⟩
      intro t ht hlt
      have htri : dist p z ≤ dist p (p + t • v) + dist (p + t • v) z := dist_triangle p (p + t • v) z
      have hmove : dist p (p + t • v) = t * dist p x := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht), hv_norm]
      have hmul : t * dist p x < dist p z - 1 := (lt_div_iff₀ hdp_pos).mp hlt
      linarith
  rcases hex_sep with ⟨ε₁, hε₁_pos, hε₁⟩
  set ε₂ : ℝ := min ε₁ 1
  have hε₂_pos : 0 < ε₂ := lt_min hε₁_pos zero_lt_one
  let F : ℝ → Finset (EuclideanSpace ℝ (Fin 2)) := fun t => insert (p + t • v) B
  have hnotmem : ∀ t, 0 < t → t < ε₂ → p + t • v ∉ B := by
    intro t ht htε hmem
    have hlt := hε₁ (p + t • v) hmem t ht (lt_of_lt_of_le htε (min_le_left _ _))
    rw [dist_self] at hlt
    linarith
  have hmin : ∀ t, 0 < t → t < ε₂ → Erdos103.IsMinimiser n (F t) := by
    intro t ht htε
    have ht1 : t < 1 := lt_of_lt_of_le htε (min_le_right _ _)
    have htε₁ : t < ε₁ := lt_of_lt_of_le htε (min_le_left _ _)
    have hnm : p + t • v ∉ B := hnotmem t ht htε
    have hcardF : (F t).card = n := by
      simp only [F, Finset.card_insert_of_notMem hnm]
      exact hBc
    have hsepF : ∀ u ∈ F t, ∀ w ∈ F t, u ≠ w → (1 : ℝ) ≤ dist u w := by
      intro u hu w hw huw
      simp only [F, Finset.mem_insert] at hu hw
      rcases hu with rfl | huB <;> rcases hw with rfl | hwB
      · exact (huw rfl).elim
      · exact le_of_lt (hε₁ w hwB t ht htε₁)
      · rw [dist_comm]; exact le_of_lt (hε₁ u huB t ht htε₁)
      · exact hsepA u (Finset.mem_of_mem_erase huB) w (Finset.mem_of_mem_erase hwB) huw
    have hdiam_pt : ∀ z ∈ B, dist (p + t • v) z ≤ D := by
      intro z hz
      have hzA : z ∈ A := Finset.mem_of_mem_erase hz
      have hxz : dist x z ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hzA
      have hpz : dist p z ≤ D := hdiam z hz
      have hdecomp : (p + t • v) - z = (1 - t) • (p - z) + t • (x - z) := by
        ext i
        change (p i + t * (x i - p i)) - z i = (1 - t) * (p i - z i) + t * (x i - z i)
        ring
      calc dist (p + t • v) z
          = ‖(p + t • v) - z‖ := dist_eq_norm _ _
        _ = ‖(1 - t) • (p - z) + t • (x - z)‖ := by rw [hdecomp]
        _ ≤ ‖(1 - t) • (p - z)‖ + ‖t • (x - z)‖ := norm_add_le _ _
        _ = (1 - t) * dist p z + t * dist x z := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (le_of_lt ht),
              ← dist_eq_norm, ← dist_eq_norm]
        _ ≤ (1 - t) * D + t * D := by nlinarith
        _ = D := by ring
    have hdiamF : ∀ u ∈ F t, ∀ w ∈ F t, dist u w ≤ D := by
      intro u hu w hw
      simp only [F, Finset.mem_insert] at hu hw
      rcases hu with rfl | huB <;> rcases hw with rfl | hwB
      · rw [dist_self]; exact Metric.diam_nonneg
      · exact hdiam_pt w hwB
      · rw [dist_comm]; exact hdiam_pt u huB
      · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_of_mem_erase huB) (Finset.mem_of_mem_erase hwB)
    exact c3_isMinimiser_of_diam_le hA hcardF hsepF hdiamF
  set S₁ : ℝ := ∑ z ∈ B, (v 0 * (p 0 - z 0) + v 1 * (p 1 - z 1))
  set C : ℝ := (B.card : ℝ) * (v 0 ^ 2 + v 1 ^ 2)
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 = dist p x ^ 2 := by
    have h := c2_dist_sq_eq x p
    rw [dist_comm] at h
    have hv0 : v 0 = x 0 - p 0 := rfl
    have hv1 : v 1 = x 1 - p 1 := rfl
    rw [hv0, hv1, h]
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
    have h1 : 1 ≤ B.card := by omega
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
  have hC_pos : 0 < C := mul_pos hB_pos (by rw [hv_sq]; exact sq_pos_of_pos hdp_pos)
  have hdiff : ∀ t1 t2, 0 < t1 → t1 < ε₂ → 0 < t2 → t2 < ε₂ →
      c4_sqDistSum (F t2) - c4_sqDistSum (F t1) =
        2 * (t2 - t1) * (2 * S₁ + C * (t1 + t2)) := by
    intro t1 t2 ht1 ht1ε ht2 ht2ε
    rw [c4_sqDistSum_insert (hnotmem t2 ht2 ht2ε), c4_sqDistSum_insert (hnotmem t1 ht1 ht1ε)]
    have hterm : ∀ z ∈ B,
        dist (p + t2 • v) z ^ 2 - dist (p + t1 • v) z ^ 2 =
          (t2 - t1) * (2 * (v 0 * (p 0 - z 0) + v 1 * (p 1 - z 1)) +
            (t1 + t2) * (v 0 ^ 2 + v 1 ^ 2)) := by
      intro z _
      rw [c2_dist_sq_eq, c2_dist_sq_eq]
      change ((p 0 + t2 * v 0) - z 0) ^ 2 + ((p 1 + t2 * v 1) - z 1) ^ 2 -
        (((p 0 + t1 * v 0) - z 0) ^ 2 + ((p 1 + t1 * v 1) - z 1) ^ 2) = _
      ring
    calc (c4_sqDistSum B + 2 * ∑ z ∈ B, dist (p + t2 • v) z ^ 2) -
          (c4_sqDistSum B + 2 * ∑ z ∈ B, dist (p + t1 • v) z ^ 2)
        = 2 * ∑ z ∈ B, (dist (p + t2 • v) z ^ 2 - dist (p + t1 • v) z ^ 2) := by
            rw [Finset.sum_sub_distrib]; ring
      _ = 2 * ∑ z ∈ B, (t2 - t1) * (2 * (v 0 * (p 0 - z 0) + v 1 * (p 1 - z 1)) +
            (t1 + t2) * (v 0 ^ 2 + v 1 ^ 2)) := by
            congr 1
            exact Finset.sum_congr rfl hterm
      _ = 2 * (t2 - t1) * (2 * S₁ + C * (t1 + t2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
            simp only [S₁, C]
            ring
  by_cases hS : 0 ≤ S₁
  · refine c3_h_eq_top_of_sqDistSum_inj_family hε₂_pos F hmin ?_
    intro t1 t2 ht1 ht12 ht2ε heq
    have h0 := hdiff t1 t2 ht1 (lt_trans ht12 ht2ε) (lt_trans ht1 ht12) ht2ε
    rw [heq, sub_self] at h0
    have hpos : 0 < 2 * (t2 - t1) * (2 * S₁ + C * (t1 + t2)) := by
      have h1 : 0 < t2 - t1 := sub_pos.mpr ht12
      have h2 : 0 < 2 * S₁ + C * (t1 + t2) := by nlinarith
      positivity
    linarith
  · push Not at hS
    set ε : ℝ := min ε₂ (-S₁ / C)
    have hε_pos : 0 < ε := lt_min hε₂_pos (div_pos (neg_pos.mpr hS) hC_pos)
    refine c3_h_eq_top_of_sqDistSum_inj_family hε_pos F
      (fun t ht htε => hmin t ht (lt_of_lt_of_le htε (min_le_left _ _))) ?_
    intro t1 t2 ht1 ht12 ht2ε heq
    have ht1ε₂ : t1 < ε₂ := lt_of_lt_of_le (lt_trans ht12 ht2ε) (min_le_left _ _)
    have ht2ε₂ : t2 < ε₂ := lt_of_lt_of_le ht2ε (min_le_left _ _)
    have h0 := hdiff t1 t2 ht1 ht1ε₂ (lt_trans ht1 ht12) ht2ε₂
    rw [heq, sub_self] at h0
    have ht2_lt : t2 < -S₁ / C := lt_of_lt_of_le ht2ε (min_le_right _ _)
    have ht1_lt : t1 < -S₁ / C := lt_trans ht12 ht2_lt
    have hC1 : C * t1 < -S₁ := by
      have := (lt_div_iff₀ hC_pos).mp ht1_lt
      linarith
    have hC2 : C * t2 < -S₁ := by
      have := (lt_div_iff₀ hC_pos).mp ht2_lt
      linarith
    have hneg : 2 * S₁ + C * (t1 + t2) < 0 := by nlinarith
    have hprod_neg : 2 * (t2 - t1) * (2 * S₁ + C * (t1 + t2)) < 0 := by nlinarith
    linarith

lemma c4_h_eq_top_of_halfplane_flex {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A) {x v : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ A) (hv : v ≠ 0)
    (hno_diam : ∀ z ∈ A.erase x, dist x z < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hcone : ∀ z ∈ A.erase x, dist x z = 1 → (0 : ℝ) ≤ v 0 * (x 0 - z 0) + v 1 * (x 1 - z 1)) :
    Erdos103.h n = ⊤ := by
  have hdefs := c3_probe_defs hA
  have hsepA : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → (1 : ℝ) ≤ dist u w := by
    intro u hu w hw huw
    have h1 := hdefs.2 hu hw huw
    dsimp only at h1
    rw [edist_dist] at h1
    have h2 : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (dist u w) := by
      simpa only [ENNReal.ofReal_one] using h1
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h2
  set B : Finset (EuclideanSpace ℝ (Fin 2)) := A.erase x
  set D : ℝ := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_sq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    have h := c2_dist_sq_eq v 0
    rw [dist_zero_right] at h
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [h0, h1, sub_zero, sub_zero] at h
    rw [← h]
    exact sq_pos_of_pos hv_pos
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ B, (1 : ℝ) < dist (x + ε • v) z ∧ dist (x + ε • v) z ≤ D := by
    have hex0 : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ B,
        ∀ t : ℝ, 0 < t → t ≤ ε → (1 : ℝ) < dist (x + t • v) z ∧ dist (x + t • v) z ≤ D := by
      refine c3_exists_pos_forall_mem B
        (fun z ε => ∀ t : ℝ, 0 < t → t ≤ ε → (1 : ℝ) < dist (x + t • v) z ∧ dist (x + t • v) z ≤ D) ?_ ?_
      · intro z _ ε δ _ hδε hP t ht htδ
        exact hP t ht (le_trans htδ hδε)
      · intro z hz
        have hzA : z ∈ A := Finset.mem_of_mem_erase hz
        have hzx : x ≠ z := (Finset.ne_of_mem_erase hz).symm
        have h1le : (1 : ℝ) ≤ dist x z := hsepA x hx z hzA hzx
        have hDlt : dist x z < D := hno_diam z hz
        have hdub : ∀ t : ℝ, 0 < t → t ≤ (D - dist x z) / ‖v‖ → dist (x + t • v) z ≤ D := by
          intro t ht htD
          have htri : dist (x + t • v) z ≤ dist (x + t • v) x + dist x z := dist_triangle _ _ _
          have hmove : dist (x + t • v) x = t * ‖v‖ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
          have hmul : t * ‖v‖ ≤ D - dist x z := (le_div_iff₀ hv_pos).mp htD
          linarith
        rcases eq_or_lt_of_le h1le with h1eq | h1lt
        · refine ⟨(D - dist x z) / ‖v‖, div_pos (sub_pos.mpr hDlt) hv_pos, ?_⟩
          intro t ht htD
          refine ⟨?_, hdub t ht htD⟩
          have hsq : dist (x + t • v) z ^ 2 =
              dist x z ^ 2 + 2 * t * (v 0 * (x 0 - z 0) + v 1 * (x 1 - z 1)) +
                t ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
            rw [c2_dist_sq_eq, c2_dist_sq_eq]
            change ((x 0 + t * v 0) - z 0) ^ 2 + ((x 1 + t * v 1) - z 1) ^ 2 = _
            ring
          have hdot : 0 ≤ v 0 * (x 0 - z 0) + v 1 * (x 1 - z 1) := hcone z hz h1eq.symm
          have hgt1 : (1 : ℝ) < dist (x + t • v) z ^ 2 := by
            rw [hsq, ← h1eq]
            have ht2 : 0 < t ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := mul_pos (sq_pos_of_pos ht) hv_sq_pos
            nlinarith
          nlinarith [dist_nonneg (x := x + t • v) (y := z)]
        · set εz : ℝ := min ((D - dist x z) / ‖v‖) ((dist x z - 1) / (2 * ‖v‖))
          have hεz_pos : 0 < εz :=
            lt_min (div_pos (sub_pos.mpr hDlt) hv_pos) (div_pos (sub_pos.mpr h1lt) (by positivity))
          refine ⟨εz, hεz_pos, ?_⟩
          intro t ht htε
          refine ⟨?_, hdub t ht (le_trans htε (min_le_left _ _))⟩
          have htri : dist x z ≤ dist x (x + t • v) + dist (x + t • v) z := dist_triangle _ _ _
          have hmove : dist x (x + t • v) = t * ‖v‖ := by
            rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
          have htsep : t ≤ (dist x z - 1) / (2 * ‖v‖) := le_trans htε (min_le_right _ _)
          have hmul : t * (2 * ‖v‖) ≤ dist x z - 1 := (le_div_iff₀ (by positivity)).mp htsep
          linarith
    rcases hex0 with ⟨ε, hε_pos, hε⟩
    exact ⟨ε, hε_pos, fun z hz => hε z hz ε hε_pos le_rfl⟩
  rcases hex with ⟨ε, hε_pos, hε⟩
  have hpx : x + ε • v ≠ x := by
    intro heq
    have h0 : ε • v = 0 := by
      have := congrArg (fun y => y - x) heq
      simpa only [add_sub_cancel_left, sub_self] using this
    rcases smul_eq_zero.mp h0 with hε0 | hv0
    · linarith
    · exact hv hv0
  exact c4_h_eq_top_of_strict_teleport hn hA hx hpx
    (fun z hz => (hε z hz).1)
    (fun z hz => (hε z hz).2)

lemma c4_h_eq_top_of_non_saturated {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A) {p : EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ z ∈ A, (1 : ℝ) < dist p z)
    (hdiam : ∀ z ∈ A, dist p z ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    Erdos103.h n = ⊤ := by
  have hdefs := c3_probe_defs hA
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨x, hx⟩
  have hpx : p ≠ x := by
    intro h
    have := hsep x hx
    rw [h, dist_self] at this
    linarith
  exact c4_h_eq_top_of_strict_teleport hn hA hx hpx
    (fun z hz => hsep z (Finset.mem_of_mem_erase hz))
    (fun z hz => hdiam z (Finset.mem_of_mem_erase hz))

lemma c4_h_eq_top_of_rattler {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A)
    (hsep : ∀ z ∈ A.erase x, (1 : ℝ) < dist x z)
    (hno_diam : ∀ z ∈ A.erase x, dist x z < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    Erdos103.h n = ⊤ := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv : v ≠ 0 := by
    intro h
    have h0 : v 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun u => u 0) h
    norm_num [v] at h0
  exact c4_h_eq_top_of_halfplane_flex hn hA hx hv hno_diam (fun z hz h1 => by
    exfalso
    linarith [hsep z hz])

lemma c4_h_eq_top_of_non_diam_unit_deg_le_two {n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A)
    {x w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A)
    (hno_diam : ∀ z ∈ A.erase x, dist x z < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hdeg : ∀ z ∈ A.erase x, dist x z = 1 → z = w₁ ∨ z = w₂) :
    Erdos103.h n = ⊤ := by
  by_cases h1 : w₁ ∈ A.erase x ∧ dist x w₁ = 1
  · rcases h1 with ⟨_, hxw₁⟩
    by_cases h2 : w₂ ∈ A.erase x ∧ dist x w₂ = 1
    · rcases h2 with ⟨_, hxw₂⟩
      have hsq1 : (x 0 - w₁ 0) ^ 2 + (x 1 - w₁ 1) ^ 2 = 1 := by
        rw [← c2_dist_sq_eq, hxw₁, one_pow]
      have hsq2 : (x 0 - w₂ 0) ^ 2 + (x 1 - w₂ 1) ^ 2 = 1 := by
        rw [← c2_dist_sq_eq, hxw₂, one_pow]
      set v : EuclideanSpace ℝ (Fin 2) := (x - w₁) + (x - w₂)
      by_cases hv : v = 0
      · let u : EuclideanSpace ℝ (Fin 2) := c4_test_pt (-(x 1 - w₁ 1)) (x 0 - w₁ 0)
        have hu : u ≠ 0 := by
          intro hu0
          have hu0_0 : u 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun a => a 0) hu0
          have hu0_1 : u 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun a => a 1) hu0
          rw [c4_test_pt_0] at hu0_0
          rw [c4_test_pt_1] at hu0_1
          change -(x 1 - w₁ 1) = 0 at hu0_0
          change x 0 - w₁ 0 = 0 at hu0_1
          nlinarith
        have hv0 : (x 0 - w₁ 0) + (x 0 - w₂ 0) = 0 := congrArg (fun a => a 0) hv
        have hv1 : (x 1 - w₁ 1) + (x 1 - w₂ 1) = 0 := congrArg (fun a => a 1) hv
        refine c4_h_eq_top_of_halfplane_flex hn hA hx hu hno_diam ?_
        intro z hz hxz
        rcases hdeg z hz hxz with hzw | hzw
        · rw [hzw, c4_test_pt_0, c4_test_pt_1]; linarith
        · rw [hzw, c4_test_pt_0, c4_test_pt_1]
          have hw20 : x 0 - w₂ 0 = -(x 0 - w₁ 0) := by linarith
          have hw21 : x 1 - w₂ 1 = -(x 1 - w₁ 1) := by linarith
          rw [hw20, hw21]
          linarith
      · refine c4_h_eq_top_of_halfplane_flex hn hA hx hv hno_diam ?_
        intro z hz hxz
        rcases hdeg z hz hxz with hzw | hzw
        · rw [hzw]
          change 0 ≤ ((x 0 - w₁ 0) + (x 0 - w₂ 0)) * (x 0 - w₁ 0) +
            ((x 1 - w₁ 1) + (x 1 - w₂ 1)) * (x 1 - w₁ 1)
          nlinarith [sq_nonneg ((x 0 - w₁ 0) + (x 0 - w₂ 0)), sq_nonneg ((x 1 - w₁ 1) + (x 1 - w₂ 1))]
        · rw [hzw]
          change 0 ≤ ((x 0 - w₁ 0) + (x 0 - w₂ 0)) * (x 0 - w₂ 0) +
            ((x 1 - w₁ 1) + (x 1 - w₂ 1)) * (x 1 - w₂ 1)
          nlinarith [sq_nonneg ((x 0 - w₁ 0) + (x 0 - w₂ 0)), sq_nonneg ((x 1 - w₁ 1) + (x 1 - w₂ 1))]
    · have hne : x - w₁ ≠ 0 := by
        intro h0
        have hdist : dist x w₁ = 0 := by rw [dist_eq_norm, h0, norm_zero]
        linarith
      refine c4_h_eq_top_of_halfplane_flex hn hA hx hne hno_diam ?_
      intro z hz hxz
      rcases hdeg z hz hxz with hzw | hzw
      · rw [hzw]
        change 0 ≤ (x 0 - w₁ 0) * (x 0 - w₁ 0) + (x 1 - w₁ 1) * (x 1 - w₁ 1)
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      · rw [hzw] at hz hxz
        exact (h2 ⟨hz, hxz⟩).elim
  · by_cases h2 : w₂ ∈ A.erase x ∧ dist x w₂ = 1
    · rcases h2 with ⟨_, hxw₂⟩
      have hne : x - w₂ ≠ 0 := by
        intro h0
        have hdist : dist x w₂ = 0 := by rw [dist_eq_norm, h0, norm_zero]
        linarith
      refine c4_h_eq_top_of_halfplane_flex hn hA hx hne hno_diam ?_
      intro z hz hxz
      rcases hdeg z hz hxz with hzw | hzw
      · rw [hzw] at hz hxz
        exact (h1 ⟨hz, hxz⟩).elim
      · rw [hzw]
        change 0 ≤ (x 0 - w₂ 0) * (x 0 - w₂ 0) + (x 1 - w₂ 1) * (x 1 - w₂ 1)
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · have hdefs := c3_probe_defs hA
      refine c4_h_eq_top_of_rattler hn hA hx ?_ hno_diam
      intro z hz
      have h1le : (1 : ℝ) ≤ dist x z := by
        have hsep := hdefs.2 hx (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz).symm
        dsimp only at hsep
        rw [edist_dist] at hsep
        have hsep' : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (dist x z) := by
          simpa only [ENNReal.ofReal_one] using hsep
        exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hsep'
      rcases eq_or_lt_of_le h1le with h1eq | h1lt
      · rcases hdeg z hz h1eq.symm with hzw | hzw
        · rw [hzw] at hz h1eq
          exact (h1 ⟨hz, h1eq.symm⟩).elim
        · rw [hzw] at hz h1eq
          exact (h2 ⟨hz, h1eq.symm⟩).elim
      · exact h1lt

lemma c4_h_eq_top_of_arc_flex {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hy : y ∈ A.erase x)
    (hxy_gt : (1 : ℝ) < dist x y)
    (huniq_diam : ∀ z ∈ A.erase x, z ≠ y → dist x z < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))))
    {s : ℝ} (hs : s ^ 2 = 1)
    (hcone : ∀ w ∈ A.erase x, dist x w = 1 →
      (0 : ℝ) ≤ (-s * (x 1 - y 1)) * (x 0 - w 0) + (s * (x 0 - y 0)) * (x 1 - w 1)) :
    Erdos103.h n = ⊤ := by
  have hdefs := c3_probe_defs hA
  have hsepA : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → (1 : ℝ) ≤ dist u w := by
    intro u hu w hw huw
    have h1 := hdefs.2 hu hw huw
    dsimp only at h1
    rw [edist_dist] at h1
    have h2 : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (dist u w) := by
      simpa only [ENNReal.ofReal_one] using h1
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h2
  set B : Finset (EuclideanSpace ℝ (Fin 2)) := A.erase x
  set D : ℝ := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  set u : EuclideanSpace ℝ (Fin 2) := !₂[-s * (x 1 - y 1), s * (x 0 - y 0)]
  let xt : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    y + ((1 - t ^ 2) / (1 + t ^ 2)) • (x - y) + (2 * t / (1 + t ^ 2)) • u
  have hxy_pos : 0 < dist x y := lt_trans zero_lt_one hxy_gt
  have hdist_xt_x : ∀ t : ℝ, 0 < t → dist (xt t) x = (2 * t / Real.sqrt (1 + t ^ 2)) * dist x y := by
    intro t ht
    have hsub := c3_arc_dist_sq_sub x y x s t hs
    dsimp only at hsub
    have hpos_den : 0 < 1 + t ^ 2 := by positivity
    have hsq_xy : (x 0 - y 0) * (x 0 - y 0) + (x 1 - y 1) * (x 1 - y 1) = dist x y ^ 2 := by
      rw [c2_dist_sq_eq]; ring
    have hsq : dist (xt t) x ^ 2 = (4 * t ^ 2 / (1 + t ^ 2)) * dist x y ^ 2 := by
      have h0 : dist x x = 0 := dist_self x
      have hsub' : dist (xt t) x ^ 2 - dist x x ^ 2 =
          4 * t / (1 + t ^ 2) * (u 0 * (x 0 - x 0) + u 1 * (x 1 - x 1)) +
          4 * t ^ 2 / (1 + t ^ 2) *
            ((x 0 - y 0) * (x 0 - y 0) + (x 1 - y 1) * (x 1 - y 1)) := hsub
      have hz0 : u 0 * (x 0 - x 0) + u 1 * (x 1 - x 1) = 0 := by ring
      rw [h0, hz0, hsq_xy] at hsub'
      have hrhs : 4 * t / (1 + t ^ 2) * 0 + 4 * t ^ 2 / (1 + t ^ 2) * dist x y ^ 2 =
          (4 * t ^ 2 / (1 + t ^ 2)) * dist x y ^ 2 := by ring
      linarith
    have hrhs_nonneg : 0 ≤ (2 * t / Real.sqrt (1 + t ^ 2)) * dist x y := by positivity
    have hsq_eq : dist (xt t) x ^ 2 = ((2 * t / Real.sqrt (1 + t ^ 2)) * dist x y) ^ 2 := by
      rw [hsq, mul_pow, div_pow, Real.sq_sqrt (le_of_lt hpos_den)]
      ring
    nlinarith [dist_nonneg (x := xt t) (y := x)]
  have hdist_xt_x_le : ∀ t : ℝ, 0 < t → dist (xt t) x ≤ 2 * t * dist x y := by
    intro t ht
    rw [hdist_xt_x t ht]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hdiv : 2 * t / Real.sqrt (1 + t ^ 2) ≤ 2 * t := by
      rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hsqrt)]
      nlinarith
    nlinarith
  have hdist_xt_y : ∀ t : ℝ, dist (xt t) y = dist x y := by
    intro t
    have hsub := c3_arc_dist_sq_sub x y y s t hs
    dsimp only at hsub
    have hu_dot : u 0 * (x 0 - y 0) + u 1 * (x 1 - y 1) = 0 := by
      change (-s * (x 1 - y 1)) * (x 0 - y 0) + (s * (x 0 - y 0)) * (x 1 - y 1) = 0
      ring
    have hy_dot : (x 0 - y 0) * (y 0 - y 0) + (x 1 - y 1) * (y 1 - y 1) = 0 := by ring
    have hsub' : dist (xt t) y ^ 2 - dist x y ^ 2 =
        4 * t / (1 + t ^ 2) * (u 0 * (x 0 - y 0) + u 1 * (x 1 - y 1)) +
        4 * t ^ 2 / (1 + t ^ 2) *
          ((x 0 - y 0) * (y 0 - y 0) + (x 1 - y 1) * (y 1 - y 1)) := hsub
    rw [hu_dot, hy_dot] at hsub'
    have hzero : 4 * t / (1 + t ^ 2) * 0 + 4 * t ^ 2 / (1 + t ^ 2) * 0 = 0 := by ring
    have hsq : dist (xt t) y ^ 2 = dist x y ^ 2 := by linarith
    nlinarith [dist_nonneg (x := xt t) (y := y), dist_nonneg (x := x) (y := y)]
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ B, (1 : ℝ) < dist (xt ε) z ∧ dist (xt ε) z ≤ D := by
    have hex0 : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ B,
        ∀ t : ℝ, 0 < t → t ≤ ε → (1 : ℝ) < dist (xt t) z ∧ dist (xt t) z ≤ D := by
      refine c3_exists_pos_forall_mem B
        (fun z ε => ∀ t : ℝ, 0 < t → t ≤ ε → (1 : ℝ) < dist (xt t) z ∧ dist (xt t) z ≤ D) ?_ ?_
      · intro z _ ε δ _ hδε hP t ht htδ
        exact hP t ht (le_trans htδ hδε)
      · intro z hz
        by_cases hzy : z = y
        · subst hzy
          refine ⟨1, zero_lt_one, fun t _ _ => ?_⟩
          rw [hdist_xt_y t]
          exact ⟨hxy_gt, Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx (Finset.mem_of_mem_erase hz)⟩
        · have hzA : z ∈ A := Finset.mem_of_mem_erase hz
          have hyA : y ∈ A := Finset.mem_of_mem_erase hy
          have hzx : x ≠ z := (Finset.ne_of_mem_erase hz).symm
          have h1le : (1 : ℝ) ≤ dist x z := hsepA x hx z hzA hzx
          have hDlt : dist x z < D := huniq_diam z hz hzy
          have hdub : ∀ t : ℝ, 0 < t → t ≤ (D - dist x z) / (2 * dist x y) → dist (xt t) z ≤ D := by
            intro t ht htD
            have htri : dist (xt t) z ≤ dist (xt t) x + dist x z := dist_triangle _ _ _
            have hmove : dist (xt t) x ≤ 2 * t * dist x y := hdist_xt_x_le t ht
            have hmul : t * (2 * dist x y) ≤ D - dist x z := (le_div_iff₀ (by positivity)).mp htD
            linarith
          rcases eq_or_lt_of_le h1le with h1eq | h1lt
          · refine ⟨(D - dist x z) / (2 * dist x y), div_pos (sub_pos.mpr hDlt) (by positivity), ?_⟩
            intro t ht htD
            refine ⟨?_, hdub t ht htD⟩
            have hsub := c3_arc_dist_sq_sub x y z s t hs
            dsimp only at hsub
            have hdot : (0 : ℝ) ≤ u 0 * (x 0 - z 0) + u 1 * (x 1 - z 1) := by
              change 0 ≤ (-s * (x 1 - y 1)) * (x 0 - z 0) + (s * (x 0 - y 0)) * (x 1 - z 1)
              exact hcone z hz h1eq.symm
            have hcurv : (1 / 2 : ℝ) ≤ (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) :=
              c3_arc_curvature_ge_half x y z (by linarith) (hsepA z hzA y hyA hzy)
            have ht1_nonneg : 0 ≤ 4 * t / (1 + t ^ 2) * (u 0 * (x 0 - z 0) + u 1 * (x 1 - z 1)) := by
              have : 0 ≤ 4 * t / (1 + t ^ 2) := by positivity
              exact mul_nonneg this hdot
            have ht2_pos : 0 < 4 * t ^ 2 / (1 + t ^ 2) *
                ((x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1)) := by
              have h1 : 0 < 4 * t ^ 2 / (1 + t ^ 2) := by positivity
              have h2 : (0 : ℝ) < (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) := by linarith
              exact mul_pos h1 h2
            have hsub' : dist (xt t) z ^ 2 - dist x z ^ 2 =
                4 * t / (1 + t ^ 2) * (u 0 * (x 0 - z 0) + u 1 * (x 1 - z 1)) +
                4 * t ^ 2 / (1 + t ^ 2) *
                  ((x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1)) := hsub
            have hgt1 : (1 : ℝ) < dist (xt t) z ^ 2 := by
              rw [← h1eq, one_pow] at hsub'
              linarith
            nlinarith [dist_nonneg (x := xt t) (y := z)]
          · set εz : ℝ := min ((D - dist x z) / (2 * dist x y)) ((dist x z - 1) / (4 * dist x y))
            have hεz_pos : 0 < εz :=
              lt_min (div_pos (sub_pos.mpr hDlt) (by positivity))
                (div_pos (sub_pos.mpr h1lt) (by positivity))
            refine ⟨εz, hεz_pos, ?_⟩
            intro t ht htε
            refine ⟨?_, hdub t ht (le_trans htε (min_le_left _ _))⟩
            have htri : dist x z ≤ dist x (xt t) + dist (xt t) z := dist_triangle _ _ _
            have hmove : dist x (xt t) ≤ 2 * t * dist x y := by
              rw [dist_comm]; exact hdist_xt_x_le t ht
            have htsep : t ≤ (dist x z - 1) / (4 * dist x y) := le_trans htε (min_le_right _ _)
            have hmul : t * (4 * dist x y) ≤ dist x z - 1 := (le_div_iff₀ (by positivity)).mp htsep
            linarith
    rcases hex0 with ⟨ε, hε_pos, hε⟩
    exact ⟨ε, hε_pos, fun z hz => hε z hz ε hε_pos le_rfl⟩
  rcases hex with ⟨ε, hε_pos, hε⟩
  have hpx : xt ε ≠ x := by
    intro heq
    have h0 := hdist_xt_x ε hε_pos
    rw [heq, dist_self] at h0
    have hpos : 0 < (2 * ε / Real.sqrt (1 + ε ^ 2)) * dist x y := by positivity
    linarith
  exact c4_h_eq_top_of_strict_teleport hn hA hx hpx
    (fun z hz => (hε z hz).1)
    (fun z hz => (hε z hz).2)

lemma c4_h_eq_top_of_unique_diam_partner_and_unit_deg_le_one {n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hy : y ∈ A.erase x)
    (hxy_gt : (1 : ℝ) < dist x y)
    (huniq_diam : ∀ z ∈ A.erase x, z ≠ y → dist x z < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hdeg : ∀ w₁ ∈ A.erase x, ∀ w₂ ∈ A.erase x, dist x w₁ = 1 → dist x w₂ = 1 → w₁ = w₂) :
    Erdos103.h n = ⊤ := by
  by_cases hex : ∃ w ∈ A.erase x, dist x w = 1
  · rcases hex with ⟨w, hw, hxw⟩
    set d : ℝ := -(x 1 - y 1) * (x 0 - w 0) + (x 0 - y 0) * (x 1 - w 1)
    by_cases hd : 0 ≤ d
    · refine c4_h_eq_top_of_arc_flex hn hA hx hy hxy_gt huniq_diam (s := 1) (by norm_num) ?_
      intro z hz hxz
      have hzw : z = w := hdeg z hz w hw hxz hxw
      rw [hzw]
      have hEq : -(1 : ℝ) * (x 1 - y 1) * (x 0 - w 0) + 1 * (x 0 - y 0) * (x 1 - w 1) = d := by
        simp only [d]; ring
      linarith
    · refine c4_h_eq_top_of_arc_flex hn hA hx hy hxy_gt huniq_diam (s := -1) (by norm_num) ?_
      intro z hz hxz
      have hzw : z = w := hdeg z hz w hw hxz hxw
      rw [hzw]
      have hEq : -((-1 : ℝ) * (x 1 - y 1)) * (x 0 - w 0) + (-1 * (x 0 - y 0)) * (x 1 - w 1) = -d := by
        simp only [d]; ring
      linarith
  · push Not at hex
    refine c4_h_eq_top_of_arc_flex hn hA hx hy hxy_gt huniq_diam (s := 1) (by norm_num) ?_
    intro z hz hxz
    exact (hex z hz hxz).elim

lemma c4_exists_diam_partner_of_support_normal {n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A) (hrigid : Erdos103.h n ≠ ⊤)
    {x v : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hv : v ≠ 0)
    (hsupp : ∀ z ∈ A.erase x, (0 : ℝ) ≤ v 0 * (x 0 - z 0) + v 1 * (x 1 - z 1)) :
    ∃ y ∈ A.erase x, dist x y = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_contra hno
  push Not at hno
  have hlt : ∀ z ∈ A.erase x, dist x z < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro z hz
    have hle := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx (Finset.mem_of_mem_erase hz)
    exact lt_of_le_of_ne hle (hno z hz)
  exact hrigid (c4_h_eq_top_of_halfplane_flex hn hA hx hv hlt (fun z hz _ => hsupp z hz))

lemma c4_three_unit_neighbors_of_non_diam {n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A) (hrigid : Erdos103.h n ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A)
    (hno_diam : ∀ z ∈ A.erase x, dist x z < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ w₁ ∈ A.erase x, ∃ w₂ ∈ A.erase x, ∃ w₃ ∈ A.erase x,
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      dist x w₁ = 1 ∧ dist x w₂ = 1 ∧ dist x w₃ = 1 := by
  by_contra hno
  push Not at hno
  by_cases h1 : ∃ w₁ ∈ A.erase x, dist x w₁ = 1
  · rcases h1 with ⟨w₁, hw₁, hxw₁⟩
    by_cases h2 : ∃ w₂ ∈ A.erase x, w₂ ≠ w₁ ∧ dist x w₂ = 1
    · rcases h2 with ⟨w₂, hw₂, hw21, hxw₂⟩
      refine hrigid (c4_h_eq_top_of_non_diam_unit_deg_le_two hn hA hx hno_diam
        (w₁ := w₁) (w₂ := w₂) ?_)
      intro z hz hxz
      by_contra hne
      push Not at hne
      exact (hno w₁ hw₁ w₂ hw₂ z hz hw21.symm (Ne.symm hne.1) (Ne.symm hne.2) hxw₁ hxw₂) hxz
    · push Not at h2
      refine hrigid (c4_h_eq_top_of_non_diam_unit_deg_le_two hn hA hx hno_diam
        (w₁ := w₁) (w₂ := w₁) ?_)
      intro z hz hxz
      by_contra hne
      push Not at hne
      exact (h2 z hz hne.1) hxz
  · push Not at h1
    refine hrigid (c4_h_eq_top_of_non_diam_unit_deg_le_two hn hA hx hno_diam
      (w₁ := x) (w₂ := x) ?_)
    intro z hz hxz
    exact (h1 z hz hxz).elim

lemma c4_two_unit_neighbors_of_unique_diam {n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A) (hrigid : Erdos103.h n ≠ ⊤)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hy : y ∈ A.erase x)
    (hxy_gt : (1 : ℝ) < dist x y)
    (huniq_diam : ∀ z ∈ A.erase x, z ≠ y → dist x z < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ w₁ ∈ A.erase x, ∃ w₂ ∈ A.erase x,
      w₁ ≠ w₂ ∧ dist x w₁ = 1 ∧ dist x w₂ = 1 := by
  by_contra hno
  push Not at hno
  refine hrigid (c4_h_eq_top_of_unique_diam_partner_and_unit_deg_le_one hn hA hx hy hxy_gt huniq_diam ?_)
  intro w₁ hw₁ w₂ hw₂ hxw₁ hxw₂
  by_contra hne
  exact (hno w₁ hw₁ w₂ hw₂ hne hxw₁) hxw₂

lemma c4_saturated_of_rigid {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A) (hrigid : Erdos103.h n ≠ ⊤)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hdiam : ∀ z ∈ A, dist p z ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ z ∈ A, dist p z ≤ 1 := by
  by_contra hno
  push Not at hno
  exact hrigid (c4_h_eq_top_of_non_saturated hn hA hno hdiam)

lemma c4_exists_unit_contact_of_rigid_replace {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A) (hrigid : Erdos103.h n ≠ ⊤)
    {x p : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hpx : p ≠ x)
    (hsep : ∀ z ∈ A.erase x, (1 : ℝ) ≤ dist p z)
    (hdiam : ∀ z ∈ A.erase x, dist p z ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ z ∈ A.erase x, dist p z = 1 := by
  by_contra hno
  push Not at hno
  have hstrict : ∀ z ∈ A.erase x, (1 : ℝ) < dist p z := by
    intro z hz
    exact lt_of_le_of_ne (hsep z hz) (Ne.symm (hno z hz))
  exact hrigid (c4_h_eq_top_of_strict_teleport hn hA hx hpx hstrict hdiam)

lemma c4_no_four_equidistant_unit_in_R2 (a b c d : EuclideanSpace ℝ (Fin 2))
    (hab : dist a b = 1) (hac : dist a c = 1) (had : dist a d = 1)
    (hbc : dist b c = 1) (hbd : dist b d = 1) (hcd : dist c d = 1) :
    False := by
  set u0 : ℝ := b 0 - a 0
  set u1 : ℝ := b 1 - a 1
  set v0 : ℝ := c 0 - a 0
  set v1 : ℝ := c 1 - a 1
  set w0 : ℝ := d 0 - a 0
  set w1 : ℝ := d 1 - a 1
  have hu : u0 ^ 2 + u1 ^ 2 = 1 := by
    have h := c2_dist_sq_eq b a
    rw [dist_comm, hab, one_pow] at h
    exact h.symm
  have hv : v0 ^ 2 + v1 ^ 2 = 1 := by
    have h := c2_dist_sq_eq c a
    rw [dist_comm, hac, one_pow] at h
    exact h.symm
  have hw : w0 ^ 2 + w1 ^ 2 = 1 := by
    have h := c2_dist_sq_eq d a
    rw [dist_comm, had, one_pow] at h
    exact h.symm
  have huv : u0 * v0 + u1 * v1 = 1 / 2 := by
    have h := c2_dist_sq_eq b c
    rw [hbc, one_pow] at h
    have hdiff : (u0 - v0) ^ 2 + (u1 - v1) ^ 2 = 1 := by
      have : (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 = (u0 - v0) ^ 2 + (u1 - v1) ^ 2 := by
        simp only [u0, u1, v0, v1]; ring
      linarith
    nlinarith
  have huw : u0 * w0 + u1 * w1 = 1 / 2 := by
    have h := c2_dist_sq_eq b d
    rw [hbd, one_pow] at h
    have hdiff : (u0 - w0) ^ 2 + (u1 - w1) ^ 2 = 1 := by
      have : (b 0 - d 0) ^ 2 + (b 1 - d 1) ^ 2 = (u0 - w0) ^ 2 + (u1 - w1) ^ 2 := by
        simp only [u0, u1, w0, w1]; ring
      linarith
    nlinarith
  have hvw : v0 * w0 + v1 * w1 = 1 / 2 := by
    have h := c2_dist_sq_eq c d
    rw [hcd, one_pow] at h
    have hdiff : (v0 - w0) ^ 2 + (v1 - w1) ^ 2 = 1 := by
      have : (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 = (v0 - w0) ^ 2 + (v1 - w1) ^ 2 := by
        simp only [v0, v1, w0, w1]; ring
      linarith
    nlinarith
  have hgram :
      (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) * (w0 ^ 2 + w1 ^ 2) +
        2 * (u0 * v0 + u1 * v1) * (u0 * w0 + u1 * w1) * (v0 * w0 + v1 * w1) -
        (u0 ^ 2 + u1 ^ 2) * (v0 * w0 + v1 * w1) ^ 2 -
        (v0 ^ 2 + v1 ^ 2) * (u0 * w0 + u1 * w1) ^ 2 -
        (w0 ^ 2 + w1 ^ 2) * (u0 * v0 + u1 * v1) ^ 2 = 0 := by
    ring
  rw [hu, hv, hw, huv, huw, hvw] at hgram
  norm_num at hgram

lemma c4_one_lt_diam_of_four_le {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 4 ≤ n) (hcard : A.card = n)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (1 : ℝ) ≤ dist p q) :
    (1 : ℝ) < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨a, ha⟩
  have hne1 : (A.erase a).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one ha; omega)
  rcases hne1 with ⟨b, hb⟩
  have hbA : b ∈ A := Finset.mem_of_mem_erase hb
  have hab_ne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have hne2 : ((A.erase a).erase b).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_erase_add_one ha
    have h2 := Finset.card_erase_add_one hb
    omega)
  rcases hne2 with ⟨c, hc⟩
  have hc1 : c ∈ A.erase a := Finset.mem_of_mem_erase hc
  have hcA : c ∈ A := Finset.mem_of_mem_erase hc1
  have hbc_ne : b ≠ c := (Finset.ne_of_mem_erase hc).symm
  have hac_ne : a ≠ c := (Finset.ne_of_mem_erase hc1).symm
  have hne3 : (((A.erase a).erase b).erase c).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_erase_add_one ha
    have h2 := Finset.card_erase_add_one hb
    have h3 := Finset.card_erase_add_one hc
    omega)
  rcases hne3 with ⟨d, hd⟩
  have hd2 : d ∈ (A.erase a).erase b := Finset.mem_of_mem_erase hd
  have hd1 : d ∈ A.erase a := Finset.mem_of_mem_erase hd2
  have hdA : d ∈ A := Finset.mem_of_mem_erase hd1
  have hcd_ne : c ≠ d := (Finset.ne_of_mem_erase hd).symm
  have hbd_ne : b ≠ d := (Finset.ne_of_mem_erase hd2).symm
  have had_ne : a ≠ d := (Finset.ne_of_mem_erase hd1).symm
  by_contra hle
  push Not at hle
  have hEq : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 := by
    intro p hp q hq hpq
    have h1 := hsep p hp q hq hpq
    have h2 := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    linarith
  exact c4_no_four_equidistant_unit_in_R2 a b c d
    (hEq a ha b hbA hab_ne) (hEq a ha c hcA hac_ne) (hEq a ha d hdA had_ne)
    (hEq b hbA c hcA hbc_ne) (hEq b hbA d hdA hbd_ne) (hEq c hcA d hdA hcd_ne)

lemma c4_le_h_of_sqDistSum_inj {n k : ℕ}
    (F : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    (hmin : ∀ i : Fin k, Erdos103.IsMinimiser n (F i))
    (hinj : Function.Injective (fun i => c4_sqDistSum (F i))) :
    (k : ℕ∞) ≤ Erdos103.h n := by
  have hF_inj : Function.Injective F := by
    intro i j hij
    exact hinj (congrArg c4_sqDistSum hij)
  have hcard : (Finset.univ.image F).card = k := by
    rw [Finset.card_image_of_injective _ hF_inj, Finset.card_univ, Fintype.card_fin]
  have hle := c1_le_h_of_finset n (Finset.univ.image F)
    (by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      exact hmin i)
    (by
      intro A hA B hB hAB hcong
      rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      exact hAB (congrArg F (hinj (c4_congruent_sqDistSum_eq hcong))))
  simpa only [hcard] using hle

lemma c4_le_h_of_strict_sqDistSum_chain {n k : ℕ}
    (F : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
    (hmin : ∀ i : Fin k, Erdos103.IsMinimiser n (F i))
    (hmono : StrictMono (fun i => c4_sqDistSum (F i))) :
    (k : ℕ∞) ≤ Erdos103.h n := by
  have hF_inj : Function.Injective F := by
    intro i j hij
    apply hmono.injective
    exact congrArg c4_sqDistSum hij
  have hcard : (Finset.univ.image F).card = k := by
    rw [Finset.card_image_of_injective _ hF_inj, Finset.card_univ, Fintype.card_fin]
  have hle := c1_le_h_of_finset n (Finset.univ.image F)
    (by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      exact hmin i)
    (by
      intro A hA B hB hAB hcong
      rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      have hsq : c4_sqDistSum (F i) = c4_sqDistSum (F j) := c4_congruent_sqDistSum_eq hcong
      exact hAB (congrArg F (hmono.injective hsq)))
  simpa only [hcard] using hle

lemma c4_sqDistSum_replace_sub {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {x p : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hp : p ∉ A.erase x) :
    c4_sqDistSum (insert p (A.erase x)) - c4_sqDistSum A =
      2 * ∑ z ∈ A.erase x, (dist p z ^ 2 - dist x z ^ 2) := by
  have hx_not : x ∉ A.erase x := Finset.notMem_erase x A
  have hA_sq := c4_sqDistSum_insert hx_not
  rw [Finset.insert_erase hx] at hA_sq
  rw [c4_sqDistSum_insert hp, hA_sq, Finset.sum_sub_distrib]
  ring

lemma c4_sqDistSum_replace_centroid {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {x p : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A) (hp : p ∉ A.erase x)
    (hB_ne : (A.erase x).Nonempty) :
    let B := A.erase x
    let μ : EuclideanSpace ℝ (Fin 2) := ((B.card : ℝ)⁻¹) • (∑ z ∈ B, z)
    c4_sqDistSum (insert p B) - c4_sqDistSum A =
      2 * (B.card : ℝ) * (dist p μ ^ 2 - dist x μ ^ 2) := by
  intro B μ
  have hcard_ne : (B.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB_ne).ne'
  have hsum0 : ∑ z ∈ B, z 0 = (B.card : ℝ) * μ 0 := by
    have hμ0 : μ 0 = (B.card : ℝ)⁻¹ * (∑ z ∈ B, z) 0 := rfl
    rw [hμ0, c2_sum_apply_fin2]
    field_simp
  have hsum1 : ∑ z ∈ B, z 1 = (B.card : ℝ) * μ 1 := by
    have hμ1 : μ 1 = (B.card : ℝ)⁻¹ * (∑ z ∈ B, z) 1 := rfl
    rw [hμ1, c2_sum_apply_fin2]
    field_simp
  rw [c4_sqDistSum_replace_sub hx hp]
  have hterm : ∀ z ∈ B, dist p z ^ 2 - dist x z ^ 2 =
      ((p 0 ^ 2 + p 1 ^ 2) - (x 0 ^ 2 + x 1 ^ 2)) -
        2 * (p 0 - x 0) * z 0 - 2 * (p 1 - x 1) * z 1 := by
    intro z _
    rw [c2_dist_sq_eq, c2_dist_sq_eq]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum0, hsum1]
  rw [c2_dist_sq_eq p μ, c2_dist_sq_eq x μ]
  ring

lemma c4_isMinimiser_of_single_point_replace {n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : Erdos103.IsMinimiser n A)
    {x p : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A)
    (hsep : ∀ z ∈ A.erase x, (1 : ℝ) ≤ dist p z)
    (hdiam : ∀ z ∈ A.erase x, dist p z ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    Erdos103.IsMinimiser n (insert p (A.erase x)) := by
  have hdefs := c3_probe_defs hA
  have hcardA : A.card = n := hdefs.1
  have hsepA : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → (1 : ℝ) ≤ dist u w := by
    intro u hu w hw huw
    have h1 := hdefs.2 hu hw huw
    dsimp only at h1
    rw [edist_dist] at h1
    have h2 : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (dist u w) := by
      simpa only [ENNReal.ofReal_one] using h1
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h2
  have hp_notmem : p ∉ A.erase x := by
    intro hmem
    have h1 := hsep p hmem
    rw [dist_self] at h1
    linarith
  have hcardF : (insert p (A.erase x)).card = n := by
    rw [Finset.card_insert_of_notMem hp_notmem]
    simpa only [hcardA] using Finset.card_erase_add_one hx
  have hsepF : ∀ u ∈ insert p (A.erase x), ∀ w ∈ insert p (A.erase x), u ≠ w → (1 : ℝ) ≤ dist u w := by
    intro u hu w hw huw
    simp only [Finset.mem_insert] at hu hw
    rcases hu with rfl | huB <;> rcases hw with rfl | hwB
    · exact (huw rfl).elim
    · exact hsep w hwB
    · rw [dist_comm]; exact hsep u huB
    · exact hsepA u (Finset.mem_of_mem_erase huB) w (Finset.mem_of_mem_erase hwB) huw
  have hdiamF : ∀ u ∈ insert p (A.erase x), ∀ w ∈ insert p (A.erase x),
      dist u w ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro u hu w hw
    simp only [Finset.mem_insert] at hu hw
    rcases hu with rfl | huB <;> rcases hw with rfl | hwB
    · rw [dist_self]; exact Metric.diam_nonneg
    · exact hdiam w hwB
    · rw [dist_comm]; exact hdiam u huB
    · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
        (Finset.mem_of_mem_erase huB) (Finset.mem_of_mem_erase hwB)
  exact c3_isMinimiser_of_diam_le hA hcardF hsepF hdiamF

lemma c4_sqDistSum_lt_of_outward_replace {n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A)
    {x p : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A)
    (hsep : ∀ z ∈ A.erase x, (1 : ℝ) ≤ dist p z)
    (hout : dist x ((((A.erase x).card : ℝ)⁻¹) • (∑ z ∈ A.erase x, z)) <
      dist p ((((A.erase x).card : ℝ)⁻¹) • (∑ z ∈ A.erase x, z))) :
    c4_sqDistSum A < c4_sqDistSum (insert p (A.erase x)) := by
  have hdefs := c3_probe_defs hA
  have hcardA : A.card = n := hdefs.1
  have hBc : (A.erase x).card + 1 = n := by
    simpa only [hcardA] using Finset.card_erase_add_one hx
  have hB_pos : 0 < (A.erase x).card := by omega
  have hB_ne : (A.erase x).Nonempty := Finset.card_pos.mp hB_pos
  have hp_notmem : p ∉ A.erase x := by
    intro hmem
    have h1 := hsep p hmem
    rw [dist_self] at h1
    linarith
  have hsub := c4_sqDistSum_replace_centroid hx hp_notmem hB_ne
  dsimp only at hsub
  have hcard_pos : (0 : ℝ) < ((A.erase x).card : ℝ) := by exact_mod_cast hB_pos
  have hsq_lt : dist x ((((A.erase x).card : ℝ)⁻¹) • (∑ z ∈ A.erase x, z)) ^ 2 <
      dist p ((((A.erase x).card : ℝ)⁻¹) • (∑ z ∈ A.erase x, z)) ^ 2 := by
    nlinarith [dist_nonneg (x := x) (y := (((A.erase x).card : ℝ)⁻¹) • (∑ z ∈ A.erase x, z)),
      dist_nonneg (x := p) (y := (((A.erase x).card : ℝ)⁻¹) • (∑ z ∈ A.erase x, z))]
  nlinarith

lemma c4_le_h_of_single_point_replacements {n k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hn : 2 ≤ n) (hA : Erdos103.IsMinimiser n A)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ A)
    (P : Fin k → EuclideanSpace ℝ (Fin 2))
    (hsep : ∀ i, ∀ z ∈ A.erase x, (1 : ℝ) ≤ dist (P i) z)
    (hdiam : ∀ i, ∀ z ∈ A.erase x, dist (P i) z ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hradius : Function.Injective (fun i =>
      dist (P i) ((((A.erase x).card : ℝ)⁻¹) • (∑ z ∈ A.erase x, z)))) :
    (k : ℕ∞) ≤ Erdos103.h n := by
  have hdefs := c3_probe_defs hA
  have hcardA : A.card = n := hdefs.1
  have hsepA : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → (1 : ℝ) ≤ dist u w := by
    intro u hu w hw huw
    have h1 := hdefs.2 hu hw huw
    dsimp only at h1
    rw [edist_dist] at h1
    have h2 : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (dist u w) := by
      simpa only [ENNReal.ofReal_one] using h1
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h2
  set B : Finset (EuclideanSpace ℝ (Fin 2)) := A.erase x
  set D : ℝ := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  set μ : EuclideanSpace ℝ (Fin 2) := ((B.card : ℝ)⁻¹) • (∑ z ∈ B, z)
  have hBc : B.card + 1 = n := by
    simpa only [B, hcardA] using Finset.card_erase_add_one hx
  have hB_pos : 0 < B.card := by omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp hB_pos
  have hP_notmem : ∀ i, P i ∉ B := by
    intro i hmem
    have h1 := hsep i (P i) hmem
    rw [dist_self] at h1
    linarith
  let F : Fin k → Finset (EuclideanSpace ℝ (Fin 2)) := fun i => insert (P i) B
  refine c4_le_h_of_sqDistSum_inj F ?_ ?_
  · intro i
    have hcardF : (F i).card = n := by
      simp only [F, Finset.card_insert_of_notMem (hP_notmem i)]
      exact hBc
    have hsepF : ∀ u ∈ F i, ∀ w ∈ F i, u ≠ w → (1 : ℝ) ≤ dist u w := by
      intro u hu w hw huw
      simp only [F, Finset.mem_insert] at hu hw
      rcases hu with rfl | huB <;> rcases hw with rfl | hwB
      · exact (huw rfl).elim
      · exact hsep i w hwB
      · rw [dist_comm]; exact hsep i u huB
      · exact hsepA u (Finset.mem_of_mem_erase huB) w (Finset.mem_of_mem_erase hwB) huw
    have hdiamF : ∀ u ∈ F i, ∀ w ∈ F i, dist u w ≤ D := by
      intro u hu w hw
      simp only [F, Finset.mem_insert] at hu hw
      rcases hu with rfl | huB <;> rcases hw with rfl | hwB
      · rw [dist_self]; exact Metric.diam_nonneg
      · exact hdiam i w hwB
      · rw [dist_comm]; exact hdiam i u huB
      · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_of_mem_erase huB) (Finset.mem_of_mem_erase hwB)
    exact c3_isMinimiser_of_diam_le hA hcardF hsepF hdiamF
  · intro i j hij
    have hi := c4_sqDistSum_replace_centroid hx (hP_notmem i) hB_ne
    have hj := c4_sqDistSum_replace_centroid hx (hP_notmem j) hB_ne
    dsimp only at hi hj
    have hcard_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_pos
    have hsq_eq : dist (P i) μ ^ 2 = dist (P j) μ ^ 2 := by
      have h0 : 2 * (B.card : ℝ) * (dist (P i) μ ^ 2 - dist x μ ^ 2) =
          2 * (B.card : ℝ) * (dist (P j) μ ^ 2 - dist x μ ^ 2) := by
        rw [← hi, ← hj]
        exact congrArg (fun r => r - c4_sqDistSum A) hij
      nlinarith
    have hdist_eq : dist (P i) μ = dist (P j) μ := by
      nlinarith [dist_nonneg (x := P i) (y := μ), dist_nonneg (x := P j) (y := μ)]
    exact hradius hdist_eq

lemma c4_le_h_of_outward_hop_chain {n k : ℕ} (hn : 2 ≤ n)
    (F : Fin (k + 1) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hmin0 : Erdos103.IsMinimiser n (F 0))
    (hstep : ∀ i : Fin k, ∃ x ∈ F i.castSucc, ∃ p,
      F i.succ = insert p ((F i.castSucc).erase x) ∧
      (∀ z ∈ (F i.castSucc).erase x, (1 : ℝ) ≤ dist p z) ∧
      (∀ z ∈ (F i.castSucc).erase x,
        dist p z ≤ Metric.diam ((F i.castSucc : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      dist x (((((F i.castSucc).erase x).card : ℝ)⁻¹) • (∑ z ∈ (F i.castSucc).erase x, z)) <
        dist p (((((F i.castSucc).erase x).card : ℝ)⁻¹) • (∑ z ∈ (F i.castSucc).erase x, z))) :
    ((k + 1 : ℕ) : ℕ∞) ≤ Erdos103.h n := by
  have hmin : ∀ i : Fin (k + 1), Erdos103.IsMinimiser n (F i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact hmin0
    | succ j ih =>
      rcases hstep j with ⟨x, hx, p, hEq, hsep, hdiam, _⟩
      rw [hEq]
      exact c4_isMinimiser_of_single_point_replace ih hx hsep hdiam
  have hmono : StrictMono (fun i : Fin (k + 1) => c4_sqDistSum (F i)) := by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro j
    rcases hstep j with ⟨x, hx, p, hEq, hsep, _, hout⟩
    rw [hEq]
    exact c4_sqDistSum_lt_of_outward_replace hn (hmin j.castSucc) hx hsep hout
  exact c4_le_h_of_strict_sqDistSum_chain F hmin hmono

noncomputable def c4_dp_fin (u v : ℝ) : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => c4_test_pt (-10) 0
  | 1 => c4_test_pt 10 0
  | 2 => c4_test_pt (-2) (3 / 5)
  | 3 => c4_test_pt (-2) (-3 / 5)
  | 4 => c4_test_pt 4 (3 / 5)
  | 5 => c4_test_pt 4 (-3 / 5)
  | 6 => c4_test_pt u 0
  | 7 => c4_test_pt v 0

lemma c4_tendsto_h_nhds_top_of_forall_nat_eventually_le
    (hgap : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, (M : ℕ∞) ≤ Erdos103.h n) :
    Filter.Tendsto Erdos103.h Filter.atTop (nhds ⊤) := by
  rw [Filter.atTop_basis.tendsto_iff nhds_top_basis]
  intro a ha
  lift a to ℕ using ne_top_of_lt ha
  rcases hgap (a + 1) with ⟨N, hN⟩
  refine ⟨N, trivial, fun n hn => ?_⟩
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self a) (hN n hn)

lemma c4_target_of_open_gap
    (h_gap : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (∃ A, Erdos103.IsMinimiser n A ∧ ∃ x ∈ A, ∃ p, p ≠ x ∧
        (∀ z ∈ A.erase x, (1 : ℝ) < dist p z) ∧
        (∀ z ∈ A.erase x, dist p z ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))))) ∨
      (∃ F : Fin M → Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ i, Erdos103.IsMinimiser n (F i)) ∧ StrictMono (fun i => c4_sqDistSum (F i)))) :
    Filter.Tendsto Erdos103.h Filter.atTop (nhds ⊤) := by
  refine c4_tendsto_h_nhds_top_of_forall_nat_eventually_le ?_
  intro M
  rcases h_gap M with ⟨N, hN⟩
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  rcases hN n hnN with ⟨A, hA, x, hx, p, hpx, hsep, hdiam⟩ | ⟨F, hmin, hmono⟩
  · rw [c4_h_eq_top_of_strict_teleport hn2 hA hx hpx hsep hdiam]
    exact le_top
  · exact c4_le_h_of_strict_sqDistSum_chain F hmin hmono

lemma c4_target_of_teleport_or_outward_hop_chain
    (h_gap : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (∃ A, Erdos103.IsMinimiser n A ∧ ∃ x ∈ A, ∃ p, p ≠ x ∧
        (∀ z ∈ A.erase x, (1 : ℝ) < dist p z) ∧
        (∀ z ∈ A.erase x, dist p z ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))))) ∨
      (∃ F : Fin (M + 1) → Finset (EuclideanSpace ℝ (Fin 2)),
        Erdos103.IsMinimiser n (F 0) ∧
        ∀ i : Fin M, ∃ x ∈ F i.castSucc, ∃ p,
          F i.succ = insert p ((F i.castSucc).erase x) ∧
          (∀ z ∈ (F i.castSucc).erase x, (1 : ℝ) ≤ dist p z) ∧
          (∀ z ∈ (F i.castSucc).erase x,
            dist p z ≤ Metric.diam ((F i.castSucc : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) ∧
          dist x (((((F i.castSucc).erase x).card : ℝ)⁻¹) • (∑ z ∈ (F i.castSucc).erase x, z)) <
            dist p (((((F i.castSucc).erase x).card : ℝ)⁻¹) • (∑ z ∈ (F i.castSucc).erase x, z)))) :
    Filter.Tendsto Erdos103.h Filter.atTop (nhds ⊤) := by
  refine c4_tendsto_h_nhds_top_of_forall_nat_eventually_le ?_
  intro M
  rcases h_gap M with ⟨N, hN⟩
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  rcases hN n hnN with ⟨A, hA, x, hx, p, hpx, hsep, hdiam⟩ | ⟨F, hmin0, hstep⟩
  · rw [c4_h_eq_top_of_strict_teleport hn2 hA hx hpx hsep hdiam]
    exact le_top
  · exact le_trans (by exact_mod_cast Nat.le_succ M) (c4_le_h_of_outward_hop_chain hn2 F hmin0 hstep)

lemma c4_turn1_dist_sq_nonneg (x y : EuclideanSpace ℝ (Fin 2)) :
    (0 : ℝ) ≤ dist x y ^ 2 :=
  sq_nonneg (dist x y)

lemma c4_dp_fin_0 (u v : ℝ) : c4_dp_fin u v 0 = c4_test_pt (-10) 0 := rfl

lemma c4_dp_fin_1 (u v : ℝ) : c4_dp_fin u v 1 = c4_test_pt 10 0 := rfl

lemma c4_dp_fin_2 (u v : ℝ) : c4_dp_fin u v 2 = c4_test_pt (-2) (3 / 5) := rfl

lemma c4_dp_fin_3 (u v : ℝ) : c4_dp_fin u v 3 = c4_test_pt (-2) (-3 / 5) := rfl

lemma c4_dp_fin_4 (u v : ℝ) : c4_dp_fin u v 4 = c4_test_pt 4 (3 / 5) := rfl

lemma c4_dp_fin_5 (u v : ℝ) : c4_dp_fin u v 5 = c4_test_pt 4 (-3 / 5) := rfl

lemma c4_dp_fin_6 (u v : ℝ) : c4_dp_fin u v 6 = c4_test_pt u 0 := rfl

lemma c4_dp_fin_7 (u v : ℝ) : c4_dp_fin u v 7 = c4_test_pt v 0 := rfl

lemma c5_probe_defs : True := by
  have _ := @Erdos103.IsMinimiser
  have _ := @c4_sqDistSum
  trivial

lemma c5_dist_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma c5_card_arc_le {r : ℝ} {R : ℕ} {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (a b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hr0 : 0 ≤ r) (hr : r ≤ (R : ℝ))
    (hsq : ∀ x ∈ T, a x ^ 2 + b x ^ 2 = r ^ 2)
    (hdom : ∀ x ∈ T, |a x| ≤ b x)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 : ℝ) ≤ (a x - a y) ^ 2 + (b x - b y) ^ 2) :
    T.card ≤ 4 * R + 1 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℕ := fun x => Nat.floor (2 * (a x + (R : ℝ)))
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have ha_bounds : ∀ x ∈ T, -(R : ℝ) ≤ a x ∧ a x ≤ (R : ℝ) := by
    intro x hx
    have h1 := hsq x hx
    have ha_sq : a x ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith only [h1, hr0, hr]
    constructor <;> nlinarith only [ha_sq, hR0]
  have hmaps : ∀ x ∈ T, f x ∈ Finset.range (4 * R + 1) := by
    intro x hx
    rw [Finset.mem_range]
    have ⟨ha_lo, ha_hi⟩ := ha_bounds x hx
    have hlt : 2 * (a x + (R : ℝ)) < ((4 * R + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact (Nat.floor_lt (by linarith)).2 hlt
  have hinj : Set.InjOn f (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy hxy_eq
    by_contra hne
    have hx' : x ∈ T := Finset.mem_coe.mp hx
    have hy' : y ∈ T := Finset.mem_coe.mp hy
    have hsx := hsq x hx'
    have hsy := hsq y hy'
    have hdx := abs_le.mp (hdom x hx')
    have hdy := abs_le.mp (hdom y hy')
    have hsp := hsep x hx' y hy' hne
    have hbx : 0 ≤ b x := by linarith only [hdx.1, hdx.2]
    have hby : 0 ≤ b y := by linarith only [hdy.1, hdy.2]
    have hbpos : 0 < b x + b y := by
      by_contra hle
      have hbx0 : b x = 0 := by linarith only [hbx, hby, hle]
      have hby0 : b y = 0 := by linarith only [hbx, hby, hle]
      have hax0 : a x = 0 := by linarith only [hdx.1, hdx.2, hbx0]
      have hay0 : a y = 0 := by linarith only [hdy.1, hdy.2, hby0]
      rw [hbx0, hby0, hax0, hay0] at hsp
      norm_num at hsp
    have hdiff : (b x - b y) * (b x + b y) = (a y - a x) * (a y + a x) := by linarith only [hsx, hsy]
    have hsum_lo : -(b x + b y) ≤ a y + a x := by linarith only [hdx.1, hdy.1]
    have hsum_hi : a y + a x ≤ b x + b y := by linarith only [hdx.2, hdy.2]
    have hsum_sq : (a y + a x) ^ 2 ≤ (b x + b y) ^ 2 := by nlinarith only [hsum_lo, hsum_hi]
    have h1 : (b x - b y) ^ 2 * (b x + b y) ^ 2 = (a x - a y) ^ 2 * (a y + a x) ^ 2 := by
      calc (b x - b y) ^ 2 * (b x + b y) ^ 2
          = ((b x - b y) * (b x + b y)) ^ 2 := by ring
        _ = ((a y - a x) * (a y + a x)) ^ 2 := by rw [hdiff]
        _ = (a x - a y) ^ 2 * (a y + a x) ^ 2 := by ring
    have hmul_sq : (b x - b y) ^ 2 * (b x + b y) ^ 2 ≤ (a x - a y) ^ 2 * (b x + b y) ^ 2 := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
    have hb_le : (b x - b y) ^ 2 ≤ (a x - a y) ^ 2 :=
      le_of_mul_le_mul_right hmul_sq (sq_pos_of_pos hbpos)
    have ha_gap : (1 : ℝ) ≤ 2 * (a x - a y) ^ 2 := by linarith only [hsp, hb_le]
    have hux : 0 ≤ 2 * (a x + (R : ℝ)) := by linarith only [(ha_bounds x hx').1]
    have huy : 0 ≤ 2 * (a y + (R : ℝ)) := by linarith only [(ha_bounds y hy').1]
    have hfx_le : ((f x : ℕ) : ℝ) ≤ 2 * (a x + (R : ℝ)) := Nat.floor_le hux
    have hfx_lt : 2 * (a x + (R : ℝ)) < ((f x : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfy_le : ((f y : ℕ) : ℝ) ≤ 2 * (a y + (R : ℝ)) := Nat.floor_le huy
    have hfy_lt : 2 * (a y + (R : ℝ)) < ((f y : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfeq : ((f x : ℕ) : ℝ) = ((f y : ℕ) : ℝ) := by exact_mod_cast hxy_eq
    have hd1 : 2 * (a x - a y) < 1 := by linarith only [hfx_lt, hfy_le, hfeq]
    have hd2 : -1 < 2 * (a x - a y) := by linarith only [hfx_le, hfy_lt, hfeq]
    nlinarith only [ha_gap, hd1, hd2]
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa only [Finset.card_range] using hcard

lemma c5_card_circle_one_separated_le {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {R : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hr : r ≤ R)
    (hcirc : ∀ x ∈ S, dist x c = r)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) ≤ dist x y) :
    S.card ≤ 16 * R + 4 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hr0 : 0 ≤ r := by
    rw [← hcirc x₀ hx₀]
    exact dist_nonneg
  let T1 := S.filter (fun x => |x 0 - c 0| ≤ x 1 - c 1)
  let T2 := S.filter (fun x => |x 0 - c 0| ≤ -(x 1 - c 1))
  let T3 := S.filter (fun x => |x 1 - c 1| ≤ x 0 - c 0)
  let T4 := S.filter (fun x => |x 1 - c 1| ≤ -(x 0 - c 0))
  have hsqS : ∀ x ∈ S, (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 = r ^ 2 := by
    intro x hx
    rw [← c5_dist_sq_eq x c, hcirc x hx]
  have hsepS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (1 : ℝ) ≤ ((x 0 - c 0) - (y 0 - c 0)) ^ 2 + ((x 1 - c 1) - (y 1 - c 1)) ^ 2 := by
    intro x hx y hy hne
    have h1 := hsep x hx y hy hne
    have h2 : (1 : ℝ) ≤ dist x y ^ 2 := by nlinarith only [h1]
    rw [c5_dist_sq_eq x y] at h2
    linarith only [h2]
  have hT1 : T1.card ≤ 4 * R + 1 :=
    c5_card_arc_le (fun x => x 0 - c 0) (fun x => x 1 - c 1) hr0 hr
      (fun x hx => hsqS x (Finset.mem_filter.mp hx).1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hne => hsepS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
  have hT2 : T2.card ≤ 4 * R + 1 :=
    c5_card_arc_le (fun x => x 0 - c 0) (fun x => -(x 1 - c 1)) hr0 hr
      (fun x hx => by have h := hsqS x (Finset.mem_filter.mp hx).1; linarith only [h])
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hne => by
        have h := hsepS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
        linarith only [h])
  have hT3 : T3.card ≤ 4 * R + 1 :=
    c5_card_arc_le (fun x => x 1 - c 1) (fun x => x 0 - c 0) hr0 hr
      (fun x hx => by have h := hsqS x (Finset.mem_filter.mp hx).1; linarith only [h])
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hne => by
        have h := hsepS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
        linarith only [h])
  have hT4 : T4.card ≤ 4 * R + 1 :=
    c5_card_arc_le (fun x => x 1 - c 1) (fun x => -(x 0 - c 0)) hr0 hr
      (fun x hx => by have h := hsqS x (Finset.mem_filter.mp hx).1; linarith only [h])
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hne => by
        have h := hsepS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
        linarith only [h])
  have hsub : S ⊆ T1 ∪ T2 ∪ T3 ∪ T4 := by
    intro x hx
    simp only [T1, T2, T3, T4, Finset.mem_union, Finset.mem_filter]
    rcases le_total |x 0 - c 0| |x 1 - c 1| with hle | hle
    · rcases le_total 0 (x 1 - c 1) with hpos | hneg
      · left; left; left; exact ⟨hx, by rwa [abs_of_nonneg hpos] at hle⟩
      · left; left; right; exact ⟨hx, by rwa [abs_of_nonpos hneg] at hle⟩
    · rcases le_total 0 (x 0 - c 0) with hpos | hneg
      · left; right; exact ⟨hx, by rwa [abs_of_nonneg hpos] at hle⟩
      · right; exact ⟨hx, by rwa [abs_of_nonpos hneg] at hle⟩
  have hc0 : S.card ≤ (T1 ∪ T2 ∪ T3 ∪ T4).card := Finset.card_le_card hsub
  have hc1 : (T1 ∪ T2 ∪ T3 ∪ T4).card ≤ T1.card + T2.card + T3.card + T4.card := by
    have a1 := Finset.card_union_le (T1 ∪ T2 ∪ T3) T4
    have a2 := Finset.card_union_le (T1 ∪ T2) T3
    have a3 := Finset.card_union_le T1 T2
    omega
  omega

lemma c5_sum_sq_centroid_real {ι : Type*} (B : Finset ι) (f : ι → ℝ) (x : ℝ)
    (hB : B.Nonempty) :
    ∑ y ∈ B, (x - f y) ^ 2 =
      (B.card : ℝ) * (x - (B.card : ℝ)⁻¹ * ∑ y ∈ B, f y) ^ 2 +
      ∑ y ∈ B, (f y - (B.card : ℝ)⁻¹ * ∑ z ∈ B, f z) ^ 2 := by
  set m : ℝ := (B.card : ℝ)⁻¹ * ∑ y ∈ B, f y
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hsum : ∑ y ∈ B, (f y - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hm : (B.card : ℝ) * m = ∑ y ∈ B, f y := by
      dsimp only [m]
      field_simp [hcard]
    linarith
  have hstep : ∀ y ∈ B, (x - f y) ^ 2 = (x - m) ^ 2 + (f y - m) ^ 2 - 2 * (x - m) * (f y - m) := by
    intro y _; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum, mul_zero, sub_zero]

lemma c5_sum_dist_sq_centroid (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (hB : B.Nonempty) :
    let μ := ((B.card : ℝ)⁻¹) • ∑ y ∈ B, y
    ∑ y ∈ B, dist x y ^ 2 = (B.card : ℝ) * dist x μ ^ 2 + ∑ y ∈ B, dist y μ ^ 2 := by
  intro μ
  have hμ0 : μ 0 = (B.card : ℝ)⁻¹ * ∑ y ∈ B, y 0 := by
    change (((B.card : ℝ)⁻¹) • ∑ y ∈ B, y) 0 = _
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact map_sum (EuclideanSpace.proj (0 : Fin 2)) (fun y => y) B
  have hμ1 : μ 1 = (B.card : ℝ)⁻¹ * ∑ y ∈ B, y 1 := by
    change (((B.card : ℝ)⁻¹) • ∑ y ∈ B, y) 1 = _
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact map_sum (EuclideanSpace.proj (1 : Fin 2)) (fun y => y) B
  have h0 := c5_sum_sq_centroid_real B (fun y => y 0) (x 0) hB
  have h1 := c5_sum_sq_centroid_real B (fun y => y 1) (x 1) hB
  simp_rw [c5_dist_sq_eq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0, h1, hμ0, hμ1]
  ring

lemma c5_dist_centroid_le_diam (B : Finset (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ B) :
    dist x (((B.card : ℝ)⁻¹) • ∑ y ∈ B, y) ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hBne : B.Nonempty := ⟨x, hx⟩
  have hcard_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hcard_ne : (B.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hdiff : x - ((B.card : ℝ)⁻¹) • ∑ y ∈ B, y = ((B.card : ℝ)⁻¹) • ∑ y ∈ B, (x - y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hcard_ne, one_smul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
  have hsum : ‖∑ y ∈ B, (x - y)‖ ≤ ∑ y ∈ B, Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    calc ‖∑ y ∈ B, (x - y)‖
        ≤ ∑ y ∈ B, ‖x - y‖ := norm_sum_le B (fun y => x - y)
      _ = ∑ y ∈ B, dist x y := by simp_rw [dist_eq_norm]
      _ ≤ ∑ y ∈ B, Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
          refine Finset.sum_le_sum fun y hy => ?_
          exact Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
            (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  calc (B.card : ℝ)⁻¹ * ‖∑ y ∈ B, (x - y)‖
      ≤ (B.card : ℝ)⁻¹ * ((B.card : ℝ) * Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2)))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
    _ = Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]

lemma c5_sqDistSum_erase {B : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ B) :
    c4_sqDistSum (B.erase x) = c4_sqDistSum B - 2 * ∑ y ∈ B, dist x y ^ 2 := by
  have h1 : c4_sqDistSum B =
      (∑ y ∈ B, dist x y ^ 2) + ∑ a ∈ B.erase x, ∑ b ∈ B, dist a b ^ 2 := by
    change ∑ a ∈ B, ∑ b ∈ B, dist a b ^ 2 = _
    rw [← Finset.add_sum_erase B (fun a => ∑ b ∈ B, dist a b ^ 2) hx]
  have h2 : ∑ a ∈ B.erase x, ∑ b ∈ B, dist a b ^ 2 =
      (∑ a ∈ B.erase x, dist a x ^ 2) + c4_sqDistSum (B.erase x) := by
    have hinner : ∀ a ∈ B.erase x,
        ∑ b ∈ B, dist a b ^ 2 = dist a x ^ 2 + ∑ b ∈ B.erase x, dist a b ^ 2 := by
      intro a _
      exact (Finset.add_sum_erase B (fun b => dist a b ^ 2) hx).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    rfl
  have h3 : ∑ a ∈ B.erase x, dist a x ^ 2 = ∑ y ∈ B, dist x y ^ 2 := by
    have h0 : ∑ a ∈ B, dist a x ^ 2 = dist x x ^ 2 + ∑ a ∈ B.erase x, dist a x ^ 2 :=
      (Finset.add_sum_erase B (fun a => dist a x ^ 2) hx).symm
    have hxx : dist x x ^ 2 = 0 := by simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hcomm : ∑ a ∈ B, dist a x ^ 2 = ∑ y ∈ B, dist x y ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [dist_comm]
    linarith only [h0, hxx, hcomm]
  linarith only [h1, h2, h3]

lemma c5_dist_add_smul_sq (x y v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist (x + t • v) y ^ 2 = dist x y ^ 2 + 2 * t * inner ℝ (x - y) v + t ^ 2 * ‖v‖ ^ 2 := by
  have hsub : x + t • v - y = (x - y) + t • v := by abel
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right]
  ring

lemma c5_sqDistSum_subset_shift {A S : Finset (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hSA : S ⊆ A)
    (hdisj : Disjoint (A \ S) (S.image (fun x => x + t • v))) :
    c4_sqDistSum ((A \ S) ∪ S.image (fun x => x + t • v)) =
      c4_sqDistSum A
        + (4 * ∑ x ∈ S, ∑ y ∈ A \ S, inner ℝ (x - y) v) * t
        + (2 * (S.card : ℝ) * ((A \ S).card : ℝ) * ‖v‖ ^ 2) * t ^ 2 := by
  classical
  set T := A \ S
  set St := S.image (fun x => x + t • v)
  have hTS : Disjoint T S := Finset.sdiff_disjoint
  have hA_eq : A = T ∪ S := (Finset.sdiff_union_of_subset hSA).symm
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 2) => x + t • v) :=
    add_left_injective (t • v)
  have hA_split : c4_sqDistSum A =
      (∑ a ∈ T, ∑ b ∈ T, dist a b ^ 2)
      + 2 * (∑ x ∈ S, ∑ y ∈ T, dist x y ^ 2)
      + (∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2) := by
    change ∑ a ∈ A, ∑ b ∈ A, dist a b ^ 2 = _
    rw [hA_eq, Finset.sum_union hTS]
    have hT : ∑ a ∈ T, ∑ b ∈ T ∪ S, dist a b ^ 2 =
        (∑ a ∈ T, ∑ b ∈ T, dist a b ^ 2) + ∑ a ∈ T, ∑ b ∈ S, dist a b ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_union hTS
    have hS : ∑ a ∈ S, ∑ b ∈ T ∪ S, dist a b ^ 2 =
        (∑ a ∈ S, ∑ b ∈ T, dist a b ^ 2) + ∑ a ∈ S, ∑ b ∈ S, dist a b ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_union hTS
    have hswap : ∑ a ∈ T, ∑ b ∈ S, dist a b ^ 2 = ∑ x ∈ S, ∑ y ∈ T, dist x y ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [dist_comm]
    rw [hT, hS, hswap]
    ring
  have hAt_split : c4_sqDistSum (T ∪ St) =
      (∑ a ∈ T, ∑ b ∈ T, dist a b ^ 2)
      + 2 * (∑ x ∈ S, ∑ y ∈ T, dist (x + t • v) y ^ 2)
      + (∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2) := by
    change ∑ a ∈ T ∪ St, ∑ b ∈ T ∪ St, dist a b ^ 2 = _
    rw [Finset.sum_union hdisj]
    have hT : ∑ a ∈ T, ∑ b ∈ T ∪ St, dist a b ^ 2 =
        (∑ a ∈ T, ∑ b ∈ T, dist a b ^ 2) + ∑ a ∈ T, ∑ b ∈ St, dist a b ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_union hdisj
    have hSt : ∑ a ∈ St, ∑ b ∈ T ∪ St, dist a b ^ 2 =
        (∑ a ∈ St, ∑ b ∈ T, dist a b ^ 2) + ∑ a ∈ St, ∑ b ∈ St, dist a b ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_union hdisj
    have hST1 : ∑ a ∈ St, ∑ b ∈ T, dist a b ^ 2 = ∑ x ∈ S, ∑ y ∈ T, dist (x + t • v) y ^ 2 := by
      dsimp only [St]
      exact Finset.sum_image (fun x _ y _ h => hinj h)
    have hTS1 : ∑ a ∈ T, ∑ b ∈ St, dist a b ^ 2 = ∑ x ∈ S, ∑ y ∈ T, dist (x + t • v) y ^ 2 := by
      rw [Finset.sum_comm]
      dsimp only [St]
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [dist_comm]
    have hSS1 : ∑ a ∈ St, ∑ b ∈ St, dist a b ^ 2 = ∑ x ∈ S, ∑ y ∈ S, dist x y ^ 2 := by
      dsimp only [St]
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      exact Finset.sum_congr rfl fun y _ => by rw [dist_add_right]
    rw [hT, hSt, hST1, hTS1, hSS1]
    ring
  have hcross : ∑ x ∈ S, ∑ y ∈ T, dist (x + t • v) y ^ 2 =
      (∑ x ∈ S, ∑ y ∈ T, dist x y ^ 2)
      + 2 * t * (∑ x ∈ S, ∑ y ∈ T, inner ℝ (x - y) v)
      + (S.card : ℝ) * (T.card : ℝ) * (t ^ 2 * ‖v‖ ^ 2) := by
    have hstep : ∀ x ∈ S, ∑ y ∈ T, dist (x + t • v) y ^ 2 =
        (∑ y ∈ T, dist x y ^ 2)
        + 2 * t * (∑ y ∈ T, inner ℝ (x - y) v)
        + (T.card : ℝ) * (t ^ 2 * ‖v‖ ^ 2) := by
      intro x _
      have hpt : ∀ y ∈ T, dist (x + t • v) y ^ 2 =
          (dist x y ^ 2 + 2 * t * inner ℝ (x - y) v) + t ^ 2 * ‖v‖ ^ 2 := fun y _ =>
        c5_dist_add_smul_sq x y v t
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hAt_split, hA_split, hcross]
  ring

lemma c5_quad_inj_on_pos_interval {C₀ B₁ A₂ ε : ℝ} (hA₂ : 0 < A₂) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧
      ∀ t1 t2 : ℝ, 0 < t1 → t1 < t2 → t2 < ε' →
        C₀ + B₁ * t1 + A₂ * t1 ^ 2 ≠ C₀ + B₁ * t2 + A₂ * t2 ^ 2 := by
  by_cases hB : 0 ≤ B₁
  · refine ⟨ε, hε, le_rfl, ?_⟩
    intro t1 t2 ht1 h12 _ heq
    have hfac : (t2 - t1) * (B₁ + A₂ * (t1 + t2)) = 0 := by linarith only [heq]
    have hpos1 : 0 < t2 - t1 := by linarith only [h12]
    have hpos2 : 0 < B₁ + A₂ * (t1 + t2) := by nlinarith only [hB, hA₂, ht1, h12]
    nlinarith only [hfac, hpos1, hpos2]
  · push_neg at hB
    have hpos_r : 0 < -B₁ / (2 * A₂) := div_pos (by linarith only [hB]) (by linarith only [hA₂])
    refine ⟨min ε (-B₁ / (2 * A₂)), lt_min hε hpos_r, min_le_left _ _, ?_⟩
    intro t1 t2 ht1 h12 ht2 heq
    have ht2_r : t2 < -B₁ / (2 * A₂) := lt_of_lt_of_le ht2 (min_le_right _ _)
    have hmul : (t1 + t2) * A₂ < -B₁ := by
      have hsum_lt : t1 + t2 < 2 * (-B₁ / (2 * A₂)) := by linarith only [h12, ht2_r]
      have h2A : (2 * A₂) ≠ 0 := by linarith only [hA₂]
      have hsimp : 2 * (-B₁ / (2 * A₂)) * A₂ = -B₁ := by field_simp [h2A]
      nlinarith only [hsum_lt, hA₂, hsimp]
    have hfac : (t2 - t1) * (B₁ + A₂ * (t1 + t2)) = 0 := by linarith only [heq]
    have hpos1 : 0 < t2 - t1 := by linarith only [h12]
    have hneg2 : B₁ + A₂ * (t1 + t2) < 0 := by linarith only [hmul]
    nlinarith only [hfac, hpos1, hneg2]

lemma c5_exists_pos_forall_finset {α : Type*} (P : Finset α) (Q : α → ℝ → Prop)
    (hQ : ∀ p ∈ P, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → Q p t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → ∀ p ∈ P, Q p t := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, fun _ _ _ _ hp => absurd hp (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    rcases hQ a (Finset.mem_insert_self a s) with ⟨ε₁, hε₁, hQa⟩
    rcases ih (fun p hp => hQ p (Finset.mem_insert_of_mem hp)) with ⟨ε₂, hε₂, hQs⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht0 ht p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hps
    · exact hQa t ht0 (lt_of_lt_of_le ht (min_le_left _ _))
    · exact hQs t ht0 (lt_of_lt_of_le ht (min_le_right _ _)) p hps
