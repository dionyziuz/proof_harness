import Mathlib

/-!
# Erdős Problem #104 — 3-Rich Unit Circles, Orthocenter Geometry, Divided-Difference Curvature & Parallel-Line Elimination

Standalone Mathlib-only formalization of **56 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #104**:

> Given $n$ points in $\mathbb{R}^2$, is the number of distinct unit circles containing at
> least $3$ of the points $o(n^2)$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Two-Point Unit-Circle Uniqueness & Sharp Pair-Counting Bound**
   (`c2_two_points_at_most_two_unit_spheres`, `c2_two_unit_spheres_at_most_two_intersections`,
   `c3_unitCircleCount_mul_three_le`, `c3_maxUnitCircleCount_mul_three_le`): proves
   $3 \cdot \mathrm{maxUnitCircleCount}(n) \le n(n - 1)$ and exact-rich reduction.
2. **Exact Determinantal Criterion, Rhombus & Orthocenter Rigidity**
   (`c2_unit_rhombus_center_eq`, `c2_toy_orthocenter_unique`, `c3_unit_circle_triple_iff_det_sq`,
   `c4_no_tight_odd_unit_circle_cycle`, `c4_three_unit_circles_on_four_points_orthocentric`).
3. **Curvature / Divided-Difference Obstructions & Two-Parallel-Lines Quartic Elimination**
   (`c5_unit_circle_divdiff_gt_one_add_sum_sq_slopes`, `c5_toy_cubic_orchard_no_unit_circle`,
   `c5_cubic_strip_no_unit_circle`, `c5_two_parallel_lines_quartic_iff`,
   `c5_two_parallel_lines_no_unit_circle_of_h_gt_two`,
   `c5_two_parallel_lines_shared_ordered_pairs_geom_card_le_one_of_h_ge_one`).
-/

namespace Erdos104

open EuclideanGeometry

noncomputable def unitCircleCount (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  Set.ncard {s : Sphere (EuclideanSpace ℝ (Fin 2)) |
    s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard}

noncomputable def possibleUnitCircleCounts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ unitCircleCount P = k}

noncomputable def maxUnitCircleCount (n : ℕ) : ℕ :=
  sSup (possibleUnitCircleCounts n)

end Erdos104

set_option linter.unusedVariables false


lemma c1_target_of_forall_eps
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Erdos104.maxUnitCircleCount n : ℝ) ≤ ε * (n : ℝ) ^ 2) :
    (fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := h c hc
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hN n hn

lemma c1_two_points_at_most_two_equidistant_coords
    (px py qx qy r c1x c1y c2x c2y c3x c3y : ℝ)
    (hpq : px ≠ qx ∨ py ≠ qy)
    (h1p : (c1x - px) ^ 2 + (c1y - py) ^ 2 = r ^ 2)
    (h1q : (c1x - qx) ^ 2 + (c1y - qy) ^ 2 = r ^ 2)
    (h2p : (c2x - px) ^ 2 + (c2y - py) ^ 2 = r ^ 2)
    (h2q : (c2x - qx) ^ 2 + (c2y - qy) ^ 2 = r ^ 2)
    (h3p : (c3x - px) ^ 2 + (c3y - py) ^ 2 = r ^ 2)
    (h3q : (c3x - qx) ^ 2 + (c3y - qy) ^ 2 = r ^ 2) :
    (c1x = c2x ∧ c1y = c2y) ∨ (c1x = c3x ∧ c1y = c3y) ∨ (c2x = c3x ∧ c2y = c3y) := by
  set dx : ℝ := qx - px
  set dy : ℝ := qy - py
  have hd : dx ^ 2 + dy ^ 2 ≠ 0 := by
    intro h0
    have hdx0 : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hdy0 : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    rcases hpq with hpx | hpy
    · exact hpx (by linarith)
    · exact hpy (by linarith)
  have hdot : ∀ (cx cy : ℝ),
      (cx - px) ^ 2 + (cy - py) ^ 2 = r ^ 2 →
      (cx - qx) ^ 2 + (cy - qy) ^ 2 = r ^ 2 →
      2 * (dx * (cx - px) + dy * (cy - py)) = dx ^ 2 + dy ^ 2 := by
    intro cx cy hp hq
    linear_combination hp - hq
  have hlag : ∀ (cx cy : ℝ),
      (cx - px) ^ 2 + (cy - py) ^ 2 = r ^ 2 →
      (cx - qx) ^ 2 + (cy - qy) ^ 2 = r ^ 2 →
      4 * (dx * (cy - py) - dy * (cx - px)) ^ 2 =
        4 * (dx ^ 2 + dy ^ 2) * r ^ 2 - (dx ^ 2 + dy ^ 2) ^ 2 := by
    intro cx cy hp hq
    have h1 := hdot cx cy hp hq
    have hid : 4 * (dx * (cy - py) - dy * (cx - px)) ^ 2 +
        (2 * (dx * (cx - px) + dy * (cy - py))) ^ 2 =
        4 * (dx ^ 2 + dy ^ 2) * ((cx - px) ^ 2 + (cy - py) ^ 2) := by ring
    rw [h1, hp] at hid
    linarith
  have hd1 := hdot c1x c1y h1p h1q
  have hd2 := hdot c2x c2y h2p h2q
  have hd3 := hdot c3x c3y h3p h3q
  have hl1 := hlag c1x c1y h1p h1q
  have hl2 := hlag c2x c2y h2p h2q
  have hl3 := hlag c3x c3y h3p h3q
  set t1 : ℝ := dx * (c1y - py) - dy * (c1x - px)
  set t2 : ℝ := dx * (c2y - py) - dy * (c2x - px)
  set t3 : ℝ := dx * (c3y - py) - dy * (c3x - px)
  have ht12 : t1 ^ 2 = t2 ^ 2 := by linarith
  have ht13 : t1 ^ 2 = t3 ^ 2 := by linarith
  have hteq : t1 = t2 ∨ t1 = t3 ∨ t2 = t3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht12 with h | h
    · exact Or.inl h
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht13 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (by linarith))
  have hdet : ∀ (ax ay bx by_ : ℝ),
      dx * (ax - bx) + dy * (ay - by_) = 0 →
      dx * (ay - by_) - dy * (ax - bx) = 0 →
      ax = bx ∧ ay = by_ := by
    intro ax ay bx by_ hA hB
    have hx : (dx ^ 2 + dy ^ 2) * (ax - bx) = 0 := by
      linear_combination dx * hA - dy * hB
    have hy : (dx ^ 2 + dy ^ 2) * (ay - by_) = 0 := by
      linear_combination dy * hA + dx * hB
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd),
           sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hd)⟩
  rcases hteq with h12 | h13 | h23
  · left
    exact hdet c1x c1y c2x c2y (by linarith) (by linarith)
  · right; left
    exact hdet c1x c1y c3x c3y (by linarith) (by linarith)
  · right; right
    exact hdet c2x c2y c3x c3y (by linarith) (by linarith)

lemma c2_dist_sq_eq_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    (dist x y) ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

lemma c2_eq_of_ofLp_eq (x y : EuclideanSpace ℝ (Fin 2))
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma c2_sphere_eq_of_center_radius {α : Type*} [MetricSpace α]
    {s1 s2 : EuclideanGeometry.Sphere α}
    (hc : s1.center = s2.center) (hr : s1.radius = s2.radius) : s1 = s2 := by
  cases s1
  cases s2
  simp only [EuclideanGeometry.Sphere.mk.injEq] at hc hr ⊢
  exact ⟨hc, hr⟩

lemma c2_two_points_at_most_two_unit_spheres
    (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q)
    (s1 s2 s3 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hr1 : s1.radius = 1) (hr2 : s2.radius = 1) (hr3 : s3.radius = 1)
    (h1p : p ∈ s1) (h1q : q ∈ s1)
    (h2p : p ∈ s2) (h2q : q ∈ s2)
    (h3p : p ∈ s3) (h3q : q ∈ s3) :
    s1 = s2 ∨ s1 = s3 ∨ s2 = s3 := by
  have hpq' : p.ofLp 0 ≠ q.ofLp 0 ∨ p.ofLp 1 ≠ q.ofLp 1 := by
    by_contra h
    have ⟨h0, h1⟩ := not_or.mp h
    exact hpq (c2_eq_of_ofLp_eq p q (not_not.mp h0) (not_not.mp h1))
  have hmem : ∀ (u : EuclideanSpace ℝ (Fin 2))
      (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))),
      s.radius = 1 → u ∈ s →
      (s.center.ofLp 0 - u.ofLp 0) ^ 2 + (s.center.ofLp 1 - u.ofLp 1) ^ 2 = 1 ^ 2 := by
    intro u s hr hu
    rw [EuclideanGeometry.mem_sphere, hr] at hu
    have hsq := c2_dist_sq_eq_coords s.center u
    rw [dist_comm, hu] at hsq
    linarith
  have htri := c1_two_points_at_most_two_equidistant_coords
    (p.ofLp 0) (p.ofLp 1) (q.ofLp 0) (q.ofLp 1) 1
    (s1.center.ofLp 0) (s1.center.ofLp 1)
    (s2.center.ofLp 0) (s2.center.ofLp 1)
    (s3.center.ofLp 0) (s3.center.ofLp 1)
    hpq'
    (hmem p s1 hr1 h1p) (hmem q s1 hr1 h1q)
    (hmem p s2 hr2 h2p) (hmem q s2 hr2 h2q)
    (hmem p s3 hr3 h3p) (hmem q s3 hr3 h3q)
  rcases htri with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    exact c2_sphere_eq_of_center_radius (c2_eq_of_ofLp_eq _ _ hx hy) (by rw [hr1, hr2])
  · right; left
    exact c2_sphere_eq_of_center_radius (c2_eq_of_ofLp_eq _ _ hx hy) (by rw [hr1, hr3])
  · right; right
    exact c2_sphere_eq_of_center_radius (c2_eq_of_ofLp_eq _ _ hx hy) (by rw [hr2, hr3])

lemma c2_two_unit_spheres_at_most_two_intersections
    (s1 s2 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hr1 : s1.radius = 1) (hr2 : s2.radius = 1) (hs : s1 ≠ s2)
    (p1 p2 p3 : EuclideanSpace ℝ (Fin 2))
    (h11 : p1 ∈ s1) (h12 : p1 ∈ s2)
    (h21 : p2 ∈ s1) (h22 : p2 ∈ s2)
    (h31 : p3 ∈ s1) (h32 : p3 ∈ s2) :
    p1 = p2 ∨ p1 = p3 ∨ p2 = p3 := by
  have hc : s1.center ≠ s2.center := by
    intro hce
    exact hs (c2_sphere_eq_of_center_radius hce (by rw [hr1, hr2]))
  have hc' : s1.center.ofLp 0 ≠ s2.center.ofLp 0 ∨ s1.center.ofLp 1 ≠ s2.center.ofLp 1 := by
    by_contra h
    have ⟨h0, h1⟩ := not_or.mp h
    exact hc (c2_eq_of_ofLp_eq _ _ (not_not.mp h0) (not_not.mp h1))
  have hmem : ∀ (u : EuclideanSpace ℝ (Fin 2))
      (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))),
      s.radius = 1 → u ∈ s →
      (u.ofLp 0 - s.center.ofLp 0) ^ 2 + (u.ofLp 1 - s.center.ofLp 1) ^ 2 = 1 ^ 2 := by
    intro u s hr hu
    rw [EuclideanGeometry.mem_sphere, hr] at hu
    have hsq := c2_dist_sq_eq_coords u s.center
    rw [hu] at hsq
    linarith
  have htri := c1_two_points_at_most_two_equidistant_coords
    (s1.center.ofLp 0) (s1.center.ofLp 1) (s2.center.ofLp 0) (s2.center.ofLp 1) 1
    (p1.ofLp 0) (p1.ofLp 1)
    (p2.ofLp 0) (p2.ofLp 1)
    (p3.ofLp 0) (p3.ofLp 1)
    hc'
    (hmem p1 s1 hr1 h11) (hmem p1 s2 hr2 h12)
    (hmem p2 s1 hr1 h21) (hmem p2 s2 hr2 h22)
    (hmem p3 s1 hr1 h31) (hmem p3 s2 hr2 h32)
  rcases htri with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl (c2_eq_of_ofLp_eq _ _ hx hy)
  · exact Or.inr (Or.inl (c2_eq_of_ofLp_eq _ _ hx hy))
  · exact Or.inr (Or.inr (c2_eq_of_ofLp_eq _ _ hx hy))

lemma c2_finite_and_ncard_le_two_of_trichotomy {α : Type*} (S : Set α)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a = b ∨ a = c ∨ b = c) :
    S.Finite ∧ S.ncard ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨Set.finite_empty, by simp⟩
  · by_cases h2 : ∃ b ∈ S, b ≠ a
    · rcases h2 with ⟨b, hb, hba⟩
      have hsub : S ⊆ ({a, b} : Set α) := by
        intro c hc
        rcases h a ha b hb c hc with h1 | h2 | h3
        · exact absurd h1.symm hba
        · simp [h2]
        · simp [h3]
      have hfin : ({a, b} : Set α).Finite := (Set.finite_singleton b).insert a
      refine ⟨hfin.subset hsub, ?_⟩
      calc S.ncard ≤ ({a, b} : Set α).ncard := Set.ncard_le_ncard hsub hfin
        _ ≤ ({b} : Set α).ncard + 1 := Set.ncard_insert_le a {b}
        _ = 2 := by rw [Set.ncard_singleton]
    · have hsub : S ⊆ ({a} : Set α) := fun c hc =>
        by_contra fun hca => h2 ⟨c, hc, hca⟩
      have hfin : ({a} : Set α).Finite := Set.finite_singleton a
      refine ⟨hfin.subset hsub, ?_⟩
      calc S.ncard ≤ ({a} : Set α).ncard := Set.ncard_le_ncard hsub hfin
        _ = 1 := Set.ncard_singleton a
        _ ≤ 2 := by omega

lemma c2_unit_spheres_containing_pair_finite_and_ncard_le_two
    (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) :
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
      s.radius = 1 ∧ p ∈ s ∧ q ∈ s}.Finite ∧
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
      s.radius = 1 ∧ p ∈ s ∧ q ∈ s}.ncard ≤ 2 := by
  apply c2_finite_and_ncard_le_two_of_trichotomy
  intro s1 h1 s2 h2 s3 h3
  exact c2_two_points_at_most_two_unit_spheres p q hpq s1 s2 s3
    h1.1 h2.1 h3.1 h1.2.1 h1.2.2 h2.2.1 h2.2.2 h3.2.1 h3.2.2

lemma c3_dist_le_two_of_mem_unit_sphere
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hr : s.radius = 1) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ s) (hq : q ∈ s) : dist p q ≤ 2 := by
  rw [EuclideanGeometry.mem_sphere, hr] at hp hq
  calc dist p q ≤ dist p s.center + dist s.center q := dist_triangle p s.center q
    _ = dist p s.center + dist q s.center := by rw [dist_comm s.center q]
    _ = 1 + 1 := by rw [hp, hq]
    _ = 2 := by norm_num

def c3_kRichUnitCircles (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
  {s | s.radius = 1 ∧ k ≤ {p | p ∈ (P : Set _) ∧ p ∈ s}.ncard}

lemma c4_unitCircleCount_eq_kRich_three (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Erdos104.unitCircleCount P = (c3_kRichUnitCircles P 3).ncard := rfl

lemma c4_close_pairs_ncard_le (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      pq ∈ P.offDiag ∧ dist pq.1 pq.2 ≤ 2}.ncard ≤ P.card * (P.card - 1) := by
  have hsub : {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      pq ∈ P.offDiag ∧ dist pq.1 pq.2 ≤ 2} ⊆ (P.offDiag : Set _) :=
    fun _ h => h.1
  calc {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
          pq ∈ P.offDiag ∧ dist pq.1 pq.2 ≤ 2}.ncard
      ≤ (P.offDiag : Set _).ncard := Set.ncard_le_ncard hsub P.offDiag.finite_toSet
    _ = P.offDiag.card := Set.ncard_coe_finset P.offDiag
    _ = P.card * (P.card - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

lemma c4_exists_finset_card (n : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun k =>
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (k : ℝ) else 0)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 : (f a).ofLp 0 = (f b).ofLp 0 := by rw [hab]
    simp only [f, WithLp.ofLp_toLp, ↓reduceIte, Nat.cast_inj] at h0
    exact h0
  refine ⟨(Finset.range n).image f, ?_⟩
  rw [Finset.card_image_of_injective _ hf, Finset.card_range]

lemma c4_possibleUnitCircleCounts_nonempty (n : ℕ) :
    (Erdos104.possibleUnitCircleCounts n).Nonempty := by
  obtain ⟨P, hP⟩ := c4_exists_finset_card n
  exact ⟨Erdos104.unitCircleCount P, P, hP, rfl⟩

def c5_exactRichUnitCircles (P : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℕ) :
    Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
  {s | s.radius = 1 ∧ {p | p ∈ (P : Set _) ∧ p ∈ s}.ncard = r}

lemma c2_maxUnitCircleCount_le_of_forall (n B : ℕ)
    (h : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n → Erdos104.unitCircleCount P ≤ B) :
    Erdos104.maxUnitCircleCount n ≤ B := by
  unfold Erdos104.maxUnitCircleCount
  apply csSup_le (c4_possibleUnitCircleCounts_nonempty n)
  rintro m ⟨P, hcard, rfl⟩
  exact h P hcard

lemma c2_toy_two_parallel_lines_shared_pairs_le_four
    (h : ℝ) (hh : 0 < h) (r r' : EuclideanSpace ℝ (Fin 2))
    (hr : r.ofLp 1 = h) (hr' : r'.ofLp 1 = h) (hrr' : r.ofLp 0 ≠ r'.ofLp 0) :
    let S := {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      pq.1.ofLp 1 = 0 ∧ pq.2.ofLp 1 = 0 ∧ pq.1.ofLp 0 < pq.2.ofLp 0 ∧
      (∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ pq.1 ∈ s ∧ pq.2 ∈ s ∧ r ∈ s) ∧
      (∃ s' : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s'.radius = 1 ∧ pq.1 ∈ s' ∧ pq.2 ∈ s' ∧ r' ∈ s')}
    S.Finite ∧ S.ncard ≤ 4 := by
  intro S
  have huniq : ∀ (a b : ℝ) (pq1 pq2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      pq1.1.ofLp 1 = 0 → pq1.2.ofLp 1 = 0 → pq1.1.ofLp 0 < pq1.2.ofLp 0 →
      pq2.1.ofLp 1 = 0 → pq2.2.ofLp 1 = 0 → pq2.1.ofLp 0 < pq2.2.ofLp 0 →
      (pq1.1.ofLp 0 - a) ^ 2 + b ^ 2 = 1 → (pq1.2.ofLp 0 - a) ^ 2 + b ^ 2 = 1 →
      (pq2.1.ofLp 0 - a) ^ 2 + b ^ 2 = 1 → (pq2.2.ofLp 0 - a) ^ 2 + b ^ 2 = 1 →
      pq1 = pq2 := by
    intro a b pq1 pq2 h11 h12 h1lt h21 h22 h2lt hp1 hq1 hp2 hq2
    have hdiff1 : (pq1.2.ofLp 0 - pq1.1.ofLp 0) * (pq1.1.ofLp 0 + pq1.2.ofLp 0 - 2 * a) = 0 := by
      linear_combination hq1 - hp1
    have hs1 : pq1.1.ofLp 0 + pq1.2.ofLp 0 = 2 * a := by
      rcases mul_eq_zero.mp hdiff1 with h0 | h0 <;> linarith
    have hdiff2 : (pq2.2.ofLp 0 - pq2.1.ofLp 0) * (pq2.1.ofLp 0 + pq2.2.ofLp 0 - 2 * a) = 0 := by
      linear_combination hq2 - hp2
    have hs2 : pq2.1.ofLp 0 + pq2.2.ofLp 0 = 2 * a := by
      rcases mul_eq_zero.mp hdiff2 with h0 | h0 <;> linarith
    have hprod : (pq1.1.ofLp 0 - pq2.1.ofLp 0) * (pq1.1.ofLp 0 + pq2.1.ofLp 0 - 2 * a) = 0 := by
      linear_combination hp1 - hp2
    have hp0 : pq1.1.ofLp 0 = pq2.1.ofLp 0 := by
      rcases mul_eq_zero.mp hprod with h0 | h0 <;> linarith
    have hq0 : pq1.2.ofLp 0 = pq2.2.ofLp 0 := by linarith
    exact Prod.ext (c2_eq_of_ofLp_eq _ _ hp0 (h11.trans h21.symm))
      (c2_eq_of_ofLp_eq _ _ hq0 (h12.trans h22.symm))
  let S1 : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {pq | pq.1.ofLp 1 = 0 ∧ pq.2.ofLp 1 = 0 ∧ pq.1.ofLp 0 < pq.2.ofLp 0 ∧
      ∃ a b : ℝ, (pq.1.ofLp 0 - a) ^ 2 + b ^ 2 = 1 ∧ (pq.2.ofLp 0 - a) ^ 2 + b ^ 2 = 1 ∧
        (a - r.ofLp 0) ^ 2 + (b - h) ^ 2 = 1 ∧ (a - r'.ofLp 0) ^ 2 + (b - h) ^ 2 = 1}
  let S2 : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {pq | pq.1.ofLp 1 = 0 ∧ pq.2.ofLp 1 = 0 ∧ pq.1.ofLp 0 < pq.2.ofLp 0 ∧
      ∃ a b : ℝ, (pq.1.ofLp 0 - a) ^ 2 + b ^ 2 = 1 ∧ (pq.2.ofLp 0 - a) ^ 2 + b ^ 2 = 1 ∧
        (a - r.ofLp 0) ^ 2 + (b - h) ^ 2 = 1 ∧ (a - r'.ofLp 0) ^ 2 + (b - (-h)) ^ 2 = 1}
  have hsub : S ⊆ S1 ∪ S2 := by
    intro pq hpq
    rcases hpq with ⟨h1, h2, hlt, ⟨s, hrs, hp_s, hq_s, hr_s⟩, ⟨s', hrs', hp_s', hq_s', hr'_s'⟩⟩
    rw [EuclideanGeometry.mem_sphere, hrs] at hp_s hq_s hr_s
    rw [EuclideanGeometry.mem_sphere, hrs'] at hp_s' hq_s' hr'_s'
    set a := s.center.ofLp 0; set b := s.center.ofLp 1
    set a' := s'.center.ofLp 0; set b' := s'.center.ofLp 1
    have hps : (pq.1.ofLp 0 - a) ^ 2 + b ^ 2 = 1 := by
      have := c2_dist_sq_eq_coords pq.1 s.center; rw [hp_s, h1] at this; linarith
    have hqs : (pq.2.ofLp 0 - a) ^ 2 + b ^ 2 = 1 := by
      have := c2_dist_sq_eq_coords pq.2 s.center; rw [hq_s, h2] at this; linarith
    have hrs_eq : (a - r.ofLp 0) ^ 2 + (b - h) ^ 2 = 1 := by
      have := c2_dist_sq_eq_coords r s.center; rw [hr_s, hr] at this; linarith
    have hps' : (pq.1.ofLp 0 - a') ^ 2 + b' ^ 2 = 1 := by
      have := c2_dist_sq_eq_coords pq.1 s'.center; rw [hp_s', h1] at this; linarith
    have hqs' : (pq.2.ofLp 0 - a') ^ 2 + b' ^ 2 = 1 := by
      have := c2_dist_sq_eq_coords pq.2 s'.center; rw [hq_s', h2] at this; linarith
    have hr's' : (a' - r'.ofLp 0) ^ 2 + (b' - h) ^ 2 = 1 := by
      have := c2_dist_sq_eq_coords r' s'.center; rw [hr'_s', hr'] at this; linarith
    have ha_eq : (pq.2.ofLp 0 - pq.1.ofLp 0) * (pq.1.ofLp 0 + pq.2.ofLp 0 - 2 * a) = 0 := by
      linear_combination hqs - hps
    have ha'_eq : (pq.2.ofLp 0 - pq.1.ofLp 0) * (pq.1.ofLp 0 + pq.2.ofLp 0 - 2 * a') = 0 := by
      linear_combination hqs' - hps'
    have ha1 : pq.1.ofLp 0 + pq.2.ofLp 0 = 2 * a := by
      rcases mul_eq_zero.mp ha_eq with h0 | h0 <;> linarith
    have ha2 : pq.1.ofLp 0 + pq.2.ofLp 0 = 2 * a' := by
      rcases mul_eq_zero.mp ha'_eq with h0 | h0 <;> linarith
    have haa' : a' = a := by linarith
    rw [haa'] at hps' hr's'
    have hb_eq : (b' - b) * (b' + b) = 0 := by linear_combination hps' - hps
    rcases mul_eq_zero.mp hb_eq with h0 | h0
    · have hbb' : b' = b := by linarith
      rw [hbb'] at hr's'
      exact Or.inl ⟨h1, h2, hlt, a, b, hps, hqs, hrs_eq, hr's'⟩
    · have hbb' : b' = -b := by linarith
      rw [hbb'] at hr's'
      exact Or.inr ⟨h1, h2, hlt, a, b, hps, hqs, hrs_eq, by linear_combination hr's'⟩
  have hS1 : S1.Finite ∧ S1.ncard ≤ 2 := by
    apply c2_finite_and_ncard_le_two_of_trichotomy
    rintro x ⟨hx1, hx2, hxlt, ax, bx, hxp, hxq, hxr, hxr'⟩
      y ⟨hy1, hy2, hylt, ay, by_, hyp, hyq, hyr, hyr'⟩
      z ⟨hz1, hz2, hzlt, az, bz, hzp, hzq, hzr, hzr'⟩
    have htri := c1_two_points_at_most_two_equidistant_coords
      (r.ofLp 0) h (r'.ofLp 0) h 1 ax bx ay by_ az bz (Or.inl hrr')
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rcases htri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (huniq ax bx x y hx1 hx2 hxlt hy1 hy2 hylt hxp hxq hyp hyq)
    · exact Or.inr (Or.inl (huniq ax bx x z hx1 hx2 hxlt hz1 hz2 hzlt hxp hxq hzp hzq))
    · exact Or.inr (Or.inr (huniq ay by_ y z hy1 hy2 hylt hz1 hz2 hzlt hyp hyq hzp hzq))
  have hS2 : S2.Finite ∧ S2.ncard ≤ 2 := by
    apply c2_finite_and_ncard_le_two_of_trichotomy
    rintro x ⟨hx1, hx2, hxlt, ax, bx, hxp, hxq, hxr, hxr'⟩
      y ⟨hy1, hy2, hylt, ay, by_, hyp, hyq, hyr, hyr'⟩
      z ⟨hz1, hz2, hzlt, az, bz, hzp, hzq, hzr, hzr'⟩
    have htri := c1_two_points_at_most_two_equidistant_coords
      (r.ofLp 0) h (r'.ofLp 0) (-h) 1 ax bx ay by_ az bz (Or.inr (by linarith))
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rcases htri with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (huniq ax bx x y hx1 hx2 hxlt hy1 hy2 hylt hxp hxq hyp hyq)
    · exact Or.inr (Or.inl (huniq ax bx x z hx1 hx2 hxlt hz1 hz2 hzlt hxp hxq hzp hzq))
    · exact Or.inr (Or.inr (huniq ay by_ y z hy1 hy2 hylt hz1 hz2 hzlt hyp hyq hzp hzq))
  refine ⟨(hS1.1.union hS2.1).subset hsub, ?_⟩
  calc S.ncard ≤ (S1 ∪ S2).ncard := Set.ncard_le_ncard hsub (hS1.1.union hS2.1)
    _ ≤ S1.ncard + S2.ncard := Set.ncard_union_le S1 S2
    _ ≤ 2 + 2 := Nat.add_le_add hS1.2 hS2.2

lemma c2_kRichUnitCircles_finite (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (hk : 2 ≤ k) :
    (c3_kRichUnitCircles P k).Finite := by
  have hsub : c3_kRichUnitCircles P k ⊆
      ⋃ pq ∈ (P.offDiag : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
        {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
          s.radius = 1 ∧ pq.1 ∈ s ∧ pq.2 ∈ s} := by
    intro s hs
    rcases hs with ⟨hr, hcard⟩
    have hfin : {p : EuclideanSpace ℝ (Fin 2) |
        p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ p ∈ s}.Finite :=
      P.finite_toSet.subset (fun _ hp => hp.1)
    have hlt : 1 < hfin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      omega
    rcases Finset.one_lt_card.mp hlt with ⟨p, hp, q, hq, hpq⟩
    rw [Set.Finite.mem_toFinset] at hp hq
    refine Set.mem_iUnion₂.mpr ⟨(p, q), ?_, hr, hp.2, hq.2⟩
    exact Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨Finset.mem_coe.mp hp.1, Finset.mem_coe.mp hq.1, hpq⟩)
  refine ((P.offDiag.finite_toSet).biUnion fun pq hpq => ?_).subset hsub
  exact (c2_unit_spheres_containing_pair_finite_and_ncard_le_two pq.1 pq.2
    (Finset.mem_offDiag.mp (Finset.mem_coe.mp hpq)).2.2).1

lemma c2_unit_rhombus_center_eq
    (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q)
    (s1 s2 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hr1 : s1.radius = 1) (hr2 : s2.radius = 1) (hs : s1 ≠ s2)
    (hp1 : p ∈ s1) (hq1 : q ∈ s1) (hp2 : p ∈ s2) (hq2 : q ∈ s2) :
    s2.center = p + q - s1.center := by
  let s3 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨p + q - s1.center, 1⟩
  have hp3 : p ∈ s3 := by
    rw [EuclideanGeometry.mem_sphere]
    have hq1' := EuclideanGeometry.mem_sphere.mp hq1
    rw [hr1] at hq1'
    have heq : p - s3.center = -(q - s1.center) := by dsimp only [s3]; abel
    rw [dist_eq_norm, heq, norm_neg, ← dist_eq_norm, hq1']
  have hq3 : q ∈ s3 := by
    rw [EuclideanGeometry.mem_sphere]
    have hp1' := EuclideanGeometry.mem_sphere.mp hp1
    rw [hr1] at hp1'
    have heq : q - s3.center = -(p - s1.center) := by dsimp only [s3]; abel
    rw [dist_eq_norm, heq, norm_neg, ← dist_eq_norm, hp1']
  rcases c2_two_points_at_most_two_unit_spheres p q hpq s1 s2 s3 hr1 hr2 rfl hp1 hq1 hp2 hq2 hp3 hq3 with
    h12 | h13 | h23
  · exact (hs h12).elim
  · exfalso
    have hc13 : s1.center = p + q - s1.center := congrArg EuclideanGeometry.Sphere.center h13
    have hq0 : q.ofLp 0 = 2 * s1.center.ofLp 0 - p.ofLp 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 0) hc13
      simp only [PiLp.sub_apply, PiLp.add_apply] at this; linarith
    have hq1_coord : q.ofLp 1 = 2 * s1.center.ofLp 1 - p.ofLp 1 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x.ofLp 1) hc13
      simp only [PiLp.sub_apply, PiLp.add_apply] at this; linarith
    rw [EuclideanGeometry.mem_sphere, hr1] at hp1
    rw [EuclideanGeometry.mem_sphere, hr2] at hp2 hq2
    have hd1 : (p.ofLp 0 - s1.center.ofLp 0) ^ 2 + (p.ofLp 1 - s1.center.ofLp 1) ^ 2 = 1 := by
      have h := c2_dist_sq_eq_coords p s1.center; rw [hp1] at h; linarith
    have hd2p : (p.ofLp 0 - s2.center.ofLp 0) ^ 2 + (p.ofLp 1 - s2.center.ofLp 1) ^ 2 = 1 := by
      have h := c2_dist_sq_eq_coords p s2.center; rw [hp2] at h; linarith
    have hd2q : (q.ofLp 0 - s2.center.ofLp 0) ^ 2 + (q.ofLp 1 - s2.center.ofLp 1) ^ 2 = 1 := by
      have h := c2_dist_sq_eq_coords q s2.center; rw [hq2] at h; linarith
    rw [hq0, hq1_coord] at hd2q
    have hsum :
        (s1.center.ofLp 0 - s2.center.ofLp 0) ^ 2 + (s1.center.ofLp 1 - s2.center.ofLp 1) ^ 2 = 0 := by
      linear_combination (hd2p + hd2q) / 2 - hd1
    have hx : s1.center.ofLp 0 = s2.center.ofLp 0 := by nlinarith
    have hy : s1.center.ofLp 1 = s2.center.ofLp 1 := by nlinarith
    exact hs (c2_sphere_eq_of_center_radius (c2_eq_of_ofLp_eq _ _ hx hy) (hr1.trans hr2.symm))
  · exact congrArg EuclideanGeometry.Sphere.center h23

lemma c2_toy_orthocenter_unique
    (p q r t : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (_htp : t ≠ p) (htq : t ≠ q) (_htr : t ≠ r)
    (s0 spq sqr srp : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hr0 : s0.radius = 1) (hrpq : spq.radius = 1) (hrqr : sqr.radius = 1) (hrrp : srp.radius = 1)
    (hne_pq : spq ≠ s0) (hne_qr : sqr ≠ s0) (hne_rp : srp ≠ s0)
    (h0 : p ∈ s0 ∧ q ∈ s0 ∧ r ∈ s0)
    (hpq_mem : p ∈ spq ∧ q ∈ spq ∧ t ∈ spq)
    (hqr_mem : q ∈ sqr ∧ r ∈ sqr ∧ t ∈ sqr)
    (hrp_mem : r ∈ srp ∧ p ∈ srp ∧ t ∈ srp) :
    t = p + q + r - (2 : ℝ) • s0.center := by
  have hcpq : spq.center = p + q - s0.center :=
    c2_unit_rhombus_center_eq p q hpq s0 spq hr0 hrpq hne_pq.symm h0.1 h0.2.1 hpq_mem.1 hpq_mem.2.1
  have hcqr : sqr.center = q + r - s0.center :=
    c2_unit_rhombus_center_eq q r hqr s0 sqr hr0 hrqr hne_qr.symm h0.2.1 h0.2.2 hqr_mem.1 hqr_mem.2.1
  have hcrp : srp.center = r + p - s0.center :=
    c2_unit_rhombus_center_eq r p hrp s0 srp hr0 hrrp hne_rp.symm h0.2.2 h0.1 hrp_mem.1 hrp_mem.2.1
  set h : EuclideanSpace ℝ (Fin 2) := p + q + r - (2 : ℝ) • s0.center
  have hh_pq : h ∈ spq := by
    rw [EuclideanGeometry.mem_sphere, hrpq]
    have hr0' := EuclideanGeometry.mem_sphere.mp h0.2.2
    rw [hr0] at hr0'
    have hdiff : h - spq.center = r - s0.center := by
      dsimp only [h]; rw [hcpq, two_smul]; abel
    rw [dist_eq_norm, hdiff, ← dist_eq_norm, hr0']
  have hh_qr : h ∈ sqr := by
    rw [EuclideanGeometry.mem_sphere, hrqr]
    have hp0' := EuclideanGeometry.mem_sphere.mp h0.1
    rw [hr0] at hp0'
    have hdiff : h - sqr.center = p - s0.center := by
      dsimp only [h]; rw [hcqr, two_smul]; abel
    rw [dist_eq_norm, hdiff, ← dist_eq_norm, hp0']
  have hne_spq_sqr : spq ≠ sqr := by
    intro heq
    have hc : p + q - s0.center = q + r - s0.center := by
      rw [← hcpq, ← hcqr, heq]
    have hpr : p = r := by
      have : p - r = 0 := by
        calc p - r = (p + q - s0.center) - (q + r - s0.center) := by abel
        _ = 0 := sub_eq_zero.mpr hc
      exact sub_eq_zero.mp this
    exact hrp hpr.symm
  have hqh : q ≠ h := by
    intro heq
    have hcsrp : srp.center = s0.center := by
      rw [hcrp]
      have hzero : r + p - s0.center - s0.center = 0 := by
        calc r + p - s0.center - s0.center = h - q := by
              dsimp only [h]; rw [two_smul]; abel
        _ = 0 := sub_eq_zero.mpr heq.symm
      exact sub_eq_zero.mp hzero
    exact hne_rp (c2_sphere_eq_of_center_radius hcsrp (hrrp.trans hr0.symm))
  rcases c2_two_unit_spheres_at_most_two_intersections spq sqr hrpq hrqr hne_spq_sqr
      q h t hpq_mem.2.1 hqr_mem.1 hh_pq hh_qr hpq_mem.2.2 hqr_mem.2.2 with h1 | h2 | h3
  · exact (hqh h1).elim
  · exact (htq h2.symm).elim
  · exact h3.symm

noncomputable def c2_basepointInv (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((dist q p) ^ 2)⁻¹ • (q - p)

lemma c2_basepointInv_inj (p q1 q2 : EuclideanSpace ℝ (Fin 2)) (hq1 : q1 ≠ p) (hq2 : q2 ≠ p)
    (heq : c2_basepointInv p q1 = c2_basepointInv p q2) : q1 = q2 := by
  have hd1 : dist q1 p ≠ 0 := dist_ne_zero.mpr hq1
  have hd2 : dist q2 p ≠ 0 := dist_ne_zero.mpr hq2
  have hn1 : ‖c2_basepointInv p q1‖ = (dist q1 p)⁻¹ := by
    unfold c2_basepointInv
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), ← dist_eq_norm]
    field_simp [hd1]
  have hn2 : ‖c2_basepointInv p q2‖ = (dist q2 p)⁻¹ := by
    unfold c2_basepointInv
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), ← dist_eq_norm]
    field_simp [hd2]
  have hdeq : dist q1 p = dist q2 p := inv_injective (by rw [← hn1, ← hn2, heq])
  have hsub : q1 - p = q2 - p := by
    have hsm := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => ((dist q1 p) ^ 2) • v) heq
    unfold c2_basepointInv at hsm
    rw [← hdeq, smul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hd1), one_smul, one_smul] at hsm
    exact hsm
  exact sub_left_injective hsub

lemma c2_mem_unit_sphere_iff_inv_dot
    (p q : EuclideanSpace ℝ (Fin 2)) (hq : q ≠ p)
    (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hr : s.radius = 1) (hp : p ∈ s) :
    q ∈ s ↔
      (c2_basepointInv p q).ofLp 0 * (s.center - p).ofLp 0 +
      (c2_basepointInv p q).ofLp 1 * (s.center - p).ofLp 1 = 1 / 2 := by
  have hdp_ne : (dist q p) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (dist_pos.mpr hq))
  have hdp_coords : (dist q p) ^ 2 = (q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2 :=
    c2_dist_sq_eq_coords q p
  have hu_sq : (s.center.ofLp 0 - p.ofLp 0) ^ 2 + (s.center.ofLp 1 - p.ofLp 1) ^ 2 = 1 := by
    have hp' := EuclideanGeometry.mem_sphere.mp hp
    rw [hr] at hp'
    have h := c2_dist_sq_eq_coords p s.center
    rw [hp'] at h; linear_combination -h
  have hdot : (c2_basepointInv p q).ofLp 0 * (s.center - p).ofLp 0 +
      (c2_basepointInv p q).ofLp 1 * (s.center - p).ofLp 1 =
      ((q.ofLp 0 - p.ofLp 0) * (s.center.ofLp 0 - p.ofLp 0) +
       (q.ofLp 1 - p.ofLp 1) * (s.center.ofLp 1 - p.ofLp 1)) / (dist q p) ^ 2 := by
    unfold c2_basepointInv
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hdp_ne]
  rw [hdot, div_eq_iff hdp_ne, EuclideanGeometry.mem_sphere, hr]
  have hq_coords : (dist q s.center) ^ 2 =
      (q.ofLp 0 - s.center.ofLp 0) ^ 2 + (q.ofLp 1 - s.center.ofLp 1) ^ 2 :=
    c2_dist_sq_eq_coords q s.center
  constructor
  · intro hqs
    rw [hqs] at hq_coords
    linear_combination (-hdp_coords + hu_sq + hq_coords) / 2
  · intro hlin
    have hsq : (dist q s.center) ^ 2 = 1 := by
      linear_combination hq_coords - hdp_coords + hu_sq - 2 * hlin
    nlinarith [dist_nonneg (x := q) (y := s.center)]

noncomputable def c2_basepointTangentCount
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  {u : EuclideanSpace ℝ (Fin 2) |
    ‖u‖ = 1 ∧
    2 ≤ {q : EuclideanSpace ℝ (Fin 2) |
      q ∈ (P.erase p : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (c2_basepointInv p q).ofLp 0 * u.ofLp 0 +
      (c2_basepointInv p q).ofLp 1 * u.ofLp 1 = 1 / 2}.ncard}.ncard

lemma c3_unit_circle_triple_iff_det_sq
    (p q r : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
    (∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      s.radius = 1 ∧ p ∈ s ∧ q ∈ s ∧ r ∈ s) ↔
    (dist p q) ^ 2 * (dist q r) ^ 2 * (dist r p) ^ 2 =
      4 * ((q.ofLp 0 - p.ofLp 0) * (r.ofLp 1 - p.ofLp 1) -
           (q.ofLp 1 - p.ofLp 1) * (r.ofLp 0 - p.ofLp 0)) ^ 2 := by
  have hdist_one : ∀ d : ℝ, 0 ≤ d → d ^ 2 = 1 → d = 1 := by
    intro d hd hsq
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact h
    · linarith only [hd, h]
  have h_id : ∀ ax ay bx by_ : ℝ,
      ((ax ^ 2 + ay ^ 2) * by_ - (bx ^ 2 + by_ ^ 2) * ay) ^ 2 +
      ((bx ^ 2 + by_ ^ 2) * ax - (ax ^ 2 + ay ^ 2) * bx) ^ 2 =
      (ax ^ 2 + ay ^ 2) * (bx ^ 2 + by_ ^ 2) * ((bx - ax) ^ 2 + (by_ - ay) ^ 2) := by
    intro ax ay bx by_; ring
  have h_lin : ∀ px py qx qy sx sy : ℝ,
      (qx - sx) ^ 2 + (qy - sy) ^ 2 =
        ((qx - px) ^ 2 + (qy - py) ^ 2) -
        (2 * (qx - px) * (sx - px) + 2 * (qy - py) * (sy - py)) +
        ((px - sx) ^ 2 + (py - sy) ^ 2) := by
    intro px py qx qy sx sy; ring
  have h_elim1 : ∀ ax ay bx by_ cx cy : ℝ,
      2 * (ax * by_ - ay * bx) * cx =
        by_ * (2 * ax * cx + 2 * ay * cy) - ay * (2 * bx * cx + 2 * by_ * cy) := by
    intro ax ay bx by_ cx cy; ring
  have h_elim2 : ∀ ax ay bx by_ cx cy : ℝ,
      2 * (ax * by_ - ay * bx) * cy =
        ax * (2 * bx * cx + 2 * by_ * cy) - bx * (2 * ax * cx + 2 * ay * cy) := by
    intro ax ay bx by_ cx cy; ring
  have h_sq4 : ∀ D cx cy : ℝ,
      4 * D ^ 2 * (cx ^ 2 + cy ^ 2) = (2 * D * cx) ^ 2 + (2 * D * cy) ^ 2 := by
    intro D cx cy; ring
  have h_div_sq : ∀ x y d : ℝ,
      (x / (2 * d)) ^ 2 + (y / (2 * d)) ^ 2 = (x ^ 2 + y ^ 2) / (4 * d ^ 2) := by
    intro x y d; ring
  have h_div_lin : ∀ a b x y d : ℝ,
      2 * (a * (x / d) + b * (y / d)) = (2 * (a * x + b * y)) / d := by
    intro a b x y d; ring
  have h_cramer1 : ∀ ax ay bx by_ A B : ℝ,
      2 * (ax * (A * by_ - B * ay) + ay * (B * ax - A * bx)) = A * (2 * (ax * by_ - ay * bx)) := by
    intro ax ay bx by_ A B; ring
  have h_cramer2 : ∀ ax ay bx by_ A B : ℝ,
      2 * (bx * (A * by_ - B * ay) + by_ * (B * ax - A * bx)) = B * (2 * (ax * by_ - ay * bx)) := by
    intro ax ay bx by_ A B; ring
  have h_sub_sq : ∀ px py qx qy : ℝ, (px - qx) ^ 2 + (py - qy) ^ 2 = (qx - px) ^ 2 + (qy - py) ^ 2 := by
    intro px py qx qy; ring
  have h_diff_sq : ∀ px py qx qy rx ry : ℝ,
      (qx - rx) ^ 2 + (qy - ry) ^ 2 = ((rx - px) - (qx - px)) ^ 2 + ((ry - py) - (qy - py)) ^ 2 := by
    intro px py qx qy rx ry; ring
  have h_shift : ∀ px py qx qy cx cy : ℝ,
      (qx - (px + cx)) ^ 2 + (qy - (py + cy)) ^ 2 =
        ((qx - px) ^ 2 + (qy - py) ^ 2) - 2 * ((qx - px) * cx + (qy - py) * cy) +
        (cx ^ 2 + cy ^ 2) := by
    intro px py qx qy cx cy; ring
  have h_mul_comm3 : ∀ a b c : ℝ, a * c * b = a * b * c := by
    intro a b c; ring
  have h_sub_comm : ∀ a b c d : ℝ, b * a - d * c = a * b - c * d := by
    intro a b c d; ring
  set ax : ℝ := q.ofLp 0 - p.ofLp 0
  set ay : ℝ := q.ofLp 1 - p.ofLp 1
  set bx : ℝ := r.ofLp 0 - p.ofLp 0
  set by_ : ℝ := r.ofLp 1 - p.ofLp 1
  set A : ℝ := ax ^ 2 + ay ^ 2
  set B : ℝ := bx ^ 2 + by_ ^ 2
  set C : ℝ := (bx - ax) ^ 2 + (by_ - ay) ^ 2
  set D : ℝ := ax * by_ - ay * bx
  have hdpq : (dist p q) ^ 2 = A := by
    rw [c2_dist_sq_eq_coords]; exact h_sub_sq (p.ofLp 0) (p.ofLp 1) (q.ofLp 0) (q.ofLp 1)
  have hdqr : (dist q r) ^ 2 = C := by
    rw [c2_dist_sq_eq_coords]
    exact h_diff_sq (p.ofLp 0) (p.ofLp 1) (q.ofLp 0) (q.ofLp 1) (r.ofLp 0) (r.ofLp 1)
  have hdrp : (dist r p) ^ 2 = B := by
    rw [c2_dist_sq_eq_coords]
  have hid : (A * by_ - B * ay) ^ 2 + (B * ax - A * bx) ^ 2 = A * B * C :=
    h_id ax ay bx by_
  rw [hdpq, hdqr, hdrp]
  constructor
  · rintro ⟨s, hr, hp, hq, hrr⟩
    rw [EuclideanGeometry.mem_sphere, hr] at hp hq hrr
    have hp2 : (dist p s.center) ^ 2 = 1 := by rw [hp]; norm_num
    have hq2 : (dist q s.center) ^ 2 = 1 := by rw [hq]; norm_num
    have hr2 : (dist r s.center) ^ 2 = 1 := by rw [hrr]; norm_num
    rw [c2_dist_sq_eq_coords] at hp2 hq2 hr2
    set cx : ℝ := s.center.ofLp 0 - p.ofLp 0
    set cy : ℝ := s.center.ofLp 1 - p.ofLp 1
    have hc1 : cx ^ 2 + cy ^ 2 = 1 := by
      have h := h_sub_sq (p.ofLp 0) (p.ofLp 1) (s.center.ofLp 0) (s.center.ofLp 1)
      linarith only [hp2, h]
    have hlin1 : 2 * ax * cx + 2 * ay * cy = A := by
      have h := h_lin (p.ofLp 0) (p.ofLp 1) (q.ofLp 0) (q.ofLp 1) (s.center.ofLp 0) (s.center.ofLp 1)
      linarith only [hp2, hq2, h]
    have hlin2 : 2 * bx * cx + 2 * by_ * cy = B := by
      have h := h_lin (p.ofLp 0) (p.ofLp 1) (r.ofLp 0) (r.ofLp 1) (s.center.ofLp 0) (s.center.ofLp 1)
      linarith only [hp2, hr2, h]
    have hcx : 2 * D * cx = A * by_ - B * ay := by
      rw [h_elim1 ax ay bx by_ cx cy, hlin1, hlin2]
      exact h_sub_comm A by_ B ay
    have hcy : 2 * D * cy = B * ax - A * bx := by
      rw [h_elim2 ax ay bx by_ cx cy, hlin1, hlin2]
      exact h_sub_comm B ax A bx
    have hsq := h_sq4 D cx cy
    rw [hc1, mul_one, hcx, hcy, hid] at hsq
    rw [h_mul_comm3 A B C]
    exact hsq.symm
  · intro heq
    have hA : 0 < A := by rw [← hdpq]; exact sq_pos_of_pos (dist_pos.mpr hpq)
    have hB : 0 < B := by rw [← hdrp]; exact sq_pos_of_pos (dist_pos.mpr hrp)
    have hC : 0 < C := by rw [← hdqr]; exact sq_pos_of_pos (dist_pos.mpr hqr)
    have hABC : 0 < A * C * B := mul_pos (mul_pos hA hC) hB
    have hDne : D ≠ 0 := by
      intro hD0
      have h0 : 4 * D ^ 2 = 0 := by rw [hD0]; norm_num
      linarith only [hABC, heq, h0]
    have h2Dne : 2 * D ≠ 0 := mul_ne_zero (by norm_num) hDne
    have h4D2ne : 4 * D ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hDne)
    set cx : ℝ := (A * by_ - B * ay) / (2 * D)
    set cy : ℝ := (B * ax - A * bx) / (2 * D)
    set c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.ofLp 0 + cx, p.ofLp 1 + cy]
    have hc0 : c.ofLp 0 = p.ofLp 0 + cx := rfl
    have hc1' : c.ofLp 1 = p.ofLp 1 + cy := rfl
    have hcx2 : cx ^ 2 + cy ^ 2 = 1 := by
      have hnum : (A * by_ - B * ay) ^ 2 + (B * ax - A * bx) ^ 2 = 4 * D ^ 2 := by
        rw [hid, ← h_mul_comm3 A B C, heq]
      rw [h_div_sq (A * by_ - B * ay) (B * ax - A * bx) D, hnum, div_self h4D2ne]
    have hdot1 : 2 * (ax * cx + ay * cy) = A := by
      rw [h_div_lin ax ay (A * by_ - B * ay) (B * ax - A * bx) (2 * D),
        h_cramer1 ax ay bx by_ A B, mul_div_cancel_right₀ A h2Dne]
    have hdot2 : 2 * (bx * cx + by_ * cy) = B := by
      rw [h_div_lin bx by_ (A * by_ - B * ay) (B * ax - A * bx) (2 * D),
        h_cramer2 ax ay bx by_ A B, mul_div_cancel_right₀ B h2Dne]
    refine ⟨⟨c, 1⟩, rfl, ?_, ?_, ?_⟩
    · rw [EuclideanGeometry.mem_sphere]
      apply hdist_one _ dist_nonneg
      rw [c2_dist_sq_eq_coords, hc0, hc1']
      have h : (p.ofLp 0 - (p.ofLp 0 + cx)) ^ 2 + (p.ofLp 1 - (p.ofLp 1 + cy)) ^ 2 =
          cx ^ 2 + cy ^ 2 := by
        have h0 : p.ofLp 0 - (p.ofLp 0 + cx) = -cx := by ring
        have h1 : p.ofLp 1 - (p.ofLp 1 + cy) = -cy := by ring
        rw [h0, h1, neg_sq, neg_sq]
      linarith only [h, hcx2]
    · rw [EuclideanGeometry.mem_sphere]
      apply hdist_one _ dist_nonneg
      rw [c2_dist_sq_eq_coords, hc0, hc1']
      have h := h_shift (p.ofLp 0) (p.ofLp 1) (q.ofLp 0) (q.ofLp 1) cx cy
      linarith only [h, hdot1, hcx2]
    · rw [EuclideanGeometry.mem_sphere]
      apply hdist_one _ dist_nonneg
      rw [c2_dist_sq_eq_coords, hc0, hc1']
      have h := h_shift (p.ofLp 0) (p.ofLp 1) (r.ofLp 0) (r.ofLp 1) cx cy
      linarith only [h, hdot2, hcx2]

lemma c3_toy_parabola_translate_no_unit_circle
    (m b : ℝ) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hp₁ : p₁.ofLp 1 = m * p₁.ofLp 0 + b + (p₁.ofLp 0) ^ 2 / 2)
    (hp₂ : p₂.ofLp 1 = m * p₂.ofLp 0 + b + (p₂.ofLp 0) ^ 2 / 2)
    (hp₃ : p₃.ofLp 1 = m * p₃.ofLp 0 + b + (p₃.ofLp 0) ^ 2 / 2)
    (h12 : p₁.ofLp 0 ≠ p₂.ofLp 0) (h23 : p₂.ofLp 0 ≠ p₃.ofLp 0) (h31 : p₃.ofLp 0 ≠ p₁.ofLp 0) :
    ¬ ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ p₃ ∈ s := by
  have hfac_alg : ∀ m b x₁ x₂ x₃ : ℝ,
      ((x₁ - x₂) ^ 2 + (m * x₁ + b + x₁ ^ 2 / 2 - (m * x₂ + b + x₂ ^ 2 / 2)) ^ 2) *
      ((x₂ - x₃) ^ 2 + (m * x₂ + b + x₂ ^ 2 / 2 - (m * x₃ + b + x₃ ^ 2 / 2)) ^ 2) *
      ((x₃ - x₁) ^ 2 + (m * x₃ + b + x₃ ^ 2 / 2 - (m * x₁ + b + x₁ ^ 2 / 2)) ^ 2) -
      4 * ((x₂ - x₁) * (m * x₃ + b + x₃ ^ 2 / 2 - (m * x₁ + b + x₁ ^ 2 / 2)) -
           (m * x₂ + b + x₂ ^ 2 / 2 - (m * x₁ + b + x₁ ^ 2 / 2)) * (x₃ - x₁)) ^ 2 =
      (x₂ - x₁) ^ 2 * (x₃ - x₂) ^ 2 * (x₁ - x₃) ^ 2 *
        ((1 + (m + (x₁ + x₂) / 2) ^ 2) * (1 + (m + (x₂ + x₃) / 2) ^ 2) *
          (1 + (m + (x₃ + x₁) / 2) ^ 2) - 1) := by
    intro m b x₁ x₂ x₃; ring
  have hsum0 : ∀ u v w : ℝ, (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) - 1 = 0 → u = 0 ∧ v = 0 := by
    intro u v w h
    have hexp : (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) - 1 =
        u ^ 2 + v ^ 2 + w ^ 2 + (u * v) ^ 2 + (v * w) ^ 2 + (w * u) ^ 2 + (u * v * w) ^ 2 := by
      ring
    have hu2 : u ^ 2 = 0 := by
      nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w,
        sq_nonneg (u * v), sq_nonneg (v * w), sq_nonneg (w * u), sq_nonneg (u * v * w)]
    have hv2 : v ^ 2 = 0 := by
      nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w,
        sq_nonneg (u * v), sq_nonneg (v * w), sq_nonneg (w * u), sq_nonneg (u * v * w)]
    exact ⟨sq_eq_zero_iff.mp hu2, sq_eq_zero_iff.mp hv2⟩
  intro hs
  have hp12 : p₁ ≠ p₂ := fun h => h12 (congrArg (fun x => x.ofLp 0) h)
  have hp23 : p₂ ≠ p₃ := fun h => h23 (congrArg (fun x => x.ofLp 0) h)
  have hp31 : p₃ ≠ p₁ := fun h => h31 (congrArg (fun x => x.ofLp 0) h)
  have heq := (c3_unit_circle_triple_iff_det_sq p₁ p₂ p₃ hp12 hp23 hp31).mp hs
  rw [c2_dist_sq_eq_coords, c2_dist_sq_eq_coords, c2_dist_sq_eq_coords, hp₁, hp₂, hp₃] at heq
  have hfac := hfac_alg m b (p₁.ofLp 0) (p₂.ofLp 0) (p₃.ofLp 0)
  have hzero :
      (p₂.ofLp 0 - p₁.ofLp 0) ^ 2 * (p₃.ofLp 0 - p₂.ofLp 0) ^ 2 * (p₁.ofLp 0 - p₃.ofLp 0) ^ 2 *
        ((1 + (m + (p₁.ofLp 0 + p₂.ofLp 0) / 2) ^ 2) *
          (1 + (m + (p₂.ofLp 0 + p₃.ofLp 0) / 2) ^ 2) *
          (1 + (m + (p₃.ofLp 0 + p₁.ofLp 0) / 2) ^ 2) - 1) = 0 := by
    linarith only [heq, hfac]
  have hpos : 0 < (p₂.ofLp 0 - p₁.ofLp 0) ^ 2 * (p₃.ofLp 0 - p₂.ofLp 0) ^ 2 *
      (p₁.ofLp 0 - p₃.ofLp 0) ^ 2 := by
    have h1 : p₂.ofLp 0 - p₁.ofLp 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
    have h2 : p₃.ofLp 0 - p₂.ofLp 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
    have h3 : p₁.ofLp 0 - p₃.ofLp 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h31)
    positivity
  have hprod :
      (1 + (m + (p₁.ofLp 0 + p₂.ofLp 0) / 2) ^ 2) *
        (1 + (m + (p₂.ofLp 0 + p₃.ofLp 0) / 2) ^ 2) *
        (1 + (m + (p₃.ofLp 0 + p₁.ofLp 0) / 2) ^ 2) - 1 = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · linarith only [hpos, h]
    · exact h
  rcases hsum0 _ _ _ hprod with ⟨hu, hv⟩
  apply h31
  linarith only [hu, hv]

lemma c3_kRich_mul_le_two_pairs
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (K : ℕ) (hK : 2 ≤ K) :
    (c3_kRichUnitCircles P K).ncard * (K * (K - 1)) ≤ 2 * (P.card * (P.card - 1)) := by
  classical
  have hfin := c2_kRichUnitCircles_finite P K hK
  set S := hfin.toFinset
  have hncard : (c3_kRichUnitCircles P K).ncard = S.card := Set.ncard_eq_toFinset_card _ hfin
  rw [hncard]
  have hmul_eq : ∀ m : ℕ, m * (m - 1) = m * m - m := by
    intro m
    cases m with
    | zero => rfl
    | succ m' => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  have hP_filter : ∀ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      {p | p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ p ∈ s}.ncard = (P.filter (· ∈ s)).card := by
    intro s
    have hset : {p | p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ p ∈ s} =
        ((P.filter (· ∈ s)) : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      change (p ∈ (P : Set _) ∧ p ∈ s) ↔ p ∈ P.filter (· ∈ s)
      rw [Finset.mem_filter, Finset.mem_coe]
    rw [hset, Set.ncard_coe_finset]
  have hlow : S.card * (K * (K - 1)) ≤
      ∑ s ∈ S, ∑ pq ∈ P.offDiag, (if pq.1 ∈ s ∧ pq.2 ∈ s then (1 : ℕ) else 0) := by
    calc S.card * (K * (K - 1))
        = ∑ _s ∈ S, (K * (K - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ S, ∑ pq ∈ P.offDiag, (if pq.1 ∈ s ∧ pq.2 ∈ s then (1 : ℕ) else 0) := by
          apply Finset.sum_le_sum
          intro s hs
          have hs' : s ∈ c3_kRichUnitCircles P K := (Set.Finite.mem_toFinset hfin).mp hs
          have hcardK : K ≤ (P.filter (· ∈ s)).card := by
            rw [← hP_filter s]
            exact hs'.2
          have hsum_eq :
              ∑ pq ∈ P.offDiag, (if pq.1 ∈ s ∧ pq.2 ∈ s then (1 : ℕ) else 0) =
                (P.filter (· ∈ s)).offDiag.card := by
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext pq
            rw [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_offDiag,
              Finset.mem_filter, Finset.mem_filter]
            tauto
          rw [hsum_eq, Finset.offDiag_card, ← hmul_eq]
          exact Nat.mul_le_mul hcardK (Nat.sub_le_sub_right hcardK 1)
  have hhigh :
      ∑ pq ∈ P.offDiag, ∑ s ∈ S, (if pq.1 ∈ s ∧ pq.2 ∈ s then (1 : ℕ) else 0) ≤
        2 * (P.card * (P.card - 1)) := by
    calc ∑ pq ∈ P.offDiag, ∑ s ∈ S, (if pq.1 ∈ s ∧ pq.2 ∈ s then (1 : ℕ) else 0)
        ≤ ∑ _pq ∈ P.offDiag, (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro pq hpq
          rw [Finset.sum_boole, Nat.cast_id]
          have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
          have hpair := c2_unit_spheres_containing_pair_finite_and_ncard_le_two pq.1 pq.2 hne
          have hsub : ((S.filter (fun s => pq.1 ∈ s ∧ pq.2 ∈ s)) :
                Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))) ⊆
              {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
                s.radius = 1 ∧ pq.1 ∈ s ∧ pq.2 ∈ s} := by
            intro s hs
            rw [Finset.mem_coe, Finset.mem_filter] at hs
            have hs' : s ∈ c3_kRichUnitCircles P K := (Set.Finite.mem_toFinset hfin).mp hs.1
            exact ⟨hs'.1, hs.2.1, hs.2.2⟩
          calc (S.filter (fun s => pq.1 ∈ s ∧ pq.2 ∈ s)).card
              = ((S.filter (fun s => pq.1 ∈ s ∧ pq.2 ∈ s)) :
                  Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))).ncard :=
                  (Set.ncard_coe_finset _).symm
            _ ≤ {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
                  s.radius = 1 ∧ pq.1 ∈ s ∧ pq.2 ∈ s}.ncard :=
                  Set.ncard_le_ncard hsub hpair.1
            _ ≤ 2 := hpair.2
      _ = P.offDiag.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (P.card * (P.card - 1)) := by
          rw [Finset.offDiag_card, ← hmul_eq, mul_comm]
  rw [Finset.sum_comm] at hlow
  exact le_trans hlow hhigh

lemma c3_unitCircleCount_mul_three_le
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    3 * Erdos104.unitCircleCount P ≤ P.card * (P.card - 1) := by
  have h := c3_kRich_mul_le_two_pairs P 3 (by omega)
  rw [← c4_unitCircleCount_eq_kRich_three] at h
  omega

lemma c3_target_of_exactRich_littleO
    (h_exact : ∀ r : ℕ, 3 ≤ r → ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n ≥ N,
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
        M * (c5_exactRichUnitCircles P r).ncard ≤ n ^ 2) :
    (fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  classical
  apply c1_target_of_forall_eps
  intro ε hε
  set K : ℕ := max 3 (Nat.ceil (4 / ε) + 2)
  have hK3 : 3 ≤ K := le_max_left _ _
  have hK2 : 2 ≤ K := by omega
  have hK_ge : Nat.ceil (4 / ε) ≤ K := le_trans (Nat.le_add_right _ 2) (le_max_right _ _)
  have hKceil : 4 / ε ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hK_ge)
  set M : ℕ := max 1 (Nat.ceil (2 * (K : ℝ) / ε))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge : Nat.ceil (2 * (K : ℝ) / ε) ≤ M := le_max_right _ _
  have hMceil : 2 * (K : ℝ) / ε ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hM_ge)
  let Nfun : ℕ → ℕ := fun r =>
    if hr : 3 ≤ r then Classical.choose (h_exact r hr M hM1) else 0
  have hNfun : ∀ r : ℕ, ∀ hr : 3 ≤ r, ∀ n ≥ Nfun r,
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
        M * (c5_exactRichUnitCircles P r).ncard ≤ n ^ 2 := by
    intro r hr n hn
    have hN : Nfun r = Classical.choose (h_exact r hr M hM1) := dif_pos hr
    rw [hN] at hn
    exact Classical.choose_spec (h_exact r hr M hM1) n hn
  refine ⟨(Finset.Ico 3 K).sup Nfun, ?_⟩
  intro n hn
  have hB : Erdos104.maxUnitCircleCount n ≤ Nat.floor (ε * (n : ℝ) ^ 2) := by
    apply c2_maxUnitCircleCount_le_of_forall
    intro P hPcard
    rw [Nat.le_floor_iff (by positivity)]
    rw [c4_unitCircleCount_eq_kRich_three]
    have hfin3 := c2_kRichUnitCircles_finite P 3 (by omega)
    have hfinK := c2_kRichUnitCircles_finite P K hK2
    have hfinEx : ∀ r : ℕ, 3 ≤ r → (c5_exactRichUnitCircles P r).Finite := by
      intro r hr
      refine hfin3.subset ?_
      intro s hs
      exact ⟨hs.1, hs.2 ▸ hr⟩
    set S3 := hfin3.toFinset
    set SK := hfinK.toFinset
    have hsub_union : S3 ⊆
        (Finset.Ico 3 K).attach.biUnion
          (fun r => (hfinEx r.1 (Finset.mem_Ico.mp r.2).1).toFinset) ∪ SK := by
      intro s hs
      have hs3 : s ∈ c3_kRichUnitCircles P 3 := (Set.Finite.mem_toFinset hfin3).mp hs
      set m := {p | p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ p ∈ s}.ncard
      by_cases hmK : K ≤ m
      · exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset hfinK).mpr ⟨hs3.1, hmK⟩)
      · apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        have hmIco : m ∈ Finset.Ico 3 K := Finset.mem_Ico.mpr ⟨hs3.2, by omega⟩
        refine ⟨⟨m, hmIco⟩, Finset.mem_attach _ _, ?_⟩
        exact (Set.Finite.mem_toFinset (hfinEx m hs3.2)).mpr ⟨hs3.1, rfl⟩
    have hcard_le : S3.card ≤
        (∑ r ∈ (Finset.Ico 3 K).attach,
          (hfinEx r.1 (Finset.mem_Ico.mp r.2).1).toFinset.card) + SK.card := by
      calc S3.card
          ≤ ((Finset.Ico 3 K).attach.biUnion
              (fun r => (hfinEx r.1 (Finset.mem_Ico.mp r.2).1).toFinset) ∪ SK).card :=
                Finset.card_le_card hsub_union
        _ ≤ ((Finset.Ico 3 K).attach.biUnion
              (fun r => (hfinEx r.1 (Finset.mem_Ico.mp r.2).1).toFinset)).card + SK.card :=
                Finset.card_union_le _ _
        _ ≤ (∑ r ∈ (Finset.Ico 3 K).attach,
              (hfinEx r.1 (Finset.mem_Ico.mp r.2).1).toFinset.card) + SK.card :=
                Nat.add_le_add_right Finset.card_biUnion_le _
    have hS3_eq : (c3_kRichUnitCircles P 3).ncard = S3.card :=
      Set.ncard_eq_toFinset_card _ hfin3
    rw [hS3_eq]
    have hSK_bound : (SK.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
      have hnat := c3_kRich_mul_le_two_pairs P K hK2
      rw [Set.ncard_eq_toFinset_card _ hfinK, hPcard] at hnat
      have hnn : n * (n - 1) ≤ n ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have hnat2 : SK.card * (K * (K - 1)) ≤ 2 * n ^ 2 := le_trans hnat (Nat.mul_le_mul_left 2 hnn)
      have hreal : (SK.card : ℝ) * ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
        exact_mod_cast hnat2
      have hKm1 : (2 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ K - 1)
      have hKK : 4 / ε * 2 ≤ (K : ℝ) * ((K - 1 : ℕ) : ℝ) :=
        mul_le_mul hKceil hKm1 (by norm_num) (by positivity)
      have h4le : 4 ≤ ε * ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hKK hε.le
        have : ε * (4 / ε * 2) = 8 := by field_simp [hε.ne']; ring
        linarith
      have hKKpos : 0 < (K : ℝ) * ((K - 1 : ℕ) : ℝ) := by positivity
      have hstep : (SK.card : ℝ) * ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) ≤
          ((ε / 2) * (n : ℝ) ^ 2) * ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) := by
        have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
        have h2 : 2 * (n : ℝ) ^ 2 ≤ (ε / 2) * ((K : ℝ) * ((K - 1 : ℕ) : ℝ)) * (n : ℝ) ^ 2 := by
          nlinarith [h4le, hn2]
        linarith [hreal, h2]
      exact le_of_mul_le_mul_right hstep hKKpos
    have hEx_bound :
        ((∑ r ∈ (Finset.Ico 3 K).attach,
          (hfinEx r.1 (Finset.mem_Ico.mp r.2).1).toFinset.card : ℕ) : ℝ) ≤
          (ε / 2) * (n : ℝ) ^ 2 := by
      rw [Nat.cast_sum]
      have hterm : ∀ r ∈ (Finset.Ico 3 K).attach,
          ((hfinEx r.1 (Finset.mem_Ico.mp r.2).1).toFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / (M : ℝ) := by
        intro r _
        have hr3 : 3 ≤ r.1 := (Finset.mem_Ico.mp r.2).1
        have hnr : Nfun r.1 ≤ n := le_trans (Finset.le_sup (f := Nfun) r.2) hn
        have hMnat := hNfun r.1 hr3 n hnr P hPcard
        rw [Set.ncard_eq_toFinset_card _ (hfinEx r.1 hr3)] at hMnat
        have hMreal : (M : ℝ) * ((hfinEx r.1 hr3).toFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast hMnat
        rw [le_div_iff₀ hMpos]
        linarith
      calc ∑ r ∈ (Finset.Ico 3 K).attach,
            ((hfinEx r.1 (Finset.mem_Ico.mp r.2).1).toFinset.card : ℝ)
          ≤ ∑ _r ∈ (Finset.Ico 3 K).attach, ((n : ℝ) ^ 2 / (M : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = ((Finset.Ico 3 K).attach.card : ℝ) * ((n : ℝ) ^ 2 / (M : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * ((n : ℝ) ^ 2 / (M : ℝ)) := by
              have hcard_ico : (Finset.Ico 3 K).attach.card ≤ K := by
                rw [Finset.card_attach, Nat.card_Ico]; omega
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ico) (by positivity)
        _ ≤ (ε / 2) * (n : ℝ) ^ 2 := by
              have hKM : 2 * (K : ℝ) ≤ ε * (M : ℝ) := by
                have := (div_le_iff₀ hε).mp hMceil
                linarith
              rw [mul_div_assoc', div_le_iff₀ hMpos]
              nlinarith [sq_nonneg (n : ℝ)]
    have hcard_real : (S3.card : ℝ) ≤
        ((∑ r ∈ (Finset.Ico 3 K).attach,
          (hfinEx r.1 (Finset.mem_Ico.mp r.2).1).toFinset.card : ℕ) : ℝ) + (SK.card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  calc (Erdos104.maxUnitCircleCount n : ℝ)
      ≤ (Nat.floor (ε * (n : ℝ) ^ 2) : ℝ) := by exact_mod_cast hB
    _ ≤ ε * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)

lemma c3_toy_parabola_finset_unitCircleCount_zero
    (m b : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : ∀ p ∈ P, p.ofLp 1 = m * p.ofLp 0 + b + (p.ofLp 0) ^ 2 / 2) :
    Erdos104.unitCircleCount P = 0 := by
  rw [c4_unitCircleCount_eq_kRich_three]
  have hempty : c3_kRichUnitCircles P 3 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro s hs
    have hfinP : {p | p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ p ∈ s}.Finite :=
      P.finite_toSet.subset (fun _ hp => hp.1)
    have hcard : 3 ≤ hfinP.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card _ hfinP]
      exact hs.2
    have h1lt : 2 < hfinP.toFinset.card := by omega
    rcases Finset.two_lt_card.mp h1lt with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩
    have hp1' := (Set.Finite.mem_toFinset hfinP).mp hp₁
    have hp2' := (Set.Finite.mem_toFinset hfinP).mp hp₂
    have hp3' := (Set.Finite.mem_toFinset hfinP).mp hp₃
    have hx_ne : ∀ a b_ : EuclideanSpace ℝ (Fin 2), a ∈ P → b_ ∈ P → a ≠ b_ → a.ofLp 0 ≠ b_.ofLp 0 := by
      intro a b_ ha hb hne hx0
      apply hne
      apply c2_eq_of_ofLp_eq a b_ hx0
      rw [hP a ha, hP b_ hb, hx0]
    exact c3_toy_parabola_translate_no_unit_circle m b p₁ p₂ p₃
      (hP p₁ hp1'.1) (hP p₂ hp2'.1) (hP p₃ hp3'.1)
      (hx_ne p₁ p₂ hp1'.1 hp2'.1 h12)
      (hx_ne p₂ p₃ hp2'.1 hp3'.1 h23)
      (hx_ne p₃ p₁ hp3'.1 hp1'.1 (Ne.symm h13))
      ⟨s, hs.1, hp1'.2, hp2'.2, hp3'.2⟩
  rw [hempty, Set.ncard_empty]

lemma c3_maxUnitCircleCount_mul_three_le (n : ℕ) :
    3 * Erdos104.maxUnitCircleCount n ≤ n * (n - 1) := by
  have hle : Erdos104.maxUnitCircleCount n ≤ (n * (n - 1)) / 3 := by
    apply c2_maxUnitCircleCount_le_of_forall
    intro P hP
    have h := c3_unitCircleCount_mul_three_le P
    rw [hP] at h
    omega
  omega

lemma c3_unit_circle_triple_unique
    (p q r : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (s₁ s₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hr₁ : s₁.radius = 1) (hr₂ : s₂.radius = 1)
    (hp₁ : p ∈ s₁) (hq₁ : q ∈ s₁) (hr₁' : r ∈ s₁)
    (hp₂ : p ∈ s₂) (hq₂ : q ∈ s₂) (hr₂' : r ∈ s₂) :
    s₁ = s₂ := by
  by_contra hne
  rcases c2_two_unit_spheres_at_most_two_intersections s₁ s₂ hr₁ hr₂ hne p q r
      hp₁ hp₂ hq₁ hq₂ hr₁' hr₂' with h | h | h
  · exact hpq h
  · exact hrp h.symm
  · exact hqr h

lemma c4_alternating_sum_rhombus_walk
    (c w : ℕ → EuclideanSpace ℝ (Fin 2)) (L : ℕ)
    (hstep : ∀ i < L, c i + c (i + 1) = w i) :
    c 0 - ((-1 : ℝ) ^ L) • c L = ∑ i ∈ Finset.range L, ((-1 : ℝ) ^ i) • w i := by
  induction L with
  | zero =>
    simp only [pow_zero, one_smul, sub_self, Finset.range_zero, Finset.sum_empty]
  | succ L ih =>
    have hih := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hL := hstep L (Nat.lt_succ_self L)
    rw [Finset.sum_range_succ, ← hih, ← hL]
    ext j
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]
    ring

lemma c4_no_tight_odd_unit_circle_cycle
    (k : ℕ) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (s : ℕ → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hper_s : s (2 * k + 1) = s 0) (hper_p : p (2 * k + 2) = p 1)
    (hrad : ∀ i ≤ 2 * k + 1, (s i).radius = 1)
    (hne_s : ∀ i < 2 * k + 1, s i ≠ s (i + 1))
    (hne_p : ∀ i < 2 * k + 1, p (i + 1) ≠ p (i + 2))
    (hmem : ∀ i < 2 * k + 1, p (i + 1) ∈ s i ∧ p (i + 2) ∈ s i ∧
                             p (i + 1) ∈ s (i + 1) ∧ p (i + 2) ∈ s (i + 1)) :
    False := by
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun i => p (i + 1) + p (i + 2)
  have h1 : (s 0).center - ((-1 : ℝ) ^ (2 * k + 1)) • (s (2 * k + 1)).center =
      ∑ i ∈ Finset.range (2 * k + 1), ((-1 : ℝ) ^ i) • w i := by
    apply c4_alternating_sum_rhombus_walk (fun i => (s i).center) w (2 * k + 1)
    intro i hi
    have hm := hmem i hi
    have hrh := c2_unit_rhombus_center_eq (p (i + 1)) (p (i + 2)) (hne_p i hi)
      (s i) (s (i + 1)) (hrad i (by omega)) (hrad (i + 1) (by omega))
      (hne_s i hi) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    dsimp only [w]
    rw [hrh]
    abel
  have h2 : p 1 - ((-1 : ℝ) ^ (2 * k + 1)) • p (2 * k + 2) =
      ∑ i ∈ Finset.range (2 * k + 1), ((-1 : ℝ) ^ i) • w i :=
    c4_alternating_sum_rhombus_walk (fun i => p (i + 1)) w (2 * k + 1) (fun _ _ => rfl)
  have hodd : ((-1 : ℝ) ^ (2 * k + 1)) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
  rw [hper_s, hodd] at h1
  rw [hper_p, hodd] at h2
  have hcenter : (s 0).center = p 1 := by
    have heq : (s 0).center - (-1 : ℝ) • (s 0).center = p 1 - (-1 : ℝ) • p 1 := h1.trans h2.symm
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp j) heq
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hj
    linarith
  have hp1_mem : p 1 ∈ s 0 := (hmem 0 (by omega)).1
  rw [EuclideanGeometry.mem_sphere, hrad 0 (by omega), hcenter, dist_self] at hp1_mem
  norm_num at hp1_mem

lemma c4_three_unit_circles_on_four_points_orthocentric
    (p q r t : EuclideanSpace ℝ (Fin 2))
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) (htp : t ≠ p) (htq : t ≠ q) (htr : t ≠ r)
    (s0 s1 s2 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hr0 : s0.radius = 1) (hr1 : s1.radius = 1) (hr2 : s2.radius = 1)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2)
    (hp0 : p ∈ s0) (hq0 : q ∈ s0) (hr0' : r ∈ s0)
    (hp1 : p ∈ s1) (hq1 : q ∈ s1) (ht1 : t ∈ s1)
    (hq2 : q ∈ s2) (hr2' : r ∈ s2) (ht2 : t ∈ s2) :
    t = p + q + r - (2 : ℝ) • s0.center ∧
    (∃ s3 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      s3.radius = 1 ∧ s3 ≠ s0 ∧ s3 ≠ s1 ∧ s3 ≠ s2 ∧
      r ∈ s3 ∧ p ∈ s3 ∧ t ∈ s3) ∧
    dist p t ^ 2 + dist q r ^ 2 = 4 := by
  have _ : t ≠ p ∧ t ≠ r := ⟨htp, htr⟩
  have hc1 : s1.center = p + q - s0.center :=
    c2_unit_rhombus_center_eq p q hpq s0 s1 hr0 hr1 h01 hp0 hq0 hp1 hq1
  have hc2 : s2.center = q + r - s0.center :=
    c2_unit_rhombus_center_eq q r hqr s0 s2 hr0 hr2 h02 hq0 hr0' hq2 hr2'
  have h12 : s1 ≠ s2 := by
    intro h
    have hc : s1.center = s2.center := congrArg EuclideanGeometry.Sphere.center h
    rw [hc1, hc2] at hc
    have hpr : p = r := by
      ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp j) hc
      simp only [PiLp.sub_apply, PiLp.add_apply] at hj
      linarith
    exact hrp hpr.symm
  have hnp : ‖p - s0.center‖ = 1 := by
    rw [← dist_eq_norm]; simpa [EuclideanGeometry.mem_sphere, hr0] using hp0
  have hnq : ‖q - s0.center‖ = 1 := by
    rw [← dist_eq_norm]; simpa [EuclideanGeometry.mem_sphere, hr0] using hq0
  have hnr : ‖r - s0.center‖ = 1 := by
    rw [← dist_eq_norm]; simpa [EuclideanGeometry.mem_sphere, hr0] using hr0'
  let h : EuclideanSpace ℝ (Fin 2) := p + q + r - (2 : ℝ) • s0.center
  have hh1 : h ∈ s1 := by
    rw [EuclideanGeometry.mem_sphere, hr1, dist_eq_norm, hc1]
    have hsub : h - (p + q - s0.center) = r - s0.center := by
      dsimp only [h]; module
    rw [hsub, hnr]
  have hh2 : h ∈ s2 := by
    rw [EuclideanGeometry.mem_sphere, hr2, dist_eq_norm, hc2]
    have hsub : h - (q + r - s0.center) = p - s0.center := by
      dsimp only [h]; module
    rw [hsub, hnp]
  have hhq : h ≠ q := by
    intro heq
    have hpr_c : r - s0.center = -(p - s0.center) := by
      have : p + q + r - (2 : ℝ) • s0.center = q := heq
      ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp j) this
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hj ⊢
      linarith
    have hv1 : ‖(t - q) - (p - s0.center)‖ = 1 := by
      have hsub : (t - q) - (p - s0.center) = t - s1.center := by rw [hc1]; module
      rw [hsub, ← dist_eq_norm]
      simpa [EuclideanGeometry.mem_sphere, hr1] using ht1
    have hv2 : ‖(t - q) + (p - s0.center)‖ = 1 := by
      have hsub : (t - q) + (p - s0.center) = t - s2.center := by
        rw [hc2]
        ext j
        have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp j) hpr_c
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply] at hj ⊢
        linarith
      rw [hsub, ← dist_eq_norm]
      simpa [EuclideanGeometry.mem_sphere, hr2] using ht2
    have hpar := norm_add_sq_real (t - q) (p - s0.center)
    have hpar' := norm_sub_sq_real (t - q) (p - s0.center)
    have htq_sq : ‖t - q‖ ^ 2 = 0 := by
      rw [hv2, hnp] at hpar
      rw [hv1, hnp] at hpar'
      linarith
    have htq_norm : ‖t - q‖ = 0 := sq_eq_zero_iff.mp htq_sq
    exact htq (sub_eq_zero.mp (norm_eq_zero.mp htq_norm))
  have ht_eq : t = h := by
    have h3 := c2_two_unit_spheres_at_most_two_intersections s1 s2 hr1 hr2 h12 q t h hq1 hq2 ht1 ht2 hh1 hh2
    rcases h3 with hqt | hqh | hth
    · exact False.elim (htq hqt.symm)
    · exact False.elim (hhq hqh.symm)
    · exact hth
  refine ⟨ht_eq, ?_, ?_⟩
  · refine ⟨⟨r + p - s0.center, 1⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h30
      have hc : r + p - s0.center = s0.center := congrArg EuclideanGeometry.Sphere.center h30
      apply hhq
      dsimp only [h]
      ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp j) hc
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    · intro h31
      have hc : r + p - s0.center = s1.center := congrArg EuclideanGeometry.Sphere.center h31
      rw [hc1] at hc
      apply hqr
      ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp j) hc
      simp only [PiLp.sub_apply, PiLp.add_apply] at hj
      linarith
    · intro h32
      have hc : r + p - s0.center = s2.center := congrArg EuclideanGeometry.Sphere.center h32
      rw [hc2] at hc
      apply hpq
      ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp j) hc
      simp only [PiLp.sub_apply, PiLp.add_apply] at hj
      linarith
    · rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
      have hsub : r - (r + p - s0.center) = -(p - s0.center) := by module
      rw [hsub, norm_neg, hnp]
    · rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
      have hsub : p - (r + p - s0.center) = -(r - s0.center) := by module
      rw [hsub, norm_neg, hnr]
    · rw [EuclideanGeometry.mem_sphere, dist_eq_norm, ht_eq]
      have hsub : h - (r + p - s0.center) = q - s0.center := by
        dsimp only [h]; module
      rw [hsub, hnq]
  · rw [ht_eq, dist_eq_norm, dist_eq_norm]
    have hsub1 : p - h = -((q - s0.center) + (r - s0.center)) := by
      dsimp only [h]; module
    have hsub2 : q - r = (q - s0.center) - (r - s0.center) := by module
    rw [hsub1, hsub2, norm_neg]
    have hpar := norm_add_sq_real (q - s0.center) (r - s0.center)
    have hpar' := norm_sub_sq_real (q - s0.center) (r - s0.center)
    rw [hnq, hnr] at hpar
    rw [hnq, hnr] at hpar'
    linarith

lemma c4_four_pairs_on_four_has_path3
    (B : Fin 4 → Finset (Fin 4))
    (hcard : ∀ i, (B i).card = 2)
    (hinj : Function.Injective B) :
    ∃ (a b c e : Fin 4) (k1 k2 k3 : Fin 4),
      a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      B k1 = {a, b} ∧ B k2 = {b, c} ∧ B k3 = {c, e} := by
  let P2 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let E : Finset (Finset (Fin 4)) := Finset.univ.image B
  have hEP2 : E ⊆ P2 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard i⟩
  have hEcard : E.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hP2card : P2.card = 6 := by
    change ((Finset.univ : Finset (Fin 4)).powersetCard 2).card = 6
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  let M : Finset (Finset (Fin 4)) := P2 \ E
  have hMcard : M.card = 2 := by
    dsimp only [M]
    rw [Finset.card_sdiff_of_subset hEP2, hP2card, hEcard]
  obtain ⟨m1, m2, hm12, hM⟩ := Finset.card_eq_two.mp hMcard
  have hm1_mem : m1 ∈ M := by rw [hM]; exact Finset.mem_insert_self m1 {m2}
  have hm2_mem : m2 ∈ M := by rw [hM]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self m2)
  have hm1_card : m1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hm1_mem).1).2
  have hm2_card : m2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hm2_mem).1).2
  have hmemE : ∀ u v : Fin 4, u ≠ v → ({u, v} : Finset (Fin 4)) ≠ m1 → ({u, v} : Finset (Fin 4)) ≠ m2 →
      ∃ k : Fin 4, B k = {u, v} := by
    intro u v huv h1 h2
    have hP2uv : ({u, v} : Finset (Fin 4)) ∈ P2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩
    have hnotM : ({u, v} : Finset (Fin 4)) ∉ M := by
      rw [hM]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2⟩
    have hEuv : ({u, v} : Finset (Fin 4)) ∈ E := by
      by_contra hnotE
      exact hnotM (Finset.mem_sdiff.mpr ⟨hP2uv, hnotE⟩)
    exact Finset.mem_image.mp hEuv |>.imp (fun _ hk => hk.2)
  by_cases hinter : (m1 ∩ m2).Nonempty
  · rcases hinter with ⟨x, hx⟩
    have hx1 : x ∈ m1 := (Finset.mem_inter.mp hx).1
    have hx2 : x ∈ m2 := (Finset.mem_inter.mp hx).2
    have hpair_of : ∀ m : Finset (Fin 4), m.card = 2 → x ∈ m → ∃ y, y ≠ x ∧ m = {x, y} := by
      intro m hmc hxm
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hmc
      rcases Finset.mem_insert.mp hxm with rfl | hxv
      · exact ⟨v, huv.symm, rfl⟩
      · have : x = v := Finset.mem_singleton.mp hxv
        subst this
        exact ⟨u, huv, Finset.pair_comm u x⟩
    obtain ⟨y, hyx, hm1_eq⟩ := hpair_of m1 hm1_card hx1
    obtain ⟨z, hzx, hm2_eq⟩ := hpair_of m2 hm2_card hx2
    have hyz : y ≠ z := fun h => hm12 (by rw [hm1_eq, hm2_eq, h])
    have hrest_pos : 0 < ((((Finset.univ : Finset (Fin 4)).erase x).erase y).erase z).card := by
      have h1 : ((Finset.univ : Finset (Fin 4)).erase x).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      have h2 : (((Finset.univ : Finset (Fin 4)).erase x).erase y).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩), h1]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩⟩), h2]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hrest_pos
    have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
    have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2).1
    have hne_pair : ∀ (u1 u2 v1 v2 : Fin 4), u1 ≠ v1 → u1 ≠ v2 → ({u1, u2} : Finset (Fin 4)) ≠ {v1, v2} := by
      intro u1 u2 v1 v2 h1 h2 heq
      have : u1 ∈ ({v1, v2} : Finset (Fin 4)) := by rw [← heq]; exact Finset.mem_insert_self u1 {u2}
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    obtain ⟨k1, hk1⟩ := hmemE y z hyz
      (by rw [hm1_eq]; exact (hne_pair x y y z hyx.symm hzx.symm).symm)
      (by rw [hm2_eq]; exact (hne_pair x z y z hyx.symm hzx.symm).symm)
    obtain ⟨k2, hk2⟩ := hmemE z w hwz.symm
      (by rw [hm1_eq]; exact (hne_pair x y z w hzx.symm hwx.symm).symm)
      (by rw [hm2_eq]; exact (hne_pair x z z w hzx.symm hwx.symm).symm)
    obtain ⟨k3, hk3⟩ := hmemE w x hwx
      (by rw [hm1_eq]; exact hne_pair w x x y hwx hwy)
      (by rw [hm2_eq]; exact hne_pair w x x z hwx hwz)
    exact ⟨y, z, w, x, k1, k2, k3, hyz, hwy.symm, hyx, hwz.symm, hzx, hwx, hk1, hk2, hk3⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hinter
    obtain ⟨a, c, hac, hm1_eq⟩ := Finset.card_eq_two.mp hm1_card
    obtain ⟨b, e, hbe, hm2_eq⟩ := Finset.card_eq_two.mp hm2_card
    have hdisj : ∀ u ∈ m1, ∀ v ∈ m2, u ≠ v := by
      intro u hu v hv huv
      subst huv
      have : u ∈ m1 ∩ m2 := Finset.mem_inter.mpr ⟨hu, hv⟩
      rw [hinter] at this
      exact Finset.notMem_empty u this
    have ha1 : a ∈ m1 := by rw [hm1_eq]; exact Finset.mem_insert_self a {c}
    have hc1 : c ∈ m1 := by rw [hm1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
    have hb2 : b ∈ m2 := by rw [hm2_eq]; exact Finset.mem_insert_self b {e}
    have he2 : e ∈ m2 := by rw [hm2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e)
    have hab : a ≠ b := hdisj a ha1 b hb2
    have hae : a ≠ e := hdisj a ha1 e he2
    have hcb : c ≠ b := hdisj c hc1 b hb2
    have hce : c ≠ e := hdisj c hc1 e he2
    have hne_pair : ∀ (u1 u2 v1 v2 : Fin 4), u1 ≠ v1 → u1 ≠ v2 → ({u1, u2} : Finset (Fin 4)) ≠ {v1, v2} := by
      intro u1 u2 v1 v2 h1 h2 heq
      have : u1 ∈ ({v1, v2} : Finset (Fin 4)) := by rw [← heq]; exact Finset.mem_insert_self u1 {u2}
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    obtain ⟨k1, hk1⟩ := hmemE a b hab
      (by rw [hm1_eq]; rw [Finset.pair_comm a b]; exact hne_pair b a a c hab.symm hcb.symm)
      (by rw [hm2_eq]; exact hne_pair a b b e hab hae)
    obtain ⟨k2, hk2⟩ := hmemE b c hcb.symm
      (by rw [hm1_eq]; exact hne_pair b c a c hab.symm hcb.symm)
      (by rw [hm2_eq]; rw [Finset.pair_comm b c]; exact hne_pair c b b e hcb hce)
    obtain ⟨k3, hk3⟩ := hmemE c e hce
      (by rw [hm1_eq]; rw [Finset.pair_comm c e]; exact hne_pair e c a c hae.symm hce.symm)
      (by rw [hm2_eq]; exact hne_pair c e b e hcb hce)
    exact ⟨a, b, c, e, k1, k2, k3, hab, hac, hae, hcb.symm, hbe, hce, hk1, hk2, hk3⟩

lemma c5_euclid2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma c5_unit_circle_graph_slope_iff (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hx₁₂ : p₁.ofLp 0 ≠ p₂.ofLp 0) (hx₂₃ : p₂.ofLp 0 ≠ p₃.ofLp 0) (hx₃₁ : p₃.ofLp 0 ≠ p₁.ofLp 0) :
    (∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ p₃ ∈ s) ↔
      (1 + ((p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)) ^ 2) *
      (1 + ((p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0)) ^ 2) *
      (1 + ((p₁.ofLp 1 - p₃.ofLp 1) / (p₁.ofLp 0 - p₃.ofLp 0)) ^ 2) =
      4 * ((((p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0) -
             (p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)) /
            (p₃.ofLp 0 - p₁.ofLp 0)) ^ 2) := by
  have hp₁₂ : p₁ ≠ p₂ := fun h => hx₁₂ (by rw [h])
  have hp₂₃ : p₂ ≠ p₃ := fun h => hx₂₃ (by rw [h])
  have hp₃₁ : p₃ ≠ p₁ := fun h => hx₃₁ (by rw [h])
  rw [c3_unit_circle_triple_iff_det_sq p₁ p₂ p₃ hp₁₂ hp₂₃ hp₃₁,
      c5_euclid2_dist_sq p₁ p₂, c5_euclid2_dist_sq p₂ p₃, c5_euclid2_dist_sq p₃ p₁]
  have hd₁₂ : p₂.ofLp 0 - p₁.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₁₂.symm
  have hd₂₃ : p₃.ofLp 0 - p₂.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₂₃.symm
  have hd₃₁ : p₁.ofLp 0 - p₃.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₃₁.symm
  have hd₁₃ : p₃.ofLp 0 - p₁.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₃₁
  set V : ℝ := ((p₂.ofLp 0 - p₁.ofLp 0) * (p₃.ofLp 0 - p₂.ofLp 0) * (p₁.ofLp 0 - p₃.ofLp 0)) ^ 2
  have hV : V ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hd₁₂ hd₂₃) hd₃₁)
  have hL :
      ((p₁.ofLp 0 - p₂.ofLp 0) ^ 2 + (p₁.ofLp 1 - p₂.ofLp 1) ^ 2) *
      ((p₂.ofLp 0 - p₃.ofLp 0) ^ 2 + (p₂.ofLp 1 - p₃.ofLp 1) ^ 2) *
      ((p₃.ofLp 0 - p₁.ofLp 0) ^ 2 + (p₃.ofLp 1 - p₁.ofLp 1) ^ 2) =
      ((1 + ((p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)) ^ 2) *
       (1 + ((p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0)) ^ 2) *
       (1 + ((p₁.ofLp 1 - p₃.ofLp 1) / (p₁.ofLp 0 - p₃.ofLp 0)) ^ 2)) * V := by
    dsimp only [V]
    field_simp
    ring
  have hR :
      4 * ((p₂.ofLp 0 - p₁.ofLp 0) * (p₃.ofLp 1 - p₁.ofLp 1) -
           (p₂.ofLp 1 - p₁.ofLp 1) * (p₃.ofLp 0 - p₁.ofLp 0)) ^ 2 =
      (4 * ((((p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0) -
              (p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)) /
             (p₃.ofLp 0 - p₁.ofLp 0)) ^ 2)) * V := by
    dsimp only [V]
    field_simp
    ring
  rw [hL, hR]
  exact mul_left_inj' hV

lemma c5_unit_circle_divdiff_gt_half (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hx₁₂ : p₁.ofLp 0 ≠ p₂.ofLp 0) (hx₂₃ : p₂.ofLp 0 ≠ p₃.ofLp 0) (hx₃₁ : p₃.ofLp 0 ≠ p₁.ofLp 0)
    (hs : ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ p₃ ∈ s) :
    1 < 4 * ((((p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0) -
               (p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)) /
              (p₃.ofLp 0 - p₁.ofLp 0)) ^ 2) := by
  have heq := (c5_unit_circle_graph_slope_iff p₁ p₂ p₃ hx₁₂ hx₂₃ hx₃₁).mp hs
  set s₁₂ : ℝ := (p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)
  set s₂₃ : ℝ := (p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0)
  set s₃₁ : ℝ := (p₁.ofLp 1 - p₃.ofLp 1) / (p₁.ofLp 0 - p₃.ofLp 0)
  have hpos : 0 < s₁₂ ^ 2 + s₂₃ ^ 2 := by
    by_contra hle
    have hle' : s₁₂ ^ 2 + s₂₃ ^ 2 ≤ 0 := not_lt.mp hle
    have hs₁₂ : s₁₂ = 0 := by nlinarith [sq_nonneg s₁₂, sq_nonneg s₂₃]
    have hs₂₃ : s₂₃ = 0 := by nlinarith [sq_nonneg s₁₂, sq_nonneg s₂₃]
    rw [hs₁₂, hs₂₃] at heq
    simp only [sub_self, zero_div] at heq
    nlinarith [sq_nonneg s₃₁]
  have hexpand :
      (1 + s₁₂ ^ 2) * (1 + s₂₃ ^ 2) * (1 + s₃₁ ^ 2) =
      1 + (s₁₂ ^ 2 + s₂₃ ^ 2) + s₃₁ ^ 2 +
      (s₁₂ * s₂₃) ^ 2 + (s₂₃ * s₃₁) ^ 2 + (s₃₁ * s₁₂) ^ 2 + (s₁₂ * s₂₃ * s₃₁) ^ 2 := by
    ring
  linarith [heq, hexpand, hpos, sq_nonneg s₃₁,
            sq_nonneg (s₁₂ * s₂₃), sq_nonneg (s₂₃ * s₃₁),
            sq_nonneg (s₃₁ * s₁₂), sq_nonneg (s₁₂ * s₂₃ * s₃₁)]

lemma c5_unit_circle_divdiff_gt_one_add_sum_sq_slopes (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hx₁₂ : p₁.ofLp 0 ≠ p₂.ofLp 0) (hx₂₃ : p₂.ofLp 0 ≠ p₃.ofLp 0) (hx₃₁ : p₃.ofLp 0 ≠ p₁.ofLp 0)
    (hs : ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ p₃ ∈ s) :
    1 + ((p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)) ^ 2 +
        ((p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0)) ^ 2 +
        ((p₁.ofLp 1 - p₃.ofLp 1) / (p₁.ofLp 0 - p₃.ofLp 0)) ^ 2 <
    4 * ((((p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0) -
           (p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)) /
          (p₃.ofLp 0 - p₁.ofLp 0)) ^ 2) := by
  have heq := (c5_unit_circle_graph_slope_iff p₁ p₂ p₃ hx₁₂ hx₂₃ hx₃₁).mp hs
  set s₁₂ : ℝ := (p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)
  set s₂₃ : ℝ := (p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0)
  set s₃₁ : ℝ := (p₁.ofLp 1 - p₃.ofLp 1) / (p₁.ofLp 0 - p₃.ofLp 0)
  have hpair_pos : 0 < (s₁₂ * s₂₃) ^ 2 + (s₂₃ * s₃₁) ^ 2 + (s₃₁ * s₁₂) ^ 2 := by
    by_contra hle
    have hle' : (s₁₂ * s₂₃) ^ 2 + (s₂₃ * s₃₁) ^ 2 + (s₃₁ * s₁₂) ^ 2 ≤ 0 := not_lt.mp hle
    have h12 : s₁₂ * s₂₃ = 0 := by
      nlinarith [sq_nonneg (s₁₂ * s₂₃), sq_nonneg (s₂₃ * s₃₁), sq_nonneg (s₃₁ * s₁₂)]
    have h23 : s₂₃ * s₃₁ = 0 := by
      nlinarith [sq_nonneg (s₁₂ * s₂₃), sq_nonneg (s₂₃ * s₃₁), sq_nonneg (s₃₁ * s₁₂)]
    have h31 : s₃₁ * s₁₂ = 0 := by
      nlinarith [sq_nonneg (s₁₂ * s₂₃), sq_nonneg (s₂₃ * s₃₁), sq_nonneg (s₃₁ * s₁₂)]
    have hd₁₂ : p₂.ofLp 0 - p₁.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₁₂.symm
    have hd₂₃ : p₃.ofLp 0 - p₂.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₂₃.symm
    have hd₃₁ : p₁.ofLp 0 - p₃.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₃₁.symm
    have hy : s₁₂ = 0 ∧ s₂₃ = 0 := by
      rcases mul_eq_zero.mp h12 with h1 | h2
      · rcases mul_eq_zero.mp h23 with h2' | h3
        · exact ⟨h1, h2'⟩
        · have hy12 : p₂.ofLp 1 - p₁.ofLp 1 = 0 := (div_eq_zero_iff.mp h1).resolve_right hd₁₂
          have hy31 : p₁.ofLp 1 - p₃.ofLp 1 = 0 := (div_eq_zero_iff.mp h3).resolve_right hd₃₁
          have hy23 : p₃.ofLp 1 - p₂.ofLp 1 = 0 := by linarith
          exact ⟨h1, by dsimp only [s₂₃]; rw [hy23, zero_div]⟩
      · rcases mul_eq_zero.mp h31 with h3 | h1'
        · have hy23 : p₃.ofLp 1 - p₂.ofLp 1 = 0 := (div_eq_zero_iff.mp h2).resolve_right hd₂₃
          have hy31 : p₁.ofLp 1 - p₃.ofLp 1 = 0 := (div_eq_zero_iff.mp h3).resolve_right hd₃₁
          have hy12 : p₂.ofLp 1 - p₁.ofLp 1 = 0 := by linarith
          exact ⟨by dsimp only [s₁₂]; rw [hy12, zero_div], h2⟩
        · exact ⟨h1', h2⟩
    rw [hy.1, hy.2] at heq
    simp only [sub_self, zero_div] at heq
    nlinarith [sq_nonneg s₃₁]
  have hexpand :
      (1 + s₁₂ ^ 2) * (1 + s₂₃ ^ 2) * (1 + s₃₁ ^ 2) =
      1 + s₁₂ ^ 2 + s₂₃ ^ 2 + s₃₁ ^ 2 +
      ((s₁₂ * s₂₃) ^ 2 + (s₂₃ * s₃₁) ^ 2 + (s₃₁ * s₁₂) ^ 2) + (s₁₂ * s₂₃ * s₃₁) ^ 2 := by
    ring
  linarith [heq, hexpand, hpair_pos, sq_nonneg (s₁₂ * s₂₃ * s₃₁)]

lemma c5_toy_cubic_orchard_no_unit_circle (c : ℝ) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hx₁₂ : p₁.ofLp 0 ≠ p₂.ofLp 0) (hx₂₃ : p₂.ofLp 0 ≠ p₃.ofLp 0) (hx₃₁ : p₃.ofLp 0 ≠ p₁.ofLp 0)
    (hp₁ : p₁.ofLp 1 = c * (p₁.ofLp 0) ^ 3 + (p₁.ofLp 0) ^ 2 / 2)
    (hp₂ : p₂.ofLp 1 = c * (p₂.ofLp 0) ^ 3 + (p₂.ofLp 0) ^ 2 / 2)
    (hp₃ : p₃.ofLp 1 = c * (p₃.ofLp 0) ^ 3 + (p₃.ofLp 0) ^ 2 / 2)
    (horch : c * (p₁.ofLp 0 + p₂.ofLp 0 + p₃.ofLp 0) = 0 ∨
             c * (p₁.ofLp 0 + p₂.ofLp 0 + p₃.ofLp 0) = -1) :
    ¬ ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ p₃ ∈ s := by
  intro hs
  have hgt := c5_unit_circle_divdiff_gt_half p₁ p₂ p₃ hx₁₂ hx₂₃ hx₃₁ hs
  have hd₁₂ : p₂.ofLp 0 - p₁.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₁₂.symm
  have hd₂₃ : p₃.ofLp 0 - p₂.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₂₃.symm
  have hd₁₃ : p₃.ofLp 0 - p₁.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₃₁
  have hD : ((p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0) -
             (p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)) /
            (p₃.ofLp 0 - p₁.ofLp 0) =
            c * (p₁.ofLp 0 + p₂.ofLp 0 + p₃.ofLp 0) + 1 / 2 := by
    rw [hp₁, hp₂, hp₃]
    field_simp
    ring
  rw [hD] at hgt
  rcases horch with h0 | h1
  · rw [h0] at hgt; norm_num at hgt
  · rw [h1] at hgt; norm_num at hgt

lemma c5_cubic_strip_no_unit_circle (c a m b : ℝ) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hx₁₂ : p₁.ofLp 0 ≠ p₂.ofLp 0) (hx₂₃ : p₂.ofLp 0 ≠ p₃.ofLp 0) (hx₃₁ : p₃.ofLp 0 ≠ p₁.ofLp 0)
    (hp₁ : p₁.ofLp 1 = c * (p₁.ofLp 0) ^ 3 + a * (p₁.ofLp 0) ^ 2 + m * p₁.ofLp 0 + b)
    (hp₂ : p₂.ofLp 1 = c * (p₂.ofLp 0) ^ 3 + a * (p₂.ofLp 0) ^ 2 + m * p₂.ofLp 0 + b)
    (hp₃ : p₃.ofLp 1 = c * (p₃.ofLp 0) ^ 3 + a * (p₃.ofLp 0) ^ 2 + m * p₃.ofLp 0 + b)
    (hstrip : 4 * (c * (p₁.ofLp 0 + p₂.ofLp 0 + p₃.ofLp 0) + a) ^ 2 ≤ 1) :
    ¬ ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ p₃ ∈ s := by
  intro hs
  have hgt := c5_unit_circle_divdiff_gt_half p₁ p₂ p₃ hx₁₂ hx₂₃ hx₃₁ hs
  have hd₁₂ : p₂.ofLp 0 - p₁.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₁₂.symm
  have hd₂₃ : p₃.ofLp 0 - p₂.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₂₃.symm
  have hd₁₃ : p₃.ofLp 0 - p₁.ofLp 0 ≠ 0 := sub_ne_zero.mpr hx₃₁
  have hD : ((p₃.ofLp 1 - p₂.ofLp 1) / (p₃.ofLp 0 - p₂.ofLp 0) -
             (p₂.ofLp 1 - p₁.ofLp 1) / (p₂.ofLp 0 - p₁.ofLp 0)) /
            (p₃.ofLp 0 - p₁.ofLp 0) =
            c * (p₁.ofLp 0 + p₂.ofLp 0 + p₃.ofLp 0) + a := by
    rw [hp₁, hp₂, hp₃]
    field_simp
    ring
  rw [hD] at hgt
  linarith

lemma c5_two_parallel_lines_quartic_iff (a₁ a₂ b h : ℝ) (ha : a₁ ≠ a₂) (hh : h ≠ 0)
    (p₁ p₂ q : EuclideanSpace ℝ (Fin 2))
    (hp₁ : p₁.ofLp 0 = a₁ ∧ p₁.ofLp 1 = 0)
    (hp₂ : p₂.ofLp 0 = a₂ ∧ p₂.ofLp 1 = 0)
    (hq : q.ofLp 0 = b ∧ q.ofLp 1 = h) :
    (∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ q ∈ s) ↔
      ((a₁ - b) ^ 2 + h ^ 2) * ((a₂ - b) ^ 2 + h ^ 2) = 4 * h ^ 2 := by
  have hp₁₂ : p₁ ≠ p₂ := fun heq => ha (by rw [← hp₁.1, ← hp₂.1, heq])
  have hp₂q : p₂ ≠ q := fun heq => hh (by rw [← hq.2, ← heq, hp₂.2])
  have hqp₁ : q ≠ p₁ := fun heq => hh (by rw [← hq.2, heq, hp₁.2])
  rw [c3_unit_circle_triple_iff_det_sq p₁ p₂ q hp₁₂ hp₂q hqp₁,
      c5_euclid2_dist_sq p₁ p₂, c5_euclid2_dist_sq p₂ q, c5_euclid2_dist_sq q p₁,
      hp₁.1, hp₁.2, hp₂.1, hp₂.2, hq.1, hq.2]
  have hne : (a₁ - a₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr ha)
  have hL :
      ((a₁ - a₂) ^ 2 + (0 - 0) ^ 2) * ((a₂ - b) ^ 2 + (0 - h) ^ 2) * ((b - a₁) ^ 2 + (h - 0) ^ 2) =
      (a₁ - a₂) ^ 2 * (((a₁ - b) ^ 2 + h ^ 2) * ((a₂ - b) ^ 2 + h ^ 2)) := by
    ring
  have hR :
      4 * ((a₂ - a₁) * (h - 0) - (0 - 0) * (b - a₁)) ^ 2 =
      (a₁ - a₂) ^ 2 * (4 * h ^ 2) := by
    ring
  rw [hL, hR]
  exact mul_right_inj' hne

lemma c5_two_parallel_lines_no_unit_circle_of_h_gt_two (a₁ a₂ b h : ℝ)
    (ha : a₁ ≠ a₂) (hh : 4 < h ^ 2)
    (p₁ p₂ q : EuclideanSpace ℝ (Fin 2))
    (hp₁ : p₁.ofLp 0 = a₁ ∧ p₁.ofLp 1 = 0)
    (hp₂ : p₂.ofLp 0 = a₂ ∧ p₂.ofLp 1 = 0)
    (hq : q.ofLp 0 = b ∧ q.ofLp 1 = h) :
    ¬ ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ q ∈ s := by
  intro hs
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0] at hh; norm_num at hh
  have heq := (c5_two_parallel_lines_quartic_iff a₁ a₂ b h ha hh0 p₁ p₂ q hp₁ hp₂ hq).mp hs
  have h1 : h ^ 2 ≤ (a₁ - b) ^ 2 + h ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  have h2 : h ^ 2 ≤ (a₂ - b) ^ 2 + h ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  have hprod : h ^ 2 * h ^ 2 ≤ ((a₁ - b) ^ 2 + h ^ 2) * ((a₂ - b) ^ 2 + h ^ 2) :=
    mul_le_mul h1 h2 (sq_nonneg h) (by linarith [sq_nonneg h])
  have hgt : 4 * h ^ 2 < h ^ 2 * h ^ 2 := by nlinarith [hh]
  linarith

lemma c5_two_parallel_lines_translate_inter_factor (a₁ a₂ b₁ b₂ h : ℝ) (hb : b₁ ≠ b₂)
    (h₁ : ((a₁ - b₁) ^ 2 + h ^ 2) * ((a₂ - b₁) ^ 2 + h ^ 2) = 4 * h ^ 2)
    (h₂ : ((a₁ - b₂) ^ 2 + h ^ 2) * ((a₂ - b₂) ^ 2 + h ^ 2) = 4 * h ^ 2) :
    let s := a₁ - (b₁ + b₂) / 2
    let t := a₂ - (b₁ + b₂) / 2
    let d := (b₂ - b₁) / 2
    (s + t) * (s * t + d ^ 2 + h ^ 2) = 0 := by
  intro s t d
  have hd : 4 * d ≠ 0 := by
    dsimp only [d]
    intro hzero
    apply hb.symm
    linarith
  have hmul : 4 * d * ((s + t) * (s * t + d ^ 2 + h ^ 2)) = 0 := by
    dsimp only [s, t, d]
    linear_combination h₁ - h₂
  exact (mul_eq_zero.mp hmul).resolve_left hd

lemma c5_two_parallel_lines_case1_sq (a₁ a₂ b₁ b₂ h : ℝ)
    (h₁ : ((a₁ - b₁) ^ 2 + h ^ 2) * ((a₂ - b₁) ^ 2 + h ^ 2) = 4 * h ^ 2)
    (hsym : (a₁ - (b₁ + b₂) / 2) + (a₂ - (b₁ + b₂) / 2) = 0) :
    let s := a₁ - (b₁ + b₂) / 2
    let d := (b₂ - b₁) / 2
    (s ^ 2 - d ^ 2 + h ^ 2) ^ 2 = 4 * h ^ 2 * (1 - d ^ 2) := by
  intro s d
  have ha₂ : a₂ = b₁ + b₂ - a₁ := by linarith
  subst ha₂
  dsimp only [s, d]
  linear_combination h₁

lemma c5_two_parallel_lines_case2_sum_diff_sq (a₁ a₂ b₁ b₂ h : ℝ)
    (h₁ : ((a₁ - b₁) ^ 2 + h ^ 2) * ((a₂ - b₁) ^ 2 + h ^ 2) = 4 * h ^ 2)
    (hprod : (a₁ - (b₁ + b₂) / 2) * (a₂ - (b₁ + b₂) / 2) + ((b₂ - b₁) / 2) ^ 2 + h ^ 2 = 0) :
    let s := a₁ - (b₁ + b₂) / 2
    let t := a₂ - (b₁ + b₂) / 2
    let d := (b₂ - b₁) / 2
    (d ^ 2 + h ^ 2) * (t - s) ^ 2 = 4 * (d ^ 2 * (d ^ 2 + h ^ 2) + h ^ 2) ∧
    (d ^ 2 + h ^ 2) * (s + t) ^ 2 = 4 * h ^ 2 * (1 - d ^ 2 - h ^ 2) := by
  intro s t d
  have hs : a₁ - b₁ = s + d := by dsimp only [s, d]; ring
  have ht : a₂ - b₁ = t + d := by dsimp only [t, d]; ring
  have h1' : ((s + d) ^ 2 + h ^ 2) * ((t + d) ^ 2 + h ^ 2) = 4 * h ^ 2 := by
    rw [← hs, ← ht]; exact h₁
  have hp : s * t + d ^ 2 + h ^ 2 = 0 := hprod
  have hf1 : (s + d) ^ 2 + h ^ 2 = s * (s - t + 2 * d) := by linear_combination hp
  have hf2 : (t + d) ^ 2 + h ^ 2 = t * (t - s + 2 * d) := by linear_combination hp
  rw [hf1, hf2] at h1'
  have hprod_eq : (s * t) * (4 * d ^ 2 - (t - s) ^ 2) = 4 * h ^ 2 := by
    linear_combination h1'
  have hst : s * t = -(d ^ 2 + h ^ 2) := by linarith [hp]
  rw [hst] at hprod_eq
  constructor
  · linarith
  · have hsq : (s + t) ^ 2 = (t - s) ^ 2 + 4 * (s * t) := by ring
    rw [hst] at hsq
    nlinarith [hprod_eq, hsq]

lemma c5_two_parallel_lines_no_shared_pair_of_far (a₁ a₂ b₁ b₂ h : ℝ) (hh : h ≠ 0)
    (hfar : 4 < (b₂ - b₁) ^ 2)
    (h₁ : ((a₁ - b₁) ^ 2 + h ^ 2) * ((a₂ - b₁) ^ 2 + h ^ 2) = 4 * h ^ 2)
    (h₂ : ((a₁ - b₂) ^ 2 + h ^ 2) * ((a₂ - b₂) ^ 2 + h ^ 2) = 4 * h ^ 2) :
    False := by
  have hb : b₁ ≠ b₂ := by
    intro heq
    rw [heq] at hfar
    norm_num at hfar
  have hfac := c5_two_parallel_lines_translate_inter_factor a₁ a₂ b₁ b₂ h hb h₁ h₂
  have hd_gt : 1 < ((b₂ - b₁) / 2) ^ 2 := by nlinarith
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rcases mul_eq_zero.mp hfac with hsym | hprod
  · have hc1 := c5_two_parallel_lines_case1_sq a₁ a₂ b₁ b₂ h h₁ hsym
    have hsq : 0 ≤ ((a₁ - (b₁ + b₂) / 2) ^ 2 - ((b₂ - b₁) / 2) ^ 2 + h ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  · have hc2 := (c5_two_parallel_lines_case2_sum_diff_sq a₁ a₂ b₁ b₂ h h₁ hprod).2
    have hpos_lhs : 0 ≤ (((b₂ - b₁) / 2) ^ 2 + h ^ 2) *
        ((a₁ - (b₁ + b₂) / 2) + (a₂ - (b₁ + b₂) / 2)) ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    nlinarith

lemma c5_two_parallel_lines_no_shared_triple_of_far_geom (h : ℝ) (hh : h ≠ 0)
    (p₁ p₂ q₁ q₂ : EuclideanSpace ℝ (Fin 2))
    (hp₁ : p₁.ofLp 1 = 0) (hp₂ : p₂.ofLp 1 = 0) (hp₁₂ : p₁.ofLp 0 ≠ p₂.ofLp 0)
    (hq₁ : q₁.ofLp 1 = h) (hq₂ : q₂.ofLp 1 = h)
    (hfar : 4 < (q₂.ofLp 0 - q₁.ofLp 0) ^ 2)
    (hs₁ : ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ q₁ ∈ s)
    (hs₂ : ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        s.radius = 1 ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ q₂ ∈ s) :
    False := by
  have heq₁ := (c5_two_parallel_lines_quartic_iff (p₁.ofLp 0) (p₂.ofLp 0) (q₁.ofLp 0) h
      hp₁₂ hh p₁ p₂ q₁ ⟨rfl, hp₁⟩ ⟨rfl, hp₂⟩ ⟨rfl, hq₁⟩).mp hs₁
  have heq₂ := (c5_two_parallel_lines_quartic_iff (p₁.ofLp 0) (p₂.ofLp 0) (q₂.ofLp 0) h
      hp₁₂ hh p₁ p₂ q₂ ⟨rfl, hp₁⟩ ⟨rfl, hp₂⟩ ⟨rfl, hq₂⟩).mp hs₂
  exact c5_two_parallel_lines_no_shared_pair_of_far
    (p₁.ofLp 0) (p₂.ofLp 0) (q₁.ofLp 0) (q₂.ofLp 0) h hh hfar heq₁ heq₂

lemma c5_two_parallel_lines_case1_finset_card_le_two (b₁ b₂ h : ℝ)
    (S : Finset (ℝ × ℝ))
    (hS : ∀ p ∈ S, p.1 < p.2 ∧
      ((p.1 - b₁) ^ 2 + h ^ 2) * ((p.2 - b₁) ^ 2 + h ^ 2) = 4 * h ^ 2 ∧
      (p.1 - (b₁ + b₂) / 2) + (p.2 - (b₁ + b₂) / 2) = 0) :
    S.card ≤ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp only [Finset.card_empty, Nat.zero_le]
  · let f : ℝ × ℝ → ℝ := fun p =>
      (p.1 - (b₁ + b₂) / 2) ^ 2 - ((b₂ - b₁) / 2) ^ 2 + h ^ 2
    have hinj : Set.InjOn f (S : Set (ℝ × ℝ)) := by
      intro p hp q hq hfg
      have hp' := hS p hp
      have hq' := hS q hq
      have hsq : (p.1 - (b₁ + b₂) / 2) ^ 2 = (q.1 - (b₁ + b₂) / 2) ^ 2 := by
        dsimp only [f] at hfg; linarith
      have hp1 : p.1 - (b₁ + b₂) / 2 < 0 := by linarith
      have hq1 : q.1 - (b₁ + b₂) / 2 < 0 := by linarith
      have h1 : p.1 = q.1 := by nlinarith
      have h2 : p.2 = q.2 := by linarith
      exact Prod.ext h1 h2
    have hsub : S.image f ⊆ {f p₀, -f p₀} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hp_sq := c5_two_parallel_lines_case1_sq p.1 p.2 b₁ b₂ h (hS p hp).2.1 (hS p hp).2.2
      have hp0_sq := c5_two_parallel_lines_case1_sq p₀.1 p₀.2 b₁ b₂ h (hS p₀ hp₀).2.1 (hS p₀ hp₀).2.2
      have hfeq : (f p) ^ 2 = (f p₀) ^ 2 := by
        dsimp only [f]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfeq with hpos | hneg
      · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl hpos
      · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr hneg
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({f p₀, -f p₀} : Finset ℝ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

lemma c5_two_parallel_lines_case2_finset_card_le_two (b₁ b₂ h : ℝ) (hb : b₁ ≠ b₂)
    (S : Finset (ℝ × ℝ))
    (hS : ∀ p ∈ S, p.1 < p.2 ∧
      ((p.1 - b₁) ^ 2 + h ^ 2) * ((p.2 - b₁) ^ 2 + h ^ 2) = 4 * h ^ 2 ∧
      (p.1 - (b₁ + b₂) / 2) * (p.2 - (b₁ + b₂) / 2) + ((b₂ - b₁) / 2) ^ 2 + h ^ 2 = 0) :
    S.card ≤ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp only [Finset.card_empty, Nat.zero_le]
  · have hdh : 0 < ((b₂ - b₁) / 2) ^ 2 + h ^ 2 := by
      have hd : (b₂ - b₁) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb.symm) two_ne_zero
      nlinarith [sq_pos_of_ne_zero hd, sq_nonneg h]
    let g : ℝ × ℝ → ℝ := fun p => (p.1 - (b₁ + b₂) / 2) + (p.2 - (b₁ + b₂) / 2)
    have hinj : Set.InjOn g (S : Set (ℝ × ℝ)) := by
      intro p hp q hq hfg
      have hp' := hS p hp
      have hq' := hS q hq
      have hdp := (c5_two_parallel_lines_case2_sum_diff_sq p.1 p.2 b₁ b₂ h hp'.2.1 hp'.2.2).1
      have hdq := (c5_two_parallel_lines_case2_sum_diff_sq q.1 q.2 b₁ b₂ h hq'.2.1 hq'.2.2).1
      have hdiff_sq : (p.2 - p.1) ^ 2 = (q.2 - q.1) ^ 2 := by
        have h1 : (((b₂ - b₁) / 2) ^ 2 + h ^ 2) * (p.2 - p.1) ^ 2 =
                  (((b₂ - b₁) / 2) ^ 2 + h ^ 2) * (q.2 - q.1) ^ 2 := by
          have : p.2 - p.1 = (p.2 - (b₁ + b₂) / 2) - (p.1 - (b₁ + b₂) / 2) := by ring
          have : q.2 - q.1 = (q.2 - (b₁ + b₂) / 2) - (q.1 - (b₁ + b₂) / 2) := by ring
          linarith
        exact mul_left_cancel₀ (ne_of_gt hdh) h1
      have hdiff : p.2 - p.1 = q.2 - q.1 := by nlinarith [hp'.1, hq'.1]
      have hsum : p.1 + p.2 = q.1 + q.2 := by dsimp only [g] at hfg; linarith
      exact Prod.ext (by linarith) (by linarith)
    have hsub : S.image g ⊆ {g p₀, -g p₀} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hsp := (c5_two_parallel_lines_case2_sum_diff_sq p.1 p.2 b₁ b₂ h (hS p hp).2.1 (hS p hp).2.2).2
      have hsp0 := (c5_two_parallel_lines_case2_sum_diff_sq p₀.1 p₀.2 b₁ b₂ h (hS p₀ hp₀).2.1 (hS p₀ hp₀).2.2).2
      have hgeq : (g p) ^ 2 = (g p₀) ^ 2 := by
        have hmul : (((b₂ - b₁) / 2) ^ 2 + h ^ 2) * (g p) ^ 2 =
                    (((b₂ - b₁) / 2) ^ 2 + h ^ 2) * (g p₀) ^ 2 := by
          dsimp only [g]; linarith
        exact mul_left_cancel₀ (ne_of_gt hdh) hmul
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hgeq with hpos | hneg
      · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl hpos
      · simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr hneg
    calc S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({g p₀, -g p₀} : Finset ℝ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

lemma c5_two_parallel_lines_shared_ordered_pairs_card_le_four (b₁ b₂ h : ℝ) (hb : b₁ ≠ b₂)
    (S : Finset (ℝ × ℝ))
    (hS : ∀ p ∈ S, p.1 < p.2 ∧
      ((p.1 - b₁) ^ 2 + h ^ 2) * ((p.2 - b₁) ^ 2 + h ^ 2) = 4 * h ^ 2 ∧
      ((p.1 - b₂) ^ 2 + h ^ 2) * ((p.2 - b₂) ^ 2 + h ^ 2) = 4 * h ^ 2) :
    S.card ≤ 4 := by
  classical
  let S₁ := S.filter (fun p => (p.1 - (b₁ + b₂) / 2) + (p.2 - (b₁ + b₂) / 2) = 0)
  let S₂ := S.filter (fun p => (p.1 - (b₁ + b₂) / 2) * (p.2 - (b₁ + b₂) / 2) + ((b₂ - b₁) / 2) ^ 2 + h ^ 2 = 0)
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro p hp
    have hp' := hS p hp
    have hfac := c5_two_parallel_lines_translate_inter_factor p.1 p.2 b₁ b₂ h hb hp'.2.1 hp'.2.2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Finset.mem_union_left S₂ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    · exact Finset.mem_union_right S₁ (Finset.mem_filter.mpr ⟨hp, h2⟩)
  have hcard1 : S₁.card ≤ 2 :=
    c5_two_parallel_lines_case1_finset_card_le_two b₁ b₂ h S₁ fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpS, h1⟩
      exact ⟨(hS p hpS).1, (hS p hpS).2.1, h1⟩
  have hcard2 : S₂.card ≤ 2 :=
    c5_two_parallel_lines_case2_finset_card_le_two b₁ b₂ h hb S₂ fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpS, h2⟩
      exact ⟨(hS p hpS).1, (hS p hpS).2.1, h2⟩
  calc S.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ 4 := by omega

lemma c5_two_parallel_lines_shared_ordered_pairs_card_le_one_of_h_ge_one (b₁ b₂ h : ℝ)
    (hb : b₁ ≠ b₂) (hh : 1 ≤ h ^ 2)
    (S : Finset (ℝ × ℝ))
    (hS : ∀ p ∈ S, p.1 < p.2 ∧
      ((p.1 - b₁) ^ 2 + h ^ 2) * ((p.2 - b₁) ^ 2 + h ^ 2) = 4 * h ^ 2 ∧
      ((p.1 - b₂) ^ 2 + h ^ 2) * ((p.2 - b₂) ^ 2 + h ^ 2) = 4 * h ^ 2) :
    S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  have hp' := hS p hp
  have hq' := hS q hq
  set m : ℝ := (b₁ + b₂) / 2
  set d : ℝ := (b₂ - b₁) / 2
  have hd_pos : 0 < d ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hb.symm) two_ne_zero)
  have h4h2_pos : 0 < 4 * h ^ 2 := by linarith
  have hcase : ∀ r ∈ S, (r.1 - m) + (r.2 - m) = 0 := by
    intro r hr
    have hr' := hS r hr
    have hfac := c5_two_parallel_lines_translate_inter_factor r.1 r.2 b₁ b₂ h hb hr'.2.1 hr'.2.2
    rcases mul_eq_zero.mp hfac with hsym | hprod
    · exact hsym
    · have hc2 := (c5_two_parallel_lines_case2_sum_diff_sq r.1 r.2 b₁ b₂ h hr'.2.1 hprod).2
      change (d ^ 2 + h ^ 2) * ((r.1 - m) + (r.2 - m)) ^ 2 = 4 * h ^ 2 * (1 - d ^ 2 - h ^ 2) at hc2
      have hlhs : 0 ≤ (d ^ 2 + h ^ 2) * ((r.1 - m) + (r.2 - m)) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hrhs : 4 * h ^ 2 * (1 - d ^ 2 - h ^ 2) < 0 :=
        mul_neg_of_pos_of_neg h4h2_pos (by linarith)
      linarith
  have hpsym := hcase p hp
  have hqsym := hcase q hq
  have hp_sq := c5_two_parallel_lines_case1_sq p.1 p.2 b₁ b₂ h hp'.2.1 hpsym
  have hq_sq := c5_two_parallel_lines_case1_sq q.1 q.2 b₁ b₂ h hq'.2.1 hqsym
  change ((p.1 - m) ^ 2 - d ^ 2 + h ^ 2) ^ 2 = 4 * h ^ 2 * (1 - d ^ 2) at hp_sq
  change ((q.1 - m) ^ 2 - d ^ 2 + h ^ 2) ^ 2 = 4 * h ^ 2 * (1 - d ^ 2) at hq_sq
  have hd_le_one : d ^ 2 ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hrhs : 4 * h ^ 2 * (1 - d ^ 2) < 0 :=
      mul_neg_of_pos_of_neg h4h2_pos (by linarith)
    have hlhs : 0 ≤ ((p.1 - m) ^ 2 - d ^ 2 + h ^ 2) ^ 2 := sq_nonneg _
    linarith
  have hp1_neg : p.1 - m < 0 := by linarith [hp'.1, hpsym]
  have hq1_neg : q.1 - m < 0 := by linarith [hq'.1, hqsym]
  have hp_nn : 0 ≤ (p.1 - m) ^ 2 - d ^ 2 + h ^ 2 := by
    have : 0 ≤ (p.1 - m) ^ 2 := sq_nonneg _
    linarith
  have hq_nn : 0 ≤ (q.1 - m) ^ 2 - d ^ 2 + h ^ 2 := by
    have : 0 ≤ (q.1 - m) ^ 2 := sq_nonneg _
    linarith
  have hrad_sq :
      ((p.1 - m) ^ 2 - d ^ 2 + h ^ 2) ^ 2 = ((q.1 - m) ^ 2 - d ^ 2 + h ^ 2) ^ 2 :=
    hp_sq.trans hq_sq.symm
  have hrad_eq : (p.1 - m) ^ 2 - d ^ 2 + h ^ 2 = (q.1 - m) ^ 2 - d ^ 2 + h ^ 2 :=
    (sq_eq_sq₀ hp_nn hq_nn).mp hrad_sq
  have hneg_sq : (-(p.1 - m)) ^ 2 = (-(q.1 - m)) ^ 2 := by
    have hsp : (p.1 - m) ^ 2 = (q.1 - m) ^ 2 := by linarith
    calc (-(p.1 - m)) ^ 2 = (p.1 - m) ^ 2 := neg_sq _
      _ = (q.1 - m) ^ 2 := hsp
      _ = (-(q.1 - m)) ^ 2 := (neg_sq _).symm
  have hneg_eq : -(p.1 - m) = -(q.1 - m) :=
    (sq_eq_sq₀ (by linarith) (by linarith)).mp hneg_sq
  have h1 : p.1 = q.1 := by linarith
  have h2 : p.2 = q.2 := by linarith [hpsym, hqsym, h1]
  exact Prod.ext h1 h2

lemma c5_two_parallel_lines_shared_ordered_pairs_geom_card_le_four (h : ℝ) (hh : h ≠ 0)
    (q₁ q₂ : EuclideanSpace ℝ (Fin 2))
    (hq₁ : q₁.ofLp 1 = h) (hq₂ : q₂.ofLp 1 = h) (hq₁₂ : q₁.ofLp 0 ≠ q₂.ofLp 0)
    (S : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ p ∈ S, p.1.ofLp 1 = 0 ∧ p.2.ofLp 1 = 0 ∧ p.1.ofLp 0 < p.2.ofLp 0 ∧
      (∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
          s.radius = 1 ∧ p.1 ∈ s ∧ p.2 ∈ s ∧ q₁ ∈ s) ∧
      (∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
          s.radius = 1 ∧ p.1 ∈ s ∧ p.2 ∈ s ∧ q₂ ∈ s)) :
    S.card ≤ 4 := by
  classical
  let proj : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    fun p => (p.1.ofLp 0, p.2.ofLp 0)
  have hinj : Set.InjOn proj (S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := by
    intro p hp r hr hpr
    have hp' := hS p hp
    have hr' := hS r hr
    have h1x : p.1.ofLp 0 = r.1.ofLp 0 := congrArg Prod.fst hpr
    have h2x : p.2.ofLp 0 = r.2.ofLp 0 := congrArg Prod.snd hpr
    have h1 : p.1 = r.1 := by
      ext i
      fin_cases i
      · exact h1x
      · change p.1.ofLp 1 = r.1.ofLp 1
        rw [hp'.1, hr'.1]
    have h2 : p.2 = r.2 := by
      ext i
      fin_cases i
      · exact h2x
      · change p.2.ofLp 1 = r.2.ofLp 1
        rw [hp'.2.1, hr'.2.1]
    exact Prod.ext h1 h2
  have himg : ∀ x ∈ S.image proj, x.1 < x.2 ∧
      ((x.1 - q₁.ofLp 0) ^ 2 + h ^ 2) * ((x.2 - q₁.ofLp 0) ^ 2 + h ^ 2) = 4 * h ^ 2 ∧
      ((x.1 - q₂.ofLp 0) ^ 2 + h ^ 2) * ((x.2 - q₂.ofLp 0) ^ 2 + h ^ 2) = 4 * h ^ 2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hp' := hS p hp
    have hne : p.1.ofLp 0 ≠ p.2.ofLp 0 := ne_of_lt hp'.2.2.1
    have heq₁ := (c5_two_parallel_lines_quartic_iff (p.1.ofLp 0) (p.2.ofLp 0) (q₁.ofLp 0) h
        hne hh p.1 p.2 q₁ ⟨rfl, hp'.1⟩ ⟨rfl, hp'.2.1⟩ ⟨rfl, hq₁⟩).mp hp'.2.2.2.1
    have heq₂ := (c5_two_parallel_lines_quartic_iff (p.1.ofLp 0) (p.2.ofLp 0) (q₂.ofLp 0) h
        hne hh p.1 p.2 q₂ ⟨rfl, hp'.1⟩ ⟨rfl, hp'.2.1⟩ ⟨rfl, hq₂⟩).mp hp'.2.2.2.2
    exact ⟨hp'.2.2.1, heq₁, heq₂⟩
  calc S.card = (S.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ 4 := c5_two_parallel_lines_shared_ordered_pairs_card_le_four
        (q₁.ofLp 0) (q₂.ofLp 0) h hq₁₂ (S.image proj) himg

lemma c5_two_parallel_lines_shared_ordered_pairs_geom_card_le_one_of_h_ge_one (h : ℝ)
    (hh : 1 ≤ h ^ 2)
    (q₁ q₂ : EuclideanSpace ℝ (Fin 2))
    (hq₁ : q₁.ofLp 1 = h) (hq₂ : q₂.ofLp 1 = h) (hq₁₂ : q₁.ofLp 0 ≠ q₂.ofLp 0)
    (S : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ p ∈ S, p.1.ofLp 1 = 0 ∧ p.2.ofLp 1 = 0 ∧ p.1.ofLp 0 < p.2.ofLp 0 ∧
      (∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
          s.radius = 1 ∧ p.1 ∈ s ∧ p.2 ∈ s ∧ q₁ ∈ s) ∧
      (∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
          s.radius = 1 ∧ p.1 ∈ s ∧ p.2 ∈ s ∧ q₂ ∈ s)) :
    S.card ≤ 1 := by
  classical
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0] at hh; norm_num at hh
  let proj : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    fun p => (p.1.ofLp 0, p.2.ofLp 0)
  have hinj : Set.InjOn proj (S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := by
    intro p hp r hr hpr
    have hp' := hS p hp
    have hr' := hS r hr
    have h1x : p.1.ofLp 0 = r.1.ofLp 0 := congrArg Prod.fst hpr
    have h2x : p.2.ofLp 0 = r.2.ofLp 0 := congrArg Prod.snd hpr
    have h1 : p.1 = r.1 := by
      ext i
      fin_cases i
      · exact h1x
      · change p.1.ofLp 1 = r.1.ofLp 1
        rw [hp'.1, hr'.1]
    have h2 : p.2 = r.2 := by
      ext i
      fin_cases i
      · exact h2x
      · change p.2.ofLp 1 = r.2.ofLp 1
        rw [hp'.2.1, hr'.2.1]
    exact Prod.ext h1 h2
  have himg : ∀ x ∈ S.image proj, x.1 < x.2 ∧
      ((x.1 - q₁.ofLp 0) ^ 2 + h ^ 2) * ((x.2 - q₁.ofLp 0) ^ 2 + h ^ 2) = 4 * h ^ 2 ∧
      ((x.1 - q₂.ofLp 0) ^ 2 + h ^ 2) * ((x.2 - q₂.ofLp 0) ^ 2 + h ^ 2) = 4 * h ^ 2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hp' := hS p hp
    have hne : p.1.ofLp 0 ≠ p.2.ofLp 0 := ne_of_lt hp'.2.2.1
    have heq₁ := (c5_two_parallel_lines_quartic_iff (p.1.ofLp 0) (p.2.ofLp 0) (q₁.ofLp 0) h
        hne hh0 p.1 p.2 q₁ ⟨rfl, hp'.1⟩ ⟨rfl, hp'.2.1⟩ ⟨rfl, hq₁⟩).mp hp'.2.2.2.1
    have heq₂ := (c5_two_parallel_lines_quartic_iff (p.1.ofLp 0) (p.2.ofLp 0) (q₂.ofLp 0) h
        hne hh0 p.1 p.2 q₂ ⟨rfl, hp'.1⟩ ⟨rfl, hp'.2.1⟩ ⟨rfl, hq₂⟩).mp hp'.2.2.2.2
    exact ⟨hp'.2.2.1, heq₁, heq₂⟩
  calc S.card = (S.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ 1 := c5_two_parallel_lines_shared_ordered_pairs_card_le_one_of_h_ge_one
        (q₁.ofLp 0) (q₂.ofLp 0) h hq₁₂ hh (S.image proj) himg
