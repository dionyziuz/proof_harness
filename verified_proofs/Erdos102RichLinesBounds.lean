import Mathlib

/-!
# Erdős Problem #102 — 4-Rich Planar Lines, Sharp `c ≥ 1/12` Closure & Dual Sweep-Line Framework

Standalone Mathlib-only formalization of **92 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #102**:

> Let $c > 0$ and let $h_c(n)$ be the minimum of $\max_L |P \cap L|$ over all $n$-point sets
> $P \subset \mathbb{R}^2$ determining at least $c n^2$ lines containing $\ge 4$ points of $P$.
> Is it true that $h_c(n) \to \infty$ as $n \to \infty$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Planar Line Incidence & Pair-Counting Bounds** (`c1_line_eq_of_two_mem`,
   `c2_richLineCount_eq_card_toFinset`, sharp `12 * richLineCount P ≤ n(n-1)`).
2. **Sharp `c ≥ 1/12` Vacuity Closure** (`c2_h_eq_top_of_one_twelfth`): closes Erdős #102
   unconditionally for all $c \ge 1/12$.
3. **Dual Sweep-Line Arrangement & Slope-Envelope Framework** (`c3_*`, `c4_*`,
   `c5_three_le_of_nonconcurrent`, `c5_card_inner_pair_ge_of_wraparound`).
-/

namespace EuclideanGeometry

/-- A line is a 1-dimensional affine subspace. -/
def IsLine {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (L : AffineSubspace ℝ P) : Prop :=
  Module.finrank ℝ L.direction = 1

end EuclideanGeometry

namespace Erdos102

open EuclideanGeometry Filter

open scoped Classical in
noncomputable def pointsOn (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (P.filter (· ∈ L)).card

noncomputable def richLineCount (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) | IsLine L ∧ 3 < pointsOn P L}.ncard

def Admissible (c : ℝ) (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  P.card = n ∧ c * (n : ℝ) ^ 2 ≤ richLineCount P

noncomputable def maxCollinear (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  sSup {k : ℕ | ∃ L, IsLine L ∧ pointsOn P L = k}

noncomputable def h (c : ℝ) (n : ℕ) : ℕ∞ :=
  ⨅ (P : Finset (EuclideanSpace ℝ (Fin 2))) (_ : Admissible c n P), (maxCollinear P : ℕ∞)

end Erdos102

set_option linter.unusedVariables false


lemma c1_isLine_affineSpan_pair {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    EuclideanGeometry.IsLine (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  unfold EuclideanGeometry.IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hpq)

lemma c1_affineSpan_pair_eq_of_mem {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hL : EuclideanGeometry.IsLine L)
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) = L := by
  have hle : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ≤ L := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  have hdir_le : (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction ≤ L.direction :=
    AffineSubspace.direction_le hle
  have hrank : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 :=
    c1_isLine_affineSpan_pair hpq
  have hdir_eq : (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hrank.trans hL.symm)
  have hp_span : p ∈ affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_affineSpan ℝ _ (by simp)
  ext x
  constructor
  · exact fun hx => hle hx
  · intro hx
    have hv : x -ᵥ p ∈ L.direction := AffineSubspace.vsub_mem_direction hx hp
    rw [← hdir_eq] at hv
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hp_span

lemma c1_line_eq_of_two_mem {L₁ L₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hL₁ : EuclideanGeometry.IsLine L₁)
    (hL₂ : EuclideanGeometry.IsLine L₂) (hp₁ : p ∈ L₁) (hq₁ : q ∈ L₁)
    (hp₂ : p ∈ L₂) (hq₂ : q ∈ L₂) (hpq : p ≠ q) : L₁ = L₂ := by
  rw [← c1_affineSpan_pair_eq_of_mem hL₁ hp₁ hq₁ hpq,
      ← c1_affineSpan_pair_eq_of_mem hL₂ hp₂ hq₂ hpq]

lemma c1_exists_line_through (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), EuclideanGeometry.IsLine L ∧ p ∈ L := by
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 1 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp at h0
  refine ⟨affineSpan ℝ {p, p + EuclideanSpace.single 0 1}, ?_, subset_affineSpan ℝ _ (by simp)⟩
  apply c1_isLine_affineSpan_pair
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by
    simpa using congr_arg (fun x => x - p) h
  exact hne h0

lemma c1_isLine_nonempty {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : EuclideanGeometry.IsLine L) : (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hbot : L = ⊥ := (AffineSubspace.coe_eq_bot_iff L).mp h
  rw [hbot] at hL
  unfold EuclideanGeometry.IsLine at hL
  rw [AffineSubspace.direction_bot] at hL
  exact absurd hL (by simp)

lemma c1_pointsOn_le_card (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    Erdos102.pointsOn P L ≤ P.card := by
  classical
  unfold Erdos102.pointsOn
  exact Finset.card_filter_le P (fun x => x ∈ L)

lemma c1_pointsOn_eq_card_filter (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) [DecidablePred (· ∈ L)] :
    Erdos102.pointsOn P L = (P.filter (fun x => x ∈ L)).card := by
  unfold Erdos102.pointsOn
  congr 1
  ext x
  simp

lemma c2_exists_two_mem_of_two_le_pointsOn
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : 2 ≤ Erdos102.pointsOn P L) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p ∈ L ∧ q ∈ L := by
  classical
  unfold Erdos102.pointsOn at h
  have hlt : 1 < (P.filter (fun x => x ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_filter] at hp hq
  exact ⟨p, hp.1, q, hq.1, hpq, hp.2, hq.2⟩

lemma c2_twoRichLines_finite (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ({L | EuclideanGeometry.IsLine L ∧ 2 ≤ Erdos102.pointsOn P L} :
      Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).Finite := by
  have hsub :
      ({L | EuclideanGeometry.IsLine L ∧ 2 ≤ Erdos102.pointsOn P L} :
        Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) ⊆
      (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2)))) ''
      ((P ×ˢ P : Finset _) : Set _) := by
    intro L ⟨hL, h2⟩
    obtain ⟨p, hp, q, hq, hpq, hpL, hqL⟩ := c2_exists_two_mem_of_two_le_pointsOn h2
    refine ⟨(p, q), ?_, c1_affineSpan_pair_eq_of_mem hL hpL hqL hpq⟩
    simp [hp, hq]
  exact ((P ×ˢ P).finite_toSet.image _).subset hsub

lemma c2_kRichLines_finite (P : Finset (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 ≤ k) :
    ({L | EuclideanGeometry.IsLine L ∧ k ≤ Erdos102.pointsOn P L} :
      Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).Finite := by
  refine (c2_twoRichLines_finite P).subset ?_
  intro L ⟨hL, hpts⟩
  exact ⟨hL, le_trans hk hpts⟩

lemma c2_richLines_finite (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ({L | EuclideanGeometry.IsLine L ∧ 3 < Erdos102.pointsOn P L} :
      Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).Finite := by
  refine (c2_twoRichLines_finite P).subset ?_
  intro L ⟨hL, hpts⟩
  exact ⟨hL, by omega⟩

lemma c2_affineSpan_mem_twoRich {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hpq : pq ∈ P.offDiag) :
    affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2))) ∈
      (c2_twoRichLines_finite P).toFinset := by
  classical
  rw [Set.Finite.mem_toFinset]
  rw [Finset.mem_offDiag] at hpq
  refine ⟨c1_isLine_affineSpan_pair hpq.2.2, ?_⟩
  rw [c1_pointsOn_eq_card_filter]
  have hsub : ({pq.1, pq.2} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆
      P.filter (fun x => x ∈ affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro x hx
    rw [Finset.mem_filter]
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact ⟨hpq.1, subset_affineSpan ℝ _ (by simp)⟩
    · rw [Finset.mem_singleton.mp hx2]
      exact ⟨hpq.2.1, subset_affineSpan ℝ _ (by simp)⟩
  have hcard : ({pq.1, pq.2} : Finset (EuclideanSpace ℝ (Fin 2))).card = 2 :=
    Finset.card_pair hpq.2.2
  linarith [Finset.card_le_card hsub]

lemma c2_offDiag_fiber_eq {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : EuclideanGeometry.IsLine L)
    [DecidableEq (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))]
    [DecidablePred (· ∈ L)] :
    P.offDiag.filter
      (fun pq => affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2))) = L) =
    (P.filter (fun x => x ∈ L)).offDiag := by
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨hp, hq, hpq⟩, hspan⟩
    refine ⟨⟨hp, ?_⟩, ⟨hq, ?_⟩, hpq⟩
    · rw [← hspan]; exact subset_affineSpan ℝ _ (by simp)
    · rw [← hspan]; exact subset_affineSpan ℝ _ (by simp)
  · rintro ⟨⟨hp, hpL⟩, ⟨hq, hqL⟩, hpq⟩
    exact ⟨⟨hp, hq, hpq⟩, c1_affineSpan_pair_eq_of_mem hL hpL hqL hpq⟩

lemma c2_richLineCount_eq_card_toFinset (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Erdos102.richLineCount P = (c2_richLines_finite P).toFinset.card := by
  unfold Erdos102.richLineCount
  exact Set.ncard_eq_toFinset_card _ (c2_richLines_finite P)

lemma c2_sum_rich_pairs_le (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∑ L ∈ (c2_richLines_finite P).toFinset,
      Erdos102.pointsOn P L * (Erdos102.pointsOn P L - 1) ≤
      P.card * (P.card - 1) := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun pq => affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2)))
  have hmul_sub : ∀ k : ℕ, k * k - k = k * (k - 1) := by
    intro k
    cases k with
    | zero => rfl
    | succ m =>
      rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hmem : ∀ pq ∈ P.offDiag, f pq ∈ (c2_twoRichLines_finite P).toFinset :=
    fun _pq hpq => c2_affineSpan_mem_twoRich hpq
  have hsub_lines : (c2_richLines_finite P).toFinset ⊆ (c2_twoRichLines_finite P).toFinset := by
    intro L hL
    have hL' : EuclideanGeometry.IsLine L ∧ 3 < Erdos102.pointsOn P L :=
      (c2_richLines_finite P).mem_toFinset.mp hL
    exact (c2_twoRichLines_finite P).mem_toFinset.mpr ⟨hL'.1, by have := hL'.2; omega⟩
  have hfiber : ∀ L ∈ (c2_richLines_finite P).toFinset,
      (P.offDiag.filter (fun pq => f pq = L)).card =
        Erdos102.pointsOn P L * (Erdos102.pointsOn P L - 1) := by
    intro L hL
    have hL' : EuclideanGeometry.IsLine L ∧ 3 < Erdos102.pointsOn P L :=
      (c2_richLines_finite P).mem_toFinset.mp hL
    have hset : P.offDiag.filter (fun pq => f pq = L) =
        (P.filter (fun x => x ∈ L)).offDiag := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hp, hq, hpq⟩, hEq⟩
        refine ⟨⟨hp, ?_⟩, ⟨hq, ?_⟩, hpq⟩
        · rw [← hEq]
          exact subset_affineSpan ℝ _ (Set.mem_insert _ _)
        · rw [← hEq]
          exact subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · rintro ⟨⟨hp, hpL⟩, ⟨hq, hqL⟩, hpq⟩
        exact ⟨⟨hp, hq, hpq⟩, c1_affineSpan_pair_eq_of_mem hL'.1 hpL hqL hpq⟩
    rw [hset, Finset.offDiag_card, hmul_sub, c1_pointsOn_eq_card_filter]
  calc
    ∑ L ∈ (c2_richLines_finite P).toFinset,
        Erdos102.pointsOn P L * (Erdos102.pointsOn P L - 1)
      = ∑ L ∈ (c2_richLines_finite P).toFinset,
          (P.offDiag.filter (fun pq => f pq = L)).card := by
        exact Finset.sum_congr rfl fun L hL => (hfiber L hL).symm
    _ ≤ ∑ L ∈ (c2_twoRichLines_finite P).toFinset,
          (P.offDiag.filter (fun pq => f pq = L)).card := by
        exact Finset.sum_le_sum_of_subset hsub_lines
    _ = P.offDiag.card := by
        exact (Finset.card_eq_sum_card_fiberwise hmem).symm
    _ = P.card * (P.card - 1) := by
        rw [Finset.offDiag_card, hmul_sub]

lemma c2_twelve_mul_richLineCount_le (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    12 * Erdos102.richLineCount P ≤ P.card * (P.card - 1) := by
  rw [c2_richLineCount_eq_card_toFinset]
  have hle :
      12 * (c2_richLines_finite P).toFinset.card ≤
        ∑ L ∈ (c2_richLines_finite P).toFinset,
          Erdos102.pointsOn P L * (Erdos102.pointsOn P L - 1) := by
    have hconst :
        12 * (c2_richLines_finite P).toFinset.card =
          ∑ _L ∈ (c2_richLines_finite P).toFinset, 12 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine Finset.sum_le_sum fun L hL => ?_
    have hgt : 3 < Erdos102.pointsOn P L := ((c2_richLines_finite P).mem_toFinset.mp hL).2
    have h4 : 4 ≤ Erdos102.pointsOn P L := by omega
    have h3 : 3 ≤ Erdos102.pointsOn P L - 1 := by omega
    exact Nat.mul_le_mul h4 h3
  exact le_trans hle (c2_sum_rich_pairs_le P)

lemma c2_not_richLineCount_ge_of_one_twelfth
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : 0 < P.card)
    {c : ℝ} (hc : (1 : ℝ) / 12 ≤ c) :
    ¬ (c * (P.card : ℝ) ^ 2 ≤ (Erdos102.richLineCount P : ℝ)) := by
  intro h
  have h12 : 12 * Erdos102.richLineCount P ≤ P.card * (P.card - 1) :=
    c2_twelve_mul_richLineCount_le P
  have hlt_nat : 12 * Erdos102.richLineCount P < P.card * P.card :=
    lt_of_le_of_lt h12 (Nat.mul_lt_mul_of_pos_left (by omega) hP)
  have hlt_real : (12 : ℝ) * (Erdos102.richLineCount P : ℝ) < (P.card : ℝ) ^ 2 := by
    have hcast : ((12 * Erdos102.richLineCount P : ℕ) : ℝ) < ((P.card * P.card : ℕ) : ℝ) := by
      exact_mod_cast hlt_nat
    push_cast at hcast
    nlinarith
  have hsq : (0 : ℝ) ≤ (P.card : ℝ) ^ 2 := sq_nonneg _
  nlinarith

def c2_det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

def c2_dot2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 0 + u 1 * v 1

def c2_norm2 (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (u 0) ^ 2 + (u 1) ^ 2

noncomputable def c2_altSq (x y p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (c2_det2 (y - x) (p - x)) ^ 2 / c2_norm2 (y - x)

lemma c2_norm2_pos_of_ne {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    0 < c2_norm2 (y - x) := by
  unfold c2_norm2
  have h0 : 0 ≤ ((y - x) 0) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ ((y - x) 1) ^ 2 := sq_nonneg _
  by_contra hle
  have hsum : ((y - x) 0) ^ 2 + ((y - x) 1) ^ 2 = 0 := by linarith
  have hz0 : (y - x) 0 = 0 := by nlinarith
  have hz1 : (y - x) 1 = 0 := by nlinarith
  apply hxy
  ext i
  fin_cases i
  · change x 0 = y 0
    have hsub : y 0 - x 0 = 0 := by simpa only [PiLp.sub_apply] using hz0
    linarith
  · change x 1 = y 1
    have hsub : y 1 - x 1 = 0 := by simpa only [PiLp.sub_apply] using hz1
    linarith

lemma c2_exists_param_of_det2_zero {x y p : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) (hdet : c2_det2 (y - x) (p - x) = 0) :
    ∃ t : ℝ, p = AffineMap.lineMap x y t := by
  have hnorm : 0 < c2_norm2 (y - x) := c2_norm2_pos_of_ne hxy
  have hne : (y - x) 0 ≠ 0 ∨ (y - x) 1 ≠ 0 := by
    unfold c2_norm2 at hnorm
    by_contra h
    push Not at h
    rw [h.1, h.2] at hnorm
    norm_num at hnorm
  rcases hne with hu0 | hu1
  · refine ⟨(p - x) 0 / (y - x) 0, ?_⟩
    ext i
    fin_cases i
    · change p 0 = (AffineMap.lineMap x y ((p - x) 0 / (y - x) 0)) 0
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      simp only [PiLp.sub_apply] at hu0
      field_simp [hu0]
      ring
    · change p 1 = (AffineMap.lineMap x y ((p - x) 0 / (y - x) 0)) 1
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      dsimp only [c2_det2] at hdet
      simp only [PiLp.sub_apply] at hdet hu0
      field_simp [hu0]
      linarith
  · refine ⟨(p - x) 1 / (y - x) 1, ?_⟩
    ext i
    fin_cases i
    · change p 0 = (AffineMap.lineMap x y ((p - x) 1 / (y - x) 1)) 0
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      dsimp only [c2_det2] at hdet
      simp only [PiLp.sub_apply] at hdet hu1
      field_simp [hu1]
      linarith
    · change p 1 = (AffineMap.lineMap x y ((p - x) 1 / (y - x) 1)) 1
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      simp only [PiLp.sub_apply] at hu1
      field_simp [hu1]
      ring

lemma c2_mem_affineSpan_pair_iff_det2 {x y p : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    p ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      c2_det2 (y - x) (p - x) = 0 := by
  constructor
  · intro hp
    let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun v => c2_det2 (y - x) v
        map_add' := fun v w => by
          dsimp only [c2_det2]
          simp only [PiLp.add_apply]
          ring
        map_smul' := fun r v => by
          dsimp only [c2_det2]
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      AffineSubspace.mk' x (LinearMap.ker φ)
    have hsub : affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) ≤ L := by
      rw [affineSpan_le]
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hqx | hqy
      · rw [hqx]
        change x ∈ AffineSubspace.mk' x (LinearMap.ker φ)
        rw [AffineSubspace.mem_mk', vsub_self]
        exact Submodule.zero_mem _
      · rw [hqy]
        change y ∈ AffineSubspace.mk' x (LinearMap.ker φ)
        rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
        change c2_det2 (y - x) (y - x) = 0
        unfold c2_det2
        ring
    have hpL : p ∈ AffineSubspace.mk' x (LinearMap.ker φ) := hsub hp
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker] at hpL
    exact hpL
  · intro hdet
    rcases c2_exists_param_of_det2_zero hxy hdet with ⟨t, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair t x y

lemma c2_real_altSq_ineq {sa sb Δ : ℝ} (hΔ : Δ ≠ 0)
    (hs : (0 ≤ sa ∧ sa ≤ sb) ∨ (sb ≤ sa ∧ sa ≤ 0)) :
    (sb - sa) ^ 2 * Δ ^ 2 < Δ ^ 2 * (sb ^ 2 + Δ ^ 2) := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have hdiff : sb ^ 2 - (sb - sa) ^ 2 = sa * (2 * sb - sa) := by ring
  have hnn : 0 ≤ sa * (2 * sb - sa) := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_nonneg h1 (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos h2 (by linarith)
  have hlt : (sb - sa) ^ 2 < sb ^ 2 + Δ ^ 2 := by linarith
  have hmul : (sb - sa) ^ 2 * Δ ^ 2 < (sb ^ 2 + Δ ^ 2) * Δ ^ 2 :=
    mul_lt_mul_of_pos_right hlt hΔ2
  linarith

lemma c2_altSq_drop {x y p a b : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y)
    (hp : p ∉ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))))
    (ha : a ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))))
    (hb : b ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))))
    (hab : a ≠ b)
    (hs : (0 ≤ c2_dot2 (a - p) (y - x) ∧ c2_dot2 (a - p) (y - x) ≤ c2_dot2 (b - p) (y - x)) ∨
          (c2_dot2 (b - p) (y - x) ≤ c2_dot2 (a - p) (y - x) ∧ c2_dot2 (a - p) (y - x) ≤ 0)) :
    p ≠ b ∧ a ∉ affineSpan ℝ ({p, b} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      c2_altSq p b a < c2_altSq x y p := by
  have hΔ : c2_det2 (y - x) (p - x) ≠ 0 :=
    mt (c2_mem_affineSpan_pair_iff_det2 hxy).mpr hp
  have ha_det : c2_det2 (y - x) (a - x) = 0 :=
    (c2_mem_affineSpan_pair_iff_det2 hxy).mp ha
  have hb_det : c2_det2 (y - x) (b - x) = 0 :=
    (c2_mem_affineSpan_pair_iff_det2 hxy).mp hb
  rcases c2_exists_param_of_det2_zero hxy ha_det with ⟨ta, rfl⟩
  rcases c2_exists_param_of_det2_zero hxy hb_det with ⟨tb, rfl⟩
  have hta_ne : ta ≠ tb := by
    intro h
    subst h
    exact hab rfl
  have hpb : p ≠ AffineMap.lineMap x y tb := by
    intro h
    exact hp (h ▸ hb)
  let Δ : ℝ := c2_det2 (y - x) (p - x)
  let N : ℝ := c2_norm2 (y - x)
  let sa : ℝ := c2_dot2 (AffineMap.lineMap x y ta - p) (y - x)
  let sb : ℝ := c2_dot2 (AffineMap.lineMap x y tb - p) (y - x)
  have hdet_new :
      c2_det2 (AffineMap.lineMap x y tb - p) (AffineMap.lineMap x y ta - p) = (ta - tb) * Δ := by
    dsimp only [Δ, c2_det2]
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hN_new_mul :
      c2_norm2 (AffineMap.lineMap x y tb - p) * N = sb ^ 2 + Δ ^ 2 := by
    dsimp only [N, sb, Δ, c2_norm2, c2_dot2, c2_det2]
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hs_diff : sb - sa = (tb - ta) * N := by
    dsimp only [sa, sb, N, c2_dot2, c2_norm2]
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_ne :
      c2_det2 (AffineMap.lineMap x y tb - p) (AffineMap.lineMap x y ta - p) ≠ 0 := by
    rw [hdet_new]
    exact mul_ne_zero (sub_ne_zero.mpr hta_ne) hΔ
  have ha_not :
      AffineMap.lineMap x y ta ∉
        affineSpan ℝ ({p, AffineMap.lineMap x y tb} : Set (EuclideanSpace ℝ (Fin 2))) :=
    mt (c2_mem_affineSpan_pair_iff_det2 hpb).mp hdet_ne
  refine ⟨hpb, ha_not, ?_⟩
  unfold c2_altSq
  have hN_pos : 0 < N := c2_norm2_pos_of_ne hxy
  have hN_new_pos : 0 < c2_norm2 (AffineMap.lineMap x y tb - p) := c2_norm2_pos_of_ne hpb
  rw [div_lt_div_iff₀ hN_new_pos hN_pos]
  have hmul_lt :
      ((c2_det2 (AffineMap.lineMap x y tb - p) (AffineMap.lineMap x y ta - p)) ^ 2 * N) * N <
        (Δ ^ 2 * c2_norm2 (AffineMap.lineMap x y tb - p)) * N := by
    rw [hdet_new]
    have hLHS : ((ta - tb) * Δ) ^ 2 * N * N = (sb - sa) ^ 2 * Δ ^ 2 := by
      rw [hs_diff]
      ring
    have hRHS : Δ ^ 2 * c2_norm2 (AffineMap.lineMap x y tb - p) * N = Δ ^ 2 * (sb ^ 2 + Δ ^ 2) := by
      rw [mul_assoc, hN_new_mul]
    rw [hLHS, hRHS]
    exact c2_real_altSq_ineq hΔ hs
  exact lt_of_mul_lt_mul_right hmul_lt (le_of_lt hN_pos)

lemma c2_exists_same_side_pair {α : Type*} [DecidableEq α] (s : α → ℝ) (a₁ a₂ a₃ : α)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    ∃ a b, a ∈ ({a₁, a₂, a₃} : Finset α) ∧ b ∈ ({a₁, a₂, a₃} : Finset α) ∧ a ≠ b ∧
      ((0 ≤ s a ∧ s a ≤ s b) ∨ (s b ≤ s a ∧ s a ≤ 0)) := by
  have hm1 : a₁ ∈ ({a₁, a₂, a₃} : Finset α) := Finset.mem_insert_self _ _
  have hm2 : a₂ ∈ ({a₁, a₂, a₃} : Finset α) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hm3 : a₃ ∈ ({a₁, a₂, a₃} : Finset α) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rcases le_total 0 (s a₁) with h1 | h1
  · rcases le_total 0 (s a₂) with h2 | h2
    · rcases le_total (s a₁) (s a₂) with hle | hle
      · exact ⟨a₁, a₂, hm1, hm2, h12, Or.inl ⟨h1, hle⟩⟩
      · exact ⟨a₂, a₁, hm2, hm1, h12.symm, Or.inl ⟨h2, hle⟩⟩
    · rcases le_total 0 (s a₃) with h3 | h3
      · rcases le_total (s a₁) (s a₃) with hle | hle
        · exact ⟨a₁, a₃, hm1, hm3, h13, Or.inl ⟨h1, hle⟩⟩
        · exact ⟨a₃, a₁, hm3, hm1, h13.symm, Or.inl ⟨h3, hle⟩⟩
      · rcases le_total (s a₂) (s a₃) with hle | hle
        · exact ⟨a₃, a₂, hm3, hm2, h23.symm, Or.inr ⟨hle, h3⟩⟩
        · exact ⟨a₂, a₃, hm2, hm3, h23, Or.inr ⟨hle, h2⟩⟩
  · rcases le_total 0 (s a₂) with h2 | h2
    · rcases le_total 0 (s a₃) with h3 | h3
      · rcases le_total (s a₂) (s a₃) with hle | hle
        · exact ⟨a₂, a₃, hm2, hm3, h23, Or.inl ⟨h2, hle⟩⟩
        · exact ⟨a₃, a₂, hm3, hm2, h23.symm, Or.inl ⟨h3, hle⟩⟩
      · rcases le_total (s a₁) (s a₃) with hle | hle
        · exact ⟨a₃, a₁, hm3, hm1, h13.symm, Or.inr ⟨hle, h3⟩⟩
        · exact ⟨a₁, a₃, hm1, hm3, h13, Or.inr ⟨hle, h1⟩⟩
    · rcases le_total (s a₁) (s a₂) with hle | hle
      · exact ⟨a₂, a₁, hm2, hm1, h12.symm, Or.inr ⟨hle, h2⟩⟩
      · exact ⟨a₁, a₂, hm1, hm2, h12, Or.inr ⟨hle, h1⟩⟩

lemma c2_toy_sylvester_gallai
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : 3 ≤ P.card)
    (hnc : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.IsLine L → Erdos102.pointsOn P L < P.card) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.IsLine L ∧ Erdos102.pointsOn P L = 2 := by
  classical
  let S := ((P ×ˢ P) ×ˢ P).filter
    (fun t => t.1.1 ≠ t.1.2 ∧
      t.2 ∉ affineSpan ℝ ({t.1.1, t.1.2} : Set (EuclideanSpace ℝ (Fin 2))))
  have hS_nonempty : S.Nonempty := by
    have h1lt : 1 < P.card := by omega
    rcases Finset.one_lt_card.mp h1lt with ⟨x, hx, y, hy, hxy⟩
    let L := affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2)))
    have hL : EuclideanGeometry.IsLine L := c1_isLine_affineSpan_pair hxy
    have hlt : Erdos102.pointsOn P L < P.card := hnc L hL
    rw [c1_pointsOn_eq_card_filter] at hlt
    have hex : ∃ p ∈ P, p ∉ L := by
      by_contra hall
      push Not at hall
      have hEq : P.filter (fun p => p ∈ L) = P := Finset.filter_true_of_mem hall
      rw [hEq] at hlt
      exact lt_irrefl _ hlt
    rcases hex with ⟨p, hp, hpL⟩
    refine ⟨((x, y), p), ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hx, hy⟩, hp⟩, hxy, hpL⟩
  rcases Finset.exists_min_image S (fun t => c2_altSq t.1.1 t.1.2 t.2) hS_nonempty with
    ⟨⟨⟨x, y⟩, p⟩, hmin_mem, hmin⟩
  have hmem' : (x ∈ P ∧ y ∈ P) ∧ p ∈ P ∧ x ≠ y ∧
      p ∉ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [S, Finset.mem_filter, Finset.mem_product] at hmin_mem
    exact ⟨hmin_mem.1.1, hmin_mem.1.2, hmin_mem.2.1, hmin_mem.2.2⟩
  rcases hmem' with ⟨⟨hx, hy⟩, hp, hxy, hpL⟩
  let L := affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 2)))
  have hL : EuclideanGeometry.IsLine L := c1_isLine_affineSpan_pair hxy
  refine ⟨L, hL, ?_⟩
  have hge2 : 2 ≤ Erdos102.pointsOn P L := by
    rw [c1_pointsOn_eq_card_filter]
    have hsub : ({x, y} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ P.filter (fun q => q ∈ L) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_filter]
      rcases hq with rfl | rfl
      · exact ⟨hx, subset_affineSpan ℝ _ (Set.mem_insert _ _)⟩
      · exact ⟨hy, subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    have hcard : ({x, y} : Finset (EuclideanSpace ℝ (Fin 2))).card = 2 := Finset.card_pair hxy
    have hle_card : ({x, y} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤
        (P.filter (fun q => q ∈ L)).card := Finset.card_le_card hsub
    omega
  by_contra hne2
  have hge3 : 3 ≤ (P.filter (fun q => q ∈ L)).card := by
    rw [← c1_pointsOn_eq_card_filter]
    omega
  set Q := P.filter (fun q => q ∈ L)
  have hQ1 : 0 < Q.card := by omega
  rcases Finset.card_pos.mp hQ1 with ⟨a₁, ha₁⟩
  have hQ2 : 0 < (Q.erase a₁).card := by
    rw [Finset.card_erase_of_mem ha₁]
    omega
  rcases Finset.card_pos.mp hQ2 with ⟨a₂, ha₂⟩
  have hQ3 : 0 < ((Q.erase a₁).erase a₂).card := by
    rw [Finset.card_erase_of_mem ha₂, Finset.card_erase_of_mem ha₁]
    omega
  rcases Finset.card_pos.mp hQ3 with ⟨a₃, ha₃⟩
  have ha₂' : a₂ ≠ a₁ ∧ a₂ ∈ Q := Finset.mem_erase.mp ha₂
  have ha₃' : a₃ ≠ a₂ ∧ a₃ ∈ Q.erase a₁ := Finset.mem_erase.mp ha₃
  have ha₃'' : a₃ ≠ a₁ ∧ a₃ ∈ Q := Finset.mem_erase.mp ha₃'.2
  rcases c2_exists_same_side_pair (fun q => c2_dot2 (q - p) (y - x)) a₁ a₂ a₃
      ha₂'.1.symm ha₃''.1.symm ha₃'.1.symm with ⟨a, b, ha_tri, hb_tri, hab, hs⟩
  have htri_sub : ({a₁, a₂, a₃} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ Q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ha₁
    · exact ha₂'.2
    · exact ha₃''.2
  have haQ : a ∈ P ∧ a ∈ L := Finset.mem_filter.mp (htri_sub ha_tri)
  have hbQ : b ∈ P ∧ b ∈ L := Finset.mem_filter.mp (htri_sub hb_tri)
  rcases c2_altSq_drop hxy hpL haQ.2 hbQ.2 hab hs with ⟨hpb, ha_not, hlt⟩
  have hnew_mem : ((p, b), a) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hp, hbQ.1⟩, haQ.1⟩, hpb, ha_not⟩
  have hle : c2_altSq x y p ≤ c2_altSq p b a := hmin ((p, b), a) hnew_mem
  linarith

lemma c2_h_eq_top_of_one_twelfth {c : ℝ} (hc : (1 : ℝ) / 12 ≤ c) {n : ℕ} (hn : 0 < n) :
    Erdos102.h c n = ⊤ := by
  rw [eq_top_iff]
  unfold Erdos102.h
  refine le_iInf fun P => le_iInf fun hP => ?_
  exfalso
  have hcard : 0 < P.card := hP.1.symm ▸ hn
  have hrich : c * (P.card : ℝ) ^ 2 ≤ (Erdos102.richLineCount P : ℝ) := by
    rw [hP.1]
    exact hP.2
  exact c2_not_richLineCount_ge_of_one_twelfth hcard hc hrich

lemma c2_erdos_102_of_one_twelfth {c : ℝ} (hc : (1 : ℝ) / 12 ≤ c) (M : ℕ) :
    ∀ᶠ n in Filter.atTop, (M : ℕ∞) ≤ Erdos102.h c n := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [c2_h_eq_top_of_one_twelfth hc (by omega)]
  exact le_top

lemma c2_four_le_h_of_pos {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    (4 : ℕ∞) ≤ Erdos102.h c n := by
  unfold Erdos102.h
  refine le_iInf fun P => le_iInf fun hP => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpos_real : (0 : ℝ) < c * (n : ℝ) ^ 2 := mul_pos hc (sq_pos_of_pos hn_pos)
  have hrich_pos : 0 < Erdos102.richLineCount P := by
    have hlt : (0 : ℝ) < (Erdos102.richLineCount P : ℝ) := lt_of_lt_of_le hpos_real hP.2
    exact_mod_cast hlt
  rw [c2_richLineCount_eq_card_toFinset] at hrich_pos
  rcases Finset.card_pos.mp hrich_pos with ⟨L, hL⟩
  have hL' : EuclideanGeometry.IsLine L ∧ 3 < Erdos102.pointsOn P L :=
    (c2_richLines_finite P).mem_toFinset.mp hL
  have hbdd : BddAbove {k | ∃ L', EuclideanGeometry.IsLine L' ∧ Erdos102.pointsOn P L' = k} := by
    refine ⟨P.card, ?_⟩
    rintro k ⟨L', _, rfl⟩
    exact c1_pointsOn_le_card P L'
  have hmem : Erdos102.pointsOn P L ∈
      {k | ∃ L', EuclideanGeometry.IsLine L' ∧ Erdos102.pointsOn P L' = k} :=
    ⟨L, hL'.1, rfl⟩
  have hle : Erdos102.pointsOn P L ≤ Erdos102.maxCollinear P := le_csSup hbdd hmem
  have h4 : 4 ≤ Erdos102.maxCollinear P := by have := hL'.2; omega
  exact_mod_cast h4

lemma c2_h_antitone_c {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (n : ℕ) :
    Erdos102.h c₁ n ≤ Erdos102.h c₂ n := by
  unfold Erdos102.h
  refine le_iInf fun P => le_iInf fun hP => ?_
  have hP₁ : P.card = n ∧ c₁ * (n : ℝ) ^ 2 ≤ (Erdos102.richLineCount P : ℝ) :=
    ⟨hP.1, le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hP.2⟩
  exact le_trans (iInf_le _ P) (iInf_le _ hP₁)

lemma c2_erdos_102_of_M_le_four {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : M ≤ 4) :
    ∀ᶠ n in Filter.atTop, (M : ℕ∞) ≤ Erdos102.h c n := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hM4 : (M : ℕ∞) ≤ (4 : ℕ∞) := by exact_mod_cast hM
  exact le_trans hM4 (c2_four_le_h_of_pos hc (by omega))

lemma c2_twelve_mul_richLineCount_add_two_le_of_noncollinear
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : 3 ≤ P.card)
    (hnc : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      EuclideanGeometry.IsLine L → Erdos102.pointsOn P L < P.card) :
    12 * Erdos102.richLineCount P + 2 ≤ P.card * (P.card - 1) := by
  classical
  rcases c2_toy_sylvester_gallai P hP hnc with ⟨L₀, hL₀, hpts₀⟩
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun pq => affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2)))
  have hmul_sub : ∀ k : ℕ, k * k - k = k * (k - 1) := by
    intro k
    cases k with
    | zero => rfl
    | succ m =>
      rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hmem : ∀ pq ∈ P.offDiag, f pq ∈ (c2_twoRichLines_finite P).toFinset :=
    fun _pq hpq => c2_affineSpan_mem_twoRich hpq
  have hL₀_two : L₀ ∈ (c2_twoRichLines_finite P).toFinset :=
    (c2_twoRichLines_finite P).mem_toFinset.mpr ⟨hL₀, by omega⟩
  have hL₀_not_rich : L₀ ∉ (c2_richLines_finite P).toFinset := by
    intro h
    have hgt := ((c2_richLines_finite P).mem_toFinset.mp h).2
    omega
  have hsub_lines :
      insert L₀ (c2_richLines_finite P).toFinset ⊆ (c2_twoRichLines_finite P).toFinset := by
    intro L hL
    rcases Finset.mem_insert.mp hL with rfl | hLr
    · exact hL₀_two
    · have hL' := (c2_richLines_finite P).mem_toFinset.mp hLr
      exact (c2_twoRichLines_finite P).mem_toFinset.mpr ⟨hL'.1, by have := hL'.2; omega⟩
  have hfiber : ∀ L, EuclideanGeometry.IsLine L →
      (P.offDiag.filter (fun pq => f pq = L)).card =
        Erdos102.pointsOn P L * (Erdos102.pointsOn P L - 1) := by
    intro L hL
    have hset : P.offDiag.filter (fun pq => f pq = L) =
        (P.filter (fun x => x ∈ L)).offDiag := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hp, hq, hpq⟩, hEq⟩
        refine ⟨⟨hp, ?_⟩, ⟨hq, ?_⟩, hpq⟩
        · rw [← hEq]
          exact subset_affineSpan ℝ _ (Set.mem_insert _ _)
        · rw [← hEq]
          exact subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · rintro ⟨⟨hp, hpL⟩, ⟨hq, hqL⟩, hpq⟩
        exact ⟨⟨hp, hq, hpq⟩, c1_affineSpan_pair_eq_of_mem hL hpL hqL hpq⟩
    rw [hset, Finset.offDiag_card, hmul_sub, c1_pointsOn_eq_card_filter]
  have h12_sum :
      12 * Erdos102.richLineCount P ≤
        ∑ L ∈ (c2_richLines_finite P).toFinset,
          (P.offDiag.filter (fun pq => f pq = L)).card := by
    rw [c2_richLineCount_eq_card_toFinset]
    have hconst :
        12 * (c2_richLines_finite P).toFinset.card =
          ∑ _L ∈ (c2_richLines_finite P).toFinset, 12 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine Finset.sum_le_sum fun L hL => ?_
    have hL' := (c2_richLines_finite P).mem_toFinset.mp hL
    rw [hfiber L hL'.1]
    have h4 : 4 ≤ Erdos102.pointsOn P L := by have := hL'.2; omega
    have h3 : 3 ≤ Erdos102.pointsOn P L - 1 := by have := hL'.2; omega
    exact Nat.mul_le_mul h4 h3
  have hL₀_fib : (P.offDiag.filter (fun pq => f pq = L₀)).card = 2 := by
    rw [hfiber L₀ hL₀, hpts₀]
  have hsum_le :
      (P.offDiag.filter (fun pq => f pq = L₀)).card +
        ∑ L ∈ (c2_richLines_finite P).toFinset,
          (P.offDiag.filter (fun pq => f pq = L)).card ≤
      P.card * (P.card - 1) := by
    calc
      (P.offDiag.filter (fun pq => f pq = L₀)).card +
          ∑ L ∈ (c2_richLines_finite P).toFinset,
            (P.offDiag.filter (fun pq => f pq = L)).card
        = ∑ L ∈ insert L₀ (c2_richLines_finite P).toFinset,
            (P.offDiag.filter (fun pq => f pq = L)).card := by
          rw [Finset.sum_insert hL₀_not_rich]
      _ ≤ ∑ L ∈ (c2_twoRichLines_finite P).toFinset,
            (P.offDiag.filter (fun pq => f pq = L)).card :=
          Finset.sum_le_sum_of_subset hsub_lines
      _ = P.offDiag.card := (Finset.card_eq_sum_card_fiberwise hmem).symm
      _ = P.card * (P.card - 1) := by rw [Finset.offDiag_card, hmul_sub]
  omega

lemma c2_noncollinear_of_two_le_richLineCount
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h2 : 2 ≤ Erdos102.richLineCount P) :
    4 ≤ P.card ∧
      ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        EuclideanGeometry.IsLine L → Erdos102.pointsOn P L < P.card := by
  classical
  rw [c2_richLineCount_eq_card_toFinset] at h2
  have h1lt : 1 < (c2_richLines_finite P).toFinset.card := by omega
  rcases Finset.one_lt_card.mp h1lt with ⟨L₁, hL₁, L₂, hL₂, hne⟩
  have hL₁' : EuclideanGeometry.IsLine L₁ ∧ 3 < Erdos102.pointsOn P L₁ :=
    (c2_richLines_finite P).mem_toFinset.mp hL₁
  have hL₂' : EuclideanGeometry.IsLine L₂ ∧ 3 < Erdos102.pointsOn P L₂ :=
    (c2_richLines_finite P).mem_toFinset.mp hL₂
  have hcard4 : 4 ≤ P.card := by
    have hle : Erdos102.pointsOn P L₁ ≤ P.card := c1_pointsOn_le_card P L₁
    have := hL₁'.2
    omega
  refine ⟨hcard4, fun L hL => ?_⟩
  by_contra hnot
  have hle : Erdos102.pointsOn P L ≤ P.card := c1_pointsOn_le_card P L
  have heq : Erdos102.pointsOn P L = P.card := by omega
  rw [c1_pointsOn_eq_card_filter] at heq
  have hfilter_eq : P.filter (fun x => x ∈ L) = P :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq heq.symm)
  have hall : ∀ x ∈ P, x ∈ L := by
    intro x hx
    rw [← hfilter_eq] at hx
    exact (Finset.mem_filter.mp hx).2
  have h2_L₁ : 2 ≤ Erdos102.pointsOn P L₁ := by have := hL₁'.2; omega
  rcases c2_exists_two_mem_of_two_le_pointsOn h2_L₁ with
    ⟨p₁, hp₁P, q₁, hq₁P, hpq₁, hp₁L₁, hq₁L₁⟩
  have hL₁_eq : L₁ = L :=
    (c1_affineSpan_pair_eq_of_mem hL₁'.1 hp₁L₁ hq₁L₁ hpq₁).symm.trans
      (c1_affineSpan_pair_eq_of_mem hL (hall p₁ hp₁P) (hall q₁ hq₁P) hpq₁)
  have h2_L₂ : 2 ≤ Erdos102.pointsOn P L₂ := by have := hL₂'.2; omega
  rcases c2_exists_two_mem_of_two_le_pointsOn h2_L₂ with
    ⟨p₂, hp₂P, q₂, hq₂P, hpq₂, hp₂L₂, hq₂L₂⟩
  have hL₂_eq : L₂ = L :=
    (c1_affineSpan_pair_eq_of_mem hL₂'.1 hp₂L₂ hq₂L₂ hpq₂).symm.trans
      (c1_affineSpan_pair_eq_of_mem hL (hall p₂ hp₂P) (hall q₂ hq₂P) hpq₂)
  exact hne (hL₁_eq.trans hL₂_eq.symm)

lemma c2_twelve_mul_richLineCount_add_two_le_of_two_le
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h2 : 2 ≤ Erdos102.richLineCount P) :
    12 * Erdos102.richLineCount P + 2 ≤ P.card * (P.card - 1) := by
  rcases c2_noncollinear_of_two_le_richLineCount h2 with ⟨h4, hnc⟩
  exact c2_twelve_mul_richLineCount_add_two_le_of_noncollinear P (by omega) hnc

lemma c2_richLineCount_le_one_of_collinear
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : EuclideanGeometry.IsLine L)
    (hcol : Erdos102.pointsOn P L = P.card) :
    Erdos102.richLineCount P ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ Erdos102.richLineCount P := by omega
  have hlt := (c2_noncollinear_of_two_le_richLineCount h2).2 L hL
  omega

lemma c2_richLineCount_le_one_of_card_le_six
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : P.card ≤ 6) :
    Erdos102.richLineCount P ≤ 1 := by
  classical
  by_contra h
  have h2 : 2 ≤ Erdos102.richLineCount P := by omega
  rw [c2_richLineCount_eq_card_toFinset] at h2
  have h1lt : 1 < (c2_richLines_finite P).toFinset.card := by omega
  rcases Finset.one_lt_card.mp h1lt with ⟨L₁, hL₁, L₂, hL₂, hne⟩
  have hL₁' : EuclideanGeometry.IsLine L₁ ∧ 3 < Erdos102.pointsOn P L₁ :=
    (c2_richLines_finite P).mem_toFinset.mp hL₁
  have hL₂' : EuclideanGeometry.IsLine L₂ ∧ 3 < Erdos102.pointsOn P L₂ :=
    (c2_richLines_finite P).mem_toFinset.mp hL₂
  let A := P.filter (fun x => x ∈ L₁)
  let B := P.filter (fun x => x ∈ L₂)
  have hA : 4 ≤ A.card := by
    dsimp only [A]
    rw [← c1_pointsOn_eq_card_filter]
    have := hL₁'.2
    omega
  have hB : 4 ≤ B.card := by
    dsimp only [B]
    rw [← c1_pointsOn_eq_card_filter]
    have := hL₂'.2
    omega
  have hinter : (A ∩ B).card ≤ 1 := by
    by_contra hgt
    have h1lt_ab : 1 < (A ∩ B).card := by omega
    rcases Finset.one_lt_card.mp h1lt_ab with ⟨p, hp, q, hq, hpq⟩
    have hp' := Finset.mem_inter.mp hp
    have hq' := Finset.mem_inter.mp hq
    have hp1 : p ∈ L₁ := (Finset.mem_filter.mp hp'.1).2
    have hp2 : p ∈ L₂ := (Finset.mem_filter.mp hp'.2).2
    have hq1 : q ∈ L₁ := (Finset.mem_filter.mp hq'.1).2
    have hq2 : q ∈ L₂ := (Finset.mem_filter.mp hq'.2).2
    have heq : L₁ = L₂ :=
      (c1_affineSpan_pair_eq_of_mem hL₁'.1 hp1 hq1 hpq).symm.trans
        (c1_affineSpan_pair_eq_of_mem hL₂'.1 hp2 hq2 hpq)
    exact hne heq
  have hunion_sub : A ∪ B ⊆ P := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact (Finset.mem_filter.mp hxA).1
    · exact (Finset.mem_filter.mp hxB).1
  have hunion_le : (A ∪ B).card ≤ P.card := Finset.card_le_card hunion_sub
  have hadd : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  omega

lemma c2_richLineCount_eq_zero_of_card_le_three
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : P.card ≤ 3) :
    Erdos102.richLineCount P = 0 := by
  have h12 : 12 * Erdos102.richLineCount P ≤ P.card * (P.card - 1) :=
    c2_twelve_mul_richLineCount_le P
  have hmul : P.card * (P.card - 1) ≤ 6 := by
    have hsub : P.card - 1 ≤ 2 := by omega
    exact Nat.mul_le_mul hcard hsub
  omega

noncomputable def c3_crossX {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (b j - b i) / (a i - a j)

lemma c3_crossX_symm {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) :
    c3_crossX a b i j = c3_crossX a b j i := by
  unfold c3_crossX
  have h1 : b j - b i = -(b i - b j) := by ring
  have h2 : a i - a j = -(a j - a i) := by ring
  rw [h1, h2, neg_div_neg_eq]

lemma c3_eval_lt_iff_crossX {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {i j : Fin n} (hij : i < j) (x : ℝ) :
    a i * x + b i < a j * x + b j ↔ c3_crossX a b i j < x := by
  have hpos : 0 < a j - a i := sub_pos.mpr (ha hij)
  rw [c3_crossX_symm]
  unfold c3_crossX
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

lemma c3_eval_eq_iff_crossX {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {i j : Fin n} (hij : i ≠ j) (x : ℝ) :
    a i * x + b i = a j * x + b j ↔ x = c3_crossX a b i j := by
  have hne : a i - a j ≠ 0 := sub_ne_zero.mpr (ha.injective.ne hij)
  unfold c3_crossX
  rw [eq_div_iff hne]
  constructor <;> intro h <;> linarith

noncomputable def c3_Xset {n : ℕ} (a b : Fin n → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (Fin n)).offDiag.image (fun ij => c3_crossX a b ij.1 ij.2)

lemma c3_crossX_mem_Xset {n : ℕ} (a b : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    c3_crossX a b i j ∈ c3_Xset a b := by
  classical
  unfold c3_Xset
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩, rfl⟩

lemma c3_Xset_nonempty {n : ℕ} (a b : Fin n → ℝ) (hn : 2 ≤ n) :
    0 < (c3_Xset a b).card := by
  have hmem : c3_crossX a b ⟨0, by omega⟩ ⟨1, by omega⟩ ∈ c3_Xset a b :=
    c3_crossX_mem_Xset a b (by simp [Fin.ext_iff])
  exact Finset.card_pos.mpr ⟨_, hmem⟩

noncomputable def c3_xs {n : ℕ} (a b : Fin n → ℝ) : Fin (c3_Xset a b).card ↪o ℝ :=
  (c3_Xset a b).orderEmbOfFin rfl

noncomputable def c3_sample {n : ℕ} (a b : Fin n → ℝ) (hr : 0 < (c3_Xset a b).card)
    (k : Fin ((c3_Xset a b).card + 1)) : ℝ :=
  if h0 : k.1 = 0 then
    c3_xs a b ⟨0, hr⟩ - 1
  else if hlt : k.1 < (c3_Xset a b).card then
    (c3_xs a b ⟨k.1 - 1, by omega⟩ + c3_xs a b ⟨k.1, hlt⟩) / 2
  else
    c3_xs a b ⟨(c3_Xset a b).card - 1, by omega⟩ + 1

noncomputable def c3_rank {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a i * t + b i)).card

lemma c3_eval_inj_of_not_mem_Xset {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {t : ℝ} (ht : t ∉ c3_Xset a b) :
    Function.Injective (fun i : Fin n => a i * t + b i) := by
  intro i j hij
  by_contra hne
  have ht_eq : t = c3_crossX a b i j := (c3_eval_eq_iff_crossX ha hne t).mp hij
  exact ht (ht_eq ▸ c3_crossX_mem_Xset a b hne)

lemma c3_rank_lt_n {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    c3_rank a b t i < n := by
  classical
  unfold c3_rank
  have hlt : ((Finset.univ : Finset (Fin n)).filter
      (fun k : Fin n => a k * t + b k < a i * t + b i)).card <
      (Finset.univ : Finset (Fin n)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hi : i ∈ (Finset.univ : Finset (Fin n)).filter
        (fun k : Fin n => a k * t + b k < a i * t + b i) := by
      rw [heq]; exact Finset.mem_univ i
    exact lt_irrefl _ (Finset.mem_filter.mp hi).2
  simpa only [Finset.card_univ, Fintype.card_fin] using hlt

lemma c3_rank_lt_iff {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {t : ℝ} (ht : t ∉ c3_Xset a b) (i j : Fin n) :
    c3_rank a b t i < c3_rank a b t j ↔ a i * t + b i < a j * t + b j := by
  classical
  unfold c3_rank
  constructor
  · intro hlt
    by_contra hge
    have hle : a j * t + b j ≤ a i * t + b i := le_of_not_gt hge
    have hsub : (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a j * t + b j) ⊆
        (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a i * t + b i) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, lt_of_lt_of_le hk.2 hle⟩
    exact not_lt_of_ge (Finset.card_le_card hsub) hlt
  · intro hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, lt_trans hk.2 hlt⟩
    · intro heq
      have hi : i ∈ (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a j * t + b j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [← heq] at hi
      exact lt_irrefl _ (Finset.mem_filter.mp hi).2

lemma c3_rank_inj {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {t : ℝ} (ht : t ∉ c3_Xset a b) :
    Function.Injective (c3_rank a b t) := by
  classical
  intro i j hij
  by_contra hne
  have hval_ne : a i * t + b i ≠ a j * t + b j :=
    (c3_eval_inj_of_not_mem_Xset ha ht).ne hne
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hssub : (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a i * t + b i) ⊂
        (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a j * t + b j) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hlt⟩, ?_⟩
      intro heq
      have hi : i ∈ (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a j * t + b j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [← heq] at hi
      exact lt_irrefl _ (Finset.mem_filter.mp hi).2
    have hcard_lt : c3_rank a b t i < c3_rank a b t j := Finset.card_lt_card hssub
    omega
  · have hssub : (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a j * t + b j) ⊂
        (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a i * t + b i) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hgt⟩, ?_⟩
      intro heq
      have hj : j ∈ (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => a k * t + b k < a i * t + b i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [← heq] at hj
      exact lt_irrefl _ (Finset.mem_filter.mp hj).2
    have hcard_lt : c3_rank a b t j < c3_rank a b t i := Finset.card_lt_card hssub
    omega

lemma c3_rank_last {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    (hr : 0 < (c3_Xset a b).card) (i : Fin n) :
    c3_rank a b (c3_sample a b hr (Fin.last (c3_Xset a b).card)) i = i.1 := by
  classical
  unfold c3_rank
  have hlast_eq : c3_sample a b hr (Fin.last (c3_Xset a b).card) =
      c3_xs a b ⟨(c3_Xset a b).card - 1, by omega⟩ + 1 := by
    unfold c3_sample
    split_ifs with h0 hlt
    · simp only [Fin.val_last] at h0; omega
    · simp only [Fin.val_last] at hlt; omega
    · rfl
  have hgt_all : ∀ x ∈ c3_Xset a b, x < c3_sample a b hr (Fin.last (c3_Xset a b).card) := by
    intro x hx
    rw [hlast_eq]
    have hrange : x ∈ Set.range (c3_xs a b) := by
      unfold c3_xs; rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hrange with ⟨m, rfl⟩
    have hle : c3_xs a b m ≤ c3_xs a b ⟨(c3_Xset a b).card - 1, by omega⟩ :=
      (c3_xs a b).monotone (Fin.mk_le_mk.mpr (by have := m.2; omega))
    linarith
  have hfilt : (Finset.univ : Finset (Fin n)).filter
      (fun k : Fin n => a k * c3_sample a b hr (Fin.last _) + b k <
        a i * c3_sample a b hr (Fin.last _) + b i) =
      (Finset.univ : Finset (Fin n)).filter (fun k : Fin n => k < i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy k i with hki | rfl | hik
    · refine iff_of_true ?_ hki
      rw [c3_eval_lt_iff_crossX ha hki]
      exact hgt_all _ (c3_crossX_mem_Xset a b (ne_of_lt hki))
    · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩
    · refine iff_of_false ?_ (not_lt_of_ge (le_of_lt hik))
      have hlt : a i * c3_sample a b hr (Fin.last _) + b i <
          a k * c3_sample a b hr (Fin.last _) + b k := by
        rw [c3_eval_lt_iff_crossX ha hik]
        exact hgt_all _ (c3_crossX_mem_Xset a b (ne_of_lt hik))
      linarith
  rw [hfilt]
  have himg : ((Finset.univ : Finset (Fin n)).filter (fun k : Fin n => k < i)).image Fin.val =
      Finset.range i.1 := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨k, hki, rfl⟩
      exact hki
    · intro hmi
      exact ⟨⟨m, lt_trans hmi i.2⟩, hmi, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

noncomputable def c3_V {n : ℕ} (a b : Fin n → ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.univ : Finset (Fin n)).offDiag.image
    (fun ij => (c3_crossX a b ij.1 ij.2, a ij.1 * c3_crossX a b ij.1 ij.2 + b ij.1))

noncomputable def c3_low {n : ℕ} (a b : Fin n → ℝ) (v : ℝ × ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => a i * v.1 + b i < v.2)).card

noncomputable def c3_mult {n : ℕ} (a b : Fin n → ℝ) (v : ℝ × ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => a i * v.1 + b i = v.2)).card

lemma c3_low_add_mult_le {n : ℕ} (a b : Fin n → ℝ) (v : ℝ × ℝ) :
    c3_low a b v + c3_mult a b v ≤ n := by
  classical
  unfold c3_low c3_mult
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => a i * v.1 + b i < v.2))
      ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => a i * v.1 + b i = v.2)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact ne_of_lt (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hle : (((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => a i * v.1 + b i < v.2)) ∪
      ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => a i * v.1 + b i = v.2))).card ≤
      (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simpa only [Finset.card_univ, Fintype.card_fin] using hle

noncomputable def c3_CV {n : ℕ} (a b : Fin n → ℝ) (g : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact (c3_V a b).filter (fun v => c3_low a b v < g ∧ g < c3_low a b v + c3_mult a b v)

noncomputable def c3_TV {n : ℕ} (a b : Fin n → ℝ) (g : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact (c3_V a b).filter (fun v => c3_low a b v = g)

noncomputable def c3_BV {n : ℕ} (a b : Fin n → ℝ) (g : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact (c3_V a b).filter (fun v => c3_low a b v + c3_mult a b v = g)

lemma c3_sum_TV {n : ℕ} (a b : Fin n → ℝ) :
    ∑ g ∈ Finset.range (n + 1), (c3_TV a b g).card = (c3_V a b).card := by
  classical
  have hmaps : ∀ v ∈ c3_V a b, c3_low a b v ∈ Finset.range (n + 1) := by
    intro v _
    rw [Finset.mem_range]
    have hle := c3_low_add_mult_le a b v
    omega
  exact (Finset.card_eq_sum_card_fiberwise hmaps).symm

lemma c3_sum_BV {n : ℕ} (a b : Fin n → ℝ) :
    ∑ g ∈ Finset.range (n + 1), (c3_BV a b g).card = (c3_V a b).card := by
  classical
  have hmaps : ∀ v ∈ c3_V a b, c3_low a b v + c3_mult a b v ∈ Finset.range (n + 1) := by
    intro v _
    rw [Finset.mem_range]
    have hle := c3_low_add_mult_le a b v
    omega
  exact (Finset.card_eq_sum_card_fiberwise hmaps).symm

lemma c3_exists_rank_eq {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {t : ℝ} (ht : t ∉ c3_Xset a b) {r : ℕ} (hr : r < n) :
    ∃ i : Fin n, c3_rank a b t i = r := by
  classical
  have hsub : (Finset.univ : Finset (Fin n)).image (c3_rank a b t) ⊆ Finset.range n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (c3_rank_lt_n a b t i)
  have hcard : ((Finset.univ : Finset (Fin n)).image (c3_rank a b t)).card = (Finset.range n).card := by
    rw [Finset.card_image_of_injective _ (c3_rank_inj ha ht), Finset.card_univ, Fintype.card_fin,
      Finset.card_range]
  have heq : (Finset.univ : Finset (Fin n)).image (c3_rank a b t) = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hmem : r ∈ (Finset.univ : Finset (Fin n)).image (c3_rank a b t) := by
    rw [heq]; exact Finset.mem_range.mpr hr
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

lemma c3_fst_mem_Xset_of_mem_V {n : ℕ} {a b : Fin n → ℝ} {v : ℝ × ℝ} (hv : v ∈ c3_V a b) :
    v.1 ∈ c3_Xset a b := by
  classical
  unfold c3_V at hv
  rcases Finset.mem_image.mp hv with ⟨⟨i, j⟩, hij, rfl⟩
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hij
  exact c3_crossX_mem_Xset a b hij

lemma c3_low_add_mult_le_low_of_lt {n : ℕ} (a b : Fin n → ℝ) {x y₁ y₂ : ℝ} (h : y₁ < y₂) :
    c3_low a b (x, y₁) + c3_mult a b (x, y₁) ≤ c3_low a b (x, y₂) := by
  classical
  unfold c3_low c3_mult
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => a i * x + b i < y₁))
      ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => a i * x + b i = y₁)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact ne_of_lt (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
  rw [← Finset.card_union_of_disjoint hdisj]
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hi
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hi with ⟨_, hlt⟩ | ⟨_, heq⟩
  · exact lt_trans hlt h
  · exact heq.symm ▸ h

lemma c3_exists_xs_eq_of_mem_V {n : ℕ} {a b : Fin n → ℝ} {v : ℝ × ℝ} (hv : v ∈ c3_V a b) :
    ∃ j : Fin (c3_Xset a b).card, c3_xs a b j = v.1 := by
  have hx : v.1 ∈ Set.range (c3_xs a b) := by
    unfold c3_xs; rw [Finset.range_orderEmbOfFin]
    exact c3_fst_mem_Xset_of_mem_V hv
  exact hx

lemma c3_CV_zero_empty {n : ℕ} (a b : Fin n → ℝ) : c3_CV a b 0 = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have := (Finset.mem_filter.mp hv).2
  omega

lemma c3_CV_n_empty {n : ℕ} (a b : Fin n → ℝ) : c3_CV a b n = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have h1 := (Finset.mem_filter.mp hv).2
  have h2 := c3_low_add_mult_le a b v
  omega

lemma c3_fst_injOn_CV {n : ℕ} (a b : Fin n → ℝ) (g : ℕ) :
    Set.InjOn Prod.fst (c3_CV a b g : Set (ℝ × ℝ)) := by
  intro v₁ hv₁ v₂ hv₂ hfst
  rw [Finset.mem_coe] at hv₁ hv₂
  dsimp only [c3_CV] at hv₁ hv₂
  rw [Finset.mem_filter] at hv₁ hv₂
  rcases v₁ with ⟨x₁, y₁⟩
  rcases v₂ with ⟨x₂, y₂⟩
  dsimp only at hfst
  subst hfst
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · have := c3_low_add_mult_le_low_of_lt a b (x := x₁) hlt
    omega
  · rfl
  · have := c3_low_add_mult_le_low_of_lt a b (x := x₁) hgt
    omega

lemma c3_CV_fst_ne_TV_BV {n : ℕ} (a b : Fin n → ℝ) (g : ℕ)
    {v w : ℝ × ℝ} (hv : v ∈ c3_CV a b g) (hw : w ∈ c3_TV a b g ∪ c3_BV a b g) :
    v.1 ≠ w.1 := by
  intro hfst
  dsimp only [c3_CV, c3_TV, c3_BV] at hv hw
  rw [Finset.mem_filter] at hv
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hw
  rcases v with ⟨x₁, y₁⟩
  rcases w with ⟨x₂, y₂⟩
  dsimp only at hfst
  subst hfst
  rcases hw with ⟨_, hwT⟩ | ⟨_, hwB⟩
  · rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
    · have := c3_low_add_mult_le_low_of_lt a b (x := x₁) hlt
      omega
    · omega
    · have := c3_low_add_mult_le_low_of_lt a b (x := x₁) hgt
      omega
  · rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
    · have := c3_low_add_mult_le_low_of_lt a b (x := x₁) hlt
      omega
    · omega
    · have := c3_low_add_mult_le_low_of_lt a b (x := x₁) hgt
      omega

lemma c3_first_hit_rank_bounds {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∉ c3_Xset a b) {i : Fin n} {r : ℕ}
    (hr : c3_rank a b t₁ i = r)
    (hcross : ∃ j : Fin n, j ≠ i ∧ t₁ < c3_crossX a b i j ∧ c3_crossX a b i j < t₂) :
    ∃ v ∈ c3_V a b, t₁ < v.1 ∧ v.1 < t₂ ∧
      c3_low a b v ≤ r ∧ r + 1 ≤ c3_low a b v + c3_mult a b v := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j => j ≠ i ∧ t₁ < c3_crossX a b i j ∧ c3_crossX a b i j < t₂)
  have hS : S.Nonempty := by
    rcases hcross with ⟨j, hji, h1, h2⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, h1, h2⟩⟩
  let X : Finset ℝ := S.image (fun j => c3_crossX a b i j)
  have hX : X.Nonempty := hS.image _
  let x : ℝ := X.min' hX
  have hx_mem : x ∈ X := Finset.min'_mem X hX
  rcases Finset.mem_image.mp hx_mem with ⟨j₀, hj₀S, hj₀x⟩
  rcases Finset.mem_filter.mp hj₀S with ⟨_, hj₀i, ht₁x, hxt₂⟩
  rw [hj₀x] at ht₁x hxt₂
  let v : ℝ × ℝ := (x, a i * x + b i)
  have hv_mem : v ∈ c3_V a b := by
    dsimp only [c3_V, v]
    refine Finset.mem_image.mpr ⟨(i, j₀), ?_, ?_⟩
    · exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j₀, hj₀i.symm⟩
    · dsimp only
      rw [hj₀x]
  have hx_le : ∀ k : Fin n, k ≠ i → t₁ < c3_crossX a b i k → c3_crossX a b i k < t₂ → x ≤ c3_crossX a b i k := by
    intro k hki h1 h2
    exact Finset.min'_le X _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, h1, h2⟩, rfl⟩)
  have hlow : c3_low a b v ≤ r := by
    rw [← hr]
    dsimp only [c3_low, c3_rank, v]
    refine Finset.card_le_card ?_
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ k, ?_⟩
    have hkx : a k * x + b k < a i * x + b i := hk.2
    have hki : k ≠ i := fun h => by subst h; exact lt_irrefl _ hkx
    by_contra hnot
    have hle1 : a i * t₁ + b i ≤ a k * t₁ + b k := not_lt.mp hnot
    have hlt1 : a i * t₁ + b i < a k * t₁ + b k :=
      lt_of_le_of_ne hle1 (fun h => hki (c3_eval_inj_of_not_mem_Xset ha ht₁ h.symm))
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have hcx1 : c3_crossX a b k i < x := (c3_eval_lt_iff_crossX ha hlt x).mp hkx
      have hcx2 : ¬ c3_crossX a b k i < t₁ := by
        intro h
        have := (c3_eval_lt_iff_crossX ha hlt t₁).mpr h
        linarith
      have hcx_ne : t₁ ≠ c3_crossX a b k i := fun h => ht₁ (h ▸ c3_crossX_mem_Xset a b hki)
      have hcx_gt : t₁ < c3_crossX a b i k := by
        rw [c3_crossX_symm]
        exact lt_of_le_of_ne (not_lt.mp hcx2) hcx_ne
      have hcx_lt : c3_crossX a b i k < x := by rw [c3_crossX_symm]; exact hcx1
      have hle := hx_le k hki hcx_gt (lt_trans hcx_lt hxt₂)
      linarith
    · have hcx1 : c3_crossX a b i k < t₁ := (c3_eval_lt_iff_crossX ha hgt t₁).mp hlt1
      have hlt2 := (c3_eval_lt_iff_crossX ha hgt x).mpr (lt_trans hcx1 ht₁x)
      linarith
  have hhigh : r + 1 ≤ c3_low a b v + c3_mult a b v := by
    rw [← hr]
    dsimp only [c3_low, c3_mult, c3_rank, v]
    have hdisj : Disjoint (Finset.univ.filter fun k => a k * x + b k < a i * x + b i)
        (Finset.univ.filter fun k => a k * x + b k = a i * x + b i) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_filter] at hk1 hk2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hcard1 : (Finset.univ.filter fun k => a k * t₁ + b k < a i * t₁ + b i).card + 1 =
        (insert i (Finset.univ.filter fun k => a k * t₁ + b k < a i * t₁ + b i)).card := by
      rw [Finset.card_insert_of_notMem]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
    rw [hcard1]
    refine Finset.card_le_card ?_
    intro k hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rw [Finset.mem_insert, Finset.mem_filter] at hk
    rcases hk with rfl | ⟨_, hkt₁⟩
    · exact Or.inr ⟨Finset.mem_univ _, rfl⟩
    · rcases lt_trichotomy (a k * x + b k) (a i * x + b i) with hlt_x | heq_x | hgt_x
      · exact Or.inl ⟨Finset.mem_univ k, hlt_x⟩
      · exact Or.inr ⟨Finset.mem_univ k, heq_x⟩
      · exfalso
        have hki : k ≠ i := fun h => by subst h; exact lt_irrefl _ hkt₁
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hcx1 : c3_crossX a b k i < t₁ := (c3_eval_lt_iff_crossX ha hlt t₁).mp hkt₁
          have hlt2 := (c3_eval_lt_iff_crossX ha hlt x).mpr (lt_trans hcx1 ht₁x)
          linarith
        · have hcx1 : c3_crossX a b i k < x := (c3_eval_lt_iff_crossX ha hgt x).mp hgt_x
          have hcx2 : ¬ c3_crossX a b i k < t₁ := by
            intro h
            have := (c3_eval_lt_iff_crossX ha hgt t₁).mpr h
            linarith
          have hcx_ne : t₁ ≠ c3_crossX a b i k := fun h => ht₁ (h ▸ c3_crossX_mem_Xset a b hki.symm)
          have hcx_gt : t₁ < c3_crossX a b i k := lt_of_le_of_ne (not_lt.mp hcx2) hcx_ne
          have hle := hx_le k hki hcx_gt (lt_trans hcx1 hxt₂)
          linarith
  exact ⟨v, hv_mem, ht₁x, hxt₂, hlow, hhigh⟩

lemma c3_last_hit_rank_bounds {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {t₁ t₂ : ℝ} (ht₂ : t₂ ∉ c3_Xset a b) {i : Fin n} {r : ℕ}
    (hr : c3_rank a b t₂ i = r)
    (hcross : ∃ j : Fin n, j ≠ i ∧ t₁ < c3_crossX a b i j ∧ c3_crossX a b i j < t₂) :
    ∃ v ∈ c3_V a b, t₁ < v.1 ∧ v.1 < t₂ ∧
      c3_low a b v ≤ r ∧ r + 1 ≤ c3_low a b v + c3_mult a b v := by
  let S : Finset (Fin n) := Finset.univ.filter (fun j => j ≠ i ∧ t₁ < c3_crossX a b i j ∧ c3_crossX a b i j < t₂)
  have hS : S.Nonempty := by
    rcases hcross with ⟨j, hji, h1, h2⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, h1, h2⟩⟩
  let X : Finset ℝ := S.image (fun j => c3_crossX a b i j)
  have hX : X.Nonempty := hS.image _
  let x : ℝ := X.max' hX
  have hx_mem : x ∈ X := Finset.max'_mem X hX
  rcases Finset.mem_image.mp hx_mem with ⟨j₀, hj₀S, hj₀x⟩
  rcases Finset.mem_filter.mp hj₀S with ⟨_, hj₀i, ht₁x, hxt₂⟩
  rw [hj₀x] at ht₁x hxt₂
  let v : ℝ × ℝ := (x, a i * x + b i)
  have hv_mem : v ∈ c3_V a b := by
    dsimp only [c3_V, v]
    refine Finset.mem_image.mpr ⟨(i, j₀), ?_, ?_⟩
    · exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j₀, hj₀i.symm⟩
    · dsimp only
      rw [hj₀x]
  have hle_x : ∀ k : Fin n, k ≠ i → t₁ < c3_crossX a b i k → c3_crossX a b i k < t₂ → c3_crossX a b i k ≤ x := by
    intro k hki h1 h2
    exact Finset.le_max' X _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, h1, h2⟩, rfl⟩)
  have hlow : c3_low a b v ≤ r := by
    rw [← hr]
    dsimp only [c3_low, c3_rank, v]
    refine Finset.card_le_card ?_
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ k, ?_⟩
    have hkx : a k * x + b k < a i * x + b i := hk.2
    have hki : k ≠ i := fun h => by subst h; exact lt_irrefl _ hkx
    by_contra hnot
    have hle2 : a i * t₂ + b i ≤ a k * t₂ + b k := not_lt.mp hnot
    have hlt2 : a i * t₂ + b i < a k * t₂ + b k :=
      lt_of_le_of_ne hle2 (fun h => hki (c3_eval_inj_of_not_mem_Xset ha ht₂ h.symm))
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have hcx1 : c3_crossX a b k i < x := (c3_eval_lt_iff_crossX ha hlt x).mp hkx
      have hlt2' := (c3_eval_lt_iff_crossX ha hlt t₂).mpr (lt_trans hcx1 hxt₂)
      linarith
    · have hcx1 : c3_crossX a b i k < t₂ := (c3_eval_lt_iff_crossX ha hgt t₂).mp hlt2
      have hcx2 : ¬ c3_crossX a b i k < x := by
        intro h
        have := (c3_eval_lt_iff_crossX ha hgt x).mpr h
        linarith
      have hcx_ne : x ≠ c3_crossX a b i k := by
        intro heq
        have := (c3_eval_eq_iff_crossX ha hki.symm x).mpr heq
        linarith
      have hcx_gt : x < c3_crossX a b i k := lt_of_le_of_ne (not_lt.mp hcx2) hcx_ne
      have hle := hle_x k hki (lt_trans ht₁x hcx_gt) hcx1
      linarith
  have hhigh : r + 1 ≤ c3_low a b v + c3_mult a b v := by
    rw [← hr]
    dsimp only [c3_low, c3_mult, c3_rank, v]
    have hdisj : Disjoint (Finset.univ.filter fun k => a k * x + b k < a i * x + b i)
        (Finset.univ.filter fun k => a k * x + b k = a i * x + b i) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_filter] at hk1 hk2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hcard1 : (Finset.univ.filter fun k => a k * t₂ + b k < a i * t₂ + b i).card + 1 =
        (insert i (Finset.univ.filter fun k => a k * t₂ + b k < a i * t₂ + b i)).card := by
      rw [Finset.card_insert_of_notMem]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
    rw [hcard1]
    refine Finset.card_le_card ?_
    intro k hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rw [Finset.mem_insert, Finset.mem_filter] at hk
    rcases hk with rfl | ⟨_, hkt₂⟩
    · exact Or.inr ⟨Finset.mem_univ _, rfl⟩
    · rcases lt_trichotomy (a k * x + b k) (a i * x + b i) with hlt_x | heq_x | hgt_x
      · exact Or.inl ⟨Finset.mem_univ k, hlt_x⟩
      · exact Or.inr ⟨Finset.mem_univ k, heq_x⟩
      · exfalso
        have hki : k ≠ i := fun h => by subst h; exact lt_irrefl _ hkt₂
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hcx1 : c3_crossX a b k i < t₂ := (c3_eval_lt_iff_crossX ha hlt t₂).mp hkt₂
          have hcx2 : ¬ c3_crossX a b k i < x := by
            intro h
            have := (c3_eval_lt_iff_crossX ha hlt x).mpr h
            linarith
          have hcx_ne : x ≠ c3_crossX a b k i := by
            intro heq
            have := (c3_eval_eq_iff_crossX ha hki x).mpr heq
            linarith
          have hcx_gt : x < c3_crossX a b i k := by
            rw [c3_crossX_symm]
            exact lt_of_le_of_ne (not_lt.mp hcx2) hcx_ne
          have hcx_lt : c3_crossX a b i k < t₂ := by rw [c3_crossX_symm]; exact hcx1
          have hle := hle_x k hki (lt_trans ht₁x hcx_gt) hcx_lt
          linarith
        · have hcx1 : c3_crossX a b i k < x := (c3_eval_lt_iff_crossX ha hgt x).mp hgt_x
          have hlt2' := (c3_eval_lt_iff_crossX ha hgt t₂).mpr (lt_trans hcx1 hxt₂)
          linarith
  exact ⟨v, hv_mem, ht₁x, hxt₂, hlow, hhigh⟩

lemma c3_exists_lt_Xset {n : ℕ} (a b : Fin n → ℝ) :
    ∃ tL : ℝ, ∀ x ∈ c3_Xset a b, tL < x := by
  by_cases h : (c3_Xset a b).Nonempty
  · refine ⟨(c3_Xset a b).min' h - 1, fun x hx => ?_⟩
    have := Finset.min'_le _ x hx
    linarith
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩

lemma c3_exists_gt_Xset {n : ℕ} (a b : Fin n → ℝ) :
    ∃ tR : ℝ, ∀ x ∈ c3_Xset a b, x < tR := by
  by_cases h : (c3_Xset a b).Nonempty
  · refine ⟨(c3_Xset a b).max' h + 1, fun x hx => ?_⟩
    have := Finset.le_max' _ x hx
    linarith
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩

lemma c3_rank_of_lt_Xset {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {tL : ℝ} (htL : ∀ x ∈ c3_Xset a b, tL < x) (i : Fin n) :
    c3_rank a b tL i = n - 1 - i.1 := by
  dsimp only [c3_rank]
  have hnot : tL ∉ c3_Xset a b := fun h => lt_irrefl tL (htL tL h)
  have heq : (Finset.univ.filter fun k : Fin n => a k * tL + b k < a i * tL + b i) =
      Finset.univ.filter (fun k : Fin n => i < k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hle
      have hki : k ≤ i := not_lt.mp hle
      rcases lt_or_eq_of_le hki with hlt_ki | rfl
      · have hcx := (c3_eval_lt_iff_crossX ha hlt_ki tL).mp hlt
        have hmem := c3_crossX_mem_Xset a b (ne_of_lt hlt_ki)
        linarith [htL _ hmem]
      · exact lt_irrefl _ hlt
    · intro hik
      have hmem := c3_crossX_mem_Xset a b (ne_of_lt hik)
      have hlt_cx : tL < c3_crossX a b i k := htL _ hmem
      have hnot_lt : ¬ (a i * tL + b i < a k * tL + b k) := by
        intro h
        have := (c3_eval_lt_iff_crossX ha hik tL).mp h
        linarith
      have hne : a k * tL + b k ≠ a i * tL + b i := fun h =>
        (ne_of_gt hik) (c3_eval_inj_of_not_mem_Xset ha hnot h)
      exact lt_of_le_of_ne (not_lt.mp hnot_lt) hne
  rw [heq]
  have hbij : (Finset.univ.filter fun k : Fin n => i < k).card = (Finset.Ioo i.1 n).card := by
    refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_Ioo.mpr ⟨hk.2, k.2⟩
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ioo] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
  rw [hbij, Nat.card_Ioo]
  omega

lemma c3_rank_of_gt_Xset {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {tR : ℝ} (htR : ∀ x ∈ c3_Xset a b, x < tR) (i : Fin n) :
    c3_rank a b tR i = i.1 := by
  dsimp only [c3_rank]
  have heq : (Finset.univ.filter fun k : Fin n => a k * tR + b k < a i * tR + b i) =
      Finset.univ.filter (fun k : Fin n => k < i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hle
      have hik : i ≤ k := not_lt.mp hle
      rcases lt_or_eq_of_le hik with hlt_ik | rfl
      · have hmem := c3_crossX_mem_Xset a b (ne_of_lt hlt_ik)
        have := (c3_eval_lt_iff_crossX ha hlt_ik tR).mpr (htR _ hmem)
        linarith
      · exact lt_irrefl _ hlt
    · intro hki
      have hmem := c3_crossX_mem_Xset a b (ne_of_lt hki)
      exact (c3_eval_lt_iff_crossX ha hki tR).mpr (htR _ hmem)
  rw [heq]
  have hbij : (Finset.univ.filter fun k : Fin n => k < i).card = (Finset.range i.1).card := by
    refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_range.mpr hk.2
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, lt_trans hm i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma c3_rank_eq_of_no_cross {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∉ c3_Xset a b) (ht₂ : t₂ ∉ c3_Xset a b) (hle : t₁ ≤ t₂)
    {i : Fin n} (hno : ∀ j : Fin n, j ≠ i → ¬ (t₁ < c3_crossX a b i j ∧ c3_crossX a b i j < t₂)) :
    c3_rank a b t₂ i = c3_rank a b t₁ i := by
  dsimp only [c3_rank]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hki : k = i
  · subst hki; simp only [lt_irrefl]
  · have hmem : c3_crossX a b i k ∈ c3_Xset a b := c3_crossX_mem_Xset a b (Ne.symm hki)
    have hne1 : c3_crossX a b i k ≠ t₁ := fun h => ht₁ (h ▸ hmem)
    have hne2 : c3_crossX a b i k ≠ t₂ := fun h => ht₂ (h ▸ hmem)
    have hside : c3_crossX a b i k < t₁ ∨ t₂ < c3_crossX a b i k := by
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · exact Or.inl hlt1
      · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact absurd ⟨hgt1, hlt2⟩ (hno k hki)
        · exact Or.inr hgt2
    rcases lt_or_gt_of_ne hki with hlt_ki | hgt_ki
    · rw [c3_eval_lt_iff_crossX ha hlt_ki t₂, c3_eval_lt_iff_crossX ha hlt_ki t₁, c3_crossX_symm a b k i]
      rcases hside with h1 | h2
      · exact iff_of_true (lt_of_lt_of_le h1 hle) h1
      · exact iff_of_false (not_lt.mpr (le_of_lt h2)) (not_lt.mpr (le_of_lt (lt_of_le_of_lt hle h2)))
    · have hiff : ∀ t : ℝ, t ∉ c3_Xset a b → (a k * t + b k < a i * t + b i ↔ t < c3_crossX a b i k) := by
        intro t ht
        constructor
        · intro h
          by_contra hge
          have hne : c3_crossX a b i k ≠ t := fun he => ht (he ▸ hmem)
          have hlt := lt_of_le_of_ne (not_lt.mp hge) hne
          have := (c3_eval_lt_iff_crossX ha hgt_ki t).mpr hlt
          linarith
        · intro h
          have hnot : ¬ (a i * t + b i < a k * t + b k) := by
            intro h2
            have := (c3_eval_lt_iff_crossX ha hgt_ki t).mp h2
            linarith
          have hne : a k * t + b k ≠ a i * t + b i := fun he =>
            hki (c3_eval_inj_of_not_mem_Xset ha ht he)
          exact lt_of_le_of_ne (not_lt.mp hnot) hne
      rw [hiff t₂ ht₂, hiff t₁ ht₁]
      rcases hside with h1 | h2
      · exact iff_of_false (not_lt.mpr (le_of_lt (lt_of_lt_of_le h1 hle))) (not_lt.mpr (le_of_lt h1))
      · exact iff_of_true h2 (lt_of_le_of_lt hle h2)

lemma c3_passes_through_of_no_cross_right {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {v : ℝ × ℝ} {t : ℝ} (hvt : v.1 < t)
    (hgap : ∀ x ∈ c3_Xset a b, v.1 < x → t < x)
    {i : Fin n} (hlo : c3_low a b v ≤ c3_rank a b t i)
    (hhi : c3_rank a b t i < c3_low a b v + c3_mult a b v) :
    a i * v.1 + b i = v.2 := by
  have ht : t ∉ c3_Xset a b := fun h => lt_irrefl t (hgap t h hvt)
  have hord : ∀ k l : Fin n, a k * v.1 + b k < a l * v.1 + b l → a k * t + b k < a l * t + b l := by
    intro k l hkl
    have hne : k ≠ l := fun h => by subst h; exact lt_irrefl _ hkl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcx := (c3_eval_lt_iff_crossX ha hlt v.1).mp hkl
      exact (c3_eval_lt_iff_crossX ha hlt t).mpr (lt_trans hcx hvt)
    · have hnot : ¬ (c3_crossX a b l k < v.1) := by
        intro h
        have := (c3_eval_lt_iff_crossX ha hgt v.1).mpr h
        linarith
      have hne_cx : c3_crossX a b l k ≠ v.1 := by
        intro h
        have := (c3_eval_eq_iff_crossX ha hne.symm v.1).mpr h.symm
        linarith
      have hcx_gt : v.1 < c3_crossX a b l k := lt_of_le_of_ne (not_lt.mp hnot) hne_cx.symm
      have hcx_t : t < c3_crossX a b l k := hgap _ (c3_crossX_mem_Xset a b hne.symm) hcx_gt
      have hnot_t : ¬ (a l * t + b l < a k * t + b k) := by
        intro h
        have := (c3_eval_lt_iff_crossX ha hgt t).mp h
        linarith
      have hne_t : a k * t + b k ≠ a l * t + b l := fun h =>
        hne (c3_eval_inj_of_not_mem_Xset ha ht h)
      exact lt_of_le_of_ne (not_lt.mp hnot_t) hne_t
  rcases lt_trichotomy (a i * v.1 + b i) v.2 with hlt | heq | hgt
  · exfalso
    have hsub : insert i (Finset.univ.filter fun k => a k * t + b k < a i * t + b i) ⊆
        Finset.univ.filter (fun k => a k * v.1 + b k < v.2) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_filter] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      rcases hk with rfl | ⟨_, hkt⟩
      · exact hlt
      · by_contra hge
        have hlt_ik : a i * v.1 + b i < a k * v.1 + b k := lt_of_lt_of_le hlt (not_lt.mp hge)
        linarith [hord i k hlt_ik]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem] at hcard
    · dsimp only [c3_low, c3_rank] at hlo
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  · exact heq
  · exfalso
    have hdisj : Disjoint (Finset.univ.filter fun k => a k * v.1 + b k < v.2)
        (Finset.univ.filter fun k => a k * v.1 + b k = v.2) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      rw [Finset.mem_filter] at h1 h2
      linarith
    have hsub : (Finset.univ.filter fun k => a k * v.1 + b k < v.2) ∪
        (Finset.univ.filter fun k => a k * v.1 + b k = v.2) ⊆
        Finset.univ.filter (fun k => a k * t + b k < a i * t + b i) := by
      intro k hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      rcases hk with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hord k i (lt_trans h1 hgt)
      · exact hord k i (by linarith)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    dsimp only [c3_low, c3_mult, c3_rank] at hhi
    omega

lemma c3_passes_through_of_no_cross_left {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {v : ℝ × ℝ} {t : ℝ} (htv : t < v.1)
    (hgap : ∀ x ∈ c3_Xset a b, x < v.1 → x < t)
    {i : Fin n} (hlo : c3_low a b v ≤ c3_rank a b t i)
    (hhi : c3_rank a b t i < c3_low a b v + c3_mult a b v) :
    a i * v.1 + b i = v.2 := by
  have ht : t ∉ c3_Xset a b := fun h => lt_irrefl t (hgap t h htv)
  have hord : ∀ k l : Fin n, a k * v.1 + b k < a l * v.1 + b l → a k * t + b k < a l * t + b l := by
    intro k l hkl
    have hne : k ≠ l := fun h => by subst h; exact lt_irrefl _ hkl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcx := (c3_eval_lt_iff_crossX ha hlt v.1).mp hkl
      have hcx_t : c3_crossX a b k l < t := hgap _ (c3_crossX_mem_Xset a b hne) hcx
      exact (c3_eval_lt_iff_crossX ha hlt t).mpr hcx_t
    · have hnot : ¬ (c3_crossX a b l k < v.1) := by
        intro h
        have := (c3_eval_lt_iff_crossX ha hgt v.1).mpr h
        linarith
      have hne_cx : c3_crossX a b l k ≠ v.1 := by
        intro h
        have := (c3_eval_eq_iff_crossX ha hne.symm v.1).mpr h.symm
        linarith
      have hcx_gt : v.1 < c3_crossX a b l k := lt_of_le_of_ne (not_lt.mp hnot) hne_cx.symm
      have hcx_t : t < c3_crossX a b l k := lt_trans htv hcx_gt
      have hnot_t : ¬ (a l * t + b l < a k * t + b k) := by
        intro h
        have := (c3_eval_lt_iff_crossX ha hgt t).mp h
        linarith
      have hne_t : a k * t + b k ≠ a l * t + b l := fun h =>
        hne (c3_eval_inj_of_not_mem_Xset ha ht h)
      exact lt_of_le_of_ne (not_lt.mp hnot_t) hne_t
  rcases lt_trichotomy (a i * v.1 + b i) v.2 with hlt | heq | hgt
  · exfalso
    have hsub : insert i (Finset.univ.filter fun k => a k * t + b k < a i * t + b i) ⊆
        Finset.univ.filter (fun k => a k * v.1 + b k < v.2) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_filter] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      rcases hk with rfl | ⟨_, hkt⟩
      · exact hlt
      · by_contra hge
        have hlt_ik : a i * v.1 + b i < a k * v.1 + b k := lt_of_lt_of_le hlt (not_lt.mp hge)
        linarith [hord i k hlt_ik]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem] at hcard
    · dsimp only [c3_low, c3_rank] at hlo
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  · exact heq
  · exfalso
    have hdisj : Disjoint (Finset.univ.filter fun k => a k * v.1 + b k < v.2)
        (Finset.univ.filter fun k => a k * v.1 + b k = v.2) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      rw [Finset.mem_filter] at h1 h2
      linarith
    have hsub : (Finset.univ.filter fun k => a k * v.1 + b k < v.2) ∪
        (Finset.univ.filter fun k => a k * v.1 + b k = v.2) ⊆
        Finset.univ.filter (fun k => a k * t + b k < a i * t + b i) := by
      intro k hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      rcases hk with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hord k i (lt_trans h1 hgt)
      · exact hord k i (by linarith)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    dsimp only [c3_low, c3_mult, c3_rank] at hhi
    omega

lemma c3_exists_TV_BV_between_CV {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {g : ℕ} (hg1 : 1 ≤ g) (hgn : g < n)
    {v₁ v₂ : ℝ × ℝ} (hv₁ : v₁ ∈ c3_CV a b g) (hv₂ : v₂ ∈ c3_CV a b g)
    (hlt : v₁.1 < v₂.1)
    (hnoCV : ∀ u ∈ c3_CV a b g, ¬ (v₁.1 < u.1 ∧ u.1 < v₂.1)) :
    ∃ w ∈ c3_TV a b g ∪ c3_BV a b g, v₁.1 < w.1 ∧ w.1 < v₂.1 := by
  by_contra hnoTB
  have hv₁' := Finset.mem_filter.mp hv₁
  have hv₂' := Finset.mem_filter.mp hv₂
  have hx₁_mem : v₁.1 ∈ c3_Xset a b := c3_fst_mem_Xset_of_mem_V hv₁'.1
  have hx₂_mem : v₂.1 ∈ c3_Xset a b := c3_fst_mem_Xset_of_mem_V hv₂'.1
  let Sgt := (c3_Xset a b).filter (fun x => v₁.1 < x)
  have hSgt : Sgt.Nonempty := ⟨v₂.1, Finset.mem_filter.mpr ⟨hx₂_mem, hlt⟩⟩
  let x_next := Sgt.min' hSgt
  have hx_next_mem := Finset.mem_filter.mp (Finset.min'_mem Sgt hSgt)
  have hx_next_le : x_next ≤ v₂.1 := Finset.min'_le Sgt v₂.1 (Finset.mem_filter.mpr ⟨hx₂_mem, hlt⟩)
  let t₁ := (v₁.1 + x_next) / 2
  have ht₁_gt : v₁.1 < t₁ := by dsimp only [t₁]; linarith [hx_next_mem.2]
  have ht₁_lt : t₁ < x_next := by dsimp only [t₁]; linarith [hx_next_mem.2]
  have hgap₁ : ∀ x ∈ c3_Xset a b, v₁.1 < x → t₁ < x := by
    intro x hx hgt
    have := Finset.min'_le Sgt x (Finset.mem_filter.mpr ⟨hx, hgt⟩)
    linarith
  have ht₁_not : t₁ ∉ c3_Xset a b := fun h => lt_irrefl t₁ (hgap₁ t₁ h ht₁_gt)
  let Slt := (c3_Xset a b).filter (fun x => x < v₂.1)
  have hSlt : Slt.Nonempty := ⟨v₁.1, Finset.mem_filter.mpr ⟨hx₁_mem, hlt⟩⟩
  let x_prev := Slt.max' hSlt
  have hx_prev_mem := Finset.mem_filter.mp (Finset.max'_mem Slt hSlt)
  have hv₁_le_prev : v₁.1 ≤ x_prev := Finset.le_max' Slt v₁.1 (Finset.mem_filter.mpr ⟨hx₁_mem, hlt⟩)
  let t₂ := (x_prev + v₂.1) / 2
  have ht₂_gt : x_prev < t₂ := by dsimp only [t₂]; linarith [hx_prev_mem.2]
  have ht₂_lt : t₂ < v₂.1 := by dsimp only [t₂]; linarith [hx_prev_mem.2]
  have hgap₂ : ∀ x ∈ c3_Xset a b, x < v₂.1 → x < t₂ := by
    intro x hx hlt_x
    have := Finset.le_max' Slt x (Finset.mem_filter.mpr ⟨hx, hlt_x⟩)
    linarith
  have ht₂_not : t₂ ∉ c3_Xset a b := fun h => lt_irrefl t₂ (hgap₂ t₂ h ht₂_lt)
  have ht₁_le_t₂ : t₁ ≤ t₂ := by
    rcases lt_or_eq_of_le hx_next_le with hlt_next | heq_next
    · have : x_next ≤ x_prev := Finset.le_max' Slt x_next (Finset.mem_filter.mpr ⟨hx_next_mem.1, hlt_next⟩)
      linarith
    · dsimp only [t₁, t₂]
      linarith
  rcases c3_exists_rank_eq ha ht₁_not (r := g - 1) (by omega) with ⟨i₁, hi₁⟩
  rcases c3_exists_rank_eq ha ht₁_not (r := g) hgn with ⟨i₂, hi₂⟩
  have hi_ne : i₁ ≠ i₂ := fun h => by subst h; omega
  have hpass₁_v₁ : a i₁ * v₁.1 + b i₁ = v₁.2 :=
    c3_passes_through_of_no_cross_right ha ht₁_gt hgap₁ (by omega) (by omega)
  have hpass₂_v₁ : a i₂ * v₁.1 + b i₂ = v₁.2 :=
    c3_passes_through_of_no_cross_right ha ht₁_gt hgap₁ (by omega) (by omega)
  have hno₁ : ∀ j : Fin n, j ≠ i₁ → ¬ (t₁ < c3_crossX a b i₁ j ∧ c3_crossX a b i₁ j < t₂) := by
    intro j hji ⟨h1, h2⟩
    rcases c3_first_hit_rank_bounds ha ht₁_not hi₁ ⟨j, hji, h1, lt_trans h2 ht₂_lt⟩ with ⟨w, hwV, hw1, hw2, hwlo, hwhi⟩
    have hw_gt : v₁.1 < w.1 := lt_trans ht₁_gt hw1
    have hlow_lt : c3_low a b w < g := by omega
    have hsum_ge : g ≤ c3_low a b w + c3_mult a b w := by omega
    rcases lt_or_eq_of_le hsum_ge with hsum_gt | hsum_eq
    · exact hnoCV w (Finset.mem_filter.mpr ⟨hwV, hlow_lt, hsum_gt⟩) ⟨hw_gt, hw2⟩
    · exact hnoTB ⟨w, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwV, hsum_eq.symm⟩), hw_gt, hw2⟩
  have hno₂ : ∀ j : Fin n, j ≠ i₂ → ¬ (t₁ < c3_crossX a b i₂ j ∧ c3_crossX a b i₂ j < t₂) := by
    intro j hji ⟨h1, h2⟩
    rcases c3_first_hit_rank_bounds ha ht₁_not hi₂ ⟨j, hji, h1, lt_trans h2 ht₂_lt⟩ with ⟨w, hwV, hw1, hw2, hwlo, hwhi⟩
    have hw_gt : v₁.1 < w.1 := lt_trans ht₁_gt hw1
    rcases lt_or_eq_of_le hwlo with hlow_lt | hlow_eq
    · exact hnoCV w (Finset.mem_filter.mpr ⟨hwV, hlow_lt, by omega⟩) ⟨hw_gt, hw2⟩
    · exact hnoTB ⟨w, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwV, hlow_eq⟩), hw_gt, hw2⟩
  have hi₁' : c3_rank a b t₂ i₁ = g - 1 := by
    rw [c3_rank_eq_of_no_cross ha ht₁_not ht₂_not ht₁_le_t₂ hno₁, hi₁]
  have hi₂' : c3_rank a b t₂ i₂ = g := by
    rw [c3_rank_eq_of_no_cross ha ht₁_not ht₂_not ht₁_le_t₂ hno₂, hi₂]
  have hpass₁_v₂ : a i₁ * v₂.1 + b i₁ = v₂.2 :=
    c3_passes_through_of_no_cross_left ha ht₂_lt hgap₂ (by omega) (by omega)
  have hpass₂_v₂ : a i₂ * v₂.1 + b i₂ = v₂.2 :=
    c3_passes_through_of_no_cross_left ha ht₂_lt hgap₂ (by omega) (by omega)
  have heq₁ : v₁.1 = c3_crossX a b i₁ i₂ :=
    (c3_eval_eq_iff_crossX ha hi_ne v₁.1).mp (by linarith)
  have heq₂ : v₂.1 = c3_crossX a b i₁ i₂ :=
    (c3_eval_eq_iff_crossX ha hi_ne v₂.1).mp (by linarith)
  linarith

lemma c3_two_le_mult_of_mem_V {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {v : ℝ × ℝ} (hv : v ∈ c3_V a b) : 2 ≤ c3_mult a b v := by
  dsimp only [c3_V] at hv
  rcases Finset.mem_image.mp hv with ⟨⟨i, j⟩, hij, rfl⟩
  rw [Finset.mem_offDiag] at hij
  have hne : i ≠ j := hij.2.2
  dsimp only [c3_mult]
  have hsub : ({i, j} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun k => a k * c3_crossX a b i j + b k = a i * c3_crossX a b i j + b i) := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_⟩
    rcases hk with hk | hk
    · rw [hk]
    · rw [hk]
      exact ((c3_eval_eq_iff_crossX ha hne (c3_crossX a b i j)).mpr rfl).symm
  have hcard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hne
  rw [← hcard]
  exact Finset.card_le_card hsub

lemma c3_TV_disjoint_BV {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a) (g : ℕ) :
    Disjoint (c3_TV a b g) (c3_BV a b g) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  dsimp only [c3_TV, c3_BV] at hv1 hv2
  rw [Finset.mem_filter] at hv1 hv2
  have hm := c3_two_le_mult_of_mem_V ha hv1.1
  omega

lemma c3_sum_CV {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a) :
    ∑ g ∈ Finset.range (n + 1), (c3_CV a b g).card =
      ∑ v ∈ c3_V a b, (c3_mult a b v - 1) := by
  have h1 : ∀ g ∈ Finset.range (n + 1), (c3_CV a b g).card =
      ∑ v ∈ c3_V a b, if c3_low a b v < g ∧ g < c3_low a b v + c3_mult a b v then 1 else 0 := by
    intro g _
    dsimp only [c3_CV]
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro v hv
  rw [← Finset.card_filter]
  have hle := c3_low_add_mult_le a b v
  have hm := c3_two_le_mult_of_mem_V ha hv
  have heq : (Finset.range (n + 1)).filter (fun g => c3_low a b v < g ∧ g < c3_low a b v + c3_mult a b v) =
      Finset.Ioo (c3_low a b v) (c3_low a b v + c3_mult a b v) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    omega
  rw [heq, Nat.card_Ioo]
  omega

lemma c4_low_min_slope {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    (hn : 0 < n) (x : ℝ) :
    let i0 : Fin n := ⟨0, hn⟩
    c3_low a b (x, a i0 * x + b i0) =
      ((Finset.univ.erase i0).filter (fun k => x < c3_crossX a b i0 k)).card := by
  intro i0
  unfold c3_low
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
  by_cases hk : k = i0
  · subst hk
    simp
  · have hlt : i0 < k :=
      Fin.lt_iff_val_lt_val.mpr (lt_of_le_of_ne (Nat.zero_le k.1) (fun h => hk (Fin.ext h.symm)))
    constructor
    · intro h
      refine ⟨hk, ?_⟩
      by_contra hle
      rcases lt_or_eq_of_le (le_of_not_gt hle) with hcx | hcx
      · exact not_lt_of_gt ((c3_eval_lt_iff_crossX ha hlt x).mpr hcx) h
      · exact ne_of_lt h ((c3_eval_eq_iff_crossX ha (ne_of_lt hlt) x).mpr hcx.symm).symm
    · rintro ⟨_, hcx⟩
      by_contra hge
      rcases lt_or_eq_of_le (le_of_not_gt hge) with hlt' | heq'
      · exact not_lt_of_gt hcx ((c3_eval_lt_iff_crossX ha hlt x).mp hlt')
      · exact ne_of_lt hcx ((c3_eval_eq_iff_crossX ha (ne_of_lt hlt) x).mp heq')

lemma c4_low_max_slope {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    (hn : 0 < n) (x : ℝ) :
    let i1 : Fin n := ⟨n - 1, Nat.sub_lt hn (by omega)⟩
    c3_low a b (x, a i1 * x + b i1) =
      ((Finset.univ.erase i1).filter (fun k => c3_crossX a b i1 k < x)).card := by
  intro i1
  unfold c3_low
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
  by_cases hk : k = i1
  · subst hk; simp
  · have hlt : k < i1 := by
      change k.1 < n - 1
      have h1 : k.1 < n := k.2
      have h2 : k.1 ≠ n - 1 := fun h => hk (Fin.ext h)
      omega
    rw [c3_eval_lt_iff_crossX ha hlt x, c3_crossX_symm]
    exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩

lemma c4_low_add_mult_max_slope {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    (hn : 0 < n) (x : ℝ) :
    let i1 : Fin n := ⟨n - 1, Nat.sub_lt hn (by omega)⟩
    c3_low a b (x, a i1 * x + b i1) + c3_mult a b (x, a i1 * x + b i1) =
      1 + ((Finset.univ.erase i1).filter (fun k => c3_crossX a b i1 k ≤ x)).card := by
  intro i1
  have hdisj : Disjoint
      (Finset.univ.filter (fun k => a k * x + b k < a i1 * x + b i1))
      (Finset.univ.filter (fun k => a k * x + b k = a i1 * x + b i1)) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    exact ne_of_lt h1 h2
  have hunion :
      (Finset.univ.filter (fun k => a k * x + b k < a i1 * x + b i1)) ∪
      (Finset.univ.filter (fun k => a k * x + b k = a i1 * x + b i1)) =
      insert i1 ((Finset.univ.erase i1).filter (fun k => c3_crossX a b i1 k ≤ x)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Finset.mem_insert, Finset.mem_erase]
    by_cases hk : k = i1
    · subst hk; simp
    · have hlt : k < i1 := by
        change k.1 < n - 1
        have h1 : k.1 < n := k.2
        have h2 : k.1 ≠ n - 1 := fun h => hk (Fin.ext h)
        omega
      rw [c3_eval_lt_iff_crossX ha hlt x, c3_eval_eq_iff_crossX ha (ne_of_lt hlt) x, c3_crossX_symm]
      constructor
      · intro h
        right
        refine ⟨hk, ?_⟩
        rcases h with h1 | h2
        · exact le_of_lt h1
        · exact le_of_eq h2.symm
      · rintro (rfl | ⟨_, hle⟩)
        · exact False.elim (hk rfl)
        · rcases lt_or_eq_of_le hle with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2.symm
  unfold c3_low c3_mult
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_insert_of_notMem]
  · omega
  · simp

lemma c4_card_inner_middle_ge {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {g : ℕ} (hg1 : 1 ≤ g) (hgn : g < n)
    {vmin vmax : ℝ × ℝ}
    (hvmin : ∀ u ∈ c3_CV a b g, vmin.1 ≤ u.1)
    (hvmax : ∀ u ∈ c3_CV a b g, u.1 ≤ vmax.1) :
    (c3_CV a b g).card - 1 ≤
      ((c3_TV a b g ∪ c3_BV a b g).filter (fun w => vmin.1 < w.1 ∧ w.1 < vmax.1)).card := by
  let X : Finset ℝ := (c3_CV a b g).image Prod.fst
  have hXcard : X.card = (c3_CV a b g).card := Finset.card_image_of_injOn (c3_fst_injOn_CV a b g)
  let e : Fin X.card ↪o ℝ := X.orderEmbOfFin rfl
  have hex : ∀ k : Fin (X.card - 1),
      ∃ w ∈ c3_TV a b g ∪ c3_BV a b g,
        e ⟨k.1, by omega⟩ < w.1 ∧ w.1 < e ⟨k.1 + 1, by omega⟩ := by
    intro k
    have hmem1 : e ⟨k.1, by omega⟩ ∈ X := Finset.orderEmbOfFin_mem X rfl ⟨k.1, by omega⟩
    have hmem2 : e ⟨k.1 + 1, by omega⟩ ∈ X := Finset.orderEmbOfFin_mem X rfl ⟨k.1 + 1, by omega⟩
    obtain ⟨v1, hv1, hv1eq⟩ := Finset.mem_image.mp hmem1
    obtain ⟨v2, hv2, hv2eq⟩ := Finset.mem_image.mp hmem2
    have hlt : v1.1 < v2.1 := by
      rw [hv1eq, hv2eq]
      exact e.strictMono (by change k.1 < k.1 + 1; omega)
    have hno : ∀ u ∈ c3_CV a b g, ¬ (v1.1 < u.1 ∧ u.1 < v2.1) := by
      rintro u hu ⟨h1, h2⟩
      have huX : u.1 ∈ X := Finset.mem_image_of_mem Prod.fst hu
      have hrange : u.1 ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact huX
      obtain ⟨j, hj⟩ := hrange
      have hj1 : k.1 < j.1 := by
        have : e ⟨k.1, by omega⟩ < e j := by rw [← hv1eq, hj]; exact h1
        exact e.lt_iff_lt.mp this
      have hj2 : j.1 < k.1 + 1 := by
        have : e j < e ⟨k.1 + 1, by omega⟩ := by rw [← hv2eq, hj]; exact h2
        exact e.lt_iff_lt.mp this
      omega
    obtain ⟨w, hw, hw1, hw2⟩ := c3_exists_TV_BV_between_CV ha hg1 hgn hv1 hv2 hlt hno
    exact ⟨w, hw, hv1eq ▸ hw1, hv2eq ▸ hw2⟩
  let f : Fin (X.card - 1) → ℝ × ℝ := fun k => Classical.choose (hex k)
  have hf_spec : ∀ k : Fin (X.card - 1),
      f k ∈ c3_TV a b g ∪ c3_BV a b g ∧
      e ⟨k.1, by omega⟩ < (f k).1 ∧ (f k).1 < e ⟨k.1 + 1, by omega⟩ :=
    fun k => Classical.choose_spec (hex k)
  have hf_mem : ∀ k ∈ (Finset.univ : Finset (Fin (X.card - 1))),
      f k ∈ (c3_TV a b g ∪ c3_BV a b g).filter (fun w => vmin.1 < w.1 ∧ w.1 < vmax.1) := by
    intro k _
    have hsp := hf_spec k
    have h1 : vmin.1 ≤ e ⟨k.1, by omega⟩ := by
      obtain ⟨v1, hv1, hv1eq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem X rfl ⟨k.1, by omega⟩)
      exact hv1eq ▸ hvmin v1 hv1
    have h2 : e ⟨k.1 + 1, by omega⟩ ≤ vmax.1 := by
      obtain ⟨v2, hv2, hv2eq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem X rfl ⟨k.1 + 1, by omega⟩)
      exact hv2eq ▸ hvmax v2 hv2
    exact Finset.mem_filter.mpr ⟨hsp.1, lt_of_le_of_lt h1 hsp.2.1, lt_of_lt_of_le hsp.2.2 h2⟩
  have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin (X.card - 1))) := by
    intro k1 _ k2 _ hfeq
    by_contra hne
    have hlt_or : k1.1 < k2.1 ∨ k2.1 < k1.1 := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hlt
    · have hle : e ⟨k1.1 + 1, by omega⟩ ≤ e ⟨k2.1, by omega⟩ :=
        e.monotone (by change k1.1 + 1 ≤ k2.1; omega)
      have h1 := (hf_spec k1).2.2
      have h2 := (hf_spec k2).2.1
      rw [hfeq] at h1
      linarith
    · have hle : e ⟨k2.1 + 1, by omega⟩ ≤ e ⟨k1.1, by omega⟩ :=
        e.monotone (by change k2.1 + 1 ≤ k1.1; omega)
      have h1 := (hf_spec k2).2.2
      have h2 := (hf_spec k1).2.1
      rw [hfeq] at h2
      linarith
  have hle := Finset.card_le_card_of_injOn f hf_mem hf_inj
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

lemma c4_low_add_mult_min_slope {n : ℕ} {a : Fin n → ℝ} (b : Fin n → ℝ) (ha : StrictMono a)
    (hn : 0 < n) (x : ℝ) :
    let i0 : Fin n := ⟨0, hn⟩
    c3_low a b (x, a i0 * x + b i0) + c3_mult a b (x, a i0 * x + b i0) =
      1 + ((Finset.univ.erase i0).filter (fun k => x ≤ c3_crossX a b i0 k)).card := by
  intro i0
  have hdisj : Disjoint
      (Finset.univ.filter (fun k => a k * x + b k < a i0 * x + b i0))
      (Finset.univ.filter (fun k => a k * x + b k = a i0 * x + b i0)) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    exact ne_of_lt h1 h2
  have hunion :
      (Finset.univ.filter (fun k => a k * x + b k < a i0 * x + b i0)) ∪
      (Finset.univ.filter (fun k => a k * x + b k = a i0 * x + b i0)) =
      insert i0 ((Finset.univ.erase i0).filter (fun k => x ≤ c3_crossX a b i0 k)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
      Finset.mem_insert, Finset.mem_erase]
    by_cases hk : k = i0
    · subst hk; simp
    · have hlt : i0 < k :=
        Fin.lt_def.mpr (lt_of_le_of_ne (Nat.zero_le k.1) (fun h => hk (Fin.ext h.symm)))
      constructor
      · intro h
        right
        refine ⟨hk, ?_⟩
        rcases h with h1 | h2
        · by_contra hgt
          exact not_lt_of_gt ((c3_eval_lt_iff_crossX ha hlt x).mpr (lt_of_not_ge hgt)) h1
        · exact le_of_eq ((c3_eval_eq_iff_crossX ha (ne_of_lt hlt) x).mp h2.symm)
      · rintro (rfl | ⟨_, hle⟩)
        · right; rfl
        · rcases lt_or_eq_of_le hle with hcx | hcx
          · left
            by_contra hge
            rcases lt_or_eq_of_le (le_of_not_gt hge) with h1 | h2
            · exact not_lt_of_gt hcx ((c3_eval_lt_iff_crossX ha hlt x).mp h1)
            · exact ne_of_lt hcx ((c3_eval_eq_iff_crossX ha (ne_of_lt hlt) x).mp h2)
          · right
            exact ((c3_eval_eq_iff_crossX ha (ne_of_lt hlt) x).mpr hcx).symm
  unfold c3_low c3_mult
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_insert_of_notMem]
  · omega
  · simp

lemma c4_CV_nonempty {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {g : ℕ} (hg1 : 1 ≤ g) (hgn : g < n) : (c3_CV a b g).Nonempty := by
  have hn : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn⟩
  let S : Finset (Fin n) := Finset.univ.erase i0
  have hS_card : S.card = n - 1 := by simp [S]
  have hS_ne : S.Nonempty := by rw [← Finset.card_pos]; omega
  let X0 : Finset ℝ := S.image (fun k => c3_crossX a b i0 k)
  let A : Finset ℝ := X0.filter (fun x => (S.filter (fun k => x < c3_crossX a b i0 k)).card < g)
  have hA_ne : A.Nonempty := by
    obtain ⟨xm, hxm, hmax⟩ := X0.exists_max_image id (hS_ne.image _)
    refine ⟨xm, Finset.mem_filter.mpr ⟨hxm, ?_⟩⟩
    have hemp : S.filter (fun k => xm < c3_crossX a b i0 k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk
      exact not_lt_of_ge (hmax _ (Finset.mem_image_of_mem _ hk))
    rw [hemp, Finset.card_empty]
    omega
  obtain ⟨xstar, hxstarA, hmin⟩ := A.exists_min_image id hA_ne
  have hxstarX : xstar ∈ X0 := (Finset.mem_filter.mp hxstarA).1
  have hlow_lt : (S.filter (fun k => xstar < c3_crossX a b i0 k)).card < g :=
    (Finset.mem_filter.mp hxstarA).2
  obtain ⟨k0, hk0S, hk0eq⟩ := Finset.mem_image.mp hxstarX
  have hk0ne : k0 ≠ i0 := (Finset.mem_erase.mp hk0S).1
  let v : ℝ × ℝ := (xstar, a i0 * xstar + b i0)
  have hvV : v ∈ c3_V a b := by
    unfold c3_V
    rw [Finset.mem_image]
    refine ⟨(i0, k0), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hk0ne.symm⟩, ?_⟩
    simp [v, hk0eq]
  have hv_low : c3_low a b v < g := by
    have h1 := c4_low_min_slope (b := b) ha hn xstar
    dsimp only at h1
    change c3_low a b v = (S.filter (fun k => xstar < c3_crossX a b i0 k)).card at h1
    omega
  have hv_gt : g < c3_low a b v + c3_mult a b v := by
    by_contra hle
    have hle' : c3_low a b v + c3_mult a b v ≤ g := le_of_not_gt hle
    have hcard_le : (S.filter (fun k => xstar ≤ c3_crossX a b i0 k)).card ≤ g - 1 := by
      have h1 := c4_low_add_mult_min_slope b ha hn xstar
      dsimp only at h1
      change c3_low a b v + c3_mult a b v = 1 + (S.filter (fun k => xstar ≤ c3_crossX a b i0 k)).card at h1
      omega
    let L : Finset (Fin n) := S.filter (fun k => c3_crossX a b i0 k < xstar)
    have hL_ne : L.Nonempty := by
      rw [← Finset.card_pos]
      have hpart : L.card + (S.filter (fun k => xstar ≤ c3_crossX a b i0 k)).card = S.card := by
        have hdisj : Disjoint L (S.filter (fun k => xstar ≤ c3_crossX a b i0 k)) := by
          rw [Finset.disjoint_filter]
          intro k _ h1 h2; exact not_lt_of_ge h2 h1
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext k
        simp only [L, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
        · intro hk
          rcases lt_or_ge (c3_crossX a b i0 k) xstar with h1 | h2
          · exact Or.inl ⟨hk, h1⟩
          · exact Or.inr ⟨hk, h2⟩
      omega
    let XL : Finset ℝ := L.image (fun k => c3_crossX a b i0 k)
    obtain ⟨x', hx'L, hx'max⟩ := XL.exists_max_image id (hL_ne.image _)
    obtain ⟨k1, hk1L, hk1eq⟩ := Finset.mem_image.mp hx'L
    have hx'lt : x' < xstar := by rw [← hk1eq]; exact (Finset.mem_filter.mp hk1L).2
    have hx'X0 : x' ∈ X0 := Finset.mem_image.mpr ⟨k1, (Finset.mem_filter.mp hk1L).1, hk1eq⟩
    have hsub : S.filter (fun k => x' < c3_crossX a b i0 k) ⊆
        S.filter (fun k => xstar ≤ c3_crossX a b i0 k) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      by_contra hlt
      have hmem : c3_crossX a b i0 k ∈ XL :=
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk.1, lt_of_not_ge hlt⟩, rfl⟩
      exact not_lt_of_ge (hx'max _ hmem) hk.2
    have hx'A : x' ∈ A := by
      refine Finset.mem_filter.mpr ⟨hx'X0, ?_⟩
      have := Finset.card_le_card hsub
      omega
    exact not_lt_of_ge (hmin x' hx'A) hx'lt
  exact ⟨v, Finset.mem_filter.mpr ⟨hvV, hv_low, hv_gt⟩⟩

lemma c5_three_le_of_nonconcurrent {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    (hnc : ¬ ∃ p : ℝ × ℝ, ∀ i : Fin n, a i * p.1 + b i = p.2) : 3 ≤ n := by
  by_contra hlt
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hnc ⟨(0, 0), fun i => Fin.elim0 i⟩
  · exact hnc ⟨(0, b ⟨0, by omega⟩), fun i => by
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      ring⟩
  · let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    have h01 : i0 < i1 := Fin.mk_lt_mk.mpr (by omega)
    have hne : a i0 ≠ a i1 := ne_of_lt (ha h01)
    have hsub : a i0 - a i1 ≠ 0 := sub_ne_zero.mpr hne
    let x0 : ℝ := (b i1 - b i0) / (a i0 - a i1)
    let y0 : ℝ := a i0 * x0 + b i0
    refine hnc ⟨(x0, y0), fun i => ?_⟩
    have hi : i = i0 ∨ i = i1 := by
      rcases i with ⟨val, hval⟩
      have hv : val = 0 ∨ val = 1 := by omega
      rcases hv with rfl | rfl
      · left; rfl
      · right; rfl
    rcases hi with rfl | rfl
    · rfl
    · have hmul : x0 * (a i0 - a i1) = b i1 - b i0 := div_mul_cancel₀ (b i1 - b i0) hsub
      have hlin : a i0 * x0 - a i1 * x0 = b i1 - b i0 := by
        calc a i0 * x0 - a i1 * x0 = x0 * (a i0 - a i1) := by ring
        _ = b i1 - b i0 := hmul
      dsimp only [y0]
      linarith

lemma c5_card_inner_pair_ge_of_wraparound {n : ℕ} {a b : Fin n → ℝ} (ha : StrictMono a)
    {g : ℕ} (hg1 : 1 ≤ g) (hgn : g < n)
    (hwrap : ∀ {k : ℕ}, 1 ≤ k → k < n →
      ∀ {vmax vmin' : ℝ × ℝ},
        (vmax ∈ c3_CV a b k ∧ ∀ u ∈ c3_CV a b k, u.1 ≤ vmax.1) →
        (vmin' ∈ c3_CV a b (n - k) ∧ ∀ u ∈ c3_CV a b (n - k), vmin'.1 ≤ u.1) →
        (∃ u ∈ c3_TV a b k ∪ c3_BV a b k, vmax.1 < u.1) ∨
        (∃ u ∈ c3_TV a b (n - k) ∪ c3_BV a b (n - k), u.1 < vmin'.1)) :
    (c3_CV a b g).card + (c3_CV a b (n - g)).card ≤
      (c3_TV a b g ∪ c3_BV a b g).card + (c3_TV a b (n - g) ∪ c3_BV a b (n - g)).card := by
  have hg'1 : 1 ≤ n - g := by omega
  have hg'n : n - g < n := by omega
  obtain ⟨vmin, hvmin_mem, hvmin_le⟩ :=
    Finset.exists_min_image (c3_CV a b g) Prod.fst (c4_CV_nonempty ha hg1 hgn)
  obtain ⟨vmax, hvmax_mem, hvmax_le⟩ :=
    Finset.exists_max_image (c3_CV a b g) Prod.fst (c4_CV_nonempty ha hg1 hgn)
  obtain ⟨vmin', hvmin'_mem, hvmin'_le⟩ :=
    Finset.exists_min_image (c3_CV a b (n - g)) Prod.fst (c4_CV_nonempty ha hg'1 hg'n)
  obtain ⟨vmax', hvmax'_mem, hvmax'_le⟩ :=
    Finset.exists_max_image (c3_CV a b (n - g)) Prod.fst (c4_CV_nonempty ha hg'1 hg'n)
  have hpart : ∀ (S : Finset (ℝ × ℝ)) (x1 x2 : ℝ), x1 ≤ x2 →
      (S.filter (fun w => w.1 < x1)).card +
      (S.filter (fun w => x1 < w.1 ∧ w.1 < x2)).card +
      (S.filter (fun w => x2 < w.1)).card ≤ S.card := by
    intro S x1 x2 hle
    let A := S.filter (fun w => w.1 < x1)
    let B := S.filter (fun w => x1 < w.1 ∧ w.1 < x2)
    let C := S.filter (fun w => x2 < w.1)
    have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro w hw hC
      simp only [Finset.mem_union, Finset.mem_filter, A, B, C] at hw hC
      rcases hw with hw | hw <;> linarith
    have hsub : A ∪ B ∪ C ⊆ S := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_filter, A, B, C] at hw
      rcases hw with (hw | hw) | hw <;> exact hw.1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB] at hcard
    exact hcard
  have hS1 := hpart (c3_TV a b g ∪ c3_BV a b g) vmin.1 vmax.1 (hvmin_le vmax hvmax_mem)
  have hS2 := hpart (c3_TV a b (n - g) ∪ c3_BV a b (n - g)) vmin'.1 vmax'.1 (hvmin'_le vmax' hvmax'_mem)
  have hmid1 := c4_card_inner_middle_ge ha hg1 hgn hvmin_le hvmax_le
  have hmid2 := c4_card_inner_middle_ge ha hg'1 hg'n hvmin'_le hvmax'_le
  have hw1 := hwrap hg1 hgn ⟨hvmax_mem, hvmax_le⟩ ⟨hvmin'_mem, hvmin'_le⟩
  have hnn : n - (n - g) = g := by omega
  have hw2 := hwrap hg'1 hg'n ⟨hvmax'_mem, hvmax'_le⟩
    (by rw [hnn]; exact ⟨hvmin_mem, hvmin_le⟩)
  rw [hnn] at hw2
  have hpos1 : 1 ≤ ((c3_TV a b g ∪ c3_BV a b g).filter (fun w => vmax.1 < w.1)).card +
      ((c3_TV a b (n - g) ∪ c3_BV a b (n - g)).filter (fun w => w.1 < vmin'.1)).card := by
    rcases hw1 with ⟨u, hu, hlt⟩ | ⟨u, hu, hlt⟩
    · have hne : ((c3_TV a b g ∪ c3_BV a b g).filter (fun w => vmax.1 < w.1)).Nonempty :=
        ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
      have := Finset.card_pos.mpr hne
      omega
    · have hne : ((c3_TV a b (n - g) ∪ c3_BV a b (n - g)).filter (fun w => w.1 < vmin'.1)).Nonempty :=
        ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
      have := Finset.card_pos.mpr hne
      omega
  have hpos2 : 1 ≤ ((c3_TV a b (n - g) ∪ c3_BV a b (n - g)).filter (fun w => vmax'.1 < w.1)).card +
      ((c3_TV a b g ∪ c3_BV a b g).filter (fun w => w.1 < vmin.1)).card := by
    rcases hw2 with ⟨u, hu, hlt⟩ | ⟨u, hu, hlt⟩
    · have hne : ((c3_TV a b (n - g) ∪ c3_BV a b (n - g)).filter (fun w => vmax'.1 < w.1)).Nonempty :=
        ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
      have := Finset.card_pos.mpr hne
      omega
    · have hne : ((c3_TV a b g ∪ c3_BV a b g).filter (fun w => w.1 < vmin.1)).Nonempty :=
        ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
      have := Finset.card_pos.mpr hne
      omega
  have hcv1 : 1 ≤ (c3_CV a b g).card := Finset.card_pos.mpr (c4_CV_nonempty ha hg1 hgn)
  have hcv2 : 1 ≤ (c3_CV a b (n - g)).card := Finset.card_pos.mpr (c4_CV_nonempty ha hg'1 hg'n)
  omega
