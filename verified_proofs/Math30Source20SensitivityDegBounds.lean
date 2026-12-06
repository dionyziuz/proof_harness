import Mathlib

/-!
# Math30Catalog.source20 — Sensitivity vs. Exact Real Degree of Boolean Functions (Standalone Verified Library)

Standalone Mathlib-only formalization of the verified partial-progress library for **Math30Catalog.source20**
(uniform subquadratic sensitivity-vs-exact-real-degree bound, `s(f) ≤ C · deg(f)^{2 - ε}`,
arXiv:2005.00566v2).

## Highlights (89 kernel-verified declarations, `0 sorry`, `0 native_decide`, standard axioms only)
1. **Unconditional Polynomial Sensitivity–Degree Theorem (`c9_exactRealDegree_sensitivity_le_four_cube`)**:
   For every Boolean function `f : {0,1}^n → {0,1}`, its exact real multilinear degree `d = deg(f)`
   satisfies `s(f) ≤ 4 · d^3`, proved completely from scratch in Lean 4.
2. **Minsky–Papert Symmetrization & Möbius Calculus (`c7_exists_symmPoly`, `c5_mobius_eq_of_eval`)**:
   Full reduction of any nonconstant Boolean function to a fully-sensitive-at-zero witness
   (`c4_exists_fullSensitive_reduction`) and exact univariate symmetrization polynomial `Q` of degree `≤ d`.
3. **Chebyshev Expansion & Cubic Markov Brothers' Inequality (`c7_exists_chebT_expansion`, `c8_markov_cubic`)**:
   Explicit Chebyshev `T_j`/`U_j` basis expansion, uniform derivative bounds on `[-1, 1]`, and pure-real
   trigonometric orthogonality (`c8_sum_cos_eq_zero`) yielding the unconditional cubic Markov bound.
4. **Riesz Interpolation Foundation (`c9_sum_cos_shifted_eq_zero`, `c9_sum_alt_sin_eq_zero`, `c9_riesz_sin_pos`)**:
   Shifted-node trigonometric orthogonality and positivity identities laying the groundwork for
   quadratic Nisan–Szegedy (`s(f) ≤ 2 · deg(f)^2`).
-/


set_option linter.unusedVariables false

namespace Math30
namespace MatrixBoolean

abbrev BooleanInput (n : ℕ) := Fin n → Bool
abbrev BooleanFunction (n : ℕ) := BooleanInput n → Bool

def boolReal (b : Bool) : ℝ := if b then 1 else 0

def zeroInput (n : ℕ) : BooleanInput n := fun _ => false

def unitInput {n : ℕ} (i : Fin n) : BooleanInput n := fun j => decide (j = i)

def flipBlock {n : ℕ} (x : BooleanInput n) (B : Finset (Fin n)) : BooleanInput n :=
  fun i => if i ∈ B then !(x i) else x i

def flipBit {n : ℕ} (x : BooleanInput n) (i : Fin n) : BooleanInput n :=
  flipBlock x {i}

noncomputable def sensitivityAt {n : ℕ} (f : BooleanFunction n)
    (x : BooleanInput n) : ℕ :=
  (Finset.univ.filter fun i => f (flipBit x i) ≠ f x).card

noncomputable def sensitivity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

abbrev MultilinearCoefficients (n : ℕ) := Finset (Fin n) → ℝ

noncomputable def evalMultilinear {n : ℕ} (c : MultilinearCoefficients n)
    (x : BooleanInput n) : ℝ :=
  ∑ S : Finset (Fin n), c S * ∏ i ∈ S, boolReal (x i)

def Represents {n : ℕ} (f : BooleanFunction n) (c : MultilinearCoefficients n) : Prop :=
  ∀ x, evalMultilinear c x = boolReal (f x)

def RealDegreeAtMost {n : ℕ} (f : BooleanFunction n) (d : ℕ) : Prop :=
  ∃ c : MultilinearCoefficients n,
    Represents f c ∧ ∀ S, d < S.card → c S = 0

def ExactRealDegree {n : ℕ} (f : BooleanFunction n) (d : ℕ) : Prop :=
  RealDegreeAtMost f d ∧ ∀ e : ℕ, e < d → ¬ RealDegreeAtMost f e

def Nonconstant {n : ℕ} (f : BooleanFunction n) : Prop := ∃ x y, f x ≠ f y

def Statement20 : Prop :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧
    ∀ n : ℕ, ∀ f : BooleanFunction n, Nonconstant f →
      ∃ d : ℕ, ExactRealDegree f d ∧
        (sensitivity f : ℝ) ≤ C * Real.rpow (d : ℝ) (2 - ε)

end MatrixBoolean
end Math30

lemma c1_sensitivityAt_le (n : ℕ) (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) :
    Math30.MatrixBoolean.sensitivityAt f x ≤ n := by
  unfold Math30.MatrixBoolean.sensitivityAt
  calc
    (Finset.univ.filter fun i => f (Math30.MatrixBoolean.flipBit x i) ≠ f x).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma c1_sensitivity_le (n : ℕ) (f : Math30.MatrixBoolean.BooleanFunction n) :
    Math30.MatrixBoolean.sensitivity f ≤ n := by
  unfold Math30.MatrixBoolean.sensitivity
  exact Finset.sup_le fun x _ => c1_sensitivityAt_le n f x

lemma c1_exactRealDegree_unique {n d₁ d₂ : ℕ} {f : Math30.MatrixBoolean.BooleanFunction n}
    (h₁ : Math30.MatrixBoolean.ExactRealDegree f d₁)
    (h₂ : Math30.MatrixBoolean.ExactRealDegree f d₂) : d₁ = d₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.2 d₁ hlt h₁.1
  · exact h₁.2 d₂ hgt h₂.1

lemma c1_realDegreeAtMost_mono {n d₁ d₂ : ℕ} {f : Math30.MatrixBoolean.BooleanFunction n}
    (h : Math30.MatrixBoolean.RealDegreeAtMost f d₁) (hle : d₁ ≤ d₂) :
    Math30.MatrixBoolean.RealDegreeAtMost f d₂ := by
  rcases h with ⟨c, hrep, hdeg⟩
  exact ⟨c, hrep, fun S hS => hdeg S (lt_of_le_of_lt hle hS)⟩

lemma c1_flipBlock_flipBlock {n : ℕ} (x : Math30.MatrixBoolean.BooleanInput n)
    (A B : Finset (Fin n)) (i : Fin n) :
    Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.flipBlock x A) B i =
      if i ∈ B then !(if i ∈ A then !x i else x i) else (if i ∈ A then !x i else x i) := by
  rfl

lemma c1_flipBlock_flipBit_comm {n : ℕ} (x : Math30.MatrixBoolean.BooleanInput n)
    (A : Finset (Fin n)) (i : Fin n) :
    Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.flipBit x i) A =
      Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.flipBlock x A) i := by
  funext j
  simp only [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj
    by_cases hA : j ∈ A <;> simp [hA]
  · by_cases hA : j ∈ A <;> simp [hj, hA]

lemma c1_flipBlock_involutive {n : ℕ} (x : Math30.MatrixBoolean.BooleanInput n)
    (A : Finset (Fin n)) :
    Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.flipBlock x A) A = x := by
  funext j
  simp only [Math30.MatrixBoolean.flipBlock]
  by_cases hA : j ∈ A <;> simp [hA]

lemma c1_flipBlock_empty {n : ℕ} (x : Math30.MatrixBoolean.BooleanInput n) :
    Math30.MatrixBoolean.flipBlock x ∅ = x := by
  funext j
  simp [Math30.MatrixBoolean.flipBlock]

lemma c1_flipBlock_insert {n : ℕ} (x : Math30.MatrixBoolean.BooleanInput n)
    (i : Fin n) (A : Finset (Fin n)) (hi : i ∉ A) :
    Math30.MatrixBoolean.flipBlock x (insert i A) =
      Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.flipBlock x A) i := by
  funext j
  simp only [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · by_cases hA : j ∈ A <;> simp [hj, hA]

lemma c1_exists_sensitive_of_flipBlock_ne {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (A : Finset (Fin n)) :
    ∀ x : Math30.MatrixBoolean.BooleanInput n,
      f x ≠ f (Math30.MatrixBoolean.flipBlock x A) →
      ∃ y i, f (Math30.MatrixBoolean.flipBit y i) ≠ f y := by
  classical
  refine Finset.induction_on A ?base ?step
  · intro x hx
    rw [c1_flipBlock_empty] at hx
    exact absurd rfl hx
  · intro i s hi ih x hx
    rw [c1_flipBlock_insert x i s hi] at hx
    by_cases hmid : f (Math30.MatrixBoolean.flipBlock x s) = f x
    · refine ⟨Math30.MatrixBoolean.flipBlock x s, i, ?_⟩
      rw [hmid]
      exact Ne.symm hx
    · exact ih x (Ne.symm hmid)

lemma c1_eq_flipBlock_diff {n : ℕ} (x y : Math30.MatrixBoolean.BooleanInput n) :
    y = Math30.MatrixBoolean.flipBlock x (Finset.univ.filter fun i => x i ≠ y i) := by
  funext j
  simp only [Math30.MatrixBoolean.flipBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hx : x j <;> cases hy : y j <;> simp

lemma c1_exists_sensitivity_maximizer {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) :
    ∃ x : Math30.MatrixBoolean.BooleanInput n,
      Math30.MatrixBoolean.sensitivityAt f x = Math30.MatrixBoolean.sensitivity f := by
  unfold Math30.MatrixBoolean.sensitivity
  have hne : (Finset.univ : Finset (Math30.MatrixBoolean.BooleanInput n)).Nonempty :=
    ⟨Math30.MatrixBoolean.zeroInput n, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup _ hne (Math30.MatrixBoolean.sensitivityAt f)
  exact ⟨x, hx.symm⟩

lemma c1_nonconstant_sensitivity_pos {n : ℕ} {f : Math30.MatrixBoolean.BooleanFunction n}
    (hnc : Math30.MatrixBoolean.Nonconstant f) :
    0 < Math30.MatrixBoolean.sensitivity f := by
  classical
  rcases hnc with ⟨x, y, hxy⟩
  rw [c1_eq_flipBlock_diff x y] at hxy
  obtain ⟨z, i, hzi⟩ := c1_exists_sensitive_of_flipBlock_ne f _ x hxy
  have hpos : 0 < Math30.MatrixBoolean.sensitivityAt f z := by
    unfold Math30.MatrixBoolean.sensitivityAt
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩⟩
  have hle : Math30.MatrixBoolean.sensitivityAt f z ≤ Math30.MatrixBoolean.sensitivity f := by
    unfold Math30.MatrixBoolean.sensitivity
    exact Finset.le_sup (f := Math30.MatrixBoolean.sensitivityAt f) (Finset.mem_univ z)
  exact lt_of_lt_of_le hpos hle

def c1_negOutput {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) :
    Math30.MatrixBoolean.BooleanFunction n :=
  fun x => !(f x)

lemma c1_boolReal_not (b : Bool) :
    Math30.MatrixBoolean.boolReal (!b) = 1 - Math30.MatrixBoolean.boolReal b := by
  cases b <;> simp [Math30.MatrixBoolean.boolReal]

lemma c1_realDegreeAtMost_negOutput {n d : ℕ} {f : Math30.MatrixBoolean.BooleanFunction n}
    (h : Math30.MatrixBoolean.RealDegreeAtMost f d) :
    Math30.MatrixBoolean.RealDegreeAtMost (c1_negOutput f) d := by
  classical
  rcases h with ⟨c, hrep, hdeg⟩
  refine ⟨fun S => if S = ∅ then 1 - c ∅ else -c S, ?_, ?_⟩
  · intro x
    unfold Math30.MatrixBoolean.evalMultilinear
    have hsplit :
        (∑ S : Finset (Fin n), (if S = ∅ then 1 - c ∅ else -c S) *
            ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) =
        1 - ∑ S : Finset (Fin n), c S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i) := by
      have h1 :
          (∑ S : Finset (Fin n), (if S = ∅ then 1 - c ∅ else -c S) *
              ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) =
          (1 - c ∅) * (∏ i ∈ (∅ : Finset (Fin n)), Math30.MatrixBoolean.boolReal (x i)) +
          ∑ S ∈ Finset.univ.erase ∅, (-c S) * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
        simp only [ite_true]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        simp [hne]
      have h2 :
          (∑ S : Finset (Fin n), c S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) =
          c ∅ * (∏ i ∈ (∅ : Finset (Fin n)), Math30.MatrixBoolean.boolReal (x i)) +
          ∑ S ∈ Finset.univ.erase ∅, c S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      rw [h1, h2]
      simp only [Finset.prod_empty, mul_one, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [hsplit]
    have hx := hrep x
    unfold Math30.MatrixBoolean.evalMultilinear at hx
    rw [hx, c1_negOutput, c1_boolReal_not]
  · intro S hS
    have hne : S ≠ ∅ := by
      intro h0
      rw [h0, Finset.card_empty] at hS
      omega
    simp [hne, hdeg S hS]

lemma c1_sensitivityAt_negOutput {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) :
    Math30.MatrixBoolean.sensitivityAt (c1_negOutput f) x =
      Math30.MatrixBoolean.sensitivityAt f x := by
  unfold Math30.MatrixBoolean.sensitivityAt c1_negOutput
  congr 1
  ext i
  simp

lemma c1_sensitivity_negOutput {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) :
    Math30.MatrixBoolean.sensitivity (c1_negOutput f) =
      Math30.MatrixBoolean.sensitivity f := by
  unfold Math30.MatrixBoolean.sensitivity
  congr 1
  funext x
  exact c1_sensitivityAt_negOutput f x

lemma c1_negOutput_involutive {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) :
    c1_negOutput (c1_negOutput f) = f := by
  funext x
  simp [c1_negOutput]

lemma c1_exactRealDegree_negOutput {n d : ℕ} {f : Math30.MatrixBoolean.BooleanFunction n}
    (h : Math30.MatrixBoolean.ExactRealDegree f d) :
    Math30.MatrixBoolean.ExactRealDegree (c1_negOutput f) d := by
  refine ⟨c1_realDegreeAtMost_negOutput h.1, fun e he hdeg => ?_⟩
  have hdeg' := c1_realDegreeAtMost_negOutput hdeg
  rw [c1_negOutput_involutive] at hdeg'
  exact h.2 e he hdeg'

def c1_flipInput {n : ℕ} (A : Finset (Fin n)) (f : Math30.MatrixBoolean.BooleanFunction n) :
    Math30.MatrixBoolean.BooleanFunction n :=
  fun x => f (Math30.MatrixBoolean.flipBlock x A)

lemma c1_sensitivityAt_flipInput {n : ℕ} (A : Finset (Fin n))
    (f : Math30.MatrixBoolean.BooleanFunction n) (x : Math30.MatrixBoolean.BooleanInput n) :
    Math30.MatrixBoolean.sensitivityAt (c1_flipInput A f) x =
      Math30.MatrixBoolean.sensitivityAt f (Math30.MatrixBoolean.flipBlock x A) := by
  unfold Math30.MatrixBoolean.sensitivityAt c1_flipInput
  congr 1
  ext i
  simp [c1_flipBlock_flipBit_comm]

lemma c1_realDegreeAtMost_flipBit {n d : ℕ} {f : Math30.MatrixBoolean.BooleanFunction n}
    (k : Fin n) (h : Math30.MatrixBoolean.RealDegreeAtMost f d) :
    Math30.MatrixBoolean.RealDegreeAtMost (fun x => f (Math30.MatrixBoolean.flipBit x k)) d := by
  classical
  rcases h with ⟨c, hrep, hdeg⟩
  let c' : Math30.MatrixBoolean.MultilinearCoefficients n :=
    fun S => if k ∈ S then -c S else c S + c (insert k S)
  refine ⟨c', ?_, ?_⟩
  · intro x
    have hx := hrep (Math30.MatrixBoolean.flipBit x k)
    rw [← hx]
    unfold Math30.MatrixBoolean.evalMultilinear
    let P0 : Finset (Finset (Fin n)) := Finset.univ.filter fun S => k ∉ S
    let P1 : Finset (Finset (Fin n)) := Finset.univ.filter fun S => k ∈ S
    have hsplit_lhs :
        (∑ S : Finset (Fin n), c' S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) =
        (∑ S ∈ P0, c' S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) +
        (∑ S ∈ P1, c' S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => k ∉ S)]
      simp only [P0, P1, not_not]
    have hsplit_rhs :
        (∑ S : Finset (Fin n), c S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (Math30.MatrixBoolean.flipBit x k i)) =
        (∑ S ∈ P0, c S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (Math30.MatrixBoolean.flipBit x k i)) +
        (∑ S ∈ P1, c S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (Math30.MatrixBoolean.flipBit x k i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => k ∉ S)]
      simp only [P0, P1, not_not]
    have hbij : ∀ g : Finset (Fin n) → ℝ,
        (∑ S ∈ P1, g S) = ∑ T ∈ P0, g (insert k T) := by
      intro g
      refine Finset.sum_nbij' (fun S => S.erase k) (fun T => insert k T) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        simp [P0, Finset.mem_erase]
      · intro T hT
        simp [P1, Finset.mem_insert]
      · intro S hS
        have hkS : k ∈ S := (Finset.mem_filter.mp hS).2
        exact Finset.insert_erase hkS
      · intro T hT
        have hkT : k ∉ T := (Finset.mem_filter.mp hT).2
        exact Finset.erase_insert hkT
      · intro S hS
        have hkS : k ∈ S := (Finset.mem_filter.mp hS).2
        rw [Finset.insert_erase hkS]
    have hprod_not_mem : ∀ T ∈ P0,
        (∏ i ∈ T, Math30.MatrixBoolean.boolReal (Math30.MatrixBoolean.flipBit x k i)) =
        ∏ i ∈ T, Math30.MatrixBoolean.boolReal (x i) := by
      intro T hT
      have hkT : k ∉ T := (Finset.mem_filter.mp hT).2
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k := fun h => hkT (h ▸ hi)
      simp [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock, hik]
    have hprod_insert : ∀ T ∈ P0,
        (∏ i ∈ insert k T, Math30.MatrixBoolean.boolReal (Math30.MatrixBoolean.flipBit x k i)) =
        (1 - Math30.MatrixBoolean.boolReal (x k)) * ∏ i ∈ T, Math30.MatrixBoolean.boolReal (x i) := by
      intro T hT
      have hkT : k ∉ T := (Finset.mem_filter.mp hT).2
      rw [Finset.prod_insert hkT, hprod_not_mem T hT]
      simp [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock, c1_boolReal_not]
    rw [hsplit_lhs, hsplit_rhs, hbij, hbij]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hkT : k ∉ T := (Finset.mem_filter.mp hT).2
    have hkin : k ∈ insert k T := Finset.mem_insert_self k T
    rw [hprod_not_mem T hT, hprod_insert T hT, Finset.prod_insert hkT]
    simp only [c', hkT, hkin, ite_true, ite_false]
    ring
  · intro S hS
    by_cases hkS : k ∈ S
    · simp only [c', hkS, ite_true]
      rw [hdeg S hS, neg_zero]
    · simp only [c', hkS, ite_false]
      have hcard : d < (insert k S).card := by
        rw [Finset.card_insert_of_notMem hkS]
        omega
      rw [hdeg S hS, hdeg (insert k S) hcard, add_zero]

lemma c1_realDegreeAtMost_flipInput {n d : ℕ} (A : Finset (Fin n))
    {f : Math30.MatrixBoolean.BooleanFunction n}
    (h : Math30.MatrixBoolean.RealDegreeAtMost f d) :
    Math30.MatrixBoolean.RealDegreeAtMost (c1_flipInput A f) d := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty =>
    have heq : c1_flipInput ∅ f = f := by
      funext x
      simp [c1_flipInput, c1_flipBlock_empty]
    rw [heq]
    exact h
  | @insert k s hks ih =>
    have heq : c1_flipInput (insert k s) f =
        fun x => c1_flipInput s f (Math30.MatrixBoolean.flipBit x k) := by
      funext x
      simp only [c1_flipInput]
      rw [c1_flipBlock_insert x k s hks, c1_flipBlock_flipBit_comm]
    rw [heq]
    exact c1_realDegreeAtMost_flipBit k (ih h)

lemma c2_flipInput_involutive {n : ℕ} (A : Finset (Fin n))
    (f : Math30.MatrixBoolean.BooleanFunction n) :
    c1_flipInput A (c1_flipInput A f) = f := by
  funext x
  simp only [c1_flipInput, c1_flipBlock_involutive]

def c2_embedInput {m n : ℕ} (e : Fin m ↪ Fin n)
    (y : Math30.MatrixBoolean.BooleanInput m) : Math30.MatrixBoolean.BooleanInput n :=
  fun j => decide (∃ i : Fin m, e i = j ∧ y i = true)

lemma c2_embedInput_apply {m n : ℕ} (e : Fin m ↪ Fin n)
    (y : Math30.MatrixBoolean.BooleanInput m) (i : Fin m) :
    c2_embedInput e y (e i) = y i := by
  unfold c2_embedInput
  cases hy : y i
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro i' hi'
    have hEq : i' = i := e.injective hi'
    subst hEq
    simp [hy]
  · simp only [decide_eq_true_eq]
    exact ⟨i, rfl, hy⟩

lemma c2_embedInput_not_mem {m n : ℕ} (e : Fin m ↪ Fin n)
    (y : Math30.MatrixBoolean.BooleanInput m) {j : Fin n} (hj : ∀ i : Fin m, e i ≠ j) :
    c2_embedInput e y j = false := by
  unfold c2_embedInput
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  intro i hi
  exact absurd hi (hj i)

lemma c2_embedInput_zero {m n : ℕ} (e : Fin m ↪ Fin n) :
    c2_embedInput e (Math30.MatrixBoolean.zeroInput m) = Math30.MatrixBoolean.zeroInput n := by
  funext j
  simp [c2_embedInput, Math30.MatrixBoolean.zeroInput]

lemma c2_embedInput_flipBit_zero {m n : ℕ} (e : Fin m ↪ Fin n) (i : Fin m) :
    c2_embedInput e (Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.zeroInput m) i) =
      Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.zeroInput n) (e i) := by
  funext j
  by_cases hj : j = e i
  · subst hj
    rw [c2_embedInput_apply]
    simp [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
      Math30.MatrixBoolean.zeroInput]
  · by_cases hex : ∃ i' : Fin m, e i' = j
    · rcases hex with ⟨i', rfl⟩
      rw [c2_embedInput_apply]
      have hne : i' ≠ i := fun h => hj (by rw [h])
      simp [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
        Math30.MatrixBoolean.zeroInput, hne, hj]
    · push_neg at hex
      rw [c2_embedInput_not_mem e _ hex]
      simp [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
        Math30.MatrixBoolean.zeroInput, hj]

def c2_restrict {m n : ℕ} (e : Fin m ↪ Fin n)
    (f : Math30.MatrixBoolean.BooleanFunction n) : Math30.MatrixBoolean.BooleanFunction m :=
  fun y => f (c2_embedInput e y)

def c2_IsFullSensitiveAtZero {m : ℕ} (g : Math30.MatrixBoolean.BooleanFunction m) : Prop :=
  g (Math30.MatrixBoolean.zeroInput m) = false ∧
    ∀ i : Fin m, g (Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.zeroInput m) i) = true

lemma c3_boolReal_injective {a b : Bool}
    (h : Math30.MatrixBoolean.boolReal a = Math30.MatrixBoolean.boolReal b) : a = b := by
  cases a <;> cases b <;> simp [Math30.MatrixBoolean.boolReal] at h ⊢

lemma c3_const_of_realDegreeAtMost_zero {n : ℕ} {f : Math30.MatrixBoolean.BooleanFunction n}
    (h : Math30.MatrixBoolean.RealDegreeAtMost f 0) :
    ∀ x y : Math30.MatrixBoolean.BooleanInput n, f x = f y := by
  rcases h with ⟨c, hrep, hdeg⟩
  have heval : ∀ x : Math30.MatrixBoolean.BooleanInput n,
      Math30.MatrixBoolean.evalMultilinear c x = c ∅ := by
    intro x
    unfold Math30.MatrixBoolean.evalMultilinear
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp
    · intro S _ hSne
      have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      rw [hdeg S hpos, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  intro x y
  apply c3_boolReal_injective
  rw [← hrep x, ← hrep y, heval x, heval y]

lemma c3_nonconstant_realDegree_pos {n d : ℕ} {f : Math30.MatrixBoolean.BooleanFunction n}
    (hnc : Math30.MatrixBoolean.Nonconstant f)
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost f d) : 0 < d := by
  by_contra h0
  have hd : d = 0 := by omega
  subst hd
  rcases hnc with ⟨x, y, hxy⟩
  exact hxy (c3_const_of_realDegreeAtMost_zero hdeg x y)

lemma c3_fullSensitive_realDegree_pos {m d : ℕ} {g : Math30.MatrixBoolean.BooleanFunction m}
    (hm : 0 < m) (hfull : c2_IsFullSensitiveAtZero g)
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost g d) : 0 < d := by
  apply c3_nonconstant_realDegree_pos _ hdeg
  refine ⟨Math30.MatrixBoolean.zeroInput m,
    Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.zeroInput m) ⟨0, hm⟩, ?_⟩
  rw [hfull.1, hfull.2 ⟨0, hm⟩]
  simp

lemma c4_evalMultilinear_embedInput {m n : ℕ} (e : Fin m ↪ Fin n)
    (c : Finset (Fin n) → ℝ) (y : Math30.MatrixBoolean.BooleanInput m) :
    Math30.MatrixBoolean.evalMultilinear c (c2_embedInput e y) =
      Math30.MatrixBoolean.evalMultilinear (fun T => c (T.map e)) y := by
  unfold Math30.MatrixBoolean.evalMultilinear
  have hsub : (Finset.univ : Finset (Finset (Fin m))).image (Finset.map e) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun T₁ _ T₂ _ h => Finset.map_injective e h)]
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [c2_embedInput_apply]
  · intro S _ hS
    have hex : ∃ j ∈ S, ∀ i : Fin m, e i ≠ j := by
      by_contra h
      push Not at h
      apply hS
      refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun i => e i ∈ S), Finset.mem_univ _, ?_⟩
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj; obtain ⟨i, hi⟩ := h j hj; exact ⟨i, hi ▸ hj, hi⟩
    obtain ⟨j, hjS, hj⟩ := hex
    have hprod : (∏ k ∈ S, Math30.MatrixBoolean.boolReal (c2_embedInput e y k)) = 0 := by
      refine Finset.prod_eq_zero hjS ?_
      rw [c2_embedInput_not_mem e y hj]
      rfl
    rw [hprod, mul_zero]

lemma c4_realDegreeAtMost_restrict {m n d : ℕ} (e : Fin m ↪ Fin n)
    {f : Math30.MatrixBoolean.BooleanFunction n}
    (h : Math30.MatrixBoolean.RealDegreeAtMost f d) :
    Math30.MatrixBoolean.RealDegreeAtMost (c2_restrict e f) d := by
  rcases h with ⟨c, hrep, hdeg⟩
  refine ⟨fun T => c (T.map e), ?_, ?_⟩
  · intro y
    rw [← c4_evalMultilinear_embedInput e c y]
    exact hrep (c2_embedInput e y)
  · intro T hT
    apply hdeg
    rw [Finset.card_map]
    exact hT

lemma c4_evalMultilinear_flipBlock_zero {m : ℕ} (c : Finset (Fin m) → ℝ)
    (A : Finset (Fin m)) :
    Math30.MatrixBoolean.evalMultilinear c
      (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A) =
      ∑ S ∈ A.powerset, c S := by
  unfold Math30.MatrixBoolean.evalMultilinear
  rw [← Finset.sum_subset (Finset.subset_univ A.powerset)]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    have hprod : (∏ i ∈ S, Math30.MatrixBoolean.boolReal
        (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Math30.MatrixBoolean.flipBlock, Math30.MatrixBoolean.zeroInput, hSA hi,
        ↓reduceIte, Bool.not_false, Math30.MatrixBoolean.boolReal]
    rw [hprod, mul_one]
  · intro S _ hS
    have hnot : ¬ S ⊆ A := fun h => hS (Finset.mem_powerset.mpr h)
    obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hnot
    have hprod : (∏ j ∈ S, Math30.MatrixBoolean.boolReal
        (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A j)) = 0 := by
      refine Finset.prod_eq_zero hiS ?_
      simp only [Math30.MatrixBoolean.flipBlock, Math30.MatrixBoolean.zeroInput, hiA,
        ↓reduceIte, Math30.MatrixBoolean.boolReal, Bool.false_eq_true]
    rw [hprod, mul_zero]

lemma c4_powerset_alt_sum {n : ℕ} (D : Finset (Fin n)) :
    (∑ U ∈ D.powerset, (-1 : ℝ) ^ U.card) = if D = ∅ then 1 else 0 := by
  by_cases hD : D = ∅
  · subst hD
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      ↓reduceIte]
  · simp only [hD, ↓reduceIte]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hD
    let D' := D.erase a
    have hD_eq : insert a D' = D := Finset.insert_erase ha
    have ha' : a ∉ D' := Finset.notMem_erase a D
    rw [← hD_eq, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun U hU => ?_
        have haU : a ∉ U := fun h => ha' (Finset.mem_powerset.mp hU h)
        rw [Finset.card_insert_of_notMem haU, pow_succ]
        ring
      · intro U₁ hU₁ U₂ hU₂ h
        have ha₁ : a ∉ U₁ := fun ha'U => ha' (Finset.mem_powerset.mp hU₁ ha'U)
        have ha₂ : a ∉ U₂ := fun ha'U => ha' (Finset.mem_powerset.mp hU₂ ha'U)
        have := congrArg (fun s => s.erase a) h
        simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    · rw [Finset.disjoint_left]
      intro U hU hUimg
      rcases Finset.mem_image.mp hUimg with ⟨V, _, rfl⟩
      exact ha' (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))

lemma c4_mobius_eval {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n)
    (A : Finset (Fin n)) :
    Math30.MatrixBoolean.evalMultilinear
      (fun S => ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
        Math30.MatrixBoolean.boolReal (f (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) T)))
      (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) A) =
    Math30.MatrixBoolean.boolReal (f (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) A)) := by
  rw [c4_evalMultilinear_flipBlock_zero]
  let g : Finset (Fin n) → ℝ := fun T =>
    Math30.MatrixBoolean.boolReal (f (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) T))
  change (∑ S ∈ A.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * g T) = g A
  have hswap : (∑ S ∈ A.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * g T) =
      ∑ T ∈ A.powerset, (∑ U ∈ (A \ T).powerset, (-1 : ℝ) ^ U.card) * g T := by
    calc (∑ S ∈ A.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * g T)
        = ∑ S ∈ A.powerset, ∑ T ∈ A.powerset,
            if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * g T else 0 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext T
          simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun hTS => ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h => h.2⟩
      _ = ∑ T ∈ A.powerset, ∑ S ∈ A.powerset,
            if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * g T else 0 := Finset.sum_comm
      _ = ∑ T ∈ A.powerset, (∑ U ∈ (A \ T).powerset, (-1 : ℝ) ^ U.card) * g T := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
            exact Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl T)
          · intro S₁ hS₁ S₂ hS₂ h
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
            have h1 : S₁ \ T ∪ T = S₁ := Finset.sdiff_union_of_subset hS₁.2
            have h2 : S₂ \ T ∪ T = S₂ := Finset.sdiff_union_of_subset hS₂.2
            rw [← h1, ← h2, h]
          · intro U hU
            have hUsub : U ⊆ A \ T := Finset.mem_powerset.mp hU
            refine ⟨U ∪ T, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.union_subset (hUsub.trans Finset.sdiff_subset)
                (Finset.mem_powerset.mp hT), Finset.subset_union_right⟩
            · have hdisj : Disjoint U T :=
                Finset.disjoint_of_subset_left hUsub Finset.sdiff_disjoint
              exact Finset.union_sdiff_cancel_right hdisj
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS
            have hcard : (S \ T).card = S.card - T.card := by
              have := Finset.card_sdiff_add_card_eq_card hS.2
              omega
            rw [hcard]
  rw [hswap]
  have hA : A ∈ A.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl A)
  rw [Finset.sum_eq_single A]
  · rw [Finset.sdiff_self, c4_powerset_alt_sum]
    simp only [↓reduceIte, one_mul]
  · intro T hT hTA
    rw [c4_powerset_alt_sum]
    have hne : A \ T ≠ ∅ := by
      intro hemp
      exact hTA (Finset.Subset.antisymm (Finset.mem_powerset.mp hT) (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd hA h

lemma c4_realDegreeAtMost_self {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) :
    Math30.MatrixBoolean.RealDegreeAtMost f n := by
  refine ⟨fun S => ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    Math30.MatrixBoolean.boolReal (f (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) T)),
    ?_, ?_⟩
  · intro x
    let A := Finset.univ.filter (fun i : Fin n => x i = true)
    have hx : x = Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) A := by
      funext i
      simp only [Math30.MatrixBoolean.flipBlock, Math30.MatrixBoolean.zeroInput, A,
        Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_false]
      cases hxi : x i <;> simp
    rw [hx]
    exact c4_mobius_eval f A
  · intro S hS
    have hle : S.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ S
    omega

lemma c4_exists_exactRealDegree {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) :
    ∃ d : ℕ, Math30.MatrixBoolean.ExactRealDegree f d := by
  classical
  have hex : ∃ d : ℕ, Math30.MatrixBoolean.RealDegreeAtMost f d := ⟨n, c4_realDegreeAtMost_self f⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun e he => Nat.find_min hex he⟩

lemma c4_exists_fullSensitive_reduction {n d : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost f d) :
    ∃ g : Math30.MatrixBoolean.BooleanFunction (Math30.MatrixBoolean.sensitivity f),
      c2_IsFullSensitiveAtZero g ∧ Math30.MatrixBoolean.RealDegreeAtMost g d := by
  classical
  obtain ⟨x, hx⟩ := c1_exists_sensitivity_maximizer f
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x i = true)
  have hxA : x = Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) A := by
    funext i
    simp only [Math30.MatrixBoolean.flipBlock, Math30.MatrixBoolean.zeroInput, A,
      Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_false]
    cases hxi : x i <;> simp
  let f1 := c1_flipInput A f
  have hdeg1 : Math30.MatrixBoolean.RealDegreeAtMost f1 d :=
    c1_realDegreeAtMost_flipInput A hdeg
  have hsens1 : Math30.MatrixBoolean.sensitivityAt f1 (Math30.MatrixBoolean.zeroInput n) =
      Math30.MatrixBoolean.sensitivity f := by
    rw [c1_sensitivityAt_flipInput, ← hxA, hx]
  let f2 := if f1 (Math30.MatrixBoolean.zeroInput n) = true then c1_negOutput f1 else f1
  have hf2_zero : f2 (Math30.MatrixBoolean.zeroInput n) = false := by
    dsimp only [f2]
    split_ifs with h
    · simp only [c1_negOutput, h, Bool.not_true]
    · cases h0 : f1 (Math30.MatrixBoolean.zeroInput n)
      · rfl
      · exact absurd h0 h
  have hdeg2 : Math30.MatrixBoolean.RealDegreeAtMost f2 d := by
    dsimp only [f2]
    split_ifs
    · exact c1_realDegreeAtMost_negOutput hdeg1
    · exact hdeg1
  have hsens2 : Math30.MatrixBoolean.sensitivityAt f2 (Math30.MatrixBoolean.zeroInput n) =
      Math30.MatrixBoolean.sensitivity f := by
    dsimp only [f2]
    split_ifs
    · rw [c1_sensitivityAt_negOutput, hsens1]
    · exact hsens1
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n =>
      f2 (Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.zeroInput n) i) ≠
        f2 (Math30.MatrixBoolean.zeroInput n))
  have hScard : S.card = Math30.MatrixBoolean.sensitivity f := by
    simpa only [Math30.MatrixBoolean.sensitivityAt, S] using hsens2
  let eqv : Fin (Math30.MatrixBoolean.sensitivity f) ≃ {i : Fin n // i ∈ S} :=
    (S.equivFin.trans (finCongr hScard)).symm
  let e : Fin (Math30.MatrixBoolean.sensitivity f) ↪ Fin n :=
    eqv.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨c2_restrict e f2, ⟨?_, ?_⟩, c4_realDegreeAtMost_restrict e hdeg2⟩
  · unfold c2_restrict
    rw [c2_embedInput_zero, hf2_zero]
  · intro i
    unfold c2_restrict
    rw [c2_embedInput_flipBit_zero]
    have hiS : e i ∈ S := (eqv i).2
    have hne : f2 (Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.zeroInput n) (e i)) ≠
        f2 (Math30.MatrixBoolean.zeroInput n) := (Finset.mem_filter.mp hiS).2
    rw [hf2_zero] at hne
    cases hval : f2 (Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.zeroInput n) (e i))
    · exact absurd hval hne
    · rfl

lemma c4_target_of_fullSensitive_bound
    (h_norm : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧
      ∀ (m d : ℕ) (g : Math30.MatrixBoolean.BooleanFunction m),
        0 < m → c2_IsFullSensitiveAtZero g → Math30.MatrixBoolean.RealDegreeAtMost g d →
        (m : ℝ) ≤ C * (d : ℝ).rpow (2 - ε)) :
    Math30.MatrixBoolean.Statement20 := by
  rcases h_norm with ⟨C, ε, hC, hε0, hε1, hbound⟩
  refine ⟨C, ε, hC, hε0, hε1, fun n f hnc => ?_⟩
  obtain ⟨d, hdeg_exact⟩ := c4_exists_exactRealDegree f
  refine ⟨d, hdeg_exact, ?_⟩
  have hm_pos : 0 < Math30.MatrixBoolean.sensitivity f :=
    c1_nonconstant_sensitivity_pos hnc
  obtain ⟨g, hfull, hdeg_g⟩ := c4_exists_fullSensitive_reduction f hdeg_exact.1
  exact hbound (Math30.MatrixBoolean.sensitivity f) d g hm_pos hfull hdeg_g

def c5_mobiusCoeff {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) (S : Finset (Fin n)) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    Math30.MatrixBoolean.boolReal (f (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) T))

lemma c5_mobius_eq_of_eval {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n)
    (c : Finset (Fin n) → ℝ)
    (h : ∀ x, Math30.MatrixBoolean.evalMultilinear c x = Math30.MatrixBoolean.boolReal (f x))
    (S : Finset (Fin n)) :
    c5_mobiusCoeff f S = c S := by
  unfold c5_mobiusCoeff
  have h1 : ∀ T ∈ S.powerset,
      (-1 : ℝ) ^ (S.card - T.card) *
        Math30.MatrixBoolean.boolReal (f (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) T)) =
      ∑ U ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (S.card - T.card) * c U else 0 := by
    intro T hT
    rw [← h (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) T),
        c4_evalMultilinear_flipBlock_zero, Finset.mul_sum]
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext U
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hUT => ⟨hUT.trans hTsub, hUT⟩, fun hU => hU.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ U ∈ S.powerset,
      (∑ T ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (S.card - T.card) * c U else 0) =
      if U = S then c U else 0 := by
    intro U hU
    have hUsub : U ⊆ S := Finset.mem_powerset.mp hU
    have hmul : (∑ T ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (S.card - T.card) * c U else 0) =
        (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (S.card - T.card)) * c U := by
      rw [Finset.sum_mul, Finset.sum_filter]
    rw [hmul]
    have hbij : (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (S.card - T.card)) =
        ∑ V ∈ (S \ U).powerset, (-1 : ℝ) ^ V.card := by
      refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hT.2
      · intro T1 hT1 T2 hT2 heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT1 hT2
        have h1' : S \ (S \ T1) = T1 := Finset.sdiff_sdiff_eq_self hT1.1
        have h2' : S \ (S \ T2) = T2 := Finset.sdiff_sdiff_eq_self hT2.1
        rw [← h1', ← h2', heq]
      · intro V hV
        simp only [Finset.mem_powerset] at hV
        have hVS : V ⊆ S := hV.trans Finset.sdiff_subset
        refine ⟨S \ V, ?_, Finset.sdiff_sdiff_eq_self hVS⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro x hx
        rw [Finset.mem_sdiff]
        refine ⟨hUsub hx, ?_⟩
        intro hxV
        exact (Finset.mem_sdiff.mp (hV hxV)).2 hx
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.1]
    rw [hbij, c4_powerset_alt_sum]
    by_cases hUS : U = S
    · subst hUS
      simp only [Finset.sdiff_self, ↓reduceIte, one_mul]
    · have hne : S \ U ≠ ∅ := by
        intro h_empty
        have hSU : S ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp h_empty
        exact hUS (Finset.Subset.antisymm hUsub hSU)
      simp only [hne, ↓reduceIte, zero_mul, hUS]
  rw [Finset.sum_congr rfl h2]
  simp only [Finset.sum_ite_eq', Finset.mem_powerset, Finset.Subset.rfl, ↓reduceIte]

lemma c5_mobius_eq_zero_of_gt {n d : ℕ} {f : Math30.MatrixBoolean.BooleanFunction n}
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost f d) {S : Finset (Fin n)} (hS : d < S.card) :
    c5_mobiusCoeff f S = 0 := by
  rcases hdeg with ⟨c, hc_rep, hc_deg⟩
  rw [c5_mobius_eq_of_eval f c hc_rep S]
  exact hc_deg S hS

lemma c5_mobiusCoeff_int {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) (S : Finset (Fin n)) :
    ∃ k : ℤ, c5_mobiusCoeff f S = (k : ℝ) := by
  unfold c5_mobiusCoeff
  refine ⟨∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) *
    (if f (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) T) = true then 1 else 0), ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  cases f (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput n) T) <;>
    simp only [Math30.MatrixBoolean.boolReal, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, Int.cast_one]

lemma c5_mobius_fullSensitive_low {m : ℕ} {g : Math30.MatrixBoolean.BooleanFunction m}
    (hfull : c2_IsFullSensitiveAtZero g) :
    c5_mobiusCoeff g ∅ = 0 ∧
    (∀ i : Fin m, c5_mobiusCoeff g {i} = 1) ∧
    (∀ i j : Fin m, i ≠ j → c5_mobiusCoeff g {i, j} = -1 ∨ c5_mobiusCoeff g {i, j} = -2) := by
  have hflip0 : Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) ∅ =
      Math30.MatrixBoolean.zeroInput m := by
    funext k
    simp only [Math30.MatrixBoolean.flipBlock, Finset.notMem_empty, ↓reduceIte]
  have hflip1 : ∀ i : Fin m,
      Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) {i} =
      Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.zeroInput m) i := by
    intro i
    funext k
    simp only [Math30.MatrixBoolean.flipBlock, Math30.MatrixBoolean.flipBit, Finset.mem_singleton]
  have h0 : Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) ∅)) = 0 := by
    rw [hflip0, hfull.1]
    rfl
  have h1 : ∀ i : Fin m,
      Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) {i})) = 1 := by
    intro i
    rw [hflip1 i, hfull.2 i]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold c5_mobiusCoeff
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
      pow_zero, one_mul, h0]
  · intro i
    unfold c5_mobiusCoeff
    have hpow1 : ({i} : Finset (Fin m)).powerset = {∅, {i}} := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton, Finset.subset_singleton_iff]
    rw [hpow1]
    have hne : (∅ : Finset (Fin m)) ≠ {i} := (Finset.singleton_ne_empty i).symm
    rw [Finset.sum_pair hne]
    simp only [Finset.card_singleton, Finset.card_empty, Nat.sub_zero, Nat.sub_self,
      pow_one, pow_zero, one_mul, h0, h1 i]
    ring
  · intro i j hij
    unfold c5_mobiusCoeff
    have hpow : ({i, j} : Finset (Fin m)).powerset = {∅, {i}, {j}, {i, j}} := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton, Finset.subset_iff]
      constructor
      · intro hT
        by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
        · right; right; right; ext k; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hk => hT hk, fun hk => hk.elim (fun h => h ▸ hi) (fun h => h ▸ hj)⟩
        · right; left; ext k; simp only [Finset.mem_singleton]
          exact ⟨fun hk => (hT hk).resolve_right (fun h => hj (h ▸ hk)), fun h => h ▸ hi⟩
        · right; right; left; ext k; simp only [Finset.mem_singleton]
          exact ⟨fun hk => (hT hk).resolve_left (fun h => hi (h ▸ hk)), fun h => h ▸ hj⟩
        · left; ext k; simp only [Finset.notMem_empty, iff_false]
          intro hk; exact (hT hk).elim (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk))
      · rintro (rfl | rfl | rfl | rfl) k hk <;> simp only [Finset.notMem_empty, Finset.mem_singleton,
          Finset.mem_insert] at hk ⊢ <;> grind
    rw [hpow]
    have hc2 : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hij
    have hne1 : (∅ : Finset (Fin m)) ∉ ({({i} : Finset (Fin m)), {j}, {i, j}} : Finset (Finset (Fin m))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.singleton_ne_empty i).symm, (Finset.singleton_ne_empty j).symm,
        (Finset.insert_ne_empty i {j}).symm⟩
    have hne2 : ({i} : Finset (Fin m)) ∉ ({({j} : Finset (Fin m)), {i, j}} : Finset (Finset (Fin m))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · intro h; exact hij (Finset.singleton_injective h)
      · intro h
        have : j ∈ ({i} : Finset (Fin m)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        exact hij (Finset.mem_singleton.mp this).symm
    have hne3 : ({j} : Finset (Fin m)) ∉ ({({i, j} : Finset (Fin m))} : Finset (Finset (Fin m))) := by
      simp only [Finset.mem_singleton]
      intro h
      have : i ∈ ({j} : Finset (Fin m)) := h ▸ Finset.mem_insert_self i {j}
      exact hij (Finset.mem_singleton.mp this)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
    simp only [hc2, Finset.card_empty, Finset.card_singleton, Nat.sub_zero, Nat.sub_self,
      show 2 - 1 = 1 by rfl, pow_one, pow_zero, one_mul, h0, h1 i, h1 j]
    cases g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) {i, j})
    · right; simp only [Math30.MatrixBoolean.boolReal, Bool.false_eq_true, ↓reduceIte]; ring
    · left; simp only [Math30.MatrixBoolean.boolReal, ↓reduceIte]; ring

lemma c5_toy_fullSensitive_deg2_le_three {m : ℕ} {g : Math30.MatrixBoolean.BooleanFunction m}
    (hfull : c2_IsFullSensitiveAtZero g) (hdeg : Math30.MatrixBoolean.RealDegreeAtMost g 2) :
    m ≤ 3 := by
  by_contra hm
  push Not at hm
  obtain ⟨hc0, hc1, hc2⟩ := c5_mobius_fullSensitive_low hfull
  have hpair_val : ∀ S : Finset (Fin m), S.card = 2 →
      c5_mobiusCoeff g S = -1 ∨ c5_mobiusCoeff g S = -2 := by
    intro S hS
    rcases Finset.card_eq_two.mp hS with ⟨i, j, hij, rfl⟩
    exact hc2 i j hij
  have heval_nonneg : ∀ A : Finset (Fin m),
      0 ≤ (A.card : ℝ) + ∑ S ∈ A.powersetCard 2, c5_mobiusCoeff g S := by
    intro A
    have hnonneg : 0 ≤ Math30.MatrixBoolean.boolReal
        (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A)) := by
      cases g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A) <;>
        simp only [Math30.MatrixBoolean.boolReal, Bool.false_eq_true, ↓reduceIte] <;> norm_num
    have hmob : Math30.MatrixBoolean.boolReal
        (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A)) =
        ∑ S ∈ A.powerset, c5_mobiusCoeff g S := by
      rw [← c4_mobius_eval g A, c4_evalMultilinear_flipBlock_zero]
      rfl
    have hsum_split : ∑ S ∈ A.powerset, c5_mobiusCoeff g S =
        (A.card : ℝ) + ∑ S ∈ A.powersetCard 2, c5_mobiusCoeff g S := by
      have hsub : ∑ S ∈ A.powerset, c5_mobiusCoeff g S =
          ∑ S ∈ A.powerset.filter (fun S => S.card ≤ 2), c5_mobiusCoeff g S := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun S _ hS => ?_)
        simp only [Finset.mem_filter, not_and, not_le] at hS
        have hgt : 2 < S.card := hS (by assumption)
        exact c5_mobius_eq_zero_of_gt hdeg hgt
      rw [hsub]
      have hpart : A.powerset.filter (fun S => S.card ≤ 2) =
          (A.powersetCard 0 ∪ A.powersetCard 1) ∪ A.powersetCard 2 := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hSA, hcard⟩
          have : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
          rcases this with h | h | h
          · left; left; exact ⟨hSA, h⟩
          · left; right; exact ⟨hSA, h⟩
          · right; exact ⟨hSA, h⟩
        · rintro ((⟨hSA, h⟩ | ⟨hSA, h⟩) | ⟨hSA, h⟩) <;> exact ⟨hSA, by omega⟩
      have hd01 : Disjoint (A.powersetCard 0) (A.powersetCard 1) := by
        rw [Finset.disjoint_left]
        intro S h0 h1
        have c0 := (Finset.mem_powersetCard.mp h0).2
        have c1 := (Finset.mem_powersetCard.mp h1).2
        omega
      have hd012 : Disjoint (A.powersetCard 0 ∪ A.powersetCard 1) (A.powersetCard 2) := by
        rw [Finset.disjoint_left]
        intro S h01 h2
        have c2 := (Finset.mem_powersetCard.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have c0 := (Finset.mem_powersetCard.mp h0).2; omega
        · have c1 := (Finset.mem_powersetCard.mp h1).2; omega
      rw [hpart, Finset.sum_union hd012, Finset.sum_union hd01]
      have hs0 : ∑ S ∈ A.powersetCard 0, c5_mobiusCoeff g S = 0 := by
        refine Finset.sum_eq_zero (fun S hS => ?_)
        have hSc : S = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hS).2
        rw [hSc, hc0]
      have hs1 : ∑ S ∈ A.powersetCard 1, c5_mobiusCoeff g S = (A.card : ℝ) := by
        have h1eq : ∑ S ∈ A.powersetCard 1, c5_mobiusCoeff g S = ∑ _S ∈ A.powersetCard 1, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun S hS => ?_)
          rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2 with ⟨i, rfl⟩
          exact hc1 i
        rw [h1eq, Finset.sum_const, Finset.card_powersetCard, Nat.choose_one_right, nsmul_eq_mul, mul_one]
      rw [hs0, hs1, zero_add]
    rw [← hsum_split, ← hmob]
    exact hnonneg
  have hall_neg1 : ∀ S : Finset (Fin m), S.card = 2 → c5_mobiusCoeff g S = -1 := by
    intro S0 hS0
    rcases hpair_val S0 hS0 with h | h2
    · exact h
    · exfalso
      have hlt : S0.card < (Finset.univ : Finset (Fin m)).card := by
        rw [hS0, Finset.card_univ, Fintype.card_fin]
        omega
      have hss : ∃ k : Fin m, k ∉ S0 := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin m)) ⊆ S0 := fun k _ => hall k
        have := Finset.card_le_card hsub
        omega
      rcases hss with ⟨k, hk⟩
      let A : Finset (Fin m) := insert k S0
      have hAcard : A.card = 3 := by
        rw [Finset.card_insert_of_notMem hk, hS0]
      have hS0A : S0 ∈ A.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨Finset.subset_insert k S0, hS0⟩
      have hbound := heval_nonneg A
      have hsum_le : ∑ S ∈ A.powersetCard 2, c5_mobiusCoeff g S ≤ -4 := by
        rw [← Finset.add_sum_erase _ _ hS0A, h2]
        have herase_le : ∑ S ∈ (A.powersetCard 2).erase S0, c5_mobiusCoeff g S ≤
            ∑ _S ∈ (A.powersetCard 2).erase S0, (-1 : ℝ) := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          have hSc : S.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_of_mem_erase hS)).2
          rcases hpair_val S hSc with hv | hv <;> linarith
        have hcard_erase : ((A.powersetCard 2).erase S0).card = 2 := by
          rw [Finset.card_erase_of_mem hS0A, Finset.card_powersetCard, hAcard]
          decide
        rw [Finset.sum_const, hcard_erase] at herase_le
        norm_num at herase_le
        linarith
      rw [hAcard] at hbound
      norm_num at hbound
      linarith
  have huniv := heval_nonneg Finset.univ
  have hsum_univ : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, c5_mobiusCoeff g S =
      -((m.choose 2 : ℕ) : ℝ) := by
    have h1 : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, c5_mobiusCoeff g S =
        ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, (-1 : ℝ) := by
      refine Finset.sum_congr rfl (fun S hS => hall_neg1 S (Finset.mem_powersetCard.mp hS).2)
    rw [h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_univ, Finset.card_univ, Fintype.card_fin] at huniv
  have hchoose_gt : m < m.choose 2 := by
    rw [Nat.choose_two_right]
    have hm1 : 3 ≤ m - 1 := by omega
    have hmul : 3 * m ≤ m * (m - 1) := by
      rw [Nat.mul_comm 3 m]
      exact Nat.mul_le_mul_left m hm1
    omega
  have hchoose_gt_real : (m : ℝ) < (m.choose 2 : ℝ) := Nat.cast_lt.mpr hchoose_gt
  linarith

lemma c5_deriv_degree_drop {m d : ℕ} {g : Math30.MatrixBoolean.BooleanFunction m}
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost g d) (i : Fin m) :
    ∀ A : Finset (Fin m), i ∉ A →
      Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) (insert i A))) -
      Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A)) =
      ∑ S ∈ A.powerset.filter (fun S => S.card + 1 ≤ d), c5_mobiusCoeff g (insert i S) := by
  intro A hiA
  have heval : ∀ B : Finset (Fin m),
      Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) B)) =
      ∑ S ∈ B.powerset, c5_mobiusCoeff g S := by
    intro B
    rw [← c4_mobius_eval g B, c4_evalMultilinear_flipBlock_zero]
    rfl
  rw [heval (insert i A), heval A, Finset.powerset_insert]
  have hdisj : Disjoint A.powerset (A.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
    have hsub : insert i S ⊆ A := Finset.mem_powerset.mp hT1
    exact hiA (hsub (Finset.mem_insert_self i S))
  rw [Finset.sum_union hdisj, add_sub_cancel_left]
  have hinj : Set.InjOn (insert i) (A.powerset : Set (Finset (Fin m))) := by
    intro S1 hS1 S2 hS2 heq
    have hi1 : i ∉ S1 := fun h => hiA (Finset.mem_powerset.mp hS1 h)
    have hi2 : i ∉ S2 := fun h => hiA (Finset.mem_powerset.mp hS2 h)
    have := congrArg (fun T => T.erase i) heq
    simpa only [Finset.erase_insert hi1, Finset.erase_insert hi2] using this
  rw [Finset.sum_image hinj]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun S hS hnot => ?_)
  have hiS : i ∉ S := fun h => hiA (Finset.mem_powerset.mp hS h)
  simp only [Finset.mem_filter, hS, true_and, not_le] at hnot
  have hgt : d < (insert i S).card := by
    rw [Finset.card_insert_of_notMem hiS]
    exact hnot
  exact c5_mobius_eq_zero_of_gt hdeg hgt

lemma c5_deriv_range {m : ℕ} (g : Math30.MatrixBoolean.BooleanFunction m) (i : Fin m) (A : Finset (Fin m)) :
    let d := Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) (insert i A))) -
             Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A))
    d = -1 ∨ d = 0 ∨ d = 1 := by
  dsimp only
  cases g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) (insert i A)) <;>
  cases g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A) <;>
    simp only [Math30.MatrixBoolean.boolReal, Bool.false_eq_true, ↓reduceIte] <;>
    norm_num

lemma c6_boolReal_mul_self (b : Bool) :
    Math30.MatrixBoolean.boolReal b * Math30.MatrixBoolean.boolReal b =
    Math30.MatrixBoolean.boolReal b := by
  cases b <;> simp only [Math30.MatrixBoolean.boolReal, reduceCtorEq, ↓reduceIte, mul_one, mul_zero]

lemma c6_prod_boolReal_mul {m : ℕ} (S T : Finset (Fin m))
    (x : Math30.MatrixBoolean.BooleanInput m) :
    (∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) *
      (∏ i ∈ T, Math30.MatrixBoolean.boolReal (x i)) =
    ∏ i ∈ S ∪ T, Math30.MatrixBoolean.boolReal (x i) := by
  rw [← Finset.prod_union_inter]
  have hsub : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [← Finset.prod_sdiff hsub]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hsq : ∏ i ∈ S ∩ T,
      (Math30.MatrixBoolean.boolReal (x i) * Math30.MatrixBoolean.boolReal (x i)) =
      ∏ i ∈ S ∩ T, Math30.MatrixBoolean.boolReal (x i) :=
    Finset.prod_congr rfl fun i _ => c6_boolReal_mul_self (x i)
  rw [hsq]

lemma c6_evalMultilinear_mul_union {m : ℕ} (a b : Finset (Fin m) → ℝ)
    (x : Math30.MatrixBoolean.BooleanInput m) :
    Math30.MatrixBoolean.evalMultilinear a x * Math30.MatrixBoolean.evalMultilinear b x =
    Math30.MatrixBoolean.evalMultilinear
      (fun U => ∑ S ∈ U.powerset, ∑ T ∈ U.powerset.filter (fun T => S ∪ T = U), a S * b T) x := by
  simp only [Math30.MatrixBoolean.evalMultilinear, Finset.sum_mul_sum]
  have hterm : ∀ S T : Finset (Fin m),
      (a S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) *
        (b T * ∏ i ∈ T, Math30.MatrixBoolean.boolReal (x i)) =
      (a S * b T) * ∏ i ∈ S ∪ T, Math30.MatrixBoolean.boolReal (x i) := by
    intro S T
    calc (a S * ∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) *
          (b T * ∏ i ∈ T, Math30.MatrixBoolean.boolReal (x i))
        = (a S * b T) * ((∏ i ∈ S, Math30.MatrixBoolean.boolReal (x i)) *
            (∏ i ∈ T, Math30.MatrixBoolean.boolReal (x i))) := by ring
      _ = (a S * b T) * ∏ i ∈ S ∪ T, Math30.MatrixBoolean.boolReal (x i) := by
            rw [c6_prod_boolReal_mul]
  simp_rw [hterm]
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Finset (Fin m))))
      (g := fun p : Finset (Fin m) × Finset (Fin m) => p.1 ∪ p.2)
      (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun U _ => ?_
  have h1 : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Finset (Fin m) × Finset (Fin m) => p.1 ∪ p.2 = U),
      a p.1 * b p.2 * ∏ i ∈ p.1 ∪ p.2, Math30.MatrixBoolean.boolReal (x i) =
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Finset (Fin m) × Finset (Fin m) => p.1 ∪ p.2 = U),
        a p.1 * b p.2) * ∏ i ∈ U, Math30.MatrixBoolean.boolReal (x i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hU : p.1 ∪ p.2 = U := (Finset.mem_filter.mp hp).2
    rw [hU]
  rw [h1]
  congr 1
  rw [Finset.sum_filter, Finset.sum_product]
  have hS : ∀ S : Finset (Fin m),
      (∑ T : Finset (Fin m), if S ∪ T = U then a S * b T else 0) =
      if S ∈ U.powerset then ∑ T ∈ U.powerset.filter (fun T => S ∪ T = U), a S * b T else 0 := by
    intro S
    split_ifs with hSU
    · rw [Finset.sum_filter]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
      have hne : S ∪ T ≠ U := by
        intro hEq
        apply hT
        rw [Finset.mem_powerset, ← hEq]
        exact Finset.subset_union_right
      simp only [hne, ↓reduceIte]
    · refine Finset.sum_eq_zero fun T _ => ?_
      have hne : S ∪ T ≠ U := by
        intro hEq
        apply hSU
        rw [Finset.mem_powerset, ← hEq]
        exact Finset.subset_union_left
      simp only [hne, ↓reduceIte]
  simp_rw [hS, Finset.sum_ite_mem, Finset.univ_inter]

lemma c6_evalMultilinear_mobius {m : ℕ} (g : Math30.MatrixBoolean.BooleanFunction m)
    (x : Math30.MatrixBoolean.BooleanInput m) :
    Math30.MatrixBoolean.evalMultilinear (c5_mobiusCoeff g) x =
    Math30.MatrixBoolean.boolReal (g x) := by
  let A : Finset (Fin m) := Finset.univ.filter (fun i => x i = true)
  have hx : Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A = x := by
    funext i
    simp only [A, Math30.MatrixBoolean.flipBlock, Math30.MatrixBoolean.zeroInput,
      Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_false]
    cases x i <;> rfl
  rw [← hx]
  exact c4_mobius_eval g A

lemma c6_mobius_union_conv_zero {m d : ℕ} {g : Math30.MatrixBoolean.BooleanFunction m}
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost g d) {U : Finset (Fin m)} (hU : d < U.card) :
    (∑ S ∈ U.powerset, ∑ T ∈ U.powerset.filter (fun T => S ∪ T = U),
        c5_mobiusCoeff g S * c5_mobiusCoeff g T) = 0 := by
  let conv : Finset (Fin m) → ℝ :=
    fun W => ∑ S ∈ W.powerset, ∑ T ∈ W.powerset.filter (fun T => S ∪ T = W),
      c5_mobiusCoeff g S * c5_mobiusCoeff g T
  have heval : ∀ x : Math30.MatrixBoolean.BooleanInput m,
      Math30.MatrixBoolean.evalMultilinear conv x = Math30.MatrixBoolean.boolReal (g x) := by
    intro x
    rw [← c6_evalMultilinear_mul_union (c5_mobiusCoeff g) (c5_mobiusCoeff g) x,
        c6_evalMultilinear_mobius g x, c6_boolReal_mul_self]
  have hEq : c5_mobiusCoeff g U = conv U := c5_mobius_eq_of_eval g conv heval U
  change conv U = 0
  rw [← hEq]
  exact c5_mobius_eq_zero_of_gt hdeg hU

lemma c6_symm_sum_bounds {m : ℕ} (g : Math30.MatrixBoolean.BooleanFunction m) (k : ℕ) :
    0 ≤ (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          Math30.MatrixBoolean.boolReal
            (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A))) ∧
    (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          Math30.MatrixBoolean.boolReal
            (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A))) ≤
      (m.choose k : ℝ) := by
  constructor
  · refine Finset.sum_nonneg fun A _ => ?_
    cases g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A) <;>
      simp only [Math30.MatrixBoolean.boolReal, reduceCtorEq, ↓reduceIte, le_refl, zero_le_one]
  · calc (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            Math30.MatrixBoolean.boolReal
              (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A)))
        ≤ ∑ _A ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun A _ => ?_
          cases g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A) <;>
            simp only [Math30.MatrixBoolean.boolReal, reduceCtorEq, ↓reduceIte, le_refl, zero_le_one]
      _ = (m.choose k : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin]

noncomputable def c7_choosePoly (j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((j.factorial : ℝ)⁻¹) *
    ∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℝ))

lemma c7_choosePoly_natDegree (j : ℕ) : (c7_choosePoly j).natDegree ≤ j := by
  unfold c7_choosePoly
  calc (Polynomial.C ((j.factorial : ℝ)⁻¹) *
          ∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℝ))).natDegree
      ≤ (Polynomial.C ((j.factorial : ℝ)⁻¹)).natDegree +
          (∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℝ))).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + ∑ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℝ)).natDegree := by
        rw [Polynomial.natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) _
    _ ≤ j := by
        simp only [zero_add, Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one, le_refl]

lemma c7_prod_sub_eq_descFactorial (k j : ℕ) (hjk : j ≤ k) :
    (∏ r ∈ Finset.range j, ((k : ℝ) - (r : ℝ))) = (k.descFactorial j : ℝ) := by
  induction j with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, Nat.descFactorial_zero, Nat.cast_one]
  | succ j ih =>
    rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, ih (Nat.le_of_succ_le hjk),
      Nat.cast_sub (Nat.le_of_succ_le hjk)]
    ring

lemma c7_choosePoly_eval_nat (j k : ℕ) :
    (c7_choosePoly j).eval (k : ℝ) = (k.choose j : ℝ) := by
  unfold c7_choosePoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases h : k < j
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (k : ℝ)), mul_zero,
      Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
  · have hjk : j ≤ k := Nat.le_of_not_lt h
    rw [c7_prod_sub_eq_descFactorial k j hjk, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hfac]

lemma c7_card_powersetCard_superset {m : ℕ} (S : Finset (Fin m)) (k : ℕ) (hSk : S.card ≤ k) :
    (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun A => S ⊆ A)).card =
      (m - S.card).choose (k - S.card) := by
  have hcard : (Sᶜ : Finset (Fin m)).card = m - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [← hcard, ← Finset.card_powersetCard (k - S.card) Sᶜ]
  symm
  refine Finset.card_bij (fun B _ => S ∪ B) ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hdisj : Disjoint S B := Finset.disjoint_left.mpr (fun x hxS hxB =>
      (Finset.mem_compl.mp (hB.1 hxB)) hxS)
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hB.2]
    omega
  · intro B₁ hB₁ B₂ hB₂ heq
    rw [Finset.mem_powersetCard] at hB₁ hB₂
    have hd1 : Disjoint S B₁ := Finset.disjoint_left.mpr (fun x hxS hxB =>
      (Finset.mem_compl.mp (hB₁.1 hxB)) hxS)
    have hd2 : Disjoint S B₂ := Finset.disjoint_left.mpr (fun x hxS hxB =>
      (Finset.mem_compl.mp (hB₂.1 hxB)) hxS)
    ext x
    constructor
    · intro hx
      have hxU : x ∈ S ∪ B₂ := heq ▸ Finset.mem_union_right S hx
      rcases Finset.mem_union.mp hxU with hxS | hxB₂
      · exact False.elim (Finset.disjoint_left.mp hd1 hxS hx)
      · exact hxB₂
    · intro hx
      have hxU : x ∈ S ∪ B₁ := heq.symm ▸ Finset.mem_union_right S hx
      rcases Finset.mem_union.mp hxU with hxS | hxB₁
      · exact False.elim (Finset.disjoint_left.mp hd2 hxS hx)
      · exact hxB₁
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
    refine ⟨A \ S, ?_, Finset.union_sdiff_of_subset hA.2⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_compl.mpr hx.2
    · rw [Finset.card_sdiff_of_subset hA.2, hA.1.2]

lemma c7_symm_sum_eq_mobius {m d : ℕ} {g : Math30.MatrixBoolean.BooleanFunction m}
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost g d) (k : ℕ) :
    (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A))) =
    ∑ j ∈ Finset.range (min d m + 1),
      ((m - j).choose (k - j) : ℝ) *
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
          if j ≤ k then c5_mobiusCoeff g S else 0 := by
  have hstep1 :
      (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A))) =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ∑ S ∈ A.powerset, c5_mobiusCoeff g S := by
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [← c6_evalMultilinear_mobius g, c4_evalMultilinear_flipBlock_zero]
  rw [hstep1]
  have hstep2 :
      (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ∑ S ∈ A.powerset, c5_mobiusCoeff g S) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))),
        (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun A => S ⊆ A)).card *
          c5_mobiusCoeff g S := by
    calc (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            ∑ S ∈ A.powerset, c5_mobiusCoeff g S)
        = ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))),
              if S ⊆ A then c5_mobiusCoeff g S else 0 := by
          refine Finset.sum_congr rfl (fun A _ => ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext S
          simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))),
            ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
              if S ⊆ A then c5_mobiusCoeff g S else 0 := Finset.sum_comm
      _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))),
            (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun A => S ⊆ A)).card *
              c5_mobiusCoeff g S := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hstep2]
  have hpart :
      (Finset.univ : Finset (Finset (Fin m))) =
        (Finset.range (m + 1)).biUnion (fun j => (Finset.univ : Finset (Fin m)).powersetCard j) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    refine ⟨S.card, ?_, rfl⟩
    have hle : S.card ≤ m := by
      calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S
        _ = m := Fintype.card_fin m
    omega
  rw [hpart, Finset.sum_biUnion]
  · have hsplit :
        (∑ j ∈ Finset.range (m + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
            (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun A => S ⊆ A)).card *
              c5_mobiusCoeff g S) =
        ∑ j ∈ Finset.range (min d m + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
            (((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun A => S ⊆ A)).card *
              c5_mobiusCoeff g S := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      · intro j hjm hjmin
        rw [Finset.mem_range] at hjm hjmin
        refine Finset.sum_eq_zero (fun S hS => ?_)
        rw [Finset.mem_powersetCard] at hS
        have hgt : d < S.card := by omega
        rw [c5_mobius_eq_zero_of_gt hdeg hgt, mul_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Finset.mem_powersetCard] at hS
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte]
      rw [c7_card_powersetCard_superset S k (by omega), hS.2]
    · simp only [hjk, ↓reduceIte, mul_zero]
      have hempty : ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun A => S ⊆ A) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A hA hSA
        rw [Finset.mem_powersetCard] at hA
        have hle := Finset.card_le_card hSA
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

lemma c7_exists_symmPoly {m d : ℕ} {g : Math30.MatrixBoolean.BooleanFunction m}
    (hm : 0 < m) (hfull : c2_IsFullSensitiveAtZero g)
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost g d) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ d ∧ Q.eval 0 = 0 ∧ Q.eval 1 = 1 ∧
      ∀ k : ℕ, k ≤ m → 0 ≤ Q.eval (k : ℝ) ∧ Q.eval (k : ℝ) ≤ 1 := by
  let a : ℕ → ℝ := fun j =>
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, c5_mobiusCoeff g S) / (m.choose j : ℝ)
  let Q : Polynomial ℝ := ∑ j ∈ Finset.range (min d m + 1), Polynomial.C (a j) * c7_choosePoly j
  have hQ_eval : ∀ k : ℕ, k ≤ m →
      (m.choose k : ℝ) * Q.eval (k : ℝ) =
        ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A)) := by
    intro k _
    rw [c7_symm_sum_eq_mobius hdeg k]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      c7_choosePoly_eval_nat]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjm : j ≤ m := by
      have hj' := Finset.mem_range.mp hj
      omega
    by_cases hjk : j ≤ k
    · simp only [hjk, ↓reduceIte]
      have hmj_pos : (m.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
      have hcomb : (m.choose k : ℝ) * (k.choose j : ℝ) = (m.choose j : ℝ) * ((m - j).choose (k - j) : ℝ) := by
        exact_mod_cast Nat.choose_mul hjk
      dsimp only [a]
      calc (m.choose k : ℝ) *
              ((∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, c5_mobiusCoeff g S) / (m.choose j : ℝ) *
                (k.choose j : ℝ))
          = ((m.choose k : ℝ) * (k.choose j : ℝ)) / (m.choose j : ℝ) *
              ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, c5_mobiusCoeff g S := by ring
        _ = ((m.choose j : ℝ) * ((m - j).choose (k - j) : ℝ)) / (m.choose j : ℝ) *
              ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, c5_mobiusCoeff g S := by rw [hcomb]
        _ = ((m - j).choose (k - j) : ℝ) *
              ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, c5_mobiusCoeff g S := by
            field_simp [hmj_pos]
    · simp only [hjk, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      have hlt : k < j := Nat.lt_of_not_ge hjk
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, mul_zero]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
    have hjd : j ≤ d := by
      have hj' := Finset.mem_range.mp hj
      omega
    calc (Polynomial.C (a j) * c7_choosePoly j).natDegree
        ≤ (Polynomial.C (a j)).natDegree + (c7_choosePoly j).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left (c7_choosePoly_natDegree j) 0
      _ ≤ d := by omega
  · have h0 := hQ_eval 0 (Nat.zero_le m)
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero] at h0
    rw [h0, Finset.powersetCard_zero, Finset.sum_singleton, ← c6_evalMultilinear_mobius g,
      c4_evalMultilinear_flipBlock_zero, Finset.powerset_empty, Finset.sum_singleton]
    exact (c5_mobius_fullSensitive_low hfull).1
  · have h1 := hQ_eval 1 hm
    rw [Nat.choose_one_right, Nat.cast_one] at h1
    have hlow := c5_mobius_fullSensitive_low hfull
    have hsum1 :
        (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 1,
          Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A))) =
        (m : ℝ) := by
      have hcard1 :
          (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 1,
            Math30.MatrixBoolean.boolReal (g (Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.zeroInput m) A))) =
          ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard 1, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun A hA => ?_)
        rw [Finset.mem_powersetCard] at hA
        rcases Finset.card_eq_one.mp hA.2 with ⟨i, rfl⟩
        rw [← c6_evalMultilinear_mobius g, c4_evalMultilinear_flipBlock_zero]
        have hps : ({i} : Finset (Fin m)).powerset = {∅, {i}} := by
          ext S
          simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
            Finset.subset_singleton_iff]
        rw [hps, Finset.sum_pair (Finset.singleton_ne_empty i).symm, hlow.1, hlow.2.1 i, zero_add]
      rw [hcard1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Nat.choose_one_right, nsmul_eq_mul, mul_one]
    rw [hsum1] at h1
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    exact mul_left_cancel₀ hm_ne (by linarith)
  · intro k hkm
    have hk := hQ_eval k hkm
    have hbd := c6_symm_sum_bounds g k
    have hpos : (0 : ℝ) < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
    constructor
    · nlinarith [hbd.1]
    · nlinarith [hbd.2]

noncomputable def c7_chebT : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.C 2 * Polynomial.X * c7_chebT (n + 1) - c7_chebT n

noncomputable def c7_chebU : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.C 2 * Polynomial.X
  | n + 2 => Polynomial.C 2 * Polynomial.X * c7_chebU (n + 1) - c7_chebU n

lemma c7_chebT_eval_cos (j : ℕ) (θ : ℝ) :
    (c7_chebT j).eval (Real.cos θ) = Real.cos ((j : ℝ) * θ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp only [c7_chebT, Polynomial.eval_one, Nat.cast_zero, zero_mul, Real.cos_zero]
  | one => simp only [c7_chebT, Polynomial.eval_X, Nat.cast_one, one_mul]
  | more n ih0 ih1 =>
    simp only [c7_chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ih0, ih1]
    have h1 : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

lemma c7_chebT_abs_le_one (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(c7_chebT j).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, c7_chebT_eval_cos]
  exact Real.abs_cos_le_one _

lemma c7_chebU_sub (n : ℕ) :
    c7_chebU (n + 2) - c7_chebU n = Polynomial.C 2 * c7_chebT (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h2 : (Polynomial.C (2 : ℝ) : Polynomial ℝ) = 2 := map_ofNat Polynomial.C 2
    simp only [c7_chebU, c7_chebT, h2]
    ring
  | one =>
    have h2 : (Polynomial.C (2 : ℝ) : Polynomial ℝ) = 2 := map_ofNat Polynomial.C 2
    simp only [c7_chebU, c7_chebT, h2]
    ring
  | more n ih0 ih1 =>
    have hU : c7_chebU (n + 4) = Polynomial.C 2 * Polynomial.X * c7_chebU (n + 3) - c7_chebU (n + 2) := rfl
    have hU2 : c7_chebU (n + 2) = Polynomial.C 2 * Polynomial.X * c7_chebU (n + 1) - c7_chebU n := rfl
    have hT : c7_chebT (n + 4) = Polynomial.C 2 * Polynomial.X * c7_chebT (n + 3) - c7_chebT (n + 2) := rfl
    rw [hU, hT]
    calc Polynomial.C 2 * Polynomial.X * c7_chebU (n + 3) - c7_chebU (n + 2) - c7_chebU (n + 2)
        = Polynomial.C 2 * Polynomial.X * (c7_chebU (n + 3) - c7_chebU (n + 1)) -
            (c7_chebU (n + 2) - c7_chebU n) := by
          rw [hU2]; ring
      _ = Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * c7_chebT (n + 3)) -
            Polynomial.C 2 * c7_chebT (n + 2) := by
          rw [ih1, ih0]
      _ = Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X * c7_chebT (n + 3) - c7_chebT (n + 2)) := by
          ring

lemma c7_chebT_deriv (n : ℕ) :
    (c7_chebT (n + 1)).derivative = Polynomial.C ((n + 1 : ℕ) : ℝ) * c7_chebU n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [c7_chebT, c7_chebU, Polynomial.derivative_X, mul_one]
    norm_num
  | one =>
    have h2 : c7_chebT 2 = Polynomial.C 2 * Polynomial.X * Polynomial.X - 1 := rfl
    have hU1 : c7_chebU 1 = Polynomial.C 2 * Polynomial.X := rfl
    rw [h2, hU1]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_one, zero_mul, zero_add, mul_one, sub_zero]
    have hC : Polynomial.C ((1 + 1 : ℕ) : ℝ) = Polynomial.C 2 := by norm_num
    have h2eq : (Polynomial.C 2 : Polynomial ℝ) = 2 := map_ofNat Polynomial.C 2
    rw [hC, h2eq]
    ring
  | more n ih0 ih1 =>
    have hT : c7_chebT (n + 3) = Polynomial.C 2 * Polynomial.X * c7_chebT (n + 2) - c7_chebT (n + 1) := rfl
    have hU : c7_chebU (n + 2) = Polynomial.C 2 * Polynomial.X * c7_chebU (n + 1) - c7_chebU n := rfl
    have hsub := c7_chebU_sub n
    rw [hT]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one, ih0, ih1]
    have hC1 : Polynomial.C ((n + 2 + 1 : ℕ) : ℝ) = Polynomial.C ((n + 1 + 1 : ℕ) : ℝ) + 1 := by
      rw [← map_one Polynomial.C, ← map_add]
      congr 1
      push_cast
      ring
    have hC2 : Polynomial.C ((n + 1 + 1 : ℕ) : ℝ) = Polynomial.C ((n + 1 : ℕ) : ℝ) + 1 := by
      rw [← map_one Polynomial.C, ← map_add]
      congr 1
      push_cast
      ring
    have h2T : Polynomial.C 2 * c7_chebT (n + 2) = c7_chebU (n + 2) - c7_chebU n := hsub.symm
    have h2XU : Polynomial.C 2 * Polynomial.X * c7_chebU (n + 1) = c7_chebU (n + 2) + c7_chebU n := by
      rw [hU]; ring
    calc Polynomial.C 2 * c7_chebT (n + 2) +
            Polynomial.C 2 * Polynomial.X * (Polynomial.C ((n + 1 + 1 : ℕ) : ℝ) * c7_chebU (n + 1)) -
            Polynomial.C ((n + 1 : ℕ) : ℝ) * c7_chebU n
        = (c7_chebU (n + 2) - c7_chebU n) +
            Polynomial.C ((n + 1 + 1 : ℕ) : ℝ) * (Polynomial.C 2 * Polynomial.X * c7_chebU (n + 1)) -
            Polynomial.C ((n + 1 : ℕ) : ℝ) * c7_chebU n := by
          rw [← h2T]; ring
      _ = (c7_chebU (n + 2) - c7_chebU n) +
            Polynomial.C ((n + 1 + 1 : ℕ) : ℝ) * (c7_chebU (n + 2) + c7_chebU n) -
            Polynomial.C ((n + 1 : ℕ) : ℝ) * c7_chebU n := by
          rw [h2XU]
      _ = Polynomial.C ((n + 2 + 1 : ℕ) : ℝ) * c7_chebU (n + 2) := by
          rw [hC1, hC2]; ring

lemma c7_chebU_abs_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(c7_chebU n).eval x| ≤ (n : ℝ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [c7_chebU, Polynomial.eval_one, abs_one, Nat.cast_zero, zero_add, le_refl]
  | one =>
    simp only [c7_chebU, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, abs_mul,
      Nat.cast_one]
    have hxabs : |x| ≤ 1 := abs_le.mpr hx
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]
    linarith
  | more n ih0 _ =>
    have hsub := congrArg (Polynomial.eval x) (c7_chebU_sub n)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hsub
    have heq : (c7_chebU (n + 2)).eval x = (c7_chebU n).eval x + 2 * (c7_chebT (n + 2)).eval x := by
      linarith
    rw [heq]
    have hT := c7_chebT_abs_le_one (n + 2) hx
    have htri := abs_add_le ((c7_chebU n).eval x) (2 * (c7_chebT (n + 2)).eval x)
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at htri
    push_cast
    linarith

lemma c7_chebT_deriv_bound (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(c7_chebT j).derivative.eval x| ≤ (j : ℝ) ^ 2 := by
  cases j with
  | zero =>
    simp only [c7_chebT, Polynomial.derivative_one, Polynomial.eval_zero, abs_zero, Nat.cast_zero,
      sq, mul_zero, le_refl]
  | succ n =>
    rw [c7_chebT_deriv, Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonneg hpos]
    have hU := c7_chebU_abs_le n hx
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

lemma c7_chebT_deg_lc (j : ℕ) :
    (c7_chebT j).natDegree = j ∧ (c7_chebT j).leadingCoeff ≠ 0 := by
  induction j using Nat.twoStepInduction with
  | zero =>
    simp only [c7_chebT, Polynomial.natDegree_one, Polynomial.leadingCoeff_one, ne_eq,
      one_ne_zero, not_false_eq_true, and_self]
  | one =>
    simp only [c7_chebT, Polynomial.natDegree_X, Polynomial.leadingCoeff_X, ne_eq,
      one_ne_zero, not_false_eq_true, and_self]
  | more n ih0 ih1 =>
    have hT : c7_chebT (n + 2) = Polynomial.C 2 * Polynomial.X * c7_chebT (n + 1) - c7_chebT n := rfl
    rw [hT]
    have h2X_deg : (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), Polynomial.natDegree_X]
    have h2X_ne : Polynomial.C (2 : ℝ) * Polynomial.X ≠ 0 := by
      intro h
      have h1 := congrArg (Polynomial.eval 1) h
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one,
        Polynomial.eval_zero] at h1
      norm_num at h1
    have h1_ne : c7_chebT (n + 1) ≠ 0 := by
      intro h
      rw [h, Polynomial.leadingCoeff_zero] at ih1
      exact ih1.2 rfl
    have hprod_deg : (Polynomial.C (2 : ℝ) * Polynomial.X * c7_chebT (n + 1)).natDegree = n + 2 := by
      rw [Polynomial.natDegree_mul h2X_ne h1_ne, h2X_deg, ih1.1]
      omega
    have hlt : (c7_chebT n).natDegree < (Polynomial.C (2 : ℝ) * Polynomial.X * c7_chebT (n + 1)).natDegree := by
      rw [ih0.1, hprod_deg]
      omega
    have hdeg : (Polynomial.C (2 : ℝ) * Polynomial.X * c7_chebT (n + 1) - c7_chebT n).natDegree = n + 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hprod_deg]
    refine ⟨hdeg, ?_⟩
    intro hlc
    have hzero : Polynomial.C (2 : ℝ) * Polynomial.X * c7_chebT (n + 1) - c7_chebT n = 0 :=
      Polynomial.leadingCoeff_eq_zero.mp hlc
    rw [hzero, Polynomial.natDegree_zero] at hdeg
    omega

lemma c7_exists_chebT_expansion (d : ℕ) (R : Polynomial ℝ) (hdeg : R.natDegree ≤ d) :
    ∃ a : ℕ → ℝ, R = ∑ j ∈ Finset.range (d + 1), Polynomial.C (a j) * c7_chebT j := by
  induction d generalizing R with
  | zero =>
    have h0 : R.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    refine ⟨fun _ => R.coeff 0, ?_⟩
    rw [Finset.sum_range_one, c7_chebT, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero h0
  | succ d ih =>
    let lc := (c7_chebT (d + 1)).leadingCoeff
    have hlc_ne : lc ≠ 0 := (c7_chebT_deg_lc (d + 1)).2
    have hdegT : (c7_chebT (d + 1)).natDegree = d + 1 := (c7_chebT_deg_lc (d + 1)).1
    let c := R.coeff (d + 1) / lc
    let R' := R - Polynomial.C c * c7_chebT (d + 1)
    have hR'_deg : R'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
      simp only [R', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkd : k = d + 1
      · subst hkd
        have hTcoeff : (c7_chebT (d + 1)).coeff (d + 1) = lc := by
          dsimp only [lc]
          rw [Polynomial.leadingCoeff, hdegT]
        rw [hTcoeff]
        dsimp only [c]
        field_simp [hlc_ne]
        ring
      · have hgt : d + 1 < k := by omega
        have hR0 : R.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hT0 : (c7_chebT (d + 1)).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hR0, hT0, mul_zero, sub_zero]
    rcases ih R' hR'_deg with ⟨a', ha'⟩
    refine ⟨fun j => if j = d + 1 then c else a' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum_eq :
        (∑ j ∈ Finset.range (d + 1), Polynomial.C (if j = d + 1 then c else a' j) * c7_chebT j) =
        ∑ j ∈ Finset.range (d + 1), Polynomial.C (a' j) * c7_chebT j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hne : j ≠ d + 1 := by
        have := Finset.mem_range.mp hj
        omega
      simp only [hne, ↓reduceIte]
    rw [hsum_eq, ← ha']
    dsimp only [R']
    ring

lemma c8_sum_cos_eq_zero (N m : ℕ) (hm0 : 0 < m) (hmN : m < 2 * N) :
    ∑ r ∈ Finset.range (2 * N), Real.cos ((r : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ))) = 0 := by
  have hN : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set θ : ℝ := (m : ℝ) * Real.pi / (N : ℝ)
  have hθ_pos : 0 < θ / 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [θ]
    positivity
  have hθ_lt : θ / 2 < Real.pi := by
    have hm_lt : (m : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hmN
    dsimp [θ]
    rw [div_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) * 2)]
    nlinarith [Real.pi_pos]
  have hsin_ne : 2 * Real.sin (θ / 2) ≠ 0 := by
    have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    linarith
  have hmul : 2 * Real.sin (θ / 2) *
      ∑ r ∈ Finset.range (2 * N), Real.cos ((r : ℝ) * θ) = 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : ℕ, 2 * Real.sin (θ / 2) * Real.cos ((r : ℝ) * θ) =
        Real.sin (((r + 1 : ℕ) : ℝ) * θ - θ / 2) - Real.sin ((r : ℝ) * θ - θ / 2) := by
      intro r
      have harg : ((r + 1 : ℕ) : ℝ) * θ - θ / 2 = (r : ℝ) * θ + θ / 2 := by
        push_cast; ring
      rw [harg, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun r : ℕ => Real.sin ((r : ℝ) * θ - θ / 2)) (2 * N)]
    have htop : ((2 * N : ℕ) : ℝ) * θ - θ / 2 = -(θ / 2) + (m : ℕ) * (2 * Real.pi) := by
      dsimp [θ]
      have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      push_cast
      field_simp [hN_ne]
      ring
    rw [htop, Real.sin_periodic.nat_mul m (-(θ / 2))]
    simp
  exact (mul_eq_zero.mp hmul).resolve_left hsin_ne

lemma c8_sum_cos_mul_cos (d j k : ℕ) (hj : j ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∑ r ∈ Finset.range (2 * (d + 1)),
      Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))) *
      Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))) =
    if j = k then ((d + 1 : ℕ) : ℝ) else 0 := by
  set N : ℕ := d + 1
  have h2 : 2 * ∑ r ∈ Finset.range (2 * N),
      Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) *
      Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) =
      2 * (if j = k then (N : ℝ) else 0) := by
    rw [Finset.mul_sum]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hterm : ∀ r : ℕ,
          2 * (Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) *
               Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))) =
          1 + Real.cos ((r : ℝ) * (((2 * j : ℕ) : ℝ) * Real.pi / (N : ℝ))) := by
        intro r
        set α : ℝ := (j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))
        have harg : (r : ℝ) * (((2 * j : ℕ) : ℝ) * Real.pi / (N : ℝ)) = α + α := by
          dsimp [α]; push_cast; ring
        rw [harg, Real.cos_add]
        have hsq := Real.sin_sq_add_cos_sq α
        nlinarith [sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hzero := c8_sum_cos_eq_zero N (2 * j) (by omega) (by omega)
      rw [hzero, add_zero]
      push_cast; ring
    · simp only [hjk, ↓reduceIte, mul_zero]
      have hsum_pos : 0 < j + k := by omega
      have hsum_lt : j + k < 2 * N := by omega
      have h0_sum := c8_sum_cos_eq_zero N (j + k) hsum_pos hsum_lt
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hdiff_pos : 0 < k - j := by omega
        have hdiff_lt : k - j < 2 * N := by omega
        have h0_diff := c8_sum_cos_eq_zero N (k - j) hdiff_pos hdiff_lt
        have hterm : ∀ r : ℕ,
            2 * (Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) *
                 Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))) =
            Real.cos ((r : ℝ) * (((j + k : ℕ) : ℝ) * Real.pi / (N : ℝ))) +
            Real.cos ((r : ℝ) * (((k - j : ℕ) : ℝ) * Real.pi / (N : ℝ))) := by
          intro r
          set α : ℝ := (k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))
          set β : ℝ := (j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))
          have h1 : (r : ℝ) * (((j + k : ℕ) : ℝ) * Real.pi / (N : ℝ)) = α + β := by
            dsimp [α, β]; push_cast; ring
          have h2' : (r : ℝ) * (((k - j : ℕ) : ℝ) * Real.pi / (N : ℝ)) = α - β := by
            dsimp [α, β]; rw [Nat.cast_sub (le_of_lt hlt)]; ring
          rw [h1, h2', Real.cos_add, Real.cos_sub]
          ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, h0_sum, h0_diff, add_zero]
      · have hdiff_pos : 0 < j - k := by omega
        have hdiff_lt : j - k < 2 * N := by omega
        have h0_diff := c8_sum_cos_eq_zero N (j - k) hdiff_pos hdiff_lt
        have hterm : ∀ r : ℕ,
            2 * (Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) *
                 Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))) =
            Real.cos ((r : ℝ) * (((j + k : ℕ) : ℝ) * Real.pi / (N : ℝ))) +
            Real.cos ((r : ℝ) * (((j - k : ℕ) : ℝ) * Real.pi / (N : ℝ))) := by
          intro r
          set α : ℝ := (j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))
          set β : ℝ := (k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))
          have h1 : (r : ℝ) * (((j + k : ℕ) : ℝ) * Real.pi / (N : ℝ)) = α + β := by
            dsimp [α, β]; push_cast; ring
          have h2' : (r : ℝ) * (((j - k : ℕ) : ℝ) * Real.pi / (N : ℝ)) = α - β := by
            dsimp [α, β]; rw [Nat.cast_sub (le_of_lt hgt)]; ring
          rw [h1, h2', Real.cos_add, Real.cos_sub]
          ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, h0_sum, h0_diff, add_zero]
  linarith

lemma c8_markov_cubic {d : ℕ} {R : Polynomial ℝ} {M : ℝ}
    (hdeg : R.natDegree ≤ d) (hM : 0 ≤ M)
    (hbd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |R.eval u| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |R.derivative.eval u| ≤ 2 * (d : ℝ) ^ 3 * M := by
  obtain ⟨a, hR⟩ := c7_exists_chebT_expansion d R hdeg
  have ha_bd : ∀ k : ℕ, 1 ≤ k → k ≤ d → |a k| ≤ 2 * M := by
    intro k hk1 hkd
    set N : ℕ := d + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoeff : (N : ℝ) * a k =
        ∑ r ∈ Finset.range (2 * N),
          R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ))) *
          Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) := by
      have hstep : ∀ r : ℕ,
          R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ))) *
          Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) =
          ∑ j ∈ Finset.range (d + 1),
            a j * (Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) *
                   Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))) := by
        intro r
        rw [hR, Polynomial.eval_finset_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Polynomial.eval_mul, Polynomial.eval_C, c7_chebT_eval_cos]
        ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range (d + 1),
          (∑ r ∈ Finset.range (2 * N),
            a j * (Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) *
                   Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))))) =
          if j = k then (N : ℝ) * a k else 0 := by
        intro j hj
        rw [← Finset.mul_sum]
        have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [c8_sum_cos_mul_cos d j k hj' hk1 hkd]
        split_ifs with hjk
        · subst hjk; ring
        · ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      simp [Finset.mem_range, Nat.lt_succ_iff.mpr hkd]
    have habs : |(N : ℝ) * a k| ≤ 2 * (N : ℝ) * M := by
      rw [hcoeff]
      calc |∑ r ∈ Finset.range (2 * N),
              R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ))) *
              Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))|
          ≤ ∑ r ∈ Finset.range (2 * N),
              |R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ))) *
               Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (2 * N), M := by
            refine Finset.sum_le_sum ?_
            intro r _
            rw [abs_mul]
            have h1 : |R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ)))| ≤ M :=
              hbd _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
            have h2 : |Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))| ≤ 1 :=
              Real.abs_cos_le_one _
            nlinarith [abs_nonneg (R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ)))),
                       abs_nonneg (Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))))]
        _ = 2 * (N : ℝ) * M := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; ring
    rw [abs_mul, abs_of_pos hN_pos] at habs
    nlinarith
  have hderiv : R.derivative =
      ∑ j ∈ Finset.range d, Polynomial.C (a (j + 1)) * (c7_chebT (j + 1)).derivative := by
    rw [hR, Polynomial.derivative_sum]
    simp_rw [Polynomial.derivative_C_mul]
    rw [Finset.sum_range_succ']
    have h0 : (c7_chebT 0).derivative = 0 := by
      change (1 : Polynomial ℝ).derivative = 0
      exact Polynomial.derivative_one
    rw [h0, mul_zero, add_zero]
  rw [hderiv, Polynomial.eval_finset_sum]
  calc |∑ j ∈ Finset.range d, (Polynomial.C (a (j + 1)) * (c7_chebT (j + 1)).derivative).eval u|
      ≤ ∑ j ∈ Finset.range d, |(Polynomial.C (a (j + 1)) * (c7_chebT (j + 1)).derivative).eval u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range d, (2 * M) * (d : ℝ) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hj1 : 1 ≤ j + 1 := by omega
        have hjd : j + 1 ≤ d := Finset.mem_range.mp hj
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
        have h1 : |a (j + 1)| ≤ 2 * M := ha_bd (j + 1) hj1 hjd
        have h2 : |(c7_chebT (j + 1)).derivative.eval u| ≤ ((j + 1 : ℕ) : ℝ) ^ 2 :=
          c7_chebT_deriv_bound (j + 1) hu
        have h3 : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          have hcast : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hjd
          nlinarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
        have h2' : |(c7_chebT (j + 1)).derivative.eval u| ≤ (d : ℝ) ^ 2 := le_trans h2 h3
        nlinarith [abs_nonneg (a (j + 1)), abs_nonneg ((c7_chebT (j + 1)).derivative.eval u)]
    _ = 2 * (d : ℝ) ^ 3 * M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

lemma c8_poly_lipschitz_Icc (P : Polynomial ℝ) {a b D : ℝ} (hD : 0 ≤ D)
    (hbd : ∀ t ∈ Set.Icc a b, |P.derivative.eval t| ≤ D)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |P.eval x - P.eval y| ≤ D * |x - y| := by
  have hlt_case : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      |P.eval v - P.eval u| ≤ D * (v - u) := by
    intro u v hu hv huv
    have hcont : ContinuousOn (fun t : ℝ => P.eval t) (Set.Icc u v) :=
      P.continuous.continuousOn
    have hdiff : DifferentiableOn ℝ (fun t : ℝ => P.eval t) (Set.Ioo u v) :=
      P.differentiable.differentiableOn
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ => P.eval t) huv hcont hdiff
    have hderiv_c : deriv (fun t : ℝ => P.eval t) c = P.derivative.eval c :=
      (Polynomial.hasDerivAt P c).deriv
    rw [hderiv_c] at hslope
    have hsub_pos : 0 < v - u := sub_pos.mpr huv
    have heq : P.eval v - P.eval u = P.derivative.eval c * (v - u) := by
      have hne : v - u ≠ 0 := ne_of_gt hsub_pos
      field_simp [hne] at hslope
      linarith
    have hc_mem : c ∈ Set.Icc a b := ⟨by linarith [hu.1, hc.1], by linarith [hv.2, hc.2]⟩
    have hc_bd : |P.derivative.eval c| ≤ D := hbd c hc_mem
    rw [heq, abs_mul, abs_of_pos hsub_pos]
    nlinarith
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm (P.eval x), abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)]
    exact hlt_case x y hx hy hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact hlt_case y x hy hx hgt

lemma c8_markov_cubic_clean {d : ℕ} {R : Polynomial ℝ} {M : ℝ}
    (hdeg : R.natDegree ≤ d) (hM : 0 ≤ M)
    (hbd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |R.eval u| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |R.derivative.eval u| ≤ 2 * (d : ℝ) ^ 3 * M := by
  obtain ⟨a, hR⟩ := c7_exists_chebT_expansion d R hdeg
  have ha_bd : ∀ k : ℕ, 1 ≤ k → k ≤ d → |a k| ≤ 2 * M := by
    intro k hk1 hkd
    set N : ℕ := d + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoeff : (N : ℝ) * a k =
        ∑ r ∈ Finset.range (2 * N),
          R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ))) *
          Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) := by
      have hstep : ∀ r : ℕ,
          R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ))) *
          Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) =
          ∑ j ∈ Finset.range (d + 1),
            a j * (Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) *
                   Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))) := by
        intro r
        rw [hR, Polynomial.eval_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Polynomial.eval_mul, Polynomial.eval_C, c7_chebT_eval_cos]
        ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range (d + 1),
          (∑ r ∈ Finset.range (2 * N),
            a j * (Real.cos ((j : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))) *
                   Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))))) =
          if j = k then (N : ℝ) * a k else 0 := by
        intro j hj
        rw [← Finset.mul_sum]
        have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [c8_sum_cos_mul_cos d j k hj' hk1 hkd]
        split_ifs with hjk
        · subst hjk; ring
        · ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      simp [Finset.mem_range, Nat.lt_succ_iff.mpr hkd]
    have habs : |(N : ℝ) * a k| ≤ 2 * (N : ℝ) * M := by
      rw [hcoeff]
      calc |∑ r ∈ Finset.range (2 * N),
              R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ))) *
              Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))|
          ≤ ∑ r ∈ Finset.range (2 * N),
              |R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ))) *
               Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (2 * N), M := by
            refine Finset.sum_le_sum ?_
            intro r _
            rw [abs_mul]
            have h1 : |R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ)))| ≤ M :=
              hbd _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
            have h2 : |Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ)))| ≤ 1 :=
              Real.abs_cos_le_one _
            nlinarith [abs_nonneg (R.eval (Real.cos ((r : ℝ) * Real.pi / (N : ℝ)))),
                       abs_nonneg (Real.cos ((k : ℝ) * ((r : ℝ) * Real.pi / (N : ℝ))))]
        _ = 2 * (N : ℝ) * M := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; ring
    rw [abs_mul, abs_of_pos hN_pos] at habs
    nlinarith
  have hderiv : R.derivative =
      ∑ j ∈ Finset.range d, Polynomial.C (a (j + 1)) * (c7_chebT (j + 1)).derivative := by
    rw [hR, Polynomial.derivative_sum]
    simp_rw [Polynomial.derivative_C_mul]
    rw [Finset.sum_range_succ']
    have h0 : (c7_chebT 0).derivative = 0 := by
      change (1 : Polynomial ℝ).derivative = 0
      exact Polynomial.derivative_one
    rw [h0, mul_zero, add_zero]
  rw [hderiv, Polynomial.eval_finsetSum]
  calc |∑ j ∈ Finset.range d, (Polynomial.C (a (j + 1)) * (c7_chebT (j + 1)).derivative).eval u|
      ≤ ∑ j ∈ Finset.range d, |(Polynomial.C (a (j + 1)) * (c7_chebT (j + 1)).derivative).eval u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range d, (2 * M) * (d : ℝ) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hj1 : 1 ≤ j + 1 := by omega
        have hjd : j + 1 ≤ d := Finset.mem_range.mp hj
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
        have h1 : |a (j + 1)| ≤ 2 * M := ha_bd (j + 1) hj1 hjd
        have h2 : |(c7_chebT (j + 1)).derivative.eval u| ≤ ((j + 1 : ℕ) : ℝ) ^ 2 :=
          c7_chebT_deriv_bound (j + 1) hu
        have h3 : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          have hcast : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hjd
          nlinarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
        have h2' : |(c7_chebT (j + 1)).derivative.eval u| ≤ (d : ℝ) ^ 2 := le_trans h2 h3
        nlinarith [abs_nonneg (a (j + 1)), abs_nonneg ((c7_chebT (j + 1)).derivative.eval u)]
    _ = 2 * (d : ℝ) ^ 3 * M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

lemma c8_poly_lipschitz_Icc_clean (P : Polynomial ℝ) {a b D : ℝ}
    (hbd : ∀ t ∈ Set.Icc a b, |P.derivative.eval t| ≤ D)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |P.eval x - P.eval y| ≤ D * |x - y| := by
  have hlt_case : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      |P.eval v - P.eval u| ≤ D * (v - u) := by
    intro u v hu hv huv
    have hcont : ContinuousOn (fun t : ℝ => P.eval t) (Set.Icc u v) :=
      P.continuous.continuousOn
    have hdiff : DifferentiableOn ℝ (fun t : ℝ => P.eval t) (Set.Ioo u v) :=
      P.differentiable.differentiableOn
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ => P.eval t) huv hcont hdiff
    have hderiv_c : deriv (fun t : ℝ => P.eval t) c = P.derivative.eval c :=
      (Polynomial.hasDerivAt P c).deriv
    rw [hderiv_c] at hslope
    have hsub_pos : 0 < v - u := sub_pos.mpr huv
    have heq : P.eval v - P.eval u = P.derivative.eval c * (v - u) := by
      have hne : v - u ≠ 0 := ne_of_gt hsub_pos
      field_simp [hne] at hslope
      linarith
    have hc_mem : c ∈ Set.Icc a b := ⟨by linarith [hu.1, hc.1], by linarith [hv.2, hc.2]⟩
    have hc_bd : |P.derivative.eval c| ≤ D := hbd c hc_mem
    rw [heq, abs_mul, abs_of_pos hsub_pos]
    nlinarith
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm (P.eval x), abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)]
    exact hlt_case x y hx hy hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact hlt_case y x hy hx hgt

lemma c9_poly_Icc_m_le_four_cube {m d : ℕ} {P : Polynomial ℝ}
    (hm : 0 < m) (hdeg : P.natDegree ≤ d)
    (hP0 : P.eval 0 = -1) (hP1 : P.eval 1 = 1)
    (hPk : ∀ k : ℕ, k ≤ m → |P.eval (k : ℝ)| ≤ 1) :
    m ≤ 4 * d ^ 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hIcc_ne : (Set.Icc (0 : ℝ) (m : ℝ)).Nonempty := Set.nonempty_Icc.mpr (Nat.cast_nonneg m)
  have hcontP : ContinuousOn (fun t : ℝ => |P.eval t|) (Set.Icc 0 (m : ℝ)) :=
    P.continuous.abs.continuousOn
  have hcontP' : ContinuousOn (fun t : ℝ => |P.derivative.eval t|) (Set.Icc 0 (m : ℝ)) :=
    P.derivative.continuous.abs.continuousOn
  obtain ⟨tM, htM_mem, htM_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hcontP
  obtain ⟨tD, htD_mem, htD_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hcontP'
  set M : ℝ := |P.eval tM|
  set D : ℝ := |P.derivative.eval tD|
  have hM_ge : ∀ t ∈ Set.Icc (0 : ℝ) (m : ℝ), |P.eval t| ≤ M := fun t ht => htM_max ht
  have hD_ge : ∀ t ∈ Set.Icc (0 : ℝ) (m : ℝ), |P.derivative.eval t| ≤ D := fun t ht => htD_max ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (m : ℝ) := ⟨le_rfl, Nat.cast_nonneg m⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (m : ℝ) := ⟨by norm_num, hm_ge1⟩
  have hlip01 := c8_poly_lipschitz_Icc_clean P hD_ge h1_mem h0_mem
  rw [hP1, hP0] at hlip01
  have hD2 : (2 : ℝ) ≤ D := by
    have h10 : |(1 : ℝ) - (-1 : ℝ)| = 2 := by norm_num
    have h10' : |(1 : ℝ) - 0| = 1 := by norm_num
    rw [h10, h10'] at hlip01
    linarith
  have hD_pos : 0 < D := by linarith
  set k : ℕ := ⌊tM + 1 / 2⌋₊
  have htM_nonneg : 0 ≤ tM + 1 / 2 := by linarith [htM_mem.1]
  have hk_le : (k : ℝ) ≤ tM + 1 / 2 := Nat.floor_le htM_nonneg
  have hk_gt : tM + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (tM + 1 / 2)
  have hk_le_m : k ≤ m := by
    have hlt : (k : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [htM_mem.2]
    have hlt' : k < m + 1 := by exact_mod_cast hlt
    omega
  have hk_mem : (k : ℝ) ∈ Set.Icc (0 : ℝ) (m : ℝ) :=
    ⟨Nat.cast_nonneg k, by exact_mod_cast hk_le_m⟩
  have hdist : |tM - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlipMk := c8_poly_lipschitz_Icc_clean P hD_ge htM_mem hk_mem
  have hPk_bd := hPk k hk_le_m
  have htri : |P.eval tM| - |P.eval (k : ℝ)| ≤ |P.eval tM - P.eval (k : ℝ)| :=
    abs_sub_abs_le_abs_sub (P.eval tM) (P.eval (k : ℝ))
  have hMD : M ≤ D := by nlinarith
  set L : Polynomial ℝ := Polynomial.C ((m : ℝ) / 2) * (Polynomial.X + 1)
  set R : Polynomial ℝ := P.comp L
  have hL_deg : L.natDegree ≤ 1 := by
    have h1 : (Polynomial.X + (1 : Polynomial ℝ)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le Polynomial.X 1) ?_
      simp only [Polynomial.natDegree_X, Polynomial.natDegree_one, max_le_iff, le_refl, zero_le,
        and_self]
    exact le_trans (Polynomial.natDegree_C_mul_le ((m : ℝ) / 2) (Polynomial.X + 1)) h1
  have hR_deg : R.natDegree ≤ d := by
    calc R.natDegree ≤ P.natDegree * L.natDegree := Polynomial.natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul hdeg hL_deg
      _ = d := Nat.mul_one d
  have hL_deriv : L.derivative = Polynomial.C ((m : ℝ) / 2) := by
    simp only [L, Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero, mul_one]
  have hL_eval : ∀ u : ℝ, L.eval u = (m : ℝ) / 2 * (u + 1) := by
    intro u
    simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
  have hR_bd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |R.eval u| ≤ M := by
    intro u hu
    rw [show R.eval u = P.eval (L.eval u) from Polynomial.eval_comp]
    apply hM_ge
    rw [hL_eval]
    constructor <;> nlinarith [hu.1, hu.2]
  set uD : ℝ := 2 * tD / (m : ℝ) - 1
  have huD_mem : uD ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have : 0 ≤ 2 * tD / (m : ℝ) := div_nonneg (by linarith [htD_mem.1]) hm_pos.le
      linarith
    · have hdiv : 2 * tD / (m : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hm_pos]
        linarith [htD_mem.2]
      linarith
  have hL_uD : L.eval uD = tD := by
    rw [hL_eval]
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    dsimp only [uD]
    field_simp
    ring
  have hR'_uD : R.derivative.eval uD = ((m : ℝ) / 2) * P.derivative.eval tD := by
    have hcomp : R.derivative = L.derivative * P.derivative.comp L :=
      Polynomial.derivative_comp P L
    rw [hcomp, Polynomial.eval_mul, Polynomial.eval_comp, hL_uD, hL_deriv, Polynomial.eval_C]
  have hmarkov := c8_markov_cubic_clean hR_deg (abs_nonneg (P.eval tM)) hR_bd huD_mem
  rw [hR'_uD, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)] at hmarkov
  have hm_real : (m : ℝ) ≤ 4 * (d : ℝ) ^ 3 := by
    have h1 : ((m : ℝ) / 2) * D ≤ 2 * (d : ℝ) ^ 3 * D := by
      nlinarith [hmarkov, hMD, pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 3]
    nlinarith
  exact_mod_cast hm_real

lemma c9_fullSensitive_le_four_mul_cube {m d : ℕ} {g : Math30.MatrixBoolean.BooleanFunction m}
    (hm : 0 < m) (hfull : c2_IsFullSensitiveAtZero g)
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost g d) :
    m ≤ 4 * d ^ 3 := by
  obtain ⟨Q, hQdeg, hQ0, hQ1, hQk⟩ := c7_exists_symmPoly hm hfull hdeg
  set P : Polynomial ℝ := Polynomial.C 2 * Q - 1
  have hPdeg : P.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le (Polynomial.C 2 * Q) 1) ?_
    simp only [Polynomial.natDegree_one, max_le_iff, zero_le, and_true]
    exact le_trans (Polynomial.natDegree_C_mul_le 2 Q) hQdeg
  have hP0 : P.eval 0 = -1 := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      hQ0]
    norm_num
  have hP1 : P.eval 1 = 1 := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      hQ1]
    norm_num
  have hPk : ∀ k : ℕ, k ≤ m → |P.eval (k : ℝ)| ≤ 1 := by
    intro k hk
    have h := hQk k hk
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact c9_poly_Icc_m_le_four_cube hm hPdeg hP0 hP1 hPk

lemma c9_sensitivity_le_four_mul_deg_cube {n d : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (hdeg : Math30.MatrixBoolean.RealDegreeAtMost f d) :
    Math30.MatrixBoolean.sensitivity f ≤ 4 * d ^ 3 := by
  rcases Nat.eq_zero_or_pos (Math30.MatrixBoolean.sensitivity f) with hs0 | hspos
  · rw [hs0]
    exact Nat.zero_le _
  · obtain ⟨g, hfull, hgdeg⟩ := c4_exists_fullSensitive_reduction f hdeg
    exact c9_fullSensitive_le_four_mul_cube hspos hfull hgdeg

lemma c9_exactRealDegree_sensitivity_le_four_cube {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n) :
    ∃ d : ℕ, Math30.MatrixBoolean.ExactRealDegree f d ∧
      Math30.MatrixBoolean.sensitivity f ≤ 4 * d ^ 3 := by
  obtain ⟨d, hd⟩ := c4_exists_exactRealDegree f
  exact ⟨d, hd, c9_sensitivity_le_four_mul_deg_cube f hd.1⟩

lemma c9_sum_cos_shifted_eq_zero (d m : ℕ) (hm0 : 0 < m) (hmd : m < 2 * d) :
    ∑ k ∈ Finset.range (2 * d),
      Real.cos ((m : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ)))) = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  set θ : ℝ := (m : ℝ) * Real.pi / (d : ℝ)
  have hθ_pos : 0 < θ / 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hθ_lt : θ / 2 < Real.pi := by
    have hmd' : (m : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hmd
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : (m : ℝ) * Real.pi / (2 * (d : ℝ)) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have h2 : θ / 2 = (m : ℝ) * Real.pi / (2 * (d : ℝ)) := by dsimp only [θ]; ring
    linarith
  have hsin_ne : 2 * Real.sin (θ / 2) ≠ 0 := by
    have hpos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    linarith
  have hterm : ∀ k : ℕ,
      2 * Real.sin (θ / 2) *
        Real.cos ((m : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ)))) =
      Real.sin (((k + 1 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ) := by
    intro k
    have harg : (m : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ))) =
        (k : ℝ) * θ + θ / 2 := by
      dsimp only [θ]; push_cast; field_simp; try ring
    rw [harg]
    have h1 : ((k + 1 : ℕ) : ℝ) * θ = ((k : ℝ) * θ + θ / 2) + θ / 2 := by push_cast; ring
    have h2 : (k : ℝ) * θ = ((k : ℝ) * θ + θ / 2) - θ / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hmul : 2 * Real.sin (θ / 2) *
      (∑ k ∈ Finset.range (2 * d),
        Real.cos ((m : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ))))) = 0 := by
    rw [Finset.mul_sum]
    have heq :
        ∑ k ∈ Finset.range (2 * d),
          2 * Real.sin (θ / 2) *
            Real.cos ((m : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ)))) =
        ∑ k ∈ Finset.range (2 * d),
          (Real.sin (((k + 1 : ℕ) : ℝ) * θ) - Real.sin ((k : ℝ) * θ)) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    rw [heq, Finset.sum_range_sub (fun k => Real.sin ((k : ℝ) * θ)) (2 * d)]
    have htop : ((2 * d : ℕ) : ℝ) * θ = 0 + (m : ℕ) * (2 * Real.pi) := by
      dsimp only [θ]; push_cast; field_simp; try ring
    rw [htop, Real.sin_periodic.nat_mul m 0]
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left hsin_ne

lemma c9_sum_alt_sin_eq_zero (d j : ℕ) (hj1 : 1 ≤ j) (hjd : j < d) :
    ∑ k ∈ Finset.range (2 * d),
      (-1 : ℝ) ^ k *
        Real.sin ((j : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ)))) = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hterm : ∀ k : ℕ,
      (-1 : ℝ) ^ k *
        Real.sin ((j : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ)))) =
      (1 / 2 : ℝ) *
        (Real.cos (((d - j : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ)))) -
         Real.cos (((d + j : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ))))) := by
    intro k
    set α : ℝ := ((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ))
    have hsin_d : Real.sin ((d : ℝ) * α) = (-1 : ℝ) ^ k := by
      have harg : (d : ℝ) * α = (k : ℝ) * Real.pi + Real.pi / 2 := by
        dsimp only [α]; push_cast; field_simp; try ring
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hsub : ((d - j : ℕ) : ℝ) * α = (d : ℝ) * α - (j : ℝ) * α := by
      rw [Nat.cast_sub (by omega)]; ring
    have hadd : ((d + j : ℕ) : ℝ) * α = (d : ℝ) * α + (j : ℝ) * α := by
      push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add, ← hsin_d]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [c9_sum_cos_shifted_eq_zero d (d - j) (by omega) (by omega),
      c9_sum_cos_shifted_eq_zero d (d + j) (by omega) (by omega)]
  ring

lemma c9_riesz_sin_pos (d k : ℕ) (hk : k < 2 * d) :
    0 < Real.sin ((((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ))) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hpi : 0 < Real.pi := Real.pi_pos
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hlt : ((2 * k + 1 : ℕ) : ℝ) < 4 * (d : ℝ) := by
      have : 2 * k + 1 < 4 * d := by omega
      exact_mod_cast this
    have h1 : (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ))) / 2 =
        ((2 * k + 1 : ℕ) : ℝ) * Real.pi / (4 * (d : ℝ)) := by ring
    rw [h1, div_lt_iff₀ (by positivity)]
    nlinarith
