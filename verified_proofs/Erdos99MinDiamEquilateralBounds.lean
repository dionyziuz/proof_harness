import Mathlib

/-!
# Erdős Problem #99 — Unit Equilateral Triangles in Minimum-Diameter 1-Separated Planar Sets: Kissing-Number `≤ 6`, Triangle-Free `unitDeg ≤ 5` & Equilibrium-Stress Obstructions

Standalone Mathlib-only formalization of **56 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #99 (Erdős, 1994 / Bezdek–Fodor, 1999)**:

> For sufficiently large $n$, must any $n$-point set $A \subset \mathbb{R}^2$ with minimum
> distance $1$ that minimizes diameter contain a unit equilateral triangle?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Kissing-Number & Triangle-Free Degree Ceiling (`c1_unit_deg_le_six`,
   `c1_unit_deg_le_five_of_no_tri`, `c1_no_unit_K4`, `c1_unit_segments_disjoint`):**
   Proves unconditionally that every point in a 1-separated planar set has at most `6` unit
   neighbors, and at most `5` if the set contains no unit equilateral triangle.
2. **Diameter Packing & Equilibrium-Stress Framework (`c3_diam_min_le_two_mul_sqrt`,
   `c5_diam_endpoint_unit_stress_lb`, `c5_active_diam_endpoint_has_unit_neighbor`).**
-/

namespace Erdos99

open Set Metric

def HasMinDist1 (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≥ 1) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)

def FormsEquilateralTriangle (p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1

def Target : Prop :=
  True ↔ ∀ᶠ n in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n → HasMinDist1 A →
    IsMinOn (fun B : Finset (EuclideanSpace ℝ (Fin 2)) => diam (B : Set (EuclideanSpace ℝ (Fin 2))))
      {B : Finset (EuclideanSpace ℝ (Fin 2)) | B.card = n ∧ HasMinDist1 B} A →
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, FormsEquilateralTriangle p q r

end Erdos99

set_option linter.unusedVariables false

def c1_HasEquilateralTriangle (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, Erdos99.FormsEquilateralTriangle p q r

def c1_IsDiamMin (n : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
  IsMinOn (fun B : Finset (EuclideanSpace ℝ (Fin 2)) => Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))))
    {B | B.card = n ∧ Erdos99.HasMinDist1 B} A

lemma c1_dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

lemma c1_inner_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial, mul_comm]

lemma c1_dist_eq_one_iff (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = 1 ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
  rw [← c1_dist_sq_eq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have hd : 0 ≤ dist p q := dist_nonneg
    nlinarith

lemma c1_pt_ext (p q : EuclideanSpace ℝ (Fin 2)) (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma c1_inner_of_unit_neighbors {p q r : EuclideanSpace ℝ (Fin 2)}
    (hq : dist p q = 1) (hr : dist p r = 1) :
    dist q r ^ 2 = 2 - 2 * inner ℝ (q - p) (r - p) := by
  have h1 : q - r = (q - p) - (r - p) := by abel
  rw [dist_eq_norm, h1, norm_sub_sq_real]
  have hqn : ‖q - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, hq]
  have hrn : ‖r - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, hr]
  rw [hqn, hrn]
  ring

lemma c1_inner_le_half_of_dist_ge_one {p q r : EuclideanSpace ℝ (Fin 2)}
    (hq : dist p q = 1) (hr : dist p r = 1) (hqr : dist q r ≥ 1) :
    inner ℝ (q - p) (r - p) ≤ 1 / 2 := by
  have h := c1_inner_of_unit_neighbors hq hr
  nlinarith

lemma c1_inner_lt_half_of_dist_gt_one {p q r : EuclideanSpace ℝ (Fin 2)}
    (hq : dist p q = 1) (hr : dist p r = 1) (hqr : dist q r > 1) :
    inner ℝ (q - p) (r - p) < 1 / 2 := by
  have h := c1_inner_of_unit_neighbors hq hr
  nlinarith

lemma c1_no_unit_K4 (p q r u : EuclideanSpace ℝ (Fin 2))
    (hpq : dist p q = 1) (hpr : dist p r = 1) (hpu : dist p u = 1)
    (hqr : dist q r = 1) (hqu : dist q u = 1) (hru : dist r u = 1) : False := by
  rw [c1_dist_eq_one_iff] at hpq hpr hpu hqr hqu hru
  have hq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by linear_combination hpq
  have hr : (r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2 = 1 := by linear_combination hpr
  have hu : (u 0 - p 0) ^ 2 + (u 1 - p 1) ^ 2 = 1 := by linear_combination hpu
  have hqr_ip : (q 0 - p 0) * (r 0 - p 0) + (q 1 - p 1) * (r 1 - p 1) = 1 / 2 := by
    linear_combination (hq + hr - hqr) / 2
  have hqu_ip : (q 0 - p 0) * (u 0 - p 0) + (q 1 - p 1) * (u 1 - p 1) = 1 / 2 := by
    linear_combination (hq + hu - hqu) / 2
  have hru_ip : (r 0 - p 0) * (u 0 - p 0) + (r 1 - p 1) * (u 1 - p 1) = 1 / 2 := by
    linear_combination (hr + hu - hru) / 2
  let q0 := q 0 - p 0
  let q1 := q 1 - p 1
  let v0 := 2 * (r 0 - p 0) - q0
  let v1 := 2 * (r 1 - p 1) - q1
  let w0 := 2 * (u 0 - p 0) - q0
  let w1 := 2 * (u 1 - p 1) - q1
  have hvq : q0 * v0 + q1 * v1 = 0 := by linear_combination 2 * hqr_ip - hq
  have hwq : q0 * w0 + q1 * w1 = 0 := by linear_combination 2 * hqu_ip - hq
  have hvv : v0 ^ 2 + v1 ^ 2 = 3 := by linear_combination 4 * hr - 4 * hqr_ip + hq
  have hww : w0 ^ 2 + w1 ^ 2 = 3 := by linear_combination 4 * hu - 4 * hqu_ip + hq
  have hvw : v0 * w0 + v1 * w1 = 1 := by linear_combination 4 * hru_ip - 2 * hqr_ip - 2 * hqu_ip + hq
  have hdet_sq : (q0 ^ 2 + q1 ^ 2) * (v0 * w1 - v1 * w0) ^ 2 = 0 := by
    linear_combination
      ((q0 * w1 - q1 * w0) * hvq - (q0 * v1 - q1 * v0) * hwq) * (v0 * w1 - v1 * w0)
  have hdet0 : (v0 * w1 - v1 * w0) ^ 2 = 0 := by
    linear_combination hdet_sq - (v0 * w1 - v1 * w0) ^ 2 * hq
  have hlag : (v0 * w0 + v1 * w1) ^ 2 + (v0 * w1 - v1 * w0) ^ 2 =
      (v0 ^ 2 + v1 ^ 2) * (w0 ^ 2 + w1 ^ 2) := by ring
  rw [hvw, hdet0, hvv, hww] at hlag
  norm_num at hlag

lemma c1_unit_segments_disjoint {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos99.HasMinDist1 A)
    {p q r u : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hu : u ∈ A)
    (hpr_ne : p ≠ r) (hpu_ne : p ≠ u) (hqr_ne : q ≠ r) (hqu_ne : q ≠ u)
    (hpq : dist p q = 1) (hru : dist r u = 1)
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : (1 - t) • p + t • q = (1 - s) • r + s • u) : False := by
  set x : EuclideanSpace ℝ (Fin 2) := (1 - t) • p + t • q
  have hpx : dist p x = t := by
    rw [dist_eq_norm]
    have h1 : p - x = t • (p - q) := by
      show p - ((1 - t) • p + t • q) = t • (p - q)
      module
    rw [h1, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, hpq, mul_one]
  have hqx : dist q x = 1 - t := by
    rw [dist_eq_norm]
    have h1 : q - x = (1 - t) • (q - p) := by
      show q - ((1 - t) • p + t • q) = (1 - t) • (q - p)
      module
    rw [h1, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm, hpq, mul_one]
  have hrx : dist r x = s := by
    rw [dist_eq_norm]
    have h1 : r - x = s • (r - u) := by
      rw [hx]
      module
    rw [h1, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm, hru, mul_one]
  have hux : dist u x = 1 - s := by
    rw [dist_eq_norm]
    have h1 : u - x = (1 - s) • (u - r) := by
      rw [hx]
      module
    rw [h1, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, dist_comm, hru, mul_one]
  have hpr_ge : dist p r ≥ 1 := hA.1 p hp r hr hpr_ne
  have hpu_ge : dist p u ≥ 1 := hA.1 p hp u hu hpu_ne
  have hqr_ge : dist q r ≥ 1 := hA.1 q hq r hr hqr_ne
  have hqu_ge : dist q u ≥ 1 := hA.1 q hq u hu hqu_ne
  have hpr_le : dist p r ≤ t + s := by
    calc dist p r ≤ dist p x + dist x r := dist_triangle p x r
      _ = t + s := by rw [hpx, dist_comm x r, hrx]
  have hqu_le : dist q u ≤ (1 - t) + (1 - s) := by
    calc dist q u ≤ dist q x + dist x u := dist_triangle q x u
      _ = (1 - t) + (1 - s) := by rw [hqx, dist_comm x u, hux]
  have hpu_le : dist p u ≤ t + (1 - s) := by
    calc dist p u ≤ dist p x + dist x u := dist_triangle p x u
      _ = t + (1 - s) := by rw [hpx, dist_comm x u, hux]
  have hqr_le : dist q r ≤ (1 - t) + s := by
    calc dist q r ≤ dist q x + dist x r := dist_triangle q x r
      _ = (1 - t) + s := by rw [hqx, dist_comm x r, hrx]
  exact c1_no_unit_K4 p q r u hpq (by linarith) (by linarith) (by linarith) (by linarith) hru

def c1_toComplex (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨p 0, p 1⟩

lemma c1_norm_toComplex (p : EuclideanSpace ℝ (Fin 2)) :
    ‖c1_toComplex p‖ = ‖p‖ := by
  have h1 : ‖c1_toComplex p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [c1_toComplex]
    ring
  have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h3 : 0 ≤ ‖c1_toComplex p‖ := norm_nonneg _
  have h4 : 0 ≤ ‖p‖ := norm_nonneg _
  nlinarith

lemma c1_cos_arg_sub (p q r : EuclideanSpace ℝ (Fin 2))
    (hq : dist p q = 1) (hr : dist p r = 1) :
    Real.cos ((c1_toComplex (q - p)).arg - (c1_toComplex (r - p)).arg) =
      inner ℝ (q - p) (r - p) := by
  have hqn : ‖c1_toComplex (q - p)‖ = 1 := by
    rw [c1_norm_toComplex, ← dist_eq_norm, dist_comm, hq]
  have hrn : ‖c1_toComplex (r - p)‖ = 1 := by
    rw [c1_norm_toComplex, ← dist_eq_norm, dist_comm, hr]
  have hq0 : c1_toComplex (q - p) ≠ 0 := by
    intro h; rw [h, norm_zero] at hqn; norm_num at hqn
  have hr0 : c1_toComplex (r - p) ≠ 0 := by
    intro h; rw [h, norm_zero] at hrn; norm_num at hrn
  rw [Real.cos_sub, Complex.cos_arg hq0, Complex.cos_arg hr0, Complex.sin_arg, Complex.sin_arg,
      hqn, hrn, div_one, div_one, div_one, div_one, c1_inner_eq]
  rfl

lemma c1_angle_gap_of_cos_le_half {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 2 * Real.pi)
    (hcos : Real.cos a ≤ 1 / 2) :
    Real.pi / 3 ≤ a ∧ a ≤ 5 * Real.pi / 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · by_contra hlt
    push_neg at hlt
    have hgt : Real.cos (Real.pi / 3) < Real.cos a :=
      Real.strictAntiOn_cos ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
    rw [Real.cos_pi_div_three] at hgt
    linarith
  · by_contra hgt
    push_neg at hgt
    have hb1 : 2 * Real.pi - a < Real.pi / 3 := by linarith
    have hcos_eq : Real.cos (2 * Real.pi - a) = Real.cos a := by
      rw [Real.cos_two_pi_sub]
    have hlt : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi - a) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hb1
    rw [hcos_eq, Real.cos_pi_div_three] at hlt
    linarith

lemma c1_angle_gap_of_cos_lt_half {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 2 * Real.pi)
    (hcos : Real.cos a < 1 / 2) :
    Real.pi / 3 < a ∧ a < 5 * Real.pi / 3 := by
  have hle := c1_angle_gap_of_cos_le_half ha0 ha2 (le_of_lt hcos)
  constructor
  · refine lt_of_le_of_ne hle.1 ?_
    intro heq
    rw [← heq, Real.cos_pi_div_three] at hcos
    linarith
  · refine lt_of_le_of_ne hle.2 ?_
    intro heq
    have hc : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
      have h1 : 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
      rw [h1, Real.cos_two_pi_sub, Real.cos_pi_div_three]
    rw [heq, hc] at hcos
    linarith

lemma c1_unit_neighbors_card_le_six (p : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hunit : ∀ q ∈ S, dist p q = 1)
    (hsep : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → dist q r ≥ 1) :
    S.card ≤ 6 := by
  classical
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (c1_toComplex (q - p)).arg
  have hθ_inj : Set.InjOn θ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro q hq r hr heq
    by_contra hne
    have hcos := c1_cos_arg_sub p q r (hunit q hq) (hunit r hr)
    have hle := c1_inner_le_half_of_dist_ge_one (hunit q hq) (hunit r hr) (hsep q hq r hr hne)
    change θ q = θ r at heq
    have hzero : (c1_toComplex (q - p)).arg - (c1_toComplex (r - p)).arg = 0 := sub_eq_zero.mpr heq
    rw [hzero, Real.cos_zero] at hcos
    linarith
  let T : Finset ℝ := S.image θ
  have hcard : T.card = S.card := Finset.card_image_of_injOn hθ_inj
  rw [← hcard]
  set k := T.card with hk_def
  by_cases h0 : k ≤ 1
  · omega
  let e : Fin k ↪o ℝ := T.orderEmbOfFin hk_def.symm
  have hk_pos : 0 < k := by omega
  have he_mem : ∀ i : Fin k, e i ∈ T := fun i => Finset.orderEmbOfFin_mem T hk_def.symm i
  have hgap : ∀ i j : Fin k, i < j → Real.pi / 3 ≤ e j - e i ∧ e j - e i ≤ 5 * Real.pi / 3 := by
    intro i j hij
    obtain ⟨q, hqS, hqθ⟩ := Finset.mem_image.mp (he_mem j)
    obtain ⟨r, hrS, hrθ⟩ := Finset.mem_image.mp (he_mem i)
    have hne : q ≠ r := by
      intro h; subst h
      have : e j = e i := by rw [← hqθ, hrθ]
      exact ne_of_gt (e.strictMono hij) this
    have hdiff_pos : 0 < e j - e i := sub_pos.mpr (e.strictMono hij)
    have hq_rng := Complex.arg_mem_Ioc (c1_toComplex (q - p))
    have hr_rng := Complex.arg_mem_Ioc (c1_toComplex (r - p))
    have hdiff_lt : e j - e i < 2 * Real.pi := by
      have h1 : e j ≤ Real.pi := by rw [← hqθ]; exact hq_rng.2
      have h2 : -Real.pi < e i := by rw [← hrθ]; exact hr_rng.1
      linarith
    have hcos : Real.cos (e j - e i) ≤ 1 / 2 := by
      rw [← hqθ, ← hrθ]
      change Real.cos ((c1_toComplex (q - p)).arg - (c1_toComplex (r - p)).arg) ≤ 1 / 2
      rw [c1_cos_arg_sub p q r (hunit q hqS) (hunit r hrS)]
      exact c1_inner_le_half_of_dist_ge_one (hunit q hqS) (hunit r hrS) (hsep q hqS r hrS hne)
    exact c1_angle_gap_of_cos_le_half (le_of_lt hdiff_pos) hdiff_lt hcos
  have hstep : ∀ m : ℕ, (hm : m < k) → e ⟨0, hk_pos⟩ + (m : ℝ) * (Real.pi / 3) ≤ e ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm0 : m < k := Nat.lt_of_succ_lt hm
      have hprev := ih hm0
      have hg := (hgap ⟨m, hm0⟩ ⟨m + 1, hm⟩ (Nat.lt_succ_self m)).1
      push_cast
      linarith
  have hlast_pos : 0 < k - 1 := by omega
  have hlast_lt : k - 1 < k := by omega
  have hlow := hstep (k - 1) hlast_lt
  have hhi := (hgap ⟨0, hk_pos⟩ ⟨k - 1, hlast_lt⟩ hlast_pos).2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_real : ((k - 1 : ℕ) : ℝ) ≤ 5 := by nlinarith
  have hk_nat : k - 1 ≤ 5 := by exact_mod_cast hk_real
  omega

lemma c1_unit_neighbors_card_le_five_of_no_tri (p : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hunit : ∀ q ∈ S, dist p q = 1)
    (hsep : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → dist q r > 1) :
    S.card ≤ 5 := by
  classical
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => (c1_toComplex (q - p)).arg
  have hθ_inj : Set.InjOn θ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro q hq r hr heq
    by_contra hne
    have hcos := c1_cos_arg_sub p q r (hunit q hq) (hunit r hr)
    have hlt := c1_inner_lt_half_of_dist_gt_one (hunit q hq) (hunit r hr) (hsep q hq r hr hne)
    change θ q = θ r at heq
    have hzero : (c1_toComplex (q - p)).arg - (c1_toComplex (r - p)).arg = 0 := sub_eq_zero.mpr heq
    rw [hzero, Real.cos_zero] at hcos
    linarith
  let T : Finset ℝ := S.image θ
  have hcard : T.card = S.card := Finset.card_image_of_injOn hθ_inj
  rw [← hcard]
  set k := T.card with hk_def
  by_cases h0 : k ≤ 1
  · omega
  let e : Fin k ↪o ℝ := T.orderEmbOfFin hk_def.symm
  have hk_pos : 0 < k := by omega
  have he_mem : ∀ i : Fin k, e i ∈ T := fun i => Finset.orderEmbOfFin_mem T hk_def.symm i
  have hgap : ∀ i j : Fin k, i < j → Real.pi / 3 < e j - e i ∧ e j - e i < 5 * Real.pi / 3 := by
    intro i j hij
    obtain ⟨q, hqS, hqθ⟩ := Finset.mem_image.mp (he_mem j)
    obtain ⟨r, hrS, hrθ⟩ := Finset.mem_image.mp (he_mem i)
    have hne : q ≠ r := by
      intro h; subst h
      have : e j = e i := by rw [← hqθ, hrθ]
      exact ne_of_gt (e.strictMono hij) this
    have hdiff_pos : 0 < e j - e i := sub_pos.mpr (e.strictMono hij)
    have hq_rng := Complex.arg_mem_Ioc (c1_toComplex (q - p))
    have hr_rng := Complex.arg_mem_Ioc (c1_toComplex (r - p))
    have hdiff_lt : e j - e i < 2 * Real.pi := by
      have h1 : e j ≤ Real.pi := by rw [← hqθ]; exact hq_rng.2
      have h2 : -Real.pi < e i := by rw [← hrθ]; exact hr_rng.1
      linarith
    have hcos : Real.cos (e j - e i) < 1 / 2 := by
      rw [← hqθ, ← hrθ]
      change Real.cos ((c1_toComplex (q - p)).arg - (c1_toComplex (r - p)).arg) < 1 / 2
      rw [c1_cos_arg_sub p q r (hunit q hqS) (hunit r hrS)]
      exact c1_inner_lt_half_of_dist_gt_one (hunit q hqS) (hunit r hrS) (hsep q hqS r hrS hne)
    exact c1_angle_gap_of_cos_lt_half (le_of_lt hdiff_pos) hdiff_lt hcos
  have hstep : ∀ m : ℕ, (hm : m < k) → e ⟨0, hk_pos⟩ + (m : ℝ) * (Real.pi / 3) ≤ e ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm0 : m < k := Nat.lt_of_succ_lt hm
      have hprev := ih hm0
      have hg := (hgap ⟨m, hm0⟩ ⟨m + 1, hm⟩ (Nat.lt_succ_self m)).1
      push_cast
      linarith
  have hlast_pos : 0 < k - 1 := by omega
  have hlast_lt : k - 1 < k := by omega
  have hlow := hstep (k - 1) hlast_lt
  have hhi := (hgap ⟨0, hk_pos⟩ ⟨k - 1, hlast_lt⟩ hlast_pos).2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_real : ((k - 1 : ℕ) : ℝ) < 5 := by nlinarith
  have hk_nat : k - 1 < 5 := by exact_mod_cast hk_real
  omega

lemma c1_no_tri_dist_gt_one {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos99.HasMinDist1 A) (hno : ¬ c1_HasEquilateralTriangle A)
    {p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hqr_ne : q ≠ r) (hpq : dist p q = 1) (hpr : dist p r = 1) :
    dist q r > 1 := by
  have hge : dist q r ≥ 1 := hA.1 q hq r hr hqr_ne
  refine lt_of_le_of_ne hge ?_
  intro heq
  exact hno ⟨p, hp, q, hq, r, hr, hpq, heq.symm, hpr⟩

lemma c1_unit_deg_le_six {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos99.HasMinDist1 A) {p : EuclideanSpace ℝ (Fin 2)}
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hSA : S ⊆ A) (hunit : ∀ q ∈ S, dist p q = 1) :
    S.card ≤ 6 :=
  c1_unit_neighbors_card_le_six p S hunit
    (fun q hq r hr hne => hA.1 q (hSA hq) r (hSA hr) hne)

lemma c1_unit_deg_le_five_of_no_tri {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos99.HasMinDist1 A) (hno : ¬ c1_HasEquilateralTriangle A)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hSA : S ⊆ A) (hunit : ∀ q ∈ S, dist p q = 1) :
    S.card ≤ 5 :=
  c1_unit_neighbors_card_le_five_of_no_tri p S hunit
    (fun q hq r hr hne =>
      c1_no_tri_dist_gt_one hA hno hp (hSA hq) (hSA hr) hne (hunit q hq) (hunit r hr))

lemma c1_unit_pairs_card_le_five_mul {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos99.HasMinDist1 A) (hno : ¬ c1_HasEquilateralTriangle A)
    (E : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ A ∧ dist e.1 e.2 = 1) :
    E.card ≤ 5 * A.card := by
  classical
  have hsub : E ⊆ A.biUnion (fun p => (A.filter (fun q => dist p q = 1)).map
      ⟨fun q => (p, q), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    intro ⟨p, q⟩ he
    obtain ⟨hp, hq, hd⟩ := hE (p, q) he
    refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
    exact ⟨q, ⟨hq, hd⟩, rfl⟩
  calc E.card
      ≤ (A.biUnion (fun p => (A.filter (fun q => dist p q = 1)).map
          ⟨fun q => (p, q), fun _ _ h => (Prod.mk.inj h).2⟩)).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ A, ((A.filter (fun q => dist p q = 1)).map
          ⟨fun q => (p, q), fun _ _ h => (Prod.mk.inj h).2⟩).card := Finset.card_biUnion_le
    _ = ∑ p ∈ A, (A.filter (fun q => dist p q = 1)).card := by
          refine Finset.sum_congr rfl (fun p _ => Finset.card_map _)
    _ ≤ ∑ _p ∈ A, 5 := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          exact c1_unit_deg_le_five_of_no_tri hA hno hp _ (Finset.filter_subset _ _)
            (fun q hq => (Finset.mem_filter.mp hq).2)
    _ = 5 * A.card := by simp [mul_comm]

lemma c1_diam_ge_one {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : Erdos99.HasMinDist1 A) :
    1 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨p, hp, q, hq, hd⟩ := hA.2
  have hle := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
    (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq)
  linarith

lemma c1_exists_dist_eq_diam {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hne : A.Nonempty) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have hne2 : (A ×ˢ A).Nonempty := hne.product hne
  obtain ⟨⟨p, q⟩, hpq_mem, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun x => dist x.1 x.2) hne2
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq_mem
  refine ⟨p, hp, q, hq, le_antisymm ?_ ?_⟩
  · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq)
  · refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
    intro x hx y hy
    exact hmax (x, y) (Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩)

lemma c1_diam_image_smul (A : Finset (EuclideanSpace ℝ (Fin 2))) {c : ℝ} (hc : 0 ≤ c) :
    Metric.diam ((A.image (fun p => c • p) : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) =
    c * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [Metric.diam_empty]
  · obtain ⟨p, hp, q, hq, hdpq⟩ := c1_exists_dist_eq_diam hne
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (mul_nonneg hc Metric.diam_nonneg) ?_
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hdist : dist (c • u) (c • v) = c * dist u v := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc, ← dist_eq_norm]
      rw [hdist]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv)) hc
    · have hmemp : c • p ∈ A.image (fun p => c • p) := Finset.mem_image_of_mem _ hp
      have hmemq : c • q ∈ A.image (fun p => c • p) := Finset.mem_image_of_mem _ hq
      have hle := Metric.dist_le_diam_of_mem (A.image (fun p => c • p)).finite_toSet.isBounded
        (Finset.mem_coe.mpr hmemp) (Finset.mem_coe.mpr hmemq)
      have hdist : dist (c • p) (c • q) = c * dist p q := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc, ← dist_eq_norm]
      rw [hdist, hdpq] at hle
      exact hle

noncomputable def c1_unitNeighbors (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.filter _ (fun q => dist p q = 1) (Classical.decPred _) A

noncomputable def c1_unitDeg (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (c1_unitNeighbors A p).card

lemma c1_mem_unitNeighbors {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ c1_unitNeighbors A p ↔ q ∈ A ∧ dist p q = 1 := by
  simp only [c1_unitNeighbors, Finset.mem_filter]

lemma c2_norm_sq_quad (d dv dw : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖d + t • dv + t ^ 2 • dw‖ ^ 2 - ‖d‖ ^ 2 =
      2 * t * inner ℝ d dv +
      t ^ 2 * (‖dv‖ ^ 2 + 2 * inner ℝ d dw) +
      2 * t ^ 3 * inner ℝ dv dw +
      t ^ 4 * ‖dw‖ ^ 2 := by
  have h1 : ‖(d + t • dv) + t ^ 2 • dw‖ ^ 2 =
      ‖d + t • dv‖ ^ 2 + 2 * inner ℝ (d + t • dv) (t ^ 2 • dw) + ‖t ^ 2 • dw‖ ^ 2 :=
    norm_add_sq_real (d + t • dv) (t ^ 2 • dw)
  have h2 : ‖d + t • dv‖ ^ 2 = ‖d‖ ^ 2 + 2 * inner ℝ d (t • dv) + ‖t • dv‖ ^ 2 :=
    norm_add_sq_real d (t • dv)
  have h3 : inner ℝ (d + t • dv) (t ^ 2 • dw) =
      t ^ 2 * inner ℝ d dw + t ^ 3 * inner ℝ dv dw := by
    rw [inner_add_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have h4 : inner ℝ d (t • dv) = t * inner ℝ d dv := by
    rw [inner_smul_right]
  have h5 : ‖t • dv‖ ^ 2 = t ^ 2 * ‖dv‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h6 : ‖t ^ 2 • dw‖ ^ 2 = t ^ 4 * ‖dw‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  linarith

lemma c2_exists_hasMinDist1_le_diam
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)),
      B.card = A.card ∧ Erdos99.HasMinDist1 B ∧
      Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ≤
        Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have h1 : 1 < A.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  let P := (A ×ˢ A).filter (fun x => x.1 ≠ x.2)
  have hPne : P.Nonempty := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
  obtain ⟨x₀, hx₀P, hx₀min⟩ := Finset.exists_min_image P (fun x => dist x.1 x.2) hPne
  have hx₀_mem := Finset.mem_filter.mp hx₀P
  have hx₀_prod := Finset.mem_product.mp hx₀_mem.1
  have hx₀1 : x₀.1 ∈ A := hx₀_prod.1
  have hx₀2 : x₀.2 ∈ A := hx₀_prod.2
  have hx₀ne : x₀.1 ≠ x₀.2 := hx₀_mem.2
  set m : ℝ := dist x₀.1 x₀.2
  have hm_ge : 1 ≤ m := hsep x₀.1 hx₀1 x₀.2 hx₀2 hx₀ne
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge
  set c : ℝ := 1 / m
  have hc_pos : 0 < c := div_pos zero_lt_one hm_pos
  have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
  have hc_le : c ≤ 1 := div_le_one_of_le₀ hm_ge (le_of_lt hm_pos)
  have hcm : c * m = 1 := one_div_mul_cancel (ne_of_gt hm_pos)
  have hdist_smul : ∀ p q : EuclideanSpace ℝ (Fin 2), dist (c • p) (c • q) = c * dist p q := by
    intro p q
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc_nonneg]
  have hinj : Function.Injective (fun p : EuclideanSpace ℝ (Fin 2) => c • p) := by
    intro p q hpq
    dsimp only at hpq
    have hsub : c • (p - q) = 0 := by rw [smul_sub, hpq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (ne_of_gt hc_pos))
  refine ⟨A.image (fun p => c • p), Finset.card_image_of_injective A hinj, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro p' hp' q' hq' hpq'
      rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h => hpq' (by rw [h])
      have hmemP : (p, q) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
      have hle : m ≤ dist p q := hx₀min (p, q) hmemP
      rw [hdist_smul, ge_iff_le]
      calc (1 : ℝ) = c * m := hcm.symm
        _ ≤ c * dist p q := mul_le_mul_of_nonneg_left hle hc_nonneg
    · refine ⟨c • x₀.1, Finset.mem_image.mpr ⟨x₀.1, hx₀1, rfl⟩,
        c • x₀.2, Finset.mem_image.mpr ⟨x₀.2, hx₀2, rfl⟩, ?_⟩
      rw [hdist_smul]
      exact hcm
  · rw [c1_diam_image_smul A hc_nonneg]
    have hd_nn : 0 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := Metric.diam_nonneg
    calc c * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
        ≤ 1 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
          mul_le_mul_of_nonneg_right hc_le hd_nn
      _ = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := one_mul _

lemma c2_exists_pos_unit_ge_one (d dv dw : EuclideanSpace ℝ (Fin 2)) (hd : ‖d‖ = 1)
    (hcond : 0 < inner ℝ d dv ∨
      (inner ℝ d dv = 0 ∧ ((dv = 0 ∧ dw = 0) ∨ 0 < ‖dv‖ ^ 2 + 2 * inner ℝ d dw))) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t ≤ τ → 1 ≤ ‖d + t • dv + t ^ 2 • dw‖ := by
  set a : ℝ := inner ℝ d dv
  set b : ℝ := ‖dv‖ ^ 2 + 2 * inner ℝ d dw
  set c : ℝ := inner ℝ dv dw
  have hsq : ∀ t : ℝ, ‖d + t • dv + t ^ 2 • dw‖ ^ 2 - 1 =
      2 * t * a + t ^ 2 * b + 2 * t ^ 3 * c + t ^ 4 * ‖dw‖ ^ 2 := by
    intro t
    have h := c2_norm_sq_quad d dv dw t
    rw [hd, one_pow] at h
    exact h
  rcases hcond with ha | ⟨ha, hcase⟩
  · set M : ℝ := |b| + 2 * |c| + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨min 1 (a / M), lt_min zero_lt_one (div_pos ha hM_pos), ?_⟩
    intro t ht0 ht_le
    have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
    have htM : t * M ≤ a := by
      have h1 : t ≤ a / M := le_trans ht_le (min_le_right _ _)
      exact (le_div_iff₀ hM_pos).mp h1
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have hb_ge : -(t * |b|) ≤ t * b := by
      have := neg_abs_le b
      nlinarith
    have hc_ge : -(2 * t * |c|) ≤ 2 * t ^ 2 * c := by
      have h1 : -|c| ≤ c := neg_abs_le c
      have h2 : 0 ≤ t ^ 2 := sq_nonneg t
      have h3 : -(2 * t ^ 2 * |c|) ≤ 2 * t ^ 2 * c := by nlinarith
      have h4 : 0 ≤ |c| := abs_nonneg c
      nlinarith
    have hlin : 0 ≤ 2 * a + t * b + 2 * t ^ 2 * c := by
      have hsum : t * |b| + 2 * t * |c| ≤ t * M := by
        dsimp [M]; nlinarith
      nlinarith
    have hge1 : 1 ≤ ‖d + t • dv + t ^ 2 • dw‖ ^ 2 := by
      have hq := hsq t
      have h4 : 0 ≤ t ^ 4 * ‖dw‖ ^ 2 := by positivity
      have hmul : 0 ≤ t * (2 * a + t * b + 2 * t ^ 2 * c) := mul_nonneg (le_of_lt ht0) hlin
      nlinarith
    nlinarith [norm_nonneg (d + t • dv + t ^ 2 • dw)]
  · rcases hcase with ⟨hdv, hdw⟩ | hb
    · refine ⟨1, zero_lt_one, ?_⟩
      intro t _ _
      simp only [hdv, hdw, smul_zero, add_zero, hd, le_refl]
    · set M : ℝ := 2 * |c| + 1
      have hM_pos : 0 < M := by positivity
      refine ⟨b / M, div_pos hb hM_pos, ?_⟩
      intro t ht0 ht_le
      have htM : t * M ≤ b := (le_div_iff₀ hM_pos).mp ht_le
      have hc_ge : -(2 * t * |c|) ≤ 2 * t * c := by
        have := neg_abs_le c
        nlinarith
      have hlin : 0 ≤ b + 2 * t * c := by
        dsimp [M] at htM
        nlinarith
      have hge1 : 1 ≤ ‖d + t • dv + t ^ 2 • dw‖ ^ 2 := by
        have hq := hsq t
        rw [ha] at hq
        have h4 : 0 ≤ t ^ 4 * ‖dw‖ ^ 2 := by positivity
        have hmul : 0 ≤ t ^ 2 * (b + 2 * t * c) := mul_nonneg (sq_nonneg t) hlin
        nlinarith
      nlinarith [norm_nonneg (d + t • dv + t ^ 2 • dw)]

lemma c2_exists_pos_gt_one_ge_one (d dv dw : EuclideanSpace ℝ (Fin 2)) (hd : 1 < ‖d‖) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t ≤ τ → 1 ≤ ‖d + t • dv + t ^ 2 • dw‖ := by
  set M : ℝ := ‖dv‖ + ‖dw‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 ((‖d‖ - 1) / M), lt_min zero_lt_one (div_pos (by linarith) hM_pos), ?_⟩
  intro t ht0 ht_le
  have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
  have htM : t * M ≤ ‖d‖ - 1 := (le_div_iff₀ hM_pos).mp (le_trans ht_le (min_le_right _ _))
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have htri : ‖d‖ ≤ ‖d + t • dv + t ^ 2 • dw‖ + ‖t • dv‖ + ‖t ^ 2 • dw‖ := by
    have heq : d = (d + t • dv + t ^ 2 • dw) + (-(t • dv) + -(t ^ 2 • dw)) := by abel
    calc ‖d‖ = ‖(d + t • dv + t ^ 2 • dw) + (-(t • dv) + -(t ^ 2 • dw))‖ := congrArg norm heq
      _ ≤ ‖d + t • dv + t ^ 2 • dw‖ + ‖-(t • dv) + -(t ^ 2 • dw)‖ := norm_add_le _ _
      _ ≤ ‖d + t • dv + t ^ 2 • dw‖ + (‖-(t • dv)‖ + ‖-(t ^ 2 • dw)‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖d + t • dv + t ^ 2 • dw‖ + ‖t • dv‖ + ‖t ^ 2 • dw‖ := by
          rw [norm_neg, norm_neg]; ring
  have h1 : ‖t • dv‖ = t * ‖dv‖ := by rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
  have h2 : ‖t ^ 2 • dw‖ = t ^ 2 * ‖dw‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
  have h3 : t * ‖dv‖ + t ^ 2 * ‖dw‖ ≤ t * M := by
    dsimp [M]; nlinarith [norm_nonneg dw]
  linarith

lemma c2_exists_pos_lt_diam (d dv dw : EuclideanSpace ℝ (Fin 2)) {D : ℝ} (hd : ‖d‖ < D) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t ≤ τ → ‖d + t • dv + t ^ 2 • dw‖ < D := by
  set M : ℝ := ‖dv‖ + ‖dw‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 ((D - ‖d‖) / (2 * M)), lt_min zero_lt_one (div_pos (by linarith) (by positivity)), ?_⟩
  intro t ht0 ht_le
  have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
  have htM : t * (2 * M) ≤ D - ‖d‖ :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp (le_trans ht_le (min_le_right _ _))
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have htri : ‖d + t • dv + t ^ 2 • dw‖ ≤ ‖d‖ + ‖t • dv‖ + ‖t ^ 2 • dw‖ := by
    calc ‖d + t • dv + t ^ 2 • dw‖ ≤ ‖d + t • dv‖ + ‖t ^ 2 • dw‖ := norm_add_le _ _
      _ ≤ ‖d‖ + ‖t • dv‖ + ‖t ^ 2 • dw‖ := by gcongr; exact norm_add_le _ _
  have h1 : ‖t • dv‖ = t * ‖dv‖ := by rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
  have h2 : ‖t ^ 2 • dw‖ = t ^ 2 * ‖dw‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
  have h3 : t * ‖dv‖ + t ^ 2 * ‖dw‖ ≤ t * M := by
    dsimp [M]; nlinarith [norm_nonneg dw]
  nlinarith

lemma c2_exists_pos_diam_lt (d dv dw : EuclideanSpace ℝ (Fin 2)) {D : ℝ}
    (hD : 0 < D) (hd : ‖d‖ = D)
    (hcond : inner ℝ d dv < 0 ∨
      (inner ℝ d dv = 0 ∧ ‖dv‖ ^ 2 + 2 * inner ℝ d dw < 0)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t ≤ τ → ‖d + t • dv + t ^ 2 • dw‖ < D := by
  set a : ℝ := inner ℝ d dv
  set b : ℝ := ‖dv‖ ^ 2 + 2 * inner ℝ d dw
  set c : ℝ := inner ℝ dv dw
  have hsq : ∀ t : ℝ, ‖d + t • dv + t ^ 2 • dw‖ ^ 2 - D ^ 2 =
      2 * t * a + t ^ 2 * b + 2 * t ^ 3 * c + t ^ 4 * ‖dw‖ ^ 2 := by
    intro t
    have h := c2_norm_sq_quad d dv dw t
    rw [hd] at h
    exact h
  rcases hcond with ha | ⟨ha, hb⟩
  · set M : ℝ := |b| + 2 * |c| + ‖dw‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨min 1 ((-a) / M), lt_min zero_lt_one (div_pos (by linarith) hM_pos), ?_⟩
    intro t ht0 ht_le
    have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
    have htM : t * M ≤ -a := (le_div_iff₀ hM_pos).mp (le_trans ht_le (min_le_right _ _))
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have ht3 : t ^ 3 ≤ t := by nlinarith
    have hb_le : t * b ≤ t * |b| := by nlinarith [le_abs_self b]
    have hc_le : 2 * t ^ 2 * c ≤ 2 * t * |c| := by
      have h1 : c ≤ |c| := le_abs_self c
      have h2 : 0 ≤ t ^ 2 := sq_nonneg t
      have h3 : 2 * t ^ 2 * c ≤ 2 * t ^ 2 * |c| := by nlinarith
      nlinarith [abs_nonneg c]
    have hw_le : t ^ 3 * ‖dw‖ ^ 2 ≤ t * ‖dw‖ ^ 2 := by nlinarith [sq_nonneg ‖dw‖]
    have hlin : 2 * a + t * b + 2 * t ^ 2 * c + t ^ 3 * ‖dw‖ ^ 2 < 0 := by
      have hsum : t * |b| + 2 * t * |c| + t * ‖dw‖ ^ 2 ≤ t * M := by
        dsimp [M]; nlinarith
      nlinarith
    have hlt : ‖d + t • dv + t ^ 2 • dw‖ ^ 2 < D ^ 2 := by
      have hq := hsq t
      have hmul : t * (2 * a + t * b + 2 * t ^ 2 * c + t ^ 3 * ‖dw‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg ht0 hlin
      nlinarith
    nlinarith [norm_nonneg (d + t • dv + t ^ 2 • dw)]
  · set M : ℝ := 2 * |c| + ‖dw‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨min 1 ((-b) / (2 * M)), lt_min zero_lt_one (div_pos (by linarith) (by positivity)), ?_⟩
    intro t ht0 ht_le
    have ht1 : t ≤ 1 := le_trans ht_le (min_le_left _ _)
    have htM : t * (2 * M) ≤ -b :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp (le_trans ht_le (min_le_right _ _))
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have hc_le : 2 * t * c ≤ 2 * t * |c| := by nlinarith [le_abs_self c]
    have hw_le : t ^ 2 * ‖dw‖ ^ 2 ≤ t * ‖dw‖ ^ 2 := by nlinarith [sq_nonneg ‖dw‖]
    have hlin : b + 2 * t * c + t ^ 2 * ‖dw‖ ^ 2 < 0 := by
      have hsum : 2 * t * |c| + t * ‖dw‖ ^ 2 ≤ t * M := by
        dsimp [M]; nlinarith
      nlinarith
    have hlt : ‖d + t • dv + t ^ 2 • dw‖ ^ 2 < D ^ 2 := by
      have hq := hsq t
      rw [ha] at hq
      have hmul : t ^ 2 * (b + 2 * t * c + t ^ 2 * ‖dw‖ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos ht0) hlin
      nlinarith
    nlinarith [norm_nonneg (d + t • dv + t ^ 2 • dw)]

noncomputable def c2_unitComp (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.filter _ (fun q => Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p q)
    (Classical.decPred _) A

lemma c2_mem_unitComp {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ c2_unitComp A p ↔
      q ∈ A ∧ Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p q := by
  classical
  dsimp only [c2_unitComp]
  rw [Finset.mem_filter]

lemma c2_unitComp_eq_of_dist_one {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ A) (hq : q ∈ A) (hdist : dist p q = 1) :
    c2_unitComp A p = c2_unitComp A q := by
  ext r
  simp only [c2_mem_unitComp]
  constructor
  · rintro ⟨hr, hpr⟩
    refine ⟨hr, Relation.ReflTransGen.head ⟨hq, hp, ?_⟩ hpr⟩
    rwa [dist_comm]
  · rintro ⟨hr, hqr⟩
    exact ⟨hr, Relation.ReflTransGen.head ⟨hp, hq, hdist⟩ hqr⟩

noncomputable def c2_rep (S : Finset (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) :=
  @dite _ S.Nonempty (Classical.propDecidable _) (fun h => h.choose) (fun _ => 0)

lemma c2_diam_le_of_isDiamMin
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card)
    (hmin : c1_IsDiamMin A.card A)
    (hBcard : B.card = A.card)
    (hBsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) :
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤
      Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨C, hCcard, hCmin1, hCdiam⟩ :=
    c2_exists_hasMinDist1_le_diam (by omega : 2 ≤ B.card) hBsep
  have hCmem : C ∈ {S : Finset (EuclideanSpace ℝ (Fin 2)) |
      S.card = A.card ∧ Erdos99.HasMinDist1 S} :=
    ⟨hCcard.trans hBcard, hCmin1⟩
  exact le_trans (hmin.2.2 hCmem) hCdiam

lemma c2_diam_gt_one_of_card_ge_four
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 4 ≤ A.card)
    (hA : Erdos99.HasMinDist1 A) :
    1 < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_contra hle
  push Not at hle
  have hdist_one : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 := by
    intro p hp q hq hpq
    have hge : 1 ≤ dist p q := hA.1 p hp q hq hpq
    have hle' : dist p q ≤ 1 :=
      le_trans (Metric.dist_le_diam_of_mem (Finset.finite_toSet A).isBounded hp hq) hle
    linarith
  have h0 : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := h0
  have h1 : (A.erase p).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega)
  obtain ⟨q, hq1⟩ := h1
  have hqp : q ≠ p := (Finset.mem_erase.mp hq1).1
  have hq : q ∈ A := (Finset.mem_erase.mp hq1).2
  have h2 : ((A.erase p).erase q).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq1, Finset.card_erase_of_mem hp]; omega)
  obtain ⟨r, hr2⟩ := h2
  have hrq : r ≠ q := (Finset.mem_erase.mp hr2).1
  have hr1 : r ∈ A.erase p := (Finset.mem_erase.mp hr2).2
  have hrp : r ≠ p := (Finset.mem_erase.mp hr1).1
  have hr : r ∈ A := (Finset.mem_erase.mp hr1).2
  have h3 : (((A.erase p).erase q).erase r).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hr2, Finset.card_erase_of_mem hq1, Finset.card_erase_of_mem hp]
      omega)
  obtain ⟨u, hu3⟩ := h3
  have hur : u ≠ r := (Finset.mem_erase.mp hu3).1
  have hu2 : u ∈ (A.erase p).erase q := (Finset.mem_erase.mp hu3).2
  have huq : u ≠ q := (Finset.mem_erase.mp hu2).1
  have hu1 : u ∈ A.erase p := (Finset.mem_erase.mp hu2).2
  have hup : u ≠ p := (Finset.mem_erase.mp hu1).1
  have hu : u ∈ A := (Finset.mem_erase.mp hu1).2
  exact c1_no_unit_K4 p q r u
    (hdist_one p hp q hq hqp.symm)
    (hdist_one p hp r hr hrp.symm)
    (hdist_one p hp u hu hup.symm)
    (hdist_one q hq r hr hrq.symm)
    (hdist_one q hq u hu huq.symm)
    (hdist_one r hr u hu hur.symm)

noncomputable def c2_mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

noncomputable def c2_barycenter (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  ((1 : ℝ) / (S.card : ℝ)) • ∑ x ∈ S, x

lemma c3_diam_min_le_two_mul_sqrt {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hn : 2 ≤ n) (hmin : c1_IsDiamMin n A) :
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * (Nat.sqrt n : ℝ) := by
  let k : ℕ := Nat.sqrt n
  let hexPt : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) :=
    fun ij => c2_mkPt ((ij.1 : ℝ) + (ij.2 : ℝ) / 2) ((ij.2 : ℝ) * Real.sqrt 3 / 2)
  have hmk0 : ∀ x y : ℝ, c2_mkPt x y 0 = x := fun _ _ => rfl
  have hmk1 : ∀ x y : ℝ, c2_mkPt x y 1 = y := fun _ _ => rfl
  have hdist_sq : ∀ a b : ℤ × ℤ,
      dist (hexPt a) (hexPt b) ^ 2 =
        ((a.1 - b.1 : ℤ) : ℝ) ^ 2 + ((a.1 - b.1 : ℤ) : ℝ) * ((a.2 - b.2 : ℤ) : ℝ) +
          ((a.2 - b.2 : ℤ) : ℝ) ^ 2 := by
    intro a b
    rw [c1_dist_sq_eq]
    simp only [hexPt, hmk0, hmk1, Int.cast_sub]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsep_hex : ∀ a b : ℤ × ℤ, a ≠ b → 1 ≤ dist (hexPt a) (hexPt b) := by
    intro a b hab
    have hint : (1 : ℤ) ≤ (a.1 - b.1) ^ 2 + (a.1 - b.1) * (a.2 - b.2) + (a.2 - b.2) ^ 2 := by
      set x : ℤ := a.1 - b.1
      set y : ℤ := a.2 - b.2
      have hxy : x ≠ 0 ∨ y ≠ 0 := by
        by_contra h
        apply hab
        have hx0 : x = 0 := by by_contra hx; exact h (Or.inl hx)
        have hy0 : y = 0 := by by_contra hy; exact h (Or.inr hy)
        exact Prod.ext (by omega) (by omega)
      have h4 : 4 * (x ^ 2 + x * y + y ^ 2) = (2 * x + y) ^ 2 + 3 * y ^ 2 := by ring
      rcases hxy with hx | hy
      · by_cases hy0 : y = 0
        · have hx2 : (0 : ℤ) < x ^ 2 := sq_pos_of_ne_zero hx
          rw [hy0]; linarith
        · have hy2 : (0 : ℤ) < y ^ 2 := sq_pos_of_ne_zero hy0
          have hsq : 0 ≤ (2 * x + y) ^ 2 := sq_nonneg _
          omega
      · have hy2 : (0 : ℤ) < y ^ 2 := sq_pos_of_ne_zero hy
        have hsq : 0 ≤ (2 * x + y) ^ 2 := sq_nonneg _
        omega
    have hreal : (1 : ℝ) ≤ dist (hexPt a) (hexPt b) ^ 2 := by
      rw [hdist_sq]
      exact_mod_cast hint
    have hnn : 0 ≤ dist (hexPt a) (hexPt b) := dist_nonneg
    nlinarith
  have hinj : Function.Injective hexPt := by
    intro a b hab
    by_contra hne
    have h1 := hsep_hex a b hne
    rw [hab, dist_self] at h1
    linarith
  let G : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) 0
  have hGcard : n ≤ G.card := by
    have h1 : (Finset.Icc (0 : ℤ) (k : ℤ)).card = k + 1 := by
      rw [Int.card_Icc]; omega
    have h2 : (Finset.Icc (-(k : ℤ)) 0).card = k + 1 := by
      rw [Int.card_Icc]; omega
    have h3 : G.card = (k + 1) * (k + 1) := by
      simp only [G, Finset.card_product, h1, h2]
    have hlt : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    omega
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := G.image hexPt
  have hPcard : n ≤ P.card := by
    rw [Finset.card_image_of_injective _ hinj]
    exact hGcard
  rcases Finset.exists_subset_card_eq hPcard with ⟨B, hBP, hBcard⟩
  have hBsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hpq
    rcases Finset.mem_image.mp (hBP hp) with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp (hBP hq) with ⟨b, _, rfl⟩
    exact hsep_hex a b (fun h => hpq (congrArg hexPt h))
  have hrad : ∀ a ∈ G, dist (hexPt a) (hexPt (0, 0)) ≤ (k : ℝ) := by
    intro a ha
    rcases Finset.mem_product.mp ha with ⟨ha1, ha2⟩
    rcases Finset.mem_Icc.mp ha1 with ⟨h1lo, h1hi⟩
    rcases Finset.mem_Icc.mp ha2 with ⟨h2lo, h2hi⟩
    have h1lo' : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast h1lo
    have h1hi' : (a.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1hi
    have h2lo' : -(k : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast h2lo
    have h2hi' : (a.2 : ℝ) ≤ (0 : ℝ) := by exact_mod_cast h2hi
    have hsq : dist (hexPt a) (hexPt (0, 0)) ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [hdist_sq]
      simp only [sub_zero]
      by_cases hle : (a.1 : ℝ) ≤ -(a.2 : ℝ) <;> nlinarith
    have hnn : 0 ≤ dist (hexPt a) (hexPt (0, 0)) := dist_nonneg
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hBdiam : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * (k : ℝ) := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro p hp q hq
    rcases Finset.mem_image.mp (hBP hp) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (hBP hq) with ⟨b, hb, rfl⟩
    have htri := dist_triangle (hexPt a) (hexPt (0, 0)) (hexPt b)
    rw [dist_comm (hexPt (0, 0)) (hexPt b)] at htri
    linarith [hrad a ha, hrad b hb]
  have hAcard : A.card = n := hmin.1
  have hA_le_B : Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤
      Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply c2_diam_le_of_isDiamMin (by omega)
    · rw [hAcard]; exact hmin
    · rw [hAcard, hBcard]
    · exact hBsep
  exact le_trans hA_le_B hBdiam

lemma c2_no_second_order_shrink
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card)
    (hA : Erdos99.HasMinDist1 A) (hmin : c1_IsDiamMin A.card A)
    (v w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
      0 < inner ℝ (p - q) (v p - v q) ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ((v p - v q = 0 ∧ w p - w q = 0) ∨
          0 < ‖v p - v q‖ ^ 2 + 2 * inner ℝ (p - q) (w p - w q))))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A,
      dist p q = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) →
      inner ℝ (p - q) (v p - v q) < 0 ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ‖v p - v q‖ ^ 2 + 2 * inner ℝ (p - q) (w p - w q) < 0)) :
    False := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  set D : ℝ := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  have hD_ge : 1 ≤ D := c1_diam_ge_one hA
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge
  have hpair : ∀ x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ∃ τ : ℝ, 0 < τ ∧
        (x.1 ∈ A → x.2 ∈ A → ∀ t : ℝ, 0 < t → t ≤ τ →
          (x.1 ≠ x.2 → 1 ≤ ‖(x.1 - x.2) + t • (v x.1 - v x.2) + t ^ 2 • (w x.1 - w x.2)‖) ∧
          ‖(x.1 - x.2) + t • (v x.1 - v x.2) + t ^ 2 • (w x.1 - w x.2)‖ < D) := by
    intro x
    by_cases hx : x.1 ∈ A ∧ x.2 ∈ A
    · rcases hx with ⟨hx1, hx2⟩
      by_cases heq : x.1 = x.2
      · refine ⟨1, zero_lt_one, ?_⟩
        intro _ _ t _ _
        refine ⟨fun hne => (hne heq).elim, ?_⟩
        simp only [heq, sub_self, smul_zero, add_zero, norm_zero, hD_pos]
      · have hdist_ge : 1 ≤ dist x.1 x.2 := hA.1 x.1 hx1 x.2 hx2 heq
        have hdist_le : dist x.1 x.2 ≤ D :=
          Metric.dist_le_diam_of_mem (Finset.finite_toSet A).isBounded hx1 hx2
        have hτ1 : ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ t : ℝ, 0 < t → t ≤ τ₁ →
            1 ≤ ‖(x.1 - x.2) + t • (v x.1 - v x.2) + t ^ 2 • (w x.1 - w x.2)‖ := by
          rcases lt_or_eq_of_le hdist_ge with hgt | h1
          · exact c2_exists_pos_gt_one_ge_one (x.1 - x.2) (v x.1 - v x.2) (w x.1 - w x.2)
              (by rwa [← dist_eq_norm])
          · exact c2_exists_pos_unit_ge_one (x.1 - x.2) (v x.1 - v x.2) (w x.1 - w x.2)
              (by rw [← dist_eq_norm, h1.symm]) (hunit x.1 hx1 x.2 hx2 h1.symm)
        have hτ2 : ∃ τ₂ : ℝ, 0 < τ₂ ∧ ∀ t : ℝ, 0 < t → t ≤ τ₂ →
            ‖(x.1 - x.2) + t • (v x.1 - v x.2) + t ^ 2 • (w x.1 - w x.2)‖ < D := by
          rcases lt_or_eq_of_le hdist_le with hlt | hD_eq
          · exact c2_exists_pos_lt_diam (x.1 - x.2) (v x.1 - v x.2) (w x.1 - w x.2)
              (by rwa [← dist_eq_norm])
          · exact c2_exists_pos_diam_lt (x.1 - x.2) (v x.1 - v x.2) (w x.1 - w x.2)
              hD_pos (by rwa [← dist_eq_norm]) (hdiam x.1 hx1 x.2 hx2 hD_eq)
        rcases hτ1 with ⟨τ₁, hτ₁_pos, hτ₁_ok⟩
        rcases hτ2 with ⟨τ₂, hτ₂_pos, hτ₂_ok⟩
        refine ⟨min τ₁ τ₂, lt_min hτ₁_pos hτ₂_pos, ?_⟩
        intro _ _ t ht0 ht_le
        exact ⟨fun _ => hτ₁_ok t ht0 (le_trans ht_le (min_le_left _ _)),
          hτ₂_ok t ht0 (le_trans ht_le (min_le_right _ _))⟩
    · refine ⟨1, zero_lt_one, ?_⟩
      intro h1 h2
      exact (hx ⟨h1, h2⟩).elim
  let τfn : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x => Classical.choose (hpair x)
  have hPne : (A ×ˢ A).Nonempty := hAne.product hAne
  obtain ⟨x₀, hx₀, hx₀min⟩ := Finset.exists_min_image (A ×ˢ A) τfn hPne
  set t : ℝ := τfn x₀
  have ht0 : 0 < t := (Classical.choose_spec (hpair x₀)).1
  have ht_spec : ∀ p ∈ A, ∀ q ∈ A,
      (p ≠ q → 1 ≤ ‖(p - q) + t • (v p - v q) + t ^ 2 • (w p - w q)‖) ∧
      ‖(p - q) + t • (v p - v q) + t ^ 2 • (w p - w q)‖ < D := by
    intro p hp q hq
    have hmem : (p, q) ∈ A ×ˢ A := Finset.mem_product.mpr ⟨hp, hq⟩
    exact (Classical.choose_spec (hpair (p, q))).2 hp hq t ht0 (hx₀min (p, q) hmem)
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p => p + t • v p + t ^ 2 • w p
  have hf_sub : ∀ p q : EuclideanSpace ℝ (Fin 2),
      f p - f q = (p - q) + t • (v p - v q) + t ^ 2 • (w p - w q) := by
    intro p q
    dsimp only [f]
    simp only [smul_sub]
    abel
  have hfinj : Set.InjOn f (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp q hq hfpq
    by_contra hne
    have hge := (ht_spec p hp q hq).1 hne
    have hzero : f p - f q = 0 := sub_eq_zero.mpr hfpq
    rw [← hf_sub p q, hzero, norm_zero] at hge
    linarith
  let B : Finset (EuclideanSpace ℝ (Fin 2)) := A.image f
  have hBcard : B.card = A.card := Finset.card_image_of_injOn hfinj
  have hBsep : ∀ p' ∈ B, ∀ q' ∈ B, p' ≠ q' → 1 ≤ dist p' q' := by
    intro p' hp' q' hq' hne'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    have hne : p ≠ q := fun h => hne' (by rw [h])
    rw [dist_eq_norm, hf_sub]
    exact (ht_spec p hp q hq).1 hne
  have hBne : B.Nonempty := hAne.image f
  obtain ⟨p', hp', q', hq', hBdiam⟩ := c1_exists_dist_eq_diam hBne
  rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
  have hBdiam_lt : Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) < D := by
    rw [← hBdiam, dist_eq_norm, hf_sub]
    exact (ht_spec p hp q hq).2
  have hAleB : D ≤ Metric.diam (B : Set (EuclideanSpace ℝ (Fin 2))) :=
    c2_diam_le_of_isDiamMin hcard hmin hBcard hBsep
  linarith

lemma c2_no_first_order_shrink
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card)
    (hA : Erdos99.HasMinDist1 A) (hmin : c1_IsDiamMin A.card A)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A,
      dist p q = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) →
      inner ℝ (p - q) (v p - v q) < 0) :
    False := by
  refine c2_no_second_order_shrink hcard hA hmin v (fun _ => 0) ?_ ?_
  · intro p hp q hq hdist
    rcases lt_or_eq_of_le (hunit p hp q hq hdist) with hpos | hzero
    · exact Or.inl hpos
    · right
      refine ⟨hzero.symm, ?_⟩
      by_cases hdv : v p - v q = 0
      · exact Or.inl ⟨hdv, sub_self 0⟩
      · right
        have hpos_norm : 0 < ‖v p - v q‖ := norm_pos_iff.mpr hdv
        rw [sub_self, inner_zero_right, mul_zero, add_zero]
        exact sq_pos_of_pos hpos_norm
  · intro p hp q hq hdist
    exact Or.inl (hdiam p hp q hq hdist)

lemma c2_no_comp_translation_shrink
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card)
    (hA : Erdos99.HasMinDist1 A) (hmin : c1_IsDiamMin A.card A)
    (t : Finset (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A,
      dist p q = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) →
      inner ℝ (p - q) (t (c2_unitComp A p) - t (c2_unitComp A q)) < 0) :
    False := by
  refine c2_no_first_order_shrink hcard hA hmin (fun p => t (c2_unitComp A p)) ?_ hdiam
  intro p hp q hq hdist
  have hcomp : c2_unitComp A p = c2_unitComp A q := c2_unitComp_eq_of_dist_one hp hq hdist
  rw [hcomp, sub_self, inner_zero_right]

lemma c2_exists_unit_edge_not_perp_or_diam_perp
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ A.card)
    (hA : Erdos99.HasMinDist1 A) (hmin : c1_IsDiamMin A.card A)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ inner ℝ (p - q) u ≠ 0) ∨
    (∃ p ∈ A, ∃ q ∈ A,
      dist p q = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      inner ℝ (p - q) u = 0) := by
  by_contra h
  push Not at h
  rcases h with ⟨hunit_perp, hdiam_ne⟩
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p => (-(inner ℝ p u)) • u
  have hv_inner : ∀ p q : EuclideanSpace ℝ (Fin 2),
      inner ℝ (p - q) (v p - v q) = -(inner ℝ (p - q) u) ^ 2 := by
    intro p q
    dsimp only [v]
    rw [← sub_smul, inner_smul_right, inner_sub_left]
    ring
  refine c2_no_first_order_shrink hcard hA hmin v ?_ ?_
  · intro p hp q hq hdist
    rw [hv_inner, hunit_perp p hp q hq hdist]
    norm_num
  · intro p hp q hq hdist
    rw [hv_inner]
    have hne : inner ℝ (p - q) u ≠ 0 := hdiam_ne p hp q hq hdist
    have hpos : 0 < (inner ℝ (p - q) u) ^ 2 := sq_pos_of_ne_zero hne
    linarith

lemma c4_toy_three_pts_radius_sq (x p q₁ q₂ : EuclideanSpace ℝ (Fin 2))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : 1 ≤ dist p q₁) (h2 : 1 ≤ dist p q₂) (h3 : 1 ≤ dist q₁ q₂)
    (hmax : 1 + δ ≤ dist p q₁ ∨ 1 + δ ≤ dist p q₂ ∨ 1 + δ ≤ dist q₁ q₂) :
    1 / 3 + 2 / 9 * δ + 1 / 9 * δ ^ 2 ≤
      max (dist p x ^ 2) (max (dist q₁ x ^ 2) (dist q₂ x ^ 2)) := by
  set u := p - x
  set v := q₁ - x
  set w := q₂ - x
  have hdu : dist p x = ‖u‖ := dist_eq_norm p x
  have hdv : dist q₁ x = ‖v‖ := dist_eq_norm q₁ x
  have hdw : dist q₂ x = ‖w‖ := dist_eq_norm q₂ x
  have hd1 : dist p q₁ = ‖u - v‖ := by
    rw [dist_eq_norm]
    have hsub : p - q₁ = u - v := by simp only [u, v]; abel
    rw [hsub]
  have hd2 : dist p q₂ = ‖u - w‖ := by
    rw [dist_eq_norm]
    have hsub : p - q₂ = u - w := by simp only [u, w]; abel
    rw [hsub]
  have hd3 : dist q₁ q₂ = ‖v - w‖ := by
    rw [dist_eq_norm]
    have hsub : q₁ - q₂ = v - w := by simp only [v, w]; abel
    rw [hsub]
  have h_id : ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 + ‖u - w‖ ^ 2 + ‖u + v + w‖ ^ 2 =
      3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    rw [norm_sub_sq_real u v, norm_sub_sq_real v w, norm_sub_sq_real u w,
      norm_add_sq_real (u + v) w, norm_add_sq_real u v, inner_add_left]
    ring
  have hsum_ge : 3 + 2 * δ + δ ^ 2 ≤ dist p q₁ ^ 2 + dist p q₂ ^ 2 + dist q₁ q₂ ^ 2 := by
    rcases hmax with h | h | h <;> nlinarith
  have hnn : 0 ≤ ‖u + v + w‖ ^ 2 := sq_nonneg _
  have h3le : 3 + 2 * δ + δ ^ 2 ≤ 3 * (dist p x ^ 2 + dist q₁ x ^ 2 + dist q₂ x ^ 2) := by
    rw [hdu, hdv, hdw]
    rw [hd1, hd2, hd3] at hsum_ge
    linarith
  have hm1 : dist p x ^ 2 ≤ max (dist p x ^ 2) (max (dist q₁ x ^ 2) (dist q₂ x ^ 2)) := le_max_left _ _
  have hm2 : dist q₁ x ^ 2 ≤ max (dist p x ^ 2) (max (dist q₁ x ^ 2) (dist q₂ x ^ 2)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hm3 : dist q₂ x ^ 2 ≤ max (dist p x ^ 2) (max (dist q₁ x ^ 2) (dist q₂ x ^ 2)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  linarith

lemma c4_voronoi_caps_disjoint (p q₁ q₂ : EuclideanSpace ℝ (Fin 2))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : 1 ≤ dist p q₁) (h2 : 1 ≤ dist p q₂) (h3 : 1 ≤ dist q₁ q₂)
    (hmax : 1 + δ ≤ dist p q₁ ∨ 1 + δ ≤ dist p q₂ ∨ 1 + δ ≤ dist q₁ q₂) :
    Disjoint
      {x : EuclideanSpace ℝ (Fin 2) | dist p x < Real.sqrt (1 / 3 + 2 / 9 * δ) ∧ dist q₁ x < dist p x}
      {x : EuclideanSpace ℝ (Fin 2) | dist p x < Real.sqrt (1 / 3 + 2 / 9 * δ) ∧ dist q₂ x < dist p x} := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hrad_nn : 0 ≤ 1 / 3 + 2 / 9 * δ := by linarith
  have hpx_sq : dist p x ^ 2 < 1 / 3 + 2 / 9 * δ := by
    have hlt : dist p x < Real.sqrt (1 / 3 + 2 / 9 * δ) := hx1.1
    have hnn : 0 ≤ dist p x := dist_nonneg
    have hsq : dist p x ^ 2 < Real.sqrt (1 / 3 + 2 / 9 * δ) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hrad_nn] at hsq
  have hq1_sq : dist q₁ x ^ 2 < 1 / 3 + 2 / 9 * δ := by
    have hnn : 0 ≤ dist q₁ x := dist_nonneg
    nlinarith [hx1.2]
  have hq2_sq : dist q₂ x ^ 2 < 1 / 3 + 2 / 9 * δ := by
    have hnn : 0 ≤ dist q₂ x := dist_nonneg
    nlinarith [hx2.2]
  have hkey := c4_toy_three_pts_radius_sq x p q₁ q₂ hδ h1 h2 h3 hmax
  have hmax_lt : max (dist p x ^ 2) (max (dist q₁ x ^ 2) (dist q₂ x ^ 2)) < 1 / 3 + 2 / 9 * δ :=
    max_lt hpx_sq (max_lt hq1_sq hq2_sq)
  nlinarith [sq_nonneg δ]

lemma c4_int_hex_quad_ge_one {da db : ℤ} (h : da ≠ 0 ∨ db ≠ 0) :
    (1 : ℤ) ≤ da ^ 2 + da * db + db ^ 2 := by
  have h2 : 2 * (da ^ 2 + da * db + db ^ 2) = da ^ 2 + db ^ 2 + (da + db) ^ 2 := by ring
  rcases h with ha | hb
  · have h1 : 1 ≤ da ^ 2 := by
      rcases lt_or_gt_of_ne ha with hlt | hgt <;> nlinarith
    nlinarith [sq_nonneg db, sq_nonneg (da + db)]
  · have h1 : 1 ≤ db ^ 2 := by
      rcases lt_or_gt_of_ne hb with hlt | hgt <;> nlinarith
    nlinarith [sq_nonneg da, sq_nonneg (da + db)]

lemma c4_vol_closedBall_two (r : ℝ) (hr : 0 ≤ r) :
    MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
      ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  have hG : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    have : ((2 : ℕ) : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG, div_one, Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

noncomputable def c4_hexPt (a b : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  c2_mkPt ((a : ℝ) + (b : ℝ) / 2) ((b : ℝ) * Real.sqrt 3 / 2)

lemma c4_unitCube_vol :
    MeasureTheory.volume ({v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ Set.Icc (0 : ℝ) 1 ∧ v 1 ∈ Set.Icc (0 : ℝ) 1}) = 1 := by
  have hmp := PiLp.volume_preserving_ofLp (Fin 2)
  have hset : {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ Set.Icc (0 : ℝ) 1 ∧ v 1 ∈ Set.Icc (0 : ℝ) 1} =
      WithLp.ofLp ⁻¹' (Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
    · intro h
      exact ⟨h 0, h 1⟩
  rw [hset]
  have hmeas : MeasurableSet (Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [hmp.measure_preimage hmeas.nullMeasurableSet]
  change (MeasureTheory.Measure.pi (fun _ : Fin 2 => (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
      (Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) = 1
  rw [MeasureTheory.Measure.pi_pi]
  simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]

def c5_IsEquilibriumStress (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (ω τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ p q, ω p q = ω q p) ∧ (∀ p q, 0 ≤ ω p q) ∧
  (∀ p q, ω p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧
  (∀ p q, τ p q = τ q p) ∧ (∀ p q, 0 ≤ τ p q) ∧
  (∀ p q, τ p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) ∧
  (0 < ∑ p ∈ A, ∑ q ∈ A, (ω p q + τ p q)) ∧
  (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, τ p q • (p - q))

lemma c5_diam_endpoint_unit_stress_lb {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {ω τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS : c5_IsEquilibriumStress A ω τ) {p q₀ : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq₀ : q₀ ∈ A)
    (hdiam : dist p q₀ = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) / 2) * (∑ q ∈ A, τ p q) ≤
      ∑ r ∈ A, ω p r := by
  rcases hS with ⟨_, hω_nn, hω_supp, _, hτ_nn, hτ_supp, _, heq⟩
  set D := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) with hD_def
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  by_cases hD0 : D = 0
  · rw [hD0, zero_div, zero_mul]
    exact Finset.sum_nonneg fun r _ => hω_nn p r
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    have hdot : ∑ r ∈ A, ω p r * inner ℝ (p - r) (p - q₀) =
        ∑ q ∈ A, τ p q * inner ℝ (p - q) (p - q₀) := by
      have h1 := congrArg (fun x => inner ℝ x (p - q₀)) (heq p hp)
      simp only [sum_inner, inner_smul_left, RCLike.conj_to_real] at h1
      exact h1
    have hub : ∑ r ∈ A, ω p r * inner ℝ (p - r) (p - q₀) ≤ D * ∑ r ∈ A, ω p r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases h0 : ω p r = 0
      · simp only [h0, zero_mul, mul_zero, le_refl]
      · have hnr : ‖p - r‖ = 1 := by rw [← dist_eq_norm, (hω_supp p r h0).2.2]
        have hnq0 : ‖p - q₀‖ = D := by rw [← dist_eq_norm, hdiam]
        have hcs : inner ℝ (p - r) (p - q₀) ≤ D := by
          calc inner ℝ (p - r) (p - q₀)
              ≤ ‖p - r‖ * ‖p - q₀‖ := real_inner_le_norm (p - r) (p - q₀)
            _ = 1 * D := by rw [hnr, hnq0]
            _ = D := one_mul D
        have hmul := mul_le_mul_of_nonneg_left hcs (hω_nn p r)
        linarith
    have hlb : (D ^ 2 / 2) * ∑ q ∈ A, τ p q ≤ ∑ q ∈ A, τ p q * inner ℝ (p - q) (p - q₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      by_cases h0 : τ p q = 0
      · simp only [h0, zero_mul, mul_zero, le_refl]
      · have hnq : ‖p - q‖ = D := by rw [← dist_eq_norm, (hτ_supp p q h0).2.2.2]
        have hnq0 : ‖p - q₀‖ = D := by rw [← dist_eq_norm, hdiam]
        have hd_le : dist q₀ q ≤ D :=
          Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hq₀ hq
        have hsub : (p - q) - (p - q₀) = q₀ - q := by abel
        have hnorm_sq := norm_sub_sq_real (p - q) (p - q₀)
        rw [hsub, ← dist_eq_norm, hnq, hnq0] at hnorm_sq
        have hsq_le : dist q₀ q ^ 2 ≤ D ^ 2 := by
          nlinarith [dist_nonneg (x := q₀) (y := q)]
        have hinner : D ^ 2 / 2 ≤ inner ℝ (p - q) (p - q₀) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hinner (hτ_nn p q)
        linarith
    have hcomb : (D ^ 2 / 2) * ∑ q ∈ A, τ p q ≤ D * ∑ r ∈ A, ω p r := by linarith
    have hcancel : D * ((D / 2) * ∑ q ∈ A, τ p q) ≤ D * ∑ r ∈ A, ω p r := by linarith
    exact le_of_mul_le_mul_left hcancel hD_pos

lemma c5_active_diam_endpoint_has_unit_neighbor {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {ω τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS : c5_IsEquilibriumStress A ω τ) {p q₀ : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ A) (hq₀ : q₀ ∈ A) (hτpos : 0 < τ p q₀) :
    ∃ r ∈ A, 0 < ω p r ∧ dist p r = 1 := by
  have hτne : τ p q₀ ≠ 0 := ne_of_gt hτpos
  have hsupp := hS.2.2.2.2.2.1 p q₀ hτne
  have hD_pos : 0 < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hsupp.2.2.2]
    exact dist_pos.mpr hsupp.2.2.1
  have hlb := c5_diam_endpoint_unit_stress_lb hS hp hq₀ hsupp.2.2.2
  have hτ_sum_pos : 0 < ∑ q ∈ A, τ p q := by
    have hle : τ p q₀ ≤ ∑ q ∈ A, τ p q :=
      Finset.single_le_sum (fun q _ => hS.2.2.2.2.1 p q) hq₀
    linarith
  have hω_sum_pos : 0 < ∑ r ∈ A, ω p r := by
    have hprod : 0 < (Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) / 2) * ∑ q ∈ A, τ p q := by
      positivity
    linarith
  have hex : ∃ r ∈ A, ω p r ≠ 0 := by
    by_contra h
    have hzero : ∑ r ∈ A, ω p r = 0 :=
      Finset.sum_eq_zero fun r hr => by
        by_contra hne
        exact h ⟨r, hr, hne⟩
    linarith
  rcases hex with ⟨r, hr, hne⟩
  have hpos : 0 < ω p r := lt_of_le_of_ne (hS.2.1 p r) (Ne.symm hne)
  exact ⟨r, hr, hpos, (hS.2.2.1 p r hne).2.2⟩
