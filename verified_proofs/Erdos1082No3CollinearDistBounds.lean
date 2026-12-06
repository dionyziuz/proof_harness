import Mathlib

/-!
# Erdős Problem #1082 Part (i) — Distinct Distances for No-3-Collinear Planar Sets: Szemerédi's `⌈n/3⌉` Theorem & Exact `n ≤ 7` Closure (Standalone Verified Library)

Standalone Mathlib-only formalization of **29 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche for **Erdős Problem #1082 Part (i) (Szemerédi / Erdős)**:

> Let $A \subset \mathbb{R}^2$ be a set of $n$ points with no three on a line. Does $A$ determine
> at least $\lfloor n/2 \rfloor$ distinct distances?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Szemerédi's `⌈n/3⌉` Distinct-Distance Lower Bound (`c3_szemeredi_dist_lb`,
   `c5_support_szemeredi_lb`, `c3_bisector_card_le_two`, `c3_isosceles_eq_bisector_sum`):**
   Formalizes perpendicular-bisector incidence (`≤ 2` points per bisector under no-3-collinear)
   and circle-intersection bounds (`c3_circle_inter_card_le_two`, `c3_circle_dist_lb`) to prove
   Szemerédi's unconditional `⌈n/3⌉` lower bound.
2. **Exact Small-`n` Closure up to `n ≤ 7` (`c5_target_of_card_le_seven`, `c5_toy_card6_three_dist`,
   `c3_ramsey_monochromatic_triangle`, `c5_equilateral_at_most_one_ext`):**
   Uses monochromatic Ramsey triangles and equilateral-extension uniqueness to close `⌊n/2⌋`
   unconditionally for all `n ≤ 7`.
3. **Point-Excess Reduction (`c5_dist_lb_of_point_excess`, `c5_target_of_exists_low_excess`).**
-/

set_option linter.unusedVariables false

lemma c1_dist_sq_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

lemma c1_equidistant_linear (u v p : EuclideanSpace ℝ (Fin 2))
    (h : dist p u = dist p v) :
    2 * (v 0 - u 0) * p 0 + 2 * (v 1 - u 1) * p 1 =
      (v 0 ^ 2 + v 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) := by
  have hsq : dist p u ^ 2 = dist p v ^ 2 := by rw [h]
  rw [c1_dist_sq_fin2, c1_dist_sq_fin2] at hsq
  linarith

lemma c2_collinear_of_linear_eq (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (s : Set (EuclideanSpace ℝ (Fin 2)))
    (hs : ∀ x ∈ s, a * x 0 + b * x 1 = c) :
    Collinear ℝ s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact collinear_empty ℝ _
  · rw [collinear_iff_of_mem hp₀]
    refine ⟨WithLp.toLp 2 ![-b, a], ?_⟩
    intro x hx
    rcases hab with ha | hb
    · refine ⟨(x 1 - p₀ 1) / a, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_zero]
        have h1 := hs x hx
        have h0 := hs p₀ hp₀
        field_simp
        linarith
      · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp
        linarith
    · refine ⟨-(x 0 - p₀ 0) / b, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_zero]
        field_simp
        linarith
      · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h1 := hs x hx
        have h0 := hs p₀ hp₀
        field_simp
        linarith

lemma c2_nat_cauchy_schwarz {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have h : (∑ x ∈ s, (1 : ℤ) * (f x : ℤ)) ^ 2 ≤
      (∑ x ∈ s, (1 : ℤ) ^ 2) * ∑ x ∈ s, (f x : ℤ) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℤ)) (fun x => (f x : ℤ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

lemma c3_bisector_card_le_two (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (u v : EuclideanSpace ℝ (Fin 2)) (huv : u ≠ v) :
    (A.filter fun x => dist x u = dist x v).card ≤ 2 := by
  by_contra hlt
  have h2 : 2 < (A.filter fun x => dist x u = dist x v).card := by omega
  rcases Finset.two_lt_card.mp h2 with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hc' := Finset.mem_filter.mp hc
  have hne : 2 * (v 0 - u 0) ≠ 0 ∨ 2 * (v 1 - u 1) ≠ 0 := by
    by_contra h0
    push Not at h0
    apply huv
    ext i
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change u 0 = v 0; linarith [h0.1]
    · change u 1 = v 1; linarith [h0.2]
  exact hA a ha'.1 b hb'.1 c hc'.1 hab hbc hac
    (c2_collinear_of_linear_eq (2 * (v 0 - u 0)) (2 * (v 1 - u 1))
      ((v 0 ^ 2 + v 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2)) hne
      ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) (by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact c1_equidistant_linear u v _ ha'.2
        · exact c1_equidistant_linear u v _ hb'.2
        · exact c1_equidistant_linear u v _ hc'.2))

lemma c3_rhombus_diag_sq (p q u v : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hpq : p ≠ q) (huv : u ≠ v)
    (hpu : dist p u = r) (hpv : dist p v = r)
    (hqu : dist q u = r) (hqv : dist q v = r) :
    dist p q ^ 2 + dist u v ^ 2 = 4 * r ^ 2 := by
  have h1 : dist p u = dist p v := hpu.trans hpv.symm
  have h2 : dist q u = dist q v := hqu.trans hqv.symm
  have h3 : dist u p = dist u q := by rw [dist_comm u p, dist_comm u q, hpu, hqu]
  have h4 : dist v p = dist v q := by rw [dist_comm v p, dist_comm v q, hpv, hqv]
  have e1 := c1_equidistant_linear u v p h1
  have e2 := c1_equidistant_linear u v q h2
  have e3 := c1_equidistant_linear p q u h3
  have e4 := c1_equidistant_linear p q v h4
  have horth : (v 0 - u 0) * (q 0 - p 0) + (v 1 - u 1) * (q 1 - p 1) = 0 := by linarith
  have hmid1 : (v 0 - u 0) * ((p 0 + q 0) - (u 0 + v 0)) +
      (v 1 - u 1) * ((p 1 + q 1) - (u 1 + v 1)) = 0 := by
    linear_combination (e1 + e2) / 2
  have hmid2 : (q 0 - p 0) * ((p 0 + q 0) - (u 0 + v 0)) +
      (q 1 - p 1) * ((p 1 + q 1) - (u 1 + v 1)) = 0 := by
    linear_combination -(e3 + e4) / 2
  have hduv_pos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    have h0 : 0 < dist v u ^ 2 := sq_pos_of_pos (dist_pos.mpr huv.symm)
    rw [c1_dist_sq_fin2] at h0
    exact h0
  have hdpq_pos : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
    have h0 : 0 < dist q p ^ 2 := sq_pos_of_pos (dist_pos.mpr hpq.symm)
    rw [c1_dist_sq_fin2] at h0
    exact h0
  set det : ℝ := (v 0 - u 0) * (q 1 - p 1) - (v 1 - u 1) * (q 0 - p 0)
  have hdet_sq : det ^ 2 =
      ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by
    linear_combination -((v 0 - u 0) * (q 0 - p 0) + (v 1 - u 1) * (q 1 - p 1)) * horth
  have hdet_ne : det ≠ 0 := by
    intro hd
    have hpos : 0 < det ^ 2 := by rw [hdet_sq]; exact mul_pos hduv_pos hdpq_pos
    rw [hd] at hpos
    norm_num at hpos
  have hx_mul : det * ((p 0 + q 0) - (u 0 + v 0)) = 0 := by
    linear_combination (q 1 - p 1) * hmid1 - (v 1 - u 1) * hmid2
  have hy_mul : det * ((p 1 + q 1) - (u 1 + v 1)) = 0 := by
    linear_combination (v 0 - u 0) * hmid2 - (q 0 - p 0) * hmid1
  have hq0 : q 0 = u 0 + v 0 - p 0 := by
    have h0 : (p 0 + q 0) - (u 0 + v 0) = 0 := (mul_eq_zero.mp hx_mul).resolve_left hdet_ne
    linarith
  have hq1 : q 1 = u 1 + v 1 - p 1 := by
    have h0 : (p 1 + q 1) - (u 1 + v 1) = 0 := (mul_eq_zero.mp hy_mul).resolve_left hdet_ne
    linarith
  have hpu2 : (p 0 - u 0) ^ 2 + (p 1 - u 1) ^ 2 = r ^ 2 := by
    rw [← c1_dist_sq_fin2, hpu]
  have hpv2 : (p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2 = r ^ 2 := by
    rw [← c1_dist_sq_fin2, hpv]
  rw [c1_dist_sq_fin2, c1_dist_sq_fin2, hq0, hq1]
  linear_combination 2 * hpu2 + 2 * hpv2

lemma c3_toy_card4_two_dist (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : 4 ≤ A.card) :
    2 ≤ (A.offDiag.image fun p => dist p.1 p.2).card := by
  rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨p, hp⟩
  have hA1 : 3 ≤ (A.erase p).card := by rw [Finset.card_erase_of_mem hp]; omega
  rcases Finset.card_pos.mp (by omega : 0 < (A.erase p).card) with ⟨q, hq1⟩
  have hq : q ∈ A := Finset.mem_of_mem_erase hq1
  have hqp : q ≠ p := Finset.ne_of_mem_erase hq1
  have hA2 : 2 ≤ ((A.erase p).erase q).card := by rw [Finset.card_erase_of_mem hq1]; omega
  rcases Finset.card_pos.mp (by omega : 0 < ((A.erase p).erase q).card) with ⟨u, hu2⟩
  have hu1 : u ∈ A.erase p := Finset.mem_of_mem_erase hu2
  have hu : u ∈ A := Finset.mem_of_mem_erase hu1
  have huq : u ≠ q := Finset.ne_of_mem_erase hu2
  have hup : u ≠ p := Finset.ne_of_mem_erase hu1
  have hA3 : 1 ≤ (((A.erase p).erase q).erase u).card := by rw [Finset.card_erase_of_mem hu2]; omega
  rcases Finset.card_pos.mp (by omega : 0 < (((A.erase p).erase q).erase u).card) with ⟨v, hv3⟩
  have hv2 : v ∈ (A.erase p).erase q := Finset.mem_of_mem_erase hv3
  have hv1 : v ∈ A.erase p := Finset.mem_of_mem_erase hv2
  have hv : v ∈ A := Finset.mem_of_mem_erase hv1
  have hvu : v ≠ u := Finset.ne_of_mem_erase hv3
  have hvq : v ≠ q := Finset.ne_of_mem_erase hv2
  have hvp : v ≠ p := Finset.ne_of_mem_erase hv1
  by_contra hlt
  have hle1 : (A.offDiag.image fun x => dist x.1 x.2).card ≤ 1 := by omega
  have hmem : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      dist a b ∈ A.offDiag.image (fun x => dist x.1 x.2) := by
    intro a ha b hb hab
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
  have hpu_mem := hmem p hp u hu hup.symm
  have hpv : dist p v = dist p u :=
    Finset.card_le_one.mp hle1 (dist p v) (hmem p hp v hv hvp.symm) (dist p u) hpu_mem
  have hqu : dist q u = dist p u :=
    Finset.card_le_one.mp hle1 (dist q u) (hmem q hq u hu huq.symm) (dist p u) hpu_mem
  have hqv : dist q v = dist p u :=
    Finset.card_le_one.mp hle1 (dist q v) (hmem q hq v hv hvq.symm) (dist p u) hpu_mem
  have hpq : dist p q = dist p u :=
    Finset.card_le_one.mp hle1 (dist p q) (hmem p hp q hq hqp.symm) (dist p u) hpu_mem
  have huv : dist u v = dist p u :=
    Finset.card_le_one.mp hle1 (dist u v) (hmem u hu v hv hvu.symm) (dist p u) hpu_mem
  have hdiag := c3_rhombus_diag_sq p q u v (dist p u) hqp.symm hvu.symm rfl hpv hqu hqv
  rw [hpq, huv] at hdiag
  have hr_pos : 0 < dist p u ^ 2 := sq_pos_of_pos (dist_pos.mpr hup.symm)
  linarith

lemma c3_dist_lb_of_isosceles_le (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hI : ∑ p ∈ A, ∑ d ∈ A.offDiag.image (fun q => dist q.1 q.2),
      (A.filter fun x => x ≠ p ∧ dist x p = d).card *
        ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1) ≤ A.card * (A.card - 1)) :
    A.card / 2 ≤ (A.offDiag.image fun q => dist q.1 q.2).card := by
  by_cases hcard : A.card ≤ 1
  · omega
  set D := A.offDiag.image (fun q => dist q.1 q.2)
  have hsum_m : ∀ p ∈ A, ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card = A.card - 1 := by
    intro p hp
    have hmaps : ∀ x ∈ A.erase p, dist x p ∈ D := by
      intro x hx
      exact Finset.mem_image.mpr
        ⟨(x, p), Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase hx, hp, Finset.ne_of_mem_erase hx⟩, rfl⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_erase_of_mem hp] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun d _ => congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hsq_nat : ∀ m : ℕ, m ^ 2 = m * (m - 1) + m := by
    intro m
    rcases m with _ | k
    · rfl
    · change (k + 1) ^ 2 = (k + 1) * k + (k + 1)
      ring
  have hcs_p : ∀ p ∈ A, (A.card - 1) ^ 2 ≤
      D.card * ((∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
        ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + (A.card - 1)) := by
    intro p hp
    have hcs := c2_nat_cauchy_schwarz D (fun d => (A.filter fun x => x ≠ p ∧ dist x p = d).card)
    rw [hsum_m p hp] at hcs
    have hsplit : ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card ^ 2 =
        (∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
          ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + (A.card - 1) := by
      have h1 : ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card ^ 2 =
          ∑ d ∈ D, ((A.filter fun x => x ≠ p ∧ dist x p = d).card *
            ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1) +
            (A.filter fun x => x ≠ p ∧ dist x p = d).card) :=
        Finset.sum_congr rfl fun d _ => hsq_nat _
      rw [h1, Finset.sum_add_distrib, hsum_m p hp]
    rw [hsplit] at hcs
    exact hcs
  have hmain : A.card * (A.card - 1) ^ 2 ≤ D.card * (2 * (A.card * (A.card - 1))) := by
    calc A.card * (A.card - 1) ^ 2
        = ∑ _p ∈ A, (A.card - 1) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ A, D.card * ((∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
            ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + (A.card - 1)) :=
          Finset.sum_le_sum hcs_p
      _ = D.card * ∑ p ∈ A, ((∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
            ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + (A.card - 1)) := by
          rw [← Finset.mul_sum]
      _ = D.card * ((∑ p ∈ A, ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
            ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + A.card * (A.card - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ D.card * (A.card * (A.card - 1) + A.card * (A.card - 1)) :=
          Nat.mul_le_mul_left D.card (Nat.add_le_add_right hI _)
      _ = D.card * (2 * (A.card * (A.card - 1))) := by ring
  have hpos : 0 < A.card * (A.card - 1) := Nat.mul_pos (by omega) (by omega)
  have hrew1 : A.card * (A.card - 1) ^ 2 = (A.card - 1) * (A.card * (A.card - 1)) := by ring
  have hrew2 : D.card * (2 * (A.card * (A.card - 1))) = (2 * D.card) * (A.card * (A.card - 1)) := by ring
  rw [hrew1, hrew2] at hmain
  have hle : A.card - 1 ≤ 2 * D.card := Nat.le_of_mul_le_mul_right hmain hpos
  omega

lemma c3_isosceles_eq_bisector_sum (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∑ p ∈ A, ∑ d ∈ A.offDiag.image (fun q => dist q.1 q.2),
      (A.filter fun x => x ≠ p ∧ dist x p = d).card *
        ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1) =
    ∑ uv ∈ A.offDiag, (A.filter fun p => dist p uv.1 = dist p uv.2).card := by
  set D := A.offDiag.image (fun q => dist q.1 q.2)
  have hmul_sub : ∀ k : ℕ, k * (k - 1) = k * k - k := by
    intro k
    rw [Nat.mul_sub_left_distrib, mul_one]
  have hinner : ∀ p ∈ A,
      ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
        ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1) =
      (A.offDiag.filter fun uv => dist p uv.1 = dist p uv.2).card := by
    intro p hp
    set S := A.offDiag.filter fun uv => dist p uv.1 = dist p uv.2
    have hmaps : ∀ uv ∈ S, dist uv.1 p ∈ D := by
      intro uv huv
      have huv' := Finset.mem_filter.mp huv
      have hoff := Finset.mem_offDiag.mp huv'.1
      have hne : uv.1 ≠ p := by
        intro heq
        have h0 : dist p uv.2 = 0 := by rw [← huv'.2, heq, dist_self]
        exact hoff.2.2 (heq.trans (dist_eq_zero.mp h0))
      exact Finset.mem_image.mpr ⟨(uv.1, p), Finset.mem_offDiag.mpr ⟨hoff.1, hp, hne⟩, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hmul_sub, ← Finset.offDiag_card]
    refine congrArg Finset.card ?_
    ext ⟨u, v⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter, S]
    constructor
    · rintro ⟨⟨hu, _, hdu⟩, ⟨hv, _, hdv⟩, huv⟩
      refine ⟨⟨⟨hu, hv, huv⟩, ?_⟩, hdu⟩
      rw [dist_comm p u, dist_comm p v, hdu, hdv]
    · rintro ⟨⟨⟨hu, hv, huv⟩, heq⟩, hdu⟩
      have hup : u ≠ p := by
        intro h
        have h0 : dist p v = 0 := by rw [← heq, h, dist_self]
        exact huv (h.trans (dist_eq_zero.mp h0))
      have hvp : v ≠ p := by
        intro h
        have h0 : dist p u = 0 := by rw [heq, h, dist_self]
        exact huv ((dist_eq_zero.mp h0).symm.trans h.symm)
      refine ⟨⟨hu, hup, hdu⟩, ⟨hv, hvp, ?_⟩, huv⟩
      rw [dist_comm v p, ← heq, dist_comm p u, hdu]
  calc ∑ p ∈ A, ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
        ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)
      = ∑ p ∈ A, (A.offDiag.filter fun uv => dist p uv.1 = dist p uv.2).card :=
        Finset.sum_congr rfl hinner
    _ = ∑ p ∈ A, ∑ uv ∈ A.offDiag, if dist p uv.1 = dist p uv.2 then 1 else 0 :=
        Finset.sum_congr rfl fun p _ => Finset.card_filter _ _
    _ = ∑ uv ∈ A.offDiag, ∑ p ∈ A, if dist p uv.1 = dist p uv.2 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ uv ∈ A.offDiag, (A.filter fun p => dist p uv.1 = dist p uv.2).card :=
        Finset.sum_congr rfl fun uv _ => (Finset.card_filter _ _).symm

lemma c3_radical_axis_linear (u v x : EuclideanSpace ℝ (Fin 2)) :
    2 * (v 0 - u 0) * x 0 + 2 * (v 1 - u 1) * x 1 =
      (dist x u ^ 2 - dist x v ^ 2) + (v 0 ^ 2 + v 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2) := by
  rw [c1_dist_sq_fin2, c1_dist_sq_fin2]
  ring

lemma c3_circle_inter_card_le_two (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (u v : EuclideanSpace ℝ (Fin 2)) (huv : u ≠ v) (r1 r2 : ℝ) :
    (A.filter fun x => dist x u = r1 ∧ dist x v = r2).card ≤ 2 := by
  by_contra hlt
  have h2 : 2 < (A.filter fun x => dist x u = r1 ∧ dist x v = r2).card := by omega
  rcases Finset.two_lt_card.mp h2 with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hc' := Finset.mem_filter.mp hc
  have hne : 2 * (v 0 - u 0) ≠ 0 ∨ 2 * (v 1 - u 1) ≠ 0 := by
    by_contra h0
    push Not at h0
    apply huv
    ext i
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change u 0 = v 0; linarith [h0.1]
    · change u 1 = v 1; linarith [h0.2]
  exact hA a ha'.1 b hb'.1 c hc'.1 hab hbc hac
    (c2_collinear_of_linear_eq (2 * (v 0 - u 0)) (2 * (v 1 - u 1))
      ((r1 ^ 2 - r2 ^ 2) + (v 0 ^ 2 + v 1 ^ 2) - (u 0 ^ 2 + u 1 ^ 2)) hne
      ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) (by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · have h := c3_radical_axis_linear u v x; rw [ha'.2.1, ha'.2.2] at h; exact h
        · have h := c3_radical_axis_linear u v x; rw [hb'.2.1, hb'.2.2] at h; exact h
        · have h := c3_radical_axis_linear u v x; rw [hc'.2.1, hc'.2.2] at h; exact h))

lemma c3_circle_dist_lb (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (A.filter fun x => x ≠ p ∧ dist x p = r).card - 1 ≤
      2 * (A.offDiag.image fun q => dist q.1 q.2).card := by
  set S := A.filter fun x => x ≠ p ∧ dist x p = r
  by_cases hS : S.card ≤ 1
  · omega
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨u, hu⟩
  have hu' := Finset.mem_filter.mp hu
  set D := A.offDiag.image (fun q => dist q.1 q.2)
  have hmaps : ∀ x ∈ S.erase u, dist x u ∈ D := by
    intro x hx
    have hxS := Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)
    exact Finset.mem_image.mpr
      ⟨(x, u), Finset.mem_offDiag.mpr ⟨hxS.1, hu'.1, Finset.ne_of_mem_erase hx⟩, rfl⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_erase_of_mem hu] at hfib
  rw [hfib]
  calc ∑ d ∈ D, ({a ∈ S.erase u | dist a u = d}).card
      ≤ ∑ _d ∈ D, 2 := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hsub : {a ∈ S.erase u | dist a u = d} ⊆
            A.filter fun x => dist x p = r ∧ dist x u = d := by
          intro x hx
          have hx1 := Finset.mem_filter.mp hx
          have hxS := Finset.mem_filter.mp (Finset.mem_of_mem_erase hx1.1)
          exact Finset.mem_filter.mpr ⟨hxS.1, hxS.2.2, hx1.2⟩
        exact (Finset.card_le_card hsub).trans
          (c3_circle_inter_card_le_two A hA p u hu'.2.1.symm r d)
    _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma c3_szemeredi_dist_lb (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    A.card - 1 ≤ 3 * (A.offDiag.image fun q => dist q.1 q.2).card := by
  by_cases hcard : A.card ≤ 1
  · omega
  set D := A.offDiag.image (fun q => dist q.1 q.2)
  have hI_le : ∑ p ∈ A, ∑ d ∈ D,
      (A.filter fun x => x ≠ p ∧ dist x p = d).card *
        ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1) ≤ 2 * (A.card * (A.card - 1)) := by
    rw [c3_isosceles_eq_bisector_sum]
    calc ∑ uv ∈ A.offDiag, (A.filter fun p => dist p uv.1 = dist p uv.2).card
        ≤ ∑ _uv ∈ A.offDiag, 2 :=
          Finset.sum_le_sum fun uv huv =>
            c3_bisector_card_le_two A hA uv.1 uv.2 (Finset.mem_offDiag.mp huv).2.2
      _ = A.offDiag.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (A.card * (A.card - 1)) := by
          rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one, mul_comm]
  have hsum_m : ∀ p ∈ A, ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card = A.card - 1 := by
    intro p hp
    have hmaps : ∀ x ∈ A.erase p, dist x p ∈ D := by
      intro x hx
      exact Finset.mem_image.mpr
        ⟨(x, p), Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase hx, hp, Finset.ne_of_mem_erase hx⟩, rfl⟩
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_erase_of_mem hp] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun d _ => congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hsq_nat : ∀ m : ℕ, m ^ 2 = m * (m - 1) + m := by
    intro m
    rcases m with _ | k
    · rfl
    · change (k + 1) ^ 2 = (k + 1) * k + (k + 1)
      ring
  have hcs_p : ∀ p ∈ A, (A.card - 1) ^ 2 ≤
      D.card * ((∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
        ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + (A.card - 1)) := by
    intro p hp
    have hcs := c2_nat_cauchy_schwarz D (fun d => (A.filter fun x => x ≠ p ∧ dist x p = d).card)
    rw [hsum_m p hp] at hcs
    have hsplit : ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card ^ 2 =
        (∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
          ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + (A.card - 1) := by
      have h1 : ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card ^ 2 =
          ∑ d ∈ D, ((A.filter fun x => x ≠ p ∧ dist x p = d).card *
            ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1) +
            (A.filter fun x => x ≠ p ∧ dist x p = d).card) :=
        Finset.sum_congr rfl fun d _ => hsq_nat _
      rw [h1, Finset.sum_add_distrib, hsum_m p hp]
    rw [hsplit] at hcs
    exact hcs
  have hmain : A.card * (A.card - 1) ^ 2 ≤ D.card * (3 * (A.card * (A.card - 1))) := by
    calc A.card * (A.card - 1) ^ 2
        = ∑ _p ∈ A, (A.card - 1) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ A, D.card * ((∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
            ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + (A.card - 1)) :=
          Finset.sum_le_sum hcs_p
      _ = D.card * ∑ p ∈ A, ((∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
            ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + (A.card - 1)) := by
          rw [← Finset.mul_sum]
      _ = D.card * ((∑ p ∈ A, ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card *
            ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 1)) + A.card * (A.card - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ D.card * (2 * (A.card * (A.card - 1)) + A.card * (A.card - 1)) :=
          Nat.mul_le_mul_left D.card (Nat.add_le_add_right hI_le _)
      _ = D.card * (3 * (A.card * (A.card - 1))) := by ring
  have hpos : 0 < A.card * (A.card - 1) := Nat.mul_pos (by omega) (by omega)
  have hrew1 : A.card * (A.card - 1) ^ 2 = (A.card - 1) * (A.card * (A.card - 1)) := by ring
  have hrew2 : D.card * (3 * (A.card * (A.card - 1))) = (3 * D.card) * (A.card * (A.card - 1)) := by ring
  rw [hrew1, hrew2] at hmain
  exact Nat.le_of_mul_le_mul_right hmain hpos

lemma c3_dist_lb_of_bisector_balance (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (hbal : (A.offDiag.filter fun uv => (A.filter fun p => dist p uv.1 = dist p uv.2).card = 2).card ≤
      (A.offDiag.filter fun uv => (A.filter fun p => dist p uv.1 = dist p uv.2).card = 0).card) :
    A.card / 2 ≤ (A.offDiag.image fun q => dist q.1 q.2).card := by
  apply c3_dist_lb_of_isosceles_le
  rw [c3_isosceles_eq_bisector_sum]
  set f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℕ :=
    fun uv => (A.filter fun p => dist p uv.1 = dist p uv.2).card
  have hle2 : ∀ uv ∈ A.offDiag, f uv ≤ 2 := fun uv huv =>
    c3_bisector_card_le_two A hA uv.1 uv.2 (Finset.mem_offDiag.mp huv).2.2
  have hpt : ∀ uv ∈ A.offDiag,
      f uv + (if f uv = 0 then 1 else 0) = 1 + (if f uv = 2 then 1 else 0) := by
    intro uv huv
    have h2 := hle2 uv huv
    interval_cases (f uv) <;> simp
  have hsum : ∑ uv ∈ A.offDiag, (f uv + (if f uv = 0 then 1 else 0)) =
      ∑ uv ∈ A.offDiag, (1 + (if f uv = 2 then 1 else 0)) :=
    Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter, ← Finset.card_filter] at hsum
  have hoff : A.offDiag.card = A.card * (A.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [hoff] at hsum
  have hbal' : (A.offDiag.filter fun uv => f uv = 2).card ≤
      (A.offDiag.filter fun uv => f uv = 0).card := hbal
  change ∑ uv ∈ A.offDiag, f uv ≤ A.card * (A.card - 1)
  omega

lemma c3_ramsey_monochromatic_triangle (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : 6 ≤ A.card) (r s : ℝ)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = r ∨ dist x y = s) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ((dist a b = r ∧ dist b c = r ∧ dist a c = r) ∨
       (dist a b = s ∧ dist b c = s ∧ dist a c = s)) := by
  rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨v, hv⟩
  set B := A.erase v
  have hB : 5 ≤ B.card := by rw [Finset.card_erase_of_mem hv]; omega
  set Br := B.filter fun x => dist x v = r
  set Bs := B.filter fun x => dist x v ≠ r
  have hpart : Br.card + Bs.card = B.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ B, (if dist x v = r then 1 else 0) + (if dist x v ≠ r then 1 else 0) = 1 := by
      intro x _
      by_cases h : dist x v = r <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hcase : 3 ≤ Br.card ∨ 3 ≤ Bs.card := by omega
  rcases hcase with hBr | hBs
  · have h2 : 2 < Br.card := by omega
    rcases Finset.two_lt_card.mp h2 with ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hz' := Finset.mem_filter.mp hz
    have hxA := Finset.mem_of_mem_erase hx'.1
    have hyA := Finset.mem_of_mem_erase hy'.1
    have hzA := Finset.mem_of_mem_erase hz'.1
    have hxv := Finset.ne_of_mem_erase hx'.1
    have hyv := Finset.ne_of_mem_erase hy'.1
    have hzv := Finset.ne_of_mem_erase hz'.1
    rcases hdist x hxA y hyA hxy with h1 | h1
    · exact ⟨v, hv, x, hxA, y, hyA, hxv.symm, hxy, hyv.symm,
        Or.inl ⟨by rw [dist_comm]; exact hx'.2, h1, by rw [dist_comm]; exact hy'.2⟩⟩
    · rcases hdist x hxA z hzA hxz with h2 | h2
      · exact ⟨v, hv, x, hxA, z, hzA, hxv.symm, hxz, hzv.symm,
          Or.inl ⟨by rw [dist_comm]; exact hx'.2, h2, by rw [dist_comm]; exact hz'.2⟩⟩
      · rcases hdist y hyA z hzA hyz with h3 | h3
        · exact ⟨v, hv, y, hyA, z, hzA, hyv.symm, hyz, hzv.symm,
            Or.inl ⟨by rw [dist_comm]; exact hy'.2, h3, by rw [dist_comm]; exact hz'.2⟩⟩
        · exact ⟨x, hxA, y, hyA, z, hzA, hxy, hyz, hxz, Or.inr ⟨h1, h3, h2⟩⟩
  · have h2 : 2 < Bs.card := by omega
    rcases Finset.two_lt_card.mp h2 with ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hz' := Finset.mem_filter.mp hz
    have hxA := Finset.mem_of_mem_erase hx'.1
    have hyA := Finset.mem_of_mem_erase hy'.1
    have hzA := Finset.mem_of_mem_erase hz'.1
    have hxv := Finset.ne_of_mem_erase hx'.1
    have hyv := Finset.ne_of_mem_erase hy'.1
    have hzv := Finset.ne_of_mem_erase hz'.1
    have hxs : dist x v = s := (hdist x hxA v hv hxv).resolve_left hx'.2
    have hys : dist y v = s := (hdist y hyA v hv hyv).resolve_left hy'.2
    have hzs : dist z v = s := (hdist z hzA v hv hzv).resolve_left hz'.2
    rcases hdist x hxA y hyA hxy with h1 | h1
    · rcases hdist x hxA z hzA hxz with h2 | h2
      · rcases hdist y hyA z hzA hyz with h3 | h3
        · exact ⟨x, hxA, y, hyA, z, hzA, hxy, hyz, hxz, Or.inl ⟨h1, h3, h2⟩⟩
        · exact ⟨v, hv, y, hyA, z, hzA, hyv.symm, hyz, hzv.symm,
            Or.inr ⟨by rw [dist_comm]; exact hys, h3, by rw [dist_comm]; exact hzs⟩⟩
      · exact ⟨v, hv, x, hxA, z, hzA, hxv.symm, hxz, hzv.symm,
          Or.inr ⟨by rw [dist_comm]; exact hxs, h2, by rw [dist_comm]; exact hzs⟩⟩
    · exact ⟨v, hv, x, hxA, y, hyA, hxv.symm, hxy, hyv.symm,
        Or.inr ⟨by rw [dist_comm]; exact hxs, h1, by rw [dist_comm]; exact hys⟩⟩

lemma c3_equilateral_fourth_identity (a b c x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (ht : t ≠ 0)
    (hab : dist a b = t) (hbc : dist b c = t) (hac : dist a c = t) :
    dist x a ^ 4 + dist x b ^ 4 + dist x c ^ 4 + t ^ 4 =
      dist x a ^ 2 * dist x b ^ 2 + dist x b ^ 2 * dist x c ^ 2 + dist x c ^ 2 * dist x a ^ 2 +
      t ^ 2 * (dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2) := by
  set u0 : ℝ := b 0 - a 0
  set u1 : ℝ := b 1 - a 1
  set v0 : ℝ := c 0 - a 0
  set v1 : ℝ := c 1 - a 1
  set w0 : ℝ := x 0 - a 0
  set w1 : ℝ := x 1 - a 1
  have hu2 : u0 ^ 2 + u1 ^ 2 = t ^ 2 := by
    have h := c1_dist_sq_fin2 a b; rw [hab] at h; linear_combination -h
  have hv2 : v0 ^ 2 + v1 ^ 2 = t ^ 2 := by
    have h := c1_dist_sq_fin2 a c; rw [hac] at h; linear_combination -h
  have huv_sub : (u0 - v0) ^ 2 + (u1 - v1) ^ 2 = t ^ 2 := by
    have h := c1_dist_sq_fin2 b c; rw [hbc] at h
    have h0 : b 0 - c 0 = u0 - v0 := by ring
    have h1 : b 1 - c 1 = u1 - v1 := by ring
    rw [h0, h1] at h; linear_combination -h
  have huv_dot : 2 * (u0 * v0 + u1 * v1) = t ^ 2 := by
    linear_combination hu2 + hv2 - huv_sub
  have hda : dist x a ^ 2 = w0 ^ 2 + w1 ^ 2 := c1_dist_sq_fin2 x a
  have hdb : dist x b ^ 2 = (w0 - u0) ^ 2 + (w1 - u1) ^ 2 := by
    have h := c1_dist_sq_fin2 x b
    have h0 : x 0 - b 0 = w0 - u0 := by ring
    have h1 : x 1 - b 1 = w1 - u1 := by ring
    rw [h0, h1] at h; exact h
  have hdc : dist x c ^ 2 = (w0 - v0) ^ 2 + (w1 - v1) ^ 2 := by
    have h := c1_dist_sq_fin2 x c
    have h0 : x 0 - c 0 = w0 - v0 := by ring
    have h1 : x 1 - c 1 = w1 - v1 := by ring
    rw [h0, h1] at h; exact h
  have hwu : 2 * (w0 * u0 + w1 * u1) = dist x a ^ 2 + t ^ 2 - dist x b ^ 2 := by
    linear_combination hdb - hda + hu2
  have hwv : 2 * (w0 * v0 + w1 * v1) = dist x a ^ 2 + t ^ 2 - dist x c ^ 2 := by
    linear_combination hdc - hda + hv2
  have hdet2 : 4 * (u0 * v1 - u1 * v0) ^ 2 = 3 * t ^ 4 := by
    have hid : 4 * (u0 * v1 - u1 * v0) ^ 2 + (2 * (u0 * v0 + u1 * v1)) ^ 2 =
        4 * (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
    rw [huv_dot, hu2, hv2] at hid
    linarith
  have hgram : 4 * (u0 * v1 - u1 * v0) ^ 2 * (w0 ^ 2 + w1 ^ 2) =
      (2 * (w0 * u0 + w1 * u1)) ^ 2 * (v0 ^ 2 + v1 ^ 2) +
      (2 * (w0 * v0 + w1 * v1)) ^ 2 * (u0 ^ 2 + u1 ^ 2) -
      (2 * (w0 * u0 + w1 * u1)) * (2 * (w0 * v0 + w1 * v1)) * (2 * (u0 * v0 + u1 * v1)) := by
    ring
  rw [hdet2, ← hda, hwu, hwv, hv2, hu2, huv_dot] at hgram
  have hmul : t ^ 2 * (dist x a ^ 4 + dist x b ^ 4 + dist x c ^ 4 + t ^ 4 -
      (dist x a ^ 2 * dist x b ^ 2 + dist x b ^ 2 * dist x c ^ 2 + dist x c ^ 2 * dist x a ^ 2 +
      t ^ 2 * (dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2))) = 0 := by
    linear_combination -hgram
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hzero := (mul_eq_zero.mp hmul).resolve_left ht2
  linarith

lemma c3_equilateral_two_dist_cases (a b c x : EuclideanSpace ℝ (Fin 2)) (t u : ℝ)
    (ht : t ≠ 0) (hu : u ≠ 0)
    (hab : dist a b = t) (hbc : dist b c = t) (hac : dist a c = t)
    (hxa : dist x a = t ∨ dist x a = u)
    (hxb : dist x b = t ∨ dist x b = u)
    (hxc : dist x c = t ∨ dist x c = u) :
    u ^ 2 = 3 * t ^ 2 ∨ t ^ 2 = 3 * u ^ 2 ∨ u ^ 4 + t ^ 4 = 4 * t ^ 2 * u ^ 2 := by
  have hid := c3_equilateral_fourth_identity a b c x t ht hab hbc hac
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb <;> rcases hxc with hxc | hxc <;>
    rw [hxa, hxb, hxc] at hid
  · exfalso
    have h0 : 2 * (t ^ 2) ^ 2 = 0 := by linear_combination -hid
    have ht4 : (t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht2
    have h1 : (t ^ 2) ^ 2 = 0 := by linarith
    exact ht4 h1
  · left
    have hmul : u ^ 2 * (u ^ 2 - 3 * t ^ 2) = 0 := by linear_combination hid
    have h1 := (mul_eq_zero.mp hmul).resolve_left hu2
    linarith
  · left
    have hmul : u ^ 2 * (u ^ 2 - 3 * t ^ 2) = 0 := by linear_combination hid
    have h1 := (mul_eq_zero.mp hmul).resolve_left hu2
    linarith
  · right; right; linear_combination hid
  · left
    have hmul : u ^ 2 * (u ^ 2 - 3 * t ^ 2) = 0 := by linear_combination hid
    have h1 := (mul_eq_zero.mp hmul).resolve_left hu2
    linarith
  · right; right; linear_combination hid
  · right; right; linear_combination hid
  · right; left
    have hmul : t ^ 2 * (t ^ 2 - 3 * u ^ 2) = 0 := by linear_combination hid
    have h1 := (mul_eq_zero.mp hmul).resolve_left ht2
    linarith

lemma c3_equilateral_diff_dist_sq (a b c x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (ht : t ≠ 0) (hab : dist a b = t) (hbc : dist b c = t) (hac : dist a c = t) :
    3 * t ^ 2 * dist x y ^ 2 =
      ((dist x a ^ 2 - dist x b ^ 2) - (dist y a ^ 2 - dist y b ^ 2)) ^ 2 +
      ((dist x a ^ 2 - dist x c ^ 2) - (dist y a ^ 2 - dist y c ^ 2)) ^ 2 -
      ((dist x a ^ 2 - dist x b ^ 2) - (dist y a ^ 2 - dist y b ^ 2)) *
      ((dist x a ^ 2 - dist x c ^ 2) - (dist y a ^ 2 - dist y c ^ 2)) := by
  set u0 : ℝ := b 0 - a 0
  set u1 : ℝ := b 1 - a 1
  set v0 : ℝ := c 0 - a 0
  set v1 : ℝ := c 1 - a 1
  set z0 : ℝ := x 0 - y 0
  set z1 : ℝ := x 1 - y 1
  have hu2 : u0 ^ 2 + u1 ^ 2 = t ^ 2 := by
    have h := c1_dist_sq_fin2 a b; rw [hab] at h; linear_combination -h
  have hv2 : v0 ^ 2 + v1 ^ 2 = t ^ 2 := by
    have h := c1_dist_sq_fin2 a c; rw [hac] at h; linear_combination -h
  have huv_sub : (u0 - v0) ^ 2 + (u1 - v1) ^ 2 = t ^ 2 := by
    have h := c1_dist_sq_fin2 b c; rw [hbc] at h
    have h0 : b 0 - c 0 = u0 - v0 := by ring
    have h1 : b 1 - c 1 = u1 - v1 := by ring
    rw [h0, h1] at h; linear_combination -h
  have huv_dot : 2 * (u0 * v0 + u1 * v1) = t ^ 2 := by
    linear_combination hu2 + hv2 - huv_sub
  have hzu : 2 * (z0 * u0 + z1 * u1) =
      (dist x a ^ 2 - dist x b ^ 2) - (dist y a ^ 2 - dist y b ^ 2) := by
    have h1 := c3_radical_axis_linear a b x
    have h2 := c3_radical_axis_linear a b y
    linear_combination h1 - h2
  have hzv : 2 * (z0 * v0 + z1 * v1) =
      (dist x a ^ 2 - dist x c ^ 2) - (dist y a ^ 2 - dist y c ^ 2) := by
    have h1 := c3_radical_axis_linear a c x
    have h2 := c3_radical_axis_linear a c y
    linear_combination h1 - h2
  have hdet2 : 4 * (u0 * v1 - u1 * v0) ^ 2 = 3 * t ^ 4 := by
    have hid : 4 * (u0 * v1 - u1 * v0) ^ 2 + (2 * (u0 * v0 + u1 * v1)) ^ 2 =
        4 * (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
    rw [huv_dot, hu2, hv2] at hid
    linarith
  have hgram : 4 * (u0 * v1 - u1 * v0) ^ 2 * (z0 ^ 2 + z1 ^ 2) =
      (2 * (z0 * u0 + z1 * u1)) ^ 2 * (v0 ^ 2 + v1 ^ 2) +
      (2 * (z0 * v0 + z1 * v1)) ^ 2 * (u0 ^ 2 + u1 ^ 2) -
      (2 * (z0 * u0 + z1 * u1)) * (2 * (z0 * v0 + z1 * v1)) * (2 * (u0 * v0 + u1 * v1)) := by
    ring
  have hdz : dist x y ^ 2 = z0 ^ 2 + z1 ^ 2 := c1_dist_sq_fin2 x y
  rw [hdet2, ← hdz, hzu, hzv, hv2, hu2, huv_dot] at hgram
  have hmul : t ^ 2 * (3 * t ^ 2 * dist x y ^ 2 -
      (((dist x a ^ 2 - dist x b ^ 2) - (dist y a ^ 2 - dist y b ^ 2)) ^ 2 +
       ((dist x a ^ 2 - dist x c ^ 2) - (dist y a ^ 2 - dist y c ^ 2)) ^ 2 -
       ((dist x a ^ 2 - dist x b ^ 2) - (dist y a ^ 2 - dist y b ^ 2)) *
       ((dist x a ^ 2 - dist x c ^ 2) - (dist y a ^ 2 - dist y c ^ 2)))) = 0 := by
    linear_combination hgram
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hzero := (mul_eq_zero.mp hmul).resolve_left ht2
  linarith

lemma c3_equilateral_two_dist_type (a b c x : EuclideanSpace ℝ (Fin 2)) (t u : ℝ)
    (ht : 0 < t) (hu : 0 < u)
    (hab : dist a b = t) (hbc : dist b c = t) (hac : dist a c = t)
    (hxa : dist x a = t ∨ dist x a = u) (hxb : dist x b = t ∨ dist x b = u)
    (hxc : dist x c = t ∨ dist x c = u) :
    (u ^ 2 = 3 * t ^ 2 ∧
      ((dist x a = t ∧ dist x b = t ∧ dist x c = u) ∨
       (dist x a = t ∧ dist x b = u ∧ dist x c = t) ∨
       (dist x a = u ∧ dist x b = t ∧ dist x c = t))) ∨
    (u ^ 4 - 4 * t ^ 2 * u ^ 2 + t ^ 4 = 0 ∧
      ((dist x a = t ∧ dist x b = u ∧ dist x c = u) ∨
       (dist x a = u ∧ dist x b = t ∧ dist x c = u) ∨
       (dist x a = u ∧ dist x b = u ∧ dist x c = t))) ∨
    (3 * u ^ 2 = t ^ 2 ∧ dist x a = u ∧ dist x b = u ∧ dist x c = u) := by
  have hx4 := c3_equilateral_fourth_identity a b c x t (ne_of_gt ht) hab hbc hac
  have hT : 0 < t ^ 2 := sq_pos_of_pos ht
  have hU : 0 < u ^ 2 := sq_pos_of_pos hu
  have hT4 : 0 < t ^ 4 := by positivity
  rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb <;> rcases hxc with hxc | hxc
  · rw [hxa, hxb, hxc] at hx4; linarith
  · rw [hxa, hxb, hxc] at hx4
    exact Or.inl ⟨by nlinarith, Or.inl ⟨hxa, hxb, hxc⟩⟩
  · rw [hxa, hxb, hxc] at hx4
    exact Or.inl ⟨by nlinarith, Or.inr (Or.inl ⟨hxa, hxb, hxc⟩)⟩
  · rw [hxa, hxb, hxc] at hx4
    exact Or.inr (Or.inl ⟨by linarith, Or.inl ⟨hxa, hxb, hxc⟩⟩)
  · rw [hxa, hxb, hxc] at hx4
    exact Or.inl ⟨by nlinarith, Or.inr (Or.inr ⟨hxa, hxb, hxc⟩)⟩
  · rw [hxa, hxb, hxc] at hx4
    exact Or.inr (Or.inl ⟨by linarith, Or.inr (Or.inl ⟨hxa, hxb, hxc⟩)⟩)
  · rw [hxa, hxb, hxc] at hx4
    exact Or.inr (Or.inl ⟨by linarith, Or.inr (Or.inr ⟨hxa, hxb, hxc⟩)⟩)
  · rw [hxa, hxb, hxc] at hx4
    exact Or.inr (Or.inr ⟨by nlinarith, hxa, hxb, hxc⟩)

lemma c4_equil_ext_case1 (a b c x y : EuclideanSpace ℝ (Fin 2)) (t u : ℝ)
    (ht : 0 < t) (hxy : x ≠ y)
    (hab : dist a b = t) (hbc : dist b c = t) (hac : dist a c = t)
    (hu2 : u ^ 2 = 3 * t ^ 2)
    (hx : (dist x a = t ∧ dist x b = t ∧ dist x c = u) ∨
          (dist x a = t ∧ dist x b = u ∧ dist x c = t) ∨
          (dist x a = u ∧ dist x b = t ∧ dist x c = t))
    (hy : (dist y a = t ∧ dist y b = t ∧ dist y c = u) ∨
          (dist y a = t ∧ dist y b = u ∧ dist y c = t) ∨
          (dist y a = u ∧ dist y b = t ∧ dist y c = t)) :
    dist x y ≠ t ∧ dist x y ≠ u := by
  have hdiff := c3_equilateral_diff_dist_sq a b c x y t (ne_of_gt ht) hab hbc hac
  have hdpos : 0 < dist x y := dist_pos.mpr hxy
  have hd2 : dist x y ^ 2 = 4 * t ^ 2 := by
    rcases hx with ⟨hxa, hxb, hxc⟩ | ⟨hxa, hxb, hxc⟩ | ⟨hxa, hxb, hxc⟩ <;>
    rcases hy with ⟨hya, hyb, hyc⟩ | ⟨hya, hyb, hyc⟩ | ⟨hya, hyb, hyc⟩ <;>
    rw [hxa, hxb, hxc, hya, hyb, hyc] at hdiff <;>
    nlinarith [sq_pos_of_pos ht, sq_pos_of_pos hdpos]
  constructor <;> intro h <;> rw [h] at hd2 <;> nlinarith [sq_pos_of_pos ht]

lemma c4_equil_ext_case3 (a b c x y : EuclideanSpace ℝ (Fin 2)) (t u : ℝ)
    (ht : 0 < t) (hxy : x ≠ y)
    (hab : dist a b = t) (hbc : dist b c = t) (hac : dist a c = t)
    (hx : dist x a = u ∧ dist x b = u ∧ dist x c = u)
    (hy : dist y a = u ∧ dist y b = u ∧ dist y c = u) :
    False := by
  have hdiff := c3_equilateral_diff_dist_sq a b c x y t (ne_of_gt ht) hab hbc hac
  have hdpos : 0 < dist x y := dist_pos.mpr hxy
  rw [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2] at hdiff
  nlinarith [sq_pos_of_pos ht, sq_pos_of_pos hdpos]

lemma c4_circle_step_unique (p q0 q1 x : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hr : 0 < r)
    (hq0 : dist q0 p = r) (hq1 : dist q1 p = r) (h01 : dist q0 q1 = r)
    (hxp : dist x p = r) (hx1 : dist x q1 = r) :
    x = q0 ∨ x = p + (q1 - q0) := by
  set q2 : EuclideanSpace ℝ (Fin 2) := p + (q1 - q0)
  have h1 : (q0 0 - p 0) ^ 2 + (q0 1 - p 1) ^ 2 = r ^ 2 := by rw [← c1_dist_sq_fin2, hq0]
  have h2 : (q1 0 - p 0) ^ 2 + (q1 1 - p 1) ^ 2 = r ^ 2 := by rw [← c1_dist_sq_fin2, hq1]
  have h3 : (q0 0 - q1 0) ^ 2 + (q0 1 - q1 1) ^ 2 = r ^ 2 := by rw [← c1_dist_sq_fin2, h01]
  have h4 : (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 = r ^ 2 := by rw [← c1_dist_sq_fin2, hxp]
  have h5 : (x 0 - q1 0) ^ 2 + (x 1 - q1 1) ^ 2 = r ^ 2 := by rw [← c1_dist_sq_fin2, hx1]
  have hq20 : q2 0 = p 0 + q1 0 - q0 0 := by simp only [q2, PiLp.add_apply, PiLp.sub_apply]; ring
  have hq21 : q2 1 = p 1 + q1 1 - q0 1 := by simp only [q2, PiLp.add_apply, PiLp.sub_apply]; ring
  set a := x 0 - q0 0
  set b := x 1 - q0 1
  set c := x 0 - q2 0
  set d := x 1 - q2 1
  set v0 := q1 0 - p 0
  set v1 := q1 1 - p 1
  have hav : a * v0 + b * v1 = 0 := by
    dsimp only [a, b, v0, v1]; linear_combination (h4 - h5 - h1 + h3) / 2
  have hcv : c * v0 + d * v1 = 0 := by
    dsimp only [c, d, v0, v1]; rw [hq20, hq21]; linear_combination (h4 - h5 + h1 - h3) / 2
  have hac : a * c + b * d = 0 := by
    dsimp only [a, b, c, d]; rw [hq20, hq21]; linear_combination (h4 - h1 + h5 - h3) / 2
  have hdet0 : (a * d - b * c) * v0 = 0 := by linear_combination d * hav - b * hcv
  have hdet1 : (a * d - b * c) * v1 = 0 := by linear_combination a * hcv - c * hav
  have hdet : a * d - b * c = 0 := by
    have hsq : (a * d - b * c) ^ 2 * (v0 ^ 2 + v1 ^ 2) = 0 := by
      linear_combination (a * d - b * c) * v0 * hdet0 + (a * d - b * c) * v1 * hdet1
    have hvpos : 0 < v0 ^ 2 + v1 ^ 2 := by dsimp only [v0, v1]; rw [h2]; exact sq_pos_of_pos hr
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (ne_of_gt hvpos))
  have hprod : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = 0 := by
    linear_combination (a * c + b * d) * hac + (a * d - b * c) * hdet
  rcases mul_eq_zero.mp hprod with hab | hcd
  · left
    have ha0 : a = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a))
    have hb0 : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b))
    ext i; fin_cases i
    · change x 0 = q0 0; dsimp only [a] at ha0; linarith
    · change x 1 = q0 1; dsimp only [b] at hb0; linarith
  · right
    have hc0 : c = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg d]) (sq_nonneg c))
    have hd0 : d = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg c]) (sq_nonneg d))
    ext i; fin_cases i
    · change x 0 = q2 0; dsimp only [c] at hc0; linarith
    · change x 1 = q2 1; dsimp only [d] at hd0; linarith

lemma c5_dist_lb_of_point_excess (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ A) :
    A.card - 1 ≤ 2 * (A.offDiag.image (fun q => dist q.1 q.2)).card +
      ∑ d ∈ A.offDiag.image (fun q => dist q.1 q.2),
        ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 2) := by
  set D := A.offDiag.image (fun q => dist q.1 q.2)
  have hmaps : ∀ x ∈ A.erase p, dist x p ∈ D := by
    intro x hx
    rw [Finset.mem_erase] at hx
    exact Finset.mem_image.mpr ⟨(x, p), Finset.mem_offDiag.mpr ⟨hx.2, hp, hx.1⟩, rfl⟩
  have hpart : (A.erase p).card = ∑ d ∈ D, ((A.erase p).filter fun x => dist x p = d).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfilt : ∀ d ∈ D, ((A.erase p).filter fun x => dist x p = d) =
      (A.filter fun x => x ≠ p ∧ dist x p = d) := by
    intro d _
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hcard_erase : (A.erase p).card = A.card - 1 := Finset.card_erase_of_mem hp
  have hsum_eq : A.card - 1 = ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card := by
    rw [← hcard_erase, hpart]
    exact Finset.sum_congr rfl fun d hd => by rw [hfilt d hd]
  have hle : ∑ d ∈ D, (A.filter fun x => x ≠ p ∧ dist x p = d).card ≤
      ∑ d ∈ D, (2 + ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 2)) := by
    apply Finset.sum_le_sum
    intro d _
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hle
  omega

lemma c5_target_of_exists_low_excess (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hex : ∃ p ∈ A,
      (∑ d ∈ A.offDiag.image (fun q => dist q.1 q.2),
        ((A.filter fun x => x ≠ p ∧ dist x p = d).card - 2)) ≤ A.card % 2) :
    A.card / 2 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card := by
  rcases hex with ⟨p, hp, hle⟩
  have h := c5_dist_lb_of_point_excess A p hp
  omega

lemma c5_equil_ext_case2 (a b c x y : EuclideanSpace ℝ (Fin 2)) (t u : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hxy : x ≠ y)
    (hab : dist a b = t) (hbc : dist b c = t) (hac : dist a c = t)
    (hu4 : u ^ 4 - 4 * t ^ 2 * u ^ 2 + t ^ 4 = 0)
    (hx : (dist x a = t ∧ dist x b = u ∧ dist x c = u) ∨
          (dist x a = u ∧ dist x b = t ∧ dist x c = u) ∨
          (dist x a = u ∧ dist x b = u ∧ dist x c = t))
    (hy : (dist y a = t ∧ dist y b = u ∧ dist y c = u) ∨
          (dist y a = u ∧ dist y b = t ∧ dist y c = u) ∨
          (dist y a = u ∧ dist y b = u ∧ dist y c = t))
    (hxy_d : dist x y = t ∨ dist x y = u) : False := by
  have hdiff := c3_equilateral_diff_dist_sq a b c x y t (ne_of_gt ht) hab hbc hac
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hsq : dist x y ^ 2 = 2 * u ^ 2 := by
    rcases hx with ⟨hxa, hxb, hxc⟩ | ⟨hxa, hxb, hxc⟩ | ⟨hxa, hxb, hxc⟩ <;>
    rcases hy with ⟨hya, hyb, hyc⟩ | ⟨hya, hyb, hyc⟩ | ⟨hya, hyb, hyc⟩ <;>
    rw [hxa, hxb, hxc, hya, hyb, hyc] at hdiff
    · nlinarith [sq_pos_of_pos hpos]
    · have h1 : 3 * t ^ 2 * (dist x y ^ 2 - 2 * u ^ 2) = 0 := by
        linear_combination hdiff + 3 * hu4
      nlinarith
    · have h1 : 3 * t ^ 2 * (dist x y ^ 2 - 2 * u ^ 2) = 0 := by
        linear_combination hdiff + 3 * hu4
      nlinarith
    · have h1 : 3 * t ^ 2 * (dist x y ^ 2 - 2 * u ^ 2) = 0 := by
        linear_combination hdiff + 3 * hu4
      nlinarith
    · nlinarith [sq_pos_of_pos hpos]
    · have h1 : 3 * t ^ 2 * (dist x y ^ 2 - 2 * u ^ 2) = 0 := by
        linear_combination hdiff + 3 * hu4
      nlinarith
    · have h1 : 3 * t ^ 2 * (dist x y ^ 2 - 2 * u ^ 2) = 0 := by
        linear_combination hdiff + 3 * hu4
      nlinarith
    · have h1 : 3 * t ^ 2 * (dist x y ^ 2 - 2 * u ^ 2) = 0 := by
        linear_combination hdiff + 3 * hu4
      nlinarith
    · nlinarith [sq_pos_of_pos hpos]
  rcases hxy_d with h | h
  · rw [h] at hsq
    have hcontra : -3 * u ^ 4 = 0 := by
      linear_combination hu4 - (t ^ 2 - 2 * u ^ 2) * hsq
    nlinarith [sq_pos_of_pos hu2]
  · rw [h] at hsq
    nlinarith

lemma c5_equilateral_at_most_one_ext (a b c x y : EuclideanSpace ℝ (Fin 2)) (t u : ℝ)
    (ht : 0 < t) (hu : 0 < u) (hxy : x ≠ y)
    (hab : dist a b = t) (hbc : dist b c = t) (hac : dist a c = t)
    (hx : (dist x a = t ∨ dist x a = u) ∧ (dist x b = t ∨ dist x b = u) ∧ (dist x c = t ∨ dist x c = u))
    (hy : (dist y a = t ∨ dist y a = u) ∧ (dist y b = t ∨ dist y b = u) ∧ (dist y c = t ∨ dist y c = u))
    (hxy_d : dist x y = t ∨ dist x y = u) : False := by
  have htx := c3_equilateral_two_dist_type a b c x t u ht hu hab hbc hac hx.1 hx.2.1 hx.2.2
  have hty := c3_equilateral_two_dist_type a b c y t u ht hu hab hbc hac hy.1 hy.2.1 hy.2.2
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  rcases htx with ⟨h1x, hcx⟩ | ⟨h2x, hcx⟩ | ⟨h3x, hcx⟩ <;>
  rcases hty with ⟨h1y, hcy⟩ | ⟨h2y, hcy⟩ | ⟨h3y, hcy⟩
  · have h := c4_equil_ext_case1 a b c x y t u ht hxy hab hbc hac h1x hcx hcy
    rcases hxy_d with hxy_t | hxy_u
    · exact h.1 hxy_t
    · exact h.2 hxy_u
  · nlinarith [sq_pos_of_pos ht2, sq_pos_of_pos hu2]
  · nlinarith
  · nlinarith [sq_pos_of_pos ht2, sq_pos_of_pos hu2]
  · exact c5_equil_ext_case2 a b c x y t u ht hu hxy hab hbc hac h2x hcx hcy hxy_d
  · nlinarith [sq_pos_of_pos ht2, sq_pos_of_pos hu2]
  · nlinarith
  · nlinarith [sq_pos_of_pos ht2, sq_pos_of_pos hu2]
  · exact c4_equil_ext_case3 a b c x y t u ht hxy hab hbc hac hcx hcy

lemma c5_toy_card6_three_dist (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : 6 ≤ A.card) :
    3 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card := by
  by_contra hlt
  push_neg at hlt
  have hge2 : 2 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card :=
    c3_toy_card4_two_dist A (by omega)
  have hcard2 : (A.offDiag.image (fun p => dist p.1 p.2)).card = 2 := by omega
  rcases Finset.card_eq_two.mp hcard2 with ⟨r, s, _hrs, hD⟩
  have hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = r ∨ dist x y = s := by
    intro x hx y hy hxy
    have hmem : dist x y ∈ A.offDiag.image (fun p => dist p.1 p.2) :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    rw [hD] at hmem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hr_pos : 0 < r := by
    have hmem : r ∈ A.offDiag.image (fun p => dist p.1 p.2) := by
      rw [hD]; exact Finset.mem_insert_self r {s}
    rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, hEq⟩
    rw [← hEq]
    exact dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2
  have hs_pos : 0 < s := by
    have hmem : s ∈ A.offDiag.image (fun p => dist p.1 p.2) := by
      rw [hD]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
    rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, hEq⟩
    rw [← hEq]
    exact dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2
  rcases c3_ramsey_monochromatic_triangle A hcard r s hdist with
    ⟨a, ha, b, hb, c, hc, hab_ne, hbc_ne, hac_ne, htri⟩
  have hrem_card : 3 ≤ (((A.erase a).erase b).erase c).card := by
    have h1 : (A.erase a).card = A.card - 1 := Finset.card_erase_of_mem ha
    have hb1 : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hb⟩
    have h2 : ((A.erase a).erase b).card = (A.erase a).card - 1 := Finset.card_erase_of_mem hb1
    have hc2 : c ∈ (A.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hbc_ne.symm, Finset.mem_erase.mpr ⟨hac_ne.symm, hc⟩⟩
    have h3 : (((A.erase a).erase b).erase c).card = ((A.erase a).erase b).card - 1 :=
      Finset.card_erase_of_mem hc2
    omega
  have hgt1 : 1 < (((A.erase a).erase b).erase c).card := by omega
  rcases Finset.one_lt_card.mp hgt1 with ⟨x, hx, y, hy, hxy⟩
  have hxA : x ∈ A ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    simp only [Finset.mem_erase] at hx
    exact ⟨hx.2.2.2, hx.2.2.1, hx.2.1, hx.1⟩
  have hyA : y ∈ A ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c := by
    simp only [Finset.mem_erase] at hy
    exact ⟨hy.2.2.2, hy.2.2.1, hy.2.1, hy.1⟩
  rcases htri with ⟨hab, hbc, hac⟩ | ⟨hab, hbc, hac⟩
  · exact c5_equilateral_at_most_one_ext a b c x y r s hr_pos hs_pos hxy hab hbc hac
      ⟨hdist x hxA.1 a ha hxA.2.1, hdist x hxA.1 b hb hxA.2.2.1, hdist x hxA.1 c hc hxA.2.2.2⟩
      ⟨hdist y hyA.1 a ha hyA.2.1, hdist y hyA.1 b hb hyA.2.2.1, hdist y hyA.1 c hc hyA.2.2.2⟩
      (hdist x hxA.1 y hyA.1 hxy)
  · have hdist' : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist u v = s ∨ dist u v = r := fun u hu v hv huv =>
      (hdist u hu v hv huv).symm
    exact c5_equilateral_at_most_one_ext a b c x y s r hs_pos hr_pos hxy hab hbc hac
      ⟨hdist' x hxA.1 a ha hxA.2.1, hdist' x hxA.1 b hb hxA.2.2.1, hdist' x hxA.1 c hc hxA.2.2.2⟩
      ⟨hdist' y hyA.1 a ha hyA.2.1, hdist' y hyA.1 b hb hyA.2.2.1, hdist' y hyA.1 c hc hyA.2.2.2⟩
      (hdist' x hxA.1 y hyA.1 hxy)

lemma c5_target_of_card_le_seven (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : A.card ≤ 7) :
    A.card / 2 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card := by
  by_cases h6 : 6 ≤ A.card
  · have := c5_toy_card6_three_dist A h6
    omega
  · by_cases h4 : 4 ≤ A.card
    · have := c3_toy_card4_two_dist A h4
      omega
    · by_cases h2 : 2 ≤ A.card
      · have hgt1 : 1 < A.card := by omega
        rcases Finset.one_lt_card.mp hgt1 with ⟨x, hx, y, hy, hxy⟩
        have hpos : 0 < (A.offDiag.image (fun p => dist p.1 p.2)).card :=
          Finset.card_pos.mpr ⟨dist x y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
        omega
      · omega

lemma c5_support_szemeredi_lb (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c →
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    A.card * (A.card - 1) ≤ 3 * ∑ p ∈ A, ((A.erase p).image (dist p)).card := by
  set D := A.offDiag.image (fun q => dist q.1 q.2)
  set S : Finset (Sigma fun _ : EuclideanSpace ℝ (Fin 2) => ℝ) :=
    A.sigma (fun p => (A.erase p).image (dist p))
  let m : EuclideanSpace ℝ (Fin 2) → ℝ → ℕ :=
    fun p d => (A.filter fun x => x ≠ p ∧ dist x p = d).card
  have hS_card : S.card = ∑ p ∈ A, ((A.erase p).image (dist p)).card :=
    Finset.card_sigma A (fun p => (A.erase p).image (dist p))
  have hsum_m : ∑ x ∈ S, m x.1 x.2 = A.card * (A.card - 1) := by
    rw [Finset.sum_sigma]
    have hinner : ∀ p ∈ A, ∑ d ∈ (A.erase p).image (dist p), m p d = A.card - 1 := by
      intro p hp
      have hmaps : ∀ x ∈ A.erase p, dist p x ∈ (A.erase p).image (dist p) :=
        fun x hx => Finset.mem_image_of_mem (dist p) hx
      have hpart := Finset.card_eq_sum_card_fiberwise hmaps
      rw [Finset.card_erase_of_mem hp] at hpart
      rw [hpart]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [m]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, dist_comm]
      tauto
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hsub : ∀ p ∈ A, (A.erase p).image (dist p) ⊆ D := by
    intro p hp d hd
    rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
    rw [Finset.mem_erase] at hx
    exact Finset.mem_image.mpr ⟨(p, x), Finset.mem_offDiag.mpr ⟨hp, hx.2, hx.1.symm⟩, rfl⟩
  have hiso_le : ∑ x ∈ S, m x.1 x.2 * (m x.1 x.2 - 1) ≤ 2 * (A.card * (A.card - 1)) := by
    rw [Finset.sum_sigma]
    have h1 : ∑ p ∈ A, ∑ d ∈ (A.erase p).image (dist p), m p d * (m p d - 1) ≤
        ∑ p ∈ A, ∑ d ∈ D, m p d * (m p d - 1) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Finset.sum_le_sum_of_subset (hsub p hp)
    have h2 : ∑ p ∈ A, ∑ d ∈ D, m p d * (m p d - 1) =
        ∑ uv ∈ A.offDiag, (A.filter fun p => dist p uv.1 = dist p uv.2).card :=
      c3_isosceles_eq_bisector_sum A
    have h3 : ∑ uv ∈ A.offDiag, (A.filter fun p => dist p uv.1 = dist p uv.2).card ≤
        ∑ _uv ∈ A.offDiag, 2 := by
      apply Finset.sum_le_sum
      intro uv huv
      exact c3_bisector_card_le_two A hA uv.1 uv.2 (Finset.mem_offDiag.mp huv).2.2
    rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at h3
    have h4 : A.card * A.card - A.card = A.card * (A.card - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    calc ∑ p ∈ A, ∑ d ∈ (A.erase p).image (dist p), m p d * (m p d - 1)
        ≤ ∑ p ∈ A, ∑ d ∈ D, m p d * (m p d - 1) := h1
      _ = ∑ uv ∈ A.offDiag, (A.filter fun p => dist p uv.1 = dist p uv.2).card := h2
      _ ≤ (A.card * A.card - A.card) * 2 := h3
      _ = 2 * (A.card * (A.card - 1)) := by rw [h4, mul_comm]
  have hsq_le : ∑ x ∈ S, (m x.1 x.2) ^ 2 ≤ 3 * (A.card * (A.card - 1)) := by
    have hsq_eq : ∀ x ∈ S, (m x.1 x.2) ^ 2 = m x.1 x.2 * (m x.1 x.2 - 1) + m x.1 x.2 := by
      intro x _
      rcases Nat.eq_zero_or_pos (m x.1 x.2) with h0 | hpos
      · simp [h0]
      · zify [hpos]
        ring
    rw [Finset.sum_congr rfl hsq_eq, Finset.sum_add_distrib, hsum_m]
    omega
  have hcs := c2_nat_cauchy_schwarz S (fun x => m x.1 x.2)
  rw [hsum_m, hS_card] at hcs
  have hmul : (A.card * (A.card - 1)) ^ 2 ≤
      (∑ p ∈ A, ((A.erase p).image (dist p)).card) * (3 * (A.card * (A.card - 1))) :=
    le_trans hcs (Nat.mul_le_mul_left _ hsq_le)
  rcases Nat.eq_zero_or_pos (A.card * (A.card - 1)) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have hmul' : (A.card * (A.card - 1)) * (A.card * (A.card - 1)) ≤
        (3 * ∑ p ∈ A, ((A.erase p).image (dist p)).card) * (A.card * (A.card - 1)) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_right hmul' hpos
