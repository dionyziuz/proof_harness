import Mathlib

/-!
# Standalone Pólya–Vinogradov Inequality & Primitive Gauss Sum Modulus (Lean 4.35 / Mathlib)

Self-contained, zero-`open`, zero-`attribute` Lean 4 formalization of:
1. `exists_isPrimitive_changeLevel_eq`: primitive character induction for any `DirichletCharacter ℂ N`.
2. `norm_gaussSum_of_isPrimitive`: `‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q`.
3. `polya_vinogradov`: `‖∑ v ∈ Finset.Ioc 0 X, χ v‖ ≤ 2 * Real.sqrt q * (1 + Real.log q)`
   for any non-principal Dirichlet character `χ : DirichletCharacter ℂ q`.

## Attribution
Adapted from `grh-compact` (`src/Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean` &
`src/Lib/General/NumberTheory/ZeroSymmetry.lean`), Apache 2.0 License,
Copyright 2026 Anthropic, PBC (based on Levent Alpöge's Lean proof of GRH).
Refactored by `proof_harness` to be 100% standalone against Mathlib only
(`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).
-/

namespace ProofHarness.PolyaVinogradov

/-- Every Dirichlet character is induced by a primitive character of dividing conductor. -/
lemma exists_isPrimitive_changeLevel_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ M f ψ, NeZero M ∧ ψ.IsPrimitive ∧ DirichletCharacter.changeLevel (f : M ∣ N) ψ = χ :=
  ⟨_, _, _, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

/-- The Gauss sum of a primitive character mod `q` has absolute value `√q`. -/
lemma norm_gaussSum_of_isPrimitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  simpa [funext hχ.fourierTransform_eq_inv_mul_gaussSum, ZMod.dft_mul_const, ZMod.dft_comp_neg,
    DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift,
    ← star_gaussSum_eq] using
    congr(Real.sqrt ‖$(ZMod.dft_dft χ) (-1)‖)

/-- Pólya–Vinogradov inequality for any non-principal Dirichlet character `χ mod q`:
    `‖∑_{1 ≤ v ≤ X} χ(v)‖ ≤ 2 √q (1 + log q)` for all `X : ℕ`. -/
theorem polya_vinogradov {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (h : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Finset.Ioc 0 X, χ v‖ ≤ 2 * Real.sqrt q * (1 + Real.log q) := by
  let ⟨M, ⟨r, hr⟩, ψ, _, hψ, E⟩ := exists_isPrimitive_changeLevel_eq χ
  have e (v : ℕ) : χ v = ∑ e ∈ (v.gcd r).divisors, ArithmeticFunction.moebius e • ψ v := by
    rw [← Finset.sum_smul, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply, ← Int.cast_natCast]
    split <;> grind [Int.cast_natCast, DirichletCharacter.apply_eq_zero_iff,
      DirichletCharacter.changeLevel_eq_cast_of_dvd', Nat.coprime_mul_iff_right,
      Nat.isCoprime_iff_coprime]
  grw [funext e, Finset.sum_comm' (t' := r.divisors) (s' := fun e ↦ (Finset.Ioc 0 (X / e)).image (e * ·)) (by
    rintro v ⟨⟩ <;> simp [Nat.dvd_gcd_iff, Nat.le_div_iff_mul_le, dvd_def (b := v), mul_comm]
    aesop), norm_sum_le, Finset.sum_le_card_nsmul _ _ (Real.sqrt M * (1 + Real.log q)) fun d he ↦ ?_,
    Finset.card_le_card (t := Finset.Ioc 0 r.sqrt ∪ (Finset.Ioc 0 r.sqrt).image (r / ·)) fun d he ↦ ?_,
    Finset.card_union_le, Finset.card_image_le, congr(Real.sqrt $hr)] <;> clear e <;> simp [zero_lt_iff] at *
  · grw [Real.nat_sqrt_le_real_sqrt]; grind
  · cases he.1; cases Nat.le_sqrt_of_eq_mul ‹_› <;> aesop
  simp [← Finset.mul_sum, ← Int.cast_abs, ne_zero_of_dvd_ne_zero he.2 he.1]
  let f (n : ℕ) := Real.sqrt M * M / 2 * ((↑n)⁻¹ + (↑(M - n))⁻¹)
  grw [DirichletCharacter.norm_le_one, ArithmeticFunction.abs_moebius_le_one, ← ZMod.dft.symm_apply_apply ψ]
  simp_rw [ZMod.invDFT_apply, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, ← Finset.smul_sum,
    @Finset.sum_comm _ _ ℕ, ← Finset.sum_smul, hψ.fourierTransform_eq_inv_mul_gaussSum]
  grw [norm_smul, ← Finset.sum_erase _ (a := 0) (by simp [DirichletCharacter.map_zero', ψ.level_one'.mt (by grind)]),
    norm_sum_le_of_le _ (n := (f ·.val)) fun k hk ↦ ?_, ← Finset.sum_image (ZMod.val_injective M).injOn,
    (by grind : Finset.image _ _ ⊆ Finset.range (M + 1)), ← Nat.le_of_dvd _ ⟨r, hr⟩, ← harmonic_le_one_add_log]
  · simp only [f, ← Finset.mul_sum, harmonic, Rat.cast_sum, Rat.cast_inv]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have href : ∑ n ∈ Finset.range (M + 1), ((M - n : ℕ) : ℝ)⁻¹ = ∑ n ∈ Finset.range (M + 1), ((n : ℝ))⁻¹ := by
      have := Finset.sum_range_reflect (fun n => ((n : ℝ))⁻¹) (M + 1)
      simpa only [Nat.add_sub_cancel] using this
    have hsum : ∑ n ∈ Finset.range (M + 1), (((n : ℝ))⁻¹ + ((M - n : ℕ) : ℝ)⁻¹)
        = 2 * ∑ x ∈ Finset.range M, ((x : ℝ) + 1)⁻¹ := by
      rw [Finset.sum_add_distrib, href, Finset.sum_range_succ']
      simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsum]
    have hnorm : ‖((M : ℂ))⁻¹‖ = (M : ℝ)⁻¹ := by simp [norm_inv]
    rw [hnorm]
    have hcancel : (M : ℝ)⁻¹ * (Real.sqrt (M : ℝ) * (M : ℝ) / 2 * (2 * ∑ x ∈ Finset.range M, ((x : ℝ) + 1)⁻¹))
        = Real.sqrt (M : ℝ) * ∑ x ∈ Finset.range M, ((x : ℝ) + 1)⁻¹ := by
      field_simp [hMpos.ne']
    rw [one_mul, hcancel]
    simp [Nat.cast_add, Nat.cast_one]
  · exact Nat.cast_pos.mpr (NeZero.pos M)
  · exact NeZero.pos q
  · simp_all [norm_gaussSum_of_isPrimitive]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    obtain ⟨x, c, hx, d⟩ : ∃ x > (0 : ℝ), k.val = M * x ∧ 0 < 1 - x := ⟨k.val / M, by
      refine ⟨div_pos (Nat.cast_pos.mpr (ZMod.val_pos.mpr hk)) hMpos,
        (mul_div_cancel₀ _ hMne).symm,
        sub_pos.mpr ((div_lt_one hMpos).mpr (Nat.cast_lt.mpr (ZMod.val_lt k)))⟩⟩
    grw [← Finset.Ico_add_one_add_one_eq_Ioc, geom_sum_Ico (ZMod.injective_stdAddChar.ne hk ∘ by
      simp) (by simp), norm_div, norm_sub_le, ← (?_ : 2 * (2 * x * (1 - x)) ≤ ‖(_ : ℂ) - 1‖)]
    · have hψ1 : ‖ψ⁻¹ (-k)‖ ≤ 1 := DirichletCharacter.norm_le_one (ψ⁻¹) (-k)
      have hsq : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
      have hle : ‖ψ⁻¹ (-k)‖ * Real.sqrt (M : ℝ) ≤ Real.sqrt (M : ℝ) := by nlinarith
      simp [ZMod.val_le, field, ← two_mul, *]
    grw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ Complex.I, hx,
      Complex.norm_exp_I_mul_ofReal_sub_one, ← Real.le_norm_self,
      (by field_simp [hMne] : 2 * Real.pi * ((M : ℝ) * x / (M : ℝ)) / 2 = 2 * (Real.pi / 2 * x)),
      Real.sin_two_mul, ← Real.one_sub_mul_le_cos] <;> simp [field, Real.pi_pos] <;> grind [Real.le_sin_mul]

end ProofHarness.PolyaVinogradov
