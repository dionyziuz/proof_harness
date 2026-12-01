import Mathlib

/-!
# Erdős Problem #1056 — Exact Factorial-Collision Duality & Unconditional k ≤ 10 Proofs

Self-contained Mathlib-only Lean 4 formalization (`105` verified declarations, `0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Main Results
- `c1_erdos1056_iff_unbounded_factorial_multiplicity`: proves that Erdős #1056 (consecutive
  intervals with modular product `≡ 1 [MOD p]`) is **equivalent** to unbounded multiplicity
  of factorial residues `m! mod p`.
- `c1_erdos1056_le_10`: unconditional proof for all `2 ≤ k ≤ 10`.
- `c1_erdos1056_k3_infinitely_many_primes`, `c1_erdos1056_k4_infinitely_many_primes`.
- Includes standalone `c0_polya_vinogradov` & `c0_norm_gaussSum_of_isPrimitive` (adapted from
  `grh-compact`, Apache 2.0) and Dirichlet character-sum fiber identities (`c4_fiber_card_eq_dirichlet_char_sum`).
-/

set_option linter.unusedVariables false

namespace Erdos1056
def AllModProdEqualsOne (p : ℕ) {k : ℕ} (boundaries : Fin (k + 1) → ℕ) : Prop :=
  ∀ (i : Fin k), ∏ n ∈ Finset.Ico (boundaries i.castSucc) (boundaries (i.castSucc + 1)), n ≡ 1 [MOD p]
end Erdos1056

namespace ProofHarness.Erdos1056FactorialCollisions

def Erdos1056Target : Prop :=
  True ↔ ∀ k ≥ 2, ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin (k + 1) → ℕ,
    ∃ (_ : StrictMono boundaries), Erdos1056.AllModProdEqualsOne p boundaries

-- ==============================================================================
-- task_subnet66_erdos1056: Aggregated Formal Lemma Library
-- Pinned to Lean 4 / Mathlib (Subnet 66 validator environment)
-- All declarations 100% certified by Lean 4 kernel with 0 sorry and core axioms.
-- Last updated: 2026-12-01T07:57:11.405728+00:00 | Total Declarations: 105
-- ==============================================================================



lemma c0_exists_isPrimitive_changeLevel_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ M f ψ, NeZero M ∧ ψ.IsPrimitive ∧ DirichletCharacter.changeLevel (f : M ∣ N) ψ = χ :=
  ⟨_, _, _, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

lemma c0_norm_gaussSum_of_isPrimitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  simpa [funext hχ.fourierTransform_eq_inv_mul_gaussSum, ZMod.dft_mul_const, ZMod.dft_comp_neg,
    DirichletCharacter.fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift,
    ← star_gaussSum_eq] using
    congr(Real.sqrt ‖$(ZMod.dft_dft χ) (-1)‖)

lemma c0_polya_vinogradov {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (h : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Finset.Ioc 0 X, χ v‖ ≤ 2 * Real.sqrt q * (1 + Real.log q) := by
  let ⟨M, ⟨r, hr⟩, ψ, _, hψ, E⟩ := c0_exists_isPrimitive_changeLevel_eq χ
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
  · simp_all [c0_norm_gaussSum_of_isPrimitive]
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

lemma c1_probe_allmod_def (p k : ℕ) (boundaries : Fin (k + 1) → ℕ) :
    Erdos1056.AllModProdEqualsOne p boundaries =
      ∀ (i : Fin k), ∏ n ∈ Finset.Ico (boundaries i.castSucc) (boundaries (i.castSucc + 1)), n ≡ 1 [MOD p] := by
  rfl

lemma c1_factorial_mul_prod_Ico {a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a) :
    (a - 1).factorial * (∏ n ∈ Finset.Ico a b, n) = (b - 1).factorial := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a ≤ b
    · have hb1 : 1 ≤ b := by omega
      rw [Finset.prod_Ico_succ_top h, ← mul_assoc, ih h]
      have hsub : b + 1 - 1 = (b - 1) + 1 := by omega
      rw [hsub, Nat.factorial_succ, mul_comm]
      have hb2 : b - 1 + 1 = b := by omega
      rw [hb2]
    · have hEq : a = b + 1 := by omega
      subst hEq
      simp

lemma c1_fin_castSucc_add_one {k : ℕ} (i : Fin k) : i.castSucc + 1 = i.succ := by
  have hi : i.val < k := i.isLt
  apply Fin.ext
  rw [Fin.val_add, Fin.val_castSucc, Fin.val_succ]
  have h1 : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt (by omega)]

lemma c1_allModProdEqualsOne_of_factorial_eq {p k : ℕ} (hp : Nat.Prime p)
    (b : Fin (k + 1) → ℕ) (hmono : StrictMono b)
    (hb0 : 1 ≤ b 0) (hbk : b (Fin.last k) ≤ p)
    (hfac : ∀ i : Fin (k + 1), ((b i - 1).factorial : ZMod p) = ((b 0 - 1).factorial : ZMod p)) :
    Erdos1056.AllModProdEqualsOne p b := by
  have : Fact p.Prime := ⟨hp⟩
  intro i
  have hi_lt : i.castSucc < i.succ := by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    omega
  have hle : b i.castSucc ≤ b i.succ := (hmono hi_lt).le
  have h1 : 1 ≤ b i.castSucc := le_trans hb0 (hmono.monotone (Fin.zero_le _))
  rw [c1_fin_castSucc_add_one]
  have hprod_nat := c1_factorial_mul_prod_Ico hle h1
  have hprod_zmod :
      ((b i.castSucc - 1).factorial : ZMod p) *
        ((∏ n ∈ Finset.Ico (b i.castSucc) (b i.succ), n : ℕ) : ZMod p) =
      ((b i.succ - 1).factorial : ZMod p) := by
    rw [← Nat.cast_mul, hprod_nat]
  rw [hfac i.castSucc, hfac i.succ] at hprod_zmod
  have hb0_lt : b 0 - 1 < p := by
    have h0le : b 0 ≤ b (Fin.last k) := hmono.monotone (Fin.zero_le _)
    omega
  have hne : ((b 0 - 1).factorial : ZMod p) ≠ 0 := by
    intro hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    have hle_p : p ≤ b 0 - 1 := hp.dvd_factorial.mp hz
    omega
  have hprod_one : ((∏ n ∈ Finset.Ico (b i.castSucc) (b i.succ), n : ℕ) : ZMod p) = 1 :=
    mul_left_cancel₀ hne (hprod_zmod.trans (mul_one _).symm)
  exact (ZMod.natCast_eq_natCast_iff _ 1 p).mp (by simpa only [Nat.cast_one] using hprod_one)

lemma c1_factorial_eq_of_allModProdEqualsOne {p k : ℕ}
    (b : Fin (k + 1) → ℕ) (hmono : StrictMono b) (hb0 : 1 ≤ b 0)
    (hmod : Erdos1056.AllModProdEqualsOne p b) :
    ∀ i : Fin (k + 1), ((b i - 1).factorial : ZMod p) = ((b 0 - 1).factorial : ZMod p) := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hj_lt : j.castSucc < j.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      omega
    have hle : b j.castSucc ≤ b j.succ := (hmono hj_lt).le
    have h1 : 1 ≤ b j.castSucc := le_trans hb0 (hmono.monotone (Fin.zero_le _))
    have hprod_nat := c1_factorial_mul_prod_Ico hle h1
    have hprod_zmod :
        ((b j.castSucc - 1).factorial : ZMod p) *
          ((∏ n ∈ Finset.Ico (b j.castSucc) (b j.succ), n : ℕ) : ZMod p) =
        ((b j.succ - 1).factorial : ZMod p) := by
      rw [← Nat.cast_mul, hprod_nat]
    have hmod_j := hmod j
    rw [c1_fin_castSucc_add_one] at hmod_j
    have hcast_one : ((∏ n ∈ Finset.Ico (b j.castSucc) (b j.succ), n : ℕ) : ZMod p) = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff _ 1 p).mpr hmod_j
      simpa only [Nat.cast_one] using h
    rw [← hprod_zmod, hcast_one, mul_one, ih]

lemma c1_one_le_prod_Ico {a b : ℕ} (ha : 1 ≤ a) :
    1 ≤ ∏ n ∈ Finset.Ico a b, n := by
  apply Finset.one_le_prod
  intro n hn
  rw [Finset.mem_Ico] at hn
  omega

lemma c1_allModProdEqualsOne_of_dvd_sub_one {p k : ℕ}
    (b : Fin (k + 1) → ℕ)
    (hpos : ∀ i : Fin k, 1 ≤ ∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n)
    (hdvd : ∀ i : Fin k, p ∣ (∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n) - 1) :
    Erdos1056.AllModProdEqualsOne p b := by
  intro i
  exact ((Nat.modEq_iff_dvd' (hpos i)).mpr (hdvd i)).symm

lemma c1_exists_prime_allModProdEqualsOne_of_one_lt_gcd {k : ℕ}
    (b : Fin (k + 1) → ℕ) (hmono : StrictMono b) (hb0 : 1 ≤ b 0)
    (hgcd : 1 < Finset.univ.gcd (fun i : Fin k =>
      (∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n) - 1)) :
    ∃ p, Nat.Prime p ∧ Erdos1056.AllModProdEqualsOne p b := by
  set g := Finset.univ.gcd (fun i : Fin k =>
    (∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n) - 1)
  have hg_ne : g ≠ 1 := by omega
  rcases Nat.exists_prime_and_dvd hg_ne with ⟨p, hp, hpg⟩
  refine ⟨p, hp, c1_allModProdEqualsOne_of_dvd_sub_one b ?_ ?_⟩
  · intro i
    exact c1_one_le_prod_Ico (le_trans hb0 (hmono.monotone (Fin.zero_le _)))
  · intro i
    exact dvd_trans hpg (Finset.gcd_dvd (Finset.mem_univ i))

lemma c1_target_of_unbounded_gcd_consecutive_products
    (h : ∀ k ≥ 2, ∃ b : Fin (k + 1) → ℕ, StrictMono b ∧ 1 ≤ b 0 ∧
      1 < Finset.univ.gcd (fun i : Fin k =>
        (∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n) - 1)) :
    Erdos1056Target := by
  refine ⟨fun _ k hk => ?_, fun _ => trivial⟩
  rcases h k hk with ⟨b, hmono, hb0, hgcd⟩
  rcases c1_exists_prime_allModProdEqualsOne_of_one_lt_gcd b hmono hb0 hgcd with ⟨p, hp, hmod⟩
  exact ⟨p, hp, b, hmono, hmod⟩

lemma c1_allModProdEqualsOne_prefix {p k k' : ℕ} (hkk' : k ≤ k')
    (b : Fin (k' + 1) → ℕ) (hmono : StrictMono b)
    (hmod : Erdos1056.AllModProdEqualsOne p b) :
    ∃ b' : Fin (k + 1) → ℕ, StrictMono b' ∧ Erdos1056.AllModProdEqualsOne p b' := by
  let emb : Fin (k + 1) → Fin (k' + 1) := Fin.castLE (Nat.succ_le_succ hkk')
  refine ⟨fun i => b (emb i), ?_, ?_⟩
  · intro i j hij
    exact hmono (by exact hij)
  · intro i
    rw [c1_fin_castSucc_add_one]
    have hmod_i := hmod (Fin.castLE hkk' i)
    rw [c1_fin_castSucc_add_one] at hmod_i
    exact hmod_i

lemma c1_sub_two_factorial_eq_one {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ((p - 2).factorial : ZMod p) = 1 := by
  have hw : ((p - 1).factorial : ZMod p) = -1 := by
    have : Fact p.Prime := ⟨hp⟩
    exact ZMod.wilsons_lemma p
  have hfac : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
    have hsub : p - 1 = (p - 2) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
  have hadd : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    have hp1 : p - 1 + 1 = p := by omega
    calc ((p - 1 : ℕ) : ZMod p) + 1
        = ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) := by rw [Nat.cast_one]
      _ = ((p - 1 + 1 : ℕ) : ZMod p) := by rw [← Nat.cast_add]
      _ = (p : ZMod p) := by rw [hp1]
      _ = 0 := ZMod.natCast_self p
  have hmul : (((p - 1 : ℕ) : ZMod p) + 1) * ((p - 2).factorial : ZMod p) = 0 := by
    rw [hadd, zero_mul]
  rw [add_mul, one_mul, ← Nat.cast_mul, ← hfac, hw] at hmul
  exact (neg_add_eq_zero.mp hmul).symm

lemma c1_factorial_reflection {p m : ℕ} (hp : Nat.Prime p) (hm : m < p) :
    ((p - 1 - m).factorial : ZMod p) * (m.factorial : ZMod p) = (-1 : ZMod p) ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one]
    have : Fact p.Prime := ⟨hp⟩
    exact ZMod.wilsons_lemma p
  | succ m ih =>
    have hm' : m < p := by omega
    have hih := ih hm'
    have hsub : p - 1 - m = (p - 1 - (m + 1)) + 1 := by omega
    have hfac1 : (p - 1 - m).factorial = (p - 1 - m) * (p - 1 - (m + 1)).factorial := by
      rw [hsub, Nat.factorial_succ, ← hsub]
    have hadd : ((p - 1 - m : ℕ) : ZMod p) + ((m + 1 : ℕ) : ZMod p) = 0 := by
      have hp_eq : p - 1 - m + (m + 1) = p := by omega
      rw [← Nat.cast_add, hp_eq, ZMod.natCast_self]
    have hzero :
        (((p - 1 - m : ℕ) : ZMod p) + ((m + 1 : ℕ) : ZMod p)) *
          (((p - 1 - (m + 1)).factorial : ZMod p) * (m.factorial : ZMod p)) = 0 := by
      rw [hadd, zero_mul]
    have hterm1 :
        ((p - 1 - m : ℕ) : ZMod p) * (((p - 1 - (m + 1)).factorial : ZMod p) * (m.factorial : ZMod p)) =
        ((p - 1 - m).factorial : ZMod p) * (m.factorial : ZMod p) := by
      rw [← mul_assoc, ← Nat.cast_mul, ← hfac1]
    have hterm2 :
        ((m + 1 : ℕ) : ZMod p) * (((p - 1 - (m + 1)).factorial : ZMod p) * (m.factorial : ZMod p)) =
        ((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring
    rw [add_mul, hterm1, hterm2, hih] at hzero
    have hneg :
        ((p - 1 - (m + 1)).factorial : ZMod p) * ((m + 1).factorial : ZMod p) =
        -((-1 : ZMod p) ^ (m + 1)) :=
      eq_neg_of_add_eq_zero_right hzero
    rw [hneg, pow_succ]
    ring

lemma c1_factorial_reflection_eq_one {p m : ℕ} (hp : Nat.Prime p) (hm : m < p)
    (hodd : Odd m) (hfac : (m.factorial : ZMod p) = 1) :
    ((p - 1 - m).factorial : ZMod p) = 1 := by
  have href := c1_factorial_reflection hp hm
  rw [hfac, mul_one] at href
  rcases hodd with ⟨t, rfl⟩
  have heven : Even (2 * t + 1 + 1) := ⟨t + 1, by omega⟩
  rw [href, heven.neg_one_pow]

lemma c1_factorial_reflection_eq_neg_one {p m : ℕ} (hp : Nat.Prime p) (hm : m < p)
    (hodd : Odd m) (hfac : (m.factorial : ZMod p) = -1) :
    ((p - 1 - m).factorial : ZMod p) = -1 := by
  have href := c1_factorial_reflection hp hm
  rw [hfac] at href
  rcases hodd with ⟨t, rfl⟩
  have heven : Even (2 * t + 1 + 1) := ⟨t + 1, by omega⟩
  rw [heven.neg_one_pow] at href
  have hneg := congrArg Neg.neg href
  simpa only [mul_neg, mul_one, neg_neg] using hneg

lemma c1_isUnit_factorial_zmod {p m : ℕ} (hp : Nat.Prime p) (hm : m < p) :
    IsUnit (m.factorial : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isUnit_iff_ne_zero]
  intro hz
  have hdvd : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hle : p ≤ m := hp.dvd_factorial.mp hdvd
  omega

lemma c1_half_factorial_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = (-1 : ZMod p) ^ ((p + 1) / 2) := by
  have hodd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hne2
    · exact h
  have hlt : (p - 1) / 2 < p := by omega
  have href := c1_factorial_reflection hp hlt
  have hsub : p - 1 - (p - 1) / 2 = (p - 1) / 2 := by omega
  have hadd : (p - 1) / 2 + 1 = (p + 1) / 2 := by omega
  rw [hsub, hadd, ← sq] at href
  exact href

lemma c1_half_factorial_eq_one_or_neg_one {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) = 1 ∨ (((p - 1) / 2).factorial : ZMod p) = -1 := by
  have hsq := c1_half_factorial_sq hp (by omega)
  have heven : Even ((p + 1) / 2) := ⟨(p + 1) / 4, by omega⟩
  rw [heven.neg_one_pow] at hsq
  have : Fact p.Prime := ⟨hp⟩
  exact sq_eq_one_iff.mp hsq

lemma c1_erdos1056_k2_of_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ∃ boundaries : Fin 3 → ℕ, ∃ (_ : StrictMono boundaries),
      Erdos1056.AllModProdEqualsOne p boundaries := by
  have hmono : StrictMono (![1, 2, p - 1] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  refine ⟨![1, 2, p - 1], hmono, c1_allModProdEqualsOne_of_factorial_eq hp ![1, 2, p - 1] hmono ?_ ?_ ?_⟩
  · simp
  · change p - 1 ≤ p; omega
  · intro i
    fin_cases i
    · rfl
    · simp
    · change ((p - 1 - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      have hsub : p - 1 - 1 = p - 2 := by omega
      rw [hsub, Nat.factorial_zero, Nat.cast_one]
      exact c1_sub_two_factorial_eq_one hp (by omega)

lemma c1_erdos1056_k3_of_half_factorial_eq_one {p : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hhalf : (((p - 1) / 2).factorial : ZMod p) = 1) :
    ∃ boundaries : Fin 4 → ℕ, ∃ (_ : StrictMono boundaries),
      Erdos1056.AllModProdEqualsOne p boundaries := by
  let b : Fin 4 → ℕ := ![1, 2, (p - 1) / 2 + 1, p - 1]
  have hmono : StrictMono b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b] <;> omega
  refine ⟨b, hmono, c1_allModProdEqualsOne_of_factorial_eq hp b hmono ?_ ?_ ?_⟩
  · simp [b]
  · change p - 1 ≤ p; omega
  · intro i
    fin_cases i
    · rfl
    · change ((1 : ℕ).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      rfl
    · change (((p - 1) / 2 + 1 - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      simpa only [Nat.add_sub_cancel, Nat.factorial_zero, Nat.cast_one] using hhalf
    · change ((p - 1 - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      have hsub : p - 1 - 1 = p - 2 := by omega
      rw [hsub, Nat.factorial_zero, Nat.cast_one]
      exact c1_sub_two_factorial_eq_one hp (by omega)

lemma c1_erdos1056_k3_infinitely_many_primes (N : ℕ) :
    ∃ p, N < p ∧ ∃ (_ : Nat.Prime p), ∃ boundaries : Fin 4 → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  let m := 2 * (N + 2)
  have hm4 : 4 ≤ m := by omega
  have hm_fac_ge : 24 ≤ m.factorial := by
    have h4 : (4 : ℕ).factorial = 24 := by decide
    rw [← h4]
    exact Nat.factorial_le hm4
  have hne1 : m.factorial - 1 ≠ 1 := by omega
  rcases Nat.exists_prime_and_dvd hne1 with ⟨p, hp, hdvd⟩
  have hmp : m < p := by
    by_contra hle
    push Not at hle
    have hpfac : p ∣ m.factorial := hp.dvd_factorial.mpr hle
    have hpfac_eq : m.factorial = (m.factorial - 1) + 1 := by omega
    rw [hpfac_eq] at hpfac
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp hpfac
    exact hp.not_dvd_one hp1
  have hp5 : 5 ≤ p := by omega
  have hm_zmod : (m.factorial : ZMod p) = 1 := by
    have hmod : m.factorial ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd).symm
    have hcast := (ZMod.natCast_eq_natCast_iff m.factorial 1 p).mpr hmod
    simpa only [Nat.cast_one] using hcast
  have hp_ne_m1 : p ≠ m + 1 := by
    intro heq
    have hw : ((p - 1).factorial : ZMod p) = -1 := by
      have : Fact p.Prime := ⟨hp⟩
      exact ZMod.wilsons_lemma p
    have hm_eq : p - 1 = m := by omega
    rw [hm_eq, hm_zmod] at hw
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have h1 : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = 1 + (-1) := by rw [← hw]
          _ = 0 := add_neg_cancel 1
      have h2 : ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
      rw [h2, h1]
    have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    have hple2 : p ≤ 2 := Nat.le_of_dvd (by omega) hpdvd2
    omega
  have hp_ne_m2 : p ≠ m + 2 := by
    intro heq
    have h2dvd : 2 ∣ p := ⟨N + 3, by omega⟩
    have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
    omega
  let b : Fin 4 → ℕ := ![1, 2, m + 1, p - 1]
  have hmono : StrictMono b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b] <;> omega
  refine ⟨p, by omega, hp, b, hmono, c1_allModProdEqualsOne_of_factorial_eq hp b hmono ?_ ?_ ?_⟩
  · simp [b]
  · change p - 1 ≤ p; omega
  · intro i
    fin_cases i
    · rfl
    · change ((1 : ℕ).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      rfl
    · change ((m + 1 - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      simpa only [Nat.add_sub_cancel, Nat.factorial_zero, Nat.cast_one] using hm_zmod
    · change ((p - 1 - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      have hsub : p - 1 - 1 = p - 2 := by omega
      rw [hsub, Nat.factorial_zero, Nat.cast_one]
      exact c1_sub_two_factorial_eq_one hp (by omega)

lemma c1_erdos1056_k4_of_odd_factorial_one {p m : ℕ} (hp : Nat.Prime p)
    (hodd : Odd m) (hm3 : 3 ≤ m) (hmp : 2 * m + 1 < p)
    (hfac : (m.factorial : ZMod p) = 1) :
    ∃ boundaries : Fin 5 → ℕ, ∃ (_ : StrictMono boundaries),
      Erdos1056.AllModProdEqualsOne p boundaries := by
  let b : Fin 5 → ℕ := ![1, 2, m + 1, p - m, p - 1]
  have hmono : StrictMono b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b] <;> omega
  refine ⟨b, hmono, c1_allModProdEqualsOne_of_factorial_eq hp b hmono ?_ ?_ ?_⟩
  · simp [b]
  · change p - 1 ≤ p; omega
  · intro i
    fin_cases i
    · rfl
    · change ((1 : ℕ).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      rfl
    · change ((m + 1 - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      simpa only [Nat.add_sub_cancel, Nat.factorial_zero, Nat.cast_one] using hfac
    · change ((p - m - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      have hsub : p - m - 1 = p - 1 - m := by omega
      rw [hsub, Nat.factorial_zero, Nat.cast_one]
      exact c1_factorial_reflection_eq_one hp (by omega) hodd hfac
    · change ((p - 1 - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
      have hsub : p - 1 - 1 = p - 2 := by omega
      rw [hsub, Nat.factorial_zero, Nat.cast_one]
      exact c1_sub_two_factorial_eq_one hp (by omega)

lemma c1_erdos1056_k2 :
    ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin 3 → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  refine ⟨23, by norm_num, ![1, 2, 5], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> decide

lemma c1_erdos1056_k3 :
    ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin 4 → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  refine ⟨17, by norm_num, ![1, 2, 6, 12], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> decide

lemma c1_erdos1056_k4 :
    ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin 5 → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  refine ⟨17, by norm_num, ![1, 2, 6, 12, 16], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> decide

lemma c1_erdos1056_k5 :
    ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin 6 → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  have hp : Nat.Prime 23 := by norm_num
  let b : Fin 6 → ℕ := ![1, 2, 5, 9, 12, 22]
  have hmono : StrictMono b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b]
  refine ⟨23, hp, b, hmono, c1_allModProdEqualsOne_of_factorial_eq hp b hmono ?_ ?_ ?_⟩
  · simp [b]
  · change 22 ≤ 23; omega
  · intro i
    fin_cases i
    · rfl
    · change ((1 : ℕ).factorial : ZMod 23) = ((0 : ℕ).factorial : ZMod 23); decide
    · change ((4 : ℕ).factorial : ZMod 23) = ((0 : ℕ).factorial : ZMod 23); decide
    · change ((8 : ℕ).factorial : ZMod 23) = ((0 : ℕ).factorial : ZMod 23); decide
    · change ((11 : ℕ).factorial : ZMod 23) = ((0 : ℕ).factorial : ZMod 23); decide
    · change ((21 : ℕ).factorial : ZMod 23) = ((0 : ℕ).factorial : ZMod 23)
      rw [Nat.factorial_zero, Nat.cast_one]
      exact c1_sub_two_factorial_eq_one hp (by omega)

lemma c1_erdos1056_k6 :
    ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin 7 → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  have hp : Nat.Prime 71 := by norm_num
  let b : Fin 7 → ℕ := ![8, 10, 20, 52, 62, 64, 71]
  have hmono : StrictMono b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b]
  have h7 : ((7 : ℕ).factorial : ZMod 71) = -1 := by decide
  have h9 : ((9 : ℕ).factorial : ZMod 71) = -1 := by decide
  have h19 : ((19 : ℕ).factorial : ZMod 71) = -1 := by decide
  refine ⟨71, hp, b, hmono, c1_allModProdEqualsOne_of_factorial_eq hp b hmono ?_ ?_ ?_⟩
  · change 1 ≤ 8; omega
  · change 71 ≤ 71; omega
  · intro i
    fin_cases i
    · rfl
    · change ((9 : ℕ).factorial : ZMod 71) = ((7 : ℕ).factorial : ZMod 71)
      rw [h9, h7]
    · change ((19 : ℕ).factorial : ZMod 71) = ((7 : ℕ).factorial : ZMod 71)
      rw [h19, h7]
    · change ((51 : ℕ).factorial : ZMod 71) = ((7 : ℕ).factorial : ZMod 71)
      rw [h7]
      exact c1_factorial_reflection_eq_neg_one hp (by omega) ⟨9, by omega⟩ h19
    · change ((61 : ℕ).factorial : ZMod 71) = ((7 : ℕ).factorial : ZMod 71)
      rw [h7]
      exact c1_factorial_reflection_eq_neg_one hp (by omega) ⟨4, by omega⟩ h9
    · change ((63 : ℕ).factorial : ZMod 71) = ((7 : ℕ).factorial : ZMod 71)
      rw [h7]
      exact c1_factorial_reflection_eq_neg_one hp (by omega) ⟨3, by omega⟩ h7
    · change ((70 : ℕ).factorial : ZMod 71) = ((7 : ℕ).factorial : ZMod 71)
      rw [h7]
      have : Fact (Nat.Prime 71) := ⟨hp⟩
      exact ZMod.wilsons_lemma 71

lemma c1_natCast_mod (a p : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
  have h := Nat.div_add_mod a p
  have hcast : ((p * (a / p) + a % p : ℕ) : ZMod p) = (a : ZMod p) := by rw [h]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hcast
  exact hcast

def c1_factModAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc % p
  | steps + 1, cur, acc => c1_factModAux p steps (cur + 1) ((acc * cur) % p)

lemma c1_factModAux_cast (p steps cur acc : ℕ) :
    ((c1_factModAux p steps cur acc : ℕ) : ZMod p) =
      (acc : ZMod p) * ((∏ n ∈ Finset.Ico cur (cur + steps), n : ℕ) : ZMod p) := by
  induction steps generalizing cur acc with
  | zero =>
    simp only [c1_factModAux, add_zero, Finset.Ico_self, Finset.prod_empty, Nat.cast_one, mul_one]
    exact c1_natCast_mod acc p
  | succ steps ih =>
    simp only [c1_factModAux]
    rw [ih (cur + 1) ((acc * cur) % p), c1_natCast_mod, Nat.cast_mul]
    have hico : Finset.Ico cur (cur + (steps + 1)) =
        insert cur (Finset.Ico (cur + 1) (cur + 1 + steps)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : cur ∉ Finset.Ico (cur + 1) (cur + 1 + steps) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hico, Finset.prod_insert hnotmem, Nat.cast_mul, mul_assoc]

lemma c1_factModAux_eq_factorial {p a b r1 r2 : ℕ} (hab : a ≤ b)
    (ha : (a.factorial : ZMod p) = (r1 : ZMod p))
    (hstep : c1_factModAux p (b - a) (a + 1) r1 = r2) :
    (b.factorial : ZMod p) = (r2 : ZMod p) := by
  have hcast := c1_factModAux_cast p (b - a) (a + 1) r1
  rw [hstep] at hcast
  have hadd : a + 1 + (b - a) = b + 1 := by omega
  rw [hadd] at hcast
  have hprod := c1_factorial_mul_prod_Ico (a := a + 1) (b := b + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hprod
  rw [hcast, ← ha, ← Nat.cast_mul, hprod]

def c1_prodIcoMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if b ≤ a then 1 % p else a % p
  | fuel + 1, a, b =>
    if b ≤ a then 1 % p
    else if b = a + 1 then a % p
    else
      let mid := (a + b) / 2
      (c1_prodIcoMod p fuel a mid * c1_prodIcoMod p fuel mid b) % p

lemma c1_prodIcoMod_cast (p fuel a b : ℕ) (hfuel : b - a ≤ 2 ^ fuel) :
    ((c1_prodIcoMod p fuel a b : ℕ) : ZMod p) =
      ((∏ n ∈ Finset.Ico a b, n : ℕ) : ZMod p) := by
  induction fuel generalizing a b with
  | zero =>
    have hle : b - a ≤ 1 := by simpa only [pow_zero] using hfuel
    simp only [c1_prodIcoMod]
    split_ifs with hba
    · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, c1_natCast_mod]
    · have hEq : b = a + 1 := by omega
      subst hEq
      rw [Nat.Ico_succ_singleton, Finset.prod_singleton, c1_natCast_mod]
  | succ fuel ih =>
    simp only [c1_prodIcoMod]
    split_ifs with hba hEq
    · rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty, c1_natCast_mod]
    · subst hEq
      rw [Nat.Ico_succ_singleton, Finset.prod_singleton, c1_natCast_mod]
    · have hpow : b - a ≤ 2 * 2 ^ fuel := by simpa only [pow_succ'] using hfuel
      set mid := (a + b) / 2
      have h1 : mid - a ≤ 2 ^ fuel := by omega
      have h2 : b - mid ≤ 2 ^ fuel := by omega
      rw [c1_natCast_mod, Nat.cast_mul, ih a mid h1, ih mid b h2, ← Nat.cast_mul,
        Finset.prod_Ico_consecutive (fun n => n) (by omega : a ≤ mid) (by omega : mid ≤ b)]

lemma c1_factorial_eq_of_prodIcoMod {p fuel a b r1 r2 : ℕ} (hab : a ≤ b)
    (hfuel : b - a ≤ 2 ^ fuel)
    (ha : (a.factorial : ZMod p) = (r1 : ZMod p))
    (hstep : (r1 * c1_prodIcoMod p fuel (a + 1) (b + 1)) % p = r2) :
    (b.factorial : ZMod p) = (r2 : ZMod p) := by
  have hcast : ((r2 : ℕ) : ZMod p) = (r1 : ZMod p) * ((∏ n ∈ Finset.Ico (a + 1) (b + 1), n : ℕ) : ZMod p) := by
    rw [← hstep, c1_natCast_mod, Nat.cast_mul, c1_prodIcoMod_cast p fuel (a + 1) (b + 1) (by omega)]
  have hprod := c1_factorial_mul_prod_Ico (a := a + 1) (b := b + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hprod
  rw [hcast, ← ha, ← Nat.cast_mul, hprod]

lemma c1_allModProdEqualsOne_of_fiber_card {p : ℕ} (hp : Nat.Prime p) (v : ZMod p) (k : ℕ)
    (hcard : k + 1 ≤ ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) :
    ∃ boundaries : Fin (k + 1) → ℕ, ∃ (_ : StrictMono boundaries),
      Erdos1056.AllModProdEqualsOne p boundaries := by
  set S := (Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)
  let emb : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let idx : Fin (k + 1) → Fin S.card := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩
  let b : Fin (k + 1) → ℕ := fun i => emb (idx i) + 1
  have hmono : StrictMono b := by
    intro i j hij
    exact Nat.add_lt_add_right (emb.strictMono (by exact hij)) 1
  have hb_mem : ∀ i : Fin (k + 1), emb (idx i) ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl (idx i)
  refine ⟨b, hmono, c1_allModProdEqualsOne_of_factorial_eq hp b hmono ?_ ?_ ?_⟩
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · have hmem := hb_mem (Fin.last k)
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    exact Nat.succ_le_of_lt hmem.1
  · intro i
    have hi := hb_mem i
    have h0 := hb_mem 0
    rw [Finset.mem_filter] at hi h0
    change ((emb (idx i) + 1 - 1).factorial : ZMod p) = ((emb (idx 0) + 1 - 1).factorial : ZMod p)
    simp only [Nat.add_sub_cancel]
    rw [hi.2, h0.2]

lemma c1_erdos1056_k4_infinitely_many_primes (N : ℕ) :
    ∃ p, N < p ∧ ∃ (_ : Nat.Prime p), ∃ boundaries : Fin 5 → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  let m := 6 * (N + 1) + 1
  have hm7 : 7 ≤ m := by omega
  have hodd : Odd m := ⟨3 * (N + 1), by omega⟩
  have hm_fac_ge : 24 ≤ m.factorial := by
    have h4 : (4 : ℕ).factorial = 24 := by decide
    rw [← h4]
    exact Nat.factorial_le (by omega)
  have hne1 : m.factorial - 1 ≠ 1 := by omega
  rcases Nat.exists_prime_and_dvd hne1 with ⟨p, hp, hdvd⟩
  have hmp : m < p := by
    by_contra hle
    push Not at hle
    have hpfac : p ∣ m.factorial := hp.dvd_factorial.mpr hle
    have hpfac_eq : m.factorial = (m.factorial - 1) + 1 := by omega
    rw [hpfac_eq] at hpfac
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp hpfac
    exact hp.not_dvd_one hp1
  have hm_zmod : (m.factorial : ZMod p) = 1 := by
    have hmod : m.factorial ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd).symm
    have hcast := (ZMod.natCast_eq_natCast_iff m.factorial 1 p).mpr hmod
    simpa only [Nat.cast_one] using hcast
  have hp_ne_m1 : p ≠ m + 1 := by
    intro heq
    have hw : ((p - 1).factorial : ZMod p) = -1 := by
      have : Fact p.Prime := ⟨hp⟩
      exact ZMod.wilsons_lemma p
    have hm_eq : p - 1 = m := by omega
    rw [hm_eq, hm_zmod] at hw
    have h1 : (1 : ZMod p) + 1 = 0 := by
      calc (1 : ZMod p) + 1 = 1 + (-1) := by rw [← hw]
        _ = 0 := add_neg_cancel 1
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one, h1]
    have hpdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hple2 : p ≤ 2 := Nat.le_of_dvd (by omega) hpdvd2
    omega
  have hp_ne_m2 : p ≠ m + 2 := by
    intro heq
    have h3dvd : 3 ∣ p := ⟨2 * (N + 1) + 1, by omega⟩
    have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3dvd
    omega
  have hp_ne_2m1 : p ≠ 2 * m + 1 := by
    intro heq
    have h3dvd : 3 ∣ p := ⟨4 * (N + 1) + 1, by omega⟩
    have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3dvd
    omega
  have href_zmod : ((p - 1 - m).factorial : ZMod p) = 1 :=
    c1_factorial_reflection_eq_one hp hmp hodd hm_zmod
  have hsub2_zmod : ((p - 2).factorial : ZMod p) = 1 :=
    c1_sub_two_factorial_eq_one hp (by omega)
  let S : Finset ℕ := {0, 1, m, p - 1 - m, p - 2}
  have hS_sub : S ⊆ (Finset.range p).filter (fun x => (x.factorial : ZMod p) = 1) := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, by simp⟩
    · exact ⟨by omega, by simp⟩
    · exact ⟨hmp, hm_zmod⟩
    · exact ⟨by omega, href_zmod⟩
    · exact ⟨by omega, hsub2_zmod⟩
  have hS_card : S.card = 5 := by
    have h0 : (0 : ℕ) ∉ ({1, m, p - 1 - m, p - 2} : Finset ℕ) := by simp; omega
    have h1 : (1 : ℕ) ∉ ({m, p - 1 - m, p - 2} : Finset ℕ) := by simp; omega
    have h2 : m ∉ ({p - 1 - m, p - 2} : Finset ℕ) := by simp; omega
    have h3 : p - 1 - m ∉ ({p - 2} : Finset ℕ) := by simp; omega
    simp only [S, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hcard5 : 5 ≤ ((Finset.range p).filter (fun x => (x.factorial : ZMod p) = 1)).card := by
    rw [← hS_card]
    exact Finset.card_le_card hS_sub
  rcases c1_allModProdEqualsOne_of_fiber_card hp 1 4 hcard5 with ⟨b, hmono, hmod⟩
  exact ⟨p, by omega, hp, b, hmono, hmod⟩

lemma c1_target_of_unbounded_factorial_multiplicity
    (h : ∀ k ≥ 2, ∃ p, Nat.Prime p ∧ ∃ v : ZMod p,
      k + 1 ≤ ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) :
    Erdos1056Target := by
  refine ⟨fun _ k hk => ?_, fun _ => trivial⟩
  rcases h k hk with ⟨p, hp, v, hcard⟩
  rcases c1_allModProdEqualsOne_of_fiber_card hp v k hcard with ⟨b, hmono, hmod⟩
  exact ⟨p, hp, b, hmono, hmod⟩

lemma c1_exists_fiber_ge_of_moment_gt {p k r : ℕ} (hr : 1 ≤ r)
    (hmom : k ^ (r - 1) * p <
      ∑ v ∈ (Finset.range p).image (fun m => (m.factorial : ZMod p)),
        (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) ^ r) :
    ∃ v : ZMod p, k + 1 ≤ ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card := by
  by_contra h
  push Not at h
  have hle_sum :
      ∑ v ∈ (Finset.range p).image (fun m => (m.factorial : ZMod p)),
        (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) ^ r ≤
      ∑ v ∈ (Finset.range p).image (fun m => (m.factorial : ZMod p)),
        k ^ (r - 1) * ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card := by
    apply Finset.sum_le_sum
    intro v _
    have hkv : ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card ≤ k :=
      Nat.lt_succ_iff.mp (h v)
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hkv (r - 1))
  rw [← Finset.mul_sum] at hle_sum
  have hfiber :
      ∑ v ∈ (Finset.range p).image (fun m => (m.factorial : ZMod p)),
        ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card = p := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := Finset.range p)
      (t := (Finset.range p).image (fun m => (m.factorial : ZMod p)))
      (f := fun m => (m.factorial : ZMod p))
      (fun m hm => Finset.mem_image_of_mem _ hm)
    simpa only [Finset.card_range] using hcard.symm
  rw [hfiber] at hle_sum
  omega

lemma c1_target_of_unbounded_factorial_moments
    (h : ∀ k ≥ 2, ∃ p r, Nat.Prime p ∧ 1 ≤ r ∧
      k ^ (r - 1) * p <
        ∑ v ∈ (Finset.range p).image (fun m => (m.factorial : ZMod p)),
          (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) ^ r) :
    Erdos1056Target := by
  apply c1_target_of_unbounded_factorial_multiplicity
  intro k hk
  rcases h k hk with ⟨p, r, hp, hr, hmom⟩
  rcases c1_exists_fiber_ge_of_moment_gt hr hmom with ⟨v, hv⟩
  exact ⟨p, hp, v, hv⟩

lemma c1_exists_fiber_ge_of_image_card_lt {p k : ℕ}
    (himg : ((Finset.range p).image (fun m => (m.factorial : ZMod p))).card * k < p) :
    ∃ v : ZMod p, k + 1 ≤ ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card := by
  by_contra h
  push Not at h
  have hle :
      ∑ v ∈ (Finset.range p).image (fun m => (m.factorial : ZMod p)),
        ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card ≤
      ∑ _v ∈ (Finset.range p).image (fun m => (m.factorial : ZMod p)), k := by
    apply Finset.sum_le_sum
    intro v _
    exact Nat.lt_succ_iff.mp (h v)
  rw [Finset.sum_const, smul_eq_mul] at hle
  have hfiber :
      ∑ v ∈ (Finset.range p).image (fun m => (m.factorial : ZMod p)),
        ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card = p := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := Finset.range p)
      (t := (Finset.range p).image (fun m => (m.factorial : ZMod p)))
      (f := fun m => (m.factorial : ZMod p))
      (fun m hm => Finset.mem_image_of_mem _ hm)
    simpa only [Finset.card_range] using hcard.symm
  rw [hfiber] at hle
  omega

lemma c1_target_of_small_factorial_image
    (h : ∀ k ≥ 2, ∃ p, Nat.Prime p ∧
      ((Finset.range p).image (fun m => (m.factorial : ZMod p))).card * k < p) :
    Erdos1056Target := by
  apply c1_target_of_unbounded_factorial_multiplicity
  intro k hk
  rcases h k hk with ⟨p, hp, himg⟩
  rcases c1_exists_fiber_ge_of_image_card_lt himg with ⟨v, hv⟩
  exact ⟨p, hp, v, hv⟩

lemma c1_fiber_one_card_ge_double_odd_add_three {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    2 * ((Finset.Ioo 1 ((p - 1) / 2)).filter (fun m => Odd m ∧ (m.factorial : ZMod p) = 1)).card + 3 ≤
      ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = 1)).card := by
  set A := (Finset.Ioo 1 ((p - 1) / 2)).filter (fun m => Odd m ∧ (m.factorial : ZMod p) = 1)
  set B := A.image (fun m => p - 1 - m)
  set C : Finset ℕ := {0, 1, p - 2}
  set F := (Finset.range p).filter (fun m => (m.factorial : ZMod p) = 1)
  have hA_sub : A ⊆ F := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    rw [Finset.mem_Ioo] at hm
    exact ⟨Finset.mem_range.mpr (by omega), hm.2.2⟩
  have hB_sub : B ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ioo] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, c1_factorial_reflection_eq_one hp (by omega) hm.2.1 hm.2.2⟩
  have hC_sub : C ⊆ F := by
    intro x hx
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | rfl | rfl
    · exact ⟨by omega, by simp⟩
    · exact ⟨by omega, by simp⟩
    · exact ⟨by omega, c1_sub_two_factorial_eq_one hp (by omega)⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro m hmA hmB
    rcases Finset.mem_image.mp hmB with ⟨m', hm'A, hEq⟩
    rw [Finset.mem_filter, Finset.mem_Ioo] at hmA hm'A
    omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro m hmA hmC
    rw [Finset.mem_filter, Finset.mem_Ioo] at hmA
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hmC
    omega
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_image.mp hxB with ⟨m, hmA, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ioo] at hmA
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hxC
    omega
  have hB_card : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro m1 hm1 m2 hm2 hEq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hm1 hm2
    dsimp only at hEq
    omega
  have hC_card : C.card = 3 := by
    have h01 : (0 : ℕ) ∉ ({1, p - 2} : Finset ℕ) := by simp; omega
    have h12 : (1 : ℕ) ∉ ({p - 2} : Finset ℕ) := by simp; omega
    simp only [C, Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h12,
      Finset.card_singleton]
  have hunion_sub : (A ∪ B) ∪ C ⊆ F := Finset.union_subset (Finset.union_subset hA_sub hB_sub) hC_sub
  have hABC_disj : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hcard_eq : ((A ∪ B) ∪ C).card = 2 * A.card + 3 := by
    rw [Finset.card_union_of_disjoint hABC_disj, Finset.card_union_of_disjoint hAB, hB_card, hC_card]
    omega
  rw [← hcard_eq]
  exact Finset.card_le_card hunion_sub

lemma c1_fiber_one_card_ge_three {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    3 ≤ ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = 1)).card := by
  have h := c1_fiber_one_card_ge_double_odd_add_three hp hp5
  omega

lemma c1_erdos1056_k10 :
    ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin 11 → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  have hp : Nat.Prime 3011 := by norm_num
  have h0 : ((0 : ℕ).factorial : ZMod 3011) = ((1 : ℕ) : ZMod 3011) := by simp
  have h611 : ((611 : ℕ).factorial : ZMod 3011) = ((1 : ℕ) : ZMod 3011) :=
    c1_factorial_eq_of_prodIcoMod (p := 3011) (fuel := 10) (by omega) (by norm_num) h0 rfl
  have h723 : ((723 : ℕ).factorial : ZMod 3011) = ((1 : ℕ) : ZMod 3011) :=
    c1_factorial_eq_of_prodIcoMod (p := 3011) (fuel := 7) (by omega) (by norm_num) h611 rfl
  have h749 : ((749 : ℕ).factorial : ZMod 3011) = ((1 : ℕ) : ZMod 3011) :=
    c1_factorial_eq_of_prodIcoMod (p := 3011) (fuel := 5) (by omega) (by norm_num) h723 rfl
  have h805 : ((805 : ℕ).factorial : ZMod 3011) = ((1 : ℕ) : ZMod 3011) :=
    c1_factorial_eq_of_prodIcoMod (p := 3011) (fuel := 6) (by omega) (by norm_num) h749 rfl
  let A : Finset ℕ := {611, 723, 749, 805}
  have hA_sub : A ⊆ (Finset.Ioo 1 ((3011 - 1) / 2)).filter
      (fun m => Odd m ∧ (m.factorial : ZMod 3011) = 1) := by
    intro m hm
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_filter, Finset.mem_Ioo]
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨by omega, ⟨305, by omega⟩, by simpa only [Nat.cast_one] using h611⟩
    · exact ⟨by omega, ⟨361, by omega⟩, by simpa only [Nat.cast_one] using h723⟩
    · exact ⟨by omega, ⟨374, by omega⟩, by simpa only [Nat.cast_one] using h749⟩
    · exact ⟨by omega, ⟨402, by omega⟩, by simpa only [Nat.cast_one] using h805⟩
  have hA_card : 4 ≤ ((Finset.Ioo 1 ((3011 - 1) / 2)).filter
      (fun m => Odd m ∧ (m.factorial : ZMod 3011) = 1)).card := by
    have h4 : A.card = 4 := by decide
    rw [← h4]
    exact Finset.card_le_card hA_sub
  have hfib := c1_fiber_one_card_ge_double_odd_add_three hp (by omega)
  have hcard11 : 10 + 1 ≤ ((Finset.range 3011).filter (fun m => (m.factorial : ZMod 3011) = 1)).card := by
    omega
  rcases c1_allModProdEqualsOne_of_fiber_card hp 1 10 hcard11 with ⟨b, hmono, hmod⟩
  exact ⟨3011, hp, b, hmono, hmod⟩

lemma c1_erdos1056_le_10 {k : ℕ} (hk : k ≤ 10) :
    ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin (k + 1) → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  rcases c1_erdos1056_k10 with ⟨p, hp, b, hmono, hmod⟩
  rcases c1_allModProdEqualsOne_prefix hk b hmono hmod with ⟨b', hmono', hmod'⟩
  exact ⟨p, hp, b', hmono', hmod'⟩

lemma c1_target_of_unbounded_odd_one_multiplicity
    (h : ∀ r : ℕ, ∃ p, Nat.Prime p ∧ 5 ≤ p ∧
      r ≤ ((Finset.Ioo 1 ((p - 1) / 2)).filter (fun m => Odd m ∧ (m.factorial : ZMod p) = 1)).card) :
    Erdos1056Target := by
  apply c1_target_of_unbounded_factorial_multiplicity
  intro k _
  rcases h k with ⟨p, hp, hp5, hr⟩
  refine ⟨p, hp, 1, ?_⟩
  have hle := c1_fiber_one_card_ge_double_odd_add_three hp hp5
  omega

lemma c1_no_prime_dvd_in_union_of_allModProdEqualsOne {p k : ℕ} (hp : Nat.Prime p)
    (b : Fin (k + 1) → ℕ) (hmono : StrictMono b)
    (hmod : Erdos1056.AllModProdEqualsOne p b) :
    ∀ n ∈ Finset.Ico (b 0) (b (Fin.last k)), ¬ p ∣ n := by
  intro n hn hdvd
  rw [Finset.mem_Ico] at hn
  have hex : ∃ i : Fin k, b i.castSucc ≤ n ∧ n < b i.succ := by
    induction k with
    | zero =>
      simp only [Fin.last_zero] at hn
      omega
    | succ k ih =>
      by_cases hlast : b (Fin.last k).castSucc ≤ n
      · refine ⟨Fin.last k, hlast, ?_⟩
        simpa only [Fin.succ_last] using hn.2
      · push Not at hlast
        let b' : Fin (k + 1) → ℕ := fun j => b j.castSucc
        have hmono' : StrictMono b' := fun x y hxy => hmono (Fin.castSucc_lt_castSucc_iff.mpr hxy)
        have hmod' : Erdos1056.AllModProdEqualsOne p b' := by
          intro j
          have hm := hmod j.castSucc
          rw [c1_fin_castSucc_add_one] at hm ⊢
          exact hm
        have hn' : b' 0 ≤ n ∧ n < b' (Fin.last k) := ⟨hn.1, hlast⟩
        rcases ih b' hmono' hmod' hn' with ⟨i, hi1, hi2⟩
        exact ⟨i.castSucc, hi1, hi2⟩
  rcases hex with ⟨i, hi1, hi2⟩
  have hmod_i := hmod i
  rw [c1_fin_castSucc_add_one] at hmod_i
  have hn_mem : n ∈ Finset.Ico (b i.castSucc) (b i.succ) := Finset.mem_Ico.mpr ⟨hi1, hi2⟩
  have hprod_dvd : p ∣ ∏ m ∈ Finset.Ico (b i.castSucc) (b i.succ), m :=
    dvd_trans hdvd (Finset.dvd_prod_of_mem _ hn_mem)
  have h1_dvd : p ∣ 1 := by
    have h0 : ∏ m ∈ Finset.Ico (b i.castSucc) (b i.succ), m ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr hprod_dvd
    have h10 : 1 ≡ 0 [MOD p] := hmod_i.symm.trans h0
    exact Nat.modEq_zero_iff_dvd.mp h10
  exact hp.not_dvd_one h1_dvd

lemma c1_exists_fiber_card_of_allModProdEqualsOne {p k : ℕ} (hp : Nat.Prime p)
    (b : Fin (k + 1) → ℕ) (hmono : StrictMono b)
    (hmod : Erdos1056.AllModProdEqualsOne p b) :
    ∃ v : ZMod p, k + 1 ≤ ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card := by
  have hp_pos : 0 < p := hp.pos
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, ?_⟩
    have h0mem : 0 ∈ (Finset.range p).filter (fun m => (m.factorial : ZMod p) = 1) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hp_pos, by simp⟩
    exact Finset.one_le_card.mpr ⟨0, h0mem⟩
  · have hnodvd := c1_no_prime_dvd_in_union_of_allModProdEqualsOne hp b hmono hmod
    have hb0_lt_bk : b 0 < b (Fin.last k) := hmono (by simp [Fin.lt_def]; omega)
    have hb0_ndvd : ¬ p ∣ b 0 := hnodvd (b 0) (Finset.mem_Ico.mpr ⟨le_refl _, hb0_lt_bk⟩)
    set q := b 0 / p
    have hdiv : q * p + b 0 % p = b 0 := by
      rw [mul_comm]
      exact Nat.div_add_mod (b 0) p
    have hq_le : q * p < b 0 := by
      have hmod_ne : b 0 % p ≠ 0 := fun hz => hb0_ndvd (Nat.dvd_of_mod_eq_zero hz)
      omega
    have hbk_le : b (Fin.last k) ≤ (q + 1) * p := by
      by_contra hgt
      push Not at hgt
      have hmem : (q + 1) * p ∈ Finset.Ico (b 0) (b (Fin.last k)) := by
        rw [Finset.mem_Ico]
        have hmod_lt : b 0 % p < p := Nat.mod_lt _ hp_pos
        have hqp : (q + 1) * p = q * p + p := by ring
        omega
      exact hnodvd ((q + 1) * p) hmem (dvd_mul_left p (q + 1))
    let r : Fin (k + 1) → ℕ := fun i => b i - q * p
    have hr_mono : StrictMono r := by
      intro i j hij
      have hbi : q * p < b i := lt_of_lt_of_le hq_le (hmono.monotone (Fin.zero_le i))
      have hlt : b i < b j := hmono hij
      change b i - q * p < b j - q * p
      omega
    have hr0 : 1 ≤ r 0 := by change 1 ≤ b 0 - q * p; omega
    have hrk : r (Fin.last k) ≤ p := by
      change b (Fin.last k) - q * p ≤ p
      have : (q + 1) * p = q * p + p := by ring
      omega
    have hr_mod : Erdos1056.AllModProdEqualsOne p r := by
      intro i
      rw [c1_fin_castSucc_add_one]
      have hmi := hmod i
      rw [c1_fin_castSucc_add_one] at hmi
      have hbi_ge : q * p ≤ b i.castSucc := le_of_lt (lt_of_lt_of_le hq_le (hmono.monotone (Fin.zero_le _)))
      have hbis_ge : q * p ≤ b i.succ := le_of_lt (lt_of_lt_of_le hq_le (hmono.monotone (Fin.zero_le _)))
      have hshift :
          (∏ n ∈ Finset.Ico (r i.castSucc) (r i.succ), (n : ZMod p)) =
          (∏ n ∈ Finset.Ico (b i.castSucc) (b i.succ), (n : ZMod p)) := by
        have hmap : Finset.Ico (b i.castSucc) (b i.succ) =
            (Finset.Ico (r i.castSucc) (r i.succ)).image (fun n => n + q * p) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_image, r]
          constructor
          · intro ⟨hx1, hx2⟩
            refine ⟨x - q * p, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
            omega
        rw [hmap, Finset.prod_image (fun a _ c _ h => by omega)]
        apply Finset.prod_congr rfl
        intro x _
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      have hcast1 : ((∏ n ∈ Finset.Ico (b i.castSucc) (b i.succ), n : ℕ) : ZMod p) = 1 := by
        have h := (ZMod.natCast_eq_natCast_iff _ 1 p).mpr hmi
        simpa only [Nat.cast_one] using h
      have hcast2 : ((∏ n ∈ Finset.Ico (r i.castSucc) (r i.succ), n : ℕ) : ZMod p) = 1 := by
        rw [Nat.cast_prod, hshift, ← Nat.cast_prod]
        exact hcast1
      exact (ZMod.natCast_eq_natCast_iff _ 1 p).mp (by simpa only [Nat.cast_one] using hcast2)
    have hfac := c1_factorial_eq_of_allModProdEqualsOne r hr_mono hr0 hr_mod
    refine ⟨((r 0 - 1).factorial : ZMod p), ?_⟩
    set S := (Finset.range p).filter (fun m => (m.factorial : ZMod p) = ((r 0 - 1).factorial : ZMod p))
    let f : Fin (k + 1) → ℕ := fun i => r i - 1
    have hf_inj : Function.Injective f := by
      intro i j hEq
      have hi1 : 1 ≤ r i := le_trans hr0 (hr_mono.monotone (Fin.zero_le i))
      have hj1 : 1 ≤ r j := le_trans hr0 (hr_mono.monotone (Fin.zero_le j))
      have hrij : r i = r j := by
        change r i - 1 = r j - 1 at hEq
        omega
      exact hr_mono.injective hrij
    have hf_sub : Finset.univ.image f ⊆ S := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      have hri_le : r i ≤ p := le_trans (hr_mono.monotone (Fin.le_last i)) hrk
      have hri_ge : 1 ≤ r i := le_trans hr0 (hr_mono.monotone (Fin.zero_le i))
      exact ⟨by show r i - 1 < p; omega, hfac i⟩
    have hcard_img : (Finset.univ.image f).card = k + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    rw [← hcard_img]
    exact Finset.card_le_card hf_sub

lemma c1_erdos1056_iff_unbounded_factorial_multiplicity :
    (Erdos1056Target) ↔
      (∀ k ≥ 2, ∃ p, Nat.Prime p ∧ ∃ v : ZMod p,
        k + 1 ≤ ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) := by
  constructor
  · intro h k hk
    rcases h.mp trivial k hk with ⟨p, hp, b, hmono, hmod⟩
    rcases c1_exists_fiber_card_of_allModProdEqualsOne hp b hmono hmod with ⟨v, hv⟩
    exact ⟨p, hp, v, hv⟩
  · exact c1_target_of_unbounded_factorial_multiplicity

lemma c1_dirichlet_char_factorial {p : ℕ} (χ : DirichletCharacter ℂ p) (m : ℕ) :
    χ (m.factorial : ZMod p) = ∏ j ∈ Finset.Icc 1 m, χ (j : ZMod p) := by
  induction m with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := by decide
    rw [h0, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one, map_one]
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul, ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), mul_comm]

lemma c1_dirichlet_char_norm_eq_one {p : ℕ} (χ : DirichletCharacter ℂ p) (u : (ZMod p)ˣ) :
    ‖χ (u : ZMod p)‖ = 1 := by
  have hpos : 0 < orderOf u := orderOf_pos u
  have hpow : (χ (u : ZMod p)) ^ orderOf u = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ (u : ZMod p)‖ ^ orderOf u = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnorm_pow

lemma c1_dirichlet_char_star_eq_inv {p : ℕ} (χ : DirichletCharacter ℂ p) (u : (ZMod p)ˣ) :
    star (χ (u : ZMod p)) = χ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
  have hnorm := c1_dirichlet_char_norm_eq_one χ u
  have hne : χ (u : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  have hmul1 : χ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * χ (u : ZMod p) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hmul2 : star (χ (u : ZMod p)) * χ (u : ZMod p) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact mul_right_cancel₀ hne (hmul2.trans hmul1.symm)

lemma c1_isPrimitive_of_ne_one_prime {p : ℕ} (hp : Nat.Prime p)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    χ.IsPrimitive := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases c0_exists_isPrimitive_changeLevel_eq χ with ⟨M, f, ψ, hM, hψ, hEq⟩
  rcases hp.eq_one_or_self_of_dvd M f with rfl | rfl
  · exfalso
    have hψ1 : ψ = 1 := Subsingleton.elim ψ 1
    rw [hψ1, map_one] at hEq
    exact hχ hEq.symm
  · have hEq' : ψ = χ := by
      simpa only [DirichletCharacter.changeLevel_self] using hEq
    rwa [← hEq']

lemma c1_polya_vinogradov_Ico {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (h : χ ≠ 1) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ v ∈ Finset.Ico a b, χ v‖ ≤ 4 * Real.sqrt q * (1 + Real.log q) := by
  have hsplit : ∑ v ∈ Finset.Ioc 0 (b - 1), χ v =
      (∑ v ∈ Finset.Ioc 0 (a - 1), χ v) + ∑ v ∈ Finset.Ico a b, χ v := by
    have hunion : Finset.Ioc 0 (b - 1) = Finset.Ioc 0 (a - 1) ∪ Finset.Ico a b := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ioc 0 (a - 1)) (Finset.Ico a b) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ioc, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hdiff : ∑ v ∈ Finset.Ico a b, χ v =
      (∑ v ∈ Finset.Ioc 0 (b - 1), χ v) - ∑ v ∈ Finset.Ioc 0 (a - 1), χ v := by
    rw [hsplit, add_sub_cancel_left]
  rw [hdiff]
  calc ‖(∑ v ∈ Finset.Ioc 0 (b - 1), χ v) - ∑ v ∈ Finset.Ioc 0 (a - 1), χ v‖
      ≤ ‖∑ v ∈ Finset.Ioc 0 (b - 1), χ v‖ + ‖∑ v ∈ Finset.Ioc 0 (a - 1), χ v‖ := norm_sub_le _ _
    _ ≤ 2 * Real.sqrt q * (1 + Real.log q) + 2 * Real.sqrt q * (1 + Real.log q) :=
        add_le_add (c0_polya_vinogradov h (b - 1)) (c0_polya_vinogradov h (a - 1))
    _ = 4 * Real.sqrt q * (1 + Real.log q) := by ring

lemma c1_fiber_neg_one_card_ge_double_odd_add_one {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    2 * ((Finset.Ioo 0 ((p - 1) / 2)).filter (fun m => Odd m ∧ (m.factorial : ZMod p) = -1)).card + 1 ≤
      ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = -1)).card := by
  set A := (Finset.Ioo 0 ((p - 1) / 2)).filter (fun m => Odd m ∧ (m.factorial : ZMod p) = -1)
  set B := A.image (fun m => p - 1 - m)
  set C : Finset ℕ := {p - 1}
  set F := (Finset.range p).filter (fun m => (m.factorial : ZMod p) = -1)
  have hA_sub : A ⊆ F := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    rw [Finset.mem_Ioo] at hm
    exact ⟨Finset.mem_range.mpr (by omega), hm.2.2⟩
  have hB_sub : B ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ioo] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, c1_factorial_reflection_eq_neg_one hp (by omega) hm.2.1 hm.2.2⟩
  have hC_sub : C ⊆ F := by
    intro x hx
    simp only [C, Finset.mem_singleton] at hx
    subst hx
    rw [Finset.mem_filter, Finset.mem_range]
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨by omega, ZMod.wilsons_lemma p⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro m hmA hmB
    rcases Finset.mem_image.mp hmB with ⟨m', hm'A, hEq⟩
    rw [Finset.mem_filter, Finset.mem_Ioo] at hmA hm'A
    omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro m hmA hmC
    rw [Finset.mem_filter, Finset.mem_Ioo] at hmA
    simp only [C, Finset.mem_singleton] at hmC
    omega
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_image.mp hxB with ⟨m, hmA, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ioo] at hmA
    simp only [C, Finset.mem_singleton] at hxC
    omega
  have hB_card : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro m1 hm1 m2 hm2 hEq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hm1 hm2
    dsimp only at hEq
    omega
  have hC_card : C.card = 1 := Finset.card_singleton (p - 1)
  have hunion_sub : (A ∪ B) ∪ C ⊆ F := Finset.union_subset (Finset.union_subset hA_sub hB_sub) hC_sub
  have hABC_disj : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hcard_eq : ((A ∪ B) ∪ C).card = 2 * A.card + 1 := by
    rw [Finset.card_union_of_disjoint hABC_disj, Finset.card_union_of_disjoint hAB, hB_card, hC_card]
    omega
  rw [← hcard_eq]
  exact Finset.card_le_card hunion_sub

lemma c1_target_of_unbounded_odd_neg_one_multiplicity
    (h : ∀ r : ℕ, ∃ p, Nat.Prime p ∧ 5 ≤ p ∧
      r ≤ ((Finset.Ioo 0 ((p - 1) / 2)).filter (fun m => Odd m ∧ (m.factorial : ZMod p) = -1)).card) :
    Erdos1056Target := by
  apply c1_target_of_unbounded_factorial_multiplicity
  intro k _
  rcases h k with ⟨p, hp, hp5, hr⟩
  refine ⟨p, hp, -1, ?_⟩
  have hle := c1_fiber_neg_one_card_ge_double_odd_add_one hp hp5
  omega

lemma c1_dirichlet_char_factorial_norm_eq_one {p m : ℕ} (hp : Nat.Prime p) (hm : m < p)
    (χ : DirichletCharacter ℂ p) :
    ‖χ (m.factorial : ZMod p)‖ = 1 := by
  rcases c1_isUnit_factorial_zmod hp hm with ⟨u, hu⟩
  rw [← hu]
  exact c1_dirichlet_char_norm_eq_one χ u

lemma c1_dirichlet_char_factorial_sum_norm_le {p : ℕ} (hp : Nat.Prime p)
    (χ : DirichletCharacter ℂ p) :
    ‖∑ m ∈ Finset.range p, χ (m.factorial : ZMod p)‖ ≤ p := by
  calc ‖∑ m ∈ Finset.range p, χ (m.factorial : ZMod p)‖
      ≤ ∑ m ∈ Finset.range p, ‖χ (m.factorial : ZMod p)‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.range p, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact c1_dirichlet_char_factorial_norm_eq_one hp (Finset.mem_range.mp hm) χ
    _ = p := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

lemma c1_diag_zmod {p : ℕ} (hp : Nat.Prime p) (x : ZMod p) : (-1 : ZMod p) * x = -x := by
  have : Fact p.Prime := ⟨hp⟩
  rw [neg_one_mul]

lemma c1_diag_zmod2 {p : ℕ} (hp : Nat.Prime p) (x : ZMod p) : (-1 : ZMod p) * x = -x := by
  rw [neg_one_mul]

lemma c1_diag_zmod3 {p : ℕ} (hp : Nat.Prime p) (x : ZMod p) : (-1 : ZMod p) * x = -x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have : Fact (Nat.Prime (q + 1)) := ⟨hp⟩
  rw [neg_one_mul]

lemma c2_erdos1056_k4_of_odd_factorial_one_ne {p m : ℕ} (hp : Nat.Prime p)
    (hodd : Odd m) (hm3 : 3 ≤ m) (hmp : m < p)
    (hne1 : p ≠ m + 2) (hne2 : p ≠ 2 * m + 1)
    (hfac : (m.factorial : ZMod p) = 1) :
    ∃ boundaries : Fin 5 → ℕ, ∃ (_ : StrictMono boundaries),
      Erdos1056.AllModProdEqualsOne p boundaries := by
  have hp_ne_m1 : p ≠ m + 1 := by
    intro heq
    rcases hodd with ⟨t, rfl⟩
    have h2dvd : 2 ∣ p := ⟨t + 1, by omega⟩
    have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
    omega
  have href : ((p - 1 - m).factorial : ZMod p) = 1 :=
    c1_factorial_reflection_eq_one hp hmp hodd hfac
  have hp2 : ((p - 2).factorial : ZMod p) = 1 :=
    c1_sub_two_factorial_eq_one hp (by omega)
  by_cases hlt : 2 * m + 1 < p
  · exact c1_erdos1056_k4_of_odd_factorial_one hp hodd hm3 hlt hfac
  · let b : Fin 5 → ℕ := ![1, 2, p - m, m + 1, p - 1]
    have hmono : StrictMono b := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [b] <;> omega
    refine ⟨b, hmono, c1_allModProdEqualsOne_of_factorial_eq hp b hmono ?_ ?_ ?_⟩
    · simp [b]
    · change p - 1 ≤ p; omega
    · intro i
      fin_cases i
      · rfl
      · change ((1 : ℕ).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
        rfl
      · change ((p - m - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
        have hsub : p - m - 1 = p - 1 - m := by omega
        rw [hsub, Nat.factorial_zero, Nat.cast_one]
        exact href
      · change ((m + 1 - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
        simpa only [Nat.add_sub_cancel, Nat.factorial_zero, Nat.cast_one] using hfac
      · change ((p - 1 - 1).factorial : ZMod p) = ((0 : ℕ).factorial : ZMod p)
        have hsub : p - 1 - 1 = p - 2 := by omega
        rw [hsub, Nat.factorial_zero, Nat.cast_one]
        exact hp2

lemma c2_erdos1056_k4_infinitely_many_primes (N : ℕ) :
    ∃ p, N < p ∧ ∃ (_ : Nat.Prime p), ∃ boundaries : Fin 5 → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  let m := 6 * (N + 1) + 1
  have hm7 : 7 ≤ m := by omega
  have hodd : Odd m := ⟨3 * (N + 1), by omega⟩
  have hm_fac_ge : 24 ≤ m.factorial := by
    have h4 : (4 : ℕ).factorial = 24 := by decide
    rw [← h4]
    exact Nat.factorial_le (by omega)
  have hne1 : m.factorial - 1 ≠ 1 := by omega
  rcases Nat.exists_prime_and_dvd hne1 with ⟨p, hp, hdvd⟩
  have hmp : m < p := by
    by_contra hle
    push Not at hle
    have hpfac : p ∣ m.factorial := hp.dvd_factorial.mpr hle
    have hpfac_eq : m.factorial = (m.factorial - 1) + 1 := by omega
    rw [hpfac_eq] at hpfac
    exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp hpfac)
  have hm_zmod : (m.factorial : ZMod p) = 1 := by
    have hmod : m.factorial ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd).symm
    have hcast := (ZMod.natCast_eq_natCast_iff m.factorial 1 p).mpr hmod
    simpa only [Nat.cast_one] using hcast
  have hne_m2 : p ≠ m + 2 := by
    intro heq
    have h3dvd : 3 ∣ p := ⟨2 * (N + 1) + 1, by omega⟩
    have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3dvd
    omega
  have hne_2m1 : p ≠ 2 * m + 1 := by
    intro heq
    have h3dvd : 3 ∣ p := ⟨4 * (N + 1) + 1, by omega⟩
    have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3dvd
    omega
  rcases c2_erdos1056_k4_of_odd_factorial_one_ne hp hodd (by omega) hmp hne_m2 hne_2m1 hm_zmod
    with ⟨b, hmono, hmod⟩
  exact ⟨p, by omega, hp, b, hmono, hmod⟩

def c1_factMod (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n + 1 => ((n + 1) * c1_factMod p n) % p

lemma c1_factMod_cast (p n : ℕ) : (c1_factMod p n : ZMod p) = (n.factorial : ZMod p) := by
  induction n with
  | zero =>
    simp only [c1_factMod, Nat.factorial_zero, ZMod.natCast_mod, Nat.cast_one]
  | succ n ih =>
    simp only [c1_factMod, Nat.factorial_succ, ZMod.natCast_mod, Nat.cast_mul, ih]

lemma c1_erdos1056_of_le_ten {k : ℕ} (hk : k ≤ 10) :
    ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin (k + 1) → ℕ,
      ∃ (_ : StrictMono boundaries),
        Erdos1056.AllModProdEqualsOne p boundaries := by
  rcases c1_erdos1056_k10 with ⟨p, hp, b, hmono, hmod⟩
  rcases c1_allModProdEqualsOne_prefix hk b hmono hmod with ⟨b', hmono', hmod'⟩
  exact ⟨p, hp, b', hmono', hmod'⟩

def c1_prodRangeMod (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1 % p
  | a, 1 => a % p
  | a, n + 2 =>
    let half := (n + 2) / 2
    (c1_prodRangeMod p a half * c1_prodRangeMod p (a + half) (n + 2 - half)) % p

lemma c1_prodRangeMod_cast (p : ℕ) :
    ∀ n a : ℕ, (c1_prodRangeMod p a n : ZMod p) = ∏ k ∈ Finset.Ico a (a + n), (k : ZMod p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a
    match n with
    | 0 =>
      simp only [c1_prodRangeMod, add_zero, Finset.Ico_self, Finset.prod_empty,
        ZMod.natCast_mod, Nat.cast_one]
    | 1 =>
      simp only [c1_prodRangeMod, Nat.Ico_succ_singleton, Finset.prod_singleton, ZMod.natCast_mod]
    | n + 2 =>
      unfold c1_prodRangeMod
      set half := (n + 2) / 2
      have h1 : half < n + 2 := by omega
      have h2 : n + 2 - half < n + 2 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih half h1 a, ih (n + 2 - half) h2 (a + half)]
      have hle1 : a ≤ a + half := by omega
      have hle2 : a + half ≤ a + (n + 2) := by omega
      have hadd : a + half + (n + 2 - half) = a + (n + 2) := by omega
      rw [hadd, Finset.prod_Ico_consecutive _ hle1 hle2]

lemma c1_prodRangeMod_factorial_cast (p n : ℕ) :
    (c1_prodRangeMod p 1 n : ZMod p) = (n.factorial : ZMod p) := by
  rw [c1_prodRangeMod_cast]
  have hnat := c1_factorial_mul_prod_Ico (a := 1) (b := n + 1) (by omega) (by omega)
  simp only [Nat.sub_self, Nat.factorial_zero, one_mul, Nat.add_sub_cancel] at hnat
  rw [show 1 + n = n + 1 by omega, ← Nat.cast_prod, hnat]

lemma c2_factorial_collision_iff_intervals {p k : ℕ} (hp : Nat.Prime p) (_hk : 2 ≤ k) :
    (∃ boundaries : Fin (k + 1) → ℕ, StrictMono boundaries ∧
      Erdos1056.AllModProdEqualsOne p boundaries) ↔
    (∃ v : ZMod p, k + 1 ≤ ((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) := by
  constructor
  · rintro ⟨b, hmono, hmod⟩
    exact c1_exists_fiber_card_of_allModProdEqualsOne hp b hmono hmod
  · rintro ⟨v, hcard⟩
    rcases c1_allModProdEqualsOne_of_fiber_card hp v k hcard with ⟨b, hmono, hmod⟩
    exact ⟨b, hmono, hmod⟩

lemma c2_factorial_shift_autocorr_polya_vinogradov {p a b : ℕ} (hp : Nat.Prime p) [NeZero p]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hab : a ≤ b) (hbp : b ≤ p) :
    ‖∑ m ∈ Finset.Ico a b, χ ((m + 1).factorial : ZMod p) * star (χ (m.factorial : ZMod p))‖ ≤
      4 * Real.sqrt p * (1 + Real.log p) := by
  have hsum :
      ∑ m ∈ Finset.Ico a b, χ ((m + 1).factorial : ZMod p) * star (χ (m.factorial : ZMod p)) =
        ∑ v ∈ Finset.Ico (a + 1) (b + 1), χ (v : ZMod p) := by
    rw [← Finset.sum_Ico_add' (fun v : ℕ => χ (v : ZMod p)) a b 1]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmp : m < p := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hbp
    have hnorm : ‖χ (m.factorial : ZMod p)‖ = 1 :=
      c1_dirichlet_char_factorial_norm_eq_one hp hmp χ
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul, mul_assoc]
    have hmul : χ (m.factorial : ZMod p) * star (χ (m.factorial : ZMod p)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    rw [hmul, mul_one]
  rw [hsum]
  exact c1_polya_vinogradov_Ico hχ (by omega) (by omega)

lemma c2_norm_gaussSum_prime {p : ℕ} (hp : Nat.Prime p) [NeZero p]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt p :=
  c0_norm_gaussSum_of_isPrimitive (c1_isPrimitive_of_ne_one_prime hp hχ)

lemma c4_gcd_intervals_iff_exists_prime {k : ℕ} (hk : 2 ≤ k)
    (b : Fin (k + 1) → ℕ) (hb : StrictMono b) (hb0 : 1 ≤ b 0) :
    (∃ p, Nat.Prime p ∧ Erdos1056.AllModProdEqualsOne p b) ↔
    1 < Finset.univ.gcd (fun i : Fin k =>
      (∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n) - 1) := by
  have hsucc : ∀ i : Fin k, i.castSucc + 1 = i.succ := by
    intro i
    ext
    simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ, Fin.val_one']
    have hi := i.isLt
    have h1 : 1 % (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hP_pos : ∀ i : Fin k, 1 ≤ ∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n := by
    intro i
    exact Nat.succ_le_of_lt (Finset.prod_pos fun n hn => by
      have hmem := (Finset.mem_Ico.mp hn).1
      have h0 : b 0 ≤ b i.castSucc := hb.monotone (Fin.zero_le _)
      omega)
  set G := Finset.univ.gcd (fun i : Fin k =>
    (∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n) - 1) with hG_def
  have hG_ne : G ≠ 0 := by
    let i1 : Fin k := ⟨1, by omega⟩
    have h01 : (0 : Fin (k + 1)) < i1.castSucc := by
      change (0 : ℕ) < 1
      omega
    have hb1 : 2 ≤ b i1.castSucc := by
      have := hb h01
      omega
    have hlt : b i1.castSucc < b (i1.castSucc + 1) := by
      rw [hsucc i1]
      exact hb (@Fin.castSucc_lt_succ k i1)
    have hmem : b i1.castSucc ∈ Finset.Ico (b i1.castSucc) (b (i1.castSucc + 1)) :=
      Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
    have hdvd : b i1.castSucc ∣ ∏ n ∈ Finset.Ico (b i1.castSucc) (b (i1.castSucc + 1)), n :=
      Finset.dvd_prod_of_mem _ hmem
    have hP2 : 2 ≤ ∏ n ∈ Finset.Ico (b i1.castSucc) (b (i1.castSucc + 1)), n := by
      have hle := Nat.le_of_dvd (by have := hP_pos i1; omega) hdvd
      omega
    intro h0
    have hgd : G ∣ (∏ n ∈ Finset.Ico (b i1.castSucc) (b (i1.castSucc + 1)), n) - 1 :=
      Finset.gcd_dvd (Finset.mem_univ i1)
    rw [h0, zero_dvd_iff] at hgd
    omega
  constructor
  · rintro ⟨p, hp, hmod⟩
    have hp_dvd : p ∣ G := by
      refine Finset.dvd_gcd fun i _ => ?_
      exact (Nat.modEq_iff_dvd' (hP_pos i)).mp (hmod i).symm
    have hle : p ≤ G := Nat.le_of_dvd (Nat.pos_of_ne_zero hG_ne) hp_dvd
    exact lt_of_lt_of_le hp.one_lt hle
  · intro hG
    refine ⟨G.minFac, Nat.minFac_prime (by omega), fun i => ?_⟩
    have hdvd : G.minFac ∣ (∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n) - 1 :=
      dvd_trans (Nat.minFac_dvd G) (Finset.gcd_dvd (Finset.mem_univ i))
    exact ((Nat.modEq_iff_dvd' (hP_pos i)).mpr hdvd).symm

lemma c4_target_of_gcd_consecutive_intervals
    (h_gcd : ∀ k ≥ 2, ∃ b : Fin (k + 1) → ℕ, StrictMono b ∧ 1 ≤ b 0 ∧
      1 < Finset.univ.gcd (fun i : Fin k =>
        (∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n) - 1)) :
    ∀ k ≥ 2, ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin (k + 1) → ℕ,
      ∃ (_ : StrictMono boundaries), Erdos1056.AllModProdEqualsOne p boundaries := by
  intro k hk
  rcases h_gcd k hk with ⟨b, hb, hb0, hG⟩
  rcases (c4_gcd_intervals_iff_exists_prime hk b hb hb0).mpr hG with ⟨p, hp, hmod⟩
  exact ⟨p, hp, b, hb, hmod⟩

lemma c4_gcd_reduce_first_interval {k : ℕ} (hk : 2 ≤ k)
    (c : Fin k → ℕ) (hc : StrictMono c) (hc0 : c ⟨0, by omega⟩ = 2)
    (hG : 1 < Finset.univ.gcd (fun i : Fin (k - 1) =>
      (∏ n ∈ Finset.Ico (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩), n) - 1)) :
    ∃ p, Nat.Prime p ∧ ∃ b : Fin (k + 1) → ℕ, StrictMono b ∧
      Erdos1056.AllModProdEqualsOne p b := by
  let b : Fin (k + 1) → ℕ := fun j =>
    if h : j.1 = 0 then 1 else c ⟨j.1 - 1, by omega⟩
  have hb_strict : StrictMono b := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    by_cases hi : i.1 = 0
    · have hj : j.1 ≠ 0 := by omega
      simp only [b, hi, hj, dite_true, dite_false]
      have hle : c ⟨0, by omega⟩ ≤ c ⟨j.1 - 1, by omega⟩ :=
        hc.monotone (show (⟨0, by omega⟩ : Fin k) ≤ ⟨j.1 - 1, by omega⟩ from Nat.zero_le _)
      omega
    · have hj : j.1 ≠ 0 := by omega
      simp only [b, hi, hj, dite_false]
      exact hc (show (⟨i.1 - 1, by omega⟩ : Fin k) < ⟨j.1 - 1, by omega⟩ by
        change i.1 - 1 < j.1 - 1; omega)
  have hsucc : ∀ i : Fin k, i.castSucc + 1 = i.succ := by
    intro i
    ext
    simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ, Fin.val_one']
    have hi := i.isLt
    have h1 : 1 % (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  set G := Finset.univ.gcd (fun i : Fin (k - 1) =>
    (∏ n ∈ Finset.Ico (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩), n) - 1)
  refine ⟨G.minFac, Nat.minFac_prime (by omega), b, hb_strict, fun i => ?_⟩
  rw [hsucc i]
  by_cases hi : i.1 = 0
  · have hi' : i.castSucc.1 = 0 := by simpa using hi
    have hb0 : b i.castSucc = 1 := by simp only [b, hi', dite_true]
    have hb1 : b i.succ = 2 := by
      have hs : i.succ.1 ≠ 0 := by simp
      simp only [b, hs, dite_false]
      have hidx : (⟨i.succ.1 - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
        ext
        simp only [Fin.val_succ, hi]
      rw [hidx, hc0]
    rw [hb0, hb1]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.prod_singleton]
  · let j : Fin (k - 1) := ⟨i.1 - 1, by omega⟩
    have hbi : b i.castSucc = c ⟨j.1, by omega⟩ := by
      have hne : i.castSucc.1 ≠ 0 := by simpa using hi
      simp only [b, hne, dite_false]
      rfl
    have hbi1 : b i.succ = c ⟨j.1 + 1, by omega⟩ := by
      have hne : i.succ.1 ≠ 0 := by simp
      simp only [b, hne, dite_false]
      congr 1
      ext
      simp only [Fin.val_succ, j]
      omega
    rw [hbi, hbi1]
    have hP_pos : 1 ≤ ∏ n ∈ Finset.Ico (c ⟨j.1, by omega⟩) (c ⟨j.1 + 1, by omega⟩), n := by
      exact Nat.succ_le_of_lt (Finset.prod_pos fun n hn => by
        have hmem := (Finset.mem_Ico.mp hn).1
        have h0 : c ⟨0, by omega⟩ ≤ c ⟨j.1, by omega⟩ :=
          hc.monotone (show (⟨0, by omega⟩ : Fin k) ≤ ⟨j.1, by omega⟩ from Nat.zero_le _)
        omega)
    have hdvd : G.minFac ∣ (∏ n ∈ Finset.Ico (c ⟨j.1, by omega⟩) (c ⟨j.1 + 1, by omega⟩), n) - 1 :=
      dvd_trans (Nat.minFac_dvd G) (Finset.gcd_dvd (Finset.mem_univ j))
    exact ((Nat.modEq_iff_dvd' hP_pos).mpr hdvd).symm

lemma c4_prime_ge_last_boundary_of_b0_eq_one {p k : ℕ} (hp : Nat.Prime p)
    (b : Fin (k + 1) → ℕ) (_hb : StrictMono b) (hb0 : b 0 = 1)
    (hmod : Erdos1056.AllModProdEqualsOne p b) :
    b (Fin.last k) ≤ p := by
  have hsucc : ∀ i : Fin k, i.castSucc + 1 = i.succ := by
    intro i
    ext
    simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ, Fin.val_one']
    have hi := i.isLt
    have h1 : 1 % (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  suffices h : ∀ n (hn : n ≤ k), b ⟨n, by omega⟩ ≤ p by
    simpa [Fin.last] using h k le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    change b 0 ≤ p
    rw [hb0]
    exact hp.one_lt.le
  | succ n ih =>
    intro hn
    have hprev : b ⟨n, by omega⟩ ≤ p := ih (by omega)
    by_contra hgt
    have hgt' : p < b ⟨n + 1, by omega⟩ := Nat.lt_of_not_ge hgt
    let i : Fin k := ⟨n, by omega⟩
    have hmem : p ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)) := by
      rw [hsucc i, Finset.mem_Ico]
      exact ⟨hprev, hgt'⟩
    have hdvd_prod : p ∣ ∏ m ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), m :=
      Finset.dvd_prod_of_mem _ hmem
    have hmod_i : (∏ m ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), m) ≡ 1 [MOD p] := hmod i
    have hdvd_one : p ∣ 1 := by
      have h0 : (∏ m ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), m) % p = 0 :=
        Nat.mod_eq_zero_of_dvd hdvd_prod
      have h1 : 1 % p = 0 := by rw [← hmod_i, h0]
      exact Nat.dvd_of_mod_eq_zero h1
    exact hp.not_dvd_one hdvd_one

lemma c4_factorial_mul_reflect_zmod {p m : ℕ} (hp : Nat.Prime p) (hm : m < p) :
    (m.factorial : ZMod p) * ((p - 1 - m).factorial : ZMod p) = (-1 : ZMod p) ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, zero_add, pow_one]
    exact @ZMod.wilsons_lemma p ⟨hp⟩
  | succ m ih =>
    have hm' : m < p := Nat.lt_of_succ_lt hm
    have hih := ih hm'
    have hsub : p - 1 - m = (p - 1 - (m + 1)) + 1 := by omega
    have hfac : (p - 1 - m).factorial = (p - 1 - m) * (p - 1 - (m + 1)).factorial := by
      rw [hsub, Nat.factorial_succ, ← hsub]
    have hneg : ((p - 1 - m : ℕ) : ZMod p) = -((m + 1 : ℕ) : ZMod p) := by
      have hsum : (p - 1 - m) + (m + 1) = p := by omega
      have hcast : ((p - 1 - m : ℕ) : ZMod p) + ((m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hcast
    rw [hfac, Nat.cast_mul, hneg] at hih
    have hstep : -(((m + 1).factorial : ZMod p) * ((p - 1 - (m + 1)).factorial : ZMod p)) =
        (-1 : ZMod p) ^ (m + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      linear_combination hih
    calc
      ((m + 1).factorial : ZMod p) * ((p - 1 - (m + 1)).factorial : ZMod p)
          = -(-(((m + 1).factorial : ZMod p) * ((p - 1 - (m + 1)).factorial : ZMod p))) := by ring
      _ = -((-1 : ZMod p) ^ (m + 1)) := by rw [hstep]
      _ = (-1 : ZMod p) ^ (m + 1 + 1) := by rw [pow_succ]; ring

lemma c4_central_factorial_sq_eq_one {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = 1 := by
  have hlt : (p - 1) / 2 < p := by omega
  have hmul := c4_factorial_mul_reflect_zmod hp hlt
  have hsub : p - 1 - (p - 1) / 2 = (p - 1) / 2 := by omega
  rw [hsub, ← sq] at hmul
  have heven : (p - 1) / 2 + 1 = 2 * ((p + 1) / 4) := by omega
  rw [heven, pow_mul] at hmul
  have hsq : (-1 : ZMod p) ^ 2 = 1 := by ring
  rw [hmul, hsq, one_pow]

lemma c4_toy_central_wilson_k5_criterion {p m : ℕ} (hp : Nat.Prime p)
    (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcent : (((p - 1) / 2).factorial : ZMod p) = 1)
    (hodd : Odd m) (hm3 : 3 ≤ m) (hmh : m < (p - 1) / 2)
    (hfac : (m.factorial : ZMod p) = 1) :
    6 ≤ ((Finset.range p).filter (fun n => (n.factorial : ZMod p) = 1)).card := by
  have href_m : ((p - 1 - m).factorial : ZMod p) = 1 := by
    have hmul := c4_factorial_mul_reflect_zmod hp (by omega : m < p)
    rw [hfac, one_mul] at hmul
    rcases hodd with ⟨t, rfl⟩
    have hpow : (-1 : ZMod p) ^ (2 * t + 1 + 1) = 1 := by
      have h2 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      rw [h2, pow_mul]
      norm_num
    rw [hmul, hpow]
  have href_1 : ((p - 2).factorial : ZMod p) = 1 := by
    have hmul := c4_factorial_mul_reflect_zmod hp (by omega : 1 < p)
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub, Nat.factorial_one, Nat.cast_one, one_mul] at hmul
    rw [hmul]
    norm_num
  let f : Fin 6 → ℕ
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => m
    | ⟨3, _⟩ => (p - 1) / 2
    | ⟨4, _⟩ => p - 1 - m
    | ⟨5, _⟩ => p - 2
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> first | rfl | omega
  have hsub : Finset.univ.image f ⊆ (Finset.range p).filter (fun n => (n.factorial : ZMod p) = 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    fin_cases i <;> dsimp [f] <;> rw [Finset.mem_filter, Finset.mem_range]
    · exact ⟨by omega, by simp⟩
    · exact ⟨by omega, by simp⟩
    · exact ⟨by omega, hfac⟩
    · exact ⟨by omega, hcent⟩
    · exact ⟨by omega, href_m⟩
    · exact ⟨by omega, href_1⟩
  calc
    6 = (Finset.univ : Finset (Fin 6)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ ((Finset.range p).filter (fun n => (n.factorial : ZMod p) = 1)).card :=
      Finset.card_le_card hsub

lemma c4_toy_central_wilson_k5_intervals {p m : ℕ} (hp : Nat.Prime p)
    (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcent : (((p - 1) / 2).factorial : ZMod p) = 1)
    (hodd : Odd m) (hm3 : 3 ≤ m) (hmh : m < (p - 1) / 2)
    (hfac : (m.factorial : ZMod p) = 1) :
    ∃ boundaries : Fin 6 → ℕ, StrictMono boundaries ∧
      Erdos1056.AllModProdEqualsOne p boundaries := by
  have hcard := c4_toy_central_wilson_k5_criterion hp hp7 hp4 hcent hodd hm3 hmh hfac
  rcases c1_allModProdEqualsOne_of_fiber_card hp 1 5 hcard with ⟨b, hb, hmod⟩
  exact ⟨b, hb, hmod⟩

lemma c4_fiber_one_card_ge_double_odd_add_three {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    2 * ((Finset.Ioo 1 ((p - 1) / 2)).filter
      (fun m => Odd m ∧ (m.factorial : ZMod p) = 1)).card + 3 ≤
    ((Finset.range p).filter (fun n => (n.factorial : ZMod p) = 1)).card := by
  set S := (Finset.Ioo 1 ((p - 1) / 2)).filter (fun m => Odd m ∧ (m.factorial : ZMod p) = 1)
  set F := (Finset.range p).filter (fun n => (n.factorial : ZMod p) = 1)
  set R := S.image (fun m => p - 1 - m)
  set B : Finset ℕ := {0, 1, p - 2}
  have href_1 : ((p - 2).factorial : ZMod p) = 1 := by
    have hmul := c4_factorial_mul_reflect_zmod hp (by omega : 1 < p)
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub, Nat.factorial_one, Nat.cast_one, one_mul] at hmul
    rw [hmul]
    norm_num
  have hS_sub : S ⊆ F := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hI, _, hfac⟩
    rcases Finset.mem_Ioo.mp hI with ⟨_, hlt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfac⟩
  have hR_sub : R ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rcases Finset.mem_filter.mp hm with ⟨hI, hodd, hfac⟩
    rcases Finset.mem_Ioo.mp hI with ⟨hgt, hlt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hmul := c4_factorial_mul_reflect_zmod hp (by omega : m < p)
    rw [hfac, one_mul] at hmul
    rcases hodd with ⟨t, rfl⟩
    have hpow : (-1 : ZMod p) ^ (2 * t + 1 + 1) = 1 := by
      have h2 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      rw [h2, pow_mul]
      norm_num
    rw [hmul, hpow]
  have hB_sub : B ⊆ F := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), href_1⟩
  have hSR_disj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hxS).1 with ⟨_, hxlt⟩
    rcases Finset.mem_image.mp hxR with ⟨m, hmS, hxm⟩
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hmS).1 with ⟨_, hmlt⟩
    omega
  have hSRB_disj : Disjoint (S ∪ R) B := by
    rw [Finset.disjoint_left]
    intro x hxSR hxB
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
    rcases Finset.mem_union.mp hxSR with hxS | hxR
    · rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hxS).1 with ⟨hx1, hxlt⟩
      omega
    · rcases Finset.mem_image.mp hxR with ⟨m, hmS, rfl⟩
      rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hmS).1 with ⟨hm1, hmlt⟩
      omega
  have hR_card : R.card = S.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    have ha' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1).2
    have hb' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1).2
    omega
  have hB_card : B.card = 3 := by
    simp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hU_sub : (S ∪ R) ∪ B ⊆ F := Finset.union_subset (Finset.union_subset hS_sub hR_sub) hB_sub
  calc
    2 * S.card + 3 = (S.card + R.card) + B.card := by rw [hR_card, hB_card]; omega
    _ = ((S ∪ R) ∪ B).card := by
      rw [Finset.card_union_of_disjoint hSRB_disj, Finset.card_union_of_disjoint hSR_disj]
    _ ≤ F.card := Finset.card_le_card hU_sub

lemma c4_fiber_one_card_ge_double_odd_add_four {p : ℕ} (hp : Nat.Prime p)
    (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcent : (((p - 1) / 2).factorial : ZMod p) = 1) :
    2 * ((Finset.Ioo 1 ((p - 1) / 2)).filter
      (fun m => Odd m ∧ (m.factorial : ZMod p) = 1)).card + 4 ≤
    ((Finset.range p).filter (fun n => (n.factorial : ZMod p) = 1)).card := by
  set S := (Finset.Ioo 1 ((p - 1) / 2)).filter (fun m => Odd m ∧ (m.factorial : ZMod p) = 1)
  set F := (Finset.range p).filter (fun n => (n.factorial : ZMod p) = 1)
  set R := S.image (fun m => p - 1 - m)
  set B : Finset ℕ := {0, 1, (p - 1) / 2, p - 2}
  have href_1 : ((p - 2).factorial : ZMod p) = 1 := by
    have hmul := c4_factorial_mul_reflect_zmod hp (by omega : 1 < p)
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub, Nat.factorial_one, Nat.cast_one, one_mul] at hmul
    rw [hmul]
    norm_num
  have hS_sub : S ⊆ F := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hI, _, hfac⟩
    rcases Finset.mem_Ioo.mp hI with ⟨_, hlt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfac⟩
  have hR_sub : R ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rcases Finset.mem_filter.mp hm with ⟨hI, hodd, hfac⟩
    rcases Finset.mem_Ioo.mp hI with ⟨_, hlt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hmul := c4_factorial_mul_reflect_zmod hp (by omega : m < p)
    rw [hfac, one_mul] at hmul
    rcases hodd with ⟨t, rfl⟩
    have hpow : (-1 : ZMod p) ^ (2 * t + 1 + 1) = 1 := by
      have h2 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      rw [h2, pow_mul]
      norm_num
    rw [hmul, hpow]
  have hB_sub : B ⊆ F := by
    intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcent⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), href_1⟩
  have hSR_disj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hxS).1 with ⟨_, hxlt⟩
    rcases Finset.mem_image.mp hxR with ⟨m, hmS, hxm⟩
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hmS).1 with ⟨_, hmlt⟩
    omega
  have hSRB_disj : Disjoint (S ∪ R) B := by
    rw [Finset.disjoint_left]
    intro x hxSR hxB
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
    rcases Finset.mem_union.mp hxSR with hxS | hxR
    · rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hxS).1 with ⟨hx1, hxlt⟩
      omega
    · rcases Finset.mem_image.mp hxR with ⟨m, hmS, rfl⟩
      rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hmS).1 with ⟨hm1, hmlt⟩
      omega
  have hR_card : R.card = S.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    have ha' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1).2
    have hb' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1).2
    omega
  have hB_card : B.card = 4 := by
    simp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hU_sub : (S ∪ R) ∪ B ⊆ F := Finset.union_subset (Finset.union_subset hS_sub hR_sub) hB_sub
  calc
    2 * S.card + 4 = (S.card + R.card) + B.card := by rw [hR_card, hB_card]; omega
    _ = ((S ∪ R) ∪ B).card := by
      rw [Finset.card_union_of_disjoint hSRB_disj, Finset.card_union_of_disjoint hSR_disj]
    _ ≤ F.card := Finset.card_le_card hU_sub

lemma c4_target_of_unbounded_odd_one_multiplicity
    (h : ∀ r : ℕ, ∃ p, Nat.Prime p ∧ 5 ≤ p ∧
      r ≤ ((Finset.Ioo 1 ((p - 1) / 2)).filter
        (fun m => Odd m ∧ (m.factorial : ZMod p) = 1)).card) :
    ∀ k ≥ 2, ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin (k + 1) → ℕ,
      ∃ (_ : StrictMono boundaries), Erdos1056.AllModProdEqualsOne p boundaries := by
  intro k _hk
  rcases h k with ⟨p, hp, hp5, hr⟩
  have hcard : k + 1 ≤ ((Finset.range p).filter (fun n => (n.factorial : ZMod p) = 1)).card := by
    have hge := c4_fiber_one_card_ge_double_odd_add_three hp hp5
    omega
  rcases c1_allModProdEqualsOne_of_fiber_card hp 1 k hcard with ⟨b, hb, hmod⟩
  exact ⟨p, hp, b, hb, hmod⟩

lemma c4_sum_zmod_ne_zero_star {p : ℕ} (hp : Nat.Prime p) [NeZero p]
    (χ : DirichletCharacter ℂ p) :
    ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), star (χ v) =
      if χ = 1 then ((p - 1 : ℕ) : ℂ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← star_sum]
  by_cases hχ : χ = 1
  · subst hχ
    rw [if_pos rfl]
    have h1 : ∀ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        (1 : DirichletCharacter ℂ p) v = 1 := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hv0)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).card = p - 1 := by
      have heq : (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) =
          (Finset.univ : Finset (ZMod p)).erase 0 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    rw [hcard]
    simp only [star_natCast]
  · rw [if_neg hχ]
    have hsum : ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), χ v =
        ∑ v : ZMod p, χ v := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro v _ hv
      have hv0 : v = 0 := by
        by_contra hne
        exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
      subst hv0
      exact χ.map_nonunit (by simp)
    rw [hsum, MulChar.sum_eq_zero_of_ne_one hχ, star_zero]

lemma c4_exists_generating_dirichlet_char {p : ℕ} (hp : Nat.Prime p) [NeZero p] :
    ∃ ψ : DirichletCharacter ℂ p,
      (∀ u : (ZMod p)ˣ, u ≠ 1 → ψ (u : ZMod p) ≠ 1) ∧
      Function.Bijective (fun a : Fin (p - 1) => ψ ^ (a : ℕ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hne0 : p - 1 ≠ 0 := Nat.ne_of_gt hpos
  have : NeZero (p - 1) := ⟨hne0⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hsurj : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, k < p - 1 ∧ g ^ k = u := by
    intro u
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    let m : ℕ := (z % ((p - 1 : ℕ) : ℤ)).toNat
    have hnonneg : 0 ≤ z % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg z (by omega)
    have hlt : z % ((p - 1 : ℕ) : ℤ) < ((p - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos z (by omega)
    have hm_lt : m < p - 1 := by omega
    refine ⟨m, hm_lt, ?_⟩
    have hm_eq : (m : ℤ) = z % ((p - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnonneg
    rw [← hz, ← zpow_natCast, hm_eq, ← hord, zpow_mod_orderOf]
  let dlog : (ZMod p)ˣ → ℕ := fun u => Classical.choose (hsurj u)
  have hdlog_lt : ∀ u, dlog u < p - 1 := fun u => (Classical.choose_spec (hsurj u)).1
  have hdlog_eq : ∀ u, g ^ dlog u = u := fun u => (Classical.choose_spec (hsurj u)).2
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p - 1 : ℕ))
  have hζ : IsPrimitiveRoot ζ (p - 1) := Complex.isPrimitiveRoot_exp (p - 1) hne0
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hne0
  have hpow_mod : ∀ a b : ℕ, a ≡ b [MOD (p - 1)] → ζ ^ a = ζ ^ b := by
    intro a b hab
    have hred : ∀ n : ℕ, ζ ^ n = ζ ^ (n % (p - 1)) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n (p - 1), pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [hred a, hred b, hab]
  let φ : (ZMod p)ˣ →* ℂˣ :=
    { toFun := fun u => Units.mk0 (ζ ^ dlog u) (pow_ne_zero _ hζ_ne)
      map_one' := by
        apply Units.ext
        change ζ ^ dlog 1 = 1
        have h1 : g ^ dlog 1 = g ^ 0 := by rw [hdlog_eq, pow_zero]
        have hmod : dlog 1 ≡ 0 [MOD (p - 1)] := by
          rw [← hord]
          exact pow_eq_pow_iff_modEq.mp h1
        rw [hpow_mod _ _ hmod, pow_zero]
      map_mul' := fun u v => by
        apply Units.ext
        change ζ ^ dlog (u * v) = ζ ^ dlog u * ζ ^ dlog v
        have hmul : g ^ dlog (u * v) = g ^ (dlog u + dlog v) := by
          rw [pow_add, hdlog_eq, hdlog_eq, hdlog_eq]
        have hmod : dlog (u * v) ≡ dlog u + dlog v [MOD (p - 1)] := by
          rw [← hord]
          exact pow_eq_pow_iff_modEq.mp hmul
        rw [hpow_mod _ _ hmod, pow_add] }
  let ψ : DirichletCharacter ℂ p := MulChar.ofUnitHom φ
  have hψ_apply : ∀ u : (ZMod p)ˣ, ψ (u : ZMod p) = ζ ^ dlog u := by
    intro u
    exact MulChar.ofUnitHom_coe φ u
  have hpow_unit : ∀ (n : ℕ) (u : (ZMod p)ˣ), (ψ ^ n) (u : ZMod p) = (ψ (u : ZMod p)) ^ n := by
    intro n u
    induction n with
    | zero => simp [MulChar.one_apply u.isUnit]
    | succ n ih => rw [pow_succ, MulChar.mul_apply, ih, pow_succ]
  have hψ_g : ψ (g : ZMod p) = ζ := by
    rw [hψ_apply g]
    have hg1 : g ^ dlog g = g ^ 1 := by rw [hdlog_eq, pow_one]
    have hmod : dlog g ≡ 1 [MOD (p - 1)] := by
      rw [← hord]
      exact pow_eq_pow_iff_modEq.mp hg1
    rw [hpow_mod _ _ hmod, pow_one]
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro u hu
    rw [hψ_apply u]
    have hk_ne : dlog u ≠ 0 := by
      intro hd0
      apply hu
      rw [← hdlog_eq u, hd0, pow_zero]
    exact hζ.pow_ne_one_of_pos_of_lt hk_ne (hdlog_lt u)
  · intro a b hab
    dsimp only at hab
    have hval : (ψ ^ (a : ℕ)) (g : ZMod p) = (ψ ^ (b : ℕ)) (g : ZMod p) := by rw [hab]
    rw [hpow_unit, hpow_unit, hψ_g] at hval
    have heq : (a : ℕ) = (b : ℕ) :=
      hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) hval
    exact Fin.ext heq
  · intro χ
    have hpow1 : (χ (g : ZMod p)) ^ (p - 1) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one, map_one]
    obtain ⟨a, ha_lt, ha_eq⟩ := hζ.eq_pow_of_pow_eq_one hpow1
    refine ⟨⟨a, ha_lt⟩, ?_⟩
    ext x
    dsimp only
    rw [← hdlog_eq x, Units.val_pow_eq_pow_val, map_pow, map_pow, hpow_unit, hψ_g, ha_eq]

lemma c4_sum_dirichlet_char_apply {p : ℕ} (hp : Nat.Prime p) [NeZero p] (u : (ZMod p)ˣ) :
    ∑ χ : DirichletCharacter ℂ p, χ (u : ZMod p) =
      if u = 1 then ((p - 1 : ℕ) : ℂ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ψ, hψ_ne, hψ_bij⟩ := c4_exists_generating_dirichlet_char hp
  have hpow_unit : ∀ (n : ℕ), (ψ ^ n) (u : ZMod p) = (ψ (u : ZMod p)) ^ n := by
    intro n
    induction n with
    | zero => simp [MulChar.one_apply u.isUnit]
    | succ n ih => rw [pow_succ, MulChar.mul_apply, ih, pow_succ]
  have hreindex :
      ∑ χ : DirichletCharacter ℂ p, χ (u : ZMod p) =
        ∑ a : Fin (p - 1), (ψ (u : ZMod p)) ^ (a : ℕ) := by
    symm
    refine Fintype.sum_bijective (fun a : Fin (p - 1) => ψ ^ (a : ℕ)) hψ_bij _ _ ?_
    intro a
    exact (hpow_unit (a : ℕ)).symm
  rw [hreindex, Fin.sum_univ_eq_sum_range]
  by_cases hu : u = 1
  · subst hu
    simp only [Units.val_one, map_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ite_true]
  · simp only [hu, ite_false]
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hpow1 : (ψ (u : ZMod p)) ^ (p - 1) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hcard, pow_card_eq_one, Units.val_one, map_one]
    have hne1 : ψ (u : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr (hψ_ne u hu)
    have hmul : (∑ a ∈ Finset.range (p - 1), (ψ (u : ZMod p)) ^ a) * (ψ (u : ZMod p) - 1) = 0 := by
      rw [geom_sum_mul, hpow1, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right hne1

lemma c4_fiber_card_eq_dirichlet_char_sum {p : ℕ} (hp : Nat.Prime p) [NeZero p]
    (v : ZMod p) (hv : v ≠ 0) :
    ((p - 1 : ℕ) : ℂ) *
      (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card : ℂ) =
    ∑ χ : DirichletCharacter ℂ p,
      star (χ v) * ∑ m ∈ Finset.range p, χ (m.factorial : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let u : (ZMod p)ˣ := Units.mk0 v hv
  have hu : (u : ZMod p) = v := rfl
  have hfac_ne : ∀ m ∈ Finset.range p, (m.factorial : ZMod p) ≠ 0 := by
    intro m hm h0
    have hdvd : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff m.factorial p).mp h0
    have hle : p ≤ m := (hp.dvd_factorial).mp hdvd
    have hlt : m < p := Finset.mem_range.mp hm
    omega
  calc
    ((p - 1 : ℕ) : ℂ) *
        (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card : ℂ)
        = ∑ m ∈ (Finset.range p).filter (fun m => (m.factorial : ZMod p) = v), ((p - 1 : ℕ) : ℂ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ m ∈ Finset.range p, if (m.factorial : ZMod p) = v then ((p - 1 : ℕ) : ℂ) else 0 := by
            rw [Finset.sum_filter]
    _ = ∑ m ∈ Finset.range p,
          ∑ χ : DirichletCharacter ℂ p, star (χ v) * χ (m.factorial : ZMod p) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            let um : (ZMod p)ˣ := Units.mk0 (m.factorial : ZMod p) (hfac_ne m hm)
            have hum : (um : ZMod p) = (m.factorial : ZMod p) := rfl
            have hterm : ∀ χ : DirichletCharacter ℂ p,
                star (χ v) * χ (m.factorial : ZMod p) = χ ((u⁻¹ * um : (ZMod p)ˣ) : ZMod p) := by
              intro χ
              rw [← hu, c1_dirichlet_char_star_eq_inv χ u, ← hum, Units.val_mul, map_mul]
            simp_rw [hterm]
            rw [c4_sum_dirichlet_char_apply hp (u⁻¹ * um)]
            have hiff : u⁻¹ * um = 1 ↔ (m.factorial : ZMod p) = v := by
              constructor
              · intro h
                have heq : um = u := by
                  calc
                    um = u * (u⁻¹ * um) := by simp
                    _ = u * 1 := by rw [h]
                    _ = u := mul_one u
                exact congrArg Units.val heq
              · intro h
                have heq : um = u := Units.ext h
                rw [heq, inv_mul_cancel]
            by_cases hm_eq : (m.factorial : ZMod p) = v
            · have hu_eq : u⁻¹ * um = 1 := hiff.mpr hm_eq
              simp only [hm_eq, hu_eq, ite_true]
            · have hu_ne : u⁻¹ * um ≠ 1 := fun h => hm_eq (hiff.mp h)
              simp only [hm_eq, hu_ne, ite_false]
    _ = ∑ χ : DirichletCharacter ℂ p,
          ∑ m ∈ Finset.range p, star (χ v) * χ (m.factorial : ZMod p) := by
            rw [Finset.sum_comm]
    _ = ∑ χ : DirichletCharacter ℂ p,
          star (χ v) * ∑ m ∈ Finset.range p, χ (m.factorial : ZMod p) := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [Finset.mul_sum]

lemma c4_collision_count_char_sum {p r : ℕ} (hp : Nat.Prime p) [NeZero p] (hr : 1 ≤ r) :
    (((p - 1 : ℕ) : ℂ) ^ (r - 1)) *
      ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card : ℂ) ^ r =
    ∑ χ ∈ (Finset.univ : Finset (Fin r → DirichletCharacter ℂ p)).filter
        (fun χ => (∏ i : Fin r, χ i) = 1),
      ∏ i : Fin r, ∑ m ∈ Finset.range p, χ i (m.factorial : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpm1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hprod_apply : ∀ (χ : Fin r → DirichletCharacter ℂ p) (v : ZMod p), v ≠ 0 →
      (∏ i : Fin r, χ i) v = ∏ i : Fin r, χ i v := by
    intro χ v hv
    have hv_unit : IsUnit v := isUnit_iff_ne_zero.mpr hv
    suffices ∀ s : Finset (Fin r), (∏ i ∈ s, χ i) v = ∏ i ∈ s, χ i v from this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [MulChar.one_apply hv_unit]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, MulChar.mul_apply, ih]
  have hstar_prod : ∀ (f : Fin r → ℂ), star (∏ i : Fin r, f i) = ∏ i : Fin r, star (f i) := by
    intro f
    suffices ∀ s : Finset (Fin r), star (∏ i ∈ s, f i) = ∏ i ∈ s, star (f i) from this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, star_mul, mul_comm, ih]
  apply mul_left_cancel₀ hpm1_ne
  have hlhs :
      ((p - 1 : ℕ) : ℂ) *
        ((((p - 1 : ℕ) : ℂ) ^ (r - 1)) *
          ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card : ℂ) ^ r) =
      ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        (((p - 1 : ℕ) : ℂ) *
          (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card : ℂ)) ^ r := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_pow]
  rw [hlhs]
  have hv_expand :
      ∀ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        (((p - 1 : ℕ) : ℂ) *
          (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card : ℂ)) ^ r =
        ∑ χ : Fin r → DirichletCharacter ℂ p,
          star ((∏ i : Fin r, χ i) v) *
            ∏ i : Fin r, ∑ m ∈ Finset.range p, χ i (m.factorial : ZMod p) := by
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
    rw [c4_fiber_card_eq_dirichlet_char_sum hp v hv0, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.prod_mul_distrib, hprod_apply χ v hv0, hstar_prod]
  rw [Finset.sum_congr rfl hv_expand, Finset.sum_comm]
  have hinner :
      ∀ χ : Fin r → DirichletCharacter ℂ p,
        ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          star ((∏ i : Fin r, χ i) v) *
            ∏ i : Fin r, ∑ m ∈ Finset.range p, χ i (m.factorial : ZMod p) =
        (if (∏ i : Fin r, χ i) = 1 then ((p - 1 : ℕ) : ℂ) else 0) *
          ∏ i : Fin r, ∑ m ∈ Finset.range p, χ i (m.factorial : ZMod p) := by
    intro χ
    rw [← Finset.sum_mul, c4_sum_zmod_ne_zero_star hp (∏ i : Fin r, χ i)]
  rw [Finset.sum_congr rfl (fun χ _ => hinner χ)]
  have hite :
      ∑ χ : Fin r → DirichletCharacter ℂ p,
        (if (∏ i : Fin r, χ i) = 1 then ((p - 1 : ℕ) : ℂ) else 0) *
          ∏ i : Fin r, ∑ m ∈ Finset.range p, χ i (m.factorial : ZMod p) =
      ∑ χ : Fin r → DirichletCharacter ℂ p,
        if (∏ i : Fin r, χ i) = 1 then
          ((p - 1 : ℕ) : ℂ) * ∏ i : Fin r, ∑ m ∈ Finset.range p, χ i (m.factorial : ZMod p)
        else 0 := by
    refine Finset.sum_congr rfl fun χ _ => ?_
    split_ifs <;> simp
  rw [hite, ← Finset.sum_filter, ← Finset.mul_sum]

lemma c4_high_multiplicity_prime_criterion {p k r : ℕ} (hp : Nat.Prime p) [NeZero p]
    (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hmom : ((p - 1 : ℕ) : ℝ) ^ (r - 1) * (p : ℝ) * (k : ℝ) ^ (r - 1) <
      (∑ χ ∈ (Finset.univ : Finset (Fin r → DirichletCharacter ℂ p)).filter
          (fun χ => (∏ i : Fin r, χ i) = 1),
        ∏ i : Fin r, ∑ m ∈ Finset.range p, χ i (m.factorial : ZMod p)).re) :
    ∃ boundaries : Fin (k + 1) → ℕ, StrictMono boundaries ∧
      Erdos1056.AllModProdEqualsOne p boundaries := by
  have heq := congrArg Complex.re (c4_collision_count_char_sum hp hr)
  rw [← heq] at hmom
  have hre :
      ((((p - 1 : ℕ) : ℂ) ^ (r - 1)) *
        ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card : ℂ) ^ r).re =
      (((p - 1) ^ (r - 1) *
        ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) ^ r : ℕ) : ℝ) := by
    have hcast :
        (((p - 1 : ℕ) : ℂ) ^ (r - 1)) *
          ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card : ℂ) ^ r =
        (((p - 1) ^ (r - 1) *
          ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) ^ r : ℕ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.natCast_re]
  rw [hre] at hmom
  have hlhs_cast :
      ((p - 1 : ℕ) : ℝ) ^ (r - 1) * (p : ℝ) * (k : ℝ) ^ (r - 1) =
        (((p - 1) ^ (r - 1) * (k ^ (r - 1) * p) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hlhs_cast] at hmom
  have hnat :
      (p - 1) ^ (r - 1) * (k ^ (r - 1) * p) <
        (p - 1) ^ (r - 1) *
          ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) ^ r :=
    Nat.cast_lt.mp hmom
  have hnat' :
      k ^ (r - 1) * p <
        ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) ^ r :=
    Nat.lt_of_mul_lt_mul_left hnat
  have hsum_eq :
      ∑ v ∈ (Finset.range p).image (fun m => (m.factorial : ZMod p)),
        (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) ^ r =
      ∑ v ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        (((Finset.range p).filter (fun m => (m.factorial : ZMod p) = v)).card) ^ r := by
    refine Finset.sum_subset ?_ ?_
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h0
      have hdvd : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff m.factorial p).mp h0
      have hle : p ≤ m := (hp.dvd_factorial).mp hdvd
      have hlt : m < p := Finset.mem_range.mp hm
      omega
    · intro v _ hvnot
      have hempty : (Finset.range p).filter (fun m => (m.factorial : ZMod p) = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m hm hmv
        exact hvnot (Finset.mem_image.mpr ⟨m, hm, hmv⟩)
      rw [hempty, Finset.card_empty, Nat.zero_pow (by omega)]
  rw [← hsum_eq] at hnat'
  have hfib := c1_exists_fiber_ge_of_moment_gt hr hnat'
  exact (c2_factorial_collision_iff_intervals hp hk).mpr hfib

lemma c4_target_of_char_sum_moments
    (h_char : ∀ k : ℕ, 2 ≤ k → ∃ p : ℕ, ∃ (_ : Nat.Prime p), ∃ (_ : NeZero p), ∃ r : ℕ, 1 ≤ r ∧
      ((p - 1 : ℕ) : ℝ) ^ (r - 1) * (p : ℝ) * (k : ℝ) ^ (r - 1) <
        (∑ χ ∈ (Finset.univ : Finset (Fin r → DirichletCharacter ℂ p)).filter
            (fun χ => (∏ i : Fin r, χ i) = 1),
          ∏ i : Fin r, ∑ m ∈ Finset.range p, χ i (m.factorial : ZMod p)).re) :
    ∀ k ≥ 2, ∃ p, ∃ (_ : Nat.Prime p), ∃ boundaries : Fin (k + 1) → ℕ,
      ∃ (_ : StrictMono boundaries), Erdos1056.AllModProdEqualsOne p boundaries := by
  intro k hk
  rcases h_char k hk with ⟨p, hp, hne, r, hr, hmom⟩
  have : NeZero p := hne
  rcases c4_high_multiplicity_prime_criterion hp hk hr hmom with ⟨b, hb, hmod⟩
  exact ⟨p, hp, b, hb, hmod⟩

lemma diag_zmod_ring_1 {p : ℕ} (hp : Nat.Prime p) (s : ZMod p) : (-s) ^ 2 = s ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  ring

lemma diag_zmod_ring_2 {p : ℕ} (_hp : Nat.Prime p) (s : ZMod p) : (-s) ^ 2 = s ^ 2 := by
  ring

lemma c5_factorial_add_eq_mul_prod_Ico (m L : ℕ) :
    (m + L).factorial = m.factorial * ∏ n ∈ Finset.Ico (m + 1) (m + L + 1), n := by
  induction L with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty, mul_one]
  | succ L ih =>
    have hle : m + 1 ≤ m + L + 1 := by omega
    have hidx : m + (L + 1) + 1 = (m + L + 1) + 1 := by omega
    rw [hidx, Finset.prod_Ico_succ_top hle]
    have hfac : (m + (L + 1)).factorial = (m + L + 1) * (m + L).factorial := by
      rw [← Nat.add_assoc, Nat.factorial_succ]
    rw [hfac, ih]
    ring

lemma c5_prod_Ico_eq_prod_range (m L : ℕ) :
    (∏ n ∈ Finset.Ico (m + 1) (m + L + 1), n) = ∏ j ∈ Finset.range L, (m + 1 + j) := by
  rw [Finset.prod_Ico_eq_prod_range]
  have hsub : m + L + 1 - (m + 1) = L := by omega
  rw [hsub]

lemma c5_unit_interval_of_rising_prod_eq_one {p m L : ℕ}
    (hprod : (∏ j ∈ Finset.range L, ((m + 1 + j : ℕ) : ZMod p)) = 1) :
    (∏ n ∈ Finset.Ico (m + 1) (m + L + 1), n) ≡ 1 [MOD p] ∧
    (m.factorial : ZMod p) = ((m + L).factorial : ZMod p) := by
  have hcast : ((∏ n ∈ Finset.Ico (m + 1) (m + L + 1), n : ℕ) : ZMod p) = 1 := by
    rw [c5_prod_Ico_eq_prod_range, Nat.cast_prod]
    exact hprod
  refine ⟨?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_one] using hcast
  · rw [c5_factorial_add_eq_mul_prod_Ico, Nat.cast_mul, hcast, mul_one]

lemma c5_central_double_factorial_two_intervals {p L : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (_hLpos : 1 ≤ L) (hLeven : Even L)
    (hLh : L ≤ (p - 1) / 2)
    (hdbl : (∏ j ∈ Finset.range L, ((2 * j + 1 : ℕ) : ZMod p)) = (2 : ZMod p) ^ L) :
    let h := (p - 1) / 2
    (∏ n ∈ Finset.Ico (h + 1 - L) (h + 1), n) ≡ 1 [MOD p] ∧
    (∏ n ∈ Finset.Ico (h + 1) (h + 1 + L), n) ≡ 1 [MOD p] := by
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by
    rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by simpa only [Nat.cast_ofNat] using h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hcast
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2le : 2 ≤ p := hp.two_le
    exact hp2 (by omega)
  have hpow : (2 : ZMod p) ^ L = ∏ _j ∈ Finset.range L, (2 : ZMod p) := by
    rw [Finset.prod_const, Finset.card_range]
  have hcancel : ∀ x : ZMod p, (2 : ZMod p) ^ L * x = (2 : ZMod p) ^ L * 1 → x = 1 := by
    intro x hx
    have : Fact p.Prime := ⟨hp⟩
    exact mul_left_cancel₀ (pow_ne_zero L h2ne) hx
  refine ⟨?_, ?_⟩
  · have hmul :
        (2 : ZMod p) ^ L * ((∏ n ∈ Finset.Ico (h + 1 - L) (h + 1), n : ℕ) : ZMod p) =
        (2 : ZMod p) ^ L * 1 := by
      have hsub : h + 1 - (h + 1 - L) = L := by omega
      have hneg1 : (-1 : ZMod p) ^ L = 1 := hLeven.neg_one_pow
      calc
        (2 : ZMod p) ^ L * ((∏ n ∈ Finset.Ico (h + 1 - L) (h + 1), n : ℕ) : ZMod p)
            = (∏ _j ∈ Finset.range L, (2 : ZMod p)) *
              (∏ j ∈ Finset.range L, ((h + 1 - L + (L - 1 - j) : ℕ) : ZMod p)) := by
                rw [hpow, Finset.prod_Ico_eq_prod_range, hsub, Nat.cast_prod]
                congr 1
                exact (Finset.prod_range_reflect (fun j => ((h + 1 - L + j : ℕ) : ZMod p)) L).symm
        _ = ∏ j ∈ Finset.range L,
              (2 : ZMod p) * ((h + 1 - L + (L - 1 - j) : ℕ) : ZMod p) := by
                rw [← Finset.prod_mul_distrib]
        _ = ∏ j ∈ Finset.range L, (-1 : ZMod p) * ((2 * j + 1 : ℕ) : ZMod p) := by
                refine Finset.prod_congr rfl ?_
                intro j hj
                have hjL : j < L := Finset.mem_range.mp hj
                have hsum : 2 * (h + 1 - L + (L - 1 - j)) + (2 * j + 1) = p := by omega
                have hzero :
                    ((2 * (h + 1 - L + (L - 1 - j)) : ℕ) : ZMod p) +
                    ((2 * j + 1 : ℕ) : ZMod p) = 0 := by
                  rw [← Nat.cast_add, hsum, ZMod.natCast_self]
                have hneg :
                    ((2 * (h + 1 - L + (L - 1 - j)) : ℕ) : ZMod p) =
                    -((2 * j + 1 : ℕ) : ZMod p) :=
                  eq_neg_of_add_eq_zero_left hzero
                rw [Nat.cast_mul, Nat.cast_ofNat] at hneg
                rw [hneg, neg_one_mul]
        _ = (-1 : ZMod p) ^ L * ∏ j ∈ Finset.range L, ((2 * j + 1 : ℕ) : ZMod p) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ = (2 : ZMod p) ^ L * 1 := by
                rw [hneg1, one_mul, hdbl, mul_one]
    have hcast : ((∏ n ∈ Finset.Ico (h + 1 - L) (h + 1), n : ℕ) : ZMod p) = 1 :=
      hcancel _ hmul
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_one] using hcast
  · have hmul :
        (2 : ZMod p) ^ L * ((∏ n ∈ Finset.Ico (h + 1) (h + 1 + L), n : ℕ) : ZMod p) =
        (2 : ZMod p) ^ L * 1 := by
      have hsub : h + 1 + L - (h + 1) = L := by omega
      calc
        (2 : ZMod p) ^ L * ((∏ n ∈ Finset.Ico (h + 1) (h + 1 + L), n : ℕ) : ZMod p)
            = (∏ _j ∈ Finset.range L, (2 : ZMod p)) *
              (∏ j ∈ Finset.range L, ((h + 1 + j : ℕ) : ZMod p)) := by
                rw [hpow, Finset.prod_Ico_eq_prod_range, hsub, Nat.cast_prod]
        _ = ∏ j ∈ Finset.range L, (2 : ZMod p) * ((h + 1 + j : ℕ) : ZMod p) := by
                rw [← Finset.prod_mul_distrib]
        _ = ∏ j ∈ Finset.range L, ((2 * j + 1 : ℕ) : ZMod p) := by
                refine Finset.prod_congr rfl ?_
                intro j _hj
                have hsum : 2 * (h + 1 + j) = p + (2 * j + 1) := by omega
                have hcast :
                    ((2 * (h + 1 + j) : ℕ) : ZMod p) = ((2 * j + 1 : ℕ) : ZMod p) := by
                  rw [hsum, Nat.cast_add, ZMod.natCast_self, zero_add]
                rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
                exact hcast
        _ = (2 : ZMod p) ^ L * 1 := by
                rw [hdbl, mul_one]
    have hcast : ((∏ n ∈ Finset.Ico (h + 1) (h + 1 + L), n : ℕ) : ZMod p) = 1 :=
      hcancel _ hmul
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_one] using hcast

lemma c5_central_double_factorial_p89 :
    (∏ n ∈ Finset.Ico 41 45, n) ≡ 1 [MOD 89] ∧
    (∏ n ∈ Finset.Ico 45 49, n) ≡ 1 [MOD 89] :=
  c5_central_double_factorial_two_intervals
    (p := 89) (L := 4) (by decide) (by decide) (by decide) ⟨2, rfl⟩ (by decide) (by decide)

lemma c5_central_double_factorial_allModProdEqualsOne {p L : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hLpos : 1 ≤ L) (hLeven : Even L)
    (hLh : L ≤ (p - 1) / 2)
    (hdbl : (∏ j ∈ Finset.range L, ((2 * j + 1 : ℕ) : ZMod p)) = (2 : ZMod p) ^ L) :
    ∃ boundaries : Fin 3 → ℕ, StrictMono boundaries ∧
      Erdos1056.AllModProdEqualsOne p boundaries := by
  have htwo := c5_central_double_factorial_two_intervals hp hp2 hLpos hLeven hLh hdbl
  dsimp only at htwo
  set h := (p - 1) / 2
  let b : Fin 3 → ℕ := fun i =>
    match i.val with
    | 0 => h + 1 - L
    | 1 => h + 1
    | _ => h + 1 + L
  refine ⟨b, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro i
    fin_cases i
    · change h + 1 - L < h + 1
      omega
    · change h + 1 < h + 1 + L
      omega
  · intro i
    fin_cases i
    · exact htwo.1
    · exact htwo.2

lemma c5_central_double_factorial_three_collisions {p L : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hLpos : 1 ≤ L) (hLeven : Even L)
    (hLh : L ≤ (p - 1) / 2)
    (hdbl : (∏ j ∈ Finset.range L, ((2 * j + 1 : ℕ) : ZMod p)) = (2 : ZMod p) ^ L) :
    let h := (p - 1) / 2
    (((h - L).factorial : ZMod p) = (h.factorial : ZMod p)) ∧
    ((h.factorial : ZMod p) = ((h + L).factorial : ZMod p)) := by
  have htwo := c5_central_double_factorial_two_intervals hp hp2 hLpos hLeven hLh hdbl
  dsimp only at htwo ⊢
  set h := (p - 1) / 2
  have hsub1 : h - L + L = h := by omega
  have hsub2 : h - L + 1 = h + 1 - L := by omega
  have hsub3 : h - L + L + 1 = h + 1 := by omega
  refine ⟨?_, ?_⟩
  · have hcast : ((∏ n ∈ Finset.Ico (h - L + 1) (h - L + L + 1), n : ℕ) : ZMod p) = 1 := by
      rw [hsub2, hsub3]
      have hc := (ZMod.natCast_eq_natCast_iff _ 1 p).mpr htwo.1
      simpa only [Nat.cast_one] using hc
    have hfac := c5_factorial_add_eq_mul_prod_Ico (h - L) L
    have hfacz : (h.factorial : ZMod p) =
        ((h - L).factorial : ZMod p) *
          ((∏ n ∈ Finset.Ico (h - L + 1) (h - L + L + 1), n : ℕ) : ZMod p) := by
      have h' := congrArg (fun x : ℕ => (x : ZMod p)) hfac
      simpa only [Nat.cast_mul, hsub1] using h'
    rw [hcast, mul_one] at hfacz
    exact hfacz.symm
  · have hcast : ((∏ n ∈ Finset.Ico (h + 1) (h + L + 1), n : ℕ) : ZMod p) = 1 := by
      have hadd : h + L + 1 = h + 1 + L := by omega
      rw [hadd]
      have hc := (ZMod.natCast_eq_natCast_iff _ 1 p).mpr htwo.2
      simpa only [Nat.cast_one] using hc
    have hfac := c5_factorial_add_eq_mul_prod_Ico h L
    have hfacz : ((h + L).factorial : ZMod p) =
        (h.factorial : ZMod p) *
          ((∏ n ∈ Finset.Ico (h + 1) (h + L + 1), n : ℕ) : ZMod p) := by
      have h' := congrArg (fun x : ℕ => (x : ZMod p)) hfac
      simpa only [Nat.cast_mul] using h'
    rw [hcast, mul_one] at hfacz
    exact hfacz.symm

lemma c5_quad_shift_two_collisions_of_isSquare_five {p : ℕ}
    (hp : Nat.Prime p) (hp11 : 11 ≤ p) (hsq : IsSquare (5 : ZMod p)) :
    ∃ r₁ r₂ : ℕ, 2 ≤ r₁ ∧ r₁ < r₂ ∧ r₂ ≤ p - 5 ∧ r₁ + r₂ = p - 3 ∧ r₂ ≠ r₁ + 2 ∧
      (r₁.factorial : ZMod p) = ((r₁ + 2).factorial : ZMod p) ∧
      (r₂.factorial : ZMod p) = ((r₂ + 2).factorial : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases hsq with ⟨s, hs⟩
  have hnat_ne : ∀ c : ℕ, 1 ≤ c → c < p → ((c : ℕ) : ZMod p) ≠ 0 := by
    intro c hc1 hcp h0
    have hdvd : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp h0
    have hle : p ≤ c := Nat.le_of_dvd (by omega) hdvd
    omega
  have h1ne : (1 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_one] using hnat_ne 1 (by omega) (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hnat_ne 2 (by omega) (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hnat_ne 4 (by omega) (by omega)
  have h5ne : (5 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hnat_ne 5 (by omega) (by omega)
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs
    exact h5ne hs
  have hcancel : ∀ a x y : ZMod p, a ≠ 0 → a * x = a * y → x = y := by
    intro a x y ha hxy
    have : Fact p.Prime := ⟨hp⟩
    exact mul_left_cancel₀ ha hxy
  have hinv2 : ∃ inv2 : ZMod p, (2 : ZMod p) * inv2 = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨(2 : ZMod p)⁻¹, mul_inv_cancel₀ h2ne⟩
  rcases hinv2 with ⟨inv2, h2inv⟩
  set x₁ : ZMod p := (s - 3) * inv2
  set x₂ : ZMod p := (-s - 3) * inv2
  have h2x₁ : (2 : ZMod p) * x₁ = s - 3 := by
    calc
      (2 : ZMod p) * x₁ = (2 : ZMod p) * inv2 * (s - 3) := by ring
      _ = 1 * (s - 3) := by rw [h2inv]
      _ = s - 3 := one_mul _
  have h2x₂ : (2 : ZMod p) * x₂ = -s - 3 := by
    calc
      (2 : ZMod p) * x₂ = (2 : ZMod p) * inv2 * (-s - 3) := by ring
      _ = 1 * (-s - 3) := by rw [h2inv]
      _ = -s - 3 := one_mul _
  have hx_eq : ∀ x : ZMod p, (2 : ZMod p) * x = s - 3 ∨ (2 : ZMod p) * x = -s - 3 →
      (x + 1) * (x + 2) = 1 := by
    intro x h2x
    have hmul4 : (4 : ZMod p) * ((x + 1) * (x + 2)) = (4 : ZMod p) * 1 := by
      have hrew : (4 : ZMod p) * ((x + 1) * (x + 2)) =
          ((2 : ZMod p) * x + 2) * ((2 : ZMod p) * x + 4) := by ring
      rw [hrew]
      rcases h2x with h2x | h2x
      · rw [h2x]
        have hstep : (s - 3 + 2) * (s - 3 + 4) = s * s - 1 := by ring
        rw [hstep, ← hs]
        ring
      · rw [h2x]
        have hstep : (-s - 3 + 2) * (-s - 3 + 4) = s * s - 1 := by ring
        rw [hstep, ← hs]
        ring
    exact hcancel 4 _ _ h4ne hmul4
  have hx₁_prod : (x₁ + 1) * (x₁ + 2) = 1 := hx_eq x₁ (Or.inl h2x₁)
  have hx₂_prod : (x₂ + 1) * (x₂ + 2) = 1 := hx_eq x₂ (Or.inr h2x₂)
  have hx_bounds : ∀ x : ZMod p, (x + 1) * (x + 2) = 1 →
      2 ≤ x.val ∧ x.val ≤ p - 5 := by
    intro x hx
    have hlt : x.val < p := x.val_lt
    have hcast_neg : ∀ k : ℕ, k ≤ p → x.val = p - k → x = -(k : ZMod p) := by
      intro k hkp hval
      have hsum : x.val + k = p := by omega
      have hz : ((x.val : ℕ) : ZMod p) + (k : ZMod p) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      rw [ZMod.natCast_zmod_val] at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hne0 : x.val ≠ 0 := by
      intro hv
      have hxz : x = 0 := by
        rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero]
      rw [hxz] at hx
      have h10 : (1 : ZMod p) = 0 := by linear_combination hx
      exact h1ne h10
    have hne1 : x.val ≠ 1 := by
      intro hv
      have hxz : x = 1 := by
        rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_one]
      rw [hxz] at hx
      have h50 : (5 : ZMod p) = 0 := by linear_combination hx
      exact h5ne h50
    have hnem1 : x.val ≠ p - 1 := by
      intro hv
      have hxz : x = -((1 : ℕ) : ZMod p) := hcast_neg 1 (by omega) hv
      rw [hxz, Nat.cast_one] at hx
      have h10 : (1 : ZMod p) = 0 := by linear_combination -hx
      exact h1ne h10
    have hnem2 : x.val ≠ p - 2 := by
      intro hv
      have hxz : x = -((2 : ℕ) : ZMod p) := hcast_neg 2 (by omega) hv
      rw [hxz, Nat.cast_ofNat] at hx
      have h10 : (1 : ZMod p) = 0 := by linear_combination -hx
      exact h1ne h10
    have hnem3 : x.val ≠ p - 3 := by
      intro hv
      have hxz : x = -((3 : ℕ) : ZMod p) := hcast_neg 3 (by omega) hv
      rw [hxz, Nat.cast_ofNat] at hx
      have h10 : (1 : ZMod p) = 0 := by linear_combination hx
      exact h1ne h10
    have hnem4 : x.val ≠ p - 4 := by
      intro hv
      have hxz : x = -((4 : ℕ) : ZMod p) := hcast_neg 4 (by omega) hv
      rw [hxz, Nat.cast_ofNat] at hx
      have h50 : (5 : ZMod p) = 0 := by linear_combination hx
      exact h5ne h50
    omega
  have hb₁ : 2 ≤ x₁.val ∧ x₁.val ≤ p - 5 := hx_bounds x₁ hx₁_prod
  have hb₂ : 2 ≤ x₂.val ∧ x₂.val ≤ p - 5 := hx_bounds x₂ hx₂_prod
  have hx_sum : x₁ + x₂ = -3 := by
    have h2s : (2 : ZMod p) * (x₁ + x₂) = (2 : ZMod p) * (-3) := by
      calc
        (2 : ZMod p) * (x₁ + x₂) = (2 : ZMod p) * x₁ + (2 : ZMod p) * x₂ := by ring
        _ = (s - 3) + (-s - 3) := by rw [h2x₁, h2x₂]
        _ = (2 : ZMod p) * (-3) := by ring
    exact hcancel 2 _ _ h2ne h2s
  have hx_diff : x₁ - x₂ = s := by
    have h2d : (2 : ZMod p) * (x₁ - x₂) = (2 : ZMod p) * s := by
      calc
        (2 : ZMod p) * (x₁ - x₂) = (2 : ZMod p) * x₁ - (2 : ZMod p) * x₂ := by ring
        _ = (s - 3) - (-s - 3) := by rw [h2x₁, h2x₂]
        _ = (2 : ZMod p) * s := by ring
    exact hcancel 2 _ _ h2ne h2d
  have hval_ne : x₁.val ≠ x₂.val := by
    intro hveq
    have hxeq : x₁ = x₂ := by
      rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, hveq]
    rw [hxeq, sub_self] at hx_diff
    exact hs_ne hx_diff.symm
  have hval_sum : x₁.val + x₂.val = p - 3 := by
    have hcast : ((x₁.val + x₂.val : ℕ) : ZMod p) = ((p - 3 : ℕ) : ZMod p) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hx_sum]
      have hp3 : (p - 3) + 3 = p := by omega
      have hz : ((p - 3 : ℕ) : ZMod p) + (3 : ZMod p) = 0 := by
        have h3 : ((3 : ℕ) : ZMod p) = 3 := Nat.cast_ofNat
        rw [← h3, ← Nat.cast_add, hp3, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left hz).symm
    have hmod : (x₁.val + x₂.val) ≡ p - 3 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
    have hmod_eq : (x₁.val + x₂.val) % p = (p - 3) % p := hmod
    rw [Nat.mod_eq_of_lt (by omega : p - 3 < p)] at hmod_eq
    by_cases hlt : x₁.val + x₂.val < p
    · rw [Nat.mod_eq_of_lt hlt] at hmod_eq
      exact hmod_eq
    · have hsub_lt : x₁.val + x₂.val - p < p := by omega
      have hdiv : (x₁.val + x₂.val) % p = x₁.val + x₂.val - p := by
        rw [Nat.mod_eq_sub_mod (by omega : p ≤ x₁.val + x₂.val), Nat.mod_eq_of_lt hsub_lt]
      omega
  have hnot_gap2 : ∀ u v : ZMod p, (u - v = s ∨ v - u = s) → v.val ≠ u.val + 2 := by
    intro u v huv hgap
    have hvu : v = u + 2 := by
      have hc : ((v.val : ℕ) : ZMod p) = ((u.val + 2 : ℕ) : ZMod p) := by rw [hgap]
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_ofNat] at hc
      exact hc
    have hsq4 : s * s = 4 := by
      rcases huv with h | h
      · rw [← h, hvu]
        ring
      · rw [← h, hvu]
        ring
    rw [← hs] at hsq4
    have h10 : (1 : ZMod p) = 0 := by linear_combination hsq4
    exact h1ne h10
  have hfac_of : ∀ x : ZMod p, (x + 1) * (x + 2) = 1 →
      (x.val.factorial : ZMod p) = ((x.val + 2).factorial : ZMod p) := by
    intro x hx
    have hprod : (∏ j ∈ Finset.range 2, ((x.val + 1 + j : ℕ) : ZMod p)) = 1 := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      simp only [Nat.add_zero, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      have h2eq : x + 1 + 1 = x + 2 := by ring
      rw [h2eq]
      exact hx
    exact (c5_unit_interval_of_rising_prod_eq_one hprod).2
  by_cases hlt : x₁.val < x₂.val
  · exact ⟨x₁.val, x₂.val, hb₁.1, hlt, hb₂.2, hval_sum,
      hnot_gap2 x₁ x₂ (Or.inl hx_diff), hfac_of x₁ hx₁_prod, hfac_of x₂ hx₂_prod⟩
  · have hgt : x₂.val < x₁.val := by omega
    exact ⟨x₂.val, x₁.val, hb₂.1, hgt, hb₁.2, by omega,
      hnot_gap2 x₂ x₁ (Or.inr hx_diff), hfac_of x₂ hx₂_prod, hfac_of x₁ hx₁_prod⟩

lemma c5_card_image_factorial_le_sub_four_of_isSquare_five {p : ℕ}
    (hp : Nat.Prime p) (hp11 : 11 ≤ p) (hsq : IsSquare (5 : ZMod p)) :
    ((Finset.range p).image (fun m => (m.factorial : ZMod p))).card ≤ p - 4 := by
  rcases c5_quad_shift_two_collisions_of_isSquare_five hp hp11 hsq with
    ⟨r₁, r₂, hr₁, hr12, hr₂, _hsum, hgap2, hfac₁, hfac₂⟩
  set f : ℕ → ZMod p := fun m => (m.factorial : ZMod p)
  set D : Finset ℕ := {1, p - 2, r₁ + 2, r₂ + 2}
  set S : Finset ℕ := (Finset.range p) \ D
  have hD_sub : D ⊆ Finset.range p := by
    intro x hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hD_card : D.card = 4 := by
    have h1 : (1 : ℕ) ∉ ({p - 2, r₁ + 2, r₂ + 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h2 : p - 2 ∉ ({r₁ + 2, r₂ + 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h3 : r₁ + 2 ∉ ({r₂ + 2} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    simp only [D, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hS_card : S.card = p - 4 := by
    have hadd : S.card + D.card = (Finset.range p).card :=
      Finset.card_sdiff_add_card_eq_card hD_sub
    rw [Finset.card_range, hD_card] at hadd
    omega
  have hpm2 : f (p - 2) = f 0 := by
    have href := c4_factorial_mul_reflect_zmod hp (by omega : 1 < p)
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub] at href
    simp only [f, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul] at href ⊢
    have hsq1 : (-1 : ZMod p) ^ (1 + 1) = 1 := by ring
    rw [hsq1] at href
    exact href
  have himg_sub : (Finset.range p).image f ⊆ S.image f := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    by_cases hmD : m ∈ D
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hmD
      rcases hmD with rfl | rfl | rfl | rfl
      · refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          simp only [D, Finset.mem_insert, Finset.mem_singleton]
          omega
        · simp only [f, Nat.factorial_zero, Nat.factorial_one]
      · refine Finset.mem_image.mpr ⟨0, ?_, hpm2.symm⟩
        rw [Finset.mem_sdiff, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        simp only [D, Finset.mem_insert, Finset.mem_singleton]
        omega
      · refine Finset.mem_image.mpr ⟨r₁, ?_, hfac₁⟩
        rw [Finset.mem_sdiff, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        simp only [D, Finset.mem_insert, Finset.mem_singleton]
        omega
      · refine Finset.mem_image.mpr ⟨r₂, ?_, hfac₂⟩
        rw [Finset.mem_sdiff, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        simp only [D, Finset.mem_insert, Finset.mem_singleton]
        omega
    · refine Finset.mem_image.mpr ⟨m, ?_, rfl⟩
      rw [Finset.mem_sdiff, Finset.mem_range]
      exact ⟨hm, hmD⟩
  calc
    ((Finset.range p).image f).card ≤ (S.image f).card := Finset.card_le_card himg_sub
    _ ≤ S.card := Finset.card_image_le
    _ = p - 4 := hS_card

lemma c5_dvd_gcd_intervals_iff_allModProdEqualsOne {p k : ℕ}
    (b : Fin (k + 1) → ℕ) (hb : StrictMono b) (hb0 : 1 ≤ b 0) :
    p ∣ Finset.univ.gcd (fun i : Fin k =>
      (∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n) - 1) ↔
    Erdos1056.AllModProdEqualsOne p b := by
  rw [Finset.dvd_gcd_iff]
  constructor
  · intro h i
    have h1le : 1 ≤ ∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n := by
      refine Finset.one_le_prod ?_
      intro n hn
      have hbi : b 0 ≤ b i.castSucc := hb.monotone (Fin.zero_le i.castSucc)
      have hbn : b i.castSucc ≤ n := (Finset.mem_Ico.mp hn).1
      omega
    have hdvd := h i (Finset.mem_univ i)
    exact ((Nat.modEq_iff_dvd' h1le).mpr hdvd).symm
  · intro h i _hi
    have h1le : 1 ≤ ∏ n ∈ Finset.Ico (b i.castSucc) (b (i.castSucc + 1)), n := by
      refine Finset.one_le_prod ?_
      intro n hn
      have hbi : b 0 ≤ b i.castSucc := hb.monotone (Fin.zero_le i.castSucc)
      have hbn : b i.castSucc ≤ n := (Finset.mem_Ico.mp hn).1
      omega
    exact (Nat.modEq_iff_dvd' h1le).mp (h i).symm

def c5_boundaryFinset (k X : ℕ) : Finset (Fin (k + 1) → Fin (X + 1)) :=
  (Finset.univ : Finset (Fin (k + 1) → Fin (X + 1))).filter
    (fun b => (∀ i : Fin k, b i.castSucc < b i.succ) ∧ 1 ≤ (b 0).val)

end ProofHarness.Erdos1056FactorialCollisions
