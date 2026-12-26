-- Concrete 0-sorry preflight smoke checks for Challenge.lean.
-- Stitched after Challenge.lean by scripts/preflight_challenge.py to verify
-- that definitions match standard mathematical expectations before Cycle 1.

lemma test_561_gt_one : 1 < 561 := by norm_num

lemma test_561_composite : ¬ Nat.Prime 561 := by norm_num

lemma test_561_factorization : 3 * 11 * 17 = 561 := by norm_num

lemma test_561_korselt_divisibility :
    (3 - 1) ∣ (561 - 1) ∧ (11 - 1) ∣ (561 - 1) ∧ (17 - 1) ∣ (561 - 1) := by
  norm_num

lemma test_561_fermat_base2 : 2 ^ 560 ≡ 1 [MOD 561] := by
  have h80 : 2 ^ 80 ≡ 1 [MOD 561] := by
    rw [Nat.ModEq]
    norm_num
  have hpow : (2 ^ 80) ^ 7 ≡ 1 ^ 7 [MOD 561] := h80.pow 7
  rw [show (560 : ℕ) = 80 * 7 by norm_num, pow_mul]
  simpa only [one_pow] using hpow

lemma test_isKorselt_unfold :
    IsKorselt 561 ↔ 1 < 561 ∧ Squarefree 561 ∧ ∀ p : ℕ, p.Prime → p ∣ 561 → (p - 1) ∣ (561 - 1) :=
  Iff.rfl
