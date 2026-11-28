import Mathlib

/-!
# Sylvester–Schur Theorem (Standalone Elementary Lean 4 Proof)

A self-contained, unconditional, `0 sorry` Lean 4 formalization of the **Sylvester–Schur theorem**:
for all positive integers `k` and `n` with `2 * k ≤ n`, the binomial coefficient `Nat.choose n k`
has a prime divisor `p > k`.

- **Dependencies:** `Mathlib` only (zero harness dependencies).
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `native_decide`).
- **Method:** Pure `ℕ` arithmetic via a mod-6 multinomial primorial bound (`P(x)^2 ≤ 12^x`),
  Kummer's `√n` prime-power split, and kernel-verified finite prime checks.
- **Provenance:** Extracted & standalone-verified from the `erdos699` autonomous proving campaign
  (`78` minimal dependency declarations).
-/

set_option linter.unusedVariables false
open scoped Classical

namespace ProofHarness.SylvesterSchur

def c6_primeCountLt (i : ℕ) : ℕ :=
  ((Finset.range i).filter Nat.Prime).card

lemma c40_eq_prod_prime_pow_padicValNat (a M : ℕ) (ha : 0 < a)
    (hsmooth : ∀ p, p.Prime → p ∣ a → p < M) :
    a = ∏ p ∈ (Finset.range M).filter Nat.Prime, p ^ padicValNat p a := by
  have h1 := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt ha)
  rw [Finsupp.prod] at h1
  have hsub : a.factorization.support ⊆ (Finset.range M).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hsmooth p hp.1 hp.2.1), hp.1⟩
  have hzero : ∀ p ∈ (Finset.range M).filter Nat.Prime, p ∉ a.factorization.support →
      p ^ a.factorization p = 1 := by
    intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  calc
    a = ∏ p ∈ a.factorization.support, p ^ a.factorization p := h1.symm
    _ = ∏ p ∈ (Finset.range M).filter Nat.Prime, p ^ a.factorization p :=
          Finset.prod_subset hsub hzero
    _ = ∏ p ∈ (Finset.range M).filter Nat.Prime, p ^ padicValNat p a := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [Nat.factorization_def a (Finset.mem_filter.mp hp).2]

def c43_M (m : ℕ) : ℕ := (6 * m).choose (3 * m) * (3 * m).choose m

def c43_M1 (m : ℕ) : ℕ := (6 * m + 1).choose (3 * m) * (3 * m + 1).choose (m + 1)

def c43_M5 (m : ℕ) : ℕ := (6 * m + 5).choose (3 * m + 2) * (3 * m + 3).choose (m + 1)

lemma c43_M_mul_fact (m : ℕ) :
    c43_M m * ((3 * m).factorial * (2 * m).factorial * m.factorial) = (6 * m).factorial := by
  unfold c43_M
  have h1 : (3 * m).choose m * m.factorial * (2 * m).factorial = (3 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    rwa [show 3 * m - m = 2 * m by omega] at h
  have h2 : (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial = (6 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
    rwa [show 6 * m - 3 * m = 3 * m by omega] at h
  calc (6 * m).choose (3 * m) * (3 * m).choose m *
        ((3 * m).factorial * (2 * m).factorial * m.factorial)
      = (6 * m).choose (3 * m) * (3 * m).factorial *
        ((3 * m).choose m * m.factorial * (2 * m).factorial) := by ring
    _ = (6 * m).choose (3 * m) * (3 * m).factorial * (3 * m).factorial := by rw [h1]
    _ = (6 * m).factorial := h2

lemma c43_M1_mul_fact (m : ℕ) :
    c43_M1 m * ((3 * m).factorial * (2 * m).factorial * (m + 1).factorial) = (6 * m + 1).factorial := by
  unfold c43_M1
  have h1 : (3 * m + 1).choose (m + 1) * (m + 1).factorial * (2 * m).factorial = (3 * m + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * m + 1 by omega)
    rwa [show 3 * m + 1 - (m + 1) = 2 * m by omega] at h
  have h2 : (6 * m + 1).choose (3 * m) * (3 * m).factorial * (3 * m + 1).factorial = (6 * m + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m + 1 by omega)
    rwa [show 6 * m + 1 - 3 * m = 3 * m + 1 by omega] at h
  calc (6 * m + 1).choose (3 * m) * (3 * m + 1).choose (m + 1) *
        ((3 * m).factorial * (2 * m).factorial * (m + 1).factorial)
      = (6 * m + 1).choose (3 * m) * (3 * m).factorial *
        ((3 * m + 1).choose (m + 1) * (m + 1).factorial * (2 * m).factorial) := by ring
    _ = (6 * m + 1).choose (3 * m) * (3 * m).factorial * (3 * m + 1).factorial := by rw [h1]
    _ = (6 * m + 1).factorial := h2

lemma c43_M5_mul_fact (m : ℕ) :
    c43_M5 m * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial) = (6 * m + 5).factorial := by
  unfold c43_M5
  have h1 : (3 * m + 3).choose (m + 1) * (m + 1).factorial * (2 * m + 2).factorial = (3 * m + 3).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * m + 3 by omega)
    rwa [show 3 * m + 3 - (m + 1) = 2 * m + 2 by omega] at h
  have h2 : (6 * m + 5).choose (3 * m + 2) * (3 * m + 2).factorial * (3 * m + 3).factorial = (6 * m + 5).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 3 * m + 2 ≤ 6 * m + 5 by omega)
    rwa [show 6 * m + 5 - (3 * m + 2) = 3 * m + 3 by omega] at h
  calc (6 * m + 5).choose (3 * m + 2) * (3 * m + 3).choose (m + 1) *
        ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial)
      = (6 * m + 5).choose (3 * m + 2) * (3 * m + 2).factorial *
        ((3 * m + 3).choose (m + 1) * (m + 1).factorial * (2 * m + 2).factorial) := by ring
    _ = (6 * m + 5).choose (3 * m + 2) * (3 * m + 2).factorial * (3 * m + 3).factorial := by rw [h1]
    _ = (6 * m + 5).factorial := h2

lemma c43_M_succ_mul (m : ℕ) :
    c43_M (m + 1) * (m + 1) ^ 2 = c43_M m * (12 * (6 * m + 5) * (6 * m + 1)) := by
  have h1 := c43_M_mul_fact m
  have h2 := c43_M_mul_fact (m + 1)
  have hf6 : (6 * (m + 1)).factorial =
      (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) *
        (6 * m).factorial := by
    rw [show 6 * (m + 1) = (6 * m + 5) + 1 by omega, Nat.factorial_succ]
    rw [show 6 * m + 5 = (6 * m + 4) + 1 by omega, Nat.factorial_succ]
    rw [show 6 * m + 4 = (6 * m + 3) + 1 by omega, Nat.factorial_succ]
    rw [show 6 * m + 3 = (6 * m + 2) + 1 by omega, Nat.factorial_succ]
    rw [show 6 * m + 2 = (6 * m + 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.factorial_succ]; ring
  have hf3 : (3 * (m + 1)).factorial =
      (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
    rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Nat.factorial_succ]
    rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.factorial_succ]; ring
  have hf2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.factorial_succ]; ring
  have hf1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hpos : 0 < 2 * (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (2 * m + 1) *
      ((3 * m).factorial * (2 * m).factorial * m.factorial) := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc c43_M (m + 1) * (m + 1) ^ 2 *
        (2 * (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (2 * m + 1) *
          ((3 * m).factorial * (2 * m).factorial * m.factorial))
      = c43_M (m + 1) * ((3 * (m + 1)).factorial * (2 * (m + 1)).factorial * (m + 1).factorial) := by
          rw [hf3, hf2, hf1]; ring
    _ = (6 * (m + 1)).factorial := h2
    _ = (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) *
          (c43_M m * ((3 * m).factorial * (2 * m).factorial * m.factorial)) := by
          rw [hf6, h1]
    _ = c43_M m * (12 * (6 * m + 5) * (6 * m + 1)) *
        (2 * (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (2 * m + 1) *
          ((3 * m).factorial * (2 * m).factorial * m.factorial)) := by ring

lemma c43_M_le (m : ℕ) : c43_M m ≤ 432 ^ m := by
  induction m with
  | zero => simp [c43_M]
  | succ m ih =>
    have hmul := c43_M_succ_mul m
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc c43_M (m + 1) * (m + 1) ^ 2
        = c43_M m * (12 * (6 * m + 5) * (6 * m + 1)) := hmul
      _ ≤ 432 ^ m * (432 * (m + 1) ^ 2) := by
          apply Nat.mul_le_mul ih
          nlinarith
      _ = 432 ^ (m + 1) * (m + 1) ^ 2 := by ring

lemma c43_M1_le (m : ℕ) : c43_M1 m ≤ 6 * 432 ^ m := by
  have h1 := c43_M_mul_fact m
  have h2 := c43_M1_mul_fact m
  have heq : c43_M1 m * (m + 1) = c43_M m * (6 * m + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (3 * m).factorial * (2 * m).factorial * m.factorial by positivity)
    calc c43_M1 m * (m + 1) * ((3 * m).factorial * (2 * m).factorial * m.factorial)
        = c43_M1 m * ((3 * m).factorial * (2 * m).factorial * (m + 1).factorial) := by
            rw [Nat.factorial_succ]; ring
      _ = (6 * m + 1).factorial := h2
      _ = (6 * m + 1) * (6 * m).factorial := Nat.factorial_succ (6 * m)
      _ = (6 * m + 1) * (c43_M m * ((3 * m).factorial * (2 * m).factorial * m.factorial)) := by rw [h1]
      _ = c43_M m * (6 * m + 1) * ((3 * m).factorial * (2 * m).factorial * m.factorial) := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m + 1 by omega)
  calc c43_M1 m * (m + 1) = c43_M m * (6 * m + 1) := heq
    _ ≤ 432 ^ m * (6 * (m + 1)) := Nat.mul_le_mul (c43_M_le m) (by omega)
    _ = 6 * 432 ^ m * (m + 1) := by ring

lemma c43_M5_le (m : ℕ) : c43_M5 m ≤ 216 * 432 ^ m := by
  have h1 := c43_M5_mul_fact m
  have h2 := c43_M_mul_fact (m + 1)
  have hpos : 0 < (3 * m + 3) * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial) := by
    positivity
  have heq : 2 * c43_M5 m = c43_M (m + 1) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc 2 * c43_M5 m * ((3 * m + 3) * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial))
        = (6 * m + 6) * (c43_M5 m * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial)) := by ring
      _ = (6 * m + 5 + 1) * (6 * m + 5).factorial := by rw [h1]
      _ = (6 * m + 5 + 1).factorial := (Nat.factorial_succ (6 * m + 5)).symm
      _ = (6 * (m + 1)).factorial := by congr 1
      _ = c43_M (m + 1) * ((3 * (m + 1)).factorial * (2 * (m + 1)).factorial * (m + 1).factorial) := h2.symm
      _ = c43_M (m + 1) * ((3 * m + 3) * ((3 * m + 2).factorial * (2 * m + 2).factorial * (m + 1).factorial)) := by
          have hf3 : (3 * (m + 1)).factorial = (3 * m + 3) * (3 * m + 2).factorial := by
            rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Nat.factorial_succ]
          rw [hf3, show 2 * (m + 1) = 2 * m + 2 by omega]; ring
  have hM := c43_M_le (m + 1)
  rw [pow_succ'] at hM
  omega

lemma c43_div_add_div_add_div_le (a b c d : ℕ) :
    a / d + b / d + c / d ≤ (a + b + c) / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    rw [Nat.le_div_iff_mul_le hdpos]
    have h1 := Nat.div_mul_le_self a d
    have h2 := Nat.div_mul_le_self b d
    have h3 := Nat.div_mul_le_self c d
    nlinarith

lemma c43_div_le_of_lt_succ_mul (a p k : ℕ) (hp : 0 < p) (h : a < (k + 1) * p) : a / p ≤ k := by
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).2 h)

lemma c43_prime_dvd_M1 (m p : ℕ) (hp : p.Prime) (hlo : m + 1 < p) (hhi : p ≤ 6 * m + 1) :
    p ∣ c43_M1 m := by
  have : Fact p.Prime := ⟨hp⟩
  have hM1_ne : c43_M1 m ≠ 0 := by
    have h := c43_M1_mul_fact m
    intro hz; rw [hz, zero_mul] at h
    exact (Nat.factorial_ne_zero _) h.symm
  have hval : padicValNat p (c43_M1 m) + padicValNat p (3 * m).factorial +
      padicValNat p (2 * m).factorial + padicValNat p (m + 1).factorial =
      padicValNat p (6 * m + 1).factorial := by
    have h := congrArg (padicValNat p) (c43_M1_mul_fact m)
    rw [padicValNat.mul hM1_ne (by positivity),
        padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
        padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h
    omega
  set K := Nat.log p (6 * m + 1) + 1
  have hf6 := padicValNat_factorial (p := p) (n := 6 * m + 1) (b := K) (Nat.lt_succ_self _)
  have hf3 := padicValNat_factorial (p := p) (n := 3 * m) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hf2 := padicValNat_factorial (p := p) (n := 2 * m) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hf1 := padicValNat_factorial (p := p) (n := m + 1) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hK1 : 1 ∈ Finset.Ico 1 K := by
    simp only [Finset.mem_Ico, le_refl, true_and, K]
    have : 1 ≤ Nat.log p (6 * m + 1) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hhi)
    omega
  have hstrict : (3 * m) / p ^ 1 + (2 * m) / p ^ 1 + (m + 1) / p ^ 1 < (6 * m + 1) / p ^ 1 := by
    simp only [pow_one]
    have h0 : (m + 1) / p = 0 := Nat.div_eq_of_lt hlo
    rw [h0, add_zero]
    by_cases h3 : 3 * m < p
    · have ha : (3 * m) / p = 0 := Nat.div_eq_of_lt h3
      have hb : (2 * m) / p = 0 := Nat.div_eq_of_lt (by omega)
      have hc : 1 ≤ (6 * m + 1) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
      omega
    · by_cases h2 : 2 * m < p
      · have ha : (3 * m) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
        have hb : (2 * m) / p = 0 := Nat.div_eq_of_lt h2
        have hc : 2 ≤ (6 * m + 1) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
        omega
      · by_cases h32 : 3 * m < 2 * p
        · have ha : (3 * m) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hb : (2 * m) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hc : 3 ≤ (6 * m + 1) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
          omega
        · have ha : (3 * m) / p ≤ 2 := c43_div_le_of_lt_succ_mul _ _ 2 hp.pos (by omega)
          have hb : (2 * m) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hc : 4 ≤ (6 * m + 1) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
          omega
  have hsum : ∑ k ∈ Finset.Ico 1 K, ((3 * m) / p ^ k + (2 * m) / p ^ k + (m + 1) / p ^ k) <
      ∑ k ∈ Finset.Ico 1 K, (6 * m + 1) / p ^ k := by
    apply Finset.sum_lt_sum
    · intro k _
      have := c43_div_add_div_add_div_le (3 * m) (2 * m) (m + 1) (p ^ k)
      rwa [show 3 * m + 2 * m + (m + 1) = 6 * m + 1 by omega] at this
    · exact ⟨1, hK1, hstrict⟩
  simp only [Finset.sum_add_distrib] at hsum
  have hvpos : 1 ≤ padicValNat p (c43_M1 m) := by omega
  by_contra hnd
  have hz := padicValNat.eq_zero_of_not_dvd hnd
  omega

lemma c43_prime_dvd_M5 (m p : ℕ) (hm : 1 ≤ m) (hp : p.Prime) (hlo : m + 1 < p)
    (hhi : p ≤ 6 * m + 5) : p ∣ c43_M5 m := by
  have : Fact p.Prime := ⟨hp⟩
  have hM5_ne : c43_M5 m ≠ 0 := by
    have h := c43_M5_mul_fact m
    intro hz; rw [hz, zero_mul] at h
    exact (Nat.factorial_ne_zero _) h.symm
  have hval : padicValNat p (c43_M5 m) + padicValNat p (3 * m + 2).factorial +
      padicValNat p (2 * m + 2).factorial + padicValNat p (m + 1).factorial =
      padicValNat p (6 * m + 5).factorial := by
    have h := congrArg (padicValNat p) (c43_M5_mul_fact m)
    rw [padicValNat.mul hM5_ne (by positivity),
        padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
        padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h
    omega
  set K := Nat.log p (6 * m + 5) + 1
  have hf6 := padicValNat_factorial (p := p) (n := 6 * m + 5) (b := K) (Nat.lt_succ_self _)
  have hf3 := padicValNat_factorial (p := p) (n := 3 * m + 2) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hf2 := padicValNat_factorial (p := p) (n := 2 * m + 2) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hf1 := padicValNat_factorial (p := p) (n := m + 1) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  have hK1 : 1 ∈ Finset.Ico 1 K := by
    simp only [Finset.mem_Ico, le_refl, true_and, K]
    have : 1 ≤ Nat.log p (6 * m + 5) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hhi)
    omega
  have hp_ne : p ≠ 2 * m + 2 := by
    intro heq
    have h2 : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  have hstrict : (3 * m + 2) / p ^ 1 + (2 * m + 2) / p ^ 1 + (m + 1) / p ^ 1 <
      (6 * m + 5) / p ^ 1 := by
    simp only [pow_one]
    have h0 : (m + 1) / p = 0 := Nat.div_eq_of_lt hlo
    rw [h0, add_zero]
    by_cases h3 : 3 * m + 2 < p
    · have ha : (3 * m + 2) / p = 0 := Nat.div_eq_of_lt h3
      have hb : (2 * m + 2) / p = 0 := Nat.div_eq_of_lt (by omega)
      have hc : 1 ≤ (6 * m + 5) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
      omega
    · by_cases h2 : 2 * m + 2 < p
      · have ha : (3 * m + 2) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
        have hb : (2 * m + 2) / p = 0 := Nat.div_eq_of_lt h2
        have hc : 2 ≤ (6 * m + 5) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
        omega
      · by_cases h32 : 3 * m + 2 < 2 * p
        · have ha : (3 * m + 2) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hb : (2 * m + 2) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hc : 3 ≤ (6 * m + 5) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
          omega
        · have ha : (3 * m + 2) / p ≤ 2 := c43_div_le_of_lt_succ_mul _ _ 2 hp.pos (by omega)
          have hb : (2 * m + 2) / p ≤ 1 := c43_div_le_of_lt_succ_mul _ _ 1 hp.pos (by omega)
          have hc : 4 ≤ (6 * m + 5) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
          omega
  have hsum : ∑ k ∈ Finset.Ico 1 K, ((3 * m + 2) / p ^ k + (2 * m + 2) / p ^ k + (m + 1) / p ^ k) <
      ∑ k ∈ Finset.Ico 1 K, (6 * m + 5) / p ^ k := by
    apply Finset.sum_lt_sum
    · intro k _
      have := c43_div_add_div_add_div_le (3 * m + 2) (2 * m + 2) (m + 1) (p ^ k)
      rwa [show 3 * m + 2 + (2 * m + 2) + (m + 1) = 6 * m + 5 by omega] at this
    · exact ⟨1, hK1, hstrict⟩
  simp only [Finset.sum_add_distrib] at hsum
  have hvpos : 1 ≤ padicValNat p (c43_M5 m) := by omega
  by_contra hnd
  have hz := padicValNat.eq_zero_of_not_dvd hnd
  omega

lemma c43_prod_primes_dvd_of_forall_dvd (S : Finset ℕ) (N : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hp a (Finset.mem_insert_self a s)
    have ha_d : a ∣ N := hd a (Finset.mem_insert_self a s)
    have hs_d : (∏ p ∈ s, p) ∣ N := ih (fun p hp' => hp p (Finset.mem_insert_of_mem hp'))
      (fun p hp' => hd p (Finset.mem_insert_of_mem hp'))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hps
      have hp_p : p.Prime := hp p (Finset.mem_insert_of_mem hps)
      have hne : a ≠ p := fun h => ha (h ▸ hps)
      exact (ha_p.coprime_iff_not_dvd).2 (fun h => hne ((hp_p.eq_one_or_self_of_dvd a h).resolve_left ha_p.ne_one))
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

lemma c43_primorial_split (a b : ℕ) (hab : a ≤ b) :
    ∏ p ∈ (Finset.Iic b).filter Nat.Prime, p =
      (∏ p ∈ (Finset.Iic a).filter Nat.Prime, p) *
      (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, p) := by
  rw [← Finset.prod_union]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpb, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨hpa, hp⟩
      · exact Or.inr ⟨⟨by omega, hpb⟩, hp⟩
    · rintro (⟨hpa, hp⟩ | ⟨⟨_, hpb⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hpb, hp⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc] at h1 h2
    omega

lemma c43_primorial_step_not_prime (x : ℕ) (hx : 1 ≤ x) (hnp : ¬ x.Prime) :
    ∏ p ∈ (Finset.Iic x).filter Nat.Prime, p =
      ∏ p ∈ (Finset.Iic (x - 1)).filter Nat.Prime, p := by
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Iic]
  constructor
  · rintro ⟨hpx, hp⟩
    refine ⟨?_, hp⟩
    by_contra hlt
    have heq : p = x := by omega
    exact hnp (heq ▸ hp)
  · rintro ⟨hpx, hp⟩
    exact ⟨by omega, hp⟩

lemma c43_primorial_step_prime (x : ℕ) (hx : x.Prime) :
    ∏ p ∈ (Finset.Iic x).filter Nat.Prime, p =
      (∏ p ∈ (Finset.Iic (x - 1)).filter Nat.Prime, p) * x := by
  have hmem : x ∉ (Finset.Iic (x - 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_Iic, not_and]
    intro hle; have := hx.pos; omega
  have heq : (Finset.Iic x).filter Nat.Prime =
      insert x ((Finset.Iic (x - 1)).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert]
    constructor
    · rintro ⟨hpx, hpp⟩
      by_cases h : p = x
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hpp⟩
    · rintro (rfl | ⟨hpx, hpp⟩)
      · exact ⟨le_rfl, hx⟩
      · exact ⟨by omega, hpp⟩
  rw [heq, Finset.prod_insert hmem, mul_comm]

def c43_prim : ℕ → ℕ
  | 0 => 1
  | n + 1 => if (n + 1).Prime then c43_prim n * (n + 1) else c43_prim n

lemma c43_primorial_eq_prim (x : ℕ) :
    ∏ p ∈ (Finset.Iic x).filter Nat.Prime, p = c43_prim x := by
  induction x with
  | zero => simp [c43_prim, Nat.not_prime_zero]
  | succ n ih =>
    by_cases hp : (n + 1).Prime
    · rw [c43_primorial_step_prime (n + 1) hp, Nat.add_sub_cancel, ih]
      simp [c43_prim, hp]
    · rw [c43_primorial_step_not_prime (n + 1) (by omega) hp, Nat.add_sub_cancel, ih]
      simp [c43_prim, hp]

lemma c43_prim_le_step (a b : ℕ) (hab : a ≤ b)
    (hnp : ∀ k, a < k → k ≤ b → ¬ k.Prime) : c43_prim b = c43_prim a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hkn : ¬ (k + 1).Prime := hnp (k + 1) (by omega) le_rfl
    have hprev : c43_prim k = c43_prim a := ih (fun m h1 h2 => hnp m h1 (by omega))
    simp [c43_prim, hkn, hprev]

lemma c43_pow3_pow4_36 (m : ℕ) (hm : 13 ≤ m) : 36 * 3 ^ m ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 36 * 3 ^ (k + 1) = 3 * (36 * 3 ^ k) := by ring
      _ ≤ 3 * 4 ^ k := Nat.mul_le_mul_left 3 ih
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = 4 ^ (k + 1) := by ring

lemma c43_pow3_pow4_9 (m : ℕ) (hm : 3 ≤ m) : 9 * 3 ^ m ≤ 4 * 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc 9 * 3 ^ (k + 1) = 3 * (9 * 3 ^ k) := by ring
      _ ≤ 3 * (4 * 4 ^ k) := Nat.mul_le_mul_left 3 ih
      _ ≤ 4 * (4 * 4 ^ k) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * 4 ^ (k + 1) := by ring

lemma c43_primorial_sq_le_twelve_pow_small (x : ℕ) (hx : x ≤ 73) :
    (∏ p ∈ (Finset.Iic x).filter Nat.Prime, p) ^ 2 ≤ 12 ^ x := by
  rw [c43_primorial_eq_prim]
  have hmono : ∀ a b, a ≤ b → c43_prim a ≤ c43_prim b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      change c43_prim a ≤ if (k + 1).Prime then c43_prim k * (k + 1) else c43_prim k
      split_ifs
      · exact le_trans ih (Nat.le_mul_of_pos_right _ (by omega))
      · exact ih
  have hp_eq : ∀ n, (n + 1).Prime → c43_prim (n + 1) = c43_prim n * (n + 1) := by
    intro n hn; simp [c43_prim, hn]
  have hnp_eq : ∀ n, ¬ (n + 1).Prime → c43_prim (n + 1) = c43_prim n := by
    intro n hn; simp [c43_prim, hn]
  have v0 : c43_prim 0 = 1 := rfl
  have v1 : c43_prim 1 = 1 := by rw [hnp_eq 0 (by norm_num), v0]
  have v2 : c43_prim 2 = 2 := by rw [hp_eq 1 (by norm_num), v1]
  have v3 : c43_prim 3 = 6 := by rw [hp_eq 2 (by norm_num), v2]
  have v4 : c43_prim 4 = 6 := by rw [hnp_eq 3 (by norm_num), v3]
  have v5 : c43_prim 5 = 30 := by rw [hp_eq 4 (by norm_num), v4]
  have v6 : c43_prim 6 = 30 := by rw [hnp_eq 5 (by norm_num), v5]
  have v7 : c43_prim 7 = 210 := by rw [hp_eq 6 (by norm_num), v6]
  have v10 : c43_prim 10 = 210 := by
    rw [c43_prim_le_step 7 10 (by omega), v7]
    intro k h1 h2; interval_cases k <;> norm_num
  have v11 : c43_prim 11 = 2310 := by rw [hp_eq 10 (by norm_num), v10]
  have v12 : c43_prim 12 = 2310 := by rw [hnp_eq 11 (by norm_num), v11]
  have v13 : c43_prim 13 = 30030 := by rw [hp_eq 12 (by norm_num), v12]
  have v16 : c43_prim 16 = 30030 := by
    rw [c43_prim_le_step 13 16 (by omega), v13]
    intro k h1 h2; interval_cases k <;> norm_num
  have v17 : c43_prim 17 = 510510 := by rw [hp_eq 16 (by norm_num), v16]
  have v18 : c43_prim 18 = 510510 := by rw [hnp_eq 17 (by norm_num), v17]
  have v19 : c43_prim 19 = 9699690 := by rw [hp_eq 18 (by norm_num), v18]
  have v22 : c43_prim 22 = 9699690 := by
    rw [c43_prim_le_step 19 22 (by omega), v19]
    intro k h1 h2; interval_cases k <;> norm_num
  have v23 : c43_prim 23 = 223092870 := by rw [hp_eq 22 (by norm_num), v22]
  have v28 : c43_prim 28 = 223092870 := by
    rw [c43_prim_le_step 23 28 (by omega), v23]
    intro k h1 h2; interval_cases k <;> norm_num
  have v29 : c43_prim 29 = 6469693230 := by rw [hp_eq 28 (by norm_num), v28]
  have v30 : c43_prim 30 = 6469693230 := by rw [hnp_eq 29 (by norm_num), v29]
  have v31 : c43_prim 31 = 200560490130 := by rw [hp_eq 30 (by norm_num), v30]
  have v36 : c43_prim 36 = 200560490130 := by
    rw [c43_prim_le_step 31 36 (by omega), v31]
    intro k h1 h2; interval_cases k <;> norm_num
  have v37 : c43_prim 37 = 7420738134810 := by rw [hp_eq 36 (by norm_num), v36]
  have v40 : c43_prim 40 = 7420738134810 := by
    rw [c43_prim_le_step 37 40 (by omega), v37]
    intro k h1 h2; interval_cases k <;> norm_num
  have v41 : c43_prim 41 = 304250263527210 := by rw [hp_eq 40 (by norm_num), v40]
  have v42 : c43_prim 42 = 304250263527210 := by rw [hnp_eq 41 (by norm_num), v41]
  have v43 : c43_prim 43 = 13082761331670030 := by rw [hp_eq 42 (by norm_num), v42]
  have v46 : c43_prim 46 = 13082761331670030 := by
    rw [c43_prim_le_step 43 46 (by omega), v43]
    intro k h1 h2; interval_cases k <;> norm_num
  have v47 : c43_prim 47 = 614889782588491410 := by rw [hp_eq 46 (by norm_num), v46]
  have v52 : c43_prim 52 = 614889782588491410 := by
    rw [c43_prim_le_step 47 52 (by omega), v47]
    intro k h1 h2; interval_cases k <;> norm_num
  have v53 : c43_prim 53 = 32589158477190044730 := by rw [hp_eq 52 (by norm_num), v52]
  have v58 : c43_prim 58 = 32589158477190044730 := by
    rw [c43_prim_le_step 53 58 (by omega), v53]
    intro k h1 h2; interval_cases k <;> norm_num
  have v59 : c43_prim 59 = 1922760350154212639070 := by rw [hp_eq 58 (by norm_num), v58]
  have v60 : c43_prim 60 = 1922760350154212639070 := by rw [hnp_eq 59 (by norm_num), v59]
  have v61 : c43_prim 61 = 117288381359406970983270 := by rw [hp_eq 60 (by norm_num), v60]
  have v66 : c43_prim 66 = 117288381359406970983270 := by
    rw [c43_prim_le_step 61 66 (by omega), v61]
    intro k h1 h2; interval_cases k <;> norm_num
  have v67 : c43_prim 67 = 7858321551080267055879090 := by rw [hp_eq 66 (by norm_num), v66]
  have v70 : c43_prim 70 = 7858321551080267055879090 := by
    rw [c43_prim_le_step 67 70 (by omega), v67]
    intro k h1 h2; interval_cases k <;> norm_num
  have v71 : c43_prim 71 = 557940830126698960967415390 := by rw [hp_eq 70 (by norm_num), v70]
  have v72 : c43_prim 72 = 557940830126698960967415390 := by rw [hnp_eq 71 (by norm_num), v71]
  have v73 : c43_prim 73 = 40729680599249024150621323470 := by rw [hp_eq 72 (by norm_num), v72]
  have check : ∀ a b, a ≤ x → x ≤ b → c43_prim b ^ 2 ≤ 12 ^ a → c43_prim x ^ 2 ≤ 12 ^ x := by
    intro a b hax hxb hba
    calc c43_prim x ^ 2 ≤ c43_prim b ^ 2 := Nat.pow_le_pow_left (hmono x b hxb) 2
      _ ≤ 12 ^ a := hba
      _ ≤ 12 ^ x := Nat.pow_le_pow_right (by omega) hax
  by_cases h1 : x ≤ 1
  · exact check 0 1 (by omega) h1 (by rw [v1]; norm_num)
  · by_cases h2 : x ≤ 2
    · exact check 2 2 (by omega) h2 (by rw [v2]; norm_num)
    · by_cases h3 : x ≤ 4
      · exact check 3 4 (by omega) h3 (by rw [v4]; norm_num)
      · by_cases h5 : x ≤ 6
        · exact check 5 6 (by omega) h5 (by rw [v6]; norm_num)
        · by_cases h7 : x ≤ 10
          · exact check 7 10 (by omega) h7 (by rw [v10]; norm_num)
          · by_cases h11 : x ≤ 12
            · exact check 11 12 (by omega) h11 (by rw [v12]; norm_num)
            · by_cases h13 : x ≤ 16
              · exact check 13 16 (by omega) h13 (by rw [v16]; norm_num)
              · by_cases h17 : x ≤ 18
                · exact check 17 18 (by omega) h17 (by rw [v18]; norm_num)
                · by_cases h19 : x ≤ 22
                  · exact check 19 22 (by omega) h19 (by rw [v22]; norm_num)
                  · by_cases h23 : x ≤ 28
                    · exact check 23 28 (by omega) h23 (by rw [v28]; norm_num)
                    · by_cases h29 : x ≤ 30
                      · exact check 29 30 (by omega) h29 (by rw [v30]; norm_num)
                      · by_cases h31 : x ≤ 36
                        · exact check 31 36 (by omega) h31 (by rw [v36]; norm_num)
                        · by_cases h37 : x ≤ 40
                          · exact check 37 40 (by omega) h37 (by rw [v40]; norm_num)
                          · by_cases h41 : x ≤ 42
                            · exact check 41 42 (by omega) h41 (by rw [v42]; norm_num)
                            · by_cases h43 : x ≤ 46
                              · exact check 43 46 (by omega) h43 (by rw [v46]; norm_num)
                              · by_cases h47 : x ≤ 52
                                · exact check 47 52 (by omega) h47 (by rw [v52]; norm_num)
                                · by_cases h53 : x ≤ 58
                                  · exact check 53 58 (by omega) h53 (by rw [v58]; norm_num)
                                  · by_cases h59 : x ≤ 60
                                    · exact check 59 60 (by omega) h59 (by rw [v60]; norm_num)
                                    · by_cases h61 : x ≤ 66
                                      · exact check 61 66 (by omega) h61 (by rw [v66]; norm_num)
                                      · by_cases h67 : x ≤ 70
                                        · exact check 67 70 (by omega) h67 (by rw [v70]; norm_num)
                                        · by_cases h71 : x ≤ 72
                                          · exact check 71 72 (by omega) h71 (by rw [v72]; norm_num)
                                          · exact check 73 73 (by omega) hx (by rw [v73]; norm_num)

lemma c43_primorial_sq_le_twelve_pow (x : ℕ) :
    (∏ p ∈ (Finset.Iic x).filter Nat.Prime, p) ^ 2 ≤ 12 ^ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hsmall : x ≤ 73
    · exact c43_primorial_sq_le_twelve_pow_small x hsmall
    · by_cases hxp : x.Prime
      · have hmod : x % 6 = 1 ∨ x % 6 = 5 := by
          have h2 : ¬ 2 ∣ x := fun h => by
            rcases hxp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
          have h3 : ¬ 3 ∣ x := fun h => by
            rcases hxp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
          omega
        set m := x / 6
        rcases hmod with hm1 | hm5
        · have hx_eq : x = 6 * m + 1 := by omega
          have hm13 : 13 ≤ m := by omega
          have hsplit := c43_primorial_split (m + 1) x (by omega)
          have hM1_pos : 0 < c43_M1 m := by
            have h := c43_M1_mul_fact m
            by_contra hz
            have : c43_M1 m = 0 := by omega
            rw [this, zero_mul] at h
            exact (Nat.factorial_ne_zero _) h.symm
          have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) x).filter Nat.Prime, p) ∣ c43_M1 m := by
            apply c43_prod_primes_dvd_of_forall_dvd
            · intro p hp; exact (Finset.mem_filter.1 hp).2
            · intro p hp
              rcases Finset.mem_filter.1 hp with ⟨hIoc, hpp⟩
              rcases Finset.mem_Ioc.1 hIoc with ⟨hlo, hhi⟩
              exact c43_prime_dvd_M1 m p hpp hlo (by omega)
          have hprod_le : ∏ p ∈ (Finset.Ioc (m + 1) x).filter Nat.Prime, p ≤ 6 * 432 ^ m :=
            le_trans (Nat.le_of_dvd hM1_pos hdvd) (c43_M1_le m)
          have hih : (∏ p ∈ (Finset.Iic (m + 1)).filter Nat.Prime, p) ^ 2 ≤ 12 ^ (m + 1) :=
            ih (m + 1) (by omega)
          have h36 : 36 * 3 ^ m ≤ 4 ^ m := c43_pow3_pow4_36 m hm13
          have hpow_eq : (6 * 432 ^ m) ^ 2 = 36 * 9 ^ m * 12 ^ (4 * m) := by
            calc (6 * 432 ^ m) ^ 2 = 36 * (432 ^ 2) ^ m := by
                  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
              _ = 36 * (9 * 12 ^ 4) ^ m := by norm_num
              _ = 36 * 9 ^ m * 12 ^ (4 * m) := by rw [mul_pow, ← pow_mul]; ring
          have h9_12 : 36 * 9 ^ m ≤ 12 ^ m := by
            calc 36 * 9 ^ m = 36 * 3 ^ m * 3 ^ m := by
                  rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]; ring
              _ ≤ 4 ^ m * 3 ^ m := Nat.mul_le_mul_right _ h36
              _ = 12 ^ m := by rw [← mul_pow]; norm_num
          rw [hsplit, mul_pow, hx_eq]
          calc (∏ p ∈ (Finset.Iic (m + 1)).filter Nat.Prime, p) ^ 2 *
                (∏ p ∈ (Finset.Ioc (m + 1) (6 * m + 1)).filter Nat.Prime, p) ^ 2
              ≤ 12 ^ (m + 1) * (6 * 432 ^ m) ^ 2 :=
                Nat.mul_le_mul hih (Nat.pow_le_pow_left (by rwa [← hx_eq]) 2)
            _ = (36 * 9 ^ m) * 12 ^ (5 * m + 1) := by
                rw [hpow_eq]; ring_nf
            _ ≤ 12 ^ m * 12 ^ (5 * m + 1) := Nat.mul_le_mul_right _ h9_12
            _ = 12 ^ (6 * m + 1) := by rw [← pow_add]; congr 1; omega
        · have hx_eq : x = 6 * m + 5 := by omega
          have hm3 : 3 ≤ m := by omega
          have hsplit := c43_primorial_split (m + 1) x (by omega)
          have hM5_pos : 0 < c43_M5 m := by
            have h := c43_M5_mul_fact m
            by_contra hz
            have : c43_M5 m = 0 := by omega
            rw [this, zero_mul] at h
            exact (Nat.factorial_ne_zero _) h.symm
          have hdvd : (∏ p ∈ (Finset.Ioc (m + 1) x).filter Nat.Prime, p) ∣ c43_M5 m := by
            apply c43_prod_primes_dvd_of_forall_dvd
            · intro p hp; exact (Finset.mem_filter.1 hp).2
            · intro p hp
              rcases Finset.mem_filter.1 hp with ⟨hIoc, hpp⟩
              rcases Finset.mem_Ioc.1 hIoc with ⟨hlo, hhi⟩
              exact c43_prime_dvd_M5 m p (by omega) hpp hlo (by omega)
          have hprod_le : ∏ p ∈ (Finset.Ioc (m + 1) x).filter Nat.Prime, p ≤ 216 * 432 ^ m :=
            le_trans (Nat.le_of_dvd hM5_pos hdvd) (c43_M5_le m)
          have hih : (∏ p ∈ (Finset.Iic (m + 1)).filter Nat.Prime, p) ^ 2 ≤ 12 ^ (m + 1) :=
            ih (m + 1) (by omega)
          have h9 : 9 * 3 ^ m ≤ 4 * 4 ^ m := c43_pow3_pow4_9 m hm3
          have h4mul : 4 * (216 * 432 ^ m) ^ 2 = 9 * 9 ^ m * 12 ^ (4 * m + 4) := by
            calc 4 * (216 * 432 ^ m) ^ 2 = (4 * 216 ^ 2) * (432 ^ 2) ^ m := by
                  rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; ring
              _ = (9 * 12 ^ 4) * (9 * 12 ^ 4) ^ m := by norm_num
              _ = 9 * 9 ^ m * 12 ^ (4 * m + 4) := by
                  rw [mul_pow, ← pow_mul, pow_add]; ring
          have h9_12 : 9 * 9 ^ m ≤ 4 * 12 ^ m := by
            calc 9 * 9 ^ m = 9 * 3 ^ m * 3 ^ m := by
                  rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]; ring
              _ ≤ (4 * 4 ^ m) * 3 ^ m := Nat.mul_le_mul_right _ h9
              _ = 4 * 12 ^ m := by rw [mul_assoc, ← mul_pow]; norm_num
          apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by omega)
          rw [hsplit, mul_pow, hx_eq]
          calc 4 * ((∏ p ∈ (Finset.Iic (m + 1)).filter Nat.Prime, p) ^ 2 *
                (∏ p ∈ (Finset.Ioc (m + 1) (6 * m + 5)).filter Nat.Prime, p) ^ 2)
              ≤ 4 * (12 ^ (m + 1) * (216 * 432 ^ m) ^ 2) :=
                Nat.mul_le_mul_left 4 (Nat.mul_le_mul hih (Nat.pow_le_pow_left (by rwa [← hx_eq]) 2))
            _ = 12 ^ (m + 1) * (4 * (216 * 432 ^ m) ^ 2) := by ring
            _ = (9 * 9 ^ m) * 12 ^ (5 * m + 5) := by
                rw [h4mul]; ring_nf
            _ ≤ (4 * 12 ^ m) * 12 ^ (5 * m + 5) := Nat.mul_le_mul_right _ h9_12
            _ = 4 * 12 ^ (6 * m + 5) := by rw [mul_assoc, ← pow_add]; congr 2; omega
      · rw [c43_primorial_step_not_prime x (by omega) hxp]
        calc (∏ p ∈ (Finset.Iic (x - 1)).filter Nat.Prime, p) ^ 2
            ≤ 12 ^ (x - 1) := ih (x - 1) (by omega)
          _ ≤ 12 ^ x := Nat.pow_le_pow_right (by omega) (by omega)

lemma c43_three_mul_primeCountLt_le (i : ℕ) : 3 * c6_primeCountLt i ≤ i + 6 := by
  induction i using Nat.strong_induction_on with
  | h n ih =>
    by_cases h6 : n < 12
    · have hdec : ∀ k ∈ Finset.range 12, 3 * c6_primeCountLt k ≤ k + 6 := by decide
      exact hdec n (Finset.mem_range.2 h6)
    · have hih := ih (n - 6) (by omega)
      have hsplit : c6_primeCountLt n = c6_primeCountLt (n - 6) +
          ((Finset.Ico (n - 6) n).filter Nat.Prime).card := by
        unfold c6_primeCountLt
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          constructor
          · rintro ⟨hpn, hp⟩
            by_cases hlt : p < n - 6
            · exact Or.inl ⟨hlt, hp⟩
            · exact Or.inr ⟨⟨by omega, hpn⟩, hp⟩
          · rintro (⟨hlt, hp⟩ | ⟨⟨_, hpn⟩, hp⟩)
            · exact ⟨by omega, hp⟩
            · exact ⟨hpn, hp⟩
        · rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2
          omega
      have hcard : ((Finset.Ico (n - 6) n).filter Nat.Prime).card ≤ 2 := by
        set a := n - 6
        have hex : ∃ u v : ℕ, (Finset.Ico a n).filter Nat.Prime ⊆ {u, v} := by
          have hmod : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
          rcases hmod with h | h | h | h | h | h
          · refine ⟨a + 1, a + 5, fun p hp => ?_⟩
            rcases Finset.mem_filter.1 hp with ⟨hI, hpp⟩
            rcases Finset.mem_Ico.1 hI with ⟨hlo, hhi⟩
            have h2 : ¬ 2 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
            have h3 : ¬ 3 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · refine ⟨a, a + 4, fun p hp => ?_⟩
            rcases Finset.mem_filter.1 hp with ⟨hI, hpp⟩
            rcases Finset.mem_Ico.1 hI with ⟨hlo, hhi⟩
            have h2 : ¬ 2 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
            have h3 : ¬ 3 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · refine ⟨a + 3, a + 5, fun p hp => ?_⟩
            rcases Finset.mem_filter.1 hp with ⟨hI, hpp⟩
            rcases Finset.mem_Ico.1 hI with ⟨hlo, hhi⟩
            have h2 : ¬ 2 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
            have h3 : ¬ 3 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · refine ⟨a + 2, a + 4, fun p hp => ?_⟩
            rcases Finset.mem_filter.1 hp with ⟨hI, hpp⟩
            rcases Finset.mem_Ico.1 hI with ⟨hlo, hhi⟩
            have h2 : ¬ 2 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
            have h3 : ¬ 3 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · refine ⟨a + 1, a + 3, fun p hp => ?_⟩
            rcases Finset.mem_filter.1 hp with ⟨hI, hpp⟩
            rcases Finset.mem_Ico.1 hI with ⟨hlo, hhi⟩
            have h2 : ¬ 2 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
            have h3 : ¬ 3 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          · refine ⟨a, a + 2, fun p hp => ?_⟩
            rcases Finset.mem_filter.1 hp with ⟨hI, hpp⟩
            rcases Finset.mem_Ico.1 hI with ⟨hlo, hhi⟩
            have h2 : ¬ 2 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
            have h3 : ¬ 3 ∣ p := fun hd => by rcases hpp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        rcases hex with ⟨u, v, hsub⟩
        calc ((Finset.Ico a n).filter Nat.Prime).card
            ≤ ({u, v} : Finset ℕ).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      omega

lemma c43_padicValNat_choose_le_log (n i p : ℕ) (hin : i ≤ n) (hp : p.Prime) :
    padicValNat p (n.choose i) ≤ Nat.log p n := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : n.choose i ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hin)
  have hmul := Nat.choose_mul_factorial_mul_factorial hin
  have hval : padicValNat p (n.choose i) + padicValNat p i.factorial +
      padicValNat p (n - i).factorial = padicValNat p n.factorial := by
    have h := congrArg (padicValNat p) hmul
    rw [padicValNat.mul (mul_ne_zero hne (Nat.factorial_ne_zero i)) (Nat.factorial_ne_zero _),
        padicValNat.mul hne (Nat.factorial_ne_zero i)] at h
    exact h
  set K := Nat.log p n + 1
  have hfn := padicValNat_factorial (p := p) (n := n) (b := K) (Nat.lt_succ_self _)
  have hfi := padicValNat_factorial (p := p) (n := i) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right hin))
  have hfni := padicValNat_factorial (p := p) (n := n - i) (b := K)
    (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le n i)))
  have hterm : ∀ k ∈ Finset.Ico 1 K, n / p ^ k ≤ i / p ^ k + (n - i) / p ^ k + 1 := by
    intro k _
    have hdpos : 0 < p ^ k := pow_pos hp.pos k
    have h1 := Nat.div_add_mod i (p ^ k)
    have h2 := Nat.div_add_mod (n - i) (p ^ k)
    have hlt1 : i % p ^ k < p ^ k := Nat.mod_lt i hdpos
    have hlt2 : (n - i) % p ^ k < p ^ k := Nat.mod_lt (n - i) hdpos
    have hadd : i + (n - i) = n := Nat.add_sub_of_le hin
    have hlt : n < (i / p ^ k + (n - i) / p ^ k + 2) * p ^ k := by nlinarith
    exact c43_div_le_of_lt_succ_mul n (p ^ k) (i / p ^ k + (n - i) / p ^ k + 1) hdpos hlt
  have hsum : ∑ k ∈ Finset.Ico 1 K, n / p ^ k ≤
      ∑ k ∈ Finset.Ico 1 K, (i / p ^ k + (n - i) / p ^ k + 1) :=
    Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico] at hsum
  omega

lemma c43_pow_padicValNat_choose_le (n i p : ℕ) (hn : 1 ≤ n) (hin : i ≤ n) (hp : p.Prime) :
    p ^ padicValNat p (n.choose i) ≤ n := by
  calc p ^ padicValNat p (n.choose i)
      ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp.pos (c43_padicValNat_choose_le_log n i p hin hp)
    _ ≤ n := Nat.pow_log_le_self p (by omega)

lemma c43_pow_three_mul_centralBinom_le (n i : ℕ) (h2i : 2 * i ≤ n) (h3i : n ≤ 3 * i) :
    3 ^ (n - 2 * i) * (2 * i).choose i ≤ 2 ^ (n - 2 * i) * n.choose i := by
  induction n, h2i using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep : (k + 1 - i) * (k + 1).choose i = (k + 1) * k.choose i := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show i ≤ k by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ k + 1 by omega)
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      have hpos : 0 < i.factorial * (k - i).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (k + 1 - i) * (k + 1).choose i * (i.factorial * (k - i).factorial)
          = (k + 1).choose i * i.factorial * ((k + 1 - i) * (k - i).factorial) := by ring
        _ = (k + 1).choose i * i.factorial * (k + 1 - i).factorial := by
            rw [hsub, Nat.factorial_succ]
        _ = (k + 1).factorial := h2
        _ = (k + 1) * k.factorial := Nat.factorial_succ k
        _ = (k + 1) * (k.choose i * i.factorial * (k - i).factorial) := by rw [h1]
        _ = (k + 1) * k.choose i * (i.factorial * (k - i).factorial) := by ring
    have hpos : 0 < k + 1 - i := by omega
    have hsub2 : k + 1 - 2 * i = (k - 2 * i) + 1 := by omega
    rw [hsub2]
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (k + 1 - i) * (3 ^ (k - 2 * i + 1) * (2 * i).choose i)
        = 3 * (k + 1 - i) * (3 ^ (k - 2 * i) * (2 * i).choose i) := by ring
      _ ≤ (2 * (k + 1)) * (2 ^ (k - 2 * i) * k.choose i) :=
          Nat.mul_le_mul (by omega) (ih (by omega))
      _ = 2 ^ (k - 2 * i + 1) * ((k + 1) * k.choose i) := by ring
      _ = 2 ^ (k - 2 * i + 1) * ((k + 1 - i) * (k + 1).choose i) := by rw [hstep]
      _ = (k + 1 - i) * (2 ^ (k - 2 * i + 1) * (k + 1).choose i) := by ring

lemma c43_choose_le_pow_primeCountLt (n i B : ℕ) (hn : 1 ≤ n) (hin : i ≤ n)
    (hB : ∀ p, p.Prime → B < p → ¬ p ∣ n.choose i) :
    n.choose i ≤ n ^ c6_primeCountLt (B + 1) := by
  have hpos : 0 < n.choose i := Nat.choose_pos hin
  have hsmooth : ∀ p, p.Prime → p ∣ n.choose i → p < B + 1 := by
    intro p hp hd
    by_contra hge
    exact hB p hp (by omega) hd
  have heq := c40_eq_prod_prime_pow_padicValNat (n.choose i) (B + 1) hpos hsmooth
  rw [heq]
  calc ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p ^ padicValNat p (n.choose i)
      ≤ ∏ _p ∈ (Finset.range (B + 1)).filter Nat.Prime, n := by
        apply Finset.prod_le_prod
        intro p hp
        exact c43_pow_padicValNat_choose_le n i p hn hin (Finset.mem_filter.1 hp).2
    _ = n ^ c6_primeCountLt (B + 1) := by
        rw [Finset.prod_const]; rfl

lemma c43_centralBinom_succ_mul (i : ℕ) :
    (i + 1) * (2 * (i + 1)).choose (i + 1) = (4 * i + 2) * (2 * i).choose i := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2 * i by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ 2 * (i + 1) by omega)
  rw [show 2 * i - i = i by omega] at h1
  rw [show 2 * (i + 1) - (i + 1) = i + 1 by omega] at h2
  have hf2 : (2 * (i + 1)).factorial = (2 * i + 2) * (2 * i + 1) * (2 * i).factorial := by
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Nat.factorial_succ]
    rw [Nat.factorial_succ]; ring
  have hpos : 0 < (i + 1) * (i.factorial * i.factorial) := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (i + 1) * (2 * (i + 1)).choose (i + 1) * ((i + 1) * (i.factorial * i.factorial))
      = (2 * (i + 1)).choose (i + 1) * ((i + 1) * i.factorial) * ((i + 1) * i.factorial) := by ring
    _ = (2 * (i + 1)).choose (i + 1) * (i + 1).factorial * (i + 1).factorial := by
        rw [Nat.factorial_succ]
    _ = (2 * (i + 1)).factorial := h2
    _ = (2 * i + 2) * (2 * i + 1) * (2 * i).factorial := hf2
    _ = (2 * i + 2) * (2 * i + 1) * ((2 * i).choose i * i.factorial * i.factorial) := by rw [h1]
    _ = (4 * i + 2) * (2 * i).choose i * ((i + 1) * (i.factorial * i.factorial)) := by ring

lemma c43_four_pow_le_centralBinom (i : ℕ) :
    4 ^ i ≤ (2 * i + 1) * (2 * i).choose i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := c43_centralBinom_succ_mul i
    have hpos : 0 < i + 1 := by omega
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (i + 1) * 4 ^ (i + 1)
        = 4 * (i + 1) * 4 ^ i := by ring
      _ ≤ 4 * (i + 1) * ((2 * i + 1) * (2 * i).choose i) := Nat.mul_le_mul_left _ ih
      _ = (4 * i + 4) * (2 * i + 1) * (2 * i).choose i := by ring
      _ ≤ (4 * i + 6) * (2 * i + 1) * (2 * i).choose i := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          omega
      _ = (2 * (i + 1) + 1) * ((4 * i + 2) * (2 * i).choose i) := by ring
      _ = (2 * (i + 1) + 1) * ((i + 1) * (2 * (i + 1)).choose (i + 1)) := by rw [hstep]
      _ = (i + 1) * ((2 * (i + 1) + 1) * (2 * (i + 1)).choose (i + 1)) := by ring

lemma c44_pow_mul_choose_le (n j i : ℕ) (hjn : j ≤ n) :
    n ^ i * j.choose i ≤ j ^ i * n.choose i := by
  by_cases hij : i ≤ j
  · have hprod : ∏ t ∈ Finset.range i, (n * (j - t)) ≤ ∏ t ∈ Finset.range i, (j * (n - t)) := by
      apply Finset.prod_le_prod
      intro t ht
      have hti : t < i := Finset.mem_range.mp ht
      have htj : t ≤ j := le_trans (le_of_lt hti) hij
      have htn : t ≤ n := le_trans htj hjn
      zify [htj, htn]
      nlinarith
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_range,
        ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hprod
    have hfac : 0 < i.factorial := Nat.factorial_pos i
    have hmul : i.factorial * (n ^ i * j.choose i) ≤ i.factorial * (j ^ i * n.choose i) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hmul hfac
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hij), mul_zero]
    exact Nat.zero_le _

lemma c44_pow_le_pow_mul_choose (n i : ℕ) (hin : i ≤ n) :
    n ^ i ≤ i ^ i * n.choose i := by
  have h := c44_pow_mul_choose_le n i i hin
  rwa [Nat.choose_self, mul_one] at h

lemma c44_sylvester_of_dvd_in_Ioc (n i m p : ℕ) (hp : p.Prime) (hip : i < p)
    (hin : i ≤ n) (hlo : n - i < m) (hhi : m ≤ n) (hpm : p ∣ m) :
    p ∣ n.choose i := by
  have ht : n - m < i := by omega
  have hmem : n - m ∈ Finset.range i := Finset.mem_range.mpr ht
  have heq : n - (n - m) = m := Nat.sub_sub_self hhi
  have hprod_dvd : m ∣ ∏ t ∈ Finset.range i, (n - t) := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun t => n - t) hmem
  rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose] at hprod_dvd
  have hp_mul : p ∣ i.factorial * n.choose i := dvd_trans hpm hprod_dvd
  rcases hp.dvd_mul.mp hp_mul with hfac | hch
  · exfalso
    have hle : p ≤ i := hp.dvd_factorial.mp hfac
    omega
  · exact hch

lemma c44_choose_le_sqrt_mul_primorial (n i B : ℕ) (hn : 1 ≤ n) (hin : i ≤ n)
    (hB : ∀ p, p.Prime → B < p → ¬ p ∣ n.choose i) :
    n.choose i ≤ n ^ c6_primeCountLt (Nat.sqrt n + 1) * ∏ p ∈ (Finset.Iic B).filter Nat.Prime, p := by
  set m := n.choose i
  have hm_pos : 0 < m := Nat.choose_pos hin
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm_pos
  have hfac : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hm_ne).symm
  rw [hfac, ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ≤ Nat.sqrt n)]
  apply Nat.mul_le_mul
  · have hsub : m.primeFactors.filter (· ≤ Nat.sqrt n) ⊆
        (Finset.range (Nat.sqrt n + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rw [Nat.mem_primeFactors] at hp
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2), hp.1.1⟩
    calc ∏ p ∈ m.primeFactors.filter (· ≤ Nat.sqrt n), p ^ (m.factorization p)
        ≤ ∏ _p ∈ m.primeFactors.filter (· ≤ Nat.sqrt n), n := by
          apply Finset.prod_le_prod
          intro p hp
          have hp_pr : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
          rw [Nat.factorization_def m hp_pr]
          exact c43_pow_padicValNat_choose_le n i p hn hin hp_pr
      _ = n ^ (m.primeFactors.filter (· ≤ Nat.sqrt n)).card := Finset.prod_const n
      _ ≤ n ^ ((Finset.range (Nat.sqrt n + 1)).filter Nat.Prime).card :=
          Nat.pow_le_pow_right hn (Finset.card_le_card hsub)
      _ = n ^ c6_primeCountLt (Nat.sqrt n + 1) := rfl
  · have hsub : m.primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n) ⊆
        (Finset.Iic B).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      have hp_mem := Nat.mem_primeFactors.mp hp.1
      refine ⟨Finset.mem_Iic.mpr ?_, hp_mem.1⟩
      by_contra hlt
      exact hB p hp_mem.1 (Nat.lt_of_not_ge hlt) hp_mem.2.1
    calc ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n), p ^ (m.factorization p)
        ≤ ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n), p := by
          apply Finset.prod_le_prod
          intro p hp
          rw [Finset.mem_filter] at hp
          have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp.1).1
          rw [Nat.factorization_def m hp_pr]
          have hlog : padicValNat p (n.choose i) ≤ 1 := by
            have h1 := c43_padicValNat_choose_le_log n i p hin hp_pr
            have hlt : n < p ^ 2 := by
              have hsq := Nat.lt_succ_sqrt n
              have hgt : Nat.sqrt n + 1 ≤ p := Nat.lt_of_not_ge hp.2
              nlinarith
            have hlog_lt : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hn) hlt
            omega
          calc p ^ padicValNat p (n.choose i) ≤ p ^ 1 := Nat.pow_le_pow_right hp_pr.pos hlog
            _ = p := pow_one p
      _ ≤ ∏ p ∈ (Finset.Iic B).filter Nat.Prime, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le hsub
          intro p hp _
          exact (Finset.mem_filter.mp hp).2.pos

lemma c44_choose_sq_le_pow_twelve (n i B : ℕ) (hn : 1 ≤ n) (hin : i ≤ n)
    (hB : ∀ p, p.Prime → B < p → ¬ p ∣ n.choose i) :
    (n.choose i) ^ 2 ≤ n ^ (2 * c6_primeCountLt (Nat.sqrt n + 1)) * 12 ^ B := by
  have h1 := c44_choose_le_sqrt_mul_primorial n i B hn hin hB
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 := c43_primorial_sq_le_twelve_pow B
  calc (n.choose i) ^ 2
      ≤ (n ^ c6_primeCountLt (Nat.sqrt n + 1) * ∏ p ∈ (Finset.Iic B).filter Nat.Prime, p) ^ 2 := h2
    _ = n ^ (2 * c6_primeCountLt (Nat.sqrt n + 1)) *
          (∏ p ∈ (Finset.Iic B).filter Nat.Prime, p) ^ 2 := by ring
    _ ≤ n ^ (2 * c6_primeCountLt (Nat.sqrt n + 1)) * 12 ^ B :=
        Nat.mul_le_mul_left _ h3

lemma c44_sylvester_of_cube_ge_pow5 (n i : ℕ) (hi : 36 ≤ i) (hin : i ≤ n) (hcube : i ^ 5 ≤ n ^ 3) :
    ∃ p, Nat.Prime p ∧ i < p ∧ p ∣ n.choose i := by
  by_contra hno
  push Not at hno
  have hpi : 3 * c6_primeCountLt (i + 1) ≤ i + 7 := c43_three_mul_primeCountLt_le (i + 1)
  have h5pi : 5 * c6_primeCountLt (i + 1) < 2 * i := by omega
  have hch : n.choose i ≤ n ^ c6_primeCountLt (i + 1) :=
    c43_choose_le_pow_primeCountLt n i i (by omega) hin hno
  have hpow : n ^ i ≤ i ^ i * n ^ c6_primeCountLt (i + 1) :=
    le_trans (c44_pow_le_pow_mul_choose n i hin) (Nat.mul_le_mul_left _ hch)
  have hsub : n ^ (i - c6_primeCountLt (i + 1)) ≤ i ^ i := by
    have hle : c6_primeCountLt (i + 1) ≤ i := by omega
    have hmul : n ^ (i - c6_primeCountLt (i + 1)) * n ^ c6_primeCountLt (i + 1) ≤
        i ^ i * n ^ c6_primeCountLt (i + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
      exact hpow
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
  have h5 : (n ^ (i - c6_primeCountLt (i + 1))) ^ 5 ≤ (i ^ i) ^ 5 := Nat.pow_le_pow_left hsub 5
  have hexp : 3 * i < 5 * (i - c6_primeCountLt (i + 1)) := by omega
  have hlt : n ^ (3 * i) < n ^ (5 * (i - c6_primeCountLt (i + 1))) :=
    Nat.pow_lt_pow_right (by omega) hexp
  have hc : (i ^ i) ^ 5 ≤ n ^ (3 * i) := by
    calc (i ^ i) ^ 5 = (i ^ 5) ^ i := by ring
      _ ≤ (n ^ 3) ^ i := Nat.pow_le_pow_left hcube i
      _ = n ^ (3 * i) := by ring
  have h5' : n ^ (5 * (i - c6_primeCountLt (i + 1))) ≤ (i ^ i) ^ 5 := by
    rwa [← pow_mul, mul_comm (i - c6_primeCountLt (i + 1)) 5] at h5
  omega

lemma c44_sylvester_regime2 (n i : ℕ) (hi : 350 ≤ i) (hlo : i ^ 3 ≤ n ^ 2) (hhi : n ^ 3 < i ^ 5) :
    ∃ p, Nat.Prime p ∧ i < p ∧ p ∣ n.choose i := by
  by_contra hno
  push Not at hno
  have h12i : 12 * i ≤ n := by
    have : (12 * i) ^ 2 < n ^ 2 := by nlinarith
    nlinarith
  have hin : i ≤ n := by omega
  set s := Nat.sqrt n
  have hpi : 3 * c6_primeCountLt (s + 1) ≤ s + 7 := c43_three_mul_primeCountLt_le (s + 1)
  have hs2 : s ^ 2 ≤ n := by
    have := Nat.sqrt_le n
    nlinarith
  have hs6 : s ^ 6 < i ^ 5 := by
    calc s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ ≤ n ^ 3 := Nat.pow_le_pow_left hs2 3
      _ < i ^ 5 := hhi
  have h2s_lt : 2 * s + 14 < i := by
    by_contra hge
    push Not at hge
    have h1 : i - 14 ≤ 2 * s := by omega
    have h6 : (i - 14) ^ 6 ≤ (2 * s) ^ 6 := Nat.pow_le_pow_left h1 6
    have h6' : (i - 14) ^ 6 < 64 * i ^ 5 := by
      calc (i - 14) ^ 6 ≤ (2 * s) ^ 6 := h6
        _ = 64 * s ^ 6 := by ring
        _ < 64 * i ^ 5 := by omega
    have hpoly : 64 * i ^ 5 ≤ (i - 14) ^ 6 := by
      set k := i - 14
      have hik : i = k + 14 := by omega
      have hk : 336 ≤ k := by omega
      rw [hik]
      have h_step : 2 * (k + 14) ^ 2 ≤ 3 * k ^ 2 := by nlinarith
      have h_step4 : 4 * (k + 14) ^ 4 ≤ 9 * k ^ 4 := by
        have := Nat.pow_le_pow_left h_step 2
        nlinarith
      have h_step5 : 8 * (k + 14) ^ 5 ≤ 27 * k ^ 5 := by
        have h_lin : 2 * (k + 14) ≤ 3 * k := by omega
        have := Nat.mul_le_mul h_step4 h_lin
        nlinarith
      nlinarith
    omega
  have h6pi : 6 * c6_primeCountLt (s + 1) < i := by omega
  have hsq := c44_choose_sq_le_pow_twelve n i i (by omega) hin hno
  have hpow : n ^ (2 * i) ≤ i ^ (2 * i) * (n.choose i) ^ 2 := by
    have h := Nat.pow_le_pow_left (c44_pow_le_pow_mul_choose n i hin) 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 2] at h
    exact h
  have hcomb : n ^ i * n ^ i ≤ n ^ i * (i ^ i * n ^ (2 * c6_primeCountLt (s + 1))) := by
    have h12 : (12 * i) ^ i ≤ n ^ i := Nat.pow_le_pow_left h12i i
    have hlhs : n ^ i * n ^ i = n ^ (2 * i) := by rw [← pow_add, two_mul]
    have hmid : i ^ (2 * i) * (n ^ (2 * c6_primeCountLt (s + 1)) * 12 ^ i) =
        (12 * i) ^ i * (i ^ i * n ^ (2 * c6_primeCountLt (s + 1))) := by
      rw [two_mul, pow_add, mul_pow]; ring
    calc n ^ i * n ^ i = n ^ (2 * i) := hlhs
      _ ≤ i ^ (2 * i) * (n.choose i) ^ 2 := hpow
      _ ≤ i ^ (2 * i) * (n ^ (2 * c6_primeCountLt (s + 1)) * 12 ^ i) := Nat.mul_le_mul_left _ hsq
      _ = (12 * i) ^ i * (i ^ i * n ^ (2 * c6_primeCountLt (s + 1))) := hmid
      _ ≤ n ^ i * (i ^ i * n ^ (2 * c6_primeCountLt (s + 1))) := Nat.mul_le_mul_right _ h12
  have hred : n ^ i ≤ i ^ i * n ^ (2 * c6_primeCountLt (s + 1)) :=
    Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by omega))
  have hsub : n ^ (i - 2 * c6_primeCountLt (s + 1)) ≤ i ^ i := by
    have hle : 2 * c6_primeCountLt (s + 1) ≤ i := by omega
    have hm : n ^ (i - 2 * c6_primeCountLt (s + 1)) * n ^ (2 * c6_primeCountLt (s + 1)) ≤
        i ^ i * n ^ (2 * c6_primeCountLt (s + 1)) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
      exact hred
    exact Nat.le_of_mul_le_mul_right hm (Nat.pow_pos (by omega))
  have hcube : n ^ (3 * (i - 2 * c6_primeCountLt (s + 1))) ≤ n ^ (2 * i) := by
    calc n ^ (3 * (i - 2 * c6_primeCountLt (s + 1)))
        = (n ^ (i - 2 * c6_primeCountLt (s + 1))) ^ 3 := by rw [mul_comm, pow_mul]
      _ ≤ (i ^ i) ^ 3 := Nat.pow_le_pow_left hsub 3
      _ = (i ^ 3) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (n ^ 2) ^ i := Nat.pow_le_pow_left hlo i
      _ = n ^ (2 * i) := by rw [← pow_mul]
  have hlt : n ^ (2 * i) < n ^ (3 * (i - 2 * c6_primeCountLt (s + 1))) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

def c44_noDvdFrom (p d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else c44_noDvdFrom p (d + 2) fuel'

def c44_isPrimeFast (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 then true
  else if p % 2 == 0 then false
  else c44_noDvdFrom p 3 70

lemma c45_noDvdFrom_spec (p d fuel : ℕ) (hd : Odd d) (h : c44_noDvdFrom p d fuel = true) :
    ∀ k, Odd k → d ≤ k → k * k ≤ p → k < d + 2 * fuel → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero =>
    intro k _ hdk _ hlt
    omega
  | succ m ih =>
    intro k hk hdk hkk hlt hdvd
    rw [c44_noDvdFrom.eq_2] at h
    by_cases hlt_d : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp [hlt_d] at h
      by_cases hmod : p % d = 0
      · simp [hmod] at h
      · simp [hmod] at h
        by_cases hkd : k = d
        · subst hkd
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · rcases hd with ⟨a, rfl⟩
          rcases hk with ⟨b, rfl⟩
          have hd2 : Odd (2 * a + 1 + 2) := ⟨a + 1, by omega⟩
          exact ih (2 * a + 1 + 2) hd2 h (2 * b + 1) ⟨b, rfl⟩ (by omega) hkk (by omega) hdvd

lemma c45_small_pi_direct (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i ≤ 35) :
    c6_primeCountLt (i + 1) < i ∧ i ^ i < 221 ^ (i - c6_primeCountLt (i + 1)) := by
  have hall : ∀ k ∈ Finset.Icc 2 35,
      c6_primeCountLt (k + 1) < k ∧ k ^ k < 221 ^ (k - c6_primeCountLt (k + 1)) := by
    decide
  exact hall i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)

def c45_validConstLadder (g : ℕ) : List ℕ → Bool
  | [] => true
  | [p] => c44_isPrimeFast p && decide (p < 19881)
  | p :: q :: rest =>
      c44_isPrimeFast p && decide (p < 19881) && decide (p < q) && decide (q ≤ p + g) &&
        c45_validConstLadder g (q :: rest)

def c45_L_8_13 : List ℕ := [13, 19, 23, 31, 37, 43, 47, 53, 61, 67, 73, 79, 83, 89, 97, 103, 109, 113]

def c45_L_14_35 : List ℕ := [23, 37, 47, 61, 73, 83, 97, 109, 113, 127, 139, 151, 163, 173, 181, 193, 199, 211]

def c45_L_m0 : List ℕ := [71, 107, 139, 173, 199, 233, 269, 293, 317, 353, 389, 421, 457, 491]

def c45_L_m1 : List ℕ := [499, 541, 577, 619, 661, 701, 743, 773, 811, 853, 887, 929, 971]

def c45_L_m2 : List ℕ := [997, 1061, 1123, 1187, 1249, 1307, 1367, 1429, 1493, 1553, 1613, 1669, 1733, 1789, 1847, 1907, 1951]

def c45_L_m3 : List ℕ := [1999, 2089, 2179, 2273, 2357, 2447, 2543, 2633, 2729, 2819, 2909, 3001, 3089, 3181, 3271, 3361, 3457, 3547, 3643, 3739, 3833, 3929]

def c45_L_m4 : List ℕ := [3989, 4133, 4273, 4409, 4549, 4691, 4831, 4973, 5113, 5237, 5381, 5521, 5659, 5801, 5939, 6079, 6221, 6361, 6491, 6619, 6763, 6907, 7043, 7187, 7331, 7459, 7603, 7741, 7883]

def c45_L_m5 : List ℕ := [7993, 8209, 8429, 8647, 8867, 9067, 9283, 9497, 9697, 9907, 10111, 10331, 10531, 10739, 10957, 11177, 11393, 11597, 11813, 12011, 12227, 12437, 12653, 12853, 13063, 13267, 13487, 13697, 13913, 14107, 14327, 14543, 14759, 14969, 15187, 15401, 15619, 15823, 16033, 16253, 16453, 16673, 16889, 17107]

lemma c45_prime_of_isPrimeFast (p : ℕ) (hlt : p < 19881) (h : c44_isPrimeFast p = true) :
    p.Prime := by
  unfold c44_isPrimeFast at h
  by_cases h2 : p < 2
  · simp [h2] at h
  · simp only [h2, ↓reduceIte] at h
    by_cases heq2 : p = 2
    · subst heq2
      exact Nat.prime_two
    · have hb2 : (p == 2) = false := beq_false_of_ne heq2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases heven : p % 2 = 0
      · have hbe : (p % 2 == 0) = true := beq_iff_eq.mpr heven
        simp only [hbe, ↓reduceIte] at h
        exact absurd h (by decide)
      · have hbe : (p % 2 == 0) = false := beq_false_of_ne heven
        simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
        by_contra hnp
        set m := p.minFac
        have hm_prime : m.Prime := Nat.minFac_prime (by omega)
        have hm_dvd : m ∣ p := Nat.minFac_dvd p
        have hm_sq : m * m ≤ p := by
          have := Nat.minFac_sq_le_self (by omega) hnp
          simpa [sq] using this
        have hm_ne2 : m ≠ 2 := by
          intro hm2
          rw [hm2] at hm_dvd
          exact heven (Nat.mod_eq_zero_of_dvd hm_dvd)
        have hm_odd : Odd m := by
          rcases hm_prime.eq_two_or_odd with h' | h'
          · exact absurd h' hm_ne2
          · exact Nat.odd_iff.mpr h'
        have hm3 : 3 ≤ m := by
          have := hm_prime.two_le
          omega
        have hm_lt : m < 3 + 2 * 70 := by
          by_contra hge
          have h141 : 141 ≤ m := by omega
          have : 141 * 141 ≤ m * m := Nat.mul_le_mul h141 h141
          omega
        exact c45_noDvdFrom_spec p 3 70 ⟨1, rfl⟩ h m hm_odd hm3 hm_sq hm_lt hm_dvd

lemma c45_constLadder_witness (g n i : ℕ) (L : List ℕ) (hL : L ≠ [])
    (hvalid : c45_validConstLadder g L = true) (hgi : g ≤ i)
    (hlo : L.head hL ≤ n) (hhi : n < L.getLast hL + g) :
    ∃ p, p.Prime ∧ n - i < p ∧ p ≤ n := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [c45_validConstLadder, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      simp only [List.head_cons, List.getLast_singleton] at hlo hhi
      have hp : a.Prime := c45_prime_of_isPrimeFast a hvalid.2 hvalid.1
      have ha_pos : 0 < a := hp.pos
      exact ⟨a, hp, by omega, hlo⟩
    | cons b tl =>
      simp only [c45_validConstLadder, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      simp only [List.head_cons] at hlo
      by_cases hnb : n < b
      · have hp : a.Prime := c45_prime_of_isPrimeFast a hvalid.1.1.1.2 hvalid.1.1.1.1
        have ha_pos : 0 < a := hp.pos
        exact ⟨a, hp, by omega, hlo⟩
      · have hne : b :: tl ≠ [] := List.cons_ne_nil b tl
        have hlast : (a :: b :: tl).getLast hL = (b :: tl).getLast hne :=
          List.getLast_cons hne
        rw [hlast] at hhi
        exact ih hne hvalid.2 (by simp; omega) hhi

lemma c45_sylvester_of_constLadder (g n i : ℕ) (L : List ℕ) (hL : L ≠ [])
    (hvalid : c45_validConstLadder g L = true) (h2i : 2 * i ≤ n) (hgi : g ≤ i)
    (hlo : L.head hL ≤ n) (hhi : n < L.getLast hL + g) :
    ∃ p, Nat.Prime p ∧ i < p ∧ p ∣ n.choose i := by
  rcases c45_constLadder_witness g n i L hL hvalid hgi hlo hhi with ⟨p, hp, hgt, hle⟩
  exact ⟨p, hp, by omega, c44_sylvester_of_dvd_in_Ioc n i p p hp (by omega) (by omega) hgt hle dvd_rfl⟩

lemma c45_small_n_ub (n i B : ℕ) (h2i : 2 * i ≤ n)
    (hno : ∀ p, p.Prime → i < p → ¬ p ∣ n.choose i)
    (hki : c6_primeCountLt (i + 1) < i)
    (hpow : i ^ i < (B + 1) ^ (i - c6_primeCountLt (i + 1))) :
    n ≤ B := by
  by_contra hgt
  set k := c6_primeCountLt (i + 1)
  have h1 := c44_pow_le_pow_mul_choose n i (by omega)
  have h2 := c43_choose_le_pow_primeCountLt n i i (by omega) (by omega) hno
  have hmul : n ^ (i - k) * n ^ k ≤ i ^ i * n ^ k := by
    calc n ^ (i - k) * n ^ k = n ^ (i - k + k) := (pow_add n (i - k) k).symm
      _ = n ^ i := by rw [Nat.sub_add_cancel (le_of_lt hki)]
      _ ≤ i ^ i * n.choose i := h1
      _ ≤ i ^ i * n ^ k := Nat.mul_le_mul_left _ h2
  have hle : n ^ (i - k) ≤ i ^ i := Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) k)
  have hB : (B + 1) ^ (i - k) ≤ n ^ (i - k) := Nat.pow_le_pow_left (by omega) (i - k)
  omega

lemma c46_prod_Ioc_eq_factorial_mul_choose (n i : ℕ) (hin : i ≤ n) :
    ∏ m ∈ Finset.Ioc (n - i) n, m = i.factorial * n.choose i := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction i with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := by omega
    have hset : Finset.Ioc (n - (k + 1)) n = insert (n - k) (Finset.Ioc (n - k) n) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : n - k ∉ Finset.Ioc (n - k) n := by
      simp only [Finset.mem_Ioc, lt_self_iff_false, false_and, not_false_eq_true]
    rw [hset, Finset.prod_insert hnotmem, ih hkn, Nat.descFactorial_succ]

lemma c46_sylvester_i1 (n : ℕ) (hle : 1 ≤ n / 2) :
    ∃ p, Nat.Prime p ∧ 1 < p ∧ p ∣ n.choose 1 := by
  rw [Nat.choose_one_right]
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  exact ⟨p, hp, hp.one_lt, hdvd⟩

lemma c46_sylvester_8to13 (n i : ℕ) (hi1 : 8 ≤ i) (hi2 : i ≤ 13) (h2i : 2 * i ≤ n) :
    ∃ p, Nat.Prime p ∧ i < p ∧ p ∣ n.choose i := by
  by_contra hno
  have hno' : ∀ p, p.Prime → i < p → ¬ p ∣ n.choose i := fun p hp hlt hd => hno ⟨p, hp, hlt, hd⟩
  have hpi : c6_primeCountLt (i + 1) < i ∧ i ^ i < 121 ^ (i - c6_primeCountLt (i + 1)) := by
    interval_cases i <;> decide
  have hnle : n ≤ 120 := c45_small_n_ub n i 120 h2i hno' hpi.1 hpi.2
  have hL : c45_L_8_13 ≠ [] := by decide
  have hval : c45_validConstLadder 8 c45_L_8_13 = true := by decide
  have hhd : c45_L_8_13.head hL = 13 := rfl
  have hlt : c45_L_8_13.getLast hL = 113 := rfl
  exact hno (c45_sylvester_of_constLadder 8 n i c45_L_8_13 hL hval h2i hi1 (by omega) (by omega))

lemma c46_sylvester_14to35 (n i : ℕ) (hi1 : 14 ≤ i) (hi2 : i ≤ 35) (h2i : 2 * i ≤ n) :
    ∃ p, Nat.Prime p ∧ i < p ∧ p ∣ n.choose i := by
  by_contra hno
  have hno' : ∀ p, p.Prime → i < p → ¬ p ∣ n.choose i := fun p hp hlt hd => hno ⟨p, hp, hlt, hd⟩
  have hpi := c45_small_pi_direct i (by omega) hi2
  have hnle : n ≤ 220 := c45_small_n_ub n i 220 h2i hno' hpi.1 hpi.2
  have hL : c45_L_14_35 ≠ [] := by decide
  have hval : c45_validConstLadder 14 c45_L_14_35 = true := by decide
  have hhd : c45_L_14_35.head hL = 23 := rfl
  have hlt : c45_L_14_35.getLast hL = 211 := rfl
  exact hno (c45_sylvester_of_constLadder 14 n i c45_L_14_35 hL hval h2i hi1 (by omega) (by omega))

lemma c46_sylvester_36to349 (n i : ℕ) (hi1 : 36 ≤ i) (hi2 : i ≤ 349) (h2i : 2 * i ≤ n) :
    ∃ p, Nat.Prime p ∧ i < p ∧ p ∣ n.choose i := by
  by_cases hcube : i ^ 5 ≤ n ^ 3
  · exact c44_sylvester_of_cube_ge_pow5 n i hi1 (by omega) hcube
  · have hlt : n ^ 3 < i ^ 5 := Nat.lt_of_not_ge hcube
    have hlt_of : ∀ A B : ℕ, i ≤ A → A ^ 5 < B ^ 3 → n < B := by
      intro A B hA hAB
      by_contra hge
      have h1 : B ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : i ^ 5 ≤ A ^ 5 := Nat.pow_le_pow_left hA 5
      omega
    by_cases hn0 : n < 527
    · have hL : c45_L_m0 ≠ [] := by decide
      have hv : c45_validConstLadder 36 c45_L_m0 = true := by decide
      have h1 : c45_L_m0.head hL = 71 := rfl
      have h2 : c45_L_m0.getLast hL = 491 := rfl
      exact c45_sylvester_of_constLadder 36 n i c45_L_m0 hL hv h2i hi1 (by omega) (by omega)
    · have hi42 : 42 ≤ i := by
        by_contra h; exact hn0 (hlt_of 41 527 (by omega) (by decide))
      by_cases hn1 : n < 1013
      · have hL : c45_L_m1 ≠ [] := by decide
        have hv : c45_validConstLadder 42 c45_L_m1 = true := by decide
        have h1 : c45_L_m1.head hL = 499 := rfl
        have h2 : c45_L_m1.getLast hL = 971 := rfl
        exact c45_sylvester_of_constLadder 42 n i c45_L_m1 hL hv h2i hi42 (by omega) (by omega)
      · have hi64 : 64 ≤ i := by
          by_contra h; exact hn1 (hlt_of 63 1013 (by omega) (by decide))
        by_cases hn2 : n < 2015
        · have hL : c45_L_m2 ≠ [] := by decide
          have hv : c45_validConstLadder 64 c45_L_m2 = true := by decide
          have h1 : c45_L_m2.head hL = 997 := rfl
          have h2 : c45_L_m2.getLast hL = 1951 := rfl
          exact c45_sylvester_of_constLadder 64 n i c45_L_m2 hL hv h2i hi64 (by omega) (by omega)
        · have hi96 : 96 ≤ i := by
            by_contra h; exact hn2 (hlt_of 95 2015 (by omega) (by decide))
          by_cases hn3 : n < 4025
          · have hL : c45_L_m3 ≠ [] := by decide
            have hv : c45_validConstLadder 96 c45_L_m3 = true := by decide
            have h1 : c45_L_m3.head hL = 1999 := rfl
            have h2 : c45_L_m3.getLast hL = 3929 := rfl
            exact c45_sylvester_of_constLadder 96 n i c45_L_m3 hL hv h2i hi96 (by omega) (by omega)
          · have hi145 : 145 ≤ i := by
              by_contra h; exact hn3 (hlt_of 144 4025 (by omega) (by decide))
            by_cases hn4 : n < 8028
            · have hL : c45_L_m4 ≠ [] := by decide
              have hv : c45_validConstLadder 145 c45_L_m4 = true := by decide
              have h1 : c45_L_m4.head hL = 3989 := rfl
              have h2 : c45_L_m4.getLast hL = 7883 := rfl
              exact c45_sylvester_of_constLadder 145 n i c45_L_m4 hL hv h2i hi145 (by omega) (by omega)
            · have hi220 : 220 ≤ i := by
                by_contra h; exact hn4 (hlt_of 219 8028 (by omega) (by decide))
              have hn5 : n < 17327 := hlt_of 349 17327 hi2 (by decide)
              have hL : c45_L_m5 ≠ [] := by decide
              have hv : c45_validConstLadder 220 c45_L_m5 = true := by decide
              have h1 : c45_L_m5.head hL = 7993 := rfl
              have h2 : c45_L_m5.getLast hL = 17107 := rfl
              exact c45_sylvester_of_constLadder 220 n i c45_L_m5 hL hv h2i hi220 (by omega) (by omega)

lemma c47_sylvester_2to7 (n i : ℕ) (hi1 : 2 ≤ i) (hi2 : i ≤ 7) (h2i : 2 * i ≤ n) :
    ∃ p, Nat.Prime p ∧ i < p ∧ p ∣ n.choose i := by
  by_contra hno
  push Not at hno
  have hn93 : n ≤ 93 := by
    have hki : c6_primeCountLt (i + 1) < i := by
      have : ∀ k ∈ Finset.Icc 2 7, c6_primeCountLt (k + 1) < k := by decide
      exact this i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)
    have hpow : i ^ i < (93 + 1) ^ (i - c6_primeCountLt (i + 1)) := by
      have : ∀ k ∈ Finset.Icc 2 7, k ^ k < (93 + 1) ^ (k - c6_primeCountLt (k + 1)) := by decide
      exact this i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)
    exact c45_small_n_ub n i 93 h2i hno hki hpow
  have hcheck : ∀ k ∈ Finset.Icc 2 7, ∀ m ∈ Finset.Icc (2 * k) 93,
      ∃ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ),
        k < p ∧ p ≤ m ∧ m % p < k := by decide
  have hprimes : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ),
      Nat.Prime p := by decide
  rcases hcheck i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩) n (Finset.mem_Icc.mpr ⟨h2i, hn93⟩) with
    ⟨p, hpL, hip, hpn, hmod⟩
  have hp : Nat.Prime p := hprimes p hpL
  set m := n - n % p
  have hm_mem : m ∈ Finset.Ioc (n - i) n := by
    rw [Finset.mem_Ioc]
    omega
  have hpm : p ∣ m := by
    refine ⟨n / p, ?_⟩
    have := Nat.div_add_mod n p
    omega
  have hprod_dvd : p ∣ i.factorial * n.choose i := by
    rw [← c46_prod_Ioc_eq_factorial_mul_choose n i (by omega)]
    exact dvd_trans hpm (Finset.dvd_prod_of_mem (fun x => x) hm_mem)
  have hnot_fac : ¬ p ∣ i.factorial := by
    rw [hp.dvd_factorial]
    omega
  have hpc : p ∣ n.choose i := (hp.dvd_mul.mp hprod_dvd).resolve_left hnot_fac
  exact hno p hp hip hpc

lemma c47_sylvester_8to349 (n i : ℕ) (hi1 : 8 ≤ i) (hi2 : i ≤ 349) (h2i : 2 * i ≤ n) :
    ∃ p, Nat.Prime p ∧ i < p ∧ p ∣ n.choose i := by
  by_cases h13 : i ≤ 13
  · exact c46_sylvester_8to13 n i hi1 h13 h2i
  · by_cases h35 : i ≤ 35
    · exact c46_sylvester_14to35 n i (by omega) h35 h2i
    · exact c46_sylvester_36to349 n i (by omega) hi2 h2i

lemma c47_ge350_pow6 (n i B : ℕ) (hi : 1 ≤ i) (h2i : 2 * i ≤ n)
    (hno : ∀ p, Nat.Prime p → i < p → ¬ p ∣ n.choose i)
    (hB : ∀ p, p.Prime → B < p → p ≤ i → padicValNat p (n.choose i) = 0) :
    (n.choose i) ^ 6 ≤ n ^ (2 * (Nat.sqrt n + 7)) * 12 ^ (3 * B) := by
  set s := Nat.sqrt n + 7
  have hne : n.choose i ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  set m := Nat.sqrt n + 1
  have hchoose_le : n.choose i ≤ n ^ c6_primeCountLt m *
      ∏ p ∈ (Finset.Iic B).filter Nat.Prime, p := by
    have hfact : ∏ p ∈ (n.choose i).primeFactors, p ^ ((n.choose i).factorization p) = n.choose i :=
      Nat.prod_factorization_pow_eq_self hne
    rw [← hfact]
    rw [← Finset.prod_filter_mul_prod_filter_not (n.choose i).primeFactors (fun p => p < m)]
    apply Nat.mul_le_mul
    · have hsub1 : (n.choose i).primeFactors.filter (fun p => p < m) ⊆
          (Finset.range m).filter Nat.Prime := by
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_range.mpr hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
      calc ∏ p ∈ (n.choose i).primeFactors.filter (fun p => p < m),
            p ^ ((n.choose i).factorization p)
          ≤ ∏ _p ∈ (n.choose i).primeFactors.filter (fun p => p < m), n := by
            apply Finset.prod_le_prod
            intro p hp
            have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            rw [Nat.factorization_def _ hprime]
            exact c43_pow_padicValNat_choose_le n i p (by omega) (by omega) hprime
        _ = n ^ ((n.choose i).primeFactors.filter (fun p => p < m)).card := by
            rw [Finset.prod_const]
        _ ≤ n ^ c6_primeCountLt m :=
            Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub1)
    · rw [← Finset.prod_filter_mul_prod_filter_not
        ((n.choose i).primeFactors.filter (fun p => ¬ p < m)) (fun p => p ≤ B)]
      have hone : ∏ p ∈ ((n.choose i).primeFactors.filter (fun p => ¬ p < m)).filter
          (fun p => ¬ p ≤ B), p ^ ((n.choose i).factorization p) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1.1
        have hdvd : p ∣ n.choose i := Nat.dvd_of_mem_primeFactors hp.1.1
        have hpi : p ≤ i := by
          by_contra hgt
          exact hno p hprime (by omega) hdvd
        rw [Nat.factorization_def _ hprime, hB p hprime (by omega) hpi, pow_zero]
      rw [hone, mul_one]
      have hsub2 : ((n.choose i).primeFactors.filter (fun p => ¬ p < m)).filter
          (fun p => p ≤ B) ⊆ (Finset.Iic B).filter Nat.Prime := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_Iic.mpr hp.2, Nat.prime_of_mem_primeFactors hp.1.1⟩
      calc ∏ p ∈ ((n.choose i).primeFactors.filter (fun p => ¬ p < m)).filter (fun p => p ≤ B),
            p ^ ((n.choose i).factorization p)
          ≤ ∏ p ∈ ((n.choose i).primeFactors.filter (fun p => ¬ p < m)).filter (fun p => p ≤ B),
            p := by
            apply Finset.prod_le_prod
            intro p hp
            rw [Finset.mem_filter, Finset.mem_filter] at hp
            have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1.1
            have hsq : Nat.sqrt n + 1 ≤ p := Nat.le_of_not_lt hp.1.2
            have hnsq : n < p ^ 2 := by
              have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
              have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ p * p := Nat.mul_le_mul hsq hsq
              linarith [sq p]
            have hpow := c43_pow_padicValNat_choose_le n i p (by omega) (by omega) hprime
            have hvle : padicValNat p (n.choose i) ≤ 1 := by
              by_contra h2
              have hge2 : p ^ 2 ≤ p ^ padicValNat p (n.choose i) :=
                Nat.pow_le_pow_right hprime.pos (by omega)
              omega
            rw [Nat.factorization_def _ hprime]
            calc p ^ padicValNat p (n.choose i) ≤ p ^ 1 := Nat.pow_le_pow_right hprime.pos hvle
              _ = p := pow_one p
        _ ≤ ∏ p ∈ (Finset.Iic B).filter Nat.Prime, p := by
            apply Finset.prod_le_prod_of_subset_of_one_le hsub2
            intro p hp _
            exact (Finset.mem_filter.mp hp).2.pos
  have h3pi : 3 * c6_primeCountLt m ≤ s := by
    have := c43_three_mul_primeCountLt_le m
    omega
  have hprim : (∏ p ∈ (Finset.Iic B).filter Nat.Prime, p) ^ 2 ≤ 12 ^ B :=
    c43_primorial_sq_le_twelve_pow B
  calc (n.choose i) ^ 6
      ≤ (n ^ c6_primeCountLt m * ∏ p ∈ (Finset.Iic B).filter Nat.Prime, p) ^ 6 :=
        Nat.pow_le_pow_left hchoose_le 6
    _ = (n ^ c6_primeCountLt m) ^ 6 * (∏ p ∈ (Finset.Iic B).filter Nat.Prime, p) ^ 6 :=
        mul_pow _ _ 6
    _ = n ^ (2 * (3 * c6_primeCountLt m)) *
          ((∏ p ∈ (Finset.Iic B).filter Nat.Prime, p) ^ 2) ^ 3 := by
        rw [← pow_mul, ← pow_mul, show c6_primeCountLt m * 6 = 2 * (3 * c6_primeCountLt m) by ring]
    _ ≤ n ^ (2 * s) * (12 ^ B) ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left hprim 3)
    _ = n ^ (2 * s) * 12 ^ (3 * B) := by
        rw [← pow_mul, Nat.mul_comm B 3]

lemma c47_ge350_band (n i c A : ℕ) (hi : 1 ≤ i) (h2i : 2 * i ≤ n)
    (hpow6_i : (n.choose i) ^ 6 ≤ n ^ (2 * (Nat.sqrt n + 7)) * 12 ^ (3 * i))
    (hci : c * i ≤ n) (hcA : 2 ^ A * 12 ^ 3 ≤ c ^ 6) :
    A * i < 2 * (Nat.log 2 n + 1) * (Nat.sqrt n + 7) := by
  set s := Nat.sqrt n + 7
  set L := Nat.log 2 n + 1
  have hn_lt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have h1 : c ^ (6 * i) * i ^ (6 * i) ≤ i ^ (6 * i) * n ^ (2 * s) * 12 ^ (3 * i) := by
    calc c ^ (6 * i) * i ^ (6 * i)
        = (c * i) ^ (6 * i) := (mul_pow c i (6 * i)).symm
      _ ≤ n ^ (6 * i) := Nat.pow_le_pow_left hci (6 * i)
      _ = (n ^ i) ^ 6 := by rw [← pow_mul, Nat.mul_comm i 6]
      _ ≤ (i ^ i * n.choose i) ^ 6 :=
          Nat.pow_le_pow_left (c44_pow_le_pow_mul_choose n i (by omega)) 6
      _ = i ^ (6 * i) * (n.choose i) ^ 6 := by rw [mul_pow, ← pow_mul, Nat.mul_comm i 6]
      _ ≤ i ^ (6 * i) * (n ^ (2 * s) * 12 ^ (3 * i)) := Nat.mul_le_mul_left _ hpow6_i
      _ = i ^ (6 * i) * n ^ (2 * s) * 12 ^ (3 * i) := by ring
  have h2 : 2 ^ (A * i) * (i ^ (6 * i) * 12 ^ (3 * i)) ≤
      n ^ (2 * s) * (i ^ (6 * i) * 12 ^ (3 * i)) := by
    calc 2 ^ (A * i) * (i ^ (6 * i) * 12 ^ (3 * i))
        = (2 ^ A * 12 ^ 3) ^ i * i ^ (6 * i) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ (c ^ 6) ^ i * i ^ (6 * i) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcA i)
      _ = c ^ (6 * i) * i ^ (6 * i) := by rw [← pow_mul]
      _ ≤ i ^ (6 * i) * n ^ (2 * s) * 12 ^ (3 * i) := h1
      _ = n ^ (2 * s) * (i ^ (6 * i) * 12 ^ (3 * i)) := by ring
  have h3 : 2 ^ (A * i) ≤ n ^ (2 * s) :=
    Nat.le_of_mul_le_mul_right h2 (mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
  have h4 : 2 ^ (A * i) < 2 ^ (2 * L * s) := by
    calc 2 ^ (A * i) ≤ n ^ (2 * s) := h3
      _ < (2 ^ L) ^ (2 * s) := Nat.pow_lt_pow_left hn_lt (by omega)
      _ = 2 ^ (2 * L * s) := by rw [← pow_mul, show L * (2 * s) = 2 * L * s by ring]
  by_contra hge
  exact Nat.not_lt.mpr (Nat.pow_le_pow_right (by omega) (by omega)) h4

lemma c47_ge350_lt8i (n i : ℕ) (hi : 350 ≤ i) (h2i : 2 * i ≤ n) (h8i : n < 8 * i)
    (hno : ∀ p, Nat.Prime p → i < p → ¬ p ∣ n.choose i) : False := by
  set s := Nat.sqrt n + 7
  set L := Nat.log 2 n + 1
  have hn_lt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have h2_le : 2 ^ (L - 1) ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hsq_le : (Nat.sqrt n) ^ 2 ≤ n := by
    rw [sq]
    exact Nat.sqrt_le n
  have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
    calc 2 ^ L = 2 ^ ((L - 1) + 1) := rfl
      _ = 2 * 2 ^ (L - 1) := by rw [pow_succ, mul_comm]
  have hpow6_i : (n.choose i) ^ 6 ≤ n ^ (2 * s) * 12 ^ (3 * i) :=
    c47_ge350_pow6 n i i (by omega) h2i hno (fun _ _ h1 h2 => by omega)
  have hk4 : ∀ d : ℕ, (16 + d) ^ 4 ≤ 2 ^ (16 + d) := by
    intro d
    induction d with
    | zero => decide
    | succ d ih =>
      have hstep : 6 * (16 + d + 1) ≤ 7 * (16 + d) := by omega
      have h1 : 1296 * (16 + d + 1) ^ 4 ≤ 2401 * (16 + d) ^ 4 := by
        calc 1296 * (16 + d + 1) ^ 4 = (6 * (16 + d + 1)) ^ 4 := by ring
          _ ≤ (7 * (16 + d)) ^ 4 := Nat.pow_le_pow_left hstep 4
          _ = 2401 * (16 + d) ^ 4 := by ring
      have h2 : (16 + d + 1) ^ 4 ≤ 2 * (16 + d) ^ 4 := by omega
      calc (16 + (d + 1)) ^ 4 = (16 + d + 1) ^ 4 := by ring
        _ ≤ 2 * (16 + d) ^ 4 := h2
        _ ≤ 2 * 2 ^ (16 + d) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (16 + (d + 1)) := by rw [← Nat.add_assoc, pow_succ, mul_comm]
  have h27 : 27 ^ i ≤ (2 * i + 1) ^ 6 * n ^ (2 * s) := by
    by_cases h3i : n ≤ 3 * i
    · have hpadic0 : ∀ p, p.Prime → n / 3 < p → p ≤ i → padicValNat p (n.choose i) = 0 := by
        intro p hp hlo hhi
        have : Fact p.Prime := ⟨hp⟩
        have hn3p : n < 3 * p := by omega
        have hp3 : 3 ≤ p := by omega
        have hnsq : n < p ^ 2 := by
          have : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
          nlinarith [sq p]
        have hlog : Nat.log p n < 2 := by
          rw [Nat.log_lt_iff_lt_pow hp.one_lt (by omega : n ≠ 0)]
          exact hnsq
        rw [padicValNat_choose (by omega : i ≤ n) hlog]
        have hico : Finset.Ico 1 2 = {1} := by decide
        rw [hico, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r hr
        rw [Finset.mem_singleton] at hr
        subst hr
        rw [pow_one]
        have hi_mod : i % p = i - p := by
          rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_of_lt (by omega)]
        have hni_mod : (n - i) % p = n - i - p := by
          rw [Nat.mod_eq_sub_mod (by omega : p ≤ n - i), Nat.mod_eq_of_lt (by omega)]
        omega
      have hpow6_3 : (n.choose i) ^ 6 ≤ n ^ (2 * s) * 12 ^ n :=
        le_trans (c47_ge350_pow6 n i (n / 3) (by omega) h2i hno hpadic0)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      set d := n - 2 * i
      have hnd : n = 2 * i + d := by omega
      have hbase : 3 ^ d * 4 ^ i ≤ (2 * i + 1) * 2 ^ d * n.choose i := by
        calc 3 ^ d * 4 ^ i
            ≤ 3 ^ d * ((2 * i + 1) * (2 * i).choose i) :=
              Nat.mul_le_mul_left _ (c43_four_pow_le_centralBinom i)
          _ = (2 * i + 1) * (3 ^ d * (2 * i).choose i) := by ring
          _ ≤ (2 * i + 1) * (2 ^ d * n.choose i) :=
              Nat.mul_le_mul_left _ (c43_pow_three_mul_centralBinom_le n i h2i h3i)
          _ = (2 * i + 1) * 2 ^ d * n.choose i := by ring
      have hid : 27 ^ i * (12 ^ n * 2 ^ (6 * d)) ≤ 3 ^ (6 * d) * 4 ^ (6 * i) := by
        set r := i - d
        have hir : i = d + r := by omega
        calc 27 ^ i * (12 ^ n * 2 ^ (6 * d))
            = 27 ^ i * (12 ^ (2 * i) * 12 ^ d * 2 ^ (6 * d)) := by
                rw [hnd, pow_add]
          _ = (27 * 12 ^ 2) ^ i * (12 * 2 ^ 6) ^ d := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 i, Nat.mul_comm 6 d]
                ring
          _ = (3888 * 768) ^ d * 3888 ^ r := by
                rw [hir, pow_add, show 27 * 12 ^ 2 = 3888 by decide,
                    show 12 * 2 ^ 6 = 768 by decide, mul_pow]
                ring
          _ = (4096 * 729) ^ d * 3888 ^ r := by
                rw [show 3888 * 768 = 4096 * 729 by decide]
          _ ≤ (4096 * 729) ^ d * 4096 ^ r :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) r)
          _ = 729 ^ d * 4096 ^ i := by rw [hir, pow_add, mul_pow]; ring
          _ = 3 ^ (6 * d) * 4 ^ (6 * i) := by
                rw [show (729 : ℕ) = 3 ^ 6 by decide, show (4096 : ℕ) = 4 ^ 6 by decide,
                    ← pow_mul, ← pow_mul]
      have hmul : 27 ^ i * (12 ^ n * 2 ^ (6 * d)) ≤
          (2 * i + 1) ^ 6 * n ^ (2 * s) * (12 ^ n * 2 ^ (6 * d)) := by
        calc 27 ^ i * (12 ^ n * 2 ^ (6 * d))
            ≤ 3 ^ (6 * d) * 4 ^ (6 * i) := hid
          _ = (3 ^ d * 4 ^ i) ^ 6 := by
                rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d 6, Nat.mul_comm i 6]
          _ ≤ ((2 * i + 1) * 2 ^ d * n.choose i) ^ 6 := Nat.pow_le_pow_left hbase 6
          _ = (2 * i + 1) ^ 6 * 2 ^ (6 * d) * (n.choose i) ^ 6 := by
                rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm d 6]
          _ ≤ (2 * i + 1) ^ 6 * 2 ^ (6 * d) * (n ^ (2 * s) * 12 ^ n) :=
                Nat.mul_le_mul_left _ hpow6_3
          _ = (2 * i + 1) ^ 6 * n ^ (2 * s) * (12 ^ n * 2 ^ (6 * d)) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
    · have hch_mono : (3 * i).choose i ≤ n.choose i := Nat.choose_le_choose i (by omega)
      have hbase : 12 ^ i ≤ (2 * i + 1) * 2 ^ i * n.choose i := by
        have h3sub : 3 * i - 2 * i = i := by omega
        have h3le := c43_pow_three_mul_centralBinom_le (3 * i) i (by omega) le_rfl
        rw [h3sub] at h3le
        calc 12 ^ i = (3 * 4) ^ i := by rfl
          _ = 3 ^ i * 4 ^ i := mul_pow 3 4 i
          _ ≤ 3 ^ i * ((2 * i + 1) * (2 * i).choose i) :=
              Nat.mul_le_mul_left _ (c43_four_pow_le_centralBinom i)
          _ = (2 * i + 1) * (3 ^ i * (2 * i).choose i) := by ring
          _ ≤ (2 * i + 1) * (2 ^ i * (3 * i).choose i) := Nat.mul_le_mul_left _ h3le
          _ ≤ (2 * i + 1) * (2 ^ i * n.choose i) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hch_mono)
          _ = (2 * i + 1) * 2 ^ i * n.choose i := by ring
      have hmul : 27 ^ i * (2 ^ (6 * i) * 12 ^ (3 * i)) ≤
          (2 * i + 1) ^ 6 * n ^ (2 * s) * (2 ^ (6 * i) * 12 ^ (3 * i)) := by
        calc 27 ^ i * (2 ^ (6 * i) * 12 ^ (3 * i))
            = (27 * 2 ^ 6 * 12 ^ 3) ^ i := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
          _ = (12 ^ 6) ^ i := by rw [show 27 * 2 ^ 6 * 12 ^ 3 = 12 ^ 6 by decide]
          _ = (12 ^ i) ^ 6 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 6 i]
          _ ≤ ((2 * i + 1) * 2 ^ i * n.choose i) ^ 6 := Nat.pow_le_pow_left hbase 6
          _ = (2 * i + 1) ^ 6 * 2 ^ (6 * i) * (n.choose i) ^ 6 := by
                rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm i 6]
          _ ≤ (2 * i + 1) ^ 6 * 2 ^ (6 * i) * (n ^ (2 * s) * 12 ^ (3 * i)) :=
                Nat.mul_le_mul_left _ hpow6_i
          _ = (2 * i + 1) ^ 6 * n ^ (2 * s) * (2 ^ (6 * i) * 12 ^ (3 * i)) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
  have hlt9 : 9 * i < 4 * L * (Nat.sqrt n + 10) := by
    have h2p : 2 ^ (9 * i) < 2 ^ (4 * L * (Nat.sqrt n + 10)) := by
      calc 2 ^ (9 * i) = 512 ^ i := by rw [show (512 : ℕ) = 2 ^ 9 by decide, ← pow_mul]
        _ < 729 ^ i := Nat.pow_lt_pow_left (by omega) (by omega)
        _ = (27 ^ i) ^ 2 := by
            rw [show (729 : ℕ) = 27 ^ 2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm 2 i]
        _ ≤ ((2 * i + 1) ^ 6 * n ^ (2 * s)) ^ 2 := Nat.pow_le_pow_left h27 2
        _ ≤ ((2 ^ L) ^ 6 * (2 ^ L) ^ (2 * s)) ^ 2 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul
              (Nat.pow_le_pow_left (by omega) 6)
              (Nat.pow_le_pow_left (le_of_lt hn_lt) _)) 2
        _ = 2 ^ (4 * L * (Nat.sqrt n + 10)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            ring
    by_contra hge
    exact Nat.not_lt.mpr (Nat.pow_le_pow_right (by omega) (by omega)) h2p
  by_cases hL12 : L ≤ 12
  · have h1 : 3 * i < 16 * Nat.sqrt n + 160 := by
      have : 4 * L * (Nat.sqrt n + 10) ≤ 48 * (Nat.sqrt n + 10) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    set t := 3 * i - 160
    have ht : t + 160 = 3 * i := by omega
    have ht_lt : t < 16 * Nat.sqrt n := by omega
    have : t ^ 2 < 256 * (Nat.sqrt n) ^ 2 := by nlinarith
    nlinarith
  · have hn4096 : 4096 ≤ n :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ L - 1)) h2_le
    have hsqrt64 : 64 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hL4 : L ^ 4 ≤ 4 * 2 ^ L := by
      by_cases h15 : L ≤ 15
      · have : ∀ k ∈ Finset.Icc 13 15, k ^ 4 ≤ 4 * 2 ^ k := by decide
        exact this L (Finset.mem_Icc.mpr ⟨by omega, h15⟩)
      · have := hk4 (L - 16)
        rw [Nat.add_sub_of_le (by omega)] at this
        omega
    have hL4_i : L ^ 4 ≤ 64 * i := by omega
    have h1 : 54 * i < 28 * L * Nat.sqrt n := by
      calc 54 * i = 6 * (9 * i) := by ring
        _ < 6 * (4 * L * (Nat.sqrt n + 10)) := Nat.mul_lt_mul_of_pos_left hlt9 (by omega)
        _ = 4 * L * (6 * (Nat.sqrt n + 10)) := by ring
        _ ≤ 4 * L * (7 * Nat.sqrt n) := Nat.mul_le_mul_left _ (by omega)
        _ = 28 * L * Nat.sqrt n := by ring
    have h2 : (54 * i) ^ 4 < (28 * L * Nat.sqrt n) ^ 4 := Nat.pow_lt_pow_left h1 (by omega)
    have h3 : (28 * L * Nat.sqrt n) ^ 4 ≤ 2517630976 * i ^ 3 := by
      calc (28 * L * Nat.sqrt n) ^ 4
          = 614656 * L ^ 4 * ((Nat.sqrt n) ^ 2) ^ 2 := by ring
        _ ≤ 614656 * (64 * i) * (8 * i) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hL4_i)
              (Nat.pow_le_pow_left (le_trans hsq_le (by omega)) 2)
        _ = 2517630976 * i ^ 3 := by ring
    have h4 : 2517630976 * i ^ 3 ≤ (54 * i) ^ 4 := by
      calc 2517630976 * i ^ 3 ≤ (8503056 * 513) * i ^ 3 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ (8503056 * i) * i ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = (54 * i) ^ 4 := by ring
    omega

lemma c47_ge350_ge64i (n i : ℕ) (hi : 350 ≤ i) (h64i : 64 * i ≤ n) (hsq_n : n < i ^ 2)
    (hno : ∀ p, Nat.Prime p → i < p → ¬ p ∣ n.choose i) : False := by
  set s := Nat.sqrt n + 7
  set L := Nat.log 2 n + 1
  have h2_le : 2 ^ (L - 1) ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hsq_le : (Nat.sqrt n) ^ 2 ≤ n := by
    rw [sq]
    exact Nat.sqrt_le n
  have hpow6_i : (n.choose i) ^ 6 ≤ n ^ (2 * s) * 12 ^ (3 * i) :=
    c47_ge350_pow6 n i i (by omega) (by omega) hno (fun _ _ h1 h2 => by omega)
  by_cases h3c : n ^ 2 < 64 * i ^ 3
  · have hlt := c47_ge350_band n i 64 25 (by omega) (by omega) hpow6_i h64i (by decide)
    have hsqrt149 : 149 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hL4_313 : L ^ 4 ≤ 313 * i := by
      by_cases hL18 : L ≤ 18
      · have h18 : L ^ 4 ≤ 18 ^ 4 := Nat.pow_le_pow_left hL18 4
        omega
      · have hL8 : ∀ d : ℕ, (19 + d) ^ 8 ≤ 97969 * 2 ^ (18 + d) := by
          intro d
          induction d with
          | zero => decide
          | succ d ih =>
            have hstep : 12 * (19 + d + 1) ≤ 13 * (19 + d) := by omega
            have h1 : 429981696 * (19 + d + 1) ^ 8 ≤ 815730721 * (19 + d) ^ 8 := by
              calc 429981696 * (19 + d + 1) ^ 8 = (12 * (19 + d + 1)) ^ 8 := by ring
                _ ≤ (13 * (19 + d)) ^ 8 := Nat.pow_le_pow_left hstep 8
                _ = 815730721 * (19 + d) ^ 8 := by ring
            have h2 : (19 + d + 1) ^ 8 ≤ 2 * (19 + d) ^ 8 := by omega
            calc (19 + (d + 1)) ^ 8 = (19 + d + 1) ^ 8 := by ring
              _ ≤ 2 * (19 + d) ^ 8 := h2
              _ ≤ 2 * (97969 * 2 ^ (18 + d)) := Nat.mul_le_mul_left 2 ih
              _ = 97969 * 2 ^ (18 + (d + 1)) := by
                  rw [← Nat.add_assoc, pow_succ]; ring
        have hsq8 : (L ^ 4) ^ 2 ≤ (313 * i) ^ 2 := by
          have h8 := hL8 (L - 19)
          rw [show 19 + (L - 19) = L by omega,
              show 18 + (L - 19) = L - 1 by omega] at h8
          calc (L ^ 4) ^ 2 = L ^ 8 := by ring
            _ ≤ 97969 * 2 ^ (L - 1) := h8
            _ ≤ 97969 * n := Nat.mul_le_mul_left _ h2_le
            _ ≤ 97969 * i ^ 2 := Nat.mul_le_mul_left _ (by omega)
            _ = (313 * i) ^ 2 := by ring
        nlinarith
    have h1 : 500 * i < 42 * L * Nat.sqrt n := by
      calc 500 * i = 20 * (25 * i) := by ring
        _ < 20 * (2 * L * s) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        _ = 2 * L * (20 * s) := by ring
        _ ≤ 2 * L * (21 * Nat.sqrt n) := Nat.mul_le_mul_left _ (by omega)
        _ = 42 * L * Nat.sqrt n := by ring
    have h2 : (500 * i) ^ 4 < (42 * L * Nat.sqrt n) ^ 4 :=
      Nat.pow_lt_pow_left h1 (by omega)
    have h3 : (42 * L * Nat.sqrt n) ^ 4 ≤ (500 * i) ^ 4 := by
      calc (42 * L * Nat.sqrt n) ^ 4
          = 3111696 * L ^ 4 * ((Nat.sqrt n) ^ 2) ^ 2 := by ring
        _ ≤ 3111696 * (313 * i) * n ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hL4_313)
              (Nat.pow_le_pow_left hsq_le 2)
        _ ≤ 3111696 * (313 * i) * (64 * i ^ 3) :=
            Nat.mul_le_mul_left _ (le_of_lt h3c)
        _ = 62333494272 * i ^ 4 := by ring
        _ ≤ 62500000000 * i ^ 4 := Nat.mul_le_mul_right _ (by decide)
        _ = (500 * i) ^ 4 := by ring
    omega
  · have hsqrt_lt : Nat.sqrt n < i := by
      by_contra hge
      have : i ^ 2 ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h1 : n ^ (6 * i) ≤ i ^ (6 * i) * n ^ (2 * i + 12) * 12 ^ (3 * i) := by
      calc n ^ (6 * i) = (n ^ i) ^ 6 := by rw [← pow_mul, Nat.mul_comm i 6]
        _ ≤ (i ^ i * n.choose i) ^ 6 :=
            Nat.pow_le_pow_left (c44_pow_le_pow_mul_choose n i (by omega)) 6
        _ = i ^ (6 * i) * (n.choose i) ^ 6 := by rw [mul_pow, ← pow_mul, Nat.mul_comm i 6]
        _ ≤ i ^ (6 * i) * (n ^ (2 * s) * 12 ^ (3 * i)) := Nat.mul_le_mul_left _ hpow6_i
        _ ≤ i ^ (6 * i) * (n ^ (2 * i + 12) * 12 ^ (3 * i)) :=
            Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
        _ = i ^ (6 * i) * n ^ (2 * i + 12) * 12 ^ (3 * i) := by ring
    have h2 : n ^ (4 * i - 12) ≤ i ^ (6 * i) * 12 ^ (3 * i) := by
      have hsplit : n ^ (6 * i) = n ^ (4 * i - 12) * n ^ (2 * i + 12) := by
        rw [← pow_add]; congr 1; omega
      have h1' : n ^ (4 * i - 12) * n ^ (2 * i + 12) ≤
          (i ^ (6 * i) * 12 ^ (3 * i)) * n ^ (2 * i + 12) := by
        rw [← hsplit]
        calc n ^ (6 * i) ≤ i ^ (6 * i) * n ^ (2 * i + 12) * 12 ^ (3 * i) := h1
          _ = i ^ (6 * i) * 12 ^ (3 * i) * n ^ (2 * i + 12) := by ring
      exact Nat.le_of_mul_le_mul_right h1' (pow_pos (by omega) _)
    have h3 : 64 ^ (4 * i - 12) ≤ i ^ 36 * 12 ^ (6 * i) := by
      have hsq2 : 64 ^ (4 * i - 12) * i ^ (3 * (4 * i - 12)) ≤
          (i ^ 36 * 12 ^ (6 * i)) * i ^ (3 * (4 * i - 12)) := by
        calc 64 ^ (4 * i - 12) * i ^ (3 * (4 * i - 12))
            = (64 * i ^ 3) ^ (4 * i - 12) := by rw [mul_pow, ← pow_mul]
          _ ≤ (n ^ 2) ^ (4 * i - 12) := Nat.pow_le_pow_left (by omega) _
          _ = (n ^ (4 * i - 12)) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]
          _ ≤ (i ^ (6 * i) * 12 ^ (3 * i)) ^ 2 := Nat.pow_le_pow_left h2 2
          _ = i ^ (12 * i) * 12 ^ (6 * i) := by
                rw [mul_pow, ← pow_mul, ← pow_mul,
                    show 6 * i * 2 = 12 * i by ring, show 3 * i * 2 = 6 * i by ring]
          _ = (i ^ 36 * 12 ^ (6 * i)) * i ^ (3 * (4 * i - 12)) := by
                have he : i ^ (12 * i) = i ^ 36 * i ^ (3 * (4 * i - 12)) := by
                  rw [← pow_add]; congr 1; omega
                rw [he]; ring
      exact Nat.le_of_mul_le_mul_right hsq2 (pow_pos (by omega) _)
    have h4 : 4 ^ (i - 36) ≤ i ^ 36 := by
      have h64 : 4 ^ i * 12 ^ (6 * i) ≤ (64 ^ 12 * i ^ 36) * 12 ^ (6 * i) := by
        calc 4 ^ i * 12 ^ (6 * i)
            = (4 * 12 ^ 6) ^ i := by rw [mul_pow, ← pow_mul]
          _ ≤ (64 ^ 4) ^ i := Nat.pow_le_pow_left (by decide) i
          _ = 64 ^ (4 * i - 12) * 64 ^ 12 := by rw [← pow_mul, ← pow_add]; congr 1; omega
          _ ≤ (i ^ 36 * 12 ^ (6 * i)) * 64 ^ 12 := Nat.mul_le_mul_right _ h3
          _ = (64 ^ 12 * i ^ 36) * 12 ^ (6 * i) := by ring
      have h4i : 4 ^ 36 * 4 ^ (i - 36) ≤ 4 ^ 36 * i ^ 36 := by
        have h4_le := Nat.le_of_mul_le_mul_right h64 (pow_pos (by omega) _)
        have h64eq : (64 : ℕ) ^ 12 = 4 ^ 36 := by
          rw [show (64 : ℕ) = 4 ^ 3 by decide, ← pow_mul]
        rw [h64eq] at h4_le
        rw [← pow_add, show 36 + (i - 36) = i by omega]
        exact h4_le
      exact Nat.le_of_mul_le_mul_left h4i (pow_pos (by omega) _)
    have h3d_pow : ∀ d : ℕ, (350 + d) ^ 36 < 4 ^ (314 + d) := by
      intro d
      induction d with
      | zero =>
        have h350 : 350 ^ 2 < 16 ^ 5 := by decide
        calc 350 ^ 36 = (350 ^ 2) ^ 18 := by rw [← pow_mul]
          _ < (16 ^ 5) ^ 18 := Nat.pow_lt_pow_left h350 (by decide)
          _ = 16 ^ 90 := by rw [← pow_mul]
          _ < 16 ^ 157 := Nat.pow_lt_pow_right (by decide : 1 < 16) (by decide : 90 < 157)
          _ = (4 ^ 2) ^ 157 := by rw [show (16 : ℕ) = 4 ^ 2 by decide]
          _ = 4 ^ 314 := by rw [← pow_mul]
      | succ d ih =>
        have hc1 : 4 * 31 ^ 6 ≤ 5 * 30 ^ 6 := by decide
        have hc2 : 4 ^ 6 * 31 ^ 36 ≤ (4 * 4 ^ 6) * 30 ^ 36 := by
          calc 4 ^ 6 * 31 ^ 36 = (4 * 31 ^ 6) ^ 6 := by rw [mul_pow, ← pow_mul]
            _ ≤ (5 * 30 ^ 6) ^ 6 := Nat.pow_le_pow_left hc1 6
            _ = 5 ^ 6 * 30 ^ 36 := by rw [mul_pow, ← pow_mul]
            _ ≤ (4 * 4 ^ 6) * 30 ^ 36 := Nat.mul_le_mul_right _ (by decide)
        have hc3 : 31 ^ 36 ≤ 4 * 30 ^ 36 := by
          have : 4 ^ 6 * 31 ^ 36 ≤ 4 ^ 6 * (4 * 30 ^ 36) := by
            calc 4 ^ 6 * 31 ^ 36 ≤ (4 * 4 ^ 6) * 30 ^ 36 := hc2
              _ = 4 ^ 6 * (4 * 30 ^ 36) := by ring
          exact Nat.le_of_mul_le_mul_left this (pow_pos (by omega) _)
        have hstep : 30 * (350 + d + 1) ≤ 31 * (350 + d) := by omega
        have hmul30 : 30 ^ 36 * (350 + d + 1) ^ 36 ≤ 30 ^ 36 * (4 * (350 + d) ^ 36) := by
          calc 30 ^ 36 * (350 + d + 1) ^ 36 = (30 * (350 + d + 1)) ^ 36 := (mul_pow _ _ 36).symm
            _ ≤ (31 * (350 + d)) ^ 36 := Nat.pow_le_pow_left hstep 36
            _ = 31 ^ 36 * (350 + d) ^ 36 := mul_pow _ _ 36
            _ ≤ (4 * 30 ^ 36) * (350 + d) ^ 36 := Nat.mul_le_mul_right _ hc3
            _ = 30 ^ 36 * (4 * (350 + d) ^ 36) := by ring
        have hle4 : (350 + d + 1) ^ 36 ≤ 4 * (350 + d) ^ 36 :=
          Nat.le_of_mul_le_mul_left hmul30 (pow_pos (by omega) _)
        calc (350 + (d + 1)) ^ 36 = (350 + d + 1) ^ 36 := by ring
          _ ≤ 4 * (350 + d) ^ 36 := hle4
          _ < 4 * 4 ^ (314 + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
          _ = 4 ^ (314 + (d + 1)) := by rw [← Nat.add_assoc, pow_succ, mul_comm]
    have hlt3d := h3d_pow (i - 350)
    rw [show 350 + (i - 350) = i by omega, show 314 + (i - 350) = i - 36 by omega] at hlt3d
    omega

lemma c48_add_one_pow_four_le_two_pow (k : ℕ) (hk : 17 ≤ k) : (k + 1) ^ 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 10 * (m + 2) ≤ 11 * (m + 1) := by omega
    have h2 : (10 * (m + 2)) ^ 4 ≤ (11 * (m + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
      have h2' : 10000 * (m + 2) ^ 4 ≤ 14641 * (m + 1) ^ 4 := by
        calc 10000 * (m + 2) ^ 4 = (10 * (m + 2)) ^ 4 := by ring
          _ ≤ (11 * (m + 1)) ^ 4 := h2
          _ = 14641 * (m + 1) ^ 4 := by ring
      omega
    calc (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := h3
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

lemma c48_log2_add_one_pow_four_le (n : ℕ) (hn : 2 ^ 17 ≤ n) :
    (Nat.log 2 n + 1) ^ 4 ≤ n := by
  have hlog : 17 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) hn
  calc (Nat.log 2 n + 1) ^ 4 ≤ 2 ^ Nat.log 2 n :=
        c48_add_one_pow_four_le_two_pow (Nat.log 2 n) hlog
    _ ≤ n := Nat.pow_log_le_self 2 (by omega)

lemma c48_ge350_band_false (n i K A : ℕ) (hi : 350 ≤ i) (hKi : n < K * i)
    (hA : A * i < 2 * (Nat.log 2 n + 1) * (Nat.sqrt n + 7))
    (h1 : 676 * K + 364 * A < A * A * 350)
    (h2 : 1156 * K + 476 * A < A * A * max 350 (2 ^ 13 / K + 1))
    (h3 : 256 * K ^ 4 ≤ A ^ 4 * 2 ^ 17)
    (hA7 : 7 ≤ A) (hK1 : 1 ≤ K) : False := by
  set s := Nat.sqrt n
  set L := Nat.log 2 n + 1
  have hs2 : s * s ≤ n := Nat.sqrt_le n
  have hsK : s * s ≤ K * i := le_trans hs2 (le_of_lt hKi)
  by_cases hn13 : n < 2 ^ 13
  · have hL : L ≤ 13 := by
      have hlt : Nat.log 2 n < 13 := by
        by_contra hge
        have h13 : 13 ≤ Nat.log 2 n := by omega
        have hpow : 2 ^ 13 ≤ n := by
          by_cases hn0 : n = 0
          · subst hn0; simp at h13
          · calc 2 ^ 13 ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) h13
              _ ≤ n := Nat.pow_log_le_self 2 hn0
        omega
      omega
    have hlt1 : A * i < 26 * s + 182 := by
      have hmul : 2 * L * (s + 7) ≤ 26 * (s + 7) :=
        Nat.mul_le_mul_right (s + 7) (by omega)
      omega
    set d := A * i - 182
    have hd_add : d + 182 = A * i := by
      have : 182 ≤ A * i := by nlinarith
      omega
    have hd_lt : d < 26 * s := by omega
    have hd2 : d * d ≤ 676 * (K * i) := by
      calc d * d ≤ (26 * s) * (26 * s) := Nat.mul_le_mul (le_of_lt hd_lt) (le_of_lt hd_lt)
        _ = 676 * (s * s) := by ring
        _ ≤ 676 * (K * i) := Nat.mul_le_mul_left 676 hsK
    have hAi2 : A * A * (i * i) ≤ d * d + 364 * (A * i) := by
      calc A * A * (i * i) = (d + 182) * (d + 182) := by rw [hd_add]; ring
        _ = d * d + 364 * d + 182 * 182 := by ring
        _ ≤ d * d + 364 * (d + 182) := by omega
        _ = d * d + 364 * (A * i) := by rw [hd_add]
    have hcomb : A * A * i * i ≤ (676 * K + 364 * A) * i := by
      calc A * A * i * i = A * A * (i * i) := by ring
        _ ≤ d * d + 364 * (A * i) := hAi2
        _ ≤ 676 * (K * i) + 364 * (A * i) := Nat.add_le_add_right hd2 _
        _ = (676 * K + 364 * A) * i := by ring
    have hcancel : A * A * i ≤ 676 * K + 364 * A :=
      Nat.le_of_mul_le_mul_right hcomb (by omega)
    have hlow : A * A * 350 ≤ A * A * i := Nat.mul_le_mul_left (A * A) hi
    omega
  · by_cases hn17 : n < 2 ^ 17
    · have hL : L ≤ 17 := by
        have hlt : Nat.log 2 n < 17 := by
          by_contra hge
          have h17 : 17 ≤ Nat.log 2 n := by omega
          have hpow : 2 ^ 17 ≤ n :=
            le_trans (Nat.pow_le_pow_right (by norm_num) h17) (Nat.pow_log_le_self 2 (by omega))
          omega
        omega
      have hlt2 : A * i < 34 * s + 238 := by
        have hmul : 2 * L * (s + 7) ≤ 34 * (s + 7) :=
          Nat.mul_le_mul_right (s + 7) (by omega)
        omega
      set d := A * i - 238
      have hd_add : d + 238 = A * i := by
        have : 238 ≤ A * i := by nlinarith
        omega
      have hd_lt : d < 34 * s := by omega
      have hd2 : d * d ≤ 1156 * (K * i) := by
        calc d * d ≤ (34 * s) * (34 * s) := Nat.mul_le_mul (le_of_lt hd_lt) (le_of_lt hd_lt)
          _ = 1156 * (s * s) := by ring
          _ ≤ 1156 * (K * i) := Nat.mul_le_mul_left 1156 hsK
      have hAi2 : A * A * (i * i) ≤ d * d + 476 * (A * i) := by
        calc A * A * (i * i) = (d + 238) * (d + 238) := by rw [hd_add]; ring
          _ = d * d + 476 * d + 238 * 238 := by ring
          _ ≤ d * d + 476 * (d + 238) := by omega
          _ = d * d + 476 * (A * i) := by rw [hd_add]
      have hcomb : A * A * i * i ≤ (1156 * K + 476 * A) * i := by
        calc A * A * i * i = A * A * (i * i) := by ring
          _ ≤ d * d + 476 * (A * i) := hAi2
          _ ≤ 1156 * (K * i) + 476 * (A * i) := Nat.add_le_add_right hd2 _
          _ = (1156 * K + 476 * A) * i := by ring
      have hcancel : A * A * i ≤ 1156 * K + 476 * A :=
        Nat.le_of_mul_le_mul_right hcomb (by omega)
      have hi_div : 2 ^ 13 / K + 1 ≤ i := by
        have hKi13 : 2 ^ 13 < K * i := by omega
        have hdiv : 2 ^ 13 / K < i := Nat.div_lt_of_lt_mul hKi13
        omega
      have hi_max : max 350 (2 ^ 13 / K + 1) ≤ i := max_le hi hi_div
      have hlow : A * A * max 350 (2 ^ 13 / K + 1) ≤ A * A * i :=
        Nat.mul_le_mul_left (A * A) hi_max
      omega
    · have hn_ge17 : 2 ^ 17 ≤ n := by omega
      have hL4 : L ^ 4 ≤ n := c48_log2_add_one_pow_four_le n hn_ge17
      have hs7 : 7 ≤ s := by
        rw [Nat.le_sqrt]
        omega
      have hlt3 : A * i < 4 * L * s := by
        have hmul : 2 * L * (s + 7) ≤ 2 * L * (2 * s) :=
          Nat.mul_le_mul_left (2 * L) (by omega)
        have heq : 2 * L * (2 * s) = 4 * L * s := by ring
        omega
      have hpow4 : (A * i) ^ 4 ≤ 256 * n ^ 3 := by
        calc (A * i) ^ 4 ≤ (4 * L * s) ^ 4 := Nat.pow_le_pow_left (le_of_lt hlt3) 4
          _ = 256 * L ^ 4 * (s * s) ^ 2 := by ring
          _ ≤ 256 * n * n ^ 2 := by
            have h1' : 256 * L ^ 4 ≤ 256 * n := Nat.mul_le_mul_left 256 hL4
            have h2' : (s * s) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs2 2
            exact Nat.mul_le_mul h1' h2'
          _ = 256 * n ^ 3 := by ring
      have hn3 : n ^ 3 < (K * i) ^ 3 := Nat.pow_lt_pow_left hKi (by norm_num)
      have hA4i4 : A ^ 4 * i * i ^ 3 < 256 * K ^ 3 * i ^ 3 := by
        calc A ^ 4 * i * i ^ 3 = (A * i) ^ 4 := by ring
          _ ≤ 256 * n ^ 3 := hpow4
          _ < 256 * (K * i) ^ 3 := Nat.mul_lt_mul_of_pos_left hn3 (by norm_num)
          _ = 256 * K ^ 3 * i ^ 3 := by ring
      have hA4i : A ^ 4 * i < 256 * K ^ 3 :=
        Nat.lt_of_mul_lt_mul_right hA4i4
      have hA4Ki : A ^ 4 * (K * i) < 256 * K ^ 4 := by
        calc A ^ 4 * (K * i) = (A ^ 4 * i) * K := by ring
          _ < (256 * K ^ 3) * K := Nat.mul_lt_mul_of_pos_right hA4i (by omega)
          _ = 256 * K ^ 4 := by ring
      have hA4_17 : A ^ 4 * 2 ^ 17 ≤ A ^ 4 * (K * i) :=
        Nat.mul_le_mul_left (A ^ 4) (by omega)
      omega

lemma c48_ge350_8i_to_64i (n i : ℕ) (hi : 350 ≤ i) (h8i : 8 * i ≤ n) (h64i : n < 64 * i)
    (hno : ∀ p, Nat.Prime p → i < p → ¬ p ∣ n.choose i) : False := by
  have hpow6 : (n.choose i) ^ 6 ≤ n ^ (2 * (Nat.sqrt n + 7)) * 12 ^ (3 * i) :=
    c47_ge350_pow6 n i i (by omega) (by omega) hno (fun _ _ h1 h2 => by omega)
  by_cases h16 : n < 16 * i
  · have hA := c47_ge350_band n i 8 7 (by omega) (by omega) hpow6 h8i (by norm_num)
    exact c48_ge350_band_false n i 16 7 hi h16 hA (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · by_cases h32 : n < 32 * i
    · have hA := c47_ge350_band n i 16 13 (by omega) (by omega) hpow6 (by omega) (by norm_num)
      exact c48_ge350_band_false n i 32 13 hi h32 hA (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · have hA := c47_ge350_band n i 32 19 (by omega) (by omega) hpow6 (by omega) (by norm_num)
      exact c48_ge350_band_false n i 64 19 hi h64i hA (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)

theorem c48_sylvester_schur_full (n i : ℕ) (hi : 1 ≤ i) (h2i : 2 * i ≤ n) :
    ∃ p, Nat.Prime p ∧ i < p ∧ p ∣ n.choose i := by
  by_cases hi1 : i = 1
  · subst hi1
    exact c46_sylvester_i1 n (by omega)
  · by_cases hi7 : i ≤ 7
    · exact c47_sylvester_2to7 n i (by omega) hi7 h2i
    · by_cases hi349 : i ≤ 349
      · exact c47_sylvester_8to349 n i (by omega) hi349 h2i
      · have hi350 : 350 ≤ i := by omega
        by_cases h8 : n < 8 * i
        · by_contra h
          push Not at h
          exact c47_ge350_lt8i n i hi350 h2i h8 h
        · by_cases h64 : n < 64 * i
          · by_contra h
            push Not at h
            exact c48_ge350_8i_to_64i n i hi350 (by omega) h64 h
          · by_cases hsq : n < i ^ 2
            · by_contra h
              push Not at h
              exact c47_ge350_ge64i n i hi350 (by omega) hsq h
            · have hin2 : i ^ 2 ≤ n := by omega
              by_cases hcube : n ^ 3 < i ^ 5
              · have hlo : i ^ 3 ≤ n ^ 2 := by
                  calc i ^ 3 ≤ i ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
                    _ = (i ^ 2) ^ 2 := by ring
                    _ ≤ n ^ 2 := Nat.pow_le_pow_left hin2 2
                exact c44_sylvester_regime2 n i hi350 hlo hcube
              · have hin : i ≤ n := by omega
                exact c44_sylvester_of_cube_ge_pow5 n i (by omega) hin (by omega)

/-- **Sylvester–Schur Theorem:** For every `1 ≤ k` and `2 * k ≤ n`, there exists a prime `p > k`
dividing `n.choose k`. -/
theorem sylvester_schur {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ∃ p, Nat.Prime p ∧ k < p ∧ p ∣ n.choose k :=
  c48_sylvester_schur_full n k hk hn

end ProofHarness.SylvesterSchur
