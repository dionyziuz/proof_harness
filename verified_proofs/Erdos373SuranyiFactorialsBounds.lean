import Mathlib

/-!
# Erdős Problem #373 Variant (Surányi's Factorial Equation `a! · b! = n!`) — Luca Effective ABC Finiteness, Erdős Logarithmic Gap/Smoothness Bounds & Wilson-Prime Exclusions (Standalone Verified Library)

Standalone Mathlib-only formalization of **173 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche for **Erdős Problem #373 (Surányi Variant)**:

> Is `6! · 7! = 10!` the only non-trivial solution to `a! · b! = n!` (`1 < b ≤ a < n - 1`)?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Luca (2002/2007) Effective ABC Finiteness Reduction (`c3_suranyi_finite_of_poly_abc`,
   `c3_suranyi_b_le_of_effective_abc`, `c3_gap_two_brocard_abc_quality`, `c3_gap_four_brocard_abc_quality`):**
   Formalizes the radical / `abc`-quality reductions for gaps `k = 2, 3, 4` and proves that polynomial
   effective `abc` implies finiteness of non-trivial solutions to `a! · b! = n!`.
2. **Erdős (1975/1992) Logarithmic Gap & Smoothness Bounds (`c4_suranyi_gap_lt_three_log`,
   `c5_suranyi_b_lt_seven_log_n`, `c5_suranyi_consec_prime_lt_seven_log`,
   `c5_target_of_consec_prime_factor_gt_seven_log`):**
   Uses `2`-adic valuation dominance (`c4_exists_dominant_padicVal_Ioc`, `c4_padicVal_two_factorial_lt`)
   to prove `n - a < 3 log₂ b` and `b < 7 log₂ n`, reducing finiteness to finding a prime factor
   `> 7 log₂ n` in `(a, n]`.
3. **Non-Wilson Prime & Infinitely-Many Gap-2/4 Exclusions (`c5_no_suranyi_gap_four_at_non_wilson_prime`,
   `c5_no_suranyi_gap_two_at_prime_pred`, `c5_infinitely_many_gap_two_excluded`):**
   Eliminates gap `k = 4` at every non-Wilson prime `p` and gap `k = 2` for infinitely many `b = p - 1`.
-/

set_option linter.unusedVariables false

def c1_suranyi_risProd (b r : ℕ) : ℕ :=
  ∏ k ∈ Finset.Ioc b (b + r), k

lemma c1_suranyi_risProd_succ (b r : ℕ) :
    c1_suranyi_risProd b (r + 1) = c1_suranyi_risProd b r * (b + r + 1) := by
  unfold c1_suranyi_risProd
  rw [show b + (r + 1) = (b + r) + 1 by omega]
  exact Finset.prod_Ioc_succ_top (by omega) (fun k => k)

lemma c1_suranyi_factorial_mul_risProd (b r : ℕ) :
    b.factorial * c1_suranyi_risProd b r = (b + r).factorial := by
  induction r with
  | zero => simp [c1_suranyi_risProd]
  | succ r ih =>
    rw [c1_suranyi_risProd_succ, ← mul_assoc, ih, show b + (r + 1) = (b + r) + 1 by omega,
      Nat.factorial_succ, mul_comm]

lemma c1_suranyi_risProd_eq_of_eq {a b n : ℕ} (hbn : b ≤ n)
    (h : a.factorial * b.factorial = n.factorial) :
    c1_suranyi_risProd b (n - b) = a.factorial := by
  have h1 : b.factorial * c1_suranyi_risProd b (n - b) = n.factorial := by
    have := c1_suranyi_factorial_mul_risProd b (n - b)
    rwa [Nat.add_sub_of_le hbn] at this
  have h2 : b.factorial * c1_suranyi_risProd b (n - b) = b.factorial * a.factorial := by
    rw [h1, ← h, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b) h2

lemma c5_suranyi_risProd_eq_factorial_mul_choose (b r : ℕ) :
    c1_suranyi_risProd b r = r.factorial * Nat.choose (b + r) r := by
  have h1 : b.factorial * c1_suranyi_risProd b r = (b + r).factorial :=
    c1_suranyi_factorial_mul_risProd b r
  have h2 : (b + r).choose r * r.factorial * b.factorial = (b + r).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show r ≤ b + r by omega)
    rwa [Nat.add_sub_cancel] at this
  have h3 : b.factorial * c1_suranyi_risProd b r =
      b.factorial * (r.factorial * Nat.choose (b + r) r) := by
    rw [h1, ← h2]
    ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b) h3

lemma c5_suranyi_binomial_eq {a b n : ℕ} (hbn : b ≤ n)
    (h : a.factorial * b.factorial = n.factorial) :
    (n - b).factorial * Nat.choose n (n - b) = a.factorial := by
  have h1 := c5_suranyi_risProd_eq_factorial_mul_choose b (n - b)
  rw [Nat.add_sub_of_le hbn, c1_suranyi_risProd_eq_of_eq hbn h] at h1
  exact h1.symm

lemma c5_suranyi_binomial_eq_choose_b {a b n : ℕ} (hbn : b ≤ n)
    (h : a.factorial * b.factorial = n.factorial) :
    (n - b).factorial * Nat.choose n b = a.factorial := by
  rw [← Nat.choose_symm hbn]
  exact c5_suranyi_binomial_eq hbn h

lemma c1_suranyi_no_prime_in_Ioc {a b n p : ℕ} (hab : a ≤ b)
    (h : a.factorial * b.factorial = n.factorial)
    (hp : Nat.Prime p) (hbp : b < p) (hpn : p ≤ n) : False := by
  have h1 : p ∣ n.factorial := hp.dvd_factorial.mpr hpn
  rw [← h] at h1
  rcases hp.dvd_mul.mp h1 with hpa | hpb
  · have := hp.dvd_factorial.mp hpa
    omega
  · have := hp.dvd_factorial.mp hpb
    omega

lemma c1_suranyi_lt_two_mul {a b n : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (h : a.factorial * b.factorial = n.factorial) : n < 2 * b := by
  by_contra hge
  have hge' : 2 * b ≤ n := by omega
  obtain ⟨p, hp, hbp, hp2b⟩ := Nat.exists_prime_lt_and_le_two_mul b (by omega)
  exact c1_suranyi_no_prime_in_Ioc hab h hp hbp (le_trans hp2b hge')

lemma c1_suranyi_risProd_pos (b r : ℕ) : 0 < c1_suranyi_risProd b r := by
  induction r with
  | zero => simp [c1_suranyi_risProd]
  | succ r ih =>
    rw [c1_suranyi_risProd_succ]
    exact Nat.mul_pos ih (by omega)

lemma c1_suranyi_risProd_mono_left {b₁ b₂ : ℕ} (r : ℕ) (h : b₁ ≤ b₂) :
    c1_suranyi_risProd b₁ r ≤ c1_suranyi_risProd b₂ r := by
  induction r with
  | zero => simp [c1_suranyi_risProd]
  | succ r ih =>
    rw [c1_suranyi_risProd_succ, c1_suranyi_risProd_succ]
    exact Nat.mul_le_mul ih (by omega)

lemma c1_suranyi_risProd_mono_right (b : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    c1_suranyi_risProd b r₁ ≤ c1_suranyi_risProd b r₂ := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := by omega
    subst this
    exact le_rfl
  | succ r₂ ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hle : r₁ ≤ r₂ := by omega
      calc c1_suranyi_risProd b r₁ ≤ c1_suranyi_risProd b r₂ := ih hle
        _ ≤ c1_suranyi_risProd b r₂ * (b + r₂ + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ = c1_suranyi_risProd b (r₂ + 1) := (c1_suranyi_risProd_succ b r₂).symm

lemma c1_suranyi_factorial_le_risProd (b k : ℕ) :
    k.factorial ≤ c1_suranyi_risProd b k := by
  induction k with
  | zero => simp [c1_suranyi_risProd]
  | succ k ih =>
    rw [Nat.factorial_succ, c1_suranyi_risProd_succ, mul_comm]
    exact Nat.mul_le_mul ih (by omega)

lemma c1_suranyi_factorial_lt_risProd {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) :
    k.factorial < c1_suranyi_risProd b k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.factorial_succ, c1_suranyi_risProd_succ, mul_comm]
    have h1 : k.factorial ≤ c1_suranyi_risProd b k := c1_suranyi_factorial_le_risProd b k
    have h2 : 0 < c1_suranyi_risProd b k := c1_suranyi_risProd_pos b k
    nlinarith

lemma c1_suranyi_gap_lt_a {a b n : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
    (h : a.factorial * b.factorial = n.factorial) : n - b < a := by
  by_contra hge
  have hge' : a ≤ n - b := by omega
  have h1 : c1_suranyi_risProd b (n - b) = a.factorial := c1_suranyi_risProd_eq_of_eq hbn h
  have h2 : c1_suranyi_risProd b a ≤ c1_suranyi_risProd b (n - b) :=
    c1_suranyi_risProd_mono_right b hge'
  have h3 : a.factorial < c1_suranyi_risProd b a :=
    c1_suranyi_factorial_lt_risProd (by omega) ha
  omega

lemma c1_suranyi_pow_le_risProd (b r : ℕ) : (b + 1) ^ r ≤ c1_suranyi_risProd b r := by
  induction r with
  | zero => simp [c1_suranyi_risProd]
  | succ r ih =>
    rw [pow_succ, c1_suranyi_risProd_succ]
    exact Nat.mul_le_mul ih (by omega)

lemma c1_suranyi_risProd_le_pow (b r : ℕ) : c1_suranyi_risProd b r ≤ (b + r) ^ r := by
  induction r with
  | zero => simp [c1_suranyi_risProd]
  | succ r ih =>
    rw [c1_suranyi_risProd_succ, pow_succ]
    have hpow : (b + r) ^ r ≤ (b + (r + 1)) ^ r := Nat.pow_le_pow_left (by omega) r
    exact Nat.mul_le_mul (le_trans ih hpow) (by omega)

lemma c5_suranyi_b_pow_gap_le_factorial {a b n : ℕ} (hbn : b ≤ n)
    (h : a.factorial * b.factorial = n.factorial) :
    (b + 1) ^ (n - b) ≤ a.factorial := by
  rw [← c1_suranyi_risProd_eq_of_eq hbn h]
  exact c1_suranyi_pow_le_risProd b (n - b)

lemma c5_suranyi_factorial_le_n_pow_gap {a b n : ℕ} (hbn : b ≤ n)
    (h : a.factorial * b.factorial = n.factorial) :
    a.factorial ≤ n ^ (n - b) := by
  rw [← c1_suranyi_risProd_eq_of_eq hbn h]
  have h1 := c1_suranyi_risProd_le_pow b (n - b)
  rwa [Nat.add_sub_of_le hbn] at h1

lemma c1_suranyi_risProd_two (b : ℕ) : c1_suranyi_risProd b 2 = (b + 1) * (b + 2) := by
  rw [c1_suranyi_risProd_succ, c1_suranyi_risProd_succ]
  simp [c1_suranyi_risProd]

lemma c1_suranyi_risProd_three (b : ℕ) :
    c1_suranyi_risProd b 3 = (b + 1) * (b + 2) * (b + 3) := by
  rw [c1_suranyi_risProd_succ, c1_suranyi_risProd_two]

lemma c1_suranyi_risProd_four (b : ℕ) :
    c1_suranyi_risProd b 4 = (b + 1) * (b + 2) * (b + 3) * (b + 4) := by
  rw [c1_suranyi_risProd_succ, c1_suranyi_risProd_three]

lemma c1_suranyi_risProd_five (b : ℕ) :
    c1_suranyi_risProd b 5 = (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) := by
  rw [c1_suranyi_risProd_succ, c1_suranyi_risProd_four]

lemma c3_suranyi_risProd_six (b : ℕ) :
    c1_suranyi_risProd b 6 =
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) := by
  rw [c1_suranyi_risProd_succ, c1_suranyi_risProd_five]

lemma c3_suranyi_risProd_seven (b : ℕ) :
    c1_suranyi_risProd b 7 =
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) := by
  rw [c1_suranyi_risProd_succ, c3_suranyi_risProd_six]

lemma c3_suranyi_risProd_eight (b : ℕ) :
    c1_suranyi_risProd b 8 =
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) := by
  rw [c1_suranyi_risProd_succ, c3_suranyi_risProd_seven]

lemma c6_suranyi_risProd_nine (b : ℕ) :
    c1_suranyi_risProd b 9 =
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) *
        (b + 9) := by
  rw [c1_suranyi_risProd_succ, c3_suranyi_risProd_eight]

lemma c6_suranyi_risProd_ten (b : ℕ) :
    c1_suranyi_risProd b 10 =
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) *
        (b + 9) * (b + 10) := by
  rw [c1_suranyi_risProd_succ, c6_suranyi_risProd_nine]

lemma c6_suranyi_risProd_eleven (b : ℕ) :
    c1_suranyi_risProd b 11 =
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) *
        (b + 9) * (b + 10) * (b + 11) := by
  rw [c1_suranyi_risProd_succ, c6_suranyi_risProd_ten]

lemma c10_suranyi_risProd_twelve (b : ℕ) :
    c1_suranyi_risProd b 12 =
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) *
        (b + 9) * (b + 10) * (b + 11) * (b + 12) := by
  rw [c1_suranyi_risProd_succ, c6_suranyi_risProd_eleven]

lemma c10_suranyi_risProd_thirteen (b : ℕ) :
    c1_suranyi_risProd b 13 =
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) *
        (b + 9) * (b + 10) * (b + 11) * (b + 12) * (b + 13) := by
  rw [c1_suranyi_risProd_succ, c10_suranyi_risProd_twelve]

lemma c1_suranyi_r2_brocard {a b : ℕ}
    (h : a.factorial * b.factorial = (b + 2).factorial) :
    Nat.Coprime (b + 1) (b + 2) ∧ 4 * a.factorial + 1 = (2 * b + 3) ^ 2 := by
  have hr : (b + 1) * (b + 2) = a.factorial := by
    have h1 := c1_suranyi_risProd_eq_of_eq (by omega : b ≤ b + 2) h
    have h2 : b + 2 - b = 2 := by omega
    rw [h2, c1_suranyi_risProd_two] at h1
    exact h1
  constructor
  · rw [show b + 2 = (b + 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  · nlinarith

lemma c10_suranyi_r3_cube_identity {a b : ℕ}
    (h : a.factorial * b.factorial = (b + 3).factorial) :
    (b + 2) ^ 3 = a.factorial + (b + 2) := by
  have hr : (b + 1) * (b + 2) * (b + 3) = a.factorial := by
    have h1 := c1_suranyi_risProd_eq_of_eq (by omega : b ≤ b + 3) h
    have h2 : b + 3 - b = 3 := by omega
    rw [h2, c1_suranyi_risProd_three] at h1
    exact h1
  have hring : (b + 2) ^ 3 = (b + 1) * (b + 2) * (b + 3) + (b + 2) := by ring
  omega

lemma c10_suranyi_r4_brocard {a b : ℕ}
    (h : a.factorial * b.factorial = (b + 4).factorial) :
    a.factorial + 1 = (b ^ 2 + 5 * b + 5) ^ 2 := by
  have hr : (b + 1) * (b + 2) * (b + 3) * (b + 4) = a.factorial := by
    have h1 := c1_suranyi_risProd_eq_of_eq (by omega : b ≤ b + 4) h
    have h2 : b + 4 - b = 4 := by omega
    rw [h2, c1_suranyi_risProd_four] at h1
    exact h1
  have hring : (b + 1) * (b + 2) * (b + 3) * (b + 4) + 1 = (b ^ 2 + 5 * b + 5) ^ 2 := by ring
  omega

lemma c2_suranyi_smooth_in_Ioc {a b n k p : ℕ}
    (hbn : b ≤ n) (h : a.factorial * b.factorial = n.factorial)
    (hk1 : b < k) (hk2 : k ≤ n) (hp : Nat.Prime p) (hpk : p ∣ k) : p ≤ a := by
  have hris : c1_suranyi_risProd b (n - b) = a.factorial :=
    c1_suranyi_risProd_eq_of_eq hbn h
  have hk_mem : k ∈ Finset.Ioc b (b + (n - b)) := by
    rw [Finset.mem_Ioc, Nat.add_sub_of_le hbn]
    exact ⟨hk1, hk2⟩
  have hk_dvd : k ∣ a.factorial := by
    rw [← hris]
    exact Finset.dvd_prod_of_mem (fun x => x) hk_mem
  exact hp.dvd_factorial.mp (dvd_trans hpk hk_dvd)

lemma c2_suranyi_padicValNat_eq {a b n p : ℕ} [Fact p.Prime]
    (h : a.factorial * b.factorial = n.factorial) :
    padicValNat p a.factorial + padicValNat p b.factorial = padicValNat p n.factorial := by
  rw [← padicValNat.mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b), h]

lemma c9_padicValNat_risProd (b r p : ℕ) [Fact p.Prime] :
    padicValNat p (c1_suranyi_risProd b r) = ∑ k ∈ Finset.Ioc b (b + r), padicValNat p k := by
  induction r with
  | zero => simp [c1_suranyi_risProd]
  | succ r ih =>
    rw [c1_suranyi_risProd_succ,
        padicValNat.mul (ne_of_gt (c1_suranyi_risProd_pos b r)) (by omega),
        ih, show b + (r + 1) = (b + r) + 1 by omega,
        Finset.sum_Ioc_succ_top (by omega)]

lemma c8_suranyi_sum_padicValNat_Ioc {a b n p : ℕ} [Fact p.Prime]
    (hbn : b ≤ n) (h : a.factorial * b.factorial = n.factorial) :
    ∑ k ∈ Finset.Ioc b n, padicValNat p k = padicValNat p a.factorial := by
  have hris := c1_suranyi_risProd_eq_of_eq hbn h
  have hsum := c9_padicValNat_risProd b (n - b) p
  rw [hris, Nat.add_sub_of_le hbn] at hsum
  exact hsum.symm

lemma c2_suranyi_r2_prime_pow_dvd {a b p : ℕ} [Fact p.Prime]
    (h : a.factorial * b.factorial = (b + 2).factorial) :
    p ^ padicValNat p a.factorial ∣ b + 1 ∨ p ^ padicValNat p a.factorial ∣ b + 2 := by
  have h1 : (b + 1) * (b + 2) = a.factorial := by
    have hr := c1_suranyi_risProd_eq_of_eq (by omega : b ≤ b + 2) h
    have hsub : b + 2 - b = 2 := by omega
    rw [hsub, c1_suranyi_risProd_two] at hr
    exact hr
  have hcop : Nat.Coprime (b + 1) (b + 2) := (c1_suranyi_r2_brocard h).1
  have hpow_dvd : p ^ padicValNat p a.factorial ∣ (b + 1) * (b + 2) := by
    rw [h1]
    exact pow_padicValNat_dvd
  have hp : Nat.Prime p := Fact.out
  by_cases hp1 : p ∣ b + 1
  · left
    have hcop2 : Nat.Coprime (p ^ padicValNat p a.factorial) (b + 2) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hp2
      have := Nat.dvd_gcd hp1 hp2
      rw [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one this
    exact hcop2.dvd_of_dvd_mul_right hpow_dvd
  · right
    have hcop1 : Nat.Coprime (p ^ padicValNat p a.factorial) (b + 1) := by
      apply Nat.Coprime.pow_left
      exact hp.coprime_iff_not_dvd.mpr hp1
    exact hcop1.dvd_of_dvd_mul_left hpow_dvd

lemma c9_suranyi_r2_prime_pow_le {a b p : ℕ} [Fact p.Prime]
    (h : a.factorial * b.factorial = (b + 2).factorial) :
    p ^ padicValNat p a.factorial ≤ b + 2 := by
  rcases c2_suranyi_r2_prime_pow_dvd (p := p) h with h1 | h2
  · exact le_trans (Nat.le_of_dvd (by omega) h1) (by omega)
  · exact Nat.le_of_dvd (by omega) h2

lemma c4_suranyi_r3_odd_prime_pow_dvd {a b p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h : a.factorial * b.factorial = (b + 3).factorial) :
    p ^ padicValNat p a.factorial ∣ b + 1 ∨
    p ^ padicValNat p a.factorial ∣ b + 2 ∨
    p ^ padicValNat p a.factorial ∣ b + 3 := by
  have h1 : (b + 1) * (b + 2) * (b + 3) = a.factorial := by
    have hr := c1_suranyi_risProd_eq_of_eq (by omega : b ≤ b + 3) h
    have hsub : b + 3 - b = 3 := by omega
    rw [hsub, c1_suranyi_risProd_three] at hr
    exact hr
  have hp : Nat.Prime p := Fact.out
  have hpow : p ^ padicValNat p a.factorial ∣ (b + 1) * (b + 2) * (b + 3) := by
    rw [h1]
    exact pow_padicValNat_dvd
  have hndvd_succ : ∀ m : ℕ, p ∣ m → ¬ p ∣ m + 1 := by
    intro m hm hm1
    have := (Nat.dvd_add_right hm).mp hm1
    exact hp.not_dvd_one this
  have hndvd_add2 : ∀ m : ℕ, p ∣ m → ¬ p ∣ m + 2 := by
    intro m hm hm2
    have h2 : p ∣ 2 := (Nat.dvd_add_right hm).mp hm2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    have hge : 2 ≤ p := hp.two_le
    omega
  by_cases hp1 : p ∣ b + 1
  · left
    have hcop2 : Nat.Coprime p (b + 2) :=
      hp.coprime_iff_not_dvd.mpr (hndvd_succ (b + 1) hp1)
    have hcop3 : Nat.Coprime p (b + 3) :=
      hp.coprime_iff_not_dvd.mpr (hndvd_add2 (b + 1) hp1)
    have hcop23 : Nat.Coprime (p ^ padicValNat p a.factorial) ((b + 2) * (b + 3)) :=
      (hcop2.mul_right hcop3).pow_left _
    rw [mul_assoc] at hpow
    exact hcop23.dvd_of_dvd_mul_right hpow
  · by_cases hp2' : p ∣ b + 2
    · right; left
      have hcop1 : Nat.Coprime p (b + 1) := hp.coprime_iff_not_dvd.mpr hp1
      have hcop3 : Nat.Coprime p (b + 3) :=
        hp.coprime_iff_not_dvd.mpr (hndvd_succ (b + 2) hp2')
      have hcop13 : Nat.Coprime (p ^ padicValNat p a.factorial) ((b + 1) * (b + 3)) :=
        (hcop1.mul_right hcop3).pow_left _
      have hpow' : p ^ padicValNat p a.factorial ∣ (b + 2) * ((b + 1) * (b + 3)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hpow
      exact hcop13.dvd_of_dvd_mul_right hpow'
    · right; right
      have hcop1 : Nat.Coprime p (b + 1) := hp.coprime_iff_not_dvd.mpr hp1
      have hcop2 : Nat.Coprime p (b + 2) := hp.coprime_iff_not_dvd.mpr hp2'
      have hcop12 : Nat.Coprime (p ^ padicValNat p a.factorial) ((b + 1) * (b + 2)) :=
        (hcop1.mul_right hcop2).pow_left _
      exact hcop12.dvd_of_dvd_mul_left hpow

lemma c9_suranyi_r3_odd_prime_pow_le {a b p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h : a.factorial * b.factorial = (b + 3).factorial) :
    p ^ padicValNat p a.factorial ≤ b + 3 := by
  rcases c4_suranyi_r3_odd_prime_pow_dvd (p := p) hp2 h with h1 | h2 | h3
  · exact le_trans (Nat.le_of_dvd (by omega) h1) (by omega)
  · exact le_trans (Nat.le_of_dvd (by omega) h2) (by omega)
  · exact Nat.le_of_dvd (by omega) h3

lemma c2_suranyi_b_sq_le_factorial {a b n : ℕ} (hbn : b + 2 ≤ n)
    (h : a.factorial * b.factorial = n.factorial) : (b + 1) ^ 2 ≤ a.factorial := by
  have hr := c1_suranyi_risProd_eq_of_eq (by omega) h
  calc (b + 1) ^ 2 ≤ c1_suranyi_risProd b 2 := c1_suranyi_pow_le_risProd b 2
    _ ≤ c1_suranyi_risProd b (n - b) := c1_suranyi_risProd_mono_right b (by omega)
    _ = a.factorial := hr

lemma c4_suranyi_factorial_lt_pow {a : ℕ} (ha : 4 ≤ a) :
    a.factorial < (a + 1) ^ (a - 2) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, show k + 1 - 2 = (k - 2) + 1 by omega]
    calc (k + 1) * k.factorial
        < (k + 1) * (k + 1) ^ (k - 2) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = (k + 1) ^ ((k - 2) + 1) := by rw [pow_succ, mul_comm]
      _ ≤ (k + 1 + 1) ^ ((k - 2) + 1) := Nat.pow_le_pow_left (by omega) _

lemma c4_suranyi_gap_lt_a_sub_two {a b n : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
    (h : a.factorial * b.factorial = n.factorial) : n - b < a - 2 := by
  by_contra hge
  have hge' : a - 2 ≤ n - b := by omega
  have h1 : (a + 1) ^ (a - 2) ≤ (b + 1) ^ (a - 2) := Nat.pow_le_pow_left (by omega) _
  have h2 : (b + 1) ^ (a - 2) ≤ (b + 1) ^ (n - b) := Nat.pow_le_pow_right (by omega) hge'
  have h3 : (b + 1) ^ (n - b) ≤ c1_suranyi_risProd b (n - b) :=
    c1_suranyi_pow_le_risProd b (n - b)
  have h4 : c1_suranyi_risProd b (n - b) = a.factorial := c1_suranyi_risProd_eq_of_eq hbn h
  have h5 : a.factorial < (a + 1) ^ (a - 2) := c4_suranyi_factorial_lt_pow ha
  omega

lemma c3_sum_le_ofDigits {p : ℕ} (hp : 1 ≤ p) (l : List ℕ) :
    l.sum ≤ Nat.ofDigits p l := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simp only [List.sum_cons, Nat.ofDigits_cons]
    have h1 : ds.sum ≤ p * Nat.ofDigits p ds :=
      le_trans ih (Nat.le_mul_of_pos_left _ (by omega))
    omega

lemma c3_digits_sum_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : (p.digits m).sum ≤ m := by
  have h := c3_sum_le_ofDigits (by omega : 1 ≤ p) (p.digits m)
  rwa [Nat.ofDigits_digits p m] at h

lemma c3_suranyi_digit_sum_eq {a b n p : ℕ} [Fact p.Prime]
    (h : a.factorial * b.factorial = n.factorial) :
    a + b + (p.digits n).sum = n + (p.digits a).sum + (p.digits b).sum := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hval := c2_suranyi_padicValNat_eq (p := p) h
  have hmul : (p - 1) * padicValNat p a.factorial + (p - 1) * padicValNat p b.factorial =
      (p - 1) * padicValNat p n.factorial := by
    rw [← mul_add, hval]
  rw [sub_one_mul_padicValNat_factorial, sub_one_mul_padicValNat_factorial,
    sub_one_mul_padicValNat_factorial] at hmul
  have ha := c3_digits_sum_le hp2 a
  have hb := c3_digits_sum_le hp2 b
  have hn := c3_digits_sum_le hp2 n
  omega

lemma c7_two_pow_sum_le_ofDigits (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 1) :
    2 ^ l.sum ≤ Nat.ofDigits 2 l + 1 := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hd : d ≤ 1 := hl d (by simp)
    have hih := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.sum_cons, Nat.ofDigits_cons, pow_add]
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [pow_zero, one_mul, zero_add]
      omega
    · simp only [pow_one]
      omega

lemma c7_two_pow_digits_sum_le (m : ℕ) : 2 ^ (Nat.digits 2 m).sum ≤ m + 1 := by
  have h1 := c7_two_pow_sum_le_ofDigits (Nat.digits 2 m) (fun d hd => by
    have := Nat.digits_lt_base (by omega : 1 < 2) hd
    omega)
  rwa [Nat.ofDigits_digits 2 m] at h1

lemma c7_ofDigits_eq_zero_of_sum_eq_zero (p : ℕ) (l : List ℕ) (hl : l.sum = 0) :
    Nat.ofDigits p l = 0 := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simp only [List.sum_cons] at hl
    simp only [Nat.ofDigits_cons, show d = 0 by omega, ih (by omega), mul_zero, add_zero]

lemma c7_suranyi_two_pow_le_b_succ {a b n : ℕ} (hbn : b ≤ n) (hn : 1 ≤ n)
    (h : a.factorial * b.factorial = n.factorial) :
    2 ^ (a + 1 - (n - b) - (Nat.digits 2 a).sum) ≤ b + 1 := by
  have hdig := c3_suranyi_digit_sum_eq (p := 2) h
  have hpos : 1 ≤ (Nat.digits 2 n).sum := by
    by_contra h0
    have hof := c7_ofDigits_eq_zero_of_sum_eq_zero 2 (Nat.digits 2 n) (by omega)
    rw [Nat.ofDigits_digits 2 n] at hof
    omega
  have hle : a + 1 - (n - b) - (Nat.digits 2 a).sum ≤ (Nat.digits 2 b).sum := by omega
  calc 2 ^ (a + 1 - (n - b) - (Nat.digits 2 a).sum)
      ≤ 2 ^ (Nat.digits 2 b).sum := Nat.pow_le_pow_right (by omega) hle
    _ ≤ b + 1 := c7_two_pow_digits_sum_le b

lemma c8_succ_pow_le_mul_pow (j n : ℕ) (h : j ≤ n) :
    (n + 1) ^ j ≤ (j + 1) * n ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : j ≤ n := by omega
    have h1 := ih hj
    have h2 : (n + 1) * (j + 1) ≤ (j + 2) * n := by nlinarith
    calc (n + 1) ^ (j + 1)
        = (n + 1) * (n + 1) ^ j := by rw [pow_succ, mul_comm]
      _ ≤ (n + 1) * ((j + 1) * n ^ j) := Nat.mul_le_mul_left _ h1
      _ = ((n + 1) * (j + 1)) * n ^ j := by ring
      _ ≤ ((j + 2) * n) * n ^ j := Nat.mul_le_mul_right _ h2
      _ = (j + 2) * n ^ (j + 1) := by rw [pow_succ]; ring

lemma c8_pow_digit_le_succ_pow_pred {d p : ℕ} (h : d < p) :
    p ^ d ≤ (d + 1) ^ (p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ p by omega)
  clear h
  rw [show d + 1 + k - 1 = d + k by omega]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show d + 1 + (k + 1) = (d + 1 + k) + 1 by omega,
        show d + (k + 1) = (d + k) + 1 by omega, pow_succ, mul_comm]
    calc (d + 1 + k + 1) ^ d
        ≤ (d + 1) * (d + 1 + k) ^ d := c8_succ_pow_le_mul_pow d (d + 1 + k) (by omega)
      _ ≤ (d + 1) * (d + 1) ^ (d + k) := Nat.mul_le_mul_left _ ih

lemma c8_pow_sum_le_ofDigits_pow {p : ℕ} (l : List ℕ)
    (hl : ∀ d ∈ l, d < p) :
    p ^ l.sum ≤ (Nat.ofDigits p l + 1) ^ (p - 1) := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hd : d < p := hl d (by simp)
    have hih := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.sum_cons, Nat.ofDigits_cons, pow_add]
    have hmul : (d + 1) * (Nat.ofDigits p ds + 1) ≤ d + p * Nat.ofDigits p ds + 1 := by
      have : (d + 1) * Nat.ofDigits p ds ≤ p * Nat.ofDigits p ds :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    calc p ^ d * p ^ ds.sum
        ≤ (d + 1) ^ (p - 1) * (Nat.ofDigits p ds + 1) ^ (p - 1) :=
          Nat.mul_le_mul (c8_pow_digit_le_succ_pow_pred hd) hih
      _ = ((d + 1) * (Nat.ofDigits p ds + 1)) ^ (p - 1) := (mul_pow _ _ _).symm
      _ ≤ (d + p * Nat.ofDigits p ds + 1) ^ (p - 1) := Nat.pow_le_pow_left hmul _

lemma c8_pow_digits_sum_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    p ^ (Nat.digits p m).sum ≤ (m + 1) ^ (p - 1) := by
  have h1 := c8_pow_sum_le_ofDigits_pow (Nat.digits p m)
    (fun d hd => Nat.digits_lt_base (by omega) hd)
  rwa [Nat.ofDigits_digits p m] at h1

lemma c8_suranyi_p_pow_le_b_succ_pow {a b n p : ℕ} [Fact p.Prime]
    (hbn : b ≤ n) (hn : 1 ≤ n)
    (h : a.factorial * b.factorial = n.factorial) :
    p ^ (a + 1 - (n - b) - (Nat.digits p a).sum) ≤ (b + 1) ^ (p - 1) := by
  have hp : Nat.Prime p := Fact.out
  have hdig := c3_suranyi_digit_sum_eq (p := p) h
  have hpos : 1 ≤ (Nat.digits p n).sum := by
    by_contra h0
    have hof := c7_ofDigits_eq_zero_of_sum_eq_zero p (Nat.digits p n) (by omega)
    rw [Nat.ofDigits_digits p n] at hof
    omega
  have hle : a + 1 - (n - b) - (Nat.digits p a).sum ≤ (Nat.digits p b).sum := by omega
  calc p ^ (a + 1 - (n - b) - (Nat.digits p a).sum)
      ≤ p ^ (Nat.digits p b).sum := Nat.pow_le_pow_right hp.pos hle
    _ ≤ (b + 1) ^ (p - 1) := c8_pow_digits_sum_le hp.two_le b

lemma c3_suranyi_factorial_ne_sq {a n : ℕ} (hn : 2 ≤ n) :
    a.factorial * a.factorial ≠ n.factorial := by
  intro h
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ≤ n := le_trans hle (by omega)
  have hn2p : n < 2 * p := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hnp2 : n < p ^ 2 := by
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    rw [sq]
    omega
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) hnp2
  have hv : padicValNat p n.factorial = 1 := by
    rw [padicValNat_factorial hlog]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton, pow_one]
    have hq1 : 1 ≤ n / p := Nat.div_pos hpn hp.pos
    have hq2 : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hval := c2_suranyi_padicValNat_eq (p := p) h
  omega

lemma c3_suranyi_a_lt_b {a b n : ℕ} (ha : 1 < a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) : a < b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact False.elim (c3_suranyi_factorial_ne_sq (by omega) h)
  · exact hlt

lemma c3_suranyi_exists_dvd_in_Ioc {a b n p : ℕ} (hbn : b ≤ n)
    (h : a.factorial * b.factorial = n.factorial) (hp : Nat.Prime p) (hpa : p ≤ a) :
    ∃ k, b < k ∧ k ≤ n ∧ p ∣ k := by
  have hris := c1_suranyi_risProd_eq_of_eq hbn h
  have hpdvd : p ∣ ∏ k ∈ Finset.Ioc b (b + (n - b)), k := by
    change p ∣ c1_suranyi_risProd b (n - b)
    rw [hris]
    exact hp.dvd_factorial.mpr hpa
  obtain ⟨k, hk_mem, hpk⟩ := (hp.prime.dvd_finsetProd_iff (fun k => k)).mp hpdvd
  rw [Finset.mem_Ioc, Nat.add_sub_of_le hbn] at hk_mem
  exact ⟨k, hk_mem.1, hk_mem.2, hpk⟩

lemma c10_padicValNat_factorial_eq_one {a p : ℕ} [Fact p.Prime]
    (hpa : p ≤ a) (ha2p : a < 2 * p) :
    padicValNat p a.factorial = 1 := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hap2 : a < p ^ 2 := by
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    rw [sq]
    omega
  have hlog : Nat.log p a < 2 := Nat.log_lt_of_lt_pow (by omega) hap2
  rw [padicValNat_factorial hlog]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, pow_one]
  have hq1 : 1 ≤ a / p := Nat.div_pos hpa hp.pos
  have hq2 : a / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  omega

lemma c10_suranyi_unique_dvd_of_gt_half {a b n p : ℕ} [Fact p.Prime]
    (hbn : b ≤ n) (h : a.factorial * b.factorial = n.factorial)
    (hpa : p ≤ a) (ha2p : a < 2 * p) :
    ∃! k, b < k ∧ k ≤ n ∧ p ∣ k := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨k, hbk, hkn, hpk⟩ := c3_suranyi_exists_dvd_in_Ioc hbn h hp hpa
  refine ⟨k, ⟨hbk, hkn, hpk⟩, ?_⟩
  rintro m ⟨hbm, hmn, hpm⟩
  by_contra hne
  have hsum := c8_suranyi_sum_padicValNat_Ioc (p := p) hbn h
  rw [c10_padicValNat_factorial_eq_one hpa ha2p] at hsum
  have hk_mem : k ∈ Finset.Ioc b n := Finset.mem_Ioc.mpr ⟨hbk, hkn⟩
  have hm_mem : m ∈ Finset.Ioc b n := Finset.mem_Ioc.mpr ⟨hbm, hmn⟩
  have hsub : ({k, m} : Finset ℕ) ⊆ Finset.Ioc b n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun x => padicValNat p x) hsub
  rw [Finset.sum_pair (Ne.symm hne), hsum] at hle
  have hvk : 1 ≤ padicValNat p k := one_le_padicValNat_of_dvd (by omega) hpk
  have hvm : 1 ≤ padicValNat p m := one_le_padicValNat_of_dvd (by omega) hpm
  omega

lemma c10_suranyi_not_sq_dvd_of_gt_half {a b n k p : ℕ} [Fact p.Prime]
    (hbn : b ≤ n) (h : a.factorial * b.factorial = n.factorial)
    (hpa : p ≤ a) (ha2p : a < 2 * p)
    (hbk : b < k) (hkn : k ≤ n) : ¬ p ^ 2 ∣ k := by
  intro hsq
  have hsum := c8_suranyi_sum_padicValNat_Ioc (p := p) hbn h
  rw [c10_padicValNat_factorial_eq_one hpa ha2p] at hsum
  have hk_mem : k ∈ Finset.Ioc b n := Finset.mem_Ioc.mpr ⟨hbk, hkn⟩
  have hle := Finset.single_le_sum (f := fun x => padicValNat p x) (fun _ _ => Nat.zero_le _) hk_mem
  have hv : 2 ≤ padicValNat p k := (padicValNat_dvd_iff_le (by omega)).mp hsq
  omega

lemma c5_suranyi_prime_pow_dvd_mem_Ioc {a b n p : ℕ} [Fact p.Prime]
    (hbn : b ≤ n) (h : a.factorial * b.factorial = n.factorial)
    (hpa : p ≤ a) (hgap : n - b < p) :
    ∃ k, b < k ∧ k ≤ n ∧ p ^ padicValNat p a.factorial ∣ k := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨k, hbk, hkn, hpk⟩ := c3_suranyi_exists_dvd_in_Ioc hbn h hp hpa
  refine ⟨k, hbk, hkn, ?_⟩
  have hk_mem : k ∈ Finset.Ioc b n := Finset.mem_Ioc.mpr ⟨hbk, hkn⟩
  have hprod : k * ∏ m ∈ (Finset.Ioc b n).erase k, m = a.factorial := by
    rw [Finset.mul_prod_erase (Finset.Ioc b n) (fun m => m) hk_mem]
    have hris := c1_suranyi_risProd_eq_of_eq hbn h
    unfold c1_suranyi_risProd at hris
    rwa [Nat.add_sub_of_le hbn] at hris
  have hpow_dvd : p ^ padicValNat p a.factorial ∣ k * ∏ m ∈ (Finset.Ioc b n).erase k, m := by
    rw [hprod]
    exact pow_padicValNat_dvd
  have hcop : Nat.Coprime (p ^ padicValNat p a.factorial) (∏ m ∈ (Finset.Ioc b n).erase k, m) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro m hm
    rw [Finset.mem_erase, Finset.mem_Ioc] at hm
    rcases hm with ⟨hmk, hbm, hmn⟩
    rw [hp.coprime_iff_not_dvd]
    intro hpm
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · have hkm : p ∣ m + (k - m) := by rwa [Nat.add_sub_of_le (le_of_lt hlt)]
      have hdvd : p ∣ k - m := (Nat.dvd_add_right hpm).mp hkm
      have hle : p ≤ k - m := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hmk' : p ∣ k + (m - k) := by rwa [Nat.add_sub_of_le (le_of_lt hgt)]
      have hdvd : p ∣ m - k := (Nat.dvd_add_right hpk).mp hmk'
      have hle : p ≤ m - k := Nat.le_of_dvd (by omega) hdvd
      omega
  exact hcop.dvd_of_dvd_mul_right hpow_dvd

lemma c5_suranyi_prime_pow_le_n {a b n p : ℕ} [Fact p.Prime]
    (hbn : b ≤ n) (h : a.factorial * b.factorial = n.factorial)
    (hpa : p ≤ a) (hgap : n - b < p) :
    p ^ padicValNat p a.factorial ≤ n := by
  obtain ⟨k, hbk, hkn, hdvd⟩ := c5_suranyi_prime_pow_dvd_mem_Ioc hbn h hpa hgap
  exact le_trans (Nat.le_of_dvd (by omega) hdvd) hkn

lemma c7_div_le_padicValNat_factorial (a p : ℕ) [Fact p.Prime] :
    a / p ≤ padicValNat p a.factorial := by
  have hp : Nat.Prime p := Fact.out
  by_cases hpa : p ≤ a
  · have hlog : 1 ≤ Nat.log p a := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpa)
    rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p a))]
    have hmem : 1 ∈ Finset.Ico 1 (Nat.log p a + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun i => a / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    simpa [pow_one] using hle
  · have hdiv : a / p = 0 := Nat.div_eq_of_lt (by omega)
    omega

lemma c7_suranyi_prime_pow_div_le_n {a b n p : ℕ} [Fact p.Prime]
    (hbn : b ≤ n) (h : a.factorial * b.factorial = n.factorial)
    (hpa : p ≤ a) (hgap : n - b < p) :
    p ^ (a / p) ≤ n := by
  have hp : Nat.Prime p := Fact.out
  calc p ^ (a / p)
      ≤ p ^ padicValNat p a.factorial :=
        Nat.pow_le_pow_right hp.pos (c7_div_le_padicValNat_factorial a p)
    _ ≤ n := c5_suranyi_prime_pow_le_n hbn h hpa hgap

lemma c3_suranyi_ne_of_bracket {b r t k : ℕ}
    (hlo : c1_suranyi_risProd k r < t) (hhi : t < c1_suranyi_risProd (k + 1) r) :
    c1_suranyi_risProd b r ≠ t := by
  intro heq
  rcases le_or_gt b k with hle | hgt
  · have := c1_suranyi_risProd_mono_left r hle
    omega
  · have := c1_suranyi_risProd_mono_left r (show k + 1 ≤ b by omega)
    omega

lemma c3_suranyi_ne_of_tail {a b r r₀ : ℕ} (hab : a ≤ b) (hr : r₀ ≤ r)
    (hlt : a.factorial < c1_suranyi_risProd a r₀) :
    c1_suranyi_risProd b r ≠ a.factorial := by
  intro heq
  have h1 : c1_suranyi_risProd a r₀ ≤ c1_suranyi_risProd b r :=
    le_trans (c1_suranyi_risProd_mono_left r₀ hab) (c1_suranyi_risProd_mono_right b hr)
  omega

lemma c1_suranyi_a_gt_four {a b n : ℕ} (ha : 1 < a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) : 5 ≤ a := by
  by_contra hlt
  have hlt' : a ≤ 4 := by omega
  have hr : c1_suranyi_risProd b (n - b) = a.factorial :=
    c1_suranyi_risProd_eq_of_eq (by omega) h
  have h2 : (a + 1) * (a + 2) ≤ a.factorial := by
    calc (a + 1) * (a + 2) = c1_suranyi_risProd a 2 := (c1_suranyi_risProd_two a).symm
      _ ≤ c1_suranyi_risProd b 2 := c1_suranyi_risProd_mono_left 2 hab
      _ ≤ c1_suranyi_risProd b (n - b) := c1_suranyi_risProd_mono_right b (by omega)
      _ = a.factorial := hr
  interval_cases a <;> norm_num at h2

lemma c1_suranyi_a_ne_five {b n : ℕ} (hab : 5 ≤ b) (hbn : b < n - 1)
    (h : (5 : ℕ).factorial * b.factorial = n.factorial) : False := by
  have hr := c1_suranyi_risProd_eq_of_eq (by omega) h
  have h5 : (5 : ℕ).factorial = 120 := by decide
  rw [h5] at hr
  rcases Nat.eq_or_lt_of_le (show 2 ≤ n - b by omega) with h2 | hge3
  · rw [← h2, c1_suranyi_risProd_two] at hr
    rcases le_or_gt b 9 with hb | hb <;> nlinarith
  · have h3 : c1_suranyi_risProd 5 3 ≤ 120 := by
      calc c1_suranyi_risProd 5 3 ≤ c1_suranyi_risProd b 3 := c1_suranyi_risProd_mono_left 3 hab
        _ ≤ c1_suranyi_risProd b (n - b) := c1_suranyi_risProd_mono_right b (by omega)
        _ = 120 := hr
    rw [c1_suranyi_risProd_three] at h3
    omega

lemma c1_suranyi_a_eq_six {b n : ℕ} (hab : 6 ≤ b) (hbn : b < n - 1)
    (h : (6 : ℕ).factorial * b.factorial = n.factorial) : b = 7 ∧ n = 10 := by
  have hr := c1_suranyi_risProd_eq_of_eq (by omega) h
  have h6 : (6 : ℕ).factorial = 720 := by decide
  rw [h6] at hr
  have hr_cases : n - b = 2 ∨ n - b = 3 ∨ 4 ≤ n - b := by omega
  rcases hr_cases with h2 | h3 | h4
  · rw [h2, c1_suranyi_risProd_two] at hr
    rcases le_or_gt b 25 with hb | hb <;> nlinarith
  · rw [h3] at hr
    have hlo : ¬ (b ≤ 6) := by
      intro hb
      have := c1_suranyi_risProd_mono_left 3 hb
      rw [hr, c1_suranyi_risProd_three] at this
      omega
    have hhi : ¬ (8 ≤ b) := by
      intro hb
      have := c1_suranyi_risProd_mono_left 3 hb
      rw [hr, c1_suranyi_risProd_three] at this
      omega
    omega
  · exfalso
    have hle : c1_suranyi_risProd 6 4 ≤ 720 := by
      calc c1_suranyi_risProd 6 4 ≤ c1_suranyi_risProd b 4 := c1_suranyi_risProd_mono_left 4 hab
        _ ≤ c1_suranyi_risProd b (n - b) := c1_suranyi_risProd_mono_right b h4
        _ = 720 := hr
    rw [c1_suranyi_risProd_four] at hle
    omega

lemma c1_suranyi_a_ne_seven {b n : ℕ} (hab : 7 ≤ b) (hbn : b < n - 1)
    (h : (7 : ℕ).factorial * b.factorial = n.factorial) : False := by
  have hr := c1_suranyi_risProd_eq_of_eq (by omega) h
  have h7 : (7 : ℕ).factorial = 5040 := by decide
  rw [h7] at hr
  have hr_cases : n - b = 2 ∨ n - b = 3 ∨ 4 ≤ n - b := by omega
  rcases hr_cases with h2 | h3 | h4
  · rw [h2, c1_suranyi_risProd_two] at hr
    rcases le_or_gt b 69 with hb | hb <;> nlinarith
  · rw [h3] at hr
    rcases le_or_gt b 15 with hb | hb
    · have := c1_suranyi_risProd_mono_left 3 hb
      rw [hr, c1_suranyi_risProd_three] at this
      omega
    · have := c1_suranyi_risProd_mono_left 3 (show 16 ≤ b by omega)
      rw [hr, c1_suranyi_risProd_three] at this
      omega
  · have hle : c1_suranyi_risProd 7 4 ≤ 5040 := by
      calc c1_suranyi_risProd 7 4 ≤ c1_suranyi_risProd b 4 := c1_suranyi_risProd_mono_left 4 hab
        _ ≤ c1_suranyi_risProd b (n - b) := c1_suranyi_risProd_mono_right b h4
        _ = 5040 := hr
    rw [c1_suranyi_risProd_four] at hle
    omega

lemma c1_suranyi_a_ne_eight {b n : ℕ} (hab : 8 ≤ b) (hbn : b < n - 1)
    (h : (8 : ℕ).factorial * b.factorial = n.factorial) : False := by
  have hr := c1_suranyi_risProd_eq_of_eq (by omega) h
  have h8 : (8 : ℕ).factorial = 40320 := by decide
  rw [h8] at hr
  have hr_cases : n - b = 2 ∨ n - b = 3 ∨ n - b = 4 ∨ 5 ≤ n - b := by omega
  rcases hr_cases with h2 | h3 | h4 | h5
  · rw [h2, c1_suranyi_risProd_two] at hr
    rcases le_or_gt b 199 with hb | hb <;> nlinarith
  · rw [h3] at hr
    rcases le_or_gt b 32 with hb | hb
    · have := c1_suranyi_risProd_mono_left 3 hb
      rw [hr, c1_suranyi_risProd_three] at this
      omega
    · have := c1_suranyi_risProd_mono_left 3 (show 33 ≤ b by omega)
      rw [hr, c1_suranyi_risProd_three] at this
      omega
  · rw [h4] at hr
    rcases le_or_gt b 11 with hb | hb
    · have := c1_suranyi_risProd_mono_left 4 hb
      rw [hr, c1_suranyi_risProd_four] at this
      omega
    · have := c1_suranyi_risProd_mono_left 4 (show 12 ≤ b by omega)
      rw [hr, c1_suranyi_risProd_four] at this
      omega
  · have hle : c1_suranyi_risProd 8 5 ≤ 40320 := by
      calc c1_suranyi_risProd 8 5 ≤ c1_suranyi_risProd b 5 := c1_suranyi_risProd_mono_left 5 hab
        _ ≤ c1_suranyi_risProd b (n - b) := c1_suranyi_risProd_mono_right b h5
        _ = 40320 := hr
    rw [c1_suranyi_risProd_five] at hle
    omega

lemma c2_suranyi_a_ne_nine {b n : ℕ} (hab : 9 ≤ b) (hbn : b < n - 1)
    (h : (9 : ℕ).factorial * b.factorial = n.factorial) : False := by
  have hr := c1_suranyi_risProd_eq_of_eq (by omega) h
  have h9 : (9 : ℕ).factorial = 362880 := by decide
  rw [h9] at hr
  have hr_cases : n - b = 2 ∨ n - b = 3 ∨ n - b = 4 ∨ n - b = 5 ∨ 6 ≤ n - b := by omega
  rcases hr_cases with h2 | h3 | h4 | h5 | h6
  · rw [h2, c1_suranyi_risProd_two] at hr
    rcases le_or_gt b 600 with hb | hb <;> nlinarith
  · rw [h3] at hr
    rcases le_or_gt b 69 with hb | hb
    · have := c1_suranyi_risProd_mono_left 3 hb
      rw [hr, c1_suranyi_risProd_three] at this
      omega
    · have := c1_suranyi_risProd_mono_left 3 (show 70 ≤ b by omega)
      rw [hr, c1_suranyi_risProd_three] at this
      omega
  · rw [h4] at hr
    rcases le_or_gt b 22 with hb | hb
    · have := c1_suranyi_risProd_mono_left 4 hb
      rw [hr, c1_suranyi_risProd_four] at this
      omega
    · have := c1_suranyi_risProd_mono_left 4 (show 23 ≤ b by omega)
      rw [hr, c1_suranyi_risProd_four] at this
      omega
  · rw [h5] at hr
    rcases le_or_gt b 10 with hb | hb
    · have := c1_suranyi_risProd_mono_left 5 hb
      rw [hr, c1_suranyi_risProd_five] at this
      omega
    · have := c1_suranyi_risProd_mono_left 5 (show 11 ≤ b by omega)
      rw [hr, c1_suranyi_risProd_five] at this
      omega
  · have hle : c1_suranyi_risProd 9 6 ≤ 362880 := by
      calc c1_suranyi_risProd 9 6 ≤ c1_suranyi_risProd b 6 := c1_suranyi_risProd_mono_left 6 hab
        _ ≤ c1_suranyi_risProd b (n - b) := c1_suranyi_risProd_mono_right b h6
        _ = 362880 := hr
    rw [c3_suranyi_risProd_six] at hle
    omega

lemma c2_suranyi_a_ne_ten {b n : ℕ} (hab : 10 ≤ b) (hbn : b < n - 1)
    (h : (10 : ℕ).factorial * b.factorial = n.factorial) : False := by
  have hr := c1_suranyi_risProd_eq_of_eq (by omega) h
  have h10 : (10 : ℕ).factorial = 3628800 := by decide
  rw [h10] at hr
  have hr_cases : n - b = 2 ∨ n - b = 3 ∨ n - b = 4 ∨ n - b = 5 ∨ 6 ≤ n - b := by omega
  rcases hr_cases with h2 | h3 | h4 | h5 | h6
  · rw [h2, c1_suranyi_risProd_two] at hr
    rcases le_or_gt b 1903 with hb | hb <;> nlinarith
  · rw [h3] at hr
    rcases le_or_gt b 151 with hb | hb
    · have := c1_suranyi_risProd_mono_left 3 hb
      rw [hr, c1_suranyi_risProd_three] at this
      omega
    · have := c1_suranyi_risProd_mono_left 3 (show 152 ≤ b by omega)
      rw [hr, c1_suranyi_risProd_three] at this
      omega
  · rw [h4] at hr
    rcases le_or_gt b 41 with hb | hb
    · have := c1_suranyi_risProd_mono_left 4 hb
      rw [hr, c1_suranyi_risProd_four] at this
      omega
    · have := c1_suranyi_risProd_mono_left 4 (show 42 ≤ b by omega)
      rw [hr, c1_suranyi_risProd_four] at this
      omega
  · rw [h5] at hr
    rcases le_or_gt b 17 with hb | hb
    · have := c1_suranyi_risProd_mono_left 5 hb
      rw [hr, c1_suranyi_risProd_five] at this
      omega
    · have := c1_suranyi_risProd_mono_left 5 (show 18 ≤ b by omega)
      rw [hr, c1_suranyi_risProd_five] at this
      omega
  · have hle : c1_suranyi_risProd 10 6 ≤ 3628800 := by
      calc c1_suranyi_risProd 10 6 ≤ c1_suranyi_risProd b 6 := c1_suranyi_risProd_mono_left 6 hab
        _ ≤ c1_suranyi_risProd b (n - b) := c1_suranyi_risProd_mono_right b h6
        _ = 3628800 := hr
    rw [c3_suranyi_risProd_six] at hle
    omega

lemma c3_suranyi_a_ne_eleven {b n : ℕ} (hab : 11 ≤ b) (hbn : b < n - 1)
    (h : (11 : ℕ).factorial * b.factorial = n.factorial) : False := by
  have hr := c1_suranyi_risProd_eq_of_eq (by omega) h
  have h11 : (11 : ℕ).factorial = 39916800 := by decide
  have hr_cases :
      n - b = 2 ∨ n - b = 3 ∨ n - b = 4 ∨ n - b = 5 ∨ n - b = 6 ∨ 7 ≤ n - b := by omega
  rcases hr_cases with h2 | h3 | h4 | h5 | h6 | h7
  · rw [h2, h11] at hr
    exact c3_suranyi_ne_of_bracket (k := 6316)
      (by rw [c1_suranyi_risProd_two]; norm_num)
      (by rw [c1_suranyi_risProd_two]; norm_num) hr
  · rw [h3, h11] at hr
    exact c3_suranyi_ne_of_bracket (k := 339)
      (by rw [c1_suranyi_risProd_three]; norm_num)
      (by rw [c1_suranyi_risProd_three]; norm_num) hr
  · rw [h4, h11] at hr
    exact c3_suranyi_ne_of_bracket (k := 76)
      (by rw [c1_suranyi_risProd_four]; norm_num)
      (by rw [c1_suranyi_risProd_four]; norm_num) hr
  · rw [h5, h11] at hr
    exact c3_suranyi_ne_of_bracket (k := 30)
      (by rw [c1_suranyi_risProd_five]; norm_num)
      (by rw [c1_suranyi_risProd_five]; norm_num) hr
  · rw [h6, h11] at hr
    exact c3_suranyi_ne_of_bracket (k := 15)
      (by rw [c3_suranyi_risProd_six]; norm_num)
      (by rw [c3_suranyi_risProd_six]; norm_num) hr
  · exact c3_suranyi_ne_of_tail hab h7
      (by rw [h11, c3_suranyi_risProd_seven]; norm_num) hr

lemma c3_suranyi_a_ne_twelve {b n : ℕ} (hab : 12 ≤ b) (hbn : b < n - 1)
    (h : (12 : ℕ).factorial * b.factorial = n.factorial) : False := by
  have hr := c1_suranyi_risProd_eq_of_eq (by omega) h
  have h12 : (12 : ℕ).factorial = 479001600 := by decide
  have hr_cases :
      n - b = 2 ∨ n - b = 3 ∨ n - b = 4 ∨ n - b = 5 ∨ n - b = 6 ∨ n - b = 7 ∨ 8 ≤ n - b := by
    omega
  rcases hr_cases with h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rw [h2, h12] at hr
    exact c3_suranyi_ne_of_bracket (k := 21884)
      (by rw [c1_suranyi_risProd_two]; norm_num)
      (by rw [c1_suranyi_risProd_two]; norm_num) hr
  · rw [h3, h12] at hr
    exact c3_suranyi_ne_of_bracket (k := 780)
      (by rw [c1_suranyi_risProd_three]; norm_num)
      (by rw [c1_suranyi_risProd_three]; norm_num) hr
  · rw [h4, h12] at hr
    exact c3_suranyi_ne_of_bracket (k := 145)
      (by rw [c1_suranyi_risProd_four]; norm_num)
      (by rw [c1_suranyi_risProd_four]; norm_num) hr
  · rw [h5, h12] at hr
    exact c3_suranyi_ne_of_bracket (k := 51)
      (by rw [c1_suranyi_risProd_five]; norm_num)
      (by rw [c1_suranyi_risProd_five]; norm_num) hr
  · rw [h6, h12] at hr
    exact c3_suranyi_ne_of_bracket (k := 24)
      (by rw [c3_suranyi_risProd_six]; norm_num)
      (by rw [c3_suranyi_risProd_six]; norm_num) hr
  · rw [h7, h12] at hr
    exact c3_suranyi_ne_of_bracket (k := 13)
      (by rw [c3_suranyi_risProd_seven]; norm_num)
      (by rw [c3_suranyi_risProd_seven]; norm_num) hr
  · exact c3_suranyi_ne_of_tail hab h8
      (by rw [h12, c3_suranyi_risProd_eight]; norm_num) hr

def c1_suranyi_open_core : Prop :=
  ∀ a b n : ℕ,
    21 ≤ a → a < b → b + 2 ≤ n → n < 2 * b → n - b < a - 6 →
    (b + 1) ^ (n - b) ≤ a.factorial →
    a.factorial ≤ n ^ (n - b) →
    (n - b).factorial * Nat.choose n b = a.factorial →
    (∀ k p : ℕ, b < k → k ≤ n → Nat.Prime p → p ∣ k → p ≤ a) →
    (∀ p : ℕ, Nat.Prime p → ¬ (b < p ∧ p ≤ n)) →
    (∀ p : ℕ, [Fact p.Prime] → p ≤ a → a < 2 * p →
      (∃! k, b < k ∧ k ≤ n ∧ p ∣ k) ∧ (∀ k, b < k → k ≤ n → ¬ p ^ 2 ∣ k)) →
    (∀ p : ℕ, [Fact p.Prime] → p ≤ a → n - b < p →
      p ^ (a / p) ≤ n ∧ p ^ padicValNat p a.factorial ≤ n) →
    (∀ p : ℕ, [Fact p.Prime] →
      a + b + (p.digits n).sum = n + (p.digits a).sum + (p.digits b).sum ∧
      p ^ (a + 1 - (n - b) - (p.digits a).sum) ≤ (b + 1) ^ (p - 1) ∧
      ∑ k ∈ Finset.Ioc b n, padicValNat p k = padicValNat p a.factorial) →
    a.factorial * b.factorial ≠ n.factorial

lemma c2_two_mul_pow_le_succ_pow (a : ℕ) (ha : 1 ≤ a) :
    2 * a ^ a ≤ (a + 1) ^ a := by
  have h : ∀ k : ℕ, (a + k) * a ^ k ≤ a * (a + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 : (a + k + 1) * a ≤ (a + 1) * (a + k) := by nlinarith
      calc
        (a + (k + 1)) * a ^ (k + 1)
            = (a + k + 1) * a * a ^ k := by ring
        _ ≤ (a + 1) * (a + k) * a ^ k := Nat.mul_le_mul_right (a ^ k) h0
        _ = (a + 1) * ((a + k) * a ^ k) := by ring
        _ ≤ (a + 1) * (a * (a + 1) ^ k) := Nat.mul_le_mul_left (a + 1) ih
        _ = a * (a + 1) ^ (k + 1) := by ring
  have hka := h a
  have hmul : a * (2 * a ^ a) ≤ a * (a + 1) ^ a := by
    calc
      a * (2 * a ^ a) = (a + a) * a ^ a := by ring
      _ ≤ a * (a + 1) ^ a := hka
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma c2_two_pow_mul_factorial_le_pow (a : ℕ) (ha : 6 ≤ a) :
    2 ^ a * a.factorial ≤ a ^ a := by
  induction a, ha using Nat.le_induction with
  | base =>
    norm_num [Nat.factorial]
  | succ m hm ih =>
    have hstep : 2 * m ^ m ≤ (m + 1) ^ m := c2_two_mul_pow_le_succ_pow m (by omega)
    calc
      2 ^ (m + 1) * (m + 1).factorial
          = (m + 1) * (2 * (2 ^ m * m.factorial)) := by
            rw [pow_succ, Nat.factorial_succ]
            ring
      _ ≤ (m + 1) * (2 * m ^ m) :=
            Nat.mul_le_mul_left (m + 1) (Nat.mul_le_mul_left 2 ih)
      _ ≤ (m + 1) * (m + 1) ^ m :=
            Nat.mul_le_mul_left (m + 1) hstep
      _ = (m + 1) ^ (m + 1) := by
            rw [pow_succ]
            ring

lemma c2_two_mul_sq_le_two_pow (L : ℕ) (hL : 8 ≤ L) :
    2 * L ^ 2 ≤ 2 ^ (L - 1) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ 2]
    have h1 : 2 * (m + 1) ^ 2 ≤ 2 * (2 * m ^ 2) := by nlinarith
    omega

lemma c2_digits_two_sum_le_log_succ (a : ℕ) (ha : 1 ≤ a) :
    (Nat.digits 2 a).sum ≤ Nat.log 2 a + 1 := by
  have hlen : (Nat.digits 2 a).length = Nat.log 2 a + 1 :=
    Nat.length_digits 2 a (by norm_num) (by omega)
  have hsum : ∀ l : List ℕ, (∀ d ∈ l, d ≤ 1) → l.sum ≤ l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.sum_cons, List.length_cons]
      have hx : x ≤ 1 := hl x (by simp)
      have hxs : xs.sum ≤ xs.length := ih (fun d hd => hl d (by simp [hd]))
      omega
  have hall : ∀ d ∈ Nat.digits 2 a, d ≤ 1 := by
    intro d hd
    have hlt : d < 2 := Nat.digits_lt_base (by norm_num) hd
    omega
  calc
    (Nat.digits 2 a).sum ≤ (Nat.digits 2 a).length := hsum _ hall
    _ = Nat.log 2 a + 1 := hlen

lemma c2_suranyi_gap_complement_bound {a b n : ℕ} (ha : 6 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial) :
    n - b ≤ a ∧ a ≤ (Nat.log 2 a + 1) * (a - (n - b)) := by
  set L := Nat.log 2 a + 1 with hL_def
  set r := n - b with hr_def
  have ha_lt_2pow : a < 2 ^ L := by
    rw [hL_def]
    exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have hfact_le : 2 ^ a * a.factorial ≤ a ^ a :=
    c2_two_pow_mul_factorial_le_pow a ha
  have hb_pow : (b + 1) ^ r ≤ a.factorial :=
    c5_suranyi_b_pow_gap_le_factorial (by omega) h
  have ha_pow_r : a ^ r ≤ a.factorial := by
    calc
      a ^ r ≤ (b + 1) ^ r := Nat.pow_le_pow_left (by omega) r
      _ ≤ a.factorial := hb_pow
  have hr_le_a : r ≤ a := by
    by_contra hnot
    have hgt : a < r := by omega
    have hlt1 : a ^ a < (a + 1) ^ r := by
      calc
        a ^ a < a ^ r := Nat.pow_lt_pow_right (by omega) hgt
        _ ≤ (a + 1) ^ r := Nat.pow_le_pow_left (by omega) r
    have hle1 : (a + 1) ^ r ≤ a ^ a := by
      calc
        (a + 1) ^ r ≤ (b + 1) ^ r := Nat.pow_le_pow_left (by omega) r
        _ ≤ a.factorial := hb_pow
        _ ≤ 2 ^ a * a.factorial := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ a ^ a := hfact_le
    omega
  have h2a_le_pow : 2 ^ a ≤ a ^ (a - r) := by
    have hmul : 2 ^ a * a ^ r ≤ a ^ (a - r) * a ^ r := by
      calc
        2 ^ a * a ^ r ≤ 2 ^ a * a.factorial := Nat.mul_le_mul_left _ ha_pow_r
        _ ≤ a ^ a := hfact_le
        _ = a ^ ((a - r) + r) := by congr 1; omega
        _ = a ^ (a - r) * a ^ r := pow_add a (a - r) r
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega : 0 < a) r)
  have ha_le_Lar : a ≤ L * (a - r) := by
    have hpow2 : 2 ^ a ≤ 2 ^ (L * (a - r)) := by
      calc
        2 ^ a ≤ a ^ (a - r) := h2a_le_pow
        _ ≤ (2 ^ L) ^ (a - r) := Nat.pow_le_pow_left (by omega) (a - r)
        _ = 2 ^ (L * (a - r)) := by rw [← pow_mul]
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  exact ⟨hr_le_a, ha_le_Lar⟩

lemma c2_suranyi_gap_le_log2_succ {a b n : ℕ} (ha : 128 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial) :
    n - b ≤ Nat.log 2 a + 1 := by
  set L := Nat.log 2 a + 1 with hL_def
  set r := n - b with hr_def
  have hlog : 7 ≤ Nat.log 2 a :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 7 ≤ a)
  have hL8 : 8 ≤ L := by omega
  have h2pow_le : 2 ^ (L - 1) ≤ a := by
    have : L - 1 = Nat.log 2 a := by omega
    rw [this]
    exact Nat.pow_log_le_self 2 (by omega)
  have ha_lt_2pow : a < 2 ^ L := by
    rw [hL_def]
    exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h2L2_le_a : 2 * L ^ 2 ≤ a :=
    le_trans (c2_two_mul_sq_le_two_pow L hL8) h2pow_le
  have hfact_le : 2 ^ a * a.factorial ≤ a ^ a :=
    c2_two_pow_mul_factorial_le_pow a (by omega)
  have hb_pow : (b + 1) ^ r ≤ a.factorial :=
    c5_suranyi_b_pow_gap_le_factorial (by omega) h
  have ha_pow_r : a ^ r ≤ a.factorial := by
    calc
      a ^ r ≤ (b + 1) ^ r := Nat.pow_le_pow_left (by omega) r
      _ ≤ a.factorial := hb_pow
  have hr_le_a : r ≤ a := by
    by_contra hnot
    have hgt : a < r := by omega
    have hlt1 : a ^ a < (a + 1) ^ r := by
      calc
        a ^ a < a ^ r := Nat.pow_lt_pow_right (by omega) hgt
        _ ≤ (a + 1) ^ r := Nat.pow_le_pow_left (by omega) r
    have hle1 : (a + 1) ^ r ≤ a ^ a := by
      calc
        (a + 1) ^ r ≤ (b + 1) ^ r := Nat.pow_le_pow_left (by omega) r
        _ ≤ a.factorial := hb_pow
        _ ≤ 2 ^ a * a.factorial := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ a ^ a := hfact_le
    omega
  have h2a_le_pow : 2 ^ a ≤ a ^ (a - r) := by
    have hmul : 2 ^ a * a ^ r ≤ a ^ (a - r) * a ^ r := by
      calc
        2 ^ a * a ^ r ≤ 2 ^ a * a.factorial := Nat.mul_le_mul_left _ ha_pow_r
        _ ≤ a ^ a := hfact_le
        _ = a ^ ((a - r) + r) := by congr 1; omega
        _ = a ^ (a - r) * a ^ r := pow_add a (a - r) r
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega : 0 < a) r)
  have ha_le_Lar : a ≤ L * (a - r) := by
    have hpow2 : 2 ^ a ≤ 2 ^ (L * (a - r)) := by
      calc
        2 ^ a ≤ a ^ (a - r) := h2a_le_pow
        _ ≤ (2 ^ L) ^ (a - r) := Nat.pow_le_pow_left (by omega) (a - r)
        _ = 2 ^ (L * (a - r)) := by rw [← pow_mul]
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  have h2Lr_le_a : 2 * L + r ≤ a := by
    by_contra hgt
    have h1 : a - r + 1 ≤ 2 * L := by omega
    have h2 : L * (a - r + 1) ≤ L * (2 * L) := Nat.mul_le_mul_left L h1
    nlinarith only [ha_le_Lar, h2, h2L2_le_a, hL8]
  have hs2 : (Nat.digits 2 a).sum ≤ L := c2_digits_two_sum_le_log_succ a (by omega)
  have h2_le_bsucc : 2 ^ (a + 1 - r - L) ≤ b + 1 := by
    have h0 := c7_suranyi_two_pow_le_b_succ (by omega : b ≤ n) (by omega : 1 ≤ n) h
    have hexp : a + 1 - r - L ≤ a + 1 - r - (Nat.digits 2 a).sum := by omega
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp) h0
  have hquad : a + r * (a + 1 - r - L) ≤ L * a := by
    have hpow2 : 2 ^ (a + r * (a + 1 - r - L)) ≤ 2 ^ (L * a) := by
      calc
        2 ^ (a + r * (a + 1 - r - L))
            = 2 ^ a * (2 ^ (a + 1 - r - L)) ^ r := by
              rw [pow_add, mul_comm r, pow_mul]
        _ ≤ 2 ^ a * (b + 1) ^ r :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2_le_bsucc r)
        _ ≤ 2 ^ a * a.factorial := Nat.mul_le_mul_left _ hb_pow
        _ ≤ a ^ a := hfact_le
        _ ≤ (2 ^ L) ^ a := Nat.pow_le_pow_left (by omega) a
        _ = 2 ^ (L * a) := by rw [← pow_mul]
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  by_contra hr_gt
  have hr_lo : L + 1 ≤ r := by omega
  set y := a + 1 - r - L with hy_def
  have hy_lo : L + 1 ≤ y := by omega
  have hry_sum : r + y + L = a + 1 := by omega
  obtain ⟨dr, hdr⟩ := Nat.exists_eq_add_of_le hr_lo
  obtain ⟨dy, hdy⟩ := Nat.exists_eq_add_of_le hy_lo
  have hprod : (L + 1) * (r + y) ≤ r * y + (L + 1) * (L + 1) := by
    rw [hdr, hdy]
    nlinarith only []
  have h1 : (L + 1) * (a + 1) ≤ r * y + (L + 1) * (L + 1) + (L + 1) * L := by
    have hsum_mul : (L + 1) * (r + y) + (L + 1) * L = (L + 1) * (a + 1) := by
      rw [← mul_add, hry_sum]
    omega
  have h2 : a + (L + 1) * (a + 1) ≤ L * a + (L + 1) * (L + 1) + (L + 1) * L := by
    have hquad' : a + r * y ≤ L * a := hquad
    omega
  have h3 : 2 * L ^ 2 + 2 * L < 2 * a := by
    have : 2 * L < 2 * L ^ 2 := by nlinarith only [hL8]
    omega
  nlinarith only [h2, h3]

lemma c2_suranyi_gap_le_log2 {a b n : ℕ} (ha : 128 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial) :
    n - b ≤ Nat.log 2 a := by
  have hle : n - b ≤ Nat.log 2 a + 1 := c2_suranyi_gap_le_log2_succ ha hab hbn h
  by_contra hnot
  set L := Nat.log 2 a + 1 with hL_def
  have hr_eq : n - b = L := by omega
  have hlog : 7 ≤ Nat.log 2 a :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 7 ≤ a)
  have hL8 : 8 ≤ L := by omega
  have h2pow_le : 2 ^ (L - 1) ≤ a := by
    have : L - 1 = Nat.log 2 a := by omega
    rw [this]
    exact Nat.pow_log_le_self 2 (by omega)
  have ha_lt_2pow : a < 2 ^ L := by
    rw [hL_def]
    exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h2L2_le_a : 2 * L ^ 2 ≤ a :=
    le_trans (c2_two_mul_sq_le_two_pow L hL8) h2pow_le
  have hfact_le : 2 ^ a * a.factorial ≤ a ^ a :=
    c2_two_pow_mul_factorial_le_pow a (by omega)
  have hb_pow : (b + 1) ^ L ≤ a.factorial := by
    rw [← hr_eq]
    exact c5_suranyi_b_pow_gap_le_factorial (by omega) h
  have hs2 : (Nat.digits 2 a).sum ≤ L := c2_digits_two_sum_le_log_succ a (by omega)
  have h2_le_bsucc : 2 ^ (a + 1 - 2 * L) ≤ b + 1 := by
    have h0 := c7_suranyi_two_pow_le_b_succ (by omega : b ≤ n) (by omega : 1 ≤ n) h
    have hexp : a + 1 - 2 * L ≤ a + 1 - (n - b) - (Nat.digits 2 a).sum := by omega
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp) h0
  have hquad : a + L * (a + 1 - 2 * L) ≤ L * a := by
    have hpow2 : 2 ^ (a + L * (a + 1 - 2 * L)) ≤ 2 ^ (L * a) := by
      calc
        2 ^ (a + L * (a + 1 - 2 * L))
            = 2 ^ a * (2 ^ (a + 1 - 2 * L)) ^ L := by
              rw [pow_add, mul_comm L, pow_mul]
        _ ≤ 2 ^ a * (b + 1) ^ L :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2_le_bsucc L)
        _ ≤ 2 ^ a * a.factorial := Nat.mul_le_mul_left _ hb_pow
        _ ≤ a ^ a := hfact_le
        _ ≤ (2 ^ L) ^ a := Nat.pow_le_pow_left (by omega) a
        _ = 2 ^ (L * a) := by rw [← pow_mul]
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  have h2L_le_a : 2 * L ≤ a + 1 := by nlinarith only [h2L2_le_a, hL8]
  set y := a + 1 - 2 * L with hy_def
  have hy_eq : y + 2 * L = a + 1 := by omega
  have hmul : L * y + 2 * L ^ 2 = L * a + L := by nlinarith only [hy_eq]
  nlinarith only [hquad, hmul, h2L2_le_a, hL8]

lemma c2_suranyi_two_pow_le_b_succ_of_ge_128 {a b n : ℕ} (ha : 128 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial) :
    2 ^ (a - 2 * Nat.log 2 a) ≤ b + 1 := by
  have hgap : n - b ≤ Nat.log 2 a := c2_suranyi_gap_le_log2 ha hab hbn h
  have hs2 : (Nat.digits 2 a).sum ≤ Nat.log 2 a + 1 :=
    c2_digits_two_sum_le_log_succ a (by omega)
  have h0 := c7_suranyi_two_pow_le_b_succ (by omega : b ≤ n) (by omega : 1 ≤ n) h
  have hexp : a - 2 * Nat.log 2 a ≤ a + 1 - (n - b) - (Nat.digits 2 a).sum := by omega
  exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp) h0

lemma c2_suranyi_two_pow_seven_eighths_le_b {a b n : ℕ} (ha : 128 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial) :
    2 ^ (7 * a / 8) ≤ b := by
  have hlog : 7 ≤ Nat.log 2 a :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 7 ≤ a)
  have h2L2 : 2 * (Nat.log 2 a + 1) ^ 2 ≤ a := by
    have h1 := c2_two_mul_sq_le_two_pow (Nat.log 2 a + 1) (by omega)
    have h2 : 2 ^ (Nat.log 2 a) ≤ a := Nat.pow_log_le_self 2 (by omega)
    have hsub : Nat.log 2 a + 1 - 1 = Nat.log 2 a := by omega
    rw [hsub] at h1
    exact le_trans h1 h2
  have hexp : 7 * a / 8 + 1 ≤ a - 2 * Nat.log 2 a := by
    have h16 : 16 * (Nat.log 2 a + 1) ≤ a := by nlinarith only [h2L2, hlog]
    omega
  have h0 : 2 ^ (a - 2 * Nat.log 2 a) ≤ b + 1 :=
    c2_suranyi_two_pow_le_b_succ_of_ge_128 ha hab hbn h
  have h1 : 2 ^ (7 * a / 8 + 1) ≤ b + 1 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hexp) h0
  have hpos : 0 < 2 ^ (7 * a / 8) := pow_pos (by norm_num : 0 < 2) (7 * a / 8)
  rw [pow_succ] at h1
  omega

lemma c2_suranyi_exists_prime_pow_le_n {a b n : ℕ} (ha : 128 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial) :
    ∃ p : ℕ, Nat.Prime p ∧ n - b < p ∧ p ≤ 2 * (Nat.log 2 a + 1) ∧ p ^ (a / p) ≤ n := by
  have hgap : n - b ≤ Nat.log 2 a + 1 := c2_suranyi_gap_le_log2_succ ha hab hbn h
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n - b) (by omega)
  have hp2L : p ≤ 2 * (Nat.log 2 a + 1) := by omega
  have hlog : 7 ≤ Nat.log 2 a :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 7 ≤ a)
  have h2L2 : 2 * (Nat.log 2 a + 1) ^ 2 ≤ a := by
    have h1 := c2_two_mul_sq_le_two_pow (Nat.log 2 a + 1) (by omega)
    have h2 : 2 ^ (Nat.log 2 a) ≤ a := Nat.pow_log_le_self 2 (by omega)
    have hsub : Nat.log 2 a + 1 - 1 = Nat.log 2 a := by omega
    rw [hsub] at h1
    exact le_trans h1 h2
  have hpa : p ≤ a := by nlinarith only [hp2L, h2L2, hlog]
  have hpow : p ^ (a / p) ≤ n :=
    @c7_suranyi_prime_pow_div_le_n a b n p ⟨hp⟩ (by omega) h hpa hlt
  exact ⟨p, hp, hlt, hp2L, hpow⟩

lemma c2_suranyi_exists_prime_pow_le_n_sharp {a b n : ℕ} (ha : 128 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial) :
    ∃ p : ℕ, Nat.Prime p ∧ n - b < p ∧ p ≤ 2 * Nat.log 2 a ∧ p ^ (a / p) ≤ n := by
  have hgap : n - b ≤ Nat.log 2 a := c2_suranyi_gap_le_log2 ha hab hbn h
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n - b) (by omega)
  have hp2L : p ≤ 2 * Nat.log 2 a := by omega
  have hlog : 7 ≤ Nat.log 2 a :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 7 ≤ a)
  have h2L2 : 2 * (Nat.log 2 a + 1) ^ 2 ≤ a := by
    have h1 := c2_two_mul_sq_le_two_pow (Nat.log 2 a + 1) (by omega)
    have h2 : 2 ^ (Nat.log 2 a) ≤ a := Nat.pow_log_le_self 2 (by omega)
    have hsub : Nat.log 2 a + 1 - 1 = Nat.log 2 a := by omega
    rw [hsub] at h1
    exact le_trans h1 h2
  have hpa : p ≤ a := by nlinarith only [hp2L, h2L2, hlog]
  have hpow : p ^ (a / p) ≤ n :=
    @c7_suranyi_prime_pow_div_le_n a b n p ⟨hp⟩ (by omega) h hpa hlt
  exact ⟨p, hp, hlt, hp2L, hpow⟩

lemma c2_suranyi_all_primes_pow_dvd_Ioc {a b n p : ℕ} (ha : 128 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial)
    (hp : Nat.Prime p) (hplo : Nat.log 2 a < p) (hpa : p ≤ a) :
    (∃ k, b < k ∧ k ≤ n ∧ p ^ padicValNat p a.factorial ∣ k) ∧ p ^ (a / p) ≤ n := by
  have hgap : n - b ≤ Nat.log 2 a := c2_suranyi_gap_le_log2 ha hab hbn h
  have hlt : n - b < p := by omega
  have hdvd := @c5_suranyi_prime_pow_dvd_mem_Ioc a b n p ⟨hp⟩ (by omega) h hpa hlt
  have hpow := @c7_suranyi_prime_pow_div_le_n a b n p ⟨hp⟩ (by omega) h hpa hlt
  exact ⟨hdvd, hpow⟩

lemma c2_suranyi_gap_two_brocard {a b n : ℕ} (hgap : n = b + 2)
    (h : a.factorial * b.factorial = n.factorial) :
    (2 * b + 3) ^ 2 = 4 * a.factorial + 1 := by
  have hfact : n.factorial = (b + 2) * (b + 1) * b.factorial := by
    rw [hgap, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hprod : a.factorial = (b + 1) * (b + 2) := by
    have hmul : a.factorial * b.factorial = (b + 1) * (b + 2) * b.factorial := by
      rw [h, hfact]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) hmul
  rw [hprod]
  ring

lemma c2_suranyi_gap_three_cube {a b n : ℕ} (hgap : n = b + 3)
    (h : a.factorial * b.factorial = n.factorial) :
    (b + 2) ^ 3 = a.factorial + (b + 2) := by
  have hfact : n.factorial = (b + 3) * (b + 2) * (b + 1) * b.factorial := by
    rw [hgap, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hprod : a.factorial = (b + 1) * (b + 2) * (b + 3) := by
    have hmul : a.factorial * b.factorial = (b + 1) * (b + 2) * (b + 3) * b.factorial := by
      rw [h, hfact]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) hmul
  rw [hprod]
  ring

lemma c2_suranyi_gap_four_brocard {a b n : ℕ} (hgap : n = b + 4)
    (h : a.factorial * b.factorial = n.factorial) :
    (b ^ 2 + 5 * b + 5) ^ 2 = a.factorial + 1 := by
  have hfact : n.factorial = (b + 4) * (b + 3) * (b + 2) * (b + 1) * b.factorial := by
    rw [hgap, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hprod : a.factorial = (b + 1) * (b + 2) * (b + 3) * (b + 4) := by
    have hmul : a.factorial * b.factorial = (b + 1) * (b + 2) * (b + 3) * (b + 4) * b.factorial := by
      rw [h, hfact]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) hmul
  rw [hprod]
  ring

def c2_suranyi_small_gap_core : Prop :=
  ∀ a b n : ℕ, 13 ≤ a → a ≤ b → b < n - 1 →
    a.factorial * b.factorial = n.factorial →
    (a < 128 ∨
      (n - b ≤ Nat.log 2 a + 1 ∧
        ∃ p : ℕ, Nat.Prime p ∧ n - b < p ∧ p ≤ 2 * (Nat.log 2 a + 1) ∧ p ^ (a / p) ≤ n)) →
    False

lemma c2_target_of_small_gap_core (h_open : c2_suranyi_small_gap_core) :
    {(n, a, b) : ℕ × ℕ × ℕ |
      n.factorial = a.factorial * b.factorial ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} =
      {(10, 7, 6)} := by
  ext ⟨n, a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨heq, hn, ha, hb, hba, hne⟩
    have hmul : b.factorial * a.factorial = n.factorial := by
      rw [mul_comm, ← heq]
    have hlt_an : a < n := by
      by_contra hnot
      have hge : n ≤ a := by omega
      have h1 : n.factorial ≤ a.factorial := Nat.factorial_le hge
      have h2 : 2 ≤ b.factorial := by
        have : (2 : ℕ).factorial ≤ b.factorial := Nat.factorial_le (by omega)
        norm_num [Nat.factorial] at this
        exact this
      have h3 : 1 ≤ a.factorial := Nat.factorial_pos a
      nlinarith only [heq, h1, h2, h3]
    have han1 : a < n - 1 := by omega
    have hb5 : 5 ≤ b := c1_suranyi_a_gt_four hb hba han1 hmul
    by_cases hb13 : 13 ≤ b
    · exfalso
      apply h_open b a n hb13 hba han1 hmul
      by_cases hb128 : b < 128
      · exact Or.inl hb128
      · exact Or.inr ⟨c2_suranyi_gap_le_log2_succ (by omega) hba han1 hmul,
          c2_suranyi_exists_prime_pow_le_n (by omega) hba han1 hmul⟩
    · interval_cases b
      · exact (c1_suranyi_a_ne_five hba han1 hmul).elim
      · obtain ⟨rfl, rfl⟩ := c1_suranyi_a_eq_six hba han1 hmul
        exact ⟨rfl, rfl, rfl⟩
      · exact (c1_suranyi_a_ne_seven hba han1 hmul).elim
      · exact (c1_suranyi_a_ne_eight hba han1 hmul).elim
      · exact (c2_suranyi_a_ne_nine hba han1 hmul).elim
      · exact (c2_suranyi_a_ne_ten hba han1 hmul).elim
      · exact (c3_suranyi_a_ne_eleven hba han1 hmul).elim
      · exact (c3_suranyi_a_ne_twelve hba han1 hmul).elim
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, by omega, by omega, by omega, by omega, by omega⟩
    norm_num [Nat.factorial]

def c2_suranyi_sharp_gap_core : Prop :=
  ∀ a b n : ℕ, 13 ≤ a → a ≤ b → b < n - 1 →
    a.factorial * b.factorial = n.factorial →
    (a < 128 ∨
      (n - b ≤ Nat.log 2 a ∧
        2 ^ (a - 2 * Nat.log 2 a) ≤ b + 1 ∧
        ∃ p : ℕ, Nat.Prime p ∧ n - b < p ∧ p ≤ 2 * Nat.log 2 a ∧ p ^ (a / p) ≤ n)) →
    False

lemma c2_target_of_sharp_gap_core (h_open : c2_suranyi_sharp_gap_core) :
    {(n, a, b) : ℕ × ℕ × ℕ |
      n.factorial = a.factorial * b.factorial ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} =
      {(10, 7, 6)} := by
  apply c2_target_of_small_gap_core
  intro a b n ha hab hbn h hcase
  apply h_open a b n ha hab hbn h
  by_cases ha128 : a < 128
  · exact Or.inl ha128
  · exact Or.inr
      ⟨c2_suranyi_gap_le_log2 (by omega) hab hbn h,
       c2_suranyi_two_pow_le_b_succ_of_ge_128 (by omega) hab hbn h,
       c2_suranyi_exists_prime_pow_le_n_sharp (by omega) hab hbn h⟩

lemma c2_suranyi_two_pow_seven_eighths_lt_n {a b n : ℕ} (ha : 128 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial) :
    2 ^ (7 * a / 8) + 1 < n := by
  have hb : 2 ^ (7 * a / 8) ≤ b := c2_suranyi_two_pow_seven_eighths_le_b ha hab hbn h
  omega

lemma c2_suranyi_seven_eighths_le_log2_b {a b n : ℕ} (ha : 128 ≤ a) (hab : a ≤ b)
    (hbn : b < n - 1) (h : a.factorial * b.factorial = n.factorial) :
    7 * a / 8 ≤ Nat.log 2 b := by
  exact Nat.le_log_of_pow_le (by norm_num : 1 < 2)
    (c2_suranyi_two_pow_seven_eighths_le_b ha hab hbn h)

def c3_rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

lemma c3_rad_pos (m : ℕ) : 0 < c3_rad m := by
  unfold c3_rad
  exact Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos

lemma c3_prod_primes_dvd {s : Finset ℕ} {m : ℕ}
    (h : ∀ p ∈ s, Nat.Prime p ∧ p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha_pr : Nat.Prime a := (h a (Finset.mem_cons_self a s)).1
    have ha_dvd : a ∣ m := (h a (Finset.mem_cons_self a s)).2
    have hs_dvd : (∏ p ∈ s, p) ∣ m := ih fun p hp => h p (Finset.mem_cons_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr : Nat.Prime p := (h p (Finset.mem_cons_of_mem hp)).1
      exact (Nat.coprime_primes ha_pr hp_pr).mpr fun heq => ha (heq ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

lemma c3_rad_dvd (m : ℕ) : c3_rad m ∣ m := by
  unfold c3_rad
  exact c3_prod_primes_dvd fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1⟩

lemma c3_rad_le_self {m : ℕ} (hm : 0 < m) : c3_rad m ≤ m :=
  Nat.le_of_dvd hm (c3_rad_dvd m)

lemma c3_primeFactors_subset_of_dvd {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    a.primeFactors ⊆ b.primeFactors := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  exact ⟨hp.1, dvd_trans hp.2.1 hdvd, hb⟩

lemma c3_rad_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) : c3_rad a ≤ c3_rad b := by
  unfold c3_rad
  exact Finset.prod_le_prod_of_subset_of_one_le (c3_primeFactors_subset_of_dvd hb hdvd)
    fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_le

lemma c3_rad_mul_le (a b : ℕ) : c3_rad (a * b) ≤ c3_rad a * c3_rad b := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, c3_rad, Nat.primeFactors_zero, Finset.prod_empty, one_mul]
    exact c3_rad_pos b
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, c3_rad, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    exact c3_rad_pos a
  unfold c3_rad
  rw [Nat.primeFactors_mul ha hb]
  have hmul := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := fun p => p)
  have hinter : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.one_le_prod fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).1).1.one_le
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) :=
        Nat.le_mul_of_pos_right _ (by omega)
    _ = (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) := hmul

lemma c3_rad_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    c3_rad (a * b) = c3_rad a * c3_rad b := by
  unfold c3_rad
  rw [Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hp : Nat.Prime p := (Nat.mem_primeFactors.mp hpa).1
  have hdvd : p ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.mem_primeFactors.mp hpa).2.1 (Nat.mem_primeFactors.mp hpb).2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hp.not_dvd_one hdvd

lemma c3_primeFactors_pow {m k : ℕ} (hk : k ≠ 0) : (m ^ k).primeFactors = m.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, ne_eq]
  constructor
  · rintro ⟨hp, hdvd, hmk⟩
    have hm : m ≠ 0 := fun h0 => hmk (by rw [h0, zero_pow hk])
    exact ⟨hp, hp.dvd_of_dvd_pow hdvd, hm⟩
  · rintro ⟨hp, hdvd, hm⟩
    exact ⟨hp, dvd_pow hdvd hk, pow_ne_zero k hm⟩

lemma c3_rad_pow (m : ℕ) {k : ℕ} (hk : k ≠ 0) : c3_rad (m ^ k) = c3_rad m := by
  unfold c3_rad
  rw [c3_primeFactors_pow hk]

lemma c3_succ_pow_le_three_mul_pow {a : ℕ} (ha : 1 ≤ a) : (a + 1) ^ a ≤ 3 * a ^ a := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have h1 : (1 : ℝ) + 1 / (a : ℝ) ≤ Real.exp (1 / (a : ℝ)) := by
    have := Real.add_one_le_exp (1 / (a : ℝ))
    linarith
  have h2 : ((1 : ℝ) + 1 / (a : ℝ)) ^ a ≤ (Real.exp (1 / (a : ℝ))) ^ a :=
    pow_le_pow_left₀ (by positivity) h1 a
  have h3 : (Real.exp (1 / (a : ℝ))) ^ a = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h4 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h5 : ((1 : ℝ) + 1 / (a : ℝ)) ^ a ≤ 3 := le_trans h2 (h3 ▸ h4)
  have h7 : (((a + 1) ^ a : ℕ) : ℝ) ≤ ((3 * a ^ a : ℕ) : ℝ) := by
    push_cast
    rw [show (a : ℝ) + 1 = ((1 : ℝ) + 1 / (a : ℝ)) * (a : ℝ) by field_simp]
    rw [mul_pow]
    nlinarith [pow_pos ha_pos a]
  exact_mod_cast h7

lemma c3_pow_le_three_pow_mul_factorial (a : ℕ) : a ^ a ≤ 3 ^ a * a.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    by_cases ha : a = 0
    · subst ha; norm_num
    · have ha1 : 1 ≤ a := by omega
      calc (a + 1) ^ (a + 1)
          = (a + 1) ^ a * (a + 1) := by rw [pow_succ]
        _ ≤ (3 * a ^ a) * (a + 1) := Nat.mul_le_mul_right _ (c3_succ_pow_le_three_mul_pow ha1)
        _ ≤ (3 * (3 ^ a * a.factorial)) * (a + 1) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
        _ = 3 ^ (a + 1) * (a + 1).factorial := by
            rw [pow_succ, Nat.factorial_succ]
            ring

lemma c3_choose_two_mul_add_one_le (m : ℕ) : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have h := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
    rwa [show 2 * m + 1 - m = m + 1 by omega] at h
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hsum : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
    calc Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1)
        = ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k := by
          rw [Finset.sum_pair (by omega)]
      _ ≤ ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k :=
          Finset.sum_le_sum_of_subset hsub
  rw [Nat.sum_range_choose, hsymm] at hsum
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    ring
  omega

lemma c3_rad_factorial_le_four_pow (a : ℕ) : c3_rad a.factorial ≤ 4 ^ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp [c3_rad]
    by_cases ha1 : a = 1
    · subst ha1; simp [c3_rad]
    by_cases ha2 : a = 2
    · subst ha2
      calc c3_rad (2 : ℕ).factorial ≤ (2 : ℕ).factorial := c3_rad_le_self (Nat.factorial_pos 2)
        _ ≤ 4 ^ 2 := by norm_num
    by_cases heven : a % 2 = 0
    · have hpf : a.factorial.primeFactors = (a - 1).factorial.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, ne_eq, Nat.factorial_ne_zero, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hp, hdvd⟩
          refine ⟨hp, hp.dvd_factorial.mpr ?_⟩
          have hle := hp.dvd_factorial.mp hdvd
          have hne : p ≠ a := by
            intro heq
            subst heq
            have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero heven
            rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd with rfl
            omega
          omega
        · rintro ⟨hp, hdvd⟩
          exact ⟨hp, hp.dvd_factorial.mpr (le_trans (hp.dvd_factorial.mp hdvd) (by omega))⟩
      calc c3_rad a.factorial = c3_rad (a - 1).factorial := by simp only [c3_rad, hpf]
        _ ≤ 4 ^ (a - 1) := ih (a - 1) (by omega)
        _ ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    · set m := a / 2 with _hm_def
      have ha_eq : a = 2 * m + 1 := by omega
      have hsplit : c3_rad a.factorial =
          (∏ p ∈ a.factorial.primeFactors.filter (· ≤ m + 1), p) *
          (∏ p ∈ a.factorial.primeFactors.filter (fun p => ¬ p ≤ m + 1), p) := by
        unfold c3_rad
        exact (Finset.prod_filter_mul_prod_filter_not a.factorial.primeFactors
          (· ≤ m + 1) (fun p => p)).symm
      have hS1_eq : a.factorial.primeFactors.filter (· ≤ m + 1) = (m + 1).factorial.primeFactors := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, Nat.factorial_ne_zero,
          not_false_eq_true, and_true]
        constructor
        · rintro ⟨⟨hp, _⟩, hpm⟩
          exact ⟨hp, hp.dvd_factorial.mpr hpm⟩
        · rintro ⟨hp, hdvd⟩
          have hpm := hp.dvd_factorial.mp hdvd
          exact ⟨⟨hp, hp.dvd_factorial.mpr (by omega)⟩, hpm⟩
      have hS1_le : ∏ p ∈ a.factorial.primeFactors.filter (· ≤ m + 1), p ≤ 4 ^ (m + 1) := by
        rw [hS1_eq]
        exact ih (m + 1) (by omega)
      have hS2_dvd : (∏ p ∈ a.factorial.primeFactors.filter (fun p => ¬ p ≤ m + 1), p) ∣
          Nat.choose (2 * m + 1) m := by
        refine c3_prod_primes_dvd fun p hp => ?_
        simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, Nat.factorial_ne_zero,
          not_false_eq_true, and_true] at hp
        refine ⟨hp.1.1, ?_⟩
        have hch : Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial =
            (2 * m + 1).factorial := by
          have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + 1) (k := m) (by omega)
          rwa [show 2 * m + 1 - m = m + 1 by omega] at h
        have hdvd_prod : p ∣ Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial := by
          rw [hch, ← ha_eq]
          exact hp.1.2
        have hnot1 : ¬ p ∣ (m + 1).factorial := by
          rw [hp.1.1.dvd_factorial]
          omega
        have hnot2 : ¬ p ∣ m.factorial := by
          rw [hp.1.1.dvd_factorial]
          omega
        rcases hp.1.1.dvd_mul.mp hdvd_prod with hleft | hright
        · rcases hp.1.1.dvd_mul.mp hleft with hch_dvd | hm_dvd
          · exact hch_dvd
          · exact absurd hm_dvd hnot2
        · exact absurd hright hnot1
      have hS2_le : ∏ p ∈ a.factorial.primeFactors.filter (fun p => ¬ p ≤ m + 1), p ≤ 4 ^ m := by
        exact le_trans (Nat.le_of_dvd (Nat.choose_pos (by omega)) hS2_dvd)
          (c3_choose_two_mul_add_one_le m)
      calc c3_rad a.factorial
          = (∏ p ∈ a.factorial.primeFactors.filter (· ≤ m + 1), p) *
            (∏ p ∈ a.factorial.primeFactors.filter (fun p => ¬ p ≤ m + 1), p) := hsplit
        _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hS1_le hS2_le
        _ = 4 ^ a := by rw [← pow_add, show m + 1 + m = a by omega]

lemma c3_toy_gap_two_rad_lt {a b n : ℕ} (ha : 49 ≤ a) (hgap : n = b + 2)
    (h : a.factorial * b.factorial = n.factorial) :
    c3_rad (b + 1) * c3_rad (b + 2) < b + 2 := by
  have hfac : a.factorial = (b + 1) * (b + 2) := by
    have h1 : a.factorial * b.factorial = ((b + 1) * (b + 2)) * b.factorial := by
      rw [h, hgap, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) h1
  have hcop : Nat.Coprime (b + 1) (b + 2) := by
    rw [show b + 2 = (b + 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (b + 1))
  have hrad_le : c3_rad (b + 1) * c3_rad (b + 2) ≤ 4 ^ a := by
    rw [← c3_rad_mul_of_coprime (by omega) (by omega) hcop, ← hfac]
    exact c3_rad_factorial_le_four_pow a
  have hlt : 3 ^ a * (4 ^ a) ^ 2 < 3 ^ a * (b + 2) ^ 2 := by
    have h48 : 3 ^ a * (4 ^ a) ^ 2 = 48 ^ a := by
      rw [← pow_mul, mul_comm a 2, pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num, ← mul_pow]
      norm_num
    have hfac_lt : a.factorial < (b + 2) ^ 2 := by
      rw [hfac, sq]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    calc 3 ^ a * (4 ^ a) ^ 2
        = 48 ^ a := h48
      _ < a ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ < 3 ^ a * (b + 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hfac_lt (by positivity)
  have hsq : (4 ^ a) ^ 2 < (b + 2) ^ 2 := Nat.lt_of_mul_lt_mul_left hlt
  have h4lt : 4 ^ a < b + 2 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  exact lt_of_le_of_lt hrad_le h4lt

lemma c3_toy_gap_two_rad_sq_lt {a b n : ℕ} (ha : 769 ≤ a) (hgap : n = b + 2)
    (h : a.factorial * b.factorial = n.factorial) :
    (c3_rad (b + 1) * c3_rad (b + 2)) ^ 2 < b + 2 := by
  have hfac : a.factorial = (b + 1) * (b + 2) := by
    have h1 : a.factorial * b.factorial = ((b + 1) * (b + 2)) * b.factorial := by
      rw [h, hgap, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) h1
  have hcop : Nat.Coprime (b + 1) (b + 2) := by
    rw [show b + 2 = (b + 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (b + 1))
  have hrad_le : (c3_rad (b + 1) * c3_rad (b + 2)) ^ 2 ≤ (4 ^ a) ^ 2 := by
    rw [← c3_rad_mul_of_coprime (by omega) (by omega) hcop, ← hfac]
    exact Nat.pow_le_pow_left (c3_rad_factorial_le_four_pow a) 2
  have hlt : 3 ^ a * ((4 ^ a) ^ 2) ^ 2 < 3 ^ a * (b + 2) ^ 2 := by
    have h768 : 3 ^ a * ((4 ^ a) ^ 2) ^ 2 = 768 ^ a := by
      rw [← pow_mul, ← pow_mul, mul_comm a 4, pow_mul, show (4 : ℕ) ^ 4 = 256 by norm_num,
        ← mul_pow]
      norm_num
    have hfac_lt : a.factorial < (b + 2) ^ 2 := by
      rw [hfac, sq]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    calc 3 ^ a * ((4 ^ a) ^ 2) ^ 2
        = 768 ^ a := h768
      _ < a ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ < 3 ^ a * (b + 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hfac_lt (by positivity)
  have hsq : ((4 ^ a) ^ 2) ^ 2 < (b + 2) ^ 2 := Nat.lt_of_mul_lt_mul_left hlt
  have h4lt : (4 ^ a) ^ 2 < b + 2 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  exact lt_of_le_of_lt hrad_le h4lt

lemma c3_toy_gap_two_rad_pow_lt {a b n M : ℕ} (haM : 3 * 16 ^ M < a) (hgap : n = b + 2)
    (h : a.factorial * b.factorial = n.factorial) :
    (c3_rad (b + 1) * c3_rad (b + 2)) ^ M < b + 2 := by
  have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) haM
  have hfac : a.factorial = (b + 1) * (b + 2) := by
    have h1 : a.factorial * b.factorial = ((b + 1) * (b + 2)) * b.factorial := by
      rw [h, hgap, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) h1
  have hcop : Nat.Coprime (b + 1) (b + 2) := by
    rw [show b + 2 = (b + 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (b + 1))
  have hrad_le : (c3_rad (b + 1) * c3_rad (b + 2)) ^ M ≤ (4 ^ a) ^ M := by
    rw [← c3_rad_mul_of_coprime (by omega) (by omega) hcop, ← hfac]
    exact Nat.pow_le_pow_left (c3_rad_factorial_le_four_pow a) M
  have hlt : 3 ^ a * ((4 ^ a) ^ M) ^ 2 < 3 ^ a * (b + 2) ^ 2 := by
    have hbase : 3 ^ a * ((4 ^ a) ^ M) ^ 2 = (3 * 16 ^ M) ^ a := by
      rw [← pow_mul, ← pow_mul, show a * (M * 2) = 2 * M * a by ring, pow_mul, pow_mul,
        show (4 : ℕ) ^ 2 = 16 by norm_num, ← mul_pow]
    have hfac_lt : a.factorial < (b + 2) ^ 2 := by
      rw [hfac, sq]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    calc 3 ^ a * ((4 ^ a) ^ M) ^ 2
        = (3 * 16 ^ M) ^ a := hbase
      _ < a ^ a := Nat.pow_lt_pow_left haM (Nat.ne_of_gt ha_pos)
      _ ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ < 3 ^ a * (b + 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hfac_lt (by positivity)
  have hsq : ((4 ^ a) ^ M) ^ 2 < (b + 2) ^ 2 := Nat.lt_of_mul_lt_mul_left hlt
  have h4lt : (4 ^ a) ^ M < b + 2 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  exact lt_of_le_of_lt hrad_le h4lt

lemma c3_gap_two_brocard_abc_rad_lt {a b n : ℕ} (ha : 49 ≤ a) (hgap : n = b + 2)
    (h : a.factorial * b.factorial = n.factorial) :
    c3_rad (1 * (4 * a.factorial) * (2 * b + 3) ^ 2) < (2 * b + 3) ^ 2 := by
  have hbroc : (2 * b + 3) ^ 2 = 4 * a.factorial + 1 := c2_suranyi_gap_two_brocard hgap h
  have hrad4 : c3_rad (4 * a.factorial) ≤ c3_rad a.factorial := by
    unfold c3_rad
    refine Finset.prod_le_prod_of_subset_of_one_le ?_
      fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_le
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, ?_, Nat.factorial_ne_zero a⟩
    rcases hp.1.dvd_mul.mp hp.2.1 with hp4 | hp_fac
    · have hp4' : p ∣ 2 ^ 2 := by simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using hp4
      have hp2 : p ∣ 2 := hp.1.dvd_of_dvd_pow hp4'
      exact dvd_trans hp2 (Nat.prime_two.dvd_factorial.mpr (by omega))
    · exact hp_fac
  have hrad_le : c3_rad (1 * (4 * a.factorial) * (2 * b + 3) ^ 2) ≤ 4 ^ a * (2 * b + 3) := by
    rw [one_mul]
    calc c3_rad ((4 * a.factorial) * (2 * b + 3) ^ 2)
        ≤ c3_rad (4 * a.factorial) * c3_rad ((2 * b + 3) ^ 2) :=
          c3_rad_mul_le (4 * a.factorial) ((2 * b + 3) ^ 2)
      _ = c3_rad (4 * a.factorial) * c3_rad (2 * b + 3) := by
          rw [c3_rad_pow (2 * b + 3) (by norm_num)]
      _ ≤ 4 ^ a * (2 * b + 3) :=
          Nat.mul_le_mul (le_trans hrad4 (c3_rad_factorial_le_four_pow a))
            (c3_rad_le_self (by omega))
  have hlt : 3 ^ a * (4 ^ a) ^ 2 < 3 ^ a * (2 * b + 3) ^ 2 := by
    have h48 : 3 ^ a * (4 ^ a) ^ 2 = 48 ^ a := by
      rw [← pow_mul, mul_comm a 2, pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num, ← mul_pow]
      norm_num
    have hfac_lt : a.factorial < (2 * b + 3) ^ 2 := by
      have hpos : 0 < a.factorial := Nat.factorial_pos a
      omega
    calc 3 ^ a * (4 ^ a) ^ 2
        = 48 ^ a := h48
      _ < a ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ < 3 ^ a * (2 * b + 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hfac_lt (by positivity)
  have h4lt : 4 ^ a < 2 * b + 3 :=
    lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hlt)
  calc c3_rad (1 * (4 * a.factorial) * (2 * b + 3) ^ 2)
      ≤ 4 ^ a * (2 * b + 3) := hrad_le
    _ < (2 * b + 3) * (2 * b + 3) := Nat.mul_lt_mul_of_pos_right h4lt (by omega)
    _ = (2 * b + 3) ^ 2 := (sq (2 * b + 3)).symm

lemma c3_gap_four_brocard_abc_rad_lt {a b n : ℕ} (ha : 49 ≤ a) (hgap : n = b + 4)
    (h : a.factorial * b.factorial = n.factorial) :
    c3_rad (1 * a.factorial * (b ^ 2 + 5 * b + 5) ^ 2) < (b ^ 2 + 5 * b + 5) ^ 2 := by
  have hbroc : (b ^ 2 + 5 * b + 5) ^ 2 = a.factorial + 1 := c2_suranyi_gap_four_brocard hgap h
  set x := b ^ 2 + 5 * b + 5 with _hx_def
  have hx_pos : 0 < x := by omega
  have hrad_le : c3_rad (1 * a.factorial * x ^ 2) ≤ 4 ^ a * x := by
    rw [one_mul]
    calc c3_rad (a.factorial * x ^ 2)
        ≤ c3_rad a.factorial * c3_rad (x ^ 2) := c3_rad_mul_le a.factorial (x ^ 2)
      _ = c3_rad a.factorial * c3_rad x := by rw [c3_rad_pow x (by norm_num)]
      _ ≤ 4 ^ a * x := Nat.mul_le_mul (c3_rad_factorial_le_four_pow a) (c3_rad_le_self hx_pos)
  have hlt : 3 ^ a * (4 ^ a) ^ 2 < 3 ^ a * x ^ 2 := by
    have h48 : 3 ^ a * (4 ^ a) ^ 2 = 48 ^ a := by
      rw [← pow_mul, mul_comm a 2, pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num, ← mul_pow]
      norm_num
    have hfac_lt : a.factorial < x ^ 2 := by omega
    calc 3 ^ a * (4 ^ a) ^ 2
        = 48 ^ a := h48
      _ < a ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ < 3 ^ a * x ^ 2 := Nat.mul_lt_mul_of_pos_left hfac_lt (by positivity)
  have h4lt : 4 ^ a < x :=
    lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hlt)
  calc c3_rad (1 * a.factorial * x ^ 2)
      ≤ 4 ^ a * x := hrad_le
    _ < x * x := Nat.mul_lt_mul_of_pos_right h4lt hx_pos
    _ = x ^ 2 := (sq x).symm

lemma c3_prod_Ioc_mul_factorial {b n : ℕ} (hbn : b ≤ n) :
    (∏ m ∈ Finset.Ioc b n, m) * b.factorial = n.factorial := by
  induction n with
  | zero =>
    have hb : b = 0 := by omega
    subst hb
    simp
  | succ n ih =>
    by_cases h : b = n + 1
    · subst h; simp
    · have hbn' : b ≤ n := by omega
      rw [Finset.prod_Ioc_succ_top hbn', mul_comm _ (n + 1), mul_assoc, ih hbn',
        Nat.factorial_succ]

lemma c3_prod_Ioc_eq_factorial {a b n : ℕ} (hbn : b ≤ n)
    (h : a.factorial * b.factorial = n.factorial) :
    ∏ m ∈ Finset.Ioc b n, m = a.factorial := by
  have hmul : (∏ m ∈ Finset.Ioc b n, m) * b.factorial = a.factorial * b.factorial := by
    rw [c3_prod_Ioc_mul_factorial hbn, h]
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) hmul

lemma c3_suranyi_n_le_factorial {a b n : ℕ} (hbn : b < n)
    (h : a.factorial * b.factorial = n.factorial) : n ≤ a.factorial := by
  have hprod : ∏ m ∈ Finset.Ioc b n, m = a.factorial := c3_prod_Ioc_eq_factorial (by omega) h
  have hdvd : n ∣ a.factorial := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_Ioc.mpr ⟨hbn, le_rfl⟩)
  exact Nat.le_of_dvd (Nat.factorial_pos a) hdvd

lemma c3_suranyi_radical_prod_le {a b n : ℕ} (hbn : b < n)
    (h : a.factorial * b.factorial = n.factorial) :
    ∏ m ∈ Finset.Ioc b n, c3_rad m ≤ 4 ^ (a + (n - b) * (n - b - 1)) := by
  set k := n - b with _hk_def
  have hprod_eq : ∏ m ∈ Finset.Ioc b n, m = a.factorial :=
    c3_prod_Ioc_eq_factorial (by omega) h
  have hrad_rw : ∀ m ∈ Finset.Ioc b n,
      c3_rad m = ∏ p ∈ a.factorial.primeFactors, (if p ∣ m then p else 1) := by
    intro m hm
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le b) (Finset.mem_Ioc.mp hm).1
    have hm_dvd : m ∣ a.factorial := by
      rw [← hprod_eq]
      exact Finset.dvd_prod_of_mem _ hm
    have hpf_eq : m.primeFactors = a.factorial.primeFactors.filter (fun p => p ∣ m) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, Nat.factorial_ne_zero,
        not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hpm, _⟩
        exact ⟨⟨hp, dvd_trans hpm hm_dvd⟩, hpm⟩
      · rintro ⟨⟨hp, _⟩, hpm⟩
        exact ⟨hp, hpm, by omega⟩
    unfold c3_rad
    rw [hpf_eq, Finset.prod_filter]
  have hswap : ∏ m ∈ Finset.Ioc b n, c3_rad m =
      ∏ p ∈ a.factorial.primeFactors,
        p ^ ((Finset.Ioc b n).filter (fun m => p ∣ m)).card := by
    rw [Finset.prod_congr rfl hrad_rw, Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  have hcard_le : ∀ p ∈ a.factorial.primeFactors,
      p ^ ((Finset.Ioc b n).filter (fun m => p ∣ m)).card ≤
      p * (if p < k then p ^ (k - 1) else 1) := by
    intro p hp
    have hp_pos : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
    by_cases hpk : p < k
    · simp only [hpk, ite_true]
      have hc : ((Finset.Ioc b n).filter (fun m => p ∣ m)).card ≤ k := by
        calc ((Finset.Ioc b n).filter (fun m => p ∣ m)).card
            ≤ (Finset.Ioc b n).card := Finset.card_filter_le _ _
          _ = k := Nat.card_Ioc b n
      calc p ^ ((Finset.Ioc b n).filter (fun m => p ∣ m)).card
          ≤ p ^ k := Nat.pow_le_pow_right hp_pos hc
        _ = p * p ^ (k - 1) := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
    · simp only [hpk, ite_false, mul_one]
      have hc : ((Finset.Ioc b n).filter (fun m => p ∣ m)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hy
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdvd : p ∣ y - x := Nat.dvd_sub hy.2 hx.2
          have hle : p ≤ y - x := Nat.le_of_dvd (by omega) hdvd
          omega
        · have hdvd : p ∣ x - y := Nat.dvd_sub hx.2 hy.2
          have hle : p ≤ x - y := Nat.le_of_dvd (by omega) hdvd
          omega
      calc p ^ ((Finset.Ioc b n).filter (fun m => p ∣ m)).card
          ≤ p ^ 1 := Nat.pow_le_pow_right hp_pos hc
        _ = p := pow_one p
  have hsmall_sub : a.factorial.primeFactors.filter (· < k) ⊆ k.factorial.primeFactors := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, Nat.factorial_ne_zero,
      not_false_eq_true, and_true] at hp ⊢
    exact ⟨hp.1.1, hp.1.1.dvd_factorial.mpr (by omega)⟩
  have hsmall_le : (∏ p ∈ a.factorial.primeFactors.filter (· < k), p) ≤ 4 ^ k := by
    calc ∏ p ∈ a.factorial.primeFactors.filter (· < k), p
        ≤ ∏ p ∈ k.factorial.primeFactors, p :=
          Finset.prod_le_prod_of_subset_of_one_le hsmall_sub
            fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_le
      _ = c3_rad k.factorial := rfl
      _ ≤ 4 ^ k := c3_rad_factorial_le_four_pow k
  calc ∏ m ∈ Finset.Ioc b n, c3_rad m
      = ∏ p ∈ a.factorial.primeFactors,
          p ^ ((Finset.Ioc b n).filter (fun m => p ∣ m)).card := hswap
    _ ≤ ∏ p ∈ a.factorial.primeFactors, (p * (if p < k then p ^ (k - 1) else 1)) :=
        Finset.prod_le_prod hcard_le
    _ = (∏ p ∈ a.factorial.primeFactors, p) *
        (∏ p ∈ a.factorial.primeFactors, if p < k then p ^ (k - 1) else 1) :=
        Finset.prod_mul_distrib
    _ = c3_rad a.factorial * (∏ p ∈ a.factorial.primeFactors.filter (· < k), p) ^ (k - 1) := by
        rw [← Finset.prod_filter, ← Finset.prod_pow]
        rfl
    _ ≤ 4 ^ a * (4 ^ k) ^ (k - 1) :=
        Nat.mul_le_mul (c3_rad_factorial_le_four_pow a) (Nat.pow_le_pow_left hsmall_le _)
    _ = 4 ^ (a + k * (k - 1)) := by rw [← pow_mul, ← pow_add]

lemma c3_two_smallest_prod_pow_le {S : Finset ℕ} (hcard : 2 ≤ S.card) (f : ℕ → ℕ) :
    ∃ u ∈ S, ∃ v ∈ S, u < v ∧ (f u * f v) ^ S.card ≤ (∏ m ∈ S, f m) ^ 2 := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hxS, hx_min⟩ := Finset.exists_min_image S f hS_ne
  have hSx_card : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hxS
  have hSx_ne : (S.erase x).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hySx, hy_min⟩ := Finset.exists_min_image (S.erase x) f hSx_ne
  have hyS : y ∈ S := Finset.mem_of_mem_erase hySx
  have hyx : y ≠ x := Finset.ne_of_mem_erase hySx
  set T := (S.erase x).erase y with _hT_def
  have hT_card : T.card = S.card - 2 := by
    rw [Finset.card_erase_of_mem hySx, hSx_card]
    omega
  have hprod_S : ∏ m ∈ S, f m = f x * f y * (∏ m ∈ T, f m) := by
    rw [← Finset.mul_prod_erase S f hxS, ← Finset.mul_prod_erase (S.erase x) f hySx, mul_assoc]
  have hT_le : (f x * f y) ^ T.card ≤ (∏ m ∈ T, f m) ^ 2 := by
    calc (f x * f y) ^ T.card
        = ∏ _m ∈ T, (f x * f y) := (Finset.prod_const _).symm
      _ ≤ ∏ m ∈ T, (f m) ^ 2 := by
          refine Finset.prod_le_prod fun m hm => ?_
          have hmSx : m ∈ S.erase x := Finset.mem_of_mem_erase hm
          have hmS : m ∈ S := Finset.mem_of_mem_erase hmSx
          rw [sq]
          exact Nat.mul_le_mul (hx_min m hmS) (hy_min m hmSx)
      _ = (∏ m ∈ T, f m) ^ 2 := Finset.prod_pow T 2 f
  have hxy_pow : (f x * f y) ^ S.card ≤ (∏ m ∈ S, f m) ^ 2 := by
    calc (f x * f y) ^ S.card
        = (f x * f y) ^ (2 + T.card) := by congr 1; omega
      _ = (f x * f y) ^ 2 * (f x * f y) ^ T.card := pow_add _ 2 T.card
      _ ≤ (f x * f y) ^ 2 * (∏ m ∈ T, f m) ^ 2 := Nat.mul_le_mul_left _ hT_le
      _ = (f x * f y * ∏ m ∈ T, f m) ^ 2 := (mul_pow _ _ 2).symm
      _ = (∏ m ∈ S, f m) ^ 2 := by rw [hprod_S]
  rcases lt_or_gt_of_ne hyx with hlt | hgt
  · exact ⟨y, hyS, x, hxS, hlt, by rwa [mul_comm]⟩
  · exact ⟨x, hxS, y, hyS, hgt, hxy_pow⟩

lemma c3_two_mul_sq_le_two_pow_of_ge_seven {L : ℕ} (hL : 7 ≤ L) : 2 * L ^ 2 ≤ 2 ^ L := by
  by_cases hL7 : L = 7
  · subst hL7; norm_num
  · have h8 : 8 ≤ L := by omega
    calc 2 * L ^ 2 ≤ 2 ^ (L - 1) := c2_two_mul_sq_le_two_pow L h8
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma c3_suranyi_radical_prod_le_eight_pow {a b n : ℕ}
    (ha : 128 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    ∏ m ∈ Finset.Ioc b n, c3_rad m ≤ 8 ^ a := by
  set k := n - b with _hk_def
  set L := Nat.log 2 a with _hL_def
  have hkL : k ≤ L := c2_suranyi_gap_le_log2 ha hab hbn h
  have hL7 : 7 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have h2L_le_a : 2 ^ L ≤ a := Nat.pow_log_le_self 2 (by omega)
  have h2sq_le_a : 2 * L ^ 2 ≤ a := le_trans (c3_two_mul_sq_le_two_pow_of_ge_seven hL7) h2L_le_a
  have hk_sq : k * (k - 1) ≤ L ^ 2 := by
    calc k * (k - 1) ≤ L * L := Nat.mul_le_mul hkL (by omega)
      _ = L ^ 2 := (sq L).symm
  have hexp : 2 * (a + k * (k - 1)) ≤ 3 * a := by omega
  have hsq : (∏ m ∈ Finset.Ioc b n, c3_rad m) ^ 2 ≤ (8 ^ a) ^ 2 := by
    calc (∏ m ∈ Finset.Ioc b n, c3_rad m) ^ 2
        ≤ (4 ^ (a + k * (k - 1))) ^ 2 :=
          Nat.pow_le_pow_left (c3_suranyi_radical_prod_le (by omega) h) 2
      _ = 4 ^ (2 * (a + k * (k - 1))) := by rw [← pow_mul, mul_comm]
      _ ≤ 4 ^ (3 * a) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 64 ^ a := by rw [pow_mul]; norm_num
      _ = (8 ^ a) ^ 2 := by rw [← pow_mul, mul_comm a 2, pow_mul]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) hsq

lemma c3_suranyi_exists_large_non_squarefree_part {a b n : ℕ}
    (ha : 128 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    ∃ m ∈ Finset.Ioc b n, a ^ a ≤ 24 ^ a * (m / c3_rad m) ^ (n - b) ∧ c3_rad m < m := by
  have hS_ne : (Finset.Ioc b n).Nonempty := Finset.nonempty_Ioc.mpr (by omega)
  obtain ⟨m, hmS, hm_max⟩ := Finset.exists_max_image (Finset.Ioc b n) (fun x => x / c3_rad x) hS_ne
  have hprod_split :
      (∏ x ∈ Finset.Ioc b n, c3_rad x) * (∏ x ∈ Finset.Ioc b n, x / c3_rad x) = a.factorial := by
    rw [← Finset.prod_mul_distrib]
    have hcongr : ∏ x ∈ Finset.Ioc b n, c3_rad x * (x / c3_rad x) = ∏ x ∈ Finset.Ioc b n, x :=
      Finset.prod_congr rfl fun x _ => Nat.mul_div_cancel' (c3_rad_dvd x)
    rw [hcongr, c3_prod_Ioc_eq_factorial (by omega) h]
  have hquot_prod : ∏ x ∈ Finset.Ioc b n, x / c3_rad x ≤ (m / c3_rad m) ^ (n - b) := by
    calc ∏ x ∈ Finset.Ioc b n, x / c3_rad x
        ≤ ∏ _x ∈ Finset.Ioc b n, (m / c3_rad m) := Finset.prod_le_prod hm_max
      _ = (m / c3_rad m) ^ (n - b) := by rw [Finset.prod_const, Nat.card_Ioc]
  have hbound : a ^ a ≤ 24 ^ a * (m / c3_rad m) ^ (n - b) := by
    calc a ^ a
        ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ = 3 ^ a * ((∏ x ∈ Finset.Ioc b n, c3_rad x) * (∏ x ∈ Finset.Ioc b n, x / c3_rad x)) := by
          rw [hprod_split]
      _ ≤ 3 ^ a * (8 ^ a * (m / c3_rad m) ^ (n - b)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (c3_suranyi_radical_prod_le_eight_pow ha hab hbn h)
            hquot_prod)
      _ = 24 ^ a * (m / c3_rad m) ^ (n - b) := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
  have hlt_pow : 24 ^ a < a ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
  have hq_gt : 1 < m / c3_rad m := by
    by_contra hle
    have hq1 : m / c3_rad m ≤ 1 := by omega
    have hpow1 : (m / c3_rad m) ^ (n - b) ≤ 1 := by
      calc (m / c3_rad m) ^ (n - b) ≤ 1 ^ (n - b) := Nat.pow_le_pow_left hq1 _
        _ = 1 := one_pow _
    have : a ^ a ≤ 24 ^ a := by
      calc a ^ a ≤ 24 ^ a * (m / c3_rad m) ^ (n - b) := hbound
        _ ≤ 24 ^ a * 1 := Nat.mul_le_mul_left _ hpow1
        _ = 24 ^ a := mul_one _
    omega
  have hrad_lt : c3_rad m < m := by
    have hmul : c3_rad m * (m / c3_rad m) = m := Nat.mul_div_cancel' (c3_rad_dvd m)
    have hpos : 0 < c3_rad m := c3_rad_pos m
    nlinarith
  exact ⟨m, hmS, hbound, hrad_lt⟩

lemma c3_suranyi_exists_pow_rad_lt_mem {a b n M : ℕ}
    (ha : 128 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial)
    (haM : 3 * 8 ^ M < a) :
    ∃ m ∈ Finset.Ioc b n, (c3_rad m) ^ M < m := by
  by_contra hnot
  push_neg at hnot
  have hprod_le : a.factorial ≤ (8 ^ M) ^ a := by
    rw [← c3_prod_Ioc_eq_factorial (by omega) h]
    calc ∏ m ∈ Finset.Ioc b n, m
        ≤ ∏ m ∈ Finset.Ioc b n, (c3_rad m) ^ M := Finset.prod_le_prod hnot
      _ = (∏ m ∈ Finset.Ioc b n, c3_rad m) ^ M := Finset.prod_pow (Finset.Ioc b n) M c3_rad
      _ ≤ (8 ^ a) ^ M := Nat.pow_le_pow_left (c3_suranyi_radical_prod_le_eight_pow ha hab hbn h) M
      _ = (8 ^ M) ^ a := by rw [← pow_mul, mul_comm a M, pow_mul]
  have hcontra : a ^ a ≤ (3 * 8 ^ M) ^ a := by
    calc a ^ a
        ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ ≤ 3 ^ a * (8 ^ M) ^ a := Nat.mul_le_mul_left _ hprod_le
      _ = (3 * 8 ^ M) ^ a := (mul_pow 3 (8 ^ M) a).symm
  have hlt : (3 * 8 ^ M) ^ a < a ^ a := Nat.pow_lt_pow_left haM (by omega)
  omega

lemma c3_suranyi_exists_two_small_rad_lt_mem {a b n M : ℕ}
    (ha : 128 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial)
    (haM : 6 * 64 ^ M < a) :
    ∃ u ∈ Finset.Ioc b n, ∃ v ∈ Finset.Ioc b n, u < v ∧ (c3_rad u * c3_rad v) ^ M < v := by
  set k := n - b with _hk_def
  set L := Nat.log 2 a with _hL_def
  have hk2 : 2 ≤ k := by omega
  have hkL : k ≤ L := c2_suranyi_gap_le_log2 ha hab hbn h
  have h2L_le_a : 2 ^ L ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hL_le_a : L ≤ a := le_trans (le_of_lt Nat.lt_two_pow_self) h2L_le_a
  have hS_card : (Finset.Ioc b n).card = k := Nat.card_Ioc b n
  obtain ⟨u, huS, v, hvS, huv, hpig⟩ :=
    c3_two_smallest_prod_pow_le (S := Finset.Ioc b n) (by rw [hS_card]; exact hk2) c3_rad
  rw [hS_card] at hpig
  obtain ⟨hv_gt, _hv_le⟩ := Finset.mem_Ioc.mp hvS
  have hrad_prod_sq : (∏ m ∈ Finset.Ioc b n, c3_rad m) ^ 2 ≤ 64 ^ a := by
    calc (∏ m ∈ Finset.Ioc b n, c3_rad m) ^ 2
        ≤ (8 ^ a) ^ 2 := Nat.pow_le_pow_left (c3_suranyi_radical_prod_le_eight_pow ha hab hbn h) 2
      _ = 64 ^ a := by rw [← pow_mul, mul_comm a 2, pow_mul]; norm_num
  have hrad_uv : (c3_rad u * c3_rad v) ^ k ≤ 64 ^ a := le_trans hpig hrad_prod_sq
  have hv_lower : a ^ a ≤ 6 ^ a * v ^ k := by
    have hn_2v : n ≤ 2 * v := by omega
    have hfac_le : a.factorial ≤ n ^ k := by
      rw [← c3_prod_Ioc_eq_factorial (by omega) h]
      calc ∏ m ∈ Finset.Ioc b n, m
          ≤ ∏ _m ∈ Finset.Ioc b n, n :=
            Finset.prod_le_prod fun m hm => (Finset.mem_Ioc.mp hm).2
        _ = n ^ k := by rw [Finset.prod_const, Nat.card_Ioc]
    have h2k : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (le_trans hkL hL_le_a)
    calc a ^ a
        ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ ≤ 3 ^ a * n ^ k := Nat.mul_le_mul_left _ hfac_le
      _ ≤ 3 ^ a * (2 * v) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_2v k)
      _ = 3 ^ a * 2 ^ k * v ^ k := by rw [mul_pow]; ring
      _ ≤ 3 ^ a * 2 ^ a * v ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2k)
      _ = 6 ^ a * v ^ k := by rw [← mul_pow]; norm_num
  have hlt_pow : 6 ^ a * ((c3_rad u * c3_rad v) ^ M) ^ k < 6 ^ a * v ^ k := by
    calc 6 ^ a * ((c3_rad u * c3_rad v) ^ M) ^ k
        = 6 ^ a * ((c3_rad u * c3_rad v) ^ k) ^ M := by rw [← pow_mul, ← pow_mul, mul_comm M k]
      _ ≤ 6 ^ a * (64 ^ a) ^ M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_uv M)
      _ = (6 * 64 ^ M) ^ a := by rw [← pow_mul, mul_comm a M, pow_mul, ← mul_pow]
      _ < a ^ a := Nat.pow_lt_pow_left haM (by omega)
      _ ≤ 6 ^ a * v ^ k := hv_lower
  have hlt_k : ((c3_rad u * c3_rad v) ^ M) ^ k < v ^ k := Nat.lt_of_mul_lt_mul_left hlt_pow
  exact ⟨u, huS, v, hvS, huv, lt_of_pow_lt_pow_left₀ k (Nat.zero_le v) hlt_k⟩

lemma c3_suranyi_exists_extreme_abc_triple_with_const {a b n K M : ℕ}
    (ha : 128 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial)
    (hK : 1 ≤ K) (haKM : 6 * K * 128 ^ M < a) :
    ∃ A B C : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ A + B = C ∧ Nat.Coprime A B ∧
      K * (c3_rad (A * B * C)) ^ M < C := by
  set k := n - b with _hk_def
  set L := Nat.log 2 a with _hL_def
  have hk2 : 2 ≤ k := by omega
  have hkL : k ≤ L := c2_suranyi_gap_le_log2 ha hab hbn h
  have hL7 : 7 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have h2L_le_a : 2 ^ L ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hL_le_a : L ≤ a := le_trans (le_of_lt Nat.lt_two_pow_self) h2L_le_a
  have h2sq_le_a : 2 * L ^ 2 ≤ a := le_trans (c3_two_mul_sq_le_two_pow_of_ge_seven hL7) h2L_le_a
  have h2k_kk : 2 ^ k * k ^ k ≤ 2 ^ a := by
    have hkk : k ^ k ≤ 2 ^ (L ^ 2) := by
      have hL_le : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
      calc k ^ k ≤ L ^ k := Nat.pow_le_pow_left hkL k
        _ ≤ L ^ L := Nat.pow_le_pow_right (by omega) hkL
        _ ≤ (2 ^ L) ^ L := Nat.pow_le_pow_left hL_le L
        _ = 2 ^ (L ^ 2) := by rw [← pow_mul, sq]
    have hL_sq : L ≤ L ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_left L (by omega)
    have hsum_le : L + L ^ 2 ≤ a := by omega
    calc 2 ^ k * k ^ k
        ≤ 2 ^ L * 2 ^ (L ^ 2) := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hkL) hkk
      _ = 2 ^ (L + L ^ 2) := (pow_add 2 L (L ^ 2)).symm
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hsum_le
  have hkk_le : k ^ k ≤ 2 ^ a := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h2k_kk
  have hS_card : (Finset.Ioc b n).card = k := Nat.card_Ioc b n
  obtain ⟨u, huS, v, hvS, huv, hpig⟩ :=
    c3_two_smallest_prod_pow_le (S := Finset.Ioc b n) (by rw [hS_card]; exact hk2) c3_rad
  rw [hS_card] at hpig
  obtain ⟨hu_gt, hu_le⟩ := Finset.mem_Ioc.mp huS
  obtain ⟨hv_gt, hv_le⟩ := Finset.mem_Ioc.mp hvS
  set d := Nat.gcd u v with _hd_def
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left v (by omega)
  have hd_u : d ∣ u := Nat.gcd_dvd_left u v
  have hd_v : d ∣ v := Nat.gcd_dvd_right u v
  have hd_vu : d ∣ v - u := Nat.dvd_sub hd_v hd_u
  have hd_lt_k : d < k := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd_vu) (by omega)
  set A := u / d with _hA_def
  set B := (v - u) / d with _hB_def
  set C := v / d with _hC_def
  have hAd : A * d = u := Nat.div_mul_cancel hd_u
  have hBd : B * d = v - u := Nat.div_mul_cancel hd_vu
  have hCd : C * d = v := Nat.div_mul_cancel hd_v
  have hA1 : 1 ≤ A := Nat.div_pos (Nat.le_of_dvd (by omega) hd_u) hd_pos
  have hB1 : 1 ≤ B := Nat.div_pos (Nat.le_of_dvd (by omega) hd_vu) hd_pos
  have hABC : A + B = C := by
    have hmul : (A + B) * d = C * d := by
      rw [add_mul, hAd, hBd, hCd]
      omega
    exact Nat.eq_of_mul_eq_mul_right hd_pos hmul
  have hcopAB : Nat.Coprime A B := by
    have hcopAC : Nat.Coprime A C := Nat.coprime_div_gcd_div_gcd hd_pos
    rw [← hABC] at hcopAC
    exact Nat.coprime_self_add_right.mp hcopAC
  have hrad_prod_sq : (∏ m ∈ Finset.Ioc b n, c3_rad m) ^ 2 ≤ 64 ^ a := by
    calc (∏ m ∈ Finset.Ioc b n, c3_rad m) ^ 2
        ≤ (8 ^ a) ^ 2 := Nat.pow_le_pow_left (c3_suranyi_radical_prod_le_eight_pow ha hab hbn h) 2
      _ = 64 ^ a := by rw [← pow_mul, mul_comm a 2, pow_mul]; norm_num
  have hrad_ABC_pow : (c3_rad (A * B * C)) ^ k ≤ 128 ^ a := by
    have hradA : c3_rad A ≤ c3_rad u := c3_rad_le_of_dvd (by omega) ⟨d, hAd.symm⟩
    have hradC : c3_rad C ≤ c3_rad v := c3_rad_le_of_dvd (by omega) ⟨d, hCd.symm⟩
    have hradB : c3_rad B ≤ k := by
      calc c3_rad B ≤ B := c3_rad_le_self (by omega)
        _ ≤ v - u := Nat.div_le_self (v - u) d
        _ ≤ k := by omega
    have hrad_step : c3_rad (A * B * C) ≤ c3_rad u * c3_rad v * k := by
      calc c3_rad (A * B * C)
          ≤ c3_rad (A * B) * c3_rad C := c3_rad_mul_le (A * B) C
        _ ≤ (c3_rad A * c3_rad B) * c3_rad C :=
            Nat.mul_le_mul_right _ (c3_rad_mul_le A B)
        _ ≤ (c3_rad u * k) * c3_rad v :=
            Nat.mul_le_mul (Nat.mul_le_mul hradA hradB) hradC
        _ = c3_rad u * c3_rad v * k := by ring
    calc (c3_rad (A * B * C)) ^ k
        ≤ (c3_rad u * c3_rad v * k) ^ k := Nat.pow_le_pow_left hrad_step k
      _ = (c3_rad u * c3_rad v) ^ k * k ^ k := mul_pow _ _ k
      _ ≤ 64 ^ a * 2 ^ a := Nat.mul_le_mul (le_trans hpig hrad_prod_sq) hkk_le
      _ = 128 ^ a := by rw [← mul_pow]; norm_num
  have hC_lower : a ^ a ≤ 6 ^ a * C ^ k := by
    have hn_le : n ≤ 2 * k * C := by
      have hk_le_v : k ≤ v := by omega
      have hn_2v : n ≤ 2 * v := by omega
      have hv_kC : v ≤ k * C := by
        rw [← hCd, mul_comm]
        exact Nat.mul_le_mul_right C (by omega)
      calc n ≤ 2 * v := hn_2v
        _ ≤ 2 * (k * C) := Nat.mul_le_mul_left 2 hv_kC
        _ = 2 * k * C := by ring
    have hfac_le : a.factorial ≤ n ^ k := by
      rw [← c3_prod_Ioc_eq_factorial (by omega) h]
      calc ∏ m ∈ Finset.Ioc b n, m
          ≤ ∏ _m ∈ Finset.Ioc b n, n :=
            Finset.prod_le_prod fun m hm => (Finset.mem_Ioc.mp hm).2
        _ = n ^ k := by rw [Finset.prod_const, Nat.card_Ioc]
    calc a ^ a
        ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ ≤ 3 ^ a * n ^ k := Nat.mul_le_mul_left _ hfac_le
      _ ≤ 3 ^ a * (2 * k * C) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le k)
      _ = 3 ^ a * (2 ^ k * k ^ k) * C ^ k := by rw [mul_pow, mul_pow]; ring
      _ ≤ 3 ^ a * 2 ^ a * C ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2k_kk)
      _ = 6 ^ a * C ^ k := by rw [← mul_pow]; norm_num
  have hKk : K ^ k ≤ K ^ a := Nat.pow_le_pow_right hK (le_trans hkL hL_le_a)
  have hlt_pow : 6 ^ a * (K * (c3_rad (A * B * C)) ^ M) ^ k < 6 ^ a * C ^ k := by
    calc 6 ^ a * (K * (c3_rad (A * B * C)) ^ M) ^ k
        = 6 ^ a * (K ^ k * ((c3_rad (A * B * C)) ^ k) ^ M) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm M k]
      _ ≤ 6 ^ a * (K ^ a * (128 ^ a) ^ M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hKk (Nat.pow_le_pow_left hrad_ABC_pow M))
      _ = (6 * K * 128 ^ M) ^ a := by
          rw [← pow_mul, mul_comm a M, pow_mul, ← mul_assoc, ← mul_pow, ← mul_pow]
      _ < a ^ a := Nat.pow_lt_pow_left haKM (by omega)
      _ ≤ 6 ^ a * C ^ k := hC_lower
  have hlt_k : (K * (c3_rad (A * B * C)) ^ M) ^ k < C ^ k := Nat.lt_of_mul_lt_mul_left hlt_pow
  exact ⟨A, B, C, hA1, hB1, hABC, hcopAB, lt_of_pow_lt_pow_left₀ k (Nat.zero_le C) hlt_k⟩

lemma c3_suranyi_exists_extreme_abc_triple {a b n M : ℕ}
    (ha : 128 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial)
    (haM : 6 * 128 ^ M < a) :
    ∃ A B C : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ A + B = C ∧ Nat.Coprime A B ∧
      (c3_rad (A * B * C)) ^ M < C := by
  obtain ⟨A, B, C, hA, hB, hsum, hcop, hlt⟩ :=
    c3_suranyi_exists_extreme_abc_triple_with_const ha hab hbn h (K := 1) le_rfl (by simpa using haM)
  rw [one_mul] at hlt
  exact ⟨A, B, C, hA, hB, hsum, hcop, hlt⟩

lemma c3_suranyi_exists_abc_rad_lt_C {a b n : ℕ}
    (ha : 769 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    ∃ A B C : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ A + B = C ∧ Nat.Coprime A B ∧
      c3_rad (A * B * C) < C := by
  obtain ⟨A, B, C, hA, hB, hsum, hcop, hlt⟩ :=
    c3_suranyi_exists_extreme_abc_triple (M := 1) (by omega) hab hbn h (by omega)
  rw [pow_one] at hlt
  exact ⟨A, B, C, hA, hB, hsum, hcop, hlt⟩

lemma c3_suranyi_exists_abc_rad_sq_lt_C {a b n : ℕ}
    (ha : 98305 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    ∃ A B C : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ A + B = C ∧ Nat.Coprime A B ∧
      (c3_rad (A * B * C)) ^ 2 < C := by
  exact c3_suranyi_exists_extreme_abc_triple (M := 2) (by omega) hab hbn h (by omega)

lemma c3_suranyi_a_le_of_poly_abc {M : ℕ}
    (hABC : ∀ A B C : ℕ, 1 ≤ A → 1 ≤ B → A + B = C → Nat.Coprime A B →
      C ≤ (c3_rad (A * B * C)) ^ M)
    {a b n : ℕ} (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    a ≤ max 127 (6 * 128 ^ M) := by
  by_contra hgt
  have ha128 : 128 ≤ a := by omega
  have haM : 6 * 128 ^ M < a := by omega
  obtain ⟨A, B, C, hA1, hB1, hsum, hcop, hlt⟩ :=
    c3_suranyi_exists_extreme_abc_triple ha128 hab hbn h haM
  have hle := hABC A B C hA1 hB1 hsum hcop
  omega

lemma c3_suranyi_a_le_of_effective_abc {K M : ℕ} (hK : 1 ≤ K)
    (hABC : ∀ A B C : ℕ, 1 ≤ A → 1 ≤ B → A + B = C → Nat.Coprime A B →
      C ≤ K * (c3_rad (A * B * C)) ^ M)
    {a b n : ℕ} (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    a ≤ max 127 (6 * K * 128 ^ M) := by
  by_contra hgt
  have ha128 : 128 ≤ a := by omega
  have haKM : 6 * K * 128 ^ M < a := by omega
  obtain ⟨A, B, C, hA1, hB1, hsum, hcop, hlt⟩ :=
    c3_suranyi_exists_extreme_abc_triple_with_const ha128 hab hbn h hK haKM
  have hle := hABC A B C hA1 hB1 hsum hcop
  omega

lemma c3_suranyi_n_le_of_effective_abc {K M : ℕ} (hK : 1 ≤ K)
    (hABC : ∀ A B C : ℕ, 1 ≤ A → 1 ≤ B → A + B = C → Nat.Coprime A B →
      C ≤ K * (c3_rad (A * B * C)) ^ M)
    {a b n : ℕ} (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    n ≤ (max 127 (6 * K * 128 ^ M)).factorial := by
  have ha_le : a ≤ max 127 (6 * K * 128 ^ M) :=
    c3_suranyi_a_le_of_effective_abc hK hABC hab hbn h
  calc n ≤ a.factorial := c3_suranyi_n_le_factorial (by omega) h
    _ ≤ (max 127 (6 * K * 128 ^ M)).factorial := Nat.factorial_le ha_le

lemma c3_suranyi_finite_of_effective_abc {K M : ℕ} (hK : 1 ≤ K)
    (hABC : ∀ A B C : ℕ, 1 ≤ A → 1 ≤ B → A + B = C → Nat.Coprime A B →
      C ≤ K * (c3_rad (A * B * C)) ^ M) :
    ({(n, a, b) : ℕ × ℕ × ℕ |
      n.factorial = a.factorial * b.factorial ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}).Finite := by
  set Bnd := max 127 (6 * K * 128 ^ M) with _hBnd_def
  set N := Bnd.factorial with _hN_def
  have hbox : ((Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) :
      Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)).Finite := Finset.finite_toSet _
  refine hbox.subset ?_
  rintro ⟨n, a, b⟩ ⟨heq, hn1, ha1, hb1, hba, han⟩
  have han_lt : a < n := by
    by_contra hle
    have hna : n ≤ a := by omega
    have hfac_le : n.factorial ≤ a.factorial := Nat.factorial_le hna
    have hb_ge2 : 2 ≤ b.factorial := by
      calc 2 = (2 : ℕ).factorial := by norm_num
        _ ≤ b.factorial := Nat.factorial_le (by omega)
    have ha_pos : 0 < a.factorial := Nat.factorial_pos a
    nlinarith
  have han1 : a < n - 1 := by omega
  have heq' : b.factorial * a.factorial = n.factorial := by
    rw [mul_comm, ← heq]
  have hb_le : b ≤ Bnd := by
    by_contra hgt
    have hb128 : 128 ≤ b := by omega
    have hbKM : 6 * K * 128 ^ M < b := by omega
    obtain ⟨A, B, C, hA1, hB1, hsum, hcop, hlt⟩ :=
      c3_suranyi_exists_extreme_abc_triple_with_const hb128 hba han1 heq' hK hbKM
    have hle := hABC A B C hA1 hB1 hsum hcop
    omega
  have hn_le : n ≤ N := by
    calc n ≤ b.factorial := c3_suranyi_n_le_factorial han_lt heq'
      _ ≤ Bnd.factorial := Nat.factorial_le hb_le
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
  exact ⟨by omega, by omega, by omega⟩

lemma c3_gap_two_brocard_abc_quality {a b n M : ℕ} (haM : 3 * 256 ^ M < a) (hgap : n = b + 2)
    (h : a.factorial * b.factorial = n.factorial) :
    (c3_rad (1 * (4 * a.factorial) * (2 * b + 3) ^ 2)) ^ (2 * M) < (2 * b + 3) ^ (2 * M + 1) := by
  have ha_ge4 : 4 ≤ a := by
    have h1 : 1 ≤ 256 ^ M := Nat.one_le_pow M 256 (by norm_num)
    omega
  have hbroc : (2 * b + 3) ^ 2 = 4 * a.factorial + 1 := c2_suranyi_gap_two_brocard hgap h
  have hrad4 : c3_rad (4 * a.factorial) ≤ c3_rad a.factorial := by
    unfold c3_rad
    refine Finset.prod_le_prod_of_subset_of_one_le ?_
      fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_le
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, ?_, Nat.factorial_ne_zero a⟩
    rcases hp.1.dvd_mul.mp hp.2.1 with hp4 | hp_fac
    · have hp4' : p ∣ 2 ^ 2 := by simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using hp4
      have hp2 : p ∣ 2 := hp.1.dvd_of_dvd_pow hp4'
      exact dvd_trans hp2 (Nat.prime_two.dvd_factorial.mpr (by omega))
    · exact hp_fac
  have hrad_le : c3_rad (1 * (4 * a.factorial) * (2 * b + 3) ^ 2) ≤ 4 ^ a * (2 * b + 3) := by
    rw [one_mul]
    calc c3_rad ((4 * a.factorial) * (2 * b + 3) ^ 2)
        ≤ c3_rad (4 * a.factorial) * c3_rad ((2 * b + 3) ^ 2) :=
          c3_rad_mul_le (4 * a.factorial) ((2 * b + 3) ^ 2)
      _ = c3_rad (4 * a.factorial) * c3_rad (2 * b + 3) := by
          rw [c3_rad_pow (2 * b + 3) (by norm_num)]
      _ ≤ 4 ^ a * (2 * b + 3) :=
          Nat.mul_le_mul (le_trans hrad4 (c3_rad_factorial_le_four_pow a))
            (c3_rad_le_self (by omega))
  have hlt : 3 ^ a * ((4 ^ a) ^ (2 * M)) ^ 2 < 3 ^ a * (2 * b + 3) ^ 2 := by
    have hbase : 3 ^ a * ((4 ^ a) ^ (2 * M)) ^ 2 = (3 * 256 ^ M) ^ a := by
      rw [← pow_mul, ← pow_mul, show a * (2 * M * 2) = 4 * M * a by ring, pow_mul, pow_mul,
        show (4 : ℕ) ^ 4 = 256 by norm_num, ← mul_pow]
    have hfac_lt : a.factorial < (2 * b + 3) ^ 2 := by
      have hpos : 0 < a.factorial := Nat.factorial_pos a
      omega
    calc 3 ^ a * ((4 ^ a) ^ (2 * M)) ^ 2
        = (3 * 256 ^ M) ^ a := hbase
      _ < a ^ a := Nat.pow_lt_pow_left haM (by omega)
      _ ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ < 3 ^ a * (2 * b + 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hfac_lt (by positivity)
  have h4lt : (4 ^ a) ^ (2 * M) < 2 * b + 3 :=
    lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hlt)
  calc (c3_rad (1 * (4 * a.factorial) * (2 * b + 3) ^ 2)) ^ (2 * M)
      ≤ (4 ^ a * (2 * b + 3)) ^ (2 * M) := Nat.pow_le_pow_left hrad_le (2 * M)
    _ = (4 ^ a) ^ (2 * M) * (2 * b + 3) ^ (2 * M) := mul_pow _ _ (2 * M)
    _ < (2 * b + 3) * (2 * b + 3) ^ (2 * M) :=
        Nat.mul_lt_mul_of_pos_right h4lt (pow_pos (by omega) (2 * M))
    _ = (2 * b + 3) ^ (2 * M + 1) := (pow_succ' (2 * b + 3) (2 * M)).symm

lemma c3_gap_three_abc_rad_pow_lt {a b n M : ℕ} (haM : 3 * 8 ^ M < a) (hgap : n = b + 3)
    (h : a.factorial * b.factorial = n.factorial) :
    (c3_rad (1 * ((b + 1) * (b + 3)) * (b + 2) ^ 2)) ^ M < (b + 2) ^ 2 := by
  have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) haM
  have hfac : a.factorial = (b + 1) * (b + 2) * (b + 3) := by
    have h1 : a.factorial * b.factorial = ((b + 1) * (b + 2) * (b + 3)) * b.factorial := by
      rw [h, hgap, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) h1
  have hcube : (b + 2) ^ 3 = a.factorial + (b + 2) := c2_suranyi_gap_three_cube hgap h
  have hprod_eq : 1 * ((b + 1) * (b + 3)) * (b + 2) ^ 2 = a.factorial * (b + 2) := by
    rw [hfac]
    ring
  have hrad_le_fac : c3_rad (1 * ((b + 1) * (b + 3)) * (b + 2) ^ 2) ≤ c3_rad a.factorial := by
    rw [hprod_eq]
    unfold c3_rad
    refine Finset.prod_le_prod_of_subset_of_one_le ?_
      fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_le
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, ?_, Nat.factorial_ne_zero a⟩
    rcases hp.1.dvd_mul.mp hp.2.1 with hp_fac | hpb2
    · exact hp_fac
    · exact dvd_trans hpb2 ⟨(b + 1) * (b + 3), by rw [hfac]; ring⟩
  have hrad_le : (c3_rad (1 * ((b + 1) * (b + 3)) * (b + 2) ^ 2)) ^ M ≤ (4 ^ a) ^ M :=
    Nat.pow_le_pow_left (le_trans hrad_le_fac (c3_rad_factorial_le_four_pow a)) M
  have hlt : 9 ^ a * ((4 ^ a) ^ M) ^ 3 < 9 ^ a * ((b + 2) ^ 2) ^ 3 := by
    have hbase : 9 ^ a * ((4 ^ a) ^ M) ^ 3 = (3 * 8 ^ M) ^ (2 * a) := by
      have h1 : ((4 ^ a) ^ M) ^ 3 = (64 ^ M) ^ a := by
        rw [← pow_mul, ← pow_mul, show a * (M * 3) = 3 * M * a by ring,
          pow_mul, pow_mul, show (4 : ℕ) ^ 3 = 64 by norm_num]
      have h2 : (3 * 8 ^ M) ^ 2 = 9 * 64 ^ M := by
        rw [mul_pow, ← pow_mul, mul_comm M 2, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num,
          show (8 : ℕ) ^ 2 = 64 by norm_num]
      rw [h1, ← mul_pow, ← h2, ← pow_mul]
    have hpow2 : (3 ^ a * a.factorial) ^ 2 = 9 ^ a * a.factorial ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm a 2, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num]
    have hfac_lt : a.factorial < (b + 2) ^ 3 := by omega
    calc 9 ^ a * ((4 ^ a) ^ M) ^ 3
        = (3 * 8 ^ M) ^ (2 * a) := hbase
      _ < a ^ (2 * a) := Nat.pow_lt_pow_left haM (by omega)
      _ = (a ^ a) ^ 2 := by rw [mul_comm 2 a, pow_mul]
      _ ≤ (3 ^ a * a.factorial) ^ 2 := Nat.pow_le_pow_left (c3_pow_le_three_pow_mul_factorial a) 2
      _ = 9 ^ a * a.factorial ^ 2 := hpow2
      _ < 9 ^ a * ((b + 2) ^ 3) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hfac_lt (by norm_num)) (by positivity)
      _ = 9 ^ a * ((b + 2) ^ 2) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm 3 2]
  have h4lt : (4 ^ a) ^ M < (b + 2) ^ 2 :=
    lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hlt)
  exact lt_of_le_of_lt hrad_le h4lt

lemma c3_gap_four_brocard_abc_quality {a b n M : ℕ} (haM : 3 * 256 ^ M < a) (hgap : n = b + 4)
    (h : a.factorial * b.factorial = n.factorial) :
    (c3_rad (1 * a.factorial * (b ^ 2 + 5 * b + 5) ^ 2)) ^ (2 * M) <
      (b ^ 2 + 5 * b + 5) ^ (2 * M + 1) := by
  have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) haM
  have hbroc : (b ^ 2 + 5 * b + 5) ^ 2 = a.factorial + 1 := c2_suranyi_gap_four_brocard hgap h
  set x := b ^ 2 + 5 * b + 5 with _hx_def
  have hx_pos : 0 < x := by omega
  have hrad_le : c3_rad (1 * a.factorial * x ^ 2) ≤ 4 ^ a * x := by
    rw [one_mul]
    calc c3_rad (a.factorial * x ^ 2)
        ≤ c3_rad a.factorial * c3_rad (x ^ 2) := c3_rad_mul_le a.factorial (x ^ 2)
      _ = c3_rad a.factorial * c3_rad x := by rw [c3_rad_pow x (by norm_num)]
      _ ≤ 4 ^ a * x := Nat.mul_le_mul (c3_rad_factorial_le_four_pow a) (c3_rad_le_self hx_pos)
  have hlt : 3 ^ a * ((4 ^ a) ^ (2 * M)) ^ 2 < 3 ^ a * x ^ 2 := by
    have hbase : 3 ^ a * ((4 ^ a) ^ (2 * M)) ^ 2 = (3 * 256 ^ M) ^ a := by
      rw [← pow_mul, ← pow_mul, show a * (2 * M * 2) = 4 * M * a by ring, pow_mul, pow_mul,
        show (4 : ℕ) ^ 4 = 256 by norm_num, ← mul_pow]
    have hfac_lt : a.factorial < x ^ 2 := by omega
    calc 3 ^ a * ((4 ^ a) ^ (2 * M)) ^ 2
        = (3 * 256 ^ M) ^ a := hbase
      _ < a ^ a := Nat.pow_lt_pow_left haM (Nat.ne_of_gt ha_pos)
      _ ≤ 3 ^ a * a.factorial := c3_pow_le_three_pow_mul_factorial a
      _ < 3 ^ a * x ^ 2 := Nat.mul_lt_mul_of_pos_left hfac_lt (by positivity)
  have h4lt : (4 ^ a) ^ (2 * M) < x :=
    lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_left hlt)
  calc (c3_rad (1 * a.factorial * x ^ 2)) ^ (2 * M)
      ≤ (4 ^ a * x) ^ (2 * M) := Nat.pow_le_pow_left hrad_le (2 * M)
    _ = (4 ^ a) ^ (2 * M) * x ^ (2 * M) := mul_pow _ _ (2 * M)
    _ < x * x ^ (2 * M) := Nat.mul_lt_mul_of_pos_right h4lt (pow_pos hx_pos (2 * M))
    _ = x ^ (2 * M + 1) := (pow_succ' x (2 * M)).symm

lemma c3_rad_triple_of_coprime {A B C : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hsum : A + B = C) (hcop : Nat.Coprime A B) :
    c3_rad (A * B * C) = c3_rad A * c3_rad B * c3_rad C := by
  have hcopAC : Nat.Coprime A C := by
    rw [← hsum]
    exact Nat.coprime_self_add_right.mpr hcop
  have hcopBC : Nat.Coprime B C := by
    rw [← hsum, add_comm]
    exact Nat.coprime_self_add_right.mpr hcop.symm
  have hcopABC : Nat.Coprime (A * B) C := hcopAC.mul_left hcopBC
  rw [c3_rad_mul_of_coprime (Nat.mul_ne_zero (by omega) (by omega)) (by omega) hcopABC,
    c3_rad_mul_of_coprime (by omega) (by omega) hcop]

lemma c3_exists_prime_pow_dvd_of_rad_pow_lt {m M : ℕ} (hm : 0 < m) (hlt : (c3_rad m) ^ M < m) :
    ∃ p : ℕ, Nat.Prime p ∧ p ^ (M + 1) ∣ m := by
  induction M generalizing m with
  | zero =>
    rw [pow_zero] at hlt
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, hp, by simpa using hdvd⟩
  | succ M ih =>
    set r := c3_rad m with _hr_def
    have hr_pos : 0 < r := c3_rad_pos m
    have hr_dvd : r ∣ m := c3_rad_dvd m
    set q := m / r with _hq_def
    have hmul : r * q = m := Nat.mul_div_cancel' hr_dvd
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm hr_dvd) hr_pos
    have hq_dvd : q ∣ m := ⟨r, by rw [mul_comm]; exact hmul.symm⟩
    have hrad_q : c3_rad q ≤ r := c3_rad_le_of_dvd (by omega) hq_dvd
    have hq_lt : (c3_rad q) ^ M < q := by
      have h1 : (c3_rad q) ^ M * r < q * r := by
        calc (c3_rad q) ^ M * r
            ≤ r ^ M * r := Nat.mul_le_mul_right r (Nat.pow_le_pow_left hrad_q M)
          _ = r ^ (M + 1) := (pow_succ r M).symm
          _ < m := hlt
          _ = q * r := by rw [mul_comm, hmul]
      exact Nat.lt_of_mul_lt_mul_right h1
    obtain ⟨p, hp, hp_dvd_q⟩ := ih hq_pos hq_lt
    have hp_dvd_m : p ∣ m := dvd_trans (dvd_trans (dvd_pow_self p (by omega)) hp_dvd_q) hq_dvd
    have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_m, by omega⟩
    have hp_dvd_r : p ∣ r := Finset.dvd_prod_of_mem (fun x => x) hp_mem
    refine ⟨p, hp, ?_⟩
    rw [pow_succ', ← hmul]
    exact mul_dvd_mul hp_dvd_r hp_dvd_q

lemma c3_suranyi_exists_prime_pow_dvd {a b n M : ℕ}
    (ha : 128 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial)
    (haM : 3 * 8 ^ M < a) :
    ∃ m ∈ Finset.Ioc b n, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ^ (M + 1) ∣ m := by
  obtain ⟨m, hmS, hrad_lt⟩ := c3_suranyi_exists_pow_rad_lt_mem ha hab hbn h haM
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le b) (Finset.mem_Ioc.mp hmS).1
  obtain ⟨p, hp, hp_dvd⟩ := c3_exists_prime_pow_dvd_of_rad_pow_lt hm_pos hrad_lt
  have hm_dvd : m ∣ a.factorial := by
    rw [← c3_prod_Ioc_eq_factorial (by omega) h]
    exact Finset.dvd_prod_of_mem _ hmS
  have hp_dvd_fac : p ∣ a.factorial :=
    dvd_trans (dvd_trans (dvd_pow_self p (by omega)) hp_dvd) hm_dvd
  exact ⟨m, hmS, p, hp, hp.dvd_factorial.mp hp_dvd_fac, hp_dvd⟩

lemma c3_suranyi_exists_prime_sq_dvd {a b n : ℕ}
    (ha : 128 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    ∃ m ∈ Finset.Ioc b n, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ^ 2 ∣ m :=
  c3_suranyi_exists_prime_pow_dvd (M := 1) ha hab hbn h (by omega)

lemma c3_suranyi_exists_prime_cube_dvd {a b n : ℕ}
    (ha : 193 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    ∃ m ∈ Finset.Ioc b n, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ^ 3 ∣ m :=
  c3_suranyi_exists_prime_pow_dvd (M := 2) (by omega) hab hbn h (by omega)

lemma c3_suranyi_b_le_of_effective_abc {K M : ℕ} (hK : 1 ≤ K)
    (hABC : ∀ A B C : ℕ, 1 ≤ A → 1 ≤ B → A + B = C → Nat.Coprime A B →
      C ≤ K * (c3_rad (A * B * C)) ^ M)
    {a b n : ℕ} (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    b < (max 127 (6 * K * 128 ^ M)).factorial :=
  lt_of_lt_of_le (by omega) (c3_suranyi_n_le_of_effective_abc hK hABC hab hbn h)

lemma c3_suranyi_exists_abc_rad_cube_lt_C {a b n : ℕ}
    (ha : 12582913 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    ∃ A B C : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ A + B = C ∧ Nat.Coprime A B ∧
      (c3_rad (A * B * C)) ^ 3 < C :=
  c3_suranyi_exists_extreme_abc_triple (M := 3) (by omega) hab hbn h (by omega)

lemma c3_suranyi_exists_prime_fourth_dvd {a b n : ℕ}
    (ha : 1537 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial) :
    ∃ m ∈ Finset.Ioc b n, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ^ 4 ∣ m :=
  c3_suranyi_exists_prime_pow_dvd (M := 3) (by omega) hab hbn h (by omega)

lemma c3_suranyi_exists_extreme_abc_triple_split {a b n M : ℕ}
    (ha : 128 ≤ a) (hab : a ≤ b) (hbn : b < n - 1)
    (h : a.factorial * b.factorial = n.factorial)
    (haM : 6 * 128 ^ M < a) :
    ∃ A B C : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ A + B = C ∧ Nat.Coprime A B ∧
      (c3_rad A * c3_rad B * c3_rad C) ^ M < C := by
  obtain ⟨A, B, C, hA, hB, hsum, hcop, hlt⟩ :=
    c3_suranyi_exists_extreme_abc_triple ha hab hbn h haM
  rw [c3_rad_triple_of_coprime hA hB hsum hcop] at hlt
  exact ⟨A, B, C, hA, hB, hsum, hcop, hlt⟩

lemma c3_suranyi_finite_of_poly_abc {M : ℕ}
    (hABC : ∀ A B C : ℕ, 1 ≤ A → 1 ≤ B → A + B = C → Nat.Coprime A B →
      C ≤ (c3_rad (A * B * C)) ^ M) :
    ({(n, a, b) : ℕ × ℕ × ℕ |
      n.factorial = a.factorial * b.factorial ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}).Finite := by
  refine c3_suranyi_finite_of_effective_abc (K := 1) (M := M) le_rfl ?_
  intro A B C hA hB hsum hcop
  rw [one_mul]
  exact hABC A B C hA hB hsum hcop

lemma c4_toy_block3_padicVal_two (a : ℕ) :
    ∃ j₀ ∈ Finset.Ioc a (a + 3),
      padicValNat 2 (∏ j ∈ Finset.Ioc a (a + 3), j) ≤ padicValNat 2 j₀ + 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprod : ∏ j ∈ Finset.Ioc a (a + 3), j = (a + 1) * (a + 2) * (a + 3) := by
    rw [show a + 3 = (a + 2) + 1 by omega, Finset.prod_Ioc_succ_top (by omega)]
    rw [show a + 2 = (a + 1) + 1 by omega, Finset.prod_Ioc_succ_top (by omega)]
    rw [Finset.prod_Ioc_succ_top (by omega), Finset.Ioc_self, Finset.prod_empty, one_mul]
  rw [hprod]
  have hval : padicValNat 2 ((a + 1) * (a + 2) * (a + 3)) =
      padicValNat 2 (a + 1) + padicValNat 2 (a + 2) + padicValNat 2 (a + 3) := by
    rw [padicValNat.mul (by positivity) (by positivity),
      padicValNat.mul (by positivity) (by positivity)]
  rw [hval]
  have h_le_one : ∀ m : ℕ, m ≠ 0 → ¬ 4 ∣ m → padicValNat 2 m ≤ 1 := by
    intro m hm h4
    by_contra hlt
    push_neg at hlt
    have hdvd : 2 ^ 2 ∣ m :=
      (padicValNat_dvd_iff_le hm).2 (by omega)
    exact h4 (by simpa using hdvd)
  have hmod : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · refine ⟨a + 2, Finset.mem_Ioc.2 (by omega), ?_⟩
    have h1z : padicValNat 2 (a + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have h3z : padicValNat 2 (a + 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    omega
  · refine ⟨a + 3, Finset.mem_Ioc.2 (by omega), ?_⟩
    have h2z : padicValNat 2 (a + 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have h1l : padicValNat 2 (a + 1) ≤ 1 := h_le_one (a + 1) (by omega) (by omega)
    omega
  · refine ⟨a + 2, Finset.mem_Ioc.2 (by omega), ?_⟩
    have h1z : padicValNat 2 (a + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have h3z : padicValNat 2 (a + 3) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    omega
  · refine ⟨a + 1, Finset.mem_Ioc.2 (by omega), ?_⟩
    have h2z : padicValNat 2 (a + 2) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have h3l : padicValNat 2 (a + 3) ≤ 1 := h_le_one (a + 3) (by omega) (by omega)
    omega

lemma c4_four_mul_log_sq_le {b : ℕ} (hb : 512 ≤ b) :
    4 * (Nat.log 2 b + 1) ^ 2 ≤ b := by
  have hpow : ∀ m : ℕ, 10 ≤ m → 4 * m ^ 2 ≤ 2 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [Nat.add_sub_cancel]
      have h1 : 4 * (m + 1) ^ 2 ≤ 2 * (4 * m ^ 2) := by nlinarith
      have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm1]
        rw [pow_succ']
      omega
  have hlog9 : 9 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by omega) (by omega)
  have h1 := hpow (Nat.log 2 b + 1) (by omega)
  have h2 : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 (by omega)
  simpa using le_trans h1 h2

lemma c4_exists_dominant_padicVal_Ioc {p a k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    ∃ j₀ ∈ Finset.Ioc a (a + k),
      padicValNat p (∏ j ∈ Finset.Ioc a (a + k), j) ≤
        padicValNat p j₀ + padicValNat p (k - 1).factorial := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hvp_prod : ∀ (s : Finset ℕ), (∀ x ∈ s, x ≠ 0) →
      padicValNat p (∏ x ∈ s, x) = ∑ x ∈ s, padicValNat p x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons x s hx ih =>
      intro hne
      rw [Finset.prod_cons, Finset.sum_cons]
      have hx0 : x ≠ 0 := hne x (Finset.mem_cons_self x s)
      have hs0 : (∏ y ∈ s, y) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun y hy => hne y (Finset.mem_cons_of_mem hy)
      rw [padicValNat.mul hx0 hs0, ih (fun y hy => hne y (Finset.mem_cons_of_mem hy))]
  have hne : (Finset.Ioc a (a + k)).Nonempty := ⟨a + 1, Finset.mem_Ioc.2 (by omega)⟩
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.Ioc a (a + k)) (padicValNat p) hne
  have hj₀_bounds : a < j₀ ∧ j₀ ≤ a + k := Finset.mem_Ioc.1 hj₀
  refine ⟨j₀, hj₀, ?_⟩
  rw [← Finset.mul_prod_erase _ _ hj₀]
  have hprod_ne : (∏ j ∈ (Finset.Ioc a (a + k)).erase j₀, j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have := (Finset.mem_Ioc.1 (Finset.mem_of_mem_erase hj)).1
    omega
  rw [padicValNat.mul (by omega) hprod_ne]
  refine Nat.add_le_add_left ?_ _
  rw [hvp_prod _ (fun j hj => by
    have := (Finset.mem_Ioc.1 (Finset.mem_of_mem_erase hj)).1
    omega)]
  have hsplit : (Finset.Ioc a (a + k)).erase j₀ =
      Finset.Ioc a (j₀ - 1) ∪ Finset.Ioc j₀ (a + k) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ioc a (j₀ - 1)) (Finset.Ioc j₀ (a + k)) := by
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    have := Finset.mem_Ioc.1 hx1
    have := Finset.mem_Ioc.1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hle_left : ∑ j ∈ Finset.Ioc a (j₀ - 1), padicValNat p j ≤
      ∑ j ∈ Finset.Ioc a (j₀ - 1), padicValNat p (j₀ - j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_b := Finset.mem_Ioc.1 hj
    have hjm : padicValNat p j ≤ padicValNat p j₀ :=
      hmax j (Finset.mem_Ioc.2 (by omega))
    have hd1 : p ^ padicValNat p j ∣ j := pow_padicValNat_dvd
    have hd2 : p ^ padicValNat p j ∣ j₀ :=
      (padicValNat_dvd_iff_le (by omega)).2 hjm
    exact (padicValNat_dvd_iff_le (by omega)).1 (Nat.dvd_sub hd2 hd1)
  have hle_right : ∑ j ∈ Finset.Ioc j₀ (a + k), padicValNat p j ≤
      ∑ j ∈ Finset.Ioc j₀ (a + k), padicValNat p (j - j₀) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_b := Finset.mem_Ioc.1 hj
    have hjm : padicValNat p j ≤ padicValNat p j₀ :=
      hmax j (Finset.mem_Ioc.2 (by omega))
    have hd1 : p ^ padicValNat p j ∣ j := pow_padicValNat_dvd
    have hd2 : p ^ padicValNat p j ∣ j₀ :=
      (padicValNat_dvd_iff_le (by omega)).2 hjm
    exact (padicValNat_dvd_iff_le (by omega)).1 (Nat.dvd_sub hd1 hd2)
  have hsum_left : ∑ j ∈ Finset.Ioc a (j₀ - 1), padicValNat p (j₀ - j) =
      ∑ d ∈ Finset.Ioc 0 (j₀ - a - 1), padicValNat p d := by
    refine Finset.sum_nbij (fun j => j₀ - j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj; have := Finset.mem_Ioc.1 hj; exact Finset.mem_Ioc.2 (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have := Finset.mem_Ioc.1 hj₁; have := Finset.mem_Ioc.1 hj₂; omega
    · intro d hd; have := Finset.mem_Ioc.1 hd
      exact ⟨j₀ - d, Finset.mem_Ioc.2 (by omega), by dsimp only; omega⟩
  have hsum_right : ∑ j ∈ Finset.Ioc j₀ (a + k), padicValNat p (j - j₀) =
      ∑ d ∈ Finset.Ioc 0 (a + k - j₀), padicValNat p d := by
    refine Finset.sum_nbij (fun j => j - j₀) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj; have := Finset.mem_Ioc.1 hj; exact Finset.mem_Ioc.2 (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have := Finset.mem_Ioc.1 hj₁; have := Finset.mem_Ioc.1 hj₂; omega
    · intro d hd; have := Finset.mem_Ioc.1 hd
      exact ⟨j₀ + d, Finset.mem_Ioc.2 (by omega), by dsimp only; omega⟩
  have hsum_fac : ∀ m : ℕ, ∑ d ∈ Finset.Ioc 0 m, padicValNat p d = padicValNat p m.factorial := by
    intro m
    have hprod_fac : ∏ d ∈ Finset.Ioc 0 m, d = m.factorial := by
      have := c3_prod_Ioc_mul_factorial (Nat.zero_le m)
      simpa using this
    rw [← hprod_fac, hvp_prod _ (fun d hd => by have := (Finset.mem_Ioc.1 hd).1; omega)]
  calc
    ∑ j ∈ Finset.Ioc a (j₀ - 1), padicValNat p j +
        ∑ j ∈ Finset.Ioc j₀ (a + k), padicValNat p j
      ≤ ∑ j ∈ Finset.Ioc a (j₀ - 1), padicValNat p (j₀ - j) +
        ∑ j ∈ Finset.Ioc j₀ (a + k), padicValNat p (j - j₀) :=
        Nat.add_le_add hle_left hle_right
    _ = padicValNat p (j₀ - a - 1).factorial + padicValNat p (a + k - j₀).factorial := by
        rw [hsum_left, hsum_right, hsum_fac, hsum_fac]
    _ = padicValNat p ((j₀ - a - 1).factorial * (a + k - j₀).factorial) := by
        rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    _ ≤ padicValNat p (k - 1).factorial := by
        have hsum_eq : (j₀ - a - 1) + (a + k - j₀) = k - 1 := by omega
        have hdvd : (j₀ - a - 1).factorial * (a + k - j₀).factorial ∣ (k - 1).factorial := by
          rw [← hsum_eq]
          exact Nat.factorial_mul_factorial_dvd_factorial_add _ _
        exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1
          (dvd_trans pow_padicValNat_dvd hdvd)

lemma c4_two_pow_mul_factorial_le_pow {b : ℕ} (hb : 6 ≤ b) :
    2 ^ b * b.factorial ≤ b ^ b := by
  have hstep : ∀ x m : ℕ, x ^ (m + 1) + (m + 1) * x ^ m ≤ (x + 1) ^ (m + 1) := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        x ^ (m + 2) + (m + 2) * x ^ (m + 1)
          ≤ (x ^ (m + 1) + (m + 1) * x ^ m) * (x + 1) := by
            have : (x ^ (m + 1) + (m + 1) * x ^ m) * (x + 1) =
                x ^ (m + 2) + (m + 2) * x ^ (m + 1) + (m + 1) * x ^ m := by ring
            omega
        _ ≤ (x + 1) ^ (m + 1) * (x + 1) := Nat.mul_le_mul_right (x + 1) ih
        _ = (x + 1) ^ (m + 2) := by ring
  have htwo : ∀ x : ℕ, 1 ≤ x → 2 * x ^ x ≤ (x + 1) ^ x := by
    intro x hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    have h1 := hstep (m + 1) m
    have h2 : (m + 1) * (m + 1) ^ m = (m + 1) ^ (m + 1) := by ring
    change 2 * (m + 1) ^ (m + 1) ≤ (m + 1 + 1) ^ (m + 1)
    linarith
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    calc
      2 ^ (b + 1) * (b + 1).factorial
        = (b + 1) * (2 * (2 ^ b * b.factorial)) := by
          rw [Nat.factorial_succ, pow_succ]
          ring
      _ ≤ (b + 1) * (2 * b ^ b) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 ih)
      _ ≤ (b + 1) * (b + 1) ^ b :=
          Nat.mul_le_mul_left _ (htwo b (by omega))
      _ = (b + 1) ^ (b + 1) := by ring

lemma c4_padicVal_two_factorial_rec (m : ℕ) :
    padicValNat 2 m.factorial = m / 2 + padicValNat 2 (m / 2).factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero m), ih]
    by_cases hodd : (m + 1) % 2 = 1
    · have hz : padicValNat 2 (m + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      have hdiv : (m + 1) / 2 = m / 2 := by omega
      rw [hz, hdiv, zero_add]
    · set q := m / 2
      have hq : m + 1 = 2 * (q + 1) := by omega
      have hdiv1 : (m + 1) / 2 = q + 1 := by omega
      rw [hdiv1, Nat.factorial_succ,
        padicValNat.mul (by omega) (Nat.factorial_ne_zero q),
        hq, padicValNat.mul (by omega) (by omega), padicValNat.self (by omega)]
      omega

lemma c4_padicVal_two_factorial_lt {m : ℕ} (hm : 1 ≤ m) :
    padicValNat 2 m.factorial < m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [c4_padicVal_two_factorial_rec]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have hlt := ih (m / 2) (by omega) (by omega)
      omega

lemma c4_le_padicVal_two_factorial_add_log {m : ℕ} (hm : 1 ≤ m) :
    m ≤ padicValNat 2 m.factorial + Nat.log 2 m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [c4_padicVal_two_factorial_rec]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have hih := ih (m / 2) (by omega) (by omega)
      have hlog : Nat.log 2 m = Nat.log 2 (m / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by omega) (by omega)
      omega

lemma c4_suranyi_gap_lt_three_log {n a b : ℕ}
    (hb : 512 ≤ b) (hba : b ≤ a) (han : a + 1 < n)
    (h : n.factorial = a.factorial * b.factorial) :
    n - a < 3 * (Nat.log 2 b + 1) := by
  set k := n - a
  set L := Nat.log 2 b + 1
  have hk2 : 2 ≤ k := by omega
  have hak : a + k = n := by omega
  have hprod : ∏ j ∈ Finset.Ioc a (a + k), j = b.factorial := by
    rw [hak]
    exact c3_prod_Ioc_eq_factorial (by omega) (by rw [mul_comm, ← h])
  have hpow_le_prod : (a + 1) ^ k ≤ b.factorial := by
    rw [← hprod]
    calc
      (a + 1) ^ k = ∏ _j ∈ Finset.Ioc a (a + k), (a + 1) := by
        rw [Finset.prod_const, Nat.card_Ioc, Nat.add_sub_cancel_left]
      _ ≤ ∏ j ∈ Finset.Ioc a (a + k), j :=
        Finset.prod_le_prod fun j hj => by
          have := (Finset.mem_Ioc.1 hj).1
          omega
  have h2b_fac : 2 ^ b * b.factorial ≤ b ^ b := c4_two_pow_mul_factorial_le_pow (by omega)
  have h2b_a1 : 2 ^ b * (a + 1) ^ k ≤ b ^ b :=
    le_trans (Nat.mul_le_mul_left _ hpow_le_prod) h2b_fac
  have hbk_lt_a1k : b ^ k < (a + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
  have h2b_bk : 2 ^ b * b ^ k < b ^ b :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hbk_lt_a1k (by positivity)) h2b_a1
  have hkb : k < b := by
    by_contra hge
    have hle : b ^ b ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hle2 : b ^ k ≤ 2 ^ b * b ^ k := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hb_lt_2L : b < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) b
  obtain ⟨j₀, hj₀, hdom⟩ := c4_exists_dominant_padicVal_Ioc Nat.prime_two (by omega : 1 ≤ k)
  rw [hprod] at hdom
  have hj₀_b := Finset.mem_Ioc.1 hj₀
  have hv2_b : b ≤ padicValNat 2 b.factorial + L := c4_le_padicVal_two_factorial_add_log (by omega)
  have hv2_k : padicValNat 2 (k - 1).factorial < k - 1 :=
    c4_padicVal_two_factorial_lt (by omega)
  have hbe : b - k + 2 ≤ padicValNat 2 j₀ + L := by omega
  have hj₀_lt : j₀ < 2 * (a + 1) := by omega
  have hpow_j₀ : 2 ^ padicValNat 2 j₀ ≤ j₀ :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hpow_step : 2 ^ (b - k + 1) < 2 ^ L * (a + 1) := by
    have h1 : 2 ^ (b - k + 2) ≤ 2 ^ (padicValNat 2 j₀ + L) :=
      Nat.pow_le_pow_right (by omega) hbe
    have h2 : 2 ^ (padicValNat 2 j₀ + L) < 2 ^ L * (2 * (a + 1)) := by
      rw [pow_add, mul_comm (2 ^ padicValNat 2 j₀) (2 ^ L)]
      exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hpow_j₀ hj₀_lt) (by positivity)
    have h3 : 2 ^ (b - k + 2) = 2 * 2 ^ (b - k + 1) := by rw [pow_succ']
    have h4 : 2 ^ L * (2 * (a + 1)) = 2 * (2 ^ L * (a + 1)) := by ring
    omega
  have hpow_k : 2 ^ (k * (b - k + 1)) < 2 ^ (L * k) * (a + 1) ^ k := by
    calc
      2 ^ (k * (b - k + 1)) = (2 ^ (b - k + 1)) ^ k := by rw [mul_comm, pow_mul]
      _ < (2 ^ L * (a + 1)) ^ k := Nat.pow_lt_pow_left hpow_step (by omega)
      _ = 2 ^ (L * k) * (a + 1) ^ k := by rw [mul_pow, ← pow_mul]
  have hpow_all : 2 ^ (k * (b - k + 1) + b) < 2 ^ (L * (b + k)) := by
    calc
      2 ^ (k * (b - k + 1) + b)
        = 2 ^ b * 2 ^ (k * (b - k + 1)) := by rw [pow_add, mul_comm]
      _ < 2 ^ b * (2 ^ (L * k) * (a + 1) ^ k) :=
        Nat.mul_lt_mul_of_pos_left hpow_k (by positivity)
      _ = 2 ^ (L * k) * (2 ^ b * (a + 1) ^ k) := by ring
      _ ≤ 2 ^ (L * k) * b ^ b := Nat.mul_le_mul_left _ h2b_a1
      _ ≤ 2 ^ (L * k) * (2 ^ L) ^ b :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hb_lt_2L) b)
      _ = 2 ^ (L * (b + k)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hexp : k * (b - k + 1) + b < L * (b + k) :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hpow_all
  have h1 : k * (b - k) < L * (b + k) := by
    have : k * (b - k) ≤ k * (b - k + 1) := Nat.mul_le_mul_left k (by omega)
    omega
  by_cases h2k : 2 * k ≤ b
  · have h5 : k * b < (3 * L) * b := by
      calc
        k * b ≤ k * (2 * (b - k)) := Nat.mul_le_mul_left k (by omega)
        _ = 2 * (k * (b - k)) := by ring
        _ < 2 * (L * (b + k)) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = L * (2 * (b + k)) := by ring
        _ ≤ L * (3 * b) := Nat.mul_le_mul_left L (by omega)
        _ = (3 * L) * b := by ring
    exact Nat.lt_of_mul_lt_mul_right h5
  · have h2b_lt : 2 ^ b < b ^ (b - k) := by
      have hsplit : b ^ b = b ^ k * b ^ (b - k) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkb)]
      rw [hsplit] at h2b_bk
      exact Nat.lt_of_mul_lt_mul_right (by simpa [mul_comm] using h2b_bk)
    have h2b_lt2 : 2 ^ b < 2 ^ (L * (b - k)) := by
      calc
        2 ^ b < b ^ (b - k) := h2b_lt
        _ ≤ (2 ^ L) ^ (b - k) := Nat.pow_le_pow_left (le_of_lt hb_lt_2L) _
        _ = 2 ^ (L * (b - k)) := by rw [← pow_mul]
    have hb_lt_Ld : b < L * (b - k) :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 h2b_lt2
    have h4L2 : 4 * L ^ 2 ≤ b := c4_four_mul_log_sq_le hb
    have hkb_lt : k * b < (2 * L ^ 2) * b := by
      calc
        k * b < k * (L * (b - k)) := Nat.mul_lt_mul_of_pos_left hb_lt_Ld (by omega)
        _ = L * (k * (b - k)) := by ring
        _ < L * (L * (b + k)) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ ≤ L * (L * (2 * b)) := Nat.mul_le_mul_left L (Nat.mul_le_mul_left L (by omega))
        _ = (2 * L ^ 2) * b := by ring
    have hk_lt : k < 2 * L ^ 2 := Nat.lt_of_mul_lt_mul_right hkb_lt
    omega

lemma c4_target_of_log_gap_obstruction
    (h_open : ∃ B : ℕ, ∀ b a k : ℕ, B ≤ b → b ≤ a → 2 ≤ k →
      k < 3 * (Nat.log 2 b + 1) →
      (∀ p : ℕ, Nat.Prime p → k ≤ p → p ≤ b →
        ∃ j ∈ Finset.Ioc a (a + k), p ^ (padicValNat p b.factorial) ∣ j) →
      (∀ p : ℕ, Nat.Prime p → a < p → a + k < p) →
      ∏ j ∈ Finset.Ioc a (a + k), j ≠ b.factorial) :
    ({(n, a, b) : ℕ × ℕ × ℕ |
      n.factorial = a.factorial * b.factorial ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}).Finite := by
  obtain ⟨B, hB⟩ := h_open
  set B₀ := max 512 B
  have hb_lt : ∀ n a b : ℕ,
      n.factorial = a.factorial * b.factorial →
      1 < n → 1 < a → 1 < b → b ≤ a → a + 1 ≠ n → b < B₀ := by
    intro n a b heq hn ha hb hba hne
    by_contra hge
    have hb512 : 512 ≤ b := by omega
    have hbB : B ≤ b := by omega
    have han_le : a < n := by
      by_contra hle
      have hfac : n.factorial ≤ a.factorial := Nat.factorial_le (by omega)
      have hb2 : 2 ≤ b.factorial := by
        have := Nat.factorial_le (by omega : 2 ≤ b)
        simpa using this
      nlinarith [Nat.factorial_pos a]
    have han : a + 1 < n := by omega
    set k := n - a
    have hk2 : 2 ≤ k := by omega
    have hak : a + k = n := by omega
    have hgap : k < 3 * (Nat.log 2 b + 1) :=
      c4_suranyi_gap_lt_three_log hb512 hba han heq
    have hprod : ∏ j ∈ Finset.Ioc a (a + k), j = b.factorial := by
      rw [hak]
      exact c3_prod_Ioc_eq_factorial (by omega) (by rw [mul_comm, ← heq])
    have hdom_all : ∀ p : ℕ, Nat.Prime p → k ≤ p → p ≤ b →
        ∃ j ∈ Finset.Ioc a (a + k), p ^ (padicValNat p b.factorial) ∣ j := by
      intro p hp hkp _
      have : Fact (Nat.Prime p) := ⟨hp⟩
      obtain ⟨j₀, hj₀, hdom⟩ := c4_exists_dominant_padicVal_Ioc hp (by omega : 1 ≤ k)
      rw [hprod] at hdom
      have hnotdvd : ¬ p ∣ (k - 1).factorial := by
        intro hdvd
        have := hp.dvd_factorial.1 hdvd
        omega
      have hz : padicValNat p (k - 1).factorial = 0 := padicValNat.eq_zero_of_not_dvd hnotdvd
      rw [hz, add_zero] at hdom
      have hj₀_pos : j₀ ≠ 0 := by
        have := (Finset.mem_Ioc.1 hj₀).1
        omega
      exact ⟨j₀, hj₀, (padicValNat_dvd_iff_le hj₀_pos).2 hdom⟩
    have hnoprime : ∀ p : ℕ, Nat.Prime p → a < p → a + k < p := by
      intro p hp hap
      by_contra hle
      have hp_mem : p ∈ Finset.Ioc a (a + k) := Finset.mem_Ioc.2 (by omega)
      have hp_dvd : p ∣ b.factorial := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem _ hp_mem
      have := hp.dvd_factorial.1 hp_dvd
      omega
    exact hB b a k hbB hba hk2 hgap hdom_all hnoprime hprod
  let S : Set (ℕ × ℕ × ℕ) :=
    (Set.Iio (B₀.factorial + B₀)) ×ˢ ((Set.Iio B₀.factorial) ×ˢ (Set.Iio B₀))
  have hS_fin : S.Finite :=
    (Set.finite_Iio _).prod ((Set.finite_Iio _).prod (Set.finite_Iio _))
  refine hS_fin.subset ?_
  rintro ⟨n, a, b⟩ ⟨heq, hn, ha, hb, hba, hne⟩
  have hb_bound : b < B₀ := hb_lt n a b heq hn ha hb hba hne
  have han : a < n := by
    by_contra hle
    have hfac : n.factorial ≤ a.factorial := Nat.factorial_le (by omega)
    have hb2 : 2 ≤ b.factorial := by
      have := Nat.factorial_le (by omega : 2 ≤ b)
      simpa using this
    nlinarith [Nat.factorial_pos a]
  have hprod : ∏ j ∈ Finset.Ioc a n, j = b.factorial :=
    c3_prod_Ioc_eq_factorial (by omega) (by rw [mul_comm, ← heq])
  have ha_lt_bfac : a < b.factorial := by
    have ha1_dvd : a + 1 ∣ b.factorial := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_Ioc.2 (by omega))
    have ha1_le : a + 1 ≤ b.factorial := Nat.le_of_dvd (Nat.factorial_pos b) ha1_dvd
    omega
  have hbfac_le : b.factorial ≤ B₀.factorial := Nat.factorial_le (le_of_lt hb_bound)
  have hn_lt : n < B₀.factorial + B₀ := by
    have hna : n - a ≤ b := by
      have hbfac_le_b : b.factorial ≤ b ^ b := by
        have hle_prod : ∏ j ∈ Finset.Ioc 0 b, j ≤ ∏ _j ∈ Finset.Ioc 0 b, b :=
          Finset.prod_le_prod fun j hj => (Finset.mem_Ioc.1 hj).2
        have hfac0 : ∏ j ∈ Finset.Ioc 0 b, j = b.factorial := by
          have := c3_prod_Ioc_mul_factorial (Nat.zero_le b)
          simpa using this
        rw [hfac0, Finset.prod_const, Nat.card_Ioc, Nat.sub_zero] at hle_prod
        exact hle_prod
      by_contra hgt
      have hle : (a + 1) ^ (n - a) ≤ b.factorial := by
        rw [← hprod]
        calc
          (a + 1) ^ (n - a) = ∏ _j ∈ Finset.Ioc a n, (a + 1) := by
            rw [Finset.prod_const, Nat.card_Ioc]
          _ ≤ ∏ j ∈ Finset.Ioc a n, j :=
            Finset.prod_le_prod fun j hj => by
              have := (Finset.mem_Ioc.1 hj).1
              omega
      have hlt : b ^ b < (a + 1) ^ (n - a) := by
        calc
          b ^ b ≤ b ^ (n - a) := Nat.pow_le_pow_right (by omega) (by omega)
          _ < (a + 1) ^ (n - a) := Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    omega
  exact ⟨hn_lt, lt_of_lt_of_le ha_lt_bfac hbfac_le, hb_bound⟩

lemma c5_diag_zmod (p : ℕ) [Fact p.Prime] : (3 : ZMod p) + (-3 : ZMod p) = 0 := by
  exact add_neg_cancel (3 : ZMod p)

lemma c5_no_gap_four_at_non_wilson_prime {a p : ℕ}
    (hp : Nat.Prime p) (hnw : ¬ p ^ 2 ∣ (p - 1).factorial + 1) :
    (a + 1) * (a + 2) * (a + 3) * (a + 4) ≠ (p - 1).factorial := by
  intro heq
  have hnat : (a ^ 2 + 5 * a + 5) ^ 2 = (p - 1).factorial + 1 := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ZMod.wilsons_lemma p]
    exact neg_add_cancel 1
  rw [← hnat] at hp_dvd
  have hp_dvd_m : p ∣ a ^ 2 + 5 * a + 5 := hp.dvd_of_dvd_pow hp_dvd
  have hp2_dvd : p ^ 2 ∣ (a ^ 2 + 5 * a + 5) ^ 2 := pow_dvd_pow_of_dvd hp_dvd_m 2
  rw [hnat] at hp2_dvd
  exact hnw hp2_dvd

lemma c5_no_suranyi_gap_four_at_non_wilson_prime {a p : ℕ}
    (hp : Nat.Prime p) (hnw : ¬ p ^ 2 ∣ (p - 1).factorial + 1) :
    (a + 4).factorial ≠ a.factorial * (p - 1).factorial := by
  intro h
  have hprod : ∏ j ∈ Finset.Ioc a (a + 4), j = (p - 1).factorial :=
    c3_prod_Ioc_eq_factorial (by omega) (by rw [mul_comm, ← h])
  have hIoc : Finset.Ioc a (a + 4) =
      insert (a + 1) (insert (a + 2) (insert (a + 3) {a + 4})) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIoc,
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.prod_singleton] at hprod
  apply c5_no_gap_four_at_non_wilson_prime hp hnw
  nlinarith

lemma c5_toy_pow_le_factorial_sq (b : ℕ) : b ^ b ≤ b.factorial ^ 2 := by
  have hfac : ∀ m : ℕ, m.factorial = ∏ j ∈ Finset.Icc 1 m, j := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, ih]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by simp)]
  have hrefl : ∏ j ∈ Finset.Icc 1 b, j = ∏ j ∈ Finset.Icc 1 b, (b + 1 - j) := by
    refine Finset.prod_bij (fun j _ => b + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨b + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
  calc b ^ b = ∏ _j ∈ Finset.Icc 1 b, b := by
        rw [Finset.prod_const, Nat.card_Icc]
        simp
    _ ≤ ∏ j ∈ Finset.Icc 1 b, (j * (b + 1 - j)) := by
        refine Finset.prod_le_prod fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rcases Nat.exists_eq_add_of_le hj.1 with ⟨u, rfl⟩
        rcases Nat.exists_eq_add_of_le (show 1 ≤ b + 1 - (1 + u) by omega) with ⟨v, hv⟩
        rw [hv]
        have hb : b = 1 + u + v := by omega
        nlinarith
    _ = (∏ j ∈ Finset.Icc 1 b, j) * (∏ j ∈ Finset.Icc 1 b, (b + 1 - j)) :=
        Finset.prod_mul_distrib
    _ = b.factorial ^ 2 := by
        rw [← hrefl, ← hfac b, sq]

lemma c5_suranyi_b_lt_seven_log_n {n a b : ℕ}
    (hb : 512 ≤ b) (hba : b ≤ a) (han : a + 1 < n)
    (h : n.factorial = a.factorial * b.factorial) :
    b < 7 * (Nat.log 2 n + 1) := by
  set k := n - a
  set Lb := Nat.log 2 b
  set Ln := Nat.log 2 n
  have hk2 : 2 ≤ k := by omega
  have hprod : ∏ j ∈ Finset.Ioc a n, j = b.factorial :=
    c3_prod_Ioc_eq_factorial (by omega) (by rw [mul_comm, ← h])
  have hbfac_le : b.factorial ≤ n ^ k := by
    calc b.factorial = ∏ j ∈ Finset.Ioc a n, j := hprod.symm
      _ ≤ ∏ _j ∈ Finset.Ioc a n, n :=
          Finset.prod_le_prod fun j hj => (Finset.mem_Ioc.mp hj).2
      _ = n ^ k := by
          rw [Finset.prod_const, Nat.card_Ioc]
  have hLb9 : 9 ≤ Lb :=
    Nat.le_log_of_pow_le (by norm_num) (show 2 ^ 9 ≤ b by omega)
  have hgap : k < 3 * (Lb + 1) :=
    c4_suranyi_gap_lt_three_log hb hba han h
  have hpow_lt : 2 ^ (b * Lb) < 2 ^ (2 * k * (Ln + 1)) := by
    calc 2 ^ (b * Lb) = (2 ^ Lb) ^ b := by rw [mul_comm, pow_mul]
      _ ≤ b ^ b := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) b
      _ ≤ b.factorial ^ 2 := c5_toy_pow_le_factorial_sq b
      _ ≤ (n ^ k) ^ 2 := Nat.pow_le_pow_left hbfac_le 2
      _ = n ^ (2 * k) := by rw [← pow_mul, mul_comm]
      _ < (2 ^ (Ln + 1)) ^ (2 * k) :=
          Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by norm_num) n) (by omega)
      _ = 2 ^ (2 * k * (Ln + 1)) := by rw [← pow_mul, mul_comm]
  have hmul_lt : b * Lb < 2 * k * (Ln + 1) :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
  have h2k_lt : 2 * k < 7 * Lb := by omega
  have hbound : 2 * k * (Ln + 1) ≤ 7 * (Ln + 1) * Lb := by nlinarith
  have hlt : b * Lb < 7 * (Ln + 1) * Lb := lt_of_lt_of_le hmul_lt hbound
  exact Nat.lt_of_mul_lt_mul_right hlt

lemma c5_suranyi_consec_prime_lt_seven_log {n a b p : ℕ}
    (hb : 512 ≤ b) (hba : b ≤ a) (han : a + 1 < n)
    (h : n.factorial = a.factorial * b.factorial)
    (hp : Nat.Prime p) (hdvd : p ∣ n * (n - 1)) :
    p < 7 * (Nat.log 2 n + 1) := by
  have hprod : ∏ j ∈ Finset.Ioc a n, j = b.factorial :=
    c3_prod_Ioc_eq_factorial (by omega) (by rw [mul_comm, ← h])
  have hp_dvd_fac : p ∣ b.factorial := by
    rw [← hprod]
    rcases hp.dvd_mul.mp hdvd with hpn | hpn1
    · exact dvd_trans hpn (Finset.dvd_prod_of_mem _ (Finset.mem_Ioc.mpr (by omega)))
    · exact dvd_trans hpn1 (Finset.dvd_prod_of_mem _ (Finset.mem_Ioc.mpr (by omega)))
  have hpb : p ≤ b := hp.dvd_factorial.mp hp_dvd_fac
  exact lt_of_le_of_lt hpb (c5_suranyi_b_lt_seven_log_n hb hba han h)

lemma c5_no_gap_two_at_prime_pred_aux {a p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 2) (hp5 : 5 ≤ p) :
    (a + 1) * (a + 2) ≠ (p - 1).factorial := by
  intro heq
  have hp : Nat.Prime p := Fact.out
  have hnat : (2 * a + 3) ^ 2 = 4 * (p - 1).factorial + 1 := by nlinarith
  set x : ZMod p := ((2 * a + 3 : ℕ) : ZMod p)
  have hx2 : x ^ 2 + 3 = 0 := by
    have hcast : (((2 * a + 3) ^ 2 + 3 : ℕ) : ZMod p) =
        ((4 * (p - 1).factorial + 4 : ℕ) : ZMod p) := by
      congr 1
      omega
    have hlhs : (((2 * a + 3) ^ 2 + 3 : ℕ) : ZMod p) = x ^ 2 + 3 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have hrhs : ((4 * (p - 1).factorial + 4 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.wilsons_lemma p]
      simp
    rw [← hlhs, hcast, hrhs]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
    omega
  set u : ZMod p := (x - 1) * (2 : ZMod p)⁻¹
  have h2u : 2 * u + 1 = x := by
    have : 2 * u = x - 1 := by
      dsimp [u]
      rw [mul_left_comm, mul_inv_cancel₀ h2ne, mul_one]
    rw [this, sub_add_cancel]
  have hquad : u ^ 2 + u + 1 = 0 := by
    have h4 : (2 : ZMod p) * 2 * (u ^ 2 + u + 1) = 0 := by
      calc (2 : ZMod p) * 2 * (u ^ 2 + u + 1) = (2 * u + 1) ^ 2 + 3 := by ring
        _ = x ^ 2 + 3 := by rw [h2u]
        _ = 0 := hx2
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero h2ne h2ne)
  have hu3 : u ^ 3 = 1 := by
    have : u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) := by ring
    rw [hquad, mul_zero] at this
    exact sub_eq_zero.mp this
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hu3
    norm_num at hu3
  have hu1 : u ≠ 1 := by
    intro h1
    rw [h1] at hquad
    have h3 : (3 : ZMod p) = 0 := by
      calc (3 : ZMod p) = 1 ^ 2 + 1 + 1 := by norm_num
        _ = 0 := hquad
    exact h3ne h3
  set u' : (ZMod p)ˣ := Units.mk0 u hu0
  have hu'3 : u' ^ 3 = 1 := by
    ext
    simp [u', hu3]
  have hu'1 : u' ≠ 1 := by
    intro h1
    apply hu1
    have := congrArg Units.val h1
    simpa [u'] using this
  have hord_dvd3 : orderOf u' ∣ 3 := orderOf_dvd_of_pow_eq_one hu'3
  have hord_eq3 : orderOf u' = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd3 with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hu'1
    · exact h3
  have h3_dvd_card : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [← hord_eq3]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient p, Nat.totient_prime hp] at h3_dvd_card
  omega

lemma c5_no_gap_two_at_prime_pred {a p : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 3 = 2) (hp5 : 5 ≤ p) :
    (a + 1) * (a + 2) ≠ (p - 1).factorial := by
  have : Fact p.Prime := ⟨hp⟩
  exact c5_no_gap_two_at_prime_pred_aux hp3 hp5

lemma c5_no_suranyi_gap_two_at_prime_pred {a p : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 3 = 2) (hp5 : 5 ≤ p) :
    (a + 2).factorial ≠ a.factorial * (p - 1).factorial := by
  intro h
  have hprod : ∏ j ∈ Finset.Ioc a (a + 2), j = (p - 1).factorial :=
    c3_prod_Ioc_eq_factorial (by omega) (by rw [mul_comm, ← h])
  have hIoc : Finset.Ioc a (a + 2) = {a + 1, a + 2} := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIoc, Finset.prod_pair (by omega)] at hprod
  exact c5_no_gap_two_at_prime_pred hp hp3 hp5 hprod

lemma c5_target_of_consec_prime_factor_gt_seven_log
    (h_erdos : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ n * (n - 1) ∧ 7 * (Nat.log 2 n + 1) ≤ p) :
    ({(n, a, b) : ℕ × ℕ × ℕ | n.factorial = a.factorial * b.factorial ∧
      1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}).Finite := by
  rcases h_erdos with ⟨N₀, hN₀⟩
  set B₀ := max 512 N₀
  have hsub : {(n, a, b) : ℕ × ℕ × ℕ | n.factorial = a.factorial * b.factorial ∧
      1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n} ⊆
      ((Finset.Iio (B₀.factorial + B₀) ×ˢ Finset.Iio B₀.factorial ×ˢ Finset.Iio B₀ :
        Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
    intro ⟨n, a, b⟩ ⟨hfac, _hn1, _ha1, hb1, hba, hne⟩
    have han_lt : a < n := by
      by_contra hle
      have hna : n ≤ a := not_lt.mp hle
      have h1 : n.factorial ≤ a.factorial := Nat.factorial_le hna
      have h2 : 2 ≤ b.factorial := by
        calc 2 = Nat.factorial 2 := by norm_num
          _ ≤ b.factorial := Nat.factorial_le hb1
      have h3 : 0 < a.factorial := Nat.factorial_pos a
      nlinarith
    have han : a + 1 < n := by omega
    have hb_lt : b < B₀ := by
      by_contra hb_ge
      have hb512 : 512 ≤ b := by omega
      have hn_ge : N₀ ≤ n := by omega
      rcases hN₀ n hn_ge with ⟨p, hp, hdvd, hge⟩
      have hlt := c5_suranyi_consec_prime_lt_seven_log hb512 hba han hfac hp hdvd
      omega
    have hprod : ∏ j ∈ Finset.Ioc a n, j = b.factorial :=
      c3_prod_Ioc_eq_factorial (by omega) (by rw [mul_comm, ← hfac])
    have ha_lt_bfac : a < b.factorial := by
      have ha1_dvd : a + 1 ∣ b.factorial := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_Ioc.mpr (by omega))
      have ha1_le : a + 1 ≤ b.factorial := Nat.le_of_dvd (Nat.factorial_pos b) ha1_dvd
      omega
    have hbfac_le : b.factorial ≤ B₀.factorial := Nat.factorial_le (by omega)
    have ha_lt : a < B₀.factorial := lt_of_lt_of_le ha_lt_bfac hbfac_le
    have hn_le : n ≤ b.factorial := by
      have hn_dvd : n ∣ b.factorial := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_Ioc.mpr (by omega))
      exact Nat.le_of_dvd (Nat.factorial_pos b) hn_dvd
    have hn_lt : n < B₀.factorial + B₀ := by omega
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Iio]
    exact ⟨hn_lt, ha_lt, hb_lt⟩
  exact (Finset.finite_toSet _).subset hsub

lemma c5_suranyi_mem_Ioc_prime_lt_seven_log {n a b m p : ℕ}
    (hb : 512 ≤ b) (hba : b ≤ a) (han : a + 1 < n)
    (h : n.factorial = a.factorial * b.factorial)
    (hm : m ∈ Finset.Ioc a n) (hp : Nat.Prime p) (hdvd : p ∣ m) :
    p < 7 * (Nat.log 2 n + 1) := by
  have hprod : ∏ j ∈ Finset.Ioc a n, j = b.factorial :=
    c3_prod_Ioc_eq_factorial (by omega) (by rw [mul_comm, ← h])
  have hp_dvd_fac : p ∣ b.factorial := by
    rw [← hprod]
    exact dvd_trans hdvd (Finset.dvd_prod_of_mem _ hm)
  have hpb : p ≤ b := hp.dvd_factorial.mp hp_dvd_fac
  exact lt_of_le_of_lt hpb (c5_suranyi_b_lt_seven_log_n hb hba han h)

lemma c5_exists_prime_dvd_mod_three_eq_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, Nat.Prime p ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hprime : Nat.Prime m
    · exact ⟨m, hprime, dvd_refl m, hm⟩
    · have hm1 : m ≠ 1 := by omega
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      rcases hpm with ⟨q, hq⟩
      have hp_mod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hp_mod with hp0 | hp1 | hp2
      · have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hp0
        have h3m : 3 ∣ m := dvd_trans h3p ⟨q, hq⟩
        have hmod0 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
        omega
      · have hq_lt : q < m := by
          have hp2' : 2 ≤ p := hp.two_le
          have hq_pos : 0 < q := by
            by_contra hq0
            have hq_eq : q = 0 := by omega
            rw [hq_eq, mul_zero] at hq
            omega
          nlinarith
        have hq_mod : q % 3 = 2 := by
          have hmul : (p * q) % 3 = ((p % 3) * (q % 3)) % 3 := Nat.mul_mod p q 3
          rw [← hq, hm, hp1, one_mul, Nat.mod_eq_of_lt (Nat.mod_lt q (by norm_num))] at hmul
          omega
        obtain ⟨r, hr, hrq, hr2⟩ := ih q hq_lt hq_mod
        exact ⟨r, hr, dvd_trans hrq ⟨p, by rw [hq, mul_comm]⟩, hr2⟩
      · exact ⟨p, hp, ⟨q, hq⟩, hp2⟩

lemma c5_infinitely_many_gap_two_excluded (N : ℕ) :
    ∃ b : ℕ, N ≤ b ∧ ∀ a : ℕ, (a + 2).factorial ≠ a.factorial * b.factorial := by
  set K := max N 5
  set M := 3 * K.factorial - 1
  have hKfac : 2 ≤ K.factorial := by
    calc 2 = Nat.factorial 2 := by norm_num
      _ ≤ K.factorial := Nat.factorial_le (by omega)
  have hM_mod : M % 3 = 2 := by omega
  obtain ⟨p, hp, hpM, hp3⟩ := c5_exists_prime_dvd_mod_three_eq_two M hM_mod
  have hp_gt : K < p := by
    by_contra hle
    have hp_le : p ≤ K := not_lt.mp hle
    have hp_dvd_fac : p ∣ K.factorial := hp.dvd_factorial.mpr hp_le
    have hp_dvd_3fac : p ∣ 3 * K.factorial := dvd_mul_of_dvd_right hp_dvd_fac 3
    have hM_add : M + 1 = 3 * K.factorial := by omega
    have hp_dvd_M1 : p ∣ M + 1 := by
      rw [hM_add]
      exact hp_dvd_3fac
    have hp_dvd_1 : p ∣ 1 := (Nat.dvd_add_right hpM).mp hp_dvd_M1
    have hle1 : p ≤ 1 := Nat.le_of_dvd (by norm_num) hp_dvd_1
    have hge2 : 2 ≤ p := hp.two_le
    omega
  have hp5 : 5 ≤ p := by omega
  exact ⟨p - 1, by omega, fun a => c5_no_suranyi_gap_two_at_prime_pred hp hp3 hp5⟩
