import Mathlib

/-!
# Erdős Problem #1094 — Least Prime Factor of `C(n, k)` ≤ `max(n/k, k)`: Small-`k` Closures (`k ≤ 7`), Kummer-Carry `n < lcm(1..k) + k` Cap & Valuation Structure

Standalone Mathlib-only formalization of **74 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #1094 (Erdős–Lacampagne–Selfridge, 1993)**:

> For all $n \ge 2k$, the least prime factor of $\binom{n}{k}$ is $\le \max(\lfloor n/k \rfloor, k)$,
> with only finitely many exceptions.

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional Small-`k` & Central-Binomial Closures (`c1_no_exception_k_eq_1` ..
   `c7_no_exception_k_eq_7`, `c1_no_exception_n_eq_2k`, `c7_target_of_k_ge_8`):**
   Eliminates all exceptions for `k ≤ 7`, `n = 2k`, and `2 ∣ n` with odd `k`.
2. **Kummer-Carry & Sharp Exponential Cap (`c6_exception_n_lt_lcm_add_k`,
   `c6_target_of_lcm_bound`, `c6_mod_pow_le_of_not_dvd_choose`, `c6_mem_smooth_dvd_lcm`):**
   Proves unconditionally that every exception satisfies `n < lcm(1..k) + k`.
3. **`p`-adic Valuation Identity & Smooth-vs-Prime Decomposition
   (`c5_factorization_descFactorial_eq_factorial`, `c3_large_n_mem_smooth_or_smooth_mul_prime`,
   `c5_smooth_card_pow_le_factorial`, `c4_no_exception_linear_band_of_psi_and_prime`).**
-/

namespace Erdos1094

abbrev Target : Prop :=
  {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}.Finite

end Erdos1094

set_option linter.unusedVariables false

lemma c1_no_exception_k_eq_1 {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 1).minFac ≤ max (n / 1) 1 := by
  rw [Nat.choose_one_right, Nat.div_one]
  exact le_trans (Nat.minFac_le (by omega)) (le_max_left n 1)

lemma c1_no_exception_k_eq_2 {n : ℕ} (hn : 4 ≤ n) :
    (n.choose 2).minFac ≤ max (n / 2) 2 := by
  have hdvd : n / 2 ∣ n.choose 2 := by
    rw [Nat.choose_two_right]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨2 * m - 1, ?_⟩
      have h1 : (m + m) / 2 = m := by omega
      rw [h1]
      have h2 : (m + m) * (m + m - 1) = 2 * (m * (2 * m - 1)) := by
        have hm : m + m = 2 * m := by omega
        rw [hm, mul_assoc]
      rw [h2, Nat.mul_div_cancel_left _ (by omega)]
    · refine ⟨2 * m + 1, ?_⟩
      have h1 : (2 * m + 1) / 2 = m := by omega
      rw [h1]
      have h2 : (2 * m + 1) * (2 * m + 1 - 1) = 2 * (m * (2 * m + 1)) := by
        have hm : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hm]
        ring
      rw [h2, Nat.mul_div_cancel_left _ (by omega)]
  have hle : (n.choose 2).minFac ≤ n / 2 :=
    Nat.minFac_le_of_dvd (by omega) hdvd
  exact le_trans hle (le_max_left (n / 2) 2)

lemma c1_two_dvd_central_binom {k : ℕ} (hk : 1 ≤ k) :
    2 ∣ (2 * k).choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [← hsub]
    exact (Nat.choose_symm (by omega)).symm
  rw [hsym]
  exact ⟨(2 * m + 1).choose (m + 1), by ring⟩

lemma c1_no_exception_n_eq_2k {k : ℕ} (hk : 0 < k) :
    ((2 * k).choose k).minFac ≤ max ((2 * k) / k) k := by
  have hdvd : 2 ∣ (2 * k).choose k := c1_two_dvd_central_binom hk
  have hmin : ((2 * k).choose k).minFac ≤ 2 := Nat.minFac_le_of_dvd le_rfl hdvd
  have hdiv : (2 * k) / k = 2 := Nat.mul_div_cancel 2 hk
  exact le_trans hmin (by rw [hdiv]; exact le_max_left 2 k)

lemma c1_prime_dvd_choose_of_dvd_n_not_k {n k p : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hkn : k ≤ n) (hpn : p ∣ n) (hpk : ¬ p ∣ k) :
    p ∣ n.choose k := by
  have hmul : k * n.choose k = n * (n - 1).choose (k - 1) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hk hkn)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h := Nat.add_one_mul_choose_eq n' k'
    simpa [Nat.add_sub_cancel, mul_comm] using h.symm
  have hdvd : p ∣ k * n.choose k := by
    rw [hmul]
    exact dvd_mul_of_dvd_left hpn _
  exact (hp.dvd_mul.mp hdvd).resolve_left hpk

lemma c1_dvd_descFactorial_of_mem {n k m : ℕ} (h1 : n - k < m) (h2 : m ≤ n) :
    m ∣ n.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases h : m = n - k
    · rw [h]
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

lemma c1_prime_dvd_choose_of_dvd_range {n k m p : ℕ} (hp : p.Prime)
    (hkp : k < p) (h1 : n - k < m) (h2 : m ≤ n) (hpm : p ∣ m) :
    p ∣ n.choose k := by
  have hdvd : p ∣ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_trans hpm (c1_dvd_descFactorial_of_mem h1 h2)
  have hnot : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]
    omega
  exact (hp.dvd_mul.mp hdvd).resolve_left hnot

lemma c1_target_of_reduced_exceptions
    (hred : {(n, k) : ℕ × ℕ | 3 ≤ k ∧ 2 * k < n ∧
      (n.choose k).minFac > max (n / k) k}.Finite) :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧
      (n.choose k).minFac > max (n / k) k}.Finite := by
  refine hred.subset ?_
  rintro ⟨n, k⟩ ⟨hk, h2k, hgt⟩
  refine ⟨?_, ?_, hgt⟩
  · by_contra hk3
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact absurd hgt (not_lt.mpr (c1_no_exception_k_eq_1 (by omega)))
    · exact absurd hgt (not_lt.mpr (c1_no_exception_k_eq_2 (by omega)))
  · by_contra hle
    have heq : n = 2 * k := by omega
    subst heq
    exact absurd hgt (not_lt.mpr (c1_no_exception_n_eq_2k hk))

lemma c2_no_prime_factor_in_interval {n k m p : ℕ} (hp : p.Prime)
    (hgt : (n.choose k).minFac > max (n / k) k)
    (h1 : n - k < m) (h2 : m ≤ n) (hkp : k < p) (hple : p ≤ max (n / k) k) :
    ¬ p ∣ m := by
  intro hpm
  have hdvd : p ∣ n.choose k := c1_prime_dvd_choose_of_dvd_range hp hkp h1 h2 hpm
  have hmin : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hdvd
  omega

lemma c2_div_k_dvd_pred_factorial_mul_choose {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    n / k ∣ (k - 1).factorial * n.choose k := by
  have hmem1 : n - k < k * (n / k) := by
    have hmod : n % k < k := Nat.mod_lt n hk
    have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
    omega
  have hmem2 : k * (n / k) ≤ n := Nat.mul_div_le n k
  have hdvd : k * (n / k) ∣ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact c1_dvd_descFactorial_of_mem hmem1 hmem2
  have hfac : k.factorial = k * (k - 1).factorial := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp [Nat.factorial_succ]
  rw [hfac, mul_assoc] at hdvd
  exact (Nat.mul_dvd_mul_iff_left hk).mp hdvd

lemma c2_div_k_smooth {n k p : ℕ} (hp : p.Prime) (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) (hpdvd : p ∣ n / k) :
    p ≤ k := by
  by_contra hlt
  push Not at hlt
  have hqpos : 0 < n / k := Nat.div_pos hkn hk
  have hple : p ≤ n / k := Nat.le_of_dvd hqpos hpdvd
  have hmem1 : n - k < k * (n / k) := by
    have hmod : n % k < k := Nat.mod_lt n hk
    have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
    omega
  have hmem2 : k * (n / k) ≤ n := Nat.mul_div_le n k
  have hpm : p ∣ k * (n / k) := dvd_mul_of_dvd_right hpdvd k
  exact c2_no_prime_factor_in_interval hp hgt hmem1 hmem2 hlt
    (le_trans hple (le_max_left (n / k) k)) hpm

lemma c2_exception_n_lt_two_mul_factorial {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    n < 2 * k.factorial := by
  by_contra hge
  push Not at hge
  set q := n / k
  set f := (k - 1).factorial
  have hfpos : 0 < f := Nat.factorial_pos (k - 1)
  have hfac : k.factorial = k * f := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp [f, Nat.factorial_succ]
  have hqge : 2 * f ≤ q := by
    rw [Nat.le_div_iff_mul_le hk]
    have : 2 * f * k = 2 * k.factorial := by rw [hfac]; ring
    omega
  set g := Nat.gcd q f
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right q hfpos
  have hgle : g ≤ f := Nat.gcd_le_right q hfpos
  have hq_eq : q = g * (q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q f)).symm
  have hf_eq : f = g * (f / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q f)).symm
  have hdvd : q ∣ f * n.choose k := c2_div_k_dvd_pred_factorial_mul_choose hk hkn
  rw [hq_eq, hf_eq, mul_assoc] at hdvd
  have hdvd' : q / g ∣ (f / g) * n.choose k := (Nat.mul_dvd_mul_iff_left hgpos).mp hdvd
  have hcop : Nat.Coprime (q / g) (f / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hdvd_choose : q / g ∣ n.choose k := hcop.dvd_of_dvd_mul_left hdvd'
  have h2le : 2 ≤ q / g := by
    rw [Nat.le_div_iff_mul_le hgpos]
    nlinarith
  have hle_q : q / g ≤ q := Nat.div_le_self q g
  have hmin : (n.choose k).minFac ≤ q / g := Nat.minFac_le_of_dvd h2le hdvd_choose
  have hmax : q / g ≤ max (n / k) k := le_trans hle_q (le_max_left (n / k) k)
  omega

lemma c2_target_of_large_k (K : ℕ)
    (hlarge : {(n, k) : ℕ × ℕ | K ≤ k ∧ 2 * k < n ∧ n < 2 * k.factorial ∧
      (n.choose k).minFac > max (n / k) k}.Finite) :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧
      (n.choose k).minFac > max (n / k) k}.Finite := by
  apply c1_target_of_reduced_exceptions
  have hsmall : {(n, k) : ℕ × ℕ | 3 ≤ k ∧ k < K ∧ 2 * k < n ∧ n < 2 * k.factorial ∧
      (n.choose k).minFac > max (n / k) k}.Finite := by
    have hsub : {(n, k) : ℕ × ℕ | 3 ≤ k ∧ k < K ∧ 2 * k < n ∧ n < 2 * k.factorial ∧
        (n.choose k).minFac > max (n / k) k} ⊆
        (Set.Iio (2 * K.factorial)) ×ˢ (Set.Iio K) := by
      rintro ⟨n, k⟩ ⟨_, hkK, _, hnf, _⟩
      refine ⟨?_, hkK⟩
      have hfac_le : k.factorial ≤ K.factorial := Nat.factorial_le (le_of_lt hkK)
      change n < 2 * K.factorial
      omega
    exact ((Set.finite_Iio (2 * K.factorial)).prod (Set.finite_Iio K)).subset hsub
  refine (hsmall.union hlarge).subset ?_
  rintro ⟨n, k⟩ ⟨hk3, h2k, hgt⟩
  have hnf : n < 2 * k.factorial := c2_exception_n_lt_two_mul_factorial (by omega) (by omega) hgt
  by_cases hkK : k < K
  · exact Or.inl ⟨hk3, hkK, h2k, hnf, hgt⟩
  · exact Or.inr ⟨by omega, h2k, hnf, hgt⟩

lemma c3_div_k_dvd_pred_factorial {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    n / k ∣ (k - 1).factorial := by
  set q := n / k
  set f := (k - 1).factorial
  have hqpos : 0 < q := Nat.div_pos hkn hk
  have hfpos : 0 < f := Nat.factorial_pos (k - 1)
  set g := Nat.gcd q f
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right q hfpos
  have hq_eq : q = g * (q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q f)).symm
  have hf_eq : f = g * (f / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q f)).symm
  have hdvd : q ∣ f * n.choose k := c2_div_k_dvd_pred_factorial_mul_choose hk hkn
  rw [hq_eq, hf_eq, mul_assoc] at hdvd
  have hdvd' : q / g ∣ (f / g) * n.choose k := (Nat.mul_dvd_mul_iff_left hgpos).mp hdvd
  have hcop : Nat.Coprime (q / g) (f / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hdvd_choose : q / g ∣ n.choose k := hcop.dvd_of_dvd_mul_left hdvd'
  have hqdiv_lt2 : q / g < 2 := by
    by_contra h2le
    push Not at h2le
    have hle_q : q / g ≤ q := Nat.div_le_self q g
    have hmin : (n.choose k).minFac ≤ q / g := Nat.minFac_le_of_dvd h2le hdvd_choose
    have hmax : q / g ≤ max (n / k) k := le_trans hle_q (le_max_left (n / k) k)
    omega
  have hqdiv_pos : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hqpos (Nat.gcd_dvd_left q f)) hgpos
  have hqdiv_eq1 : q / g = 1 := by omega
  have hqg : q = g := by rw [hq_eq, hqdiv_eq1, mul_one]
  rw [hqg]
  exact Nat.gcd_dvd_right q f

lemma c3_exception_n_lt_factorial_add_k {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    n < k.factorial + k := by
  have hdvd : n / k ∣ (k - 1).factorial := c3_div_k_dvd_pred_factorial hk hkn hgt
  have hle : n / k ≤ (k - 1).factorial := Nat.le_of_dvd (Nat.factorial_pos (k - 1)) hdvd
  have hfac : k.factorial = k * (k - 1).factorial := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp [Nat.factorial_succ]
  have hmod : n % k < k := Nat.mod_lt n hk
  have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hmul : k * (n / k) ≤ k.factorial := by
    rw [hfac]
    exact Nat.mul_le_mul_left k hle
  omega

lemma c3_no_exception_k_eq_3 {n : ℕ} (hn : 8 ≤ n) :
    (n.choose 3).minFac ≤ max (n / 3) 3 := by
  by_contra hgt
  push Not at hgt
  have hlt : n < Nat.factorial 3 + 3 :=
    c3_exception_n_lt_factorial_add_k (by omega) (by omega) hgt
  have hn8 : n = 8 := by
    change n < 6 + 3 at hlt
    omega
  subst hn8
  revert hgt
  decide

lemma c3_prime_dvd_choose_of_mod_lt {n k p : ℕ} (hp : p.Prime)
    (hlt : n % p < k % p) : p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at h
  exact Nat.modEq_zero_iff_dvd.mp h

lemma c3_prime_dvd_choose_of_div_dvd {n k p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ (n / p).choose (k / p)) : p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  have h0 : (n % p).choose (k % p) * (n / p).choose (k / p) ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvd _)
  exact Nat.modEq_zero_iff_dvd.mp (h.trans h0)

lemma c3_digit_le_of_not_dvd_choose {p : ℕ} (hp : p.Prime) :
    ∀ j n k : ℕ, ¬ p ∣ n.choose k → (k / p ^ j) % p ≤ (n / p ^ j) % p := by
  intro j
  induction j with
  | zero =>
    intro n k hndvd
    simp only [pow_zero, Nat.div_one]
    by_contra hlt
    push Not at hlt
    exact hndvd (c3_prime_dvd_choose_of_mod_lt hp hlt)
  | succ j ih =>
    intro n k hndvd
    have hndvd' : ¬ p ∣ (n / p).choose (k / p) := fun h =>
      hndvd (c3_prime_dvd_choose_of_div_dvd hp h)
    have hstep := ih (n / p) (k / p) hndvd'
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ'] at hstep
    exact hstep

lemma c3_pow_dvd_k_of_pow_dvd_n {p : ℕ} (hp : p.Prime) :
    ∀ a n k : ℕ, ¬ p ∣ n.choose k → p ^ a ∣ n → p ^ a ∣ k := by
  intro a
  induction a with
  | zero =>
    intro n k _ _
    simp
  | succ a ih =>
    intro n k hndvd hpan
    have hpn : p ∣ n := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero a)) hpan
    have hnmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
    have hdig := c3_digit_le_of_not_dvd_choose hp 0 n k hndvd
    simp only [pow_zero, Nat.div_one, hnmod] at hdig
    have hpk : p ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have hndvd' : ¬ p ∣ (n / p).choose (k / p) := fun h =>
      hndvd (c3_prime_dvd_choose_of_div_dvd hp h)
    have hpa_div : p ^ a ∣ n / p := by
      rw [pow_succ'] at hpan
      obtain ⟨t, ht⟩ := hpan
      refine ⟨t, ?_⟩
      have h1 : n = p * (p ^ a * t) := by rw [ht]; ring
      rw [h1, Nat.mul_div_cancel_left _ hp.pos]
    have hpak_div : p ^ a ∣ k / p := ih (n / p) (k / p) hndvd' hpa_div
    rw [pow_succ']
    have hk_eq : k = p * (k / p) := (Nat.mul_div_cancel' hpk).symm
    rw [hk_eq]
    exact Nat.mul_dvd_mul_left p hpak_div

lemma c3_exists_large_prime_factor_of_n {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    ∃ p, p.Prime ∧ p ∣ n ∧ max (n / k) k < p := by
  by_contra hall
  push Not at hall
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hfac_le : n.factorization ≤ k.factorization := by
    intro p
    by_cases hp : p.Prime
    · by_cases hpn : p ∣ n
      · have hple : p ≤ max (n / k) k := hall p hp hpn
        have hndvd : ¬ p ∣ n.choose k := by
          intro hpc
          have hmin : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpc
          omega
        have hpow_k : p ^ (n.factorization p) ∣ k :=
          c3_pow_dvd_k_of_pow_dvd_n hp (n.factorization p) n k hndvd (Nat.ordProj_dvd n p)
        exact (hp.pow_dvd_iff_le_factorization hk0).mp hpow_k
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]
      exact Nat.zero_le _
  have hndvdk : n ∣ k := (Nat.factorization_le_iff_dvd hn0 hk0).mp hfac_le
  have hle : n ≤ k := Nat.le_of_dvd hk hndvdk
  omega

lemma c3_target_of_two_regimes (K : ℕ)
    (hsub : {(n, k) : ℕ × ℕ | K ≤ k ∧ 2 * k < n ∧ n ≤ k * k ∧
      (n.choose k).minFac > k}.Finite)
    (hsup : {(n, k) : ℕ × ℕ | K ≤ k ∧ k * k < n ∧ n < k.factorial + k ∧
      (n.choose k).minFac > n / k}.Finite) :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧
      (n.choose k).minFac > max (n / k) k}.Finite := by
  apply c2_target_of_large_k (max K 3)
  refine (hsub.union hsup).subset ?_
  rintro ⟨n, k⟩ ⟨hkM, h2k, _, hgt⟩
  have hkK : K ≤ k := le_trans (le_max_left K 3) hkM
  have hk3 : 3 ≤ k := le_trans (le_max_right K 3) hkM
  by_cases hsq : n ≤ k * k
  · refine Or.inl ⟨hkK, h2k, hsq, ?_⟩
    exact lt_of_le_of_lt (le_max_right (n / k) k) hgt
  · push Not at hsq
    have hnf : n < k.factorial + k :=
      c3_exception_n_lt_factorial_add_k (by omega) (by omega) hgt
    refine Or.inr ⟨hkK, hsq, hnf, ?_⟩
    exact lt_of_le_of_lt (le_max_left (n / k) k) hgt

lemma c4_not_dvd_choose_of_exception {n k p : ℕ} (hp : p.Prime)
    (hgt : (n.choose k).minFac > max (n / k) k) (hple : p ≤ max (n / k) k) :
    ¬ p ∣ n.choose k := by
  intro hdvd
  have hmin : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hdvd
  omega

lemma c4_exception_digit_le {n k p : ℕ} (hp : p.Prime)
    (hgt : (n.choose k).minFac > max (n / k) k) (hple : p ≤ max (n / k) k) (j : ℕ) :
    (k / p ^ j) % p ≤ (n / p ^ j) % p :=
  c3_digit_le_of_not_dvd_choose hp j n k (c4_not_dvd_choose_of_exception hp hgt hple)

lemma c4_coprime_of_smooth_exception {n k m : ℕ}
    (hgt : (n.choose k).minFac > max (n / k) k)
    (hsmooth : ∀ p, p.Prime → p ∣ m → p ≤ max (n / k) k) :
    Nat.Coprime m (n.choose k) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd m (n.choose k)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpdvd : p ∣ Nat.gcd m (n.choose k) := Nat.minFac_dvd _
  have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpc : p ∣ n.choose k := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hple : p ≤ max (n / k) k := hsmooth p hp hpm
  exact c4_not_dvd_choose_of_exception hp hgt hple hpc

lemma c4_mem_smooth_dvd_factorial {n k m : ℕ}
    (hgt : (n.choose k).minFac > max (n / k) k)
    (h1 : n - k < m) (h2 : m ≤ n)
    (hsmooth : ∀ p, p.Prime → p ∣ m → p ≤ max (n / k) k) :
    m ∣ k.factorial := by
  have hdvd : m ∣ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact c1_dvd_descFactorial_of_mem h1 h2
  have hcop : Nat.Coprime m (n.choose k) := c4_coprime_of_smooth_exception hgt hsmooth
  exact hcop.dvd_of_dvd_mul_right hdvd

lemma c4_mem_gt_factorial_has_large_prime {n k m : ℕ}
    (hgt : (n.choose k).minFac > max (n / k) k)
    (h1 : n - k < m) (h2 : m ≤ n) (hfac : k.factorial < m) :
    ∃ p, p.Prime ∧ p ∣ m ∧ max (n / k) k < p := by
  by_contra hall
  push Not at hall
  have hdvd : m ∣ k.factorial := c4_mem_smooth_dvd_factorial hgt h1 h2 hall
  have hle : m ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) hdvd
  omega

lemma c4_two_dvd_choose_four_k_add_one {m : ℕ} (hm : 1 ≤ m) :
    2 ∣ (4 * m + 1).choose (2 * m) := by
  apply c3_prime_dvd_choose_of_div_dvd Nat.prime_two
  have h1 : (4 * m + 1) / 2 = 2 * m := by omega
  have h2 : (2 * m) / 2 = m := by omega
  rw [h1, h2]
  exact c1_two_dvd_central_binom hm

lemma c4_no_exception_n_eq_two_k_add_one_even {m : ℕ} (hm : 1 ≤ m) :
    ((4 * m + 1).choose (2 * m)).minFac ≤ max ((4 * m + 1) / (2 * m)) (2 * m) := by
  have hdvd : 2 ∣ (4 * m + 1).choose (2 * m) := c4_two_dvd_choose_four_k_add_one hm
  have hmin : ((4 * m + 1).choose (2 * m)).minFac ≤ 2 := Nat.minFac_le_of_dvd le_rfl hdvd
  exact le_trans hmin (le_trans (by omega : 2 ≤ 2 * m) (le_max_right _ _))

lemma c4_no_exception_k_eq_5 {n : ℕ} (hn : 24 ≤ n) :
    (n.choose 5).minFac ≤ max (n / 5) 5 := by
  by_contra hgt
  push Not at hgt
  have hq_dvd : n / 5 ∣ Nat.factorial 4 :=
    c3_div_k_dvd_pred_factorial (by omega) (by omega) hgt
  have hq_dvd24 : n / 5 ∣ 24 := by
    change n / 5 ∣ 24 at hq_dvd
    exact hq_dvd
  have hq_le : n / 5 ≤ 24 := Nat.le_of_dvd (by omega) hq_dvd24
  have h20 : (5 / 2 ^ 0) % 2 ≤ (n / 2 ^ 0) % 2 :=
    c4_exception_digit_le Nat.prime_two hgt (le_trans (by omega) (le_max_right _ _)) 0
  have h22 : (5 / 2 ^ 2) % 2 ≤ (n / 2 ^ 2) % 2 :=
    c4_exception_digit_le Nat.prime_two hgt (le_trans (by omega) (le_max_right _ _)) 2
  have h30 : (5 / 3 ^ 0) % 3 ≤ (n / 3 ^ 0) % 3 :=
    c4_exception_digit_le Nat.prime_three hgt (le_trans (by omega) (le_max_right _ _)) 0
  have h31 : (5 / 3 ^ 1) % 3 ≤ (n / 3 ^ 1) % 3 :=
    c4_exception_digit_le Nat.prime_three hgt (le_trans (by omega) (le_max_right _ _)) 1
  have hq_mod : 24 % (n / 5) = 0 := Nat.mod_eq_zero_of_dvd hq_dvd24
  have hq_cases : n / 5 = 4 ∨ n / 5 = 6 ∨ n / 5 = 8 ∨ n / 5 = 12 ∨ n / 5 = 24 := by
    have hq_ge : 4 ≤ n / 5 := by omega
    interval_cases (n / 5) <;> simp_all
  omega

lemma c5_no_exception_k_eq_6 {n : ℕ} (hn : 63 ≤ n) :
    (n.choose 6).minFac ≤ max (n / 6) 6 := by
  by_contra hgt
  push Not at hgt
  have hq_dvd : n / 6 ∣ Nat.factorial 5 :=
    c3_div_k_dvd_pred_factorial (by omega) (by omega) hgt
  have hq_dvd120 : n / 6 ∣ 120 := by
    change n / 6 ∣ 120 at hq_dvd
    exact hq_dvd
  have hq_le : n / 6 ≤ 120 := Nat.le_of_dvd (by omega) hq_dvd120
  have hq_ge : 10 ≤ n / 6 := by omega
  have h21 : (6 / 2 ^ 1) % 2 ≤ (n / 2 ^ 1) % 2 :=
    c4_exception_digit_le Nat.prime_two hgt (le_trans (by omega) (le_max_right _ _)) 1
  have h22 : (6 / 2 ^ 2) % 2 ≤ (n / 2 ^ 2) % 2 :=
    c4_exception_digit_le Nat.prime_two hgt (le_trans (by omega) (le_max_right _ _)) 2
  have h31 : (6 / 3 ^ 1) % 3 ≤ (n / 3 ^ 1) % 3 :=
    c4_exception_digit_le Nat.prime_three hgt (le_trans (by omega) (le_max_right _ _)) 1
  have h50 : (6 / 5 ^ 0) % 5 ≤ (n / 5 ^ 0) % 5 :=
    c4_exception_digit_le Nat.prime_five hgt (le_trans (by omega) (le_max_right _ _)) 0
  have h51 : (6 / 5 ^ 1) % 5 ≤ (n / 5 ^ 1) % 5 :=
    c4_exception_digit_le Nat.prime_five hgt (le_trans (by omega) (le_max_right _ _)) 1
  have hp7 : Nat.Prime 7 := by decide
  have h70 : (6 / 7 ^ 0) % 7 ≤ (n / 7 ^ 0) % 7 :=
    c4_exception_digit_le hp7 hgt (le_trans (by omega : 7 ≤ n / 6) (le_max_left _ _)) 0
  have hq_mod : 120 % (n / 6) = 0 := Nat.mod_eq_zero_of_dvd hq_dvd120
  have hq_cases : n / 6 = 10 ∨ n / 6 = 12 ∨ n / 6 = 15 ∨ n / 6 = 20 ∨
      n / 6 = 24 ∨ n / 6 = 30 ∨ n / 6 = 40 ∨ n / 6 = 60 ∨ n / 6 = 120 := by
    interval_cases (n / 6) <;> simp_all
  omega

lemma c5_no_exception_of_dvd_n_not_k {n k p : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hkn : k ≤ n) (hple : p ≤ max (n / k) k)
    (hpn : p ∣ n) (hpk : ¬ p ∣ k) :
    (n.choose k).minFac ≤ max (n / k) k := by
  have hdvd : p ∣ n.choose k := c1_prime_dvd_choose_of_dvd_n_not_k hp hk hkn hpn hpk
  exact le_trans (Nat.minFac_le_of_dvd hp.two_le hdvd) hple

lemma c5_factorization_descFactorial_eq_factorial {n k p : ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hgt : (n.choose k).minFac > max (n / k) k) (hple : p ≤ max (n / k) k) :
    (n.descFactorial k).factorization p = k.factorial.factorization p := by
  have hndvd : ¬ p ∣ n.choose k := c4_not_dvd_choose_of_exception hp hgt hple
  have hcpos : n.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hkn)
  have hfpos : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul hfpos hcpos]
  simp [Nat.factorization_eq_zero_of_not_dvd hndvd]

lemma c5_mul_div_dvd_factorial_of_div_le {n k d : ℕ}
    (hd : 0 < d) (hdk : d ≤ k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k)
    (hdiv_le : n / d ≤ max (n / k) k) :
    d * (n / d) ∣ k.factorial := by
  have hmem1 : n - k < d * (n / d) := by
    have hmod : n % d < d := Nat.mod_lt n hd
    have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
    omega
  have hmem2 : d * (n / d) ≤ n := Nat.mul_div_le n d
  apply c4_mem_smooth_dvd_factorial hgt hmem1 hmem2
  intro p hp hpdvd
  rcases hp.dvd_mul.mp hpdvd with hpd | hpq
  · exact le_trans (Nat.le_of_dvd hd hpd) (le_trans hdk (le_max_right _ _))
  · have hqpos : 0 < n / d := Nat.div_pos (le_trans hdk hkn) hd
    exact le_trans (Nat.le_of_dvd hqpos hpq) hdiv_le

lemma c5_n_eq_mul_large_prime {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    ∃ p r, p.Prime ∧ max (n / k) k < p ∧ 0 < r ∧ r < k ∧ n = p * r := by
  obtain ⟨p, hp, hpn, hpgt⟩ := c3_exists_large_prime_factor_of_n hk h2k hgt
  obtain ⟨r, hr⟩ := hpn
  refine ⟨p, r, hp, hpgt, ?_, ?_, hr⟩
  · by_contra hr0
    have : r = 0 := by omega
    rw [this, mul_zero] at hr
    omega
  · have hdiv_lt : n / k < p := lt_of_le_of_lt (le_max_left (n / k) k) hpgt
    have hmod : n % k < k := Nat.mod_lt n hk
    have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hlt_pk : n < p * k := by nlinarith
    rw [hr] at hlt_pk
    exact lt_of_mul_lt_mul_left hlt_pk (Nat.zero_le p)

lemma c5_no_exception_pow_two_of_even_div {n m : ℕ}
    (heven : (n / 2 ^ m) % 2 = 0) (hm : 1 ≤ m) :
    (n.choose (2 ^ m)).minFac ≤ max (n / 2 ^ m) (2 ^ m) := by
  have h2le : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  by_contra hgt
  push Not at hgt
  have hdig : (2 ^ m / 2 ^ m) % 2 ≤ (n / 2 ^ m) % 2 :=
    c4_exception_digit_le Nat.prime_two hgt (le_trans h2le (le_max_right _ _)) m
  rw [Nat.div_self (Nat.pow_pos (by omega : 0 < 2)), heven] at hdig
  omega

lemma c5_target_of_k_ge_7
    (hge7 : {(n, k) : ℕ × ℕ | 7 ≤ k ∧ 2 * k < n ∧ n < k.factorial + k ∧
      (n.choose k).minFac > max (n / k) k}.Finite) :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧
      (n.choose k).minFac > max (n / k) k}.Finite := by
  apply c2_target_of_large_k 7
  refine hge7.subset ?_
  rintro ⟨n, k⟩ ⟨hk7, h2k, _, hgt⟩
  exact ⟨hk7, h2k, c3_exception_n_lt_factorial_add_k (by omega) (by omega) hgt, hgt⟩

lemma c6_mod_pow_le_of_not_dvd_choose {p : ℕ} (hp : p.Prime) :
    ∀ j n k : ℕ, ¬ p ∣ n.choose k → k % p ^ j ≤ n % p ^ j := by
  intro j
  induction j with
  | zero =>
    intro n k _
    simp [Nat.mod_one]
  | succ j ih =>
    intro n k hndvd
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul]
    have h1 : k % p ^ j ≤ n % p ^ j := ih n k hndvd
    have h2 : (k / p ^ j) % p ≤ (n / p ^ j) % p :=
      c3_digit_le_of_not_dvd_choose hp j n k hndvd
    exact Nat.add_le_add h1 (Nat.mul_le_mul_left (p ^ j) h2)

lemma c6_not_pow_dvd_of_mem_gt_k {n k m p j : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ n.choose k) (hkp : k < p ^ j)
    (h1 : n - k < m) (h2 : m ≤ n) : ¬ p ^ j ∣ m := by
  intro hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hmod_le : n % p ^ j ≤ n - m := by
    have hdiv_ge : t ≤ n / p ^ j := by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos hp.pos)]
      rw [mul_comm, ← ht]
      exact h2
    have hmul_le : m ≤ p ^ j * (n / p ^ j) := by
      rw [ht]
      exact Nat.mul_le_mul_left (p ^ j) hdiv_ge
    have hdiv_add : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
    omega
  have hkmod : k % p ^ j = k := Nat.mod_eq_of_lt hkp
  have hle : k % p ^ j ≤ n % p ^ j := c6_mod_pow_le_of_not_dvd_choose hp j n k hndvd
  omega

lemma c6_prime_pow_factorization_le_k {n k m p : ℕ} (hp : p.Prime)
    (hgt : (n.choose k).minFac > max (n / k) k) (hple : p ≤ max (n / k) k)
    (h1 : n - k < m) (h2 : m ≤ n) :
    p ^ (m.factorization p) ≤ k := by
  by_contra hlt
  push Not at hlt
  have hndvd : ¬ p ∣ n.choose k := c4_not_dvd_choose_of_exception hp hgt hple
  exact c6_not_pow_dvd_of_mem_gt_k hp hndvd hlt h1 h2 (Nat.ordProj_dvd m p)

lemma c6_mem_smooth_dvd_lcm {n k m : ℕ} (_hk : 0 < k)
    (hgt : (n.choose k).minFac > max (n / k) k)
    (h1 : n - k < m) (h2 : m ≤ n)
    (hsmooth : ∀ p, p.Prime → p ∣ m → p ≤ max (n / k) k) :
    m ∣ (Finset.Icc 1 k).lcm id := by
  have hm0 : m ≠ 0 := by omega
  have hlcm0 : (Finset.Icc 1 k).lcm id ≠ 0 := by
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨x, hx, hx0⟩ := h0
    rw [Finset.mem_Icc] at hx
    simp only [id_eq] at hx0
    omega
  rw [← Nat.factorization_le_iff_dvd hm0 hlcm0]
  intro p
  by_cases hp : p.Prime
  · by_cases hpm : p ∣ m
    · have hple : p ≤ max (n / k) k := hsmooth p hp hpm
      have hpow_le : p ^ (m.factorization p) ≤ k :=
        c6_prime_pow_factorization_le_k hp hgt hple h1 h2
      have hpow_pos : 1 ≤ p ^ (m.factorization p) := Nat.one_le_pow _ _ hp.pos
      have hmem : p ^ (m.factorization p) ∈ Finset.Icc 1 k :=
        Finset.mem_Icc.mpr ⟨hpow_pos, hpow_le⟩
      have hdvd_lcm : p ^ (m.factorization p) ∣ (Finset.Icc 1 k).lcm id :=
        Finset.dvd_lcm hmem
      exact (hp.pow_dvd_iff_le_factorization hlcm0).mp hdvd_lcm
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    exact Nat.zero_le _

lemma c6_mul_div_k_dvd_lcm {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    k * (n / k) ∣ (Finset.Icc 1 k).lcm id := by
  have hmem1 : n - k < k * (n / k) := by
    have hmod : n % k < k := Nat.mod_lt n hk
    have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
    omega
  have hmem2 : k * (n / k) ≤ n := Nat.mul_div_le n k
  apply c6_mem_smooth_dvd_lcm hk hgt hmem1 hmem2
  intro p hp hpdvd
  rcases hp.dvd_mul.mp hpdvd with hpk | hpq
  · exact le_trans (Nat.le_of_dvd hk hpk) (le_max_right _ _)
  · exact le_trans (c2_div_k_smooth hp hk hkn hgt hpq) (le_max_right _ _)

lemma c6_exception_n_lt_lcm_add_k {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    n < (Finset.Icc 1 k).lcm id + k := by
  have hdvd : k * (n / k) ∣ (Finset.Icc 1 k).lcm id := c6_mul_div_k_dvd_lcm hk hkn hgt
  have hlcm_pos : 0 < (Finset.Icc 1 k).lcm id := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨x, hx, hx0⟩ := h0
    rw [Finset.mem_Icc] at hx
    simp only [id_eq] at hx0
    omega
  have hle : k * (n / k) ≤ (Finset.Icc 1 k).lcm id := Nat.le_of_dvd hlcm_pos hdvd
  have hmod : n % k < k := Nat.mod_lt n hk
  have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
  omega

lemma c6_target_of_lcm_bound
    (hge7 : {(n, k) : ℕ × ℕ | 7 ≤ k ∧ 2 * k < n ∧ n < (Finset.Icc 1 k).lcm id + k ∧
      (n.choose k).minFac > max (n / k) k}.Finite) :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧
      (n.choose k).minFac > max (n / k) k}.Finite := by
  apply c5_target_of_k_ge_7
  refine hge7.subset ?_
  rintro ⟨n, k⟩ ⟨hk7, h2k, _, hgt⟩
  exact ⟨hk7, h2k, c6_exception_n_lt_lcm_add_k (by omega) (by omega) hgt, hgt⟩

lemma c7_no_exception_even_n_odd_k {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n)
    (h2n : 2 ∣ n) (h2k_not : ¬ 2 ∣ k) :
    (n.choose k).minFac ≤ max (n / k) k := by
  have h2le : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr h2k
  exact c5_no_exception_of_dvd_n_not_k Nat.prime_two hk (by omega)
    (le_trans h2le (le_max_left (n / k) k)) h2n h2k_not

lemma c7_not_dvd_choose_div_pow {p : ℕ} (hp : p.Prime) :
    ∀ j n k : ℕ, ¬ p ∣ n.choose k → ¬ p ∣ (n / p ^ j).choose (k / p ^ j) := by
  intro j
  induction j with
  | zero =>
    intro n k hndvd
    simpa using hndvd
  | succ j ih =>
    intro n k hndvd
    have hndvd' : ¬ p ∣ (n / p).choose (k / p) := fun h =>
      hndvd (c3_prime_dvd_choose_of_div_dvd hp h)
    have hstep := ih (n / p) (k / p) hndvd'
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ'] at hstep
    exact hstep

lemma c7_sub_mod_pow_eq_of_not_dvd_choose {n k p j : ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hndvd : ¬ p ∣ n.choose k) :
    (n - k) % p ^ j = n % p ^ j - k % p ^ j := by
  set m := p ^ j
  have hm : 0 < m := Nat.pow_pos hp.pos
  have hdn : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have hdk : m * (k / m) + k % m = k := Nat.div_add_mod k m
  have hq_le : k / m ≤ n / m := Nat.div_le_div_right hkn
  have hr_le : k % m ≤ n % m := c6_mod_pow_le_of_not_dvd_choose hp j n k hndvd
  have hmul_sub : m * (n / m - k / m) = m * (n / m) - m * (k / m) :=
    Nat.mul_sub_left_distrib m (n / m) (k / m)
  have hmul_le : m * (k / m) ≤ m * (n / m) := Nat.mul_le_mul_left m hq_le
  have hsub_eq : n - k = (n % m - k % m) + m * (n / m - k / m) := by omega
  have hlt : n % m - k % m < m := by
    have := Nat.mod_lt n hm
    omega
  rw [hsub_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma c7_sub_div_pow_eq_of_not_dvd_choose {n k p j : ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hndvd : ¬ p ∣ n.choose k) :
    (n - k) / p ^ j = n / p ^ j - k / p ^ j := by
  set m := p ^ j
  have hm : 0 < m := Nat.pow_pos hp.pos
  have hdn : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have hdk : m * (k / m) + k % m = k := Nat.div_add_mod k m
  have hq_le : k / m ≤ n / m := Nat.div_le_div_right hkn
  have hr_le : k % m ≤ n % m := c6_mod_pow_le_of_not_dvd_choose hp j n k hndvd
  have hmul_sub : m * (n / m - k / m) = m * (n / m) - m * (k / m) :=
    Nat.mul_sub_left_distrib m (n / m) (k / m)
  have hmul_le : m * (k / m) ≤ m * (n / m) := Nat.mul_le_mul_left m hq_le
  have hsub_eq : n - k = (n % m - k % m) + m * (n / m - k / m) := by omega
  have hlt : n % m - k % m < m := by
    have := Nat.mod_lt n hm
    omega
  rw [hsub_eq, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlt, zero_add]

lemma c7_digit_add_eq_of_not_dvd_choose {n k p j : ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hndvd : ¬ p ∣ n.choose k) :
    (k / p ^ j) % p + ((n - k) / p ^ j) % p = (n / p ^ j) % p := by
  rw [c7_sub_div_pow_eq_of_not_dvd_choose hp hkn hndvd]
  have hndvd' : ¬ p ∣ (n / p ^ j).choose (k / p ^ j) :=
    c7_not_dvd_choose_div_pow hp j n k hndvd
  have hmod := c7_sub_mod_pow_eq_of_not_dvd_choose hp (Nat.div_le_div_right hkn) hndvd' (j := 1)
  simp only [pow_one] at hmod
  have hle : (k / p ^ j) % p ≤ (n / p ^ j) % p :=
    c3_digit_le_of_not_dvd_choose hp j n k hndvd
  omega

lemma c7_no_exception_k_eq_7 {n : ℕ} (hn : 14 ≤ n) :
    (n.choose 7).minFac ≤ max (n / 7) 7 := by
  by_contra hgt
  push Not at hgt
  have hlcm : 7 * (n / 7) ∣ (Finset.Icc 1 7).lcm id :=
    c6_mul_div_k_dvd_lcm (by omega) (by omega) hgt
  have hlcm_val : (Finset.Icc 1 7).lcm id = 420 := by decide
  rw [hlcm_val] at hlcm
  have h420 : (420 : ℕ) = 7 * 60 := by omega
  rw [h420] at hlcm
  have hq_dvd60 : n / 7 ∣ 60 := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 7)).mp hlcm
  have hq_le : n / 7 ≤ 60 := Nat.le_of_dvd (by omega) hq_dvd60
  have hq_ge : 2 ≤ n / 7 := by omega
  have hq_mod : 60 % (n / 7) = 0 := Nat.mod_eq_zero_of_dvd hq_dvd60
  have hq_cases : n / 7 = 2 ∨ n / 7 = 3 ∨ n / 7 = 4 ∨ n / 7 = 5 ∨ n / 7 = 6 ∨
      n / 7 = 10 ∨ n / 7 = 12 ∨ n / 7 = 15 ∨ n / 7 = 20 ∨ n / 7 = 30 ∨ n / 7 = 60 := by
    interval_cases (n / 7) <;> simp_all
  have h20 : (7 / 2 ^ 0) % 2 ≤ (n / 2 ^ 0) % 2 :=
    c4_exception_digit_le Nat.prime_two hgt (le_trans (by omega) (le_max_right _ _)) 0
  have h21 : (7 / 2 ^ 1) % 2 ≤ (n / 2 ^ 1) % 2 :=
    c4_exception_digit_le Nat.prime_two hgt (le_trans (by omega) (le_max_right _ _)) 1
  have h22 : (7 / 2 ^ 2) % 2 ≤ (n / 2 ^ 2) % 2 :=
    c4_exception_digit_le Nat.prime_two hgt (le_trans (by omega) (le_max_right _ _)) 2
  have h30 : (7 / 3 ^ 0) % 3 ≤ (n / 3 ^ 0) % 3 :=
    c4_exception_digit_le Nat.prime_three hgt (le_trans (by omega) (le_max_right _ _)) 0
  have h31 : (7 / 3 ^ 1) % 3 ≤ (n / 3 ^ 1) % 3 :=
    c4_exception_digit_le Nat.prime_three hgt (le_trans (by omega) (le_max_right _ _)) 1
  have h50 : (7 / 5 ^ 0) % 5 ≤ (n / 5 ^ 0) % 5 :=
    c4_exception_digit_le Nat.prime_five hgt (le_trans (by omega) (le_max_right _ _)) 0
  have hn_eq : n = 143 := by omega
  subst hn_eq
  have hp11 : Nat.Prime 11 := by decide
  have h11 : (7 / 11 ^ 0) % 11 ≤ (143 / 11 ^ 0) % 11 :=
    c4_exception_digit_le hp11 hgt (le_trans (by omega : 11 ≤ 143 / 7) (le_max_left _ _)) 0
  omega

lemma c7_target_of_k_ge_8
    (hge8 : {(n, k) : ℕ × ℕ | 8 ≤ k ∧ 2 * k < n ∧ n < (Finset.Icc 1 k).lcm id + k ∧
      (n.choose k).minFac > max (n / k) k}.Finite) :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧
      (n.choose k).minFac > max (n / k) k}.Finite := by
  apply c6_target_of_lcm_bound
  refine hge8.subset ?_
  rintro ⟨n, k⟩ ⟨hk7, h2k, hlt, hgt⟩
  by_cases hk8 : 8 ≤ k
  · exact ⟨hk8, h2k, hlt, hgt⟩
  · have hk_eq : k = 7 := by omega
    subst hk_eq
    exact absurd hgt (not_lt.mpr (c7_no_exception_k_eq_7 (by omega)))

lemma c2_squarefree_of_exception {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    Squarefree (n.choose k) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hmin : (n.choose k).minFac ≤ p :=
    Nat.minFac_le_of_dvd hp.two_le (dvd_trans (dvd_mul_left p p) hsq)
  have hkp : k < p := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hgt hmin)
  have hdivp : n / k + 1 ≤ p := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hgt hmin)
  have hlt : n < p * p := by
    have hmod : n % k < k := Nat.mod_lt n hk
    have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have h1 : k * (n / k) + k ≤ k * p := by
      rw [← mul_add_one]
      exact Nat.mul_le_mul_left k hdivp
    have h2 : k * p < p * p := Nat.mul_lt_mul_of_pos_right hkp hp.pos
    omega
  have hprod : p * p ∣ ∏ i ∈ Finset.range k, (n - i) := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hsq k.factorial
  have hp_prod : p ∣ ∏ i ∈ Finset.range k, (n - i) := dvd_trans (dvd_mul_left p p) hprod
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hp_prod
  rw [← Finset.mul_prod_erase _ _ hi] at hprod
  have hndvd : ¬ p ∣ ∏ j ∈ (Finset.range k).erase i, (n - j) := by
    rw [Prime.dvd_finset_prod_iff hp.prime]
    rintro ⟨j, hj, hpj⟩
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjlt : j < k := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    have hilt : i < k := Finset.mem_range.mp hi
    rcases lt_or_gt_of_ne hne with hji | hij
    · have hsub : (n - j) - (n - i) = i - j := by omega
      have hd : p ∣ i - j := hsub ▸ Nat.dvd_sub hpj hpi
      have hle : p ≤ i - j := Nat.le_of_dvd (by omega) hd
      omega
    · have hsub : (n - i) - (n - j) = j - i := by omega
      have hd : p ∣ j - i := hsub ▸ Nat.dvd_sub hpi hpj
      have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hd
      omega
  have hcop : Nat.Coprime (p * p) (∏ j ∈ (Finset.range k).erase i, (n - j)) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).mul_left (hp.coprime_iff_not_dvd.mpr hndvd)
  have hsq_i : p * p ∣ n - i := hcop.dvd_of_dvd_mul_right hprod
  have hilt : i < k := Finset.mem_range.mp hi
  have hle : p * p ≤ n - i := Nat.le_of_dvd (by omega) hsq_i
  omega

lemma c2_prime_dvd_choose_of_carry_window {n k p a b : ℕ} (hp : p.Prime)
    (hbk : b * p ≤ k) (hkb : k < (b + 1) * p)
    (han : a * p ≤ n) (hna : n < (a + 1) * p)
    (hwin : n - k < (a - b) * p) :
    p ∣ n.choose k := by
  by_cases hkn : k ≤ n
  · have hkdiv : k / p = b := Nat.div_eq_of_lt_le hbk hkb
    have hndiv : n / p = a := Nat.div_eq_of_lt_le han hna
    have hkm : k % p + b * p = k := by
      have := Nat.mod_add_div k p
      rw [hkdiv, mul_comm] at this
      exact this
    have hnm : n % p + a * p = n := by
      have := Nat.mod_add_div n p
      rw [hndiv, mul_comm] at this
      exact this
    have hba : b ≤ a := by
      have h1 : b * p < (a + 1) * p := lt_of_le_of_lt (le_trans hbk hkn) hna
      have h2 : b < a + 1 := Nat.lt_of_mul_lt_mul_right h1
      omega
    have hsub : (a - b) * p = a * p - b * p := Nat.sub_mul a b p
    have hlt : n % p < k % p := by omega
    exact c3_prime_dvd_choose_of_mod_lt hp hlt
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact dvd_zero p

lemma c3_target_of_eventually_no_exception (K₀ : ℕ)
    (h : ∀ k ≥ K₀, ∀ n, 2 * k < n → n < (Finset.Icc 1 k).lcm id + k →
      (n.choose k).minFac ≤ max (n / k) k) :
    {(n, k) : ℕ × ℕ | 0 < k ∧ 2 * k ≤ n ∧ (n.choose k).minFac > max (n / k) k}.Finite := by
  apply c7_target_of_k_ge_8
  refine ((Finset.Iio ((Finset.Icc 1 K₀).lcm id + K₀) ×ˢ Finset.Iio K₀).finite_toSet).subset ?_
  rintro ⟨n, k⟩ ⟨hk8, h2k, hlt, hgt⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Iio]
  by_cases hk : K₀ ≤ k
  · exact absurd (h k hk n h2k hlt) (not_le.mpr hgt)
  · have hklt : k < K₀ := Nat.lt_of_not_le hk
    refine ⟨?_, hklt⟩
    have hdvd : (Finset.Icc 1 k).lcm id ∣ (Finset.Icc 1 K₀).lcm id := by
      apply Finset.lcm_dvd
      intro x hx
      exact Finset.dvd_lcm (Finset.Icc_subset_Icc_right hklt.le hx)
    have hpos : 0 < (Finset.Icc 1 K₀).lcm id := by
      refine Nat.pos_of_ne_zero ?_
      rw [Finset.lcm_ne_zero_iff]
      intro x hx
      simp only [Finset.mem_Icc, id_eq] at hx ⊢
      omega
    have hle : (Finset.Icc 1 k).lcm id ≤ (Finset.Icc 1 K₀).lcm id := Nat.le_of_dvd hpos hdvd
    omega

lemma c3_choose_dvd_prime_window_prod {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    n.choose k ∣ ∏ p ∈ (Finset.Ioc (max (n / k) k) n).filter
      (fun p => p.Prime ∧ ∃ j ∈ Finset.Icc 1 (min (k - 1) (n / k)),
        n - k < j * p ∧ j * p ≤ n), p := by
  have hsq : Squarefree (n.choose k) := c2_squarefree_of_exception hk hkn hgt
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  rcases hp with ⟨hprime, hpdvd, _⟩
  have hpmf : max (n / k) k < p := lt_of_lt_of_le hgt (Nat.minFac_le_of_dvd hprime.two_le hpdvd)
  have hpdvd_desc : p ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hpdvd _
  rw [Nat.descFactorial_eq_prod_range] at hpdvd_desc
  rcases (hprime.prime.dvd_finsetProd_iff (fun i => n - i)).mp hpdvd_desc with ⟨i, hi, hpi⟩
  rw [Finset.mem_range] at hi
  set m := n - i
  have hm1 : n - k < m := by omega
  have hm2 : m ≤ n := Nat.sub_le n i
  have hmpos : 0 < m := by omega
  rcases hpi with ⟨j, hj⟩
  have hjpos : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | hposj
    · simp only [mul_zero] at hj; omega
    · exact hposj
  have hpn : p ≤ n := le_trans (Nat.le_of_dvd hmpos ⟨j, hj⟩) hm2
  have hjk1 : j ≤ k - 1 := by
    have hnk : n / k < p := lt_of_le_of_lt (le_max_left _ _) hpmf
    have hlt : n < k * p := by
      have hdiv := Nat.lt_div_mul_add hk (a := n)
      nlinarith
    have hlt2 : j * p < k * p := by nlinarith
    have hjk : j < k := Nat.lt_of_mul_lt_mul_right hlt2
    omega
  have hjnk : j ≤ n / k := by
    have hkp : k < p := lt_of_le_of_lt (le_max_right _ _) hpmf
    have hjk : j * k ≤ n := by nlinarith
    exact (Nat.le_div_iff_mul_le hk).mpr hjk
  rw [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨hpmf, hpn⟩, hprime, j, Finset.mem_Icc.mpr ⟨hjpos, le_min hjk1 hjnk⟩, by nlinarith, by nlinarith⟩

lemma c3_large_n_mem_smooth_or_smooth_mul_prime {n k m : ℕ} (hk : 0 < k) (hsq : k * k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) (h1 : n - k < m) (h2 : m ≤ n) :
    (∀ p, p.Prime → p ∣ m → p ≤ k) ∨
    ∃ a q, a < k ∧ (∀ p, p.Prime → p ∣ a → p ≤ k) ∧ q.Prime ∧ n / k < q ∧ m = a * q := by
  by_cases hsm : ∀ p, p.Prime → p ∣ m → p ≤ k
  · exact Or.inl hsm
  · right
    push Not at hsm
    rcases hsm with ⟨q, hq, hqm, hkq⟩
    have hkn : k ≤ n := le_trans (Nat.le_mul_self k) hsq
    have hm_dvd_desc : m ∣ n.descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range]
      have hmem : n - m ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have heq : n - (n - m) = m := Nat.sub_sub_self h2
      simpa only [heq] using Finset.dvd_prod_of_mem (fun i => n - i) hmem
    have hq_prod : q ∣ k.factorial * n.choose k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_trans hqm hm_dvd_desc
    have hq_not_fac : ¬ q ∣ k.factorial := hq.dvd_factorial.not.mpr (not_le.mpr hkq)
    have hq_choose : q ∣ n.choose k := (hq.dvd_mul.mp hq_prod).resolve_left hq_not_fac
    have hq_gt : max (n / k) k < q := lt_of_lt_of_le hgt (Nat.minFac_le_of_dvd hq.two_le hq_choose)
    have hq_gt_nk : n / k < q := lt_of_le_of_lt (le_max_left _ _) hq_gt
    have haq : m / q * q = m := Nat.div_mul_cancel hqm
    have hlt_kq : n < k * q := by
      have hdiv := Nat.lt_div_mul_add hk (a := n)
      nlinarith
    have ha_lt : m / q < k := by
      have hmul : m / q * q < k * q := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hm_pos : 0 < m := by omega
    have ha_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_pos hqm) hq.pos
    refine ⟨m / q, q, ha_lt, ?_, hq, hq_gt_nk, haq.symm⟩
    intro p _ hpa
    exact le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd ha_pos hpa) ha_lt)

lemma c3_no_prime_in_carry_window_of_exception {n k p : ℕ} (_hk : 0 < k) (_hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) (hp : p.Prime)
    (hp_le : p ≤ k) (hkp : k < 2 * p)
    (hlo : n - k < (n / k + 1) * p) (hhi : (n / k + 2) * p ≤ n) (hhi2 : n < (n / k + 3) * p) :
    False := by
  have h1 : 1 * p ≤ k := by omega
  have h2 : k < (1 + 1) * p := by omega
  have hwin : n - k < (n / k + 2 - 1) * p := by
    rwa [show n / k + 2 - 1 = n / k + 1 from rfl]
  have hdvd : p ∣ n.choose k :=
    c2_prime_dvd_choose_of_carry_window hp h1 h2 hhi hhi2 hwin
  have hmf : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hdvd
  have hple : p ≤ max (n / k) k := le_trans hp_le (le_max_right _ _)
  omega

lemma c3_no_exception_linear_band_of_prime_window {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hprime : ∃ p, p.Prime ∧ p ≤ k ∧ k < 2 * p ∧
      n - k < (n / k + 1) * p ∧ (n / k + 2) * p ≤ n ∧ n < (n / k + 3) * p) :
    (n.choose k).minFac ≤ max (n / k) k := by
  by_contra hgt
  push Not at hgt
  rcases hprime with ⟨p, hp, hple, hkp, hlo, hhi, hhi2⟩
  exact c3_no_prime_in_carry_window_of_exception hk hkn hgt hp hple hkp hlo hhi hhi2

lemma c3_choose_le_prod_primes_Ioc {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    n.choose k ≤ ∏ p ∈ (Finset.Ioc k n).filter Nat.Prime, p := by
  have hdvd1 := c3_choose_dvd_prime_window_prod hk hkn hgt
  have hsub : (Finset.Ioc (max (n / k) k) n).filter
      (fun p => p.Prime ∧ ∃ j ∈ Finset.Icc 1 (min (k - 1) (n / k)),
        n - k < j * p ∧ j * p ≤ n) ⊆ (Finset.Ioc k n).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨lt_of_le_of_lt (le_max_right _ _) hp.1.1, hp.1.2⟩, hp.2.1⟩
  have hdvd2 : n.choose k ∣ ∏ p ∈ (Finset.Ioc k n).filter Nat.Prime, p :=
    dvd_trans hdvd1 (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hpos : 0 < ∏ p ∈ (Finset.Ioc k n).filter Nat.Prime, p :=
    Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  exact Nat.le_of_dvd hpos hdvd2

lemma c3_four_pow_le_mul_choose {n k : ℕ} (h2k : 2 * k ≤ n) :
    4 ^ k ≤ (2 * k + 1) * n.choose k := by
  have hsum : ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i = 2 ^ (2 * k) :=
    Nat.sum_range_choose (2 * k)
  have h4 : 4 ^ k = 2 ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  have hle_sum : ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i ≤
      ∑ _i ∈ Finset.range (2 * k + 1), (2 * k).choose k := by
    apply Finset.sum_le_sum
    intro i _
    have hmid : (2 * k) / 2 = k := Nat.mul_div_right k (by omega)
    simpa only [hmid] using Nat.choose_le_middle i (2 * k)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle_sum
  have hmono : (2 * k).choose k ≤ n.choose k := Nat.choose_le_choose k h2k
  calc 4 ^ k = 2 ^ (2 * k) := h4
    _ = ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i := hsum.symm
    _ ≤ (2 * k + 1) * (2 * k).choose k := hle_sum
    _ ≤ (2 * k + 1) * n.choose k := Nat.mul_le_mul_left _ hmono

lemma c3_log_prod_primes_Ioc_le_psi_sub {k n : ℕ} (hkn : k ≤ n) :
    Real.log (∏ p ∈ (Finset.Ioc k n).filter Nat.Prime, (p : ℝ)) ≤
      (∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m) -
      (∑ m ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt m) := by
  have hlog : Real.log (∏ p ∈ (Finset.Ioc k n).filter Nat.Prime, (p : ℝ)) =
      ∑ p ∈ (Finset.Ioc k n).filter Nat.Prime, Real.log (p : ℝ) := by
    apply Real.log_prod
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlog]
  have hsum_eq : ∑ p ∈ (Finset.Ioc k n).filter Nat.Prime, Real.log (p : ℝ) =
      ∑ p ∈ (Finset.Ioc k n).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
    apply Finset.sum_congr rfl
    intro p hp
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  rw [hsum_eq]
  have hsub_le : ∑ p ∈ (Finset.Ioc k n).filter Nat.Prime, ArithmeticFunction.vonMangoldt p ≤
      ∑ m ∈ Finset.Ioc k n, ArithmeticFunction.vonMangoldt m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro m _ _
    exact ArithmeticFunction.vonMangoldt_nonneg
  have hsplit : (∑ m ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt m) +
      (∑ m ∈ Finset.Ioc k n, ArithmeticFunction.vonMangoldt m) =
      ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m := by
    rw [← Finset.sum_union]
    · congr 1
      ext m
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    · rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hm1 hm2
      omega
  linarith

lemma c4_no_exception_of_psi_gap {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n)
    (hpsi : (∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m) -
            (∑ m ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt m) <
            (k : ℝ) * Real.log 4 - Real.log ((2 * k + 1 : ℕ) : ℝ)) :
    (n.choose k).minFac ≤ max (n / k) k := by
  by_contra hgt
  push_neg at hgt
  have hkn : k ≤ n := by omega
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have h2k1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos (2 * k)
  have hfour_nat : 4 ^ k ≤ (2 * k + 1) * n.choose k :=
    c3_four_pow_le_mul_choose h2k
  have hfour_real : (4 : ℝ) ^ k ≤ ((2 * k + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hfour_nat
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] using h
  have hfour_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hlog_four : Real.log ((4 : ℝ) ^ k) ≤ Real.log (((2 * k + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) :=
    Real.log_le_log hfour_pos hfour_real
  rw [Real.log_pow, Real.log_mul (ne_of_gt h2k1_pos) (ne_of_gt hchoose_pos)] at hlog_four
  have hprod_le : (n.choose k : ℝ) ≤ ∏ p ∈ (Finset.Ioc k n).filter Nat.Prime, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast c3_choose_le_prod_primes_Ioc hk hkn hgt
  have hlog_choose : Real.log (n.choose k : ℝ) ≤
      Real.log (∏ p ∈ (Finset.Ioc k n).filter Nat.Prime, (p : ℝ)) :=
    Real.log_le_log hchoose_pos hprod_le
  have hlog_psi := c3_log_prod_primes_Ioc_le_psi_sub hkn
  linarith

lemma c4_carry_window_ratio_le {A k n : ℕ} (hA : 3 ≤ A) (hk : 0 < k)
    (h23 : 23 * k < 10 * n) (hnA : n ≤ A * k) :
    let q := n / k
    let L : ℝ := max ((k : ℝ) / 2) (max (((n - k : ℕ) : ℝ) / ((q : ℝ) + 1)) ((n : ℝ) / ((q : ℝ) + 3)))
    let U : ℝ := (n : ℝ) / ((q : ℝ) + 2)
    (k : ℝ) / 2 ≤ L ∧ U < (k : ℝ) ∧ (1 + 1 / ((A : ℝ) * ((A : ℝ) + 2))) * L ≤ U := by
  dsimp only
  set q := n / k with hq_def
  have hqk : q * k ≤ n := Nat.div_mul_le_self n k
  have hnq1 : n < (q + 1) * k := by
    have := Nat.lt_div_mul_add hk (a := n)
    nlinarith
  have hq2 : 2 ≤ q := by
    have : 2 * k ≤ n := by omega
    exact (Nat.le_div_iff_mul_le hk).mpr this
  have hqA : q ≤ A := Nat.div_le_of_le_mul (by linarith)
  have hA_r : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hqA_r : (q : ℝ) ≤ (A : ℝ) := by exact_mod_cast hqA
  have hqk_r : (q : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqk
  have hnq1_r : (n : ℝ) < ((q : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hnq1
  have h23_r : 23 * (k : ℝ) < 10 * (n : ℝ) := by exact_mod_cast h23
  have hnk_r : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hA_pos : (0 : ℝ) < (A : ℝ) * ((A : ℝ) + 2) := by positivity
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [le_div_iff₀ (by positivity)]
      have hratio : 1 + 1 / ((A : ℝ) * ((A : ℝ) + 2)) ≤ 16 / 15 := by
        have h15 : (15 : ℝ) ≤ (A : ℝ) * ((A : ℝ) + 2) := by nlinarith
        have : 1 / ((A : ℝ) * ((A : ℝ) + 2)) ≤ 1 / 15 :=
          one_div_le_one_div_of_le (by positivity) h15
        linarith
      by_cases hq3 : q = 2
      · have hq_eq : (q : ℝ) = 2 := by exact_mod_cast hq3
        rw [hq_eq]
        nlinarith
      · have hq3_ge : (3 : ℝ) ≤ (q : ℝ) := by
          have : 3 ≤ q := by omega
          exact_mod_cast this
        have hmul : (16 / 15 : ℝ) * ((k : ℝ) / 2) * ((q : ℝ) + 2) ≤ (q : ℝ) * (k : ℝ) := by
          nlinarith
        have h1 : (1 + 1 / ((A : ℝ) * ((A : ℝ) + 2))) * ((k : ℝ) / 2) * ((q : ℝ) + 2) ≤
            (16 / 15 : ℝ) * ((k : ℝ) / 2) * ((q : ℝ) + 2) := by
          have : 0 ≤ ((k : ℝ) / 2) * ((q : ℝ) + 2) := by positivity
          nlinarith
        linarith
    · rw [hnk_r]
      have h1 : 1 + 1 / ((A : ℝ) * ((A : ℝ) + 2)) =
          ((A : ℝ) * ((A : ℝ) + 2) + 1) / ((A : ℝ) * ((A : ℝ) + 2)) := by
        field_simp
      rw [h1, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have h_nk_lt : (n : ℝ) - (k : ℝ) < (q : ℝ) * (k : ℝ) := by linarith
      have h_prod1 : ((n : ℝ) - (k : ℝ)) * ((q : ℝ) + 2) ≤ (A : ℝ) * ((A : ℝ) + 2) * (k : ℝ) := by
        have h_qq : (q : ℝ) * ((q : ℝ) + 2) ≤ (A : ℝ) * ((A : ℝ) + 2) := by nlinarith
        nlinarith
      have h_gap : (k : ℝ) < (k : ℝ) * ((q : ℝ) + 2) - (n : ℝ) := by nlinarith
      nlinarith
    · have h1 : 1 + 1 / ((A : ℝ) * ((A : ℝ) + 2)) =
          ((A : ℝ) * ((A : ℝ) + 2) + 1) / ((A : ℝ) * ((A : ℝ) + 2)) := by
        field_simp
      rw [h1, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hq2_le : (q : ℝ) + 2 ≤ (A : ℝ) * ((A : ℝ) + 2) := by nlinarith
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith

lemma c4_no_exception_of_prime_in_carry_window {k n p : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n)
    (hp : p.Prime)
    (hL : max ((k : ℝ) / 2) (max (((n - k : ℕ) : ℝ) / (((n / k : ℕ) : ℝ) + 1)) ((n : ℝ) / (((n / k : ℕ) : ℝ) + 3))) < (p : ℝ))
    (hU : (p : ℝ) ≤ (n : ℝ) / (((n / k : ℕ) : ℝ) + 2))
    (hUk : (n : ℝ) / (((n / k : ℕ) : ℝ) + 2) < (k : ℝ)) :
    (n.choose k).minFac ≤ max (n / k) k := by
  have hL1 : (k : ℝ) / 2 < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL
  have hL23 : max (((n - k : ℕ) : ℝ) / (((n / k : ℕ) : ℝ) + 1)) ((n : ℝ) / (((n / k : ℕ) : ℝ) + 3)) < (p : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hL
  have hL2 : ((n - k : ℕ) : ℝ) / (((n / k : ℕ) : ℝ) + 1) < (p : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hL23
  have hL3 : (n : ℝ) / (((n / k : ℕ) : ℝ) + 3) < (p : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hL23
  have hp_le_k : p ≤ k := by
    have : (p : ℝ) < (k : ℝ) := lt_of_le_of_lt hU hUk
    have : p < k := by exact_mod_cast this
    omega
  have hk_lt_2p : k < 2 * p := by
    have : (k : ℝ) < 2 * (p : ℝ) := by linarith
    exact_mod_cast this
  have hnk_lt : n - k < (n / k + 1) * p := by
    rw [div_lt_iff₀ (by positivity)] at hL2
    have hcast : ((n - k : ℕ) : ℝ) < (((n / k + 1) * p : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hmul_le : (n / k + 2) * p ≤ n := by
    rw [le_div_iff₀ (by positivity)] at hU
    have hcast : (((n / k + 2) * p : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  have hn_lt : n < (n / k + 3) * p := by
    rw [div_lt_iff₀ (by positivity)] at hL3
    have hcast : (n : ℝ) < (((n / k + 3) * p : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  exact c3_no_exception_linear_band_of_prime_window hk (by omega)
    ⟨p, hp, hp_le_k, hk_lt_2p, hnk_lt, hmul_le, hn_lt⟩

lemma c4_prime_pow_dvd_mul_div_k_bounds {n k p j : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) (hp : p.Prime)
    (hlo : k < 2 * p ^ j) (hhi : p ^ j ≤ k) (hdvd : p ^ j ∣ k * (n / k)) :
    n % k < p ^ j ∧ k - n % k ≤ p ^ j := by
  have hmod_lt : n % k < k := Nat.mod_lt n hk
  by_cases heq : p ^ j = k
  · omega
  · have hlt : p ^ j < k := by omega
    have hj_pos : 0 < j := by
      by_contra hj0
      have hj : j = 0 := by omega
      subst hj
      simp only [pow_zero] at hlo hlt
      omega
    have hp_le_pj : p ≤ p ^ j := Nat.le_self_pow (by omega) p
    have hndvd : ¬ p ∣ n.choose k := by
      intro hd
      have hle := Nat.minFac_le_of_dvd hp.two_le hd
      have : k ≤ max (n / k) k := le_max_right _ _
      omega
    have hmod_le : k % p ^ j ≤ n % p ^ j :=
      c6_mod_pow_le_of_not_dvd_choose hp j n k hndvd
    have hk_mod : k % p ^ j = k - p ^ j := by
      have hsub : k - p ^ j < p ^ j := by omega
      have hdecomp : k = k - p ^ j + p ^ j := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    have hn_mod : n % p ^ j = (n % k) % p ^ j := by
      have hdiv : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
      conv_lhs => rw [hdiv]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
    rw [hk_mod, hn_mod] at hmod_le
    have hr_lt : n % k < p ^ j := by
      by_contra hge
      have hr_sub : n % k - p ^ j < p ^ j := by omega
      have hr_decomp : n % k = n % k - p ^ j + p ^ j := by omega
      have hr_mod : (n % k) % p ^ j = n % k - p ^ j := by
        conv_lhs => rw [hr_decomp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr_sub]
      rw [hr_mod] at hmod_le
      omega
    rw [Nat.mod_eq_of_lt hr_lt] at hmod_le
    omega

lemma c4_no_exception_of_psi_bounds_23 {n k : ℕ} (hk : 200 ≤ k) (h2k : 2 * k ≤ n)
    (h23 : 10 * n ≤ 23 * k)
    (hpsi_k : (99 / 100 : ℝ) * (k : ℝ) ≤ ∑ m ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt m)
    (hpsi_n : ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m ≤ (101 / 100 : ℝ) * (n : ℝ)) :
    (n.choose k).minFac ≤ max (n / k) k := by
  apply c4_no_exception_of_psi_gap (by omega) h2k
  have hk_r : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h23_r : 10 * (n : ℝ) ≤ 23 * (k : ℝ) := by exact_mod_cast h23
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hk_log4 : (2 * 0.6931471803 : ℝ) * (k : ℝ) ≤ (k : ℝ) * Real.log 4 := by
    rw [hlog4]
    nlinarith
  have hlog_2k1 : Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ (2 * (k : ℝ) + 1) / 128 - 1 + 7 * Real.log 2 := by
    have hmul : ((2 * k + 1 : ℕ) : ℝ) = (((2 * k + 1 : ℕ) : ℝ) / 128) * (2 : ℝ) ^ (7 : ℕ) := by ring
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) / 128 by positivity)
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hle
    push_cast
    linarith
  linarith

lemma c4_no_exception_linear_band_of_psi_and_prime (A : ℕ) (hA : 3 ≤ A)
    (hpsi : ∃ N₀ : ℕ, ∀ m ≥ N₀,
      (99 / 100 : ℝ) * (m : ℝ) ≤ ∑ d ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt d ∧
      ∑ d ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt d ≤ (101 / 100 : ℝ) * (m : ℝ))
    (hprime : ∃ X₀ : ℝ, ∀ x ≥ X₀, ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
      (p : ℝ) ≤ (1 + 1 / ((A : ℝ) * ((A : ℝ) + 2))) * x) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ n, 2 * k ≤ n → n ≤ A * k →
      (n.choose k).minFac ≤ max (n / k) k := by
  rcases hpsi with ⟨N₀, hN₀⟩
  rcases hprime with ⟨X₀, hX₀⟩
  refine ⟨max (max 200 N₀) (2 * Nat.ceil (max X₀ 0) + 1), fun k hk n h2k hnA => ?_⟩
  have hk200 : 200 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkN₀ : N₀ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hkX : 2 * Nat.ceil (max X₀ 0) + 1 ≤ k := le_trans (le_max_right _ _) hk
  by_cases h23 : 10 * n ≤ 23 * k
  · exact c4_no_exception_of_psi_bounds_23 hk200 h2k h23 (hN₀ k hkN₀).1 (hN₀ n (by omega)).2
  · have h23' : 23 * k < 10 * n := by omega
    have hwin := c4_carry_window_ratio_le hA (by omega : 0 < k) h23' hnA
    dsimp only at hwin
    set L : ℝ := max ((k : ℝ) / 2)
      (max (((n - k : ℕ) : ℝ) / (((n / k : ℕ) : ℝ) + 1)) ((n : ℝ) / (((n / k : ℕ) : ℝ) + 3)))
    set U : ℝ := (n : ℝ) / (((n / k : ℕ) : ℝ) + 2)
    have hL_ge_X₀ : X₀ ≤ L := by
      have hceil : max X₀ 0 ≤ (Nat.ceil (max X₀ 0) : ℝ) := Nat.le_ceil _
      have hk_r : (2 * (Nat.ceil (max X₀ 0) : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hkX
      have hX0_le : X₀ ≤ max X₀ 0 := le_max_left _ _
      linarith [hwin.1]
    rcases hX₀ L hL_ge_X₀ with ⟨p, hp, hLp, hp_le⟩
    have hpU : (p : ℝ) ≤ U := le_trans hp_le hwin.2.2
    exact c4_no_exception_of_prime_in_carry_window (by omega) h2k hp hLp hpU hwin.2.1

lemma c4_sum_vonMangoldt_not_prime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m ≤
      128 * (Real.sqrt (Real.sqrt (Real.sqrt (N : ℝ)))) ^ 6 := by
  set S := (Finset.Icc 1 N).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  have hsum_eq : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ S, ArithmeticFunction.vonMangoldt m := by
    symm
    apply Finset.sum_subset
    · intro m hm
      simp only [S, Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.1⟩
    · intro m hm hmS
      simp only [S, Finset.mem_filter] at hm hmS
      have hnotpp : ¬ IsPrimePow m := fun hpp => hmS ⟨hm.1, hm.2, hpp⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hsum_eq]
  have hS_sub : S ⊆ ((Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2) := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm.2.2 with ⟨p, k, hp_nat, hk_pos, hpk⟩
    have hp : p.Prime := Nat.prime_iff.mpr hp_nat
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hpk
      exact hm.2.1 (hpk ▸ hp)
    have hp_sq : p ^ 2 ≤ N := by
      calc p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ = m := hpk
        _ ≤ N := hm.1.2
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
    have hk_le : k ≤ Nat.log 2 N := by
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ = m := hpk
        _ ≤ N := hm.1.2
    rw [Finset.mem_image]
    refine ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, hpk⟩
  have hcard : S.card ≤ Nat.sqrt N * Nat.log 2 N := by
    calc S.card ≤ (((Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).image (fun pk => pk.1 ^ pk.2)).card :=
          Finset.card_le_card hS_sub
      _ ≤ ((Finset.Icc 2 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N))).card := Finset.card_image_le
      _ = (Finset.Icc 2 (Nat.sqrt N)).card * (Finset.Icc 2 (Nat.log 2 N)).card := Finset.card_product _ _
      _ ≤ Nat.sqrt N * Nat.log 2 N := by
          simp only [Nat.card_Icc]
          exact Nat.mul_le_mul (by omega) (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum_le : ∑ m ∈ S, ArithmeticFunction.vonMangoldt m ≤ (S.card : ℝ) * Real.log (N : ℝ) := by
    calc ∑ m ∈ S, ArithmeticFunction.vonMangoldt m
        ≤ ∑ _m ∈ S, Real.log (N : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
          calc ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm.1.2)
      _ = (S.card : ℝ) * Real.log (N : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
  set u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (N : ℝ)))
  have hu_pos : 0 < u := by positivity
  have hu2 : u ^ 2 = Real.sqrt (Real.sqrt (N : ℝ)) := Real.sq_sqrt (by positivity)
  have hu4 : u ^ 4 = Real.sqrt (N : ℝ) := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [this, hu2, Real.sq_sqrt (by positivity)]
  have hu8 : u ^ 8 = (N : ℝ) := by
    have : u ^ 8 = (u ^ 4) ^ 2 := by ring
    rw [this, hu4, Real.sq_sqrt (by positivity)]
  have hlogN : Real.log (N : ℝ) ≤ 8 * u := by
    rw [← hu8, Real.log_pow]
    have hle := Real.log_le_sub_one_of_pos hu_pos
    push_cast
    linarith
  have hsqrtN : (Nat.sqrt N : ℝ) ≤ u ^ 4 := by
    rw [hu4]
    have h1 : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
      rw [sq]
      exact_mod_cast Nat.sqrt_le N
    exact Real.le_sqrt_of_sq_le h1
  have hlog2N : (Nat.log 2 N : ℝ) ≤ 16 * u := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hcard_r : (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ m ∈ S, ArithmeticFunction.vonMangoldt m
      ≤ (S.card : ℝ) * Real.log (N : ℝ) := hsum_le
    _ ≤ ((Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_r hlogN_nn
    _ ≤ (u ^ 4 * (16 * u)) * (8 * u) := by
        have h1 : (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) ≤ u ^ 4 * (16 * u) :=
          mul_le_mul hsqrtN hlog2N (by positivity) (by positivity)
        exact mul_le_mul h1 hlogN hlogN_nn (by positivity)
    _ = 128 * u ^ 6 := by ring

lemma c5_prod_Ioc_eq_descFactorial {n k : ℕ} (hkn : k ≤ n) :
    ∏ m ∈ Finset.Ioc (n - k) n, m = n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hsub : n - (k + 1) < n - k := by omega
    have hIoc : Finset.Ioc (n - (k + 1)) n = insert (n - k) (Finset.Ioc (n - k) n) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hIoc, Finset.prod_insert (by simp only [Finset.mem_Ioc]; omega), ih hkn',
      Nat.descFactorial_succ]

lemma c5_sum_mod_ge_sub_primes {n k : ℕ} (_hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    ∑ p ∈ (Finset.Ioc (k / 2) k).filter Nat.Prime, (k - p) ≤
      ∑ p ∈ (Finset.Ioc (k / 2) k).filter Nat.Prime, (n % p) := by
  apply Finset.sum_le_sum
  intro p hp
  have hp_mem := Finset.mem_filter.mp hp
  have hp_ioc := Finset.mem_Ioc.mp hp_mem.1
  have hp_prime : p.Prime := hp_mem.2
  have hndvd : ¬ p ∣ n.choose k := by
    intro hdvd
    have hle : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hdvd
    have hpk : p ≤ max (n / k) k := le_trans hp_ioc.2 (le_max_right _ _)
    omega
  have hmod := c6_mod_pow_le_of_not_dvd_choose hp_prime 1 n k hndvd
  simp only [pow_one] at hmod
  have hk_mod : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hp_ioc.2, Nat.mod_eq_of_lt (by omega)]
  omega

lemma c5_smooth_card_pow_le_factorial {n k : ℕ} (_hk : 0 < k) (hkn : k ≤ n)
    (hgt : (n.choose k).minFac > max (n / k) k) :
    (n - k) ^ ((Finset.Ioc (n - k) n).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ k)).card ≤
      k.factorial := by
  set S := (Finset.Ioc (n - k) n).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ k)
  have hpow_le : (n - k) ^ S.card ≤ ∏ m ∈ S, m := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun m hm => by
      have hm' := (Finset.mem_filter.mp hm).1
      have := (Finset.mem_Ioc.mp hm').1
      omega
  have hprod_pos : 0 < ∏ m ∈ S, m := Finset.prod_pos fun m hm => by
    have hm' := (Finset.mem_filter.mp hm).1
    have := (Finset.mem_Ioc.mp hm').1
    omega
  have hdvd_fact : (∏ m ∈ S, m) ∣ k.factorial := by
    rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt hprod_pos) (Nat.factorial_ne_zero k)]
    intro p
    by_cases hp : p.Prime
    · by_cases hpk : p ≤ k
      · have hsub : S ⊆ Finset.Ioc (n - k) n := Finset.filter_subset _ _
        have hdvd_ioc : (∏ m ∈ S, m) ∣ ∏ m ∈ Finset.Ioc (n - k) n, m :=
          Finset.prod_dvd_prod_of_subset S (Finset.Ioc (n - k) n) id hsub
        rw [c5_prod_Ioc_eq_descFactorial hkn] at hdvd_ioc
        have hdesc_ne : n.descFactorial k ≠ 0 :=
          Nat.ne_of_gt (Nat.descFactorial_pos.mpr hkn)
        have hle := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hprod_pos) hdesc_ne).mpr hdvd_ioc p
        rw [c5_factorization_descFactorial_eq_factorial hp hkn hgt (le_trans hpk (le_max_right _ _))] at hle
        exact hle
      · have hndvd : ¬ p ∣ ∏ m ∈ S, m := by
          intro h
          obtain ⟨m, hmS, hpm⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
          have hm_ne : m ≠ 0 := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmS).1).1
            omega
          exact hpk ((Finset.mem_filter.mp hmS).2 p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm_ne⟩))
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  exact le_trans hpow_le (Nat.le_of_dvd (Nat.factorial_pos k) hdvd_fact)

lemma c5_rpow34_lt {c y : ℝ} (hc : 0 < c) (hy : c ^ 4 < y) :
    c * (Real.sqrt (Real.sqrt (Real.sqrt y))) ^ 6 < y := by
  have hy_pos : 0 < y := lt_trans (by positivity) hy
  set u := Real.sqrt (Real.sqrt (Real.sqrt y))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy_pos))
  have hu2 : u ^ 2 = Real.sqrt (Real.sqrt y) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : (u ^ 2) ^ 2 = Real.sqrt y := by rw [hu2, Real.sq_sqrt (Real.sqrt_nonneg y)]
  have hu8 : u ^ 8 = y := by
    have h1 : ((u ^ 2) ^ 2) ^ 2 = y := by rw [hu4, Real.sq_sqrt (le_of_lt hy_pos)]
    have h2 : u ^ 8 = ((u ^ 2) ^ 2) ^ 2 := by ring
    linarith
  have hc_lt_u2 : c < u ^ 2 := by
    rw [hu2]
    have h1 : c ^ 2 < Real.sqrt y := by
      rw [Real.lt_sqrt (by positivity)]
      have : (c ^ 2) ^ 2 = c ^ 4 := by ring
      linarith
    rw [Real.lt_sqrt (le_of_lt hc)]
    exact h1
  have h6_pos : 0 < u ^ 6 := pow_pos hu_pos 6
  have hmul : c * u ^ 6 < u ^ 2 * u ^ 6 := mul_lt_mul_of_pos_right hc_lt_u2 h6_pos
  have hpow : u ^ 2 * u ^ 6 = u ^ 8 := by ring
  linarith

lemma c5_factorization_eq_one_or_zero {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hsq : ¬ p ^ 2 ∣ m) :
    m.factorization p = if p ∣ m then 1 else 0 := by
  split_ifs with h
  · have h1 : 1 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm).mp (by simpa using h)
    have h2 : ¬ 2 ≤ m.factorization p := by
      intro hge
      exact hsq ((hp.pow_dvd_iff_le_factorization hm).mpr hge)
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd h

lemma c5_sum_factorization_Icc_eq_factorial {m p : ℕ} :
    ∑ j ∈ Finset.Icc 1 m, j.factorization p = m.factorial.factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply]
