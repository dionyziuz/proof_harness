import Mathlib

/-!
# Erdős Problem #1108 Part (i) — `k`-th Powers in Finite Sums of Distinct Factorials: Non-`k`-Power Prefix Finiteness, Consecutive-Pair/Triple Exclusions, Lacunary Obstructions & `χ_3` Analytic Bounds (Standalone Verified Library)

Standalone Mathlib-only formalization of **117 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche (`1h 39m`) for **Erdős Problem #1108 Part (i)**:

> For each $k \ge 2$, does the set $A = \{\sum_{n \in S} n! : S \subset \mathbb{N} \text{ finite}\}$
> contain only finitely many $k$-th powers?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Effective Non-`k`-Power Prefix & Lacunary Finiteness (`c2_finite_insert_pow_of_non_pow_prefix`,
   `c2_finite_two_term_pow_of_min_le`, `c2_no_pow_of_lacunary_ge_two`):**
   Eliminates all fixed non-`k`-th-power prefixes effectively via `p`-adic valuations, closes bounded-min
   two-term sums, and rules out lacunary factorial sums.
2. **Consecutive-Pair & Triple `k`-th Power Closures (`c2_finite_consecutive_pairs_pow_of_three_le_k`,
   `c2_finite_consecutive_triples_pow_of_ne_three`):**
   Proves finiteness of consecutive factorial pairs for `k ≥ 3` and consecutive triples for `k ≠ 3`.
3. **Cubic Brocard & `χ_3` Dirichlet Character Bounds (`c3_toy_cube_mod3_prod_lt`,
   `c4_ramanujan_arith_bound`, `c4_prod_primes_le_four_pow`, `c5_abs_sum_chi3_log_div_le_one`,
   `c5_L3_lower_and_diff`).**
-/

set_option linter.unusedVariables false

lemma c1_factorial_dvd_sum (S : Finset ℕ) (m : ℕ) (hm : ∀ n ∈ S, m ≤ n) :
    m.factorial ∣ ∑ n ∈ S, n.factorial := by
  refine Finset.dvd_sum fun n hn => ?_
  exact Nat.factorial_dvd_factorial (hm n hn)

lemma c1_succ_mul_factorial_dvd_erase (S : Finset ℕ) (m : ℕ) (hm : ∀ n ∈ S, m ≤ n) :
    (m + 1) * m.factorial ∣ ∑ n ∈ S.erase m, n.factorial := by
  refine Finset.dvd_sum fun n hn => ?_
  have hmem : n ∈ S := Finset.mem_of_mem_erase hn
  have hne : n ≠ m := Finset.ne_of_mem_erase hn
  have hle : m + 1 ≤ n := by
    have := hm n hmem
    omega
  rw [← Nat.factorial_succ]
  exact Nat.factorial_dvd_factorial hle

lemma c1_sum_eq_factorial_mul_succ_add (S : Finset ℕ) (m : ℕ)
    (hmem : m ∈ S) (hm : ∀ n ∈ S, m ≤ n) :
    ∃ t : ℕ, ∑ n ∈ S, n.factorial = m.factorial * (1 + (m + 1) * t) := by
  rcases c1_succ_mul_factorial_dvd_erase S m hm with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [← Finset.add_sum_erase S Nat.factorial hmem, ht]
  ring

lemma c1_coprime_succ_div_factorial (S : Finset ℕ) (m : ℕ)
    (hmem : m ∈ S) (hm : ∀ n ∈ S, m ≤ n) :
    Nat.Coprime (m + 1) ((∑ n ∈ S, n.factorial) / m.factorial) := by
  rcases c1_sum_eq_factorial_mul_succ_add S m hmem hm with ⟨t, ht⟩
  rw [ht, Nat.mul_div_cancel_left _ (Nat.factorial_pos m)]
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd (m + 1) (1 + (m + 1) * t) ∣ m + 1 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (m + 1) (1 + (m + 1) * t) ∣ 1 + (m + 1) * t := Nat.gcd_dvd_right _ _
  have hd3 : Nat.gcd (m + 1) (1 + (m + 1) * t) ∣ (m + 1) * t := dvd_mul_of_dvd_left hd1 t
  have hd4 : Nat.gcd (m + 1) (1 + (m + 1) * t) ∣ 1 := (Nat.dvd_add_iff_left hd3).mpr hd2
  exact Nat.dvd_one.mp hd4

lemma c1_padicValNat_sum_eq_min (S : Finset ℕ) (m : ℕ)
    (hmem : m ∈ S) (hm : ∀ n ∈ S, m ≤ n) (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ m + 1) :
    padicValNat p (∑ n ∈ S, n.factorial) = padicValNat p m.factorial := by
  haveI : Fact p.Prime := ⟨hp⟩
  rcases c1_sum_eq_factorial_mul_succ_add S m hmem hm with ⟨t, ht⟩
  rw [ht, padicValNat.mul (Nat.factorial_ne_zero m) (by omega)]
  have hndvd : ¬ p ∣ 1 + (m + 1) * t := by
    intro h
    have hmul : p ∣ (m + 1) * t := dvd_mul_of_dvd_left hpdvd t
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hmul).mpr h
    exact hp.not_dvd_one h1
  rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

lemma c1_mod_truncation (S : Finset ℕ) (N M : ℕ) (hM : M ∣ N.factorial) :
    (∑ n ∈ S, n.factorial) % M = (∑ n ∈ S.filter (· < N), n.factorial) % M := by
  rw [← Finset.sum_filter_add_sum_filter_not S (· < N) Nat.factorial]
  have hdvd : M ∣ ∑ n ∈ S.filter (fun n => ¬ n < N), n.factorial := by
    refine Finset.dvd_sum fun n hn => ?_
    have hge : N ≤ n := Nat.le_of_not_lt (Finset.mem_filter.mp hn).2
    exact dvd_trans hM (Nat.factorial_dvd_factorial hge)
  rcases hdvd with ⟨t, ht⟩
  rw [ht, Nat.add_mul_mod_self_left]

lemma c1_no_pow_of_padic_val_one (x p k : ℕ)
    (hp : p.Prime) (hk : 2 ≤ k) (hd1 : p ∣ x) (hd2 : ¬ p ^ 2 ∣ x) :
    ∀ y : ℕ, x ≠ y ^ k := by
  intro y hxy
  rw [hxy] at hd1 hd2
  have hpy : p ∣ y := hp.dvd_of_dvd_pow hd1
  have hpk : p ^ k ∣ y ^ k := pow_dvd_pow_of_dvd hpy k
  have hp2 : p ^ 2 ∣ p ^ k := pow_dvd_pow p hk
  exact hd2 (dvd_trans hp2 hpk)

lemma c2_padicValNat_sum_eq_min (S : Finset ℕ) (m : ℕ)
    (hmem : m ∈ S) (hm : ∀ n ∈ S, m ≤ n) (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ m + 1) :
    padicValNat p (∑ n ∈ S, n.factorial) = padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  rcases c1_sum_eq_factorial_mul_succ_add S m hmem hm with ⟨t, ht⟩
  rw [ht, padicValNat.mul (Nat.factorial_ne_zero m) (by omega)]
  have hndvd : ¬ p ∣ 1 + (m + 1) * t := by
    intro h
    have hmul : p ∣ (m + 1) * t := dvd_mul_of_dvd_left hpdvd t
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hmul).mpr h
    exact hp.not_dvd_one h1
  rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

lemma c2_mod_four_ne_two_of_pow (x k y : ℕ) (hk : 2 ≤ k) (hpow : x = y ^ k) :
    x % 4 ≠ 2 := by
  intro hmod
  have h2 : 2 ∣ x := by omega
  have h4 : ¬ 2 ^ 2 ∣ x := by omega
  exact c1_no_pow_of_padic_val_one x 2 k Nat.prime_two hk h2 h4 y hpow

lemma c2_mod_nine_ne_three_or_six_of_pow (x k y : ℕ) (hk : 2 ≤ k) (hpow : x = y ^ k) :
    x % 9 ≠ 3 ∧ x % 9 ≠ 6 := by
  constructor <;> intro hmod
  · have h3 : 3 ∣ x := by omega
    have h9 : ¬ 3 ^ 2 ∣ x := by omega
    exact c1_no_pow_of_padic_val_one x 3 k Nat.prime_three hk h3 h9 y hpow
  · have h3 : 3 ∣ x := by omega
    have h9 : ¬ 3 ^ 2 ∣ x := by omega
    exact c1_no_pow_of_padic_val_one x 3 k Nat.prime_three hk h3 h9 y hpow

lemma c2_k_dvd_padicValNat_of_pow (S : Finset ℕ) (m : ℕ)
    (hmem : m ∈ S) (hm : ∀ n ∈ S, m ≤ n) (p k y : ℕ)
    (hp : p.Prime) (hpdvd : p ∣ m + 1)
    (hpow : ∑ n ∈ S, n.factorial = y ^ k) :
    k ∣ padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← c2_padicValNat_sum_eq_min S m hmem hm p hp hpdvd, hpow, padicValNat.pow y k]
  exact dvd_mul_right k _

lemma c2_padicValNat_factorial_of_lt_sq (p n : ℕ) (hp : p.Prime) (hlt : n < p ^ 2) :
    padicValNat p n.factorial = n / p := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hn : n = 0
  · subst hn
    simp
  · have hb : Nat.log p n < 2 := (Nat.log_lt_iff_lt_pow hp.one_lt hn).mpr hlt
    rw [padicValNat_factorial hb]
    simp [Finset.sum_Ico_succ_top]

lemma c3_no_pow_of_min_c_mul_prime_sub_one (S : Finset ℕ) (p c k : ℕ)
    (hp : p.Prime) (hc2 : 2 ≤ c) (hcp : c ≤ p) (hk : 2 ≤ k) (hndvd : ¬ k ∣ c - 1)
    (hmem : c * p - 1 ∈ S) (hm : ∀ n ∈ S, c * p - 1 ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hp2 : 2 ≤ p := hp.two_le
  have hcp_pos : 1 ≤ c * p := by nlinarith
  have hpdvd : p ∣ (c * p - 1) + 1 := by
    have : (c * p - 1) + 1 = c * p := by omega
    rw [this]
    exact dvd_mul_left p c
  have hkdvd : k ∣ padicValNat p (c * p - 1).factorial :=
    c2_k_dvd_padicValNat_of_pow S (c * p - 1) hmem hm p k y hp hpdvd hpow
  have hlt : c * p - 1 < p ^ 2 := by
    have hmul : c * p ≤ p * p := Nat.mul_le_mul_right p hcp
    rw [sq]
    omega
  rw [c2_padicValNat_factorial_of_lt_sq p (c * p - 1) hp hlt] at hkdvd
  have hdiv : (c * p - 1) / p = c - 1 := by
    have h1 : (c - 1) * p ≤ c * p - 1 := by
      rw [Nat.sub_mul, one_mul]
      omega
    have h2 : c * p - 1 < c * p := by omega
    have hle : c - 1 ≤ (c * p - 1) / p := (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hlt' : (c * p - 1) / p < c := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
    omega
  rw [hdiv] at hkdvd
  exact hndvd hkdvd

lemma c2_no_pow_of_min_two_mul_prime_sub_one (S : Finset ℕ) (p k : ℕ)
    (hp : p.Prime) (hk : 2 ≤ k)
    (hmem : 2 * p - 1 ∈ S) (hm : ∀ n ∈ S, 2 * p - 1 ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  have hndvd : ¬ k ∣ 2 - 1 := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  exact c3_no_pow_of_min_c_mul_prime_sub_one S p 2 k hp (by omega) hp.two_le hk hndvd hmem hm

lemma c2_no_pow_of_min_three_mul_prime_sub_one (S : Finset ℕ) (p k : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 3 ≤ k)
    (hmem : 3 * p - 1 ∈ S) (hm : ∀ n ∈ S, 3 * p - 1 ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  have hndvd : ¬ k ∣ 3 - 1 := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  exact c3_no_pow_of_min_c_mul_prime_sub_one S p 3 k hp (by omega) hp3 (by omega) hndvd hmem hm

lemma c2_factorial_ne_pow_of_two_le (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∀ y : ℕ, n.factorial ≠ y ^ k := by
  intro y hpow
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p ≤ n := by omega
  have hlt2p : n < 2 * p := by omega
  have hd1 : p ∣ n.factorial := hp.dvd_factorial.mpr hpn
  have hd2 : ¬ p ^ 2 ∣ n.factorial := by
    have : Fact p.Prime := ⟨hp⟩
    intro hsq
    have hval : 2 ≤ padicValNat p n.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp hsq
    have hlt_sq : n < p ^ 2 := by
      have hp2 : 2 ≤ p := hp.two_le
      have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
      rw [sq]
      omega
    rw [c2_padicValNat_factorial_of_lt_sq p n hp hlt_sq] at hval
    have hdiv : n / p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  exact c1_no_pow_of_padic_val_one n.factorial p k hp hk hd1 hd2 y hpow

lemma c3_finite_singletons_pow (k : ℕ) (hk : 2 ≤ k) :
    {a : ℕ | (∃ n : ℕ, a = n.factorial) ∧ ∃ m : ℕ, m ^ k = a}.Finite := by
  refine (Set.finite_singleton 1).subset ?_
  intro a ha
  rcases ha with ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  simp only [Set.mem_singleton_iff]
  by_cases hn : n < 2
  · interval_cases n <;> simp
  · exfalso
    exact c2_factorial_ne_pow_of_two_le n k (by omega) hk m hm.symm

lemma c3_no_pow_of_min_two_not_three (S : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (h2 : 2 ∈ S) (h3 : 3 ∉ S) (hm : ∀ n ∈ S, 2 ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hmod := c1_mod_truncation S 4 4 (by decide)
  have hfilt : S.filter (· < 4) = {2} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hnS, hn4⟩
      have hn2 := hm n hnS
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl
      · rfl
      · exact absurd hnS h3
    · rintro rfl
      exact ⟨h2, by omega⟩
  rw [hfilt, Finset.sum_singleton] at hmod
  exact c2_mod_four_ne_two_of_pow (∑ n ∈ S, n.factorial) k y hk hpow (by simpa using hmod)

lemma c4_no_pow_of_not_dvd_padicValNat (x p k : ℕ)
    (hp : p.Prime) (hndvd : ¬ k ∣ padicValNat p x) :
    ∀ y : ℕ, x ≠ y ^ k := by
  intro y hxy
  have : Fact p.Prime := ⟨hp⟩
  rw [hxy, padicValNat.pow y k] at hndvd
  exact hndvd (dvd_mul_right k _)

lemma c4_padicValNat_sum_eq_min_of_gap (S : Finset ℕ) (m p : ℕ)
    (hmem : m ∈ S) (hm : ∀ n ∈ S, m ≤ n) (hp : p.Prime)
    (hgap : ∀ n ∈ S.erase m, p * (m / p + 1) ≤ n) :
    padicValNat p (∑ n ∈ S, n.factorial) = padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  set q := p * (m / p + 1) with hq_def
  have hp_pos : 0 < p := hp.pos
  have hmq : m < q := by
    have hdiv := Nat.div_add_mod m p
    have hmod := Nat.mod_lt m hp_pos
    rw [hq_def, mul_add, mul_one]
    omega
  have hdvd_erase : p * m.factorial ∣ ∑ n ∈ S.erase m, n.factorial := by
    refine Finset.dvd_sum fun n hn => ?_
    have hqn : q ≤ n := hgap n hn
    have hq_pos : 1 ≤ q := by omega
    have hmf : m.factorial ∣ (q - 1).factorial := Nat.factorial_dvd_factorial (by omega)
    have hqf : q.factorial = q * (q - 1).factorial := by
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have hpmf : p * m.factorial ∣ q.factorial := by
      rw [hqf]
      exact mul_dvd_mul (dvd_mul_right p (m / p + 1)) hmf
    exact dvd_trans hpmf (Nat.factorial_dvd_factorial hqn)
  rcases hdvd_erase with ⟨t, ht⟩
  have hsum : ∑ n ∈ S, n.factorial = m.factorial * (1 + p * t) := by
    rw [← Finset.add_sum_erase S Nat.factorial hmem, ht]
    ring
  rw [hsum, padicValNat.mul (Nat.factorial_ne_zero m) (by omega)]
  have hndvd : ¬ p ∣ 1 + p * t := by
    intro h
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_right p t)).mpr h
    exact hp.not_dvd_one h1
  rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

lemma c4_k_dvd_padicValNat_of_gap (S : Finset ℕ) (m p k y : ℕ)
    (hmem : m ∈ S) (hm : ∀ n ∈ S, m ≤ n) (hp : p.Prime)
    (hgap : ∀ n ∈ S.erase m, p * (m / p + 1) ≤ n)
    (hpow : ∑ n ∈ S, n.factorial = y ^ k) :
    k ∣ padicValNat p m.factorial := by
  by_contra hndvd
  rw [← c4_padicValNat_sum_eq_min_of_gap S m p hmem hm hp hgap] at hndvd
  exact c4_no_pow_of_not_dvd_padicValNat (∑ n ∈ S, n.factorial) p k hp hndvd y hpow

lemma c4_exists_lt_two_mul_min_of_pow (S : Finset ℕ) (m k y : ℕ)
    (hm2 : 2 ≤ m) (hk : 2 ≤ k) (hmem : m ∈ S) (hm : ∀ n ∈ S, m ≤ n)
    (hpow : ∑ n ∈ S, n.factorial = y ^ k) :
    ∃ n ∈ S, m < n ∧ n < 2 * m := by
  by_contra hnone
  push_neg at hnone
  have hgap2m : ∀ n ∈ S.erase m, 2 * m ≤ n := by
    intro n hn
    have hmem' := Finset.mem_of_mem_erase hn
    have hne := Finset.ne_of_mem_erase hn
    have hle := hm n hmem'
    exact hnone n hmem' (by omega)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have hpm : p ≤ m := by omega
  have hlt2p : m < 2 * p := by omega
  have hdiv : m / p = 1 := by
    have h1 : 1 ≤ m / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have h2 : m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hgap : ∀ n ∈ S.erase m, p * (m / p + 1) ≤ n := by
    intro n hn
    have := hgap2m n hn
    rw [hdiv]
    omega
  have hkdvd : k ∣ padicValNat p m.factorial :=
    c4_k_dvd_padicValNat_of_gap S m p k y hmem hm hp hgap hpow
  have hlt_sq : m < p ^ 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    rw [sq]
    omega
  rw [c2_padicValNat_factorial_of_lt_sq p m hp hlt_sq, hdiv] at hkdvd
  have hk1 : k ≤ 1 := Nat.le_of_dvd (by omega) hkdvd
  omega

lemma c4_pair_sum_lt_two_mul_of_pow (a b k y : ℕ)
    (ha : 2 ≤ a) (hab : a < b) (hk : 2 ≤ k)
    (hpow : a.factorial + b.factorial = y ^ k) :
    b < 2 * a := by
  have hne : a ≠ b := by omega
  have hsum : ∑ n ∈ ({a, b} : Finset ℕ), n.factorial = y ^ k := by
    rw [Finset.sum_pair hne]
    exact hpow
  have hmin : ∀ n ∈ ({a, b} : Finset ℕ), a ≤ n := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> omega
  obtain ⟨n, hnS, han, hn2a⟩ :=
    c4_exists_lt_two_mul_min_of_pow {a, b} a k y ha hk (by simp) hmin hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnS
  rcases hnS with rfl | rfl
  · omega
  · exact hn2a

lemma c4_mod_four_ne_three_of_even_pow (x k y : ℕ)
    (heven : 2 ∣ k) (hpow : x = y ^ k) :
    x % 4 ≠ 3 := by
  rcases heven with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul, sq]
  set z := y ^ t
  have hmod : (z * z) % 4 = ((z % 4) * (z % 4)) % 4 := by
    rw [Nat.mul_mod]
  rw [hmod]
  have hz : z % 4 < 4 := Nat.mod_lt z (by omega)
  interval_cases (z % 4) <;> decide

lemma c4_mod_eight_of_even_pow (x k y : ℕ)
    (heven : 2 ∣ k) (hpow : x = y ^ k) :
    x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 4 := by
  rcases heven with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul, sq]
  set z := y ^ t
  have hmod : (z * z) % 8 = ((z % 8) * (z % 8)) % 8 := by
    rw [Nat.mul_mod]
  rw [hmod]
  have hz : z % 8 < 8 := Nat.mod_lt z (by omega)
  interval_cases (z % 8) <;> decide

lemma c4_mod_nine_of_three_dvd_pow (x k y : ℕ)
    (h3 : 3 ∣ k) (hpow : x = y ^ k) :
    x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 8 := by
  rcases h3 with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul]
  set z := y ^ t
  have hmod : (z ^ 3) % 9 = ((z % 9) ^ 3) % 9 := by
    rw [Nat.pow_mod]
  rw [hmod]
  have hz : z % 9 < 9 := Nat.mod_lt z (by omega)
  interval_cases (z % 9) <;> decide

lemma c4_mod_seven_of_three_dvd_pow (x k y : ℕ)
    (h3 : 3 ∣ k) (hpow : x = y ^ k) :
    x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 6 := by
  rcases h3 with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul]
  set z := y ^ t
  have hmod : (z ^ 3) % 7 = ((z % 7) ^ 3) % 7 := by
    rw [Nat.pow_mod]
  rw [hmod]
  have hz : z % 7 < 7 := Nat.mod_lt z (by omega)
  interval_cases (z % 7) <;> decide

lemma c5_consecutive_pair_ne_pow_of_three_le_k (m k : ℕ) (hm : 3 ≤ m) (hk : 3 ≤ k) :
    ∀ y : ℕ, m.factorial + (m + 1).factorial ≠ y ^ k := by
  intro y hpow
  by_cases hm3 : m = 3
  · subst hm3
    have hval : Nat.factorial 3 + Nat.factorial (3 + 1) = 30 := by decide
    rw [hval] at hpow
    exact c1_no_pow_of_padic_val_one 30 2 k Nat.prime_two (by omega) (by decide) (by decide) y hpow
  · have hm4 : 4 ≤ m := by omega
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
    have hp3 : 3 ≤ p := by omega
    have hpm : p ≤ m := by omega
    have hlt2p : m < 2 * p := by omega
    have hlt_sq : m < p ^ 2 := by
      have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
      rw [sq]
      omega
    have hfact_eq : m.factorial + (m + 1).factorial = m.factorial * (m + 2) := by
      rw [Nat.factorial_succ]
      ring
    have : Fact p.Prime := ⟨hp⟩
    have hv_m : padicValNat p m.factorial = 1 := by
      rw [c2_padicValNat_factorial_of_lt_sq p m hp hlt_sq]
      have h1 : 1 ≤ m / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have h2 : m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    have hv_m2 : padicValNat p (m + 2) ≤ 1 := by
      by_contra hge
      have h2le : 2 ≤ padicValNat p (m + 2) := by omega
      have hdvd : p ^ 2 ∣ m + 2 := (padicValNat_dvd_iff_le (by omega)).mpr h2le
      have hle_m2 : p ^ 2 ≤ m + 2 := Nat.le_of_dvd (by omega) hdvd
      have h3p : 3 * p ≤ p ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right p hp3
      omega
    have hv_sum : padicValNat p (m.factorial + (m + 1).factorial) =
        1 + padicValNat p (m + 2) := by
      rw [hfact_eq, padicValNat.mul (Nat.factorial_ne_zero m) (by omega), hv_m]
    have hndvd : ¬ k ∣ padicValNat p (m.factorial + (m + 1).factorial) := by
      rw [hv_sum]
      intro hd
      have hle_k : k ≤ 1 + padicValNat p (m + 2) := Nat.le_of_dvd (by omega) hd
      omega
    exact c4_no_pow_of_not_dvd_padicValNat _ p k hp hndvd y hpow

lemma c5_consecutive_pair_ne_pow_of_odd (m k : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) (hk : 2 ≤ k) :
    ∀ y : ℕ, m.factorial + (m + 1).factorial ≠ y ^ k := by
  intro y hpow
  by_cases hm3 : m = 3
  · subst hm3
    have hval : Nat.factorial 3 + Nat.factorial (3 + 1) = 30 := by decide
    rw [hval] at hpow
    exact c1_no_pow_of_padic_val_one 30 2 k Nat.prime_two hk (by decide) (by decide) y hpow
  · have hm5 : 5 ≤ m := by omega
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
    have hp3 : 3 ≤ p := by omega
    have hpm : p ≤ m := by omega
    have hlt2p : m < 2 * p := by omega
    have hlt_sq : m < p ^ 2 := by
      have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp.two_le
      rw [sq]
      omega
    have hfact_eq : m.factorial + (m + 1).factorial = m.factorial * (m + 2) := by
      rw [Nat.factorial_succ]
      ring
    have : Fact p.Prime := ⟨hp⟩
    have hv_m : padicValNat p m.factorial = 1 := by
      rw [c2_padicValNat_factorial_of_lt_sq p m hp hlt_sq]
      have h1 : 1 ≤ m / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have h2 : m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    have hndvd_m2 : ¬ p ∣ m + 2 := by
      rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro hc0; subst hc0; omega
      have hc1 : c ≠ 1 := by
        intro hc1; subst hc1; omega
      have hc2 : c ≠ 2 := by
        intro hc2; subst hc2; omega
      have hc3 : 3 ≤ c := by omega
      have h3p : 3 * p ≤ p * c := by
        rw [mul_comm p c]
        exact Nat.mul_le_mul_right p hc3
      omega
    have hv_sum : padicValNat p (m.factorial + (m + 1).factorial) = 1 := by
      rw [hfact_eq, padicValNat.mul (Nat.factorial_ne_zero m) (by omega), hv_m,
          padicValNat.eq_zero_of_not_dvd hndvd_m2, add_zero]
    have hndvd : ¬ k ∣ padicValNat p (m.factorial + (m + 1).factorial) := by
      rw [hv_sum]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    exact c4_no_pow_of_not_dvd_padicValNat _ p k hp hndvd y hpow

lemma c5_prime_pow_dvd_mul_factorial (p r : ℕ) (hp : 1 ≤ p) :
    p ^ r ∣ (r * p).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : (r + 1) * p = (r * p + p - 1) + 1 := by
      rw [add_mul, one_mul]
      omega
    have hle : r * p ≤ r * p + p - 1 := by omega
    have h1 : p ∣ (r + 1) * p := dvd_mul_left p (r + 1)
    have h2 : p ^ r ∣ (r * p + p - 1).factorial :=
      dvd_trans ih (Nat.factorial_dvd_factorial hle)
    rw [pow_succ, hstep, Nat.factorial_succ, mul_comm (p ^ r) p]
    rw [← hstep]
    exact mul_dvd_mul h1 h2

lemma c5_no_pow_of_prime_sq_truncation (S : Finset ℕ) (p k : ℕ)
    (hp : p.Prime) (hk : 2 ≤ k)
    (hd1 : p ∣ ∑ n ∈ S.filter (· < 2 * p), n.factorial)
    (hd2 : ¬ p ^ 2 ∣ ∑ n ∈ S.filter (· < 2 * p), n.factorial) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hM : p ^ 2 ∣ (2 * p).factorial := c5_prime_pow_dvd_mul_factorial p 2 hp.one_le
  have hmod := c1_mod_truncation S (2 * p) (p ^ 2) hM
  have hp2_dvd : p ∣ p ^ 2 := by
    rw [sq]
    exact dvd_mul_right p p
  have hs1 : p ∣ ∑ n ∈ S, n.factorial := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmod_p : (∑ n ∈ S, n.factorial) % p = (∑ n ∈ S.filter (· < 2 * p), n.factorial) % p := by
      have h1 : (∑ n ∈ S, n.factorial) % p = ((∑ n ∈ S, n.factorial) % p ^ 2) % p :=
        (Nat.mod_mod_of_dvd _ hp2_dvd).symm
      have h2 : (∑ n ∈ S.filter (· < 2 * p), n.factorial) % p =
          ((∑ n ∈ S.filter (· < 2 * p), n.factorial) % p ^ 2) % p :=
        (Nat.mod_mod_of_dvd _ hp2_dvd).symm
      rw [h1, h2, hmod]
    rw [hmod_p, ← Nat.dvd_iff_mod_eq_zero]
    exact hd1
  have hs2 : ¬ p ^ 2 ∣ ∑ n ∈ S, n.factorial := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
    exact hd2
  exact c1_no_pow_of_padic_val_one _ p k hp hk hs1 hs2 y hpow

lemma c5_sum_range_factorial_le_two_mul (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), n.factorial ≤ 2 * M.factorial := by
  induction M with
  | zero => decide
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases hM : M = 0
    · subst hM; decide
    · have h2le : 2 ≤ M + 1 := by omega
      have hle : 2 * M.factorial ≤ (M + 1).factorial := by
        rw [Nat.factorial_succ]
        exact Nat.mul_le_mul_right M.factorial h2le
      omega

lemma c5_sum_factorial_sandwich (S : Finset ℕ) (M : ℕ)
    (hmem : M ∈ S) (hmax : ∀ n ∈ S, n ≤ M) :
    M.factorial ≤ ∑ n ∈ S, n.factorial ∧ ∑ n ∈ S, n.factorial ≤ 2 * M.factorial := by
  constructor
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  · have hsub : S ⊆ Finset.range (M + 1) := by
      intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax n hn))
    calc ∑ n ∈ S, n.factorial
        ≤ ∑ n ∈ Finset.range (M + 1), n.factorial :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 * M.factorial := c5_sum_range_factorial_le_two_mul M

lemma c6_finite_consecutive_pairs_pow_of_three_le (k : ℕ) (hk : 3 ≤ k) :
    {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial) ∧ ∃ y : ℕ, y ^ k = a}.Finite := by
  refine (Set.finite_singleton 8).subset ?_
  intro a ha
  rcases ha with ⟨⟨m, rfl⟩, ⟨y, hy⟩⟩
  simp only [Set.mem_singleton_iff]
  by_cases hm : m < 3
  · interval_cases m
    · exfalso
      have h2 : Nat.factorial 0 + Nat.factorial (0 + 1) = 2 := by decide
      rw [h2] at hy
      exact c1_no_pow_of_padic_val_one 2 2 k Nat.prime_two (by omega) (by decide) (by decide) y hy.symm
    · exfalso
      have h3 : Nat.factorial 1 + Nat.factorial (1 + 1) = 3 := by decide
      rw [h3] at hy
      exact c1_no_pow_of_padic_val_one 3 3 k Nat.prime_three (by omega) (by decide) (by decide) y hy.symm
    · decide
  · exfalso
    exact c5_consecutive_pair_ne_pow_of_three_le_k m k (by omega) hk y hy.symm

lemma c6_no_pow_of_zero_one_not_two_not_three (S : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (h2 : 2 ∉ S) (h3 : 3 ∉ S) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hmod := c1_mod_truncation S 4 4 (by decide)
  have hfilt : S.filter (· < 4) = {0, 1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hnS, hn4⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exact absurd hnS h2
      · exact absurd hnS h3
    · rintro (rfl | rfl)
      · exact ⟨h0, by omega⟩
      · exact ⟨h1, by omega⟩
  rw [hfilt, Finset.sum_pair (by decide)] at hmod
  exact c2_mod_four_ne_two_of_pow (∑ n ∈ S, n.factorial) k y hk hpow (by simpa using hmod)

lemma c6_mod_five_of_even_pow (x k y : ℕ)
    (heven : 2 ∣ k) (hpow : x = y ^ k) :
    x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 4 := by
  rcases heven with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul, sq]
  set z := y ^ t
  have hmod : (z * z) % 5 = ((z % 5) * (z % 5)) % 5 := by
    rw [Nat.mul_mod]
  rw [hmod]
  have hz : z % 5 < 5 := Nat.mod_lt z (by omega)
  interval_cases (z % 5) <;> decide

lemma c6_no_even_pow_of_min_one_two_not_three (S : Finset ℕ) (k : ℕ) (heven : 2 ∣ k)
    (h0 : 0 ∉ S) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (h3 : 3 ∉ S) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hmod := c1_mod_truncation S 4 4 (by decide)
  have hfilt : S.filter (· < 4) = {1, 2} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hnS, hn4⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact absurd hnS h0
      · left; rfl
      · right; rfl
      · exact absurd hnS h3
    · rintro (rfl | rfl)
      · exact ⟨h1, by omega⟩
      · exact ⟨h2, by omega⟩
  rw [hfilt, Finset.sum_pair (by decide)] at hmod
  exact c4_mod_four_ne_three_of_even_pow (∑ n ∈ S, n.factorial) k y heven hpow (by simpa using hmod)

lemma c7_mod_sixteen_of_even_pow (x k y : ℕ)
    (heven : 2 ∣ k) (hpow : x = y ^ k) :
    x % 16 = 0 ∨ x % 16 = 1 ∨ x % 16 = 4 ∨ x % 16 = 9 := by
  rcases heven with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul, sq]
  set z := y ^ t
  have hmod : (z * z) % 16 = ((z % 16) * (z % 16)) % 16 := by
    rw [Nat.mul_mod]
  rw [hmod]
  have hz : z % 16 < 16 := Nat.mod_lt z (by omega)
  interval_cases (z % 16) <;> decide

lemma c7_mod_sixteen_of_four_dvd_pow (x k y : ℕ)
    (h4 : 4 ∣ k) (hpow : x = y ^ k) :
    x % 16 = 0 ∨ x % 16 = 1 := by
  rcases h4 with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul]
  set z := y ^ t
  have hmod : (z ^ 4) % 16 = ((z % 16) ^ 4) % 16 := by
    rw [Nat.pow_mod]
  rw [hmod]
  have hz : z % 16 < 16 := Nat.mod_lt z (by omega)
  interval_cases (z % 16) <;> decide

lemma c7_mod_twentyfive_of_pow (x k y : ℕ) (hk : 2 ≤ k) (hpow : x = y ^ k) :
    x % 25 ≠ 5 ∧ x % 25 ≠ 10 ∧ x % 25 ≠ 15 ∧ x % 25 ≠ 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hmod
  · have h5 : 5 ∣ x := by omega
    have h25 : ¬ 5 ^ 2 ∣ x := by omega
    exact c1_no_pow_of_padic_val_one x 5 k Nat.prime_five hk h5 h25 y hpow
  · have h5 : 5 ∣ x := by omega
    have h25 : ¬ 5 ^ 2 ∣ x := by omega
    exact c1_no_pow_of_padic_val_one x 5 k Nat.prime_five hk h5 h25 y hpow
  · have h5 : 5 ∣ x := by omega
    have h25 : ¬ 5 ^ 2 ∣ x := by omega
    exact c1_no_pow_of_padic_val_one x 5 k Nat.prime_five hk h5 h25 y hpow
  · have h5 : 5 ∣ x := by omega
    have h25 : ¬ 5 ^ 2 ∣ x := by omega
    exact c1_no_pow_of_padic_val_one x 5 k Nat.prime_five hk h5 h25 y hpow

lemma c7_mod_seven_of_even_pow (x k y : ℕ)
    (heven : 2 ∣ k) (hpow : x = y ^ k) :
    x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4 := by
  rcases heven with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul, sq]
  set z := y ^ t
  have hmod : (z * z) % 7 = ((z % 7) * (z % 7)) % 7 := by
    rw [Nat.mul_mod]
  rw [hmod]
  have hz : z % 7 < 7 := Nat.mod_lt z (by omega)
  interval_cases (z % 7) <;> decide

lemma c7_mod_eleven_of_five_dvd_pow (x k y : ℕ)
    (h5 : 5 ∣ k) (hpow : x = y ^ k) :
    x % 11 = 0 ∨ x % 11 = 1 ∨ x % 11 = 10 := by
  rcases h5 with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul]
  set z := y ^ t
  have hmod : (z ^ 5) % 11 = ((z % 11) ^ 5) % 11 := by
    rw [Nat.pow_mod]
  rw [hmod]
  have hz : z % 11 < 11 := Nat.mod_lt z (by omega)
  interval_cases (z % 11) <;> decide

lemma c7_mod_thirteen_of_three_dvd_pow (x k y : ℕ)
    (h3 : 3 ∣ k) (hpow : x = y ^ k) :
    x % 13 = 0 ∨ x % 13 = 1 ∨ x % 13 = 5 ∨ x % 13 = 8 ∨ x % 13 = 12 := by
  rcases h3 with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul]
  set z := y ^ t
  have hmod : (z ^ 3) % 13 = ((z % 13) ^ 3) % 13 := by
    rw [Nat.pow_mod]
  rw [hmod]
  have hz : z % 13 < 13 := Nat.mod_lt z (by omega)
  interval_cases (z % 13) <;> decide

lemma c7_mod_thirteen_of_four_dvd_pow (x k y : ℕ)
    (h4 : 4 ∣ k) (hpow : x = y ^ k) :
    x % 13 = 0 ∨ x % 13 = 1 ∨ x % 13 = 3 ∨ x % 13 = 9 := by
  rcases h4 with ⟨t, rfl⟩
  rw [hpow, mul_comm, pow_mul]
  set z := y ^ t
  have hmod : (z ^ 4) % 13 = ((z % 13) ^ 4) % 13 := by
    rw [Nat.pow_mod]
  rw [hmod]
  have hz : z % 13 < 13 := Nat.mod_lt z (by omega)
  interval_cases (z % 13) <;> decide

lemma c7_no_pow_of_min_three (S : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (h3 : 3 ∈ S) (hm : ∀ n ∈ S, 3 ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k :=
  c2_no_pow_of_min_two_mul_prime_sub_one S 2 k Nat.prime_two hk h3 hm

lemma c7_no_pow_of_min_five (S : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (h5 : 5 ∈ S) (hm : ∀ n ∈ S, 5 ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k :=
  c2_no_pow_of_min_two_mul_prime_sub_one S 3 k Nat.prime_three hk h5 hm

lemma c7_no_pow_of_zero_one_two_three (S : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (h3 : 3 ∈ S) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hmod := c1_mod_truncation S 4 4 (by decide)
  have hfilt : S.filter (· < 4) = {0, 1, 2, 3} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨_, hn4⟩
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨h0, by omega⟩
      · exact ⟨h1, by omega⟩
      · exact ⟨h2, by omega⟩
      · exact ⟨h3, by omega⟩
  rw [hfilt] at hmod
  have hsum : (∑ n ∈ ({0, 1, 2, 3} : Finset ℕ), n.factorial) % 4 = 2 := by decide
  rw [hsum] at hmod
  exact c2_mod_four_ne_two_of_pow (∑ n ∈ S, n.factorial) k y hk hpow hmod

lemma c7_no_even_pow_of_zero_not_one_two_not_three (S : Finset ℕ) (k : ℕ) (heven : 2 ∣ k)
    (h0 : 0 ∈ S) (h1 : 1 ∉ S) (h2 : 2 ∈ S) (h3 : 3 ∉ S) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hmod := c1_mod_truncation S 4 4 (by decide)
  have hfilt : S.filter (· < 4) = {0, 2} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hnS, hn4⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · left; rfl
      · exact absurd hnS h1
      · right; rfl
      · exact absurd hnS h3
    · rintro (rfl | rfl)
      · exact ⟨h0, by omega⟩
      · exact ⟨h2, by omega⟩
  rw [hfilt, Finset.sum_pair (by decide)] at hmod
  exact c4_mod_four_ne_three_of_even_pow (∑ n ∈ S, n.factorial) k y heven hpow (by simpa using hmod)

lemma c7_no_even_pow_of_zero_not_one_not_two_three (S : Finset ℕ) (k : ℕ) (heven : 2 ∣ k)
    (h0 : 0 ∈ S) (h1 : 1 ∉ S) (h2 : 2 ∉ S) (h3 : 3 ∈ S) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hmod := c1_mod_truncation S 4 4 (by decide)
  have hfilt : S.filter (· < 4) = {0, 3} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hnS, hn4⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · left; rfl
      · exact absurd hnS h1
      · exact absurd hnS h2
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨h0, by omega⟩
      · exact ⟨h3, by omega⟩
  rw [hfilt] at hmod
  have hsum : (∑ n ∈ ({0, 3} : Finset ℕ), n.factorial) % 4 = 3 := by decide
  rw [hsum] at hmod
  exact c4_mod_four_ne_three_of_even_pow (∑ n ∈ S, n.factorial) k y heven hpow hmod

lemma c7_no_even_pow_of_not_zero_one_not_two_three (S : Finset ℕ) (k : ℕ) (heven : 2 ∣ k)
    (h0 : 0 ∉ S) (h1 : 1 ∈ S) (h2 : 2 ∉ S) (h3 : 3 ∈ S) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hmod := c1_mod_truncation S 4 4 (by decide)
  have hfilt : S.filter (· < 4) = {1, 3} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hnS, hn4⟩
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact absurd hnS h0
      · left; rfl
      · exact absurd hnS h2
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨h1, by omega⟩
      · exact ⟨h3, by omega⟩
  rw [hfilt] at hmod
  have hsum : (∑ n ∈ ({1, 3} : Finset ℕ), n.factorial) % 4 = 3 := by decide
  rw [hsum] at hmod
  exact c4_mod_four_ne_three_of_even_pow (∑ n ∈ S, n.factorial) k y heven hpow hmod

lemma c2_is_pow_of_add_high_padic (c D k y : ℕ) (hk : 2 ≤ k) (hc : 1 ≤ c)
    (hD : ∀ p : ℕ, p.Prime → p ∣ c → p ^ (padicValNat p c + 1) ∣ D)
    (hpow : c + D = y ^ k) :
    ∃ z : ℕ, c = z ^ k := by
  have _ : 0 < k := by omega
  have hc_ne : c ≠ 0 := by omega
  have hcd_ne : c + D ≠ 0 := by omega
  have hk_dvd : ∀ p ∈ c.primeFactors, k ∣ c.factorization p := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ c := Nat.dvd_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    set e := padicValNat p c
    have hpe_c : p ^ e ∣ c := pow_padicValNat_dvd
    have hpe1_not_c : ¬ p ^ (e + 1) ∣ c := by
      rw [padicValNat_dvd_iff_le hc_ne]
      omega
    have hpe1_D : p ^ (e + 1) ∣ D := hD p hp hp_dvd
    have hpe_D : p ^ e ∣ D := dvd_trans (pow_dvd_pow p (Nat.le_succ e)) hpe1_D
    have hpe_cd : p ^ e ∣ c + D := Nat.dvd_add hpe_c hpe_D
    have hpe1_not_cd : ¬ p ^ (e + 1) ∣ c + D := by
      intro hdiv
      exact hpe1_not_c ((Nat.dvd_add_left hpe1_D).mp hdiv)
    have hle : e ≤ padicValNat p (c + D) := (padicValNat_dvd_iff_le hcd_ne).mp hpe_cd
    have hlt : ¬ e + 1 ≤ padicValNat p (c + D) := by
      intro h
      exact hpe1_not_cd ((padicValNat_dvd_iff_le hcd_ne).mpr h)
    have hval_eq : padicValNat p (c + D) = e := by omega
    rw [hpow, padicValNat.pow y k] at hval_eq
    rw [Nat.factorization_def c hp]
    exact ⟨padicValNat p y, hval_eq.symm⟩
  refine ⟨∏ p ∈ c.primeFactors, p ^ (c.factorization p / k), ?_⟩
  rw [← Finset.prod_pow]
  have hprod : ∏ p ∈ c.primeFactors, (p ^ (c.factorization p / k)) ^ k =
      ∏ p ∈ c.primeFactors, p ^ (c.factorization p) := by
    refine Finset.prod_congr rfl fun p hp_mem => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hk_dvd p hp_mem)]
  rw [hprod, ← Nat.support_factorization c]
  exact (Nat.prod_factorization_pow_eq_self hc_ne).symm

lemma c2_mul_succ_le_two_mul_pow (p e : ℕ) (hp : 2 ≤ p) (he : 1 ≤ e) :
    p * (e + 1) ≤ 2 * p ^ e := by
  induction e with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, pow_one]
      omega
    | succ k =>
      have ihm : p * (k + 1 + 1) ≤ 2 * p ^ (k + 1) := ih (by omega)
      have hple : p ≤ p ^ (k + 1) := Nat.le_self_pow (by omega) p
      have hpow_step : p ^ (k + 1 + 1) = p ^ (k + 1) * p := pow_succ p (k + 1)
      nlinarith

lemma c2_pow_dvd_mul_factorial (p m : ℕ) (hp : 1 ≤ p) :
    p ^ m ∣ (p * m).factorial := by
  induction m with
  | zero =>
    simp only [pow_zero, mul_zero, Nat.factorial_zero, dvd_refl]
  | succ n ih =>
    have hpos : 1 ≤ p * (n + 1) := by nlinarith
    have hpred : p * n ≤ p * (n + 1) - 1 := by
      have : p * (n + 1) = p * n + p := by ring
      omega
    have hfac_dvd : (p * n).factorial ∣ (p * (n + 1) - 1).factorial :=
      Nat.factorial_dvd_factorial hpred
    have hpow_pred : p ^ n ∣ (p * (n + 1) - 1).factorial := dvd_trans ih hfac_dvd
    have hp_mul : p ∣ p * (n + 1) := dvd_mul_right p (n + 1)
    have hfac_eq : (p * (n + 1)).factorial = (p * (n + 1)) * (p * (n + 1) - 1).factorial := by
      exact (Nat.mul_factorial_pred (by omega)).symm
    rw [hfac_eq, pow_succ']
    exact mul_dvd_mul hp_mul hpow_pred

lemma c2_prefix_is_pow_of_large_gap (S₀ S₁ : Finset ℕ) (k y : ℕ) (hk : 2 ≤ k)
    (hdisj : Disjoint S₀ S₁) (hpos : 1 ≤ ∑ m ∈ S₀, m.factorial)
    (hgap : ∀ n ∈ S₁, 2 * (∑ m ∈ S₀, m.factorial) ≤ n)
    (hpow : ∑ n ∈ S₀ ∪ S₁, n.factorial = y ^ k) :
    ∃ z : ℕ, ∑ m ∈ S₀, m.factorial = z ^ k := by
  set c := ∑ m ∈ S₀, m.factorial
  have hsum : c + ∑ n ∈ S₁, n.factorial = y ^ k := by
    rw [← Finset.sum_union hdisj]
    exact hpow
  refine c2_is_pow_of_add_high_padic c (∑ n ∈ S₁, n.factorial) k y hk hpos ?_ hsum
  intro p hp hp_dvd
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValNat p c
  have he_pos : 1 ≤ e := one_le_padicValNat_of_dvd (by omega) hp_dvd
  have hpe_le : p ^ e ≤ c := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hbound : p * (e + 1) ≤ 2 * c := by
    have h1 := c2_mul_succ_le_two_mul_pow p e hp.two_le he_pos
    omega
  refine Finset.dvd_sum fun n hn => ?_
  have hle_n : p * (e + 1) ≤ n := le_trans hbound (hgap n hn)
  exact dvd_trans (c2_pow_dvd_mul_factorial p (e + 1) hp.one_le)
    (Nat.factorial_dvd_factorial hle_n)

lemma c2_no_pow_of_non_pow_prefix_large_gap (S₀ S₁ : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (hdisj : Disjoint S₀ S₁) (hpos : 1 ≤ ∑ m ∈ S₀, m.factorial)
    (hnot : ∀ z : ℕ, ∑ m ∈ S₀, m.factorial ≠ z ^ k)
    (hgap : ∀ n ∈ S₁, 2 * (∑ m ∈ S₀, m.factorial) ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S₀ ∪ S₁, n.factorial ≠ y ^ k := by
  intro y hpow
  rcases c2_prefix_is_pow_of_large_gap S₀ S₁ k y hk hdisj hpos hgap hpow with ⟨z, hz⟩
  exact hnot z hz

lemma c2_cut_prefix_is_pow_of_large_gap (S : Finset ℕ) (t k y : ℕ) (hk : 2 ≤ k)
    (hpos : 1 ≤ ∑ m ∈ S.filter (· < t), m.factorial)
    (hgap : ∀ n ∈ S, t ≤ n → 2 * (∑ m ∈ S.filter (· < t), m.factorial) ≤ n)
    (hpow : ∑ n ∈ S, n.factorial = y ^ k) :
    ∃ z : ℕ, ∑ m ∈ S.filter (· < t), m.factorial = z ^ k := by
  have hdisj : Disjoint (S.filter (· < t)) (S.filter (fun n => ¬ n < t)) :=
    Finset.disjoint_filter_filter_not S S (· < t)
  have hunion : S.filter (· < t) ∪ S.filter (fun n => ¬ n < t) = S :=
    Finset.filter_union_filter_not_eq (· < t) S
  refine c2_prefix_is_pow_of_large_gap (S.filter (· < t)) (S.filter (fun n => ¬ n < t))
    k y hk hdisj hpos ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact hgap n hn.1 (by omega)
  · rw [hunion]
    exact hpow

lemma c2_finite_add_factorial_pow_of_not_pow (c : ℕ) (hc : 2 ≤ c)
    (hnot : ∀ k z : ℕ, 2 ≤ k → c ≠ z ^ k) :
    {n : ℕ | ∃ k y : ℕ, 2 ≤ k ∧ c + n.factorial = y ^ k}.Finite := by
  refine (Set.finite_Iio (2 * c)).subset ?_
  intro n hn
  rcases hn with ⟨k, y, hk, hpow⟩
  by_contra hge
  have hn_ge : 2 * c ≤ n := by
    simp only [Set.mem_Iio, not_lt] at hge
    exact hge
  have hpow_c : ∃ z : ℕ, c = z ^ k := by
    refine c2_is_pow_of_add_high_padic c n.factorial k y hk (by omega) ?_ hpow
    intro p hp hp_dvd
    have : Fact p.Prime := ⟨hp⟩
    set e := padicValNat p c
    have he_pos : 1 ≤ e := one_le_padicValNat_of_dvd (by omega) hp_dvd
    have hpe_le : p ^ e ≤ c := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hbound : p * (e + 1) ≤ n := by
      have h1 := c2_mul_succ_le_two_mul_pow p e hp.two_le he_pos
      omega
    exact dvd_trans (c2_pow_dvd_mul_factorial p (e + 1) hp.one_le)
      (Nat.factorial_dvd_factorial hbound)
  rcases hpow_c with ⟨z, hz⟩
  exact hnot k z hk hz

lemma c2_finite_add_factorial_fixed_k_pow_of_not_pow (c k : ℕ) (hc : 1 ≤ c) (hk : 2 ≤ k)
    (hnot : ∀ z : ℕ, c ≠ z ^ k) :
    {n : ℕ | ∃ y : ℕ, c + n.factorial = y ^ k}.Finite := by
  refine (Set.finite_Iio (2 * c)).subset ?_
  intro n hn
  rcases hn with ⟨y, hpow⟩
  by_contra hge
  have hn_ge : 2 * c ≤ n := by
    simp only [Set.mem_Iio, not_lt] at hge
    exact hge
  have hpow_c : ∃ z : ℕ, c = z ^ k := by
    refine c2_is_pow_of_add_high_padic c n.factorial k y hk hc ?_ hpow
    intro p hp hp_dvd
    have : Fact p.Prime := ⟨hp⟩
    set e := padicValNat p c
    have he_pos : 1 ≤ e := one_le_padicValNat_of_dvd (by omega) hp_dvd
    have hpe_le : p ^ e ≤ c := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hbound : p * (e + 1) ≤ n := by
      have h1 := c2_mul_succ_le_two_mul_pow p e hp.two_le he_pos
      omega
    exact dvd_trans (c2_pow_dvd_mul_factorial p (e + 1) hp.one_le)
      (Nat.factorial_dvd_factorial hbound)
  rcases hpow_c with ⟨z, hz⟩
  exact hnot z hz

lemma c2_consecutive_pair_ne_pow_of_two_primes (m p q k : ℕ) (hm : 5 ≤ m) (hk : 2 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpm : m / 2 < p ∧ p ≤ m)
    (hqm : m / 2 < q ∧ q ≤ m) (hne : p ≠ q) :
    ∀ y : ℕ, m.factorial + (m + 1).factorial ≠ y ^ k := by
  intro y hpow
  have hfac : m.factorial + (m + 1).factorial = m.factorial * (m + 2) := by
    rw [Nat.factorial_succ]
    ring
  rw [hfac] at hpow
  have hdvd_m2 : ∀ r : ℕ, r.Prime → m / 2 < r → r ≤ m → r ∣ m + 2 := by
    intro r hr hlt hle
    have : Fact r.Prime := ⟨hr⟩
    have hm_lt_sq : m < r ^ 2 := by
      have h2r : m < 2 * r := by omega
      have hr2 : 2 ≤ r := hr.two_le
      nlinarith
    have hlog_lt : Nat.log r m < 2 := Nat.log_lt_of_lt_pow (by omega) hm_lt_sq
    have hval_fac : padicValNat r m.factorial = 1 := by
      rw [padicValNat_factorial hlog_lt]
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton, pow_one]
      have hdiv1 : 1 ≤ m / r := Nat.div_pos hle hr.pos
      have hdiv2 : m / r < 2 := (Nat.div_lt_iff_lt_mul hr.pos).mpr (by omega)
      omega
    have hval_eq : k * padicValNat r y = 1 + padicValNat r (m + 2) := by
      calc k * padicValNat r y
          = padicValNat r (y ^ k) := (padicValNat.pow y k).symm
        _ = padicValNat r (m.factorial * (m + 2)) := by rw [← hpow]
        _ = padicValNat r m.factorial + padicValNat r (m + 2) :=
            padicValNat.mul (Nat.factorial_ne_zero m) (by omega)
        _ = 1 + padicValNat r (m + 2) := by rw [hval_fac]
    by_contra hndvd
    have hzero : padicValNat r (m + 2) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    rw [hzero, add_zero] at hval_eq
    have hvy_pos : 1 ≤ padicValNat r y := by
      by_contra h0
      have : padicValNat r y = 0 := by omega
      rw [this, mul_zero] at hval_eq
      omega
    nlinarith
  have hp_dvd : p ∣ m + 2 := hdvd_m2 p hp hpm.1 hpm.2
  have hq_dvd : q ∣ m + 2 := hdvd_m2 q hq hqm.1 hqm.2
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hpq_dvd : p * q ∣ m + 2 := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hpq_le : p * q ≤ m + 2 := Nat.le_of_dvd (by omega) hpq_dvd
  have h2p : m + 1 ≤ 2 * p := by omega
  have h2q : m + 1 ≤ 2 * q := by omega
  nlinarith

lemma c2_consecutive_pair_eq_pow_forces_two_mul_prime (m k y p : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hp : p.Prime) (hpm : m / 2 < p ∧ p ≤ m)
    (hpow : m.factorial + (m + 1).factorial = y ^ k) :
    m + 2 = 2 * p ∧ k = 2 := by
  have hfac : m.factorial + (m + 1).factorial = m.factorial * (m + 2) := by
    rw [Nat.factorial_succ]
    ring
  rw [hfac] at hpow
  have : Fact p.Prime := ⟨hp⟩
  have hm_lt_sq : m < p ^ 2 := by
    have h2p : m < 2 * p := by omega
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hlog_lt : Nat.log p m < 2 := Nat.log_lt_of_lt_pow (by omega) hm_lt_sq
  have hval_fac : padicValNat p m.factorial = 1 := by
    rw [padicValNat_factorial hlog_lt]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, pow_one]
    have hdiv1 : 1 ≤ m / p := Nat.div_pos hpm.2 hp.pos
    have hdiv2 : m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hval_eq : k * padicValNat p y = 1 + padicValNat p (m + 2) := by
    calc k * padicValNat p y
        = padicValNat p (y ^ k) := (padicValNat.pow y k).symm
      _ = padicValNat p (m.factorial * (m + 2)) := by rw [← hpow]
      _ = padicValNat p m.factorial + padicValNat p (m + 2) :=
          padicValNat.mul (Nat.factorial_ne_zero m) (by omega)
      _ = 1 + padicValNat p (m + 2) := by rw [hval_fac]
  have hp_dvd : p ∣ m + 2 := by
    by_contra hndvd
    have hzero : padicValNat p (m + 2) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    rw [hzero, add_zero] at hval_eq
    have hvy_pos : 1 ≤ padicValNat p y := by
      by_contra h0
      have : padicValNat p y = 0 := by omega
      rw [this, mul_zero] at hval_eq
      omega
    nlinarith
  rcases hp_dvd with ⟨d, hd⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt2
    have : d ≤ 1 := by omega
    nlinarith
  have hd_le2 : d ≤ 2 := by
    by_contra hgt2
    have : 3 ≤ d := by omega
    have h2p : m + 1 ≤ 2 * p := by omega
    nlinarith
  have hd2 : d = 2 := by omega
  subst hd2
  have hm2_eq : m + 2 = 2 * p := by omega
  have hp3 : 3 ≤ p := by omega
  have hnot2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hvp1 : padicValNat p (m + 2) = 1 := by
    rw [hd, padicValNat.mul hp.ne_zero (by omega), padicValNat.self hp.one_lt,
        padicValNat.eq_zero_of_not_dvd hnot2, add_zero]
  rw [hvp1] at hval_eq
  have hvy_pos : 1 ≤ padicValNat p y := by
    by_contra h0
    have : padicValNat p y = 0 := by omega
    rw [this, mul_zero] at hval_eq
    omega
  have hk2 : k = 2 := by nlinarith
  exact ⟨hm2_eq, hk2⟩

lemma c2_consecutive_triple_ne_pow (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ∣ k ∨ 4 ≤ k) :
    ∀ y : ℕ, m.factorial + (m + 1).factorial + (m + 2).factorial ≠ y ^ k := by
  intro y hpow
  have hfac : m.factorial + (m + 1).factorial + (m + 2).factorial =
      m.factorial * (m + 2) ^ 2 := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    ring
  rw [hfac] at hpow
  rcases Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
  have hpm : p ≤ m := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hm_lt_sq : m < p ^ 2 := by
    have h2p : m < 2 * p := by omega
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hlog_lt : Nat.log p m < 2 := Nat.log_lt_of_lt_pow (by omega) hm_lt_sq
  have hval_fac : padicValNat p m.factorial = 1 := by
    rw [padicValNat_factorial hlog_lt]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, pow_one]
    have hdiv1 : 1 ≤ m / p := Nat.div_pos hpm hp.pos
    have hdiv2 : m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hval_eq : k * padicValNat p y = 1 + 2 * padicValNat p (m + 2) := by
    calc k * padicValNat p y
        = padicValNat p (y ^ k) := (padicValNat.pow y k).symm
      _ = padicValNat p (m.factorial * (m + 2) ^ 2) := by rw [← hpow]
      _ = padicValNat p m.factorial + padicValNat p ((m + 2) ^ 2) :=
          padicValNat.mul (Nat.factorial_ne_zero m) (by positivity)
      _ = 1 + 2 * padicValNat p (m + 2) := by
          rw [hval_fac, padicValNat.pow (m + 2) 2]
  rcases hk with ⟨t, rfl⟩ | hk4
  · rw [mul_assoc] at hval_eq
    omega
  · by_cases hdvd : p ∣ m + 2
    · rcases hdvd with ⟨d, hd⟩
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt2
        have : d ≤ 1 := by omega
        nlinarith
      have hd_le2 : d ≤ 2 := by
        by_contra hgt2
        have : 3 ≤ d := by omega
        have h2p : m + 1 ≤ 2 * p := by omega
        nlinarith
      have hd2 : d = 2 := by omega
      subst hd2
      have hp3 : 3 ≤ p := by omega
      have hnot2 : ¬ p ∣ 2 := by
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      have hvp1 : padicValNat p (m + 2) = 1 := by
        rw [hd, padicValNat.mul hp.ne_zero (by omega), padicValNat.self hp.one_lt,
            padicValNat.eq_zero_of_not_dvd hnot2, add_zero]
      rw [hvp1] at hval_eq
      have hvy_pos : 1 ≤ padicValNat p y := by
        by_contra h0
        have : padicValNat p y = 0 := by omega
        rw [this, mul_zero] at hval_eq
        omega
      nlinarith
    · have hzero : padicValNat p (m + 2) = 0 := padicValNat.eq_zero_of_not_dvd hdvd
      rw [hzero, mul_zero, add_zero] at hval_eq
      have hvy_pos : 1 ≤ padicValNat p y := by
        by_contra h0
        have : padicValNat p y = 0 := by omega
        rw [this, mul_zero] at hval_eq
        omega
      nlinarith

lemma c2_finite_consecutive_triples_pow (k : ℕ) (hk : 2 ∣ k ∨ 4 ≤ k) :
    {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial + (m + 2).factorial) ∧
      ∃ y : ℕ, y ^ k = a}.Finite := by
  have hsub : {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial + (m + 2).factorial) ∧
      ∃ y : ℕ, y ^ k = a} ⊆
      (fun m : ℕ => m.factorial + (m + 1).factorial + (m + 2).factorial) '' Set.Iio 3 := by
    intro a ha
    rcases ha with ⟨⟨m, rfl⟩, ⟨y, hy⟩⟩
    refine ⟨m, ?_, rfl⟩
    simp only [Set.mem_Iio]
    by_contra hge
    exact c2_consecutive_triple_ne_pow m k (by omega) hk y hy.symm
  exact ((Set.finite_Iio 3).image _).subset hsub

lemma c2_consecutive_triple_eq_pow_forces_two_mul_prime (m k y p : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hp : p.Prime) (hpm : m / 2 < p ∧ p ≤ m)
    (hpow : m.factorial + (m + 1).factorial + (m + 2).factorial = y ^ k) :
    m + 2 = 2 * p ∧ k = 3 := by
  have hfac : m.factorial + (m + 1).factorial + (m + 2).factorial =
      m.factorial * (m + 2) ^ 2 := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    ring
  rw [hfac] at hpow
  have : Fact p.Prime := ⟨hp⟩
  have hm_lt_sq : m < p ^ 2 := by
    have h2p : m < 2 * p := by omega
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hlog_lt : Nat.log p m < 2 := Nat.log_lt_of_lt_pow (by omega) hm_lt_sq
  have hval_fac : padicValNat p m.factorial = 1 := by
    rw [padicValNat_factorial hlog_lt]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, pow_one]
    have hdiv1 : 1 ≤ m / p := Nat.div_pos hpm.2 hp.pos
    have hdiv2 : m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hval_eq : k * padicValNat p y = 1 + 2 * padicValNat p (m + 2) := by
    calc k * padicValNat p y
        = padicValNat p (y ^ k) := (padicValNat.pow y k).symm
      _ = padicValNat p (m.factorial * (m + 2) ^ 2) := by rw [← hpow]
      _ = padicValNat p m.factorial + padicValNat p ((m + 2) ^ 2) :=
          padicValNat.mul (Nat.factorial_ne_zero m) (by positivity)
      _ = 1 + 2 * padicValNat p (m + 2) := by
          rw [hval_fac, padicValNat.pow (m + 2) 2]
  have hp_dvd : p ∣ m + 2 := by
    by_contra hndvd
    have hzero : padicValNat p (m + 2) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    rw [hzero, mul_zero, add_zero] at hval_eq
    have hvy_pos : 1 ≤ padicValNat p y := by
      by_contra h0
      have : padicValNat p y = 0 := by omega
      rw [this, mul_zero] at hval_eq
      omega
    nlinarith
  rcases hp_dvd with ⟨d, hd⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt2
    have : d ≤ 1 := by omega
    nlinarith
  have hd_le2 : d ≤ 2 := by
    by_contra hgt2
    have : 3 ≤ d := by omega
    have h2p : m + 1 ≤ 2 * p := by omega
    nlinarith
  have hd2 : d = 2 := by omega
  subst hd2
  have hm2_eq : m + 2 = 2 * p := by omega
  have hp3 : 3 ≤ p := by omega
  have hnot2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hvp1 : padicValNat p (m + 2) = 1 := by
    rw [hd, padicValNat.mul hp.ne_zero (by omega), padicValNat.self hp.one_lt,
        padicValNat.eq_zero_of_not_dvd hnot2, add_zero]
  rw [hvp1] at hval_eq
  have hvy_pos : 1 ≤ padicValNat p y := by
    by_contra h0
    have : padicValNat p y = 0 := by omega
    rw [this, mul_zero] at hval_eq
    omega
  have hk3 : k = 3 := by
    have hle : k ≤ 3 := by nlinarith
    have hvy_le : padicValNat p y ≤ 1 := by nlinarith
    have : padicValNat p y = 1 := by omega
    rw [this, mul_one] at hval_eq
    omega
  exact ⟨hm2_eq, hk3⟩

lemma c2_consecutive_triple_ne_pow_of_two_primes (m p q k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpm : m / 2 < p ∧ p ≤ m)
    (hqm : m / 2 < q ∧ q ≤ m) (hne : p ≠ q) :
    ∀ y : ℕ, m.factorial + (m + 1).factorial + (m + 2).factorial ≠ y ^ k := by
  intro y hpow
  have h1 := (c2_consecutive_triple_eq_pow_forces_two_mul_prime m k y p hm hk hp hpm hpow).1
  have h2 := (c2_consecutive_triple_eq_pow_forces_two_mul_prime m k y q hm hk hq hqm hpow).1
  omega

lemma c2_no_pow_of_min_ge_two_and_two_mul_gap (S : Finset ℕ) (a k : ℕ) (ha : 2 ≤ a)
    (hk : 2 ≤ k) (hmem : a ∈ S) (hgap : ∀ n ∈ S, n = a ∨ 2 * a ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  rcases Nat.exists_prime_lt_and_le_two_mul (a / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
  have hpa : p ≤ a := by omega
  have : Fact p.Prime := ⟨hp⟩
  have ha_lt_sq : a < p ^ 2 := by
    have h2p : a < 2 * p := by omega
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hlog_lt : Nat.log p a < 2 := Nat.log_lt_of_lt_pow (by omega) ha_lt_sq
  have hval_a : padicValNat p a.factorial = 1 := by
    rw [padicValNat_factorial hlog_lt]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, pow_one]
    have hdiv1 : 1 ≤ a / p := Nat.div_pos hpa hp.pos
    have hdiv2 : a / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hp_dvd_a : p ∣ a.factorial := by
    have h1 : p ^ 1 ∣ a.factorial := by
      rw [← hval_a]
      exact pow_padicValNat_dvd
    simpa only [pow_one] using h1
  have hp2_not_a : ¬ p ^ 2 ∣ a.factorial := by
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero a), hval_a]
    omega
  have hsplit : ∑ n ∈ S, n.factorial = a.factorial + ∑ n ∈ S.erase a, n.factorial := by
    rw [← Finset.add_sum_erase S (fun n => n.factorial) hmem]
  have hp2_tail : p ^ 2 ∣ ∑ n ∈ S.erase a, n.factorial := by
    refine Finset.dvd_sum fun n hn => ?_
    have hn_ne : n ≠ a := (Finset.mem_erase.mp hn).1
    have hn_mem : n ∈ S := (Finset.mem_erase.mp hn).2
    have h2a_le : 2 * a ≤ n := by
      rcases hgap n hn_mem with rfl | hge
      · exact absurd rfl hn_ne
      · exact hge
    have h2p_le : p * 2 ≤ n := by omega
    exact dvd_trans (c2_pow_dvd_mul_factorial p 2 hp.one_le)
      (Nat.factorial_dvd_factorial h2p_le)
  have hp_tail : p ∣ ∑ n ∈ S.erase a, n.factorial :=
    dvd_trans (dvd_pow_self p (by omega)) hp2_tail
  have hp_sum : p ∣ ∑ n ∈ S, n.factorial := by
    rw [hsplit]
    exact Nat.dvd_add hp_dvd_a hp_tail
  have hp2_not_sum : ¬ p ^ 2 ∣ ∑ n ∈ S, n.factorial := by
    rw [hsplit]
    intro hdiv
    exact hp2_not_a ((Nat.dvd_add_left hp2_tail).mp hdiv)
  rw [hpow] at hp_sum hp2_not_sum
  have hp_y : p ∣ y := hp.dvd_of_dvd_pow hp_sum
  have hp2_yk : p ^ 2 ∣ y ^ k :=
    dvd_trans (pow_dvd_pow p hk) (pow_dvd_pow_of_dvd hp_y k)
  exact hp2_not_sum hp2_yk

lemma c2_two_term_ne_pow_of_two_mul_le (a b k : ℕ) (ha : 2 ≤ a) (hab : 2 * a ≤ b)
    (hk : 2 ≤ k) :
    ∀ y : ℕ, a.factorial + b.factorial ≠ y ^ k := by
  intro y hpow
  have hne : a ≠ b := by omega
  have hsum : ∑ n ∈ ({a, b} : Finset ℕ), n.factorial = a.factorial + b.factorial :=
    Finset.sum_pair hne
  refine c2_no_pow_of_min_ge_two_and_two_mul_gap {a, b} a k ha hk (by simp only [Finset.mem_insert, true_or]) ?_ y ?_
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hab
  · rw [hsum]
    exact hpow

lemma c2_finite_two_term_pow_of_fixed_min (a : ℕ) (ha : 2 ≤ a) :
    {b : ℕ | ∃ k y : ℕ, 2 ≤ k ∧ a.factorial + b.factorial = y ^ k}.Finite := by
  refine (Set.finite_Iio (2 * a)).subset ?_
  intro b hb
  rcases hb with ⟨k, y, hk, hpow⟩
  simp only [Set.mem_Iio]
  by_contra hge
  exact c2_two_term_ne_pow_of_two_mul_le a b k ha (by omega) hk y hpow

lemma c2_consecutive_pair_ne_pow_of_odd (m k : ℕ) (hm : 3 ≤ m) (hodd : Odd m) (hk : 2 ≤ k) :
    ∀ y : ℕ, m.factorial + (m + 1).factorial ≠ y ^ k := by
  intro y hpow
  rcases Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
  have h2p := (c2_consecutive_pair_eq_pow_forces_two_mul_prime m k y p hm hk hp ⟨hlt, by omega⟩ hpow).1
  rcases hodd with ⟨t, rfl⟩
  omega

lemma c2_consecutive_triple_ne_pow_of_odd (m k : ℕ) (hm : 3 ≤ m) (hodd : Odd m) (hk : 2 ≤ k) :
    ∀ y : ℕ, m.factorial + (m + 1).factorial + (m + 2).factorial ≠ y ^ k := by
  intro y hpow
  rcases Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
  have h2p := (c2_consecutive_triple_eq_pow_forces_two_mul_prime m k y p hm hk hp ⟨hlt, by omega⟩ hpow).1
  rcases hodd with ⟨t, rfl⟩
  omega

lemma c2_padicValNat_add_eq_left (c D p : ℕ) (hp : p.Prime) (hc : c ≠ 0)
    (hD : p ^ (padicValNat p c + 1) ∣ D) :
    padicValNat p (c + D) = padicValNat p c := by
  have : Fact p.Prime := ⟨hp⟩
  set e := padicValNat p c
  have hcd_ne : c + D ≠ 0 := by omega
  have hpe_c : p ^ e ∣ c := pow_padicValNat_dvd
  have hpe1_not_c : ¬ p ^ (e + 1) ∣ c := by
    rw [padicValNat_dvd_iff_le hc]
    omega
  have hpe_D : p ^ e ∣ D := dvd_trans (pow_dvd_pow p (Nat.le_succ e)) hD
  have hpe_cd : p ^ e ∣ c + D := Nat.dvd_add hpe_c hpe_D
  have hpe1_not_cd : ¬ p ^ (e + 1) ∣ c + D := by
    intro hdiv
    exact hpe1_not_c ((Nat.dvd_add_left hD).mp hdiv)
  have hle : e ≤ padicValNat p (c + D) := (padicValNat_dvd_iff_le hcd_ne).mp hpe_cd
  have hlt : ¬ e + 1 ≤ padicValNat p (c + D) := by
    intro h
    exact hpe1_not_cd ((padicValNat_dvd_iff_le hcd_ne).mpr h)
  omega

lemma c2_pow_succ_padicValNat_factorial_dvd_of_add_le (a n p : ℕ) (hp : p.Prime)
    (hle : a + p ≤ n) :
    p ^ (padicValNat p a.factorial + 1) ∣ n.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  set b := (a / p + 1) * p
  have ha_lt_b : a < b := by
    have hdiv := Nat.lt_mul_div_succ a hp.pos
    have hb_eq : b = p * (a / p + 1) := by ring
    omega
  have hb_le_n : b ≤ n := by
    have hmul : a / p * p ≤ a := Nat.div_mul_le_self a p
    have hb_eq : b = a / p * p + p := by ring
    omega
  have ha_le_pred : a ≤ b - 1 := by omega
  have hp_dvd_b : p ∣ b := dvd_mul_left p (a / p + 1)
  have hfac_pred : a.factorial ∣ (b - 1).factorial := Nat.factorial_dvd_factorial ha_le_pred
  have hb_fac : b.factorial = b * (b - 1).factorial :=
    (Nat.mul_factorial_pred (by omega)).symm
  have hpa_dvd_b : p * a.factorial ∣ b.factorial := by
    rw [hb_fac]
    exact mul_dvd_mul hp_dvd_b hfac_pred
  have hpow_dvd_pa : p ^ (padicValNat p a.factorial + 1) ∣ p * a.factorial := by
    rw [pow_succ']
    exact mul_dvd_mul_left p pow_padicValNat_dvd
  exact dvd_trans (dvd_trans hpow_dvd_pa hpa_dvd_b) (Nat.factorial_dvd_factorial hb_le_n)

lemma c2_padicValNat_sum_eq_min_of_gap_prime (S : Finset ℕ) (a p : ℕ) (hp : p.Prime)
    (hmem : a ∈ S) (hgap : ∀ n ∈ S, n = a ∨ a + p ≤ n) :
    padicValNat p (∑ n ∈ S, n.factorial) = padicValNat p a.factorial := by
  have hsplit : ∑ n ∈ S, n.factorial = a.factorial + ∑ n ∈ S.erase a, n.factorial := by
    rw [← Finset.add_sum_erase S (fun n => n.factorial) hmem]
  rw [hsplit]
  refine c2_padicValNat_add_eq_left a.factorial (∑ n ∈ S.erase a, n.factorial) p hp
    (Nat.factorial_ne_zero a) ?_
  refine Finset.dvd_sum fun n hn => ?_
  have hn_ne : n ≠ a := (Finset.mem_erase.mp hn).1
  have hn_mem : n ∈ S := (Finset.mem_erase.mp hn).2
  rcases hgap n hn_mem with rfl | hle
  · exact absurd rfl hn_ne
  · exact c2_pow_succ_padicValNat_factorial_dvd_of_add_le a n p hp hle

lemma c2_k_dvd_padicValNat_min_of_gap_prime (S : Finset ℕ) (a p k y : ℕ) (hp : p.Prime)
    (hmem : a ∈ S) (hgap : ∀ n ∈ S, n = a ∨ a + p ≤ n)
    (hpow : ∑ n ∈ S, n.factorial = y ^ k) :
    k ∣ padicValNat p a.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  have hval := c2_padicValNat_sum_eq_min_of_gap_prime S a p hp hmem hgap
  rw [hpow, padicValNat.pow y k] at hval
  exact ⟨padicValNat p y, hval.symm⟩

lemma c2_no_pow_of_min_ge_two_and_add_prime_gap (S : Finset ℕ) (a p k : ℕ) (ha : 2 ≤ a)
    (hk : 2 ≤ k) (hp : p.Prime) (hpa : a / 2 < p ∧ p ≤ a)
    (hmem : a ∈ S) (hgap : ∀ n ∈ S, n = a ∨ a + p ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have : Fact p.Prime := ⟨hp⟩
  have ha_lt_sq : a < p ^ 2 := by
    have h2p : a < 2 * p := by omega
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hlog_lt : Nat.log p a < 2 := Nat.log_lt_of_lt_pow (by omega) ha_lt_sq
  have hval_a : padicValNat p a.factorial = 1 := by
    rw [padicValNat_factorial hlog_lt]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, pow_one]
    have hdiv1 : 1 ≤ a / p := Nat.div_pos hpa.2 hp.pos
    have hdiv2 : a / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hdvd : k ∣ padicValNat p a.factorial :=
    c2_k_dvd_padicValNat_min_of_gap_prime S a p k y hp hmem hgap hpow
  rw [hval_a] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

lemma c2_no_pow_of_prefix_single_prime_gap (S₀ S₁ : Finset ℕ) (p k : ℕ) (hp : p.Prime)
    (hdisj : Disjoint S₀ S₁) (hpos : 1 ≤ ∑ m ∈ S₀, m.factorial)
    (hndvd : ¬ k ∣ padicValNat p (∑ m ∈ S₀, m.factorial))
    (hgap : ∀ n ∈ S₁, p * (padicValNat p (∑ m ∈ S₀, m.factorial) + 1) ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S₀ ∪ S₁, n.factorial ≠ y ^ k := by
  intro y hpow
  have : Fact p.Prime := ⟨hp⟩
  set c := ∑ m ∈ S₀, m.factorial
  set e := padicValNat p c
  have hsum : ∑ n ∈ S₀ ∪ S₁, n.factorial = c + ∑ n ∈ S₁, n.factorial :=
    Finset.sum_union hdisj
  have hD : p ^ (e + 1) ∣ ∑ n ∈ S₁, n.factorial := by
    refine Finset.dvd_sum fun n hn => ?_
    exact dvd_trans (c2_pow_dvd_mul_factorial p (e + 1) hp.one_le)
      (Nat.factorial_dvd_factorial (hgap n hn))
  have hval := c2_padicValNat_add_eq_left c (∑ n ∈ S₁, n.factorial) p hp (by omega) hD
  rw [← hsum, hpow, padicValNat.pow y k] at hval
  exact hndvd ⟨padicValNat p y, hval.symm⟩

lemma c2_sharp_finite_add_factorial_fixed_k_of_prime (c p k : ℕ) (hp : p.Prime)
    (hc : 1 ≤ c) (hndvd : ¬ k ∣ padicValNat p c) :
    {n : ℕ | ∃ y : ℕ, c + n.factorial = y ^ k} ⊆ Set.Iio (p * (padicValNat p c + 1)) := by
  intro n hn
  have : Fact p.Prime := ⟨hp⟩
  rcases hn with ⟨y, hpow⟩
  simp only [Set.mem_Iio]
  by_contra hge
  have hle : p * (padicValNat p c + 1) ≤ n := by omega
  have hD : p ^ (padicValNat p c + 1) ∣ n.factorial :=
    dvd_trans (c2_pow_dvd_mul_factorial p (padicValNat p c + 1) hp.one_le)
      (Nat.factorial_dvd_factorial hle)
  have hval := c2_padicValNat_add_eq_left c n.factorial p hp (by omega) hD
  rw [hpow, padicValNat.pow y k] at hval
  exact hndvd ⟨padicValNat p y, hval.symm⟩

lemma c2_factorial_ne_pow (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∀ y : ℕ, n.factorial ≠ y ^ k := by
  intro y hpow
  have hsum : ∑ m ∈ ({n} : Finset ℕ), m.factorial = n.factorial := Finset.sum_singleton _ _
  refine c2_no_pow_of_min_ge_two_and_two_mul_gap {n} n k hn hk
    (Finset.mem_singleton_self n) ?_ y ?_
  · intro m hm
    exact Or.inl (Finset.mem_singleton.mp hm)
  · rw [hsum]
    exact hpow

lemma c2_finite_add_factorial_fixed_k_of_prime (c p k : ℕ) (hp : p.Prime)
    (hc : 1 ≤ c) (hndvd : ¬ k ∣ padicValNat p c) :
    {n : ℕ | ∃ y : ℕ, c + n.factorial = y ^ k}.Finite :=
  (Set.finite_Iio (p * (padicValNat p c + 1))).subset
    (c2_sharp_finite_add_factorial_fixed_k_of_prime c p k hp hc hndvd)

lemma c2_cut_no_pow_of_single_prime_gap (S : Finset ℕ) (t p k : ℕ) (hp : p.Prime)
    (hpos : 1 ≤ ∑ m ∈ S.filter (· < t), m.factorial)
    (hndvd : ¬ k ∣ padicValNat p (∑ m ∈ S.filter (· < t), m.factorial))
    (hgap : ∀ n ∈ S, t ≤ n → p * (padicValNat p (∑ m ∈ S.filter (· < t), m.factorial) + 1) ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have hdisj : Disjoint (S.filter (· < t)) (S.filter (fun n => ¬ n < t)) :=
    Finset.disjoint_filter_filter_not S S (· < t)
  have hunion : S.filter (· < t) ∪ S.filter (fun n => ¬ n < t) = S :=
    Finset.filter_union_filter_not_eq (· < t) S
  refine c2_no_pow_of_prefix_single_prime_gap (S.filter (· < t)) (S.filter (fun n => ¬ n < t))
    p k hp hdisj hpos hndvd ?_ y ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact hgap n hn.1 (by omega)
  · rw [hunion]
    exact hpow

lemma c2_two_term_ne_pow_of_add_prime_gap (a b p k : ℕ) (ha : 2 ≤ a) (hk : 2 ≤ k)
    (hp : p.Prime) (hpa : a / 2 < p ∧ p ≤ a) (hab : a + p ≤ b) :
    ∀ y : ℕ, a.factorial + b.factorial ≠ y ^ k := by
  intro y hpow
  have hne : a ≠ b := by
    have := hp.pos
    omega
  have hsum : ∑ n ∈ ({a, b} : Finset ℕ), n.factorial = a.factorial + b.factorial :=
    Finset.sum_pair hne
  refine c2_no_pow_of_min_ge_two_and_add_prime_gap {a, b} a p k ha hk hp hpa
    (by simp only [Finset.mem_insert, true_or]) ?_ y ?_
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hab
  · rw [hsum]
    exact hpow

lemma c2_sharp_subset_two_term_pow_of_fixed_min (a p : ℕ) (ha : 2 ≤ a)
    (hp : p.Prime) (hpa : a / 2 < p ∧ p ≤ a) :
    {b : ℕ | ∃ k y : ℕ, 2 ≤ k ∧ a.factorial + b.factorial = y ^ k} ⊆ Set.Iio (a + p) := by
  intro b hb
  rcases hb with ⟨k, y, hk, hpow⟩
  simp only [Set.mem_Iio]
  by_contra hge
  exact c2_two_term_ne_pow_of_add_prime_gap a b p k ha hk hp hpa (by omega) y hpow

lemma c2_no_pow_of_min_ge_two_and_two_mul_prime_gap (S : Finset ℕ) (a p k : ℕ) (ha : 2 ≤ a)
    (hk : 2 ≤ k) (hp : p.Prime) (hpa : a / 2 < p ∧ p ≤ a)
    (hmem : a ∈ S) (hgap : ∀ n ∈ S, n = a ∨ 2 * p ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  intro y hpow
  have : Fact p.Prime := ⟨hp⟩
  have ha_lt_sq : a < p ^ 2 := by
    have h2p : a < 2 * p := by omega
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hlog_lt : Nat.log p a < 2 := Nat.log_lt_of_lt_pow (by omega) ha_lt_sq
  have hval_a : padicValNat p a.factorial = 1 := by
    rw [padicValNat_factorial hlog_lt]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, pow_one]
    have hdiv1 : 1 ≤ a / p := Nat.div_pos hpa.2 hp.pos
    have hdiv2 : a / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hsplit : ∑ n ∈ S, n.factorial = a.factorial + ∑ n ∈ S.erase a, n.factorial := by
    rw [← Finset.add_sum_erase S (fun n => n.factorial) hmem]
  have hD : p ^ (padicValNat p a.factorial + 1) ∣ ∑ n ∈ S.erase a, n.factorial := by
    rw [hval_a]
    refine Finset.dvd_sum fun n hn => ?_
    have hn_ne : n ≠ a := (Finset.mem_erase.mp hn).1
    have hn_mem : n ∈ S := (Finset.mem_erase.mp hn).2
    rcases hgap n hn_mem with rfl | hle
    · exact absurd rfl hn_ne
    · have hmul : p * 2 ≤ n := by omega
      exact dvd_trans (c2_pow_dvd_mul_factorial p 2 hp.one_le)
        (Nat.factorial_dvd_factorial hmul)
  have hval := c2_padicValNat_add_eq_left a.factorial (∑ n ∈ S.erase a, n.factorial) p hp
    (Nat.factorial_ne_zero a) hD
  rw [← hsplit, hpow, padicValNat.pow y k, hval_a] at hval
  have hvy_pos : 1 ≤ padicValNat p y := by
    by_contra h0
    have : padicValNat p y = 0 := by omega
    rw [this, mul_zero] at hval
    omega
  nlinarith

lemma c2_no_pow_of_min_eq_two_mul_prime_sub_one (S : Finset ℕ) (p k : ℕ) (hp : p.Prime)
    (hk : 2 ≤ k) (hmem : 2 * p - 1 ∈ S) (hmin : ∀ n ∈ S, 2 * p - 1 ≤ n) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  have hp2 : 2 ≤ p := hp.two_le
  refine c2_no_pow_of_min_ge_two_and_two_mul_prime_gap S (2 * p - 1) p k (by omega) hk hp
    ⟨by omega, by omega⟩ hmem ?_
  intro n hn
  have hle := hmin n hn
  by_cases h : n = 2 * p - 1
  · exact Or.inl h
  · exact Or.inr (by omega)

lemma c2_two_term_ne_pow_of_two_mul_prime_le (a b p k : ℕ) (ha : 2 ≤ a) (hk : 2 ≤ k)
    (hp : p.Prime) (hpa : a / 2 < p ∧ p ≤ a) (hab : 2 * p ≤ b) :
    ∀ y : ℕ, a.factorial + b.factorial ≠ y ^ k := by
  intro y hpow
  have hne : a ≠ b := by omega
  have hsum : ∑ n ∈ ({a, b} : Finset ℕ), n.factorial = a.factorial + b.factorial :=
    Finset.sum_pair hne
  refine c2_no_pow_of_min_ge_two_and_two_mul_prime_gap {a, b} a p k ha hk hp hpa
    (by simp only [Finset.mem_insert, true_or]) ?_ y ?_
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hab
  · rw [hsum]
    exact hpow

lemma c2_finite_single_factorial_pow :
    {a : ℕ | (∃ n : ℕ, a = n.factorial) ∧ ∃ k y : ℕ, 2 ≤ k ∧ a = y ^ k}.Finite := by
  refine (Set.finite_singleton 1).subset ?_
  intro a ha
  rcases ha with ⟨⟨n, rfl⟩, ⟨k, y, hk, hpow⟩⟩
  simp only [Set.mem_singleton_iff]
  by_cases hn : 2 ≤ n
  · exact absurd hpow (c2_factorial_ne_pow n k hn hk y)
  · interval_cases n <;> simp only [Nat.factorial_zero, Nat.factorial_one]

lemma c2_consecutive_pair_ne_pow_of_prime_in_quarter_third (m p q k : ℕ) (hm : 8 ≤ m)
    (hk : 2 ≤ k) (hp : p.Prime) (hpm : m / 2 < p ∧ p ≤ m)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hqm : m / 4 < q ∧ q ≤ m / 3) (hsq : m < q ^ 2) :
    ∀ y : ℕ, m.factorial + (m + 1).factorial ≠ y ^ k := by
  intro y hpow
  have hforces := c2_consecutive_pair_eq_pow_forces_two_mul_prime m k y p (by omega) hk hp hpm hpow
  have hm2_eq : m + 2 = 2 * p := hforces.1
  have hk2 : k = 2 := hforces.2
  subst hk2
  have hfac : m.factorial + (m + 1).factorial = m.factorial * (m + 2) := by
    rw [Nat.factorial_succ]
    ring
  rw [hfac] at hpow
  have : Fact q.Prime := ⟨hq⟩
  have hlog_lt : Nat.log q m < 2 := Nat.log_lt_of_lt_pow (by omega) hsq
  have hval_fac : padicValNat q m.factorial = 3 := by
    rw [padicValNat_factorial hlog_lt]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, pow_one]
    have h3q : 3 * q ≤ m := by omega
    have h4q : m < 4 * q := by omega
    have hdiv1 : 3 ≤ m / q := (Nat.le_div_iff_mul_le hq.pos).mpr h3q
    have hdiv2 : m / q < 4 := (Nat.div_lt_iff_lt_mul hq.pos).mpr h4q
    omega
  have hq_not_dvd : ¬ q ∣ m + 2 := by
    rw [hm2_eq]
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with hq2 | hqp
    · have := Nat.le_of_dvd (by omega) hq2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      omega
  have hval_m2 : padicValNat q (m + 2) = 0 := padicValNat.eq_zero_of_not_dvd hq_not_dvd
  have hval_eq : 2 * padicValNat q y = 3 := by
    calc 2 * padicValNat q y
        = padicValNat q (y ^ 2) := (padicValNat.pow y 2).symm
      _ = padicValNat q (m.factorial * (m + 2)) := by rw [← hpow]
      _ = padicValNat q m.factorial + padicValNat q (m + 2) :=
          padicValNat.mul (Nat.factorial_ne_zero m) (by omega)
      _ = 3 := by rw [hval_fac, hval_m2, add_zero]
  omega

lemma c2_consecutive_pair_ne_pow_of_odd_div_prime (m p q k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hp : p.Prime) (hpm : m / 2 < p ∧ p ≤ m)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hqub : 2 ≤ m / q) (hodd : Odd (m / q)) (hsq : m < q ^ 2) :
    ∀ y : ℕ, m.factorial + (m + 1).factorial ≠ y ^ k := by
  intro y hpow
  have hforces := c2_consecutive_pair_eq_pow_forces_two_mul_prime m k y p hm hk hp hpm hpow
  have hm2_eq : m + 2 = 2 * p := hforces.1
  have hk2 : k = 2 := hforces.2
  subst hk2
  have hfac : m.factorial + (m + 1).factorial = m.factorial * (m + 2) := by
    rw [Nat.factorial_succ]
    ring
  rw [hfac] at hpow
  have : Fact q.Prime := ⟨hq⟩
  have hlog_lt : Nat.log q m < 2 := Nat.log_lt_of_lt_pow (by omega) hsq
  have hval_fac : padicValNat q m.factorial = m / q := by
    rw [padicValNat_factorial hlog_lt]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, pow_one]
  have h2q : 2 * q ≤ m := (Nat.le_div_iff_mul_le hq.pos).mp hqub
  have hq_lt_p : q < p := by omega
  have hq_not_dvd : ¬ q ∣ m + 2 := by
    rw [hm2_eq]
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with hq2 | hqp
    · have := Nat.le_of_dvd (by omega) hq2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      omega
  have hval_m2 : padicValNat q (m + 2) = 0 := padicValNat.eq_zero_of_not_dvd hq_not_dvd
  have hval_eq : 2 * padicValNat q y = m / q := by
    calc 2 * padicValNat q y
        = padicValNat q (y ^ 2) := (padicValNat.pow y 2).symm
      _ = padicValNat q (m.factorial * (m + 2)) := by rw [← hpow]
      _ = padicValNat q m.factorial + padicValNat q (m + 2) :=
          padicValNat.mul (Nat.factorial_ne_zero m) (by omega)
      _ = m / q := by rw [hval_fac, hval_m2, add_zero]
  rcases hodd with ⟨t, ht⟩
  omega

lemma c2_exists_small_next_of_non_pow_cut (S : Finset ℕ) (t k y : ℕ) (hk : 2 ≤ k)
    (hpos : 1 ≤ ∑ m ∈ S.filter (· < t), m.factorial)
    (hnot : ∀ z : ℕ, ∑ m ∈ S.filter (· < t), m.factorial ≠ z ^ k)
    (hpow : ∑ n ∈ S, n.factorial = y ^ k) :
    ∃ n ∈ S, t ≤ n ∧ n < 2 * ∑ m ∈ S.filter (· < t), m.factorial := by
  by_contra hno
  push_neg at hno
  rcases c2_cut_prefix_is_pow_of_large_gap S t k y hk hpos hno hpow with ⟨z, hz⟩
  exact hnot z hz

lemma c2_exists_next_lt_prime_bound_of_cut (S : Finset ℕ) (t p k y : ℕ) (hp : p.Prime)
    (hpos : 1 ≤ ∑ m ∈ S.filter (· < t), m.factorial)
    (hndvd : ¬ k ∣ padicValNat p (∑ m ∈ S.filter (· < t), m.factorial))
    (hpow : ∑ n ∈ S, n.factorial = y ^ k) :
    ∃ n ∈ S, t ≤ n ∧ n < p * (padicValNat p (∑ m ∈ S.filter (· < t), m.factorial) + 1) := by
  by_contra hno
  push_neg at hno
  exact c2_cut_no_pow_of_single_prime_gap S t p k hp hpos hndvd hno y hpow

lemma c2_exists_next_lt_two_mul_prime_of_min_ge_two (S : Finset ℕ) (a p k y : ℕ)
    (ha : 2 ≤ a) (hk : 2 ≤ k) (hp : p.Prime) (hpa : a / 2 < p ∧ p ≤ a)
    (hmem : a ∈ S) (hmin : ∀ n ∈ S, a ≤ n)
    (hpow : ∑ n ∈ S, n.factorial = y ^ k) :
    ∃ n ∈ S, a < n ∧ n < 2 * p := by
  by_contra hno
  push_neg at hno
  refine c2_no_pow_of_min_ge_two_and_two_mul_prime_gap S a p k ha hk hp hpa hmem ?_ y hpow
  intro n hn
  have hle := hmin n hn
  by_cases heq : n = a
  · exact Or.inl heq
  · exact Or.inr (hno n hn (by omega))

lemma c2_finite_sum_factorials_of_bounded_max (M : ℕ) :
    {a : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, n ≤ M) ∧ a = ∑ n ∈ S, n.factorial}.Finite := by
  have hsub : {a : ℕ | ∃ S : Finset ℕ, (∀ n ∈ S, n ≤ M) ∧ a = ∑ n ∈ S, n.factorial} ⊆
      (fun S : Finset ℕ => ∑ n ∈ S, n.factorial) ''
        ((Finset.range (M + 1)).powerset : Set (Finset ℕ)) := by
    intro a ha
    rcases ha with ⟨S, hS, rfl⟩
    refine ⟨S, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro n hn
    rw [Finset.mem_range]
    have := hS n hn
    omega
  exact ((Finset.finite_toSet _).image _).subset hsub

lemma c2_finite_consecutive_pairs_pow_of_two_primes_above (N : ℕ)
    (hprimes : ∀ m : ℕ, N ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (m / 2 < p ∧ p ≤ m) ∧ (m / 2 < q ∧ q ≤ m) ∧ p ≠ q) :
    {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial) ∧
      ∃ k y : ℕ, 2 ≤ k ∧ y ^ k = a}.Finite := by
  have hsub : {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial) ∧
      ∃ k y : ℕ, 2 ≤ k ∧ y ^ k = a} ⊆
      (fun m : ℕ => m.factorial + (m + 1).factorial) '' Set.Iio (max N 5) := by
    intro a ha
    rcases ha with ⟨⟨m, rfl⟩, ⟨k, y, hk, hy⟩⟩
    refine ⟨m, ?_, rfl⟩
    simp only [Set.mem_Iio]
    by_contra hge
    have hm5 : 5 ≤ m := by omega
    have hmN : N ≤ m := by omega
    rcases hprimes m hmN with ⟨p, q, hp, hq, hpm, hqm, hne⟩
    exact c2_consecutive_pair_ne_pow_of_two_primes m p q k hm5 hk hp hq hpm hqm hne y hy.symm
  exact ((Set.finite_Iio (max N 5)).image _).subset hsub

lemma c2_finite_consecutive_triples_pow_of_two_primes_above (N : ℕ)
    (hprimes : ∀ m : ℕ, N ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (m / 2 < p ∧ p ≤ m) ∧ (m / 2 < q ∧ q ≤ m) ∧ p ≠ q) :
    {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial + (m + 2).factorial) ∧
      ∃ k y : ℕ, 2 ≤ k ∧ y ^ k = a}.Finite := by
  have hsub : {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial + (m + 2).factorial) ∧
      ∃ k y : ℕ, 2 ≤ k ∧ y ^ k = a} ⊆
      (fun m : ℕ => m.factorial + (m + 1).factorial + (m + 2).factorial) '' Set.Iio (max N 3) := by
    intro a ha
    rcases ha with ⟨⟨m, rfl⟩, ⟨k, y, hk, hy⟩⟩
    refine ⟨m, ?_, rfl⟩
    simp only [Set.mem_Iio]
    by_contra hge
    have hm3 : 3 ≤ m := by omega
    have hmN : N ≤ m := by omega
    rcases hprimes m hmN with ⟨p, q, hp, hq, hpm, hqm, hne⟩
    exact c2_consecutive_triple_ne_pow_of_two_primes m p q k hm3 hk hp hq hpm hqm hne y hy.symm
  exact ((Set.finite_Iio (max N 3)).image _).subset hsub

lemma c2_consecutive_pair_eq_pow_forces_odd_v2 (m k y : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hpow : m.factorial + (m + 1).factorial = y ^ k) :
    Odd (padicValNat 2 m.factorial) := by
  rcases Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
  have hforces := c2_consecutive_pair_eq_pow_forces_two_mul_prime m k y p hm hk hp
    ⟨hlt, by omega⟩ hpow
  have hm2_eq : m + 2 = 2 * p := hforces.1
  have hk2 : k = 2 := hforces.2
  subst hk2
  have hp3 : 3 ≤ p := by omega
  have h2_not_dvd_p : ¬ 2 ∣ p := by
    intro h2p
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv2_m2 : padicValNat 2 (m + 2) = 1 := by
    rw [hm2_eq, padicValNat.mul (by omega) hp.ne_zero, padicValNat.self (by omega),
        padicValNat.eq_zero_of_not_dvd h2_not_dvd_p, add_zero]
  have hfac : m.factorial + (m + 1).factorial = m.factorial * (m + 2) := by
    rw [Nat.factorial_succ]
    ring
  rw [hfac] at hpow
  have hval_eq : 2 * padicValNat 2 y = padicValNat 2 m.factorial + 1 := by
    calc 2 * padicValNat 2 y
        = padicValNat 2 (y ^ 2) := (padicValNat.pow y 2).symm
      _ = padicValNat 2 (m.factorial * (m + 2)) := by rw [← hpow]
      _ = padicValNat 2 m.factorial + padicValNat 2 (m + 2) :=
          padicValNat.mul (Nat.factorial_ne_zero m) (by omega)
      _ = padicValNat 2 m.factorial + 1 := by rw [hv2_m2]
  refine ⟨padicValNat 2 y - 1, ?_⟩
  omega

lemma c2_finite_consecutive_pairs_pow_of_three_le_k :
    {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial) ∧
      ∃ k y : ℕ, 3 ≤ k ∧ y ^ k = a}.Finite := by
  have hsub : {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial) ∧
      ∃ k y : ℕ, 3 ≤ k ∧ y ^ k = a} ⊆
      (fun m : ℕ => m.factorial + (m + 1).factorial) '' Set.Iio 3 := by
    intro a ha
    rcases ha with ⟨⟨m, rfl⟩, ⟨k, y, hk, hy⟩⟩
    refine ⟨m, ?_, rfl⟩
    simp only [Set.mem_Iio]
    by_contra hge
    have hm3 : 3 ≤ m := by omega
    rcases Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
    have hk2 := (c2_consecutive_pair_eq_pow_forces_two_mul_prime m k y p hm3 (by omega) hp
      ⟨hlt, by omega⟩ hy.symm).2
    omega
  exact ((Set.finite_Iio 3).image _).subset hsub

lemma c2_finite_consecutive_triples_pow_of_ne_three :
    {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial + (m + 2).factorial) ∧
      ∃ k y : ℕ, 2 ≤ k ∧ k ≠ 3 ∧ y ^ k = a}.Finite := by
  have hsub : {a : ℕ | (∃ m : ℕ, a = m.factorial + (m + 1).factorial + (m + 2).factorial) ∧
      ∃ k y : ℕ, 2 ≤ k ∧ k ≠ 3 ∧ y ^ k = a} ⊆
      (fun m : ℕ => m.factorial + (m + 1).factorial + (m + 2).factorial) '' Set.Iio 3 := by
    intro a ha
    rcases ha with ⟨⟨m, rfl⟩, ⟨k, y, hk, hne3, hy⟩⟩
    refine ⟨m, ?_, rfl⟩
    simp only [Set.mem_Iio]
    by_contra hge
    have hm3 : 3 ≤ m := by omega
    rcases Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
    have hk3 := (c2_consecutive_triple_eq_pow_forces_two_mul_prime m k y p hm3 hk hp
      ⟨hlt, by omega⟩ hy.symm).2
    exact hne3 hk3
  exact ((Set.finite_Iio 3).image _).subset hsub

lemma c2_consecutive_pair_eq_pow_forces_even_val (m k y q : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hqm : q ≤ m / 2)
    (hpow : m.factorial + (m + 1).factorial = y ^ k) :
    Even (padicValNat q m.factorial) := by
  rcases Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
  have hforces := c2_consecutive_pair_eq_pow_forces_two_mul_prime m k y p hm hk hp
    ⟨hlt, by omega⟩ hpow
  have hm2_eq : m + 2 = 2 * p := hforces.1
  have hk2 : k = 2 := hforces.2
  subst hk2
  have hfac : m.factorial + (m + 1).factorial = m.factorial * (m + 2) := by
    rw [Nat.factorial_succ]
    ring
  rw [hfac] at hpow
  have : Fact q.Prime := ⟨hq⟩
  have hq_not_dvd : ¬ q ∣ m + 2 := by
    rw [hm2_eq]
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with hq2 | hqp
    · have := Nat.le_of_dvd (by omega) hq2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      omega
  have hval_m2 : padicValNat q (m + 2) = 0 := padicValNat.eq_zero_of_not_dvd hq_not_dvd
  have hval_eq : 2 * padicValNat q y = padicValNat q m.factorial := by
    calc 2 * padicValNat q y
        = padicValNat q (y ^ 2) := (padicValNat.pow y 2).symm
      _ = padicValNat q (m.factorial * (m + 2)) := by rw [← hpow]
      _ = padicValNat q m.factorial + padicValNat q (m + 2) :=
          padicValNat.mul (Nat.factorial_ne_zero m) (by omega)
      _ = padicValNat q m.factorial := by rw [hval_m2, add_zero]
  refine ⟨padicValNat q y, ?_⟩
  omega

lemma c2_consecutive_triple_eq_pow_forces_three_dvd_val (m k y q : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hqm : q ≤ m / 2)
    (hpow : m.factorial + (m + 1).factorial + (m + 2).factorial = y ^ k) :
    3 ∣ padicValNat q m.factorial := by
  rcases Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
  have hforces := c2_consecutive_triple_eq_pow_forces_two_mul_prime m k y p hm hk hp
    ⟨hlt, by omega⟩ hpow
  have hm2_eq : m + 2 = 2 * p := hforces.1
  have hk3 : k = 3 := hforces.2
  subst hk3
  have hfac : m.factorial + (m + 1).factorial + (m + 2).factorial =
      m.factorial * (m + 2) ^ 2 := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    ring
  rw [hfac] at hpow
  have : Fact q.Prime := ⟨hq⟩
  have hq_not_dvd : ¬ q ∣ m + 2 := by
    rw [hm2_eq]
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with hq2 | hqp
    · have := Nat.le_of_dvd (by omega) hq2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      omega
  have hval_m2 : padicValNat q (m + 2) = 0 := padicValNat.eq_zero_of_not_dvd hq_not_dvd
  have hval_eq : 3 * padicValNat q y = padicValNat q m.factorial := by
    calc 3 * padicValNat q y
        = padicValNat q (y ^ 3) := (padicValNat.pow y 3).symm
      _ = padicValNat q (m.factorial * (m + 2) ^ 2) := by rw [← hpow]
      _ = padicValNat q m.factorial + padicValNat q ((m + 2) ^ 2) :=
          padicValNat.mul (Nat.factorial_ne_zero m) (by positivity)
      _ = padicValNat q m.factorial + 2 * padicValNat q (m + 2) := by
          rw [padicValNat.pow (m + 2) 2]
      _ = padicValNat q m.factorial := by rw [hval_m2, mul_zero, add_zero]
  exact ⟨padicValNat q y, hval_eq.symm⟩

lemma c2_consecutive_triple_eq_pow_forces_v2_mod_three (m k y : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hpow : m.factorial + (m + 1).factorial + (m + 2).factorial = y ^ k) :
    padicValNat 2 m.factorial % 3 = 1 := by
  rcases Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega) with ⟨p, hp, hlt, hle2⟩
  have hforces := c2_consecutive_triple_eq_pow_forces_two_mul_prime m k y p hm hk hp
    ⟨hlt, by omega⟩ hpow
  have hm2_eq : m + 2 = 2 * p := hforces.1
  have hk3 : k = 3 := hforces.2
  subst hk3
  have hp3 : 3 ≤ p := by omega
  have h2_not_dvd_p : ¬ 2 ∣ p := by
    intro h2p
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv2_m2 : padicValNat 2 (m + 2) = 1 := by
    rw [hm2_eq, padicValNat.mul (by omega) hp.ne_zero, padicValNat.self (by omega),
        padicValNat.eq_zero_of_not_dvd h2_not_dvd_p, add_zero]
  have hfac : m.factorial + (m + 1).factorial + (m + 2).factorial =
      m.factorial * (m + 2) ^ 2 := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    ring
  rw [hfac] at hpow
  have hval_eq : 3 * padicValNat 2 y = padicValNat 2 m.factorial + 2 := by
    calc 3 * padicValNat 2 y
        = padicValNat 2 (y ^ 3) := (padicValNat.pow y 3).symm
      _ = padicValNat 2 (m.factorial * (m + 2) ^ 2) := by rw [← hpow]
      _ = padicValNat 2 m.factorial + padicValNat 2 ((m + 2) ^ 2) :=
          padicValNat.mul (Nat.factorial_ne_zero m) (by positivity)
      _ = padicValNat 2 m.factorial + 2 * padicValNat 2 (m + 2) := by
          rw [padicValNat.pow (m + 2) 2]
      _ = padicValNat 2 m.factorial + 2 := by rw [hv2_m2, mul_one]
  omega

lemma c2_finite_two_term_pow_of_min_le (M : ℕ) :
    {a : ℕ | (∃ u v : ℕ, 2 ≤ u ∧ u ≤ M ∧ u < v ∧ a = u.factorial + v.factorial) ∧
      ∃ k y : ℕ, 2 ≤ k ∧ y ^ k = a}.Finite := by
  refine (c2_finite_sum_factorials_of_bounded_max (2 * M)).subset ?_
  intro a ha
  rcases ha with ⟨⟨u, v, hu2, huM, huv, rfl⟩, ⟨k, y, hk, hy⟩⟩
  have hv_lt : v < 2 * u := by
    by_contra hge
    exact c2_two_term_ne_pow_of_two_mul_le u v k hu2 (by omega) hk y hy.symm
  refine ⟨{u, v}, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> omega
  · exact (Finset.sum_pair (by omega)).symm

lemma c2_finite_insert_pow_of_non_pow_prefix (S₀ : Finset ℕ)
    (hc : 2 ≤ ∑ m ∈ S₀, m.factorial)
    (hnot : ∀ k z : ℕ, 2 ≤ k → ∑ m ∈ S₀, m.factorial ≠ z ^ k) :
    {a : ℕ | (∃ n : ℕ, n ∉ S₀ ∧ a = ∑ m ∈ insert n S₀, m.factorial) ∧
      ∃ k y : ℕ, 2 ≤ k ∧ y ^ k = a}.Finite := by
  set c := ∑ m ∈ S₀, m.factorial
  refine ((c2_finite_add_factorial_pow_of_not_pow c hc hnot).image
    (fun n : ℕ => c + n.factorial)).subset ?_
  intro a ha
  rcases ha with ⟨⟨n, hn, rfl⟩, ⟨k, y, hk, hy⟩⟩
  have hsum : ∑ m ∈ insert n S₀, m.factorial = c + n.factorial := by
    rw [Finset.sum_insert hn, add_comm]
  refine ⟨n, ⟨k, y, hk, ?_⟩, hsum.symm⟩
  rw [← hsum]
  exact hy.symm

lemma c2_no_pow_of_lacunary_ge_two (S : Finset ℕ) (hne : S.Nonempty) (k : ℕ) (hk : 2 ≤ k)
    (hge2 : ∀ n ∈ S, 2 ≤ n) (hlac : ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x ≤ y) :
    ∀ y : ℕ, ∑ n ∈ S, n.factorial ≠ y ^ k := by
  set a := S.min' hne
  have hmem : a ∈ S := Finset.min'_mem S hne
  have ha : 2 ≤ a := hge2 a hmem
  refine c2_no_pow_of_min_ge_two_and_two_mul_gap S a k ha hk hmem ?_
  intro n hn
  have hle : a ≤ n := Finset.min'_le S n hn
  by_cases heq : n = a
  · exact Or.inl heq
  · exact Or.inr (hlac a hmem n hn (by omega))

lemma c3_target_of_bounded_max
    (h_bdd : ∃ M : ℕ, ∀ S : Finset ℕ, ∀ k y : ℕ, 2 ≤ k →
      ∑ n ∈ S, n.factorial = y ^ k → ∀ n ∈ S, n ≤ M) :
    True ↔ ∀ k ≥ 2, {a : ℕ | (∃ S : Finset ℕ, a = ∑ n ∈ S, n.factorial) ∧ ∃ m, m ^ k = a}.Finite := by
  refine ⟨fun _ k hk => ?_, fun _ => trivial⟩
  obtain ⟨M, hM⟩ := h_bdd
  refine (c2_finite_sum_factorials_of_bounded_max M).subset ?_
  rintro a ⟨⟨S, rfl⟩, y, hy⟩
  exact ⟨S, fun n hn => hM S k y hk hy.symm n hn, rfl⟩

lemma c3_two_primes_in_half_interval_le_2121 (m : ℕ) (hm1 : 11 ≤ m) (hm2 : m ≤ 2121) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (m / 2 < p ∧ p ≤ m) ∧ (m / 2 < q ∧ q ≤ m) ∧ p ≠ q := by
  by_cases h1 : m ≤ 13
  · exact ⟨7, 11, by norm_num, by norm_num, by omega, by omega, by omega⟩
  · by_cases h2 : m ≤ 21
    · exact ⟨11, 13, by norm_num, by norm_num, by omega, by omega, by omega⟩
    · by_cases h3 : m ≤ 33
      · exact ⟨17, 19, by norm_num, by norm_num, by omega, by omega, by omega⟩
      · by_cases h4 : m ≤ 57
        · exact ⟨29, 31, by norm_num, by norm_num, by omega, by omega, by omega⟩
        · by_cases h5 : m ≤ 93
          · exact ⟨47, 53, by norm_num, by norm_num, by omega, by omega, by omega⟩
          · by_cases h6 : m ≤ 165
            · exact ⟨83, 89, by norm_num, by norm_num, by omega, by omega, by omega⟩
            · by_cases h7 : m ≤ 297
              · exact ⟨149, 151, by norm_num, by norm_num, by omega, by omega, by omega⟩
              · by_cases h8 : m ≤ 561
                · exact ⟨281, 283, by norm_num, by norm_num, by omega, by omega, by omega⟩
                · by_cases h9 : m ≤ 1081
                  · exact ⟨541, 547, by norm_num, by norm_num, by omega, by omega, by omega⟩
                  · exact ⟨1061, 1063, by norm_num, by norm_num, by omega, by omega, by omega⟩

lemma c3_toy_cube_mod3_prod_lt (n y : ℕ) (hpow : n.factorial + 1 = y ^ 3) :
    (3 ^ (padicValNat 3 n.factorial - 1) *
      ∏ q ∈ (Finset.range (n + 1)).filter (fun q => q.Prime ∧ q % 3 = 2),
        q ^ padicValNat q n.factorial) ^ 3 < n.factorial := by
  have hy2 : 2 ≤ y := by
    by_contra hy
    have hf : 1 ≤ n.factorial := Nat.factorial_pos n
    have hy1 : y ≤ 1 := by omega
    interval_cases y <;> omega
  have hfact : n.factorial = (y - 1) * (y ^ 2 + y + 1) := by
    have h1 : (y - 1) * (y ^ 2 + y + 1) + 1 = y ^ 3 := by
      zify [show 1 ≤ y by omega]
      ring
    omega
  have hy1_pos : 0 < y - 1 := by omega
  have hquad_pos : 0 < y ^ 2 + y + 1 := by positivity
  have hnot9 : ¬ 9 ∣ y ^ 2 + y + 1 := by
    intro h9
    have hm : (y ^ 2 + y + 1) % 9 = 0 := Nat.dvd_iff_mod_eq_zero.mp h9
    have hmod : ((y % 9) ^ 2 + (y % 9) + 1) % 9 = 0 := by
      have : (y ^ 2 + y + 1) % 9 = ((y % 9) ^ 2 + (y % 9) + 1) % 9 := by
        simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
      omega
    have hlt : y % 9 < 9 := Nat.mod_lt y (by omega)
    interval_cases (y % 9) <;> norm_num at hmod
  have hdvd3 : 3 ^ (padicValNat 3 n.factorial - 1) ∣ y - 1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hvq : padicValNat 3 (y ^ 2 + y + 1) ≤ 1 := by
      by_contra hgt
      have h2le : 2 ≤ padicValNat 3 (y ^ 2 + y + 1) := by omega
      have h2 : 3 ^ 2 ∣ y ^ 2 + y + 1 :=
        (padicValNat_dvd_iff_le hquad_pos.ne').mpr h2le
      exact hnot9 h2
    have hvmul : padicValNat 3 n.factorial =
        padicValNat 3 (y - 1) + padicValNat 3 (y ^ 2 + y + 1) := by
      rw [hfact, padicValNat.mul hy1_pos.ne' hquad_pos.ne']
    have hle : padicValNat 3 n.factorial - 1 ≤ padicValNat 3 (y - 1) := by omega
    exact (padicValNat_dvd_iff_le hy1_pos.ne').mpr hle
  have hdvd_q : ∀ q, q.Prime → q % 3 = 2 → q ^ padicValNat q n.factorial ∣ y - 1 := by
    intro q hqp hqm
    have : Fact q.Prime := ⟨hqp⟩
    have hnotq : ¬ q ∣ y ^ 2 + y + 1 := by
      intro hqd
      have hq_quad : ((y : ZMod q) ^ 2 + (y : ZMod q) + 1) = 0 := by
        have h0 : ((y ^ 2 + y + 1 : ℕ) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff (y ^ 2 + y + 1) q).mpr hqd
        push_cast at h0
        exact h0
      have hy3 : (y : ZMod q) ^ 3 = 1 := by
        have : ((y : ZMod q) - 1) * ((y : ZMod q) ^ 2 + (y : ZMod q) + 1) = (y : ZMod q) ^ 3 - 1 := by ring
        rw [hq_quad, mul_zero] at this
        exact sub_eq_zero.mp this.symm
      have hy0 : (y : ZMod q) ≠ 0 := by
        intro h0
        rw [h0] at hy3
        norm_num at hy3
      have hflt : (y : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
      have hq_eq : q - 1 = 3 * (q / 3) + 1 := by omega
      rw [hq_eq, pow_add, pow_mul, hy3, one_pow, one_mul, pow_one] at hflt
      rw [hflt] at hq_quad
      have h3z : ((3 : ℕ) : ZMod q) = 0 := by
        norm_num at hq_quad ⊢
        exact hq_quad
      have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
      have hqle : q ≤ 3 := Nat.le_of_dvd (by omega) hq3
      have hq2 : 2 ≤ q := hqp.two_le
      have hq23 : q = 2 ∨ q = 3 := by omega
      rcases hq23 with rfl | rfl
      · norm_num at hq3
      · omega
    have hcop : Nat.Coprime (q ^ padicValNat q n.factorial) (y ^ 2 + y + 1) :=
      (hqp.coprime_iff_not_dvd.mpr hnotq).pow_left _
    have hdvdf : q ^ padicValNat q n.factorial ∣ (y - 1) * (y ^ 2 + y + 1) := by
      rw [← hfact]
      exact pow_padicValNat_dvd
    exact hcop.dvd_of_dvd_mul_right hdvdf
  have hdvd_prod_aux : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q % 3 = 2) →
      (∏ q ∈ s, q ^ padicValNat q n.factorial) ∣ y - 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp only [Finset.prod_empty, one_dvd]
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have ha_p := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ q ∈ s, q.Prime ∧ q % 3 = 2 :=
        fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime (a ^ padicValNat a n.factorial)
          (∏ q ∈ s, q ^ padicValNat q n.factorial) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hne : a ≠ q := fun h => ha (h ▸ hq)
        exact ((Nat.coprime_primes ha_p.1 (hs' q hq).1).mpr hne).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_q a ha_p.1 ha_p.2) (ih hs')
  have hdvd_prod : (∏ q ∈ (Finset.range (n + 1)).filter (fun q => q.Prime ∧ q % 3 = 2),
      q ^ padicValNat q n.factorial) ∣ y - 1 :=
    hdvd_prod_aux _ fun q hq => (Finset.mem_filter.mp hq).2
  have hcop3 : Nat.Coprime (3 ^ (padicValNat 3 n.factorial - 1))
      (∏ q ∈ (Finset.range (n + 1)).filter (fun q => q.Prime ∧ q % 3 = 2),
        q ^ padicValNat q n.factorial) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    simp only [Finset.mem_filter] at hq
    have hne : 3 ≠ q := by omega
    exact ((Nat.coprime_primes (by decide) hq.2.1).mpr hne).pow _ _
  have hdvd_all : 3 ^ (padicValNat 3 n.factorial - 1) *
      ∏ q ∈ (Finset.range (n + 1)).filter (fun q => q.Prime ∧ q % 3 = 2),
        q ^ padicValNat q n.factorial ∣ y - 1 :=
    hcop3.mul_dvd_of_dvd_of_dvd hdvd3 hdvd_prod
  have hle : 3 ^ (padicValNat 3 n.factorial - 1) *
      ∏ q ∈ (Finset.range (n + 1)).filter (fun q => q.Prime ∧ q % 3 = 2),
        q ^ padicValNat q n.factorial ≤ y - 1 :=
    Nat.le_of_dvd hy1_pos hdvd_all
  have hcube : (y - 1) ^ 3 < (y - 1) * (y ^ 2 + y + 1) := by
    zify [show 1 ≤ y by omega]
    nlinarith
  calc (3 ^ (padicValNat 3 n.factorial - 1) *
        ∏ q ∈ (Finset.range (n + 1)).filter (fun q => q.Prime ∧ q % 3 = 2),
          q ^ padicValNat q n.factorial) ^ 3
      ≤ (y - 1) ^ 3 := Nat.pow_le_pow_left hle 3
    _ < (y - 1) * (y ^ 2 + y + 1) := hcube
    _ = n.factorial := hfact.symm

lemma c3_factorization_centralBinom_eq_zero {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (h1 : 2 * n / 3 < p) (h2 : p ≤ n) :
    n.centralBinom.factorization p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hcb_pos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  rw [Nat.factorization_def _ hp]
  have hmul : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [Nat.two_mul, Nat.add_sub_cancel] using this
  have hv_eq : padicValNat p ((2 * n).choose n) + 2 * padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    have h1' := padicValNat.mul (p := p) (mul_ne_zero hcb_pos.ne' (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n)
    have h2' := padicValNat.mul (p := p) hcb_pos.ne' (Nat.factorial_ne_zero n)
    rw [hmul] at h1'
    omega
  have hp3 : 3 ≤ p := by omega
  have h3p : 2 * n < 3 * p := by omega
  have h2n_lt_p2 : 2 * n < p ^ 2 := by nlinarith
  have hn_lt_p2 : n < p ^ 2 := by omega
  have hv1 : padicValNat p n.factorial = 1 := by
    have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) hn_lt_p2
    rw [padicValNat_factorial (show Nat.log p n < 2 by exact hlog)]
    simp only [Finset.sum_Ico_succ_top (by decide : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty,
      zero_add, pow_one]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hv2 : padicValNat p (2 * n).factorial = 2 := by
    have hlog : Nat.log p (2 * n) < 2 := Nat.log_lt_of_lt_pow (by omega) h2n_lt_p2
    rw [padicValNat_factorial (show Nat.log p (2 * n) < 2 by exact hlog)]
    simp only [Finset.sum_Ico_succ_top (by decide : 1 ≤ 1), Finset.Ico_self, Finset.sum_empty,
      zero_add, pow_one]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  omega

lemma c4_ramanujan_arith_bound (n : ℕ) (hn : 1061 ≤ n) :
    (Nat.sqrt (2 * n) + 2) * (Nat.log 2 (2 * n) + 1) < 2 * (n / 3) := by
  set s := Nat.sqrt (2 * n) with hs_def
  set L := Nat.log 2 (2 * n) with hL_def
  have hs_sq : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
  have hdiv : n ≤ 3 * (n / 3) + 2 := by omega
  have hL_ge : 11 ≤ L := by
    rw [hL_def, Nat.le_log_iff_pow_le (by omega) (by omega)]
    norm_num
    omega
  have h2L_le : 2 ^ L ≤ 2 * n := Nat.pow_log_le_self 2 (by omega)
  by_cases hL11 : L = 11
  · have hs_ge : 46 ≤ s := by
      rw [hs_def, Nat.le_sqrt]
      omega
    rw [hL11]
    nlinarith
  · have hL12 : 12 ≤ L := by omega
    have hpow_ge : 4096 ≤ 2 * n := by
      calc 4096 = 2 ^ 12 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL12
        _ ≤ 2 * n := h2L_le
    have hs_ge : 64 ≤ s := by
      rw [hs_def, Nat.le_sqrt]
      omega
    have hkey : ∀ k : ℕ, 12 ≤ k → 16 * (k + 1) ^ 2 < 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have h1 : (k + 1 + 1) ^ 2 < 2 * (k + 1) ^ 2 := by nlinarith
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        nlinarith
    have h16 : 16 * (L + 1) ^ 2 < 2 * n := lt_of_lt_of_le (hkey L hL12) h2L_le
    have h4 : 4 * (L + 1) * s < 2 * n := by nlinarith
    have h3 : 3 * (s + 2) * (L + 1) + 4 ≤ 4 * (L + 1) * s := by nlinarith
    nlinarith

lemma c4_prod_primes_le_four_pow (n : ℕ) :
    (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hle : n ≤ 2
    · interval_cases n <;> decide
    · have hgt2 : 2 < n := by omega
      by_cases heven : n % 2 = 0
      · have hnotp : ¬ n.Prime := by
          intro hp
          rcases hp.eq_two_or_odd with rfl | hodd <;> omega
        have hfilt : (Finset.range (n + 1)).filter Nat.Prime =
            (Finset.range n).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · intro ⟨hlt, hp⟩
            refine ⟨?_, hp⟩
            by_contra hge
            have : p = n := by omega
            subst this
            exact hnotp hp
          · intro ⟨hlt, hp⟩
            exact ⟨by omega, hp⟩
        rw [hfilt]
        have hsub : n = (n - 1) + 1 := by omega
        rw [hsub]
        calc (∏ p ∈ (Finset.range ((n - 1) + 1)).filter Nat.Prime, p)
            ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
          _ ≤ 4 ^ ((n - 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      · set m := n / 2 with hm_def
        have hn : n = 2 * m + 1 := by omega
        have hm : 1 ≤ m := by omega
        have hsplit : (Finset.range (n + 1)).filter Nat.Prime =
            (Finset.range (m + 2)).filter Nat.Prime ∪
            ((Finset.range (n + 1)).filter Nat.Prime).filter (fun p => m + 1 < p) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          constructor
          · intro ⟨hlt, hp⟩
            by_cases hpm : p < m + 2
            · exact Or.inl ⟨hpm, hp⟩
            · exact Or.inr ⟨⟨hlt, hp⟩, by omega⟩
          · rintro (⟨hpm, hp⟩ | ⟨⟨hlt, hp⟩, _⟩)
            · exact ⟨by omega, hp⟩
            · exact ⟨hlt, hp⟩
        have hdisj : Disjoint ((Finset.range (m + 2)).filter Nat.Prime)
            (((Finset.range (n + 1)).filter Nat.Prime).filter (fun p => m + 1 < p)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_range] at hp1 hp2
          omega
        rw [hsplit, Finset.prod_union hdisj]
        have h1 : (∏ p ∈ (Finset.range (m + 2)).filter Nat.Prime, p) ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have hdvd_each : ∀ p ∈ ((Finset.range (n + 1)).filter Nat.Prime).filter (fun p => m + 1 < p),
            p.Prime ∧ p ∣ (2 * m + 1).choose m := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp
          rcases hp with ⟨⟨hlt, hp⟩, hgt⟩
          refine ⟨hp, ?_⟩
          have hfact_eq : (2 * m + 1).choose m * m.factorial * (m + 1).factorial =
              (2 * m + 1).factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
            rw [show 2 * m + 1 - m = m + 1 by omega] at this
            exact this
          have hp_dvd_top : p ∣ (2 * m + 1).factorial :=
            hp.dvd_factorial.mpr (by omega)
          rw [← hfact_eq] at hp_dvd_top
          have hnd1 : ¬ p ∣ (m + 1).factorial := by
            rw [hp.dvd_factorial]; omega
          have hnd2 : ¬ p ∣ m.factorial := by
            rw [hp.dvd_factorial]; omega
          rcases hp.dvd_mul.mp hp_dvd_top with h12 | h3
          · rcases hp.dvd_mul.mp h12 with h1' | h2'
            · exact h1'
            · exact absurd h2' hnd2
          · exact absurd h3 hnd1
        have hprod_dvd_aux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ (2 * m + 1).choose m) →
            (∏ p ∈ T, p) ∣ (2 * m + 1).choose m := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ihT =>
            intro h
            rw [Finset.prod_insert ha]
            have ha' := h a (Finset.mem_insert_self a s)
            have hs' : ∀ p ∈ s, p.Prime ∧ p ∣ (2 * m + 1).choose m :=
              fun p hp => h p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
              Nat.Coprime.prod_right fun p hp =>
                (Nat.coprime_primes ha'.1 (hs' p hp).1).mpr (fun heq => ha (heq ▸ hp))
            exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 (ihT hs')
        have hprod_dvd : (∏ p ∈ ((Finset.range (n + 1)).filter Nat.Prime).filter (fun p => m + 1 < p), p) ∣
            (2 * m + 1).choose m := hprod_dvd_aux _ hdvd_each
        have hchoose_pos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
        have h2 : (∏ p ∈ ((Finset.range (n + 1)).filter Nat.Prime).filter (fun p => m + 1 < p), p) ≤
            (2 * m + 1).choose m := Nat.le_of_dvd hchoose_pos hprod_dvd
        have hchoose_le : (2 * m + 1).choose m ≤ 4 ^ m := by
          have hsum := Nat.sum_range_choose (2 * m + 1)
          have hsub_le : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
              ∑ k ∈ Finset.range (2 * m + 1 + 1), (2 * m + 1).choose k := by
            have hpair : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 1 + 1) := by
              intro x hx
              rw [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Finset.mem_range]
              omega
            have hle_sum := Finset.sum_le_sum_of_subset (f := fun k => (2 * m + 1).choose k) hpair
            rw [Finset.sum_pair (by omega : m ≠ m + 1)] at hle_sum
            exact hle_sum
          have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
            have := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
            rw [show 2 * m + 1 - m = m + 1 by omega] at this
            exact this
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm]
          omega
        calc (∏ p ∈ (Finset.range (m + 2)).filter Nat.Prime, p) *
              (∏ p ∈ ((Finset.range (n + 1)).filter Nat.Prime).filter (fun p => m + 1 < p), p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 (h2.trans hchoose_le)
          _ = 4 ^ n := by rw [← pow_add]; congr 1; omega

def c4_chi3 (k : ℕ) : ℝ :=
  if k % 3 = 1 then 1 else if k % 3 = 2 then -1 else 0

lemma c4_chi3_mul (a b : ℕ) : c4_chi3 (a * b) = c4_chi3 a * c4_chi3 b := by
  unfold c4_chi3
  have hmod : (a * b) % 3 = (a % 3 * (b % 3)) % 3 := Nat.mul_mod a b 3
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [hmod, ha, hb]

lemma c4_sum_chi3_bounds (a b : ℕ) (f : ℕ → ℝ)
    (hnn : ∀ k, a ≤ k → 0 ≤ f k) (hanti : ∀ k, a ≤ k → f (k + 1) ≤ f k) :
    (a % 3 ≠ 2 → 0 ≤ ∑ k ∈ Finset.Icc a b, c4_chi3 k * f k ∧
        ∑ k ∈ Finset.Icc a b, c4_chi3 k * f k ≤ f a) ∧
    (a % 3 = 2 → -f a ≤ ∑ k ∈ Finset.Icc a b, c4_chi3 k * f k ∧
        ∑ k ∈ Finset.Icc a b, c4_chi3 k * f k ≤ 0) := by
  suffices h : ∀ d a b : ℕ, b + 1 - a ≤ d →
      (∀ k, a ≤ k → 0 ≤ f k) → (∀ k, a ≤ k → f (k + 1) ≤ f k) →
      (a % 3 ≠ 2 → 0 ≤ ∑ k ∈ Finset.Icc a b, c4_chi3 k * f k ∧
          ∑ k ∈ Finset.Icc a b, c4_chi3 k * f k ≤ f a) ∧
      (a % 3 = 2 → -f a ≤ ∑ k ∈ Finset.Icc a b, c4_chi3 k * f k ∧
          ∑ k ∈ Finset.Icc a b, c4_chi3 k * f k ≤ 0) by
    exact h (b + 1 - a) a b le_rfl hnn hanti
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hd hnn hanti
    by_cases hlt : b < a
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      have hfa := hnn a le_rfl
      exact ⟨fun _ => ⟨le_rfl, hfa⟩, fun _ => ⟨by linarith, le_rfl⟩⟩
    · have hab : a ≤ b := by omega
      have hsplit1 : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hna : a ∉ Finset.Icc (a + 1) b := by
        simp only [Finset.mem_Icc]; omega
      have hsum1 : ∑ k ∈ Finset.Icc a b, c4_chi3 k * f k =
          c4_chi3 a * f a + ∑ k ∈ Finset.Icc (a + 1) b, c4_chi3 k * f k := by
        rw [hsplit1, Finset.sum_insert hna]
      have hih1 := ih (b + 1 - (a + 1)) (by omega) (a + 1) b le_rfl
        (fun k hk => hnn k (by omega)) (fun k hk => hanti k (by omega))
      have hfa1 : f (a + 1) ≤ f a := hanti a le_rfl
      have hfa0 : 0 ≤ f a := hnn a le_rfl
      have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have hchi : c4_chi3 a = 0 := by unfold c4_chi3; simp [h0]
        rw [hsum1, hchi, zero_mul, zero_add]
        have ⟨hlo, hhi⟩ := hih1.1 (by omega)
        exact ⟨fun _ => ⟨hlo, le_trans hhi hfa1⟩, fun h => absurd h (by omega)⟩
      · have hchi : c4_chi3 a = 1 := by unfold c4_chi3; simp [h1]
        rw [hsum1, hchi, one_mul]
        have ⟨hlo, hhi⟩ := hih1.2 (by omega)
        exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun h => absurd h (by omega)⟩
      · have hchi : c4_chi3 a = -1 := by unfold c4_chi3; simp [h2]
        rw [hsum1, hchi, neg_one_mul]
        have ⟨hlo, hhi⟩ := hih1.1 (by omega)
        exact ⟨fun h => absurd h2 h, fun _ => ⟨by linarith, by linarith⟩⟩

lemma c4_abs_sum_chi3_mul_le (a b : ℕ) (f : ℕ → ℝ)
    (hnn : ∀ k, a ≤ k → 0 ≤ f k) (hanti : ∀ k, a ≤ k → f (k + 1) ≤ f k) :
    |∑ k ∈ Finset.Icc a b, c4_chi3 k * f k| ≤ f a := by
  have hb := c4_sum_chi3_bounds a b f hnn hanti
  have hfa : 0 ≤ f a := hnn a le_rfl
  by_cases h2 : a % 3 = 2
  · have ⟨hlo, hhi⟩ := hb.2 h2
    rw [abs_le]
    exact ⟨hlo, by linarith⟩
  · have ⟨hlo, hhi⟩ := hb.1 h2
    rw [abs_le]
    exact ⟨by linarith, hhi⟩

lemma c5_log_div_anti (k : ℕ) (hk : 3 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hlog_ge : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 : Real.exp 1 ≤ (k : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    simpa using h2
  have hlog_diff : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) / (k : ℝ) := div_pos hk1_pos hk_pos
    have hle := Real.log_le_sub_one_of_pos hpos
    have heq : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      field_simp
      ring
    linarith
  push_cast
  rw [div_le_div_iff₀ hk1_pos hk_pos]
  have hmul : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlog_diff hk_pos.le
    have hmul1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
    linarith
  nlinarith

lemma c5_abs_sum_chi3_log_div_le_one (n : ℕ) :
    |∑ k ∈ Finset.Icc 1 n, c4_chi3 k * (Real.log (k : ℝ) / (k : ℝ))| ≤ 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  by_cases hn1 : n = 1
  · subst hn1
    simp [c4_chi3]
  by_cases hn2 : n = 2
  · subst hn2
    have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hset, Finset.sum_pair (by decide)]
    have h1 : c4_chi3 1 * (Real.log (1 : ℕ) / (1 : ℕ)) = 0 := by simp
    have h2 : c4_chi3 2 * (Real.log (2 : ℕ) / (2 : ℕ)) = -(Real.log 2 / 2) := by
      simp [c4_chi3]
    rw [h1, h2, zero_add, abs_neg]
    have hpos : (0 : ℝ) ≤ Real.log 2 / 2 := by positivity
    rw [abs_of_nonneg hpos]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hn3 : 3 ≤ n := by omega
  have hsplit : Finset.Icc 1 n = ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
  have h1 : c4_chi3 1 * (Real.log (1 : ℕ) / (1 : ℕ)) = 0 := by simp
  have h2 : c4_chi3 2 * (Real.log (2 : ℕ) / (2 : ℕ)) = -(Real.log 2 / 2) := by
    simp [c4_chi3]
  rw [h1, h2, zero_add]
  have hbounds := (c4_sum_chi3_bounds 3 n (fun k => Real.log (k : ℝ) / (k : ℝ))
    (fun k hk => by positivity)
    (fun k hk => c5_log_div_anti k hk)).1 (by decide)
  have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog3_le : Real.log (3 : ℕ) / (3 : ℕ) ≤ 1 := by
    push_cast
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  rw [abs_le]
  constructor <;> linarith [hbounds.1, hbounds.2]

noncomputable def c5_L3 (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, c4_chi3 m * (1 / (m : ℝ))

lemma c5_L3_lower_and_diff (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    (1 / 2 : ℝ) ≤ c5_L3 n ∧ |c5_L3 n - c5_L3 (n / d)| ≤ (d : ℝ) / (n : ℝ) := by
  have hanti_inv : ∀ a k : ℕ, 1 ≤ a → a ≤ k → (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
    intro a k ha hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := le_trans ha hk
      positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [one_div_le_one_div hk1_pos hk_pos]
    exact_mod_cast Nat.le_succ k
  constructor
  · unfold c5_L3
    by_cases hn1 : n = 1
    · subst hn1
      simp [c4_chi3]
      norm_num
    by_cases hn2 : n = 2
    · subst hn2
      have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      rw [hset, Finset.sum_pair (by decide)]
      simp [c4_chi3]
      norm_num
    have hn3 : 3 ≤ n := by omega
    have hsplit : Finset.Icc 1 n = ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
    have h12 : c4_chi3 1 * (1 / (1 : ℕ)) + c4_chi3 2 * (1 / (2 : ℕ)) = (1 / 2 : ℝ) := by
      simp [c4_chi3]
      norm_num
    rw [h12]
    have htail := (c4_sum_chi3_bounds 3 n (fun m => 1 / (m : ℝ))
      (fun k _ => by positivity)
      (fun k hk => hanti_inv 3 k (by omega) hk)).1 (by decide)
    linarith [htail.1]
  · unfold c5_L3
    have hq_le : n / d ≤ n := Nat.div_le_self n d
    have hlt : n < d * (n / d + 1) := Nat.lt_mul_div_succ n (by omega)
    generalize n / d = q at hq_le hlt ⊢
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 q ∪ Finset.Icc (q + 1) n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    have habs := c4_abs_sum_chi3_mul_le (q + 1) n (fun m => 1 / (m : ℝ))
      (fun k _ => by positivity)
      (fun k hk => hanti_inv (q + 1) k (Nat.succ_pos q) hk)
    refine le_trans habs ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hd hdn
      positivity
    have hq_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hq_pos hn_pos, one_mul]
    have hle : (n : ℝ) ≤ (d : ℝ) * ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlt.le
    linarith

lemma c5_sum_log_div_mul_sub_one_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 6 := by
  by_cases hn2 : n < 2
  · have hemp : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp]
    norm_num
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  set M := Nat.log 2 n
  let dyad : ℕ → Finset ℕ := fun m => Finset.Ico (2 ^ m) (2 ^ (m + 1))
  have hsub : Finset.Icc 2 n ⊆ (Finset.Icc 1 M).biUnion dyad := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 k, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨?_, Nat.log_mono_right hk.2⟩
      have h1 : 1 = Nat.log 2 2 := by decide
      rw [h1]
      exact Nat.log_mono_right hk.1
    · simp only [dyad, Finset.mem_Ico]
      exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) k⟩
  have hnn : ∀ k ∈ (Finset.Icc 1 M).biUnion dyad,
      0 ≤ Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    rcases hk with ⟨m, hm, hkm⟩
    rw [Finset.mem_Icc] at hm
    simp only [dyad, Finset.mem_Ico] at hkm
    have hm_ne : m ≠ 0 := by omega
    have hk2 : 2 ≤ k := le_trans (Nat.le_self_pow hm_ne 2) hkm.1
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith
    positivity
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) dyad := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    simp only [dyad, Finset.mem_Ico] at hk1 hk2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hpow : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by decide) hgt
      omega
  have h1 : ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ dyad m,
        Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)) ?_
    rw [Finset.sum_biUnion hdisj]
  have hblock : ∀ m ∈ Finset.Icc 1 M,
      ∑ k ∈ dyad m, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        2 * (((m : ℝ) + 1) / (2 : ℝ) ^ m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_ne : m ≠ 0 := by omega
    have h2m_ge2 : 2 ≤ 2 ^ m := Nat.le_self_pow hm_ne 2
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hterm : ∀ k ∈ dyad m,
        Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
          2 * ((m : ℝ) + 1) / ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
      intro k hk
      simp only [dyad, Finset.mem_Ico] at hk
      have hk_ge : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk_lt : (k : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hk.2
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le h2m_pos hk_ge
      have hlog_le : Real.log (k : ℝ) ≤ (m : ℝ) + 1 := by
        have hlt1 : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 1)) :=
          Real.log_le_log hk_pos hk_lt.le
        rw [Real.log_pow] at hlt1
        push_cast at hlt1
        nlinarith
      have hden_ge : (2 : ℝ) ^ m * (2 : ℝ) ^ m / 2 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        have h2m_r : (2 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m_ge2
        have hk1_ge : (2 : ℝ) ^ m / 2 ≤ (k : ℝ) - 1 := by linarith
        nlinarith
      have hden_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
        have h2m_r : (2 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m_ge2
        nlinarith
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith
    have hsum_le := Finset.sum_le_sum hterm
    simp only [dyad, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
    have hcard : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    rw [hcard] at hsum_le
    refine le_trans hsum_le ?_
    push_cast
    have hne : ((2 : ℝ) ^ m) ≠ 0 := h2m_pos.ne'
    have heq : (2 : ℝ) ^ m * (2 * ((m : ℝ) + 1) / ((2 : ℝ) ^ m * (2 : ℝ) ^ m)) =
        2 * (((m : ℝ) + 1) / (2 : ℝ) ^ m) := by
      field_simp [hne]
    linarith
  have hgeom : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, (((m : ℝ) + 1) / (2 : ℝ) ^ m) =
      3 - ((N : ℝ) + 3) / (2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero =>
      simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      push_cast
      have hne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      rw [pow_succ]
      field_simp [hne]
      ring
  have hsum_blocks := Finset.sum_le_sum hblock
  rw [← Finset.mul_sum, hgeom M] at hsum_blocks
  have hpos_rem : (0 : ℝ) ≤ ((M : ℝ) + 3) / (2 : ℝ) ^ M := by positivity
  linarith [h1, hsum_blocks]
