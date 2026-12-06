import Mathlib

/-!
# Erdős Problem #385 Part (i) — Unconditional Natural Density 1, Chebyshev `O(N / log N)` Exception Bound & Arbitrarily Long Witness Runs for `F(n) = max {m + p(m) | m < n composite}` (Standalone Verified Library)

Standalone Mathlib-only formalization of **269 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche for **Erdős Problem #385 Part (i) (Erdős–Eggleton–Selfridge)**:

> Let $F(n) := \max\{m + p(m) \mid m < n \text{ composite}\}$ where $p(m)$ is the least prime
> divisor of $m$. Is it true that $F(n) > n$ for all sufficiently large $n$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional Natural Density 1 & Explicit Chebyshev `O(N / log N)` Counterexample Bound
   (`c5_witness_density_tendsto_one`, `c5_sSup_gt_density_tendsto_one`, `c5_no_witness_density_tendsto_zero`,
   `c5_no_witness_card_Ico_mul_log_le`, `c5_no_witness_card_Ico_le_primeCounting`):**
   Using self-contained central-binomial Chebyshev bounds (`c5_prod_primes_Ioc_dvd_central_choose`,
   `c5_primeCounting_mul_log_le`), proves unconditionally that the set of `n` satisfying `F(n) > n`
   has natural density `1` and counterexamples in `[a, b)` are bounded by `π(b) - π(a)` and `O(N / log N)`.
2. **Unbounded Excess, Arbitrarily Long Consecutive Runs & 3-Consecutive-Even Coverage
   (`c5_exists_ge_sSup_witness_gt_add`, `c5_exists_witness_run_of_length`,
   `c5_exists_witness_of_three_consecutive_even`, `c5_sSup_witness_prime_sq_succ`):**
   Proves `F(n) - n > K` infinitely often for every `K`, arbitrarily long consecutive runs of `n`
   with `F(n) > n`, and that at least one of any 3 consecutive even integers `≥ 6` satisfies `F(n) > n`.
3. **Exact Pure-`ℕ` Quotient / Rough-Shift Equivalences & Primorial Obstructions
   (`c5_exists_witness_iff_exists_prime_div_rough`, `c5_no_witness_iff_forall_prime_div_minFac_lt`,
   `c5_no_witness_primorial_or_prime_pair`, `c4_eventually_lt_sSup_of_eventually_exists_Ico_rough_gt_primeCounting_sub`):**
   Exact structural equivalences reducing the open pointwise conjecture to prime/smooth-minFac conspiracies.
-/

set_option linter.unusedVariables false

lemma c4_minFac_sq_le {m : ℕ} (hm1 : 1 < m) (hnp : ¬ m.Prime) :
    m.minFac * m.minFac ≤ m := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  rcases Nat.minFac_dvd m with ⟨r, hr_eq⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · simp at hr_eq
      omega
    · simp at hr_eq
      rw [hr_eq] at hnp
      exact hnp hp
  have hle : m.minFac ≤ r :=
    Nat.minFac_le_of_dvd hr2 ⟨m.minFac, by rw [mul_comm]; exact hr_eq⟩
  calc
    m.minFac * m.minFac ≤ m.minFac * r := Nat.mul_le_mul_left _ hle
    _ = m := hr_eq.symm

lemma c4_not_prime_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ (a * b).Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd a ⟨b, rfl⟩ with h1 | hself
  · omega
  · nlinarith

lemma c4_minFac_mul_eq_left {p r : ℕ} (hp : p.Prime) (hr : 1 < r) (hle : p ≤ r.minFac) :
    (p * r).minFac = p := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le ⟨r, rfl⟩
  · have hpr_ne : p * r ≠ 1 := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hq : (p * r).minFac.Prime := Nat.minFac_prime hpr_ne
    have hqdvd : (p * r).minFac ∣ p * r := Nat.minFac_dvd (p * r)
    rcases hq.dvd_mul.mp hqdvd with hqp | hqr
    · rcases hp.eq_one_or_self_of_dvd _ hqp with h1 | hself
      · exact absurd h1 hq.ne_one
      · omega
    · exact le_trans hle (Nat.minFac_le_of_dvd hq.two_le hqr)

lemma c4_quotient_iff_witness (n C : ℕ) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) ↔
    (∃ p : ℕ, p.Prime ∧ p * p < n ∧ 0 < n % p ∧ n % p + C < p ∧ p ≤ (n / p).minFac) := by
  constructor
  · rintro ⟨m, hmn, hnp, hm1, hgt⟩
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp2 : 2 ≤ p := hp.two_le
    have hdvd : p ∣ m := Nat.minFac_dvd m
    have hsq : p * p ≤ m := c4_minFac_sq_le hm1 hnp
    have hpp_lt : p * p < n := lt_of_le_of_lt hsq hmn
    set r := m / p
    have hpr : p * r = m := Nat.mul_div_cancel' hdvd
    have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
    have hml : n % p < p := Nat.mod_lt n hp.pos
    have hr_eq : r = n / p := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have h1 : p * (r + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p hlt
        have h2 : p * (r + 1) = m + p := by rw [Nat.mul_add, mul_one, hpr]
        omega
      · have h1 : p * (n / p + 1) ≤ p * r := Nat.mul_le_mul_left p hgt'
        have h2 : p * (n / p + 1) = p * (n / p) + p := by rw [Nat.mul_add, mul_one]
        omega
    have hpm : p * (n / p) = m := by
      rw [← hr_eq]
      exact hpr
    have hle : p ≤ (n / p).minFac := by
      rw [← hr_eq]
      have hpr_ge : p * p ≤ p * r := by omega
      have hle_pr : p ≤ r := Nat.le_of_mul_le_mul_left hpr_ge hp.pos
      have hr2 : 2 ≤ r := le_trans hp2 hle_pr
      have hq : r.minFac.Prime := Nat.minFac_prime (by omega)
      have hqdvd_r : r.minFac ∣ r := Nat.minFac_dvd r
      have hqdvd_m : r.minFac ∣ m := dvd_trans hqdvd_r ⟨p, by rw [mul_comm]; exact hpr.symm⟩
      exact Nat.minFac_le_of_dvd hq.two_le hqdvd_m
    exact ⟨p, hp, hpp_lt, by omega, by omega, hle⟩
  · rintro ⟨p, hp, hpp_lt, hmod_pos, hmod_lt, hle⟩
    set r := n / p
    set m := p * r
    have hp2 : 2 ≤ p := hp.two_le
    have hdm : p * r + n % p = n := Nat.div_add_mod n p
    have hml : n % p < p := Nat.mod_lt n hp.pos
    have hmn : m < n := by omega
    have hr_ge : p ≤ r := by
      by_contra hlt
      have h1 : p * (r + 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
      have h2 : p * (r + 1) = p * r + p := by rw [Nat.mul_add, mul_one]
      omega
    have hr2 : 2 ≤ r := by omega
    have hnp : ¬ m.Prime := c4_not_prime_mul hp2 hr2
    have hm1 : 1 < m := by
      have h4 : 2 * 2 ≤ p * r := Nat.mul_le_mul hp2 hr2
      change 1 < p * r
      omega
    have hmin : m.minFac = p := c4_minFac_mul_eq_left hp (by omega) hle
    have hgt : n + C < m + m.minFac := by
      rw [hmin]
      omega
    exact ⟨m, hmn, hnp, hm1, hgt⟩

lemma c4_toy_mod30_witness (n : ℕ) (hn : 38 ≤ n) (hmod : n % 30 = 8) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 1 < m + m.minFac := by
  rw [c4_quotient_iff_witness]
  refine ⟨5, by norm_num, by omega, by omega, by omega, ?_⟩
  have hq : (n / 5).minFac.Prime := Nat.minFac_prime (by omega)
  have hne2 : (n / 5).minFac ≠ 2 := by
    intro h2
    rcases (h2 ▸ Nat.minFac_dvd (n / 5)) with ⟨k, hk⟩
    omega
  have hne3 : (n / 5).minFac ≠ 3 := by
    intro h3
    rcases (h3 ▸ Nat.minFac_dvd (n / 5)) with ⟨k, hk⟩
    omega
  have hne4 : (n / 5).minFac ≠ 4 := by
    intro h4
    have h4p : ¬ (4 : ℕ).Prime := by norm_num
    exact h4p (h4 ▸ hq)
  have h2le : 2 ≤ (n / 5).minFac := hq.two_le
  omega

lemma c4_no_witness_forces_prime_shifts (n C k : ℕ)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) (hrough : k + C < (n - k).minFac) :
    (n - k).Prime := by
  by_contra hnp
  exact hno ⟨n - k, by omega, hnp, by omega, by omega⟩

lemma c4_no_witness_prime_of_no_small_prime_dvd (n C k : ℕ)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hndvd : ∀ p : ℕ, p.Prime → p ≤ k + C → ¬ p ∣ (n - k)) :
    (n - k).Prime := by
  apply c4_no_witness_forces_prime_shifts n C k hno hk1 hkn
  by_contra hle
  exact hndvd (n - k).minFac (Nat.minFac_prime (by omega)) (by omega) (Nat.minFac_dvd (n - k))

lemma c4_no_witness_smallest_nondiv_prime (n q : ℕ)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hq : q.Prime) (hndvd : ¬ q ∣ n)
    (hmin : ∀ r : ℕ, r.Prime → r < q → r ∣ n) (hqn : q + 1 < n) :
    (n - q).Prime := by
  have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
    simpa using hno
  have hrough : q + 0 < (n - q).minFac := by
    set r := (n - q).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrdvd : r ∣ n - q := Nat.minFac_dvd (n - q)
    have hne : r ≠ q := by
      intro heq
      rw [heq] at hrdvd
      rcases hrdvd with ⟨t, ht⟩
      exact hndvd ⟨t + 1, by rw [Nat.mul_add, mul_one]; omega⟩
    have hnlt : ¬ r < q := by
      intro hlt
      have hrn : r ∣ n := hmin r hr hlt
      have hrq : r ∣ q := by
        rcases hrn with ⟨a, ha⟩
        rcases hrdvd with ⟨b, hb⟩
        refine ⟨a - b, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      rcases hq.eq_one_or_self_of_dvd r hrq with h1 | hself
      · exact hr.ne_one h1
      · exact hne hself
    omega
  exact c4_no_witness_forces_prime_shifts n 0 q hno0 (by have := hq.two_le; omega) hqn hrough

lemma c4_witness_of_semiprime {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hlo : p * q < n) (hhi : n < p * q + p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hmin : (p * q).minFac = p :=
    c4_minFac_mul_eq_left hp (by omega) (by rw [hq.minFac_eq]; exact hpq)
  refine ⟨p * q, hlo, c4_not_prime_mul hp2 hq2, by nlinarith, ?_⟩
  rw [hmin]
  exact hhi

lemma c4_witness_of_prime_sq {n p : ℕ}
    (hp : p.Prime) (hlo : p * p < n) (hhi : n < p * p + p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac :=
  c4_witness_of_semiprime hp hp (le_refl p) hlo hhi

lemma c4_witness_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  set m := n - 1
  have hm_eq : m = 2 * (m / 2) := by omega
  have hnp : ¬ m.Prime := by
    rw [hm_eq]
    exact c4_not_prime_mul (le_refl 2) (by omega)
  have hmin : m.minFac = 2 :=
    le_antisymm
      (Nat.minFac_le_of_dvd (le_refl 2) ⟨m / 2, hm_eq⟩)
      (Nat.minFac_prime (by omega)).two_le
  exact ⟨m, by omega, hnp, by omega, by rw [hmin]; omega⟩

lemma c4_witness_of_mod6_eq4 {n : ℕ} (hn : 10 ≤ n) (hmod : n % 6 = 4) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 1 < m + m.minFac := by
  set m := n - 1
  have hm_eq : m = 3 * (m / 3) := by omega
  have hnp : ¬ m.Prime := by
    rw [hm_eq]
    exact c4_not_prime_mul (by omega) (by omega)
  have hmin : m.minFac = 3 := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd (by omega) ⟨m / 3, hm_eq⟩
    · have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hne2 : m.minFac ≠ 2 := by
        intro h2
        rcases (h2 ▸ Nat.minFac_dvd m) with ⟨k, hk⟩
        omega
      have h2le : 2 ≤ m.minFac := hq.two_le
      omega
  exact ⟨m, by omega, hnp, by omega, by rw [hmin]; omega⟩

lemma c4_no_witness_forces_pred_prime_and_mod6 {n : ℕ} (hn : 10 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 1).Prime ∧ (n % 6 = 0 ∨ n % 6 = 2) := by
  constructor
  · have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
      simpa using hno
    have h2le : 2 ≤ (n - 1).minFac := (Nat.minFac_prime (by omega)).two_le
    exact c4_no_witness_forces_prime_shifts n 0 1 hno0 (le_refl 1) (by omega) (by omega)
  · by_cases hodd : n % 2 = 1
    · exact absurd (c4_witness_of_odd (by omega) hodd) hno
    · by_cases hm4 : n % 6 = 4
      · rcases c4_witness_of_mod6_eq4 hn hm4 with ⟨m, hmn, hnp, hm1, hgt⟩
        exact absurd ⟨m, hmn, hnp, hm1, by omega⟩ hno
      · omega

lemma c4_witness_of_mod30_eq6 (n : ℕ) (hn : 36 ≤ n) (hmod : n % 30 = 6) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 3 < m + m.minFac := by
  rw [c4_quotient_iff_witness]
  refine ⟨5, by norm_num, by omega, by omega, by omega, ?_⟩
  have hq : (n / 5).minFac.Prime := Nat.minFac_prime (by omega)
  have hne2 : (n / 5).minFac ≠ 2 := by
    intro h2
    rcases (h2 ▸ Nat.minFac_dvd (n / 5)) with ⟨k, hk⟩
    omega
  have hne3 : (n / 5).minFac ≠ 3 := by
    intro h3
    rcases (h3 ▸ Nat.minFac_dvd (n / 5)) with ⟨k, hk⟩
    omega
  have hne4 : (n / 5).minFac ≠ 4 := by
    intro h4
    have h4p : ¬ (4 : ℕ).Prime := by norm_num
    exact h4p (h4 ▸ hq)
  have h2le : 2 ≤ (n / 5).minFac := hq.two_le
  omega

lemma c4_witness_of_mod30_eq26 (n : ℕ) (hn : 26 ≤ n) (hmod : n % 30 = 26) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 3 < m + m.minFac := by
  rw [c4_quotient_iff_witness]
  refine ⟨5, by norm_num, by omega, by omega, by omega, ?_⟩
  have hq : (n / 5).minFac.Prime := Nat.minFac_prime (by omega)
  have hne2 : (n / 5).minFac ≠ 2 := by
    intro h2
    rcases (h2 ▸ Nat.minFac_dvd (n / 5)) with ⟨k, hk⟩
    omega
  have hne3 : (n / 5).minFac ≠ 3 := by
    intro h3
    rcases (h3 ▸ Nat.minFac_dvd (n / 5)) with ⟨k, hk⟩
    omega
  have hne4 : (n / 5).minFac ≠ 4 := by
    intro h4
    have h4p : ¬ (4 : ℕ).Prime := by norm_num
    exact h4p (h4 ▸ hq)
  have h2le : 2 ≤ (n / 5).minFac := hq.two_le
  omega

lemma c4_no_witness_forces_mod30 {n : ℕ} (hn : 38 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    n % 30 = 0 ∨ n % 30 = 2 ∨ n % 30 = 12 ∨ n % 30 = 14 ∨
      n % 30 = 18 ∨ n % 30 = 20 ∨ n % 30 = 24 := by
  have h6 : n % 6 = 0 ∨ n % 6 = 2 :=
    (c4_no_witness_forces_pred_prime_and_mod6 (by omega) hno).2
  have hne6 : n % 30 ≠ 6 := by
    intro h
    rcases c4_witness_of_mod30_eq6 n (by omega) h with ⟨m, hmn, hnp, hm1, hgt⟩
    exact hno ⟨m, hmn, hnp, hm1, by omega⟩
  have hne8 : n % 30 ≠ 8 := by
    intro h
    rcases c4_toy_mod30_witness n hn h with ⟨m, hmn, hnp, hm1, hgt⟩
    exact hno ⟨m, hmn, hnp, hm1, by omega⟩
  have hne26 : n % 30 ≠ 26 := by
    intro h
    rcases c4_witness_of_mod30_eq26 n (by omega) h with ⟨m, hmn, hnp, hm1, hgt⟩
    exact hno ⟨m, hmn, hnp, hm1, by omega⟩
  omega

lemma c4_seven_le_minFac {r : ℕ} (hr : 1 < r) (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) :
    7 ≤ r.minFac := by
  have hq : r.minFac.Prime := Nat.minFac_prime (by omega)
  have h2le : 2 ≤ r.minFac := hq.two_le
  have hne2 : r.minFac ≠ 2 := by
    intro h
    rcases (h ▸ Nat.minFac_dvd r) with ⟨k, hk⟩
    omega
  have hne3 : r.minFac ≠ 3 := by
    intro h
    rcases (h ▸ Nat.minFac_dvd r) with ⟨k, hk⟩
    omega
  have hne4 : r.minFac ≠ 4 := by
    intro h
    exact (by norm_num : ¬ (4 : ℕ).Prime) (h ▸ hq)
  have hne5 : r.minFac ≠ 5 := by
    intro h
    rcases (h ▸ Nat.minFac_dvd r) with ⟨k, hk⟩
    omega
  have hne6 : r.minFac ≠ 6 := by
    intro h
    exact (by norm_num : ¬ (6 : ℕ).Prime) (h ▸ hq)
  omega

lemma c4_witness_of_mod210_eq12 (n : ℕ) (hn : 50 ≤ n) (hmod : n % 210 = 12) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 1 < m + m.minFac := by
  rw [c4_quotient_iff_witness]
  have hdiv : n / 7 = 30 * (n / 210) + 1 := by omega
  refine ⟨7, by norm_num, by omega, by omega, by omega, ?_⟩
  exact c4_seven_le_minFac (by omega) (by omega) (by omega) (by omega)

lemma c4_bddAbove_witness_set (n : ℕ) :
    BddAbove {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  refine ⟨2 * n, ?_⟩
  rintro k ⟨m, hmn, _, hm1, rfl⟩
  have hle : m.minFac ≤ m := Nat.minFac_le (by omega)
  omega

lemma c4_lt_sSup_witness_set_iff (n : ℕ) :
    n < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ↔
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  set S := {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac}
  constructor
  · intro hlt
    by_contra hno
    have hle : ∀ k ∈ S, k ≤ n := by
      rintro k ⟨m, hmn, hnp, hm1, rfl⟩
      by_contra hgt
      exact hno ⟨m, hmn, hnp, hm1, by omega⟩
    by_cases hne : S.Nonempty
    · have hsup : sSup S ≤ n := csSup_le hne hle
      omega
    · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, csSup_empty] at hlt
      exact not_lt_bot hlt
  · rintro ⟨m, hmn, hnp, hm1, hgt⟩
    have hmem : m + m.minFac ∈ S := ⟨m, hmn, hnp, hm1, rfl⟩
    exact lt_of_lt_of_le hgt (le_csSup (c4_bddAbove_witness_set n) hmem)

lemma c4_eventually_lt_sSup_iff_eventually_quotient :
    (∀ᶠ n in Filter.atTop,
      n < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac}) ↔
    (∀ᶠ n in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ p * p < n ∧ 0 < n % p ∧ n % p < p ∧ p ≤ (n / p).minFac) := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun n => ?_)
  rw [c4_lt_sSup_witness_set_iff]
  simpa using c4_quotient_iff_witness n 0

lemma c4_witness_iff_composite_rough_shift (n C : ℕ) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) ↔
    (∃ k : ℕ, 1 ≤ k ∧ k + 1 < n ∧ k + C < (n - k).minFac ∧ ¬ (n - k).Prime) := by
  constructor
  · rintro ⟨m, hmn, hnp, hm1, hgt⟩
    refine ⟨n - m, by omega, by omega, ?_, ?_⟩
    · have hsub : n - (n - m) = m := by omega
      rw [hsub]
      omega
    · have hsub : n - (n - m) = m := by omega
      rw [hsub]
      exact hnp
  · rintro ⟨k, hk1, hkn, hrough, hnp⟩
    exact ⟨n - k, by omega, hnp, by omega, by omega⟩

lemma c4_witness_of_prime_coprime_below {n C p : ℕ}
    (hp : p.Prime) (hpp : p * p < n) (hpos : 0 < n % p) (hlt : n % p + C < p)
    (hcop : ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ (n / p)) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac := by
  rw [c4_quotient_iff_witness]
  refine ⟨p, hp, hpp, hpos, hlt, ?_⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hr_ge : p ≤ n / p := by
    have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
    have hml : n % p < p := Nat.mod_lt n hp.pos
    by_contra hlt'
    have h1 : p * (n / p + 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
    have h2 : p * (n / p + 1) = p * (n / p) + p := by rw [Nat.mul_add, mul_one]
    omega
  by_contra hlt_min
  have hq : (n / p).minFac.Prime := Nat.minFac_prime (by omega)
  exact hcop (n / p).minFac hq (by omega) (Nat.minFac_dvd (n / p))

lemma c4_no_witness_forces_small_prime_dvd_div {n C p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hp : p.Prime) (hpp : p * p < n) (hpos : 0 < n % p) (hlt : n % p + C < p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ q ∣ (n / p) := by
  by_contra hall
  apply hno
  apply c4_witness_of_prime_coprime_below hp hpp hpos hlt
  intro q hq hqp hqdvd
  exact hall ⟨q, hq, hqp, hqdvd⟩

lemma c4_witness_of_prime_seven {n : ℕ} (hn : 50 ≤ n) (hmod7 : n % 7 ≠ 0)
    (h2 : (n / 7) % 2 ≠ 0) (h3 : (n / 7) % 3 ≠ 0) (h5 : (n / 7) % 5 ≠ 0) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have h := (c4_quotient_iff_witness n 0).mpr
    ⟨7, by norm_num, by omega, by omega, by omega,
      c4_seven_le_minFac (by omega) h2 h3 h5⟩
  rcases h with ⟨m, hmn, hnp, hm1, hgt⟩
  exact ⟨m, hmn, hnp, hm1, by omega⟩

lemma c4_no_witness_mod6_eq2_forces_twin_primes {n : ℕ} (hn : 10 ≤ n) (hmod : n % 6 = 2)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 1).Prime ∧ (n - 3).Prime := by
  constructor
  · exact (c4_no_witness_forces_pred_prime_and_mod6 hn hno).1
  · have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
      simpa using hno
    apply c4_no_witness_prime_of_no_small_prime_dvd n 0 3 hno0 (by omega) (by omega)
    intro p hp hple hdvd
    have hp2 : 2 ≤ p := hp.two_le
    have hp23 : p = 2 ∨ p = 3 := by omega
    rcases hdvd with ⟨k, hk⟩
    rcases hp23 with rfl | rfl <;> omega

lemma c4_no_witness_mod6_eq0_ndvd5_forces_prime_sub5 {n : ℕ} (hn : 12 ≤ n)
    (hmod6 : n % 6 = 0) (hmod5 : n % 5 ≠ 0)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 5).Prime := by
  have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
    simpa using hno
  apply c4_no_witness_prime_of_no_small_prime_dvd n 0 5 hno0 (by omega) (by omega)
  intro p hp hple hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hne4 : p ≠ 4 := by
    intro h4
    exact (by norm_num : ¬ (4 : ℕ).Prime) (h4 ▸ hp)
  have hp235 : p = 2 ∨ p = 3 ∨ p = 5 := by omega
  rcases hdvd with ⟨k, hk⟩
  rcases hp235 with rfl | rfl | rfl <;> omega

lemma c4_witness_set_mono {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    {k : ℕ | ∃ m < n₁, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ⊆
    {k : ℕ | ∃ m < n₂, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  rintro k ⟨m, hm, hnp, hm1, rfl⟩
  exact ⟨m, lt_of_lt_of_le hm hle, hnp, hm1, rfl⟩

lemma c4_sSup_witness_set_mono {n₁ n₂ : ℕ} (hn₁ : 5 ≤ n₁) (hle : n₁ ≤ n₂) :
    sSup {k : ℕ | ∃ m < n₁, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ≤
    sSup {k : ℕ | ∃ m < n₂, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  apply csSup_le_csSup (c4_bddAbove_witness_set n₂)
  · refine ⟨4 + Nat.minFac 4, 4, by omega, by norm_num, by omega, rfl⟩
  · exact c4_witness_set_mono hle

lemma c4_not_dvd_sub_of_not_iff_dvd {n k p : ℕ} (hkn : k ≤ n)
    (hxor : ¬ (p ∣ n ↔ p ∣ k)) : ¬ p ∣ (n - k) := by
  intro hdvd
  apply hxor
  constructor
  · intro hpn
    rcases hpn with ⟨a, ha⟩
    rcases hdvd with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  · intro hpk
    rcases hpk with ⟨a, ha⟩
    rcases hdvd with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [Nat.mul_add]
    omega

lemma c4_no_witness_prime_of_xor_dvd (n C k : ℕ)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hxor : ∀ p : ℕ, p.Prime → p ≤ k + C → ¬ (p ∣ n ↔ p ∣ k)) :
    (n - k).Prime := by
  apply c4_no_witness_prime_of_no_small_prime_dvd n C k hno hk1 hkn
  intro p hp hple
  exact c4_not_dvd_sub_of_not_iff_dvd (by omega) (hxor p hp hple)

lemma c4_minFac_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).minFac = p := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_pow_self p (by omega))
  · have hpk : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hq : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : (p ^ k).minFac ∣ p := hq.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
    rcases hp.eq_one_or_self_of_dvd _ hqp with h1 | hself
    · exact absurd h1 hq.ne_one
    · omega

lemma c4_witness_of_prime_pow {n p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hlo : p ^ k < n) (hhi : n < p ^ k + p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hpow : p ^ k = p ^ (k - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h1 : 2 ≤ p ^ (k - 1) := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hnp : ¬ (p ^ k).Prime := by
    rw [hpow]
    exact c4_not_prime_mul h1 hp.two_le
  have hm1 : 1 < p ^ k := by
    have hpk : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  refine ⟨p ^ k, hlo, hnp, hm1, ?_⟩
  rw [c4_minFac_pow hp (by omega)]
  exact hhi

lemma c4_witness_mono_C {n C₁ C₂ : ℕ} (hC : C₁ ≤ C₂)
    (h : ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C₂ < m + m.minFac) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C₁ < m + m.minFac := by
  rcases h with ⟨m, hmn, hnp, hm1, hgt⟩
  exact ⟨m, hmn, hnp, hm1, by omega⟩

lemma c4_witness_implies_bound_C {n C : ℕ}
    (h : ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    (C + 2) * (C + 2) < n := by
  rcases (c4_quotient_iff_witness n C).mp h with ⟨p, _, hpp, hpos, hlt, _⟩
  have hle : C + 2 ≤ p := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul hle hle) hpp

lemma c4_excess_sq_lt (n m : ℕ) (hmn : m < n) (hm1 : 1 < m) (hnp : ¬ m.Prime) :
    (m + m.minFac - n) * (m + m.minFac - n) < n := by
  have hsq : m.minFac * m.minFac ≤ m := c4_minFac_sq_le hm1 hnp
  have hle : m + m.minFac - n ≤ m.minFac := by omega
  calc
    (m + m.minFac - n) * (m + m.minFac - n) ≤ m.minFac * m.minFac :=
      Nat.mul_le_mul hle hle
    _ ≤ m := hsq
    _ < n := hmn

lemma c4_sSup_witness_set_le_add_of_le_sq {n b : ℕ} (hn : 5 ≤ n) (hb : n ≤ b * b) :
    sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ≤ n + b - 2 := by
  have hb3 : 3 ≤ b := by
    by_contra hlt
    have hle2 : b ≤ 2 := by omega
    have hsq : b * b ≤ 2 * 2 := Nat.mul_le_mul hle2 hle2
    omega
  apply csSup_le
  · exact ⟨4 + Nat.minFac 4, 4, by omega, by norm_num, by omega, rfl⟩
  · rintro k ⟨m, hmn, hnp, hm1, rfl⟩
    have hsq : m.minFac * m.minFac ≤ m := c4_minFac_sq_le hm1 hnp
    have hlt_b : m.minFac < b := by
      by_contra hge
      have hle : b ≤ m.minFac := by omega
      have hsq' : b * b ≤ m.minFac * m.minFac := Nat.mul_le_mul hle hle
      omega
    omega

lemma c4_no_witness_mod30_eq0_ndvd7_forces_prime_sub7 {n : ℕ} (hn : 10 ≤ n)
    (hmod30 : n % 30 = 0) (hmod7 : n % 7 ≠ 0)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 1).Prime ∧ (n - 7).Prime := by
  constructor
  · exact (c4_no_witness_forces_pred_prime_and_mod6 hn hno).1
  · have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
      simpa using hno
    apply c4_no_witness_prime_of_no_small_prime_dvd n 0 7 hno0 (by omega) (by omega)
    intro p hp hple hdvd
    have hp2 : 2 ≤ p := hp.two_le
    have hne4 : p ≠ 4 := by
      intro h4
      exact (by norm_num : ¬ (4 : ℕ).Prime) (h4 ▸ hp)
    have hne6 : p ≠ 6 := by
      intro h6
      exact (by norm_num : ¬ (6 : ℕ).Prime) (h6 ▸ hp)
    have hp2357 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by omega
    rcases hdvd with ⟨k, hk⟩
    rcases hp2357 with rfl | rfl | rfl | rfl <;> omega

lemma c4_no_witness_mod30_eq20_forces_prime_sub9 {n : ℕ} (hn : 20 ≤ n)
    (hmod30 : n % 30 = 20) (hmod7 : n % 7 ≠ 2)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 9).Prime := by
  have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
    simpa using hno
  apply c4_no_witness_prime_of_no_small_prime_dvd n 0 9 hno0 (by omega) (by omega)
  intro p hp hple hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hne4 : p ≠ 4 := by
    intro h4
    exact (by norm_num : ¬ (4 : ℕ).Prime) (h4 ▸ hp)
  have hne6 : p ≠ 6 := by
    intro h6
    exact (by norm_num : ¬ (6 : ℕ).Prime) (h6 ▸ hp)
  have hne8 : p ≠ 8 := by
    intro h8
    exact (by norm_num : ¬ (8 : ℕ).Prime) (h8 ▸ hp)
  have hne9 : p ≠ 9 := by
    intro h9
    exact (by norm_num : ¬ (9 : ℕ).Prime) (h9 ▸ hp)
  have hp2357 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by omega
  rcases hdvd with ⟨k, hk⟩
  rcases hp2357 with rfl | rfl | rfl | rfl <;> omega

lemma c4_witness_of_composite_in_interval {n d : ℕ}
    (h : ∃ m, n - d < m ∧ m < n ∧ ¬ m.Prime ∧ 1 < m ∧ d ≤ m.minFac) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  rcases h with ⟨m, hlo, hhi, hnp, hm1, hmin⟩
  exact ⟨m, hhi, hnp, hm1, by omega⟩

lemma c4_no_witness_all_rough_in_interval_prime {n d m : ℕ}
    (hno : ¬ ∃ m' < n, ¬ m'.Prime ∧ 1 < m' ∧ n < m' + m'.minFac)
    (hlo : n - d < m) (hhi : m < n) (hm1 : 1 < m) (hmin : d ≤ m.minFac) :
    m.Prime := by
  by_contra hnp
  exact hno ⟨m, hhi, hnp, hm1, by omega⟩

lemma c4_no_witness_mod30_eq14_forces_prime_triplet {n : ℕ} (hn : 10 ≤ n)
    (hmod30 : n % 30 = 14) (hmod7 : n % 7 ≠ 0)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 1).Prime ∧ (n - 3).Prime ∧ (n - 7).Prime := by
  have htwin := c4_no_witness_mod6_eq2_forces_twin_primes hn (by omega) hno
  refine ⟨htwin.1, htwin.2, ?_⟩
  have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
    simpa using hno
  apply c4_no_witness_prime_of_no_small_prime_dvd n 0 7 hno0 (by omega) (by omega)
  intro p hp hple hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hne4 : p ≠ 4 := by
    intro h4
    exact (by norm_num : ¬ (4 : ℕ).Prime) (h4 ▸ hp)
  have hne6 : p ≠ 6 := by
    intro h6
    exact (by norm_num : ¬ (6 : ℕ).Prime) (h6 ▸ hp)
  have hp2357 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by omega
  rcases hdvd with ⟨k, hk⟩
  rcases hp2357 with rfl | rfl | rfl | rfl <;> omega

lemma c4_witness_of_mod210_eq78 (n : ℕ) (hn : 50 ≤ n) (hmod : n % 210 = 78) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 5 < m + m.minFac := by
  rw [c4_quotient_iff_witness]
  have hdiv : n / 7 = 30 * (n / 210) + 11 := by omega
  refine ⟨7, by norm_num, by omega, by omega, by omega, ?_⟩
  exact c4_seven_le_minFac (by omega) (by omega) (by omega) (by omega)

lemma c4_witness_of_mod210_eq80 (n : ℕ) (hn : 50 ≤ n) (hmod : n % 210 = 80) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 3 < m + m.minFac := by
  rw [c4_quotient_iff_witness]
  have hdiv : n / 7 = 30 * (n / 210) + 11 := by omega
  refine ⟨7, by norm_num, by omega, by omega, by omega, ?_⟩
  exact c4_seven_le_minFac (by omega) (by omega) (by omega) (by omega)

lemma c4_no_witness_mod30_eq2_forces_prime_triplet {n : ℕ} (hn : 12 ≤ n)
    (hmod30 : n % 30 = 2) (hmod7 : n % 7 ≠ 2)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 1).Prime ∧ (n - 3).Prime ∧ (n - 9).Prime := by
  have htwin := c4_no_witness_mod6_eq2_forces_twin_primes (by omega) (by omega) hno
  refine ⟨htwin.1, htwin.2, ?_⟩
  have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
    simpa using hno
  apply c4_no_witness_prime_of_no_small_prime_dvd n 0 9 hno0 (by omega) (by omega)
  intro p hp hple hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hne4 : p ≠ 4 := by
    intro h4
    exact (by norm_num : ¬ (4 : ℕ).Prime) (h4 ▸ hp)
  have hne6 : p ≠ 6 := by
    intro h6
    exact (by norm_num : ¬ (6 : ℕ).Prime) (h6 ▸ hp)
  have hne8 : p ≠ 8 := by
    intro h8
    exact (by norm_num : ¬ (8 : ℕ).Prime) (h8 ▸ hp)
  have hne9 : p ≠ 9 := by
    intro h9
    exact (by norm_num : ¬ (9 : ℕ).Prime) (h9 ▸ hp)
  have hp2357 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by omega
  rcases hdvd with ⟨k, hk⟩
  rcases hp2357 with rfl | rfl | rfl | rfl <;> omega

lemma c4_no_witness_mod30_eq18_forces_prime_triplet {n : ℕ} (hn : 12 ≤ n)
    (hmod30 : n % 30 = 18) (hmod7 : n % 7 ≠ 0)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 1).Prime ∧ (n - 5).Prime ∧ (n - 7).Prime := by
  refine ⟨(c4_no_witness_forces_pred_prime_and_mod6 (by omega) hno).1,
    c4_no_witness_mod6_eq0_ndvd5_forces_prime_sub5 hn (by omega) (by omega) hno, ?_⟩
  have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
    simpa using hno
  apply c4_no_witness_prime_of_no_small_prime_dvd n 0 7 hno0 (by omega) (by omega)
  intro p hp hple hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hne4 : p ≠ 4 := by
    intro h4
    exact (by norm_num : ¬ (4 : ℕ).Prime) (h4 ▸ hp)
  have hne6 : p ≠ 6 := by
    intro h6
    exact (by norm_num : ¬ (6 : ℕ).Prime) (h6 ▸ hp)
  have hp2357 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by omega
  rcases hdvd with ⟨k, hk⟩
  rcases hp2357 with rfl | rfl | rfl | rfl <;> omega

lemma c4_no_witness_mod30_eq24_forces_prime_triplet {n : ℕ} (hn : 12 ≤ n)
    (hmod30 : n % 30 = 24) (hmod7 : n % 7 ≠ 0)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 1).Prime ∧ (n - 5).Prime ∧ (n - 7).Prime := by
  refine ⟨(c4_no_witness_forces_pred_prime_and_mod6 (by omega) hno).1,
    c4_no_witness_mod6_eq0_ndvd5_forces_prime_sub5 hn (by omega) (by omega) hno, ?_⟩
  have hno0 : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + 0 < m + m.minFac := by
    simpa using hno
  apply c4_no_witness_prime_of_no_small_prime_dvd n 0 7 hno0 (by omega) (by omega)
  intro p hp hple hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hne4 : p ≠ 4 := by
    intro h4
    exact (by norm_num : ¬ (4 : ℕ).Prime) (h4 ▸ hp)
  have hne6 : p ≠ 6 := by
    intro h6
    exact (by norm_num : ¬ (6 : ℕ).Prime) (h6 ▸ hp)
  have hp2357 : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by omega
  rcases hdvd with ⟨k, hk⟩
  rcases hp2357 with rfl | rfl | rfl | rfl <;> omega

lemma c4_eleven_le_minFac {r : ℕ} (hr : 1 < r)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0) (h7 : r % 7 ≠ 0) :
    11 ≤ r.minFac := by
  have h7le : 7 ≤ r.minFac := c4_seven_le_minFac hr h2 h3 h5
  have hq : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hne7 : r.minFac ≠ 7 := by
    intro h
    rcases (h ▸ Nat.minFac_dvd r) with ⟨k, hk⟩
    omega
  have hne8 : r.minFac ≠ 8 := by
    intro h
    exact (by norm_num : ¬ (8 : ℕ).Prime) (h ▸ hq)
  have hne9 : r.minFac ≠ 9 := by
    intro h
    exact (by norm_num : ¬ (9 : ℕ).Prime) (h ▸ hq)
  have hne10 : r.minFac ≠ 10 := by
    intro h
    exact (by norm_num : ¬ (10 : ℕ).Prime) (h ▸ hq)
  omega

lemma c4_witness_of_prime_eleven {n : ℕ} (hn : 122 ≤ n) (hmod11 : n % 11 ≠ 0)
    (h2 : (n / 11) % 2 ≠ 0) (h3 : (n / 11) % 3 ≠ 0)
    (h5 : (n / 11) % 5 ≠ 0) (h7 : (n / 11) % 7 ≠ 0) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have h := (c4_quotient_iff_witness n 0).mpr
    ⟨11, by norm_num, by omega, by omega, by omega,
      c4_eleven_le_minFac (by omega) h2 h3 h5 h7⟩
  rcases h with ⟨m, hmn, hnp, hm1, hgt⟩
  exact ⟨m, hmn, hnp, hm1, by omega⟩

lemma c4_no_witness_forces_all_coprime_shifts_prime {n C y k : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ n)
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) (hky : k + C ≤ y)
    (hcop : ∀ p : ℕ, p.Prime → p ≤ k + C → ¬ p ∣ k) :
    (n - k).Prime := by
  apply c4_no_witness_prime_of_xor_dvd n C k hno hk1 hkn
  intro p hp hple hiff
  exact hcop p hp hple (hiff.mp (hdiv p hp (le_trans hple hky)))

lemma c4_witness_of_div_prime {n p : ℕ}
    (hp : p.Prime) (hpp : p * p < n) (hpos : 0 < n % p) (hq : (n / p).Prime) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
  have hml : n % p < p := Nat.mod_lt n hp.pos
  have hpq : p ≤ n / p := by
    by_contra hlt
    have h1 : p * (n / p + 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
    have h2 : p * (n / p + 1) = p * (n / p) + p := by rw [Nat.mul_add, mul_one]
    omega
  exact c4_witness_of_semiprime hp hq hpq (by omega) (by omega)

lemma c4_no_witness_forces_div_not_prime {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hpp : p * p < n) (hpos : 0 < n % p) :
    ¬ (n / p).Prime := by
  intro hq
  exact hno (c4_witness_of_div_prime hp hpp hpos hq)

lemma c4_le_sSup_witness_set {n : ℕ} (hn : 6 ≤ n) :
    n ≤ sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  by_cases hodd : n % 2 = 1
  · exact le_of_lt ((c4_lt_sSup_witness_set_iff n).mpr (c4_witness_of_odd (by omega) hodd))
  · set m := n - 2
    have hm_eq : m = 2 * (m / 2) := by omega
    have hnp : ¬ m.Prime := by
      rw [hm_eq]
      exact c4_not_prime_mul (le_refl 2) (by omega)
    have hmin : m.minFac = 2 :=
      le_antisymm
        (Nat.minFac_le_of_dvd (le_refl 2) ⟨m / 2, hm_eq⟩)
        (Nat.minFac_prime (by omega)).two_le
    have hmem : n ∈ {k : ℕ | ∃ m' < n, ¬ m'.Prime ∧ 1 < m' ∧ k = m' + m'.minFac} :=
      ⟨m, by omega, hnp, by omega, by rw [hmin]; omega⟩
    exact le_csSup (c4_bddAbove_witness_set n) hmem

lemma c4_lt_sSup_witness_set_iff_ne {n : ℕ} (hn : 6 ≤ n) :
    n < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ↔
    sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ≠ n := by
  have hle : n ≤ sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} :=
    c4_le_sSup_witness_set hn
  omega

lemma c4_no_witness_6 :
    ¬ ∃ m < 6, ¬ m.Prime ∧ 1 < m ∧ 6 < m + m.minFac := by
  rintro ⟨m, hmn, hnp, hm1, hgt⟩
  have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · have h4 : Nat.minFac 4 = 2 := by decide
    omega
  · exact hnp (by norm_num)

lemma c4_no_witness_8 :
    ¬ ∃ m < 8, ¬ m.Prime ∧ 1 < m ∧ 8 < m + m.minFac := by
  rintro ⟨m, hmn, hnp, hm1, hgt⟩
  have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · have h4 : Nat.minFac 4 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h6 : Nat.minFac 6 = 2 := by decide
    omega
  · exact hnp (by norm_num)

lemma c4_five_le_minFac {r : ℕ} (hr : 1 < r) (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) :
    5 ≤ r.minFac := by
  have hq : r.minFac.Prime := Nat.minFac_prime (by omega)
  have h2le : 2 ≤ r.minFac := hq.two_le
  have hne2 : r.minFac ≠ 2 := by
    intro h
    rcases (h ▸ Nat.minFac_dvd r) with ⟨k, hk⟩
    omega
  have hne3 : r.minFac ≠ 3 := by
    intro h
    rcases (h ▸ Nat.minFac_dvd r) with ⟨k, hk⟩
    omega
  have hne4 : r.minFac ≠ 4 := by
    intro h
    exact (by norm_num : ¬ (4 : ℕ).Prime) (h ▸ hq)
  omega

lemma c4_witness_of_prime_five {n : ℕ} (hn : 26 ≤ n) (hmod5 : n % 5 ≠ 0)
    (h2 : (n / 5) % 2 ≠ 0) (h3 : (n / 5) % 3 ≠ 0) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have h := (c4_quotient_iff_witness n 0).mpr
    ⟨5, by norm_num, by omega, by omega, by omega,
      c4_five_le_minFac (by omega) h2 h3⟩
  rcases h with ⟨m, hmn, hnp, hm1, hgt⟩
  exact ⟨m, hmn, hnp, hm1, by omega⟩

lemma c4_thirteen_le_minFac {r : ℕ} (hr : 1 < r)
    (h2 : r % 2 ≠ 0) (h3 : r % 3 ≠ 0) (h5 : r % 5 ≠ 0)
    (h7 : r % 7 ≠ 0) (h11 : r % 11 ≠ 0) :
    13 ≤ r.minFac := by
  have h11le : 11 ≤ r.minFac := c4_eleven_le_minFac hr h2 h3 h5 h7
  have hq : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hne11 : r.minFac ≠ 11 := by
    intro h
    rcases (h ▸ Nat.minFac_dvd r) with ⟨k, hk⟩
    omega
  have hne12 : r.minFac ≠ 12 := by
    intro h
    exact (by norm_num : ¬ (12 : ℕ).Prime) (h ▸ hq)
  omega

lemma c4_witness_of_prime_thirteen {n : ℕ} (hn : 170 ≤ n) (hmod13 : n % 13 ≠ 0)
    (h2 : (n / 13) % 2 ≠ 0) (h3 : (n / 13) % 3 ≠ 0)
    (h5 : (n / 13) % 5 ≠ 0) (h7 : (n / 13) % 7 ≠ 0) (h11 : (n / 13) % 11 ≠ 0) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have h := (c4_quotient_iff_witness n 0).mpr
    ⟨13, by norm_num, by omega, by omega, by omega,
      c4_thirteen_le_minFac (by omega) h2 h3 h5 h7 h11⟩
  rcases h with ⟨m, hmn, hnp, hm1, hgt⟩
  exact ⟨m, hmn, hnp, hm1, by omega⟩

lemma c4_no_witness_iff_forall_prime_smooth_div (n C : ℕ) :
    (¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) ↔
    (∀ p : ℕ, p.Prime → p * p < n → 0 < n % p → n % p + C < p → (n / p).minFac < p) := by
  rw [c4_quotient_iff_witness]
  constructor
  · intro hno p hp hpp hpos hlt
    by_contra hge
    exact hno ⟨p, hp, hpp, hpos, hlt, by omega⟩
  · rintro hall ⟨p, hp, hpp, hpos, hlt, hge⟩
    have := hall p hp hpp hpos hlt
    omega

lemma c4_no_witness_iff_forall_rough_shifts_prime (n C : ℕ) :
    (¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) ↔
    (∀ k : ℕ, 1 ≤ k → k + 1 < n → k + C < (n - k).minFac → (n - k).Prime) := by
  rw [c4_witness_iff_composite_rough_shift]
  constructor
  · intro hno k hk1 hkn hrough
    by_contra hnp
    exact hno ⟨k, hk1, hkn, hrough, hnp⟩
  · rintro hall ⟨k, hk1, hkn, hrough, hnp⟩
    exact hnp (hall k hk1 hkn hrough)

lemma c4_sSup_witness_set_eq_of_no_witness {n : ℕ} (hn : 6 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} = n := by
  have hle : n ≤ sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} :=
    c4_le_sSup_witness_set hn
  have hnotlt : ¬ n < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} :=
    fun hlt => hno ((c4_lt_sSup_witness_set_iff n).mp hlt)
  omega

lemma c4_no_witness_12 :
    ¬ ∃ m < 12, ¬ m.Prime ∧ 1 < m ∧ 12 < m + m.minFac := by
  rintro ⟨m, hmn, hnp, hm1, hgt⟩
  have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · have h4 : Nat.minFac 4 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h6 : Nat.minFac 6 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h8 : Nat.minFac 8 = 2 := by decide
    omega
  · have h9 : Nat.minFac 9 ≤ 3 := Nat.minFac_le_of_dvd (by omega) ⟨3, by omega⟩
    omega
  · have h10 : Nat.minFac 10 = 2 := by decide
    omega
  · exact hnp (by norm_num)

lemma c4_no_witness_14 :
    ¬ ∃ m < 14, ¬ m.Prime ∧ 1 < m ∧ 14 < m + m.minFac := by
  rintro ⟨m, hmn, hnp, hm1, hgt⟩
  have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · have h4 : Nat.minFac 4 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h6 : Nat.minFac 6 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h8 : Nat.minFac 8 = 2 := by decide
    omega
  · have h9 : Nat.minFac 9 ≤ 3 := Nat.minFac_le_of_dvd (by omega) ⟨3, by omega⟩
    omega
  · have h10 : Nat.minFac 10 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h12 : Nat.minFac 12 = 2 := by decide
    omega
  · exact hnp (by norm_num)

lemma c4_sSup_witness_set_eq_6 :
    sSup {k : ℕ | ∃ m < 6, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} = 6 :=
  c4_sSup_witness_set_eq_of_no_witness (by omega) c4_no_witness_6

lemma c4_sSup_witness_set_eq_8 :
    sSup {k : ℕ | ∃ m < 8, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} = 8 :=
  c4_sSup_witness_set_eq_of_no_witness (by omega) c4_no_witness_8

lemma c4_sSup_witness_set_eq_12 :
    sSup {k : ℕ | ∃ m < 12, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} = 12 :=
  c4_sSup_witness_set_eq_of_no_witness (by omega) c4_no_witness_12

lemma c4_sSup_witness_set_eq_14 :
    sSup {k : ℕ | ∃ m < 14, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} = 14 :=
  c4_sSup_witness_set_eq_of_no_witness (by omega) c4_no_witness_14

lemma c4_no_witness_no_prime_sq_in_window {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hlo : p * p < n) : p * p + p ≤ n := by
  by_contra hlt
  exact hno (c4_witness_of_prime_sq hp hlo (by omega))

lemma c4_no_witness_no_semiprime_in_window {n p q : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (hlo : p * q < n) :
    p * q + p ≤ n := by
  by_contra hlt
  exact hno (c4_witness_of_semiprime hp hq hpq hlo (by omega))

lemma c4_no_witness_no_prime_pow_in_window {n p k : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hk : 2 ≤ k) (hlo : p ^ k < n) :
    p ^ k + p ≤ n := by
  by_contra hlt
  exact hno (c4_witness_of_prime_pow hp hk hlo (by omega))

lemma c4_eventually_lt_sSup_iff_eventually_rough_shift :
    (∀ᶠ n in Filter.atTop,
      n < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac}) ↔
    (∀ᶠ n in Filter.atTop,
      ∃ k : ℕ, 1 ≤ k ∧ k + 1 < n ∧ k < (n - k).minFac ∧ ¬ (n - k).Prime) := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun n => ?_)
  rw [c4_lt_sSup_witness_set_iff]
  simpa using c4_witness_iff_composite_rough_shift n 0

lemma c4_lt_sSup_witness_set_add_iff (n C : ℕ) :
    n + C < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ↔
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac := by
  set S := {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac}
  constructor
  · intro hlt
    by_contra hno
    have hle : ∀ k ∈ S, k ≤ n + C := by
      rintro k ⟨m, hmn, hnp, hm1, rfl⟩
      by_contra hgt
      exact hno ⟨m, hmn, hnp, hm1, by omega⟩
    by_cases hne : S.Nonempty
    · have hsup : sSup S ≤ n + C := csSup_le hne hle
      omega
    · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, csSup_empty] at hlt
      exact not_lt_bot hlt
  · rintro ⟨m, hmn, hnp, hm1, hgt⟩
    have hmem : m + m.minFac ∈ S := ⟨m, hmn, hnp, hm1, rfl⟩
    exact lt_of_lt_of_le hgt (le_csSup (c4_bddAbove_witness_set n) hmem)

lemma c4_sSup_witness_set_mem {n : ℕ} (hn : 5 ≤ n) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧
      sSup {k : ℕ | ∃ m' < n, ¬ m'.Prime ∧ 1 < m' ∧ k = m' + m'.minFac} = m + m.minFac := by
  set S := {k : ℕ | ∃ m' < n, ¬ m'.Prime ∧ 1 < m' ∧ k = m' + m'.minFac}
  have hne : S.Nonempty := ⟨4 + Nat.minFac 4, 4, by omega, by norm_num, by omega, rfl⟩
  have h6 : 4 + Nat.minFac 4 ≤ sSup S :=
    le_csSup (c4_bddAbove_witness_set n) ⟨4, by omega, by norm_num, by omega, rfl⟩
  by_contra hall
  have hle : ∀ k ∈ S, k ≤ sSup S - 1 := by
    intro k hk
    have hkle : k ≤ sSup S := le_csSup (c4_bddAbove_witness_set n) hk
    have hkne : k ≠ sSup S := by
      intro heq
      rcases hk with ⟨m, hmn, hnp, hm1, rfl⟩
      exact hall ⟨m, hmn, hnp, hm1, heq.symm⟩
    omega
  have hsup : sSup S ≤ sSup S - 1 := csSup_le hne hle
  omega

lemma c4_sSup_witness_set_sub_sq_lt {n : ℕ} (hn : 5 ≤ n) :
    (sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} - n) *
      (sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} - n) < n := by
  rcases c4_sSup_witness_set_mem hn with ⟨m, hmn, hnp, hm1, heq⟩
  rw [heq]
  exact c4_excess_sq_lt n m hmn hm1 hnp

lemma c4_witness_of_mul_rough {n C p r : ℕ}
    (hp : p.Prime) (hr : 1 < r) (hle : p ≤ r.minFac)
    (hlo : p * r < n) (hhi : n + C < p * r + p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac := by
  have hp2 : 2 ≤ p := hp.two_le
  have hr2 : 2 ≤ r := by omega
  have hmin : (p * r).minFac = p := c4_minFac_mul_eq_left hp hr hle
  refine ⟨p * r, hlo, c4_not_prime_mul hp2 hr2, by nlinarith, ?_⟩
  rw [hmin]
  exact hhi

lemma c4_tendsto_sSup_sub_iff_quotient :
    Filter.Tendsto
      (fun n => sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} - n)
      Filter.atTop Filter.atTop ↔
    (∀ C : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ p * p < n ∧ 0 < n % p ∧ n % p + C < p ∧ p ≤ (n / p).minFac) := by
  rw [Filter.tendsto_atTop_atTop]
  constructor
  · intro ht C
    rcases ht (C + 1) with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hge : C + 1 ≤ sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} - n := hN n hn
    have hlt : n + C < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by omega
    exact (c4_quotient_iff_witness n C).mp ((c4_lt_sSup_witness_set_add_iff n C).mp hlt)
  · intro hall b
    rcases Filter.eventually_atTop.mp (hall b) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hlt : n + b < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} :=
      (c4_lt_sSup_witness_set_add_iff n b).mpr ((c4_quotient_iff_witness n b).mpr (hN n hn))
    omega

lemma c4_witness_of_semiprime_add {n C p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hlo : p * q < n) (hhi : n + C < p * q + p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hmin : (p * q).minFac = p :=
    c4_minFac_mul_eq_left hp (by omega) (by rw [hq.minFac_eq]; exact hpq)
  refine ⟨p * q, hlo, c4_not_prime_mul hp2 hq2, by nlinarith, ?_⟩
  rw [hmin]
  exact hhi

lemma c4_witness_of_prime_sq_add {n C p : ℕ}
    (hp : p.Prime) (hlo : p * p < n) (hhi : n + C < p * p + p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac :=
  c4_witness_of_semiprime_add hp hp (le_refl p) hlo hhi

lemma c4_no_witness_forces_div_composite {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hpp : p * p < n) (hpos : 0 < n % p) :
    1 < n / p ∧ ¬ (n / p).Prime := by
  have hp2 : 2 ≤ p := hp.two_le
  have hple : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (le_of_lt hpp)
  exact ⟨by omega, c4_no_witness_forces_div_not_prime hno hp hpp hpos⟩

lemma c4_tendsto_sSup_sub_iff_rough_shift :
    Filter.Tendsto
      (fun n => sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} - n)
      Filter.atTop Filter.atTop ↔
    (∀ C : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ k : ℕ, 1 ≤ k ∧ k + 1 < n ∧ k + C < (n - k).minFac ∧ ¬ (n - k).Prime) := by
  rw [Filter.tendsto_atTop_atTop]
  constructor
  · intro ht C
    rcases ht (C + 1) with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hge : C + 1 ≤ sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} - n := hN n hn
    have hlt : n + C < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by omega
    exact (c4_witness_iff_composite_rough_shift n C).mp ((c4_lt_sSup_witness_set_add_iff n C).mp hlt)
  · intro hall b
    rcases Filter.eventually_atTop.mp (hall b) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hlt : n + b < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} :=
      (c4_lt_sSup_witness_set_add_iff n b).mpr ((c4_witness_iff_composite_rough_shift n b).mpr (hN n hn))
    omega

lemma c4_no_witness_18 :
    ¬ ∃ m < 18, ¬ m.Prime ∧ 1 < m ∧ 18 < m + m.minFac := by
  rintro ⟨m, hmn, hnp, hm1, hgt⟩
  have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
      m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · have h4 : Nat.minFac 4 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h6 : Nat.minFac 6 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h8 : Nat.minFac 8 = 2 := by decide
    omega
  · have h9 : Nat.minFac 9 ≤ 3 := Nat.minFac_le_of_dvd (by omega) ⟨3, by omega⟩
    omega
  · have h10 : Nat.minFac 10 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h12 : Nat.minFac 12 = 2 := by decide
    omega
  · exact hnp (by norm_num)
  · have h14 : Nat.minFac 14 = 2 := by decide
    omega
  · have h15 : Nat.minFac 15 ≤ 3 := Nat.minFac_le_of_dvd (by omega) ⟨5, by omega⟩
    omega
  · have h16 : Nat.minFac 16 = 2 := by decide
    omega
  · exact hnp (by norm_num)

lemma c4_no_witness_20 :
    ¬ ∃ m < 20, ¬ m.Prime ∧ 1 < m ∧ 20 < m + m.minFac := by
  rintro ⟨m, hmn, hnp, hm1, hgt⟩
  by_cases hm18 : m < 18
  · exact c4_no_witness_18 ⟨m, hm18, hnp, hm1, by omega⟩
  · have hcases : m = 18 ∨ m = 19 := by omega
    rcases hcases with rfl | rfl
    · have h18 : Nat.minFac 18 = 2 := by decide
      omega
    · exact hnp (by norm_num)

lemma c4_sSup_witness_set_eq_18 :
    sSup {k : ℕ | ∃ m < 18, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} = 18 :=
  c4_sSup_witness_set_eq_of_no_witness (by omega) c4_no_witness_18

lemma c4_sSup_witness_set_eq_20 :
    sSup {k : ℕ | ∃ m < 20, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} = 20 :=
  c4_sSup_witness_set_eq_of_no_witness (by omega) c4_no_witness_20

lemma c2_witness_count_add_primes_eq_rough (n H C : ℕ) (hH : 2 * H + C < n) :
    ((Finset.Icc 1 H).filter (fun k => ¬ (n - k).Prime ∧ 1 < n - k ∧ k + C < (n - k).minFac)).card
    + ((Finset.Icc 1 H).filter (fun k => (n - k).Prime)).card
    = ((Finset.Icc 1 H).filter (fun k => k + C < (n - k).minFac)).card := by
  have hdisj : Disjoint
      ((Finset.Icc 1 H).filter (fun k => ¬ (n - k).Prime ∧ 1 < n - k ∧ k + C < (n - k).minFac))
      ((Finset.Icc 1 H).filter (fun k => (n - k).Prime)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_filter] at hk1 hk2
    exact hk1.2.1 hk2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro (⟨hk, _, _, hlt⟩ | ⟨hk, hp⟩)
    · exact ⟨hk, hlt⟩
    · refine ⟨hk, ?_⟩
      rw [hp.minFac_eq]
      omega
  · rintro ⟨hk, hlt⟩
    by_cases hp : (n - k).Prime
    · exact Or.inr ⟨hk, hp⟩
    · exact Or.inl ⟨hk, hp, by omega, hlt⟩

lemma c2_toy_primorial_evasion {n z k : ℕ}
    (hP : ∀ p, p.Prime → p ≤ z → p ∣ n)
    (hk2 : 2 ≤ k) (hkz : k ≤ z) (hkn : k < n) :
    (n - k) + (n - k).minFac ≤ n := by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hpk : k.minFac ∣ k := Nat.minFac_dvd k
  have hplek : k.minFac ≤ k := Nat.minFac_le (by omega)
  have hpn : k.minFac ∣ n := hP k.minFac hp (le_trans hplek hkz)
  have hp_sub : k.minFac ∣ n - k := Nat.dvd_sub hpn hpk
  have hle : (n - k).minFac ≤ k.minFac := Nat.minFac_le_of_dvd hp.two_le hp_sub
  omega

lemma c2_dvd_div_iff_dvd_mod_of_dvd {n p ℓ : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hℓp : ℓ < p) (hℓn : ℓ ∣ n) :
    ℓ ∣ (n / p) ↔ ℓ ∣ (n % p) := by
  have hℓ_sum : ℓ ∣ p * (n / p) + n % p := by
    rw [Nat.div_add_mod]
    exact hℓn
  have hndvd : ¬ ℓ ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2
    · exact hℓ.ne_one h1
    · omega
  have hmul : ℓ ∣ p * (n / p) ↔ ℓ ∣ n / p := by
    rw [hℓ.dvd_mul]
    exact or_iff_right hndvd
  constructor
  · intro hd
    exact (Nat.dvd_add_right (hmul.mpr hd)).mp hℓ_sum
  · intro hd
    exact hmul.mp ((Nat.dvd_add_left hd).mp hℓ_sum)

lemma c2_no_witness_rough_card_eq_prime_card {n H C : ℕ}
    (hH : 2 * H + C < n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    ((Finset.Icc 1 H).filter (fun k => k + C < (n - k).minFac)).card
    = ((Finset.Icc 1 H).filter (fun k => (n - k).Prime)).card := by
  have heq := c2_witness_count_add_primes_eq_rough n H C hH
  have hempty :
      ((Finset.Icc 1 H).filter (fun k => ¬ (n - k).Prime ∧ 1 < n - k ∧ k + C < (n - k).minFac)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rintro ⟨hnp, hgt, hlt⟩
    exact hno ⟨n - k, by omega, hnp, hgt, by omega⟩
  rw [hempty, zero_add] at heq
  exact heq.symm

lemma c2_exists_witness_of_prime_card_lt_rough {n H C : ℕ}
    (hH : 2 * H + C < n)
    (hlt : ((Finset.Icc 1 H).filter (fun k => (n - k).Prime)).card
      < ((Finset.Icc 1 H).filter (fun k => k + C < (n - k).minFac)).card) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac := by
  by_contra hno
  have heq := c2_no_witness_rough_card_eq_prime_card hH hno
  omega

lemma c2_prime_card_le_rough_card (n H C : ℕ) (hH : 2 * H + C < n) :
    ((Finset.Icc 1 H).filter (fun k => (n - k).Prime)).card
    ≤ ((Finset.Icc 1 H).filter (fun k => k + C < (n - k).minFac)).card := by
  have heq := c2_witness_count_add_primes_eq_rough n H C hH
  omega

lemma c2_primorial_rough_card_le_one {n z H : ℕ}
    (hP : ∀ p, p.Prime → p ≤ z → p ∣ n)
    (hHz : H ≤ z) (hHn : H < n) :
    ((Finset.Icc 1 H).filter (fun k => k < (n - k).minFac)).card ≤ 1 := by
  have hsub : (Finset.Icc 1 H).filter (fun k => k < (n - k).minFac) ⊆ {1} := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_singleton]
    by_contra hk1
    have hev := c2_toy_primorial_evasion (k := k) hP (by omega) (by omega) (by omega)
    omega
  exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_singleton])

lemma c2_no_witness_div_minFac_lt {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hpp : p * p < n) (hpos : 0 < n % p) :
    (n / p).minFac < p := by
  by_contra hnot
  have hle : p ≤ (n / p).minFac := le_of_not_gt hnot
  have hdiv_ge : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (le_of_lt hpp)
  have hr1 : 1 < n / p := lt_of_lt_of_le hp.one_lt hdiv_ge
  have hdm := Nat.div_add_mod n p
  have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
  rcases c4_witness_of_mul_rough (n := n) (C := 0) hp hr1 hle (by omega) (by omega) with
    ⟨m, hm, hnp, hm1, hlt⟩
  exact hno ⟨m, hm, hnp, hm1, by omega⟩

lemma c2_no_witness_mod_has_small_prime_dvd_of_primorial {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (hpp : p * p < n) (hpos : 0 < n % p) :
    ∃ ℓ, ℓ.Prime ∧ ℓ < p ∧ ℓ ∣ (n % p) := by
  have hdiv_ge : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (le_of_lt hpp)
  have hlt : (n / p).minFac < p := c2_no_witness_div_minFac_lt hno hp hpp hpos
  have hq : (n / p).minFac.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
  have hq_dvd : (n / p).minFac ∣ n / p := Nat.minFac_dvd (n / p)
  have hq_mod : (n / p).minFac ∣ n % p :=
    (c2_dvd_div_iff_dvd_mod_of_dvd hp hq hlt (hP _ hq hlt)).mp hq_dvd
  exact ⟨(n / p).minFac, hq, hlt, hq_mod⟩

lemma c2_no_witness_mod_ne_one_of_primorial {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (hpp : p * p < n) :
    n % p ≠ 1 := by
  intro hmod
  rcases c2_no_witness_mod_has_small_prime_dvd_of_primorial hno hp hP hpp (by omega) with
    ⟨ℓ, hℓ, _, hℓmod⟩
  rw [hmod] at hℓmod
  exact hℓ.ne_one (Nat.dvd_one.mp hℓmod)

lemma c2_two_mul_sqrt_lt {n : ℕ} (hn : 5 ≤ n) : 2 * n.sqrt < n := by
  have hsq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  by_cases h3 : 3 ≤ n.sqrt
  · have hmul : 3 * n.sqrt ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right n.sqrt h3
    omega
  · omega

lemma c2_exists_witness_iff_prime_card_lt_rough_sqrt {n : ℕ} (hn : 5 ≤ n) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    ((Finset.Icc 1 n.sqrt).filter (fun k => (n - k).Prime)).card
    < ((Finset.Icc 1 n.sqrt).filter (fun k => k < (n - k).minFac)).card := by
  have hH : 2 * n.sqrt + 0 < n := by
    have := c2_two_mul_sqrt_lt hn
    omega
  constructor
  · rintro ⟨m, hm, hnp, hm1, hlt⟩
    have hsq : m.minFac * m.minFac ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hk_le : n - m ≤ n.sqrt := by
      rw [Nat.le_sqrt]
      have hklt : n - m < m.minFac := by omega
      have hmul : (n - m) * (n - m) ≤ m.minFac * m.minFac :=
        Nat.mul_le_mul (le_of_lt hklt) (le_of_lt hklt)
      omega
    have hmem : n - m ∈ (Finset.Icc 1 n.sqrt).filter
        (fun k => ¬ (n - k).Prime ∧ 1 < n - k ∧ k < (n - k).minFac) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hsub : n - (n - m) = m := Nat.sub_sub_self (le_of_lt hm)
      rw [hsub]
      exact ⟨⟨by omega, hk_le⟩, hnp, hm1, by omega⟩
    have hpos : 0 < ((Finset.Icc 1 n.sqrt).filter
        (fun k => ¬ (n - k).Prime ∧ 1 < n - k ∧ k < (n - k).minFac)).card :=
      Finset.card_pos.mpr ⟨n - m, hmem⟩
    have heq := c2_witness_count_add_primes_eq_rough n n.sqrt 0 hH
    simp only [add_zero] at heq
    omega
  · intro hlt
    have hlt0 : ((Finset.Icc 1 n.sqrt).filter (fun k => (n - k).Prime)).card
        < ((Finset.Icc 1 n.sqrt).filter (fun k => k + 0 < (n - k).minFac)).card := by
      simpa only [add_zero] using hlt
    rcases c2_exists_witness_of_prime_card_lt_rough hH hlt0 with ⟨m, hm, hnp, hm1, hgt⟩
    exact ⟨m, hm, hnp, hm1, by omega⟩

lemma c2_lt_sSup_iff_prime_card_lt_rough_sqrt {n : ℕ} (hn : 5 ≤ n) :
    n < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ↔
    ((Finset.Icc 1 n.sqrt).filter (fun k => (n - k).Prime)).card
    < ((Finset.Icc 1 n.sqrt).filter (fun k => k < (n - k).minFac)).card := by
  have h1 := c4_lt_sSup_witness_set_add_iff n 0
  simp only [add_zero] at h1
  exact h1.trans (c2_exists_witness_iff_prime_card_lt_rough_sqrt hn)

lemma c2_exists_witness_add_iff_prime_card_lt_rough_sqrt {n C : ℕ} (hn : 5 ≤ n) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) ↔
    ((Finset.Icc 1 (n.sqrt - C)).filter (fun k => (n - k).Prime)).card
    < ((Finset.Icc 1 (n.sqrt - C)).filter (fun k => k + C < (n - k).minFac)).card := by
  by_cases hC : C ≤ n.sqrt
  · have hH : 2 * (n.sqrt - C) + C < n := by
      have := c2_two_mul_sqrt_lt hn
      omega
    constructor
    · rintro ⟨m, hm, hnp, hm1, hlt⟩
      have hsq : m.minFac * m.minFac ≤ m := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hk_le : n - m ≤ n.sqrt - C := by
        have hkc_le : n - m + C ≤ n.sqrt := by
          rw [Nat.le_sqrt]
          have hklt : n - m + C < m.minFac := by omega
          have hmul : (n - m + C) * (n - m + C) ≤ m.minFac * m.minFac :=
            Nat.mul_le_mul (le_of_lt hklt) (le_of_lt hklt)
          omega
        omega
      have hmem : n - m ∈ (Finset.Icc 1 (n.sqrt - C)).filter
          (fun k => ¬ (n - k).Prime ∧ 1 < n - k ∧ k + C < (n - k).minFac) := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hsub : n - (n - m) = m := Nat.sub_sub_self (le_of_lt hm)
        rw [hsub]
        exact ⟨⟨by omega, hk_le⟩, hnp, hm1, by omega⟩
      have hpos : 0 < ((Finset.Icc 1 (n.sqrt - C)).filter
          (fun k => ¬ (n - k).Prime ∧ 1 < n - k ∧ k + C < (n - k).minFac)).card :=
        Finset.card_pos.mpr ⟨n - m, hmem⟩
      have heq := c2_witness_count_add_primes_eq_rough n (n.sqrt - C) C hH
      omega
    · intro hlt
      exact c2_exists_witness_of_prime_card_lt_rough hH hlt
  · have hsub0 : n.sqrt - C = 0 := by omega
    rw [hsub0]
    have hempty : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.filter_empty, Finset.filter_empty, Finset.card_empty]
    constructor
    · rintro ⟨m, hm, hnp, hm1, hlt⟩
      have hsq : m.minFac * m.minFac ≤ m := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hC_le : C ≤ n.sqrt := by
        rw [Nat.le_sqrt]
        have hClt : C < m.minFac := by omega
        have hmul : C * C ≤ m.minFac * m.minFac :=
          Nat.mul_le_mul (le_of_lt hClt) (le_of_lt hClt)
        omega
      exact absurd hC_le hC
    · intro h
      omega

lemma c2_lt_sSup_add_iff_prime_card_lt_rough_sqrt {n C : ℕ} (hn : 5 ≤ n) :
    n + C < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ↔
    ((Finset.Icc 1 (n.sqrt - C)).filter (fun k => (n - k).Prime)).card
    < ((Finset.Icc 1 (n.sqrt - C)).filter (fun k => k + C < (n - k).minFac)).card :=
  (c4_lt_sSup_witness_set_add_iff n C).trans (c2_exists_witness_add_iff_prime_card_lt_rough_sqrt hn)

lemma c2_no_witness_sub_one_prime {n : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hn : 3 ≤ n) :
    (n - 1).Prime := by
  by_contra hnp
  have hp : (n - 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ (n - 1).minFac := hp.two_le
  exact hno ⟨n - 1, by omega, hnp, by omega, by omega⟩

lemma c2_not_dvd_sub_of_dvd_xor {n k q : ℕ} (hkn : k ≤ n) (hxor : ¬ (q ∣ n ↔ q ∣ k)) :
    ¬ q ∣ (n - k) := by
  intro hd
  apply hxor
  constructor
  · intro hn
    have hsub := Nat.dvd_sub hn hd
    rwa [Nat.sub_sub_self hkn] at hsub
  · intro hk
    have hadd := dvd_add hd hk
    rwa [Nat.sub_add_cancel hkn] at hadd

lemma c2_no_witness_sub_prime_of_dvd_xor {n k : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hxor : ∀ q, q.Prime → q ≤ k → ¬ (q ∣ n ↔ q ∣ k)) :
    (n - k).Prime := by
  by_contra hnp
  have hq : (n - k).minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : (n - k).minFac ∣ n - k := Nat.minFac_dvd (n - k)
  have hk_lt : k < (n - k).minFac := by
    by_contra hnot
    exact c2_not_dvd_sub_of_dvd_xor (by omega) (hxor _ hq (le_of_not_gt hnot)) hq_dvd
  exact hno ⟨n - k, by omega, hnp, by omega, by omega⟩

lemma c2_no_witness_sub_smallest_nondiv_prime_prime {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hndvd : ¬ p ∣ n)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (hpn : p + 1 < n) :
    (n - p).Prime := by
  apply c2_no_witness_sub_prime_of_dvd_xor hno hp.one_lt.le hpn
  intro q hq hqle hiff
  rcases lt_or_eq_of_le hqle with hlt | heq
  · have hqn : q ∣ n := hP q hq hlt
    have hqp : q ∣ p := hiff.mp hqn
    rcases (Nat.dvd_prime hp).mp hqp with h1 | h2
    · exact hq.ne_one h1
    · omega
  · rw [heq] at hiff
    exact hndvd (hiff.mpr (dvd_refl p))

lemma c2_no_witness_sub_prime_pow_prime {n p a : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hndvd : ¬ p ∣ n) (ha : 1 ≤ a) (hpan : p ^ a + 1 < n)
    (hP : ∀ ℓ, ℓ.Prime → ℓ ≤ p ^ a → ℓ ≠ p → ℓ ∣ n) :
    (n - p ^ a).Prime := by
  have hpa1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
  apply c2_no_witness_sub_prime_of_dvd_xor hno hpa1 hpan
  intro q hq hqle hiff
  by_cases hqp : q = p
  · subst hqp
    exact hndvd (hiff.mpr (dvd_pow_self q (by omega)))
  · have hqn : q ∣ n := hP q hq hqle hqp
    have hqpa : q ∣ p ^ a := hiff.mp hqn
    have hqp_dvd : q ∣ p := hq.dvd_of_dvd_pow hqpa
    rcases (Nat.dvd_prime hp).mp hqp_dvd with h1 | h2
    · exact hq.ne_one h1
    · exact hqp h2

lemma c2_coprime_of_lt_minFac_sub {n k : ℕ} (hk1 : 1 ≤ k) (_hkn : k < n)
    (hlt : k < (n - k).minFac) :
    Nat.Coprime n k := by
  by_contra hnc
  have hg1 : 1 < Nat.gcd n k := by
    have hne1 : Nat.gcd n k ≠ 1 := hnc
    have hpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n (by omega)
    omega
  have hq : (Nat.gcd n k).minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_g : (Nat.gcd n k).minFac ∣ Nat.gcd n k := Nat.minFac_dvd (Nat.gcd n k)
  have hq_n : (Nat.gcd n k).minFac ∣ n := dvd_trans hq_dvd_g (Nat.gcd_dvd_left n k)
  have hq_k : (Nat.gcd n k).minFac ∣ k := dvd_trans hq_dvd_g (Nat.gcd_dvd_right n k)
  have hq_le_k : (Nat.gcd n k).minFac ≤ k := Nat.le_of_dvd (by omega) hq_k
  have hq_sub : (Nat.gcd n k).minFac ∣ n - k := Nat.dvd_sub hq_n hq_k
  have hle : (n - k).minFac ≤ (Nat.gcd n k).minFac := Nat.minFac_le_of_dvd hq.two_le hq_sub
  omega

lemma c2_rough_card_le_coprime_card {n H C : ℕ} (hHn : H < n) :
    ((Finset.Icc 1 H).filter (fun k => k + C < (n - k).minFac)).card
    ≤ ((Finset.Icc 1 H).filter (fun k => Nat.Coprime n k)).card := by
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
  exact ⟨hk.1, c2_coprime_of_lt_minFac_sub hk.1.1 (by omega) (by omega)⟩

lemma c2_rough_card_mono_H {n H₁ H₂ C : ℕ} (hH : H₁ ≤ H₂) :
    ((Finset.Icc 1 H₁).filter (fun k => k + C < (n - k).minFac)).card
    ≤ ((Finset.Icc 1 H₂).filter (fun k => k + C < (n - k).minFac)).card := by
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
  exact ⟨⟨hk.1.1, le_trans hk.1.2 hH⟩, hk.2⟩

lemma c2_rough_card_anti_C {n H C₁ C₂ : ℕ} (hC : C₁ ≤ C₂) :
    ((Finset.Icc 1 H).filter (fun k => k + C₂ < (n - k).minFac)).card
    ≤ ((Finset.Icc 1 H).filter (fun k => k + C₁ < (n - k).minFac)).card := by
  apply Finset.card_le_card
  intro k hk
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, by omega⟩

lemma c2_prime_card_Icc_eq_Ico {n H : ℕ} (hH : H ≤ n) :
    ((Finset.Icc 1 H).filter (fun k => (n - k).Prime)).card
    = ((Finset.Ico (n - H) n).filter Nat.Prime).card := by
  refine Finset.card_bij (fun k _ => n - k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hk.2⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    refine ⟨n - m, ?_, Nat.sub_sub_self (le_of_lt hm.1.2)⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hsub : n - (n - m) = m := Nat.sub_sub_self (le_of_lt hm.1.2)
    rw [hsub]
    exact ⟨⟨by omega, by omega⟩, hm.2⟩

lemma c2_rough_card_Icc_eq_Ico {n H C : ℕ} (hH : H ≤ n) :
    ((Finset.Icc 1 H).filter (fun k => k + C < (n - k).minFac)).card
    = ((Finset.Ico (n - H) n).filter (fun m => n + C < m + m.minFac)).card := by
  refine Finset.card_bij (fun k _ => n - k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    refine ⟨n - m, ?_, Nat.sub_sub_self (le_of_lt hm.1.2)⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hsub : n - (n - m) = m := Nat.sub_sub_self (le_of_lt hm.1.2)
    rw [hsub]
    exact ⟨⟨by omega, by omega⟩, by omega⟩

lemma c2_no_witness_Ico_rough_eq_prime {n H C : ℕ}
    (hH : 2 * H + C < n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    ((Finset.Ico (n - H) n).filter (fun m => n + C < m + m.minFac)).card
    = ((Finset.Ico (n - H) n).filter Nat.Prime).card := by
  rw [← c2_rough_card_Icc_eq_Ico (by omega), ← c2_prime_card_Icc_eq_Ico (by omega)]
  exact c2_no_witness_rough_card_eq_prime_card hH hno

lemma c2_lt_sSup_iff_Ico_prime_lt_rough_sqrt {n : ℕ} (hn : 5 ≤ n) :
    n < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ↔
    ((Finset.Ico (n - n.sqrt) n).filter Nat.Prime).card
    < ((Finset.Ico (n - n.sqrt) n).filter (fun m => n < m + m.minFac)).card := by
  have hle : n.sqrt ≤ n := by
    have := c2_two_mul_sqrt_lt hn
    omega
  have h1 := c2_lt_sSup_iff_prime_card_lt_rough_sqrt hn
  have h2 := c2_prime_card_Icc_eq_Ico (n := n) (H := n.sqrt) hle
  have h3 := c2_rough_card_Icc_eq_Ico (n := n) (H := n.sqrt) (C := 0) hle
  simp only [add_zero] at h3
  rw [h2, h3] at h1
  exact h1

lemma c2_lt_sSup_add_iff_Ico_prime_lt_rough_sqrt {n C : ℕ} (hn : 5 ≤ n) :
    n + C < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ↔
    ((Finset.Ico (n - (n.sqrt - C)) n).filter Nat.Prime).card
    < ((Finset.Ico (n - (n.sqrt - C)) n).filter (fun m => n + C < m + m.minFac)).card := by
  have hle : n.sqrt - C ≤ n := by
    have := c2_two_mul_sqrt_lt hn
    omega
  have h1 := c2_lt_sSup_add_iff_prime_card_lt_rough_sqrt (C := C) hn
  have h2 := c2_prime_card_Icc_eq_Ico (n := n) (H := n.sqrt - C) hle
  have h3 := c2_rough_card_Icc_eq_Ico (n := n) (H := n.sqrt - C) (C := C) hle
  rw [h2, h3] at h1
  exact h1

lemma c2_no_witness_prime_of_lt_add_minFac {n m C : ℕ}
    (hno : ¬ ∃ m' < n, ¬ m'.Prime ∧ 1 < m' ∧ n + C < m' + m'.minFac)
    (hm1 : 1 < m) (hmn : m < n) (hlt : n + C < m + m.minFac) :
    m.Prime := by
  by_contra hnp
  exact hno ⟨m, hmn, hnp, hm1, hlt⟩

lemma c2_no_witness_mem_rough_iff_prime {n H C k : ℕ}
    (hH : 2 * H + C < n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hk1 : 1 ≤ k) (hkH : k ≤ H) :
    k + C < (n - k).minFac ↔ (n - k).Prime := by
  constructor
  · intro hlt
    exact c2_no_witness_prime_of_lt_add_minFac hno (by omega) (by omega) (by omega)
  · intro hp
    rw [hp.minFac_eq]
    omega

lemma c2_no_witness_filter_rough_eq_filter_prime {n H C : ℕ}
    (hH : 2 * H + C < n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    (Finset.Icc 1 H).filter (fun k => k + C < (n - k).minFac)
    = (Finset.Icc 1 H).filter (fun k => (n - k).Prime) := by
  apply Finset.filter_congr
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  exact c2_no_witness_mem_rough_iff_prime hH hno hk'.1 hk'.2

lemma c2_no_witness_composite_minFac_le_sub {n m : ℕ}
    (hno : ¬ ∃ m' < n, ¬ m'.Prime ∧ 1 < m' ∧ n < m' + m'.minFac)
    (hmn : m < n) (hm1 : 1 < m) (hnp : ¬ m.Prime) :
    m.minFac ≤ n - m := by
  by_contra hlt
  exact hno ⟨m, hmn, hnp, hm1, by omega⟩

lemma c2_primorial_sub_not_prime {n z k : ℕ}
    (hP : ∀ p, p.Prime → p ≤ z → p ∣ n)
    (hk2 : 2 ≤ k) (hkz : k ≤ z) (h2k : 2 * k < n) :
    ¬ (n - k).Prime := by
  intro hp_sub
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hpk : k.minFac ∣ k := Nat.minFac_dvd k
  have hplek : k.minFac ≤ k := Nat.minFac_le (by omega)
  have hpn : k.minFac ∣ n := hP k.minFac hp (le_trans hplek hkz)
  have hdvd : k.minFac ∣ n - k := Nat.dvd_sub hpn hpk
  rcases (Nat.dvd_prime hp_sub).mp hdvd with h1 | h2
  · exact hp.ne_one h1
  · omega

lemma c2_no_witness_consecutive_primes_gap {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hndvd : ¬ p ∣ n)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (h2p : 2 * p ≤ n) :
    (n - p).Prime ∧ (n - 1).Prime ∧ ∀ m, n - p < m → m < n - 1 → ¬ m.Prime := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨c2_no_witness_sub_smallest_nondiv_prime_prime hno hp hndvd hP (by omega),
    c2_no_witness_sub_one_prime hno (by omega), ?_⟩
  intro m hlo hhi
  have hsub : n - (n - m) = m := Nat.sub_sub_self (by omega)
  rw [← hsub]
  apply c2_primorial_sub_not_prime (z := p - 1)
  · intro ℓ hℓ hℓle
    exact hP ℓ hℓ (by omega)
  · omega
  · omega
  · omega

lemma c2_no_witness_Ico_prime_filter_eq_pair {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hndvd : ¬ p ∣ n)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (h2p : 2 * p ≤ n) :
    (Finset.Ico (n - p) n).filter Nat.Prime = {n - p, n - 1} := by
  rcases c2_no_witness_consecutive_primes_gap hno hp hndvd hP h2p with ⟨hp1, hp2, hmid⟩
  have hp2_le : 2 ≤ p := hp.two_le
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hm⟩
    by_cases h1 : m = n - p
    · exact Or.inl h1
    · by_cases h2 : m = n - 1
      · exact Or.inr h2
      · exact absurd hm (hmid m (by omega) (by omega))
  · rintro (rfl | rfl)
    · exact ⟨⟨by omega, by omega⟩, hp1⟩
    · exact ⟨⟨by omega, by omega⟩, hp2⟩

lemma c2_no_witness_Ico_prime_card_eq_two {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hndvd : ¬ p ∣ n)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (h2p : 2 * p ≤ n) :
    ((Finset.Ico (n - p) n).filter Nat.Prime).card = 2 := by
  rw [c2_no_witness_Ico_prime_filter_eq_pair hno hp hndvd hP h2p, Finset.card_pair]
  have hp2_le : 2 ≤ p := hp.two_le
  omega

lemma c2_no_witness_composite_minFac_le_of_mem_Ico {n H m : ℕ}
    (hno : ¬ ∃ m' < n, ¬ m'.Prime ∧ 1 < m' ∧ n < m' + m'.minFac)
    (hlo : n - H ≤ m) (hhi : m < n) (hm1 : 1 < m) (hnp : ¬ m.Prime) :
    m.minFac ≤ H := by
  have hle := c2_no_witness_composite_minFac_le_sub hno hhi hm1 hnp
  omega

lemma c2_prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hdiv : ∀ p ∈ S, p ∣ n) :
    (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have ha_dvd : a ∣ n := hdiv a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p) ∣ n :=
      ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
         (fun p hp => hdiv p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime : p.Prime := hS p (Finset.mem_insert_of_mem hp)
      exact (Nat.coprime_primes ha_prime hp_prime).mpr (fun heq => ha (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

lemma c2_primorial_dvd_of_forall_prime_dvd {n z : ℕ}
    (hP : ∀ p, p.Prime → p ≤ z → p ∣ n) :
    (∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, p) ∣ n := by
  apply c2_prod_primes_dvd_of_forall_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact hP p hp.2 hp.1.2

lemma c2_primorial_le_of_forall_prime_dvd {n z : ℕ} (hn : 0 < n)
    (hP : ∀ p, p.Prime → p ≤ z → p ∣ n) :
    (∏ p ∈ (Finset.Icc 1 z).filter Nat.Prime, p) ≤ n :=
  Nat.le_of_dvd hn (c2_primorial_dvd_of_forall_prime_dvd hP)

lemma c2_no_witness_two_dvd {n : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hn : 4 ≤ n) :
    2 ∣ n := by
  have hp : (n - 1).Prime := c2_no_witness_sub_one_prime hno (by omega)
  rcases hp.eq_two_or_odd with h2 | hodd
  · omega
  · exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

lemma c2_exists_smallest_nondiv_prime {n : ℕ} (hn : 0 < n) :
    ∃ p, p.Prime ∧ ¬ p ∣ n ∧ ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n := by
  classical
  have hex : ∃ p, p.Prime ∧ ¬ p ∣ n := by
    rcases Nat.exists_infinite_primes (n + 1) with ⟨q, hqge, hqp⟩
    refine ⟨q, hqp, ?_⟩
    intro hdvd
    have hle := Nat.le_of_dvd hn hdvd
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro ℓ hℓ hlt
  by_contra hndvd
  exact Nat.find_min hex hlt ⟨hℓ, hndvd⟩

lemma c2_Ico_card_eq_primes_add_small_minFac_add_witnesses (n H C : ℕ) (hH : 2 * H + C < n) :
    ((Finset.Ico (n - H) n).filter Nat.Prime).card
    + ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ m + m.minFac ≤ n + C)).card
    + ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ n + C < m + m.minFac)).card
    = H := by
  have hdisj1 : Disjoint
      ((Finset.Ico (n - H) n).filter Nat.Prime)
      ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ m + m.minFac ≤ n + C)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_filter] at hm1 hm2
    exact hm2.2.1 hm1.2
  have hdisj2 : Disjoint
      (((Finset.Ico (n - H) n).filter Nat.Prime)
        ∪ ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ m + m.minFac ≤ n + C)))
      ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ n + C < m + m.minFac)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hm1
    rw [Finset.mem_filter] at hm2
    rcases hm1 with ⟨_, hp⟩ | ⟨_, _, hle⟩
    · exact hm2.2.1 hp
    · omega
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
  have hunion :
      (((Finset.Ico (n - H) n).filter Nat.Prime)
        ∪ ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ m + m.minFac ≤ n + C)))
        ∪ ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ n + C < m + m.minFac))
      = Finset.Ico (n - H) n := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
    · intro hm
      by_cases hp : m.Prime
      · exact Or.inl (Or.inl ⟨hm, hp⟩)
      · by_cases hle : m + m.minFac ≤ n + C
        · exact Or.inl (Or.inr ⟨hm, hp, hle⟩)
        · exact Or.inr ⟨hm, hp, by omega⟩
  rw [hunion, Nat.card_Ico]
  omega

lemma c2_no_witness_Ico_primes_add_small_minFac_eq (n H C : ℕ)
    (hH : 2 * H + C < n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    ((Finset.Ico (n - H) n).filter Nat.Prime).card
    + ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ m + m.minFac ≤ n + C)).card
    = H := by
  have hsum := c2_Ico_card_eq_primes_add_small_minFac_add_witnesses n H C hH
  have hempty :
      ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ n + C < m + m.minFac)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm
    rw [Finset.mem_Ico] at hm
    rintro ⟨hnp, hgt⟩
    exact hno ⟨m, hm.2, hnp, by omega, hgt⟩
  omega

lemma c2_Ico_small_minFac_card_eq_sum_fibers (n H C : ℕ) (hH : 2 * H + C < n) :
    ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ m + m.minFac ≤ n + C)).card
    = ∑ p ∈ (Finset.Icc 1 (H + C)).filter Nat.Prime,
        ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ m.minFac = p ∧ m + p ≤ n + C)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Nat.minFac)
    (t := (Finset.Icc 1 (H + C)).filter Nat.Prime)]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro m _
    constructor
    · rintro ⟨⟨hnp, hle⟩, rfl⟩
      exact ⟨hnp, rfl, hle⟩
    · rintro ⟨hnp, rfl, hle⟩
      exact ⟨⟨hnp, hle⟩, rfl⟩
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

lemma c2_fiber_subset_dvd_Icc (n H p : ℕ) :
    (Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ m.minFac = p ∧ m + p ≤ n)
    ⊆ (Finset.Icc (n - H) (n - p)).filter (fun m => p ∣ m) := by
  intro m hm
  rw [Finset.mem_filter, Finset.mem_Ico] at hm
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hm.1.1, by omega⟩, ?_⟩
  rw [← hm.2.2.1]
  exact Nat.minFac_dvd m

lemma c2_card_Icc_dvd_le {a b p : ℕ} (hp : 0 < p) :
    ((Finset.Icc a b).filter (fun m => p ∣ m)).card ≤ (b - a) / p + 1 := by
  have hle : ((Finset.Icc a b).filter (fun m => p ∣ m)).card
      ≤ (Finset.Icc 0 ((b - a) / p)).card := by
    apply Finset.card_le_card_of_injOn (fun m => (m - a) / p)
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      rcases hm₁.2 with ⟨k₁, rfl⟩
      rcases hm₂.2 with ⟨k₂, rfl⟩
      by_contra hne
      have hkne : k₁ ≠ k₂ := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle1 : p * k₁ - a + p ≤ p * k₂ - a := by
          have : p * k₁ + p ≤ p * k₂ := by
            have hmul := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hlt)
            simpa [Nat.mul_succ] using hmul
          omega
        have hdiv := Nat.div_le_div_right (c := p) hle1
        rw [Nat.add_div_right _ hp] at hdiv
        omega
      · have hle2 : p * k₂ - a + p ≤ p * k₁ - a := by
          have : p * k₂ + p ≤ p * k₁ := by
            have hmul := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hgt)
            simpa [Nat.mul_succ] using hmul
          omega
        have hdiv := Nat.div_le_div_right (c := p) hle2
        rw [Nat.add_div_right _ hp] at hdiv
        omega
  rw [Nat.card_Icc] at hle
  omega

lemma c2_no_witness_H_le_primes_add_sum_div (n H : ℕ) (hH : 2 * H < n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    H ≤ ((Finset.Ico (n - H) n).filter Nat.Prime).card
        + ∑ p ∈ (Finset.Icc 1 H).filter Nat.Prime, H / p := by
  have heq := c2_no_witness_Ico_primes_add_small_minFac_eq n H 0 (by omega)
    (by simpa only [add_zero] using hno)
  have hfib := c2_Ico_small_minFac_card_eq_sum_fibers n H 0 (by omega)
  simp only [add_zero] at heq hfib
  rw [hfib] at heq
  have hsum_le :
      (∑ p ∈ (Finset.Icc 1 H).filter Nat.Prime,
        ((Finset.Ico (n - H) n).filter (fun m => ¬ m.Prime ∧ m.minFac = p ∧ m + p ≤ n)).card)
      ≤ ∑ p ∈ (Finset.Icc 1 H).filter Nat.Prime, H / p := by
    apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 := Finset.card_le_card (c2_fiber_subset_dvd_Icc n H p)
    have h2 := c2_card_Icc_dvd_le (a := n - H) (b := n - p) hp.2.pos
    have hsub : (n - p) - (n - H) = H - p := by omega
    rw [hsub] at h2
    have hdiv : (H - p) / p + 1 = H / p := by
      have hadd : H - p + p = H := Nat.sub_add_cancel hp.1.2
      rw [← Nat.add_div_right (H - p) hp.2.pos, hadd]
    omega
  omega

lemma c2_no_witness_prime_card_ge_sub_sum_div (n H : ℕ) (hH : 2 * H < n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    H - ∑ p ∈ (Finset.Icc 1 H).filter Nat.Prime, H / p
    ≤ ((Finset.Ico (n - H) n).filter Nat.Prime).card := by
  have hle := c2_no_witness_H_le_primes_add_sum_div n H hH hno
  omega

lemma c2_exists_witness_of_primes_add_sum_div_lt (n H : ℕ) (hH : 2 * H < n)
    (hlt : ((Finset.Ico (n - H) n).filter Nat.Prime).card
      + ∑ p ∈ (Finset.Icc 1 H).filter Nat.Prime, H / p < H) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  by_contra hno
  have hle := c2_no_witness_H_le_primes_add_sum_div n H hH hno
  omega

lemma c2_no_witness_sqrt_le_primes_add_sum_div {n : ℕ} (hn : 5 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    n.sqrt ≤ ((Finset.Ico (n - n.sqrt) n).filter Nat.Prime).card
        + ∑ p ∈ (Finset.Icc 1 n.sqrt).filter Nat.Prime, n.sqrt / p :=
  c2_no_witness_H_le_primes_add_sum_div n n.sqrt (c2_two_mul_sqrt_lt hn) hno

lemma c2_prime_coprime_primorial_of_mem_Ico {n H m : ℕ}
    (hH : 2 * H < n) (hlo : n - H ≤ m) (hm : m.Prime) :
    Nat.Coprime m (∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  exact (Nat.coprime_primes hm hp.2).mpr (by omega)

lemma c2_Ico_prime_subset_coprime_primorial {n H : ℕ} (hH : 2 * H < n) :
    (Finset.Ico (n - H) n).filter Nat.Prime
    ⊆ (Finset.Ico (n - H) n).filter
      (fun m => Nat.Coprime m (∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p)) := by
  intro m hm
  rw [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
  exact ⟨hm.1, c2_prime_coprime_primorial_of_mem_Ico hH hm.1.1 hm.2⟩

lemma c2_H_lt_minFac_of_coprime_primorial {H m : ℕ} (hm1 : 1 < m)
    (hcop : Nat.Coprime m (∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p)) :
    H < m.minFac := by
  by_contra hle
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : m.minFac ∈ (Finset.Icc 1 H).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hq.one_lt.le, by omega⟩, hq⟩
  have hdvd1 : m.minFac ∣ m := Nat.minFac_dvd m
  have hdvd2 : m.minFac ∣ ∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p :=
    Finset.dvd_prod_of_mem _ hmem
  have hdvd_gcd : m.minFac ∣ Nat.gcd m (∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p) :=
    Nat.dvd_gcd hdvd1 hdvd2
  rw [hcop.gcd_eq_one] at hdvd_gcd
  exact hq.ne_one (Nat.dvd_one.mp hdvd_gcd)

lemma c2_Ico_coprime_primorial_subset_rough {n H : ℕ} (hH : 2 * H < n) :
    (Finset.Ico (n - H) n).filter
      (fun m => Nat.Coprime m (∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p))
    ⊆ (Finset.Ico (n - H) n).filter (fun m => n < m + m.minFac) := by
  intro m hm
  rw [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
  have hlt := c2_H_lt_minFac_of_coprime_primorial (by omega) hm.2
  exact ⟨hm.1, by omega⟩

lemma c2_no_witness_prime_of_coprime_primorial {n H m : ℕ}
    (hH : 2 * H < n)
    (hno : ¬ ∃ m' < n, ¬ m'.Prime ∧ 1 < m' ∧ n < m' + m'.minFac)
    (hlo : n - H ≤ m) (hhi : m < n)
    (hcop : Nat.Coprime m (∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p)) :
    m.Prime := by
  have hlt := c2_H_lt_minFac_of_coprime_primorial (by omega) hcop
  exact c2_no_witness_prime_of_lt_add_minFac (C := 0)
    (by simpa only [add_zero] using hno) (by omega) hhi (by omega)

lemma c2_no_witness_Ico_filter_coprime_primorial_eq_prime {n H : ℕ}
    (hH : 2 * H < n)
    (hno : ¬ ∃ m' < n, ¬ m'.Prime ∧ 1 < m' ∧ n < m' + m'.minFac) :
    (Finset.Ico (n - H) n).filter
      (fun m => Nat.Coprime m (∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p))
    = (Finset.Ico (n - H) n).filter Nat.Prime := by
  apply Finset.Subset.antisymm
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
    exact ⟨hm.1, c2_no_witness_prime_of_coprime_primorial hH hno hm.1.1 hm.1.2 hm.2⟩
  · exact c2_Ico_prime_subset_coprime_primorial hH

lemma c2_exists_witness_of_prime_card_lt_coprime_primorial {n H : ℕ}
    (hH : 2 * H < n)
    (hlt : ((Finset.Ico (n - H) n).filter Nat.Prime).card
      < ((Finset.Ico (n - H) n).filter
        (fun m => Nat.Coprime m (∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p))).card) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  by_contra hno
  rw [c2_no_witness_Ico_filter_coprime_primorial_eq_prime hH hno] at hlt
  exact lt_irrefl _ hlt

lemma c2_no_witness_smallest_nondiv_prime_ge_three {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hn : 4 ≤ n) (hp : p.Prime) (hndvd : ¬ p ∣ n) :
    3 ≤ p := by
  have h2 : 2 ∣ n := c2_no_witness_two_dvd hno hn
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hlt
  have heq : p = 2 := by omega
  rw [heq] at hndvd
  exact hndvd h2

lemma c2_no_witness_exists_primorial_boundary {n : ℕ} (hn : 4 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    ∃ p, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ n ∧ (∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n) ∧
      (∏ ℓ ∈ (Finset.Icc 1 (p - 1)).filter Nat.Prime, ℓ) ∣ n := by
  rcases c2_exists_smallest_nondiv_prime (by omega : 0 < n) with ⟨p, hp, hndvd, hP⟩
  have hp3 : 3 ≤ p := c2_no_witness_smallest_nondiv_prime_ge_three hno hn hp hndvd
  refine ⟨p, hp, hp3, hndvd, hP, ?_⟩
  apply c2_primorial_dvd_of_forall_prime_dvd
  intro ℓ hℓ hℓle
  exact hP ℓ hℓ (by omega)

lemma c2_no_witness_div_minFac_eq_mod_minFac_of_primorial {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (hpp : p * p < n) (hpos : 0 < n % p) :
    (n / p).minFac = (n % p).minFac := by
  have hdiv_ge : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (le_of_lt hpp)
  have hq1_lt : (n / p).minFac < p := c2_no_witness_div_minFac_lt hno hp hpp hpos
  have hq1 : (n / p).minFac.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
  have hq1_dvd : (n / p).minFac ∣ n / p := Nat.minFac_dvd (n / p)
  have hq1_mod : (n / p).minFac ∣ n % p :=
    (c2_dvd_div_iff_dvd_mod_of_dvd hp hq1 hq1_lt (hP _ hq1 hq1_lt)).mp hq1_dvd
  have hmod_ne1 : n % p ≠ 1 := c2_no_witness_mod_ne_one_of_primorial hno hp hP hpp
  have hle1 : (n % p).minFac ≤ (n / p).minFac := Nat.minFac_le_of_dvd hq1.two_le hq1_mod
  have hq2 : (n % p).minFac.Prime := Nat.minFac_prime hmod_ne1
  have hq2_lt : (n % p).minFac < p := by omega
  have hq2_mod : (n % p).minFac ∣ n % p := Nat.minFac_dvd (n % p)
  have hq2_div : (n % p).minFac ∣ n / p :=
    (c2_dvd_div_iff_dvd_mod_of_dvd hp hq2 hq2_lt (hP _ hq2 hq2_lt)).mpr hq2_mod
  have hle2 : (n / p).minFac ≤ (n % p).minFac := Nat.minFac_le_of_dvd hq2.two_le hq2_div
  omega

lemma c2_no_witness_Ico_coprime_primorial_card_eq_two {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hndvd : ¬ p ∣ n)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (h2p : 2 * p < n) :
    ((Finset.Ico (n - p) n).filter
      (fun m => Nat.Coprime m (∏ q ∈ (Finset.Icc 1 p).filter Nat.Prime, q))).card = 2 := by
  rw [c2_no_witness_Ico_filter_coprime_primorial_eq_prime h2p hno]
  exact c2_no_witness_Ico_prime_card_eq_two hno hp hndvd hP (le_of_lt h2p)

lemma c2_no_witness_Ico_rough_card_eq_two {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hndvd : ¬ p ∣ n)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (h2p : 2 * p < n) :
    ((Finset.Ico (n - p) n).filter (fun m => n < m + m.minFac)).card = 2 := by
  have h1 := c2_no_witness_Ico_rough_eq_prime (n := n) (H := p) (C := 0) (by omega)
    (by simpa only [add_zero] using hno)
  simp only [add_zero] at h1
  rw [h1]
  exact c2_no_witness_Ico_prime_card_eq_two hno hp hndvd hP (le_of_lt h2p)

lemma c2_no_witness_primorial_bound {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hndvd : ¬ p ∣ n)
    (hP : ∀ ℓ, ℓ.Prime → ℓ < p → ℓ ∣ n)
    (h2p : 2 * p < n) :
    p ≤ 2 + ∑ q ∈ (Finset.Icc 1 p).filter Nat.Prime, p / q := by
  have h1 := c2_no_witness_H_le_primes_add_sum_div n p h2p hno
  rw [c2_no_witness_Ico_prime_card_eq_two hno hp hndvd hP (le_of_lt h2p)] at h1
  exact h1

lemma c2_rough_card_Icc_split (n H₁ H₂ C : ℕ) (hH : H₁ ≤ H₂) :
    ((Finset.Icc 1 H₂).filter (fun k => k + C < (n - k).minFac)).card
    = ((Finset.Icc 1 H₁).filter (fun k => k + C < (n - k).minFac)).card
      + ((Finset.Icc (H₁ + 1) H₂).filter (fun k => k + C < (n - k).minFac)).card := by
  have hdisj : Disjoint
      ((Finset.Icc 1 H₁).filter (fun k => k + C < (n - k).minFac))
      ((Finset.Icc (H₁ + 1) H₂).filter (fun k => k + C < (n - k).minFac)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hlt⟩
    by_cases hk : k ≤ H₁
    · exact Or.inl ⟨⟨h1, hk⟩, hlt⟩
    · exact Or.inr ⟨⟨by omega, h2⟩, hlt⟩
  · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hlt⟩)
    · exact ⟨⟨h1, le_trans h2 hH⟩, hlt⟩
    · exact ⟨⟨by omega, h2⟩, hlt⟩

lemma c2_prime_card_Icc_split (n H₁ H₂ : ℕ) (hH : H₁ ≤ H₂) :
    ((Finset.Icc 1 H₂).filter (fun k => (n - k).Prime)).card
    = ((Finset.Icc 1 H₁).filter (fun k => (n - k).Prime)).card
      + ((Finset.Icc (H₁ + 1) H₂).filter (fun k => (n - k).Prime)).card := by
  have hdisj : Disjoint
      ((Finset.Icc 1 H₁).filter (fun k => (n - k).Prime))
      ((Finset.Icc (H₁ + 1) H₂).filter (fun k => (n - k).Prime)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext k
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    by_cases hk : k ≤ H₁
    · exact Or.inl ⟨⟨h1, hk⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
    · exact ⟨⟨h1, le_trans h2 hH⟩, hp⟩
    · exact ⟨⟨by omega, h2⟩, hp⟩

lemma c2_no_witness_annulus_rough_eq_prime {n H₁ H₂ C : ℕ}
    (hH : H₁ ≤ H₂) (hH₂ : 2 * H₂ + C < n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    ((Finset.Icc (H₁ + 1) H₂).filter (fun k => k + C < (n - k).minFac)).card
    = ((Finset.Icc (H₁ + 1) H₂).filter (fun k => (n - k).Prime)).card := by
  have h1 := c2_no_witness_rough_card_eq_prime_card (n := n) (H := H₁) (C := C) (by omega) hno
  have h2 := c2_no_witness_rough_card_eq_prime_card (n := n) (H := H₂) (C := C) hH₂ hno
  have hs1 := c2_rough_card_Icc_split n H₁ H₂ C hH
  have hs2 := c2_prime_card_Icc_split n H₁ H₂ hH
  omega

lemma c2_no_witness_sub_mul_primes_prime {n p q : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hq : q.Prime) (hndvd_p : ¬ p ∣ n) (hndvd_q : ¬ q ∣ n)
    (hpqn : p * q + 1 < n)
    (hP : ∀ ℓ, ℓ.Prime → ℓ ≤ p * q → ℓ ≠ p → ℓ ≠ q → ℓ ∣ n) :
    (n - p * q).Prime := by
  have hpq1 : 1 ≤ p * q := Nat.succ_le_of_lt (Nat.mul_pos hp.pos hq.pos)
  apply c2_no_witness_sub_prime_of_dvd_xor hno hpq1 hpqn
  intro ℓ hℓ hℓle hiff
  by_cases hℓp : ℓ = p
  · subst hℓp
    exact hndvd_p (hiff.mpr (dvd_mul_right ℓ q))
  · by_cases hℓq : ℓ = q
    · subst hℓq
      exact hndvd_q (hiff.mpr (dvd_mul_left ℓ p))
    · have hℓn : ℓ ∣ n := hP ℓ hℓ hℓle hℓp hℓq
      have hℓpq : ℓ ∣ p * q := hiff.mp hℓn
      rcases hℓ.dvd_mul.mp hℓpq with hdp | hdq
      · rcases (Nat.dvd_prime hp).mp hdp with h1 | h2
        · exact hℓ.ne_one h1
        · exact hℓp h2
      · rcases (Nat.dvd_prime hq).mp hdq with h1 | h2
        · exact hℓ.ne_one h1
        · exact hℓq h2

lemma c2_no_witness_sub_prime_of_coprime_of_forall_dvd_mul {n k : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hk1 : 1 ≤ k) (hkn : k + 1 < n) (hcop : Nat.Coprime n k)
    (hcover : ∀ q, q.Prime → q ≤ k → q ∣ n ∨ q ∣ k) :
    (n - k).Prime := by
  apply c2_no_witness_sub_prime_of_dvd_xor hno hk1 hkn
  intro q hq hqle hiff
  rcases hcover q hq hqle with hqn | hqk
  · have hqk : q ∣ k := hiff.mp hqn
    have hg : q ∣ Nat.gcd n k := Nat.dvd_gcd hqn hqk
    rw [hcop.gcd_eq_one] at hg
    exact hq.ne_one (Nat.dvd_one.mp hg)
  · have hqn : q ∣ n := hiff.mpr hqk
    have hg : q ∣ Nat.gcd n k := Nat.dvd_gcd hqn hqk
    rw [hcop.gcd_eq_one] at hg
    exact hq.ne_one (Nat.dvd_one.mp hg)

lemma c2_no_witness_exists_primorial_le {n : ℕ} (hn : 4 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    ∃ p, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ n ∧
      (∏ ℓ ∈ (Finset.Icc 1 (p - 1)).filter Nat.Prime, ℓ) ≤ n := by
  rcases c2_no_witness_exists_primorial_boundary hn hno with ⟨p, hp, hp3, hndvd, _, hprod⟩
  exact ⟨p, hp, hp3, hndvd, Nat.le_of_dvd (by omega) hprod⟩

lemma c3_le_div_of_mul_lt {a b n : ℕ} (ha : 0 < a) (h : a * b < n) : b ≤ n / a := by
  by_contra hlt
  have h1 : a * (n / a + 1) ≤ a * b := Nat.mul_le_mul_left a (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h1
  have hdm := Nat.div_add_mod n a
  have hml := Nat.mod_lt n ha
  omega

lemma c3_div_eq_iff_mem_Ioc {n p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    n / p = q ↔ n / (q + 1) < p ∧ p ≤ n / q := by
  constructor
  · intro hdiv
    have hdm := Nat.div_add_mod n p
    have hml := Nat.mod_lt n hp
    rw [hdiv] at hdm
    constructor
    · have hdm1 := Nat.div_add_mod n (q + 1)
      have hlt : (q + 1) * (n / (q + 1)) < (q + 1) * p := by
        have hring : (q + 1) * p = p * q + p := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left hlt
    · have hdm2 := Nat.div_add_mod n q
      have hml2 := Nat.mod_lt n hq
      by_contra hlt
      have h1 : q * (n / q + 1) ≤ q * p := Nat.mul_le_mul_left q (by omega)
      rw [Nat.mul_add, Nat.mul_one, mul_comm q p] at h1
      omega
  · rintro ⟨hlo, hhi⟩
    have hdm := Nat.div_add_mod n p
    have hml := Nat.mod_lt n hp
    have hdm1 := Nat.div_add_mod n (q + 1)
    have hml1 : n % (q + 1) < q + 1 := Nat.mod_lt n (Nat.succ_pos q)
    have hdm2 := Nat.div_add_mod n q
    have hge : p * q ≤ n := by
      have h1 : q * p ≤ q * (n / q) := Nat.mul_le_mul_left q hhi
      rw [mul_comm] at h1
      omega
    have hlt : n < p * (q + 1) := by
      have h1 : (q + 1) * (n / (q + 1) + 1) ≤ (q + 1) * p := Nat.mul_le_mul_left (q + 1) hlo
      rw [Nat.mul_add, Nat.mul_one] at h1
      rw [mul_comm]
      omega
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · have h1 : p * (n / p + 1) ≤ p * q := Nat.mul_le_mul_left p hlt'
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · have h1 : p * (q + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p hgt'
      omega

lemma c3_div_inj_on_sq_lt {n p₁ p₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (h₁ : p₁ * p₁ < n) (h₂ : p₂ * p₂ < n)
    (heq : n / p₁ = n / p₂) : p₁ = p₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · set q := n / p₂
    have hp₂q : p₂ ≤ q := c3_le_div_of_mul_lt hp₂ h₂
    have hdm₁ : p₁ * q + n % p₁ = n := by
      rw [← heq]
      exact Nat.div_add_mod n p₁
    have hml₁ := Nat.mod_lt n hp₁
    have hdm₂ : p₂ * q + n % p₂ = n := Nat.div_add_mod n p₂
    have hmul : (p₁ + 1) * q ≤ p₂ * q := Nat.mul_le_mul_right q hlt
    have hring : (p₁ + 1) * q = p₁ * q + q := by ring
    omega
  · set q := n / p₁
    have hp₁q : p₁ ≤ q := c3_le_div_of_mul_lt hp₁ h₁
    have hdm₁ : p₁ * q + n % p₁ = n := Nat.div_add_mod n p₁
    have hdm₂ : p₂ * q + n % p₂ = n := by
      rw [heq]
      exact Nat.div_add_mod n p₂
    have hml₂ := Nat.mod_lt n hp₂
    have hmul : (p₂ + 1) * q ≤ p₁ * q := Nat.mul_le_mul_right q hgt
    have hring : (p₂ + 1) * q = p₂ * q + q := by ring
    omega

lemma c3_div_div_eq_self_of_sq_lt {n p : ℕ} (hp : 0 < p) (h : p * p < n) :
    n / (n / p) = p := by
  set q := n / p
  have hpq : p ≤ q := c3_le_div_of_mul_lt hp h
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hdm : p * q + n % p = n := Nat.div_add_mod n p
  have hml := Nat.mod_lt n hp
  have hdmq := Nat.div_add_mod n q
  have hmlq := Nat.mod_lt n hq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : q * (n / q + 1) ≤ q * p := Nat.mul_le_mul_left q hlt
    rw [Nat.mul_add, Nat.mul_one, mul_comm q p] at h1
    omega
  · have h1 : q * (p + 1) ≤ q * (n / q) := Nat.mul_le_mul_left q hgt
    rw [Nat.mul_add, Nat.mul_one, mul_comm q p] at h1
    omega

lemma c3_div_sub_div_succ_le (n q : ℕ) (hq : 0 < q) :
    n / q - n / (q + 1) ≤ n / (q * (q + 1)) + 1 := by
  have hq1 : 0 < q + 1 := Nat.succ_pos q
  have hqq : 0 < q * (q + 1) := Nat.mul_pos hq hq1
  have hdm0 := Nat.div_add_mod n q
  have hdm1 := Nat.div_add_mod n (q + 1)
  have hml1 : n % (q + 1) < q + 1 := Nat.mod_lt n hq1
  have hdm2 := Nat.div_add_mod n (q * (q + 1))
  have hml2 : n % (q * (q + 1)) < q * (q + 1) := Nat.mod_lt n hqq
  have hlt : q * (q + 1) * (n / q) < q * (q + 1) * (n / (q + 1) + n / (q * (q + 1)) + 2) := by
    have h1 : (q + 1) * (q * (n / q)) ≤ (q + 1) * n := Nat.mul_le_mul_left (q + 1) (by omega)
    have h2 : q * n < q * ((q + 1) * (n / (q + 1)) + (q + 1)) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hq
    have h3 : n < q * (q + 1) * (n / (q * (q + 1))) + q * (q + 1) := by omega
    have hringL : q * (q + 1) * (n / q) = (q + 1) * (q * (n / q)) := by ring
    have hringM : (q + 1) * n = q * n + n := by ring
    have hringR : q * (q + 1) * (n / (q + 1) + n / (q * (q + 1)) + 2) =
        q * ((q + 1) * (n / (q + 1)) + (q + 1)) +
        (q * (q + 1) * (n / (q * (q + 1))) + q * (q + 1)) := by ring
    omega
  have hlt' : n / q < n / (q + 1) + n / (q * (q + 1)) + 2 :=
    Nat.lt_of_mul_lt_mul_left (a := q * (q + 1)) hlt
  have hle : n / q ≤ n / (q + 1) + (n / (q * (q + 1)) + 1) := by
    have h := Nat.lt_succ_iff.mp hlt'
    rwa [Nat.add_assoc] at h
  exact Nat.sub_le_iff_le_add.mpr (by rwa [Nat.add_comm] at hle)

lemma c3_card_Ioc_div_le (n q : ℕ) (hq : 0 < q) :
    (Finset.Ioc (n / (q + 1)) (n / q)).card ≤ n / (q * (q + 1)) + 1 := by
  rw [Nat.card_Ioc]
  exact c3_div_sub_div_succ_le n q hq

lemma c3_card_Ioc_div_le_one_of_lt_mul_succ {n q : ℕ} (hq : 0 < q) (h : n < q * (q + 1)) :
    (Finset.Ioc (n / (q + 1)) (n / q)).card ≤ 1 := by
  have hle := c3_card_Ioc_div_le n q hq
  rw [Nat.div_eq_of_lt h] at hle
  omega

lemma c3_div_eq_of_mem_Ioc_of_lt_mul_succ {n q p : ℕ} (hq : 0 < q) (h : n < q * (q + 1))
    (hp : p ∈ Finset.Ioc (n / (q + 1)) (n / q)) : p = n / q := by
  have hle := c3_div_sub_div_succ_le n q hq
  rw [Nat.div_eq_of_lt h] at hle
  have hp' := Finset.mem_Ioc.mp hp
  omega

lemma c3_div_sq_lt_mul_of_lt_mul_sq {n B p : ℕ} (_hp : 0 < p) (hn : 0 < n)
    (h : n < B * (p * p)) : (n / p) ^ 2 < B * n := by
  have hle : p * (n / p) ≤ n := Nat.mul_div_le n p
  have h1 : (p * (n / p)) * (p * (n / p)) ≤ n * n := Nat.mul_le_mul hle hle
  have h2 : n * n < (B * (p * p)) * n := Nat.mul_lt_mul_of_pos_right h hn
  have h3 : (p * p) * (n / p) ^ 2 < (p * p) * (B * n) := by
    have hr1 : (p * p) * (n / p) ^ 2 = (p * (n / p)) * (p * (n / p)) := by ring
    have hr2 : (p * p) * (B * n) = (B * (p * p)) * n := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left h3

lemma c3_lt_div_mul_div_succ_of_sq_lt {n p : ℕ} (hp : 0 < p) (h : p * p < n) :
    n < (n / p) * (n / p + 1) := by
  have hpq : p ≤ n / p := c3_le_div_of_mul_lt hp h
  have hdm := Nat.div_add_mod n p
  have hml := Nat.mod_lt n hp
  have hmul : p * (n / p) ≤ (n / p) * (n / p) := Nat.mul_le_mul_right (n / p) hpq
  have hring : (n / p) * (n / p + 1) = (n / p) * (n / p) + n / p := by ring
  omega

lemma c3_exists_witness_iff_exists_prime_quotient (n C : ℕ) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) ↔
    (∃ p, p.Prime ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p ∧ p ≤ (n / p).minFac) := by
  constructor
  · rintro ⟨m, hm_lt, hm_not_prime, hm1, h_gt⟩
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hp_sq : p * p ≤ m := by
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hm_not_prime
      simpa [sq] using hsq
    have hp_hi : p * p < n := lt_of_le_of_lt hp_sq hm_lt
    set r := m / p
    have hm_eq : p * r = m := Nat.mul_div_cancel' hp_dvd
    have hp_le_r : p ≤ r := by
      have : p * p ≤ p * r := by omega
      exact Nat.le_of_mul_le_mul_left this hp.pos
    have hdiv : n / p = r := by
      have hdm := Nat.div_add_mod n p
      have hml := Nat.mod_lt n hp.pos
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : p * (n / p + 1) ≤ p * r := Nat.mul_le_mul_left p hlt
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      · have h1 : p * (r + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p hgt
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
    have hdm := Nat.div_add_mod n p
    rw [hdiv, hm_eq] at hdm
    have hr1 : r ≠ 1 := by
      have := hp.two_le
      omega
    have hr_min_prime : r.minFac.Prime := Nat.minFac_prime hr1
    have hr_min_dvd_m : r.minFac ∣ m := by
      have h1 : r.minFac ∣ r := Nat.minFac_dvd r
      have h2 : r ∣ m := by
        rw [← hm_eq]
        exact dvd_mul_left r p
      exact dvd_trans h1 h2
    have hp_le_min : p ≤ (n / p).minFac := by
      rw [hdiv]
      exact Nat.minFac_le_of_dvd hr_min_prime.two_le hr_min_dvd_m
    exact ⟨p, hp, hp_hi, by omega, by omega, hp_le_min⟩
  · rintro ⟨p, hp, hp_hi, hmod1, hmod2, hmin⟩
    set m := p * (n / p)
    have hdm : m + n % p = n := Nat.div_add_mod n p
    have hm_lt : m < n := by omega
    have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
    have hm1 : 1 < m := by
      have h1 : 2 * 2 ≤ p * (n / p) := Nat.mul_le_mul hp.two_le (le_trans hp.two_le hp_le_q)
      omega
    have hm_not_prime : ¬ m.Prime := by
      intro hmp
      rcases hmp.eq_one_or_self_of_dvd p (dvd_mul_right p (n / p)) with h1 | h2
      · exact hp.ne_one h1
      · have h2le : 2 ≤ n / p := le_trans hp.two_le hp_le_q
        have hmul : p * 2 ≤ m := Nat.mul_le_mul_left p h2le
        omega
    have hm_minFac : m.minFac = p := by
      apply le_antisymm
      · exact Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p (n / p))
      · have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hdvd : m.minFac ∣ p * (n / p) := Nat.minFac_dvd m
        rcases hmp.dvd_mul.mp hdvd with hdp | hdq
        · rcases hp.eq_one_or_self_of_dvd m.minFac hdp with h1 | h2
          · exact absurd h1 hmp.ne_one
          · rw [h2]
        · exact le_trans hmin (Nat.minFac_le_of_dvd hmp.two_le hdq)
    refine ⟨m, hm_lt, hm_not_prime, hm1, ?_⟩
    rw [hm_minFac]
    omega

lemma c3_exists_witness_iff_exists_prime_quotient_zero (n : ℕ) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    (∃ p, p.Prime ∧ p * p < n ∧ ¬ p ∣ n ∧ p ≤ (n / p).minFac) := by
  have h := c3_exists_witness_iff_exists_prime_quotient n 0
  simp only [add_zero] at h
  rw [h]
  constructor
  · rintro ⟨p, hp, hp_hi, hmod1, _, hmin⟩
    exact ⟨p, hp, hp_hi, by rw [Nat.dvd_iff_mod_eq_zero]; omega, hmin⟩
  · rintro ⟨p, hp, hp_hi, hndvd, hmin⟩
    have hmod_ne : n % p ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
    exact ⟨p, hp, hp_hi, by omega, hmod_lt, hmin⟩

lemma c3_exists_witness_of_prime_quotient {n C p : ℕ}
    (hp : p.Prime) (hp_hi : p * p < n)
    (hmod1 : 1 ≤ n % p) (hmod2 : n % p + C < p) (hq : (n / p).Prime) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac := by
  rw [c3_exists_witness_iff_exists_prime_quotient]
  refine ⟨p, hp, hp_hi, hmod1, hmod2, ?_⟩
  rw [hq.minFac_eq]
  exact c3_le_div_of_mul_lt hp.pos hp_hi

lemma c3_no_witness_prime_quotient_not_prime {n C p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hp : p.Prime) (hp_hi : p * p < n)
    (hmod1 : 1 ≤ n % p) (hmod2 : n % p + C < p) :
    ¬ (n / p).Prime := fun hq =>
  hno (c3_exists_witness_of_prime_quotient hp hp_hi hmod1 hmod2 hq)

lemma c3_exists_witness_of_semiprime_Ioc {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hlo : n / (q + 1) < p) (hhi : p ≤ (n - 1) / q) (hn : 1 ≤ n) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  set m := p * q
  have hmul_le : p * q ≤ (n - 1) / q * q := Nat.mul_le_mul_right q hhi
  have hdiv_le : (n - 1) / q * q ≤ n - 1 := Nat.div_mul_le_self (n - 1) q
  have hm_lt : m < n := by omega
  have h1 : (q + 1) * (n / (q + 1) + 1) ≤ (q + 1) * p := Nat.mul_le_mul_left (q + 1) hlo
  rw [Nat.mul_add, Nat.mul_one] at h1
  have hdm1 := Nat.div_add_mod n (q + 1)
  have hml1 : n % (q + 1) < q + 1 := Nat.mod_lt n (Nat.succ_pos q)
  have hring : (q + 1) * p = m + p := by ring
  have hm1 : 1 < m := by
    have : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  have hm_not_prime : ¬ m.Prime := by
    intro hmp
    rcases hmp.eq_one_or_self_of_dvd p (dvd_mul_right p q) with h1' | h2'
    · exact hp.ne_one h1'
    · have : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq.two_le
      omega
  have hm_minFac : m.minFac = p := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
    · have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : m.minFac ∣ p * q := Nat.minFac_dvd m
      rcases hmp.dvd_mul.mp hdvd with hdp | hdq
      · rcases hp.eq_one_or_self_of_dvd m.minFac hdp with h1' | h2'
        · exact absurd h1' hmp.ne_one
        · rw [h2']
      · rcases hq.eq_one_or_self_of_dvd m.minFac hdq with h1' | h2'
        · exact absurd h1' hmp.ne_one
        · rw [h2']; exact hpq
  refine ⟨m, hm_lt, hm_not_prime, hm1, ?_⟩
  rw [hm_minFac]
  omega

lemma c3_exists_witness_of_prime_gt_sqrt {n q : ℕ}
    (hq : q.Prime) (hq_lo : n < q * q) (hndvd : ¬ q ∣ n)
    (hmod : n % q < n / q) (hp : (n / q).Prime) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  set p := n / q
  have hdm : q * p + n % q = n := Nat.div_add_mod n q
  have hmod' : n % q < p := hmod
  have hmod_ne : n % q ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hp_lt_q : p < q := by
    by_contra hge
    have h1 : q * q ≤ q * p := Nat.mul_le_mul_left q (by omega)
    omega
  have hp_le_q : p ≤ q := le_of_lt hp_lt_q
  have hlo : n / (q + 1) < p := by
    have hdm1 := Nat.div_add_mod n (q + 1)
    have hlt : (q + 1) * (n / (q + 1)) < (q + 1) * p := by
      have hring : (q + 1) * p = q * p + p := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hn1 : 1 ≤ n := by
    have hpos : 0 < q * p := Nat.mul_pos hq.pos hp.pos
    omega
  have hhi : p ≤ (n - 1) / q := by
    have hdm_sub := Nat.div_add_mod (n - 1) q
    have hml_sub := Nat.mod_lt (n - 1) hq.pos
    by_contra hlt
    have h1 : q * ((n - 1) / q + 1) ≤ q * p := Nat.mul_le_mul_left q (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  exact c3_exists_witness_of_semiprime_Ioc hp hq hp_le_q hlo hhi hn1

lemma c3_no_witness_prime_gt_sqrt_quotient_not_prime {n q : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hq : q.Prime) (hq_lo : n < q * q) (hndvd : ¬ q ∣ n) (hmod : n % q < n / q) :
    ¬ (n / q).Prime := fun hp =>
  hno (c3_exists_witness_of_prime_gt_sqrt hq hq_lo hndvd hmod hp)

lemma c3_no_witness_band_prime_quotient_fourth_pow_lt_sharp {n C B p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hp : p.Prime) (hp_lo : n < B * (p * p)) (hp_hi : p * p < n)
    (hmod1 : 1 ≤ n % p) (hmod2 : n % p + C < p) :
    (n / p).minFac ^ 4 < B * n ∧ (n / p).minFac < p := by
  have hmin_lt : (n / p).minFac < p := by
    by_contra hge
    apply hno
    rw [c3_exists_witness_iff_exists_prime_quotient]
    exact ⟨p, hp, hp_hi, hmod1, hmod2, by omega⟩
  have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
  have hq_pos : 0 < n / p := lt_of_lt_of_le hp.pos hp_le_q
  have hq_not_prime : ¬ (n / p).Prime := by
    intro hq
    rw [hq.minFac_eq] at hmin_lt
    omega
  have hsq : (n / p).minFac ^ 2 ≤ n / p := Nat.minFac_sq_le_self hq_pos hq_not_prime
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hp_hi
  have hq_sq : (n / p) ^ 2 < B * n := c3_div_sq_lt_mul_of_lt_mul_sq hp.pos hn_pos hp_lo
  have h4 : (n / p).minFac ^ 4 < B * n := by
    have hpow : (n / p).minFac ^ 4 = (n / p).minFac ^ 2 * (n / p).minFac ^ 2 := by ring
    have h1 : (n / p).minFac ^ 2 * (n / p).minFac ^ 2 ≤ (n / p) * (n / p) :=
      Nat.mul_le_mul hsq hsq
    have h2 : (n / p) ^ 2 = (n / p) * (n / p) := by ring
    omega
  exact ⟨h4, hmin_lt⟩

lemma c3_no_witness_band_composite_cofactor_sixth_pow_lt {n C B p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hp : p.Prime) (hp_lo : n < B * (p * p)) (hp_hi : p * p < n)
    (hmod1 : 1 ≤ n % p) (hmod2 : n % p + C < p)
    (hk_not_prime : ¬ ((n / p) / (n / p).minFac).Prime) :
    (n / p).minFac ^ 6 < B * n := by
  set q := n / p
  set ℓ := q.minFac
  set k := q / ℓ
  have ⟨_, hmin_lt⟩ :=
    c3_no_witness_band_prime_quotient_fourth_pow_lt_sharp hno hp hp_lo hp_hi hmod1 hmod2
  have hp_le_q : p ≤ q := c3_le_div_of_mul_lt hp.pos hp_hi
  have hq_pos : 0 < q := lt_of_lt_of_le hp.pos hp_le_q
  have hq_not_prime : ¬ q.Prime := by
    intro hq
    rw [hq.minFac_eq] at hmin_lt
    omega
  have hℓp : ℓ.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
  have hℓ_dvd : ℓ ∣ q := Nat.minFac_dvd q
  have hmul_eq : ℓ * k = q := Nat.mul_div_cancel' hℓ_dvd
  have hsq : ℓ * ℓ ≤ q := by
    have h1 := Nat.minFac_sq_le_self hq_pos hq_not_prime
    simpa [sq] using h1
  have hℓ_le_k : ℓ ≤ k := by
    have : ℓ * ℓ ≤ ℓ * k := by omega
    exact Nat.le_of_mul_le_mul_left this hℓp.pos
  have hk_pos : 0 < k := lt_of_lt_of_le hℓp.pos hℓ_le_k
  have hk_min_prime : k.minFac.Prime := Nat.minFac_prime (by have := hℓp.two_le; omega)
  have hℓ_le_kmin : ℓ ≤ k.minFac := by
    have hdvd1 : k.minFac ∣ k := Nat.minFac_dvd k
    have hdvd2 : k ∣ q := ⟨ℓ, by rw [mul_comm]; exact hmul_eq.symm⟩
    exact Nat.minFac_le_of_dvd hk_min_prime.two_le (dvd_trans hdvd1 hdvd2)
  have hk_sq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self hk_pos hk_not_prime
  have hℓ2_le_k : ℓ * ℓ ≤ k := by
    have h1 : ℓ * ℓ ≤ k.minFac * k.minFac := Nat.mul_le_mul hℓ_le_kmin hℓ_le_kmin
    have h2 : k.minFac ^ 2 = k.minFac * k.minFac := by ring
    omega
  have hℓ3_le_q : ℓ ^ 3 ≤ q := by
    have h1 : ℓ * (ℓ * ℓ) ≤ ℓ * k := Nat.mul_le_mul_left ℓ hℓ2_le_k
    have hring : ℓ ^ 3 = ℓ * (ℓ * ℓ) := by ring
    omega
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hp_hi
  have hq_sq : q ^ 2 < B * n := c3_div_sq_lt_mul_of_lt_mul_sq hp.pos hn_pos hp_lo
  have hpow : ℓ ^ 6 = ℓ ^ 3 * ℓ ^ 3 := by ring
  have h2 : ℓ ^ 3 * ℓ ^ 3 ≤ q * q := Nat.mul_le_mul hℓ3_le_q hℓ3_le_q
  have hq2 : q ^ 2 = q * q := by ring
  omega

lemma c3_no_witness_band_prime_quotient_fourth_pow_lt {n C B p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hp : p.Prime) (hp_lo : n < B * (p * p)) (hp_hi : p * p < n)
    (hmod1 : 1 ≤ n % p) (hmod2 : n % p + C < p) :
    (n / p).minFac ^ 4 < B * B * n ∧ (n / p).minFac < p := by
  have ⟨h4, hmin⟩ := c3_no_witness_band_prime_quotient_fourth_pow_lt_sharp hno hp hp_lo hp_hi hmod1 hmod2
  have hB1 : 1 ≤ B := by
    by_contra h0
    have : B = 0 := by omega
    subst this
    simp at hp_lo
  have hle : B * n ≤ B * B * n := by
    have h1 : B * 1 ≤ B * B := Nat.mul_le_mul_left B hB1
    rw [Nat.mul_one] at h1
    exact Nat.mul_le_mul_right n h1
  exact ⟨lt_of_lt_of_le h4 hle, hmin⟩

lemma c3_no_witness_upper_prime_quotient_fourth_pow_lt {n C p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac)
    (hp : p.Prime) (hp_lo : n < 4 * (p * p)) (hp_hi : p * p < n)
    (hmod1 : 1 ≤ n % p) (hmod2 : n % p + C < p) :
    (n / p).minFac ^ 4 < 16 * n ∧ (n / p).minFac < p := by
  have h := c3_no_witness_band_prime_quotient_fourth_pow_lt (B := 4) hno hp hp_lo hp_hi hmod1 hmod2
  simpa using h

lemma c3_upper_band_prime_divisors_card_le_two {n : ℕ} (hn : 64 ≤ n) :
    ((Finset.Icc 1 n).filter (fun p => p.Prime ∧ n < 4 * (p * p) ∧ p ∣ n)).card ≤ 2 := by
  by_contra hgt
  have h2 : 2 < ((Finset.Icc 1 n).filter (fun p => p.Prime ∧ n < 4 * (p * p) ∧ p ∣ n)).card := by
    omega
  rcases Finset.two_lt_card.mp h2 with ⟨a, ha_mem, b, hb_mem, c, hc_mem, hab, hac, hbc⟩
  rcases (Finset.mem_filter.mp ha_mem).2 with ⟨ha, hna, hadvd⟩
  rcases (Finset.mem_filter.mp hb_mem).2 with ⟨hb, hnb, hbdvd⟩
  rcases (Finset.mem_filter.mp hc_mem).2 with ⟨hc, hnc, hcdvd⟩
  have hab_cop : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr hab
  have hab_dvd : a * b ∣ n := hab_cop.mul_dvd_of_dvd_of_dvd hadvd hbdvd
  have habc_cop : Nat.Coprime (a * b) c :=
    ((Nat.coprime_primes ha hc).mpr hac).mul_left ((Nat.coprime_primes hb hc).mpr hbc)
  have habc_dvd : a * b * c ∣ n := habc_cop.mul_dvd_of_dvd_of_dvd hab_dvd hcdvd
  have hle : a * b * c ≤ n := Nat.le_of_dvd (by omega) habc_dvd
  have h1 : n * n < (4 * (a * a)) * n := Nat.mul_lt_mul_of_pos_right hna (by omega)
  have h2' : (4 * (a * a)) * n < (4 * (a * a)) * (4 * (b * b)) :=
    Nat.mul_lt_mul_of_pos_left hnb (Nat.mul_pos (by omega) (Nat.mul_pos ha.pos ha.pos))
  have h3 : (n * n) * n < ((4 * (a * a)) * (4 * (b * b))) * n :=
    Nat.mul_lt_mul_of_pos_right (lt_trans h1 h2') (by omega)
  have h4 : ((4 * (a * a)) * (4 * (b * b))) * n <
      ((4 * (a * a)) * (4 * (b * b))) * (4 * (c * c)) :=
    Nat.mul_lt_mul_of_pos_left hnc
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos ha.pos ha.pos))
        (Nat.mul_pos (by omega) (Nat.mul_pos hb.pos hb.pos)))
  have hring : ((4 * (a * a)) * (4 * (b * b))) * (4 * (c * c)) =
      64 * ((a * b * c) * (a * b * c)) := by ring
  have hle1 : (a * b * c) * (a * b * c) ≤ n * n := Nat.mul_le_mul hle hle
  have hle2 : 64 * ((a * b * c) * (a * b * c)) ≤ 64 * (n * n) := Nat.mul_le_mul_left 64 hle1
  have hle3 : 64 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hn
  have hring2 : n * (n * n) = (n * n) * n := by ring
  omega

lemma c3_upper_band_primes_card_le_add_two {n : ℕ} (hn : 64 ≤ n) :
    ((Finset.Icc 1 n).filter (fun p => p.Prime ∧ n < 4 * (p * p) ∧ p * p < n)).card ≤
    ((Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p < p)).card + 2 := by
  set U := (Finset.Icc 1 n).filter (fun p => p.Prime ∧ n < 4 * (p * p) ∧ p * p < n)
  have hsplit : (U.filter (fun p => p ∣ n)).card + (U.filter (fun p => ¬ p ∣ n)).card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (p := fun p => p ∣ n)
  have hsub1 : U.filter (fun p => p ∣ n) ⊆
      (Finset.Icc 1 n).filter (fun p => p.Prime ∧ n < 4 * (p * p) ∧ p ∣ n) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpU := Finset.mem_filter.mp hp'.1
    exact Finset.mem_filter.mpr ⟨hpU.1, hpU.2.1, hpU.2.2.1, hp'.2⟩
  have hsub2 : U.filter (fun p => ¬ p ∣ n) ⊆
      (Finset.Icc 1 n).filter (fun p =>
        p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p < p) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpU := Finset.mem_filter.mp hp'.1
    have hmod_ne : n % p ≠ 0 := fun h0 => hp'.2 (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : n % p < p := Nat.mod_lt n hpU.2.1.pos
    exact Finset.mem_filter.mpr ⟨hpU.1, hpU.2.1, hpU.2.2.1, hpU.2.2.2, by omega, hmod_lt⟩
  have hcard1 : (U.filter (fun p => p ∣ n)).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub1) (c3_upper_band_prime_divisors_card_le_two hn)
  have hcard2 := Finset.card_le_card hsub2
  omega

lemma c3_toy_witness_of_mod_prime_coprime_primorial {n C q : ℕ}
    (hq : q.Prime) (hmod1 : 1 ≤ n % q) (hmod2 : n % q + C < q)
    (hn : q + n % q < n)
    (hcop : Nat.Coprime (n - n % q)
      (∏ ℓ ∈ (Finset.Icc 1 (q - 1)).filter Nat.Prime, ℓ)) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac := by
  set m := n - n % q
  have hdm := Nat.div_add_mod n q
  have hm_eq : m = q * (n / q) := by omega
  have hm_lt : m < n := by omega
  have hq_lt_m : q < m := by omega
  have hm1 : 1 < m := by
    have := hq.two_le
    omega
  have hq_dvd_m : q ∣ m := ⟨n / q, hm_eq⟩
  have hm_not_prime : ¬ m.Prime := by
    intro hmp
    rcases hmp.eq_one_or_self_of_dvd q hq_dvd_m with h1 | h2
    · exact hq.ne_one h1
    · omega
  have hm_minFac : m.minFac = q := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hq.two_le hq_dvd_m
    · by_contra hlt
      set ℓ := m.minFac
      have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
      have hmem : ℓ ∈ (Finset.Icc 1 (q - 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓp.one_le, by omega⟩, hℓp⟩
      have hℓ_dvd_prod : ℓ ∣ ∏ r ∈ (Finset.Icc 1 (q - 1)).filter Nat.Prime, r :=
        Finset.dvd_prod_of_mem (fun r => r) hmem
      have hℓ_dvd_m : ℓ ∣ m := Nat.minFac_dvd m
      have hℓ_dvd_gcd : ℓ ∣ Nat.gcd m (∏ r ∈ (Finset.Icc 1 (q - 1)).filter Nat.Prime, r) :=
        Nat.dvd_gcd hℓ_dvd_m hℓ_dvd_prod
      rw [hcop.gcd_eq_one] at hℓ_dvd_gcd
      exact hℓp.not_dvd_one hℓ_dvd_gcd
  refine ⟨m, hm_lt, hm_not_prime, hm1, ?_⟩
  rw [hm_minFac]
  omega

lemma c3_toy_witness_of_mod_six_eq_four {n : ℕ} (hn : 10 ≤ n) (h4 : n % 6 = 4) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hprod : (∏ ℓ ∈ (Finset.Icc 1 (3 - 1)).filter Nat.Prime, ℓ) = 2 := by decide
  have hcop : Nat.Coprime (n - n % 3) (∏ ℓ ∈ (Finset.Icc 1 (3 - 1)).filter Nat.Prime, ℓ) := by
    rw [hprod]
    exact Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
  rcases c3_toy_witness_of_mod_prime_coprime_primorial (C := 0) Nat.prime_three
      (by omega) (by omega) (by omega) hcop with ⟨m, hm1, hm2, hm3, hm4⟩
  exact ⟨m, hm1, hm2, hm3, by omega⟩

lemma c3_toy_witness_of_mod_thirty {n : ℕ} (hn : 10 ≤ n)
    (h30 : n % 30 = 6 ∨ n % 30 = 7 ∨ n % 30 = 8 ∨ n % 30 = 9 ∨
           n % 30 = 26 ∨ n % 30 = 27 ∨ n % 30 = 28 ∨ n % 30 = 29) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hprod : (∏ ℓ ∈ (Finset.Icc 1 (5 - 1)).filter Nat.Prime, ℓ) = 2 * 3 := by decide
  have hcop2 : Nat.Coprime (n - n % 5) 2 :=
    Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
  have hcop3 : Nat.Coprime (n - n % 5) 3 :=
    Nat.Coprime.symm ((Nat.prime_three.coprime_iff_not_dvd).mpr (by omega))
  have hcop : Nat.Coprime (n - n % 5) (∏ ℓ ∈ (Finset.Icc 1 (5 - 1)).filter Nat.Prime, ℓ) := by
    rw [hprod]
    exact hcop2.mul_right hcop3
  rcases c3_toy_witness_of_mod_prime_coprime_primorial (C := 0) (by decide : Nat.Prime 5)
      (by omega) (by omega) (by omega) hcop with ⟨m, hm1, hm2, hm3, hm4⟩
  exact ⟨m, hm1, hm2, hm3, by omega⟩

lemma c3_no_witness_mod_thirty_mem {n : ℕ} (hn : 10 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    n % 30 = 0 ∨ n % 30 = 2 ∨ n % 30 = 12 ∨ n % 30 = 14 ∨
    n % 30 = 18 ∨ n % 30 = 20 ∨ n % 30 = 24 := by
  have h2dvd : 2 ∣ n := by
    by_contra hndvd
    have hge := c2_no_witness_smallest_nondiv_prime_ge_three hno (by omega) Nat.prime_two hndvd
    omega
  have h6ne4 : n % 6 ≠ 4 := fun h4 => hno (c3_toy_witness_of_mod_six_eq_four hn h4)
  have h30_6 : n % 30 ≠ 6 := fun h => hno (c3_toy_witness_of_mod_thirty hn (Or.inl h))
  have h30_8 : n % 30 ≠ 8 := fun h => hno (c3_toy_witness_of_mod_thirty hn (Or.inr (Or.inr (Or.inl h))))
  have h30_26 : n % 30 ≠ 26 :=
    fun h => hno (c3_toy_witness_of_mod_thirty hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  rcases h2dvd with ⟨k, hk⟩
  omega

lemma c3_toy_witness_of_mod_seven_eq_one {n : ℕ} (hn : 10 ≤ n) (h7 : n % 7 = 1) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  by_contra hno
  have h30 := c3_no_witness_mod_thirty_mem hn hno
  have hprod : (∏ ℓ ∈ (Finset.Icc 1 (7 - 1)).filter Nat.Prime, ℓ) = 2 * 3 * 5 := by decide
  have hcop2 : Nat.Coprime (n - n % 7) 2 :=
    Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
  have hcop3 : Nat.Coprime (n - n % 7) 3 :=
    Nat.Coprime.symm ((Nat.prime_three.coprime_iff_not_dvd).mpr (by omega))
  have hcop5 : Nat.Coprime (n - n % 7) 5 :=
    Nat.Coprime.symm (((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr (by omega))
  have hcop : Nat.Coprime (n - n % 7) (∏ ℓ ∈ (Finset.Icc 1 (7 - 1)).filter Nat.Prime, ℓ) := by
    rw [hprod]
    exact (hcop2.mul_right hcop3).mul_right hcop5
  rcases c3_toy_witness_of_mod_prime_coprime_primorial (C := 0) (by decide : Nat.Prime 7)
      (by omega) (by omega) (by omega) hcop with ⟨m, hm1, hm2, hm3, hm4⟩
  exact hno ⟨m, hm1, hm2, hm3, by omega⟩

lemma c3_toy_witness_of_mod_seven_eq_three {n : ℕ} (hn : 11 ≤ n)
    (h7 : n % 7 = 3) (h30 : n % 30 = 2 ∨ n % 30 = 14 ∨ n % 30 = 20) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hprod : (∏ ℓ ∈ (Finset.Icc 1 (7 - 1)).filter Nat.Prime, ℓ) = 2 * 3 * 5 := by decide
  have hcop2 : Nat.Coprime (n - n % 7) 2 :=
    Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
  have hcop3 : Nat.Coprime (n - n % 7) 3 :=
    Nat.Coprime.symm ((Nat.prime_three.coprime_iff_not_dvd).mpr (by omega))
  have hcop5 : Nat.Coprime (n - n % 7) 5 :=
    Nat.Coprime.symm (((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr (by omega))
  have hcop : Nat.Coprime (n - n % 7) (∏ ℓ ∈ (Finset.Icc 1 (7 - 1)).filter Nat.Prime, ℓ) := by
    rw [hprod]
    exact (hcop2.mul_right hcop3).mul_right hcop5
  rcases c3_toy_witness_of_mod_prime_coprime_primorial (C := 0) (by decide : Nat.Prime 7)
      (by omega) (by omega) (by omega) hcop with ⟨m, hm1, hm2, hm3, hm4⟩
  exact ⟨m, hm1, hm2, hm3, by omega⟩

lemma c3_toy_witness_of_mod_seven_eq_five {n : ℕ} (hn : 13 ≤ n)
    (h7 : n % 7 = 5) (h30 : n % 30 = 12 ∨ n % 30 = 18 ∨ n % 30 = 24) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hprod : (∏ ℓ ∈ (Finset.Icc 1 (7 - 1)).filter Nat.Prime, ℓ) = 2 * 3 * 5 := by decide
  have hcop2 : Nat.Coprime (n - n % 7) 2 :=
    Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
  have hcop3 : Nat.Coprime (n - n % 7) 3 :=
    Nat.Coprime.symm ((Nat.prime_three.coprime_iff_not_dvd).mpr (by omega))
  have hcop5 : Nat.Coprime (n - n % 7) 5 :=
    Nat.Coprime.symm (((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr (by omega))
  have hcop : Nat.Coprime (n - n % 7) (∏ ℓ ∈ (Finset.Icc 1 (7 - 1)).filter Nat.Prime, ℓ) := by
    rw [hprod]
    exact (hcop2.mul_right hcop3).mul_right hcop5
  rcases c3_toy_witness_of_mod_prime_coprime_primorial (C := 0) (by decide : Nat.Prime 7)
      (by omega) (by omega) (by omega) hcop with ⟨m, hm1, hm2, hm3, hm4⟩
  exact ⟨m, hm1, hm2, hm3, by omega⟩

lemma c3_no_witness_band_primes_card_eq_sum_fibers {n C B : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < B * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let L := (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < B * n)
    P.card = ∑ ℓ ∈ L, (P.filter (fun p => (n / p).minFac = ℓ)).card := by
  intro P L
  apply Finset.card_eq_sum_card_fiberwise
  intro p hp_mem
  have hp_mem' := Finset.mem_filter.mp hp_mem
  have hp_le_n : p ≤ n := (Finset.mem_Icc.mp hp_mem'.1).2
  rcases hp_mem'.2 with ⟨hp, hp_lo, hp_hi, hmod1, hmod2⟩
  have ⟨h4, hmin_lt⟩ :=
    c3_no_witness_band_prime_quotient_fourth_pow_lt_sharp hno hp hp_lo hp_hi hmod1 hmod2
  have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
  have hℓp : (n / p).minFac.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
  dsimp only
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hℓp.two_le, by omega⟩, hℓp, h4⟩

lemma c3_no_witness_upper_primes_card_eq_sum_fibers_sharp {n C : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let L := (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < 4 * n)
    P.card = ∑ ℓ ∈ L, (P.filter (fun p => (n / p).minFac = ℓ)).card := by
  intro P L
  apply Finset.card_eq_sum_card_fiberwise
  intro p hp_mem
  have hp_mem' := Finset.mem_filter.mp hp_mem
  have hp_le_n : p ≤ n := (Finset.mem_Icc.mp hp_mem'.1).2
  rcases hp_mem'.2 with ⟨hp, hp_lo, hp_hi, hmod1, hmod2⟩
  have ⟨h4, hmin_lt⟩ :=
    c3_no_witness_band_prime_quotient_fourth_pow_lt_sharp (B := 4) hno hp hp_lo hp_hi hmod1 hmod2
  have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
  have hℓp : (n / p).minFac.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
  dsimp only
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hℓp.two_le, by omega⟩, hℓp, h4⟩

lemma c3_no_witness_upper_primes_card_eq_sum_fibers {n C : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let L := (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < 16 * n)
    P.card = ∑ ℓ ∈ L, (P.filter (fun p => (n / p).minFac = ℓ)).card := by
  intro P L
  apply Finset.card_eq_sum_card_fiberwise
  intro p hp_mem
  have hp_mem' := Finset.mem_filter.mp hp_mem
  have hp_le_n : p ≤ n := (Finset.mem_Icc.mp hp_mem'.1).2
  rcases hp_mem'.2 with ⟨hp, hp_lo, hp_hi, hmod1, hmod2⟩
  have ⟨h4, hmin_lt⟩ :=
    c3_no_witness_upper_prime_quotient_fourth_pow_lt hno hp hp_lo hp_hi hmod1 hmod2
  have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
  have hℓp : (n / p).minFac.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
  dsimp only
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hℓp.two_le, by omega⟩, hℓp, h4⟩

lemma c3_no_witness_upper_fiber_card_le_sum_Ioc {n C ℓ : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let K := (Finset.Icc ℓ n).filter (fun k => n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n)
    (P.filter (fun p => (n / p).minFac = ℓ)).card ≤
      ∑ k ∈ K, ((Finset.Ioc (n / (ℓ * k + 1)) (n / (ℓ * k))).filter Nat.Prime).card := by
  intro P K
  set F := P.filter (fun p => (n / p).minFac = ℓ)
  have hmaps : ∀ p ∈ F, (n / p) / ℓ ∈ K := by
    intro p hpF
    have hpF' := Finset.mem_filter.mp hpF
    have hpP' := Finset.mem_filter.mp hpF'.1
    have hmin_eq : (n / p).minFac = ℓ := hpF'.2
    rcases hpP'.2 with ⟨hp, hp_lo, hp_hi, hmod1, hmod2⟩
    have ⟨_, hmin_lt⟩ :=
      c3_no_witness_band_prime_quotient_fourth_pow_lt_sharp (B := 4) hno hp hp_lo hp_hi hmod1 hmod2
    have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
    have hq_pos : 0 < n / p := lt_of_lt_of_le hp.pos hp_le_q
    have hq_not_prime : ¬ (n / p).Prime := by
      intro hq
      rw [hq.minFac_eq] at hmin_lt
      omega
    have hℓp : ℓ.Prime := by
      rw [← hmin_eq]
      exact Nat.minFac_prime (by have := hp.two_le; omega)
    have hℓ_dvd : ℓ ∣ n / p := by
      rw [← hmin_eq]
      exact Nat.minFac_dvd (n / p)
    have hmul_eq : ℓ * ((n / p) / ℓ) = n / p := Nat.mul_div_cancel' hℓ_dvd
    have hsq : ℓ * ℓ ≤ n / p := by
      have h1 := Nat.minFac_sq_le_self hq_pos hq_not_prime
      rw [hmin_eq, sq] at h1
      exact h1
    have hℓ_le_k : ℓ ≤ (n / p) / ℓ := by
      have : ℓ * ℓ ≤ ℓ * ((n / p) / ℓ) := by omega
      exact Nat.le_of_mul_le_mul_left this hℓp.pos
    have hk_le_n : (n / p) / ℓ ≤ n := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hp_hi
    have hlo : n < (ℓ * ((n / p) / ℓ)) * (ℓ * ((n / p) / ℓ) + 1) := by
      rw [hmul_eq]
      exact c3_lt_div_mul_div_succ_of_sq_lt hp.pos hp_hi
    have hhi : (ℓ * ((n / p) / ℓ)) ^ 2 < 4 * n := by
      rw [hmul_eq]
      exact c3_div_sq_lt_mul_of_lt_mul_sq hp.pos hn_pos hp_lo
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ_le_k, hk_le_n⟩, hlo, hhi⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_le_sum
  intro k _hk
  apply Finset.card_le_card
  intro p hp_mem
  have hp_mem' := Finset.mem_filter.mp hp_mem
  have hpF' := Finset.mem_filter.mp hp_mem'.1
  have hpP' := Finset.mem_filter.mp hpF'.1
  have hp : p.Prime := hpP'.2.1
  have hp_hi : p * p < n := hpP'.2.2.2.1
  have hmin_eq : (n / p).minFac = ℓ := hpF'.2
  have hk_eq : (n / p) / ℓ = k := hp_mem'.2
  have hℓ_dvd : ℓ ∣ n / p := by
    rw [← hmin_eq]
    exact Nat.minFac_dvd (n / p)
  have hdiv : n / p = ℓ * k := by
    rw [← hk_eq]
    exact (Nat.mul_div_cancel' hℓ_dvd).symm
  have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
  have hq_pos : 0 < ℓ * k := by
    rw [← hdiv]
    exact lt_of_lt_of_le hp.pos hp_le_q
  have hIoc := (c3_div_eq_iff_mem_Ioc hp.pos hq_pos).mp hdiv
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hIoc, hp⟩

lemma c3_no_witness_upper_primes_card_le_double_sum {n C : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let L := (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < 4 * n)
    P.card ≤ ∑ ℓ ∈ L,
      ∑ k ∈ (Finset.Icc ℓ n).filter (fun k => n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n),
        ((Finset.Ioc (n / (ℓ * k + 1)) (n / (ℓ * k))).filter Nat.Prime).card := by
  intro P L
  rw [c3_no_witness_upper_primes_card_eq_sum_fibers_sharp hno]
  apply Finset.sum_le_sum
  intro ℓ _hℓ
  exact c3_no_witness_upper_fiber_card_le_sum_Ioc hno

lemma c3_exists_witness_of_upper_primes_gt_double_sum {n C : ℕ}
    (hgt :
      ∑ ℓ ∈ (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < 4 * n),
        ∑ k ∈ (Finset.Icc ℓ n).filter (fun k => n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n),
          ((Finset.Ioc (n / (ℓ * k + 1)) (n / (ℓ * k))).filter Nat.Prime).card <
      ((Finset.Icc 1 n).filter (fun p =>
        p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)).card) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac := by
  by_contra hno
  have hle := c3_no_witness_upper_primes_card_le_double_sum (n := n) (C := C) hno
  omega

lemma c3_no_witness_upper_fiber_card_le_sum_Ioc_rough {n C ℓ : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let K := (Finset.Icc ℓ n).filter (fun k =>
      n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n ∧ ℓ ≤ k.minFac)
    (P.filter (fun p => (n / p).minFac = ℓ)).card ≤
      ∑ k ∈ K, ((Finset.Ioc (n / (ℓ * k + 1)) (n / (ℓ * k))).filter Nat.Prime).card := by
  intro P K
  set F := P.filter (fun p => (n / p).minFac = ℓ)
  have hmaps : ∀ p ∈ F, (n / p) / ℓ ∈ K := by
    intro p hpF
    have hpF' := Finset.mem_filter.mp hpF
    have hpP' := Finset.mem_filter.mp hpF'.1
    have hmin_eq : (n / p).minFac = ℓ := hpF'.2
    rcases hpP'.2 with ⟨hp, hp_lo, hp_hi, hmod1, hmod2⟩
    have ⟨_, hmin_lt⟩ :=
      c3_no_witness_band_prime_quotient_fourth_pow_lt_sharp (B := 4) hno hp hp_lo hp_hi hmod1 hmod2
    have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
    have hq_pos : 0 < n / p := lt_of_lt_of_le hp.pos hp_le_q
    have hq_not_prime : ¬ (n / p).Prime := by
      intro hq
      rw [hq.minFac_eq] at hmin_lt
      omega
    have hℓp : ℓ.Prime := by
      rw [← hmin_eq]
      exact Nat.minFac_prime (by have := hp.two_le; omega)
    have hℓ_dvd : ℓ ∣ n / p := by
      rw [← hmin_eq]
      exact Nat.minFac_dvd (n / p)
    have hmul_eq : ℓ * ((n / p) / ℓ) = n / p := Nat.mul_div_cancel' hℓ_dvd
    have hsq : ℓ * ℓ ≤ n / p := by
      have h1 := Nat.minFac_sq_le_self hq_pos hq_not_prime
      rw [hmin_eq, sq] at h1
      exact h1
    have hℓ_le_k : ℓ ≤ (n / p) / ℓ := by
      have : ℓ * ℓ ≤ ℓ * ((n / p) / ℓ) := by omega
      exact Nat.le_of_mul_le_mul_left this hℓp.pos
    have hk_le_n : (n / p) / ℓ ≤ n := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hp_hi
    have hlo : n < (ℓ * ((n / p) / ℓ)) * (ℓ * ((n / p) / ℓ) + 1) := by
      rw [hmul_eq]
      exact c3_lt_div_mul_div_succ_of_sq_lt hp.pos hp_hi
    have hhi : (ℓ * ((n / p) / ℓ)) ^ 2 < 4 * n := by
      rw [hmul_eq]
      exact c3_div_sq_lt_mul_of_lt_mul_sq hp.pos hn_pos hp_lo
    have hk_min_prime : ((n / p) / ℓ).minFac.Prime :=
      Nat.minFac_prime (by have := hℓp.two_le; omega)
    have hℓ_le_min : ℓ ≤ ((n / p) / ℓ).minFac := by
      have hdvd1 : ((n / p) / ℓ).minFac ∣ (n / p) / ℓ := Nat.minFac_dvd ((n / p) / ℓ)
      have hdvd2 : (n / p) / ℓ ∣ n / p := ⟨ℓ, by rw [mul_comm]; exact hmul_eq.symm⟩
      have hle : (n / p).minFac ≤ ((n / p) / ℓ).minFac :=
        Nat.minFac_le_of_dvd hk_min_prime.two_le (dvd_trans hdvd1 hdvd2)
      rwa [hmin_eq] at hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ_le_k, hk_le_n⟩, hlo, hhi, hℓ_le_min⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_le_sum
  intro k _hk
  apply Finset.card_le_card
  intro p hp_mem
  have hp_mem' := Finset.mem_filter.mp hp_mem
  have hpF' := Finset.mem_filter.mp hp_mem'.1
  have hpP' := Finset.mem_filter.mp hpF'.1
  have hp : p.Prime := hpP'.2.1
  have hp_hi : p * p < n := hpP'.2.2.2.1
  have hmin_eq : (n / p).minFac = ℓ := hpF'.2
  have hk_eq : (n / p) / ℓ = k := hp_mem'.2
  have hℓ_dvd : ℓ ∣ n / p := by
    rw [← hmin_eq]
    exact Nat.minFac_dvd (n / p)
  have hdiv : n / p = ℓ * k := by
    rw [← hk_eq]
    exact (Nat.mul_div_cancel' hℓ_dvd).symm
  have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
  have hq_pos : 0 < ℓ * k := by
    rw [← hdiv]
    exact lt_of_lt_of_le hp.pos hp_le_q
  have hIoc := (c3_div_eq_iff_mem_Ioc hp.pos hq_pos).mp hdiv
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hIoc, hp⟩

lemma c3_no_witness_upper_primes_card_le_double_sum_rough {n C : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let L := (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < 4 * n)
    P.card ≤ ∑ ℓ ∈ L,
      ∑ k ∈ (Finset.Icc ℓ n).filter (fun k =>
        n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n ∧ ℓ ≤ k.minFac),
        ((Finset.Ioc (n / (ℓ * k + 1)) (n / (ℓ * k))).filter Nat.Prime).card := by
  intro P L
  rw [c3_no_witness_upper_primes_card_eq_sum_fibers_sharp hno]
  apply Finset.sum_le_sum
  intro ℓ _hℓ
  exact c3_no_witness_upper_fiber_card_le_sum_Ioc_rough hno

lemma c3_no_witness_upper_fiber_card_le_rough {n C ℓ : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let K := (Finset.Icc ℓ n).filter (fun k =>
      n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n ∧ ℓ ≤ k.minFac)
    (P.filter (fun p => (n / p).minFac = ℓ)).card ≤ K.card := by
  intro P K
  set F := P.filter (fun p => (n / p).minFac = ℓ)
  have hmaps : ∀ p ∈ F, (n / p) / ℓ ∈ K := by
    intro p hpF
    have hpF' := Finset.mem_filter.mp hpF
    have hpP' := Finset.mem_filter.mp hpF'.1
    have hmin_eq : (n / p).minFac = ℓ := hpF'.2
    rcases hpP'.2 with ⟨hp, hp_lo, hp_hi, hmod1, hmod2⟩
    have ⟨_, hmin_lt⟩ :=
      c3_no_witness_band_prime_quotient_fourth_pow_lt_sharp (B := 4) hno hp hp_lo hp_hi hmod1 hmod2
    have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
    have hq_pos : 0 < n / p := lt_of_lt_of_le hp.pos hp_le_q
    have hq_not_prime : ¬ (n / p).Prime := by
      intro hq
      rw [hq.minFac_eq] at hmin_lt
      omega
    have hℓp : ℓ.Prime := by
      rw [← hmin_eq]
      exact Nat.minFac_prime (by have := hp.two_le; omega)
    have hℓ_dvd : ℓ ∣ n / p := by
      rw [← hmin_eq]
      exact Nat.minFac_dvd (n / p)
    have hmul_eq : ℓ * ((n / p) / ℓ) = n / p := Nat.mul_div_cancel' hℓ_dvd
    have hsq : ℓ * ℓ ≤ n / p := by
      have h1 := Nat.minFac_sq_le_self hq_pos hq_not_prime
      rw [hmin_eq, sq] at h1
      exact h1
    have hℓ_le_k : ℓ ≤ (n / p) / ℓ := by
      have : ℓ * ℓ ≤ ℓ * ((n / p) / ℓ) := by omega
      exact Nat.le_of_mul_le_mul_left this hℓp.pos
    have hk_le_n : (n / p) / ℓ ≤ n := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hp_hi
    have hlo : n < (ℓ * ((n / p) / ℓ)) * (ℓ * ((n / p) / ℓ) + 1) := by
      rw [hmul_eq]
      exact c3_lt_div_mul_div_succ_of_sq_lt hp.pos hp_hi
    have hhi : (ℓ * ((n / p) / ℓ)) ^ 2 < 4 * n := by
      rw [hmul_eq]
      exact c3_div_sq_lt_mul_of_lt_mul_sq hp.pos hn_pos hp_lo
    have hk_min_prime : ((n / p) / ℓ).minFac.Prime :=
      Nat.minFac_prime (by have := hℓp.two_le; omega)
    have hℓ_le_min : ℓ ≤ ((n / p) / ℓ).minFac := by
      have hdvd1 : ((n / p) / ℓ).minFac ∣ (n / p) / ℓ := Nat.minFac_dvd ((n / p) / ℓ)
      have hdvd2 : (n / p) / ℓ ∣ n / p := ⟨ℓ, by rw [mul_comm]; exact hmul_eq.symm⟩
      have hle : (n / p).minFac ≤ ((n / p) / ℓ).minFac :=
        Nat.minFac_le_of_dvd hk_min_prime.two_le (dvd_trans hdvd1 hdvd2)
      rwa [hmin_eq] at hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ_le_k, hk_le_n⟩, hlo, hhi, hℓ_le_min⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hcardK : K.card = ∑ _k ∈ K, 1 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcardK]
  apply Finset.sum_le_sum
  intro k _hk
  apply Finset.card_le_one.mpr
  intro p₁ hp₁ p₂ hp₂
  have hp₁' := Finset.mem_filter.mp hp₁
  have hp₂' := Finset.mem_filter.mp hp₂
  have hp₁F := Finset.mem_filter.mp hp₁'.1
  have hp₂F := Finset.mem_filter.mp hp₂'.1
  have hp₁P := Finset.mem_filter.mp hp₁F.1
  have hp₂P := Finset.mem_filter.mp hp₂F.1
  have hdvd₁ : ℓ ∣ n / p₁ := by
    rw [← hp₁F.2]
    exact Nat.minFac_dvd (n / p₁)
  have hdvd₂ : ℓ ∣ n / p₂ := by
    rw [← hp₂F.2]
    exact Nat.minFac_dvd (n / p₂)
  have hdiv_eq : n / p₁ = n / p₂ := by
    have h1 : ℓ * k = n / p₁ := by
      rw [← hp₁'.2]
      exact Nat.mul_div_cancel' hdvd₁
    have h2 : ℓ * k = n / p₂ := by
      rw [← hp₂'.2]
      exact Nat.mul_div_cancel' hdvd₂
    omega
  exact c3_div_inj_on_sq_lt hp₁P.2.1.pos hp₂P.2.1.pos hp₁P.2.2.2.1 hp₂P.2.2.2.1 hdiv_eq

lemma c3_no_witness_upper_primes_card_le_sum_rough {n C : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let L := (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < 4 * n)
    P.card ≤ ∑ ℓ ∈ L,
      ((Finset.Icc ℓ n).filter (fun k =>
        n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n ∧ ℓ ≤ k.minFac)).card := by
  intro P L
  rw [c3_no_witness_upper_primes_card_eq_sum_fibers_sharp hno]
  apply Finset.sum_le_sum
  intro ℓ _hℓ
  exact c3_no_witness_upper_fiber_card_le_rough hno

lemma c3_no_witness_upper_fiber_card_le_prime_quot {n C ℓ : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let K := (Finset.Icc ℓ n).filter (fun k =>
      n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n ∧ ℓ ≤ k.minFac ∧
      (n / (ℓ * k)).Prime ∧ ¬ (n / (ℓ * k)) ∣ n)
    (P.filter (fun p => (n / p).minFac = ℓ)).card ≤ K.card := by
  intro P K
  set F := P.filter (fun p => (n / p).minFac = ℓ)
  have hmaps : ∀ p ∈ F, (n / p) / ℓ ∈ K := by
    intro p hpF
    have hpF' := Finset.mem_filter.mp hpF
    have hpP' := Finset.mem_filter.mp hpF'.1
    have hmin_eq : (n / p).minFac = ℓ := hpF'.2
    rcases hpP'.2 with ⟨hp, hp_lo, hp_hi, hmod1, hmod2⟩
    have ⟨_, hmin_lt⟩ :=
      c3_no_witness_band_prime_quotient_fourth_pow_lt_sharp (B := 4) hno hp hp_lo hp_hi hmod1 hmod2
    have hp_le_q : p ≤ n / p := c3_le_div_of_mul_lt hp.pos hp_hi
    have hq_pos : 0 < n / p := lt_of_lt_of_le hp.pos hp_le_q
    have hq_not_prime : ¬ (n / p).Prime := by
      intro hq
      rw [hq.minFac_eq] at hmin_lt
      omega
    have hℓp : ℓ.Prime := by
      rw [← hmin_eq]
      exact Nat.minFac_prime (by have := hp.two_le; omega)
    have hℓ_dvd : ℓ ∣ n / p := by
      rw [← hmin_eq]
      exact Nat.minFac_dvd (n / p)
    have hmul_eq : ℓ * ((n / p) / ℓ) = n / p := Nat.mul_div_cancel' hℓ_dvd
    have hsq : ℓ * ℓ ≤ n / p := by
      have h1 := Nat.minFac_sq_le_self hq_pos hq_not_prime
      rw [hmin_eq, sq] at h1
      exact h1
    have hℓ_le_k : ℓ ≤ (n / p) / ℓ := by
      have : ℓ * ℓ ≤ ℓ * ((n / p) / ℓ) := by omega
      exact Nat.le_of_mul_le_mul_left this hℓp.pos
    have hk_le_n : (n / p) / ℓ ≤ n := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hp_hi
    have hlo : n < (ℓ * ((n / p) / ℓ)) * (ℓ * ((n / p) / ℓ) + 1) := by
      rw [hmul_eq]
      exact c3_lt_div_mul_div_succ_of_sq_lt hp.pos hp_hi
    have hhi : (ℓ * ((n / p) / ℓ)) ^ 2 < 4 * n := by
      rw [hmul_eq]
      exact c3_div_sq_lt_mul_of_lt_mul_sq hp.pos hn_pos hp_lo
    have hk_min_prime : ((n / p) / ℓ).minFac.Prime :=
      Nat.minFac_prime (by have := hℓp.two_le; omega)
    have hℓ_le_min : ℓ ≤ ((n / p) / ℓ).minFac := by
      have hdvd1 : ((n / p) / ℓ).minFac ∣ (n / p) / ℓ := Nat.minFac_dvd ((n / p) / ℓ)
      have hdvd2 : (n / p) / ℓ ∣ n / p := ⟨ℓ, by rw [mul_comm]; exact hmul_eq.symm⟩
      have hle : (n / p).minFac ≤ ((n / p) / ℓ).minFac :=
        Nat.minFac_le_of_dvd hk_min_prime.two_le (dvd_trans hdvd1 hdvd2)
      rwa [hmin_eq] at hle
    have hdiv_self : n / (ℓ * ((n / p) / ℓ)) = p := by
      rw [hmul_eq]
      exact c3_div_div_eq_self_of_sq_lt hp.pos hp_hi
    have hp_ndvd : ¬ p ∣ n := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hℓ_le_k, hk_le_n⟩, hlo, hhi, hℓ_le_min,
        by rw [hdiv_self]; exact hp, by rw [hdiv_self]; exact hp_ndvd⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hcardK : K.card = ∑ _k ∈ K, 1 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcardK]
  apply Finset.sum_le_sum
  intro k _hk
  apply Finset.card_le_one.mpr
  intro p₁ hp₁ p₂ hp₂
  have hp₁' := Finset.mem_filter.mp hp₁
  have hp₂' := Finset.mem_filter.mp hp₂
  have hp₁F := Finset.mem_filter.mp hp₁'.1
  have hp₂F := Finset.mem_filter.mp hp₂'.1
  have hp₁P := Finset.mem_filter.mp hp₁F.1
  have hp₂P := Finset.mem_filter.mp hp₂F.1
  have hdvd₁ : ℓ ∣ n / p₁ := by
    rw [← hp₁F.2]
    exact Nat.minFac_dvd (n / p₁)
  have hdvd₂ : ℓ ∣ n / p₂ := by
    rw [← hp₂F.2]
    exact Nat.minFac_dvd (n / p₂)
  have hdiv_eq : n / p₁ = n / p₂ := by
    have h1 : ℓ * k = n / p₁ := by
      rw [← hp₁'.2]
      exact Nat.mul_div_cancel' hdvd₁
    have h2 : ℓ * k = n / p₂ := by
      rw [← hp₂'.2]
      exact Nat.mul_div_cancel' hdvd₂
    omega
  exact c3_div_inj_on_sq_lt hp₁P.2.1.pos hp₂P.2.1.pos hp₁P.2.2.2.1 hp₂P.2.2.2.1 hdiv_eq

lemma c3_no_witness_upper_primes_card_le_sum_prime_quot {n C : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n + C < m + m.minFac) :
    let P := (Finset.Icc 1 n).filter (fun p =>
      p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + C < p)
    let L := (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < 4 * n)
    P.card ≤ ∑ ℓ ∈ L,
      ((Finset.Icc ℓ n).filter (fun k =>
        n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n ∧ ℓ ≤ k.minFac ∧
        (n / (ℓ * k)).Prime ∧ ¬ (n / (ℓ * k)) ∣ n)).card := by
  intro P L
  rw [c3_no_witness_upper_primes_card_eq_sum_fibers_sharp hno]
  apply Finset.sum_le_sum
  intro ℓ _hℓ
  exact c3_no_witness_upper_fiber_card_le_prime_quot hno

lemma c3_eventually_lt_sSup_of_eventually_upper_primes_gt_double_sum
    (h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ∑ ℓ ∈ (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < 4 * n),
        ∑ k ∈ (Finset.Icc ℓ n).filter (fun k => n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n),
          ((Finset.Ioc (n / (ℓ * k + 1)) (n / (ℓ * k))).filter Nat.Prime).card <
      ((Finset.Icc 1 n).filter (fun p =>
        p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p < p)).card) :
    ∀ᶠ n : ℕ in Filter.atTop,
      n < sSup {k : ℕ | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  refine h_ev.mono ?_
  intro n hgt
  rw [c4_lt_sSup_witness_set_iff]
  have hgt0 :
      ∑ ℓ ∈ (Finset.Icc 2 n).filter (fun ℓ => ℓ.Prime ∧ ℓ ^ 4 < 4 * n),
        ∑ k ∈ (Finset.Icc ℓ n).filter (fun k => n < (ℓ * k) * (ℓ * k + 1) ∧ (ℓ * k) ^ 2 < 4 * n),
          ((Finset.Ioc (n / (ℓ * k + 1)) (n / (ℓ * k))).filter Nat.Prime).card <
      ((Finset.Icc 1 n).filter (fun p =>
        p.Prime ∧ n < 4 * (p * p) ∧ p * p < n ∧ 1 ≤ n % p ∧ n % p + 0 < p)).card := by
    simpa only [add_zero] using hgt
  rcases c3_exists_witness_of_upper_primes_gt_double_sum (C := 0) hgt0 with
    ⟨m, hm1, hm2, hm3, hm4⟩
  exact ⟨m, hm1, hm2, hm3, by omega⟩

lemma c3_card_Ioc_primes_eq_primeCounting_sub {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card =
    Nat.primeCounting b - Nat.primeCounting a := by
  have hunion : Finset.range (b + 1) = Finset.range (a + 1) ∪ Finset.Ioc a b := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range (a + 1)) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Ioc] at hx2
    omega
  have hcard :
      ((Finset.range (b + 1)).filter Nat.Prime).card =
      ((Finset.range (a + 1)).filter Nat.Prime).card +
      ((Finset.Ioc a b).filter Nat.Prime).card := by
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hpb : Nat.primeCounting b = ((Finset.range (b + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hpa : Nat.primeCounting a = ((Finset.range (a + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  omega

lemma c3_upper_band_primes_eq_primeCounting_sub {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun p => p.Prime ∧ n < 4 * (p * p) ∧ p * p < n)).card =
    Nat.primeCounting (n - 1).sqrt - Nat.primeCounting (n / 4).sqrt := by
  have hab : (n / 4).sqrt ≤ (n - 1).sqrt := Nat.sqrt_le_sqrt (by omega)
  rw [← c3_card_Ioc_primes_eq_primeCounting_sub hab]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨_, hp, hlo, hhi⟩
    have hhi' : p ≤ (n - 1).sqrt := Nat.le_sqrt.mpr (by omega)
    have hlo' : (n / 4).sqrt < p := by
      by_contra hle
      have h1 : p ≤ (n / 4).sqrt := by omega
      have h2 : p * p ≤ n / 4 := Nat.le_sqrt.mp h1
      omega
    exact ⟨⟨hlo', hhi'⟩, hp⟩
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    have hhi' : p * p < n := by
      have h1 : p * p ≤ n - 1 := Nat.le_sqrt.mp hhi
      omega
    have hlo' : n < 4 * (p * p) := by
      have h1 : n / 4 < p * p := by
        by_contra hle
        have h2 : p ≤ (n / 4).sqrt := Nat.le_sqrt.mpr (by omega)
        omega
      omega
    have hp_le_n : p ≤ n := le_trans hhi (le_trans (Nat.sqrt_le_self (n - 1)) (by omega))
    exact ⟨⟨hp.one_le, hp_le_n⟩, hp, hlo', hhi'⟩

lemma c4_exists_witness_of_rough_gt_primes {n H : ℕ}
    (hH : 1 ≤ H) (h2H : 2 * H ≤ n)
    (hgt : ((Finset.Ioo (n - H) n).filter Nat.Prime).card <
           ((Finset.Ioo (n - H) n).filter (fun m => H < m.minFac)).card) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hex : ∃ m ∈ (Finset.Ioo (n - H) n).filter (fun m => H < m.minFac),
      m ∉ (Finset.Ioo (n - H) n).filter Nat.Prime := by
    by_contra hall
    push_neg at hall
    exact Nat.not_lt.mpr (Finset.card_le_card hall) hgt
  rcases hex with ⟨m, hmR, hmP⟩
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hmR hmP
  rcases hmR with ⟨⟨hlo, hhi⟩, hmin⟩
  have hm_np : ¬ m.Prime := fun hp => hmP ⟨⟨hlo, hhi⟩, hp⟩
  exact ⟨m, hhi, hm_np, by omega, by omega⟩

lemma c4_exists_witness_of_Ico_rough_gt_primes {n H : ℕ}
    (hH : 1 ≤ H) (h2H : 2 * H ≤ n)
    (hgt : ((Finset.Ico (n - H) n).filter Nat.Prime).card <
           ((Finset.Ico (n - H) n).filter (fun m => H < m.minFac)).card) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hex : ∃ m ∈ (Finset.Ico (n - H) n).filter (fun m => H < m.minFac),
      m ∉ (Finset.Ico (n - H) n).filter Nat.Prime := by
    by_contra hall
    push Not at hall
    exact Nat.not_lt.mpr (Finset.card_le_card hall) hgt
  rcases hex with ⟨m, hmR, hmP⟩
  simp only [Finset.mem_filter, Finset.mem_Ico] at hmR hmP
  rcases hmR with ⟨⟨hlo, hhi⟩, hmin⟩
  have hm_np : ¬ m.Prime := fun hp => hmP ⟨⟨hlo, hhi⟩, hp⟩
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm_eq : m = 0 ∨ m = 1 := by omega
    rcases hm_eq with rfl | rfl
    · omega
    · simp at hmin; omega
  exact ⟨m, hhi, hm_np, hm_gt1, by omega⟩

lemma c4_no_witness_Ico_rough_eq_primes {n H : ℕ}
    (hH : 1 ≤ H) (h2H : 2 * H + 1 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (Finset.Ico (n - H) n).filter (fun m => H < m.minFac) =
    (Finset.Ico (n - H) n).filter Nat.Prime := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hmin⟩
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    by_contra hnp
    exact hno ⟨m, hhi, hnp, by omega, by omega⟩
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [hp.minFac_eq]
    omega

lemma c4_exists_witness_of_Ico_rough_gt_primeCounting_sub {n H : ℕ}
    (hH : 1 ≤ H) (h2H : 2 * H ≤ n)
    (hgt : Nat.primeCounting (n - 1) - Nat.primeCounting (n - H - 1) <
           ((Finset.Ico (n - H) n).filter (fun m => H < m.minFac)).card) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  apply c4_exists_witness_of_Ico_rough_gt_primes hH h2H
  have hIco : Finset.Ico (n - H) n = Finset.Ioc (n - H - 1) (n - 1) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hcard : ((Finset.Ico (n - H) n).filter Nat.Prime).card =
      Nat.primeCounting (n - 1) - Nat.primeCounting (n - H - 1) := by
    rw [hIco, c3_card_Ioc_primes_eq_primeCounting_sub (by omega)]
  rw [hcard]
  exact hgt

lemma c4_no_witness_Ico_rough_card_eq_primeCounting_sub {n H : ℕ}
    (hH : 1 ≤ H) (h2H : 2 * H + 1 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    ((Finset.Ico (n - H) n).filter (fun m => H < m.minFac)).card =
    Nat.primeCounting (n - 1) - Nat.primeCounting (n - H - 1) := by
  rw [c4_no_witness_Ico_rough_eq_primes hH h2H hno]
  have hIco : Finset.Ico (n - H) n = Finset.Ioc (n - H - 1) (n - 1) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hIco, c3_card_Ioc_primes_eq_primeCounting_sub (by omega)]

lemma c4_Ico_minFac_le_eq_biUnion_dvd {n H : ℕ} (hH : 1 ≤ H) (hHn : H + 2 ≤ n) :
    (Finset.Ico (n - H) n).filter (fun m => m.minFac ≤ H) =
    ((Finset.Icc 2 H).filter Nat.Prime).biUnion
      (fun p => (Finset.Ico (n - H) n).filter (fun m => p ∣ m)) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hmin⟩
    have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
    exact ⟨m.minFac, ⟨⟨hmp.two_le, hmin⟩, hmp⟩, ⟨hlo, hhi⟩, Nat.minFac_dvd m⟩
  · rintro ⟨p, ⟨⟨_, hpH⟩, hp⟩, ⟨hlo, hhi⟩, hdvd⟩
    exact ⟨⟨hlo, hhi⟩, le_trans (Nat.minFac_le_of_dvd hp.two_le hdvd) hpH⟩

lemma c4_exists_witness_iff_exists_Ico_rough_gt_primeCounting_sub {n : ℕ} (hn : 4 ≤ n) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    ∃ H ∈ Finset.Icc 1 n.sqrt,
      Nat.primeCounting (n - 1) - Nat.primeCounting (n - H - 1) <
      ((Finset.Ico (n - H) n).filter (fun m => H < m.minFac)).card := by
  constructor
  · rintro ⟨m, hm_lt, hm_np, hm_gt1, hm_add⟩
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm_np
    have hmf_le : m.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
    have h2sqrt : 2 * n.sqrt ≤ n := by
      have hle : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
      nlinarith
    set H := n - m with hH_def
    have hH_mem : H ∈ Finset.Icc 1 n.sqrt := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2H : 2 * H < n := by omega
    refine ⟨H, hH_mem, ?_⟩
    have hIco : Finset.Ico (n - H) n = Finset.Ioc (n - H - 1) (n - 1) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    have hpc : ((Finset.Ico (n - H) n).filter Nat.Prime).card =
        Nat.primeCounting (n - 1) - Nat.primeCounting (n - H - 1) := by
      rw [hIco, c3_card_Ioc_primes_eq_primeCounting_sub (by omega)]
    rw [← hpc]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨m, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, hm_lt⟩, by omega⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        exact fun h => hm_np h.2
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rw [hx.2.minFac_eq]
      omega
  · rintro ⟨H, hH_mem, hgt⟩
    simp only [Finset.mem_Icc] at hH_mem
    have h2sqrt : 2 * n.sqrt ≤ n := by
      have hle : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
      nlinarith
    have hIco : Finset.Ico (n - H) n = Finset.Ioc (n - H - 1) (n - 1) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    have hpc : ((Finset.Ico (n - H) n).filter Nat.Prime).card =
        Nat.primeCounting (n - 1) - Nat.primeCounting (n - H - 1) := by
      rw [hIco, c3_card_Ioc_primes_eq_primeCounting_sub (by omega)]
    rw [← hpc] at hgt
    have hex : ∃ m ∈ (Finset.Ico (n - H) n).filter (fun m => H < m.minFac),
        m ∉ (Finset.Ico (n - H) n).filter Nat.Prime := by
      by_contra hall
      push Not at hall
      exact Nat.not_lt.mpr (Finset.card_le_card hall) hgt
    rcases hex with ⟨m, hmR, hmP⟩
    simp only [Finset.mem_filter, Finset.mem_Ico] at hmR hmP
    rcases hmR with ⟨⟨hlo, hhi⟩, hmin⟩
    have hm_np : ¬ m.Prime := fun hp => hmP ⟨⟨hlo, hhi⟩, hp⟩
    have hm_gt1 : 1 < m := by
      by_contra hle
      have hm_eq : m = 0 ∨ m = 1 := by omega
      rcases hm_eq with rfl | rfl
      · omega
      · simp at hmin; omega
    exact ⟨m, hhi, hm_np, hm_gt1, by omega⟩

lemma c4_no_witness_iff_shift_sieve_subset_primes {n : ℕ} (hn : 4 ≤ n) :
    (¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    ∀ k ∈ Finset.Icc 1 n.sqrt, k < (n - k).minFac → (n - k).Prime := by
  constructor
  · intro hno k hk hmin
    simp only [Finset.mem_Icc] at hk
    have hsqrt : n.sqrt ≤ n - 2 := by
      by_contra h
      have h1 : n - 1 ≤ n.sqrt := by omega
      have h2 : (n - 1) * (n - 1) ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h1 h1
      have h3 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
      have h4 : n - 1 + 1 = n := by omega
      nlinarith
    by_contra hnp
    exact hno ⟨n - k, by omega, hnp, by omega, by omega⟩
  · intro hall ⟨m, hm_lt, hm_np, hm_gt1, hm_add⟩
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm_np
    have hmf_le : m.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
    have hk_mem : n - m ∈ Finset.Icc 1 n.sqrt := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsub : n - (n - m) = m := by omega
    have hk_min : n - m < (n - (n - m)).minFac := by rw [hsub]; omega
    have hp : (n - (n - m)).Prime := hall (n - m) hk_mem hk_min
    rw [hsub] at hp
    exact hm_np hp

lemma c4_no_witness_iff_forall_le_sqrt_prime_or_exists_prime_dvd_le {n : ℕ} (hn : 4 ≤ n) :
    (¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    ∀ k ∈ Finset.Icc 1 n.sqrt, (n - k).Prime ∨ ∃ p ≤ k, p.Prime ∧ p ∣ (n - k) := by
  rw [c4_no_witness_iff_shift_sieve_subset_primes hn]
  have hsqrt : n.sqrt ≤ n - 2 := by
    by_contra h
    have h1 : n - 1 ≤ n.sqrt := by omega
    have h2 : (n - 1) * (n - 1) ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h1 h1
    have h3 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
    have h4 : n - 1 + 1 = n := by omega
    nlinarith
  constructor
  · intro hall k hk
    by_cases hlt : k < (n - k).minFac
    · exact Or.inl (hall k hk hlt)
    · right
      simp only [Finset.mem_Icc] at hk
      exact ⟨(n - k).minFac, by omega, Nat.minFac_prime (by omega), Nat.minFac_dvd (n - k)⟩
  · intro hall k hk hlt
    rcases hall k hk with hp | ⟨p, hp_le, hp, hdvd⟩
    · exact hp
    · have hmin_le : (n - k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hdvd
      omega

lemma c4_exists_witness_of_coprime_factorial_not_prime {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (hcop : Nat.Coprime (n - k) k.factorial) (hnp : ¬ (n - k).Prime) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  refine ⟨n - k, by omega, hnp, by omega, ?_⟩
  have hmp : (n - k).minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd1 : (n - k).minFac ∣ (n - k) := Nat.minFac_dvd (n - k)
  have hgt_k : k < (n - k).minFac := by
    by_contra hle
    have hdvd2 : (n - k).minFac ∣ k.factorial := Nat.dvd_factorial hmp.pos (by omega)
    have hle1 : (n - k).minFac ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hdvd1 hdvd2
    have h1 := Nat.le_of_dvd (by omega) hle1
    have h2 := hmp.two_le
    omega
  omega

lemma c4_exists_witness_iff_exists_coprime_factorial_not_prime {n : ℕ} (hn : 4 ≤ n) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    ∃ k ∈ Finset.Icc 1 n.sqrt, Nat.Coprime (n - k) k.factorial ∧ ¬ (n - k).Prime := by
  constructor
  · intro hw
    by_contra hall
    push Not at hall
    have hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
      rw [c4_no_witness_iff_shift_sieve_subset_primes hn]
      intro k hk hlt
      apply hall k hk
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set d := Nat.gcd (n - k) k.factorial
      have hsqrt : n.sqrt ≤ n - 2 := by
        by_contra h
        have h1 : n - 1 ≤ n.sqrt := by omega
        have h2 : (n - 1) * (n - 1) ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h1 h1
        have h3 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
        have h4 : n - 1 + 1 = n := by omega
        nlinarith
      simp only [Finset.mem_Icc] at hk
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
      have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd_d : d.minFac ∣ d := Nat.minFac_dvd d
      have hdvd_nk : d.minFac ∣ (n - k) := dvd_trans hdvd_d (Nat.gcd_dvd_left _ _)
      have hdvd_f : d.minFac ∣ k.factorial := dvd_trans hdvd_d (Nat.gcd_dvd_right _ _)
      have hle_k : d.minFac ≤ k := (hp.dvd_factorial).mp hdvd_f
      have hmin_le : (n - k).minFac ≤ d.minFac := Nat.minFac_le_of_dvd hp.two_le hdvd_nk
      omega
    exact hno hw
  · rintro ⟨k, hk, hcop, hnp⟩
    simp only [Finset.mem_Icc] at hk
    have hsqrt : n.sqrt ≤ n - 2 := by
      by_contra h
      have h1 : n - 1 ≤ n.sqrt := by omega
      have h2 : (n - 1) * (n - 1) ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h1 h1
      have h3 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
      have h4 : n - 1 + 1 = n := by omega
      nlinarith
    exact c4_exists_witness_of_coprime_factorial_not_prime hk.1 (by omega) hcop hnp

lemma c4_no_witness_sub_least_nondiv_prime {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hp_lt : p + 1 < n)
    (hndvd : ¬ p ∣ n) (hdvd_lt : ∀ q < p, q.Prime → q ∣ n) :
    (n - p).Prime := by
  by_contra hnp
  apply hno
  apply c4_exists_witness_of_coprime_factorial_not_prime hp.one_le hp_lt _ hnp
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set d := Nat.gcd (n - p) p.factorial
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hq : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd_d : d.minFac ∣ d := Nat.minFac_dvd d
  have hdvd_sub : d.minFac ∣ (n - p) := dvd_trans hdvd_d (Nat.gcd_dvd_left _ _)
  have hdvd_f : d.minFac ∣ p.factorial := dvd_trans hdvd_d (Nat.gcd_dvd_right _ _)
  have hle_p : d.minFac ≤ p := (hq.dvd_factorial).mp hdvd_f
  rcases lt_or_eq_of_le hle_p with hlt | heq
  · have hdvd_n : d.minFac ∣ n := hdvd_lt d.minFac hlt hq
    have hdvd_p : d.minFac ∣ p := by
      have hadd : (n - p) + p = n := by omega
      exact (Nat.dvd_add_right hdvd_sub).mp (by rwa [hadd])
    rcases hp.eq_one_or_self_of_dvd d.minFac hdvd_p with h1 | hself
    · exact hq.ne_one h1
    · omega
  · rw [heq] at hdvd_sub
    have hdvd_n : p ∣ n := by
      have hadd : (n - p) + p = n := by omega
      rw [← hadd]
      exact dvd_add hdvd_sub (dvd_refl p)
    exact hndvd hdvd_n

lemma c4_no_witness_prime_of_coprime_factorial {n k : ℕ} (hn : 4 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hk1 : 1 ≤ k) (hksq : k ≤ n.sqrt)
    (hcop : Nat.Coprime (n - k) k.factorial) :
    (n - k).Prime := by
  have hall := (c4_no_witness_iff_shift_sieve_subset_primes hn).mp hno
  apply hall k (Finset.mem_Icc.mpr ⟨hk1, hksq⟩)
  have hsqrt : n.sqrt ≤ n - 2 := by
    by_contra h
    have h1 : n - 1 ≤ n.sqrt := by omega
    have h2 : (n - 1) * (n - 1) ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h1 h1
    have h3 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
    have h4 : n - 1 + 1 = n := by omega
    nlinarith
  have hmp : (n - k).minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd1 : (n - k).minFac ∣ (n - k) := Nat.minFac_dvd (n - k)
  by_contra hle
  have hdvd2 : (n - k).minFac ∣ k.factorial := Nat.dvd_factorial hmp.pos (by omega)
  have hle1 : (n - k).minFac ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdvd1 hdvd2
  have h1 := Nat.le_of_dvd (by omega) hle1
  have h2 := hmp.two_le
  omega

lemma c4_no_witness_card_coprime_factorial_le_primeCounting_sub {n H : ℕ}
    (hn : 4 ≤ n) (hH : H ≤ n.sqrt)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    ((Finset.Icc 1 H).filter (fun k => Nat.Coprime (n - k) k.factorial)).card ≤
    Nat.primeCounting (n - 1) - Nat.primeCounting (n - H - 1) := by
  have h2sqrt : 2 * n.sqrt ≤ n := by
    have hle : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
    nlinarith
  have hIco : Finset.Ico (n - H) n = Finset.Ioc (n - H - 1) (n - 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hpc : ((Finset.Ico (n - H) n).filter Nat.Prime).card =
      Nat.primeCounting (n - 1) - Nat.primeCounting (n - H - 1) := by
    rw [hIco, c3_card_Ioc_primes_eq_primeCounting_sub (by omega)]
  rw [← hpc]
  let S := (Finset.Icc 1 H).filter (fun k => Nat.Coprime (n - k) k.factorial)
  have hinj : Set.InjOn (fun k => n - k) (S : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hx hy
    omega
  have hsub : S.image (fun k => n - k) ⊆ (Finset.Ico (n - H) n).filter Nat.Prime := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hsqrt_le : n.sqrt ≤ n - 2 := by
      by_contra h
      have h1 : n - 1 ≤ n.sqrt := by omega
      have h2 : (n - 1) * (n - 1) ≤ n.sqrt * n.sqrt := Nat.mul_le_mul h1 h1
      have h3 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
      have h4 : n - 1 + 1 = n := by omega
      nlinarith
    have hmp : (n - k).minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd1 : (n - k).minFac ∣ (n - k) := Nat.minFac_dvd (n - k)
    have hgt_k : k < (n - k).minFac := by
      by_contra hle
      have hdvd2 : (n - k).minFac ∣ k.factorial := Nat.dvd_factorial hmp.pos (by omega)
      have hle1 : (n - k).minFac ∣ 1 := by
        rw [← hk.2.gcd_eq_one]
        exact Nat.dvd_gcd hdvd1 hdvd2
      have h1 := Nat.le_of_dvd (by omega) hle1
      have h2 := hmp.two_le
      omega
    by_contra hnp
    exact hno ⟨n - k, by omega, hnp, by omega, by omega⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

lemma c4_card_coprime_factorial_eq_primeCounting_sub_add_witnesses {n : ℕ} (hn : 5 ≤ n) :
    ((Finset.Icc 1 n.sqrt).filter (fun k => Nat.Coprime (n - k) k.factorial)).card =
    (Nat.primeCounting (n - 1) - Nat.primeCounting (n - n.sqrt - 1)) +
    ((Finset.range n).filter (fun m => ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card := by
  have h2sqrt : 2 * n.sqrt < n := by
    by_cases h : n.sqrt ≤ 2
    · omega
    · have hle : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
      nlinarith
  set S := (Finset.Icc 1 n.sqrt).filter (fun k => Nat.Coprime (n - k) k.factorial)
  have hsplit : (S.filter (fun k => (n - k).Prime)).card +
      (S.filter (fun k => ¬ (n - k).Prime)).card = S.card :=
    Finset.card_filter_add_card_filter_not (fun k => (n - k).Prime)
  have hIco : Finset.Ico (n - n.sqrt) n = Finset.Ioc (n - n.sqrt - 1) (n - 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hpc : ((Finset.Ico (n - n.sqrt) n).filter Nat.Prime).card =
      Nat.primeCounting (n - 1) - Nat.primeCounting (n - n.sqrt - 1) := by
    rw [hIco, c3_card_Ioc_primes_eq_primeCounting_sub (by omega)]
  have hprime_eq : (S.filter (fun k => (n - k).Prime)).card =
      ((Finset.Ico (n - n.sqrt) n).filter Nat.Prime).card := by
    refine Finset.card_bij (fun k _ => n - k) ?_ ?_ ?_
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, hk.2⟩
    · intro k1 hk1 k2 hk2 heq
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨n - m, ?_, by omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      have hsub : n - (n - m) = m := by omega
      rw [hsub]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, hm.2⟩
      rw [Nat.Prime.coprime_iff_not_dvd hm.2]
      intro hdvd
      have hle : m ≤ n - m := (hm.2.dvd_factorial).mp hdvd
      omega
  have hwit_eq : (S.filter (fun k => ¬ (n - k).Prime)).card =
      ((Finset.range n).filter (fun m => ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card := by
    refine Finset.card_bij (fun k _ => n - k) ?_ ?_ ?_
    · intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      refine ⟨by omega, hk.2, by omega, ?_⟩
      have hmp : (n - k).minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd1 : (n - k).minFac ∣ (n - k) := Nat.minFac_dvd (n - k)
      have hgt_k : k < (n - k).minFac := by
        by_contra hle
        have hdvd2 : (n - k).minFac ∣ k.factorial := Nat.dvd_factorial hmp.pos (by omega)
        have hle1 : (n - k).minFac ∣ 1 := by
          rw [← hk.1.2.gcd_eq_one]
          exact Nat.dvd_gcd hdvd1 hdvd2
        have h1 := Nat.le_of_dvd (by omega) hle1
        have h2 := hmp.two_le
        omega
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm.2.1
      have hmf_le : m.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
      refine ⟨n - m, ?_, by omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      have hsub : n - (n - m) = m := by omega
      rw [hsub]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, hm.2.1⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set d := Nat.gcd m (n - m).factorial
      have hd_gt1 : 1 < d := by
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
        omega
      have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd_d : d.minFac ∣ d := Nat.minFac_dvd d
      have hdvd_m : d.minFac ∣ m := dvd_trans hdvd_d (Nat.gcd_dvd_left _ _)
      have hdvd_f : d.minFac ∣ (n - m).factorial := dvd_trans hdvd_d (Nat.gcd_dvd_right _ _)
      have hle_nm : d.minFac ≤ n - m := (hp.dvd_factorial).mp hdvd_f
      have hmin_le : m.minFac ≤ d.minFac := Nat.minFac_le_of_dvd hp.two_le hdvd_m
      omega
  omega

lemma c4_primeCounting_sub_le_card_coprime_factorial {n : ℕ} (hn : 5 ≤ n) :
    Nat.primeCounting (n - 1) - Nat.primeCounting (n - n.sqrt - 1) ≤
    ((Finset.Icc 1 n.sqrt).filter (fun k => Nat.Coprime (n - k) k.factorial)).card := by
  have hid := c4_card_coprime_factorial_eq_primeCounting_sub_add_witnesses hn
  omega

lemma c4_exists_witness_iff_primeCounting_sub_lt_card_coprime_factorial {n : ℕ} (hn : 5 ≤ n) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    Nat.primeCounting (n - 1) - Nat.primeCounting (n - n.sqrt - 1) <
    ((Finset.Icc 1 n.sqrt).filter (fun k => Nat.Coprime (n - k) k.factorial)).card := by
  have hid := c4_card_coprime_factorial_eq_primeCounting_sub_add_witnesses hn
  have hpos : (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
      0 < ((Finset.range n).filter (fun m => ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card := by
    rw [Finset.card_pos]
    constructor
    · rintro ⟨m, hm, hnp, h1, hadd⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hnp, h1, hadd⟩⟩
    · rintro ⟨m, hm⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact ⟨m, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  rw [hpos, hid]
  omega

lemma c4_no_witness_iff_card_coprime_factorial_eq_primeCounting_sub {n : ℕ} (hn : 5 ≤ n) :
    (¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    ((Finset.Icc 1 n.sqrt).filter (fun k => Nat.Coprime (n - k) k.factorial)).card =
    Nat.primeCounting (n - 1) - Nat.primeCounting (n - n.sqrt - 1) := by
  rw [c4_exists_witness_iff_primeCounting_sub_lt_card_coprime_factorial hn]
  have hid := c4_card_coprime_factorial_eq_primeCounting_sub_add_witnesses hn
  omega

lemma c4_exists_witness_of_sub_one_not_prime {n : ℕ} (hn : 4 ≤ n) (hnp : ¬ (n - 1).Prime) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  refine ⟨n - 1, by omega, hnp, by omega, ?_⟩
  have hmp : (n - 1).minFac.Prime := Nat.minFac_prime (by omega)
  have := hmp.two_le
  omega

lemma c4_exists_witness_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  apply c4_exists_witness_of_sub_one_not_prime (by omega)
  intro hp
  have hdvd : 2 ∣ (n - 1) := by omega
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega

lemma c4_exists_witness_of_prime_mul_window {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hlt : p * q < n) (hgt : n < p * q + p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  refine ⟨p * q, hlt, Nat.not_prime_mul hp.ne_one hq.ne_one, ?_, ?_⟩
  · have := hp.two_le
    have := hq.two_le
    nlinarith
  · have hmin : (p * q).minFac = p := by
      have hmp : (p * q).minFac.Prime := Nat.minFac_prime (by
        have := hp.two_le; have := hq.two_le; nlinarith)
      have hdvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd (p * q)
      have hle : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
      rcases hmp.dvd_mul.mp hdvd with h1 | h2
      · exact (hp.eq_one_or_self_of_dvd _ h1).resolve_left hmp.ne_one
      · have heq : (p * q).minFac = q := (hq.eq_one_or_self_of_dvd _ h2).resolve_left hmp.ne_one
        omega
    rw [hmin]
    exact hgt

lemma c4_exists_witness_of_prime_sq_window {n p : ℕ}
    (hp : p.Prime) (hlt : p * p < n) (hgt : n < p * p + p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac :=
  c4_exists_witness_of_prime_mul_window hp hp le_rfl hlt hgt

lemma c4_exists_witness_of_prime_pow_window {n p k : ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hlt : p ^ k < n) (hgt : n < p ^ k + p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpow_eq : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow_gt1 : 1 < p ^ (k - 1) := by
    have h1 : p ^ 1 ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    simp only [pow_one] at h1
    omega
  have hm_gt1 : 1 < p ^ k := by
    rw [hpow_eq]
    nlinarith
  have hm_np : ¬ (p ^ k).Prime := by
    rw [hpow_eq]
    exact Nat.not_prime_mul hp.ne_one (by omega)
  have hmin : (p ^ k).minFac = p := by
    have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
    have hdvd_p : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
    exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hmp.ne_one
  exact ⟨p ^ k, hlt, hm_np, hm_gt1, by rw [hmin]; exact hgt⟩

lemma c4_toy_no_witness_mod_six_forces_twin_prime {n : ℕ} (hn : 16 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 1).Prime ∧ (n % 6 = 0 ∨ (n % 6 = 2 ∧ (n - 3).Prime)) := by
  have hall := (c4_no_witness_iff_shift_sieve_subset_primes (by omega)).mp hno
  have h4sqrt : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hp1 : (n - 1).Prime := by
    apply hall 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hmp : (n - 1).minFac.Prime := Nat.minFac_prime (by omega)
    have := hmp.two_le
    omega
  have hnd2 : ¬ 2 ∣ (n - 1) := by
    intro h
    rcases hp1.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega
  have hnd3 : ¬ 3 ∣ (n - 1) := by
    intro h
    rcases hp1.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  have hmod : n % 6 = 0 ∨ n % 6 = 2 := by omega
  rcases hmod with h0 | h2
  · exact ⟨hp1, Or.inl h0⟩
  · refine ⟨hp1, Or.inr ⟨h2, ?_⟩⟩
    apply hall 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hmp : (n - 3).minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : (n - 3).minFac ∣ (n - 3) := Nat.minFac_dvd (n - 3)
    have hge2 := hmp.two_le
    by_contra hle
    have hcases : (n - 3).minFac = 2 ∨ (n - 3).minFac = 3 := by omega
    rcases hcases with h2' | h3'
    · rw [h2'] at hdvd; omega
    · rw [h3'] at hdvd; omega

lemma c4_no_witness_mod_thirty_forces_prime_pair {n : ℕ} (hn : 25 ≤ n)
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) :
    (n - 1).Prime ∧
    (n % 30 = 0 ∨
     ((n % 30 = 2 ∨ n % 30 = 14 ∨ n % 30 = 20) ∧ (n - 3).Prime) ∨
     ((n % 30 = 12 ∨ n % 30 = 18 ∨ n % 30 = 24) ∧ (n - 5).Prime)) := by
  have h5sqrt : 5 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsix := c4_toy_no_witness_mod_six_forces_twin_prime (by omega) hno
  have hmem := c3_no_witness_mod_thirty_mem (by omega) hno
  have hprime5 : (n % 30 = 12 ∨ n % 30 = 18 ∨ n % 30 = 24) → (n - 5).Prime := by
    intro hmod
    have hall := (c4_no_witness_iff_shift_sieve_subset_primes (by omega)).mp hno
    apply hall 5 (Finset.mem_Icc.mpr ⟨by omega, h5sqrt⟩)
    have hmp : (n - 5).minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : (n - 5).minFac ∣ (n - 5) := Nat.minFac_dvd (n - 5)
    have hge2 := hmp.two_le
    by_contra hle
    have hne4 : (n - 5).minFac ≠ 4 := by
      intro h4; rw [h4] at hmp; exact absurd hmp (by decide)
    have hcases : (n - 5).minFac = 2 ∨ (n - 5).minFac = 3 ∨ (n - 5).minFac = 5 := by omega
    rcases hcases with h2 | h3 | h5
    · rw [h2] at hdvd; omega
    · rw [h3] at hdvd; omega
    · rw [h5] at hdvd; omega
  refine ⟨hsix.1, ?_⟩
  rcases hmem with h0 | h2 | h12 | h14 | h18 | h20 | h24
  · exact Or.inl h0
  · rcases hsix.2 with h6 | ⟨_, hp3⟩
    · omega
    · exact Or.inr (Or.inl ⟨Or.inl h2, hp3⟩)
  · exact Or.inr (Or.inr ⟨Or.inl h12, hprime5 (Or.inl h12)⟩)
  · rcases hsix.2 with h6 | ⟨_, hp3⟩
    · omega
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inl h14), hp3⟩)
  · exact Or.inr (Or.inr ⟨Or.inr (Or.inl h18), hprime5 (Or.inr (Or.inl h18))⟩)
  · rcases hsix.2 with h6 | ⟨_, hp3⟩
    · omega
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inr h20), hp3⟩)
  · exact Or.inr (Or.inr ⟨Or.inr (Or.inr h24), hprime5 (Or.inr (Or.inr h24))⟩)

lemma c4_witness_card_Ico_thirty {a : ℕ} (ha : 10 ≤ a) :
    23 ≤ ((Finset.Ico a (a + 30)).filter
      (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card := by
  classical
  let I := Finset.Ico a (a + 30)
  let W := I.filter (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
  let B := I.filter (fun n => ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
  have hsum : W.card + B.card = I.card :=
    Finset.card_filter_add_card_filter_not
      (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
  have hI : I.card = 30 := by
    dsimp [I]
    simp only [Nat.card_Ico]
    omega
  have hB : B.card ≤ 7 := by
    have hinj : Set.InjOn (fun n => n % 30) (B : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      simp only [Finset.mem_coe, B, I, Finset.mem_filter, Finset.mem_Ico] at hx hy
      omega
    have hsub : B.image (fun n => n % 30) ⊆ ({0, 2, 12, 14, 18, 20, 24} : Finset ℕ) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨n, hn, rfl⟩
      simp only [B, I, Finset.mem_filter, Finset.mem_Ico] at hn
      have hmem := c3_no_witness_mod_thirty_mem (by omega) hn.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hmem
    have hcard_eq : (B.image (fun n => n % 30)).card = B.card :=
      Finset.card_image_of_injOn hinj
    have hcard_le : (B.image (fun n => n % 30)).card ≤
        ({0, 2, 12, 14, 18, 20, 24} : Finset ℕ).card := Finset.card_le_card hsub
    have h7 : ({0, 2, 12, 14, 18, 20, 24} : Finset ℕ).card = 7 := by decide
    omega
  change 23 ≤ W.card
  omega

lemma c4_witness_card_Ico_thirty_mul {a k : ℕ} (ha : 10 ≤ a) :
    23 * k ≤ ((Finset.Ico a (a + 30 * k)).filter
      (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico a (a + 30 * (k + 1)) =
        Finset.Ico a (a + 30 * k) ∪ Finset.Ico (a + 30 * k) (a + 30 * k + 30) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico a (a + 30 * k))
        (Finset.Ico (a + 30 * k) (a + 30 * k + 30)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    have hstep := c4_witness_card_Ico_thirty (a := a + 30 * k) (by omega)
    omega

lemma c4_witness_card_Ico_210 {a : ℕ} (ha : 13 ≤ a) :
    174 ≤ ((Finset.Ico a (a + 210)).filter
      (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card := by
  classical
  let I := Finset.Ico a (a + 210)
  let W := I.filter (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
  let B := I.filter (fun n => ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
  let S : Finset ℕ := (Finset.range 210).filter (fun r =>
    (r % 30 = 0 ∨ r % 30 = 2 ∨ r % 30 = 12 ∨ r % 30 = 14 ∨
      r % 30 = 18 ∨ r % 30 = 20 ∨ r % 30 = 24) ∧
    r % 7 ≠ 1 ∧
    ¬ (r % 7 = 3 ∧ (r % 30 = 2 ∨ r % 30 = 14 ∨ r % 30 = 20)) ∧
    ¬ (r % 7 = 5 ∧ (r % 30 = 12 ∨ r % 30 = 18 ∨ r % 30 = 24)))
  have hsum : W.card + B.card = I.card :=
    Finset.card_filter_add_card_filter_not
      (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
  have hI : I.card = 210 := by
    dsimp [I]
    simp only [Nat.card_Ico]
    omega
  have hB : B.card ≤ 36 := by
    have hinj : Set.InjOn (fun n => n % 210) (B : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      simp only [Finset.mem_coe, B, I, Finset.mem_filter, Finset.mem_Ico] at hx hy
      omega
    have hsub : B.image (fun n => n % 210) ⊆ S := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨n, hn, rfl⟩
      simp only [B, I, Finset.mem_filter, Finset.mem_Ico] at hn
      have h30 := c3_no_witness_mod_thirty_mem (by omega) hn.2
      have h7_1 : n % 7 ≠ 1 := fun h1 =>
        hn.2 (c3_toy_witness_of_mod_seven_eq_one (by omega) h1)
      have h7_3 : ¬ (n % 7 = 3 ∧ (n % 30 = 2 ∨ n % 30 = 14 ∨ n % 30 = 20)) := by
        rintro ⟨h3, hm⟩
        exact hn.2 (c3_toy_witness_of_mod_seven_eq_three (by omega) h3 hm)
      have h7_5 : ¬ (n % 7 = 5 ∧ (n % 30 = 12 ∨ n % 30 = 18 ∨ n % 30 = 24)) := by
        rintro ⟨h5, hm⟩
        exact hn.2 (c3_toy_witness_of_mod_seven_eq_five (by omega) h5 hm)
      have hm30 : (n % 210) % 30 = n % 30 := by omega
      have hm7 : (n % 210) % 7 = n % 7 := by omega
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt n (by omega), ?_, ?_, ?_, ?_⟩
      · rw [hm30]; exact h30
      · rw [hm7]; exact h7_1
      · rw [hm7, hm30]; exact h7_3
      · rw [hm7, hm30]; exact h7_5
    have hcard_eq : (B.image (fun n => n % 210)).card = B.card :=
      Finset.card_image_of_injOn hinj
    have hcard_le : (B.image (fun n => n % 210)).card ≤ S.card :=
      Finset.card_le_card hsub
    have h36 : S.card = 36 := by decide
    omega
  change 174 ≤ W.card
  omega

lemma c4_witness_card_Ico_210_mul {a k : ℕ} (ha : 13 ≤ a) :
    174 * k ≤ ((Finset.Ico a (a + 210 * k)).filter
      (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico a (a + 210 * (k + 1)) =
        Finset.Ico a (a + 210 * k) ∪ Finset.Ico (a + 210 * k) (a + 210 * k + 210) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico a (a + 210 * k))
        (Finset.Ico (a + 210 * k) (a + 210 * k + 210)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    have hstep := c4_witness_card_Ico_210 (a := a + 210 * k) (by omega)
    omega

lemma c4_witness_card_range_ge {N : ℕ} (hN : 13 ≤ N) :
    174 * ((N - 13) / 210) ≤ ((Finset.range N).filter
      (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card := by
  classical
  have hsub : (Finset.Ico 13 (13 + 210 * ((N - 13) / 210))).filter
      (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ⊆
      (Finset.range N).filter
      (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    exact ⟨by omega, hn.2⟩
  exact le_trans (c4_witness_card_Ico_210_mul (a := 13) (k := (N - 13) / 210) le_rfl)
    (Finset.card_le_card hsub)

lemma c4_no_witness_div_minFac_lt_prime {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (hp2 : p * p < n) (hdvd : ¬ p ∣ n) :
    ¬ (n / p).Prime ∧ 1 < n / p ∧ (n / p).minFac < p := by
  have hp_pos : 0 < p := hp.pos
  have hge : p ≤ n / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
  have hq_gt1 : 1 < n / p := by
    have := hp.two_le
    omega
  have hlt_min : (n / p).minFac < p := by
    by_contra hge_min
    push Not at hge_min
    set m := p * (n / p) with hm_def
    have hmod_pos : 0 < n % p := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
    have hmod_lt : n % p < p := Nat.mod_lt n hp_pos
    have hdiv_add : m + n % p = n := Nat.div_add_mod n p
    have hm_lt : m < n := by omega
    have hm_gt1 : 1 < m := by
      have := hp.two_le
      nlinarith
    have hm_np : ¬ m.Prime := Nat.not_prime_mul hp.ne_one (by omega)
    have hm_min_ge : p ≤ m.minFac := by
      have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hmd : m.minFac ∣ p * (n / p) := by rw [← hm_def]; exact Nat.minFac_dvd m
      rcases hmp.dvd_mul.mp hmd with h1 | h2
      · have heq : m.minFac = p := (hp.eq_one_or_self_of_dvd _ h1).resolve_left hmp.ne_one
        omega
      · exact le_trans hge_min (Nat.minFac_le_of_dvd hmp.two_le h2)
    have hm_add : n < m + m.minFac := by omega
    exact hno ⟨m, hm_lt, hm_np, hm_gt1, hm_add⟩
  have hq_np : ¬ (n / p).Prime := by
    intro hqp
    rw [hqp.minFac_eq] at hlt_min
    omega
  exact ⟨hq_np, hq_gt1, hlt_min⟩

lemma c4_exists_witness_of_div_rough {n p : ℕ}
    (hp : p.Prime) (hp2 : p * p < n) (hdvd : ¬ p ∣ n)
    (hrough : p ≤ (n / p).minFac) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  by_contra hno
  have h := (c4_no_witness_div_minFac_lt_prime hno hp hp2 hdvd).2.2
  omega

lemma c4_exists_witness_of_prime_gt_sqrt_mod_lt_minFac {n q : ℕ}
    (hq : q.Prime) (hq2 : n < q * q) (h2q : 2 * q ≤ n)
    (hdvd : ¬ q ∣ n) (hmod : n % q < (n / q).minFac) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hq_pos : 0 < q := hq.pos
  have hdiv_gt1 : 1 < n / q := by
    have h2 : 2 ≤ n / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
    omega
  have hdiv_lt : n / q < q := (Nat.div_lt_iff_lt_mul hq_pos).mpr (by omega)
  have hmod_pos : 0 < n % q := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
  set m := q * (n / q) with hm_def
  have hdiv_add : m + n % q = n := Nat.div_add_mod n q
  have hm_lt : m < n := by omega
  have hm_gt1 : 1 < m := by
    have := hq.two_le
    nlinarith
  have hm_np : ¬ m.Prime := Nat.not_prime_mul hq.ne_one (by omega)
  have hm_min_ge : (n / q).minFac ≤ m.minFac := by
    have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : m.minFac ∣ q * (n / q) := by rw [← hm_def]; exact Nat.minFac_dvd m
    rcases hmp.dvd_mul.mp hmd with h1 | h2
    · have heq : m.minFac = q := (hq.eq_one_or_self_of_dvd _ h1).resolve_left hmp.ne_one
      have hle : (n / q).minFac ≤ n / q := Nat.minFac_le (by omega)
      omega
    · exact Nat.minFac_le_of_dvd hmp.two_le h2
  exact ⟨m, hm_lt, hm_np, hm_gt1, by omega⟩

lemma c4_no_witness_minFac_div_le_mod_of_prime_gt_sqrt {n q : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hq : q.Prime) (hq2 : n < q * q) (h2q : 2 * q ≤ n) (hdvd : ¬ q ∣ n) :
    (n / q).minFac ≤ n % q := by
  by_contra hlt
  exact hno (c4_exists_witness_of_prime_gt_sqrt_mod_lt_minFac hq hq2 h2q hdvd (by omega))

lemma c4_exists_witness_iff_lt_sSup (n : ℕ) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    n < sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  constructor
  · rintro ⟨m, hm_lt, hm_np, hm_gt1, hm_add⟩
    have hbdd : BddAbove {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
      refine ⟨2 * n, ?_⟩
      rintro k ⟨m', hm'_lt, _, hm'_gt1, rfl⟩
      have hle : m'.minFac ≤ m' := Nat.minFac_le (by omega)
      omega
    exact lt_of_lt_of_le hm_add (le_csSup hbdd ⟨m, hm_lt, hm_np, hm_gt1, rfl⟩)
  · intro hlt
    by_contra hno
    have hle : sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ≤ n := by
      apply csSup_le'
      rintro k ⟨m, hm_lt, hm_np, hm_gt1, rfl⟩
      by_contra hgt
      exact hno ⟨m, hm_lt, hm_np, hm_gt1, by omega⟩
    omega

lemma c4_sSup_witness_le_sub_one_add_sqrt {n : ℕ} (hn : 1 ≤ n) :
    sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ≤ n - 1 + n.sqrt := by
  apply csSup_le'
  rintro k ⟨m, hm_lt, hm_np, hm_gt1, rfl⟩
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm_np
  have hmf_le : m.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
  omega

lemma c4_eventually_lt_sSup_of_eventually_exists_rough_gt_primes
    (h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ H : ℕ, 1 ≤ H ∧ 2 * H ≤ n ∧
        ((Finset.Ioo (n - H) n).filter Nat.Prime).card <
        ((Finset.Ioo (n - H) n).filter (fun m => H < m.minFac)).card) :
    ∀ᶠ n : ℕ in Filter.atTop,
      n < sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  filter_upwards [h_ev] with n hn
  rcases hn with ⟨H, hH, h2H, hgt⟩
  rcases c4_exists_witness_of_rough_gt_primes hH h2H hgt with ⟨m, hm_lt, hm_np, hm_gt1, hm_add⟩
  have hbdd : BddAbove {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
    refine ⟨2 * n, ?_⟩
    rintro k ⟨m', hm'_lt, _, hm'_gt1, rfl⟩
    have hle : m'.minFac ≤ m' := Nat.minFac_le (by omega)
    omega
  have hmem : m + m.minFac ∈ {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} :=
    ⟨m, hm_lt, hm_np, hm_gt1, rfl⟩
  exact lt_of_lt_of_le hm_add (le_csSup hbdd hmem)

lemma c4_eventually_lt_sSup_of_eventually_exists_Ico_rough_gt_primes
    (h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ H : ℕ, 1 ≤ H ∧ 2 * H ≤ n ∧
        ((Finset.Ico (n - H) n).filter Nat.Prime).card <
        ((Finset.Ico (n - H) n).filter (fun m => H < m.minFac)).card) :
    ∀ᶠ n : ℕ in Filter.atTop,
      n < sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  filter_upwards [h_ev] with n hn
  rcases hn with ⟨H, hH, h2H, hgt⟩
  rcases c4_exists_witness_of_Ico_rough_gt_primes hH h2H hgt with ⟨m, hm_lt, hm_np, hm_gt1, hm_add⟩
  have hbdd : BddAbove {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
    refine ⟨2 * n, ?_⟩
    rintro k ⟨m', hm'_lt, _, hm'_gt1, rfl⟩
    have hle : m'.minFac ≤ m' := Nat.minFac_le (by omega)
    omega
  have hmem : m + m.minFac ∈ {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} :=
    ⟨m, hm_lt, hm_np, hm_gt1, rfl⟩
  exact lt_of_lt_of_le hm_add (le_csSup hbdd hmem)

lemma c4_eventually_lt_sSup_of_eventually_exists_Ico_rough_gt_primeCounting_sub
    (h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ H : ℕ, 1 ≤ H ∧ 2 * H ≤ n ∧
        Nat.primeCounting (n - 1) - Nat.primeCounting (n - H - 1) <
        ((Finset.Ico (n - H) n).filter (fun m => H < m.minFac)).card) :
    ∀ᶠ n : ℕ in Filter.atTop,
      n < sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  filter_upwards [h_ev] with n hn
  rcases hn with ⟨H, hH, h2H, hgt⟩
  rcases c4_exists_witness_of_Ico_rough_gt_primeCounting_sub hH h2H hgt with
    ⟨m, hm_lt, hm_np, hm_gt1, hm_add⟩
  have hbdd : BddAbove {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
    refine ⟨2 * n, ?_⟩
    rintro k ⟨m', hm'_lt, _, hm'_gt1, rfl⟩
    have hle : m'.minFac ≤ m' := Nat.minFac_le (by omega)
    omega
  have hmem : m + m.minFac ∈ {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} :=
    ⟨m, hm_lt, hm_np, hm_gt1, rfl⟩
  exact lt_of_lt_of_le hm_add (le_csSup hbdd hmem)

lemma c4_eventually_lt_sSup_of_eventually_primeCounting_sub_lt_card_coprime_factorial
    (h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Nat.primeCounting (n - 1) - Nat.primeCounting (n - n.sqrt - 1) <
      ((Finset.Icc 1 n.sqrt).filter (fun k => Nat.Coprime (n - k) k.factorial)).card) :
    ∀ᶠ n : ℕ in Filter.atTop,
      n < sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  filter_upwards [h_ev, Filter.eventually_ge_atTop 5] with n hn hn5
  exact (c4_exists_witness_iff_lt_sSup n).mp
    ((c4_exists_witness_iff_primeCounting_sub_lt_card_coprime_factorial hn5).mpr hn)

lemma c5_exists_witness_of_prime_mod_lt_minFac {n p : ℕ}
    (hp : p.Prime) (h2p : 2 * p ≤ n) (hdvd : ¬ p ∣ n)
    (hmod : n % p < (n / p).minFac) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr h2p
  have hmod_pos : 0 < n % p := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  refine ⟨p * (n / p), by omega, ?_, by nlinarith, ?_⟩
  · exact Nat.not_prime_mul (by omega) (by omega)
  · have hm_gt1 : 1 < p * (n / p) := by nlinarith
    have hr : (p * (n / p)).minFac.Prime := Nat.minFac_prime (by omega)
    have hr_dvd : (p * (n / p)).minFac ∣ p * (n / p) := Nat.minFac_dvd _
    rcases hr.dvd_mul.mp hr_dvd with h1 | h2
    · have heq : (p * (n / p)).minFac = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp h1
      have hlt : n % p < p := Nat.mod_lt n hp.pos
      omega
    · have hle : (n / p).minFac ≤ (p * (n / p)).minFac := Nat.minFac_le_of_dvd hr.two_le h2
      omega

lemma c5_exists_witness_iff_exists_prime_div_rough {n : ℕ} :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    ∃ p, p.Prime ∧ p * p < n ∧ ¬ p ∣ n ∧ p ≤ (n / p).minFac := by
  constructor
  · rintro ⟨m, hmn, hm_np, hm1, hgt⟩
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpdvd
    have hmp_gt1 : 1 < m / p := by
      by_contra hle
      have hle' : m / p ≤ 1 := by omega
      interval_cases h : m / p
      · rw [mul_zero] at hm_eq; omega
      · rw [mul_one] at hm_eq; exact hm_np (hm_eq ▸ hp)
    have hq_prime : (m / p).minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_m : (m / p).minFac ∣ m := dvd_trans (Nat.minFac_dvd (m / p)) (Nat.div_dvd_of_dvd hpdvd)
    have hp_le_q : p ≤ (m / p).minFac := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_m
    have hq_le_mp : (m / p).minFac ≤ m / p := Nat.minFac_le (by omega)
    have hp2 : p * p < n := by nlinarith
    have hndvd : ¬ p ∣ n := by
      intro hpn
      have hsub : p ∣ n - m := Nat.dvd_sub hpn hpdvd
      have hle : p ≤ n - m := Nat.le_of_dvd (by omega) hsub
      omega
    have hdiv_eq : m / p = n / p := by
      have h1 : m / p ≤ n / p := Nat.div_le_div_right (le_of_lt hmn)
      have h2 : n / p < m / p + 1 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
      omega
    exact ⟨p, hp, hp2, hndvd, hdiv_eq ▸ hp_le_q⟩
  · rintro ⟨p, hp, hp2, hndvd, hrough⟩
    have hp_two : 2 ≤ p := hp.two_le
    exact c5_exists_witness_of_prime_mod_lt_minFac hp (by nlinarith) hndvd
      (lt_of_lt_of_le (Nat.mod_lt n hp.pos) hrough)

lemma c5_no_witness_minFac_div_le_mod {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (h2p : 2 * p ≤ n) (hdvd : ¬ p ∣ n) :
    (n / p).minFac ≤ n % p := by
  by_contra hlt
  exact hno (c5_exists_witness_of_prime_mod_lt_minFac hp h2p hdvd (by omega))

lemma c5_exists_witness_of_prime_div_prime_lt_mod {n p : ℕ}
    (hp : p.Prime) (h2p : 2 * p ≤ n) (hdvd : ¬ p ∣ n)
    (hq : (n / p).Prime) (hmod : n % p < n / p) :
    ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  apply c5_exists_witness_of_prime_mod_lt_minFac hp h2p hdvd
  rwa [hq.minFac_eq]

lemma c5_no_witness_div_prime_forces_div_le_mod {n p : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hp : p.Prime) (h2p : 2 * p ≤ n) (hdvd : ¬ p ∣ n) (hq : (n / p).Prime) :
    n / p ≤ n % p := by
  have h := c5_no_witness_minFac_div_le_mod hno hp h2p hdvd
  rwa [hq.minFac_eq] at h

lemma c5_no_witness_offset_prime_or_minFac_le {n r : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hr1 : 1 ≤ r) (hrn : r + 2 ≤ n) :
    (n - r).Prime ∨ (n - r).minFac ≤ r := by
  by_cases hp : (n - r).Prime
  · exact Or.inl hp
  · right
    by_contra hlt
    exact hno ⟨n - r, by omega, hp, by omega, by omega⟩

lemma c5_no_witness_sub_prime_or_exists_small_prime_dvd {n r : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hr1 : 1 ≤ r) (hrn : r + 2 ≤ n) :
    (n - r).Prime ∨ ∃ p, p.Prime ∧ p ≤ r ∧ p ∣ n - r := by
  rcases c5_no_witness_offset_prime_or_minFac_le hno hr1 hrn with hp | hle
  · exact Or.inl hp
  · right
    exact ⟨(n - r).minFac, Nat.minFac_prime (by omega), hle, Nat.minFac_dvd (n - r)⟩

lemma c5_prod_primes_dvd {s : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ n) :
    (∏ p ∈ s, p) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hprime a (Finset.mem_insert_self a s)
    have ha_d : a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have hs_d : (∏ p ∈ s, p) ∣ n := ih
      (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
      (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_p (hprime p (Finset.mem_insert_of_mem hp))).mpr
          (fun heq => ha (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

lemma c5_no_witness_primorial_or_prime_pair {n B : ℕ}
    (hno : ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
    (hB : 2 ≤ B) (hn : B + 2 ≤ n) :
    (∏ p ∈ (Finset.Icc 1 B).filter Nat.Prime, p) ∣ n ∨
    ∃ q ∈ (Finset.Icc 3 B).filter Nat.Prime,
      (∏ p ∈ (Finset.Ioo 1 q).filter Nat.Prime, p) ∣ n ∧
      ¬ q ∣ n ∧ (n - 1).Prime ∧ (n - q).Prime := by
  by_cases hprim : (∏ p ∈ (Finset.Icc 1 B).filter Nat.Prime, p) ∣ n
  · exact Or.inl hprim
  · right
    have hex : ∃ p, p.Prime ∧ p ≤ B ∧ ¬ p ∣ n := by
      by_contra hall
      apply hprim
      apply c5_prod_primes_dvd
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        by_contra hnd
        exact hall ⟨p, hp.2, hp.1.2, hnd⟩
    classical
    let q := Nat.find hex
    have hq_spec : q.Prime ∧ q ≤ B ∧ ¬ q ∣ n := Nat.find_spec hex
    have hq_min : ∀ p < q, p.Prime → p ∣ n := by
      intro p hpq hp
      by_contra hnd
      exact Nat.find_min hex hpq ⟨hp, le_trans (le_of_lt hpq) hq_spec.2.1, hnd⟩
    have hsub1_prime : (n - 1).Prime := by
      by_contra hnp
      apply hno
      refine ⟨n - 1, by omega, hnp, by omega, ?_⟩
      have hmf : 2 ≤ (n - 1).minFac := (Nat.minFac_prime (by omega)).two_le
      omega
    have h2dvd : 2 ∣ n := by
      by_contra h2nd
      have hdiv2 : 2 ∣ n - 1 := by omega
      have hnp : ¬ (n - 1).Prime := by
        intro hp1
        rcases hp1.eq_one_or_self_of_dvd 2 hdiv2 with h | h <;> omega
      exact hnp hsub1_prime
    have hq3 : 3 ≤ q := by
      have h2 := hq_spec.1.two_le
      have hne : q ≠ 2 := fun h => hq_spec.2.2 (h ▸ h2dvd)
      omega
    have hsubq_prime : (n - q).Prime :=
      c4_no_witness_sub_least_nondiv_prime hno hq_spec.1 (by omega) hq_spec.2.2 hq_min
    refine ⟨q, ?_, ?_, hq_spec.2.2, hsub1_prime, hsubq_prime⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq3, hq_spec.2.1⟩, hq_spec.1⟩
    · apply c5_prod_primes_dvd
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
        exact hq_min p hp.1.2 hp.2

lemma c5_prod_primes_Ioc_dvd_central_choose (m : ℕ) :
    (∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p) ∣ Nat.choose (2 * m) m := by
  apply c5_prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hmul : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      simpa [two_mul] using h
    have hdvd_num : p ∣ (2 * m).factorial := hp.2.dvd_factorial.mpr hp.1.2
    have hndvd_den : ¬ p ∣ m.factorial := by
      rw [hp.2.dvd_factorial]
      omega
    rw [← hmul] at hdvd_num
    rcases hp.2.dvd_mul.mp hdvd_num with h1 | h2
    · rcases hp.2.dvd_mul.mp h1 with h3 | h4
      · exact h3
      · exact absurd h4 hndvd_den
    · exact absurd h2 hndvd_den

lemma c5_primeCounting_two_pow_mul_le (k : ℕ) (hk : 1 ≤ k) :
    Nat.primeCounting (2 ^ k) * k ≤ 4 * 2 ^ k := by
  have hpc_eq : ∀ n : ℕ, Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
    intro n
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hpc_le : ∀ n : ℕ, Nat.primeCounting n ≤ n := by
    intro n
    rw [hpc_eq]
    have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ Finset.Icc 1 n := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2.one_le, by omega⟩
    calc ((Finset.range (n + 1)).filter Nat.Prime).card
        ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
      _ = n := by simp
  induction k, hk using Nat.le_induction with
  | base =>
    have h2 : Nat.primeCounting 2 = 1 := by decide
    simp only [pow_one, mul_one, h2]
    omega
  | succ k hk ih =>
    set S := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
    have h2k_eq : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    have hsplit : Nat.primeCounting (2 ^ (k + 1)) = Nat.primeCounting (2 ^ k) + S.card := by
      rw [hpc_eq, hpc_eq]
      have hunion : (Finset.range (2 ^ (k + 1) + 1)).filter Nat.Prime =
          (Finset.range (2 ^ k + 1)).filter Nat.Prime ∪ S := by
        ext p
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        by_cases hp : p.Prime
        · simp only [hp, and_true]
          omega
        · simp only [hp, and_false, or_self]
      have hdisj : Disjoint ((Finset.range (2 ^ k + 1)).filter Nat.Prime) S := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hprod_le : (2 ^ k) ^ S.card ≤ 2 ^ (2 * 2 ^ k) := by
      have h1 : (2 ^ k) ^ S.card ≤ ∏ p ∈ S, p := by
        calc (2 ^ k) ^ S.card = ∏ _p ∈ S, 2 ^ k := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ S, p := by
            apply Finset.prod_le_prod
            intro p hp
            simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hp
            exact le_of_lt hp.1.1
      have h2 : ∏ p ∈ S, p ≤ Nat.choose (2 * 2 ^ k) (2 ^ k) := by
        have hdvd := c5_prod_primes_Ioc_dvd_central_choose (2 ^ k)
        rw [h2k_eq] at hdvd
        exact Nat.le_of_dvd (Nat.choose_pos (by omega)) (by simpa [S, h2k_eq] using hdvd)
      have h3 : Nat.choose (2 * 2 ^ k) (2 ^ k) ≤ 2 ^ (2 * 2 ^ k) := by
        rw [← Nat.sum_range_choose (2 * 2 ^ k)]
        exact Finset.single_le_sum (f := fun i => Nat.choose (2 * 2 ^ k) i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      exact le_trans h1 (le_trans h2 h3)
    have hSk : S.card * k ≤ 2 * 2 ^ k := by
      rw [← pow_mul] at hprod_le
      have hle := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hprod_le
      linarith
    have hS_le : S.card ≤ 2 ^ k := by
      calc S.card ≤ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).card := Finset.card_filter_le _ _
        _ = 2 ^ (k + 1) - 2 ^ k := Nat.card_Ioc _ _
        _ = 2 ^ k := by omega
    have hA_le : Nat.primeCounting (2 ^ k) ≤ 2 ^ k := hpc_le (2 ^ k)
    rw [hsplit]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    nlinarith

lemma c5_primeCounting_mul_log_le {N : ℕ} (hN : 2 ≤ N) :
    Nat.primeCounting N * Nat.log 2 N ≤ 8 * N := by
  set k := Nat.log 2 N
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by omega) (by simpa using hN)
  have hpow_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hmono : Nat.primeCounting N ≤ Nat.primeCounting (2 ^ (k + 1)) :=
    Nat.monotone_primeCounting (le_of_lt hlt_pow)
  have hdyadic : Nat.primeCounting (2 ^ (k + 1)) * (k + 1) ≤ 4 * 2 ^ (k + 1) :=
    c5_primeCounting_two_pow_mul_le (k + 1) (by omega)
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  nlinarith

lemma c5_no_witness_card_Ico_le_primeCounting (N : ℕ) :
    ((Finset.Ico 4 N).filter
      (fun n => ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card ≤
    Nat.primeCounting N := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  apply Finset.card_le_card_of_injOn (fun n => n - 1)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    refine ⟨by omega, ?_⟩
    by_contra hnp
    apply hn.2
    refine ⟨n - 1, by omega, hnp, by omega, ?_⟩
    have hmf : 2 ≤ (n - 1).minFac := (Nat.minFac_prime (by omega)).two_le
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
    dsimp only at hab
    omega

lemma c5_no_witness_card_Ico_mul_log_le {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.Ico 4 N).filter
      (fun n => ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card * Nat.log 2 N ≤
    8 * N :=
  le_trans (Nat.mul_le_mul_right _ (c5_no_witness_card_Ico_le_primeCounting N))
    (c5_primeCounting_mul_log_le hN)

lemma c5_witness_density_tendsto_one :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  let P : ℕ → Prop := fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac
  have h_log_top : Filter.Tendsto (fun N : ℕ => (Nat.log 2 N : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨2 ^ (Nat.ceil b), fun N hN => ?_⟩
    have hle : Nat.ceil b ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) hN
    exact le_trans (Nat.le_ceil b) (by exact_mod_cast hle)
  have h_err1 : Filter.Tendsto (fun N : ℕ => (8 : ℝ) / (Nat.log 2 N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h_log_top
  have h_err2 : Filter.Tendsto (fun N : ℕ => (4 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_low : Filter.Tendsto
      (fun N : ℕ => (1 : ℝ) - (4 : ℝ) / (N : ℝ) - (8 : ℝ) / (Nat.log 2 N : ℝ))
      Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).sub h_err2).sub h_err1
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨4, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_pos : 0 < Nat.log 2 N := Nat.log_pos (by omega) (by omega)
    have hlog_rpos : (0 : ℝ) < (Nat.log 2 N : ℝ) := by exact_mod_cast hlog_pos
    have h_card_comp : ((Finset.range N).filter P).card +
        ((Finset.range N).filter (fun n => ¬ P n)).card = N := by
      have hunion : (Finset.range N).filter P ∪ (Finset.range N).filter (fun n => ¬ P n) =
          Finset.range N := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        by_cases hp : P x <;> simp [hp]
      have hdisj : Disjoint ((Finset.range N).filter P)
          ((Finset.range N).filter (fun n => ¬ P n)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have h_split : ((Finset.range N).filter (fun n => ¬ P n)).card ≤
        4 + ((Finset.Ico 4 N).filter (fun n => ¬ P n)).card := by
      have hsub : (Finset.range N).filter (fun n => ¬ P n) ⊆
          Finset.range 4 ∪ (Finset.Ico 4 N).filter (fun n => ¬ P n) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hn ⊢
        by_cases h4 : n < 4
        · exact Or.inl h4
        · exact Or.inr ⟨⟨by omega, hn.1⟩, hn.2⟩
      calc ((Finset.range N).filter (fun n => ¬ P n)).card
          ≤ (Finset.range 4 ∪ (Finset.Ico 4 N).filter (fun n => ¬ P n)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range 4).card + ((Finset.Ico 4 N).filter (fun n => ¬ P n)).card :=
            Finset.card_union_le _ _
        _ = 4 + ((Finset.Ico 4 N).filter (fun n => ¬ P n)).card := by simp
    have h_bad_nat : ((Finset.Ico 4 N).filter (fun n => ¬ P n)).card * Nat.log 2 N ≤ 8 * N :=
      c5_no_witness_card_Ico_mul_log_le (by omega)
    have h_bad_real :
        (((Finset.Ico 4 N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ) ≤
        (8 : ℝ) / (Nat.log 2 N : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hlog_rpos]
      have hcast : (((Finset.Ico 4 N).filter (fun n => ¬ P n)).card : ℝ) * (Nat.log 2 N : ℝ) ≤
          (8 : ℝ) * (N : ℝ) := by exact_mod_cast h_bad_nat
      linarith
    have h_sum_real : (((Finset.range N).filter P).card : ℝ) +
        (((Finset.range N).filter (fun n => ¬ P n)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast h_card_comp
    have h_split_real : (((Finset.range N).filter (fun n => ¬ P n)).card : ℝ) ≤
        (4 : ℝ) + (((Finset.Ico 4 N).filter (fun n => ¬ P n)).card : ℝ) := by
      exact_mod_cast h_split
    have h_div_le : (((Finset.range N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ) ≤
        (4 : ℝ) / (N : ℝ) + (((Finset.Ico 4 N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right h_split_real (le_of_lt hN_pos)
    have h_eq1 : (((Finset.range N).filter P).card : ℝ) / (N : ℝ) =
        1 - (((Finset.range N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ) := by
      field_simp [ne_of_gt hN_pos]
      linarith
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    have hle : ((Finset.range N).filter P).card ≤ N := by
      calc ((Finset.range N).filter P).card ≤ (Finset.range N).card := Finset.card_filter_le _ _
        _ = N := Finset.card_range N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_one hN_pos]
    exact_mod_cast hle

lemma c5_sSup_gt_density_tendsto_one :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun n => n < sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac})).card : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds 1) := by
  have heq : (fun N : ℕ =>
      (((Finset.range N).filter
        (fun n => n < sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac})).card : ℝ) /
        (N : ℝ)) =
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card : ℝ) / (N : ℝ)) := by
    funext N
    have hset : (Finset.range N).filter
        (fun n => n < sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac}) =
        (Finset.range N).filter
        (fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) := by
      ext n
      simp only [Finset.mem_filter, c4_exists_witness_iff_lt_sSup]
    rw [hset]
  rw [heq]
  exact c5_witness_density_tendsto_one

lemma c5_no_witness_card_Ico_le_primeCounting_sub {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    ((Finset.Ico a b).filter
      (fun n => ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card ≤
    Nat.primeCounting (b - 2) - Nat.primeCounting (a - 2) := by
  have hpc : ∀ x : ℕ, Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
    intro x
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub_eq : Nat.primeCounting (b - 2) - Nat.primeCounting (a - 2) =
      ((Finset.Ioc (a - 2) (b - 2)).filter Nat.Prime).card := by
    rw [hpc, hpc]
    have hunion : (Finset.range (b - 2 + 1)).filter Nat.Prime =
        (Finset.range (a - 2 + 1)).filter Nat.Prime ∪ (Finset.Ioc (a - 2) (b - 2)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      by_cases hp : p.Prime
      · simp only [hp, and_true]
        omega
      · simp only [hp, and_false, or_self]
    have hdisj : Disjoint ((Finset.range (a - 2 + 1)).filter Nat.Prime)
        ((Finset.Ioc (a - 2) (b - 2)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  rw [hsub_eq]
  apply Finset.card_le_card_of_injOn (fun n => n - 1)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_contra hnp
    apply hn.2
    refine ⟨n - 1, by omega, hnp, by omega, ?_⟩
    have hmf : 2 ≤ (n - 1).minFac := (Nat.minFac_prime (by omega)).two_le
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx hy
    dsimp only at hxy
    omega

lemma c5_no_witness_card_Ico_le_div_add_prime_pairs {B N : ℕ} (hB : 2 ≤ B) :
    ((Finset.Ico (B + 2) N).filter
      (fun n => ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card ≤
    N / (∏ p ∈ (Finset.Icc 1 B).filter Nat.Prime, p) +
    ∑ q ∈ (Finset.Icc 3 B).filter Nat.Prime,
      ((Finset.Ico (B + 2) N).filter (fun n => (n - 1).Prime ∧ (n - q).Prime)).card := by
  set P := ∏ p ∈ (Finset.Icc 1 B).filter Nat.Prime, p
  have hP_pos : 0 < P := by
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  let S_bad := (Finset.Ico (B + 2) N).filter
    (fun n => ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)
  let S_div := (Finset.Ico (B + 2) N).filter (fun n => P ∣ n)
  let S_pair := ((Finset.Icc 3 B).filter Nat.Prime).biUnion
    (fun q => (Finset.Ico (B + 2) N).filter (fun n => (n - 1).Prime ∧ (n - q).Prime))
  have hsub : S_bad ⊆ S_div ∪ S_pair := by
    intro n hn
    simp only [S_bad, Finset.mem_filter, Finset.mem_Ico] at hn
    rw [Finset.mem_union]
    rcases c5_no_witness_primorial_or_prime_pair hn.2 hB hn.1.1 with hdiv | ⟨q, hq, _, _, hp1, hpq⟩
    · left
      simp only [S_div, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨hn.1, hdiv⟩
    · right
      rw [Finset.mem_biUnion]
      exact ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hn.1, hp1, hpq⟩⟩
  have hdiv_le : S_div.card ≤ N / P := by
    have hcard_range : ((Finset.Icc 1 (N / P))).card = N / P := by simp
    rw [← hcard_range]
    apply Finset.card_le_card_of_injOn (fun n => n / P)
    · intro n hn
      simp only [S_div, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
      have h1 : 1 ≤ n / P := by
        rcases hn.2 with ⟨k, hk⟩
        have hkpos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk
          omega
        rw [hk, Nat.mul_div_cancel_left k hP_pos]
        exact hkpos
      have h2 : n / P ≤ N / P := Nat.div_le_div_right (le_of_lt hn.1.2)
      exact ⟨h1, h2⟩
    · intro a ha b hb hab
      simp only [S_div, Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab
      have ha_eq : P * (a / P) = a := Nat.mul_div_cancel' ha.2
      have hb_eq : P * (b / P) = b := Nat.mul_div_cancel' hb.2
      rw [← ha_eq, ← hb_eq, hab]
  calc S_bad.card ≤ (S_div ∪ S_pair).card := Finset.card_le_card hsub
    _ ≤ S_div.card + S_pair.card := Finset.card_union_le _ _
    _ ≤ N / P + ∑ q ∈ (Finset.Icc 3 B).filter Nat.Prime,
          ((Finset.Ico (B + 2) N).filter (fun n => (n - 1).Prime ∧ (n - q).Prime)).card :=
        Nat.add_le_add hdiv_le Finset.card_biUnion_le

lemma c5_sSup_witness_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    sSup {k | ∃ m < n₁, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} ≤
    sSup {k | ∃ m < n₂, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  let S₁ : Set ℕ := {k | ∃ m < n₁, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac}
  let S₂ : Set ℕ := {k | ∃ m < n₂, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac}
  by_cases hne : S₁.Nonempty
  · apply csSup_le_csSup
    · refine ⟨2 * n₂, ?_⟩
      rintro k ⟨m, hm, _, hm1, rfl⟩
      have hmf : m.minFac ≤ m := Nat.minFac_le (by omega)
      omega
    · exact hne
    · rintro k ⟨m, hm, hnp, hm1, rfl⟩
      exact ⟨m, lt_of_lt_of_le hm h, hnp, hm1, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change sSup S₁ ≤ sSup S₂
    rw [hne]
    simp

lemma c5_sSup_witness_prime_sq_succ {p : ℕ} (hp : p.Prime) :
    sSup {k | ∃ m < p * p + 1, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} = p * p + p := by
  let S : Set ℕ := {k | ∃ m < p * p + 1, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac}
  have hle : sSup S ≤ p * p + p := by
    have h1 := c4_sSup_witness_le_sub_one_add_sqrt (n := p * p + 1) (by omega)
    have hsqrt : (p * p + 1).sqrt = p := by
      have hp2 : 2 ≤ p := hp.two_le
      have hge_p : p ≤ (p * p + 1).sqrt := Nat.le_sqrt.mpr (by nlinarith)
      have hlt_p : (p * p + 1).sqrt < p + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
      omega
    have hsub : p * p + 1 - 1 = p * p := by omega
    rw [hsub, hsqrt] at h1
    exact h1
  have hge : p * p + p ≤ sSup S := by
    apply le_csSup
    · refine ⟨2 * (p * p + 1), ?_⟩
      rintro k ⟨m, hm, _, hm1, rfl⟩
      have hmf : m.minFac ≤ m := Nat.minFac_le (by omega)
      omega
    · refine ⟨p * p, by omega, ?_, ?_, ?_⟩
      · exact Nat.not_prime_mul hp.ne_one hp.ne_one
      · have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      · have hmf : (p * p).minFac = p := by
          have hr : (p * p).minFac.Prime := Nat.minFac_prime (by have := hp.two_le; nlinarith)
          have hdvd : (p * p).minFac ∣ p * p := Nat.minFac_dvd _
          rcases hr.dvd_mul.mp hdvd with h | h <;> exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h
        rw [hmf]
  exact le_antisymm hle hge

lemma c5_exists_ge_sSup_witness_gt_add (N K : ℕ) :
    ∃ n ≥ N, n + K < sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max N (K + 2))
  have hpN : N ≤ p := le_trans (le_max_left _ _) hp_ge
  have hpK : K + 2 ≤ p := le_trans (le_max_right _ _) hp_ge
  refine ⟨p * p + 1, ?_, ?_⟩
  · have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  · rw [c5_sSup_witness_prime_sq_succ hp]
    omega

lemma c5_exists_witness_run_of_length (k : ℕ) :
    ∃ a : ℕ, ∀ n ∈ Finset.Ico a (a + k),
      ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (k + 2)
  refine ⟨p * p + 1, fun n hn => ?_⟩
  simp only [Finset.mem_Ico] at hn
  exact c4_exists_witness_of_prime_sq_window hp (by omega) (by omega)

lemma c5_exists_witness_of_three_consecutive_even {n : ℕ} (hn : 6 ≤ n) :
    (∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ∨
    (∃ m < n + 2, ¬ m.Prime ∧ 1 < m ∧ n + 2 < m + m.minFac) ∨
    (∃ m < n + 4, ¬ m.Prime ∧ 1 < m ∧ n + 4 < m + m.minFac) := by
  have hsub1 : ∀ x : ℕ, 4 ≤ x → ¬ (x - 1).Prime →
      ∃ m < x, ¬ m.Prime ∧ 1 < m ∧ x < m + m.minFac := by
    intro x hx hnp
    refine ⟨x - 1, by omega, hnp, by omega, ?_⟩
    have hmf : 2 ≤ (x - 1).minFac := (Nat.minFac_prime (by omega)).two_le
    omega
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · right; right
    apply hsub1 (n + 4) (by omega)
    intro hp
    have hdvd : 3 ∣ n + 4 - 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  · left
    apply hsub1 n (by omega)
    intro hp
    have hdvd : 3 ∣ n - 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  · right; left
    apply hsub1 (n + 2) (by omega)
    intro hp
    have hdvd : 3 ∣ n + 2 - 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega

lemma c5_sSup_witness_ge_of_witness {n m : ℕ} (hmn : m < n) (hnp : ¬ m.Prime) (hm1 : 1 < m) :
    m + m.minFac ≤ sSup {k | ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ k = m + m.minFac} := by
  apply le_csSup
  · refine ⟨2 * n, ?_⟩
    rintro k ⟨m', hm', _, hm'1, rfl⟩
    have hmf : m'.minFac ≤ m' := Nat.minFac_le (by omega)
    omega
  · exact ⟨m, hmn, hnp, hm1, rfl⟩

lemma c5_no_witness_card_range_le_add_primeCounting (N : ℕ) :
    ((Finset.range N).filter
      (fun n => ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card ≤
    4 + Nat.primeCounting N := by
  let P : ℕ → Prop := fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac
  have hsub : (Finset.range N).filter (fun n => ¬ P n) ⊆
      Finset.range 4 ∪ (Finset.Ico 4 N).filter (fun n => ¬ P n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hn ⊢
    by_cases h4 : n < 4
    · exact Or.inl h4
    · exact Or.inr ⟨⟨by omega, hn.1⟩, hn.2⟩
  calc ((Finset.range N).filter (fun n => ¬ P n)).card
      ≤ (Finset.range 4 ∪ (Finset.Ico 4 N).filter (fun n => ¬ P n)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range 4).card + ((Finset.Ico 4 N).filter (fun n => ¬ P n)).card :=
        Finset.card_union_le _ _
    _ ≤ 4 + Nat.primeCounting N := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left (c5_no_witness_card_Ico_le_primeCounting N) 4

lemma c5_no_witness_iff_forall_prime_div_minFac_lt {n : ℕ} :
    (¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac) ↔
    ∀ p, p.Prime → p * p < n → ¬ p ∣ n → (n / p).minFac < p := by
  rw [c5_exists_witness_iff_exists_prime_div_rough]
  constructor
  · intro h p hp hp2 hnd
    by_contra hge
    exact h ⟨p, hp, hp2, hnd, by omega⟩
  · rintro h ⟨p, hp, hp2, hnd, hle⟩
    have hlt := h p hp hp2 hnd
    omega

lemma c5_no_witness_density_tendsto_zero :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun n => ¬ ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  let P : ℕ → Prop := fun n => ∃ m < n, ¬ m.Prime ∧ 1 < m ∧ n < m + m.minFac
  have h1 : Filter.Tendsto
      (fun N : ℕ => (1 : ℝ) - (((Finset.range N).filter P).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).sub c5_witness_density_tendsto_one
    simpa using h
  refine h1.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum : ((Finset.range N).filter P).card +
      ((Finset.range N).filter (fun n => ¬ P n)).card = N := by
    have hunion : (Finset.range N).filter P ∪ (Finset.range N).filter (fun n => ¬ P n) =
        Finset.range N := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases hp : P x <;> simp [hp]
    have hdisj : Disjoint ((Finset.range N).filter P)
        ((Finset.range N).filter (fun n => ¬ P n)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hsum_real : (((Finset.range N).filter P).card : ℝ) +
      (((Finset.range N).filter (fun n => ¬ P n)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hsum
  field_simp [ne_of_gt hN_pos]
  linarith
