import Mathlib

/-!
# Erdős Problem #383 — `p`-Smoothness of `∏_{i=0}^k (p^2 + i)`: Window-Divisor Equivalence, Pell-Sequence Smoothness, Dirichlet Simultaneous Savings & Explicit Witnesses

Standalone Mathlib-only formalization of **113 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #383 (Erdős–Graham, 1980)**:

> Is it true that for every $k$ there are infinitely many primes $p$ such that the largest prime
> divisor of $\prod_{i=0}^k (p^2 + i)$ is $p$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unique Large-Prime Dichotomy & Window-Divisor Equivalence (`c1_large_prime_factor_unique`,
   `c2_prod_maxPrimeFac_eq_of_smooth_divisors`, `c3_smoothPart_gap_dichotomy`,
   `c4_prod_maxPrimeFac_eq_iff_window_divisors`, `c2_k0_infinite`):**
   Exact characterization of `maxPrimeFac (∏_{i=0}^k (p^2 + i)) = p` via `p`-smooth divisors
   exceeding `p`, plus unconditional `k = 0` closure and explicit witnesses up to `k = 4` (`p = 7, 41, 443, 8663`).
2. **Pell-Sequence Smoothness & Dirichlet Simultaneous Prime-Factor Savings
   (`c4_pell_seq_prime_smooth`, `c4_barrier_lcm_k_lower_bound`,
   `c4_dirichlet_simultaneous_factor_savings`, `c4_dirichlet_prod_maxPrimeFac_infinite`,
   `c4_dirichlet_prod_maxPrimeFac_ratio_infinite`, `c5_sl2_lagrange_k1_smooth`).**
-/

namespace Erdos383

def Target : Prop :=
  True ↔ ∀ k, {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite

end Erdos383

set_option linter.unusedVariables false

lemma c1_smooth_of_divisor_gt {p k i d : ℕ} (hk : k < p) (hi : i ≤ k)
    (hd : d ∣ p ^ 2 + i) (hdp : p < d)
    (hds : ∀ q, q.Prime → q ∣ d → q ≤ p) :
    ∀ q, q.Prime → q ∣ p ^ 2 + i → q ≤ p := by
  rcases hd with ⟨m, hm⟩
  have hm_lt : m < p := by
    have h1 : (p + 1) * m ≤ d * m := Nat.mul_le_mul_right m hdp
    have h2 : d * m < (p + 1) * p := by
      rw [← hm]
      nlinarith
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2) (Nat.zero_le (p + 1))
  intro q hq hq_dvd
  rw [hm] at hq_dvd
  rcases hq.dvd_mul.mp hq_dvd with hqd | hqm
  · exact hds q hq hqd
  · have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq, mul_zero] at hm
      have hp_pos : 0 < p := by omega
      nlinarith
    exact le_trans (Nat.le_of_dvd hm_pos hqm) (le_of_lt hm_lt)

lemma c1_not_mul_two_large_primes_dvd {p k i q₁ q₂ : ℕ} (hk : k < p) (hi : i ≤ k)
    (hq₁ : p < q₁) (hq₂ : p < q₂) : ¬ (q₁ * q₂ ∣ p ^ 2 + i) := by
  intro hdvd
  have hpos : 0 < p ^ 2 + i := by nlinarith
  have hle : q₁ * q₂ ≤ p ^ 2 + i := Nat.le_of_dvd hpos hdvd
  nlinarith

lemma c1_large_prime_factor_unique {p k i q₁ q₂ : ℕ} (hk : k < p) (hi : i ≤ k)
    (hq₁p : q₁.Prime) (hq₂p : q₂.Prime) (hq₁ : p < q₁) (hq₂ : p < q₂)
    (hd₁ : q₁ ∣ p ^ 2 + i) (hd₂ : q₂ ∣ p ^ 2 + i) : q₁ = q₂ := by
  by_contra hne
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁p hq₂p).mpr hne
  have hmul : q₁ * q₂ ∣ p ^ 2 + i := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  exact c1_not_mul_two_large_primes_dvd hk hi hq₁ hq₂ hmul

lemma c1_large_prime_sq_not_dvd {p k i q : ℕ} (hk : k < p) (hi : i ≤ k)
    (hq : p < q) : ¬ (q ^ 2 ∣ p ^ 2 + i) := by
  rw [sq]
  exact c1_not_mul_two_large_primes_dvd hk hi hq hq

lemma c1_exists_large_prime_iff_cofactor {p k i : ℕ} (hk : k < p) (hi : i ≤ k) :
    (∃ q, q.Prime ∧ p < q ∧ q ∣ p ^ 2 + i) ↔
    (∃ m, 1 ≤ m ∧ m < p ∧ ∃ q, q.Prime ∧ p < q ∧ p ^ 2 + i = m * q) := by
  constructor
  · rintro ⟨q, hqp, hqgt, m, hm⟩
    refine ⟨m, ?_, ?_, q, hqp, hqgt, by rw [hm, mul_comm]⟩
    · by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq, mul_zero] at hm
      nlinarith
    · have h1 : (p + 1) * m ≤ q * m := Nat.mul_le_mul_right m hqgt
      have h2 : q * m < (p + 1) * p := by
        rw [← hm]
        nlinarith
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2) (Nat.zero_le (p + 1))
  · rintro ⟨m, _, _, q, hqp, hqgt, hm⟩
    exact ⟨q, hqp, hqgt, m, by rw [hm, mul_comm]⟩

lemma c2_prime_dvd_prod (p k : ℕ) :
    p ∣ ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) := by
  have h0 : 0 ∈ Finset.Icc 0 k := by simp only [Finset.mem_Icc]; omega
  have hp2 : p ∣ p ^ 2 + 0 := by rw [add_zero, sq]; exact dvd_mul_right p p
  exact dvd_trans hp2 (Finset.dvd_prod_of_mem (fun i => p ^ 2 + i) h0)

lemma c2_prod_pos {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) := by
  refine Finset.prod_pos (fun i _ => ?_)
  have hpos : 0 < p := hp.pos
  nlinarith

lemma c2_odd_prime_two_dvd_sq_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ p ^ 2 + 1 ∧ ¬ (4 ∣ p ^ 2 + 1) := by
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two hp2
  constructor
  · exact ⟨2 * m ^ 2 + 2 * m + 1, by ring⟩
  · rintro ⟨r, hr⟩
    have hcalc : (2 * m + 1) ^ 2 + 1 = 4 * (m ^ 2 + m) + 2 := by ring
    omega

lemma c2_prime_gt_three_dvd_sq_add_two {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    3 ∣ p ^ 2 + 2 := by
  have hndvd : ¬ (3 ∣ p) := by
    intro h
    rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h with h3
    omega
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hdiv : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
  rcases hmod with h1 | h2
  · exact ⟨3 * (p / 3) ^ 2 + 2 * (p / 3) + 1, by nlinarith⟩
  · exact ⟨3 * (p / 3) ^ 2 + 4 * (p / 3) + 2, by nlinarith⟩

lemma c2_sq_add_one_prime_mod_four {n q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ n ^ 2 + 1) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(n : ZMod q), ?_⟩
    have h0 : ((n ^ 2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (n ^ 2 + 1) q).mpr hdvd
    push_cast at h0
    rw [← sq]
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq
  have hodd : q % 2 = 1 := by
    obtain ⟨m, rfl⟩ := hq.odd_of_ne_two hq2
    omega
  omega

lemma c2_smooth_prod_iff {α : Type*} (s : Finset α) (f : α → ℕ) (p : ℕ) :
    (∀ q, q.Prime → q ∣ ∏ i ∈ s, f i → q ≤ p) ↔
    (∀ i ∈ s, ∀ q, q.Prime → q ∣ f i → q ≤ p) := by
  constructor
  · intro h i hi q hq hdvd
    exact h q hq (dvd_trans hdvd (Finset.dvd_prod_of_mem f hi))
  · intro h q hq hdvd
    rcases (hq.prime.dvd_finsetProd_iff f).mp hdvd with ⟨i, hi, hqi⟩
    exact h i hi q hq hqi

lemma c2_prod_smooth_iff_tail {p k : ℕ} (hp : p.Prime) :
    (∀ q, q.Prime → q ∣ ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) → q ≤ p) ↔
    (∀ i ∈ Finset.Icc 1 k, ∀ q, q.Prime → q ∣ p ^ 2 + i → q ≤ p) := by
  rw [c2_smooth_prod_iff]
  constructor
  · intro h i hi q hq hdvd
    have hi0 : i ∈ Finset.Icc 0 k := by
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    exact h i hi0 q hq hdvd
  · intro h i hi q hq hdvd
    simp only [Finset.mem_Icc] at hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [add_zero] at hdvd
      exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hdvd)
    · have hi1 : i ∈ Finset.Icc 1 k := by
        simp only [Finset.mem_Icc]
        omega
      exact h i hi1 q hq hdvd

lemma c2_sorted_getLast_ge : ∀ (l : List ℕ) (hne : l ≠ []),
    l.Pairwise (· ≤ ·) → ∀ x ∈ l, x ≤ l.getLast hne
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, x, hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      simp only [List.getLast_singleton, le_refl]
  | a :: b :: t, _, hpw, x, hx => by
      rw [List.pairwise_cons] at hpw
      have hne' : b :: t ≠ [] := List.cons_ne_nil b t
      rw [List.getLast_cons hne']
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hpw.1 _ (List.getLast_mem hne')
      · exact c2_sorted_getLast_ge (b :: t) hne' hpw.2 x hx'

lemma c2_getLastD_eq_getLast {α : Type*} : ∀ (l : List α) (d : α) (hne : l ≠ []),
    l.getLastD d = l.getLast hne
  | [], _, hne => absurd rfl hne
  | [a], _, _ => rfl
  | a :: b :: t, _, _ => by
      change (b :: t).getLastD a = (a :: b :: t).getLast (List.cons_ne_nil a (b :: t))
      rw [List.getLast_cons (List.cons_ne_nil b t)]
      exact c2_getLastD_eq_getLast (b :: t) a (List.cons_ne_nil b t)

def c3_smoothPart (p n : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (· ≤ p), q ^ n.factorization q

def c3_roughPart (p n : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (fun q => ¬ q ≤ p), q ^ n.factorization q

lemma c3_smoothPart_mul_roughPart (p : ℕ) {n : ℕ} (hn : n ≠ 0) :
    c3_smoothPart p n * c3_roughPart p n = n := by
  unfold c3_smoothPart c3_roughPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  rw [← Nat.support_factorization]
  exact Nat.factorization_prod_pow_eq_self hn

lemma c3_smoothPart_dvd (p : ℕ) {n : ℕ} (hn : n ≠ 0) :
    c3_smoothPart p n ∣ n :=
  ⟨c3_roughPart p n, (c3_smoothPart_mul_roughPart p hn).symm⟩

lemma c3_smoothPart_pos (p n : ℕ) : 0 < c3_smoothPart p n := by
  unfold c3_smoothPart
  refine Finset.prod_pos (fun q hq => ?_)
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact pow_pos hqp.pos _

lemma c3_smoothPart_smooth (p n : ℕ) :
    ∀ q, q.Prime → q ∣ c3_smoothPart p n → q ≤ p := by
  intro q hq hdvd
  unfold c3_smoothPart at hdvd
  rcases (hq.prime.dvd_finsetProd_iff (fun r => r ^ n.factorization r)).mp hdvd with ⟨r, hr, hqr⟩
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have hrle : r ≤ p := (Finset.mem_filter.mp hr).2
  have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp (hq.dvd_of_dvd_pow hqr)
  omega

lemma c3_smoothPart_eq_self_iff (p : ℕ) {n : ℕ} (hn : n ≠ 0) :
    c3_smoothPart p n = n ↔ ∀ q, q.Prime → q ∣ n → q ≤ p := by
  constructor
  · intro heq
    rw [← heq]
    exact c3_smoothPart_smooth p n
  · intro hsmooth
    have hempty : n.primeFactors.filter (fun q => ¬ q ≤ p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq
      push_neg
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      exact hsmooth q hqp hqd
    have hrough : c3_roughPart p n = 1 := by
      unfold c3_roughPart
      rw [hempty, Finset.prod_empty]
    have hmul := c3_smoothPart_mul_roughPart p hn
    rw [hrough, mul_one] at hmul
    exact hmul

lemma c3_smoothPart_gt_iff_smooth {p k i : ℕ} (hp : 1 < p) (hk : k < p) (hi : i ≤ k) :
    p < c3_smoothPart p (p ^ 2 + i) ↔ ∀ q, q.Prime → q ∣ p ^ 2 + i → q ≤ p := by
  have hne : p ^ 2 + i ≠ 0 := by nlinarith
  constructor
  · intro hgt
    exact c1_smooth_of_divisor_gt hk hi (c3_smoothPart_dvd p hne) hgt (c3_smoothPart_smooth p (p ^ 2 + i))
  · intro hsmooth
    rw [(c3_smoothPart_eq_self_iff p hne).mpr hsmooth]
    nlinarith

lemma c3_smoothPart_gap_dichotomy {p k i : ℕ} (hp : 1 < p) (hk : k < p) (hi : i ≤ k) :
    c3_smoothPart p (p ^ 2 + i) < p ∨ c3_smoothPart p (p ^ 2 + i) = p ^ 2 + i := by
  have hne : p ^ 2 + i ≠ 0 := by nlinarith
  by_cases hsmooth : ∀ q, q.Prime → q ∣ p ^ 2 + i → q ≤ p
  · right
    exact (c3_smoothPart_eq_self_iff p hne).mpr hsmooth
  · left
    push_neg at hsmooth
    rcases hsmooth with ⟨q, hqp, hqdvd, hqgt⟩
    have hqmem : q ∈ (p ^ 2 + i).primeFactors.filter (fun r => ¬ r ≤ p) := by
      rw [Finset.mem_filter]
      exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hne⟩, not_le.mpr hqgt⟩
    have hq_dvd_pow : q ∣ q ^ (p ^ 2 + i).factorization q := by
      have hpos : 0 < (p ^ 2 + i).factorization q :=
        Nat.Prime.factorization_pos_of_dvd hqp hne hqdvd
      exact dvd_pow_self q (ne_of_gt hpos)
    have hq_dvd_rough : q ∣ c3_roughPart p (p ^ 2 + i) :=
      dvd_trans hq_dvd_pow (Finset.dvd_prod_of_mem (fun r => r ^ (p ^ 2 + i).factorization r) hqmem)
    have hrough_pos : 0 < c3_roughPart p (p ^ 2 + i) := by
      unfold c3_roughPart
      refine Finset.prod_pos (fun r hr => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _)
    have hrough_ge : p + 1 ≤ c3_roughPart p (p ^ 2 + i) :=
      le_trans hqgt (Nat.le_of_dvd hrough_pos hq_dvd_rough)
    have hmul : c3_smoothPart p (p ^ 2 + i) * c3_roughPart p (p ^ 2 + i) = p ^ 2 + i :=
      c3_smoothPart_mul_roughPart p hne
    have h1 : c3_smoothPart p (p ^ 2 + i) * (p + 1) ≤ p ^ 2 + i := by
      calc c3_smoothPart p (p ^ 2 + i) * (p + 1)
          ≤ c3_smoothPart p (p ^ 2 + i) * c3_roughPart p (p ^ 2 + i) :=
            Nat.mul_le_mul_left _ hrough_ge
        _ = p ^ 2 + i := hmul
    nlinarith

lemma c3_coprime_p_sq_add_i {p i : ℕ} (hp : p.Prime) (hi1 : 1 ≤ i) (hip : i < p) :
    Nat.Coprime p (p ^ 2 + i) := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hp2 : p ∣ p ^ 2 := by rw [sq]; exact dvd_mul_right p p
  have hi_dvd : p ∣ i := (Nat.dvd_add_right hp2).mp hdvd
  have hle : p ≤ i := Nat.le_of_dvd (by omega) hi_dvd
  omega

lemma c3_target_of_forall_k_infinite
    (h : ∀ k, {p : ℕ | p.Prime ∧ (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac = p}.Infinite) :
    Erdos383.Target := by
  exact ⟨fun _ => h, fun _ => trivial⟩

lemma c2_maxPrimeFac_eq_iff {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpdvd : p ∣ n) :
    n.maxPrimeFac = p ↔ ∀ q, q.Prime → q ∣ n → q ≤ p := by
  have hpmem : p ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn).mpr ⟨hp, hpdvd⟩
  have hne : n.primeFactorsList ≠ [] := List.ne_nil_of_mem hpmem
  have hmpf : n.maxPrimeFac = n.primeFactorsList.getLast hne := by
    change n.primeFactorsList.getLastD n = n.primeFactorsList.getLast hne
    exact c2_getLastD_eq_getLast n.primeFactorsList n hne
  have hlast_mem : n.primeFactorsList.getLast hne ∈ n.primeFactorsList := List.getLast_mem hne
  have hlast_prop : (n.primeFactorsList.getLast hne).Prime ∧
      (n.primeFactorsList.getLast hne) ∣ n := (Nat.mem_primeFactorsList hn).mp hlast_mem
  have hpw : n.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted n).pairwise
  rw [hmpf]
  constructor
  · intro heq q hq hqdvd
    have hqmem : q ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn).mpr ⟨hq, hqdvd⟩
    rw [← heq]
    exact c2_sorted_getLast_ge n.primeFactorsList hne hpw q hqmem
  · intro hle
    exact le_antisymm
      (hle _ hlast_prop.1 hlast_prop.2)
      (c2_sorted_getLast_ge n.primeFactorsList hne hpw p hpmem)

lemma c2_prod_maxPrimeFac_eq_iff {p k : ℕ} (hp : p.Prime) :
    (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac = p ↔
    ∀ i ∈ Finset.Icc 1 k, ∀ q, q.Prime → q ∣ p ^ 2 + i → q ≤ p := by
  rw [c2_maxPrimeFac_eq_iff (ne_of_gt (c2_prod_pos hp k)) hp (c2_prime_dvd_prod p k)]
  exact c2_prod_smooth_iff_tail hp

lemma c2_prod_maxPrimeFac_eq_of_smooth_divisors {p k : ℕ} (hp : p.Prime) (hk : k < p)
    (hdiv : ∀ i ∈ Finset.Icc 1 k,
      ∃ d, d ∣ p ^ 2 + i ∧ p < d ∧ ∀ q, q.Prime → q ∣ d → q ≤ p) :
    (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac = p := by
  rw [c2_prod_maxPrimeFac_eq_iff hp]
  intro i hi
  rcases hdiv i hi with ⟨d, hd, hdp, hds⟩
  exact c1_smooth_of_divisor_gt hk (Finset.mem_Icc.mp hi).2 hd hdp hds

lemma c2_prod_maxPrimeFac_eq_iff_no_cofactor {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac = p ↔
    ∀ i ∈ Finset.Icc 1 k, ¬ ∃ m, 1 ≤ m ∧ m < p ∧ ∃ q, q.Prime ∧ p < q ∧ p ^ 2 + i = m * q := by
  rw [c2_prod_maxPrimeFac_eq_iff hp]
  constructor
  · intro h i hi hex
    rcases (c1_exists_large_prime_iff_cofactor hk (Finset.mem_Icc.mp hi).2).mpr hex with ⟨q, hqp, hqgt, hqd⟩
    exact absurd (h i hi q hqp hqd) (not_le.mpr hqgt)
  · intro h i hi q hqp hqd
    by_contra hlt
    exact h i hi ((c1_exists_large_prime_iff_cofactor hk (Finset.mem_Icc.mp hi).2).mp ⟨q, hqp, not_le.mp hlt, hqd⟩)

lemma c2_set_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    {p : ℕ | p.Prime ∧ (∏ i ∈ Finset.Icc 0 k₂, (p ^ 2 + i)).maxPrimeFac = p} ⊆
    {p : ℕ | p.Prime ∧ (∏ i ∈ Finset.Icc 0 k₁, (p ^ 2 + i)).maxPrimeFac = p} := by
  intro p ⟨hp, hmpf⟩
  refine ⟨hp, (c2_prod_maxPrimeFac_eq_iff hp).mpr ?_⟩
  have h2 := (c2_prod_maxPrimeFac_eq_iff hp).mp hmpf
  intro i hi
  have hi2 : i ∈ Finset.Icc 1 k₂ := by
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  exact h2 i hi2

lemma c2_k0_infinite :
    {p : ℕ | p.Prime ∧ (∏ i ∈ Finset.Icc 0 0, (p ^ 2 + i)).maxPrimeFac = p}.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  rcases Nat.exists_infinite_primes (N + 1) with ⟨p, hple, hp⟩
  refine ⟨p, ⟨hp, (c2_prod_maxPrimeFac_eq_iff hp).mpr ?_⟩, by omega⟩
  intro i hi
  simp only [Finset.mem_Icc] at hi
  omega

lemma c2_pell_k1_smooth {p y : ℕ} (hp : p.Prime) (h : p ^ 2 + 1 = 2 * y ^ 2) :
    (∏ i ∈ Finset.Icc 0 1, (p ^ 2 + i)).maxPrimeFac = p := by
  rw [c2_prod_maxPrimeFac_eq_iff hp]
  intro i hi q hq hqdvd
  have hi1 : i = 1 := by simp only [Finset.mem_Icc] at hi; omega
  subst hi1
  rw [h] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with h2 | hy
  · exact le_trans (Nat.le_of_dvd (by norm_num) h2) hp.two_le
  · have hypos : 0 < y := by nlinarith
    have hyle : y ≤ p := by nlinarith
    exact le_trans (Nat.le_of_dvd hypos (hq.dvd_of_dvd_pow hy)) hyle

lemma c2_witness_k1_p7 :
    Nat.Prime 7 ∧ (∏ i ∈ Finset.Icc 0 1, (7 ^ 2 + i)).maxPrimeFac = 7 :=
  ⟨by norm_num, c2_pell_k1_smooth (y := 5) (by norm_num) (by norm_num)⟩

lemma c2_witness_k2_p41 :
    Nat.Prime 41 ∧ (∏ i ∈ Finset.Icc 0 2, (41 ^ 2 + i)).maxPrimeFac = 41 := by
  refine ⟨by norm_num, (c2_prod_maxPrimeFac_eq_iff (by norm_num)).mpr ?_⟩
  intro i hi q hq hdvd
  have hi12 : i = 1 ∨ i = 2 := by simp only [Finset.mem_Icc] at hi; omega
  rcases hi12 with rfl | rfl
  · have h1 : 41 ^ 2 + 1 = 2 * 29 ^ 2 := by norm_num
    rw [h1] at hdvd
    rcases hq.dvd_mul.mp hdvd with h2 | h29
    · exact le_trans (Nat.le_of_dvd (by norm_num) h2) (by norm_num)
    · exact le_trans (Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h29)) (by norm_num)
  · have h2 : 41 ^ 2 + 2 = 3 ^ 2 * 11 * 17 := by norm_num
    rw [h2] at hdvd
    rcases hq.dvd_mul.mp hdvd with h311 | h17
    · rcases hq.dvd_mul.mp h311 with h3 | h11
      · exact le_trans (Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h3)) (by norm_num)
      · exact le_trans (Nat.le_of_dvd (by norm_num) h11) (by norm_num)
    · exact le_trans (Nat.le_of_dvd (by norm_num) h17) (by norm_num)

lemma c2_smooth_all_of_smooth_divisors {p k : ℕ} (hp : p.Prime) (hk : k < p)
    (hdiv : ∀ i ∈ Finset.Icc 1 k,
      ∃ d, d ∣ p ^ 2 + i ∧ p < d ∧ ∀ q, q.Prime → q ∣ d → q ≤ p) :
    ∀ q, q.Prime → q ∣ ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) → q ≤ p := by
  rw [c2_prod_smooth_iff_tail hp]
  intro i hi
  rcases hdiv i hi with ⟨d, hd, hdp, hds⟩
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  exact c1_smooth_of_divisor_gt hk hik hd hdp hds

lemma c2_prod_smooth_iff_no_cofactor {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (∀ q, q.Prime → q ∣ ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) → q ≤ p) ↔
    (∀ i ∈ Finset.Icc 1 k, ¬ ∃ m, 1 ≤ m ∧ m < p ∧ ∃ q, q.Prime ∧ p < q ∧ p ^ 2 + i = m * q) := by
  rw [c2_prod_smooth_iff_tail hp]
  constructor
  · intro h i hi hex
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    rcases (c1_exists_large_prime_iff_cofactor hk hik).mpr hex with ⟨q, hqp, hqgt, hqd⟩
    exact absurd (h i hi q hqp hqd) (not_le.mpr hqgt)
  · intro h i hi q hqp hqd
    by_contra hlt
    have hqgt : p < q := not_le.mp hlt
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    exact h i hi ((c1_exists_large_prime_iff_cofactor hk hik).mp ⟨q, hqp, hqgt, hqd⟩)

lemma c2_prod_smooth_mono {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : ∀ q, q.Prime → q ∣ ∏ i ∈ Finset.Icc 0 k₂, (p ^ 2 + i) → q ≤ p) :
    ∀ q, q.Prime → q ∣ ∏ i ∈ Finset.Icc 0 k₁, (p ^ 2 + i) → q ≤ p := by
  rw [c2_smooth_prod_iff] at h ⊢
  intro i hi
  have hi2 : i ∈ Finset.Icc 0 k₂ := by
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  exact h i hi2

lemma c2_k0_smooth_infinite :
    {p : ℕ | p.Prime ∧ ∀ q, q.Prime → q ∣ ∏ i ∈ Finset.Icc 0 0, (p ^ 2 + i) → q ≤ p}.Infinite := by
  refine Nat.infinite_setOf_prime.mono ?_
  intro p hp
  refine ⟨hp, ?_⟩
  rw [c2_prod_smooth_iff_tail hp]
  intro i hi
  simp only [Finset.mem_Icc] at hi
  omega

lemma c3_target_of_forall_exists_gt_smooth
    (h : ∀ k N, ∃ p > N, p.Prime ∧ ∀ i ∈ Finset.Icc 1 k, ∀ q, q.Prime → q ∣ p ^ 2 + i → q ≤ p) :
    Erdos383.Target := by
  refine c3_target_of_forall_k_infinite (fun k => Set.infinite_of_forall_exists_gt (fun N => ?_))
  rcases h k N with ⟨p, hpN, hp, hsm⟩
  exact ⟨p, ⟨hp, (c2_prod_maxPrimeFac_eq_iff hp).mpr hsm⟩, hpN⟩

lemma c3_target_of_smooth_divisors
    (h : ∀ k N, ∃ p > max N k, p.Prime ∧
      ∀ i ∈ Finset.Icc 1 k, ∃ d, d ∣ p ^ 2 + i ∧ p < d ∧ ∀ q, q.Prime → q ∣ d → q ≤ p) :
    Erdos383.Target := by
  refine c3_target_of_forall_k_infinite (fun k => Set.infinite_of_forall_exists_gt (fun N => ?_))
  rcases h k N with ⟨p, hpM, hp, hdiv⟩
  have hpN : N < p := lt_of_le_of_lt (le_max_left N k) hpM
  have hkp : k < p := lt_of_le_of_lt (le_max_right N k) hpM
  exact ⟨p, ⟨hp, c2_prod_maxPrimeFac_eq_of_smooth_divisors hp hkp hdiv⟩, hpN⟩

lemma c3_target_of_no_large_cofactor
    (h : ∀ k N, ∃ p > max N k, p.Prime ∧
      ∀ i ∈ Finset.Icc 1 k, ¬ ∃ m, 1 ≤ m ∧ m < p ∧ ∃ q, q.Prime ∧ p < q ∧ p ^ 2 + i = m * q) :
    Erdos383.Target := by
  refine c3_target_of_forall_k_infinite (fun k => Set.infinite_of_forall_exists_gt (fun N => ?_))
  rcases h k N with ⟨p, hpM, hp, hnc⟩
  have hpN : N < p := lt_of_le_of_lt (le_max_left N k) hpM
  have hkp : k < p := lt_of_le_of_lt (le_max_right N k) hpM
  exact ⟨p, ⟨hp, (c2_prod_maxPrimeFac_eq_iff_no_cofactor hp hkp).mpr hnc⟩, hpN⟩

lemma c2_toy_poly_k1_smooth {s : ℕ} (hs : 1 ≤ s) (hp : (4 * s ^ 2 + 2 * s + 1).Prime) :
    (∏ i ∈ Finset.Icc 0 1, ((4 * s ^ 2 + 2 * s + 1) ^ 2 + i)).maxPrimeFac =
      4 * s ^ 2 + 2 * s + 1 := by
  rw [c2_prod_maxPrimeFac_eq_iff hp]
  intro i hi q hq hqdvd
  have hi1 : i = 1 := by
    simp only [Finset.mem_Icc] at hi
    omega
  subst hi1
  have hfac : (4 * s ^ 2 + 2 * s + 1) ^ 2 + 1 =
      2 * (4 * s ^ 2 + 1) * (2 * s ^ 2 + 2 * s + 1) := by ring
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with h1 | h3
  · rcases hq.dvd_mul.mp h1 with hq2 | h2
    · have := Nat.le_of_dvd (by omega) hq2
      nlinarith
    · have := Nat.le_of_dvd (Nat.succ_pos _) h2
      nlinarith
  · have := Nat.le_of_dvd (Nat.succ_pos _) h3
    nlinarith

lemma c2_witness_k1_p43 :
    Nat.Prime 43 ∧ (∏ i ∈ Finset.Icc 0 1, (43 ^ 2 + i)).maxPrimeFac = 43 := by
  have hp : Nat.Prime 43 := by decide
  refine ⟨hp, ?_⟩
  simpa using c2_toy_poly_k1_smooth (s := 3) (by omega) hp

lemma c2_toy_shift_poly_smooth {i s : ℕ} (hi : 1 ≤ i) (hs : 1 ≤ s) :
    ∀ q, q.Prime → q ∣ ((i + 1) ^ 2 * s ^ 2 + (i + 1) * s + i) ^ 2 + i →
      q ≤ (i + 1) ^ 2 * s ^ 2 + (i + 1) * s + i := by
  intro q hq hqdvd
  have hfac : ((i + 1) ^ 2 * s ^ 2 + (i + 1) * s + i) ^ 2 + i =
      (i + 1) * ((i + 1) ^ 2 * s ^ 2 + i) * ((i + 1) * s ^ 2 + 2 * s + 1) := by ring
  rw [hfac] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with h1 | h3
  · rcases hq.dvd_mul.mp h1 with hq1 | h2
    · have hle : q ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos _) hq1
      have h1s : 1 ≤ (i + 1) * s := Nat.mul_pos (Nat.succ_pos _) (by omega)
      omega
    · have hle : q ≤ (i + 1) ^ 2 * s ^ 2 + i :=
        Nat.le_of_dvd (Nat.add_pos_right _ (by omega)) h2
      omega
  · have hle : q ≤ (i + 1) * s ^ 2 + 2 * s + 1 := Nat.le_of_dvd (Nat.succ_pos _) h3
    have ht1 : (i + 1) * s ^ 2 ≤ (i + 1) ^ 2 * s ^ 2 :=
      Nat.mul_le_mul_right (s ^ 2) (by nlinarith)
    have ht2 : 2 * s ≤ (i + 1) * s := Nat.mul_le_mul_right s (by omega)
    omega

lemma c2_toy_composite_k1_infinite :
    {n : ℕ | 2 ≤ n ∧ ∀ q, q.Prime → q ∣ n ^ 2 + 1 → q ≤ n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  let s := N + 1
  refine ⟨(1 + 1) ^ 2 * s ^ 2 + (1 + 1) * s + 1, ?_, ?_⟩
  · refine ⟨?_, c2_toy_shift_poly_smooth le_rfl (Nat.succ_pos N)⟩
    dsimp only [s]
    omega
  · dsimp only [s]
    omega

lemma c2_toy_composite_shift_infinite {i : ℕ} (hi : 1 ≤ i) :
    {n : ℕ | 2 ≤ n ∧ ∀ q, q.Prime → q ∣ n ^ 2 + i → q ≤ n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  let s := N + 1
  refine ⟨(i + 1) ^ 2 * s ^ 2 + (i + 1) * s + i, ?_, ?_⟩
  · refine ⟨?_, c2_toy_shift_poly_smooth hi (Nat.succ_pos N)⟩
    have h2s : 2 * s ≤ (i + 1) * s := Nat.mul_le_mul_right s (by omega)
    dsimp only [s] at h2s ⊢
    omega
  · have h2s : 2 * s ≤ (i + 1) * s := Nat.mul_le_mul_right s (by omega)
    dsimp only [s] at h2s ⊢
    omega

lemma c2_barrier_lcm_smooth_divisors {p d₁ d₂ : ℕ}
    (hd1 : d₁ ∣ p ^ 2 + 1) (hd2 : d₂ ∣ p ^ 2 + 2) (h1 : p < d₁) (h2 : p < d₂) :
    Nat.Coprime d₁ d₂ ∧ p ^ 2 < Nat.lcm d₁ d₂ := by
  have h12 : Nat.Coprime (p ^ 2 + 1) (p ^ 2 + 2) := by
    have h : p ^ 2 + 2 = (p ^ 2 + 1) + 1 := by omega
    rw [h]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcd : Nat.Coprime d₁ d₂ :=
    (h12.coprime_dvd_left hd1).coprime_dvd_right hd2
  refine ⟨hcd, ?_⟩
  have hlcm : Nat.lcm d₁ d₂ = d₁ * d₂ := by
    have hgm := Nat.gcd_mul_lcm d₁ d₂
    rw [hcd.gcd_eq_one, one_mul] at hgm
    exact hgm
  rw [hlcm]
  nlinarith

lemma c2_barrier_gcd_dvd_sub {p i j d₁ d₂ : ℕ} (hij : i ≤ j)
    (hd1 : d₁ ∣ p ^ 2 + i) (hd2 : d₂ ∣ p ^ 2 + j) :
    Nat.gcd d₁ d₂ ∣ j - i := by
  have h1 : Nat.gcd d₁ d₂ ∣ p ^ 2 + i := dvd_trans (Nat.gcd_dvd_left d₁ d₂) hd1
  have h2 : Nat.gcd d₁ d₂ ∣ p ^ 2 + j := dvd_trans (Nat.gcd_dvd_right d₁ d₂) hd2
  have hsub : p ^ 2 + j - (p ^ 2 + i) = j - i := by omega
  rw [← hsub]
  exact Nat.dvd_sub h2 h1

lemma c4_prod_sub_eq_factorial (m : ℕ) :
    (∏ i ∈ Finset.Icc 1 m, (m + 1 - i)) = m.factorial := by
  induction m with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, Nat.factorial_zero]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have hshift :
        (∏ i ∈ Finset.Icc 2 (m + 1), (m + 1 + 1 - i)) =
          ∏ i ∈ Finset.Icc 1 m, (m + 1 - i) := by
      refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_Icc] at hi₁ hi₂
        omega
      · intro j hj
        refine ⟨j + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        omega
    rw [hshift, ih, Nat.factorial_succ]
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub]

lemma c4_large_prime_not_sq_dvd {p k i q : ℕ} (hk : k < p) (hi : i ≤ k)
    (hq : p < q) : ¬ q ^ 2 ∣ p ^ 2 + i := by
  intro hdvd
  have hle : q ^ 2 ≤ p ^ 2 + i := Nat.le_of_dvd (by nlinarith) hdvd
  nlinarith

lemma c4_gcd_mul_dvd_mul_gcd (a b c : ℕ) :
    Nat.gcd (a * b) c ∣ Nat.gcd a c * Nat.gcd b c := by
  rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
  refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ ?_)
  · exact Nat.gcd_dvd_left (a * b) c
  · exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right (a * b) c) a
  · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right (a * b) c) b
  · exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right (a * b) c) c

lemma c4_gcd_lcm_dvd_mul_gcd (a b c : ℕ) :
    Nat.gcd (Nat.lcm a b) c ∣ Nat.gcd a c * Nat.gcd b c := by
  have hlcm : Nat.lcm a b ∣ a * b := by
    rw [← Nat.gcd_mul_lcm a b]
    exact dvd_mul_left (Nat.lcm a b) (Nat.gcd a b)
  have h1 : Nat.gcd (Nat.lcm a b) c ∣ Nat.gcd (a * b) c :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hlcm) (Nat.gcd_dvd_right _ _)
  exact dvd_trans h1 (c4_gcd_mul_dvd_mul_gcd a b c)

lemma c4_finset_lcm_pos {α : Type*} (S : Finset α) (d : α → ℕ)
    (hd : ∀ i ∈ S, 0 < d i) : 0 < S.lcm d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.zero_lt_one]
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    have ha_pos : 0 < d a := hd a (Finset.mem_insert_self a s)
    have hs_pos : 0 < s.lcm d := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    change 0 < Nat.lcm (d a) (s.lcm d)
    refine Nat.pos_of_ne_zero (fun h => ?_)
    have hgm := Nat.gcd_mul_lcm (d a) (s.lcm d)
    rw [h, mul_zero] at hgm
    exact (Nat.mul_pos ha_pos hs_pos).ne' hgm.symm

lemma c4_gcd_finset_lcm_dvd_prod {α : Type*} (S : Finset α) (d : α → ℕ) (c : ℕ) :
    Nat.gcd (S.lcm d) c ∣ ∏ i ∈ S, Nat.gcd (d i) c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Finset.prod_empty, Nat.gcd_one_left, dvd_refl]
  | insert a s ha ih =>
    rw [Finset.lcm_insert, Finset.prod_insert ha]
    change Nat.gcd (Nat.lcm (d a) (s.lcm d)) c ∣ Nat.gcd (d a) c * ∏ i ∈ s, Nat.gcd (d i) c
    exact dvd_trans (c4_gcd_lcm_dvd_mul_gcd (d a) (s.lcm d) c)
      (Nat.mul_dvd_mul_left (Nat.gcd (d a) c) ih)

lemma c4_barrier_prod_dvd_fact_mul_lcm {p : ℕ} (k : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i ∈ Finset.Icc 1 k, d i ∣ p ^ 2 + i) :
    (∏ i ∈ Finset.Icc 1 k, d i) ∣
      (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) * (Finset.Icc 1 k).lcm d := by
  induction k with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, Finset.lcm_empty,
      mul_one, dvd_refl]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    have hih := ih (fun i hi => hd i (by
      simp only [Finset.mem_Icc] at hi ⊢
      omega))
    rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem, Finset.lcm_insert]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    change d (m + 1) * (∏ i ∈ Finset.Icc 1 m, d i) ∣
      (m.factorial * ∏ j ∈ Finset.Icc 1 m, (j - 1).factorial) *
        Nat.lcm (d (m + 1)) ((Finset.Icc 1 m).lcm d)
    have hgcd_dvd_fact : Nat.gcd ((Finset.Icc 1 m).lcm d) (d (m + 1)) ∣ m.factorial := by
      have h1 := c4_gcd_finset_lcm_dvd_prod (Finset.Icc 1 m) d (d (m + 1))
      have h2 : (∏ i ∈ Finset.Icc 1 m, Nat.gcd (d i) (d (m + 1))) ∣
          ∏ i ∈ Finset.Icc 1 m, (m + 1 - i) := by
        refine Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => ?_)
        have hi_le : i ≤ m + 1 := by
          simp only [Finset.mem_Icc] at hi
          omega
        exact c2_barrier_gcd_dvd_sub hi_le
          (hd i (by simp only [Finset.mem_Icc] at hi ⊢; omega))
          (hd (m + 1) (by simp only [Finset.mem_Icc]; omega))
      rw [c4_prod_sub_eq_factorial] at h2
      exact dvd_trans h1 h2
    have hlcm_eq : Nat.gcd ((Finset.Icc 1 m).lcm d) (d (m + 1)) *
        Nat.lcm (d (m + 1)) ((Finset.Icc 1 m).lcm d) =
        (Finset.Icc 1 m).lcm d * d (m + 1) := by
      rw [Nat.lcm_comm, Nat.gcd_mul_lcm]
    have hmul_step : d (m + 1) * (Finset.Icc 1 m).lcm d ∣
        m.factorial * Nat.lcm (d (m + 1)) ((Finset.Icc 1 m).lcm d) := by
      rw [mul_comm (d (m + 1)), ← hlcm_eq]
      exact Nat.mul_dvd_mul_right hgcd_dvd_fact _
    have hcomb := Nat.mul_dvd_mul hih (dvd_refl (d (m + 1)))
    have hstep2 :
        (∏ j ∈ Finset.Icc 1 m, (j - 1).factorial) * (Finset.Icc 1 m).lcm d * d (m + 1) ∣
          (∏ j ∈ Finset.Icc 1 m, (j - 1).factorial) *
            (m.factorial * Nat.lcm (d (m + 1)) ((Finset.Icc 1 m).lcm d)) := by
      rw [mul_assoc, mul_comm ((Finset.Icc 1 m).lcm d) (d (m + 1))]
      exact Nat.mul_dvd_mul_left _ hmul_step
    have hfinal := dvd_trans hcomb hstep2
    have hL : d (m + 1) * (∏ i ∈ Finset.Icc 1 m, d i) =
        (∏ i ∈ Finset.Icc 1 m, d i) * d (m + 1) := by ring
    have hR : (m.factorial * ∏ j ∈ Finset.Icc 1 m, (j - 1).factorial) *
        Nat.lcm (d (m + 1)) ((Finset.Icc 1 m).lcm d) =
        (∏ j ∈ Finset.Icc 1 m, (j - 1).factorial) *
          (m.factorial * Nat.lcm (d (m + 1)) ((Finset.Icc 1 m).lcm d)) := by ring
    rw [hL, hR]
    exact hfinal

lemma c4_barrier_lcm_k_lower_bound {p k : ℕ} (d : ℕ → ℕ)
    (hd : ∀ i ∈ Finset.Icc 1 k, d i ∣ p ^ 2 + i)
    (hgt : ∀ i ∈ Finset.Icc 1 k, p < d i) :
    (p + 1) ^ k ≤
      (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) * (Finset.Icc 1 k).lcm d := by
  have hdvd := c4_barrier_prod_dvd_fact_mul_lcm k d hd
  have hprod_le : (p + 1) ^ k ≤ ∏ i ∈ Finset.Icc 1 k, d i := by
    have hcard : (Finset.Icc 1 k).card = k := by simp only [Nat.card_Icc]; omega
    calc (p + 1) ^ k = ∏ _i ∈ Finset.Icc 1 k, (p + 1) := by
            rw [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.Icc 1 k, d i := Finset.prod_le_prod (fun i hi => hgt i hi)
  have hfact_pos : 0 < ∏ j ∈ Finset.Icc 1 k, (j - 1).factorial :=
    Finset.prod_pos (fun j _ => Nat.factorial_pos _)
  have hlcm_pos : 0 < (Finset.Icc 1 k).lcm d :=
    c4_finset_lcm_pos _ _ (fun i hi => lt_of_le_of_lt (Nat.zero_le p) (hgt i hi))
  exact le_trans hprod_le (Nat.le_of_dvd (Nat.mul_pos hfact_pos hlcm_pos) hdvd)

lemma c4_barrier_lcm_k3 {p d₁ d₂ d₃ : ℕ}
    (hd1 : d₁ ∣ p ^ 2 + 1) (hd2 : d₂ ∣ p ^ 2 + 2) (hd3 : d₃ ∣ p ^ 2 + 3)
    (h1 : p < d₁) (h2 : p < d₂) (h3 : p < d₃) :
    (p + 1) ^ 3 ≤ 2 * Nat.lcm d₁ (Nat.lcm d₂ d₃) := by
  have hcop12 : Nat.Coprime d₁ d₂ :=
    (c2_barrier_lcm_smooth_divisors hd1 hd2 h1 h2).1
  have hlcm12 : Nat.lcm d₁ d₂ = d₁ * d₂ := by
    have hgm := Nat.gcd_mul_lcm d₁ d₂
    rw [hcop12.gcd_eq_one, one_mul] at hgm
    exact hgm
  have hgcd13 : Nat.gcd d₁ d₃ ∣ 2 :=
    c2_barrier_gcd_dvd_sub (by omega : 1 ≤ 3) hd1 hd3
  have hgcd23 : Nat.gcd d₂ d₃ ∣ 1 :=
    c2_barrier_gcd_dvd_sub (by omega : 2 ≤ 3) hd2 hd3
  have hgcd_dvd2 : Nat.gcd (Nat.lcm d₁ d₂) d₃ ∣ 2 := by
    have hmul := c4_gcd_lcm_dvd_mul_gcd d₁ d₂ d₃
    have h2 : Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃ ∣ 2 * 1 := Nat.mul_dvd_mul hgcd13 hgcd23
    rw [mul_one] at h2
    exact dvd_trans hmul h2
  have hgcd_le2 : Nat.gcd (Nat.lcm d₁ d₂) d₃ ≤ 2 := Nat.le_of_dvd (by omega) hgcd_dvd2
  have hprod_eq : d₁ * d₂ * d₃ = Nat.gcd (Nat.lcm d₁ d₂) d₃ * Nat.lcm (Nat.lcm d₁ d₂) d₃ := by
    rw [← hlcm12, Nat.gcd_mul_lcm]
  have hprod_le : d₁ * d₂ * d₃ ≤ 2 * Nat.lcm d₁ (Nat.lcm d₂ d₃) := by
    rw [hprod_eq, Nat.lcm_assoc]
    exact Nat.mul_le_mul_right _ hgcd_le2
  have hpow_le : (p + 1) ^ 3 ≤ d₁ * d₂ * d₃ := by
    have hpow_eq : (p + 1) ^ 3 = (p + 1) * (p + 1) * (p + 1) := by ring
    rw [hpow_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  exact le_trans hpow_le hprod_le

lemma c4_large_prime_unique_and_other_lt {p k i q r : ℕ} (hp : p.Prime)
    (hk : k < p) (hi1 : 1 ≤ i) (hi : i ≤ k)
    (hq : q.Prime) (hqp : p < q) (hqdvd : q ∣ p ^ 2 + i)
    (hr : r.Prime) (hrdvd : r ∣ p ^ 2 + i) (hrne : r ≠ q) :
    r < p := by
  have hcop : Nat.Coprime r q :=
    hr.coprime_iff_not_dvd.mpr (fun h => hrne ((hq.dvd_iff_eq hr.ne_one).mp h).symm)
  have hmul_dvd : r * q ∣ p ^ 2 + i := hcop.mul_dvd_of_dvd_of_dvd hrdvd hqdvd
  have hle : r * q ≤ p ^ 2 + i := Nat.le_of_dvd (by omega) hmul_dvd
  have hrne_p : r ≠ p := by
    intro hrp
    rw [hrp] at hrdvd
    have hcop_p := c3_coprime_p_sq_add_i hp hi1 (lt_of_le_of_lt hi hk)
    exact hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hrdvd)
  have hr_le_p : r ≤ p := by nlinarith
  omega

lemma c4_smooth_of_mul_dvd {p k i a b : ℕ} (hk : k < p) (hi : i ≤ k)
    (ha : a ≤ p) (hb : b ≤ p) (hgt : p < a * b) (hdvd : a * b ∣ p ^ 2 + i) :
    ∀ q, q.Prime → q ∣ p ^ 2 + i → q ≤ p := by
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp only [zero_mul] at hgt; omega
    · exact h
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · simp only [mul_zero] at hgt; omega
    · exact h
  rcases hdvd with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [mul_zero] at hm; nlinarith
    · exact h
  have hm_le : m ≤ p := by
    by_contra h
    have hlt : p < m := Nat.lt_of_not_le h
    have h1 : (p + 1) * (p + 1) ≤ (a * b) * m := Nat.mul_le_mul hgt hlt
    nlinarith
  intro q hq hqdvd
  rw [hm] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hab | hqm
  · rcases hq.dvd_mul.mp hab with hqa | hqb
    · exact le_trans (Nat.le_of_dvd ha_pos hqa) ha
    · exact le_trans (Nat.le_of_dvd hb_pos hqb) hb
  · exact le_trans (Nat.le_of_dvd hm_pos hqm) hm_le

lemma c4_witness_k3_p443 :
    Nat.Prime 443 ∧ (∏ i ∈ Finset.Icc 0 3, (443 ^ 2 + i)).maxPrimeFac = 443 := by
  have hp : Nat.Prime 443 := by norm_num
  refine ⟨hp, c2_prod_maxPrimeFac_eq_of_smooth_divisors hp (by omega) ?_⟩
  intro i hi
  simp only [Finset.mem_Icc] at hi
  have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · refine ⟨625, by norm_num, by omega, fun q hq hqdvd => ?_⟩
    have h625 : (625 : ℕ) = 5 ^ 4 := by norm_num
    rw [h625] at hqdvd
    have := Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow hqdvd)
    omega
  · refine ⟨627, by norm_num, by omega, fun q hq hqdvd => ?_⟩
    have h627 : (627 : ℕ) = 3 * 11 * 19 := by norm_num
    rw [h627] at hqdvd
    rcases hq.dvd_mul.mp hqdvd with h1 | h3
    · rcases hq.dvd_mul.mp h1 with hq3 | hq11
      · have := Nat.le_of_dvd (by omega) hq3; omega
      · have := Nat.le_of_dvd (by omega) hq11; omega
    · have := Nat.le_of_dvd (by omega) h3; omega
  · refine ⟨1204, by norm_num, by omega, fun q hq hqdvd => ?_⟩
    have h1204 : (1204 : ℕ) = 2 ^ 2 * 7 * 43 := by norm_num
    rw [h1204] at hqdvd
    rcases hq.dvd_mul.mp hqdvd with h1 | h3
    · rcases hq.dvd_mul.mp h1 with hq2 | hq7
      · have := Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow hq2); omega
      · have := Nat.le_of_dvd (by omega) hq7; omega
    · have := Nat.le_of_dvd (by omega) h3; omega

lemma c4_witness_k4_p8663 :
    Nat.Prime 8663 ∧ (∏ i ∈ Finset.Icc 0 4, (8663 ^ 2 + i)).maxPrimeFac = 8663 := by
  have hp : Nat.Prime 8663 := by norm_num
  refine ⟨hp, (c2_prod_maxPrimeFac_eq_iff hp).mpr ?_⟩
  intro i hi
  simp only [Finset.mem_Icc] at hi
  have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact c4_smooth_of_mul_dvd (k := 4) (a := 5) (b := 3677)
      (by omega) (by omega) (by omega) (by omega) (by omega) ⟨4082, by norm_num⟩
  · exact c4_smooth_of_mul_dvd (k := 4) (a := 3) (b := 7321)
      (by omega) (by omega) (by omega) (by omega) (by omega) ⟨3417, by norm_num⟩
  · exact c4_smooth_of_mul_dvd (k := 4) (a := 4) (b := 4219)
      (by omega) (by omega) (by omega) (by omega) (by omega) ⟨4447, by norm_num⟩
  · exact c4_smooth_of_mul_dvd (k := 4) (a := 173) (b := 461)
      (by omega) (by omega) (by omega) (by omega) (by omega) ⟨941, by norm_num⟩

lemma c4_quad_shift_smooth_iff {a i : ℕ} (ha : 1 ≤ a) (hi : 1 ≤ i) :
    (∀ q, q.Prime → q ∣ (a ^ 2 + a + i) ^ 2 + i → q ≤ a ^ 2 + a + i) ↔
      ¬ ((a + 1) ^ 2 + i).Prime := by
  have hfac : (a ^ 2 + a + i) ^ 2 + i = (a ^ 2 + i) * ((a + 1) ^ 2 + i) := by ring
  constructor
  · intro hsmooth hprime
    have hdvd : (a + 1) ^ 2 + i ∣ (a ^ 2 + a + i) ^ 2 + i := ⟨a ^ 2 + i, by rw [hfac, mul_comm]⟩
    have hle := hsmooth _ hprime hdvd
    nlinarith
  · intro hnotprime q hq hqdvd
    rw [hfac] at hqdvd
    rcases hq.dvd_mul.mp hqdvd with hq1 | hq2
    · have hle : q ≤ a ^ 2 + i := Nat.le_of_dvd (by nlinarith) hq1
      nlinarith
    · rcases hq2 with ⟨m, hm⟩
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · rw [mul_zero] at hm; nlinarith
        · exact h
      have hm_ne1 : m ≠ 1 := by
        intro hm1
        rw [hm1, mul_one] at hm
        exact hnotprime (hm ▸ hq)
      have hm_ge2 : 2 ≤ m := by omega
      have h2q : 2 * q ≤ q * m := by
        rw [mul_comm 2 q]
        exact Nat.mul_le_mul_left q hm_ge2
      rw [← hm] at h2q
      nlinarith

lemma c4_quad_k1_prime_iff {a : ℕ} (ha : 1 ≤ a) (hp : (a ^ 2 + a + 1).Prime) :
    (∏ i ∈ Finset.Icc 0 1, ((a ^ 2 + a + 1) ^ 2 + i)).maxPrimeFac = a ^ 2 + a + 1 ↔
      ¬ ((a + 1) ^ 2 + 1).Prime := by
  rw [c2_prod_maxPrimeFac_eq_iff hp]
  constructor
  · intro h
    exact (c4_quad_shift_smooth_iff ha le_rfl).mp
      (h 1 (by simp only [Finset.mem_Icc]; omega))
  · intro h i hi
    have hi1 : i = 1 := by simp only [Finset.mem_Icc] at hi; omega
    subst hi1
    exact (c4_quad_shift_smooth_iff ha le_rfl).mpr h

lemma c4_witness_k1_p307 :
    Nat.Prime 307 ∧ (∏ i ∈ Finset.Icc 0 1, (307 ^ 2 + i)).maxPrimeFac = 307 := by
  have hp : Nat.Prime 307 := by norm_num
  refine ⟨hp, ?_⟩
  have hnotp : ¬ Nat.Prime ((17 + 1) ^ 2 + 1) := by norm_num
  simpa using (c4_quad_k1_prime_iff (a := 17) (by omega) hp).mpr hnotp

lemma c4_smooth_exists_window_divisor {p k i : ℕ} (hp : p.Prime) (hk : k < p)
    (hi1 : 1 ≤ i) (hi : i ≤ k) (hsmooth : ∀ q, q.Prime → q ∣ p ^ 2 + i → q ≤ p) :
    ∃ d, d ∣ p ^ 2 + i ∧ p < d ∧ d ≤ (p - 1) ^ 2 ∧ ∀ q, q.Prime → q ∣ d → q ≤ p := by
  classical
  have hex : ∃ d, d ∣ p ^ 2 + i ∧ p < d := ⟨p ^ 2 + i, dvd_refl _, by nlinarith [hp.two_le]⟩
  let d := Nat.find hex
  have hd_spec : d ∣ p ^ 2 + i ∧ p < d := Nat.find_spec hex
  have hd_dvd : d ∣ p ^ 2 + i := hd_spec.1
  have hd_gt : p < d := hd_spec.2
  have hd_ne1 : d ≠ 1 := by have := hp.two_le; omega
  let q := d.minFac
  have hq : q.Prime := Nat.minFac_prime hd_ne1
  have hq_dvd_d : q ∣ d := Nat.minFac_dvd d
  have hq_dvd_n : q ∣ p ^ 2 + i := dvd_trans hq_dvd_d hd_dvd
  have hq_le_p : q ≤ p := hsmooth q hq hq_dvd_n
  have hcop : Nat.Coprime p (p ^ 2 + i) := c3_coprime_p_sq_add_i hp hi1 (lt_of_le_of_lt hi hk)
  have hq_ne_p : q ≠ p := by
    intro hqp
    rw [hqp] at hq_dvd_n
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hq_dvd_n)
  have hq_le : q ≤ p - 1 := by omega
  rcases hq_dvd_d with ⟨m, hm⟩
  have hm_dvd_n : m ∣ p ^ 2 + i := dvd_trans ⟨q, by rw [hm, mul_comm]⟩ hd_dvd
  have hm_lt_d : m < d := by
    have hq2 : 2 ≤ q := hq.two_le
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [mul_zero] at hm; have := hp.two_le; omega
      · exact h
    nlinarith
  have hm_le_p : m ≤ p := by
    by_contra h
    exact Nat.find_min hex hm_lt_d ⟨hm_dvd_n, Nat.lt_of_not_le h⟩
  have hm_ne_p : m ≠ p := by
    intro hmp
    rw [hmp] at hm_dvd_n
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hm_dvd_n)
  have hm_le : m ≤ p - 1 := by omega
  have hd_le : d ≤ (p - 1) ^ 2 := by
    rw [hm, sq]
    exact Nat.mul_le_mul hq_le hm_le
  exact ⟨d, hd_dvd, hd_gt, hd_le, fun r hr hrd => hsmooth r hr (dvd_trans hrd hd_dvd)⟩

lemma c4_prod_maxPrimeFac_eq_iff_window_divisors {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac = p ↔
      ∀ i ∈ Finset.Icc 1 k, ∃ d, d ∣ p ^ 2 + i ∧ p < d ∧ d ≤ (p - 1) ^ 2 ∧
        ∀ q, q.Prime → q ∣ d → q ≤ p := by
  constructor
  · intro h i hi
    have hi' := Finset.mem_Icc.mp hi
    exact c4_smooth_exists_window_divisor hp hk hi'.1 hi'.2
      ((c2_prod_maxPrimeFac_eq_iff hp).mp h i hi)
  · intro h
    refine c2_prod_maxPrimeFac_eq_of_smooth_divisors hp hk (fun i hi => ?_)
    rcases h i hi with ⟨d, hd1, hd2, _, hd4⟩
    exact ⟨d, hd1, hd2, hd4⟩

lemma c4_prime_sq_add_one_two_not_four {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    2 ∣ p ^ 2 + 1 ∧ ¬ 4 ∣ p ^ 2 + 1 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  rw [hm]
  have hsq : (2 * m + 1) ^ 2 + 1 = 4 * (m ^ 2 + m) + 2 := by ring
  rw [hsq]
  constructor
  · exact ⟨2 * (m ^ 2 + m) + 1, by ring⟩
  · intro ⟨k, hk⟩
    omega

lemma c4_prime_sq_add_one_odd_prime_mod_four {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ p ^ 2 + 1) : q % 4 = 1 := by
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(p : ZMod q), ?_⟩
    have h0 : ((p ^ 2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    have h1 : (p : ZMod q) * (p : ZMod q) + 1 = 0 := by
      simpa only [sq] using h0
    exact (eq_neg_of_add_eq_zero_left h1).symm
  have hne3 : q % 4 ≠ 3 := (@ZMod.exists_sq_eq_neg_one_iff q ⟨hq⟩).mp hsq
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact absurd rfl hq2
    · exact h
  omega

lemma c4_k1_smooth_half_all_mod_four {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hsmooth : (∏ i ∈ Finset.Icc 0 1, (p ^ 2 + i)).maxPrimeFac = p) :
    ∀ q, q.Prime → q ∣ (p ^ 2 + 1) / 2 → q ≤ p ∧ q % 4 = 1 := by
  have h24 := c4_prime_sq_add_one_two_not_four hp hp2
  have hall := (c2_prod_maxPrimeFac_eq_iff hp).mp hsmooth
  intro q hq hqdvd
  have hmul : 2 * ((p ^ 2 + 1) / 2) = p ^ 2 + 1 := Nat.mul_div_cancel' h24.1
  have h2q : 2 * q ∣ p ^ 2 + 1 := by
    rw [← hmul]
    exact Nat.mul_dvd_mul_left 2 hqdvd
  have hq_dvd_full : q ∣ p ^ 2 + 1 := dvd_trans (dvd_mul_left q 2) h2q
  have hqne2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at h2q
    exact h24.2 h2q
  refine ⟨hall 1 (by simp only [Finset.mem_Icc]; omega) q hq hq_dvd_full, ?_⟩
  exact c4_prime_sq_add_one_odd_prime_mod_four hq hqne2 hq_dvd_full

lemma c4_prime_sq_add_two_dvd_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    3 ∣ p ^ 2 + 2 := by
  have hnot3 : ¬ 3 ∣ p := by
    intro h3
    have h := (hp.dvd_iff_eq (by omega)).mp h3
    omega
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · obtain ⟨m, hm⟩ : ∃ m, p = 3 * m + 1 := ⟨p / 3, by omega⟩
    rw [hm]
    exact ⟨3 * m ^ 2 + 2 * m + 1, by ring⟩
  · obtain ⟨m, hm⟩ : ∃ m, p = 3 * m + 2 := ⟨p / 3, by omega⟩
    rw [hm]
    exact ⟨3 * m ^ 2 + 4 * m + 2, by ring⟩

lemma c4_prime_sq_add_three_dvd_four {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    4 ∣ p ^ 2 + 3 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  rw [hm]
  exact ⟨m ^ 2 + m + 1, by ring⟩

lemma c4_pell_step_preserves {x y : ℕ} (h : x ^ 2 + 1 = 2 * y ^ 2) :
    (3 * x + 4 * y) ^ 2 + 1 = 2 * (2 * x + 3 * y) ^ 2 := by
  have hid : (3 * x + 4 * y) ^ 2 + 1 =
      2 * (4 * x ^ 2 + 12 * x * y + 8 * y ^ 2) + (x ^ 2 + 1) := by ring
  rw [hid, h]
  ring

def c4_pell_seq : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let p := c4_pell_seq n
    (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

lemma c4_pell_seq_eq (n : ℕ) :
    (c4_pell_seq n).1 ^ 2 + 1 = 2 * (c4_pell_seq n).2 ^ 2 := by
  induction n with
  | zero => norm_num [c4_pell_seq]
  | succ n ih =>
    exact c4_pell_step_preserves ih

lemma c4_pell_seq_pos (n : ℕ) :
    0 < (c4_pell_seq n).1 ∧ 0 < (c4_pell_seq n).2 := by
  induction n with
  | zero => simp only [c4_pell_seq]; omega
  | succ n ih =>
    simp only [c4_pell_seq]
    omega

lemma c4_pell_seq_fst_strictMono : StrictMono (fun n => (c4_pell_seq n).1) := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  have hpos := c4_pell_seq_pos n
  simp only [c4_pell_seq]
  omega

lemma c4_pell_seq_smooth {n : ℕ} (hn : 1 ≤ n) :
    ∀ q, q.Prime → q ∣ (c4_pell_seq n).1 ^ 2 + 1 → q ≤ (c4_pell_seq n).1 := by
  have hge7 : 7 ≤ (c4_pell_seq n).1 := by
    have h1 : (c4_pell_seq 1).1 = 7 := by decide
    have hle : (c4_pell_seq 1).1 ≤ (c4_pell_seq n).1 :=
      c4_pell_seq_fst_strictMono.monotone hn
    omega
  have heq := c4_pell_seq_eq n
  have hy_le : (c4_pell_seq n).2 ≤ (c4_pell_seq n).1 := by nlinarith
  have hy_pos : 0 < (c4_pell_seq n).2 := (c4_pell_seq_pos n).2
  intro q hq hqdvd
  rw [heq] at hqdvd
  rcases hq.dvd_mul.mp hqdvd with hq2 | hqy2
  · have := Nat.le_of_dvd (by omega) hq2
    omega
  · have hqy : q ∣ (c4_pell_seq n).2 := hq.dvd_of_dvd_pow hqy2
    exact le_trans (Nat.le_of_dvd hy_pos hqy) hy_le

lemma c4_pell_seq_prime_smooth (n : ℕ) (hp : (c4_pell_seq n).1.Prime) :
    (∏ i ∈ Finset.Icc 0 1, ((c4_pell_seq n).1 ^ 2 + i)).maxPrimeFac = (c4_pell_seq n).1 :=
  c2_pell_k1_smooth hp (c4_pell_seq_eq n)

lemma c4_toy_shift_smoothPart_eq {i s : ℕ} (hi : 1 ≤ i) (hs : 1 ≤ s) :
    c3_smoothPart ((i + 1) ^ 2 * s ^ 2 + (i + 1) * s + i)
      (((i + 1) ^ 2 * s ^ 2 + (i + 1) * s + i) ^ 2 + i) =
      ((i + 1) ^ 2 * s ^ 2 + (i + 1) * s + i) ^ 2 + i := by
  refine (c3_smoothPart_eq_self_iff _ (by omega)).mpr ?_
  exact c2_toy_shift_poly_smooth hi hs

lemma c5_large_prime_iff_small_cofactor {p i : ℕ} (hp : p.Prime) (hi1 : 1 ≤ i) (hi : i < p) :
    (∃ q, q.Prime ∧ p < q ∧ q ∣ p ^ 2 + i) ↔
      ∃ m, 1 ≤ m ∧ m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m := by
  have _hp_pos : 0 < p := hp.pos
  constructor
  · rintro ⟨q, hq, hpq, hdvd⟩
    obtain ⟨m, hm⟩ := hdvd
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm
      omega
    have hmp : m < p := by
      have h1 : (p + 1) * m ≤ q * m := Nat.mul_le_mul_right m hpq
      have h2 : (p + 1) * p = p ^ 2 + p := by ring
      have h3 : (p + 1) * m < (p + 1) * p := by omega
      exact Nat.lt_of_mul_lt_mul_left h3
    have hdiv : (p ^ 2 + i) / m = q := by
      rw [hm, Nat.mul_div_cancel q (by omega)]
    exact ⟨m, hm1, hmp, ⟨q, by rw [hm, mul_comm]⟩, by rw [hdiv]; exact hq, by rw [hdiv]; exact hpq⟩
  · rintro ⟨m, _hm1, _hmp, hdvd, hq, hpq⟩
    exact ⟨(p ^ 2 + i) / m, hq, hpq, Nat.div_dvd_of_dvd hdvd⟩

noncomputable def c5_badShiftCount (k p : ℕ) : ℕ :=
  @Finset.card ℕ (@Finset.filter ℕ
    (fun i => ∃ q ∈ Finset.Ioc p (p ^ 2 + i), q.Prime ∧ q ∣ p ^ 2 + i)
    (Classical.decPred _) (Finset.Icc 1 k))

lemma c5_sl2_lagrange_k1_smooth {a b w z : ℤ} {p : ℕ}
    (hdet : a * w + b * z = 1) (hpar : 2 ∣ a + b)
    (hp : p.Prime) (hp_eq : (p : ℤ) = b * w - a * z)
    (hA : a ^ 2 + b ^ 2 ≤ 2 * (p : ℤ)) (hB : w ^ 2 + z ^ 2 ≤ (p : ℤ)) :
    (∏ i ∈ Finset.Icc 0 1, (p ^ 2 + i)).maxPrimeFac = p := by
  rw [c2_prod_maxPrimeFac_eq_iff hp]
  intro i hi q hq hdvd
  have hi1 : i = 1 := by
    have hmem := Finset.mem_Icc.mp hi
    omega
  subst hi1
  obtain ⟨k, hk⟩ := hpar
  set Az : ℤ := 2 * k ^ 2 - a * b
  have hAz_eq : a ^ 2 + b ^ 2 = 2 * Az := by
    have h1 : (a + b) ^ 2 = (2 * k) ^ 2 := by rw [hk]
    dsimp only [Az]
    nlinarith
  have hAz_nonneg : 0 ≤ Az := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hAz_le : Az ≤ (p : ℤ) := by linarith
  have hBz_nonneg : 0 ≤ w ^ 2 + z ^ 2 := by nlinarith [sq_nonneg w, sq_nonneg z]
  have hlag : (p : ℤ) ^ 2 + 1 = 2 * Az * (w ^ 2 + z ^ 2) := by
    have h1 : (p : ℤ) ^ 2 + 1 = (b * w - a * z) ^ 2 + (a * w + b * z) ^ 2 := by
      rw [hp_eq, hdet]
      ring
    rw [h1, ← hAz_eq]
    ring
  set A : ℕ := Az.toNat
  set B : ℕ := (w ^ 2 + z ^ 2).toNat
  have hAcast : (A : ℤ) = Az := Int.toNat_of_nonneg hAz_nonneg
  have hBcast : (B : ℤ) = w ^ 2 + z ^ 2 := Int.toNat_of_nonneg hBz_nonneg
  have hAle : A ≤ p := by omega
  have hBle : B ≤ p := by omega
  have hprod_z : ((p ^ 2 + 1 : ℕ) : ℤ) = ((2 * A * B : ℕ) : ℤ) := by
    push_cast
    rw [hAcast, hBcast]
    exact hlag
  have hprod : p ^ 2 + 1 = 2 * A * B := Int.ofNat.inj hprod_z
  have hApos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    rw [hA0, mul_zero, zero_mul] at hprod
    omega
  have hBpos : 0 < B := by
    by_contra h0
    have hB0 : B = 0 := by omega
    rw [hB0, mul_zero] at hprod
    omega
  rw [hprod] at hdvd
  rcases hq.dvd_mul.mp hdvd with hd2A | hdB
  · rcases hq.dvd_mul.mp hd2A with hd2 | hdA
    · exact le_trans (Nat.le_of_dvd (by omega) hd2) hp.two_le
    · exact le_trans (Nat.le_of_dvd hApos hdA) hAle
  · exact le_trans (Nat.le_of_dvd hBpos hdB) hBle

lemma c5_isSquare_of_mul_coprime {a b k : ℕ} (hcop : Nat.Coprime a b) (h : a * b = k ^ 2) :
    (∃ r, a = r ^ 2) ∧ (∃ s, b = s ^ 2) := by
  have aux : ∀ {x y m : ℕ}, Nat.Coprime x y → x * y = m ^ 2 → ∃ r, x = r ^ 2 := by
    intro x y m hc hm
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact ⟨0, by simp only [sq, mul_zero]⟩
    · set r := Nat.gcd x m
      have hrpos : 0 < r := Nat.gcd_pos_of_pos_left m hxpos
      have hra : r ∣ x := Nat.gcd_dvd_left x m
      have hrm : r ∣ m := Nat.gcd_dvd_right x m
      set x' := x / r
      set m' := m / r
      have hx_eq : r * x' = x := Nat.mul_div_cancel' hra
      have hm_eq : r * m' = m := Nat.mul_div_cancel' hrm
      have hc' : Nat.Coprime x' m' := Nat.coprime_div_gcd_div_gcd hrpos
      have hmul : r * (x' * y) = r * (r * m' ^ 2) := by
        calc r * (x' * y) = (r * x') * y := by ring
          _ = x * y := by rw [hx_eq]
          _ = m ^ 2 := hm
          _ = (r * m') ^ 2 := by rw [hm_eq]
          _ = r * (r * m' ^ 2) := by ring
      have heq : x' * y = r * m' ^ 2 := Nat.eq_of_mul_eq_mul_left hrpos hmul
      have h1 : x' ∣ r := by
        have hd : x' ∣ r * m' ^ 2 := ⟨y, heq.symm⟩
        exact (hc'.pow_right 2).dvd_of_dvd_mul_right hd
      have h2 : r ∣ x' := by
        have hcr : Nat.Coprime r y := hc.coprime_dvd_left hra
        have hd : r ∣ x' * y := ⟨m' ^ 2, heq⟩
        exact hcr.dvd_of_dvd_mul_right hd
      have hrx : x' = r := Nat.dvd_antisymm h1 h2
      refine ⟨r, ?_⟩
      rw [← hx_eq, hrx, sq]
  exact ⟨aux hcop h, aux hcop.symm (by rw [mul_comm]; exact h)⟩

lemma c5_sq_mod_four (n : ℕ) : n ^ 2 % 4 = if n % 2 = 0 then 0 else 1 := by
  split_ifs with h0
  · have h2 : n = 2 * (n / 2) := by omega
    rw [h2]; ring_nf; omega
  · have h2 : n = 2 * (n / 2) + 1 := by omega
    rw [h2]; ring_nf; omega

lemma c5_fermat_parity_and_half {v x u y : ℕ}
    (hx : 0 < x) (hcop_vx : Nat.Coprime v x)
    (h1 : v ^ 2 + x ^ 2 = u ^ 2) (h2 : x ^ 2 + y ^ 2 = v ^ 2) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ Nat.Coprime s t ∧
      s ^ 2 + t ^ 2 = v ^ 2 ∧ 2 * s * t = x ^ 2 ∧ 2 ∣ x := by
  have hnot_both_even : ¬ (v % 2 = 0 ∧ x % 2 = 0) := by
    rintro ⟨hv2, hx2⟩
    have h2g : 2 ∣ Nat.gcd v x := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hv2) (Nat.dvd_of_mod_eq_zero hx2)
    rw [hcop_vx] at h2g
    omega
  have hv4 := c5_sq_mod_four v
  have hx4 := c5_sq_mod_four x
  have hu4 := c5_sq_mod_four u
  have hy4 := c5_sq_mod_four y
  have hv_odd : v % 2 = 1 := by
    split_ifs at hv4 hx4 hy4 <;> omega
  have hx_even : x % 2 = 0 := by
    split_ifs at hv4 hx4 hu4 <;> omega
  have hu_odd : u % 2 = 1 := by
    split_ifs at hv4 hx4 hu4 <;> omega
  have hy_odd : y % 2 = 1 := by
    split_ifs at hv4 hx4 hy4 <;> omega
  have hy2_lt_u2 : y ^ 2 < u ^ 2 := by nlinarith only [hx, h1, h2]
  have hy_lt_u : y < u := by nlinarith only [hy2_lt_u2]
  set s := (u + y) / 2
  set t := (u - y) / 2
  have h2s : 2 * s = u + y := by omega
  have h2t : 2 * t = u - y := by omega
  have hs_pos : 0 < s := by omega
  have ht_pos : 0 < t := by omega
  have hst_sq : s ^ 2 + t ^ 2 = v ^ 2 := by
    have hsum : u ^ 2 + y ^ 2 = 2 * v ^ 2 := by omega
    have h4 : 4 * (s ^ 2 + t ^ 2) = 2 * (u ^ 2 + y ^ 2) := by
      have h1' : (2 * s) ^ 2 + (2 * t) ^ 2 = (u + y) ^ 2 + (u - y) ^ 2 := by rw [h2s, h2t]
      have h2' : (u + y) ^ 2 + (u - y) ^ 2 = 2 * (u ^ 2 + y ^ 2) := by
        zify [le_of_lt hy_lt_u]; ring
      linarith only [h1', h2']
    omega
  have h2st : 2 * s * t = x ^ 2 := by
    have hdiff : u ^ 2 - y ^ 2 = 2 * x ^ 2 := by omega
    have h4 : 4 * (s * t) = u ^ 2 - y ^ 2 := by
      have h1' : (2 * s) * (2 * t) = (u + y) * (u - y) := by rw [h2s, h2t]
      have h2' : (u + y) * (u - y) = u ^ 2 - y ^ 2 := by
        zify [le_of_lt hy_lt_u, le_of_lt hy2_lt_u2]; ring
      linarith only [h1', h2']
    have h4' : 2 * (2 * s * t) = 4 * (s * t) := by ring
    omega
  have hcop_st : Nat.Coprime s t := by
    set d := Nat.gcd s t
    have hds : d ∣ s := Nat.gcd_dvd_left s t
    have hdt : d ∣ t := Nat.gcd_dvd_right s t
    have hdv : d ∣ v := by
      rw [← Nat.pow_dvd_pow_iff (n := 2) (by omega), ← hst_sq]
      exact dvd_add (pow_dvd_pow_of_dvd hds 2) (pow_dvd_pow_of_dvd hdt 2)
    have hdx : d ∣ x := by
      rw [← Nat.pow_dvd_pow_iff (n := 2) (by omega), ← h2st]
      have hmul : d * d ∣ s * t := mul_dvd_mul hds hdt
      have : d ^ 2 ∣ 2 * (s * t) := dvd_mul_of_dvd_right (by rwa [sq]) 2
      rwa [← mul_assoc] at this
    have hdg : d ∣ Nat.gcd v x := Nat.dvd_gcd hdv hdx
    rw [hcop_vx] at hdg
    exact Nat.eq_one_of_dvd_one hdg
  exact ⟨s, t, hs_pos, ht_pos, hcop_st, hst_sq, h2st, Nat.dvd_of_mod_eq_zero hx_even⟩

lemma c5_fermat_coprime_step {v x s t : ℕ}
    (hs_pos : 0 < s) (ht_pos : 0 < t) (hcop_st : Nat.Coprime s t)
    (hst_sq : s ^ 2 + t ^ 2 = v ^ 2) (h2st : 2 * s * t = x ^ 2) (hx2 : 2 ∣ x) :
    ∃ a b c d : ℕ, a < v ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ b ^ 2 + d ^ 2 = a ^ 2 := by
  have hpt : PythagoreanTriple (s : ℤ) (t : ℤ) (v : ℤ) := by
    change (s : ℤ) * (s : ℤ) + (t : ℤ) * (t : ℤ) = (v : ℤ) * (v : ℤ)
    have hsq : (s : ℤ) ^ 2 + (t : ℤ) ^ 2 = (v : ℤ) ^ 2 := by exact_mod_cast hst_sq
    linarith only [sq (s : ℤ), sq (t : ℤ), sq (v : ℤ), hsq]
  have hcop_z : (s : ℤ).gcd (t : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcop_st
  obtain ⟨m, n, hcases, hgcd_mn, hpar_mn⟩ :=
    PythagoreanTriple.isPrimitiveClassified_of_coprime hpt hcop_z
  set p' := m.natAbs
  set q' := n.natAbs
  have hm_sq : (m : ℤ) ^ 2 = (p' : ℤ) ^ 2 := (Int.natAbs_sq m).symm
  have hn_sq : (n : ℤ) ^ 2 = (q' : ℤ) ^ 2 := (Int.natAbs_sq n).symm
  have hmn_pos : 0 < m * n := by
    rcases hcases with ⟨_, hte⟩ | ⟨hse, _⟩
    · have : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht_pos
      linarith only [hte, this]
    · have : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs_pos
      linarith only [hse, this]
  have hmn_eq : m * n = (p' : ℤ) * (q' : ℤ) := by
    have h1' : (m * n).natAbs = p' * q' := Int.natAbs_mul m n
    have h2' : ((m * n).natAbs : ℤ) = m * n := Int.natAbs_of_nonneg (le_of_lt hmn_pos)
    rw [← h2', h1']
    push_cast
    rfl
  have hq_lt_p : q' < p' := by
    have hdiff_pos : (0 : ℤ) < (p' : ℤ) ^ 2 - (q' : ℤ) ^ 2 := by
      rw [← hm_sq, ← hn_sq]
      rcases hcases with ⟨hse, _⟩ | ⟨_, hte⟩
      · have : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs_pos
        linarith only [hse, this]
      · have : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht_pos
        linarith only [hte, this]
    have hq2_lt_p2 : q' ^ 2 < p' ^ 2 := by
      have : (q' : ℤ) ^ 2 < (p' : ℤ) ^ 2 := by linarith only [hdiff_pos]
      exact_mod_cast this
    nlinarith only [hq2_lt_p2]
  have hq_pos : 0 < q' := by
    by_contra h0
    have hq0 : q' = 0 := by omega
    rw [hq0, Nat.cast_zero, mul_zero] at hmn_eq
    linarith only [hmn_pos, hmn_eq]
  have hp_pos : 0 < p' := lt_trans hq_pos hq_lt_p
  have hv_eq : v = p' ^ 2 + q' ^ 2 := by
    have hv_sq : (v : ℤ) ^ 2 = ((p' ^ 2 + q' ^ 2 : ℕ) : ℤ) ^ 2 := by
      have hs_sq : (s : ℤ) ^ 2 + (t : ℤ) ^ 2 = (v : ℤ) ^ 2 := by exact_mod_cast hst_sq
      push_cast
      rcases hcases with ⟨hse, hte⟩ | ⟨hse, hte⟩
      · rw [← hs_sq, hse, hte, ← hm_sq, ← hn_sq]; ring
      · rw [← hs_sq, hse, hte, ← hm_sq, ← hn_sq]; ring
    have hv_sq_nat : v ^ 2 = (p' ^ 2 + q' ^ 2) ^ 2 := by exact_mod_cast hv_sq
    nlinarith only [hv_sq_nat]
  set x₂ := x / 2
  have hx_eq : x = 2 * x₂ := (Nat.mul_div_cancel' hx2).symm
  have hprod_eq : p' * q' * (p' - q') * (p' + q') = x₂ ^ 2 := by
    have hz : 4 * ((p' : ℤ) * (q' : ℤ) * ((p' : ℤ) ^ 2 - (q' : ℤ) ^ 2)) = 4 * (x₂ : ℤ) ^ 2 := by
      have hst_z : 2 * (s : ℤ) * (t : ℤ) = (x : ℤ) ^ 2 := by exact_mod_cast h2st
      have hx_z : (x : ℤ) = 2 * (x₂ : ℤ) := by exact_mod_cast hx_eq
      rcases hcases with ⟨hse, hte⟩ | ⟨hse, hte⟩
      · rw [← hmn_eq, ← hm_sq, ← hn_sq]
        calc 4 * (m * n * (m ^ 2 - n ^ 2)) = 2 * (m ^ 2 - n ^ 2) * (2 * m * n) := by ring
          _ = 2 * (s : ℤ) * (t : ℤ) := by rw [← hse, ← hte]
          _ = (x : ℤ) ^ 2 := hst_z
          _ = 4 * (x₂ : ℤ) ^ 2 := by rw [hx_z]; ring
      · rw [← hmn_eq, ← hm_sq, ← hn_sq]
        calc 4 * (m * n * (m ^ 2 - n ^ 2)) = 2 * (2 * m * n) * (m ^ 2 - n ^ 2) := by ring
          _ = 2 * (s : ℤ) * (t : ℤ) := by rw [← hse, ← hte]
          _ = (x : ℤ) ^ 2 := hst_z
          _ = 4 * (x₂ : ℤ) ^ 2 := by rw [hx_z]; ring
    have hz' : (p' : ℤ) * (q' : ℤ) * ((p' : ℤ) - (q' : ℤ)) * ((p' : ℤ) + (q' : ℤ)) = (x₂ : ℤ) ^ 2 := by
      linarith only [hz]
    have hnat : ((p' * q' * (p' - q') * (p' + q') : ℕ) : ℤ) = ((x₂ ^ 2 : ℕ) : ℤ) := by
      push_cast [le_of_lt hq_lt_p]
      exact hz'
    exact Int.ofNat.inj hnat
  have hcop_pq : Nat.Coprime p' q' := by
    simpa [Int.gcd, p', q'] using hgcd_mn
  have hpar_pq : (p' + q') % 2 = 1 := by
    have hmp : (p' : ℤ) % 2 = m % 2 := by
      rcases Int.natAbs_eq m with hm | hm <;> omega
    have hnq : (q' : ℤ) % 2 = n % 2 := by
      rcases Int.natAbs_eq n with hn | hn <;> omega
    rcases hpar_mn with ⟨hm0, hn1⟩ | ⟨hm1, hn0⟩ <;> omega
  have hcop_p_add : Nat.Coprime p' (p' + q') := by
    rw [Nat.coprime_self_add_right]; exact hcop_pq
  have hcop_q_add : Nat.Coprime q' (p' + q') := by
    rw [add_comm, Nat.coprime_self_add_right]; exact hcop_pq.symm
  have hcop_p_sub : Nat.Coprime p' (p' - q') := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd p' (p' - q')
    have hdp : d ∣ p' := Nat.gcd_dvd_left _ _
    have hdsub : d ∣ p' - q' := Nat.gcd_dvd_right _ _
    have hdq : d ∣ q' := by
      have hsub : p' - (p' - q') = q' := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdp hdsub
    exact Nat.eq_one_of_dvd_one (by rw [← hcop_pq]; exact Nat.dvd_gcd hdp hdq)
  have hcop_q_sub : Nat.Coprime q' (p' - q') := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd q' (p' - q')
    have hdq : d ∣ q' := Nat.gcd_dvd_left _ _
    have hdsub : d ∣ p' - q' := Nat.gcd_dvd_right _ _
    have hdp : d ∣ p' := by
      have hadd : (p' - q') + q' = p' := by omega
      rw [← hadd]
      exact dvd_add hdsub hdq
    exact Nat.eq_one_of_dvd_one (by rw [← hcop_pq]; exact Nat.dvd_gcd hdp hdq)
  have hcop_sub_add : Nat.Coprime (p' - q') (p' + q') := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (p' - q') (p' + q')
    have hd1 : d ∣ p' - q' := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ p' + q' := Nat.gcd_dvd_right _ _
    have hd2p : d ∣ 2 * p' := by
      have : (p' - q') + (p' + q') = 2 * p' := by omega
      rw [← this]; exact dvd_add hd1 hd2
    have hd2q : d ∣ 2 * q' := by
      have : (p' + q') - (p' - q') = 2 * q' := by omega
      rw [← this]; exact Nat.dvd_sub hd2 hd1
    have hd2' : d ∣ 2 := by
      have hgcd2 : Nat.gcd (2 * p') (2 * q') = 2 := by
        rw [Nat.gcd_mul_left, hcop_pq, mul_one]
      rw [← hgcd2]
      exact Nat.dvd_gcd hd2p hd2q
    have hd_le : d ≤ 2 := Nat.le_of_dvd (by omega) hd2'
    have hd_odd : ¬ (2 ∣ d) := by
      intro h2d
      have h2add : 2 ∣ p' + q' := dvd_trans h2d hd2
      omega
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  have hcop1 : Nat.Coprime (p' * q' * (p' - q')) (p' + q') :=
    ((hcop_p_add.mul_left hcop_q_add).mul_left hcop_sub_add)
  obtain ⟨⟨w1, hw1⟩, ⟨c, hc⟩⟩ := c5_isSquare_of_mul_coprime hcop1 hprod_eq
  have hcop2 : Nat.Coprime (p' * q') (p' - q') := hcop_p_sub.mul_left hcop_q_sub
  obtain ⟨⟨w2, hw2⟩, ⟨d, hd⟩⟩ := c5_isSquare_of_mul_coprime hcop2 hw1
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := c5_isSquare_of_mul_coprime hcop_pq hw2
  have ha_pos : 0 < a := by nlinarith only [ha, hp_pos]
  have hb_pos : 0 < b := by nlinarith only [hb, hq_pos]
  have hc_pos : 0 < c := by nlinarith only [hc, hp_pos]
  have hd_pos : 0 < d := by
    have hsub_pos : 0 < p' - q' := by omega
    nlinarith only [hd, hsub_pos]
  have ha_le_p' : a ≤ p' := by rw [ha]; exact Nat.le_self_pow (by omega) a
  have hp'_le_p'2 : p' ≤ p' ^ 2 := Nat.le_self_pow (by omega) p'
  have hq'2_pos : 0 < q' ^ 2 := by nlinarith only [hq_pos]
  have ha_lt_v : a < v := by omega
  exact ⟨a, b, c, d, ha_lt_v, ha_pos, hb_pos, hc_pos, hd_pos, by omega, by omega⟩

lemma c5_quad_split_eq {A B C B₁ C₁ B₂ C₂ k : ℚ} (hA : A ≠ 0) (hk : 0 < k)
    (h : ∀ t : ℚ, (A * t ^ 2 + B * t + C) ^ 2 + k =
      (A * t ^ 2 + B₁ * t + C₁) * (A * t ^ 2 + B₂ * t + C₂)) :
    ∃ δ : ℚ, δ ≠ 0 ∧ δ ^ 2 * (δ ^ 2 + 4 * A * C - B ^ 2) = 4 * A ^ 2 * k := by
  set e3 : ℚ := 2 * A * B - A * (B₁ + B₂)
  set e2 : ℚ := 2 * A * C + B ^ 2 - (A * (C₁ + C₂) + B₁ * B₂)
  set e1 : ℚ := 2 * B * C - (B₁ * C₂ + B₂ * C₁)
  set e0 : ℚ := C ^ 2 + k - C₁ * C₂
  have he : ∀ t : ℚ, e3 * t ^ 3 + e2 * t ^ 2 + e1 * t + e0 = 0 := by
    intro t
    have ht := h t
    dsimp only [e3, e2, e1, e0]
    linear_combination ht
  have h0 := he 0
  have h1 := he 1
  have hm1 := he (-1)
  have h2 := he 2
  ring_nf at h0 h1 hm1 h2
  have he0 : e0 = 0 := by linarith
  have he1 : e1 = 0 := by linarith
  have he2 : e2 = 0 := by linarith
  have he3 : e3 = 0 := by linarith
  have hBsum : B₁ + B₂ = 2 * B := by
    have : A * (2 * B - (B₁ + B₂)) = 0 := by dsimp only [e3] at he3; linarith
    rcases mul_eq_zero.mp this with hA0 | hB0
    · exact absurd hA0 hA
    · linarith
  set δ : ℚ := (B₁ - B₂) / 2
  set γ : ℚ := (C₁ - C₂) / 2
  set S : ℚ := (C₁ + C₂) / 2
  have hB1 : B₁ = B + δ := by dsimp only [δ]; linarith
  have hB2 : B₂ = B - δ := by dsimp only [δ]; linarith
  have hC1 : C₁ = S + γ := by dsimp only [S, γ]; linarith
  have hC2 : C₂ = S - γ := by dsimp only [S, γ]; linarith
  have hSC : 2 * A * (S - C) = δ ^ 2 := by
    dsimp only [e2] at he2
    rw [hB1, hB2, hC1, hC2] at he2
    linarith
  have hδγ : 2 * δ * γ = 2 * B * (S - C) := by
    dsimp only [e1] at he1
    rw [hB1, hB2, hC1, hC2] at he1
    linarith
  have hCsq : S ^ 2 - γ ^ 2 = C ^ 2 + k := by
    dsimp only [e0] at he0
    rw [hC1, hC2] at he0
    linarith
  have hδ : δ ≠ 0 := by
    intro hδ0
    rw [hδ0] at hSC
    have hSC0 : A * (S - C) = 0 := by linarith
    rcases mul_eq_zero.mp hSC0 with hA0 | hSC'
    · exact absurd hA0 hA
    · have hS_eq : S = C := by linarith
      rw [hS_eq] at hCsq
      nlinarith [sq_nonneg γ]
  have h2Aγ : 2 * A * γ = B * δ := by
    have hmul : δ * (2 * A * γ - B * δ) = 0 := by
      calc δ * (2 * A * γ - B * δ)
          = A * (2 * δ * γ) - B * δ ^ 2 := by ring
        _ = A * (2 * B * (S - C)) - B * (2 * A * (S - C)) := by rw [hδγ, hSC]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hmul with hδ0 | hres
    · exact absurd hδ0 hδ
    · linarith
  refine ⟨δ, hδ, ?_⟩
  have h2AS : 2 * A * S = 2 * A * C + δ ^ 2 := by linarith
  have hident : (2 * A * S) ^ 2 - (2 * A * γ) ^ 2 = 4 * A ^ 2 * (S ^ 2 - γ ^ 2) := by ring
  rw [h2AS, h2Aγ, hCsq] at hident
  linarith

lemma c4_coprime_quad_moduli_step {j P M : ℕ} (hj : 1 ≤ j) (hP : 1 ≤ P) (_hM : 1 ≤ M) :
    ∃ a D : ℕ, M ≤ D ∧ Nat.Coprime a D ∧ Nat.Coprime D P ∧ D ∣ a ^ 2 + j := by
  let S : ℕ := ∏ q ∈ P.primeFactors.filter (fun q => ¬ q ∣ j), q
  have hS_pos : 1 ≤ S := by
    apply Nat.one_le_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  let a : ℕ := (M * P * j + 1) * S
  let D : ℕ := a ^ 2 + j
  have hcop_aj : Nat.Coprime a j := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqa : q ∣ a := dvd_trans hqd (Nat.gcd_dvd_left a j)
    have hqj : q ∣ j := dvd_trans hqd (Nat.gcd_dvd_right a j)
    rcases hqp.dvd_mul.mp hqa with hq1 | hqS
    · have hqMPj : q ∣ M * P * j := dvd_mul_of_dvd_right hqj (M * P)
      exact hqp.not_dvd_one ((Nat.dvd_add_right hqMPj).mp hq1)
    · obtain ⟨r, hr_mem, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hqS
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr_mem).1
      have hrnj : ¬ r ∣ j := (Finset.mem_filter.mp hr_mem).2
      have heq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
      exact hrnj (heq ▸ hqj)
  have hcop_aD : Nat.Coprime a D := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqa : q ∣ a := dvd_trans hqd (Nat.gcd_dvd_left a D)
    have hqD : q ∣ a ^ 2 + j := dvd_trans hqd (Nat.gcd_dvd_right a D)
    have hqj : q ∣ j := (Nat.dvd_add_right (dvd_pow hqa (by decide : 2 ≠ 0))).mp hqD
    have hqg : q ∣ Nat.gcd a j := Nat.dvd_gcd hqa hqj
    rw [hcop_aj.gcd_eq_one] at hqg
    exact hqp.not_dvd_one hqg
  have hcop_DP : Nat.Coprime D P := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqD : q ∣ a ^ 2 + j := dvd_trans hqd (Nat.gcd_dvd_left D P)
    have hqP : q ∣ P := dvd_trans hqd (Nat.gcd_dvd_right D P)
    by_cases hqj : q ∣ j
    · have hqa2 : q ∣ a ^ 2 := (Nat.dvd_add_left hqj).mp hqD
      have hqa : q ∣ a := hqp.dvd_of_dvd_pow hqa2
      have hqg : q ∣ Nat.gcd a j := Nat.dvd_gcd hqa hqj
      rw [hcop_aj.gcd_eq_one] at hqg
      exact hqp.not_dvd_one hqg
    · have hq_pf : q ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqP, by omega⟩
      have hq_filt : q ∈ P.primeFactors.filter (fun r => ¬ r ∣ j) :=
        Finset.mem_filter.mpr ⟨hq_pf, hqj⟩
      have hqS : q ∣ S := Finset.dvd_prod_of_mem _ hq_filt
      have hqa : q ∣ a := dvd_mul_of_dvd_right hqS (M * P * j + 1)
      have hqj' : q ∣ j := (Nat.dvd_add_right (dvd_pow hqa (by decide : 2 ≠ 0))).mp hqD
      exact hqj hqj'
  have hMP : M ≤ M * P := Nat.le_mul_of_pos_right M hP
  have hMPj : M * P ≤ M * P * j := Nat.le_mul_of_pos_right (M * P) hj
  have ha_ge : M ≤ a :=
    le_trans (by omega : M ≤ M * P * j + 1) (Nat.le_mul_of_pos_right _ hS_pos)
  have hD_ge : M ≤ D :=
    le_trans ha_ge (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) a) (Nat.le_add_right _ _))
  exact ⟨a, D, hD_ge, hcop_aD, hcop_DP, dvd_rfl⟩

lemma c4_simultaneous_quad_mod_system (k M : ℕ) (hM : 1 ≤ M) :
    ∃ Q a : ℕ, 1 ≤ Q ∧ Nat.Coprime a Q ∧
      ∀ i ∈ Finset.Icc 1 k, ∃ D : ℕ, M ≤ D ∧ D ∣ Q ∧ D ∣ a ^ 2 + i := by
  induction k with
  | zero =>
    refine ⟨1, 1, le_rfl, Nat.coprime_one_right 1, ?_⟩
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    omega
  | succ k ih =>
    obtain ⟨Q, a, hQ_pos, hcop_aQ, hsys⟩ := ih
    obtain ⟨a', D', hD'_ge, hcop_a'D', hcop_D'Q, hD'_dvd⟩ :=
      c4_coprime_quad_moduli_step (by omega : 1 ≤ k + 1) hQ_pos hM
    let cr := Nat.chineseRemainder hcop_D'Q.symm a a'
    refine ⟨Q * D', cr.val, Nat.mul_pos hQ_pos (by omega), ?_, ?_⟩
    · apply Nat.coprime_mul_iff_right.mpr
      constructor
      · rw [Nat.coprime_iff_gcd_eq_one, cr.prop.1.gcd_eq]
        exact hcop_aQ.gcd_eq_one
      · rw [Nat.coprime_iff_gcd_eq_one, cr.prop.2.gcd_eq]
        exact hcop_a'D'.gcd_eq_one
    · intro i hi
      have hi' := Finset.mem_Icc.mp hi
      by_cases hik : i ≤ k
      · obtain ⟨D, hDM, hDQ, hDa⟩ := hsys i (Finset.mem_Icc.mpr ⟨hi'.1, hik⟩)
        refine ⟨D, hDM, dvd_mul_of_dvd_left hDQ D', ?_⟩
        have hmod : cr.val ^ 2 + i ≡ a ^ 2 + i [MOD D] :=
          ((cr.prop.1.of_dvd hDQ).pow 2).add_right i
        exact (hmod.dvd_iff dvd_rfl).mpr hDa
      · have hieq : i = k + 1 := by omega
        subst hieq
        refine ⟨D', hD'_ge, dvd_mul_left D' Q, ?_⟩
        have hmod : cr.val ^ 2 + (k + 1) ≡ a' ^ 2 + (k + 1) [MOD D'] :=
          (cr.prop.2.pow 2).add_right (k + 1)
        exact (hmod.dvd_iff dvd_rfl).mpr hD'_dvd

lemma c4_dirichlet_simultaneous_factor_savings (k M N : ℕ) (hM : 1 ≤ M) :
    ∃ p ≥ N, p.Prime ∧
      ∀ i ∈ Finset.Icc 1 k, ∀ q, q.Prime → q ∣ p ^ 2 + i → M * q ≤ p ^ 2 + i := by
  obtain ⟨Q, a, hQ_pos, hcop_aQ, hsys⟩ := c4_simultaneous_quad_mod_system k M hM
  have : NeZero Q := ⟨by omega⟩
  have ha_unit : IsUnit (a : ZMod Q) := (ZMod.isUnit_iff_coprime a Q).mpr hcop_aQ
  obtain ⟨p, hp_gt, hp_prime, hp_mod_zmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod ha_unit (max N (M * Q))
  have hp_mod : p ≡ a [MOD Q] := (ZMod.natCast_eq_natCast_iff p a Q).mp hp_mod_zmod
  have hp_ge_N : p ≥ N := le_trans (le_max_left N (M * Q)) (le_of_lt hp_gt)
  have hp_gt_MQ : M * Q < p := lt_of_le_of_lt (le_max_right N (M * Q)) hp_gt
  refine ⟨p, hp_ge_N, hp_prime, ?_⟩
  intro i hi q hq_prime hq_dvd
  obtain ⟨D, hDM, hDQ, hDa⟩ := hsys i hi
  have hmod_D : p ^ 2 + i ≡ a ^ 2 + i [MOD D] :=
    ((hp_mod.of_dvd hDQ).pow 2).add_right i
  have hDp : D ∣ p ^ 2 + i := (hmod_D.dvd_iff dvd_rfl).mpr hDa
  have hD_pos : 0 < D := lt_of_lt_of_le (by omega) hDM
  have hD_le_Q : D ≤ Q := Nat.le_of_dvd (by omega) hDQ
  have hfac : D * ((p ^ 2 + i) / D) = p ^ 2 + i := Nat.mul_div_cancel' hDp
  have hq_mul : q ∣ D * ((p ^ 2 + i) / D) := hfac.symm ▸ hq_dvd
  rcases hq_prime.dvd_mul.mp hq_mul with hqD | hq_quot
  · have hq_le_D : q ≤ D := Nat.le_of_dvd hD_pos hqD
    have hMq_le_MQ : M * q ≤ M * Q := Nat.mul_le_mul_left M (le_trans hq_le_D hD_le_Q)
    have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    omega
  · have hquot_pos : 0 < (p ^ 2 + i) / D := by
      rcases Nat.eq_zero_or_pos ((p ^ 2 + i) / D) with h0 | hpos
      · rw [h0, mul_zero] at hfac
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        omega
      · exact hpos
    have hq_le_quot : q ≤ (p ^ 2 + i) / D := Nat.le_of_dvd hquot_pos hq_quot
    calc
      M * q ≤ D * ((p ^ 2 + i) / D) := Nat.mul_le_mul hDM hq_le_quot
      _ = p ^ 2 + i := hfac

lemma c4_dirichlet_prod_maxPrimeFac_infinite (k M : ℕ) (hM : 1 ≤ M) :
    {p : ℕ | p.Prime ∧
      M * (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac ≤ p ^ 2 + k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hp_ge, hp_prime, hbound⟩ :=
    c4_dirichlet_simultaneous_factor_savings k M (max (N + 1) M) hM
  have hp_gt_N : N < p := by
    have : N + 1 ≤ p := le_trans (le_max_left (N + 1) M) hp_ge
    omega
  have hp_ge_M : M ≤ p := le_trans (le_max_right (N + 1) M) hp_ge
  refine ⟨p, ⟨hp_prime, ?_⟩, hp_gt_N⟩
  set P : ℕ := ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)
  have hP_pos : 0 < P := by
    apply Finset.prod_pos
    intro i _
    have hp2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  have hp2_dvd_P : p ^ 2 ∣ P := by
    have h0 : 0 ∈ Finset.Icc 0 k := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩
    have hsplit : (p ^ 2 + 0) * ∏ i ∈ (Finset.Icc 0 k).erase 0, (p ^ 2 + i) = P :=
      Finset.mul_prod_erase (Finset.Icc 0 k) (fun i => p ^ 2 + i) h0
    rw [add_zero] at hsplit
    exact ⟨∏ i ∈ (Finset.Icc 0 k).erase 0, (p ^ 2 + i), hsplit.symm⟩
  have hP_gt_one : 1 < P := by
    have hp2_le : p ^ 2 ≤ P := Nat.le_of_dvd hP_pos hp2_dvd_P
    have hp2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  have hM_pos : 0 < M := by omega
  have hmpf_le : P.maxPrimeFac ≤ (p ^ 2 + k) / M := by
    rw [Nat.maxPrimeFac_le_iff hP_gt_one]
    intro q hq_prime hq_dvd
    obtain ⟨i, hi_mem, hq_i⟩ := (Prime.dvd_finsetProd_iff hq_prime.prime _).mp hq_dvd
    have hi_le : i ≤ k := (Finset.mem_Icc.mp hi_mem).2
    have hMq_le : M * q ≤ p ^ 2 + k := by
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp only [add_zero] at hq_i
        have hqp : q ∣ p := hq_prime.dvd_of_dvd_pow hq_i
        have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
        subst hq_eq
        have hMq : M * q ≤ q * q := Nat.mul_le_mul_right q hp_ge_M
        have hsq : q * q = q ^ 2 := (sq q).symm
        omega
      · have hi_Icc1 : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩
        have h1 : M * q ≤ p ^ 2 + i := hbound i hi_Icc1 q hq_prime hq_i
        omega
    exact (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; exact hMq_le)
  calc
    M * P.maxPrimeFac ≤ M * ((p ^ 2 + k) / M) := Nat.mul_le_mul_left M hmpf_le
    _ ≤ p ^ 2 + k := Nat.mul_div_le (p ^ 2 + k) M

lemma c4_dirichlet_prod_maxPrimeFac_ratio_infinite (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {p : ℕ | p.Prime ∧
      ((∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac : ℝ) ≤ ε * (p : ℝ) ^ 2}.Infinite := by
  let M : ℕ := Nat.ceil (2 / ε) + 1
  have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hinf := c4_dirichlet_prod_maxPrimeFac_infinite k M hM
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, ⟨hp_prime, hp_bd⟩, hp_gt⟩ := hinf.exists_gt (max N k)
  have hp_gt_N : N < p := lt_of_le_of_lt (le_max_left N k) hp_gt
  have hk_lt_p : k < p := lt_of_le_of_lt (le_max_right N k) hp_gt
  refine ⟨p, ⟨hp_prime, ?_⟩, hp_gt_N⟩
  have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
  have hnat : M * (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac ≤ 2 * p ^ 2 := by omega
  have hreal :
      (M : ℝ) * ((∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have h2_le : 2 / ε ≤ (M : ℝ) := by
    have hc : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil (2 / ε)
    have hM_cast : (M : ℝ) = (Nat.ceil (2 / ε) : ℝ) + 1 := by
      simp only [M, Nat.cast_add, Nat.cast_one]
    linarith
  have h2_le_eM : 2 ≤ ε * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2_le hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hmul :
      (M : ℝ) * ((∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac : ℝ) ≤
        (M : ℝ) * (ε * (p : ℝ) ^ 2) := by
    calc
      (M : ℝ) * ((∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)).maxPrimeFac : ℝ)
          ≤ 2 * (p : ℝ) ^ 2 := hreal
      _ ≤ (ε * (M : ℝ)) * (p : ℝ) ^ 2 := by nlinarith [sq_nonneg (p : ℝ)]
      _ = (M : ℝ) * (ε * (p : ℝ) ^ 2) := by ring
  exact le_of_mul_le_mul_left hmul hM_pos

def c5_pellX : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * c5_pellX (n + 1) + c5_pellX n

def c5_pellY : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * c5_pellY (n + 1) + c5_pellY n

lemma c5_pell_step (r : ℕ) :
    c5_pellX (r + 1) = c5_pellX r + 2 * c5_pellY r ∧
    c5_pellY (r + 1) = c5_pellX r + c5_pellY r := by
  induction r with
  | zero => decide
  | succ r ih =>
    constructor
    · simp only [c5_pellX]; omega
    · simp only [c5_pellY]; omega

lemma c5_pell_sq_identity (m : ℕ) :
    c5_pellX (2 * m) ^ 2 = 2 * c5_pellY (2 * m) ^ 2 + 1 ∧
    c5_pellX (2 * m + 1) ^ 2 + 1 = 2 * c5_pellY (2 * m + 1) ^ 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 := c5_pell_step (2 * m + 1)
    have h2 := c5_pell_step (2 * m + 2)
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m2]
    have heven : c5_pellX (2 * m + 2) ^ 2 = 2 * c5_pellY (2 * m + 2) ^ 2 + 1 := by
      nlinarith [ih.2, h1.1, h1.2]
    exact ⟨heven, by nlinarith [heven, h2.1, h2.2]⟩

lemma c5_pell_cassini_odd (m : ℕ) :
    c5_pellX (2 * m + 1) ^ 2 + 2 = c5_pellX (2 * m + 2) * c5_pellX (2 * m) := by
  have h1 := (c5_pell_step (2 * m)).1
  have h2 : c5_pellX (2 * m + 2) = 2 * c5_pellX (2 * m + 1) + c5_pellX (2 * m) := rfl
  have hsq := (c5_pell_sq_identity m).1
  nlinarith

lemma c5_pellX_step4 (r : ℕ) :
    c5_pellX (r + 4) = 12 * c5_pellX (r + 1) + 5 * c5_pellX r := by
  have h2 : c5_pellX (r + 2) = 2 * c5_pellX (r + 1) + c5_pellX r := rfl
  have h3 : c5_pellX (r + 3) = 2 * c5_pellX (r + 2) + c5_pellX (r + 1) := rfl
  have h4 : c5_pellX (r + 4) = 2 * c5_pellX (r + 3) + c5_pellX (r + 2) := rfl
  omega

lemma c5_pellX_dvd_three (j : ℕ) : 3 ∣ c5_pellX (4 * j + 2) := by
  induction j with
  | zero => exact ⟨1, rfl⟩
  | succ j ih =>
    have hidx : 4 * (j + 1) + 2 = (4 * j + 2) + 4 := by omega
    rw [hidx, c5_pellX_step4]
    rcases ih with ⟨k, hk⟩
    exact ⟨4 * c5_pellX (4 * j + 2 + 1) + 5 * k, by omega⟩

lemma c5_pell_bounds (r : ℕ) :
    1 ≤ c5_pellX r ∧ c5_pellY r ≤ c5_pellX r ∧ c5_pellX r ≤ c5_pellX (r + 1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h := c5_pell_step r
    have h1 := c5_pell_step (r + 1)
    omega

lemma c5_pell_strict_ge_one (r : ℕ) (hr : 1 ≤ r) :
    1 ≤ c5_pellY r ∧ c5_pellX r < c5_pellX (r + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    have h := c5_pell_step r
    have h1 := c5_pell_step (r + 1)
    have hb := c5_pell_bounds r
    omega

lemma c5_pellX_mono {a b : ℕ} (hab : a ≤ b) : c5_pellX a ≤ c5_pellX b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (c5_pell_bounds _).2.2

lemma c5_toy_k2_pell_simultaneous_smooth (j : ℕ) (hj : 1 ≤ j) :
    (∏ i ∈ Finset.Icc 0 2, ((c5_pellX (4 * j + 1)) ^ 2 + i)).maxPrimeFac ≤
      c5_pellX (4 * j + 1) := by
  set n := c5_pellX (4 * j + 1) with hn_def
  have hn_ge3 : 3 ≤ n := by
    have h2 : 2 ≤ 4 * j + 1 := by omega
    have hm := c5_pellX_mono h2
    have hx2 : c5_pellX 2 = 3 := rfl
    omega
  have hprod_eq : ∏ i ∈ Finset.Icc 0 2, (n ^ 2 + i) = n ^ 2 * (n ^ 2 + 1) * (n ^ 2 + 2) := by
    have hIcc : Finset.Icc 0 2 = ({0, 1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  rw [hprod_eq]
  have hn2_gt1 : 1 < n ^ 2 := by nlinarith
  have hgt1 : 1 < n ^ 2 * (n ^ 2 + 1) * (n ^ 2 + 2) :=
    lt_of_lt_of_le hn2_gt1 (le_trans (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.le_mul_of_pos_right _ (by omega)))
  rw [Nat.maxPrimeFac_le_iff hgt1]
  intro q hq hqdvd
  have h1 : q ∣ n ^ 2 * (n ^ 2 + 1) ∨ q ∣ n ^ 2 + 2 := hq.dvd_mul.mp hqdvd
  rcases h1 with h12 | h3
  · rcases hq.dvd_mul.mp h12 with h0 | h1
    · exact Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow h0)
    · have hsq : n ^ 2 + 1 = 2 * c5_pellY (4 * j + 1) ^ 2 := by
        have h := (c5_pell_sq_identity (2 * j)).2
        have hi : 2 * (2 * j) + 1 = 4 * j + 1 := by omega
        rw [hi] at h
        exact h
      rw [hsq] at h1
      rcases hq.dvd_mul.mp h1 with hq2 | hqy
      · exact le_trans (Nat.le_of_dvd (by omega) hq2) (by omega)
      · have hy_pos : 1 ≤ c5_pellY (4 * j + 1) := (c5_pell_strict_ge_one (4 * j + 1) (by omega)).1
        have hy_le : c5_pellY (4 * j + 1) ≤ n := (c5_pell_bounds (4 * j + 1)).2.1
        exact le_trans (Nat.le_of_dvd hy_pos (hq.dvd_of_dvd_pow hqy)) hy_le
  · have hcass : n ^ 2 + 2 = c5_pellX (4 * j + 2) * c5_pellX (4 * j) := by
      have h := c5_pell_cassini_odd (2 * j)
      have hi1 : 2 * (2 * j) + 1 = 4 * j + 1 := by omega
      have hi2 : 2 * (2 * j) + 2 = 4 * j + 2 := by omega
      have hi0 : 2 * (2 * j) = 4 * j := by omega
      rw [hi1, hi2, hi0] at h
      exact h
    rw [hcass] at h3
    rcases hq.dvd_mul.mp h3 with hq_hi | hq_lo
    · rcases c5_pellX_dvd_three j with ⟨t, ht⟩
      rw [ht] at hq_hi
      rcases hq.dvd_mul.mp hq_hi with hq3 | hqt
      · exact le_trans (Nat.le_of_dvd (by omega) hq3) hn_ge3
      · have hx_lt : c5_pellX (4 * j) < n := (c5_pell_strict_ge_one (4 * j) (by omega)).2
        have hx_rec : c5_pellX (4 * j + 2) = 2 * n + c5_pellX (4 * j) := rfl
        have ht_pos : 0 < t := by
          have := (c5_pell_bounds (4 * j + 2)).1
          omega
        have ht_le : t ≤ n := by omega
        exact le_trans (Nat.le_of_dvd ht_pos hqt) ht_le
    · have hlo_pos : 0 < c5_pellX (4 * j) := (c5_pell_bounds (4 * j)).1
      have hlo_le : c5_pellX (4 * j) ≤ n := (c5_pell_bounds (4 * j)).2.2
      exact le_trans (Nat.le_of_dvd hlo_pos hq_lo) hlo_le

lemma c5_smoothPart_dvd_of_le {Y Z : ℕ} (hYZ : Y ≤ Z) (n : ℕ) :
    c3_smoothPart Y n ∣ c3_smoothPart Z n := by
  unfold c3_smoothPart
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro q hq
  rw [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, le_trans hq.2 hYZ⟩

lemma c5_smoothPart_mul_roughPart_le {Y Z n : ℕ} (hYZ : Y ≤ Z) (hn : n ≠ 0) :
    c3_smoothPart Y n * c3_roughPart Z n ≤ n := by
  have hle : c3_smoothPart Y n ≤ c3_smoothPart Z n :=
    Nat.le_of_dvd (c3_smoothPart_pos Z n) (c5_smoothPart_dvd_of_le hYZ n)
  calc
    c3_smoothPart Y n * c3_roughPart Z n ≤ c3_smoothPart Z n * c3_roughPart Z n :=
      Nat.mul_le_mul_right _ hle
    _ = n := c3_smoothPart_mul_roughPart Z hn

lemma c5_roughPart_pos (Z : ℕ) {n : ℕ} (hn : n ≠ 0) : 0 < c3_roughPart Z n := by
  have h := c3_smoothPart_mul_roughPart Z hn
  by_contra h0
  have hz : c3_roughPart Z n = 0 := by omega
  rw [hz, mul_zero] at h
  exact hn h.symm

lemma c5_lt_roughPart_of_maxPrimeFac_gt {Z n : ℕ} (hn : 1 < n) (hZ : Z < n.maxPrimeFac) :
    Z < c3_roughPart Z n := by
  have hnot : ¬ n.maxPrimeFac ≤ Z := by omega
  rw [Nat.maxPrimeFac_le_iff hn] at hnot
  push Not at hnot
  rcases hnot with ⟨q, hq, hqdvd, hZq⟩
  have hn0 : n ≠ 0 := by omega
  have hq_mem : q ∈ n.primeFactors.filter (fun p => ¬ p ≤ Z) := by
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hq, hqdvd, hn0⟩, by omega⟩
  have hfac_pos : 0 < n.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hq hn0 hqdvd
  have hq_dvd_pow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
  have hpow_dvd : q ^ n.factorization q ∣ c3_roughPart Z n := by
    unfold c3_roughPart
    exact Finset.dvd_prod_of_mem _ hq_mem
  have hq_le : q ≤ c3_roughPart Z n :=
    Nat.le_of_dvd (c5_roughPart_pos Z hn0) (dvd_trans hq_dvd_pow hpow_dvd)
  omega

lemma c5_pow_card_lt_prod {α : Type*} [DecidableEq α] {S : Finset α} {f : α → ℕ} {Z : ℕ}
    (hS : S.Nonempty) (hf : ∀ x ∈ S, Z < f x) :
    Z ^ S.card < ∏ x ∈ S, f x := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    have hfa : Z < f a := hf a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · have ih' := ih hs (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      have hfa_pos : 0 < f a := by omega
      calc
        Z * Z ^ s.card ≤ f a * Z ^ s.card := Nat.mul_le_mul_right _ (le_of_lt hfa)
        _ < f a * ∏ x ∈ s, f x := Nat.mul_lt_mul_of_pos_left ih' hfa_pos
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp only [Finset.card_empty, pow_zero, mul_one, Finset.prod_empty]
      exact hfa

lemma c5_prime_dvd_smoothPart {Y n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqY : q ≤ Y)
    (hqdvd : q ∣ n) : q ∣ c3_smoothPart Y n := by
  have hq_mem : q ∈ n.primeFactors.filter (fun p => p ≤ Y) := by
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hq, hqdvd, hn⟩, hqY⟩
  have hfac_pos : 0 < n.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hq hn hqdvd
  have hq_dvd_pow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
  have hpow_dvd : q ^ n.factorization q ∣ c3_smoothPart Y n := by
    unfold c3_smoothPart
    exact Finset.dvd_prod_of_mem _ hq_mem
  exact dvd_trans hq_dvd_pow hpow_dvd

lemma c5_nat_prod_dvd_of_coprime {α : Type*} [DecidableEq α] {t : Finset α} {f : α → ℕ} {M : ℕ}
    (hcop : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → Nat.Coprime (f x) (f y))
    (hdvd : ∀ x ∈ t, f x ∣ M) :
    ∏ x ∈ t, f x ∣ M := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact one_dvd M
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : f a ∣ M := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : ∏ x ∈ s, f x ∣ M :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
         (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have ha_cop : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

lemma c5_smoothPart_prod_ge_prime_counts (S : Finset ℕ) (i Y : ℕ)
    (hS : ∀ p ∈ S, 0 < p ^ 2 + i) :
    ∏ q ∈ (Finset.Icc 2 Y).filter Nat.Prime,
        q ^ ((S.filter (fun p => q ∣ p ^ 2 + i)).card) ≤
      ∏ p ∈ S, c3_smoothPart Y (p ^ 2 + i) := by
  have hpos : 0 < ∏ p ∈ S, c3_smoothPart Y (p ^ 2 + i) :=
    Finset.prod_pos fun p _ => c3_smoothPart_pos Y (p ^ 2 + i)
  refine Nat.le_of_dvd hpos ?_
  refine c5_nat_prod_dvd_of_coprime ?_ ?_
  · intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.mem_filter] at hq₁ hq₂
    exact ((Nat.coprime_primes hq₁.2 hq₂.2).mpr hne).pow _ _
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    have hq_pow : q ^ (S.filter (fun p => q ∣ p ^ 2 + i)).card =
        ∏ _p ∈ S.filter (fun p => q ∣ p ^ 2 + i), q := by
      rw [Finset.prod_const]
    rw [hq_pow]
    have hd1 : ∏ _p ∈ S.filter (fun p => q ∣ p ^ 2 + i), q ∣
        ∏ p ∈ S.filter (fun p => q ∣ p ^ 2 + i), c3_smoothPart Y (p ^ 2 + i) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hne : p ^ 2 + i ≠ 0 := by have := hS p hp.1; omega
      exact c5_prime_dvd_smoothPart hne hq.2 hq.1.2 hp.2
    have hd2 : ∏ p ∈ S.filter (fun p => q ∣ p ^ 2 + i), c3_smoothPart Y (p ^ 2 + i) ∣
        ∏ p ∈ S, c3_smoothPart Y (p ^ 2 + i) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ S)
    exact dvd_trans hd1 hd2

lemma c5_cofactor_unique {p k i m₁ m₂ : ℕ} (hp : p.Prime) (hk : k < p)
    (hi1 : 1 ≤ i) (hi : i ≤ k)
    (hm1 : m₁ ∣ p ^ 2 + i) (hq1 : ((p ^ 2 + i) / m₁).Prime) (hqp1 : p < (p ^ 2 + i) / m₁)
    (hm2 : m₂ ∣ p ^ 2 + i) (hq2 : ((p ^ 2 + i) / m₂).Prime) (hqp2 : p < (p ^ 2 + i) / m₂) :
    m₁ = m₂ := by
  have hq_eq : (p ^ 2 + i) / m₁ = (p ^ 2 + i) / m₂ := by
    by_contra hne
    have hlt := c4_large_prime_unique_and_other_lt hp hk hi1 hi hq1 hqp1
      (Nat.div_dvd_of_dvd hm1) hq2 (Nat.div_dvd_of_dvd hm2) (Ne.symm hne)
    omega
  have h1 : m₁ * ((p ^ 2 + i) / m₁) = p ^ 2 + i := Nat.mul_div_cancel' hm1
  have h2 : m₂ * ((p ^ 2 + i) / m₂) = p ^ 2 + i := Nat.mul_div_cancel' hm2
  rw [← hq_eq] at h2
  have hq_pos : 0 < (p ^ 2 + i) / m₁ := hq1.pos
  exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)

lemma c5_weighted_badShift_eq_cofactor_sum (k X : ℕ) (S : Finset ℕ) (w : ℕ → ℕ)
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_gt : ∀ p ∈ S, k < p) (hS_le : ∀ p ∈ S, p ≤ X) :
    ∑ p ∈ S, w p * c5_badShiftCount k p =
      ∑ i ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Ico 1 X,
        ∑ p ∈ S.filter (fun p =>
          m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m), w p := by
  have h_inner : ∀ p ∈ S,
      w p * c5_badShiftCount k p =
        ∑ i ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Ico 1 X,
          if (m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m)
          then w p else 0 := by
    intro p hp
    have hp_prime := hS_prime p hp
    have hp_gt := hS_gt p hp
    have hp_le := hS_le p hp
    unfold c5_badShiftCount
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hi_lt : i < p := by omega
    have h_iff :
        (∃ q ∈ Finset.Ioc p (p ^ 2 + i), q.Prime ∧ q ∣ p ^ 2 + i) ↔
          ∃ m ∈ Finset.Ico 1 X,
            m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m := by
      constructor
      · rintro ⟨q, hq_mem, hq_pr, hq_dvd⟩
        have h1 : ∃ q, q.Prime ∧ p < q ∧ q ∣ p ^ 2 + i :=
          ⟨q, hq_pr, (Finset.mem_Ioc.mp hq_mem).1, hq_dvd⟩
        rcases (c5_large_prime_iff_small_cofactor hp_prime hi.1 hi_lt).mp h1 with
          ⟨m, hm1, hmp, hmdvd, hqpr, hqp⟩
        exact ⟨m, Finset.mem_Ico.mpr ⟨hm1, by omega⟩, hmp, hmdvd, hqpr, hqp⟩
      · rintro ⟨m, hm_mem, hmp, hmdvd, hqpr, hqp⟩
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm_mem).1
        rcases (c5_large_prime_iff_small_cofactor hp_prime hi.1 hi_lt).mpr
          ⟨m, hm1, hmp, hmdvd, hqpr, hqp⟩ with ⟨q, hq_pr, hpq, hq_dvd⟩
        have hq_le : q ≤ p ^ 2 + i := by
          have hpos : 0 < p ^ 2 + i := by have := hp_prime.pos; nlinarith
          exact Nat.le_of_dvd hpos hq_dvd
        exact ⟨q, Finset.mem_Ioc.mpr ⟨hpq, hq_le⟩, hq_pr, hq_dvd⟩
    by_cases hex : ∃ q ∈ Finset.Ioc p (p ^ 2 + i), q.Prime ∧ q ∣ p ^ 2 + i
    · simp only [hex, ↓reduceIte, mul_one]
      rcases h_iff.mp hex with ⟨m₀, hm₀_mem, hm₀_lt, hm₀_dvd, hm₀_pr, hm₀_gt⟩
      symm
      rw [Finset.sum_eq_single m₀]
      · simp only [hm₀_lt, hm₀_dvd, hm₀_pr, hm₀_gt, and_self, ↓reduceIte]
      · intro m hm hm_ne
        have hneg : ¬ (m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m) := by
          rintro ⟨_, hmdvd, hqpr, hqp⟩
          exact hm_ne (c5_cofactor_unique hp_prime hp_gt hi.1 hi.2 hmdvd hqpr hqp hm₀_dvd hm₀_pr hm₀_gt)
        simp only [hneg, ↓reduceIte]
      · intro hnot
        exact absurd hm₀_mem hnot
    · simp only [hex, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun m hm => ?_
      have hneg : ¬ (m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m) :=
        fun hP => hex (h_iff.mpr ⟨m, hm, hP⟩)
      simp only [hneg, ↓reduceIte]
  calc
    ∑ p ∈ S, w p * c5_badShiftCount k p
      = ∑ p ∈ S, ∑ i ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Ico 1 X,
          if (m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m)
          then w p else 0 := Finset.sum_congr rfl h_inner
    _ = ∑ i ∈ Finset.Icc 1 k, ∑ p ∈ S, ∑ m ∈ Finset.Ico 1 X,
          if (m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m)
          then w p else 0 := Finset.sum_comm
    _ = ∑ i ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Ico 1 X, ∑ p ∈ S,
          if (m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m)
          then w p else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Ico 1 X,
          ∑ p ∈ S.filter (fun p =>
            m < p ∧ m ∣ p ^ 2 + i ∧ ((p ^ 2 + i) / m).Prime ∧ p < (p ^ 2 + i) / m), w p := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_filter]
