import Mathlib

/-!
# Erdős Problem #313 — Primary Pseudoperfect Numbers: Exact `|P| ≤ 4` Classification, Odd-PPN `|P| ≥ 6` Bound, Giuga Congruence & Dual-Port Duality (Standalone Verified Library)

Standalone Mathlib-only formalization of **139 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche for **Erdős Problem #313 (Primary Pseudoperfect Numbers, OEIS A054377)**:

> Are there infinitely many integers $m \ge 2$ with a finite set $P$ of distinct primes such that
> $\sum_{p \in P} \frac{1}{p} = 1 - \frac{1}{m}$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Exact Small-Cardinality Classification & Odd-PPN Lower Bound (`c1_ppn_eq_prod`,
   `c1_ppn_card_four_unique`, `c1_ppn_odd_card_ge_six`):**
   Proves every solution satisfies `m = ∏ p ∈ P, p` (squarefree), completely classifies all solutions
   up to `|P| = 4` (`2, 6, 42, 1806`), and proves any odd primary pseudoperfect number must have `|P| ≥ 6`.
2. **Port-Defect Calculus & Hyperbola Factoring (`c2_port_close_one_unique`,
   `c2_port_close_two_bounds`, `c5_port_defect_no_drop_of_gt_ceil`):**
   Develops valid ports `(N, s, a)`, 1-prime closure uniqueness, 2-prime hyperbola divisor bounds,
   and defect monotonicity, certifying explicit witnesses up to `52495396602` (`7` primes).
3. **Giuga-Style Local Congruence, Dual-Port Duality & Sylvester/Erase-Replace Lifts
   (`c3_ppn_iff_local_congr_and_slack`, `c3_ppn_union_iff_dual_port_congr`,
   `c3_ppn_union_iff_mod_inv`, `c3_ppn_of_sylvester_lift`, `c5_ppn_erase_replace_iff`):**
   Exact equivalence with Giuga-type local congruences + global slack, modular-inverse dual-port
   duality, and erase-and-replace branching equivalences.
-/

set_option linter.unusedVariables false

def c1_IsPPNSol (m : ℕ) (P : Finset ℕ) : Prop :=
  1 < m ∧ (∀ p ∈ P, Nat.Prime p) ∧
    P.sum (fun p => (1 : ℚ) / (p : ℚ)) = 1 - 1 / (m : ℚ)

lemma c1_ppn_pos {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) : 0 < m :=
  lt_trans Nat.zero_lt_one h.1

lemma c1_ppn_nonempty {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) : P.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hsum := h.2.2
  rw [hne, Finset.sum_empty] at hsum
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (c1_ppn_pos h))
  have h1 : (m : ℚ) = 1 := by
    field_simp at hsum
    linarith
  have hm1 : m = 1 := by exact_mod_cast h1
  have hm_gt : 1 < m := h.1
  omega

lemma c1_prod_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < P.prod (fun p => p) :=
  Finset.prod_pos (fun p hp => (hP p hp).pos)

lemma c1_prime_coprime_prod_erase {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    {p : ℕ} (hp : p ∈ P) :
    Nat.Coprime p ((P.erase p).prod (fun q => q)) := by
  refine Nat.Coprime.prod_right (fun q hq => ?_)
  have hne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqP : q ∈ P := (Finset.mem_erase.mp hq).2
  exact (Nat.coprime_primes (hP p hp) (hP q hqP)).mpr (Ne.symm hne)

lemma c1_prime_dvd_prod_erase_of_ne {P : Finset ℕ} {p q : ℕ}
    (hp : p ∈ P) (hne : p ≠ q) :
    p ∣ (P.erase q).prod (fun r => r) :=
  Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_erase.mpr ⟨hne, hp⟩)

lemma c1_ppn_clear_denominators {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    m * P.sum (fun p => (P.erase p).prod (fun q => q)) + P.prod (fun q => q) =
      m * P.prod (fun q => q) := by
  let M : ℕ := P.prod (fun q => q)
  let S : ℕ := P.sum (fun p => (P.erase p).prod (fun q => q))
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (c1_ppn_pos h))
  have hM_mul : (M : ℚ) * P.sum (fun p => (1 : ℚ) / (p : ℚ)) = (S : ℚ) := by
    rw [Finset.mul_sum]
    dsimp only [S]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h.2.1 p hp).ne_zero
    let E : ℕ := (P.erase p).prod (fun q => q)
    have hmul_nat : M = p * E := (Finset.mul_prod_erase P (fun q => q) hp).symm
    have hmul : (M : ℚ) = (p : ℚ) * (E : ℚ) := by exact_mod_cast hmul_nat
    rw [hmul]
    field_simp
    rfl
  have hq : (m : ℚ) * (S : ℚ) + (M : ℚ) = (m : ℚ) * (M : ℚ) := by
    rw [← hM_mul, ← mul_assoc, mul_comm (m : ℚ) (M : ℚ), mul_assoc, h.2.2]
    field_simp
    ring
  have hnat : m * S + M = m * M := by exact_mod_cast hq
  exact hnat

lemma c1_ppn_prime_dvd_m {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P)
    {p : ℕ} (hp : p ∈ P) : p ∣ m := by
  have hEq := c1_ppn_clear_denominators h
  have hsplit : P.sum (fun q => (P.erase q).prod (fun r => r)) =
      (P.erase p).prod (fun r => r) +
      (P.erase p).sum (fun q => (P.erase q).prod (fun r => r)) :=
    (Finset.add_sum_erase P (fun q => (P.erase q).prod (fun r => r)) hp).symm
  rw [hsplit, mul_add] at hEq
  have hdvdM : p ∣ P.prod (fun q => q) := Finset.dvd_prod_of_mem (fun q => q) hp
  have hdvdRest : p ∣ (P.erase p).sum (fun q => (P.erase q).prod (fun r => r)) := by
    refine Finset.dvd_sum (fun q hq => ?_)
    exact c1_prime_dvd_prod_erase_of_ne hp (Ne.symm (Finset.mem_erase.mp hq).1)
  have hdvd1 : p ∣ m * (P.erase p).prod (fun r => r) := by
    have h1 : p ∣ m * (P.erase p).prod (fun r => r) +
        (m * (P.erase p).sum (fun q => (P.erase q).prod (fun r => r)) +
          P.prod (fun q => q)) := by
      rw [← add_assoc, hEq]
      exact dvd_mul_of_dvd_right hdvdM m
    have h2 : p ∣ m * (P.erase p).sum (fun q => (P.erase q).prod (fun r => r)) +
        P.prod (fun q => q) :=
      dvd_add (dvd_mul_of_dvd_right hdvdRest m) hdvdM
    exact (Nat.dvd_add_left h2).mp h1
  exact (c1_prime_coprime_prod_erase h.2.1 hp).dvd_of_dvd_mul_right hdvd1

lemma c1_prod_dvd_of_primes {m : ℕ} {S : Finset ℕ}
    (hP : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ m) :
    S.prod (fun q => q) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hP a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, Nat.Prime p :=
      fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have ha_dvd : a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : s.prod (fun q => q) ∣ m :=
      ih hs_prime (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (s.prod (fun q => q)) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hne : a ≠ q := fun hEq => ha (hEq ▸ hq)
      exact (Nat.coprime_primes ha_prime (hs_prime q hq)).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

lemma c1_ppn_prod_dvd_m {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    P.prod (fun q => q) ∣ m :=
  c1_prod_dvd_of_primes h.2.1 (fun _ hp => c1_ppn_prime_dvd_m h hp)

lemma c1_ppn_m_dvd_prod {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    m ∣ P.prod (fun q => q) := by
  have hEq := c1_ppn_clear_denominators h
  have h1 : m ∣ m * P.sum (fun p => (P.erase p).prod (fun q => q)) +
      P.prod (fun q => q) := by
    rw [hEq]
    exact dvd_mul_right m _
  exact (Nat.dvd_add_right (dvd_mul_right m _)).mp h1

lemma c1_ppn_eq_prod {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    m = P.prod (fun q => q) :=
  Nat.dvd_antisymm (c1_ppn_m_dvd_prod h) (c1_ppn_prod_dvd_m h)

lemma c1_ppn_unique_m {m₁ m₂ : ℕ} {P : Finset ℕ}
    (h₁ : c1_IsPPNSol m₁ P) (h₂ : c1_IsPPNSol m₂ P) : m₁ = m₂ := by
  rw [c1_ppn_eq_prod h₁, c1_ppn_eq_prod h₂]

lemma c1_ppn_sum_prod_erase_eq {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    1 + P.sum (fun p => (P.erase p).prod (fun q => q)) = m := by
  have hEq := c1_ppn_clear_denominators h
  have hm := c1_ppn_eq_prod h
  rw [← hm] at hEq
  have hmul : m * (1 + P.sum (fun p => (P.erase p).prod (fun q => q))) = m * m := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (c1_ppn_pos h) hmul

lemma c1_ppn_div_eq_prod_erase {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P)
    {p : ℕ} (hp : p ∈ P) :
    m / p = (P.erase p).prod (fun q => q) := by
  rw [c1_ppn_eq_prod h, ← Finset.mul_prod_erase P (fun q => q) hp]
  exact Nat.mul_div_cancel_left _ (h.2.1 p hp).pos

lemma c1_ppn_sum_div_identity {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    1 + P.sum (fun p => m / p) = m := by
  have hsum : P.sum (fun p => m / p) =
      P.sum (fun p => (P.erase p).prod (fun q => q)) :=
    Finset.sum_congr rfl (fun _ hp => c1_ppn_div_eq_prod_erase h hp)
  rw [hsum]
  exact c1_ppn_sum_prod_erase_eq h

lemma c1_ppn_local_congruence {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P)
    {p : ℕ} (hp : p ∈ P) :
    p ∣ (P.erase p).prod (fun q => q) + 1 := by
  have hEq := c1_ppn_sum_prod_erase_eq h
  rw [← Finset.add_sum_erase P (fun q => (P.erase q).prod (fun r => r)) hp] at hEq
  have hdvdM : p ∣ m := c1_ppn_prime_dvd_m h hp
  have hdvdRest : p ∣ (P.erase p).sum (fun q => (P.erase q).prod (fun r => r)) := by
    refine Finset.dvd_sum (fun q hq => ?_)
    exact c1_prime_dvd_prod_erase_of_ne hp (Ne.symm (Finset.mem_erase.mp hq).1)
  have h1 : p ∣ ((P.erase p).prod (fun q => q) + 1) +
      (P.erase p).sum (fun q => (P.erase q).prod (fun r => r)) := by
    have hrearr : ((P.erase p).prod (fun q => q) + 1) +
        (P.erase p).sum (fun q => (P.erase q).prod (fun r => r)) = m := by
      omega
    rw [hrearr]
    exact hdvdM
  exact (Nat.dvd_add_left hdvdRest).mp h1

lemma c1_ppn_div_add_one_dvd {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P)
    {p : ℕ} (hp : p ∈ P) :
    p ∣ m / p + 1 := by
  rw [c1_ppn_div_eq_prod_erase h hp]
  exact c1_ppn_local_congruence h hp

lemma c1_ppn_div_mod_eq_pred {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P)
    {p : ℕ} (hp : p ∈ P) :
    (m / p) % p = p - 1 := by
  have hdvd := c1_ppn_div_add_one_dvd h hp
  have hp2 : 2 ≤ p := (h.2.1 p hp).two_le
  obtain ⟨k, hk⟩ := hdvd
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp at hk
  · have hk1 : k = (k - 1) + 1 := by omega
    have h1 : m / p + 1 = p * (k - 1) + p := by
      calc m / p + 1 = p * k := hk
        _ = p * ((k - 1) + 1) := by rw [← hk1]
        _ = p * (k - 1) + p := by ring
    have hdiv : m / p = p * (k - 1) + (p - 1) := by omega
    rw [hdiv, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)

lemma c1_ppn_of_sum_prod_erase {P : Finset ℕ} (hne : P.Nonempty)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hEq : 1 + P.sum (fun p => (P.erase p).prod (fun q => q)) = P.prod (fun q => q)) :
    c1_IsPPNSol (P.prod (fun q => q)) P := by
  let M : ℕ := P.prod (fun q => q)
  let S : ℕ := P.sum (fun p => (P.erase p).prod (fun q => q))
  obtain ⟨p₀, hp₀⟩ := hne
  have hm_gt1 : 1 < M := by
    dsimp only [M]
    rw [← Finset.mul_prod_erase P (fun q => q) hp₀]
    have hp2 : 2 ≤ p₀ := (hP p₀ hp₀).two_le
    have hrest : 1 ≤ (P.erase p₀).prod (fun q => q) :=
      Finset.prod_pos (fun q hq => (hP q (Finset.mem_erase.mp hq).2).pos)
    nlinarith
  refine ⟨hm_gt1, hP, ?_⟩
  have hM0 : (M : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hm_gt1))
  have hq : (1 : ℚ) + (S : ℚ) = (M : ℚ) := by
    have hEq' : 1 + S = M := hEq
    exact_mod_cast hEq'
  have hsum : P.sum (fun p => (1 : ℚ) / (p : ℚ)) = (S : ℚ) / (M : ℚ) := by
    dsimp only [S]
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hP p hp).ne_zero
    let E : ℕ := (P.erase p).prod (fun q => q)
    have hmul_nat : M = p * E := (Finset.mul_prod_erase P (fun q => q) hp).symm
    have hmul : (M : ℚ) = (p : ℚ) * (E : ℚ) := by exact_mod_cast hmul_nat
    have hE0 : (E : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt
        (Finset.prod_pos (fun q hq => (hP q (Finset.mem_erase.mp hq).2).pos)))
    rw [hmul]
    field_simp
    rfl
  change P.sum (fun p => (1 : ℚ) / (p : ℚ)) = 1 - 1 / (M : ℚ)
  rw [hsum]
  field_simp
  linarith

lemma c1_ppn_iff_sum_prod_erase {P : Finset ℕ} (hne : P.Nonempty)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    c1_IsPPNSol (P.prod (fun q => q)) P ↔
      1 + P.sum (fun p => (P.erase p).prod (fun q => q)) = P.prod (fun q => q) :=
  ⟨fun h => c1_ppn_sum_prod_erase_eq h, fun hEq => c1_ppn_of_sum_prod_erase hne hP hEq⟩

def c1_IsZnam (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, 1 < x) ∧ ∀ x ∈ S, x ∣ (S.erase x).prod (fun y => y) + 1

lemma c1_ppn_is_znam {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    c1_IsZnam P :=
  ⟨c1_ppn_nonempty h, fun p hp => (h.2.1 p hp).one_lt,
    fun _ hp => c1_ppn_local_congruence h hp⟩

lemma c1_prod_dvd_one_add_sum_prod_erase {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hloc : ∀ p ∈ P, p ∣ (P.erase p).prod (fun q => q) + 1) :
    P.prod (fun q => q) ∣ 1 + P.sum (fun p => (P.erase p).prod (fun q => q)) := by
  refine c1_prod_dvd_of_primes hP (fun p hp => ?_)
  have hsplit : P.sum (fun q => (P.erase q).prod (fun r => r)) =
      (P.erase p).prod (fun r => r) +
      (P.erase p).sum (fun q => (P.erase q).prod (fun r => r)) :=
    (Finset.add_sum_erase P (fun q => (P.erase q).prod (fun r => r)) hp).symm
  rw [hsplit]
  have hrearr : 1 + ((P.erase p).prod (fun r => r) +
      (P.erase p).sum (fun q => (P.erase q).prod (fun r => r))) =
      ((P.erase p).prod (fun r => r) + 1) +
      (P.erase p).sum (fun q => (P.erase q).prod (fun r => r)) := by
    omega
  rw [hrearr]
  refine dvd_add (hloc p hp) (Finset.dvd_sum (fun q hq => ?_))
  exact c1_prime_dvd_prod_erase_of_ne hp (Ne.symm (Finset.mem_erase.mp hq).1)

lemma c1_ppn_of_local_congruence_and_sum_lt_one {P : Finset ℕ}
    (hne : P.Nonempty) (hP : ∀ p ∈ P, Nat.Prime p)
    (hloc : ∀ p ∈ P, p ∣ (P.erase p).prod (fun q => q) + 1)
    (hlt : P.sum (fun p => (1 : ℚ) / (p : ℚ)) < 1) :
    c1_IsPPNSol (P.prod (fun q => q)) P := by
  let M : ℕ := P.prod (fun q => q)
  let S : ℕ := P.sum (fun p => (P.erase p).prod (fun q => q))
  have hM_pos : 0 < M := c1_prod_pos hP
  have hM_mul : (M : ℚ) * P.sum (fun p => (1 : ℚ) / (p : ℚ)) = (S : ℚ) := by
    rw [Finset.mul_sum]
    dsimp only [S]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hP p hp).ne_zero
    let E : ℕ := (P.erase p).prod (fun q => q)
    have hmul_nat : M = p * E := (Finset.mul_prod_erase P (fun q => q) hp).symm
    have hmul : (M : ℚ) = (p : ℚ) * (E : ℚ) := by exact_mod_cast hmul_nat
    rw [hmul]
    field_simp
    rfl
  have hS_lt_q : (S : ℚ) < (M : ℚ) := by
    rw [← hM_mul]
    have hM_pos_q : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
    nlinarith
  have hS_lt : S < M := by exact_mod_cast hS_lt_q
  have hdvd : M ∣ 1 + S := c1_prod_dvd_one_add_sum_prod_erase hP hloc
  have hle : M ≤ 1 + S := Nat.le_of_dvd (by omega : 0 < 1 + S) hdvd
  have hEq : 1 + S = M := by omega
  exact c1_ppn_of_sum_prod_erase hne hP hEq

lemma c1_ppn_primes_eq_primeFactors {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    P = m.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · intro hp
    exact ⟨h.2.1 p hp, c1_ppn_prime_dvd_m h hp, Nat.ne_of_gt (c1_ppn_pos h)⟩
  · rintro ⟨hp_prime, hp_dvd, _⟩
    rw [c1_ppn_eq_prod h] at hp_dvd
    obtain ⟨q, hqP, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
    have hq_prime := h.2.1 q hqP
    have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    rwa [hEq]

lemma c1_ppn_unique_P {m : ℕ} {P₁ P₂ : Finset ℕ}
    (h₁ : c1_IsPPNSol m P₁) (h₂ : c1_IsPPNSol m P₂) : P₁ = P₂ := by
  rw [c1_ppn_primes_eq_primeFactors h₁, c1_ppn_primes_eq_primeFactors h₂]

lemma c1_ppn_squarefree {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    Squarefree m := by
  intro x hx
  by_contra hnu
  have hx1 : x ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  obtain ⟨p, hp_prime, hp_dvd_x⟩ := Nat.exists_prime_and_dvd hx1
  have hpp_dvd : p * p ∣ m := dvd_trans (mul_dvd_mul hp_dvd_x hp_dvd_x) hx
  have hp_dvd_m : p ∣ m := dvd_trans (dvd_mul_right p p) hpp_dvd
  have hpP : p ∈ P := by
    rw [c1_ppn_primes_eq_primeFactors h, Nat.mem_primeFactors]
    exact ⟨hp_prime, hp_dvd_m, Nat.ne_of_gt (c1_ppn_pos h)⟩
  rw [c1_ppn_eq_prod h, ← Finset.mul_prod_erase P (fun q => q) hpP] at hpp_dvd
  have hp_dvd_erase : p ∣ (P.erase p).prod (fun q => q) :=
    (mul_dvd_mul_iff_left hp_prime.ne_zero).mp hpp_dvd
  have hcop := c1_prime_coprime_prod_erase h.2.1 hpP
  have h1 : p ∣ 1 := by
    have hg := Nat.dvd_gcd (dvd_refl p) hp_dvd_erase
    rwa [hcop.gcd_eq_one] at hg
  exact hp_prime.not_dvd_one h1

lemma c1_ppn_prime_sq_not_dvd {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P)
    {p : ℕ} (hp : p ∈ P) : ¬ (p * p ∣ m) := by
  intro hdvd
  have hu : IsUnit p := c1_ppn_squarefree h p hdvd
  exact (h.2.1 p hp).ne_one (Nat.isUnit_iff.mp hu)

lemma c1_ppn_sum_lt_one {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    P.sum (fun p => (1 : ℚ) / (p : ℚ)) < 1 := by
  rw [h.2.2]
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (c1_ppn_pos h)
  have hinv : (0 : ℚ) < 1 / (m : ℚ) := one_div_pos.mpr hm_pos
  linarith

lemma c1_ppn_iff_local_congruence_and_sum_lt_one {P : Finset ℕ} (hne : P.Nonempty)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    c1_IsPPNSol (P.prod (fun q => q)) P ↔
      (∀ p ∈ P, p ∣ (P.erase p).prod (fun q => q) + 1) ∧
        P.sum (fun p => (1 : ℚ) / (p : ℚ)) < 1 :=
  ⟨fun h => ⟨fun _ hp => c1_ppn_local_congruence h hp, c1_ppn_sum_lt_one h⟩,
   fun ⟨hloc, hlt⟩ => c1_ppn_of_local_congruence_and_sum_lt_one hne hP hloc hlt⟩

lemma c1_ppn_two_pow_card_le {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    2 ^ P.card ≤ m := by
  rw [c1_ppn_eq_prod h]
  calc 2 ^ P.card = P.prod (fun _ => 2) := by simp
    _ ≤ P.prod (fun p => p) :=
      Finset.prod_le_prod (fun p hp => (h.2.1 p hp).two_le)

lemma c1_ppn_sylvester_extension {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hprime : Nat.Prime (m + 1)) :
    c1_IsPPNSol (m * (m + 1)) (insert (m + 1) P) := by
  have hnotmem : m + 1 ∉ P := by
    intro hmem
    have hdvd : m + 1 ∣ m := c1_ppn_prime_dvd_m h hmem
    have hle : m + 1 ≤ m := Nat.le_of_dvd (c1_ppn_pos h) hdvd
    omega
  refine ⟨by nlinarith [h.1], ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpP
    · exact hprime
    · exact h.2.1 p hpP
  · rw [Finset.sum_insert hnotmem, h.2.2]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (c1_ppn_pos h))
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma c1_ppn_two_prime_extension {m p q : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hmp : m < p) (hmq : m < q) (hrel : (p - m) * (q - m) = m * m + 1) :
    c1_IsPPNSol (m * p * q) (insert p (insert q P)) := by
  have hp_not_mem : p ∉ P := by
    intro hmem
    have hle : p ≤ m := Nat.le_of_dvd (c1_ppn_pos h) (c1_ppn_prime_dvd_m h hmem)
    omega
  have hq_not_mem : q ∉ P := by
    intro hmem
    have hle : q ≤ m := Nat.le_of_dvd (c1_ppn_pos h) (c1_ppn_prime_dvd_m h hmem)
    omega
  have hp_not_ins : p ∉ insert q P := by
    simp [hpq, hp_not_mem]
  have hm_pos : 0 < m := c1_ppn_pos h
  have hgt1 : 1 < m * p * q := by
    have hmp2 : 2 ≤ m * p := by nlinarith [h.1, hp.two_le]
    nlinarith [hq.two_le]
  refine ⟨hgt1, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hrP
    · exact hp
    · exact hq
    · exact h.2.1 r hrP
  · rw [Finset.sum_insert hp_not_ins, Finset.sum_insert hq_not_mem, h.2.2]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hrel_nat : p * q = m * p + m * q + 1 := by
      have hp_eq : p = (p - m) + m := by omega
      have hq_eq : q = (q - m) + m := by omega
      nlinarith
    have hrel_q : (p : ℚ) * (q : ℚ) = (m : ℚ) * (p : ℚ) + (m : ℚ) * (q : ℚ) + 1 := by
      exact_mod_cast hrel_nat
    push_cast
    field_simp
    nlinarith [hrel_q]

lemma c1_ppn_port_filling_sum {m₁ m₂ : ℕ} {P₁ P₂ : Finset ℕ}
    (h₁ : c1_IsPPNSol m₁ P₁) (h₂ : c1_IsPPNSol m₂ P₂) (hsub : P₁ ⊆ P₂) :
    (P₂ \ P₁).sum (fun p => (1 : ℚ) / (p : ℚ)) = 1 / (m₁ : ℚ) - 1 / (m₂ : ℚ) := by
  have hsplit : (P₂ \ P₁).sum (fun p => (1 : ℚ) / (p : ℚ)) +
      P₁.sum (fun p => (1 : ℚ) / (p : ℚ)) =
      P₂.sum (fun p => (1 : ℚ) / (p : ℚ)) :=
    Finset.sum_sdiff hsub
  rw [h₁.2.2, h₂.2.2] at hsplit
  linarith

lemma c1_ppn_port_filling_prod {m₁ m₂ : ℕ} {P₁ P₂ : Finset ℕ}
    (h₁ : c1_IsPPNSol m₁ P₁) (h₂ : c1_IsPPNSol m₂ P₂) (hsub : P₁ ⊆ P₂) :
    m₂ = m₁ * (P₂ \ P₁).prod (fun p => p) := by
  have hsplit := Finset.prod_sdiff hsub (f := fun p => p)
  rw [← c1_ppn_eq_prod h₁, ← c1_ppn_eq_prod h₂, mul_comm] at hsplit
  exact hsplit.symm

lemma c1_ppn_port_filling_extension {m₁ : ℕ} {P₁ Q : Finset ℕ}
    (h₁ : c1_IsPPNSol m₁ P₁) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hdisj : Disjoint P₁ Q)
    (hsum : Q.sum (fun q => (1 : ℚ) / (q : ℚ)) =
      1 / (m₁ : ℚ) - 1 / ((m₁ * Q.prod (fun q => q) : ℕ) : ℚ)) :
    c1_IsPPNSol (m₁ * Q.prod (fun q => q)) (P₁ ∪ Q) := by
  have hQ_pos : 0 < Q.prod (fun q => q) := c1_prod_pos hQ
  refine ⟨by nlinarith [h₁.1], ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp₁ | hpQ
    · exact h₁.2.1 p hp₁
    · exact hQ p hpQ
  · rw [Finset.sum_union hdisj, h₁.2.2, hsum]
    ring

lemma c1_ppn_port_filling_card_one {m₁ m₂ : ℕ} {P₁ P₂ : Finset ℕ}
    (h₁ : c1_IsPPNSol m₁ P₁) (h₂ : c1_IsPPNSol m₂ P₂)
    (hsub : P₁ ⊆ P₂) (hcard : (P₂ \ P₁).card = 1) :
    Nat.Prime (m₁ + 1) ∧ m₂ = m₁ * (m₁ + 1) ∧ P₂ = insert (m₁ + 1) P₁ := by
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard
  have hsum := c1_ppn_port_filling_sum h₁ h₂ hsub
  have hprod := c1_ppn_port_filling_prod h₁ h₂ hsub
  rw [hq_eq, Finset.sum_singleton] at hsum
  rw [hq_eq, Finset.prod_singleton] at hprod
  have hq_mem_sdiff : q ∈ P₂ \ P₁ := by rw [hq_eq]; simp
  have hq_mem_P₂ : q ∈ P₂ := (Finset.mem_sdiff.mp hq_mem_sdiff).1
  have hq_prime : Nat.Prime q := h₂.2.1 q hq_mem_P₂
  have hm₁_pos : 0 < m₁ := c1_ppn_pos h₁
  have hm₁0 : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm₁_pos)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
  have hprod_q : (m₂ : ℚ) = (m₁ : ℚ) * (q : ℚ) := by exact_mod_cast hprod
  rw [hprod_q] at hsum
  have hq_val_q : (q : ℚ) = (m₁ : ℚ) + 1 := by
    field_simp at hsum
    linarith
  have hq_val : q = m₁ + 1 := by exact_mod_cast hq_val_q
  subst hq_val
  refine ⟨hq_prime, hprod, ?_⟩
  ext x
  simp only [Finset.mem_insert]
  constructor
  · intro hx
    by_cases hx₁ : x ∈ P₁
    · exact Or.inr hx₁
    · have hxs : x ∈ P₂ \ P₁ := Finset.mem_sdiff.mpr ⟨hx, hx₁⟩
      rw [hq_eq, Finset.mem_singleton] at hxs
      exact Or.inl hxs
  · rintro (rfl | hx₁)
    · exact hq_mem_P₂
    · exact hsub hx₁

lemma c1_ppn_port_filling_card_two {m₁ m₂ p q : ℕ} {P₁ P₂ : Finset ℕ}
    (h₁ : c1_IsPPNSol m₁ P₁) (h₂ : c1_IsPPNSol m₂ P₂)
    (hsub : P₁ ⊆ P₂) (hpq : p ≠ q) (hsdiff : P₂ \ P₁ = {p, q}) :
    m₁ < p ∧ m₁ < q ∧ (p - m₁) * (q - m₁) = m₁ * m₁ + 1 := by
  have hsum := c1_ppn_port_filling_sum h₁ h₂ hsub
  have hprod := c1_ppn_port_filling_prod h₁ h₂ hsub
  rw [hsdiff, Finset.sum_pair hpq] at hsum
  rw [hsdiff, Finset.prod_pair hpq] at hprod
  have hp_mem : p ∈ P₂ := (Finset.mem_sdiff.mp (by rw [hsdiff]; simp)).1
  have hq_mem : q ∈ P₂ := (Finset.mem_sdiff.mp (by rw [hsdiff]; simp)).1
  have hp_prime : Nat.Prime p := h₂.2.1 p hp_mem
  have hq_prime : Nat.Prime q := h₂.2.1 q hq_mem
  have hm₁_pos : 0 < m₁ := c1_ppn_pos h₁
  have hm₁0 : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm₁_pos)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
  have hprod_q : (m₂ : ℚ) = (m₁ : ℚ) * ((p : ℚ) * (q : ℚ)) := by
    exact_mod_cast hprod
  rw [hprod_q] at hsum
  have hrel_q : (p : ℚ) * (q : ℚ) = (m₁ : ℚ) * (p : ℚ) + (m₁ : ℚ) * (q : ℚ) + 1 := by
    have h1 : (m₁ : ℚ) * (p : ℚ) * (q : ℚ) * (1 / (p : ℚ) + 1 / (q : ℚ)) =
        (m₁ : ℚ) * (p : ℚ) * (q : ℚ) *
          (1 / (m₁ : ℚ) - 1 / ((m₁ : ℚ) * ((p : ℚ) * (q : ℚ)))) := by
      rw [hsum]
    have hL1 : (m₁ : ℚ) * (p : ℚ) * (q : ℚ) * (1 / (p : ℚ)) = (m₁ : ℚ) * (q : ℚ) := by
      calc (m₁ : ℚ) * (p : ℚ) * (q : ℚ) * (1 / (p : ℚ))
          = (m₁ : ℚ) * (q : ℚ) * ((p : ℚ) / (p : ℚ)) := by ring
        _ = (m₁ : ℚ) * (q : ℚ) := by rw [div_self hp0, mul_one]
    have hL2 : (m₁ : ℚ) * (p : ℚ) * (q : ℚ) * (1 / (q : ℚ)) = (m₁ : ℚ) * (p : ℚ) := by
      calc (m₁ : ℚ) * (p : ℚ) * (q : ℚ) * (1 / (q : ℚ))
          = (m₁ : ℚ) * (p : ℚ) * ((q : ℚ) / (q : ℚ)) := by ring
        _ = (m₁ : ℚ) * (p : ℚ) := by rw [div_self hq0, mul_one]
    have hR1 : (m₁ : ℚ) * (p : ℚ) * (q : ℚ) * (1 / (m₁ : ℚ)) = (p : ℚ) * (q : ℚ) := by
      calc (m₁ : ℚ) * (p : ℚ) * (q : ℚ) * (1 / (m₁ : ℚ))
          = (p : ℚ) * (q : ℚ) * ((m₁ : ℚ) / (m₁ : ℚ)) := by ring
        _ = (p : ℚ) * (q : ℚ) := by rw [div_self hm₁0, mul_one]
    have hmpq0 : (m₁ : ℚ) * ((p : ℚ) * (q : ℚ)) ≠ 0 :=
      mul_ne_zero hm₁0 (mul_ne_zero hp0 hq0)
    have hR2 : (m₁ : ℚ) * (p : ℚ) * (q : ℚ) *
        (1 / ((m₁ : ℚ) * ((p : ℚ) * (q : ℚ)))) = 1 := by
      calc (m₁ : ℚ) * (p : ℚ) * (q : ℚ) * (1 / ((m₁ : ℚ) * ((p : ℚ) * (q : ℚ))))
          = ((m₁ : ℚ) * ((p : ℚ) * (q : ℚ))) / ((m₁ : ℚ) * ((p : ℚ) * (q : ℚ))) := by ring
        _ = 1 := div_self hmpq0
    rw [mul_add, mul_sub, hL1, hL2, hR1, hR2] at h1
    linarith
  have hrel : p * q = m₁ * p + m₁ * q + 1 := by exact_mod_cast hrel_q
  have hp_pos : 0 < p := hp_prime.pos
  have hq_pos : 0 < q := hq_prime.pos
  have hmp : m₁ < p := by nlinarith
  have hmq : m₁ < q := by nlinarith
  have hp_eq : p = (p - m₁) + m₁ := by omega
  have hq_eq : q = (q - m₁) + m₁ := by omega
  exact ⟨hmp, hmq, by nlinarith⟩

lemma c1_ppn_concrete_2 : c1_IsPPNSol 2 {2} := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_singleton.mp hp]
    norm_num
  · simp
    norm_num

lemma c1_ppn_concrete_6 : c1_IsPPNSol 6 {3, 2} :=
  c1_ppn_sylvester_extension c1_ppn_concrete_2 (by norm_num)

lemma c1_ppn_concrete_42 : c1_IsPPNSol 42 {7, 3, 2} :=
  c1_ppn_sylvester_extension c1_ppn_concrete_6 (by norm_num)

lemma c1_ppn_concrete_1806 : c1_IsPPNSol 1806 {43, 7, 3, 2} :=
  c1_ppn_sylvester_extension c1_ppn_concrete_42 (by norm_num)

lemma c1_ppn_concrete_47058 : c1_IsPPNSol 47058 {2, 3, 11, 23, 31} := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · simp
    norm_num

lemma c1_ppn_concrete_2214502422 :
    c1_IsPPNSol 2214502422 {47059, 2, 3, 11, 23, 31} :=
  c1_ppn_sylvester_extension c1_ppn_concrete_47058 (by norm_num)

lemma c1_ppn_concrete_52495396602 :
    c1_IsPPNSol 52495396602 {2, 3, 11, 17, 101, 149, 3109} := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · simp
    norm_num

lemma c1_ppn_mod_four_of_two_mem {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (h2 : 2 ∈ P) : m % 4 = 2 := by
  have hm : m = 2 * (P.erase 2).prod (fun q => q) := by
    rw [c1_ppn_eq_prod h, ← Finset.mul_prod_erase P (fun q => q) h2]
  have hcop := c1_prime_coprime_prod_erase h.2.1 h2
  have hndvd : ¬ (2 ∣ (P.erase 2).prod (fun q => q)) := by
    intro hdvd
    have h1 : 2 ∣ 1 := by
      have hg := Nat.dvd_gcd (dvd_refl 2) hdvd
      rwa [hcop.gcd_eq_one] at hg
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at hndvd
  omega

lemma c1_ppn_mod_twelve_of_two_three_mem {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (h2 : 2 ∈ P) (h3 : 3 ∈ P) : m % 12 = 6 := by
  have h4 : m % 4 = 2 := c1_ppn_mod_four_of_two_mem h h2
  have h3dvd : 3 ∣ m := c1_ppn_prime_dvd_m h h3
  rw [Nat.dvd_iff_mod_eq_zero] at h3dvd
  omega

lemma c1_prod_mod_two_of_odd {S : Finset ℕ} (hS : ∀ q ∈ S, q % 2 = 1) :
    S.prod (fun q => q) % 2 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : a % 2 = 1 := hS a (Finset.mem_insert_self a s)
    have hs1 : s.prod (fun q => q) % 2 = 1 :=
      ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    rw [Nat.mul_mod, ha1, hs1]

lemma c1_sum_mod_two_of_odd {S : Finset ℕ} {f : ℕ → ℕ}
    (hS : ∀ q ∈ S, f q % 2 = 1) :
    (∑ q ∈ S, f q) % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha1 : f a % 2 = 1 := hS a (Finset.mem_insert_self a s)
    have hs1 : (∑ q ∈ s, f q) % 2 = s.card % 2 :=
      ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    rw [Nat.add_mod, ha1, hs1, Nat.add_mod s.card 1 2]
    omega

lemma c1_ppn_card_even_of_two_not_mem {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (h2 : 2 ∉ P) : Even P.card := by
  have hodd : ∀ q ∈ P, q % 2 = 1 := by
    intro q hq
    rcases (h.2.1 q hq).eq_two_or_odd with rfl | hqodd
    · exact absurd hq h2
    · exact hqodd
  have hm_odd : m % 2 = 1 := by
    rw [c1_ppn_eq_prod h]
    exact c1_prod_mod_two_of_odd hodd
  have hsum_mod : (∑ p ∈ P, (P.erase p).prod (fun q => q)) % 2 = P.card % 2 := by
    refine c1_sum_mod_two_of_odd (fun p _ => ?_)
    exact c1_prod_mod_two_of_odd (fun q hq => hodd q (Finset.mem_erase.mp hq).2)
  have hEq : 1 + ∑ p ∈ P, (P.erase p).prod (fun q => q) = m :=
    c1_ppn_sum_prod_erase_eq h
  rw [Nat.even_iff]
  omega

lemma c1_ppn_card_one_unique {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hcard : P.card = 1) :
    m = 2 ∧ P = {2} := by
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
  have hM := c1_ppn_eq_prod h
  have hS := c1_ppn_sum_prod_erase_eq h
  simp at hM hS
  have hp : p = 2 := by omega
  subst hp
  exact ⟨hM, rfl⟩

lemma c1_ppn_prime_eq_two {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hm : Nat.Prime m) : m = 2 := by
  have hP : P = {m} := by
    rw [c1_ppn_primes_eq_primeFactors h]
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hpm, _⟩
      exact (Nat.prime_dvd_prime_iff_eq hp hm).mp hpm
    · intro hpm
      subst hpm
      exact ⟨hm, dvd_refl _, hm.ne_zero⟩
  have hcard : P.card = 1 := by rw [hP]; simp
  exact (c1_ppn_card_one_unique h hcard).1

lemma c1_ppn_prime_lt_m_of_card_ge_two {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hcard : 2 ≤ P.card) {p : ℕ} (hp : p ∈ P) :
    p < m := by
  have hm := c1_ppn_eq_prod h
  rw [← Finset.mul_prod_erase P (fun q => q) hp] at hm
  have herase_card : 1 ≤ (P.erase p).card := by
    rw [Finset.card_erase_of_mem hp]
    omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (P.erase p).card)
  have hq_prime : Nat.Prime q := h.2.1 q (Finset.mem_erase.mp hq).2
  have hE_ge2 : 2 ≤ (P.erase p).prod (fun r => r) := by
    rw [← Finset.mul_prod_erase (P.erase p) (fun r => r) hq]
    have hrest : 1 ≤ ((P.erase p).erase q).prod (fun r => r) :=
      Finset.prod_pos (fun r hr =>
        (h.2.1 r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).pos)
    nlinarith [hq_prime.two_le]
  have hp_pos : 0 < p := (h.2.1 p hp).pos
  nlinarith

lemma c1_ppn_min_prime_le_card {m k : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hcard : 2 ≤ P.card) (hk_pos : 0 < k)
    (hk : ∀ p ∈ P, k ≤ p) : k ≤ P.card := by
  obtain ⟨p₀, hp₀⟩ := c1_ppn_nonempty h
  have hkm : k < m := lt_of_le_of_lt (hk p₀ hp₀) (c1_ppn_prime_lt_m_of_card_ge_two h hcard hp₀)
  have hk_pos_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk_pos
  have hkm_q : (k : ℚ) < (m : ℚ) := by exact_mod_cast hkm
  have hinv_lt : (1 : ℚ) / (m : ℚ) < 1 / (k : ℚ) :=
    one_div_lt_one_div_of_lt hk_pos_q hkm_q
  have hsum_le : P.sum (fun p => (1 : ℚ) / (p : ℚ)) ≤ (P.card : ℚ) / (k : ℚ) := by
    calc P.sum (fun p => (1 : ℚ) / (p : ℚ))
        ≤ P.sum (fun _ => (1 : ℚ) / (k : ℚ)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          exact one_div_le_one_div_of_le hk_pos_q (by exact_mod_cast hk p hp)
      _ = (P.card : ℚ) * ((1 : ℚ) / (k : ℚ)) := by simp
      _ = (P.card : ℚ) / (k : ℚ) := by ring
  have hineq : (1 : ℚ) - 1 / (k : ℚ) < (P.card : ℚ) / (k : ℚ) := by
    linarith [h.2.2]
  have hk_mul : (k : ℚ) - 1 < (P.card : ℚ) := by
    have h1 : (k : ℚ) * ((1 : ℚ) - 1 / (k : ℚ)) < (k : ℚ) * ((P.card : ℚ) / (k : ℚ)) :=
      mul_lt_mul_of_pos_left hineq hk_pos_q
    have hk0 : (k : ℚ) ≠ 0 := ne_of_gt hk_pos_q
    field_simp at h1
    linarith
  have hnat : k - 1 < P.card := by
    have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    rw [← hk1] at hk_mul
    exact_mod_cast hk_mul
  omega

lemma c1_ppn_card_two_unique {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hcard : P.card = 2) :
    m = 6 ∧ P = {2, 3} := by
  obtain ⟨p, q, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have hp2 : 2 ≤ p := (h.2.1 p (by simp)).two_le
  have hq2 : 2 ≤ q := (h.2.1 q (by simp)).two_le
  have hM := c1_ppn_eq_prod h
  have hS := c1_ppn_sum_prod_erase_eq h
  have hprod : ({p, q} : Finset ℕ).prod (fun r => r) = p * q := by
    simp [hne]
  have herase_p : ({p, q} : Finset ℕ).erase p = {q} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxp, rfl | rfl⟩
      · exact absurd rfl hxp
      · rfl
    · rintro rfl
      exact ⟨hne.symm, Or.inr rfl⟩
  have herase_q : ({p, q} : Finset ℕ).erase q = {p} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxq, rfl | rfl⟩
      · rfl
      · exact absurd rfl hxq
    · rintro rfl
      exact ⟨hne, Or.inl rfl⟩
  have hsum : ({p, q} : Finset ℕ).sum (fun r => (({p, q} : Finset ℕ).erase r).prod (fun s => s)) =
      q + p := by
    rw [Finset.sum_pair hne, herase_p, herase_q]
    simp
  rw [hprod] at hM
  rw [hsum, hM] at hS
  have hp_eq : p = (p - 1) + 1 := by omega
  have hq_eq : q = (q - 1) + 1 := by omega
  have hmul : (p - 1) * (q - 1) = 2 := by nlinarith
  have hp_le : p ≤ 3 := by nlinarith
  have hq_le : q ≤ 3 := by nlinarith
  have hcases : (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hM, rfl⟩
  · exact ⟨by omega, Finset.pair_comm 3 2⟩

lemma c1_ppn_card_ge_four_of_two_not_mem {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (h2 : 2 ∉ P) : 4 ≤ P.card := by
  have heven : Even P.card := c1_ppn_card_even_of_two_not_mem h h2
  have hpos : 0 < P.card := Finset.card_pos.mpr (c1_ppn_nonempty h)
  have hne2 : P.card ≠ 2 := by
    intro hc
    have hP := (c1_ppn_card_two_unique h hc).2
    apply h2
    rw [hP]
    simp
  rw [Nat.even_iff] at heven
  omega

lemma c1_ppn_three_ordered {p q r : ℕ}
    (hp : 2 ≤ p) (hpq : p < q) (hqr : q < r)
    (hEq : 1 + q * r + p * r + p * q = p * q * r) :
    p = 2 ∧ q = 3 ∧ r = 7 := by
  have hp2 : p = 2 := by
    by_contra hne
    have hp3 : 3 ≤ p := by omega
    have hq4 : 4 ≤ q := by omega
    have hr5 : 5 ≤ r := by omega
    have h1 : 3 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right (q * r) hp3
    have h2 : 4 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right (p * r) hq4
    have h3 : 5 * (p * q) ≤ r * (p * q) := Nat.mul_le_mul_right (p * q) hr5
    have h4 : 60 ≤ p * q * r := by nlinarith
    have h5 : p * (q * r) = p * q * r := (mul_assoc p q r).symm
    have h6 : q * (p * r) = p * q * r := by ring
    have h7 : r * (p * q) = p * q * r := by ring
    linarith
  subst hp2
  have hq3 : 3 ≤ q := by omega
  have hr4 : 4 ≤ r := by omega
  have hq_eq : q = (q - 2) + 2 := by omega
  have hr_eq : r = (r - 2) + 2 := by omega
  have hmul : (q - 2) * (r - 2) = 5 := by nlinarith
  have hq_eq3 : q = 3 := by
    by_contra hqne
    have hq4 : 4 ≤ q := by omega
    have hr5 : 5 ≤ r := by omega
    nlinarith
  subst hq_eq3
  omega

lemma c1_ppn_three_symm {a b c : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hEq : 1 + b * c + a * c + a * b = a * b * c) :
    ({a, b, c} : Finset ℕ) = {2, 3, 7} := by
  have hord :
      (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨
      (b < c ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by omega
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := c1_ppn_three_ordered ha h1 h2 hEq
    decide
  · obtain ⟨rfl, rfl, rfl⟩ :=
      c1_ppn_three_ordered ha h1 h2 (by convert hEq using 1 <;> ring)
    decide
  · obtain ⟨rfl, rfl, rfl⟩ :=
      c1_ppn_three_ordered hb h1 h2 (by convert hEq using 1 <;> ring)
    decide
  · obtain ⟨rfl, rfl, rfl⟩ :=
      c1_ppn_three_ordered hb h1 h2 (by convert hEq using 1 <;> ring)
    decide
  · obtain ⟨rfl, rfl, rfl⟩ :=
      c1_ppn_three_ordered hc h1 h2 (by convert hEq using 1 <;> ring)
    decide
  · obtain ⟨rfl, rfl, rfl⟩ :=
      c1_ppn_three_ordered hc h1 h2 (by convert hEq using 1 <;> ring)
    decide

lemma c1_ppn_card_three_unique {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hcard : P.card = 3) :
    m = 42 ∧ P = {2, 3, 7} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have ha2 : 2 ≤ a := (h.2.1 a (by simp)).two_le
  have hb2 : 2 ≤ b := (h.2.1 b (by simp)).two_le
  have hc2 : 2 ≤ c := (h.2.1 c (by simp)).two_le
  have hM := c1_ppn_eq_prod h
  have hS := c1_ppn_sum_prod_erase_eq h
  have hnot_a : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
  have hnot_b : b ∉ ({c} : Finset ℕ) := by simp [hbc]
  have hprod : ({a, b, c} : Finset ℕ).prod (fun r => r) = a * b * c := by
    rw [Finset.prod_insert hnot_a, Finset.prod_insert hnot_b, Finset.prod_singleton]
    ring
  have hea : ({a, b, c} : Finset ℕ).erase a = {b, c} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxa, rfl | rfl | rfl⟩
      · exact absurd rfl hxa
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hac.symm, Or.inr (Or.inr rfl)⟩
  have heb : ({a, b, c} : Finset ℕ).erase b = {a, c} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxb, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hxb
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hab, Or.inl rfl⟩
      · exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩
  have hec : ({a, b, c} : Finset ℕ).erase c = {a, b} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxc, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hxc
    · rintro (rfl | rfl)
      · exact ⟨hac, Or.inl rfl⟩
      · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
  have hsum : ({a, b, c} : Finset ℕ).sum
      (fun r => (({a, b, c} : Finset ℕ).erase r).prod (fun s => s)) =
      b * c + a * c + a * b := by
    rw [Finset.sum_insert hnot_a, Finset.sum_insert hnot_b, Finset.sum_singleton,
        hea, heb, hec, Finset.prod_pair hbc, Finset.prod_pair hac, Finset.prod_pair hab]
    ring
  rw [hprod] at hM
  rw [hsum, hM] at hS
  have hEq : 1 + b * c + a * c + a * b = a * b * c := by omega
  have hP := c1_ppn_three_symm ha2 hb2 hc2 hab hac hbc hEq
  refine ⟨?_, hP⟩
  have hM' := c1_ppn_eq_prod h
  rw [hP] at hM'
  simpa using hM'

lemma c1_ppn_four_ordered {a b c d : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hEq : 1 + b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d) :
    a = 2 ∧ b = 3 ∧ c = 7 ∧ d = 43 := by
  have ha2 : a = 2 := by
    by_contra hne
    have ha3 : 3 ≤ a := by have := ha.two_le; omega
    have hb5 : 5 ≤ b := by
      have h4 : b ≠ 4 := fun h => by subst h; exact absurd hb (by norm_num)
      omega
    have hc7 : 7 ≤ c := by
      have h6 : c ≠ 6 := fun h => by subst h; exact absurd hc (by norm_num)
      omega
    have hd11 : 11 ≤ d := by
      have h8 : d ≠ 8 := fun h => by subst h; exact absurd hd (by norm_num)
      have h9 : d ≠ 9 := fun h => by subst h; exact absurd hd (by norm_num)
      have h10 : d ≠ 10 := fun h => by subst h; exact absurd hd (by norm_num)
      omega
    have h1 : 3 * (b * c * d) ≤ a * b * c * d := by
      have hrew : a * b * c * d = a * (b * c * d) := by ring
      rw [hrew]; exact Nat.mul_le_mul_right (b * c * d) ha3
    have h2 : 5 * (a * c * d) ≤ a * b * c * d := by
      have hrew : a * b * c * d = b * (a * c * d) := by ring
      rw [hrew]; exact Nat.mul_le_mul_right (a * c * d) hb5
    have h3 : 7 * (a * b * d) ≤ a * b * c * d := by
      have hrew : a * b * c * d = c * (a * b * d) := by ring
      rw [hrew]; exact Nat.mul_le_mul_right (a * b * d) hc7
    have h4 : 11 * (a * b * c) ≤ a * b * c * d := by
      have hrew : a * b * c * d = d * (a * b * c) := by ring
      rw [hrew]; exact Nat.mul_le_mul_right (a * b * c) hd11
    have h5 : 1155 ≤ a * b * c * d := by
      have hab15 : 15 ≤ a * b := by nlinarith
      have hcd77 : 77 ≤ c * d := by nlinarith
      have hrew : a * b * c * d = (a * b) * (c * d) := by ring
      rw [hrew]; nlinarith
    linarith
  subst ha2
  have hb3 : b = 3 := by
    by_contra hne
    have hb5 : 5 ≤ b := by
      have h4 : b ≠ 4 := fun h => by subst h; exact absurd hb (by norm_num)
      omega
    have hc7 : 7 ≤ c := by
      have h6 : c ≠ 6 := fun h => by subst h; exact absurd hc (by norm_num)
      omega
    have hd11 : 11 ≤ d := by
      have h8 : d ≠ 8 := fun h => by subst h; exact absurd hd (by norm_num)
      have h9 : d ≠ 9 := fun h => by subst h; exact absurd hd (by norm_num)
      have h10 : d ≠ 10 := fun h => by subst h; exact absurd hd (by norm_num)
      omega
    have hEq' : 1 + 2 * (c * d) + 2 * (b * d) + 2 * (b * c) = b * c * d := by
      have hrew1 : 2 * c * d = 2 * (c * d) := mul_assoc 2 c d
      have hrew2 : 2 * b * d = 2 * (b * d) := mul_assoc 2 b d
      have hrew3 : 2 * b * c = 2 * (b * c) := mul_assoc 2 b c
      have hrew4 : 2 * b * c * d = 2 * (b * c * d) := by ring
      linarith
    have h1 : 5 * (c * d) ≤ b * c * d := by
      have hrew : b * c * d = b * (c * d) := mul_assoc b c d
      rw [hrew]; exact Nat.mul_le_mul_right (c * d) hb5
    have h2 : 7 * (b * d) ≤ b * c * d := by
      have hrew : b * c * d = c * (b * d) := by ring
      rw [hrew]; exact Nat.mul_le_mul_right (b * d) hc7
    have h3 : 11 * (b * c) ≤ b * c * d := by
      have hrew : b * c * d = d * (b * c) := by ring
      rw [hrew]; exact Nat.mul_le_mul_right (b * c) hd11
    have h4 : 385 ≤ b * c * d := by
      have hbc35 : 35 ≤ b * c := by nlinarith
      nlinarith
    linarith
  subst hb3
  have hcd_eq : c * d = 6 * c + 6 * d + 1 := by
    have h1 : 3 * c * d = 3 * (c * d) := mul_assoc 3 c d
    have h2 : 2 * c * d = 2 * (c * d) := mul_assoc 2 c d
    have h3 : 2 * 3 * c * d = 6 * (c * d) := by ring
    linarith
  have hc7 : 7 ≤ c := by
    have h4 : c ≠ 4 := fun h => by subst h; exact absurd hc (by norm_num)
    have h5 : c ≠ 5 := fun h => by subst h; omega
    have h6 : c ≠ 6 := fun h => by subst h; exact absurd hc (by norm_num)
    omega
  have hc_eq : c = (c - 6) + 6 := by omega
  have hd_eq : d = (d - 6) + 6 := by omega
  have hmul : (c - 6) * (d - 6) = 37 := by nlinarith
  have hc_le : c - 6 ≤ 6 := by
    by_contra hgt
    have h1 : 7 ≤ c - 6 := by omega
    have h2 : 7 ≤ d - 6 := by omega
    nlinarith
  have hc_eq7 : c = 7 := by
    have hcases :
        c - 6 = 1 ∨ c - 6 = 2 ∨ c - 6 = 3 ∨ c - 6 = 4 ∨ c - 6 = 5 ∨ c - 6 = 6 := by
      omega
    rcases hcases with h | h | h | h | h | h <;> (rw [h] at hmul; omega)
  subst hc_eq7
  exact ⟨rfl, rfl, rfl, by omega⟩

lemma c1_ppn_card_four_unique {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hcard : P.card = 4) :
    m = 1806 ∧ P = {2, 3, 7, 43} := by
  have hne0 : P.Nonempty := Finset.card_pos.mp (by omega)
  let a := P.min' hne0
  have haP : a ∈ P := Finset.min'_mem P hne0
  let P1 := P.erase a
  have hcard1 : P1.card = 3 := by
    dsimp only [P1]
    rw [Finset.card_erase_of_mem haP, hcard]
  have hne1 : P1.Nonempty := Finset.card_pos.mp (by omega)
  let b := P1.min' hne1
  have hbP1 : b ∈ P1 := Finset.min'_mem P1 hne1
  have hbP : b ∈ P := (Finset.mem_erase.mp hbP1).2
  have hab : a < b :=
    lt_of_le_of_ne (Finset.min'_le P b hbP) (Ne.symm (Finset.mem_erase.mp hbP1).1)
  let P2 := P1.erase b
  have hcard2 : P2.card = 2 := by
    dsimp only [P2]
    rw [Finset.card_erase_of_mem hbP1, hcard1]
  have hne2 : P2.Nonempty := Finset.card_pos.mp (by omega)
  let c := P2.min' hne2
  have hcP2 : c ∈ P2 := Finset.min'_mem P2 hne2
  have hcP1 : c ∈ P1 := (Finset.mem_erase.mp hcP2).2
  have hcP : c ∈ P := (Finset.mem_erase.mp hcP1).2
  have hbc : b < c :=
    lt_of_le_of_ne (Finset.min'_le P1 c hcP1) (Ne.symm (Finset.mem_erase.mp hcP2).1)
  let P3 := P2.erase c
  have hcard3 : P3.card = 1 := by
    dsimp only [P3]
    rw [Finset.card_erase_of_mem hcP2, hcard2]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard3
  have hdP3 : d ∈ P3 := by rw [hd_eq]; simp
  have hdP2 : d ∈ P2 := (Finset.mem_erase.mp hdP3).2
  have hdP1 : d ∈ P1 := (Finset.mem_erase.mp hdP2).2
  have hdP : d ∈ P := (Finset.mem_erase.mp hdP1).2
  have hcd : c < d :=
    lt_of_le_of_ne (Finset.min'_le P2 d hdP2) (Ne.symm (Finset.mem_erase.mp hdP3).1)
  have hP_eq : P = {a, b, c, d} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · have hx1 : x ∈ P1 := Finset.mem_erase.mpr ⟨hxa, hx⟩
        by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · have hx2 : x ∈ P2 := Finset.mem_erase.mpr ⟨hxb, hx1⟩
          by_cases hxc : x = c
          · exact Or.inr (Or.inr (Or.inl hxc))
          · have hx3 : x ∈ P3 := Finset.mem_erase.mpr ⟨hxc, hx2⟩
            rw [hd_eq, Finset.mem_singleton] at hx3
            exact Or.inr (Or.inr (Or.inr hx3))
    · rintro (rfl | rfl | rfl | rfl)
      · exact haP
      · exact hbP
      · exact hcP
      · exact hdP
  have hne_ab : a ≠ b := ne_of_lt hab
  have hne_ac : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have hne_ad : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
  have hne_bc : b ≠ c := ne_of_lt hbc
  have hne_bd : b ≠ d := ne_of_lt (lt_trans hbc hcd)
  have hne_cd : c ≠ d := ne_of_lt hcd
  have hnot_a : a ∉ ({b, c, d} : Finset ℕ) := by simp [hne_ab, hne_ac, hne_ad]
  have hnot_b : b ∉ ({c, d} : Finset ℕ) := by simp [hne_bc, hne_bd]
  have hnot_c : c ∉ ({d} : Finset ℕ) := by simp [hne_cd]
  have hprod : ({a, b, c, d} : Finset ℕ).prod (fun r => r) = a * b * c * d := by
    rw [Finset.prod_insert hnot_a, Finset.prod_insert hnot_b,
        Finset.prod_insert hnot_c, Finset.prod_singleton]
    ring
  have hea : ({a, b, c, d} : Finset ℕ).erase a = {b, c, d} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxa, rfl | rfl | rfl | rfl⟩
      · exact absurd rfl hxa
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hne_ab.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hne_ac.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hne_ad.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have heb : ({a, b, c, d} : Finset ℕ).erase b = {a, c, d} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxb, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hxb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hne_ab, Or.inl rfl⟩
      · exact ⟨hne_bc.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hne_bd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have hec : ({a, b, c, d} : Finset ℕ).erase c = {a, b, d} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxc, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hxc
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hne_ac, Or.inl rfl⟩
      · exact ⟨hne_bc, Or.inr (Or.inl rfl)⟩
      · exact ⟨hne_cd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have hed : ({a, b, c, d} : Finset ℕ).erase d = {a, b, c} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxd, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hxd
    · rintro (rfl | rfl | rfl)
      · exact ⟨hne_ad, Or.inl rfl⟩
      · exact ⟨hne_bd, Or.inr (Or.inl rfl)⟩
      · exact ⟨hne_cd, Or.inr (Or.inr (Or.inl rfl))⟩
  have hsum : ({a, b, c, d} : Finset ℕ).sum
      (fun r => (({a, b, c, d} : Finset ℕ).erase r).prod (fun s => s)) =
      b * c * d + a * c * d + a * b * d + a * b * c := by
    rw [Finset.sum_insert hnot_a, Finset.sum_insert hnot_b,
        Finset.sum_insert hnot_c, Finset.sum_singleton,
        hea, heb, hec, hed,
        Finset.prod_insert hnot_b, Finset.prod_pair hne_cd,
        Finset.prod_insert (by simp [hne_ac, hne_ad]), Finset.prod_pair hne_cd,
        Finset.prod_insert (by simp [hne_ab, hne_ad]), Finset.prod_pair hne_bd,
        Finset.prod_insert (by simp [hne_ab, hne_ac]), Finset.prod_pair hne_bc]
    ring
  have hM := c1_ppn_eq_prod h
  have hS := c1_ppn_sum_prod_erase_eq h
  rw [hP_eq, hprod] at hM
  rw [hP_eq, hsum, hM] at hS
  have hEq : 1 + b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
    omega
  obtain ⟨ha_val, hb_val, hc_val, hd_val⟩ :=
    c1_ppn_four_ordered (h.2.1 a haP) (h.2.1 b hbP) (h.2.1 c hcP) (h.2.1 d hdP)
      hab hbc hcd hEq
  rw [ha_val, hb_val, hc_val, hd_val] at hM hP_eq
  exact ⟨by omega, hP_eq⟩

lemma c1_ppn_card_ge_two_of_gt_two {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hm : 2 < m) : 2 ≤ P.card := by
  have hne : 0 < P.card := Finset.card_pos.mpr (c1_ppn_nonempty h)
  by_contra hlt
  have h1 : P.card = 1 := by omega
  have hm2 := (c1_ppn_card_one_unique h h1).1
  omega

lemma c1_ppn_card_ge_three_of_gt_six {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hm : 6 < m) : 3 ≤ P.card := by
  have h2 : 2 ≤ P.card := c1_ppn_card_ge_two_of_gt_two h (by omega)
  by_contra hlt
  have hc : P.card = 2 := by omega
  have hm6 := (c1_ppn_card_two_unique h hc).1
  omega

lemma c1_ppn_card_ge_four_of_gt_42 {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hm : 42 < m) : 4 ≤ P.card := by
  have h3 : 3 ≤ P.card := c1_ppn_card_ge_three_of_gt_six h (by omega)
  by_contra hlt
  have hc : P.card = 3 := by omega
  have hm42 := (c1_ppn_card_three_unique h hc).1
  omega

lemma c1_ppn_card_ge_five_of_gt_1806 {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hm : 1806 < m) : 5 ≤ P.card := by
  have h4 : 4 ≤ P.card := c1_ppn_card_ge_four_of_gt_42 h (by omega)
  by_contra hlt
  have hc : P.card = 4 := by omega
  have hm1806 := (c1_ppn_card_four_unique h hc).1
  omega

lemma c1_ppn_card_ge_six_of_two_not_mem {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (h2 : 2 ∉ P) : 6 ≤ P.card := by
  have h4 : 4 ≤ P.card := c1_ppn_card_ge_four_of_two_not_mem h h2
  have heven : Even P.card := c1_ppn_card_even_of_two_not_mem h h2
  have hne4 : P.card ≠ 4 := by
    intro hc
    have hP := (c1_ppn_card_four_unique h hc).2
    apply h2
    rw [hP]
    simp
  rw [Nat.even_iff] at heven
  omega

lemma c1_ppn_odd_card_ge_six {m : ℕ} {P : Finset ℕ}
    (h : c1_IsPPNSol m P) (hodd : m % 2 = 1) : 6 ≤ P.card := by
  have h2 : 2 ∉ P := by
    intro hmem
    have h2dvd : 2 ∣ m := c1_ppn_prime_dvd_m h hmem
    omega
  exact c1_ppn_card_ge_six_of_two_not_mem h h2

lemma c1_ppn_infinite_of_unbounded
    (h : ∀ N : ℕ, ∃ m P, N < m ∧ c1_IsPPNSol m P) :
    Set.Infinite {m : ℕ | ∃ P : Finset ℕ, c1_IsPPNSol m P} := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  obtain ⟨m, P, hNm, hsol⟩ := h N
  exact ⟨m, ⟨P, hsol⟩, hNm⟩

lemma c1_ppn_infinite_of_unbounded_card
    (h : ∀ N : ℕ, ∃ m P, N < P.card ∧ c1_IsPPNSol m P) :
    Set.Infinite {m : ℕ | ∃ P : Finset ℕ, c1_IsPPNSol m P} := by
  refine c1_ppn_infinite_of_unbounded (fun N => ?_)
  obtain ⟨m, P, hNP, hsol⟩ := h N
  have hpow : 2 ^ P.card ≤ m := c1_ppn_two_pow_card_le hsol
  have hlt : P.card < 2 ^ P.card := Nat.lt_two_pow_self
  exact ⟨m, P, by omega, hsol⟩

lemma c1_ppn_infinite_of_step
    (hstep : ∀ m P, c1_IsPPNSol m P → ∃ m' P', m < m' ∧ c1_IsPPNSol m' P') :
    Set.Infinite {m : ℕ | ∃ P : Finset ℕ, c1_IsPPNSol m P} := by
  refine c1_ppn_infinite_of_unbounded (fun N => ?_)
  induction N with
  | zero => exact ⟨2, {2}, by omega, c1_ppn_concrete_2⟩
  | succ n ih =>
    obtain ⟨m, P, hnm, hsol⟩ := ih
    obtain ⟨m', P', hmm', hsol'⟩ := hstep m P hsol
    exact ⟨m', P', by omega, hsol'⟩

def c2_port_N (S : Finset ℕ) : ℕ := S.prod (fun p => p)

def c2_port_s (S : Finset ℕ) : ℕ := S.sum (fun p => (S.erase p).prod (fun q => q))

def c2_port_a (S : Finset ℕ) : ℕ := c2_port_N S - c2_port_s S

def c2_ValidPort (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧ c2_port_s S < c2_port_N S

lemma c2_port_s_add_a {S : Finset ℕ} (h : c2_ValidPort S) :
    c2_port_s S + c2_port_a S = c2_port_N S := by
  unfold c2_port_a
  have hle : c2_port_s S ≤ c2_port_N S := le_of_lt h.2
  omega

lemma c2_port_a_pos {S : Finset ℕ} (h : c2_ValidPort S) : 0 < c2_port_a S := by
  unfold c2_port_a
  have hlt : c2_port_s S < c2_port_N S := h.2
  omega

lemma c2_port_N_pos {S : Finset ℕ} (h : c2_ValidPort S) : 0 < c2_port_N S := by
  have hlt : c2_port_s S < c2_port_N S := h.2
  omega

lemma c2_port_coprime {S : Finset ℕ} (h : c2_ValidPort S) :
    Nat.Coprime (c2_port_a S) (c2_port_N S) := by
  unfold c2_port_N
  refine Nat.Coprime.prod_right fun p hp => ?_
  refine ((h.1 p hp).coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
  have hN : p ∣ c2_port_N S := Finset.dvd_prod_of_mem (fun q => q) hp
  have hs : p ∣ c2_port_s S := by
    have hsum := c2_port_s_add_a h
    rw [← hsum] at hN
    exact (Nat.dvd_add_left hdvd).mp hN
  have hsplit : (S.erase p).prod (fun q => q) +
      (S.erase p).sum (fun r => (S.erase r).prod (fun q => q)) = c2_port_s S :=
    Finset.add_sum_erase S (fun r => (S.erase r).prod (fun q => q)) hp
  have hrest : p ∣ (S.erase p).sum (fun r => (S.erase r).prod (fun q => q)) := by
    refine Finset.dvd_sum fun r hr => ?_
    have hrne : p ≠ r := (Finset.mem_erase.mp hr).1.symm
    exact Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_erase.mpr ⟨hrne, hp⟩)
  have hprod : p ∣ (S.erase p).prod (fun q => q) := by
    rw [← hsplit] at hs
    exact (Nat.dvd_add_left hrest).mp hs
  obtain ⟨q, hq_mem, hpq⟩ := ((h.1 p hp).prime.dvd_finset_prod_iff (fun q => q)).mp hprod
  have hq_ne : q ≠ p := (Finset.mem_erase.mp hq_mem).1
  have hq_prime : Nat.Prime q := h.1 q (Finset.mem_erase.mp hq_mem).2
  exact hq_ne (((Nat.prime_dvd_prime_iff_eq (h.1 p hp) hq_prime).mp hpq).symm)

lemma c2_port_N_insert {S : Finset ℕ} {q : ℕ} (hq : q ∉ S) :
    c2_port_N (insert q S) = c2_port_N S * q := by
  unfold c2_port_N
  rw [Finset.prod_insert hq, mul_comm]

lemma c2_port_s_insert {S : Finset ℕ} {q : ℕ} (hq : q ∉ S) :
    c2_port_s (insert q S) = c2_port_N S + q * c2_port_s S := by
  unfold c2_port_s c2_port_N
  rw [Finset.sum_insert hq, Finset.erase_insert hq]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpq : q ≠ p := fun heq => hq (heq ▸ hp)
  have hmem : q ∉ S.erase p := fun h => hq (Finset.mem_of_mem_erase h)
  rw [Finset.erase_insert_of_ne hpq, Finset.prod_insert hmem]

lemma c2_port_step {S : Finset ℕ} {q : ℕ} (h : c2_ValidPort S) (hq : Nat.Prime q)
    (hq_not : q ∉ S) (hlt : c2_port_N S < c2_port_a S * q) :
    c2_ValidPort (insert q S) ∧
    c2_port_N (insert q S) = c2_port_N S * q ∧
    c2_port_a (insert q S) = c2_port_a S * q - c2_port_N S := by
  have hN' : c2_port_N (insert q S) = c2_port_N S * q := c2_port_N_insert hq_not
  have hs' : c2_port_s (insert q S) = c2_port_N S + q * c2_port_s S := c2_port_s_insert hq_not
  have hsum : c2_port_s S + c2_port_a S = c2_port_N S := c2_port_s_add_a h
  have hNmul : c2_port_N S * q = q * c2_port_s S + c2_port_a S * q := by
    rw [← hsum]; ring
  have hs_lt : c2_port_s (insert q S) < c2_port_N (insert q S) := by
    rw [hs', hN', hNmul]; omega
  refine ⟨⟨fun p hp => ?_, hs_lt⟩, hN', ?_⟩
  · rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact hq
    · exact h.1 p hpS
  · show c2_port_N (insert q S) - c2_port_s (insert q S) = c2_port_a S * q - c2_port_N S
    rw [hN', hs', hNmul]
    omega

lemma c2_port_close_one {S : Finset ℕ} {q : ℕ} (h : c2_ValidPort S) (hq : Nat.Prime q)
    (heq : c2_port_a S * q = c2_port_N S + 1) :
    c1_IsPPNSol (c2_port_N S * q) (insert q S) := by
  have hq_not : q ∉ S := by
    intro hqS
    have hqN : q ∣ c2_port_N S := Finset.dvd_prod_of_mem (fun p => p) hqS
    have hq1 : q ∣ 1 := by
      have hdvd : q ∣ c2_port_N S + 1 := heq ▸ dvd_mul_left q (c2_port_a S)
      exact (Nat.dvd_add_right hqN).mp hdvd
    exact hq.not_dvd_one hq1
  have hN' : c2_port_N (insert q S) = c2_port_N S * q := c2_port_N_insert hq_not
  have hs' : c2_port_s (insert q S) = c2_port_N S + q * c2_port_s S := c2_port_s_insert hq_not
  have hsum : c2_port_s S + c2_port_a S = c2_port_N S := c2_port_s_add_a h
  have hEq : 1 + c2_port_s (insert q S) = c2_port_N (insert q S) := by
    rw [hs', hN']
    have h1 : c2_port_N S * q = q * c2_port_s S + c2_port_a S * q := by
      rw [← hsum]; ring
    omega
  rw [← hN']
  exact c1_ppn_of_sum_prod_erase (Finset.insert_nonempty q S)
    (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hpS; exact hq; exact h.1 p hpS)
    hEq

lemma c2_port_close_two {S : Finset ℕ} {d₁ d₂ : ℕ}
    (h : c2_ValidPort S) (hd : d₁ < d₂)
    (hmul : d₁ * d₂ = (c2_port_N S) ^ 2 + c2_port_a S)
    (hdvd : c2_port_a S ∣ c2_port_N S + d₁)
    (hq₁ : Nat.Prime ((c2_port_N S + d₁) / c2_port_a S))
    (hq₂ : Nat.Prime ((c2_port_N S + d₂) / c2_port_a S)) :
    c1_IsPPNSol
      (c2_port_N S * ((c2_port_N S + d₁) / c2_port_a S) * ((c2_port_N S + d₂) / c2_port_a S))
      (insert ((c2_port_N S + d₁) / c2_port_a S)
        (insert ((c2_port_N S + d₂) / c2_port_a S) S)) := by
  set N := c2_port_N S
  set a := c2_port_a S
  set q₁ := (N + d₁) / a
  set q₂ := (N + d₂) / a
  have ha_pos : 0 < a := c2_port_a_pos h
  have hcop : Nat.Coprime a N := c2_port_coprime h
  have haq₁ : a * q₁ = N + d₁ := Nat.mul_div_cancel' hdvd
  have hdvd₂ : a ∣ N + d₂ := by
    have hmul_id : (N + d₁) * d₂ = N * (N + d₂) + a := by
      have : (N + d₁) * d₂ = N * d₂ + d₁ * d₂ := by ring
      rw [this, hmul]; ring
    have ha_div_lhs : a ∣ (N + d₁) * d₂ := dvd_mul_of_dvd_left hdvd d₂
    rw [hmul_id] at ha_div_lhs
    have ha_div_Nmul : a ∣ N * (N + d₂) := (Nat.dvd_add_left (dvd_refl a)).mp ha_div_lhs
    exact hcop.dvd_of_dvd_mul_left ha_div_Nmul
  have haq₂ : a * q₂ = N + d₂ := Nat.mul_div_cancel' hdvd₂
  have hq₂_not : q₂ ∉ S := by
    intro hmem
    have hq₂N : q₂ ∣ N := Finset.dvd_prod_of_mem (fun p => p) hmem
    have hq₂d₂ : q₂ ∣ d₂ := by
      have : q₂ ∣ N + d₂ := haq₂ ▸ dvd_mul_left q₂ a
      exact (Nat.dvd_add_right hq₂N).mp this
    have hq₂a : q₂ ∣ a := by
      have h1 : q₂ ∣ N ^ 2 + a := hmul ▸ dvd_mul_of_dvd_right hq₂d₂ d₁
      have h2 : q₂ ∣ N ^ 2 := dvd_pow hq₂N (by norm_num)
      exact (Nat.dvd_add_right h2).mp h1
    exact hq₂.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq₂a hq₂N)
  have hkey : a * q₁ * q₂ = N * (q₁ + q₂) + 1 := by
    have h1 : a * (a * q₁ * q₂) = a * (N * (q₁ + q₂) + 1) := by
      calc
        a * (a * q₁ * q₂) = (a * q₁) * (a * q₂) := by ring
        _ = (N + d₁) * (N + d₂) := by rw [haq₁, haq₂]
        _ = N ^ 2 + N * (d₁ + d₂) + d₁ * d₂ := by ring
        _ = N ^ 2 + N * (d₁ + d₂) + (N ^ 2 + a) := by rw [hmul]
        _ = N * ((N + d₁) + (N + d₂)) + a := by ring
        _ = N * (a * q₁ + a * q₂) + a := by rw [← haq₁, ← haq₂]
        _ = a * (N * (q₁ + q₂) + 1) := by ring
    exact Nat.eq_of_mul_eq_mul_left ha_pos h1
  have hstep_lt : N < a * q₂ := by omega
  obtain ⟨hV2, hN2, ha2⟩ := c2_port_step h hq₂ hq₂_not hstep_lt
  have hclose_eq : c2_port_a (insert q₂ S) * q₁ = c2_port_N (insert q₂ S) + 1 := by
    rw [ha2, hN2]
    change (a * q₂ - N) * q₁ = N * q₂ + 1
    have hle : N ≤ a * q₂ := le_of_lt hstep_lt
    have hsub : (a * q₂ - N) * q₁ + N * q₁ = a * q₂ * q₁ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    have hkey' : a * q₂ * q₁ = N * q₁ + N * q₂ + 1 := by
      have : a * q₂ * q₁ = a * q₁ * q₂ := by ring
      rw [this, hkey]; ring
    omega
  have hres := c2_port_close_one hV2 hq₁ hclose_eq
  have hm_eq : c2_port_N (insert q₂ S) * q₁ = N * q₁ * q₂ := by
    rw [hN2]; ring
  rw [hm_eq] at hres
  exact hres

lemma c2_toy_port_close_two_66 : c1_IsPPNSol 47058 {2, 3, 11, 23, 31} := by
  have hV : c2_ValidPort ({2, 3, 11} : Finset ℕ) := by
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · decide
  have hq1_val : (c2_port_N ({2, 3, 11} : Finset ℕ) + 49) / c2_port_a ({2, 3, 11} : Finset ℕ) = 23 := by
    decide
  have hq2_val : (c2_port_N ({2, 3, 11} : Finset ℕ) + 89) / c2_port_a ({2, 3, 11} : Finset ℕ) = 31 := by
    decide
  have hq1 : Nat.Prime ((c2_port_N ({2, 3, 11} : Finset ℕ) + 49) / c2_port_a ({2, 3, 11} : Finset ℕ)) := by
    rw [hq1_val]; norm_num
  have hq2 : Nat.Prime ((c2_port_N ({2, 3, 11} : Finset ℕ) + 89) / c2_port_a ({2, 3, 11} : Finset ℕ)) := by
    rw [hq2_val]; norm_num
  have hres := c2_port_close_two (S := ({2, 3, 11} : Finset ℕ)) (d₁ := 49) (d₂ := 89)
    hV (by norm_num) (by decide) (by decide) hq1 hq2
  have hm : c2_port_N ({2, 3, 11} : Finset ℕ) *
      ((c2_port_N ({2, 3, 11} : Finset ℕ) + 49) / c2_port_a ({2, 3, 11} : Finset ℕ)) *
      ((c2_port_N ({2, 3, 11} : Finset ℕ) + 89) / c2_port_a ({2, 3, 11} : Finset ℕ)) = 47058 := by
    decide
  have hP : insert ((c2_port_N ({2, 3, 11} : Finset ℕ) + 49) / c2_port_a ({2, 3, 11} : Finset ℕ))
      (insert ((c2_port_N ({2, 3, 11} : Finset ℕ) + 89) / c2_port_a ({2, 3, 11} : Finset ℕ))
        ({2, 3, 11} : Finset ℕ)) = ({2, 3, 11, 23, 31} : Finset ℕ) := by
    decide
  rw [hm, hP] at hres
  exact hres

lemma c2_ppn_erase_one {m q : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) (hq : q ∈ P) :
    c2_ValidPort (P.erase q) ∧
    c2_port_a (P.erase q) * q = c2_port_N (P.erase q) + 1 ∧
    m = c2_port_N (P.erase q) * q := by
  set S := P.erase q
  have hq_not : q ∉ S := fun hm => (Finset.mem_erase.mp hm).1 rfl
  have hP_eq : insert q S = P := Finset.insert_erase hq
  have hm_eq : m = c2_port_N P := c1_ppn_eq_prod h
  have hsum_eq : 1 + c2_port_s P = m := c1_ppn_sum_prod_erase_eq h
  have hN_eq : c2_port_N P = c2_port_N S * q := by rw [← hP_eq, c2_port_N_insert hq_not]
  have hs_eq : c2_port_s P = c2_port_N S + q * c2_port_s S := by
    rw [← hP_eq, c2_port_s_insert hq_not]
  have hq_prime : Nat.Prime q := h.2.1 q hq
  have hq_pos : 0 < q := hq_prime.pos
  have hmain : 1 + c2_port_N S + q * c2_port_s S = c2_port_N S * q := by
    rw [← hm_eq] at hN_eq
    omega
  have hs_lt : c2_port_s S < c2_port_N S := by nlinarith
  have hV : c2_ValidPort S := ⟨fun p hp => h.2.1 p (Finset.mem_of_mem_erase hp), hs_lt⟩
  have hadd : c2_port_s S + c2_port_a S = c2_port_N S := c2_port_s_add_a hV
  have hmul : c2_port_N S * q = q * c2_port_s S + c2_port_a S * q := by
    rw [← hadd]; ring
  refine ⟨hV, ?_, ?_⟩
  · omega
  · rw [hm_eq, hN_eq]

lemma c2_ppn_erase_two {m q₁ q₂ : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P)
    (hq₁ : q₁ ∈ P) (hq₂ : q₂ ∈ P) (hlt : q₁ < q₂) :
    let S := (P.erase q₁).erase q₂
    let d₁ := c2_port_a S * q₁ - c2_port_N S
    let d₂ := c2_port_a S * q₂ - c2_port_N S
    c2_ValidPort S ∧ d₁ < d₂ ∧
    d₁ * d₂ = (c2_port_N S) ^ 2 + c2_port_a S ∧
    c2_port_a S ∣ c2_port_N S + d₁ ∧
    (c2_port_N S + d₁) / c2_port_a S = q₁ ∧
    (c2_port_N S + d₂) / c2_port_a S = q₂ ∧
    m = c2_port_N S * q₁ * q₂ := by
  intro S d₁ d₂
  set S₁ := P.erase q₁
  obtain ⟨hV₁, ha₁, hm₁⟩ := c2_ppn_erase_one h hq₁
  have hq₂_S₁ : q₂ ∈ S₁ := Finset.mem_erase.mpr ⟨ne_of_gt hlt, hq₂⟩
  have hq₂_not : q₂ ∉ S := fun hm => (Finset.mem_erase.mp hm).1 rfl
  have hS₁_eq : insert q₂ S = S₁ := Finset.insert_erase hq₂_S₁
  have hN₁ : c2_port_N S₁ = c2_port_N S * q₂ := by rw [← hS₁_eq, c2_port_N_insert hq₂_not]
  have hs₁ : c2_port_s S₁ = c2_port_N S + q₂ * c2_port_s S := by
    rw [← hS₁_eq, c2_port_s_insert hq₂_not]
  have hq₁_pos : 0 < q₁ := (h.2.1 q₁ hq₁).pos
  have hq₂_pos : 0 < q₂ := (h.2.1 q₂ hq₂).pos
  have hs_lt : c2_port_s S < c2_port_N S := by
    have hlt₁ : c2_port_s S₁ < c2_port_N S₁ := hV₁.2
    rw [hs₁, hN₁] at hlt₁
    nlinarith
  have hV : c2_ValidPort S := ⟨fun p hp => hV₁.1 p (Finset.mem_of_mem_erase hp), hs_lt⟩
  have ha_pos : 0 < c2_port_a S := c2_port_a_pos hV
  have hadd : c2_port_s S + c2_port_a S = c2_port_N S := c2_port_s_add_a hV
  have hadd₁ : c2_port_s S₁ + c2_port_a S₁ = c2_port_N S₁ := c2_port_s_add_a hV₁
  have ha_rel : c2_port_a S₁ + c2_port_N S = c2_port_a S * q₂ := by
    have hNmul : c2_port_N S * q₂ = q₂ * c2_port_s S + c2_port_a S * q₂ := by
      rw [← hadd]; ring
    omega
  have hkey : c2_port_a S * q₁ * q₂ = c2_port_N S * (q₁ + q₂) + 1 := by
    have h1 : (c2_port_a S₁ + c2_port_N S) * q₁ = c2_port_a S * q₂ * q₁ := by rw [ha_rel]
    have h2 : c2_port_a S₁ * q₁ = c2_port_N S * q₂ + 1 := by rw [ha₁, hN₁]
    nlinarith
  have hlt1 : c2_port_N S < c2_port_a S * q₁ := by nlinarith
  have hlt2 : c2_port_N S < c2_port_a S * q₂ := by nlinarith
  have hd₁_eq : c2_port_N S + d₁ = c2_port_a S * q₁ := by
    change c2_port_N S + (c2_port_a S * q₁ - c2_port_N S) = c2_port_a S * q₁
    omega
  have hd₂_eq : c2_port_N S + d₂ = c2_port_a S * q₂ := by
    change c2_port_N S + (c2_port_a S * q₂ - c2_port_N S) = c2_port_a S * q₂
    omega
  have hd_lt : d₁ < d₂ := by nlinarith
  have hmul : d₁ * d₂ = (c2_port_N S) ^ 2 + c2_port_a S := by
    have h1 : (c2_port_N S + d₁) * (c2_port_N S + d₂) =
        c2_port_N S ^ 2 + c2_port_N S * (d₁ + d₂) + d₁ * d₂ := by ring
    have h2 : (c2_port_N S + d₁) * (c2_port_N S + d₂) =
        c2_port_a S * (c2_port_a S * q₁ * q₂) := by rw [hd₁_eq, hd₂_eq]; ring
    have h3 : c2_port_a S * (c2_port_a S * q₁ * q₂) =
        c2_port_N S * (c2_port_a S * q₁ + c2_port_a S * q₂) + c2_port_a S := by
      rw [hkey]; ring
    have h4 : c2_port_N S * (c2_port_a S * q₁ + c2_port_a S * q₂) + c2_port_a S =
        c2_port_N S ^ 2 + c2_port_N S * (d₁ + d₂) + ((c2_port_N S) ^ 2 + c2_port_a S) := by
      rw [← hd₁_eq, ← hd₂_eq]; ring
    omega
  refine ⟨hV, hd_lt, hmul, ⟨q₁, hd₁_eq⟩, ?_, ?_, ?_⟩
  · rw [hd₁_eq, Nat.mul_div_cancel_left q₁ ha_pos]
  · rw [hd₂_eq, Nat.mul_div_cancel_left q₂ ha_pos]
  · rw [hm₁, hN₁]; ring

lemma c2_port_N_union {S T : Finset ℕ} (hdisj : Disjoint S T) :
    c2_port_N (S ∪ T) = c2_port_N S * c2_port_N T := by
  unfold c2_port_N
  exact Finset.prod_union hdisj

lemma c2_port_s_union {S T : Finset ℕ} (hdisj : Disjoint S T) :
    c2_port_s (S ∪ T) = c2_port_s S * c2_port_N T + c2_port_N S * c2_port_s T := by
  unfold c2_port_s c2_port_N
  rw [Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpT : p ∉ T := Finset.disjoint_left.mp hdisj hp
    have herase : (S ∪ T).erase p = S.erase p ∪ T := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hxne, hxS | hxT⟩
        · exact Or.inl ⟨hxne, hxS⟩
        · exact Or.inr hxT
      · rintro (⟨hxne, hxS⟩ | hxT)
        · exact ⟨hxne, Or.inl hxS⟩
        · exact ⟨fun h => hpT (h ▸ hxT), Or.inr hxT⟩
    rw [herase, Finset.prod_union (Disjoint.mono_left (Finset.erase_subset p S) hdisj)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpS : p ∉ S := Finset.disjoint_right.mp hdisj hp
    have herase : (S ∪ T).erase p = S ∪ T.erase p := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hxne, hxS | hxT⟩
        · exact Or.inl hxS
        · exact Or.inr ⟨hxne, hxT⟩
      · rintro (hxS | ⟨hxne, hxT⟩)
        · exact ⟨fun h => hpS (h ▸ hxS), Or.inl hxS⟩
        · exact ⟨hxne, Or.inr hxT⟩
    rw [herase, Finset.prod_union (Disjoint.mono_right (Finset.erase_subset p T) hdisj)]

lemma c2_port_union {S T : Finset ℕ} (h : c2_ValidPort S) (hTp : ∀ p ∈ T, Nat.Prime p)
    (hdisj : Disjoint S T) (hlt : c2_port_N S * c2_port_s T < c2_port_a S * c2_port_N T) :
    c2_ValidPort (S ∪ T) ∧
    c2_port_N (S ∪ T) = c2_port_N S * c2_port_N T ∧
    c2_port_a (S ∪ T) = c2_port_a S * c2_port_N T - c2_port_N S * c2_port_s T := by
  have hN' : c2_port_N (S ∪ T) = c2_port_N S * c2_port_N T := c2_port_N_union hdisj
  have hs' : c2_port_s (S ∪ T) = c2_port_s S * c2_port_N T + c2_port_N S * c2_port_s T :=
    c2_port_s_union hdisj
  have hsum : c2_port_s S + c2_port_a S = c2_port_N S := c2_port_s_add_a h
  have hNmul : c2_port_N S * c2_port_N T =
      c2_port_s S * c2_port_N T + c2_port_a S * c2_port_N T := by
    rw [← hsum]; ring
  have hs_lt : c2_port_s (S ∪ T) < c2_port_N (S ∪ T) := by
    rw [hs', hN', hNmul]; omega
  refine ⟨⟨fun p hp => ?_, hs_lt⟩, hN', ?_⟩
  · rcases Finset.mem_union.mp hp with hpS | hpT
    · exact h.1 p hpS
    · exact hTp p hpT
  · show c2_port_N (S ∪ T) - c2_port_s (S ∪ T) =
        c2_port_a S * c2_port_N T - c2_port_N S * c2_port_s T
    rw [hN', hs', hNmul]
    omega

lemma c2_port_close_finset {S T : Finset ℕ} (h : c2_ValidPort S) (hTne : T.Nonempty)
    (hTp : ∀ p ∈ T, Nat.Prime p)
    (heq : c2_port_a S * c2_port_N T = c2_port_N S * c2_port_s T + 1) :
    c1_IsPPNSol (c2_port_N S * c2_port_N T) (S ∪ T) := by
  have hdisj : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun p hpS hpT => ?_
    have hpN : p ∣ c2_port_N S := Finset.dvd_prod_of_mem (fun q => q) hpS
    have hpT' : p ∣ c2_port_N T := Finset.dvd_prod_of_mem (fun q => q) hpT
    have h1 : p ∣ c2_port_N S * c2_port_s T + 1 :=
      heq ▸ dvd_mul_of_dvd_right hpT' (c2_port_a S)
    have h2 : p ∣ c2_port_N S * c2_port_s T := dvd_mul_of_dvd_left hpN (c2_port_s T)
    exact (hTp p hpT).not_dvd_one ((Nat.dvd_add_right h2).mp h1)
  have hN' : c2_port_N (S ∪ T) = c2_port_N S * c2_port_N T := c2_port_N_union hdisj
  have hs' : c2_port_s (S ∪ T) = c2_port_s S * c2_port_N T + c2_port_N S * c2_port_s T :=
    c2_port_s_union hdisj
  have hsum : c2_port_s S + c2_port_a S = c2_port_N S := c2_port_s_add_a h
  have hEq : 1 + c2_port_s (S ∪ T) = c2_port_N (S ∪ T) := by
    rw [hs', hN']
    have h1 : c2_port_N S * c2_port_N T =
        c2_port_s S * c2_port_N T + c2_port_a S * c2_port_N T := by
      rw [← hsum]; ring
    omega
  rw [← hN']
  exact c1_ppn_of_sum_prod_erase (hTne.mono Finset.subset_union_right)
    (fun p hp => by rcases Finset.mem_union.mp hp with hpS | hpT; exact h.1 p hpS; exact hTp p hpT)
    hEq

lemma c2_ppn_split {m : ℕ} {P T : Finset ℕ} (h : c1_IsPPNSol m P)
    (hTsub : T ⊆ P) (hTne : T.Nonempty) :
    c2_ValidPort (P \ T) ∧
    c2_port_a (P \ T) * c2_port_N T = c2_port_N (P \ T) * c2_port_s T + 1 ∧
    m = c2_port_N (P \ T) * c2_port_N T := by
  set S := P \ T
  have hdisj : Disjoint S T := disjoint_sdiff_self_left
  have hunion : S ∪ T = P := Finset.sdiff_union_of_subset hTsub
  have hm_eq : m = c2_port_N P := c1_ppn_eq_prod h
  have hsum_eq : 1 + c2_port_s P = m := c1_ppn_sum_prod_erase_eq h
  have hN_eq : c2_port_N P = c2_port_N S * c2_port_N T := by
    rw [← hunion, c2_port_N_union hdisj]
  have hs_eq : c2_port_s P = c2_port_s S * c2_port_N T + c2_port_N S * c2_port_s T := by
    rw [← hunion, c2_port_s_union hdisj]
  have hNT_pos : 0 < c2_port_N T := by
    unfold c2_port_N
    exact Finset.prod_pos fun p hp => (h.2.1 p (hTsub hp)).pos
  have hmain : 1 + (c2_port_s S * c2_port_N T + c2_port_N S * c2_port_s T) =
      c2_port_N S * c2_port_N T := by
    rw [← hm_eq] at hN_eq
    omega
  have hs_lt : c2_port_s S < c2_port_N S := by nlinarith
  have hV : c2_ValidPort S := ⟨fun p hp => h.2.1 p (Finset.mem_sdiff.mp hp).1, hs_lt⟩
  have hadd : c2_port_s S + c2_port_a S = c2_port_N S := c2_port_s_add_a hV
  have hNmul : c2_port_N S * c2_port_N T =
      c2_port_s S * c2_port_N T + c2_port_a S * c2_port_N T := by
    rw [← hadd]; ring
  refine ⟨hV, ?_, ?_⟩
  · omega
  · rw [hm_eq, hN_eq]

lemma c2_port_extend_exists {S : Finset ℕ} (h : c2_ValidPort S) :
    ∃ q, Nat.Prime q ∧ q ∉ S ∧ c2_ValidPort (insert q S) ∧ c2_port_N S < c2_port_N (insert q S) := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (c2_port_N S + 1)
  have hq_not : q ∉ S := by
    intro hqS
    have hdvd : q ∣ c2_port_N S := Finset.dvd_prod_of_mem (fun p => p) hqS
    have hle : q ≤ c2_port_N S := Nat.le_of_dvd (c2_port_N_pos h) hdvd
    omega
  have ha_pos : 0 < c2_port_a S := c2_port_a_pos h
  have hlt : c2_port_N S < c2_port_a S * q := by nlinarith
  obtain ⟨hV', hN', _⟩ := c2_port_step h hq_prime hq_not hlt
  have hN_lt : c2_port_N S < c2_port_N (insert q S) := by
    rw [hN']
    have hNpos : 0 < c2_port_N S := c2_port_N_pos h
    have hq2 : 2 ≤ q := hq_prime.two_le
    nlinarith
  exact ⟨q, hq_prime, hq_not, hV', hN_lt⟩

lemma c2_exists_valid_port_gt (B : ℕ) : ∃ S : Finset ℕ, B < c2_port_N S ∧ c2_ValidPort S := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (B + 1)
  refine ⟨{p}, ?_, ?_⟩
  · unfold c2_port_N
    rw [Finset.prod_singleton]
    omega
  · refine ⟨fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hp_prime, ?_⟩
    unfold c2_port_s c2_port_N
    simp only [Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty,
      Finset.prod_singleton]
    exact hp_prime.one_lt

lemma c2_port_congruence {S : Finset ℕ} (h : c2_ValidPort S) {p : ℕ} (hp : p ∈ S) :
    p ∣ c2_port_a S + (S.erase p).prod (fun q => q) := by
  have hN : p ∣ c2_port_N S := Finset.dvd_prod_of_mem (fun q => q) hp
  have hsum : c2_port_s S + c2_port_a S = c2_port_N S := c2_port_s_add_a h
  have hsplit : (S.erase p).prod (fun q => q) +
      (S.erase p).sum (fun r => (S.erase r).prod (fun q => q)) = c2_port_s S :=
    Finset.add_sum_erase S (fun r => (S.erase r).prod (fun q => q)) hp
  have hrest : p ∣ (S.erase p).sum (fun r => (S.erase r).prod (fun q => q)) := by
    refine Finset.dvd_sum fun r hr => ?_
    have hrne : p ≠ r := (Finset.mem_erase.mp hr).1.symm
    exact Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_erase.mpr ⟨hrne, hp⟩)
  have heq : (c2_port_a S + (S.erase p).prod (fun q => q)) +
      (S.erase p).sum (fun r => (S.erase r).prod (fun q => q)) = c2_port_N S := by
    omega
  rw [← heq] at hN
  exact (Nat.dvd_add_left hrest).mp hN

lemma c2_port_close_one_iff {S : Finset ℕ} {q : ℕ} (h : c2_ValidPort S) (hq : Nat.Prime q)
    (hq_not : q ∉ S) :
    c1_IsPPNSol (c2_port_N S * q) (insert q S) ↔ c2_port_a S * q = c2_port_N S + 1 := by
  constructor
  · intro hsol
    obtain ⟨_, haq, _⟩ := c2_ppn_erase_one hsol (Finset.mem_insert_self q S)
    rw [Finset.erase_insert hq_not] at haq
    exact haq
  · exact c2_port_close_one h hq

lemma c2_port_close_finset_iff {S T : Finset ℕ} (h : c2_ValidPort S) (hTne : T.Nonempty)
    (hTp : ∀ p ∈ T, Nat.Prime p) (hdisj : Disjoint S T) :
    c1_IsPPNSol (c2_port_N S * c2_port_N T) (S ∪ T) ↔
    c2_port_a S * c2_port_N T = c2_port_N S * c2_port_s T + 1 := by
  constructor
  · intro hsol
    obtain ⟨_, heq, _⟩ := c2_ppn_split hsol Finset.subset_union_right hTne
    have hsdiff : (S ∪ T) \ T = S := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxS | hxT, hxnotT⟩
        · exact hxS
        · exact absurd hxT hxnotT
      · intro hxS
        exact ⟨Or.inl hxS, Finset.disjoint_left.mp hdisj hxS⟩
    rw [hsdiff] at heq
    exact heq
  · exact c2_port_close_finset h hTne hTp

lemma c2_port_a_eq_one_iff_ppn {S : Finset ℕ} (hSne : S.Nonempty) :
    (c2_ValidPort S ∧ c2_port_a S = 1) ↔ c1_IsPPNSol (c2_port_N S) S := by
  constructor
  · rintro ⟨hV, ha⟩
    have hsum : c2_port_s S + c2_port_a S = c2_port_N S := c2_port_s_add_a hV
    have hEq : 1 + c2_port_s S = c2_port_N S := by omega
    exact c1_ppn_of_sum_prod_erase hSne hV.1 hEq
  · intro hsol
    have hsum_eq : 1 + c2_port_s S = c2_port_N S := c1_ppn_sum_prod_erase_eq hsol
    have hs_lt : c2_port_s S < c2_port_N S := by omega
    refine ⟨⟨hsol.2.1, hs_lt⟩, ?_⟩
    unfold c2_port_a
    omega

lemma c2_port_hyperbola_dvd_right {S : Finset ℕ} {d₁ d₂ : ℕ}
    (h : c2_ValidPort S) (hmul : d₁ * d₂ = (c2_port_N S) ^ 2 + c2_port_a S)
    (hdvd : c2_port_a S ∣ c2_port_N S + d₁) :
    c2_port_a S ∣ c2_port_N S + d₂ := by
  have hcop : Nat.Coprime (c2_port_a S) (c2_port_N S) := c2_port_coprime h
  have hmul_id : (c2_port_N S + d₁) * d₂ = c2_port_N S * (c2_port_N S + d₂) + c2_port_a S := by
    have : (c2_port_N S + d₁) * d₂ = c2_port_N S * d₂ + d₁ * d₂ := by ring
    rw [this, hmul]; ring
  have ha_div_lhs : c2_port_a S ∣ (c2_port_N S + d₁) * d₂ := dvd_mul_of_dvd_left hdvd d₂
  rw [hmul_id] at ha_div_lhs
  have ha_div_Nmul : c2_port_a S ∣ c2_port_N S * (c2_port_N S + d₂) :=
    (Nat.dvd_add_left (dvd_refl (c2_port_a S))).mp ha_div_lhs
  exact hcop.dvd_of_dvd_mul_left ha_div_Nmul

lemma c2_port_hyperbola_coprime_d {S : Finset ℕ} {d₁ d₂ : ℕ}
    (h : c2_ValidPort S) (hmul : d₁ * d₂ = (c2_port_N S) ^ 2 + c2_port_a S) :
    Nat.Coprime (c2_port_N S) d₁ ∧ Nat.Coprime (c2_port_N S) d₂ := by
  have hcop : Nat.Coprime (c2_port_a S) (c2_port_N S) := c2_port_coprime h
  have haux : ∀ d, d ∣ (c2_port_N S) ^ 2 + c2_port_a S → Nat.Coprime (c2_port_N S) d := by
    intro d hd
    have hgcd_N : Nat.gcd (c2_port_N S) d ∣ c2_port_N S := Nat.gcd_dvd_left _ _
    have hgcd_d : Nat.gcd (c2_port_N S) d ∣ d := Nat.gcd_dvd_right _ _
    have hgcd_N2 : Nat.gcd (c2_port_N S) d ∣ (c2_port_N S) ^ 2 := dvd_pow hgcd_N (by norm_num)
    have hgcd_sum : Nat.gcd (c2_port_N S) d ∣ (c2_port_N S) ^ 2 + c2_port_a S :=
      dvd_trans hgcd_d hd
    have hgcd_a : Nat.gcd (c2_port_N S) d ∣ c2_port_a S :=
      (Nat.dvd_add_right hgcd_N2).mp hgcd_sum
    have hgcd_1 : Nat.gcd (c2_port_N S) d ∣ 1 :=
      hcop.gcd_eq_one ▸ Nat.dvd_gcd hgcd_a hgcd_N
    exact Nat.dvd_one.mp hgcd_1
  exact ⟨haux d₁ (hmul ▸ dvd_mul_right d₁ d₂), haux d₂ (hmul ▸ dvd_mul_left d₂ d₁)⟩

lemma c2_port_hyperbola_d1_le_N {S : Finset ℕ} {d₁ d₂ : ℕ}
    (h : c2_ValidPort S) (hd : d₁ < d₂)
    (hmul : d₁ * d₂ = (c2_port_N S) ^ 2 + c2_port_a S) :
    d₁ ≤ c2_port_N S := by
  have ha_le : c2_port_a S ≤ c2_port_N S := by
    have := c2_port_s_add_a h; omega
  by_contra hgt
  have h1 : c2_port_N S + 1 ≤ d₁ := by omega
  have h2 : c2_port_N S + 2 ≤ d₂ := by omega
  have h3 : (c2_port_N S + 1) * (c2_port_N S + 2) ≤ d₁ * d₂ := Nat.mul_le_mul h1 h2
  nlinarith

lemma c2_port_close_one_unique {S : Finset ℕ} {q₁ q₂ : ℕ} (h : c2_ValidPort S)
    (heq₁ : c2_port_a S * q₁ = c2_port_N S + 1)
    (heq₂ : c2_port_a S * q₂ = c2_port_N S + 1) :
    q₁ = q₂ := by
  have ha_pos : 0 < c2_port_a S := c2_port_a_pos h
  exact Nat.eq_of_mul_eq_mul_left ha_pos (heq₁.trans heq₂.symm)

lemma c2_port_close_two_bounds {S : Finset ℕ} {d₁ d₂ : ℕ}
    (h : c2_ValidPort S) (hd : d₁ < d₂)
    (hmul : d₁ * d₂ = (c2_port_N S) ^ 2 + c2_port_a S)
    (hdvd : c2_port_a S ∣ c2_port_N S + d₁) :
    d₁ ≤ c2_port_N S ∧ c2_port_N S < d₂ ∧
    c2_port_a S * ((c2_port_N S + d₁) / c2_port_a S) ≤ 2 * c2_port_N S := by
  have ha_le : c2_port_a S ≤ c2_port_N S := by
    have := c2_port_s_add_a h; omega
  have ha_pos : 0 < c2_port_a S := c2_port_a_pos h
  have hd₁_le : d₁ ≤ c2_port_N S := by
    by_contra hgt
    push Not at hgt
    have h1 : (c2_port_N S + 1) * (c2_port_N S + 2) ≤ d₁ * d₂ := by nlinarith
    nlinarith
  have hd₂_gt : c2_port_N S < d₂ := by
    by_contra hle
    push Not at hle
    have h1 : d₁ * d₂ ≤ (c2_port_N S) ^ 2 := by nlinarith
    omega
  have haq₁ : c2_port_a S * ((c2_port_N S + d₁) / c2_port_a S) = c2_port_N S + d₁ :=
    Nat.mul_div_cancel' hdvd
  exact ⟨hd₁_le, hd₂_gt, by omega⟩

lemma c2_toy_port_close_two_113322 :
    c1_IsPPNSol 52495396602 {2, 3, 11, 17, 101, 149, 3109} := by
  have hV : c2_ValidPort ({2, 3, 11, 17, 101} : Finset ℕ) := by
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · decide
  have hq1_val : (c2_port_N ({2, 3, 11, 17, 101} : Finset ℕ) + 5431) /
      c2_port_a ({2, 3, 11, 17, 101} : Finset ℕ) = 149 := by decide
  have hq2_val : (c2_port_N ({2, 3, 11, 17, 101} : Finset ℕ) + 2364551) /
      c2_port_a ({2, 3, 11, 17, 101} : Finset ℕ) = 3109 := by decide
  have hq1 : Nat.Prime ((c2_port_N ({2, 3, 11, 17, 101} : Finset ℕ) + 5431) /
      c2_port_a ({2, 3, 11, 17, 101} : Finset ℕ)) := by
    rw [hq1_val]; norm_num
  have hq2 : Nat.Prime ((c2_port_N ({2, 3, 11, 17, 101} : Finset ℕ) + 2364551) /
      c2_port_a ({2, 3, 11, 17, 101} : Finset ℕ)) := by
    rw [hq2_val]; norm_num
  have hres := c2_port_close_two (S := ({2, 3, 11, 17, 101} : Finset ℕ))
    (d₁ := 5431) (d₂ := 2364551) hV (by norm_num) (by decide) (by decide) hq1 hq2
  have hm : c2_port_N ({2, 3, 11, 17, 101} : Finset ℕ) *
      ((c2_port_N ({2, 3, 11, 17, 101} : Finset ℕ) + 5431) /
        c2_port_a ({2, 3, 11, 17, 101} : Finset ℕ)) *
      ((c2_port_N ({2, 3, 11, 17, 101} : Finset ℕ) + 2364551) /
        c2_port_a ({2, 3, 11, 17, 101} : Finset ℕ)) = 52495396602 := by decide
  have hP : insert ((c2_port_N ({2, 3, 11, 17, 101} : Finset ℕ) + 5431) /
        c2_port_a ({2, 3, 11, 17, 101} : Finset ℕ))
      (insert ((c2_port_N ({2, 3, 11, 17, 101} : Finset ℕ) + 2364551) /
        c2_port_a ({2, 3, 11, 17, 101} : Finset ℕ))
        ({2, 3, 11, 17, 101} : Finset ℕ)) = ({2, 3, 11, 17, 101, 149, 3109} : Finset ℕ) := by
    decide
  rw [hm, hP] at hres
  exact hres

lemma c3_ppn_eq_port_N {m : ℕ} {P : Finset ℕ} (h : c1_IsPPNSol m P) :
    m = c2_port_N P := by
  have hPne : P.Nonempty := by
    rcases h with ⟨hm, _, hsum⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsum
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : (1 : ℚ) / (m : ℚ) = 1 := by linarith
    have hm1 : (m : ℚ) = 1 := by
      have := (div_eq_iff (ne_of_gt hm_pos)).mp h1
      linarith
    have hm1_nat : m = 1 := by exact_mod_cast hm1
    omega
  obtain ⟨p, hp⟩ := hPne
  have h1 := (c2_ppn_erase_one h hp).2.2
  have h2 : p * (P.erase p).prod (fun q => q) = P.prod (fun q => q) :=
    Finset.mul_prod_erase P (fun q => q) hp
  simp only [c2_port_N] at h1 ⊢
  rw [h1, mul_comm, h2]

lemma c3_ppn_of_local_congr_and_slack {P : Finset ℕ}
    (hPne : P.Nonempty) (hPp : ∀ p ∈ P, Nat.Prime p)
    (hcongr : ∀ p ∈ P, p ∣ 1 + (P.erase p).prod (fun q => q))
    (hslack : c2_port_s P + 1 < 2 * c2_port_N P) :
    c1_IsPPNSol (c2_port_N P) P := by
  have hdvd_each : ∀ p ∈ P, p ∣ c2_port_s P + 1 := by
    intro p hp
    have hsplit : (P.erase p).prod (fun q => q) +
        ∑ q ∈ P.erase p, (P.erase q).prod (fun r => r) = c2_port_s P := by
      simpa [c2_port_s] using
        Finset.add_sum_erase P (fun q => (P.erase q).prod (fun r => r)) hp
    have hdvd_rest : p ∣ ∑ q ∈ P.erase p, (P.erase q).prod (fun r => r) := by
      apply Finset.dvd_sum
      intro q hq
      have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      exact Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_erase.mpr ⟨hpq, hp⟩)
    have h1 := dvd_add (hcongr p hp) hdvd_rest
    have heq : 1 + (P.erase p).prod (fun q => q) +
        ∑ q ∈ P.erase p, (P.erase q).prod (fun r => r) = c2_port_s P + 1 := by
      omega
    rwa [heq] at h1
  have hprod_dvd : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) →
      (∀ p ∈ Q, p ∣ c2_port_s P + 1) → Q.prod (fun q => q) ∣ c2_port_s P + 1 := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a s ha ih =>
      intro hQp hQdvd
      rw [Finset.prod_insert ha]
      have ha_prime : Nat.Prime a := hQp a (Finset.mem_insert_self a s)
      have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hQp p (Finset.mem_insert_of_mem hp)
      have ha_dvd : a ∣ c2_port_s P + 1 := hQdvd a (Finset.mem_insert_self a s)
      have hs_dvd : s.prod (fun q => q) ∣ c2_port_s P + 1 :=
        ih hs_prime (fun p hp => hQdvd p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime a (s.prod (fun q => q)) := by
        refine Nat.Coprime.prod_right (fun q hq => ?_)
        have haq : a ≠ q := fun heq => ha (heq ▸ hq)
        exact (Nat.coprime_primes ha_prime (hs_prime q hq)).mpr haq
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  have hdvd_N : c2_port_N P ∣ c2_port_s P + 1 := by
    simpa [c2_port_N] using hprod_dvd P hPp hdvd_each
  obtain ⟨k, hk⟩ := hdvd_N
  have hNpos : 0 < c2_port_N P := by
    simpa [c2_port_N] using Finset.prod_pos (fun p hp => (hPp p hp).pos)
  have hk_eq : k = 1 := by
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk2 : k < 2 := by nlinarith
    omega
  have hs_eq : c2_port_s P + 1 = c2_port_N P := by
    rw [hk, hk_eq, mul_one]
  have hvalid : c2_ValidPort P := ⟨hPp, by omega⟩
  have ha1 : c2_port_a P = 1 := by
    simp only [c2_port_a]
    omega
  exact (c2_port_a_eq_one_iff_ppn hPne).mp ⟨hvalid, ha1⟩

lemma c3_ppn_iff_local_congr_and_slack {P : Finset ℕ}
    (hPne : P.Nonempty) (hPp : ∀ p ∈ P, Nat.Prime p) :
    c1_IsPPNSol (c2_port_N P) P ↔
      (∀ p ∈ P, p ∣ 1 + (P.erase p).prod (fun q => q)) ∧
        c2_port_s P + 1 < 2 * c2_port_N P := by
  constructor
  · intro hppn
    obtain ⟨hvalid, ha1⟩ := (c2_port_a_eq_one_iff_ppn hPne).mpr hppn
    refine ⟨?_, ?_⟩
    · intro p hp
      have hcongr := c2_port_congruence hvalid hp
      rwa [ha1] at hcongr
    · have hNpos : 0 < c2_port_N P :=
        Finset.prod_pos (fun q hq => (hPp q hq).pos)
      have hlt : c2_port_s P < c2_port_N P := hvalid.2
      omega
  · rintro ⟨hcongr, hslack⟩
    exact c3_ppn_of_local_congr_and_slack hPne hPp hcongr hslack

lemma c3_ppn_of_dual_port_congr {S T : Finset ℕ}
    (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hS : c2_ValidPort S) (hT : c2_ValidPort T) (hdisj : Disjoint S T)
    (hcongrS : c2_port_N S ∣ c2_port_s S * c2_port_N T + 1)
    (hcongrT : c2_port_N T ∣ c2_port_s T * c2_port_N S + 1) :
    c1_IsPPNSol (c2_port_N S * c2_port_N T) (S ∪ T) := by
  have hsU : c2_port_s (S ∪ T) = c2_port_s S * c2_port_N T + c2_port_N S * c2_port_s T :=
    c2_port_s_union hdisj
  have hdvdS : c2_port_N S ∣ c2_port_s (S ∪ T) + 1 := by
    have h1 := dvd_add hcongrS (dvd_mul_right (c2_port_N S) (c2_port_s T))
    have heq : c2_port_s S * c2_port_N T + 1 + c2_port_N S * c2_port_s T =
        c2_port_s (S ∪ T) + 1 := by
      omega
    rwa [heq] at h1
  have hdvdT : c2_port_N T ∣ c2_port_s (S ∪ T) + 1 := by
    have h1 := dvd_add hcongrT (dvd_mul_left (c2_port_N T) (c2_port_s S))
    have heq : c2_port_s T * c2_port_N S + 1 + c2_port_s S * c2_port_N T =
        c2_port_s (S ∪ T) + 1 := by
      linarith
    rwa [heq] at h1
  have hcop : Nat.Coprime (c2_port_N S) (c2_port_N T) := by
    simp only [c2_port_N]
    refine Nat.Coprime.prod_left (fun p hp => Nat.Coprime.prod_right (fun q hq => ?_))
    have hpq : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj hp (heq ▸ hq)
    exact (Nat.coprime_primes (hS.1 p hp) (hT.1 q hq)).mpr hpq
  have hdvd : c2_port_N S * c2_port_N T ∣ c2_port_s (S ∪ T) + 1 :=
    hcop.mul_dvd_of_dvd_of_dvd hdvdS hdvdT
  obtain ⟨k, hk⟩ := hdvd
  have hNS_ge : 2 ≤ c2_port_N S := by
    obtain ⟨p, hp⟩ := hSne
    have h1 : p ∣ c2_port_N S := Finset.dvd_prod_of_mem (fun q => q) hp
    have hpos : 0 < c2_port_N S := Finset.prod_pos (fun q hq => (hS.1 q hq).pos)
    exact le_trans (hS.1 p hp).two_le (Nat.le_of_dvd hpos h1)
  have hNT_ge : 2 ≤ c2_port_N T := by
    obtain ⟨q, hq⟩ := hTne
    have h1 : q ∣ c2_port_N T := Finset.dvd_prod_of_mem (fun r => r) hq
    have hpos : 0 < c2_port_N T := Finset.prod_pos (fun r hr => (hT.1 r hr).pos)
    exact le_trans (hT.1 q hq).two_le (Nat.le_of_dvd hpos h1)
  have hslack : c2_port_s (S ∪ T) + 1 < 2 * (c2_port_N S * c2_port_N T) := by
    have hSlt : c2_port_s S < c2_port_N S := hS.2
    have hTlt : c2_port_s T < c2_port_N T := hT.2
    nlinarith
  have hk_eq : k = 1 := by
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk2 : k < 2 := by nlinarith
    omega
  have hs_eq : c2_port_s (S ∪ T) + 1 = c2_port_N (S ∪ T) := by
    rw [c2_port_N_union hdisj, hk, hk_eq, mul_one]
  have hUp : ∀ p ∈ S ∪ T, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpT
    · exact hS.1 p hpS
    · exact hT.1 p hpT
  have hvalid : c2_ValidPort (S ∪ T) := ⟨hUp, by omega⟩
  have ha1 : c2_port_a (S ∪ T) = 1 := by
    simp only [c2_port_a]
    omega
  rw [← c2_port_N_union hdisj]
  exact (c2_port_a_eq_one_iff_ppn (hSne.mono Finset.subset_union_left)).mp ⟨hvalid, ha1⟩

lemma c3_ppn_union_iff_dual_port_congr {S T : Finset ℕ}
    (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hS : c2_ValidPort S) (hT : c2_ValidPort T) (hdisj : Disjoint S T) :
    c1_IsPPNSol (c2_port_N S * c2_port_N T) (S ∪ T) ↔
      (c2_port_N S ∣ c2_port_s S * c2_port_N T + 1) ∧
      (c2_port_N T ∣ c2_port_s T * c2_port_N S + 1) := by
  constructor
  · intro hppn
    rw [← c2_port_N_union hdisj] at hppn
    obtain ⟨hvalid, ha1⟩ := (c2_port_a_eq_one_iff_ppn (hSne.mono Finset.subset_union_left)).mpr hppn
    have hs_eq : c2_port_s (S ∪ T) + 1 = c2_port_N S * c2_port_N T := by
      have hlt : c2_port_s (S ∪ T) < c2_port_N (S ∪ T) := hvalid.2
      have ha_def : c2_port_a (S ∪ T) = c2_port_N (S ∪ T) - c2_port_s (S ∪ T) := rfl
      rw [c2_port_N_union hdisj] at hlt ha_def
      omega
    have hsU : c2_port_s (S ∪ T) = c2_port_s S * c2_port_N T + c2_port_N S * c2_port_s T :=
      c2_port_s_union hdisj
    constructor
    · refine ⟨c2_port_N T - c2_port_s T, ?_⟩
      have hTlt : c2_port_s T < c2_port_N T := hT.2
      have h1 : c2_port_s S * c2_port_N T + 1 + c2_port_N S * c2_port_s T =
          c2_port_N S * c2_port_N T := by omega
      have h2 : c2_port_N S * (c2_port_N T - c2_port_s T) + c2_port_N S * c2_port_s T =
          c2_port_N S * c2_port_N T := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hTlt)]
      omega
    · refine ⟨c2_port_N S - c2_port_s S, ?_⟩
      have hSlt : c2_port_s S < c2_port_N S := hS.2
      have h1 : c2_port_s T * c2_port_N S + 1 + c2_port_N T * c2_port_s S =
          c2_port_N T * c2_port_N S := by linarith
      have h2 : c2_port_N T * (c2_port_N S - c2_port_s S) + c2_port_N T * c2_port_s S =
          c2_port_N T * c2_port_N S := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hSlt)]
      omega
  · rintro ⟨hcongrS, hcongrT⟩
    exact c3_ppn_of_dual_port_congr hSne hTne hS hT hdisj hcongrS hcongrT

lemma c3_ppn_union_iff_mod_inv {S T : Finset ℕ}
    (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hS : c2_ValidPort S) (hT : c2_ValidPort T) (hdisj : Disjoint S T) :
    c1_IsPPNSol (c2_port_N S * c2_port_N T) (S ∪ T) ↔
      (c2_port_a S * c2_port_N T) % c2_port_N S = 1 ∧
      (c2_port_a T * c2_port_N S) % c2_port_N T = 1 := by
  rw [c3_ppn_union_iff_dual_port_congr hSne hTne hS hT hdisj]
  have hNS_ge : 2 ≤ c2_port_N S := by
    obtain ⟨p, hp⟩ := hSne
    have h1 : p ∣ c2_port_N S := Finset.dvd_prod_of_mem (fun q => q) hp
    have hpos : 0 < c2_port_N S := Finset.prod_pos (fun q hq => (hS.1 q hq).pos)
    exact le_trans (hS.1 p hp).two_le (Nat.le_of_dvd hpos h1)
  have hNT_ge : 2 ≤ c2_port_N T := by
    obtain ⟨q, hq⟩ := hTne
    have h1 : q ∣ c2_port_N T := Finset.dvd_prod_of_mem (fun r => r) hq
    have hpos : 0 < c2_port_N T := Finset.prod_pos (fun r hr => (hT.1 r hr).pos)
    exact le_trans (hT.1 q hq).two_le (Nat.le_of_dvd hpos h1)
  have hSa : c2_port_s S + c2_port_a S = c2_port_N S := by
    have hlt : c2_port_s S < c2_port_N S := hS.2
    simp only [c2_port_a]; omega
  have hTa : c2_port_s T + c2_port_a T = c2_port_N T := by
    have hlt : c2_port_s T < c2_port_N T := hT.2
    simp only [c2_port_a]; omega
  have hconv : ∀ (N s a M : ℕ), 2 ≤ N → s + a = N →
      (N ∣ s * M + 1 ↔ (a * M) % N = 1) := by
    intro N s a M hN hsa
    have hsum : (s * M + 1) + a * M = N * M + 1 := by
      have : s * M + a * M = (s + a) * M := (Nat.add_mul s a M).symm
      rw [hsa] at this
      omega
    constructor
    · rintro ⟨k, hk⟩
      have hmod : ((s * M + 1) + a * M) % N = (N * M + 1) % N := congrArg (· % N) hsum
      rw [hk, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < N)] at hmod
      exact hmod
    · intro hmod
      have h1 : ((s * M + 1) + a * M) % N = 1 := by
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < N)]
      rw [Nat.add_mod, hmod] at h1
      have hlt : (s * M + 1) % N < N := Nat.mod_lt _ (by omega)
      have hzero : (s * M + 1) % N = 0 := by
        by_cases h : (s * M + 1) % N + 1 < N
        · rw [Nat.mod_eq_of_lt h] at h1; omega
        · have hge : N ≤ (s * M + 1) % N + 1 := by omega
          have hlt2 : (s * M + 1) % N + 1 < 2 * N := by omega
          have hsub : ((s * M + 1) % N + 1) % N = (s * M + 1) % N + 1 - N := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1; omega
      exact Nat.dvd_of_mod_eq_zero hzero
  rw [hconv _ _ _ _ hNS_ge hSa, hconv _ _ _ _ hNT_ge hTa]

lemma c3_ppn_union_iff_bilinear {S T : Finset ℕ}
    (_hSne : S.Nonempty) (hTne : T.Nonempty)
    (hS : c2_ValidPort S) (hT : c2_ValidPort T) (hdisj : Disjoint S T) :
    c1_IsPPNSol (c2_port_N S * c2_port_N T) (S ∪ T) ↔
      c2_port_s S * c2_port_s T + 1 = c2_port_a S * c2_port_a T := by
  rw [c2_port_close_finset_iff hS hTne hT.1 hdisj]
  have hSa : c2_port_s S + c2_port_a S = c2_port_N S := by
    simp only [c2_port_a]
    have hlt : c2_port_s S < c2_port_N S := hS.2
    omega
  have hTa : c2_port_s T + c2_port_a T = c2_port_N T := by
    simp only [c2_port_a]
    have hlt : c2_port_s T < c2_port_N T := hT.2
    omega
  constructor <;> intro h <;> nlinarith

lemma c3_validPort_of_port_close_finset {S T : Finset ℕ}
    (hSne : S.Nonempty) (hS : c2_ValidPort S) (hTp : ∀ p ∈ T, Nat.Prime p)
    (heq : c2_port_a S * c2_port_N T = c2_port_N S * c2_port_s T + 1) :
    c2_ValidPort T := by
  refine ⟨hTp, ?_⟩
  have hsS_pos : 0 < c2_port_s S := by
    obtain ⟨p, hp⟩ := hSne
    have hprod_pos : 0 < (S.erase p).prod (fun q => q) :=
      Finset.prod_pos (fun q hq => (hS.1 q (Finset.mem_erase.mp hq).2).pos)
    have hle : (S.erase p).prod (fun q => q) ≤ c2_port_s S := by
      simpa [c2_port_s] using
        Finset.single_le_sum (f := fun q => (S.erase q).prod (fun r => r))
          (fun _ _ => Nat.zero_le _) hp
    omega
  have ha_lt : c2_port_a S < c2_port_N S := by
    have hlt : c2_port_s S < c2_port_N S := hS.2
    simp only [c2_port_a]; omega
  have hNT_pos : 0 < c2_port_N T :=
    Finset.prod_pos (fun p hp => (hTp p hp).pos)
  nlinarith

lemma c3_port_close_coprime_invariants {S T : Finset ℕ}
    (_hS : c2_ValidPort S)
    (heq : c2_port_a S * c2_port_N T = c2_port_N S * c2_port_s T + 1) :
    Nat.Coprime (c2_port_N S) (c2_port_N T) ∧
      Nat.Coprime (c2_port_a S) (c2_port_s T) ∧
      (c2_port_a S ∣ c2_port_N S * c2_port_s T + 1) := by
  have hcop_NN : Nat.Coprime (c2_port_N S) (c2_port_N T) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (c2_port_N S) (c2_port_N T)
    have hg1 : g ∣ c2_port_N S := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ c2_port_N T := Nat.gcd_dvd_right _ _
    have hgl : g ∣ c2_port_a S * c2_port_N T := dvd_mul_of_dvd_right hg2 _
    have hgr : g ∣ c2_port_N S * c2_port_s T := dvd_mul_of_dvd_left hg1 _
    rw [heq] at hgl
    have hg_one : g ∣ 1 := (Nat.dvd_add_right hgr).mp hgl
    exact Nat.dvd_one.mp hg_one
  have hcop_as : Nat.Coprime (c2_port_a S) (c2_port_s T) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (c2_port_a S) (c2_port_s T)
    have hg1 : g ∣ c2_port_a S := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ c2_port_s T := Nat.gcd_dvd_right _ _
    have hgl : g ∣ c2_port_a S * c2_port_N T := dvd_mul_of_dvd_left hg1 _
    have hgr : g ∣ c2_port_N S * c2_port_s T := dvd_mul_of_dvd_right hg2 _
    rw [heq] at hgl
    have hg_one : g ∣ 1 := (Nat.dvd_add_right hgr).mp hgl
    exact Nat.dvd_one.mp hg_one
  exact ⟨hcop_NN, hcop_as, ⟨c2_port_N T, heq.symm⟩⟩

lemma c3_port_close_card_ge_two {S T : Finset ℕ}
    (hS : c2_ValidPort S) (hTne : T.Nonempty) (hTp : ∀ p ∈ T, Nat.Prime p)
    (heq : c2_port_a S * c2_port_N T = c2_port_N S * c2_port_s T + 1)
    (hno1 : ∀ q : ℕ, Nat.Prime q → c2_port_a S * q ≠ c2_port_N S + 1) :
    2 ≤ T.card := by
  have hpos : 1 ≤ T.card := Finset.Nonempty.card_pos hTne
  by_contra hlt
  have hcard1 : T.card = 1 := by omega
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard1
  have hq : Nat.Prime q := hTp q (Finset.mem_singleton_self q)
  have hN : c2_port_N ({q} : Finset ℕ) = q := by simp [c2_port_N]
  have hs : c2_port_s ({q} : Finset ℕ) = 1 := by simp [c2_port_s]
  rw [hN, hs, mul_one] at heq
  exact hno1 q hq heq

lemma c3_port_defect_step {S : Finset ℕ} {q r : ℕ}
    (hS : c2_ValidPort S) (hq : Nat.Prime q) (hq_not : q ∉ S)
    (hrpos : 0 < r) (heq : c2_port_a S * q = c2_port_N S + r) :
    c2_ValidPort (insert q S) ∧
      c2_port_N (insert q S) = c2_port_N S * q ∧
      c2_port_a (insert q S) = r := by
  have hdisj : Disjoint S ({q} : Finset ℕ) := Finset.disjoint_singleton_right.mpr hq_not
  have hN_sing : c2_port_N ({q} : Finset ℕ) = q := by
    simp [c2_port_N]
  have hs_sing : c2_port_s ({q} : Finset ℕ) = 1 := by
    simp [c2_port_s]
  have hlt : c2_port_N S * c2_port_s ({q} : Finset ℕ) < c2_port_a S * c2_port_N ({q} : Finset ℕ) := by
    rw [hN_sing, hs_sing, mul_one]
    omega
  have hTp : ∀ p ∈ ({q} : Finset ℕ), Nat.Prime p := by
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    exact hq
  have hu := c2_port_union hS hTp hdisj hlt
  have hUeq : S ∪ ({q} : Finset ℕ) = insert q S := by
    ext x
    simp [Finset.mem_union, Finset.mem_insert, or_comm]
  have hN_ins : c2_port_N (insert q S) = c2_port_N S * q := by
    rw [← hUeq, c2_port_N_union hdisj, hN_sing]
  have hs_ins : c2_port_s (insert q S) = c2_port_s S * q + c2_port_N S := by
    rw [← hUeq, c2_port_s_union hdisj, hN_sing, hs_sing, mul_one]
  have hvalid : c2_ValidPort (insert q S) := hUeq ▸ hu.1
  have hSa : c2_port_s S + c2_port_a S = c2_port_N S := by
    have hSlt : c2_port_s S < c2_port_N S := hS.2
    simp only [c2_port_a]; omega
  have ha_ins : c2_port_a (insert q S) = r := by
    simp only [c2_port_a, hN_ins, hs_ins]
    have hmul : c2_port_s S * q + c2_port_a S * q = c2_port_N S * q := by
      rw [← Nat.add_mul, hSa]
    omega
  exact ⟨hvalid, hN_ins, ha_ins⟩

lemma c3_port_defect_step_of_gt {S : Finset ℕ} {q : ℕ}
    (hS : c2_ValidPort S) (hq : Nat.Prime q) (hq_not : q ∉ S)
    (hgt : c2_port_N S / c2_port_a S < q) :
    c2_ValidPort (insert q S) ∧
      c2_port_N (insert q S) = c2_port_N S * q ∧
      c2_port_a (insert q S) = c2_port_a S * q - c2_port_N S := by
  have ha_pos : 0 < c2_port_a S := by
    have hlt : c2_port_s S < c2_port_N S := hS.2
    simp only [c2_port_a]; omega
  have hdiv_mod : c2_port_a S * (c2_port_N S / c2_port_a S) + c2_port_N S % c2_port_a S =
      c2_port_N S := Nat.div_add_mod (c2_port_N S) (c2_port_a S)
  have hmod_lt : c2_port_N S % c2_port_a S < c2_port_a S := Nat.mod_lt _ ha_pos
  have haq_gt : c2_port_N S < c2_port_a S * q := by
    have h1 : c2_port_a S * (c2_port_N S / c2_port_a S + 1) ≤ c2_port_a S * q :=
      Nat.mul_le_mul_left _ hgt
    nlinarith
  have hrpos : 0 < c2_port_a S * q - c2_port_N S := by omega
  have heq : c2_port_a S * q = c2_port_N S + (c2_port_a S * q - c2_port_N S) := by omega
  exact c3_port_defect_step hS hq hq_not hrpos heq

lemma c3_port_bertrand_halve_defect {S : Finset ℕ}
    (hS : c2_ValidPort S)
    (hmax : ∀ p ∈ S, p ≤ c2_port_N S / c2_port_a S)
    (hge : 1 ≤ c2_port_N S / c2_port_a S) :
    ∃ q : ℕ, Nat.Prime q ∧ q ∉ S ∧
      c2_port_N S / c2_port_a S < q ∧ q ≤ 2 * (c2_port_N S / c2_port_a S) ∧
      c2_ValidPort (insert q S) ∧
      c2_port_N (insert q S) = c2_port_N S * q ∧
      2 * c2_port_a (insert q S) * c2_port_N S ≤ c2_port_a S * c2_port_N (insert q S) := by
  set m := c2_port_N S / c2_port_a S
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hq_not : q ∉ S := fun hmem => by
    have hle := hmax q hmem
    omega
  obtain ⟨hvalid, hNins, hains⟩ := c3_port_defect_step_of_gt hS hq_prime hq_not hq_gt
  have ha_mul_le : c2_port_a S * q ≤ 2 * c2_port_N S := by
    have h1 : c2_port_a S * m ≤ c2_port_N S := Nat.mul_div_le (c2_port_N S) (c2_port_a S)
    have h2 : c2_port_a S * q ≤ c2_port_a S * (2 * m) := Nat.mul_le_mul_left _ hq_le
    nlinarith
  have h2a_le : 2 * c2_port_a (insert q S) ≤ c2_port_a S * q := by
    rw [hains]
    omega
  have hhalve : 2 * c2_port_a (insert q S) * c2_port_N S ≤ c2_port_a S * c2_port_N (insert q S) := by
    rw [hNins]
    nlinarith
  exact ⟨q, hq_prime, hq_not, hq_gt, hq_le, hvalid, hNins, hhalve⟩

lemma c3_port_union_defect_step {S T : Finset ℕ} {r : ℕ}
    (hS : c2_ValidPort S) (hTp : ∀ p ∈ T, Nat.Prime p) (hdisj : Disjoint S T)
    (hrpos : 0 < r) (heq : c2_port_a S * c2_port_N T = c2_port_N S * c2_port_s T + r) :
    c2_ValidPort (S ∪ T) ∧
      c2_port_N (S ∪ T) = c2_port_N S * c2_port_N T ∧
      c2_port_a (S ∪ T) = r := by
  have hlt : c2_port_N S * c2_port_s T < c2_port_a S * c2_port_N T := by omega
  have hu := c2_port_union hS hTp hdisj hlt
  have hN : c2_port_N (S ∪ T) = c2_port_N S * c2_port_N T := c2_port_N_union hdisj
  have hs : c2_port_s (S ∪ T) = c2_port_s S * c2_port_N T + c2_port_N S * c2_port_s T :=
    c2_port_s_union hdisj
  have hSa : c2_port_s S + c2_port_a S = c2_port_N S := by
    have hSlt : c2_port_s S < c2_port_N S := hS.2
    simp only [c2_port_a]; omega
  have ha : c2_port_a (S ∪ T) = r := by
    simp only [c2_port_a, hN, hs]
    have hmul : c2_port_s S * c2_port_N T + c2_port_a S * c2_port_N T =
        c2_port_N S * c2_port_N T := by
      rw [← Nat.add_mul, hSa]
    omega
  exact ⟨hu.1, hN, ha⟩

lemma c3_port_coprime_a_N {S : Finset ℕ} (hS : c2_ValidPort S) :
    Nat.Coprime (c2_port_a S) (c2_port_N S) := by
  simp only [c2_port_N]
  refine Nat.Coprime.prod_right (fun p hp => ?_)
  have hp_prime : Nat.Prime p := hS.1 p hp
  have hdvd : p ∣ c2_port_a S + (S.erase p).prod (fun q => q) :=
    c2_port_congruence hS hp
  have hnot_dvd_prod : ¬ p ∣ (S.erase p).prod (fun q => q) := by
    intro hdiv
    rw [hp_prime.prime.dvd_finset_prod_iff] at hdiv
    obtain ⟨q, hq, hpq_dvd⟩ := hdiv
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_prime : Nat.Prime q := hS.1 q (Finset.mem_erase.mp hq).2
    exact hq_ne ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq_dvd).symm
  have hnot_dvd_a : ¬ p ∣ c2_port_a S := by
    intro ha_dvd
    have := (Nat.dvd_add_right ha_dvd).mp hdvd
    exact hnot_dvd_prod this
  exact (hp_prime.coprime_iff_not_dvd.mpr hnot_dvd_a).symm

lemma c3_port_greedy_descent {S : Finset ℕ}
    (hS : c2_ValidPort S) (ha_gt : 1 < c2_port_a S)
    (hq : Nat.Prime (c2_port_N S / c2_port_a S + 1))
    (hq_not : c2_port_N S / c2_port_a S + 1 ∉ S) :
    let q := c2_port_N S / c2_port_a S + 1
    c2_ValidPort (insert q S) ∧
      c2_port_N (insert q S) = c2_port_N S * q ∧
      0 < c2_port_a (insert q S) ∧
      c2_port_a (insert q S) < c2_port_a S := by
  set a := c2_port_a S
  set N := c2_port_N S
  set q := N / a + 1
  have hcop : Nat.Coprime a N := c3_port_coprime_a_N hS
  have hnot_dvd : ¬ a ∣ N := by
    intro hd
    have hgcd : Nat.gcd a N = a := Nat.gcd_eq_left hd
    have h1 : a = 1 := by rw [← hgcd]; exact hcop
    omega
  have hmod_pos : 0 < N % a := Nat.pos_of_ne_zero (fun h0 => hnot_dvd (Nat.dvd_of_mod_eq_zero h0))
  have hmod_lt : N % a < a := Nat.mod_lt N (by omega)
  have hdiv_mod : a * (N / a) + N % a = N := Nat.div_add_mod N a
  have hrpos : 0 < a - N % a := by omega
  have heq : a * q = N + (a - N % a) := by
    have : a * q = a * (N / a) + a := by
      show a * (N / a + 1) = a * (N / a) + a
      ring
    omega
  obtain ⟨hvalid, hNins, hains⟩ := c3_port_defect_step hS hq hq_not hrpos heq
  exact ⟨hvalid, hNins, by omega, by omega⟩

lemma c3_ppn_split_dual_port {m : ℕ} {P S : Finset ℕ}
    (h : c1_IsPPNSol m P) (hSsub : S ⊆ P) (hSne : S.Nonempty)
    (hTne : (P \ S).Nonempty) :
    let T := P \ S
    c2_ValidPort S ∧ c2_ValidPort T ∧ Disjoint S T ∧
      m = c2_port_N S * c2_port_N T ∧
      (c2_port_N S ∣ c2_port_s S * c2_port_N T + 1) ∧
      (c2_port_N T ∣ c2_port_s T * c2_port_N S + 1) ∧
      c2_port_s S * c2_port_s T + 1 = c2_port_a S * c2_port_a T := by
  set T := P \ S
  have hdisj : Disjoint S T := disjoint_sdiff_self_right
  have hU : S ∪ T = P := Finset.union_sdiff_of_subset hSsub
  have hTsub : T ⊆ P := Finset.sdiff_subset
  have hsplitS := c2_ppn_split h hTsub hTne
  have hsplitT := c2_ppn_split h hSsub hSne
  have hP_sdiff_T : P \ T = S := by
    ext x
    simp only [T, Finset.mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨hxP, hx⟩
      exact hx hxP
    · intro hxS
      exact ⟨hSsub hxS, fun _ => hxS⟩
  have hvalidS : c2_ValidPort S := hP_sdiff_T ▸ hsplitS.1
  have hvalidT : c2_ValidPort T := hsplitT.1
  have hm_eq : m = c2_port_N S * c2_port_N T := by
    have := hsplitS.2.2
    rwa [hP_sdiff_T] at this
  have hppn_ST : c1_IsPPNSol (c2_port_N S * c2_port_N T) (S ∪ T) := by
    rw [← hm_eq, hU]
    exact h
  have hcongr := (c3_ppn_union_iff_dual_port_congr hSne hTne hvalidS hvalidT hdisj).mp hppn_ST
  have hbilin := (c3_ppn_union_iff_bilinear hSne hTne hvalidS hvalidT hdisj).mp hppn_ST
  exact ⟨hvalidS, hvalidT, hdisj, hm_eq, hcongr.1, hcongr.2, hbilin⟩

lemma c3_ppn_of_port_window {S T : Finset ℕ}
    (hS : c2_ValidPort S) (hTne : T.Nonempty) (hTp : ∀ p ∈ T, Nat.Prime p)
    (hcongr : ∀ p ∈ T, p ∣ 1 + c2_port_N S * (T.erase p).prod (fun q => q))
    (hlo : (c2_port_a S - 1) * c2_port_N T < c2_port_N S * c2_port_s T + 1)
    (hhi : c2_port_N S * c2_port_s T + 1 < (c2_port_a S + 1) * c2_port_N T) :
    Disjoint S T ∧ c1_IsPPNSol (c2_port_N S * c2_port_N T) (S ∪ T) := by
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    have hp_dvd_N : p ∣ c2_port_N S := Finset.dvd_prod_of_mem (fun q => q) hpS
    have hp_dvd_prod : p ∣ c2_port_N S * (T.erase p).prod (fun q => q) :=
      dvd_mul_of_dvd_left hp_dvd_N _
    have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_left hp_dvd_prod).mp (hcongr p hpT)
    exact (hTp p hpT).not_dvd_one hp_dvd_one
  have hdvd_each : ∀ p ∈ T, p ∣ c2_port_N S * c2_port_s T + 1 := by
    intro p hp
    have hsplit : (T.erase p).prod (fun q => q) +
        ∑ q ∈ T.erase p, (T.erase q).prod (fun r => r) = c2_port_s T := by
      simpa [c2_port_s] using
        Finset.add_sum_erase T (fun q => (T.erase q).prod (fun r => r)) hp
    have hdvd_rest : p ∣ c2_port_N S * ∑ q ∈ T.erase p, (T.erase q).prod (fun r => r) := by
      apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro q hq
      have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      exact Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_erase.mpr ⟨hpq, hp⟩)
    have h1 := dvd_add (hcongr p hp) hdvd_rest
    have heq : 1 + c2_port_N S * (T.erase p).prod (fun q => q) +
        c2_port_N S * ∑ q ∈ T.erase p, (T.erase q).prod (fun r => r) =
        c2_port_N S * c2_port_s T + 1 := by
      rw [← hsplit, mul_add]
      omega
    rwa [heq] at h1
  have hprod_dvd : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) →
      (∀ p ∈ Q, p ∣ c2_port_N S * c2_port_s T + 1) →
      Q.prod (fun q => q) ∣ c2_port_N S * c2_port_s T + 1 := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a s ha ih =>
      intro hQp hQdvd
      rw [Finset.prod_insert ha]
      have ha_prime : Nat.Prime a := hQp a (Finset.mem_insert_self a s)
      have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hQp p (Finset.mem_insert_of_mem hp)
      have ha_dvd : a ∣ c2_port_N S * c2_port_s T + 1 := hQdvd a (Finset.mem_insert_self a s)
      have hs_dvd : s.prod (fun q => q) ∣ c2_port_N S * c2_port_s T + 1 :=
        ih hs_prime (fun p hp => hQdvd p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime a (s.prod (fun q => q)) := by
        refine Nat.Coprime.prod_right (fun q hq => ?_)
        have haq : a ≠ q := fun heq => ha (heq ▸ hq)
        exact (Nat.coprime_primes ha_prime (hs_prime q hq)).mpr haq
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  have hdvd_N : c2_port_N T ∣ c2_port_N S * c2_port_s T + 1 := by
    simpa [c2_port_N] using hprod_dvd T hTp hdvd_each
  obtain ⟨k, hk⟩ := hdvd_N
  have hNT_pos : 0 < c2_port_N T :=
    Finset.prod_pos (fun p hp => (hTp p hp).pos)
  have ha_pos : 1 ≤ c2_port_a S := by
    have hlt : c2_port_s S < c2_port_N S := hS.2
    simp only [c2_port_a]; omega
  have hk_eq : k = c2_port_a S := by
    have hk_gt : c2_port_a S - 1 < k := by nlinarith
    have hk_lt : k < c2_port_a S + 1 := by nlinarith
    omega
  have heq : c2_port_a S * c2_port_N T = c2_port_N S * c2_port_s T + 1 := by
    rw [hk, hk_eq, mul_comm]
  exact ⟨hdisj, c2_port_close_finset hS hTne hTp heq⟩

lemma c3_ppn_iff_port_window {S T : Finset ℕ}
    (hS : c2_ValidPort S) (hTne : T.Nonempty) (hTp : ∀ p ∈ T, Nat.Prime p)
    (hdisj : Disjoint S T) :
    c1_IsPPNSol (c2_port_N S * c2_port_N T) (S ∪ T) ↔
      (∀ p ∈ T, p ∣ 1 + c2_port_N S * (T.erase p).prod (fun q => q)) ∧
      (c2_port_a S - 1) * c2_port_N T < c2_port_N S * c2_port_s T + 1 ∧
      c2_port_N S * c2_port_s T + 1 < (c2_port_a S + 1) * c2_port_N T := by
  constructor
  · intro hppn
    have heq : c2_port_a S * c2_port_N T = c2_port_N S * c2_port_s T + 1 :=
      (c2_port_close_finset_iff hS hTne hTp hdisj).mp hppn
    have hNT_pos : 0 < c2_port_N T :=
      Finset.prod_pos (fun p hp => (hTp p hp).pos)
    have ha_pos : 1 ≤ c2_port_a S := by
      have hlt : c2_port_s S < c2_port_N S := hS.2
      simp only [c2_port_a]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hp_dvd_NT : p ∣ c2_port_N T := Finset.dvd_prod_of_mem (fun q => q) hp
      have hp_dvd_lhs : p ∣ c2_port_N S * c2_port_s T + 1 := by
        rw [← heq]
        exact dvd_mul_of_dvd_right hp_dvd_NT _
      have hsplit : (T.erase p).prod (fun q => q) +
          ∑ q ∈ T.erase p, (T.erase q).prod (fun r => r) = c2_port_s T := by
        simpa [c2_port_s] using
          Finset.add_sum_erase T (fun q => (T.erase q).prod (fun r => r)) hp
      have hdvd_rest : p ∣ c2_port_N S * ∑ q ∈ T.erase p, (T.erase q).prod (fun r => r) := by
        apply dvd_mul_of_dvd_right
        apply Finset.dvd_sum
        intro q hq
        have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
        exact Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_erase.mpr ⟨hpq, hp⟩)
      have hsum_eq : 1 + c2_port_N S * (T.erase p).prod (fun q => q) +
          c2_port_N S * ∑ q ∈ T.erase p, (T.erase q).prod (fun r => r) =
          c2_port_N S * c2_port_s T + 1 := by
        rw [← hsplit, mul_add]
        omega
      rw [← hsum_eq] at hp_dvd_lhs
      exact (Nat.dvd_add_left hdvd_rest).mp hp_dvd_lhs
    · rw [← heq]
      exact Nat.mul_lt_mul_of_pos_right (by omega : c2_port_a S - 1 < c2_port_a S) hNT_pos
    · rw [← heq]
      exact Nat.mul_lt_mul_of_pos_right (by omega : c2_port_a S < c2_port_a S + 1) hNT_pos
  · rintro ⟨hcongr, hlo, hhi⟩
    exact (c3_ppn_of_port_window hS hTne hTp hcongr hlo hhi).2

lemma c3_ppn_of_sylvester_lift {m : ℕ} {P T : Finset ℕ}
    (hP : c1_IsPPNSol m P) (hTne : T.Nonempty) (hTp : ∀ p ∈ T, Nat.Prime p)
    (hcongr : ∀ p ∈ T, p ∣ 1 + m * (T.erase p).prod (fun q => q))
    (hslack : m * c2_port_s T + 1 < 2 * c2_port_N T) :
    Disjoint P T ∧ c1_IsPPNSol (m * c2_port_N T) (P ∪ T) := by
  have hPne : P.Nonempty := by
    rcases hP with ⟨hm, _, hsum⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsum
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : (1 : ℚ) / (m : ℚ) = 1 := by linarith
    have hm1 : (m : ℚ) = 1 := by
      have := (div_eq_iff (ne_of_gt hm_pos)).mp h1
      linarith
    have hm1_nat : m = 1 := by exact_mod_cast hm1
    omega
  have hm_eq : m = c2_port_N P := c3_ppn_eq_port_N hP
  have hPa : c2_ValidPort P ∧ c2_port_a P = 1 :=
    (c2_port_a_eq_one_iff_ppn hPne).mpr (hm_eq ▸ hP)
  have hdisj : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro p hpP hpT
    have hp_dvd_m : p ∣ m := by
      rw [hm_eq]
      exact Finset.dvd_prod_of_mem (fun q => q) hpP
    have hp_dvd_prod : p ∣ m * (T.erase p).prod (fun q => q) :=
      dvd_mul_of_dvd_left hp_dvd_m _
    have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_left hp_dvd_prod).mp (hcongr p hpT)
    exact (hTp p hpT).not_dvd_one hp_dvd_one
  have hdvd_each : ∀ p ∈ T, p ∣ m * c2_port_s T + 1 := by
    intro p hp
    have hsplit : (T.erase p).prod (fun q => q) +
        ∑ q ∈ T.erase p, (T.erase q).prod (fun r => r) = c2_port_s T := by
      simpa [c2_port_s] using
        Finset.add_sum_erase T (fun q => (T.erase q).prod (fun r => r)) hp
    have hdvd_rest : p ∣ m * ∑ q ∈ T.erase p, (T.erase q).prod (fun r => r) := by
      apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro q hq
      have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      exact Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_erase.mpr ⟨hpq, hp⟩)
    have h1 := dvd_add (hcongr p hp) hdvd_rest
    have heq : 1 + m * (T.erase p).prod (fun q => q) +
        m * ∑ q ∈ T.erase p, (T.erase q).prod (fun r => r) = m * c2_port_s T + 1 := by
      rw [← hsplit, mul_add]
      omega
    rwa [heq] at h1
  have hprod_dvd : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) →
      (∀ p ∈ Q, p ∣ m * c2_port_s T + 1) → Q.prod (fun q => q) ∣ m * c2_port_s T + 1 := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a s ha ih =>
      intro hQp hQdvd
      rw [Finset.prod_insert ha]
      have ha_prime : Nat.Prime a := hQp a (Finset.mem_insert_self a s)
      have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => hQp p (Finset.mem_insert_of_mem hp)
      have ha_dvd : a ∣ m * c2_port_s T + 1 := hQdvd a (Finset.mem_insert_self a s)
      have hs_dvd : s.prod (fun q => q) ∣ m * c2_port_s T + 1 :=
        ih hs_prime (fun p hp => hQdvd p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime a (s.prod (fun q => q)) := by
        refine Nat.Coprime.prod_right (fun q hq => ?_)
        have haq : a ≠ q := fun heq => ha (heq ▸ hq)
        exact (Nat.coprime_primes ha_prime (hs_prime q hq)).mpr haq
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  have hdvd_N : c2_port_N T ∣ m * c2_port_s T + 1 := by
    simpa [c2_port_N] using hprod_dvd T hTp hdvd_each
  obtain ⟨k, hk⟩ := hdvd_N
  have hNT_pos : 0 < c2_port_N T :=
    Finset.prod_pos (fun p hp => (hTp p hp).pos)
  have hk_eq : k = 1 := by
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hk
      omega
    have hk2 : k < 2 := by nlinarith
    omega
  have hNT_eq : c2_port_N T = m * c2_port_s T + 1 := by
    rw [hk, hk_eq, mul_one]
  have hclose_eq : c2_port_a P * c2_port_N T = c2_port_N P * c2_port_s T + 1 := by
    rw [hPa.2, one_mul, ← hm_eq, hNT_eq]
  refine ⟨hdisj, ?_⟩
  rw [hm_eq]
  exact c2_port_close_finset hPa.1 hTne hTp hclose_eq

lemma c3_ppn_sylvester_lift_iff_eq {m : ℕ} {P T : Finset ℕ}
    (hP : c1_IsPPNSol m P) (hTne : T.Nonempty) (hTp : ∀ p ∈ T, Nat.Prime p)
    (hdisj : Disjoint P T) :
    c1_IsPPNSol (m * c2_port_N T) (P ∪ T) ↔ c2_port_N T = m * c2_port_s T + 1 := by
  have hPne : P.Nonempty := by
    rcases hP with ⟨hm, _, hsum⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsum
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : (1 : ℚ) / (m : ℚ) = 1 := by linarith
    have hm1 : (m : ℚ) = 1 := by
      have := (div_eq_iff (ne_of_gt hm_pos)).mp h1
      linarith
    have hm1_nat : m = 1 := by exact_mod_cast hm1
    omega
  have hm_eq : m = c2_port_N P := c3_ppn_eq_port_N hP
  have hPa : c2_ValidPort P ∧ c2_port_a P = 1 :=
    (c2_port_a_eq_one_iff_ppn hPne).mpr (hm_eq ▸ hP)
  rw [hm_eq, c2_port_close_finset_iff hPa.1 hTne hTp hdisj, hPa.2, one_mul]

lemma c3_sylvester_lift_prime_gt {m : ℕ} {T : Finset ℕ}
    (hTp : ∀ p ∈ T, Nat.Prime p)
    (heq : c2_port_N T = m * c2_port_s T + 1) :
    ∀ p ∈ T, m < p := by
  intro p hp
  have hN_split : p * (T.erase p).prod (fun q => q) = c2_port_N T := by
    simpa [c2_port_N] using Finset.mul_prod_erase T (fun q => q) hp
  have hs_le : (T.erase p).prod (fun q => q) ≤ c2_port_s T := by
    simpa [c2_port_s] using
      Finset.single_le_sum (f := fun q => (T.erase q).prod (fun r => r))
        (fun _ _ => Nat.zero_le _) hp
  have hprod_pos : 0 < (T.erase p).prod (fun q => q) :=
    Finset.prod_pos (fun q hq => (hTp q (Finset.mem_erase.mp hq).2).pos)
  nlinarith

lemma c3_toy_dual_port_47058 :
    c1_IsPPNSol (c2_port_N ({2, 3, 11} : Finset ℕ) * c2_port_N ({23, 31} : Finset ℕ))
      (({2, 3, 11} : Finset ℕ) ∪ {23, 31}) := by
  have hNS : c2_port_N ({2, 3, 11} : Finset ℕ) = 66 := by decide
  have hsS : c2_port_s ({2, 3, 11} : Finset ℕ) = 61 := by decide
  have hNT : c2_port_N ({23, 31} : Finset ℕ) = 713 := by decide
  have hsT : c2_port_s ({23, 31} : Finset ℕ) = 54 := by decide
  have hS : c2_ValidPort ({2, 3, 11} : Finset ℕ) := by
    refine ⟨?_, by omega⟩
    intro p hp
    fin_cases hp <;> norm_num
  have hT : c2_ValidPort ({23, 31} : Finset ℕ) := by
    refine ⟨?_, by omega⟩
    intro p hp
    fin_cases hp <;> norm_num
  apply c3_ppn_of_dual_port_congr (by decide) (by decide) hS hT (by decide)
  · rw [hNS, hsS, hNT]
    norm_num
  · rw [hNT, hsT, hNS]
    norm_num

lemma c3_toy_dual_port_2214502422 :
    c1_IsPPNSol (c2_port_N ({2, 3, 11} : Finset ℕ) * c2_port_N ({23, 31, 47059} : Finset ℕ))
      (({2, 3, 11} : Finset ℕ) ∪ {23, 31, 47059}) := by
  have hNS : c2_port_N ({2, 3, 11} : Finset ℕ) = 66 := by decide
  have hsS : c2_port_s ({2, 3, 11} : Finset ℕ) = 61 := by decide
  have hNT : c2_port_N ({23, 31, 47059} : Finset ℕ) = 33553067 := by decide
  have hsT : c2_port_s ({23, 31, 47059} : Finset ℕ) = 2541899 := by decide
  have hS : c2_ValidPort ({2, 3, 11} : Finset ℕ) := by
    refine ⟨?_, by omega⟩
    intro p hp
    fin_cases hp <;> norm_num
  have hT : c2_ValidPort ({23, 31, 47059} : Finset ℕ) := by
    refine ⟨?_, by omega⟩
    intro p hp
    fin_cases hp <;> norm_num
  apply c3_ppn_of_dual_port_congr (by decide) (by decide) hS hT (by decide)
  · rw [hNS, hsS, hNT]
    norm_num
  · rw [hNT, hsT, hNS]
    norm_num

lemma c3_toy_port_window_66 :
    Disjoint ({2, 3, 11} : Finset ℕ) ({23, 31} : Finset ℕ) ∧
      c1_IsPPNSol (c2_port_N ({2, 3, 11} : Finset ℕ) * c2_port_N ({23, 31} : Finset ℕ))
        (({2, 3, 11} : Finset ℕ) ∪ {23, 31}) := by
  have hS : c2_ValidPort ({2, 3, 11} : Finset ℕ) := by
    refine ⟨?_, by decide⟩
    intro p hp
    fin_cases hp <;> norm_num
  have hTp : ∀ p ∈ ({23, 31} : Finset ℕ), Nat.Prime p := by
    intro p hp
    fin_cases hp <;> norm_num
  have hcongr : ∀ p ∈ ({23, 31} : Finset ℕ),
      p ∣ 1 + c2_port_N ({2, 3, 11} : Finset ℕ) *
        (({23, 31} : Finset ℕ).erase p).prod (fun q => q) := by
    intro p hp
    fin_cases hp <;> decide
  exact c3_ppn_of_port_window hS (by decide) hTp hcongr (by decide) (by decide)

lemma c3_toy_sylvester_lift_6_to_47058 :
    Disjoint ({2, 3} : Finset ℕ) ({11, 23, 31} : Finset ℕ) ∧
      c1_IsPPNSol (6 * c2_port_N ({11, 23, 31} : Finset ℕ))
        (({2, 3} : Finset ℕ) ∪ {11, 23, 31}) := by
  have hP : c1_IsPPNSol 6 ({2, 3} : Finset ℕ) := by
    have hS : c2_ValidPort ({2, 3} : Finset ℕ) := by
      refine ⟨?_, by decide⟩
      intro p hp
      fin_cases hp <;> norm_num
    have ha : c2_port_a ({2, 3} : Finset ℕ) = 1 := by decide
    have hN : c2_port_N ({2, 3} : Finset ℕ) = 6 := by decide
    rw [← hN]
    exact (c2_port_a_eq_one_iff_ppn (by decide)).mp ⟨hS, ha⟩
  have hTp : ∀ p ∈ ({11, 23, 31} : Finset ℕ), Nat.Prime p := by
    intro p hp
    fin_cases hp <;> norm_num
  have hcongr : ∀ p ∈ ({11, 23, 31} : Finset ℕ),
      p ∣ 1 + 6 * (({11, 23, 31} : Finset ℕ).erase p).prod (fun q => q) := by
    intro p hp
    fin_cases hp <;> decide
  have hslack : 6 * c2_port_s ({11, 23, 31} : Finset ℕ) + 1 <
      2 * c2_port_N ({11, 23, 31} : Finset ℕ) := by
    decide
  exact c3_ppn_of_sylvester_lift hP (by decide) hTp hcongr hslack

lemma c3_ppn_infinite_of_dual_port_gap
    (hgap : ∀ B : ℕ, ∃ S T : Finset ℕ,
      B < c2_port_N S * c2_port_N T ∧
      S.Nonempty ∧ T.Nonempty ∧
      c2_ValidPort S ∧ c2_ValidPort T ∧ Disjoint S T ∧
      (c2_port_N S ∣ c2_port_s S * c2_port_N T + 1) ∧
      (c2_port_N T ∣ c2_port_s T * c2_port_N S + 1)) :
    Set.Infinite {m : ℕ | ∃ P : Finset ℕ, c1_IsPPNSol m P} := by
  apply c1_ppn_infinite_of_unbounded
  intro B
  obtain ⟨S, T, hB, hSne, hTne, hS, hT, hdisj, hcongrS, hcongrT⟩ := hgap B
  exact ⟨c2_port_N S * c2_port_N T, S ∪ T, hB,
    c3_ppn_of_dual_port_congr hSne hTne hS hT hdisj hcongrS hcongrT⟩

lemma c3_ppn_infinite_of_local_congr_slack_gap
    (hgap : ∀ B : ℕ, ∃ P : Finset ℕ,
      B < c2_port_N P ∧
      P.Nonempty ∧ (∀ p ∈ P, Nat.Prime p) ∧
      (∀ p ∈ P, p ∣ 1 + (P.erase p).prod (fun q => q)) ∧
      c2_port_s P + 1 < 2 * c2_port_N P) :
    Set.Infinite {m : ℕ | ∃ P : Finset ℕ, c1_IsPPNSol m P} := by
  apply c1_ppn_infinite_of_unbounded
  intro B
  obtain ⟨P, hB, hPne, hPp, hcongr, hslack⟩ := hgap B
  exact ⟨c2_port_N P, P, hB,
    c3_ppn_of_local_congr_and_slack hPne hPp hcongr hslack⟩

lemma c3_ppn_infinite_of_port_window_gap
    (hgap : ∀ B : ℕ, ∃ S T : Finset ℕ,
      B < c2_port_N S * c2_port_N T ∧
      c2_ValidPort S ∧ T.Nonempty ∧ (∀ p ∈ T, Nat.Prime p) ∧
      (∀ p ∈ T, p ∣ 1 + c2_port_N S * (T.erase p).prod (fun q => q)) ∧
      (c2_port_a S - 1) * c2_port_N T < c2_port_N S * c2_port_s T + 1 ∧
      c2_port_N S * c2_port_s T + 1 < (c2_port_a S + 1) * c2_port_N T) :
    Set.Infinite {m : ℕ | ∃ P : Finset ℕ, c1_IsPPNSol m P} := by
  apply c1_ppn_infinite_of_unbounded
  intro B
  obtain ⟨S, T, hB, hS, hTne, hTp, hcongr, hlo, hhi⟩ := hgap B
  exact ⟨c2_port_N S * c2_port_N T, S ∪ T, hB,
    (c3_ppn_of_port_window hS hTne hTp hcongr hlo hhi).2⟩

lemma c3_ppn_infinite_of_sylvester_lift_gap
    (hlift : ∀ (m : ℕ) (P : Finset ℕ), c1_IsPPNSol m P →
      ∃ T : Finset ℕ, T.Nonempty ∧ (∀ p ∈ T, Nat.Prime p) ∧
        (∀ p ∈ T, p ∣ 1 + m * (T.erase p).prod (fun q => q)) ∧
        m * c2_port_s T + 1 < 2 * c2_port_N T) :
    Set.Infinite {m : ℕ | ∃ P : Finset ℕ, c1_IsPPNSol m P} := by
  have hbase : ∃ P : Finset ℕ, c1_IsPPNSol 2 P := by
    refine ⟨{2}, ?_⟩
    have hS : c2_ValidPort ({2} : Finset ℕ) := by
      refine ⟨?_, by decide⟩
      intro p hp
      fin_cases hp
      norm_num
    have ha : c2_port_a ({2} : Finset ℕ) = 1 := by decide
    have hN : c2_port_N ({2} : Finset ℕ) = 2 := by decide
    rw [← hN]
    exact (c2_port_a_eq_one_iff_ppn (by decide)).mp ⟨hS, ha⟩
  apply c1_ppn_infinite_of_unbounded
  intro B
  induction B with
  | zero =>
    obtain ⟨P, hP⟩ := hbase
    exact ⟨2, P, by omega, hP⟩
  | succ k ih =>
    obtain ⟨m, P, hkm, hP⟩ := ih
    obtain ⟨T, hTne, hTp, hcongr, hslack⟩ := hlift m P hP
    have hNT_ge : 2 ≤ c2_port_N T := by
      obtain ⟨q, hq⟩ := hTne
      have h1 : q ∣ c2_port_N T := Finset.dvd_prod_of_mem (fun r => r) hq
      have hpos : 0 < c2_port_N T := Finset.prod_pos (fun r hr => (hTp r hr).pos)
      exact le_trans (hTp q hq).two_le (Nat.le_of_dvd hpos h1)
    have hlift_res := c3_ppn_of_sylvester_lift hP hTne hTp hcongr hslack
    have hgt : k + 1 < m * c2_port_N T := by nlinarith
    exact ⟨m * c2_port_N T, P ∪ T, hgt, hlift_res.2⟩

lemma c4_closable_port_of_ppn_erase {m p : ℕ} {P : Finset ℕ}
    (hP : c1_IsPPNSol m P) (hp : p ∈ P) (_hcard : 2 ≤ P.card) :
    let S := P.erase p
    c2_ValidPort S ∧ c2_port_N S * p = m ∧ c2_port_a S * p = c2_port_N S + 1 := by
  have hsub : ({p} : Finset ℕ) ⊆ P := Finset.singleton_subset_iff.mpr hp
  have hne : ({p} : Finset ℕ).Nonempty := Finset.singleton_nonempty p
  obtain ⟨hV, heq, hm⟩ := c2_ppn_split hP hsub hne
  have hS : P \ ({p} : Finset ℕ) = P.erase p := by
    ext x
    simp [Finset.mem_erase, and_comm]
  have hNp : c2_port_N ({p} : Finset ℕ) = p := by
    simp [c2_port_N]
  have hsp : c2_port_s ({p} : Finset ℕ) = 1 := by
    simp [c2_port_s]
  rw [hS] at hV heq hm
  rw [hNp, hsp, mul_one] at heq
  rw [hNp] at hm
  exact ⟨hV, hm.symm, heq⟩

lemma c4_closable_port_two_close {S : Finset ℕ} {d₁ d₂ : ℕ}
    (hS : c2_ValidPort S) (hclos : c2_port_a S ∣ c2_port_N S + 1)
    (hd_prod : d₁ * d₂ = (c2_port_N S) ^ 2 + c2_port_a S) (hd_lt : d₁ < d₂)
    (hd1_mod : d₁ % c2_port_a S = 1 % c2_port_a S)
    (hq1 : Nat.Prime ((c2_port_N S + d₁) / c2_port_a S))
    (hq2 : Nat.Prime ((c2_port_N S + d₂) / c2_port_a S)) :
    let q₁ := (c2_port_N S + d₁) / c2_port_a S
    let q₂ := (c2_port_N S + d₂) / c2_port_a S
    q₁ < q₂ ∧ q₁ ∉ S ∧ q₂ ∉ S ∧
      c1_IsPPNSol (c2_port_N S * q₁ * q₂) (S ∪ {q₁, q₂}) ∧
      c2_port_N S * ((c2_port_N S + 1) / c2_port_a S) < c2_port_N S * q₁ * q₂ := by
  intro q₁ q₂
  have hNpos : 0 < c2_port_N S := c2_port_N_pos hS
  have hapos : 0 < c2_port_a S := c2_port_a_pos hS
  have hcop : Nat.Coprime (c2_port_a S) (c2_port_N S) := c3_port_coprime_a_N hS
  have hdvd1 : c2_port_a S ∣ c2_port_N S + d₁ := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hd1_mod, ← Nat.add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp hclos
  have hq1_mul : c2_port_a S * q₁ = c2_port_N S + d₁ := Nat.mul_div_cancel' hdvd1
  have hN2_mod : ((c2_port_N S) ^ 2 + c2_port_a S) % c2_port_a S = 1 % c2_port_a S := by
    obtain ⟨r, hr⟩ := hclos
    have hrpos : 1 ≤ r := by
      rcases r with _ | r
      · omega
      · omega
    have hcalc : (c2_port_N S) ^ 2 + c2_port_a S =
        c2_port_a S * (c2_port_a S * r ^ 2 + 1 - 2 * r) + 1 := by
      have h1 : 2 * r ≤ c2_port_a S * r ^ 2 + 1 := by
        nlinarith [sq_nonneg (r - 1)]
      zify [h1]
      nlinarith
    rw [hcalc, Nat.mul_add_mod]
  have hd2_mod : d₂ % c2_port_a S = 1 % c2_port_a S := by
    have h1 : (d₁ * d₂) % c2_port_a S = 1 % c2_port_a S := by rw [hd_prod, hN2_mod]
    rw [Nat.mul_mod, hd1_mod, ← Nat.mul_mod, one_mul] at h1
    exact h1
  have hdvd2 : c2_port_a S ∣ c2_port_N S + d₂ := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hd2_mod, ← Nat.add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp hclos
  have hq2_mul : c2_port_a S * q₂ = c2_port_N S + d₂ := Nat.mul_div_cancel' hdvd2
  have hq12_lt : q₁ < q₂ := by nlinarith
  have hnot_mem : ∀ q d : ℕ, Nat.Prime q → c2_port_a S * q = c2_port_N S + d →
      d ∣ (c2_port_N S) ^ 2 + c2_port_a S → q ∉ S := by
    intro q d hqp hqmul hddvd hqS
    have hqN : q ∣ c2_port_N S := Finset.dvd_prod_of_mem (fun x => x) hqS
    have hqd : q ∣ d := by
      have h1 : q ∣ c2_port_N S + d := ⟨c2_port_a S, by linarith⟩
      exact (Nat.dvd_add_right hqN).mp h1
    have hqN2a : q ∣ (c2_port_N S) ^ 2 + c2_port_a S := dvd_trans hqd hddvd
    have hqN2 : q ∣ (c2_port_N S) ^ 2 := dvd_pow hqN (by decide)
    have hqa : q ∣ c2_port_a S := (Nat.dvd_add_right hqN2).mp hqN2a
    exact hqp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa hqN)
  have hq1_not : q₁ ∉ S := hnot_mem q₁ d₁ hq1 hq1_mul ⟨d₂, hd_prod.symm⟩
  have hq2_not : q₂ ∉ S := hnot_mem q₂ d₂ hq2 hq2_mul ⟨d₁, by linarith⟩
  have hsol : c1_IsPPNSol (c2_port_N S * q₁ * q₂) (S ∪ {q₁, q₂}) := by
    have h := c2_port_close_two hS hd_lt hd_prod hdvd1 hq1 hq2
    have hset : insert q₁ (insert q₂ S) = S ∪ {q₁, q₂} := by
      ext x
      simp [or_comm, or_left_comm]
    rwa [hset] at h
  have hd1_pos : 1 ≤ d₁ := by
    by_contra h0
    have hd10 : d₁ = 0 := by omega
    rw [hd10, zero_mul] at hd_prod
    nlinarith
  have hq1_ge : (c2_port_N S + 1) / c2_port_a S ≤ q₁ :=
    Nat.div_le_div_right (by omega)
  have hNq1_pos : 0 < c2_port_N S * q₁ := Nat.mul_pos hNpos hq1.pos
  have hq2_ge2 : 2 ≤ q₂ := hq2.two_le
  have hgrow : c2_port_N S * ((c2_port_N S + 1) / c2_port_a S) < c2_port_N S * q₁ * q₂ := by
    have h1 : c2_port_N S * ((c2_port_N S + 1) / c2_port_a S) ≤ c2_port_N S * q₁ :=
      Nat.mul_le_mul_left _ hq1_ge
    nlinarith
  exact ⟨hq12_lt, hq1_not, hq2_not, hsol, hgrow⟩

lemma c5_port_defect_no_drop_of_gt_ceil {S : Finset ℕ} {q : ℕ}
    (hS : c2_ValidPort S) (hq : Nat.Prime q) (hqS : q ∉ S)
    (hgt : c2_port_N S / c2_port_a S + 1 < q) :
    c2_port_a S < c2_port_a (insert q S) := by
  have hgt' : c2_port_N S / c2_port_a S < q := by omega
  have hstep := c3_port_defect_step_of_gt hS hq hqS hgt'
  rw [hstep.2.2]
  have hapos : 0 < c2_port_a S := c2_port_a_pos hS
  have hdiv : c2_port_N S = c2_port_a S * (c2_port_N S / c2_port_a S) + c2_port_N S % c2_port_a S :=
    (Nat.div_add_mod (c2_port_N S) (c2_port_a S)).symm
  have hmod : c2_port_N S % c2_port_a S < c2_port_a S := Nat.mod_lt _ hapos
  have hmul : c2_port_a S * (c2_port_N S / c2_port_a S + 2) ≤ c2_port_a S * q :=
    Nat.mul_le_mul_left _ (by omega)
  rw [mul_add] at hmul
  omega

lemma c5_ppn_erase_replace_iff {m p : ℕ} {P T : Finset ℕ}
    (hP : c1_IsPPNSol m P) (hp : p ∈ P) (hcardP : 2 ≤ P.card)
    (hTne : T.Nonempty) (hTp : ∀ q ∈ T, Nat.Prime q) (hcardT : 2 ≤ T.card)
    (hdisj : Disjoint (P.erase p) T) :
    c1_IsPPNSol (c2_port_N (P.erase p) * c2_port_N T) ((P.erase p) ∪ T) ↔
      c2_port_N T < p * c2_port_s T ∧
      c2_port_a (P.erase p) * (p * c2_port_s T - c2_port_N T) + 1 = c2_port_s T := by
  have herase := c4_closable_port_of_ppn_erase hP hp hcardP
  rcases herase with ⟨hS, _, hclos⟩
  rw [c2_port_close_finset_iff hS hTne hTp hdisj]
  have hapos : 0 < c2_port_a (P.erase p) := c2_port_a_pos hS
  have hsT_ge : 2 ≤ c2_port_s T := by
    have h1 : T.card ≤ c2_port_s T := by
      calc
        T.card = ∑ _q ∈ T, (1 : ℕ) := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ q ∈ T, ∏ r ∈ T.erase q, r := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact Finset.one_le_prod' fun r hr => (hTp r (Finset.mem_of_mem_erase hr)).one_le
        _ = c2_port_s T := rfl
    omega
  constructor
  · intro heq
    have hlt : c2_port_N T < p * c2_port_s T := by
      have hmul : c2_port_a (P.erase p) * c2_port_N T < c2_port_a (P.erase p) * (p * c2_port_s T) := by
        calc
          c2_port_a (P.erase p) * c2_port_N T
              = c2_port_N (P.erase p) * c2_port_s T + 1 := heq
          _ < c2_port_N (P.erase p) * c2_port_s T + c2_port_s T := by omega
          _ = (c2_port_N (P.erase p) + 1) * c2_port_s T := by ring
          _ = c2_port_a (P.erase p) * p * c2_port_s T := by rw [← hclos]
          _ = c2_port_a (P.erase p) * (p * c2_port_s T) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    refine ⟨hlt, ?_⟩
    have hle : c2_port_N T ≤ p * c2_port_s T := le_of_lt hlt
    zify [hle] at heq hclos ⊢
    nlinarith
  · rintro ⟨hlt, hmul⟩
    have hle : c2_port_N T ≤ p * c2_port_s T := le_of_lt hlt
    zify [hle] at hmul hclos ⊢
    nlinarith

lemma c5_toy_port_fill_66_card4 :
    Disjoint ({2, 3, 11} : Finset ℕ) ({17, 101, 149, 3109} : Finset ℕ) ∧
    c1_IsPPNSol (c2_port_N ({2, 3, 11} : Finset ℕ) * c2_port_N ({17, 101, 149, 3109} : Finset ℕ))
      (({2, 3, 11} : Finset ℕ) ∪ {17, 101, 149, 3109}) := by
  have hdisj : Disjoint ({2, 3, 11} : Finset ℕ) ({17, 101, 149, 3109} : Finset ℕ) := by decide
  refine ⟨hdisj, ?_⟩
  have hS_N : c2_port_N ({2, 3, 11} : Finset ℕ) = 66 := by decide
  have hS_s : c2_port_s ({2, 3, 11} : Finset ℕ) = 61 := by decide
  have hS_a : c2_port_a ({2, 3, 11} : Finset ℕ) = 5 := by
    rw [c2_port_a, hS_N, hS_s]
  have hS : c2_ValidPort ({2, 3, 11} : Finset ℕ) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · rw [hS_s, hS_N]
      norm_num
  have hTne : ({17, 101, 149, 3109} : Finset ℕ).Nonempty := by simp
  have hp17 : Nat.Prime 17 := by norm_num
  have hp101 : Nat.Prime 101 := by norm_num
  have hp149 : Nat.Prime 149 := by norm_num
  have hp3109 : Nat.Prime 3109 := by norm_num
  have hTp : ∀ q ∈ ({17, 101, 149, 3109} : Finset ℕ), Nat.Prime q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hp17
    · exact hp101
    · exact hp149
    · exact hp3109
  rw [c2_port_close_finset_iff hS hTne hTp hdisj]
  have hT_N : c2_port_N ({17, 101, 149, 3109} : Finset ℕ) = 795384797 := by decide
  have hT_s : c2_port_s ({17, 101, 149, 3109} : Finset ℕ) = 60256424 := by decide
  rw [hS_a, hS_N, hT_N, hT_s]
