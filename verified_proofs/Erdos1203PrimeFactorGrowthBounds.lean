import Mathlib

/-!
# Erdős Problem #1203 — Prime-Factor Growth `F(n) = sup_k ω(n + k) · (log log k / log k)`: Self-Contained Mertens Lower/Upper Bounds & `ω(m) ≤ 4 log m / log log m` (Standalone Verified Library)

Standalone Mathlib-only formalization of **58 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche (`1h 25m`) for **Erdős Problem #1203**:

> Prove that $F(n) \to \infty$ as $n \to \infty$.

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Self-Contained Mertens Lower & Upper Bounds (`c3_harmonic_le_euler_prod`,
   `c4_mertens_lower_bound`, `c5_mertens_upper_bound`, `c4_dyadic_sum_inv_primes_le`):**
   Proves Euler-product harmonic bounds and both Mertens lower and upper bounds directly from scratch.
2. **Sharp `ω(m)` Upper Bound & `F(n)` Boundedness (`c5_card_primeFactors_le_four_div_log_log`,
   `c5_F_term_le_twelve`, `c5_F_bddAbove`).**
-/

set_option linter.unusedVariables false

lemma c2_nth_prime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

lemma c2_primorial_pos (k : ℕ) :
    0 < ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i :=
  Finset.prod_pos fun i _ => (c2_nth_prime_prime i).pos

lemma c2_primeFactors_primorial (k : ℕ) :
    (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i).primeFactors =
      (Finset.range k).image (Nat.nth Nat.Prime) := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    exact ⟨i, Finset.mem_range.mp hi,
      ((Nat.prime_dvd_prime_iff_eq hp (c2_nth_prime_prime i)).mp hpi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨c2_nth_prime_prime i, ?_, (c2_primorial_pos k).ne'⟩
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)

lemma c2_card_primeFactors_primorial (k : ℕ) :
    (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i).primeFactors.card = k := by
  rw [c2_primeFactors_primorial,
    Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,
    Finset.card_range]

lemma c2_factorial_le_prod_of_pos (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    S.card.factorial ≤ ∏ x ∈ S, x := by
  induction hn : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    simp
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M := S.max' hne
    have hM_mem : M ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc 1 M := fun x hx =>
      Finset.mem_Icc.mpr ⟨hS x hx, Finset.le_max' S x hx⟩
    have hcard_le : m + 1 ≤ M := by
      have h1 : S.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
      rw [Nat.card_Icc, hn] at h1
      omega
    have hcard_erase : (S.erase M).card = m := by
      rw [Finset.card_erase_of_mem hM_mem, hn]
      simp
    have hih : m.factorial ≤ ∏ x ∈ S.erase M, x :=
      ih (S.erase M) (fun x hx => hS x (Finset.mem_of_mem_erase hx)) hcard_erase
    rw [Nat.factorial_succ, ← Finset.mul_prod_erase S (fun x => x) hM_mem]
    exact Nat.mul_le_mul hcard_le hih

lemma c2_factorial_le_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    n.primeFactors.card.factorial ≤ n := by
  have h1 : n.primeFactors.card.factorial ≤ ∏ p ∈ n.primeFactors, p :=
    c2_factorial_le_prod_of_pos n.primeFactors fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  exact h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))

lemma c2_pow_le_factorial_add (a b : ℕ) : a ^ b ≤ (a + b).factorial := by
  induction b with
  | zero => exact Nat.factorial_pos a
  | succ b ih =>
    rw [pow_succ, Nat.add_succ, Nat.factorial_succ, mul_comm (a + b + 1)]
    exact Nat.mul_le_mul ih (by omega)

lemma c2_half_pow_half_le_factorial (m : ℕ) : (m / 2) ^ (m / 2) ≤ m.factorial :=
  (c2_pow_le_factorial_add (m / 2) (m / 2)).trans (Nat.factorial_le (by omega))

lemma c2_log_ge_one_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 ≤ Real.log (k : ℝ) := by
  have h1 : Real.exp 1 ≤ (k : ℝ) := by
    have h2 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h4 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h4

lemma c2_log_log_div_log_le_one {k : ℕ} (hk : 3 ≤ k) :
    Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) ≤ 1 := by
  have hlog : 1 ≤ Real.log (k : ℝ) := c2_log_ge_one_of_three_le hk
  have hpos : 0 < Real.log (k : ℝ) := by linarith
  rw [div_le_one hpos]
  linarith [Real.log_le_sub_one_of_pos hpos]

lemma c3_exists_shift_primeFactors_ge (n m a : ℕ) :
    ∃ k : ℕ, a + 1 ≤ k ∧ k ≤ a + ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i ∧
      m ≤ (n + k).primeFactors.card := by
  set P := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i with hP_def
  have hP_pos : 0 < P := c2_primorial_pos m
  have hrem_lt : (n + a) % P < P := Nat.mod_lt (n + a) hP_pos
  refine ⟨a + (P - (n + a) % P), by omega, by omega, ?_⟩
  have h_dvd : P ∣ n + (a + (P - (n + a) % P)) := by
    have hmod := Nat.div_add_mod (n + a) P
    have hmul : P * ((n + a) / P + 1) = P * ((n + a) / P) + P := Nat.mul_succ P ((n + a) / P)
    have heq : n + (a + (P - (n + a) % P)) = P * ((n + a) / P + 1) := by omega
    rw [heq]
    exact dvd_mul_right P _
  have h_ne : n + (a + (P - (n + a) % P)) ≠ 0 := by omega
  have h_sub : P.primeFactors ⊆ (n + (a + (P - (n + a) % P))).primeFactors :=
    Nat.primeFactors_mono h_dvd h_ne
  calc
    m = P.primeFactors.card := (c2_card_primeFactors_primorial m).symm
    _ ≤ (n + (a + (P - (n + a) % P))).primeFactors.card := Finset.card_le_card h_sub

lemma c3_toy_lcm_small_prime_barrier (M k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Icc 1 M).lcm id + k).primeFactors.filter (· ≤ M) =
      k.primeFactors.filter (· ≤ M) := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  have hk0 : k ≠ 0 := by omega
  have hsum0 : (Finset.Icc 1 M).lcm id + k ≠ 0 := by omega
  constructor
  · rintro ⟨⟨hp, hdvd, _⟩, hpM⟩
    refine ⟨⟨hp, ?_, hk0⟩, hpM⟩
    have hp_mem : p ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by have := hp.two_le; omega, hpM⟩
    have hp_lcm : p ∣ (Finset.Icc 1 M).lcm id := Finset.dvd_lcm hp_mem
    exact (Nat.dvd_add_right hp_lcm).mp hdvd
  · rintro ⟨⟨hp, hdvd, _⟩, hpM⟩
    refine ⟨⟨hp, ?_, hsum0⟩, hpM⟩
    have hp_mem : p ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by have := hp.two_le; omega, hpM⟩
    have hp_lcm : p ∣ (Finset.Icc 1 M).lcm id := Finset.dvd_lcm hp_mem
    exact dvd_add hp_lcm hdvd

lemma c3_card_multiples_shift_ge (X a p : ℕ) (hp : 0 < p) :
    X / p ≤ ((Finset.range X).filter (fun n => p ∣ n + a)).card := by
  let f : ℕ → ℕ := fun j => j * p + (p - (j * p + a) % p) % p
  have hf_maps : ∀ j ∈ Finset.range (X / p),
      f j ∈ (Finset.range X).filter (fun n => p ∣ n + a) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    have hr_lt : (p - (j * p + a) % p) % p < p := Nat.mod_lt _ hp
    have hmul_le : (j + 1) * p ≤ X :=
      le_trans (Nat.mul_le_mul_right p hj) (Nat.div_mul_le_self X p)
    have hsucc : (j + 1) * p = j * p + p := Nat.succ_mul j p
    refine ⟨by dsimp [f]; omega, ?_⟩
    have hmod_lt : (j * p + a) % p < p := Nat.mod_lt _ hp
    have hdiv := Nat.div_add_mod (j * p + a) p
    by_cases h0 : (j * p + a) % p = 0
    · have hzero : (p - (j * p + a) % p) % p = 0 := by simp [h0]
      have hfj : f j + a = p * ((j * p + a) / p) := by dsimp [f]; omega
      rw [hfj]; exact dvd_mul_right p _
    · have hlt : p - (j * p + a) % p < p := by omega
      have hmod_eq : (p - (j * p + a) % p) % p = p - (j * p + a) % p := Nat.mod_eq_of_lt hlt
      have hsucc2 : p * ((j * p + a) / p + 1) = p * ((j * p + a) / p) + p :=
        Nat.mul_succ p ((j * p + a) / p)
      have hfj : f j + a = p * ((j * p + a) / p + 1) := by dsimp [f]; omega
      rw [hfj]; exact dvd_mul_right p _
  have hf_inj : Set.InjOn f (Finset.range (X / p)) := by
    intro j₁ _ j₂ _ hEq
    have h1_lt : (p - (j₁ * p + a) % p) % p < p := Nat.mod_lt _ hp
    have h2_lt : (p - (j₂ * p + a) % p) % p < p := Nat.mod_lt _ hp
    have hdiv1 : f j₁ / p = j₁ := by
      dsimp [f]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1_lt, zero_add]
    have hdiv2 : f j₂ / p = j₂ := by
      dsimp [f]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h2_lt, zero_add]
    rw [← hdiv1, ← hdiv2, hEq]
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn f hf_maps hf_inj

lemma c3_sum_primeFactors_shift_ge (X a : ℕ) (ha : 1 ≤ a) :
    ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (X / p) ≤
      ∑ n ∈ Finset.range X, (n + a).primeFactors.card := by
  have h1 :
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          ((Finset.range X).filter (fun n => p ∣ n + a)).card ≤
        ∑ n ∈ Finset.range X, (n + a).primeFactors.card := by
    calc
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
          ((Finset.range X).filter (fun n => p ∣ n + a)).card
          = ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
              ∑ n ∈ Finset.range X, if p ∣ n + a then 1 else 0 :=
            Finset.sum_congr rfl fun p _ => Finset.card_filter _ _
      _ = ∑ n ∈ Finset.range X,
            ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, if p ∣ n + a then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ n ∈ Finset.range X,
            (((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ n + a)).card :=
            Finset.sum_congr rfl fun n _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ n ∈ Finset.range X, (n + a).primeFactors.card := by
            refine Finset.sum_le_sum fun n _ => Finset.card_le_card ?_
            intro p hp
            simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
            exact ⟨hp.1.2, hp.2, by omega⟩
  refine le_trans ?_ h1
  exact Finset.sum_le_sum fun p hp =>
    c3_card_multiples_shift_ge X a p (Finset.mem_filter.mp hp).2.pos

lemma c3_choose_two_mul_add_one_le_four_pow (k : ℕ) :
    Nat.choose (2 * k + 1) k ≤ 4 ^ k := by
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at h
    exact h
  have hsum : ∑ i ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) i = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have hpair : Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) ≤
      ∑ i ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) i := by
    have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun i => Nat.choose (2 * k + 1) i) hsub
    have hne : k ≠ k + 1 := by omega
    simpa [Finset.sum_pair hne] using hle
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', pow_mul]
    norm_num
  omega

lemma c3_prod_primes_dvd_of_forall_dvd (s : Finset ℕ) (m : ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_prime (hs p (Finset.mem_insert_of_mem hp))).mpr
          (fun h => ha (h ▸ hp))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
      (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
          (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

lemma c3_prod_primes_Ioc_dvd_choose (k : ℕ) :
    (∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p) ∣
      Nat.choose (2 * k + 1) k := by
  refine c3_prod_primes_dvd_of_forall_dvd _ _
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => ?_)
  rcases Finset.mem_filter.mp hp with ⟨hIoc, hp_prime⟩
  rcases Finset.mem_Ioc.mp hIoc with ⟨hp_gt, hp_le⟩
  have hfact : Nat.choose (2 * k + 1) k * (k.factorial * (k + 1).factorial) = (2 * k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at h
    linarith
  have hdvd_fact : p ∣ (2 * k + 1).factorial := hp_prime.dvd_factorial.mpr hp_le
  rw [← hfact] at hdvd_fact
  have hndvd1 : ¬ p ∣ k.factorial := by
    intro h
    have := hp_prime.dvd_factorial.mp h
    omega
  have hndvd2 : ¬ p ∣ (k + 1).factorial := by
    intro h
    have := hp_prime.dvd_factorial.mp h
    omega
  rcases hp_prime.dvd_mul.mp hdvd_fact with h1 | h2
  · exact h1
  · rcases hp_prime.dvd_mul.mp h2 with h3 | h4
    · exact False.elim (hndvd1 h3)
    · exact False.elim (hndvd2 h4)

lemma c3_prod_primes_Iic_le_four_pow (N : ℕ) :
    ∏ p ∈ (Finset.Iic N).filter Nat.Prime, p ≤ 4 ^ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    match N with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      by_cases heven : Even (n + 3)
      · have hnotprime : ¬ Nat.Prime (n + 3) := by
          intro hp
          rcases heven with ⟨r, hr⟩
          have hdvd : 2 ∣ n + 3 := ⟨r, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
        have heq : (Finset.Iic (n + 3)).filter Nat.Prime = (Finset.Iic (n + 2)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Iic]
          constructor
          · rintro ⟨hle, hp⟩
            refine ⟨?_, hp⟩
            by_contra hgt
            have hp_eq : p = n + 3 := by omega
            exact hnotprime (hp_eq ▸ hp)
          · rintro ⟨hle, hp⟩
            exact ⟨by omega, hp⟩
        rw [heq]
        exact le_trans (ih (n + 2) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      · rw [Nat.not_even_iff_odd] at heven
        rcases heven with ⟨k, hk⟩
        have hsplit : (Finset.Iic (2 * k + 1)).filter Nat.Prime =
            (Finset.Iic (k + 1)).filter Nat.Prime ∪
              (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
          by_cases hp : p.Prime
          · simp only [hp, and_true]
            omega
          · simp [hp]
        have hdisj : Disjoint ((Finset.Iic (k + 1)).filter Nat.Prime)
            ((Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := Finset.mem_Iic.mp (Finset.mem_filter.mp hp1).1
          have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
          omega
        rw [hk, hsplit, Finset.prod_union hdisj]
        have h1 : ∏ p ∈ (Finset.Iic (k + 1)).filter Nat.Prime, p ≤ 4 ^ (k + 1) :=
          ih (k + 1) (by omega)
        have h2 : ∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p ≤ 4 ^ k :=
          le_trans
            (Nat.le_of_dvd (Nat.choose_pos (by omega)) (c3_prod_primes_Ioc_dvd_choose k))
            (c3_choose_two_mul_add_one_le_four_pow k)
        calc
          (∏ p ∈ (Finset.Iic (k + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime, p)
              ≤ 4 ^ (k + 1) * 4 ^ k := Nat.mul_le_mul h1 h2
          _ = 4 ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega

lemma c3_primorial_le_four_pow (m : ℕ) :
    ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i ≤ 4 ^ (Nat.nth Nat.Prime m) := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have himg : ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i =
      ∏ p ∈ (Finset.range m).image (Nat.nth Nat.Prime), p := by
    rw [Finset.prod_image (fun a _ b _ h => hmono.injective h)]
  rw [himg]
  have hsub : (Finset.range m).image (Nat.nth Nat.Prime) ⊆
      (Finset.Iic (Nat.nth Nat.Prime m)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨le_of_lt (hmono (Finset.mem_range.mp hi)), c2_nth_prime_prime i⟩
  exact le_trans
    (Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
      le_trans (by norm_num) (Finset.mem_filter.mp hp).2.two_le)
    (c3_prod_primes_Iic_le_four_pow (Nat.nth Nat.Prime m))

lemma c3_card_primeFactors_lcm_split (M k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Icc 1 M).lcm id + k).primeFactors.card =
      (k.primeFactors.filter (· ≤ M)).card +
        (((Finset.Icc 1 M).lcm id + k).primeFactors.filter (fun p => M < p)).card := by
  set S := ((Finset.Icc 1 M).lcm id + k).primeFactors with hS_def
  have hunion : S.filter (· ≤ M) ∪ S.filter (fun p => M < p) = S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p ∈ S
    · simp only [hp, true_and, iff_true]
      omega
    · simp [hp]
  have hdisj : Disjoint (S.filter (· ≤ M)) (S.filter (fun p => M < p)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hcard : S.card = (S.filter (· ≤ M)).card + (S.filter (fun p => M < p)).card := by
    calc
      S.card = (S.filter (· ≤ M) ∪ S.filter (fun p => M < p)).card := by rw [hunion]
      _ = (S.filter (· ≤ M)).card + (S.filter (fun p => M < p)).card :=
          Finset.card_union_of_disjoint hdisj
  rw [hcard, hS_def, c3_toy_lcm_small_prime_barrier M k hk]

lemma c3_exists_shift_primeFactors_ge_avg (X a : ℕ) (hX : 1 ≤ X) (ha : 1 ≤ a) :
    ∃ n ∈ Finset.range X,
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (X / p) ≤ X * (n + a).primeFactors.card := by
  have hne : (Finset.range X).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨n, hn, hmax⟩ :=
    Finset.exists_max_image (Finset.range X) (fun n => (n + a).primeFactors.card) hne
  refine ⟨n, hn, ?_⟩
  calc
    ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (X / p)
        ≤ ∑ m ∈ Finset.range X, (m + a).primeFactors.card :=
          c3_sum_primeFactors_shift_ge X a ha
    _ ≤ ∑ _m ∈ Finset.range X, (n + a).primeFactors.card :=
          Finset.sum_le_sum fun m hm => hmax m hm
    _ = X * (n + a).primeFactors.card := by
          simp [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma c3_card_multiples_shift_le (X a p : ℕ) (hp : 0 < p) :
    ((Finset.range X).filter (fun n => p ∣ n + a)).card ≤ X / p + 1 := by
  have hmaps : ∀ n ∈ (Finset.range X).filter (fun n => p ∣ n + a),
      n / p ∈ Finset.range (X / p + 1) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_range]
    have hle : n / p ≤ X / p := Nat.div_le_div_right (le_of_lt hn.1)
    omega
  have hinj : Set.InjOn (fun n => n / p)
      ((Finset.range X).filter (fun n => p ∣ n + a)) := by
    intro n₁ hn₁ n₂ hn₂ hEq
    dsimp only at hEq
    have h1 : p ∣ n₁ + a := (Finset.mem_filter.mp hn₁).2
    have h2 : p ∣ n₂ + a := (Finset.mem_filter.mp hn₂).2
    have hm1 : n₁ % p < p := Nat.mod_lt n₁ hp
    have hm2 : n₂ % p < p := Nat.mod_lt n₂ hp
    have hd1 := Nat.div_add_mod n₁ p
    have hd2 := Nat.div_add_mod n₂ p
    have hmul : p * (n₁ / p) = p * (n₂ / p) := congrArg (p * ·) hEq
    rcases h1 with ⟨c₁, hc₁⟩
    rcases h2 with ⟨c₂, hc₂⟩
    have hdiff : n₁ % p = n₂ % p := by
      by_cases hle : n₁ % p ≤ n₂ % p
      · have hsub : n₂ % p - n₁ % p = p * (c₂ - c₁) := by
          have : p * c₂ - p * c₁ = p * (c₂ - c₁) := (Nat.mul_sub_left_distrib p c₂ c₁).symm
          omega
        by_cases hc : c₂ - c₁ = 0
        · rw [hc, mul_zero] at hsub; omega
        · have : p ≤ p * (c₂ - c₁) := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
          omega
      · have hsub : n₁ % p - n₂ % p = p * (c₁ - c₂) := by
          have : p * c₁ - p * c₂ = p * (c₁ - c₂) := (Nat.mul_sub_left_distrib p c₁ c₂).symm
          omega
        by_cases hc : c₁ - c₂ = 0
        · rw [hc, mul_zero] at hsub; omega
        · have : p ≤ p * (c₁ - c₂) := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
          omega
    omega
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn (fun n => n / p) hmaps hinj

lemma c3_sum_primeFactors_filter_eq (X a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card =
      ∑ p ∈ S.filter Nat.Prime, ((Finset.range X).filter (fun n => p ∣ n + a)).card := by
  calc
    ∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card
        = ∑ n ∈ Finset.range X,
            ((S.filter Nat.Prime).filter (fun p => p ∣ n + a)).card := by
          refine Finset.sum_congr rfl fun n _ => congrArg Finset.card ?_
          ext p
          simp only [Finset.mem_filter, Nat.mem_primeFactors]
          constructor
          · rintro ⟨⟨hp, hdvd, _⟩, hpS⟩
            exact ⟨⟨hpS, hp⟩, hdvd⟩
          · rintro ⟨⟨hpS, hp⟩, hdvd⟩
            exact ⟨⟨hp, hdvd, by omega⟩, hpS⟩
    _ = ∑ n ∈ Finset.range X,
          ∑ p ∈ S.filter Nat.Prime, if p ∣ n + a then 1 else 0 :=
          Finset.sum_congr rfl fun n _ => Finset.card_filter _ _
    _ = ∑ p ∈ S.filter Nat.Prime,
          ∑ n ∈ Finset.range X, if p ∣ n + a then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ S.filter Nat.Prime, ((Finset.range X).filter (fun n => p ∣ n + a)).card :=
          Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm

lemma c3_sum_primeFactors_filter_ge (X a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) :
    ∑ p ∈ S.filter Nat.Prime, (X / p) ≤
      ∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card := by
  rw [c3_sum_primeFactors_filter_eq X a S ha]
  exact Finset.sum_le_sum fun p hp =>
    c3_card_multiples_shift_ge X a p (Finset.mem_filter.mp hp).2.pos

lemma c3_sum_primeFactors_filter_le (X a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card ≤
      ∑ p ∈ S.filter Nat.Prime, (X / p + 1) := by
  rw [c3_sum_primeFactors_filter_eq X a S ha]
  exact Finset.sum_le_sum fun p hp =>
    c3_card_multiples_shift_le X a p (Finset.mem_filter.mp hp).2.pos

lemma c3_sum_sq_primeFactors_filter_eq (X a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card ^ 2 =
      ∑ p ∈ S.filter Nat.Prime, ∑ q ∈ S.filter Nat.Prime,
        ((Finset.range X).filter (fun n => p ∣ n + a ∧ q ∣ n + a)).card := by
  have hcard : ∀ n ∈ Finset.range X,
      ((n + a).primeFactors.filter (· ∈ S)).card =
        ∑ p ∈ S.filter Nat.Prime, if p ∣ n + a then 1 else 0 := by
    intro n _
    rw [← Finset.card_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hpS⟩
      exact ⟨⟨hpS, hp⟩, hdvd⟩
    · rintro ⟨⟨hpS, hp⟩, hdvd⟩
      exact ⟨⟨hp, hdvd, by omega⟩, hpS⟩
  calc
    ∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card ^ 2
        = ∑ n ∈ Finset.range X,
            (∑ p ∈ S.filter Nat.Prime, if p ∣ n + a then 1 else 0) *
              (∑ q ∈ S.filter Nat.Prime, if q ∣ n + a then 1 else 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [sq, hcard n hn]
    _ = ∑ n ∈ Finset.range X,
          ∑ p ∈ S.filter Nat.Prime, ∑ q ∈ S.filter Nat.Prime,
            if p ∣ n + a ∧ q ∣ n + a then 1 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          by_cases hp : p ∣ n + a <;> by_cases hq : q ∣ n + a <;> simp [hp, hq]
    _ = ∑ p ∈ S.filter Nat.Prime, ∑ n ∈ Finset.range X,
          ∑ q ∈ S.filter Nat.Prime, if p ∣ n + a ∧ q ∣ n + a then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ S.filter Nat.Prime, ∑ q ∈ S.filter Nat.Prime,
          ∑ n ∈ Finset.range X, if p ∣ n + a ∧ q ∣ n + a then 1 else 0 :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p ∈ S.filter Nat.Prime, ∑ q ∈ S.filter Nat.Prime,
          ((Finset.range X).filter (fun n => p ∣ n + a ∧ q ∣ n + a)).card :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            (Finset.card_filter _ _).symm

lemma c3_sum_sq_primeFactors_filter_le (X a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card ^ 2 ≤
      ∑ p ∈ S.filter Nat.Prime, (X / p + 1) +
        ∑ p ∈ S.filter Nat.Prime, ∑ q ∈ (S.filter Nat.Prime).erase p, (X / (p * q) + 1) := by
  rw [c3_sum_sq_primeFactors_filter_eq X a S ha]
  have hsplit :
      ∑ p ∈ S.filter Nat.Prime, ∑ q ∈ S.filter Nat.Prime,
          ((Finset.range X).filter (fun n => p ∣ n + a ∧ q ∣ n + a)).card =
        ∑ p ∈ S.filter Nat.Prime,
          (((Finset.range X).filter (fun n => p ∣ n + a ∧ p ∣ n + a)).card +
            ∑ q ∈ (S.filter Nat.Prime).erase p,
              ((Finset.range X).filter (fun n => p ∣ n + a ∧ q ∣ n + a)).card) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    exact (Finset.add_sum_erase (S.filter Nat.Prime)
      (fun q => ((Finset.range X).filter (fun n => p ∣ n + a ∧ q ∣ n + a)).card) hp).symm
  rw [hsplit, Finset.sum_add_distrib]
  refine Nat.add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun p hp => ?_
    have hfilt : (Finset.range X).filter (fun n => p ∣ n + a ∧ p ∣ n + a) =
        (Finset.range X).filter (fun n => p ∣ n + a) := by
      ext n; simp
    rw [hfilt]
    exact c3_card_multiples_shift_le X a p (Finset.mem_filter.mp hp).2.pos
  · refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hq_prime : q.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
    have hpq_ne : p ≠ q := Ne.symm (Finset.ne_of_mem_erase hq)
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq_ne
    have hfilt : (Finset.range X).filter (fun n => p ∣ n + a ∧ q ∣ n + a) =
        (Finset.range X).filter (fun n => p * q ∣ n + a) := by
      ext n
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hn, hp_d, hq_d⟩
        exact ⟨hn, hcop.mul_dvd_of_dvd_of_dvd hp_d hq_d⟩
      · rintro ⟨hn, hpq_d⟩
        exact ⟨hn, dvd_of_mul_right_dvd hpq_d, dvd_of_mul_left_dvd hpq_d⟩
    rw [hfilt]
    exact c3_card_multiples_shift_le X a (p * q) (Nat.mul_pos hp_prime.pos hq_prime.pos)

lemma c3_exists_shift_primeFactors_le_four_pow (n m a : ℕ) :
    ∃ k : ℕ, a + 1 ≤ k ∧ k ≤ a + 4 ^ (Nat.nth Nat.Prime m) ∧
      m ≤ (n + k).primeFactors.card := by
  obtain ⟨k, hk_lo, hk_hi, hcard⟩ := c3_exists_shift_primeFactors_ge n m a
  exact ⟨k, hk_lo, le_trans hk_hi (Nat.add_le_add_left (c3_primorial_le_four_pow m) a), hcard⟩

lemma c3_two_pow_card_primeFactors_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n := by
  have hprod_ge : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by
        rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  exact le_trans hprod_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))

lemma c3_nat_div_le_real_div (X p : ℕ) (hp : 0 < p) :
    ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [le_div_iff₀ hp_pos]
  have h : (X / p) * p ≤ X := Nat.div_mul_le_self X p
  exact_mod_cast h

lemma c3_nat_div_ge_real_div_sub_one (X p : ℕ) (hp : 0 < p) :
    (X : ℝ) / (p : ℝ) - 1 ≤ ((X / p : ℕ) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hmod : X % p < p := Nat.mod_lt X hp
  have hdiv : p * (X / p) + X % p = X := Nat.div_add_mod X p
  have hle : X ≤ p * (X / p) + p := by omega
  have hleR : (X : ℝ) ≤ (p : ℝ) * ((X / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast hle
  have hdiv_le : (X : ℝ) / (p : ℝ) ≤ ((X / p : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hp_pos]
    linarith
  linarith

lemma c3_turan_kubilius_variance_le (X a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Finset.range X,
        ((((n + a).primeFactors.filter (· ∈ S)).card : ℝ) -
          ∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
      (X : ℝ) * (∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        ((S.filter Nat.Prime).card : ℝ) *
          (1 + ((S.filter Nat.Prime).card : ℝ) +
            2 * (∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / (p : ℝ))) := by
  set P := S.filter Nat.Prime with hP_def
  set A : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ) with hA_def
  set f : ℕ → ℝ := fun n => (((n + a).primeFactors.filter (· ∈ S)).card : ℝ) with hf_def
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun p _ => by positivity
  have hexpand :
      ∑ n ∈ Finset.range X, (f n - A) ^ 2 =
        (∑ n ∈ Finset.range X, (f n) ^ 2) -
          2 * A * (∑ n ∈ Finset.range X, f n) + (X : ℝ) * A ^ 2 := by
    have h1 : ∑ n ∈ Finset.range X, (f n - A) ^ 2 =
        ∑ n ∈ Finset.range X, ((f n) ^ 2 - 2 * A * f n + A ^ 2) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfirst_nat : ∑ p ∈ P, (X / p) ≤ ∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card :=
    c3_sum_primeFactors_filter_ge X a S ha
  have hfirst_R : ∑ p ∈ P, ((X / p : ℕ) : ℝ) ≤ ∑ n ∈ Finset.range X, f n := by
    have hcast : ((∑ p ∈ P, (X / p) : ℕ) : ℝ) ≤
        ((∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card : ℕ) : ℝ) := by
      exact_mod_cast hfirst_nat
    simpa [f, Nat.cast_sum] using hcast
  have hfirst_lb : (X : ℝ) * A - (P.card : ℝ) ≤ ∑ p ∈ P, ((X / p : ℕ) : ℝ) := by
    calc
      (X : ℝ) * A - (P.card : ℝ)
          = ∑ p ∈ P, ((X : ℝ) / (p : ℝ) - 1) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hA_def,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ P, ((X / p : ℕ) : ℝ) :=
            Finset.sum_le_sum fun p hp =>
              c3_nat_div_ge_real_div_sub_one X p (Finset.mem_filter.mp hp).2.pos
  have hfirst : (X : ℝ) * A - (P.card : ℝ) ≤ ∑ n ∈ Finset.range X, f n :=
    le_trans hfirst_lb hfirst_R
  have hsec_nat := c3_sum_sq_primeFactors_filter_le X a S ha
  have hsec_R :
      ∑ n ∈ Finset.range X, (f n) ^ 2 ≤
        (∑ p ∈ P, (((X / p : ℕ) : ℝ) + 1)) +
          ∑ p ∈ P, ∑ q ∈ P.erase p, (((X / (p * q) : ℕ) : ℝ) + 1) := by
    have hcast :
        ((∑ n ∈ Finset.range X, ((n + a).primeFactors.filter (· ∈ S)).card ^ 2 : ℕ) : ℝ) ≤
          ((∑ p ∈ P, (X / p + 1) +
            ∑ p ∈ P, ∑ q ∈ P.erase p, (X / (p * q) + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsec_nat
    simpa [f, Nat.cast_add, Nat.cast_sum, Nat.cast_pow] using hcast
  have hdiag : ∑ p ∈ P, (((X / p : ℕ) : ℝ) + 1) ≤ (X : ℝ) * A + (P.card : ℝ) := by
    calc
      ∑ p ∈ P, (((X / p : ℕ) : ℝ) + 1)
          ≤ ∑ p ∈ P, ((X : ℝ) / (p : ℝ) + 1) :=
            Finset.sum_le_sum fun p hp => by
              linarith [c3_nat_div_le_real_div X p (Finset.mem_filter.mp hp).2.pos]
      _ = (X : ℝ) * A + (P.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hA_def,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p _ => by ring
  have hoff :
      ∑ p ∈ P, ∑ q ∈ P.erase p, (((X / (p * q) : ℕ) : ℝ) + 1) ≤
        (X : ℝ) * A ^ 2 + (P.card : ℝ) ^ 2 := by
    have h1 :
        ∑ p ∈ P, ∑ q ∈ P.erase p, (((X / (p * q) : ℕ) : ℝ) + 1) ≤
          ∑ p ∈ P, ∑ q ∈ P.erase p, ((X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) := by
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
      have hq_pos : 0 < q := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.pos
      have hle := c3_nat_div_le_real_div X (p * q) (Nat.mul_pos hp_pos hq_pos)
      rw [Nat.cast_mul] at hle
      linarith
    have h2 :
        ∑ p ∈ P, ∑ q ∈ P.erase p, ((X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) ≤
          ∑ p ∈ P, ∑ q ∈ P, ((X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) :=
      Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p P) fun q _ _ => by positivity
    have h3 :
        ∑ p ∈ P, ∑ q ∈ P, ((X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) =
          (X : ℝ) * A ^ 2 + (P.card : ℝ) ^ 2 := by
      have hprod :
          ∑ p ∈ P, ∑ q ∈ P, (X : ℝ) / ((p : ℝ) * (q : ℝ)) = (X : ℝ) * A ^ 2 := by
        rw [hA_def, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      have hones : ∑ p ∈ P, ∑ _q ∈ P, (1 : ℝ) = (P.card : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, sq]
      simp_rw [Finset.sum_add_distrib]
      rw [hprod, hones]
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have h2A : 2 * A * ((X : ℝ) * A - (P.card : ℝ)) ≤ 2 * A * (∑ n ∈ Finset.range X, f n) :=
    mul_le_mul_of_nonneg_left hfirst (by linarith)
  rw [hexpand]
  linarith

lemma c3_card_turan_kubilius_deviation_le (X a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    Δ ^ 2 *
        (((Finset.range X).filter (fun n =>
          Δ ≤ |(((n + a).primeFactors.filter (· ∈ S)).card : ℝ) -
            ∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / (p : ℝ)|)).card : ℝ) ≤
      (X : ℝ) * (∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        ((S.filter Nat.Prime).card : ℝ) *
          (1 + ((S.filter Nat.Prime).card : ℝ) +
            2 * (∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / (p : ℝ))) := by
  set A : ℝ := ∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  set T := (Finset.range X).filter (fun n =>
    Δ ≤ |(((n + a).primeFactors.filter (· ∈ S)).card : ℝ) - A|)
  have h1 :
      Δ ^ 2 * (T.card : ℝ) ≤
        ∑ n ∈ T, ((((n + a).primeFactors.filter (· ∈ S)).card : ℝ) - A) ^ 2 := by
    calc
      Δ ^ 2 * (T.card : ℝ) = ∑ _n ∈ T, Δ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ T, ((((n + a).primeFactors.filter (· ∈ S)).card : ℝ) - A) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hle : Δ ≤ |(((n + a).primeFactors.filter (· ∈ S)).card : ℝ) - A| :=
          (Finset.mem_filter.mp hn).2
        have hsq : Δ ^ 2 ≤ |(((n + a).primeFactors.filter (· ∈ S)).card : ℝ) - A| ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg ((((n + a).primeFactors.filter (· ∈ S)).card : ℝ) - A)]) hle
        simpa [sq_abs] using hsq
  have h2 :
      ∑ n ∈ T, ((((n + a).primeFactors.filter (· ∈ S)).card : ℝ) - A) ^ 2 ≤
        ∑ n ∈ Finset.range X, ((((n + a).primeFactors.filter (· ∈ S)).card : ℝ) - A) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  exact le_trans (le_trans h1 h2) (c3_turan_kubilius_variance_le X a S ha)

lemma c3_card_primeFactors_mul_log_two_le_log {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by
    exact_mod_cast c3_two_pow_card_primeFactors_le hn
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card := by positivity
  have hlog := Real.log_le_log hpos hpow
  simpa [Real.log_pow] using hlog

lemma c3_log_primorial_le (m : ℕ) :
    Real.log ((∏ i ∈ Finset.range m, Nat.nth Nat.Prime i : ℕ) : ℝ) ≤
      (Nat.nth Nat.Prime m : ℝ) * Real.log 4 := by
  have hpos : (0 : ℝ) < ((∏ i ∈ Finset.range m, Nat.nth Nat.Prime i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (c2_primorial_pos m)
  have hle : ((∏ i ∈ Finset.range m, Nat.nth Nat.Prime i : ℕ) : ℝ) ≤
      (4 : ℝ) ^ (Nat.nth Nat.Prime m) := by
    exact_mod_cast c3_primorial_le_four_pow m
  have hlog := Real.log_le_log hpos hle
  simpa [Real.log_pow] using hlog

lemma c3_factorial_small_primeFactors_lcm_le (M k : ℕ) (hk : 1 ≤ k) :
    (((Finset.Icc 1 M).lcm id + k).primeFactors.filter (· ≤ M)).card.factorial ≤ k := by
  rw [c3_toy_lcm_small_prime_barrier M k hk]
  have hcard : (k.primeFactors.filter (· ≤ M)).card ≤ k.primeFactors.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact le_trans (Nat.factorial_le hcard) (c2_factorial_le_of_ne_zero (by omega))

lemma c3_pow_card_primeFactors_gt_le {n : ℕ} (M : ℕ) (hn : n ≠ 0) :
    (M + 1) ^ (n.primeFactors.filter (fun p => M < p)).card ≤ n := by
  have h1 : (M + 1) ^ (n.primeFactors.filter (fun p => M < p)).card ≤
      ∏ p ∈ n.primeFactors.filter (fun p => M < p), p := by
    calc
      (M + 1) ^ (n.primeFactors.filter (fun p => M < p)).card
          = ∏ _p ∈ n.primeFactors.filter (fun p => M < p), (M + 1) := by
            rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors.filter (fun p => M < p), p :=
            Finset.prod_le_prod fun p hp => by
              have hlt : M < p := (Finset.mem_filter.mp hp).2
              omega
  have h2 : ∏ p ∈ n.primeFactors.filter (fun p => M < p), p ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
      le_trans (by norm_num) (Nat.prime_of_mem_primeFactors hp).two_le
  exact le_trans (le_trans h1 h2)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))

lemma c3_card_primeFactors_gt_mul_log_le {n : ℕ} (M : ℕ) (hn : n ≠ 0) :
    ((n.primeFactors.filter (fun p => M < p)).card : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) ≤
      Real.log (n : ℝ) := by
  have hpow : ((M + 1 : ℕ) : ℝ) ^ (n.primeFactors.filter (fun p => M < p)).card ≤ (n : ℝ) := by
    exact_mod_cast c3_pow_card_primeFactors_gt_le M hn
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) ^ (n.primeFactors.filter (fun p => M < p)).card := by
    positivity
  have hlog := Real.log_le_log hpos hpow
  simpa [Real.log_pow] using hlog

lemma c3_nth_prime_ge_add_two (i : ℕ) : i + 2 ≤ Nat.nth Nat.Prime i := by
  induction i with
  | zero =>
    have h2 := (c2_nth_prime_prime 0).two_le
    omega
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    omega

lemma c3_log_add_one_le_harmonic (X : ℕ) :
    Real.log ((X + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ) := by
  induction X with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (ne_of_gt hk2_pos) (ne_of_gt hk1_pos)]
      have hdiv_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        div_pos hk2_pos hk1_pos
      have hle := Real.log_le_sub_one_of_pos hdiv_pos
      have heq : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [ne_of_gt hk1_pos]
        ring
      linarith
    linarith

lemma c3_geom_sum_inv_le (p N : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.range N, ((1 : ℝ) / (p : ℝ)) ^ k ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one hp_pos]
    exact_mod_cast (show 1 < p by omega)
  have hr_ne : (1 : ℝ) / (p : ℝ) ≠ 1 := ne_of_lt hr_lt
  have h1r_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := sub_pos.mpr hr_lt
  rw [geom_sum_eq hr_ne]
  have hpow_nonneg : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ N := by positivity
  have hneg : ((1 : ℝ) / (p : ℝ)) ^ N - 1 = -(1 - ((1 : ℝ) / (p : ℝ)) ^ N) := by ring
  have hneg2 : (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) := by ring
  rw [hneg, hneg2, neg_div_neg_eq, div_le_iff₀ h1r_pos]
  rw [inv_mul_cancel₀ (ne_of_gt h1r_pos)]
  linarith

lemma c3_harmonic_smooth_le_euler_prod (X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.primeFactors ⊆ P), (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 X).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_singleton]
      have hpf : m.primeFactors = ∅ := Finset.subset_empty.mp hm.2
      by_contra hm1
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, by omega⟩
      rw [hpf] at hmem
      exact Finset.notMem_empty q hmem
    have hle :
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.primeFactors ⊆ ∅), (1 : ℝ) / (m : ℝ) ≤
          ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by positivity
    simpa using hle
  | @insert p P hp_notmem ih =>
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_notmem]
    set S_ins := (Finset.Icc 1 X).filter (fun m => m.primeFactors ⊆ insert p P)
    set S_P := (Finset.Icc 1 X).filter (fun m => m.primeFactors ⊆ P)
    let g : ℕ → ℕ × ℕ := fun m => (m.factorization p, m / p ^ (m.factorization p))
    have hg_maps : ∀ m ∈ S_ins, g m ∈ Finset.range (X + 1) ×ˢ S_P := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm with ⟨⟨hm1, hmX⟩, hmpf⟩
      have hm0 : m ≠ 0 := by omega
      set k := m.factorization p
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hpk_le : p ^ k ≤ m := Nat.le_of_dvd (by omega) hpk_dvd
      have hk_lt : k < X + 1 := by
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_prime.two_le k
        omega
      set r := m / p ^ k
      have hr_mul : p ^ k * r = m := Nat.mul_div_cancel' hpk_dvd
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 => by
        rw [hr0, mul_zero] at hr_mul
        omega
      have hrX : r ≤ X := le_trans (Nat.div_le_self m (p ^ k)) hmX
      have hr_pf : r.primeFactors ⊆ P := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        rcases hq with ⟨hq_prime, hq_dvd, _⟩
        have hq_dvd_m : q ∣ m := by
          rw [← hr_mul]; exact dvd_mul_of_dvd_right hq_dvd (p ^ k)
        have hq_in : q ∈ insert p P := hmpf (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, hm0⟩)
        rcases Finset.mem_insert.mp hq_in with hqp | hqP
        · exfalso
          rw [hqp] at hq_dvd
          have hpk1_dvd : p ^ (k + 1) ∣ m := by
            rw [pow_succ, ← hr_mul]
            exact mul_dvd_mul_left (p ^ k) hq_dvd
          have hle_k : k + 1 ≤ m.factorization p :=
            (hp_prime.pow_dvd_iff_le_factorization hm0).mp hpk1_dvd
          omega
        · exact hqP
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrX⟩, hr_pf⟩⟩
    have hg_inj : Set.InjOn g S_ins := by
      intro m₁ _ m₂ _ hEq
      have h1 : p ^ (m₁.factorization p) * (m₁ / p ^ (m₁.factorization p)) = m₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ p)
      have h2 : p ^ (m₂.factorization p) * (m₂ / p ^ (m₂.factorization p)) = m₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ p)
      have hfst : m₁.factorization p = m₂.factorization p := congrArg Prod.fst hEq
      have hsnd : m₁ / p ^ (m₁.factorization p) = m₂ / p ^ (m₂.factorization p) :=
        congrArg Prod.snd hEq
      rw [← h1, ← h2, hsnd, hfst]
    have hsum_img :
        ∑ m ∈ S_ins, (1 : ℝ) / (m : ℝ) =
          ∑ x ∈ S_ins.image g, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
      rw [Finset.sum_image hg_inj]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmul : p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hmulR : ((p : ℝ) ^ (m.factorization p)) * ((m / p ^ (m.factorization p) : ℕ) : ℝ) =
          (m : ℝ) := by
        exact_mod_cast hmul
      dsimp [g]
      rw [← hmulR, one_div_pow, one_div, one_div, one_div, mul_inv]
    have hsub_img : S_ins.image g ⊆ Finset.range (X + 1) ×ˢ S_P := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact hg_maps m hm
    have hle1 :
        ∑ x ∈ S_ins.image g, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) ≤
          ∑ x ∈ Finset.range (X + 1) ×ˢ S_P, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity
    have hprod_eq :
        ∑ x ∈ Finset.range (X + 1) ×ˢ S_P, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) =
          (∑ k ∈ Finset.range (X + 1), ((1 : ℝ) / (p : ℝ)) ^ k) *
            (∑ r ∈ S_P, (1 : ℝ) / (r : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have hgeom := c3_geom_sum_inv_le p (X + 1) hp_prime.two_le
    have hih := ih hP'
    have hgeom_nonneg : 0 ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one hp_pos]; exact_mod_cast (show 1 < p by have := hp_prime.two_le; omega)
      exact inv_nonneg.mpr (le_of_lt (sub_pos.mpr hr_lt))
    have hSP_nonneg : 0 ≤ ∑ r ∈ S_P, (1 : ℝ) / (r : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc
      ∑ m ∈ S_ins, (1 : ℝ) / (m : ℝ)
          = ∑ x ∈ S_ins.image g, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := hsum_img
      _ ≤ (∑ k ∈ Finset.range (X + 1), ((1 : ℝ) / (p : ℝ)) ^ k) *
            (∑ r ∈ S_P, (1 : ℝ) / (r : ℝ)) := by rw [← hprod_eq]; exact hle1
      _ ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ * (∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ))⁻¹) :=
            mul_le_mul hgeom hih hSP_nonneg hgeom_nonneg

lemma c3_harmonic_le_euler_prod (X : ℕ) :
    ∑ m ∈ Finset.Icc 1 X, (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ (Finset.Iic X).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  have hfilt : (Finset.Icc 1 X).filter
      (fun m => m.primeFactors ⊆ (Finset.Iic X).filter Nat.Prime) = Finset.Icc 1 X := by
    rw [Finset.filter_eq_self]
    intro m hm p hp
    rw [Finset.mem_Icc] at hm
    rw [Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨le_trans (Nat.le_of_dvd (by omega) hp.2.1) hm.2, hp.1⟩
  simpa [hfilt] using
    c3_harmonic_smooth_le_euler_prod X ((Finset.Iic X).filter Nat.Prime)
      (fun p hp => (Finset.mem_filter.mp hp).2)

lemma c3_sum_inv_mul_pred_le_one (X : ℕ) :
    ∑ p ∈ (Finset.Iic X).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hsub : (Finset.Iic X).filter Nat.Prime ⊆ Finset.Icc 2 X := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIic, hp_prime⟩
    exact Finset.mem_Icc.mpr ⟨hp_prime.two_le, Finset.mem_Iic.mp hIic⟩
  have hle1 :
      ∑ p ∈ (Finset.Iic X).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ n ∈ Finset.Icc 2 X, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    exact div_nonneg zero_le_one (le_of_lt hpos)
  have htele : ∀ N : ℕ, ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp only [Finset.mem_Icc]; omega
        have hexact : ∀ m : ℕ, 1 ≤ m →
            ∑ n ∈ Finset.Icc 2 m, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - (1 : ℝ) / (m : ℝ) := by
          intro m hm
          induction m with
          | zero => omega
          | succ j ihj =>
            by_cases hj : j = 0
            · subst hj; simp
            · have hIcc' : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnotmem' : j + 1 ∉ Finset.Icc 2 j := by simp only [Finset.mem_Icc]; omega
              rw [hIcc', Finset.sum_insert hnotmem', ihj (by omega)]
              have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
              have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
              push_cast
              field_simp [ne_of_gt hj_pos, ne_of_gt hj1_pos]
              ring
        rw [hexact (k + 1) (by omega)]
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        linarith [div_pos zero_lt_one hk1_pos]
  exact le_trans hle1 (htele X)

lemma c3_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  suffices h : 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg hfa hih.1, mul_le_mul hfga hih.2 hih.1 (le_trans hfa hfga)⟩

lemma c4_inv_one_sub_inv_le_exp {p : ℕ} (hp : 2 ≤ p) :
    (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
      Real.exp ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have h_eq : (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
      ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) + 1 := by
    field_simp
    ring
  rw [h_eq]
  exact Real.add_one_le_exp _

lemma c4_mertens_lower_bound (X : ℕ) (hX : 2 ≤ X) :
    Real.log (Real.log ((X + 1 : ℕ) : ℝ)) - 1 ≤
      ∑ p ∈ (Finset.Iic X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  set P := (Finset.Iic X).filter Nat.Prime
  have h1 : Real.log ((X + 1 : ℕ) : ℝ) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
    (c3_log_add_one_le_harmonic X).trans (c3_harmonic_le_euler_prod X)
  have h2 : ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
      ∏ p ∈ P, Real.exp ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    apply c3_prod_le_prod_nonneg
    · intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hlt : (1 : ℝ) / (p : ℝ) < 1 := by
        rw [div_lt_one hp_pos]
        exact_mod_cast (show 1 < p by omega)
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      exact c4_inv_one_sub_inv_le_exp (Finset.mem_filter.mp hp).2.two_le
  have h3 : Real.log ((X + 1 : ℕ) : ℝ) ≤
      Real.exp (∑ p ∈ P, ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    exact h1.trans h2
  have hlog_pos : 0 < Real.log ((X + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) < ((X + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < X + 1 by omega)
    exact Real.log_pos this
  have h4 : Real.log (Real.log ((X + 1 : ℕ) : ℝ)) ≤
      ∑ p ∈ P, ((1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have := Real.log_le_log hlog_pos h3
    rwa [Real.log_exp] at this
  rw [Finset.sum_add_distrib] at h4
  have h5 := c3_sum_inv_mul_pred_le_one X
  linarith

lemma c4_dyadic_primes_card_le (k : ℕ) (hk : 1 ≤ k) :
    k * (((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card) ≤ 4 * 2 ^ k := by
  set P := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have h1 : (2 ^ k) ^ P.card ≤ ∏ p ∈ P, p := by
    calc (2 ^ k) ^ P.card = ∏ _p ∈ P, (2 ^ k) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := by
        apply Finset.prod_le_prod'
        intro p hp
        exact le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have h2 : ∏ p ∈ P, p ≤ ∏ p ∈ (Finset.Iic (2 ^ (k + 1))).filter Nat.Prime, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Finset.mem_Ioc.mp hIoc).2, hpr⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_le
  have h3 : ∏ p ∈ (Finset.Iic (2 ^ (k + 1))).filter Nat.Prime, p ≤ 4 ^ (2 ^ (k + 1)) :=
    c3_prod_primes_Iic_le_four_pow (2 ^ (k + 1))
  have h4 : 2 ^ (k * P.card) ≤ 2 ^ (4 * 2 ^ k) := by
    have h4a : (2 ^ k) ^ P.card = 2 ^ (k * P.card) := by rw [← pow_mul]
    have h4b : 4 ^ (2 ^ (k + 1)) = 2 ^ (4 * 2 ^ k) := by
      have h4eq : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4eq, ← pow_mul, pow_succ]
      ring_nf
    linarith [h1.trans (h2.trans h3)]
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h4

lemma c4_inv_nat_le_log_sub {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have h_eq : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - (1 : ℝ) / (k : ℝ) := by
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hsub]
    field_simp
  have h_exp : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp (-(1 : ℝ) / (k : ℝ)) := by
    rw [h_eq]
    have h1 := Real.add_one_le_exp (-(1 : ℝ) / (k : ℝ))
    have h2 : -(1 : ℝ) / (k : ℝ) + 1 = 1 - (1 : ℝ) / (k : ℝ) := by ring
    linarith
  have h_log : Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ≤ -(1 : ℝ) / (k : ℝ) := by
    have h1 := Real.log_le_log (div_pos hk1_pos hk_pos) h_exp
    rwa [Real.log_exp] at h1
  rw [Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)] at h_log
  have hneg : -(1 : ℝ) / (k : ℝ) = -((1 : ℝ) / (k : ℝ)) := by ring
  linarith

lemma c4_harmonic_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep := c4_inv_nat_le_log_sub (k := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    linarith

lemma c4_dyadic_sum_inv_primes_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 / (k : ℝ) := by
  set P := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have h1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ P, (1 : ℝ) / (2 ^ k : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hlt : 2 ^ k < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hle : (2 ^ k : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hlt
    exact one_div_le_one_div_of_le h2k_pos hle
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hcard_nat := c4_dyadic_primes_card_le k hk
  have hcard : (k : ℝ) * (P.card : ℝ) ≤ 4 * (2 ^ k : ℝ) := by exact_mod_cast hcard_nat
  have h2 : (P.card : ℝ) * (1 / (2 ^ k : ℝ)) ≤ 4 / (k : ℝ) := by
    rw [mul_one_div, div_le_div_iff₀ h2k_pos hk_pos]
    linarith
  exact h1.trans h2

lemma c4_sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg (fun a _ => hf a)
      linarith
    linarith

lemma c5_card_primeFactors_le_four_div_log_log (m : ℕ) (hm : 3 ≤ m) :
    (m.primeFactors.card : ℝ) ≤
      4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) + 4 := by
  set L := Real.log (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hL_gt_one : 1 < L := by
    have hexp : Real.exp 1 < (m : ℝ) := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at hlog
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt_one
  by_contra hlt
  push Not at hlt
  set w := m.primeFactors.card
  set h := w / 2
  have hw_le : w ≤ 2 * h + 1 := by omega
  have h_gt : 2 * L / Real.log L < (h : ℝ) := by
    have h1 : (w : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast hw_le
    have h42 : 4 * L / Real.log L = 2 * (2 * L / Real.log L) := by ring
    linarith
  have h_pos : (0 : ℝ) < (h : ℝ) := lt_trans (by positivity) h_gt
  have hsplit : w = (m.primeFactors.filter (· ≤ h)).card + (m.primeFactors.filter (fun p => h < p)).card := by
    have hdisj : Disjoint (m.primeFactors.filter (· ≤ h)) (m.primeFactors.filter (fun p => h < p)) := by
      rw [Finset.disjoint_filter]
      intro x _ hx1 hx2
      omega
    have hunion : m.primeFactors.filter (· ≤ h) ∪ m.primeFactors.filter (fun p => h < p) = m.primeFactors := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hxh : x ≤ h
        · exact Or.inl ⟨hx, hxh⟩
        · exact Or.inr ⟨hx, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsmall : (m.primeFactors.filter (· ≤ h)).card ≤ h := by
    have hsub : m.primeFactors.filter (· ≤ h) ⊆ Finset.Icc 1 h := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp.1), hp.2⟩
    calc (m.primeFactors.filter (· ≤ h)).card ≤ (Finset.Icc 1 h).card := Finset.card_le_card hsub
      _ = h := by simp
  have hlarge : h ≤ (m.primeFactors.filter (fun p => h < p)).card := by omega
  have hprod : (h : ℝ) * Real.log ((h + 1 : ℕ) : ℝ) ≤ L := by
    have h1 := c3_card_primeFactors_gt_mul_log_le (n := m) h (by omega)
    have h2 : (h : ℝ) ≤ ((m.primeFactors.filter (fun p => h < p)).card : ℝ) := by exact_mod_cast hlarge
    have hlog_nn : 0 ≤ Real.log ((h + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ h + 1 by omega))
    exact le_trans (mul_le_mul_of_nonneg_right h2 hlog_nn) h1
  have hlogL_lt : Real.log L < 2 * Real.sqrt L := by
    have hsq_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 := Real.log_le_sub_one_of_pos hsq_pos
    have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL_pos)
      calc Real.log L = Real.log (Real.sqrt L * Real.sqrt L) := by rw [hsq]
        _ = Real.log (Real.sqrt L) + Real.log (Real.sqrt L) := Real.log_mul (ne_of_gt hsq_pos) (ne_of_gt hsq_pos)
        _ = 2 * Real.log (Real.sqrt L) := by ring
    linarith
  have hL_lt_sq : L < ((h + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (Real.log L) ^ 2 < (2 * Real.sqrt L) ^ 2 :=
      pow_lt_pow_left₀ hlogL_lt (le_of_lt hlogL_pos) (by norm_num)
    have h2 : (2 * Real.sqrt L) ^ 2 = 4 * L := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hL_pos)]
      norm_num
    have h3 : (Real.log L) ^ 2 < 4 * L := by linarith
    have h4 : L < (2 * L / Real.log L) ^ 2 := by
      rw [div_pow, lt_div_iff₀ (pow_pos hlogL_pos 2)]
      nlinarith
    have h5 : 2 * L / Real.log L < ((h + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h6 : (2 * L / Real.log L) ^ 2 < ((h + 1 : ℕ) : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h5 (by positivity) (by norm_num)
    exact lt_trans h4 h6
  have hlog_h1 : Real.log L / 2 < Real.log ((h + 1 : ℕ) : ℝ) := by
    have h1 := Real.log_lt_log hL_pos hL_lt_sq
    rw [Real.log_pow] at h1
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2] at h1
    linarith
  have hmul_lt : (2 * L / Real.log L) * (Real.log L / 2) < (h : ℝ) * Real.log ((h + 1 : ℕ) : ℝ) :=
    mul_lt_mul'' h_gt hlog_h1 (by positivity) (by positivity)
  have hsimp : (2 * L / Real.log L) * (Real.log L / 2) = L := by
    field_simp [ne_of_gt hlogL_pos]
  linarith

lemma c5_mertens_upper_bound (X : ℕ) (hX : 2 ≤ X) :
    ∑ p ∈ (Finset.Iic X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 * Real.log (Real.log ((X + 1 : ℕ) : ℝ)) + 9 := by
  set K := Nat.log 2 X
  have hK_ge : 1 ≤ K := by
    have : 2 ^ 1 ≤ X := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hsub : (Finset.Iic X).filter Nat.Prime ⊆
      insert 2 ((Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    rcases hp with ⟨hpX, hpp⟩
    by_cases hp2 : p = 2
    · subst hp2; exact Finset.mem_insert_self 2 _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 p, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        exact ⟨Nat.le_log_of_pow_le (by norm_num) (by have := hpp.two_le; omega), Nat.log_mono_right hpX⟩
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hpp⟩
        · have hle : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hpp.ne_zero
          have hne : 2 ^ Nat.log 2 p ≠ p := by
            intro heq
            have hlog_ge : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) hpp.two_le
            have h2dvd : 2 ∣ p := by
              rw [← heq]
              exact dvd_pow_self 2 (by omega)
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2dvd
            exact hp2 this.symm
          omega
        · exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) p)
  have hsum1 : ∑ p ∈ (Finset.Iic X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ insert 2 ((Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)), (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    positivity
  have h2_not_mem : (2 : ℕ) ∉ (Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc, not_exists, not_and]
    intro k hk ⟨hgt, _⟩ _
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1
    omega
  rw [Finset.sum_insert h2_not_mem] at hsum1
  have hbi : ∑ p ∈ (Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    c4_sum_biUnion_le _ _ _ (fun a => by positivity)
  have hdyad : ∑ k ∈ Finset.Icc 1 K, ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) / (k : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact c4_dyadic_sum_inv_primes_le k hk.1
  have hharm : ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) / (k : ℝ) ≤ 4 * (1 + Real.log (K : ℝ)) := by
    have hmul : ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) / (k : ℝ) = 4 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hmul]
    linarith [c4_harmonic_le_one_add_log K hK_ge]
  have hpow : (2 : ℝ) ^ K ≤ ((X + 1 : ℕ) : ℝ) := by
    have h1 : 2 ^ K ≤ X := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast (show 2 ^ K ≤ X + 1 by omega)
  have hlog2 : (K : ℝ) * Real.log 2 ≤ Real.log ((X + 1 : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlogX_pos : (0 : ℝ) < Real.log ((X + 1 : ℕ) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < X + 1 by omega)
  have hlog2_gt : (Real.exp 1)⁻¹ < Real.log 2 := by
    have h1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h2 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h3 : (Real.exp 1)⁻¹ < (2.7182818283 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2
    linarith [show (2.7182818283 : ℝ)⁻¹ < 0.6931471803 by norm_num]
  have hK_le : (K : ℝ) ≤ Real.exp 1 * Real.log ((X + 1 : ℕ) : ℝ) := by
    have h1 : (K : ℝ) * (Real.exp 1)⁻¹ ≤ Real.log ((X + 1 : ℕ) : ℝ) := by
      have : (K : ℝ) * (Real.exp 1)⁻¹ ≤ (K : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog2_gt) (le_of_lt hK_pos)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos 1))
    have h3 : Real.exp 1 * ((K : ℝ) * (Real.exp 1)⁻¹) = (K : ℝ) := by
      field_simp [ne_of_gt (Real.exp_pos 1)]
    linarith
  have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.log ((X + 1 : ℕ) : ℝ)) + 1 := by
    have h1 := Real.log_le_log hK_pos hK_le
    rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hlogX_pos), Real.log_exp] at h1
    linarith
  have h2cast : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [h2cast] at hsum1
  linarith

lemma c5_cardDistinctFactors_eq_primeFactors_card (n : ℕ) :
    ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors,
      ← List.toFinset_card_of_nodup (List.nodup_dedup _), List.toFinset_dedup]

lemma c5_F_term_le_twelve (n k : ℕ) (hk : max n 3 ≤ k) :
    ((n + k).primeFactors.card : ℝ) * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) ≤ 12 := by
  have hk3 : 3 ≤ k := le_trans (le_max_right n 3) hk
  have hnk : n ≤ k := le_trans (le_max_left n 3) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlogk_gt_one : 1 < Real.log (k : ℝ) := by
    have hexp : Real.exp 1 < (k : ℝ) := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at hlog
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hloglogk_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlogk_gt_one
  have hratio_le_one : Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) ≤ 1 := by
    rw [div_le_one hlogk_pos]
    have := Real.log_le_sub_one_of_pos hlogk_pos
    linarith
  have hratio_nn : 0 ≤ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) := by positivity
  have hw : ((n + k).primeFactors.card : ℝ) ≤
      4 * Real.log ((n + k : ℕ) : ℝ) / Real.log (Real.log ((n + k : ℕ) : ℝ)) + 4 :=
    c5_card_primeFactors_le_four_div_log_log (n + k) (by omega)
  have hlog_nk_le : Real.log ((n + k : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have hle : ((n + k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hnat : n + k ≤ k ^ 2 := by nlinarith
      exact_mod_cast hnat
    have h1 := Real.log_le_log (by exact_mod_cast (show 0 < n + k by omega)) hle
    rw [Real.log_pow] at h1
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2] at h1
    linarith
  have hloglog_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log ((n + k : ℕ) : ℝ)) := by
    apply Real.log_le_log hlogk_pos
    apply Real.log_le_log hk_pos
    exact_mod_cast (show k ≤ n + k by omega)
  have hloglog_nk_pos : 0 < Real.log (Real.log ((n + k : ℕ) : ℝ)) := lt_of_lt_of_le hloglogk_pos hloglog_le
  have hmain : (4 * Real.log ((n + k : ℕ) : ℝ) / Real.log (Real.log ((n + k : ℕ) : ℝ))) *
      (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) ≤ 8 := by
    have h1 : Real.log ((n + k : ℕ) : ℝ) / Real.log (k : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hlogk_pos]
      linarith
    have h2 : Real.log (Real.log (k : ℝ)) / Real.log (Real.log ((n + k : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one hloglog_nk_pos]
      exact hloglog_le
    have h2_nn : 0 ≤ Real.log (Real.log (k : ℝ)) / Real.log (Real.log ((n + k : ℕ) : ℝ)) := by positivity
    have hprod : (Real.log ((n + k : ℕ) : ℝ) / Real.log (k : ℝ)) *
        (Real.log (Real.log (k : ℝ)) / Real.log (Real.log ((n + k : ℕ) : ℝ))) ≤ 2 * 1 := by
      exact mul_le_mul h1 h2 h2_nn (by norm_num)
    have heq : (4 * Real.log ((n + k : ℕ) : ℝ) / Real.log (Real.log ((n + k : ℕ) : ℝ))) *
        (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) =
        4 * ((Real.log ((n + k : ℕ) : ℝ) / Real.log (k : ℝ)) *
        (Real.log (Real.log (k : ℝ)) / Real.log (Real.log ((n + k : ℕ) : ℝ)))) := by ring
    rw [heq]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hw hratio_nn
  nlinarith

lemma c5_F_bddAbove (n : ℕ) :
    BddAbove (Set.range (fun k : ℕ =>
      ((ArithmeticFunction.cardDistinctFactors (n + k) : ℕ) : ℝ) *
        (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))) := by
  set M := max n 3
  set f : ℕ → ℝ := fun k =>
    ((ArithmeticFunction.cardDistinctFactors (n + k) : ℕ) : ℝ) *
      (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
  have hfin : ((Finset.range M).image f).Nonempty := by
    refine ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  refine ⟨max 12 (((Finset.range M).image f).max' hfin), ?_⟩
  rintro y ⟨k, rfl⟩
  by_cases hk : M ≤ k
  · have h1 := c5_F_term_le_twelve n k hk
    rw [← c5_cardDistinctFactors_eq_primeFactors_card (n + k)] at h1
    exact le_trans h1 (le_max_left _ _)
  · have hk_lt : k < M := by omega
    have hmem : f k ∈ (Finset.range M).image f :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩
    exact le_trans (Finset.le_max' _ _ hmem) (le_max_right _ _)

lemma c5_F_term_le_zero_of_lt_three (n k : ℕ) (hk : k < 3) :
    ((n + k).primeFactors.card : ℝ) * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) ≤ 0 := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · simp
  · simp
  · have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := by
      apply Real.log_pos
      norm_num
    have hlog2_lt_one : Real.log ((2 : ℕ) : ℝ) < 1 := by
      have h1 : Real.log (2 : ℝ) < 0.6931471808 := Real.log_two_lt_d9
      norm_num at h1 ⊢
      linarith
    have hloglog2_neg : Real.log (Real.log ((2 : ℕ) : ℝ)) < 0 :=
      Real.log_neg hlog2_pos hlog2_lt_one
    have hratio_neg : Real.log (Real.log ((2 : ℕ) : ℝ)) / Real.log ((2 : ℕ) : ℝ) ≤ 0 :=
      le_of_lt (div_neg_of_neg_of_pos hloglog2_neg hlog2_pos)
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hratio_neg
