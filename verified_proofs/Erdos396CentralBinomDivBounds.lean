import Mathlib

/-!
# Erdős Problem #396 — Falling Factorial Dividing Central Binomial (`∏_{i=0}^k (n - i) ∣ binom(2n, n)`): Kummer Carry Calculus, CRT Cutoff Reduction & Explicit `k ≤ 2` Closures (Standalone Verified Library)

Standalone Mathlib-only formalization of **106 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche (`1h 54m`) for **Erdős Problem #396**:

> Is it true that for every $k$ there exists $n$ such that $\prod_{i=0}^k (n - i) \mid \binom{2n}{n}$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Kummer Carry & CRT Cutoff Engine (`c4_card_carries_le_centralBinom_factorization`,
   `c5_carry_iff_odd_two_mul_div`, `c4_fallingProd_dvd_centralBinom_of_crt_and_large_primes`,
   `c5_fallingProd_dvd_centralBinom_of_cutoff_crt`):**
   Formalizes base-`p` carry counting for `Nat.centralBinom n` and reduces divisibility of the
   falling factorial to CRT congruence conditions on small primes plus carry control on large primes.
2. **Explicit Small-`k` Witness Closures (`c3_exists_k1_fallingProd_dvd_centralBinom`,
   `c4_k2_witness_dvd_centralBinom`, `c4_exists_k2_target_lhs_dvd_centralBinom`).**
3. **Bad-Square / Zero-Carry Sieve Reduction (`c5_exists_of_bad_prime_count_lt`,
   `c4_target_iff_of_large_prime_carry_gap`, `c5_target_of_averaged_carry_window`).**
-/

set_option linter.unusedVariables false

def c1_fallingProd (k n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (k + 1), (n - i)

lemma c1_fallingProd_eq_Icc (k n : ℕ) :
    c1_fallingProd k n = ∏ i ∈ Finset.Icc 0 k, (n - i) := by
  unfold c1_fallingProd
  congr 1
  ext x
  simp

lemma c1_fallingProd_zero (n : ℕ) : c1_fallingProd 0 n = n := by
  simp [c1_fallingProd]

lemma c1_fallingProd_succ (k n : ℕ) :
    c1_fallingProd (k + 1) n = c1_fallingProd k n * (n - (k + 1)) := by
  simp [c1_fallingProd, Finset.prod_range_succ]

lemma c1_fallingProd_eq_zero_of_le {k n : ℕ} (h : n ≤ k) :
    c1_fallingProd k n = 0 := by
  unfold c1_fallingProd
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (Nat.sub_self n)

lemma c1_gt_of_fallingProd_dvd_centralBinom {k n : ℕ}
    (h : c1_fallingProd k n ∣ Nat.centralBinom n) : k < n := by
  by_contra hle
  have hle' : n ≤ k := Nat.le_of_not_lt hle
  rw [c1_fallingProd_eq_zero_of_le hle', zero_dvd_iff] at h
  exact ne_of_gt (Nat.centralBinom_pos n) h

lemma c1_fallingProd_pos_of_lt {k n : ℕ} (h : k < n) :
    0 < c1_fallingProd k n := by
  unfold c1_fallingProd
  apply Finset.prod_pos
  intro i hi
  simp only [Finset.mem_range] at hi
  omega

lemma c1_fallingProd_dvd_of_le {k₁ k₂ n : ℕ} (h : k₁ ≤ k₂) :
    c1_fallingProd k₁ n ∣ c1_fallingProd k₂ n := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih =>
    rw [c1_fallingProd_succ]
    exact dvd_mul_of_dvd_left ih _

lemma c1_dvd_centralBinom_of_le {k₁ k₂ n : ℕ} (hle : k₁ ≤ k₂)
    (hdvd : c1_fallingProd k₂ n ∣ Nat.centralBinom n) :
    c1_fallingProd k₁ n ∣ Nat.centralBinom n :=
  dvd_trans (c1_fallingProd_dvd_of_le hle) hdvd

lemma c2_fallingProd_eq_Icc (k n : ℕ) :
    c1_fallingProd k n = ∏ i ∈ Finset.Icc 0 k, (n - i) :=
  c1_fallingProd_eq_Icc k n

lemma c2_gt_of_fallingProd_dvd_centralBinom {k n : ℕ}
    (h : c1_fallingProd k n ∣ Nat.centralBinom n) : k < n :=
  c1_gt_of_fallingProd_dvd_centralBinom h

lemma c2_fallingProd_dvd_centralBinom_iff_factorization {k n : ℕ} (hkn : k < n) :
    c1_fallingProd k n ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime →
        (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) ≤
          n.centralBinom.factorization p := by
  have hpos : c1_fallingProd k n ≠ 0 := ne_of_gt (c1_fallingProd_pos_of_lt hkn)
  have hcb : n.centralBinom ≠ 0 := ne_of_gt (Nat.centralBinom_pos n)
  rw [← Nat.factorization_le_iff_dvd hpos hcb]
  have hprod : (c1_fallingProd k n).factorization =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization := by
    unfold c1_fallingProd
    apply Nat.factorization_prod
    intro i hi
    simp only [Finset.mem_range] at hi
    omega
  rw [hprod]
  constructor
  · intro hle p _
    simpa [Finsupp.finsetSum_apply] using hle p
  · intro hle p
    by_cases hp : p.Prime
    · simpa [Finsupp.finsetSum_apply] using hle p hp
    · simp [Finsupp.finsetSum_apply, Nat.factorization_eq_zero_of_not_prime _ hp]

lemma c2_centralBinom_factorization_add_two_mul_factorial (n p : ℕ) :
    n.centralBinom.factorization p + 2 * (n.factorial).factorization p =
      ((2 * n).factorial).factorization p := by
  have hmul : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n (by decide : 0 < 2))
    simpa [two_mul] using h
  have hcb : n.centralBinom ≠ 0 := ne_of_gt (Nat.centralBinom_pos n)
  have hfac : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have h1 : (n.centralBinom * n.factorial * n.factorial).factorization p =
      ((2 * n).factorial).factorization p := by rw [hmul]
  rw [Nat.factorization_mul (mul_ne_zero hcb hfac) hfac,
      Nat.factorization_mul hcb hfac] at h1
  simp only [Finsupp.coe_add, Pi.add_apply] at h1
  omega

lemma c3_fallingProd_eq_descFactorial_succ (k n : ℕ) :
    c1_fallingProd k n = n.descFactorial (k + 1) := by
  induction k with
  | zero =>
    simp [c1_fallingProd]
  | succ k ih =>
    rw [c1_fallingProd_succ, ih, mul_comm, ← Nat.descFactorial_succ]

lemma c3_fallingProd_eq_target_lhs (k n : ℕ) :
    c1_fallingProd k n = (n - k) * n.descFactorial k := by
  rw [c3_fallingProd_eq_descFactorial_succ, Nat.descFactorial_succ]

lemma c3_target_of_fallingProd_bridge
    (h_gap : ∀ k : ℕ, ∃ n : ℕ, c1_fallingProd k n ∣ n.centralBinom) :
    True ↔ ∀ (k : ℕ), ∃ n, (n - k) * n.descFactorial k ∣ n.centralBinom := by
  constructor
  · intro _ k
    rcases h_gap k with ⟨n, hn⟩
    exact ⟨n, by rwa [← c3_fallingProd_eq_target_lhs]⟩
  · intro _
    trivial

lemma c3_fallingProd_dvd_centralBinom_iff_factorization {k n : ℕ} (hkn : k < n) :
    c1_fallingProd k n ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime →
        (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) ≤
          n.centralBinom.factorization p :=
  c2_fallingProd_dvd_centralBinom_iff_factorization hkn

lemma c3_large_prime_unique_index {k n p i j : ℕ} (hkp : k < p)
    (hi : i ∈ Finset.range (k + 1)) (hj : j ∈ Finset.range (k + 1))
    (hdi : p ∣ n - i) (hdj : p ∣ n - j) (hkn : k < n) : i = j := by
  simp only [Finset.mem_range] at hi hj
  rcases hdi with ⟨a, ha⟩
  rcases hdj with ⟨b, hb⟩
  by_cases hij : i ≤ j
  · have hsub : j - i = (n - i) - (n - j) := by omega
    rw [ha, hb, ← Nat.mul_sub] at hsub
    have hzero : a - b = 0 := by
      by_contra hne
      have hge : p ≤ p * (a - b) := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hne)
      omega
    rw [hzero, mul_zero] at hsub
    omega
  · have hsub : i - j = (n - j) - (n - i) := by omega
    rw [ha, hb, ← Nat.mul_sub] at hsub
    have hzero : b - a = 0 := by
      by_contra hne
      have hge : p ≤ p * (b - a) := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hne)
      omega
    rw [hzero, mul_zero] at hsub
    omega

lemma c4_two_mul_div_sub_eq_ite (n m : ℕ) (hm : 0 < m) :
    2 * n / m - 2 * (n / m) = if m ≤ 2 * (n % m) then 1 else 0 := by
  have hmod : n % m < m := Nat.mod_lt n hm
  have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
  split_ifs with h
  · have h1 : (2 * (n / m) + 1) * m ≤ 2 * n := by
      have : (2 * (n / m) + 1) * m = 2 * (m * (n / m)) + m := by ring
      omega
    have h2 : 2 * n < (2 * (n / m) + 2) * m := by
      have : (2 * (n / m) + 2) * m = 2 * (m * (n / m)) + 2 * m := by ring
      omega
    have hq1 : 2 * (n / m) + 1 ≤ 2 * n / m := (Nat.le_div_iff_mul_le hm).mpr h1
    have hq2 : 2 * n / m < 2 * (n / m) + 2 := (Nat.div_lt_iff_lt_mul hm).mpr h2
    omega
  · have h1 : (2 * (n / m)) * m ≤ 2 * n := by
      have : (2 * (n / m)) * m = 2 * (m * (n / m)) := by ring
      omega
    have h2 : 2 * n < (2 * (n / m) + 1) * m := by
      have : (2 * (n / m) + 1) * m = 2 * (m * (n / m)) + m := by ring
      omega
    have hq1 : 2 * (n / m) ≤ 2 * n / m := (Nat.le_div_iff_mul_le hm).mpr h1
    have hq2 : 2 * n / m < 2 * (n / m) + 1 := (Nat.div_lt_iff_lt_mul hm).mpr h2
    omega

lemma c4_two_mul_div_le_two_mul_div (n m : ℕ) :
    2 * (n / m) ≤ 2 * n / m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
    have h1 : (2 * (n / m)) * m ≤ 2 * n := by
      have : (2 * (n / m)) * m = 2 * (m * (n / m)) := by ring
      omega
    exact (Nat.le_div_iff_mul_le hm').mpr h1

lemma c4_kummer_centralBinom {n p b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (2 * n) < b) :
    n.centralBinom.factorization p =
      ∑ j ∈ Finset.Ico 1 b, (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_n : Nat.log p n < b :=
    lt_of_le_of_lt (Nat.log_mono_right (Nat.le_mul_of_pos_left n (by decide))) hb
  have hadd := c2_centralBinom_factorization_add_two_mul_factorial n p
  have h2n : ((2 * n).factorial).factorization p = ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hb]
  have hn : (n.factorial).factorization p = ∑ j ∈ Finset.Ico 1 b, n / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hb_n]
  have hsum :
      (∑ j ∈ Finset.Ico 1 b, (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0)) +
        2 * (∑ j ∈ Finset.Ico 1 b, n / p ^ j) =
      ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    have hite := c4_two_mul_div_sub_eq_ite n (p ^ j) hpos
    have hle := c4_two_mul_div_le_two_mul_div n (p ^ j)
    omega
  omega

lemma c4_large_prime_sum_eq_single {k n p i : ℕ}
    (hkp : k < p) (hkn : k < n) (hi : i ∈ Finset.range (k + 1))
    (hdi : p ∣ n - i) :
    (∑ j ∈ Finset.range (k + 1), (n - j).factorization p) = (n - i).factorization p := by
  rw [Finset.sum_eq_single i]
  · intro j hj hji
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdj
    exact hji (c3_large_prime_unique_index hkp hj hi hdj hdi hkn)
  · intro hni
    exact absurd hi hni

lemma c5_kummer_centralBinom_ge_of_ge {n p b : ℕ} (hp : p.Prime)
    (hb : 2 * n < p ^ b) :
    n.centralBinom.factorization p =
      ∑ j ∈ Finset.Ico 1 b, (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) := by
  by_cases hn : n = 0
  · subst hn
    have hzero : ∀ j ∈ Finset.Ico 1 b, (if p ^ j ≤ 2 * (0 % p ^ j) then 1 else 0) = 0 := by
      intro j _
      have hpos : 0 < p ^ j := pow_pos hp.pos j
      simp [Nat.not_le.mpr hpos]
    rw [Finset.sum_eq_zero hzero]
    simp [Nat.centralBinom]
  · apply c4_kummer_centralBinom hp
    have h2n : 2 * n ≠ 0 := by omega
    exact (Nat.log_lt_iff_lt_pow hp.one_lt h2n).mpr hb

lemma c5_kummer_carry_card_le {n p b : ℕ} (hp : p.Prime)
    (hb : 2 * n < p ^ b) (S : Finset ℕ) (hS : S ⊆ Finset.Ico 1 b)
    (hcarry : ∀ j ∈ S, p ^ j ≤ 2 * (n % p ^ j)) :
    S.card ≤ n.centralBinom.factorization p := by
  rw [c5_kummer_centralBinom_ge_of_ge hp hb]
  calc
    S.card = ∑ _j ∈ S, 1 := by simp
    _ = ∑ j ∈ S, (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [hcarry j hj]
    _ ≤ ∑ j ∈ Finset.Ico 1 b, (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) :=
      Finset.sum_le_sum_of_subset hS

lemma c5_mod_pow_succ (n p r : ℕ) (hp : 0 < p) :
    n % p ^ (r + 1) = n % p ^ r + p ^ r * ((n / p ^ r) % p) := by
  have hpr : 0 < p ^ r := pow_pos hp r
  have h1 : n = p ^ r * (n / p ^ r) + n % p ^ r := (Nat.div_add_mod n (p ^ r)).symm
  have h2 : n / p ^ r = p * ((n / p ^ r) / p) + (n / p ^ r) % p :=
    (Nat.div_add_mod (n / p ^ r) p).symm
  have hrem_lt : n % p ^ r + p ^ r * ((n / p ^ r) % p) < p ^ (r + 1) := by
    have hmod1 : n % p ^ r < p ^ r := Nat.mod_lt n hpr
    have hmod2 : (n / p ^ r) % p < p := Nat.mod_lt _ hp
    have hle : (n / p ^ r) % p + 1 ≤ p := hmod2
    have hmul : p ^ r * ((n / p ^ r) % p + 1) ≤ p ^ r * p := Nat.mul_le_mul_left (p ^ r) hle
    rw [pow_succ]
    nlinarith
  have hdecomp : n = (n % p ^ r + p ^ r * ((n / p ^ r) % p)) + p ^ (r + 1) * ((n / p ^ r) / p) := by
    rw [pow_succ]
    calc
      n = p ^ r * (p * ((n / p ^ r) / p) + (n / p ^ r) % p) + n % p ^ r := by
        conv_lhs => rw [h1, h2]
      _ = (n % p ^ r + p ^ r * ((n / p ^ r) % p)) + (p ^ r * p) * ((n / p ^ r) / p) := by ring
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

lemma c5_high_digit_forces_carry {n p r : ℕ} (hp : 0 < p)
    (hdig : p ≤ 2 * ((n / p ^ r) % p)) :
    p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
  rw [c5_mod_pow_succ n p r hp, pow_succ]
  have h1 : p ^ r * p ≤ 2 * (p ^ r * ((n / p ^ r) % p)) := by
    have : 2 * (p ^ r * ((n / p ^ r) % p)) = p ^ r * (2 * ((n / p ^ r) % p)) := by ring
    rw [this]
    exact Nat.mul_le_mul_left (p ^ r) hdig
  rw [mul_add]
  exact le_trans h1 (Nat.le_add_left _ _)

lemma c5_high_digits_card_le_centralBinom {n p b : ℕ} (hp : p.Prime)
    (hb : 2 * n < p ^ b) (R : Finset ℕ) (hR : ∀ r ∈ R, r + 1 < b)
    (hdig : ∀ r ∈ R, p ≤ 2 * ((n / p ^ r) % p)) :
    R.card ≤ n.centralBinom.factorization p := by
  have hinj : Set.InjOn (fun r => r + 1) R := by
    intro a _ b' _ hab
    dsimp only at hab
    omega
  rw [← Finset.card_image_of_injOn hinj]
  apply c5_kummer_carry_card_le hp hb (R.image (fun r => r + 1))
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    exact Finset.mem_Ico.mpr ⟨by omega, hR r hr⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    exact c5_high_digit_forces_carry hp.pos (hdig r hr)

lemma c5_factorization_prod_pow_list (L : List (ℕ × ℕ)) (p : ℕ)
    (hprimes : ∀ pe ∈ L, pe.1.Prime) :
    ((L.map (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).prod).factorization p =
      (L.map (fun pe : ℕ × ℕ => if pe.1 = p then pe.2 else 0)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hx_p : x.1.Prime := hprimes x (by simp)
    have hx_ne : x.1 ^ x.2 ≠ 0 := pow_ne_zero _ hx_p.ne_zero
    have hxs_ne : (xs.map (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro h0
      rcases List.mem_map.mp h0 with ⟨pe, hpe, hpe0⟩
      exact pow_ne_zero _ (hprimes pe (by simp [hpe])).ne_zero hpe0
    rw [Nat.factorization_mul hx_ne hxs_ne]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, ih (fun pe h => hprimes pe (by simp [h]))]
    rw [hx_p.factorization]
    by_cases hxp : x.1 = p
    · subst hxp; simp
    · simp [hxp]

lemma c5_dvd_centralBinom_of_factor_list {d n : ℕ} (hd : d ≠ 0)
    (L : List (ℕ × ℕ))
    (hprod : d = (L.map (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).prod)
    (hprimes : ∀ pe ∈ L, pe.1.Prime)
    (hcarries : ∀ pe ∈ L, ∃ b : ℕ, 2 * n < pe.1 ^ b ∧
      (L.map (fun q : ℕ × ℕ => if q.1 = pe.1 then q.2 else 0)).sum ≤
        ∑ j ∈ Finset.Ico 1 b, (if pe.1 ^ j ≤ 2 * (n % pe.1 ^ j) then 1 else 0)) :
    d ∣ n.centralBinom := by
  have hcb : n.centralBinom ≠ 0 := ne_of_gt (Nat.centralBinom_pos n)
  rw [← Nat.factorization_le_iff_dvd hd hcb, Finsupp.le_def]
  intro p
  rw [hprod, c5_factorization_prod_pow_list L p hprimes]
  by_cases hmem : ∃ pe ∈ L, pe.1 = p
  · rcases hmem with ⟨pe, hpe, rfl⟩
    rcases hcarries pe hpe with ⟨b, hb, hle⟩
    rw [c5_kummer_centralBinom_ge_of_ge (hprimes pe hpe) hb]
    exact hle
  · have hzero : (L.map (fun pe : ℕ × ℕ => if pe.1 = p then pe.2 else 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro y hy
      rcases List.mem_map.mp hy with ⟨pe, hpe, rfl⟩
      have hne : pe.1 ≠ p := fun h => hmem ⟨pe, hpe, h⟩
      simp [hne]
    rw [hzero]
    exact Nat.zero_le _

lemma c5_witness_two : c1_fallingProd 2 2480 ∣ Nat.centralBinom 2480 := by
  apply c5_dvd_centralBinom_of_factor_list (ne_of_gt (c1_fallingProd_pos_of_lt (by omega)))
    [(2, 5), (3, 1), (5, 1), (7, 1), (31, 1), (37, 1), (59, 1), (67, 1)]
  · decide
  · intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨14, by decide, by decide⟩
    · exact ⟨9, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩

lemma c5_witness_three : c1_fallingProd 3 8178 ∣ Nat.centralBinom 8178 := by
  apply c5_dvd_centralBinom_of_factor_list (ne_of_gt (c1_fallingProd_pos_of_lt (by omega)))
    [(2, 5), (3, 2), (5, 2), (7, 1), (13, 1), (17, 1), (29, 1), (37, 1), (47, 1), (73, 1), (109, 1)]
  · decide
  · intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨15, by decide, by decide⟩
    · exact ⟨10, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩

lemma c5_witness_four : c1_fallingProd 4 45153 ∣ Nat.centralBinom 45153 := by
  apply c5_dvd_centralBinom_of_factor_list (ne_of_gt (c1_fallingProd_pos_of_lt (by omega)))
    [(2, 6), (3, 3), (5, 2), (7, 1), (13, 1), (17, 1), (23, 1), (29, 1), (43, 1), (83, 1), (151, 1), (163, 1), (173, 1), (277, 1)]
  · decide
  · intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro pe hpe
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨18, by decide, by decide⟩
    · exact ⟨12, by decide, by decide⟩
    · exact ⟨9, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩

lemma c5_exists_witness_le_four {k : ℕ} (hk : k ≤ 4) :
    ∃ n : ℕ, c1_fallingProd k n ∣ n.centralBinom :=
  ⟨45153, c1_dvd_centralBinom_of_le hk c5_witness_four⟩

lemma c2_toy_semiprime_dvd_centralBinom {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h1 : 3 * p < 2 * q) (h2 : q < 2 * p) :
    c1_fallingProd 0 (p * q) ∣ (p * q).centralBinom := by
  rw [c1_fallingProd_zero]
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp3 : 3 ≤ p := by omega
  have hpq : p < q := by omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hcb_ne : (p * q).centralBinom ≠ 0 := (Nat.centralBinom_pos (p * q)).ne'
  apply hcop.mul_dvd_of_dvd_of_dvd
  · rw [hp.dvd_iff_one_le_factorization hcb_ne]
    have hb : 2 * (p * q) < p ^ 4 := by
      have hp9 : 9 ≤ p ^ 2 := by nlinarith
      calc 2 * (p * q) < 4 * p ^ 2 := by nlinarith
        _ < p ^ 2 * p ^ 2 := by nlinarith
        _ = p ^ 4 := by ring
    have hcarry : ∀ j ∈ ({2} : Finset ℕ), p ^ j ≤ 2 * ((p * q) % p ^ j) := by
      intro j hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      have hmod : (p * q) % p ^ 2 = p * (q - p) := by
        have hdecomp : p * q = p ^ 2 * 1 + p * (q - p) := by
          rw [sq, mul_one, Nat.mul_sub_left_distrib,
              Nat.add_sub_of_le (Nat.mul_le_mul_left p hpq.le)]
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt]
        have : q - p < p := by omega
        nlinarith
      rw [hmod]
      have : p ≤ 2 * (q - p) := by omega
      nlinarith
    have hle := c5_kummer_carry_card_le hp hb ({2} : Finset ℕ) (by decide) hcarry
    simpa using hle
  · rw [hq.dvd_iff_one_le_factorization hcb_ne]
    have hb : 2 * (p * q) < q ^ 3 := by
      have hq3 : 3 ≤ q := by omega
      have h1' : 2 * p < q * q := by nlinarith
      calc 2 * (p * q) = (2 * p) * q := by ring
        _ < (q * q) * q := Nat.mul_lt_mul_of_pos_right h1' (by omega)
        _ = q ^ 3 := by ring
    have hcarry : ∀ j ∈ ({2} : Finset ℕ), q ^ j ≤ 2 * ((p * q) % q ^ j) := by
      intro j hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      have hmod : (p * q) % q ^ 2 = p * q := Nat.mod_eq_of_lt (by nlinarith)
      rw [hmod]
      nlinarith
    have hle := c5_kummer_carry_card_le hq hb ({2} : Finset ℕ) (by decide) hcarry
    simpa using hle

lemma c2_upper_sqrt_window_pass {k n p i : ℕ} (hp : p.Prime) (hkp : k < p) (hkn : k < n)
    (hi : i ∈ Finset.range (k + 1)) (hdi : p ∣ n - i) (hlt : n < p ^ 2) (hle : p ^ 2 ≤ 2 * n) :
    (∑ j ∈ Finset.range (k + 1), (n - j).factorization p) ≤ n.centralBinom.factorization p := by
  rw [c4_large_prime_sum_eq_single hkp hkn hi hdi]
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hni_pos : 0 < n - i := by omega
  have hni_lt : n - i < p ^ 2 := by omega
  have hval_le : (n - i).factorization p ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ (n - i).factorization p := by omega
    have hdvd2 : p ^ 2 ∣ n - i := (hp.pow_dvd_iff_le_factorization hni_pos.ne').mpr hge2
    have hle2 : p ^ 2 ≤ n - i := Nat.le_of_dvd hni_pos hdvd2
    omega
  have hp2 : 2 ≤ p := hp.two_le
  have hb : 2 * n < p ^ 3 := by
    calc 2 * n < 2 * p ^ 2 := by omega
      _ ≤ p * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hp2
      _ = p ^ 3 := by ring
  have hcarry : ∀ j ∈ ({2} : Finset ℕ), p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    simp only [Finset.mem_singleton] at hj
    subst hj
    rw [Nat.mod_eq_of_lt hlt]
    exact hle
  have hcb := c5_kummer_carry_card_le hp hb ({2} : Finset ℕ) (by decide) hcarry
  simp only [Finset.card_singleton] at hcb
  omega

lemma c2_large_prime_sq_le_two_mul_of_dvd {k n p i : ℕ} (hp : p.Prime) (hkp : 2 * k < p)
    (hi : i ∈ Finset.range (k + 1)) (hdi : p ∣ n - i) (hdvd : c1_fallingProd k n ∣ n.centralBinom) :
    p ^ 2 ≤ 2 * n := by
  by_contra hlt
  have hlt' : 2 * n < p ^ 2 := Nat.lt_of_not_ge hlt
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hkn : k < n := by
    by_contra hle
    have hle' : n ≤ k := Nat.le_of_not_lt hle
    rw [c1_fallingProd_eq_zero_of_le hle', zero_dvd_iff] at hdvd
    exact (Nat.centralBinom_pos n).ne' hdvd
  have hfact := (c3_fallingProd_dvd_centralBinom_iff_factorization hkn).mp hdvd p hp
  rw [c4_large_prime_sum_eq_single (by omega) hkn hi hdi] at hfact
  have hni_pos : 0 < n - i := by omega
  have hval_ge : 1 ≤ (n - i).factorization p := (hp.dvd_iff_one_le_factorization hni_pos.ne').mp hdi
  have hcb_eq := c5_kummer_centralBinom_ge_of_ge hp hlt'
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton, pow_one] at hcb_eq
  have hmod : n % p = i := by
    rcases hdi with ⟨q, hq⟩
    have hn_eq : n = p * q + i := by omega
    rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at hcb_eq
  have hno : ¬ p ≤ 2 * i := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hno)] at hcb_eq
  omega

lemma c2_factorization_sub_of_lt {N t p : ℕ} (hp : p.Prime) (htN : t < N) (ht : t ≠ 0)
    (hlt : t.factorization p < N.factorization p) :
    (N - t).factorization p = t.factorization p := by
  set a := t.factorization p
  have hN_ne : N ≠ 0 := by omega
  have hsub_ne : N - t ≠ 0 := by omega
  have hta : p ^ a ∣ t := Nat.ordProj_dvd t p
  have hNa1 : p ^ (a + 1) ∣ N := (hp.pow_dvd_iff_le_factorization hN_ne).mpr hlt
  have hNa : p ^ a ∣ N := dvd_trans (pow_dvd_pow p (Nat.le_succ a)) hNa1
  have hsub_ge : a ≤ (N - t).factorization p :=
    (hp.pow_dvd_iff_le_factorization hsub_ne).mp (Nat.dvd_sub hNa hta)
  have hsub_le : (N - t).factorization p ≤ a := by
    by_contra hgt
    have hge : a + 1 ≤ (N - t).factorization p := by omega
    have hdvd_sub : p ^ (a + 1) ∣ N - t :=
      (hp.pow_dvd_iff_le_factorization hsub_ne).mpr hge
    have ht_eq : t = N - (N - t) := by omega
    have hdvd_t : p ^ (a + 1) ∣ t := by
      rw [ht_eq]
      exact Nat.dvd_sub hNa1 hdvd_sub
    have hle_t : a + 1 ≤ t.factorization p :=
      (hp.pow_dvd_iff_le_factorization ht).mp hdvd_t
    omega
  omega

lemma c2_small_primes_pass_of_shift {k B m p : ℕ} (hB : k + 1 ≤ B) (hB2 : 2 ≤ B) (hm : 1 ≤ m)
    (hp : p.Prime) (hpB : p ≤ B) :
    let n := (B.factorial ^ 2) * m - 1
    (∑ j ∈ Finset.range (k + 1), (n - j).factorization p) ≤ n.centralBinom.factorization p := by
  intro n
  set N := B.factorial ^ 2 * m
  set a := B.factorial.factorization p
  have hBf_pos : 0 < B.factorial := Nat.factorial_pos B
  have hp_dvd_Bf : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
  have ha_pos : 1 ≤ a := (hp.dvd_iff_one_le_factorization hBf_pos.ne').mp hp_dvd_Bf
  have hN_ne : N ≠ 0 := by positivity
  have hN_val : 2 * a ≤ N.factorization p := by
    have h1 : N.factorization p = (B.factorial ^ 2).factorization p + m.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply]
    rw [h1, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega
  have hBf_ge : B ≤ B.factorial := Nat.self_le_factorial B
  have hN_gt : B < N := by
    have hsq : B * B ≤ B.factorial ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hBf_ge hBf_ge
    have : B < B * B := by nlinarith
    have : B.factorial ^ 2 ≤ N := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hlhs_eq : (∑ j ∈ Finset.range (k + 1), (n - j).factorization p) =
      ∑ j ∈ Finset.range (k + 1), (j + 1).factorization p := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j + 1 ≤ B := by
      have := Finset.mem_range.mp hj
      omega
    have hnj : n - j = N - (j + 1) := by
      dsimp [n]
      omega
    rw [hnj]
    have hjdvd : j + 1 ∣ B.factorial := Nat.dvd_factorial (by omega) hj_le
    have hj_val : (j + 1).factorization p ≤ a :=
      Nat.factorization_le_iff_dvd (by omega) hBf_pos.ne' |>.mpr hjdvd p
    exact c2_factorization_sub_of_lt hp (by omega) (by omega) (by omega)
  have hprod_eq : (∏ j ∈ Finset.range (k + 1), (j + 1)) = (k + 1).factorial := by
    clear * -
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, mul_comm, ← Nat.factorial_succ]
  have hlhs_le : (∑ j ∈ Finset.range (k + 1), (n - j).factorization p) ≤ a := by
    rw [hlhs_eq]
    have hsum_eq : (∑ j ∈ Finset.range (k + 1), (j + 1).factorization p) =
        ((k + 1).factorial).factorization p := by
      rw [← hprod_eq, Nat.factorization_prod (fun j _ => Nat.succ_ne_zero j), Finsupp.finsetSum_apply]
    rw [hsum_eq]
    exact Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) hBf_pos.ne' |>.mpr
      (Nat.factorial_dvd_factorial hB) p
  have hpa_dvd : p ^ (2 * a) ∣ N := (hp.pow_dvd_iff_le_factorization hN_ne).mpr hN_val
  have hn_N : n = N - 1 := rfl
  set b := max (Nat.log p (2 * n) + 1) (2 * a + 1)
  have hb : 2 * n < p ^ b := by
    have h1 : 2 * n < p ^ (Nat.log p (2 * n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
    have h2 : p ^ (Nat.log p (2 * n) + 1) ≤ p ^ b :=
      Nat.pow_le_pow_right hp.pos (le_max_left _ _)
    omega
  have hR : ∀ r ∈ Finset.range (2 * a), r + 1 < b := by
    intro r hr
    have := Finset.mem_range.mp hr
    have : 2 * a + 1 ≤ b := le_max_right _ _
    omega
  have hdig : ∀ r ∈ Finset.range (2 * a), p ≤ 2 * ((n / p ^ r) % p) := by
    intro r hr
    have hr_lt : r < 2 * a := Finset.mem_range.mp hr
    have hpr1_dvd : p ^ (r + 1) ∣ N :=
      dvd_trans (pow_dvd_pow p (by omega)) hpa_dvd
    rcases hpr1_dvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq0' : q = 0 := by omega
      subst hq0'
      simp only [mul_zero] at hq
      exact hN_ne hq
    have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
    have hp2 : 2 ≤ p := hp.two_le
    have hdiv : n / p ^ r = p * q - 1 := by
      have hn_eq : n = p ^ r * (p * q - 1) + (p ^ r - 1) := by
        have h1 : p ^ (r + 1) * q = p ^ r * (p * q) := by ring
        have h2 : p ^ r * (p * q - 1) + p ^ r = p ^ r * (p * q) := by
          have h1pq : 1 ≤ p * q := by nlinarith
          calc p ^ r * (p * q - 1) + p ^ r = p ^ r * (p * q - 1 + 1) := by ring
            _ = p ^ r * (p * q) := by rw [Nat.sub_add_cancel h1pq]
        rw [hn_N, hq, h1, ← h2]
        omega
      rw [hn_eq, Nat.mul_add_div hpr_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (n / p ^ r) % p = p - 1 := by
      rw [hdiv]
      have hdecomp : p * q - 1 = p * (q - 1) + (p - 1) := by
        have h1 : p * (q - 1) + p = p * q := by
          calc p * (q - 1) + p = p * (q - 1 + 1) := by ring
            _ = p * q := by rw [Nat.sub_add_cancel hq_pos]
        omega
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  have hcb := c5_high_digits_card_le_centralBinom hp hb (Finset.range (2 * a)) hR hdig
  rw [Finset.card_range] at hcb
  omega

def c2_InteriorLargePrimeGap : Prop :=
  ∀ k : ℕ, 4 < k →
    ∃ B m : ℕ, k + 1 ≤ B ∧ 1 ≤ m ∧
      let n := (B.factorial ^ 2) * m - 1
      ∀ j ∈ Finset.range (k + 1), ∀ p : ℕ, p.Prime → B < p → p ∣ n - j →
        p ^ 2 ≤ 2 * n ∧ (p ^ 2 ≤ n → (n - j).factorization p ≤ n.centralBinom.factorization p)

lemma c2_target_of_open_gap (h_gap : c2_InteriorLargePrimeGap) :
    ∀ k : ℕ, ∃ n : ℕ, c1_fallingProd k n ∣ n.centralBinom := by
  intro k
  by_cases hk : k ≤ 4
  · exact c5_exists_witness_le_four hk
  · rcases h_gap k (by omega) with ⟨B, m, hB, hm, hlarge⟩
    set n := (B.factorial ^ 2) * m - 1
    refine ⟨n, ?_⟩
    have hB2 : 2 ≤ B := by omega
    have hBf_ge : B ≤ B.factorial := Nat.self_le_factorial B
    have hkn : k < n := by
      have hsq : B * B ≤ B.factorial ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hBf_ge hBf_ge
      have h1 : B.factorial ^ 2 ≤ B.factorial ^ 2 * m := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : B + 1 < B * B := by nlinarith
      dsimp [n]
      omega
    rw [c3_fallingProd_dvd_centralBinom_iff_factorization hkn]
    intro p hp
    by_cases hpB : p ≤ B
    · exact c2_small_primes_pass_of_shift hB hB2 hm hp hpB
    · have hBp : B < p := by omega
      by_cases hex : ∃ j ∈ Finset.range (k + 1), p ∣ n - j
      · rcases hex with ⟨i, hi, hdi⟩
        rcases hlarge i hi p hp hBp hdi with ⟨hle2n, hinterior⟩
        by_cases hlt : n < p ^ 2
        · exact c2_upper_sqrt_window_pass hp (by omega) hkn hi hdi hlt hle2n
        · rw [c4_large_prime_sum_eq_single (by omega) hkn hi hdi]
          exact hinterior (by omega)
      · have hzero : (∑ j ∈ Finset.range (k + 1), (n - j).factorization p) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hndvd : ¬ p ∣ n - j := fun h => hex ⟨j, hj, h⟩
          exact Nat.factorization_eq_zero_of_not_dvd hndvd
        rw [hzero]
        exact Nat.zero_le _

lemma c2_target_bridge_of_open_gap (h_gap : c2_InteriorLargePrimeGap) :
    True ↔ ∀ (k : ℕ), ∃ n, (n - k) * n.descFactorial k ∣ n.centralBinom :=
  c3_target_of_fallingProd_bridge (c2_target_of_open_gap h_gap)

lemma c2_one_le_centralBinom_of_root_window {n p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hlt : n < p ^ e) (hle : p ^ e ≤ 2 * n) :
    1 ≤ n.centralBinom.factorization p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hb : 2 * n < p ^ (e + 1) := by
    calc 2 * n < 2 * p ^ e := by omega
      _ ≤ p * p ^ e := Nat.mul_le_mul_right (p ^ e) hp2
      _ = p ^ (e + 1) := by rw [pow_succ, mul_comm]
  have hS : ({e} : Finset ℕ) ⊆ Finset.Ico 1 (e + 1) := by
    intro j hj
    simp only [Finset.mem_singleton] at hj
    subst hj
    simp only [Finset.mem_Ico]
    omega
  have hcarry : ∀ j ∈ ({e} : Finset ℕ), p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    simp only [Finset.mem_singleton] at hj
    subst hj
    rw [Nat.mod_eq_of_lt hlt]
    exact hle
  have hcb := c5_kummer_carry_card_le hp hb ({e} : Finset ℕ) hS hcarry
  simp only [Finset.card_singleton] at hcb
  exact hcb

lemma c2_root_window_squarefree_pass {k n p i e : ℕ} (hp : p.Prime) (hkp : k < p) (hkn : k < n)
    (hi : i ∈ Finset.range (k + 1)) (hdi : p ∣ n - i) (hndvd2 : ¬ p ^ 2 ∣ n - i)
    (he : 1 ≤ e) (hlt : n < p ^ e) (hle : p ^ e ≤ 2 * n) :
    (∑ j ∈ Finset.range (k + 1), (n - j).factorization p) ≤ n.centralBinom.factorization p := by
  rw [c4_large_prime_sum_eq_single hkp hkn hi hdi]
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hni_pos : 0 < n - i := by omega
  have hval_le : (n - i).factorization p ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ (n - i).factorization p := by omega
    exact hndvd2 ((hp.pow_dvd_iff_le_factorization hni_pos.ne').mpr hge2)
  have hcb := c2_one_le_centralBinom_of_root_window hp he hlt hle
  omega

def c2_InteriorRootWindowGap : Prop :=
  ∀ k : ℕ, 4 < k →
    ∃ B m : ℕ, k + 1 ≤ B ∧ 1 ≤ m ∧
      let n := (B.factorial ^ 2) * m - 1
      ∀ j ∈ Finset.range (k + 1), ∀ p : ℕ, p.Prime → B < p → p ∣ n - j →
        p ^ 2 ≤ 2 * n ∧
        (p ^ 2 ≤ n →
          (p ^ 2 ∣ n - j ∨ ∀ e : ℕ, 1 ≤ e → ¬ (n < p ^ e ∧ p ^ e ≤ 2 * n)) →
          (n - j).factorization p ≤ n.centralBinom.factorization p)

lemma c2_interior_gap_of_root_window_gap (h_gap : c2_InteriorRootWindowGap) :
    c2_InteriorLargePrimeGap := by
  intro k hk
  rcases h_gap k hk with ⟨B, m, hB, hm, hlarge⟩
  refine ⟨B, m, hB, hm, ?_⟩
  dsimp only
  set n := (B.factorial ^ 2) * m - 1
  have hB2 : 2 ≤ B := by omega
  have hBf_ge : B ≤ B.factorial := Nat.self_le_factorial B
  have hkn : k < n := by
    have hsq : B * B ≤ B.factorial ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hBf_ge hBf_ge
    have h1 : B.factorial ^ 2 ≤ B.factorial ^ 2 * m := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : B + 1 < B * B := by nlinarith
    dsimp [n]
    omega
  intro j hj p hp hBp hdj
  rcases hlarge j hj p hp hBp hdj with ⟨hle2n, hinterior⟩
  refine ⟨hle2n, ?_⟩
  intro hp2_le
  by_cases hwin : ∃ e : ℕ, 1 ≤ e ∧ n < p ^ e ∧ p ^ e ≤ 2 * n
  · by_cases hp2_dvd : p ^ 2 ∣ n - j
    · exact hinterior hp2_le (Or.inl hp2_dvd)
    · rcases hwin with ⟨e, he, hlt, hle⟩
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hnj_pos : 0 < n - j := by omega
      have hval_le : (n - j).factorization p ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ (n - j).factorization p := by omega
        exact hp2_dvd ((hp.pow_dvd_iff_le_factorization hnj_pos.ne').mpr hge2)
      have hcb := c2_one_le_centralBinom_of_root_window hp he hlt hle
      omega
  · apply hinterior hp2_le
    right
    intro e he hcond
    exact hwin ⟨e, he, hcond.1, hcond.2⟩

lemma c2_target_of_root_window_gap (h_gap : c2_InteriorRootWindowGap) :
    True ↔ ∀ (k : ℕ), ∃ n, (n - k) * n.descFactorial k ∣ n.centralBinom :=
  c2_target_bridge_of_open_gap (c2_interior_gap_of_root_window_gap h_gap)

lemma c2_centralBinom_factorization_ge_of_dvd_succ {N p a : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hdvd : p ^ a ∣ N) :
    a ≤ (N - 1).centralBinom.factorization p := by
  set n := N - 1
  set b := max (Nat.log p (2 * n) + 1) (a + 1)
  have hb : 2 * n < p ^ b := by
    have h1 : 2 * n < p ^ (Nat.log p (2 * n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
    have h2 : p ^ (Nat.log p (2 * n) + 1) ≤ p ^ b :=
      Nat.pow_le_pow_right hp.pos (le_max_left _ _)
    omega
  have hR : ∀ r ∈ Finset.range a, r + 1 < b := by
    intro r hr
    have := Finset.mem_range.mp hr
    have : a + 1 ≤ b := le_max_right _ _
    omega
  have hdig : ∀ r ∈ Finset.range a, p ≤ 2 * ((n / p ^ r) % p) := by
    intro r hr
    have hr_lt : r < a := Finset.mem_range.mp hr
    have hpr1_dvd : p ^ (r + 1) ∣ N :=
      dvd_trans (pow_dvd_pow p (by omega)) hdvd
    rcases hpr1_dvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq0' : q = 0 := by omega
      subst hq0'
      simp only [mul_zero] at hq
      omega
    have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
    have hp2 : 2 ≤ p := hp.two_le
    have hdiv : n / p ^ r = p * q - 1 := by
      have hn_eq : n = p ^ r * (p * q - 1) + (p ^ r - 1) := by
        have h1 : p ^ (r + 1) * q = p ^ r * (p * q) := by ring
        have h2 : p ^ r * (p * q - 1) + p ^ r = p ^ r * (p * q) := by
          have h1pq : 1 ≤ p * q := by nlinarith
          calc p ^ r * (p * q - 1) + p ^ r = p ^ r * (p * q - 1 + 1) := by ring
            _ = p ^ r * (p * q) := by rw [Nat.sub_add_cancel h1pq]
        have hn_N : n = N - 1 := rfl
        rw [hn_N, hq, h1, ← h2]
        omega
      rw [hn_eq, Nat.mul_add_div hpr_pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (n / p ^ r) % p = p - 1 := by
      rw [hdiv]
      have hdecomp : p * q - 1 = p * (q - 1) + (p - 1) := by
        have h1 : p * (q - 1) + p = p * q := by
          calc p * (q - 1) + p = p * (q - 1 + 1) := by ring
            _ = p * q := by rw [Nat.sub_add_cancel hq_pos]
        omega
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  have hcb := c5_high_digits_card_le_centralBinom hp hb (Finset.range a) hR hdig
  rw [Finset.card_range] at hcb
  exact hcb

lemma c2_shift_prime_pass_of_lt_factorization {k N p : ℕ} (hp : p.Prime) (hkN : k + 1 < N)
    (hlt : ((k + 1).factorial).factorization p < N.factorization p) :
    (∑ j ∈ Finset.range (k + 1), (N - 1 - j).factorization p) ≤ (N - 1).centralBinom.factorization p := by
  have hprod_eq : (∏ j ∈ Finset.range (k + 1), (j + 1)) = (k + 1).factorial := by
    clear * -
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, mul_comm, ← Nat.factorial_succ]
  have hlhs_eq : (∑ j ∈ Finset.range (k + 1), (N - 1 - j).factorization p) =
      ∑ j ∈ Finset.range (k + 1), (j + 1).factorization p := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j + 1 ≤ k + 1 := by
      have := Finset.mem_range.mp hj
      omega
    have hnj : N - 1 - j = N - (j + 1) := by omega
    rw [hnj]
    have hjdvd : j + 1 ∣ (k + 1).factorial := Nat.dvd_factorial (by omega) hj_le
    have hj_val : (j + 1).factorization p ≤ ((k + 1).factorial).factorization p :=
      Nat.factorization_le_iff_dvd (by omega) (Nat.factorial_ne_zero _) |>.mpr hjdvd p
    exact c2_factorization_sub_of_lt hp (by omega) (by omega) (by omega)
  have hsum_eq : (∑ j ∈ Finset.range (k + 1), (j + 1).factorization p) =
      ((k + 1).factorial).factorization p := by
    rw [← hprod_eq, Nat.factorization_prod (fun j _ => Nat.succ_ne_zero j), Finsupp.finsetSum_apply]
  have hcb_ge : N.factorization p ≤ (N - 1).centralBinom.factorization p :=
    c2_centralBinom_factorization_ge_of_dvd_succ hp (by omega) (Nat.ordProj_dvd N p)
  rw [hlhs_eq, hsum_eq]
  omega

def c2_GeneralShiftInteriorGap : Prop :=
  ∀ k : ℕ, 4 < k →
    ∃ N : ℕ, k + 1 < N ∧
      let n := N - 1
      ∀ j ∈ Finset.range (k + 1), ∀ p : ℕ, p.Prime →
        N.factorization p ≤ ((k + 1).factorial).factorization p →
        p ∣ n - j →
        ((k < p → p ^ 2 ≤ 2 * n) ∧
         ((p ≤ k ∨ p ^ 2 ≤ n) →
          (p ≤ k ∨ p ^ 2 ∣ n - j ∨ ∀ e : ℕ, 1 ≤ e → ¬ (n < p ^ e ∧ p ^ e ≤ 2 * n)) →
          (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) ≤ n.centralBinom.factorization p))

lemma c2_target_of_general_shift_gap (h_gap : c2_GeneralShiftInteriorGap) :
    True ↔ ∀ (k : ℕ), ∃ n, (n - k) * n.descFactorial k ∣ n.centralBinom := by
  apply c3_target_of_fallingProd_bridge
  intro k
  by_cases hk : k ≤ 4
  · exact c5_exists_witness_le_four hk
  · rcases h_gap k (by omega) with ⟨N, hkN, hcond⟩
    set n := N - 1
    refine ⟨n, ?_⟩
    have hkn : k < n := by
      dsimp [n]
      omega
    rw [c3_fallingProd_dvd_centralBinom_iff_factorization hkn]
    intro p hp
    by_cases hltN : ((k + 1).factorial).factorization p < N.factorization p
    · exact c2_shift_prime_pass_of_lt_factorization hp hkN hltN
    · have hleN : N.factorization p ≤ ((k + 1).factorial).factorization p := by omega
      by_cases hex : ∃ j ∈ Finset.range (k + 1), p ∣ n - j
      · rcases hex with ⟨j, hj, hdj⟩
        rcases hcond j hj p hp hleN hdj with ⟨hle2n, hrem⟩
        by_cases hpk : p ≤ k
        · exact hrem (Or.inl hpk) (Or.inl hpk)
        · have hkp : k < p := by omega
          by_cases hlt2 : n < p ^ 2
          · exact c2_upper_sqrt_window_pass hp hkp hkn hj hdj hlt2 (hle2n hkp)
          · have hp2_le : p ^ 2 ≤ n := by omega
            by_cases hwin : ∃ e : ℕ, 1 ≤ e ∧ n < p ^ e ∧ p ^ e ≤ 2 * n
            · by_cases hp2_dvd : p ^ 2 ∣ n - j
              · exact hrem (Or.inr hp2_le) (Or.inr (Or.inl hp2_dvd))
              · rcases hwin with ⟨e, he, hlt_e, hle_e⟩
                exact c2_root_window_squarefree_pass hp hkp hkn hj hdj hp2_dvd he hlt_e hle_e
            · apply hrem (Or.inr hp2_le)
              right; right
              intro e he hce
              exact hwin ⟨e, he, hce.1, hce.2⟩
      · have hzero : (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hndvd : ¬ p ∣ n - i := fun h => hex ⟨i, hi, h⟩
          exact Nat.factorization_eq_zero_of_not_dvd hndvd
        rw [hzero]
        exact Nat.zero_le _

lemma c2_centralBinom_factorization_ge_of_dvd_add {n t p r a : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (hr : 1 ≤ r) (h2t : 2 * t ≤ p ^ r) (hdvd : p ^ a ∣ n + t) :
    a + 1 - r ≤ n.centralBinom.factorization p := by
  set b := max (Nat.log p (2 * n) + 1) (a + 1)
  have hb : 2 * n < p ^ b := by
    have h1 : 2 * n < p ^ (Nat.log p (2 * n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
    have h2 : p ^ (Nat.log p (2 * n) + 1) ≤ p ^ b :=
      Nat.pow_le_pow_right hp.pos (le_max_left _ _)
    omega
  have hS : Finset.Ico r (a + 1) ⊆ Finset.Ico 1 b := by
    intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    have : a + 1 ≤ b := le_max_right _ _
    omega
  have hcarry : ∀ j ∈ Finset.Ico r (a + 1), p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hpj_dvd : p ^ j ∣ n + t := dvd_trans (pow_dvd_pow p (by omega)) hdvd
    have hpr_le : p ^ r ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
    have h2tj : 2 * t ≤ p ^ j := le_trans h2t hpr_le
    rcases hpj_dvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq0' : q = 0 := by omega
      subst hq0'
      simp only [mul_zero] at hq
      omega
    have hmod : n % p ^ j = p ^ j - t := by
      have hn_eq : n = p ^ j * (q - 1) + (p ^ j - t) := by
        have h1 : p ^ j * (q - 1) + p ^ j = p ^ j * q := by
          calc p ^ j * (q - 1) + p ^ j = p ^ j * (q - 1 + 1) := by ring
            _ = p ^ j * q := by rw [Nat.sub_add_cancel hq_pos]
        omega
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  have hcb := c5_kummer_carry_card_le hp hb (Finset.Ico r (a + 1)) hS hcarry
  simp only [Nat.card_Ico] at hcb
  exact hcb

lemma c2_add_shift_prime_pass {k N t p r a : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (htkN : t + k < N) (hr : 1 ≤ r) (h2t : 2 * t ≤ p ^ r)
    (hdvd : p ^ a ∣ N)
    (hlt : ((k + t).factorial).factorization p < a)
    (hsum_le : ((k + t).factorial).factorization p + r ≤ a + 1) :
    (∑ j ∈ Finset.range (k + 1), (N - t - j).factorization p) ≤
      (N - t).centralBinom.factorization p := by
  have hN_ne : N ≠ 0 := by omega
  have ha_le : a ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN_ne).mp hdvd
  have hprod_dvd : (∏ j ∈ Finset.range (k + 1), (t + j)) ∣ (k + t).factorial := by
    clear * - ht
    induction k with
    | zero =>
      simp only [Finset.prod_range_one, add_zero, zero_add]
      exact Nat.dvd_factorial (by omega) le_rfl
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hfac : (k + 1 + t).factorial = (k + t).factorial * (t + (k + 1)) := by
        have h1 : k + 1 + t = (k + t) + 1 := by omega
        rw [h1, Nat.factorial_succ, mul_comm]
        congr 1
        omega
      rw [hfac]
      exact mul_dvd_mul_right ih (t + (k + 1))
  have hlhs_eq : (∑ j ∈ Finset.range (k + 1), (N - t - j).factorization p) =
      ∑ j ∈ Finset.range (k + 1), (t + j).factorization p := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnj : N - t - j = N - (t + j) := by omega
    rw [hnj]
    have hjdvd : t + j ∣ (k + t).factorial := Nat.dvd_factorial (by omega) (by omega)
    have hj_val : (t + j).factorization p ≤ ((k + t).factorial).factorization p :=
      (Nat.factorization_le_iff_dvd (by omega) (Nat.factorial_ne_zero _)).mpr hjdvd p
    exact c2_factorization_sub_of_lt hp (by omega) (by omega) (by omega)
  have hprod_ne : (∏ j ∈ Finset.range (k + 1), (t + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by omega)
  have hlhs_le : (∑ j ∈ Finset.range (k + 1), (N - t - j).factorization p) ≤
      ((k + t).factorial).factorization p := by
    rw [hlhs_eq]
    have hsum_eq : (∑ j ∈ Finset.range (k + 1), (t + j).factorization p) =
        (∏ j ∈ Finset.range (k + 1), (t + j)).factorization p := by
      rw [Nat.factorization_prod (fun j _ => by omega), Finsupp.finsetSum_apply]
    rw [hsum_eq]
    exact (Nat.factorization_le_iff_dvd hprod_ne (Nat.factorial_ne_zero _)).mpr hprod_dvd p
  have hNt : N - t + t = N := Nat.sub_add_cancel (by omega)
  have hcb_ge : a + 1 - r ≤ (N - t).centralBinom.factorization p :=
    c2_centralBinom_factorization_ge_of_dvd_add hp ht hr h2t (by rw [hNt]; exact hdvd)
  omega

lemma c2_centralBinom_factorization_le_log {n p : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p ≤ Nat.log p (2 * n) := by
  have hb : 2 * n < p ^ (Nat.log p (2 * n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
  rw [c5_kummer_centralBinom_ge_of_ge hp hb]
  calc (∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0)
      ≤ ∑ _j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), 1 := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs <;> omega
    _ = (Finset.Ico 1 (Nat.log p (2 * n) + 1)).card := by simp
    _ = Nat.log p (2 * n) := by simp

lemma c2_pow_sum_factorization_le_two_mul_of_dvd {k n p : ℕ} (hp : p.Prime) (hkn : k < n)
    (hdvd : c1_fallingProd k n ∣ n.centralBinom) :
    p ^ (∑ j ∈ Finset.range (k + 1), (n - j).factorization p) ≤ 2 * n := by
  have hle1 : (∑ j ∈ Finset.range (k + 1), (n - j).factorization p) ≤ n.centralBinom.factorization p :=
    (c3_fallingProd_dvd_centralBinom_iff_factorization hkn).mp hdvd p hp
  have hle2 : n.centralBinom.factorization p ≤ Nat.log p (2 * n) :=
    c2_centralBinom_factorization_le_log hp
  calc p ^ (∑ j ∈ Finset.range (k + 1), (n - j).factorization p)
      ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos (le_trans hle1 hle2)
    _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)

lemma c2_pow_dvd_centralBinom_of_dvd_succ {N p a : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hdvd : p ^ a ∣ N) :
    p ^ a ∣ (N - 1).centralBinom :=
  (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos (N - 1)).ne').mpr
    (c2_centralBinom_factorization_ge_of_dvd_succ hp hN hdvd)

lemma c2_pow_dvd_centralBinom_of_dvd_add {n t p r a : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (hr : 1 ≤ r) (h2t : 2 * t ≤ p ^ r) (hdvd : p ^ a ∣ n + t) :
    p ^ (a + 1 - r) ∣ n.centralBinom :=
  (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mpr
    (c2_centralBinom_factorization_ge_of_dvd_add hp ht hr h2t hdvd)

lemma c2_lt_of_fallingProd_dvd_centralBinom {k n : ℕ}
    (hdvd : c1_fallingProd k n ∣ n.centralBinom) :
    k < n := by
  by_contra hle
  have hle' : n ≤ k := Nat.le_of_not_lt hle
  rw [c1_fallingProd_eq_zero_of_le hle', zero_dvd_iff] at hdvd
  exact (Nat.centralBinom_pos n).ne' hdvd

lemma c2_sum_range_mono (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.range a, f j) ≤ ∑ j ∈ Finset.range b, f j := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h
      exact le_rfl
    · have hab' : a ≤ b := by omega
      rw [Finset.sum_range_succ]
      exact le_trans (ih hab') (Nat.le_add_right _ _)

lemma c2_fallingProd_dvd_centralBinom_of_le {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂)
    (hdvd : c1_fallingProd k₂ n ∣ n.centralBinom) :
    c1_fallingProd k₁ n ∣ n.centralBinom := by
  have hk2n : k₂ < n := c2_lt_of_fallingProd_dvd_centralBinom hdvd
  have hk1n : k₁ < n := by omega
  rw [c3_fallingProd_dvd_centralBinom_iff_factorization hk1n]
  intro p hp
  have h2 := (c3_fallingProd_dvd_centralBinom_iff_factorization hk2n).mp hdvd p hp
  exact le_trans (c2_sum_range_mono (fun j => (n - j).factorization p) (by omega)) h2

lemma c2_le_sum_range (f : ℕ → ℕ) {j m : ℕ} (hjm : j < m) :
    f j ≤ ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases h : j = m
    · subst h
      exact Nat.le_add_left _ _
    · exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

lemma c2_prime_pow_le_two_mul_of_dvd {k n p j : ℕ} (hp : p.Prime)
    (hj : j ∈ Finset.range (k + 1)) (hdvd : c1_fallingProd k n ∣ n.centralBinom) :
    p ^ ((n - j).factorization p) ≤ 2 * n := by
  have hkn : k < n := c2_lt_of_fallingProd_dvd_centralBinom hdvd
  have hjlt : j < k + 1 := Finset.mem_range.mp hj
  have hle : (n - j).factorization p ≤ ∑ i ∈ Finset.range (k + 1), (n - i).factorization p :=
    c2_le_sum_range (fun i => (n - i).factorization p) hjlt
  exact le_trans (Nat.pow_le_pow_right hp.pos hle)
    (c2_pow_sum_factorization_le_two_mul_of_dvd hp hkn hdvd)

lemma c3_kummer_quotient_le_of_lt {M p e j : ℕ} (hp : p.Prime) (hj : j < p ^ e) :
    M.centralBinom.factorization p ≤ (M * p ^ e + j).centralBinom.factorization p := by
  set n := M * p ^ e + j
  set b := Nat.log p (2 * M + 2) + 1
  have hMb2 : 2 * M + 2 < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt (2 * M + 2)
  have hMb : 2 * M < p ^ b := by omega
  have hnb : 2 * n < p ^ (e + b) := by
    rw [Nat.pow_add, mul_comm (p ^ e)]
    have h1 : 2 * n < (2 * M + 2) * p ^ e := by dsimp [n]; nlinarith
    have h2 : (2 * M + 2) * p ^ e ≤ p ^ b * p ^ e := Nat.mul_le_mul_right (p ^ e) (le_of_lt hMb2)
    omega
  rw [c5_kummer_centralBinom_ge_of_ge hp hMb, c5_kummer_centralBinom_ge_of_ge hp hnb]
  have hsub : (Finset.Ico 1 b).image (fun t => e + t) ⊆ Finset.Ico 1 (e + b) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    rw [Finset.mem_Ico] at ht ⊢
    omega
  calc
    ∑ t ∈ Finset.Ico 1 b, (if p ^ t ≤ 2 * (M % p ^ t) then 1 else 0)
        ≤ ∑ t ∈ Finset.Ico 1 b, (if p ^ (e + t) ≤ 2 * (n % p ^ (e + t)) then 1 else 0) := by
          apply Finset.sum_le_sum
          intro t _
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            apply h2
            have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
            have hmod : n % p ^ (e + t) = (M % p ^ t) * p ^ e + j := by
              dsimp [n]
              rw [Nat.pow_add, mul_comm (p ^ e)]
              have hdiv : M * p ^ e + j = (M % p ^ t * p ^ e + j) + (p ^ t * p ^ e) * (M / p ^ t) := by
                have hM : p ^ t * (M / p ^ t) + M % p ^ t = M := Nat.div_add_mod M (p ^ t)
                calc
                  M * p ^ e + j = (p ^ t * (M / p ^ t) + M % p ^ t) * p ^ e + j := by rw [hM]
                  _ = (M % p ^ t * p ^ e + j) + (p ^ t * p ^ e) * (M / p ^ t) := by ring
              rw [hdiv, Nat.add_mul_mod_self_left]
              apply Nat.mod_eq_of_lt
              have hlt : M % p ^ t < p ^ t := Nat.mod_lt M hpt_pos
              have hle : (M % p ^ t + 1) * p ^ e ≤ p ^ t * p ^ e := Nat.mul_le_mul_right (p ^ e) hlt
              nlinarith
            rw [hmod, Nat.pow_add, mul_comm (p ^ e)]
            have hmul : p ^ t * p ^ e ≤ 2 * (M % p ^ t) * p ^ e := Nat.mul_le_mul_right (p ^ e) h1
            linarith
          · exact Nat.zero_le 1
          · exact le_rfl
    _ = ∑ x ∈ (Finset.Ico 1 b).image (fun t => e + t), (if p ^ x ≤ 2 * (n % p ^ x) then 1 else 0) := by
          rw [Finset.sum_image]
          intro a _ c _ hac
          dsimp at hac
          omega
    _ ≤ ∑ x ∈ Finset.Ico 1 (e + b), (if p ^ x ≤ 2 * (n % p ^ x) then 1 else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro _ _ _
          exact Nat.zero_le _

lemma c3_kummer_quotient_le {M p e j : ℕ} (hp : p.Prime) (hj : 2 * j < p ^ e) :
    M.centralBinom.factorization p ≤ (M * p ^ e + j).centralBinom.factorization p :=
  c3_kummer_quotient_le_of_lt hp (by omega)

lemma c3_kummer_quotient_pow_dvd {M p e j a : ℕ} (hp : p.Prime) (hj : j < p ^ e)
    (hdvd : p ^ a ∣ M.centralBinom) :
    p ^ a ∣ (M * p ^ e + j).centralBinom := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne'] at hdvd ⊢
  exact le_trans hdvd (c3_kummer_quotient_le_of_lt hp hj)

lemma c3_kummer_quotient_add_eq {M p e j : ℕ} (hp : p.Prime) (hj : 2 * j < p ^ e) :
    (M * p ^ e + j).centralBinom.factorization p =
      M.centralBinom.factorization p + j.centralBinom.factorization p := by
  set n := M * p ^ e + j
  set b := Nat.log p (2 * M + 2) + 1
  have hMb2 : 2 * M + 2 < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt (2 * M + 2)
  have hMb : 2 * M < p ^ b := by omega
  have hnb : 2 * n < p ^ (e + b) := by
    rw [Nat.pow_add, mul_comm (p ^ e)]
    have h1 : 2 * n < (2 * M + 2) * p ^ e := by dsimp [n]; nlinarith
    have h2 : (2 * M + 2) * p ^ e ≤ p ^ b * p ^ e := Nat.mul_le_mul_right (p ^ e) (le_of_lt hMb2)
    omega
  have hjb : 2 * j < p ^ (e + 1) := by
    have hle : p ^ e ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ e)
    omega
  rw [c5_kummer_centralBinom_ge_of_ge hp hnb,
      c5_kummer_centralBinom_ge_of_ge hp hMb,
      c5_kummer_centralBinom_ge_of_ge hp hjb]
  have hsplit : Finset.Ico 1 (e + b) = Finset.Ico 1 (e + 1) ∪ Finset.Ico (e + 1) (e + b) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico 1 (e + 1)) (Finset.Ico (e + 1) (e + b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_comm]
  congr 1
  · have himg : Finset.Ico (e + 1) (e + b) = (Finset.Ico 1 b).image (fun t => e + t) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_image]
      constructor
      · intro hx
        exact ⟨x - e, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩
        omega
    rw [himg, Finset.sum_image (by intro a _ c _ hac; dsimp at hac; omega)]
    apply Finset.sum_congr rfl
    intro t _
    have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
    have hmod : n % p ^ (e + t) = (M % p ^ t) * p ^ e + j := by
      dsimp [n]
      rw [Nat.pow_add, mul_comm (p ^ e)]
      have hdiv : M * p ^ e + j = (M % p ^ t * p ^ e + j) + (p ^ t * p ^ e) * (M / p ^ t) := by
        have hM : p ^ t * (M / p ^ t) + M % p ^ t = M := Nat.div_add_mod M (p ^ t)
        calc
          M * p ^ e + j = (p ^ t * (M / p ^ t) + M % p ^ t) * p ^ e + j := by rw [hM]
          _ = (M % p ^ t * p ^ e + j) + (p ^ t * p ^ e) * (M / p ^ t) := by ring
      rw [hdiv, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hlt : M % p ^ t < p ^ t := Nat.mod_lt M hpt_pos
      have hle : (M % p ^ t + 1) * p ^ e ≤ p ^ t * p ^ e := Nat.mul_le_mul_right (p ^ e) hlt
      nlinarith
    have hiff : p ^ (e + t) ≤ 2 * (n % p ^ (e + t)) ↔ p ^ t ≤ 2 * (M % p ^ t) := by
      rw [hmod, Nat.pow_add, mul_comm (p ^ e)]
      constructor
      · intro h
        by_contra hnot
        have hlt : 2 * (M % p ^ t) < p ^ t := lt_of_not_ge hnot
        have hle : 2 * (M % p ^ t) + 1 ≤ p ^ t := hlt
        have hmul : (2 * (M % p ^ t) + 1) * p ^ e ≤ p ^ t * p ^ e := Nat.mul_le_mul_right (p ^ e) hle
        linarith
      · intro h
        have hmul : p ^ t * p ^ e ≤ 2 * (M % p ^ t) * p ^ e := Nat.mul_le_mul_right (p ^ e) h
        linarith
    simp [hiff]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hmod : n % p ^ k = j % p ^ k := by
      dsimp [n]
      have hdvd : p ^ k ∣ p ^ e := pow_dvd_pow p (by omega)
      rcases hdvd with ⟨c, hc⟩
      rw [hc]
      have hre : M * (p ^ k * c) + j = j + p ^ k * (M * c) := by ring
      rw [hre, Nat.add_mul_mod_self_left]
    rw [hmod]

lemma c3_kummer_quotient_mul_pow_eq {M p e : ℕ} (hp : p.Prime) :
    (M * p ^ e).centralBinom.factorization p = M.centralBinom.factorization p := by
  have h0 : 2 * 0 < p ^ e := by
    simpa using pow_pos hp.pos e
  have h := c3_kummer_quotient_add_eq (M := M) (j := 0) hp h0
  simpa using h

lemma c3_centralBinom_factorization_eq_zero_of_two_mul_lt {j p : ℕ} (hp : p.Prime)
    (hj : 2 * j < p) : j.centralBinom.factorization p = 0 := by
  have hb : 2 * j < p ^ 1 := by simpa using hj
  rw [c5_kummer_centralBinom_ge_of_ge hp hb]
  simp

lemma c3_kummer_quotient_eq_of_two_mul_lt {M p e j : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hj : 2 * j < p) :
    (M * p ^ e + j).centralBinom.factorization p = M.centralBinom.factorization p := by
  have hpe : p ≤ p ^ e := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hjpe : 2 * j < p ^ e := lt_of_lt_of_le hj hpe
  rw [c3_kummer_quotient_add_eq hp hjpe, c3_centralBinom_factorization_eq_zero_of_two_mul_lt hp hj,
    add_zero]

lemma c3_kummer_quotient_succ_le_of_half {M p e j : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hj_lt : j < p ^ e) (hj_ge : p ^ e ≤ 2 * j) :
    M.centralBinom.factorization p + 1 ≤ (M * p ^ e + j).centralBinom.factorization p := by
  set n := M * p ^ e + j
  set b := Nat.log p (2 * M + 2) + 1
  have hMb2 : 2 * M + 2 < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt (2 * M + 2)
  have hMb : 2 * M < p ^ b := by omega
  have hnb : 2 * n < p ^ (e + b) := by
    rw [Nat.pow_add, mul_comm (p ^ e)]
    have h1 : 2 * n < (2 * M + 2) * p ^ e := by dsimp [n]; nlinarith
    have h2 : (2 * M + 2) * p ^ e ≤ p ^ b * p ^ e := Nat.mul_le_mul_right (p ^ e) (le_of_lt hMb2)
    omega
  rw [c5_kummer_centralBinom_ge_of_ge hp hMb, c5_kummer_centralBinom_ge_of_ge hp hnb]
  set S := (Finset.Ico 1 b).image (fun t => e + t)
  have he_not_mem : e ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hte⟩
    rw [Finset.mem_Ico] at ht
    omega
  have hsub : insert e S ⊆ Finset.Ico 1 (e + b) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · rw [Finset.mem_Ico]
      have hb_pos : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
      omega
    · rcases Finset.mem_image.mp hxS with ⟨t, ht, rfl⟩
      rw [Finset.mem_Ico] at ht ⊢
      omega
  have hcarry_e : p ^ e ≤ 2 * (n % p ^ e) := by
    have hmod : n % p ^ e = j := by
      dsimp [n]
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
    rw [hmod]
    exact hj_ge
  calc
    (∑ t ∈ Finset.Ico 1 b, (if p ^ t ≤ 2 * (M % p ^ t) then 1 else 0)) + 1
        ≤ (∑ t ∈ Finset.Ico 1 b, (if p ^ (e + t) ≤ 2 * (n % p ^ (e + t)) then 1 else 0)) + 1 := by
          apply Nat.add_le_add_right
          apply Finset.sum_le_sum
          intro t _
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            apply h2
            have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
            have hmod : n % p ^ (e + t) = (M % p ^ t) * p ^ e + j := by
              dsimp [n]
              rw [Nat.pow_add, mul_comm (p ^ e)]
              have hdiv : M * p ^ e + j = (M % p ^ t * p ^ e + j) + (p ^ t * p ^ e) * (M / p ^ t) := by
                have hM : p ^ t * (M / p ^ t) + M % p ^ t = M := Nat.div_add_mod M (p ^ t)
                calc
                  M * p ^ e + j = (p ^ t * (M / p ^ t) + M % p ^ t) * p ^ e + j := by rw [hM]
                  _ = (M % p ^ t * p ^ e + j) + (p ^ t * p ^ e) * (M / p ^ t) := by ring
              rw [hdiv, Nat.add_mul_mod_self_left]
              apply Nat.mod_eq_of_lt
              have hlt : M % p ^ t < p ^ t := Nat.mod_lt M hpt_pos
              have hle : (M % p ^ t + 1) * p ^ e ≤ p ^ t * p ^ e := Nat.mul_le_mul_right (p ^ e) hlt
              nlinarith
            rw [hmod, Nat.pow_add, mul_comm (p ^ e)]
            have hmul : p ^ t * p ^ e ≤ 2 * (M % p ^ t) * p ^ e := Nat.mul_le_mul_right (p ^ e) h1
            linarith
          · exact Nat.zero_le 1
          · exact le_rfl
    _ = (∑ x ∈ S, (if p ^ x ≤ 2 * (n % p ^ x) then 1 else 0)) +
          (if p ^ e ≤ 2 * (n % p ^ e) then 1 else 0) := by
          simp only [hcarry_e, ite_true]
          congr 1
          dsimp [S]
          rw [Finset.sum_image]
          intro a _ c _ hac
          dsimp at hac
          omega
    _ = ∑ x ∈ insert e S, (if p ^ x ≤ 2 * (n % p ^ x) then 1 else 0) := by
          rw [Finset.sum_insert he_not_mem, add_comm]
    _ ≤ ∑ x ∈ Finset.Ico 1 (e + b), (if p ^ x ≤ 2 * (n % p ^ x) then 1 else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro _ _ _
          exact Nat.zero_le _

lemma c3_prime_pow_sq_le_two_mul_of_dvd_self {n p e : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hdvd_n : p ^ e ∣ n) (hdvd_cb : p ^ e ∣ n.centralBinom) :
    p ^ (2 * e) ≤ 2 * n := by
  rcases hdvd_n with ⟨M, hM⟩
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, mul_zero] at hM
    omega
  have hfac : e ≤ n.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').1 hdvd_cb
  have hq : n.centralBinom.factorization p = M.centralBinom.factorization p := by
    rw [hM, mul_comm]
    exact c3_kummer_quotient_mul_pow_eq hp
  have hlog : M.centralBinom.factorization p ≤ Nat.log p (2 * M) :=
    c2_centralBinom_factorization_le_log hp
  have hpow : p ^ e ≤ 2 * M := by
    calc
      p ^ e ≤ p ^ (Nat.log p (2 * M)) := Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ 2 * M := Nat.pow_log_le_self p (by omega)
  calc
    p ^ (2 * e) = p ^ e * p ^ e := by rw [two_mul, Nat.pow_add]
    _ ≤ (2 * M) * p ^ e := Nat.mul_le_mul_right (p ^ e) hpow
    _ = 2 * n := by rw [hM]; ring

lemma c3_prime_pow_sq_le_two_mul_of_dvd_shift {n p e j : ℕ} (hp : p.Prime)
    (hj : 2 * j < p) (hjn : j < n)
    (hdvd_sub : p ^ e ∣ n - j) (hdvd_cb : p ^ e ∣ n.centralBinom) :
    p ^ (2 * e) ≤ 2 * (n - j) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
    omega
  · rcases hdvd_sub with ⟨M, hM⟩
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
      rw [hM0, mul_zero] at hM
      omega
    have hn_eq : n = M * p ^ e + j := by
      have hsub : n - j + j = n := Nat.sub_add_cancel (le_of_lt hjn)
      rw [← hsub, hM, mul_comm]
    have hfac : e ≤ n.centralBinom.factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').1 hdvd_cb
    have hq : n.centralBinom.factorization p = M.centralBinom.factorization p := by
      rw [hn_eq]
      exact c3_kummer_quotient_eq_of_two_mul_lt hp he hj
    have hlog : M.centralBinom.factorization p ≤ Nat.log p (2 * M) :=
      c2_centralBinom_factorization_le_log hp
    have hpow : p ^ e ≤ 2 * M := by
      calc
        p ^ e ≤ p ^ (Nat.log p (2 * M)) := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ 2 * M := Nat.pow_log_le_self p (by omega)
    calc
      p ^ (2 * e) = p ^ e * p ^ e := by rw [two_mul, Nat.pow_add]
      _ ≤ (2 * M) * p ^ e := Nat.mul_le_mul_right (p ^ e) hpow
      _ = 2 * (n - j) := by rw [hM]; ring

lemma c3_prime_pow_sq_le_two_mul_of_fallingProd_dvd {k n p j : ℕ} (hp : p.Prime)
    (hjp : 2 * j < p) (hjk : j ≤ k) (hdvd : c1_fallingProd k n ∣ n.centralBinom) :
    p ^ (2 * (n - j).factorization p) ≤ 2 * (n - j) := by
  have hkn : k < n := c2_lt_of_fallingProd_dvd_centralBinom hdvd
  have hjn : j < n := lt_of_le_of_lt hjk hkn
  have hdvd_sub : p ^ (n - j).factorization p ∣ n - j := Nat.ordProj_dvd (n - j) p
  have hmem : j ∈ Finset.Icc 0 k := Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjk⟩
  have hsub_dvd_fp : n - j ∣ c1_fallingProd k n := by
    rw [c1_fallingProd_eq_Icc]
    exact Finset.dvd_prod_of_mem (fun i => n - i) hmem
  have hdvd_cb : p ^ (n - j).factorization p ∣ n.centralBinom :=
    dvd_trans hdvd_sub (dvd_trans hsub_dvd_fp hdvd)
  exact c3_prime_pow_sq_le_two_mul_of_dvd_shift hp hjp hjn hdvd_sub hdvd_cb

lemma c3_prime_dvd_centralBinom_of_carry {n p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hcarry : p ^ m ≤ 2 * (n % p ^ m)) : p ∣ n.centralBinom := by
  set b := max (Nat.log p (2 * n) + 1) (m + 1)
  have hb : 2 * n < p ^ b := by
    have h1 : 2 * n < p ^ (Nat.log p (2 * n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
    have h2 : p ^ (Nat.log p (2 * n) + 1) ≤ p ^ b := Nat.pow_le_pow_right hp.pos (le_max_left _ _)
    omega
  have hS : ({m} : Finset ℕ) ⊆ Finset.Ico 1 b := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx, Finset.mem_Ico]
    exact ⟨hm, lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)⟩
  have hcard : 1 ≤ n.centralBinom.factorization p := by
    have h := c5_kummer_carry_card_le hp hb {m} hS (by intro x hx; rw [Finset.mem_singleton] at hx; rw [hx]; exact hcarry)
    simpa using h
  have hpow : p ^ 1 ∣ n.centralBinom :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').2 hcard
  simpa using hpow

lemma c3_toy_balanced_shift_dvd_centralBinom {r s j : ℕ} (hr : r.Prime) (hs : s.Prime)
    (h1 : 3 * r ≤ 2 * s) (h2 : s < 2 * r) (hj : j < r) :
    r * s ∣ (r * s + j).centralBinom := by
  have hr2 : 2 ≤ r := hr.two_le
  have hrs : r < s := by omega
  have hcop : Nat.Coprime r s := (Nat.coprime_primes hr hs).2 hrs.ne
  apply hcop.mul_dvd_of_dvd_of_dvd
  · apply c3_prime_dvd_centralBinom_of_carry hr (m := 2) (by decide)
    have hmod : (r * s + j) % r ^ 2 = (s - r) * r + j := by
      have hdecomp : r * s + j = ((s - r) * r + j) + r ^ 2 * 1 := by
        have hsr : r * s = r * (s - r) + r * r := by
          rw [← mul_add, Nat.sub_add_cancel (le_of_lt hrs)]
        nlinarith [sq r]
      rw [hdecomp, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hsub : s - r + 1 ≤ r := by omega
      have hmul : (s - r + 1) * r ≤ r * r := Nat.mul_le_mul_right r hsub
      nlinarith [sq r]
    rw [hmod]
    have h3 : r ≤ 2 * (s - r) := by omega
    have h4 : r * r ≤ 2 * (s - r) * r := Nat.mul_le_mul_right r h3
    nlinarith [sq r]
  · apply c3_prime_dvd_centralBinom_of_carry hs (m := 2) (by decide)
    have hlt : r * s + j < s ^ 2 := by
      have hmul : (r + 1) * s ≤ s * s := Nat.mul_le_mul_right s hrs
      nlinarith [sq s]
    rw [Nat.mod_eq_of_lt hlt]
    have hmul : s * s ≤ 2 * r * s := by
      have hle : s ≤ 2 * r := le_of_lt h2
      exact Nat.mul_le_mul_right s hle
    nlinarith [sq s]

lemma c3_toy_even_semiprime_dvd_centralBinom {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (h1 : 5 * p ≤ 4 * q) (h2 : 3 * q ≤ 4 * p) :
    2 * p * q ∣ (2 * p * q).centralBinom := by
  have hpq : p < q := by omega
  have h2q : 2 < q := by omega
  have hcop2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2.ne
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 h2q.ne
  have hcoppq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq.ne
  have hcop2pq : Nat.Coprime (2 * p) q := hcop2q.mul_left hcoppq
  have h2dvd : 2 ∣ (2 * p * q).centralBinom := by
    set n := 2 * p * q
    have hn_pos : 0 < n := by dsimp [n]; positivity
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hle : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
      rw [Nat.pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn_pos.ne')
    have hcard : 1 ≤ n.centralBinom.factorization 2 :=
      c2_one_le_centralBinom_of_root_window Nat.prime_two (Nat.succ_le_succ (Nat.zero_le _)) hlt hle
    have hpow : 2 ^ 1 ∣ n.centralBinom :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').2 hcard
    simpa using hpow
  have hpdvd : p ∣ (2 * p * q).centralBinom := by
    apply c3_prime_dvd_centralBinom_of_carry hp (m := 2) (by decide)
    have hmod : (2 * p * q) % p ^ 2 = (2 * q - 2 * p) * p := by
      have hdecomp : 2 * p * q = (2 * q - 2 * p) * p + p ^ 2 * 2 := by
        have hsub : 2 * p ≤ 2 * q := by omega
        have hmul : (2 * q - 2 * p) * p + 2 * p * p = 2 * q * p := by
          rw [← add_mul, Nat.sub_add_cancel hsub]
        nlinarith [sq p]
      rw [hdecomp, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hlt : 2 * q - 2 * p < p := by omega
      have hmul : (2 * q - 2 * p) * p < p * p := Nat.mul_lt_mul_of_pos_right hlt hp.pos
      nlinarith [sq p]
    rw [hmod]
    have h3 : p ≤ 2 * (2 * q - 2 * p) := by omega
    have h4 : p * p ≤ 2 * (2 * q - 2 * p) * p := Nat.mul_le_mul_right p h3
    nlinarith [sq p]
  have hqdvd : q ∣ (2 * p * q).centralBinom := by
    apply c3_prime_dvd_centralBinom_of_carry hq (m := 2) (by decide)
    have hmod : (2 * p * q) % q ^ 2 = (2 * p - q) * q := by
      have hdecomp : 2 * p * q = (2 * p - q) * q + q ^ 2 * 1 := by
        have hsub : q ≤ 2 * p := by omega
        have hmul : (2 * p - q) * q + q * q = 2 * p * q := by
          rw [← add_mul, Nat.sub_add_cancel hsub]
        nlinarith [sq q]
      rw [hdecomp, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hlt : 2 * p - q < q := by omega
      have hmul : (2 * p - q) * q < q * q := Nat.mul_lt_mul_of_pos_right hlt hq.pos
      nlinarith [sq q]
    rw [hmod]
    have h3 : q ≤ 2 * (2 * p - q) := by omega
    have h4 : q * q ≤ 2 * (2 * p - q) * q := Nat.mul_le_mul_right q h3
    nlinarith [sq q]
  exact hcop2pq.mul_dvd_of_dvd_of_dvd (hcop2p.mul_dvd_of_dvd_of_dvd h2dvd hpdvd) hqdvd

lemma c3_toy_k1_balanced_pair_dvd_centralBinom {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp2 : 2 < p) (h1 : 5 * p ≤ 4 * q) (h2 : 3 * q ≤ 4 * p)
    (h3 : 3 * r ≤ 2 * s) (h4 : s < 2 * r) (heq : 2 * p * q = r * s + 1) :
    (2 * p * q - 1) * (2 * p * q).descFactorial 1 ∣ (2 * p * q).centralBinom := by
  simp only [Nat.descFactorial_one]
  have hsub : 2 * p * q - 1 = r * s := by omega
  rw [hsub]
  have hcop : Nat.Coprime (r * s) (2 * p * q) := by
    rw [heq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  apply hcop.mul_dvd_of_dvd_of_dvd
  · rw [heq]
    exact c3_toy_balanced_shift_dvd_centralBinom hr hs h3 h4 hr.one_lt
  · exact c3_toy_even_semiprime_dvd_centralBinom hp hq hp2 h1 h2

lemma c3_toy_k1_balanced_pair_nonvacuous :
    (2 * 997 * 1327 - 1) * (2 * 997 * 1327).descFactorial 1 ∣ (2 * 997 * 1327).centralBinom := by
  exact c3_toy_k1_balanced_pair_dvd_centralBinom
    (p := 997) (q := 1327) (r := 1229) (s := 2153)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)

lemma c3_toy_k1_fallingProd_dvd_centralBinom {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp2 : 2 < p) (h1 : 5 * p ≤ 4 * q) (h2 : 3 * q ≤ 4 * p)
    (h3 : 3 * r ≤ 2 * s) (h4 : s < 2 * r) (heq : 2 * p * q = r * s + 1) :
    c1_fallingProd 1 (2 * p * q) ∣ (2 * p * q).centralBinom := by
  rw [c3_fallingProd_eq_target_lhs]
  exact c3_toy_k1_balanced_pair_dvd_centralBinom hp hq hr hs hp2 h1 h2 h3 h4 heq

lemma c3_toy_k1_fallingProd_nonvacuous :
    c1_fallingProd 1 (2 * 997 * 1327) ∣ (2 * 997 * 1327).centralBinom := by
  rw [c3_fallingProd_eq_target_lhs]
  exact c3_toy_k1_balanced_pair_nonvacuous

lemma c3_prime_pow_sq_le_two_mul_of_fallingProd_dvd_zero {k n p : ℕ} (hp : p.Prime)
    (hdvd : c1_fallingProd k n ∣ n.centralBinom) :
    p ^ (2 * n.factorization p) ≤ 2 * n := by
  simpa using c3_prime_pow_sq_le_two_mul_of_fallingProd_dvd (j := 0) hp (by simpa using hp.pos)
    (Nat.zero_le k) hdvd

lemma c3_exists_k1_target_lhs_dvd_centralBinom :
    ∃ n : ℕ, (n - 1) * n.descFactorial 1 ∣ n.centralBinom :=
  ⟨2 * 997 * 1327, c3_toy_k1_balanced_pair_nonvacuous⟩

lemma c3_exists_k1_fallingProd_dvd_centralBinom :
    ∃ n : ℕ, c1_fallingProd 1 n ∣ n.centralBinom :=
  ⟨2 * 997 * 1327, c3_toy_k1_fallingProd_nonvacuous⟩

lemma c4_card_carries_le_centralBinom_factorization {n p : ℕ} (hp : p.Prime)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 1 ≤ m ∧ p ^ m ≤ 2 * (n % p ^ m)) :
    S.card ≤ n.centralBinom.factorization p := by
  by_cases hn : n = 0
  · subst hn
    have hEmpty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have h1 := (hS m hm).2
      have hpos : 0 < p ^ m := pow_pos hp.pos m
      simp only [Nat.zero_mod, mul_zero] at h1
      omega
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _
  · set b := Nat.log p (2 * n) + 1
    have hsub : S ⊆ Finset.Ico 1 b := by
      intro m hm
      rw [Finset.mem_Ico]
      refine ⟨(hS m hm).1, ?_⟩
      have hle : p ^ m ≤ 2 * n := by
        have hmod : n % p ^ m ≤ n := Nat.mod_le n (p ^ m)
        have h2 := (hS m hm).2
        omega
      have hlog : m ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
      omega
    have hcb_eq : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub2 : 2 * n - n = n := by omega
      rw [hsub2] at h
      simpa [mul_assoc] using h
    have hfac_eq : n.centralBinom.factorization p + 2 * n.factorial.factorization p =
        (2 * n).factorial.factorization p := by
      have h1 := congrArg (fun x => x.factorization p) hcb_eq
      rw [Nat.factorization_mul (Nat.centralBinom_ne_zero n)
            (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
          Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at h1
      simp only [Finsupp.coe_add, Pi.add_apply] at h1
      omega
    have hlog1 : Nat.log p n < b := by
      have hmono : Nat.log p n ≤ Nat.log p (2 * n) := Nat.log_mono_right (by omega)
      omega
    have hlog2 : Nat.log p (2 * n) < b := by omega
    have hf1 : n.factorial.factorization p = ∑ m ∈ Finset.Ico 1 b, n / p ^ m := by
      rw [Nat.factorization_def _ hp]
      exact @padicValNat_factorial p n b ⟨hp⟩ hlog1
    have hf2 : (2 * n).factorial.factorization p = ∑ m ∈ Finset.Ico 1 b, (2 * n) / p ^ m := by
      rw [Nat.factorization_def _ hp]
      exact @padicValNat_factorial p (2 * n) b ⟨hp⟩ hlog2
    have hcard : S.card = ∑ m ∈ Finset.Ico 1 b, if m ∈ S then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hflt : Finset.filter (fun m => m ∈ S) (Finset.Ico 1 b) = S := by
        ext m
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hm => ⟨hsub hm, hm⟩⟩
      rw [hflt]
    have hsum_le : S.card + 2 * ∑ m ∈ Finset.Ico 1 b, n / p ^ m ≤
        ∑ m ∈ Finset.Ico 1 b, (2 * n) / p ^ m := by
      rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro m _
      have hpos : 0 < p ^ m := pow_pos hp.pos m
      split_ifs with hm
      · have hdiv : p ^ m * (n / p ^ m) + n % p ^ m = n := Nat.div_add_mod n (p ^ m)
        have hcarry : p ^ m ≤ 2 * (n % p ^ m) := (hS m hm).2
        rw [Nat.le_div_iff_mul_le hpos]
        have hmul : (1 + 2 * (n / p ^ m)) * p ^ m = p ^ m + 2 * (p ^ m * (n / p ^ m)) := by ring
        rw [hmul]
        omega
      · simp only [zero_add]
        rw [Nat.le_div_iff_mul_le hpos]
        have hmul : 2 * (n / p ^ m) * p ^ m = 2 * (p ^ m * (n / p ^ m)) := by ring
        rw [hmul]
        exact Nat.mul_le_mul_left 2 (Nat.mul_div_le n (p ^ m))
    omega

lemma c4_factorial_factorization_le {m p : ℕ} (hp : p.Prime) :
    m.factorial.factorization p ≤ m := by
  have haux : ∀ b : ℕ, (∑ i ∈ Finset.Ico 1 (b + 1), m / p ^ i) + m / p ^ b ≤ m := by
    intro b
    induction b with
    | zero =>
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add, pow_zero, Nat.div_one, le_refl]
    | succ b ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ b + 1)]
      have hdiv : m / p ^ (b + 1) = (m / p ^ b) / p := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      have hstep : 2 * (m / p ^ (b + 1)) ≤ m / p ^ b := by
        rw [hdiv]
        have h1 : 2 * ((m / p ^ b) / p) ≤ p * ((m / p ^ b) / p) :=
          Nat.mul_le_mul_right _ hp.two_le
        have h2 : p * ((m / p ^ b) / p) ≤ m / p ^ b := Nat.mul_div_le (m / p ^ b) p
        omega
      omega
  have hlog : Nat.log p m < Nat.log p m + 1 := by omega
  have hf : m.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (Nat.log p m + 1), m / p ^ i := by
    rw [Nat.factorization_def _ hp]
    exact @padicValNat_factorial p m (Nat.log p m + 1) ⟨hp⟩ hlog
  rw [hf]
  exact le_trans (Nat.le_add_right _ _) (haux (Nat.log p m))

lemma c4_prod_Icc_succ_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.Icc 0 k, (i + 1) = (k + 1).factorial := by
  induction k with
  | zero =>
    simp only [Finset.Icc_self, Finset.prod_singleton, zero_add, Nat.factorial_one]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 0 ≤ k + 1), ih, Nat.factorial_succ (k + 1), mul_comm]

lemma c4_small_prime_factorization_le_of_dvd_succ {k n p : ℕ} (hp : p.Prime)
    (hkn : k < n) (hpk : p ≤ k + 1) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (c1_fallingProd k n).factorization p ≤ n.centralBinom.factorization p := by
  have _ := hpk
  have hcb : k + 1 ≤ n.centralBinom.factorization p := by
    have hcard : (Finset.Icc 1 (k + 1)).card = k + 1 := by
      simp only [Nat.card_Icc]
      omega
    rw [← hcard]
    apply c4_card_carries_le_centralBinom_factorization hp (Finset.Icc 1 (k + 1))
    intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨hm.1, ?_⟩
    have hm_dvd : p ^ m ∣ n + 1 := dvd_trans (pow_dvd_pow p hm.2) hdvd
    rcases hm_dvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hpm_ge : 2 ≤ p ^ m := by
      have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm.1
      have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
      omega
    have hn_eq : n = p ^ m * (q - 1) + (p ^ m - 1) := by
      have hmul : p ^ m * (q - 1) + p ^ m = p ^ m * q := by
        cases q with
        | zero => omega
        | succ q' => simp only [Nat.add_sub_cancel, Nat.mul_succ]
      omega
    have hmod : n % p ^ m = p ^ m - 1 := by
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  have hfp_eq : (c1_fallingProd k n).factorization p = ((k + 1).factorial).factorization p := by
    rw [c1_fallingProd_eq_Icc, ← c4_prod_Icc_succ_eq_factorial k]
    rw [Nat.factorization_prod (fun i hi => by
          rw [Finset.mem_Icc] at hi; omega),
        Nat.factorization_prod (fun i _ => Nat.succ_ne_zero i)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hlt_pow : i + 1 < p ^ (k + 1) := by
      have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
      omega
    have hsum_eq : (n - i) + (i + 1) = n + 1 := by omega
    have hdvd_iff : ∀ e ≤ k + 1, p ^ e ∣ n - i ↔ p ^ e ∣ i + 1 := by
      intro e he
      have he_dvd : p ^ e ∣ (n - i) + (i + 1) := by
        rw [hsum_eq]
        exact dvd_trans (pow_dvd_pow p he) hdvd
      exact ⟨fun h => (Nat.dvd_add_right h).mp he_dvd,
             fun h => (Nat.dvd_add_left h).mp he_dvd⟩
    set a := (i + 1).factorization p
    have ha_dvd : p ^ a ∣ i + 1 := Nat.ordProj_dvd (i + 1) p
    have ha_lt : a < k + 1 := by
      have hle : p ^ a ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) ha_dvd
      have hlt : p ^ a < p ^ (k + 1) := lt_of_le_of_lt hle hlt_pow
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    have hle1 : a ≤ (n - i).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization (by omega)]
      exact (hdvd_iff a (by omega)).mpr ha_dvd
    have hle2 : (n - i).factorization p ≤ a := by
      by_contra hgt
      have hge : a + 1 ≤ (n - i).factorization p := by omega
      have hd1 : p ^ (a + 1) ∣ n - i :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr hge
      have hd2 : p ^ (a + 1) ∣ i + 1 := (hdvd_iff (a + 1) (by omega)).mp hd1
      have hle_a : a + 1 ≤ (i + 1).factorization p :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mp hd2
      omega
    omega
  rw [hfp_eq]
  exact le_trans (c4_factorial_factorization_le hp) hcb

lemma c4_large_prime_fallingProd_factorization_le {k n p : ℕ} (hp : p.Prime)
    (hkn : k < n) (hkp : k + 1 < p)
    (hpt : ∀ j : ℕ, j ≤ k → (n - j).factorization p ≤ n.centralBinom.factorization p) :
    (c1_fallingProd k n).factorization p ≤ n.centralBinom.factorization p := by
  rw [c1_fallingProd_eq_Icc,
      Nat.factorization_prod (fun i hi => by rw [Finset.mem_Icc] at hi; omega)]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hex : ∃ j ∈ Finset.Icc 0 k, (n - j).factorization p ≠ 0
  · rcases hex with ⟨j, hj, hjne⟩
    have huniq : ∀ i ∈ Finset.Icc 0 k, i ≠ j → (n - i).factorization p = 0 := by
      intro i hi hij
      by_contra hine
      have hpi : p ∣ n - i := Nat.dvd_of_factorization_pos hine
      have hpj : p ∣ n - j := Nat.dvd_of_factorization_pos hjne
      rw [Finset.mem_Icc] at hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hsub : (n - i) - (n - j) = j - i := by omega
        have hdvd : p ∣ j - i := by
          rw [← hsub]
          exact Nat.dvd_sub hpi hpj
        have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hsub : (n - j) - (n - i) = i - j := by omega
        have hdvd : p ∣ i - j := by
          rw [← hsub]
          exact Nat.dvd_sub hpj hpi
        have hle : p ≤ i - j := Nat.le_of_dvd (by omega) hdvd
        omega
    rw [Finset.sum_eq_single j (fun i hi hij => huniq i hi hij) (fun hnot => absurd hj hnot)]
    rw [Finset.mem_Icc] at hj
    exact hpt j hj.2
  · have hzero : ∑ i ∈ Finset.Icc 0 k, (n - i).factorization p = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hine
      exact hex ⟨i, hi, hine⟩
    rw [hzero]
    exact Nat.zero_le _

lemma c4_fallingProd_dvd_centralBinom_of_crt_and_large_primes {k n : ℕ}
    (hkn : k < n)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1)
    (hlarge : ∀ j : ℕ, j ≤ k → ∀ p : ℕ, p.Prime → k + 1 < p →
      (n - j).factorization p ≤ n.centralBinom.factorization p) :
    (n - k) * n.descFactorial k ∣ n.centralBinom := by
  rw [← c3_fallingProd_eq_target_lhs]
  have hne1 : c1_fallingProd k n ≠ 0 := ne_of_gt (c1_fallingProd_pos_of_lt hkn)
  have hne2 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  rw [← Nat.factorization_le_iff_dvd hne1 hne2]
  intro p
  by_cases hp : p.Prime
  · by_cases hpk : p ≤ k + 1
    · exact c4_small_prime_factorization_le_of_dvd_succ hp hkn hpk (hsmall p hp hpk)
    · exact c4_large_prime_fallingProd_factorization_le hp hkn (by omega)
        (fun j hj => hlarge j hj p hp (by omega))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

def c4_LargePrimeCarryGap : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ j : ℕ, j ≤ k → ∀ p : ℕ, p.Prime → k + 1 < p →
      (n - j).factorization p ≤ n.centralBinom.factorization p)

lemma c4_target_of_large_prime_carry_gap (h_gap : c4_LargePrimeCarryGap) :
    ∀ k : ℕ, ∃ n : ℕ, (n - k) * n.descFactorial k ∣ n.centralBinom := by
  intro k
  rcases h_gap k with ⟨n, hkn, hsmall, hlarge⟩
  exact ⟨n, c4_fallingProd_dvd_centralBinom_of_crt_and_large_primes hkn hsmall hlarge⟩

lemma c4_target_iff_of_large_prime_carry_gap (h_gap : c4_LargePrimeCarryGap) :
    True ↔ ∀ k : ℕ, ∃ n : ℕ, (n - k) * n.descFactorial k ∣ n.centralBinom :=
  iff_of_true trivial (c4_target_of_large_prime_carry_gap h_gap)

lemma c4_one_le_centralBinom_factorization_of_carry {n p m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hcarry : p ^ m ≤ 2 * (n % p ^ m)) :
    1 ≤ n.centralBinom.factorization p := by
  have h := c4_card_carries_le_centralBinom_factorization hp {m} (by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨hm, hcarry⟩)
  simpa only [Finset.card_singleton] using h

lemma c4_two_le_centralBinom_factorization_of_carries {n p m₁ m₂ : ℕ} (hp : p.Prime)
    (hne : m₁ ≠ m₂)
    (hm₁ : 1 ≤ m₁) (hcarry₁ : p ^ m₁ ≤ 2 * (n % p ^ m₁))
    (hm₂ : 1 ≤ m₂) (hcarry₂ : p ^ m₂ ≤ 2 * (n % p ^ m₂)) :
    2 ≤ n.centralBinom.factorization p := by
  have h := c4_card_carries_le_centralBinom_factorization hp {m₁, m₂} (by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨hm₁, hcarry₁⟩
    · exact ⟨hm₂, hcarry₂⟩)
  rw [Finset.card_pair hne] at h
  exact h

lemma c4_prime_factorization_eq_zero_of_ne {p q : ℕ} (hq : q.Prime) (hne : p ≠ q) :
    q.factorization p = 0 := by
  rw [hq.factorization, Finsupp.single_eq_of_ne hne]

lemma c4_k2_witness_dvd_centralBinom :
    (1109591 - 2) * (1109591 : ℕ).descFactorial 2 ∣ (1109591 : ℕ).centralBinom := by
  apply c4_fallingProd_dvd_centralBinom_of_crt_and_large_primes (by omega)
  · intro p hp hpk
    have hp23 : p = 2 ∨ p = 3 := by
      have hge := hp.two_le
      omega
    rcases hp23 with rfl | rfl
    · exact ⟨138699, by norm_num⟩
    · exact ⟨41096, by norm_num⟩
  · intro j hj p _hp hkp
    have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj012 with rfl | rfl | rfl
    · have hfac : 1109591 - 0 = 7 * 293 * 541 := by norm_num
      rw [hfac, Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.factorization_mul (by norm_num) (by norm_num)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hp7 : Nat.Prime 7 := by norm_num
      have hp293 : Nat.Prime 293 := by norm_num
      have hp541 : Nat.Prime 541 := by norm_num
      by_cases h1 : p = 7
      · subst h1
        rw [hp7.factorization_self, c4_prime_factorization_eq_zero_of_ne hp293 (by omega),
            c4_prime_factorization_eq_zero_of_ne hp541 (by omega)]
        exact c4_one_le_centralBinom_factorization_of_carry hp7 (m := 2) (by omega) (by norm_num)
      · by_cases h2 : p = 293
        · subst h2
          rw [c4_prime_factorization_eq_zero_of_ne hp7 (by omega), hp293.factorization_self,
              c4_prime_factorization_eq_zero_of_ne hp541 (by omega)]
          exact c4_one_le_centralBinom_factorization_of_carry hp293 (m := 2) (by omega) (by norm_num)
        · by_cases h3 : p = 541
          · subst h3
            rw [c4_prime_factorization_eq_zero_of_ne hp7 (by omega),
                c4_prime_factorization_eq_zero_of_ne hp293 (by omega), hp541.factorization_self]
            exact c4_one_le_centralBinom_factorization_of_carry hp541 (m := 2) (by omega) (by norm_num)
          · rw [c4_prime_factorization_eq_zero_of_ne hp7 h1,
                c4_prime_factorization_eq_zero_of_ne hp293 h2,
                c4_prime_factorization_eq_zero_of_ne hp541 h3]
            exact Nat.zero_le _
    · have hfac : 1109591 - 1 = 2 * 5 * 17 * 61 * 107 := by norm_num
      rw [hfac, Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.factorization_mul (by norm_num) (by norm_num)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hp2 : Nat.Prime 2 := by norm_num
      have hp5 : Nat.Prime 5 := by norm_num
      have hp17 : Nat.Prime 17 := by norm_num
      have hp61 : Nat.Prime 61 := by norm_num
      have hp107 : Nat.Prime 107 := by norm_num
      rw [c4_prime_factorization_eq_zero_of_ne hp2 (by omega), zero_add]
      by_cases h1 : p = 5
      · subst h1
        rw [hp5.factorization_self, c4_prime_factorization_eq_zero_of_ne hp17 (by omega),
            c4_prime_factorization_eq_zero_of_ne hp61 (by omega),
            c4_prime_factorization_eq_zero_of_ne hp107 (by omega)]
        exact c4_one_le_centralBinom_factorization_of_carry hp5 (m := 2) (by omega) (by norm_num)
      · by_cases h2 : p = 17
        · subst h2
          rw [c4_prime_factorization_eq_zero_of_ne hp5 (by omega), hp17.factorization_self,
              c4_prime_factorization_eq_zero_of_ne hp61 (by omega),
              c4_prime_factorization_eq_zero_of_ne hp107 (by omega)]
          exact c4_one_le_centralBinom_factorization_of_carry hp17 (m := 3) (by omega) (by norm_num)
        · by_cases h3 : p = 61
          · subst h3
            rw [c4_prime_factorization_eq_zero_of_ne hp5 (by omega),
                c4_prime_factorization_eq_zero_of_ne hp17 (by omega), hp61.factorization_self,
                c4_prime_factorization_eq_zero_of_ne hp107 (by omega)]
            exact c4_one_le_centralBinom_factorization_of_carry hp61 (m := 3) (by omega) (by norm_num)
          · by_cases h4 : p = 107
            · subst h4
              rw [c4_prime_factorization_eq_zero_of_ne hp5 (by omega),
                  c4_prime_factorization_eq_zero_of_ne hp17 (by omega),
                  c4_prime_factorization_eq_zero_of_ne hp61 (by omega), hp107.factorization_self]
              exact c4_one_le_centralBinom_factorization_of_carry hp107 (m := 2) (by omega) (by norm_num)
            · rw [c4_prime_factorization_eq_zero_of_ne hp5 h1,
                  c4_prime_factorization_eq_zero_of_ne hp17 h2,
                  c4_prime_factorization_eq_zero_of_ne hp61 h3,
                  c4_prime_factorization_eq_zero_of_ne hp107 h4]
              exact Nat.zero_le _
    · have hfac : 1109591 - 2 = 3 * 13 * 23 * 1237 := by norm_num
      rw [hfac, Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.factorization_mul (by norm_num) (by norm_num)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hp3 : Nat.Prime 3 := by norm_num
      have hp13 : Nat.Prime 13 := by norm_num
      have hp23 : Nat.Prime 23 := by norm_num
      have hp1237 : Nat.Prime 1237 := by norm_num
      rw [c4_prime_factorization_eq_zero_of_ne hp3 (by omega), zero_add]
      by_cases h1 : p = 13
      · subst h1
        rw [hp13.factorization_self, c4_prime_factorization_eq_zero_of_ne hp23 (by omega),
            c4_prime_factorization_eq_zero_of_ne hp1237 (by omega)]
        exact c4_one_le_centralBinom_factorization_of_carry hp13 (m := 2) (by omega) (by norm_num)
      · by_cases h2 : p = 23
        · subst h2
          rw [c4_prime_factorization_eq_zero_of_ne hp13 (by omega), hp23.factorization_self,
              c4_prime_factorization_eq_zero_of_ne hp1237 (by omega)]
          exact c4_one_le_centralBinom_factorization_of_carry hp23 (m := 2) (by omega) (by norm_num)
        · by_cases h3 : p = 1237
          · subst h3
            rw [c4_prime_factorization_eq_zero_of_ne hp13 (by omega),
                c4_prime_factorization_eq_zero_of_ne hp23 (by omega), hp1237.factorization_self]
            exact c4_one_le_centralBinom_factorization_of_carry hp1237 (m := 2) (by omega) (by norm_num)
          · rw [c4_prime_factorization_eq_zero_of_ne hp13 h1,
                c4_prime_factorization_eq_zero_of_ne hp23 h2,
                c4_prime_factorization_eq_zero_of_ne hp1237 h3]
            exact Nat.zero_le _

lemma c4_exists_k2_target_lhs_dvd_centralBinom :
    ∃ n : ℕ, (n - 2) * n.descFactorial 2 ∣ n.centralBinom :=
  ⟨1109591, c4_k2_witness_dvd_centralBinom⟩

lemma c4_factorization_mul_le_of_prime {a q p c : ℕ} (ha : a ≠ 0) (hq : q.Prime)
    (h1 : p = q → a.factorization q + 1 ≤ c)
    (h2 : p ≠ q → a.factorization p ≤ c) :
    (a * q).factorization p ≤ c := by
  rw [Nat.factorization_mul ha hq.ne_zero, Finsupp.coe_add, Pi.add_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [hq.factorization_self]
    exact h1 rfl
  · rw [c4_prime_factorization_eq_zero_of_ne hq hpq, add_zero]
    exact h2 hpq

lemma c5_carry_iff_odd_two_mul_div {n p m : ℕ} (hp : 0 < p) :
    p ^ m ≤ 2 * (n % p ^ m) ↔ Odd (2 * n / p ^ m) := by
  have hpm : 0 < p ^ m := pow_pos hp m
  have hmod : n % p ^ m < p ^ m := Nat.mod_lt n hpm
  have hdiv : p ^ m * (n / p ^ m) + n % p ^ m = n := Nat.div_add_mod n (p ^ m)
  by_cases h : p ^ m ≤ 2 * (n % p ^ m)
  · have hq : 2 * n / p ^ m = 2 * (n / p ^ m) + 1 := by
      have hmul : p ^ m * (2 * (n / p ^ m) + 1) = 2 * (p ^ m * (n / p ^ m)) + p ^ m := by ring
      have h1 : 2 * n = p ^ m * (2 * (n / p ^ m) + 1) + (2 * (n % p ^ m) - p ^ m) := by omega
      rw [h1, Nat.mul_add_div hpm]
      have h2 : (2 * (n % p ^ m) - p ^ m) / p ^ m = 0 := Nat.div_eq_of_lt (by omega)
      omega
    exact ⟨fun _ => ⟨n / p ^ m, hq⟩, fun _ => h⟩
  · have hq : 2 * n / p ^ m = 2 * (n / p ^ m) := by
      have hmul : p ^ m * (2 * (n / p ^ m)) = 2 * (p ^ m * (n / p ^ m)) := by ring
      have h1 : 2 * n = p ^ m * (2 * (n / p ^ m)) + 2 * (n % p ^ m) := by omega
      rw [h1, Nat.mul_add_div hpm]
      have h2 : (2 * (n % p ^ m)) / p ^ m = 0 := Nat.div_eq_of_lt (by omega)
      omega
    exact ⟨fun hc => absurd hc h, fun ⟨k, hk⟩ => by omega⟩

lemma c5_one_le_centralBinom_factorization_of_odd_div {n p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hodd : Odd (2 * n / p ^ m)) :
    1 ≤ n.centralBinom.factorization p := by
  exact c4_one_le_centralBinom_factorization_of_carry hp hm
    ((c5_carry_iff_odd_two_mul_div hp.pos).2 hodd)

lemma c5_fallingProd_dvd_centralBinom_of_cutoff_crt {k Y n : ℕ}
    (hkn : k < n) (_hkY : k + 1 ≤ Y)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1)
    (hmid : ∀ p : ℕ, p.Prime → k + 1 < p → p ≤ Y → p ∣ n + 1)
    (hlarge : ∀ j : ℕ, j ≤ k → ∀ p : ℕ, p.Prime → Y < p → p ∣ n - j →
        ¬ (p ^ 2 ∣ n - j) ∧ ∃ m : ℕ, 1 ≤ m ∧ Odd (2 * n / p ^ m)) :
    (n - k) * n.descFactorial k ∣ n.centralBinom := by
  apply c4_fallingProd_dvd_centralBinom_of_crt_and_large_primes hkn hsmall
  intro j hj p hp hkp
  by_cases hpY : p ≤ Y
  · have hndvd : ¬ p ∣ n - j := by
      intro hdvd
      have hdvd_succ : p ∣ n + 1 := hmid p hp hkp hpY
      have heq : (n - j) + (j + 1) = n + 1 := by omega
      rw [← heq] at hdvd_succ
      have hdvd_j1 : p ∣ j + 1 := (Nat.dvd_add_right hdvd).mp hdvd_succ
      have hle : p ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) hdvd_j1
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
    exact Nat.zero_le _
  · by_cases hdvd : p ∣ n - j
    · obtain ⟨hnsq, m, hm, hodd⟩ := hlarge j hj p hp (by omega) hdvd
      have hcb : 1 ≤ n.centralBinom.factorization p :=
        c5_one_le_centralBinom_factorization_of_odd_div hp hm hodd
      have hfac_le : (n - j).factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ (n - j).factorization p := by omega
        have hpow : p ^ 2 ∣ n - j :=
          dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd (n - j) p)
        exact hnsq hpow
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _

def c5_BadSq (S : Finset ℕ) (j p : ℕ) : Finset ℕ :=
  S.filter (fun n => p ^ 2 ∣ n - j)

def c5_BadZeroCarry (S : Finset ℕ) (j p : ℕ) : Finset ℕ :=
  S.filter (fun n => p ∣ n - j ∧ ∀ m ∈ Finset.Icc 1 (2 * n), ¬ Odd (2 * n / p ^ m))

lemma c5_exists_of_bad_prime_count_lt {k Y : ℕ} (hkY : k + 1 ≤ Y)
    (S : Finset ℕ)
    (hgt : ∀ n ∈ S, k < n)
    (hsmall : ∀ n ∈ S, ∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1)
    (hmid : ∀ n ∈ S, ∀ p : ℕ, p.Prime → k + 1 < p → p ≤ Y → p ∣ n + 1)
    (hcount :
      ∑ j ∈ Finset.Icc 0 k,
        ∑ p ∈ (Finset.Icc (Y + 1) (S.sup id)).filter Nat.Prime,
          ((c5_BadSq S j p).card + (c5_BadZeroCarry S j p).card) < S.card) :
    ∃ n ∈ S, (n - k) * n.descFactorial k ∣ n.centralBinom := by
  let P : Finset ℕ := (Finset.Icc (Y + 1) (S.sup id)).filter Nat.Prime
  let B : Finset ℕ :=
    (Finset.Icc 0 k).biUnion (fun j => P.biUnion (fun p => c5_BadSq S j p ∪ c5_BadZeroCarry S j p))
  have hBcard : B.card < S.card := by
    calc B.card
        ≤ ∑ j ∈ Finset.Icc 0 k,
            (P.biUnion (fun p => c5_BadSq S j p ∪ c5_BadZeroCarry S j p)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.Icc 0 k,
            ∑ p ∈ P, (c5_BadSq S j p ∪ c5_BadZeroCarry S j p).card :=
          Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le)
      _ ≤ ∑ j ∈ Finset.Icc 0 k,
            ∑ p ∈ P, ((c5_BadSq S j p).card + (c5_BadZeroCarry S j p).card) :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun p _ => Finset.card_union_le _ _))
      _ < S.card := hcount
  obtain ⟨n, hnS, hnB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBcard
  refine ⟨n, hnS, c5_fallingProd_dvd_centralBinom_of_cutoff_crt
    (hgt n hnS) hkY (hsmall n hnS) (hmid n hnS) ?_⟩
  intro j hj p hp hYp hdvd
  have hkn : k < n := hgt n hnS
  have hp_le_sup : p ≤ S.sup id := by
    have h1 : p ≤ n - j := Nat.le_of_dvd (by omega) hdvd
    have h2 : n ≤ S.sup id := Finset.le_sup (f := id) hnS
    omega
  have hpP : p ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hp_le_sup⟩, hp⟩
  have hjI : j ∈ Finset.Icc 0 k := by
    simp only [Finset.mem_Icc]
    exact ⟨Nat.zero_le j, hj⟩
  have hnot_union : n ∉ c5_BadSq S j p ∪ c5_BadZeroCarry S j p := by
    intro hmem
    apply hnB
    simp only [B, Finset.mem_biUnion]
    exact ⟨j, hjI, p, hpP, hmem⟩
  have hnsq : ¬ (p ^ 2 ∣ n - j) := by
    intro hsq
    apply hnot_union
    apply Finset.mem_union_left
    simp only [c5_BadSq, Finset.mem_filter]
    exact ⟨hnS, hsq⟩
  have hex : ∃ m : ℕ, 1 ≤ m ∧ Odd (2 * n / p ^ m) := by
    by_contra hno
    push_neg at hno
    apply hnot_union
    apply Finset.mem_union_right
    simp only [c5_BadZeroCarry, Finset.mem_filter]
    refine ⟨hnS, hdvd, fun m hm => ?_⟩
    simp only [Finset.mem_Icc] at hm
    exact hno m hm.1
  exact ⟨hnsq, hex⟩

def c5_AveragedCarryWindowGap : Prop :=
  ∀ k : ℕ, ∃ Y : ℕ, k + 1 ≤ Y ∧ ∃ S : Finset ℕ,
    (∀ n ∈ S, k < n) ∧
    (∀ n ∈ S, ∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ n ∈ S, ∀ p : ℕ, p.Prime → k + 1 < p → p ≤ Y → p ∣ n + 1) ∧
    (∑ j ∈ Finset.Icc 0 k,
      ∑ p ∈ (Finset.Icc (Y + 1) (S.sup id)).filter Nat.Prime,
        ((c5_BadSq S j p).card + (c5_BadZeroCarry S j p).card) < S.card)

lemma c5_target_of_averaged_carry_window (h_gap : c5_AveragedCarryWindowGap) :
    ∀ k : ℕ, ∃ n : ℕ, (n - k) * n.descFactorial k ∣ n.centralBinom := by
  intro k
  rcases h_gap k with ⟨Y, hkY, S, hgt, hsmall, hmid, hcount⟩
  rcases c5_exists_of_bad_prime_count_lt hkY S hgt hsmall hmid hcount with ⟨n, _, hdvd⟩
  exact ⟨n, hdvd⟩

lemma c5_affine_mod_card_eq {M a q : ℕ} (hM : 0 < M) (hq : Nat.Coprime q M)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range M).filter (fun t => P ((a + q * t) % M))).card =
    ((Finset.range M).filter P).card := by
  let f : ℕ → ℕ := fun t => (a + q * t) % M
  have hinj : Set.InjOn f (Finset.range M) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have hmeq : a + q * t₁ ≡ a + q * t₂ [MOD M] := heq
    have hmeq2 : q * t₁ ≡ q * t₂ [MOD M] := Nat.ModEq.add_left_cancel' a hmeq
    have hmeq3 : t₁ ≡ t₂ [MOD M] := Nat.ModEq.cancel_left_of_coprime hq.symm hmeq2
    change t₁ % M = t₂ % M at hmeq3
    rwa [Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hmeq3
  have himg_sub : (Finset.range M).image f ⊆ Finset.range M := by
    intro r hr
    simp only [Finset.mem_image, Finset.mem_range] at hr ⊢
    rcases hr with ⟨t, _, rfl⟩
    exact Nat.mod_lt _ hM
  have himg_eq : (Finset.range M).image f = Finset.range M :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hinj])
  calc ((Finset.range M).filter (fun t => P (f t))).card
      = (((Finset.range M).filter (fun t => P (f t))).image f).card := by
        symm
        refine Finset.card_image_of_injOn (hinj.mono ?_)
        intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter] at ht
        exact ht.1
    _ = (((Finset.range M).image f).filter P).card := by
        rw [Finset.filter_image]
    _ = ((Finset.range M).filter P).card := by
        rw [himg_eq]
