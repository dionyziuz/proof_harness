import Mathlib

/-!
# Erdős Problem #291 Part (i) — Harmonic Number Coprimality (`gcd(a_n, L_n) = 1` Infinitely Often): Leading Base-`p` Digit Reduction, Reflection Symmetry & Large-Prime Elimination (Standalone Verified Library)

Standalone Mathlib-only formalization of **32 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche (`1h 06m`) for **Erdős Problem #291 Part (i) (Erdős–Graham, 1980)**:

> Let $L_n = \operatorname{lcm}(1, \dots, n)$ and $\sum_{k=1}^n 1/k = a_n / L_n$. Are there
> infinitely many $n$ with $\gcd(a_n, L_n) = 1$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Exact Leading Base-`p` Digit & Reflection Reduction (`c2_not_two_dvd_harmA`,
   `c3_prime_dvd_harmA_iff_zmod_sum`, `c4_coprime_harmA_harmL_iff`, `c5_zmod_harm_reflect`,
   `c5_prime_dvd_harmA_iff_reflect`):**
   Eliminates `p = 2` universally, reduces `p ∣ a_n` to the leading base-`p` digit `d_p(n)` falling
   in the harmonic zero set in `ZMod p`, and proves the reflection symmetry `H_{p-1-d} ≡ H_d (mod p)`.
2. **Unconditional Large-Prime Elimination & Chebyshev LCM Bound (`c4_harmL_le_sixteen_pow`,
   `c5_not_prime_dvd_harmA_of_large_prime`, `c5_not_prime_dvd_harmA_of_leading_two`,
   `c5_not_prime_dvd_harmA_of_leading_four`, `c5_target_of_open_gap`):**
   Proves `L_n ≤ 16^n` and eliminates all primes `p > n / (Nat.log 2 n / 10 + 1)` unconditionally.
-/

set_option linter.unusedVariables false

lemma c1_prime_pow_dvd_lcm {a b p e : ℕ} (hp : p.Prime) :
    p ^ e ∣ Nat.lcm a b → p ^ e ∣ a ∨ p ^ e ∣ b := by
  intro h
  by_cases ha : a = 0
  · left; simp [ha]
  · by_cases hb : b = 0
    · right; simp [hb]
    · have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
      rw [hp.pow_dvd_iff_le_factorization hlcm, Nat.factorization_lcm ha hb,
          Finsupp.sup_apply, le_sup_iff,
          ← hp.pow_dvd_iff_le_factorization ha,
          ← hp.pow_dvd_iff_le_factorization hb] at h
      exact h

lemma c1_prime_pow_dvd_finset_lcm {s : Finset ℕ} {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e ∣ s.lcm (fun x => x) → ∃ k ∈ s, p ^ e ∣ k := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.dvd_one]
    intro h
    have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    omega
  | insert a s _ ih =>
    rw [Finset.lcm_insert]
    intro h
    rcases c1_prime_pow_dvd_lcm hp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨k, hk, hpk⟩
      exact ⟨k, Finset.mem_insert_of_mem hk, hpk⟩

lemma c2_prime_pow_dvd_harmL_iff {n p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e ∣ (Finset.Icc 1 n).lcm (fun x => x) ↔ p ^ e ≤ n := by
  constructor
  · intro h
    obtain ⟨k, hk, hdk⟩ := c1_prime_pow_dvd_finset_lcm hp he h
    rw [Finset.mem_Icc] at hk
    exact le_trans (Nat.le_of_dvd (by omega) hdk) hk.2
  · intro h
    have h1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, h⟩)

lemma c2_harmL_dvd_harmL_of_le {m n : ℕ} (hmn : m ≤ n) :
    (Finset.Icc 1 m).lcm (fun x => x) ∣ (Finset.Icc 1 n).lcm (fun x => x) := by
  refine Finset.lcm_dvd fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk.1, le_trans hk.2 hmn⟩)

lemma c2_not_prime_dvd_harmA_succ_of_dvd {m p : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hmp : m + 1 < p)
    (hdvd : p ∣ ∑ k ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm (fun x => x) / k) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 (m + 1), (Finset.Icc 1 (m + 1)).lcm (fun x => x) / k) := by
  intro hdvd'
  set Lm := (Finset.Icc 1 m).lcm (fun x => x)
  set Lm1 := (Finset.Icc 1 (m + 1)).lcm (fun x => x)
  have hdiv : Lm ∣ Lm1 := c2_harmL_dvd_harmL_of_le (Nat.le_succ m)
  obtain ⟨q, hq⟩ := hdiv
  have hsum : ∑ k ∈ Finset.Icc 1 (m + 1), Lm1 / k =
      (∑ k ∈ Finset.Icc 1 m, Lm / k) * q + Lm1 / (m + 1) := by
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [add_comm, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ∣ Lm := Finset.dvd_lcm hk
    rw [hq, Nat.div_mul_right_comm hkd]
  rw [hsum] at hdvd'
  have hp_div : p ∣ Lm1 / (m + 1) :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left hdvd q)).mp hdvd'
  have hm1_div : m + 1 ∣ Lm1 :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hp_Lm1 : p ∣ Lm1 :=
    dvd_trans hp_div ⟨m + 1, (Nat.div_mul_cancel hm1_div).symm⟩
  have hle : p ≤ m + 1 := by
    have := (c2_prime_pow_dvd_harmL_iff hp (e := 1) le_rfl).mp (by simpa using hp_Lm1)
    simpa using this
  omega

lemma c2_prime_dvd_harmA_iff_leading_digit {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k ↔
    p ∣ ∑ k ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (Finset.Icc 1 (n / p ^ Nat.log p n)).lcm (fun x => x) / k := by
  set e := Nat.log p n
  set m := n / p ^ e
  by_cases he : e = 0
  · simp [m, he]
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he
    set L := (Finset.Icc 1 n).lcm (fun x => x)
    set Lm := (Finset.Icc 1 m).lcm (fun x => x)
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hpe_le : p ^ e ≤ n := Nat.pow_log_le_self p (by omega)
    have hlt_pe1 : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
    have hm_pos : 1 ≤ m := Nat.div_pos hpe_le hpe_pos
    have hm_lt_p : m < p := by
      rw [Nat.div_lt_iff_lt_mul hpe_pos]
      simpa [pow_succ'] using hlt_pe1
    have hndvd_Lm : ¬ p ∣ Lm := by
      intro h
      have := (c2_prime_pow_dvd_harmL_iff hp (e := 1) le_rfl).mp (by simpa using h)
      simp at this
      omega
    have hndvd_L : ¬ p ^ (e + 1) ∣ L := by
      intro h
      have := (c2_prime_pow_dvd_harmL_iff hp (e := e + 1) (by omega)).mp h
      omega
    have hpe_dvd_L : p ^ e ∣ L :=
      (c2_prime_pow_dvd_harmL_iff hp he1).mpr hpe_le
    have hLm_dvd_L : Lm ∣ L :=
      c2_harmL_dvd_harmL_of_le (Nat.div_le_self n (p ^ e))
    have hcop : Nat.Coprime (p ^ e) Lm :=
      (hp.coprime_iff_not_dvd.mpr hndvd_Lm).pow_left e
    have hprod_dvd : p ^ e * Lm ∣ L :=
      hcop.mul_dvd_of_dvd_of_dvd hpe_dvd_L hLm_dvd_L
    obtain ⟨M, hL_eq⟩ := hprod_dvd
    have hndvd_M : ¬ p ∣ M := by
      intro hM
      apply hndvd_L
      obtain ⟨r, rfl⟩ := hM
      exact ⟨Lm * r, by rw [hL_eq]; ring⟩
    have hsplit : ∑ k ∈ Finset.Icc 1 n, L / k =
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ^ e ∣ k), L / k) +
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ^ e ∣ k), L / k) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => p ^ e ∣ k) _).symm
    have hdvd_not : p ∣ ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ^ e ∣ k), L / k := by
      refine Finset.dvd_sum fun k hk => ?_
      rw [Finset.mem_filter] at hk
      have hkd : k ∣ L := Finset.dvd_lcm hk.1
      by_contra hnp
      have hcopk : Nat.Coprime (p ^ e) (L / k) :=
        (hp.coprime_iff_not_dvd.mpr hnp).pow_left e
      have hpe_mul : p ^ e ∣ L / k * k := by
        rw [Nat.div_mul_cancel hkd]
        exact hpe_dvd_L
      exact hk.2 (hcopk.dvd_of_dvd_mul_left hpe_mul)
    have hsum_yes : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ^ e ∣ k), L / k =
        (∑ j ∈ Finset.Icc 1 m, Lm / j) * M := by
      rw [Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun j _ => p ^ e * j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, dvd_mul_right (p ^ e) j⟩
        · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
        · exact le_trans (Nat.mul_le_mul_left (p ^ e) hj.2) (Nat.mul_div_le n (p ^ e))
      · intro j₁ _ j₂ _ h
        exact mul_left_cancel₀ (by omega) h
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        obtain ⟨j, rfl⟩ := hk.2
        refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra hj0
          have : j = 0 := by omega
          subst this; simp at hk
        · exact (Nat.le_div_iff_mul_le hpe_pos).mpr (by simpa [mul_comm] using hk.1.2)
      · intro j hj
        have hjd : j ∣ Lm := Finset.dvd_lcm hj
        rw [hL_eq, mul_assoc, Nat.mul_div_mul_left _ _ hpe_pos, Nat.div_mul_right_comm hjd]
    rw [hsplit, hsum_yes, Nat.dvd_add_left hdvd_not, hp.dvd_mul]
    exact ⟨fun h => h.resolve_right hndvd_M, Or.inl⟩

lemma c2_harmL_pos (n : ℕ) : 0 < (Finset.Icc 1 n).lcm (fun x => x) := by
  refine Nat.pos_of_ne_zero ?_
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  rcases h with ⟨k, hk, hk0⟩
  rw [Finset.mem_Icc] at hk
  omega

lemma c2_not_two_dvd_harmA {n : ℕ} (hn : 1 ≤ n) :
    ¬ (2 ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  rw [c2_prime_dvd_harmA_iff_leading_digit Nat.prime_two hn]
  have hpe_pos : 0 < 2 ^ Nat.log 2 n := pow_pos (by decide) _
  have hpe_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hdiv1 : n / 2 ^ Nat.log 2 n = 1 := by
    have h1 : 1 ≤ n / 2 ^ Nat.log 2 n := Nat.div_pos hpe_le hpe_pos
    have h2 : n / 2 ^ Nat.log 2 n < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpe_pos]
      simpa [pow_succ'] using hlt
    omega
  rw [hdiv1]
  decide

lemma c2_not_prime_dvd_harmA_of_leading_one {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hlead : n / p ^ Nat.log p n = 1) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  rw [c2_prime_dvd_harmA_iff_leading_digit hp hn, hlead]
  have hsum : ∑ k ∈ Finset.Icc 1 1, (Finset.Icc 1 1).lcm (fun x => x) / k = 1 := by decide
  rw [hsum]
  intro hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  have h2 : 2 ≤ p := hp.two_le
  omega

lemma c2_not_prime_dvd_harmA_of_lt_two_mul_pow {n p e : ℕ} (hp : p.Prime)
    (hlo : p ^ e ≤ n) (hhi : n < 2 * p ^ e) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hn : 1 ≤ n := le_trans hpe_pos hlo
  have hlog : Nat.log p n = e := by
    apply le_antisymm
    · have hlt_pow : n < p ^ (e + 1) := by
        have h2p : 2 ≤ p := hp.two_le
        calc n < 2 * p ^ e := hhi
          _ ≤ p * p ^ e := Nat.mul_le_mul_right (p ^ e) h2p
          _ = p ^ (e + 1) := (pow_succ' p e).symm
      have hlt : Nat.log p n < e + 1 := Nat.log_lt_of_lt_pow (by omega) hlt_pow
      omega
    · exact Nat.le_log_of_pow_le hp.one_lt hlo
  have hlead : n / p ^ Nat.log p n = 1 := by
    rw [hlog]
    have hge : 1 ≤ n / p ^ e := Nat.div_pos hlo hpe_pos
    have hlt : n / p ^ e < 2 := (Nat.div_lt_iff_lt_mul hpe_pos).mpr hhi
    omega
  exact c2_not_prime_dvd_harmA_of_leading_one hp hn hlead

lemma c3_prime_dvd_harmA_iff_zmod_sum {p d : ℕ} (hp : p.Prime) (_hd1 : 1 ≤ d) (hdp : d < p) :
    p ∣ ∑ k ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / k ↔
    (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set L : ℕ := (Finset.Icc 1 d).lcm (fun x => x)
  have hL_not_dvd : ¬ p ∣ L := by
    intro hdvd
    have h1 : p ^ 1 ∣ L := by simpa using hdvd
    have hle : p ^ 1 ≤ d := (c2_prime_pow_dvd_harmL_iff hp (le_refl 1)).mp h1
    simp only [pow_one] at hle
    omega
  have hL_ne : (L : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hL_not_dvd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 d, ((L / k : ℕ) : ZMod p) = (L : ZMod p) * (k : ZMod p)⁻¹ := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_dvd : k ∣ L := Finset.dvd_lcm hk
    have hk_ne : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [eq_mul_inv_iff_mul_eq₀ hk_ne, ← Nat.cast_mul, Nat.div_mul_cancel hk_dvd]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_eq_zero]
  simp [hL_ne]

lemma c3_card_harm_diff_eq_le {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    ((Finset.Icc 1 (p - 1 - k)).filter fun d =>
      ∑ j ∈ Finset.Icc 1 (d + k), (j : ZMod p)⁻¹ = ∑ j ∈ Finset.Icc 1 d, (j : ZMod p)⁻¹).card ≤ k - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let Q : ℕ → Polynomial (ZMod p) := fun j =>
    ∏ i ∈ (Finset.Icc 1 k).erase j, (Polynomial.X + Polynomial.C (i : ZMod p))
  let P : Polynomial (ZMod p) := ∑ j ∈ Finset.Icc 1 k, Q j
  have hQ_monic : ∀ j ∈ Finset.Icc 1 k, (Q j).Monic := by
    intro j _
    exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)
  have hQ_deg : ∀ j ∈ Finset.Icc 1 k, (Q j).natDegree = k - 1 := by
    intro j hj
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)]
    have hsum : ∑ i ∈ (Finset.Icc 1 k).erase j, (Polynomial.X + Polynomial.C (i : ZMod p)).natDegree =
        ∑ _i ∈ (Finset.Icc 1 k).erase j, 1 := by
      refine Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_add_C _
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hj, Nat.card_Icc]
    omega
  have hP_deg_le : P.natDegree ≤ k - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le (Finset.Icc 1 k) Q) ?_
    refine Finset.sup_le fun j hj => ?_
    change (Q j).natDegree ≤ k - 1
    rw [hQ_deg j hj]
  have hP_coeff : P.coeff (k - 1) = (k : ZMod p) := by
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.Icc 1 k, (Q j).coeff (k - 1) = 1 := by
      intro j hj
      rw [← hQ_deg j hj]
      exact (hQ_monic j hj).leadingCoeff
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp only [Nat.add_sub_cancel]
  have hk_ne : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hP_coeff
    exact hk_ne hP_coeff.symm
  set S := (Finset.Icc 1 (p - 1 - k)).filter fun d =>
    ∑ j ∈ Finset.Icc 1 (d + k), (j : ZMod p)⁻¹ = ∑ j ∈ Finset.Icc 1 d, (j : ZMod p)⁻¹
  have hroot : ∀ d ∈ S, (d : ZMod p) ∈ P.roots.toFinset := by
    intro d hd
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdk⟩, hsum_eq⟩
    have hunion : Finset.Icc 1 (d + k) = Finset.Icc 1 d ∪ Finset.Icc (d + 1) (d + k) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) (d + k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hunion, Finset.sum_union hdisj] at hsum_eq
    have htail0 : ∑ j ∈ Finset.Icc (d + 1) (d + k), (j : ZMod p)⁻¹ = 0 := by
      exact add_left_cancel (a := ∑ j ∈ Finset.Icc 1 d, (j : ZMod p)⁻¹) (by simpa [add_zero] using hsum_eq)
    have hshift0 : ∑ j ∈ Finset.Icc 1 k, ((d : ZMod p) + (j : ZMod p))⁻¹ = 0 := by
      rw [← htail0]
      refine Finset.sum_bij (fun j _ => d + j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro a _ b _ hab
        omega
      · intro b hb
        refine ⟨b - d, ?_, ?_⟩
        · simp only [Finset.mem_Icc] at hb ⊢
          omega
        · simp only [Finset.mem_Icc] at hb
          omega
      · intro j _
        rw [Nat.cast_add]
    have hmul0 : (∏ i ∈ Finset.Icc 1 k, ((d : ZMod p) + (i : ZMod p))) *
        (∑ j ∈ Finset.Icc 1 k, ((d : ZMod p) + (j : ZMod p))⁻¹) = 0 := by
      rw [hshift0, mul_zero]
    rw [Finset.mul_sum] at hmul0
    have heval : P.eval (d : ZMod p) =
        ∑ j ∈ Finset.Icc 1 k, (∏ i ∈ Finset.Icc 1 k, ((d : ZMod p) + (i : ZMod p))) *
          ((d : ZMod p) + (j : ZMod p))⁻¹ := by
      simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hdj_ne : (d : ZMod p) + (j : ZMod p) ≠ 0 := by
        rw [← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have hj_mem := Finset.mem_Icc.mp hj
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      rw [← Finset.mul_prod_erase (Finset.Icc 1 k) (fun i => (d : ZMod p) + (i : ZMod p)) hj,
        mul_comm ((d : ZMod p) + (j : ZMod p)), mul_assoc, mul_inv_cancel₀ hdj_ne, mul_one]
    rw [heval]
    exact hmul0
  have hinj : Set.InjOn (fun d : ℕ => (d : ZMod p)) (S : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at ha hb
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval
  calc S.card ≤ P.roots.toFinset.card := Finset.card_le_card_of_injOn (fun d => (d : ZMod p)) hroot hinj
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ k - 1 := hP_deg_le

lemma c3_toy_harm_diff_two_unique {p d : ℕ} (hp : p.Prime) (_hp3 : 3 ≤ p)
    (hd : d + 2 < p)
    (h0 : ∑ k ∈ Finset.Icc 1 (d + 2), (k : ZMod p)⁻¹ = ∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) :
    2 * d + 3 = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [show d + 2 = (d + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), add_assoc] at h0
  have hinv : (((d + 1 : ℕ) : ZMod p))⁻¹ + (((d + 2 : ℕ) : ZMod p))⁻¹ = 0 := by
    have h0' : (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) +
        ((((d + 1 : ℕ) : ZMod p))⁻¹ + (((d + 2 : ℕ) : ZMod p))⁻¹) =
        (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) + 0 := by
      rw [add_zero]
      exact h0
    exact add_left_cancel h0'
  have h1ne : ((d + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have h2ne : ((d + 2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmul : ((d + 1 : ℕ) : ZMod p) * ((d + 2 : ℕ) : ZMod p) *
      ((((d + 1 : ℕ) : ZMod p))⁻¹ + (((d + 2 : ℕ) : ZMod p))⁻¹) = 0 := by
    rw [hinv, mul_zero]
  have hsum_zero : ((2 * d + 3 : ℕ) : ZMod p) = 0 := by
    have hlin : ((d + 1 : ℕ) : ZMod p) * ((d + 2 : ℕ) : ZMod p) *
        ((((d + 1 : ℕ) : ZMod p))⁻¹ + (((d + 2 : ℕ) : ZMod p))⁻¹) =
        ((d + 2 : ℕ) : ZMod p) + ((d + 1 : ℕ) : ZMod p) := by
      rw [mul_add]
      have ha : ((d + 1 : ℕ) : ZMod p) * ((d + 2 : ℕ) : ZMod p) * (((d + 1 : ℕ) : ZMod p))⁻¹ =
          ((d + 2 : ℕ) : ZMod p) := by
        rw [mul_comm ((d + 1 : ℕ) : ZMod p), mul_assoc, mul_inv_cancel₀ h1ne, mul_one]
      have hb : ((d + 1 : ℕ) : ZMod p) * ((d + 2 : ℕ) : ZMod p) * (((d + 2 : ℕ) : ZMod p))⁻¹ =
          ((d + 1 : ℕ) : ZMod p) := by
        rw [mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
      rw [ha, hb]
    rw [hlin] at hmul
    rw [show 2 * d + 3 = (d + 2) + (d + 1) by omega, Nat.cast_add]
    exact hmul
  have hdvd : p ∣ 2 * d + 3 := (ZMod.natCast_eq_zero_iff (2 * d + 3) p).mp hsum_zero
  rcases hdvd with ⟨m, hm⟩
  have hm_eq : m = 1 := by nlinarith
  rw [hm_eq, mul_one] at hm
  exact hm

lemma c4_not_prime_dvd_harmA_of_gt_mul_harmL {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hgt : (n / p ^ Nat.log p n) *
      (Finset.Icc 1 (n / p ^ Nat.log p n)).lcm (fun x => x) < p) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  intro hA
  have hlead := (c2_prime_dvd_harmA_iff_leading_digit hp hn).1 hA
  set d := n / p ^ Nat.log p n
  have hd1 : 1 ≤ d := Nat.div_pos (Nat.pow_log_le_self p (by omega)) (pow_pos hp.pos _)
  have hpos : 0 < ∑ k ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / k := by
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 d := Finset.mem_Icc.2 ⟨le_rfl, hd1⟩
    have hLpos : 0 < (Finset.Icc 1 d).lcm (fun x => x) := c2_harmL_pos d
    calc 0 < (Finset.Icc 1 d).lcm (fun x => x) / 1 := by simpa using hLpos
    _ ≤ ∑ k ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1mem
  have hle : ∑ k ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / k ≤
      d * (Finset.Icc 1 d).lcm (fun x => x) := by
    calc ∑ k ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / k
        ≤ ∑ _k ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) :=
          Finset.sum_le_sum (fun k _ => Nat.div_le_self _ k)
      _ = d * (Finset.Icc 1 d).lcm (fun x => x) := by
          simp [Finset.sum_const, Nat.card_Icc]
  have hp_le : p ≤ ∑ k ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / k :=
    Nat.le_of_dvd hpos hlead
  omega

lemma c4_coprime_harmA_harmL_iff {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime (∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k)
      ((Finset.Icc 1 n).lcm (fun x => x)) ↔
    ∀ p, p.Prime → 3 ≤ p → p ≤ n / 2 →
      2 ≤ n / p ^ Nat.log p n →
      (∑ k ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (k : ZMod p)⁻¹) ≠ 0 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hgcd p hp hp3 hpn2 hd2 hsum
    have hp_le : p ≤ n := by omega
    have hL : p ∣ (Finset.Icc 1 n).lcm (fun x => x) := by
      have := (c2_prime_pow_dvd_harmL_iff (n := n) (p := p) (e := 1) hp le_rfl).2
      simpa using this (by simpa using hp_le)
    have hdp : n / p ^ Nat.log p n < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      simpa [pow_succ'] using Nat.lt_pow_succ_log_self hp.one_lt n
    have hA_lead : p ∣ ∑ k ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
        (Finset.Icc 1 (n / p ^ Nat.log p n)).lcm (fun x => x) / k :=
      (c3_prime_dvd_harmA_iff_zmod_sum hp (by omega) hdp).2 hsum
    have hA : p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k :=
      (c2_prime_dvd_harmA_iff_leading_digit hp hn).2 hA_lead
    have hdvd_gcd : p ∣ Nat.gcd (∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k)
        ((Finset.Icc 1 n).lcm (fun x => x)) := Nat.dvd_gcd hA hL
    rw [hgcd] at hdvd_gcd
    exact hp.not_dvd_one hdvd_gcd
  · intro h
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hA : p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k :=
      dvd_trans hdvd (Nat.gcd_dvd_left _ _)
    have hL : p ∣ (Finset.Icc 1 n).lcm (fun x => x) :=
      dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    have hp_le : p ≤ n := by
      have := (c2_prime_pow_dvd_harmL_iff (n := n) (p := p) (e := 1) hp le_rfl).1 (by simpa using hL)
      simpa using this
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      exact c2_not_two_dvd_harmA hn hA
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hpow_le : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
    have hd1 : 1 ≤ n / p ^ Nat.log p n := Nat.div_pos hpow_le (pow_pos hp.pos _)
    have hd_ne1 : n / p ^ Nat.log p n ≠ 1 := by
      intro h1
      exact c2_not_prime_dvd_harmA_of_leading_one hp hn h1 hA
    have hd2 : 2 ≤ n / p ^ Nat.log p n := by omega
    have hpn2 : p ≤ n / 2 := by
      have hlog1 : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hp_le)
      have hp_le_pow : p ≤ p ^ Nat.log p n := by
        calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp.pos hlog1
      have hmul : 2 * p ^ Nat.log p n ≤ n := by
        have := Nat.mul_le_mul_right (p ^ Nat.log p n) hd2
        exact le_trans this (Nat.div_mul_le_self n _)
      omega
    have hdp : n / p ^ Nat.log p n < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      simpa [pow_succ'] using Nat.lt_pow_succ_log_self hp.one_lt n
    have hA_lead : p ∣ ∑ k ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
        (Finset.Icc 1 (n / p ^ Nat.log p n)).lcm (fun x => x) / k :=
      (c2_prime_dvd_harmA_iff_leading_digit hp hn).1 hA
    have hsum : (∑ k ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (k : ZMod p)⁻¹) = 0 :=
      (c3_prime_dvd_harmA_iff_zmod_sum hp hd1 hdp).1 hA_lead
    exact h p hp hp3 hpn2 hd2 hsum

lemma c4_toy_three_pow_coprime_210 (a : ℕ) (_ha : 1 ≤ a) :
    ∃ m ∈ Finset.Icc a (a + 2),
      Nat.Coprime (∑ k ∈ Finset.Icc 1 (3 ^ m), (Finset.Icc 1 (3 ^ m)).lcm (fun x => x) / k) 210 := by
  have h5_shift : ∀ m : ℕ,
      (5 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ m), (Finset.Icc 1 (3 ^ m)).lcm (fun x => x) / k) →
      ¬ (5 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ (m + 1)), (Finset.Icc 1 (3 ^ (m + 1))).lcm (fun x => x) / k) ∧
      ¬ (5 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ (m + 2)), (Finset.Icc 1 (3 ^ (m + 2))).lcm (fun x => x) / k) := by
    intro m hm5
    have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    have h5p : Nat.Prime 5 := by decide
    have hlead := (c2_prime_dvd_harmA_iff_leading_digit h5p hpos).1 hm5
    set b := Nat.log 5 (3 ^ m)
    have hd1 : 1 ≤ 3 ^ m / 5 ^ b := Nat.div_pos (Nat.pow_log_le_self 5 (by positivity)) (pow_pos h5p.pos _)
    have hd5 : 3 ^ m / 5 ^ b < 5 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos h5p.pos _)]
      simpa [pow_succ'] using Nat.lt_pow_succ_log_self h5p.one_lt (3 ^ m)
    have hd_eq : 3 ^ m / 5 ^ b = 4 := by
      have hcases : 3 ^ m / 5 ^ b = 1 ∨ 3 ^ m / 5 ^ b = 2 ∨ 3 ^ m / 5 ^ b = 3 ∨ 3 ^ m / 5 ^ b = 4 := by omega
      rcases hcases with hd | hd | hd | hd
      · rw [hd] at hlead; exfalso; revert hlead; decide
      · rw [hd] at hlead; exfalso; revert hlead; decide
      · rw [hd] at hlead; exfalso; revert hlead; decide
      · exact hd
    have hlo : 4 * 5 ^ b ≤ 3 ^ m := by
      have := Nat.div_mul_le_self (3 ^ m) (5 ^ b)
      rwa [hd_eq] at this
    have hhi : 3 ^ m < 5 ^ (b + 1) := Nat.lt_pow_succ_log_self h5p.one_lt (3 ^ m)
    constructor
    · intro hm1
      have hpos1 : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow (m + 1) 3 (by norm_num)
      have hlo1 : 2 * 5 ^ (b + 1) ≤ 3 ^ (m + 1) := by
        have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
        have h5 : 5 ^ (b + 1) = 5 * 5 ^ b := by ring
        omega
      have hhi1 : 3 ^ (m + 1) < 3 * 5 ^ (b + 1) := by
        have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
        omega
      have hlog1 : Nat.log 5 (3 ^ (m + 1)) = b + 1 := by
        apply le_antisymm
        · have hlt : 3 ^ (m + 1) < 5 ^ (b + 2) := by
            have h5 : 5 ^ (b + 2) = 5 * 5 ^ (b + 1) := by ring
            omega
          exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by positivity) hlt)
        · exact Nat.le_log_of_pow_le h5p.one_lt (by omega)
      have hd_eq1 : 3 ^ (m + 1) / 5 ^ Nat.log 5 (3 ^ (m + 1)) = 2 := by
        rw [hlog1]
        have hp5 : 0 < 5 ^ (b + 1) := pow_pos h5p.pos _
        have hge : 2 ≤ 3 ^ (m + 1) / 5 ^ (b + 1) := (Nat.le_div_iff_mul_le hp5).2 hlo1
        have hlt : 3 ^ (m + 1) / 5 ^ (b + 1) < 3 := (Nat.div_lt_iff_lt_mul hp5).2 hhi1
        omega
      have hlead1 := (c2_prime_dvd_harmA_iff_leading_digit h5p hpos1).1 hm1
      rw [hd_eq1] at hlead1
      revert hlead1; decide
    · have hlo2 : 5 ^ (b + 2) ≤ 3 ^ (m + 2) := by
        have h3 : 3 ^ (m + 2) = 9 * 3 ^ m := by ring
        have h5 : 5 ^ (b + 2) = 25 * 5 ^ b := by ring
        omega
      have hhi2 : 3 ^ (m + 2) < 2 * 5 ^ (b + 2) := by
        have h3 : 3 ^ (m + 2) = 9 * 3 ^ m := by ring
        have h5a : 5 ^ (b + 1) = 5 * 5 ^ b := by ring
        have h5b : 5 ^ (b + 2) = 25 * 5 ^ b := by ring
        omega
      exact c2_not_prime_dvd_harmA_of_lt_two_mul_pow h5p hlo2 hhi2
  have h7_shift : ∀ m : ℕ,
      (7 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ m), (Finset.Icc 1 (3 ^ m)).lcm (fun x => x) / k) →
      ¬ (7 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ (m + 1)), (Finset.Icc 1 (3 ^ (m + 1))).lcm (fun x => x) / k) ∧
      ¬ (7 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ (m + 2)), (Finset.Icc 1 (3 ^ (m + 2))).lcm (fun x => x) / k) := by
    intro m hm7
    have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    have h7p : Nat.Prime 7 := by decide
    have hlead := (c2_prime_dvd_harmA_iff_leading_digit h7p hpos).1 hm7
    set b := Nat.log 7 (3 ^ m)
    have hd1 : 1 ≤ 3 ^ m / 7 ^ b := Nat.div_pos (Nat.pow_log_le_self 7 (by positivity)) (pow_pos h7p.pos _)
    have hd7 : 3 ^ m / 7 ^ b < 7 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos h7p.pos _)]
      simpa [pow_succ'] using Nat.lt_pow_succ_log_self h7p.one_lt (3 ^ m)
    have hd_eq : 3 ^ m / 7 ^ b = 6 := by
      have hcases : 3 ^ m / 7 ^ b = 1 ∨ 3 ^ m / 7 ^ b = 2 ∨ 3 ^ m / 7 ^ b = 3 ∨
          3 ^ m / 7 ^ b = 4 ∨ 3 ^ m / 7 ^ b = 5 ∨ 3 ^ m / 7 ^ b = 6 := by omega
      rcases hcases with hd | hd | hd | hd | hd | hd
      · rw [hd] at hlead; exfalso; revert hlead; decide
      · rw [hd] at hlead; exfalso; revert hlead; decide
      · rw [hd] at hlead; exfalso; revert hlead; decide
      · rw [hd] at hlead; exfalso; revert hlead; decide
      · rw [hd] at hlead; exfalso; revert hlead; decide
      · exact hd
    have hlo : 6 * 7 ^ b ≤ 3 ^ m := by
      have := Nat.div_mul_le_self (3 ^ m) (7 ^ b)
      rwa [hd_eq] at this
    have hhi : 3 ^ m < 7 ^ (b + 1) := Nat.lt_pow_succ_log_self h7p.one_lt (3 ^ m)
    constructor
    · intro hm1
      have hpos1 : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow (m + 1) 3 (by norm_num)
      have hlo1 : 2 * 7 ^ (b + 1) ≤ 3 ^ (m + 1) := by
        have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
        have h7 : 7 ^ (b + 1) = 7 * 7 ^ b := by ring
        omega
      have hhi1 : 3 ^ (m + 1) < 3 * 7 ^ (b + 1) := by
        have h3 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
        omega
      have hlog1 : Nat.log 7 (3 ^ (m + 1)) = b + 1 := by
        apply le_antisymm
        · have hlt : 3 ^ (m + 1) < 7 ^ (b + 2) := by
            have h7 : 7 ^ (b + 2) = 7 * 7 ^ (b + 1) := by ring
            omega
          exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by positivity) hlt)
        · exact Nat.le_log_of_pow_le h7p.one_lt (by omega)
      have hd7_eq1 : 3 ^ (m + 1) / 7 ^ Nat.log 7 (3 ^ (m + 1)) = 2 := by
        rw [hlog1]
        have hp7 : 0 < 7 ^ (b + 1) := pow_pos h7p.pos _
        have hge : 2 ≤ 3 ^ (m + 1) / 7 ^ (b + 1) := (Nat.le_div_iff_mul_le hp7).2 hlo1
        have hlt : 3 ^ (m + 1) / 7 ^ (b + 1) < 3 := (Nat.div_lt_iff_lt_mul hp7).2 hhi1
        omega
      have hlead1 := (c2_prime_dvd_harmA_iff_leading_digit h7p hpos1).1 hm1
      rw [hd7_eq1] at hlead1
      revert hlead1; decide
    · have hlo2 : 7 ^ (b + 2) ≤ 3 ^ (m + 2) := by
        have h3 : 3 ^ (m + 2) = 9 * 3 ^ m := by ring
        have h7 : 7 ^ (b + 2) = 49 * 7 ^ b := by ring
        omega
      have hhi2 : 3 ^ (m + 2) < 2 * 7 ^ (b + 2) := by
        have h3 : 3 ^ (m + 2) = 9 * 3 ^ m := by ring
        have h7a : 7 ^ (b + 1) = 7 * 7 ^ b := by ring
        have h7b : 7 ^ (b + 2) = 49 * 7 ^ b := by ring
        omega
      exact c2_not_prime_dvd_harmA_of_lt_two_mul_pow h7p hlo2 hhi2
  have hcop : ∀ m : ℕ,
      ¬ (5 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ m), (Finset.Icc 1 (3 ^ m)).lcm (fun x => x) / k) →
      ¬ (7 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ m), (Finset.Icc 1 (3 ^ m)).lcm (fun x => x) / k) →
      Nat.Coprime (∑ k ∈ Finset.Icc 1 (3 ^ m), (Finset.Icc 1 (3 ^ m)).lcm (fun x => x) / k) 210 := by
    intro m h5 h7
    have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    have h2 : ¬ (2 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ m), (Finset.Icc 1 (3 ^ m)).lcm (fun x => x) / k) :=
      c2_not_two_dvd_harmA hpos
    have h3 : ¬ (3 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ m), (Finset.Icc 1 (3 ^ m)).lcm (fun x => x) / k) :=
      c2_not_prime_dvd_harmA_of_lt_two_mul_pow (by decide) le_rfl (by omega)
    have h210 : (210 : ℕ) = 2 * (3 * (5 * 7)) := by norm_num
    rw [h210]
    refine Nat.Coprime.mul_right ?_ (Nat.Coprime.mul_right ?_ (Nat.Coprime.mul_right ?_ ?_))
    · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h2 |>.symm
    · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h3 |>.symm
    · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h5 |>.symm
    · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h7 |>.symm
  by_cases ha5 : 5 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ a), (Finset.Icc 1 (3 ^ a)).lcm (fun x => x) / k
  · obtain ⟨h5_1, h5_2⟩ := h5_shift a ha5
    by_cases ha1_7 : 7 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ (a + 1)), (Finset.Icc 1 (3 ^ (a + 1))).lcm (fun x => x) / k
    · obtain ⟨h7_2, _⟩ := h7_shift (a + 1) ha1_7
      exact ⟨a + 2, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, hcop (a + 2) h5_2 h7_2⟩
    · exact ⟨a + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hcop (a + 1) h5_1 ha1_7⟩
  · by_cases ha7 : 7 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ a), (Finset.Icc 1 (3 ^ a)).lcm (fun x => x) / k
    · obtain ⟨h7_1, h7_2⟩ := h7_shift a ha7
      by_cases ha1_5 : 5 ∣ ∑ k ∈ Finset.Icc 1 (3 ^ (a + 1)), (Finset.Icc 1 (3 ^ (a + 1))).lcm (fun x => x) / k
      · obtain ⟨h5_2, _⟩ := h5_shift (a + 1) ha1_5
        exact ⟨a + 2, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, hcop (a + 2) h5_2 h7_2⟩
      · exact ⟨a + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hcop (a + 1) ha1_5 h7_1⟩
    · exact ⟨a, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, hcop a ha5 ha7⟩

lemma c4_harmL_le_sixteen_pow (d : ℕ) :
    (Finset.Icc 1 d).lcm (fun x => x) ≤ 16 ^ d := by
  by_cases hd0 : d = 0
  · subst hd0
    simp
  set s := (Finset.Icc 1 d).filter Nat.Prime
  set P := ∏ p ∈ s, p ^ Nat.log p d
  have hP_pos : 0 < P := Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _)
  have hL_dvd_P : (Finset.Icc 1 d).lcm (fun x => x) ∣ P := by
    refine Finset.lcm_dvd fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hkd : k ≤ d := (Finset.mem_Icc.1 hk).2
    have hk0 : k ≠ 0 := by omega
    rw [Nat.prod_primeFactors_pow_factorization hk0]
    have hsub : k.primeFactors ⊆ s := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ d := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hkd
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp_prime.one_le, hp_le⟩, hp_prime⟩
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpow_dvd : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
    have hpow_le : p ^ k.factorization p ≤ d := le_trans (Nat.le_of_dvd (by omega) hpow_dvd) hkd
    exact Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp_prime.one_lt hpow_le)
  have hL_le_P : (Finset.Icc 1 d).lcm (fun x => x) ≤ P := Nat.le_of_dvd hP_pos hL_dvd_P
  set s1 := s.filter (fun p => p ≤ Nat.sqrt d)
  set s2 := s.filter (fun p => ¬ p ≤ Nat.sqrt d)
  have hP_split : P = (∏ p ∈ s1, p ^ Nat.log p d) * (∏ p ∈ s2, p ^ Nat.log p d) :=
    (Finset.prod_filter_mul_prod_filter_not s (fun p => p ≤ Nat.sqrt d) _).symm
  have hs1_bound : ∏ p ∈ s1, p ^ Nat.log p d ≤ 4 ^ d := by
    have h1 : ∏ p ∈ s1, p ^ Nat.log p d ≤ ∏ _p ∈ s1, d :=
      Finset.prod_le_prod (fun p _ => Nat.pow_log_le_self p hd0)
    have hcard : s1.card ≤ Nat.sqrt d := by
      have hsub : s1 ⊆ Finset.Icc 1 (Nat.sqrt d) := by
        intro p hp
        have hp1 : p ∈ s := (Finset.mem_filter.1 hp).1
        have hp2 : p ≤ Nat.sqrt d := (Finset.mem_filter.1 hp).2
        exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hp1).1).1, hp2⟩
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    have hd_le_four_sqrt : d ≤ 4 ^ Nat.sqrt d := by
      have hsq : ∀ k : ℕ, 1 ≤ k → (k + 1) ^ 2 ≤ 4 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · subst hm; norm_num
          · have ih' := ih (by omega)
            have : (m + 1 + 1) ^ 2 ≤ 4 * (m + 1) ^ 2 := by nlinarith
            calc (m + 1 + 1) ^ 2 ≤ 4 * (m + 1) ^ 2 := this
            _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih'
            _ = 4 ^ (m + 1) := by ring
      have hsqrt_pos : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.2 (by omega)
      have hlt : d < (Nat.sqrt d + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt d
      exact le_trans (le_of_lt hlt) (hsq (Nat.sqrt d) hsqrt_pos)
    calc ∏ p ∈ s1, p ^ Nat.log p d
        ≤ d ^ s1.card := by simpa [Finset.prod_const] using h1
      _ ≤ d ^ Nat.sqrt d := Nat.pow_le_pow_right (by omega) hcard
      _ ≤ (4 ^ Nat.sqrt d) ^ Nat.sqrt d := Nat.pow_le_pow_left hd_le_four_sqrt _
      _ = 4 ^ (Nat.sqrt d * Nat.sqrt d) := (pow_mul 4 _ _).symm
      _ ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) (Nat.sqrt_le d)
  have hs2_bound : ∏ p ∈ s2, p ^ Nat.log p d ≤ 4 ^ d := by
    have hlog1 : ∀ p ∈ s2, p ^ Nat.log p d = p := by
      intro p hp
      have hps : p ∈ s := (Finset.mem_filter.1 hp).1
      have hgt : Nat.sqrt d < p := Nat.lt_of_not_ge (Finset.mem_filter.1 hp).2
      have hp_prime : p.Prime := (Finset.mem_filter.1 hps).2
      have hp_le : p ≤ d := (Finset.mem_Icc.1 (Finset.mem_filter.1 hps).1).2
      have hlt2 : d < p ^ 2 := by
        have h1 : Nat.sqrt d + 1 ≤ p := hgt
        have h2 : d < (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := Nat.lt_succ_sqrt d
        have h3 : (Nat.sqrt d + 1) * (Nat.sqrt d + 1) ≤ p * p := Nat.mul_le_mul h1 h1
        simpa [sq] using lt_of_lt_of_le h2 h3
      have hlog_lt : Nat.log p d < 2 := Nat.log_lt_of_lt_pow hd0 hlt2
      have hlog_ge : 1 ≤ Nat.log p d := Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hp_le)
      have hlog_eq : Nat.log p d = 1 := by omega
      simp [hlog_eq]
    rw [Finset.prod_congr rfl hlog1]
    have hsub : s2 ⊆ (Finset.range (d + 1)).filter Nat.Prime := by
      intro p hp
      have hps : p ∈ s := (Finset.mem_filter.1 hp).1
      have hp_le : p ≤ d := (Finset.mem_Icc.1 (Finset.mem_filter.1 hps).1).2
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), (Finset.mem_filter.1 hps).2⟩
    have hprod_le : ∏ p ∈ s2, p ≤ primorial d := by
      rw [primorial]
      exact Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ =>
        (Finset.mem_filter.1 hp).2.one_le)
    exact le_trans hprod_le (primorial_le_four_pow d)
  calc (Finset.Icc 1 d).lcm (fun x => x)
      ≤ P := hL_le_P
    _ = (∏ p ∈ s1, p ^ Nat.log p d) * (∏ p ∈ s2, p ^ Nat.log p d) := hP_split
    _ ≤ 4 ^ d * 4 ^ d := Nat.mul_le_mul hs1_bound hs2_bound
    _ = 16 ^ d := by rw [← mul_pow]; norm_num

lemma c4_not_prime_dvd_harmA_of_gt_sixteen_pow {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hgt : (n / p ^ Nat.log p n) * 16 ^ (n / p ^ Nat.log p n) < p) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  refine c4_not_prime_dvd_harmA_of_gt_mul_harmL hp hn ?_
  calc (n / p ^ Nat.log p n) * (Finset.Icc 1 (n / p ^ Nat.log p n)).lcm (fun x => x)
      ≤ (n / p ^ Nat.log p n) * 16 ^ (n / p ^ Nat.log p n) :=
        Nat.mul_le_mul_left _ (c4_harmL_le_sixteen_pow _)
    _ < p := hgt

lemma c5_zmod_harm_reflect {p d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hd : d ≤ p - 1) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (p - 1 - d), (k : ZMod p)⁻¹ =
      ∑ k ∈ Finset.Icc (1 : ℕ) d, (k : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hneg : ∀ k ∈ Finset.Icc (1 : ℕ) (p - 1),
      ((p - k : ℕ) : ZMod p)⁻¹ = -(k : ZMod p)⁻¹ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, inv_neg]
    rfl
  have hfull : ∑ k ∈ Finset.Icc (1 : ℕ) (p - 1), (k : ZMod p)⁻¹ = 0 := by
    have hsym : ∑ k ∈ Finset.Icc (1 : ℕ) (p - 1), (k : ZMod p)⁻¹ =
        -(∑ k ∈ Finset.Icc (1 : ℕ) (p - 1), (k : ZMod p)⁻¹) := by
      calc ∑ k ∈ Finset.Icc (1 : ℕ) (p - 1), (k : ZMod p)⁻¹
          = ∑ k ∈ Finset.Icc (1 : ℕ) (p - 1), ((p - k : ℕ) : ZMod p)⁻¹ := by
            refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
            · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
            · intro b hb; rw [Finset.mem_Icc] at hb
              exact ⟨p - b, by rw [Finset.mem_Icc]; omega, by omega⟩
            · intro k hk
              rw [Finset.mem_Icc] at hk
              have hk' : p - (p - k) = k := by omega
              rw [hk']
        _ = ∑ k ∈ Finset.Icc (1 : ℕ) (p - 1), -(k : ZMod p)⁻¹ :=
            Finset.sum_congr rfl hneg
        _ = -(∑ k ∈ Finset.Icc (1 : ℕ) (p - 1), (k : ZMod p)⁻¹) :=
            Finset.sum_neg_distrib (fun k : ℕ => (k : ZMod p)⁻¹)
    have h2 : (2 : ZMod p) * ∑ k ∈ Finset.Icc (1 : ℕ) (p - 1), (k : ZMod p)⁻¹ = 0 := by
      rw [two_mul]
      nth_rw 2 [hsym]
      exact add_neg_cancel _
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hsplit : Finset.Icc (1 : ℕ) (p - 1) =
      Finset.Icc (1 : ℕ) d ∪ Finset.Icc (d + 1) (p - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (1 : ℕ) d) (Finset.Icc (d + 1) (p - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  have hsum_split : ∑ k ∈ Finset.Icc (1 : ℕ) d, (k : ZMod p)⁻¹ +
      ∑ k ∈ Finset.Icc (d + 1) (p - 1), (k : ZMod p)⁻¹ = 0 := by
    rw [← Finset.sum_union hdisj, ← hsplit, hfull]
  have htail : ∑ k ∈ Finset.Icc (d + 1) (p - 1), (k : ZMod p)⁻¹ =
      -(∑ k ∈ Finset.Icc (1 : ℕ) (p - 1 - d), (k : ZMod p)⁻¹) := by
    calc ∑ k ∈ Finset.Icc (d + 1) (p - 1), (k : ZMod p)⁻¹
        = ∑ k ∈ Finset.Icc (1 : ℕ) (p - 1 - d), ((p - k : ℕ) : ZMod p)⁻¹ := by
          refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
          · intro b hb; rw [Finset.mem_Icc] at hb
            exact ⟨p - b, by rw [Finset.mem_Icc]; omega, by omega⟩
          · intro k hk
            rw [Finset.mem_Icc] at hk
            have hk' : p - (p - k) = k := by omega
            rw [hk']
      _ = ∑ k ∈ Finset.Icc (1 : ℕ) (p - 1 - d), -(k : ZMod p)⁻¹ := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          apply hneg
          rw [Finset.mem_Icc] at hk ⊢
          omega
      _ = -(∑ k ∈ Finset.Icc (1 : ℕ) (p - 1 - d), (k : ZMod p)⁻¹) :=
          Finset.sum_neg_distrib (fun k : ℕ => (k : ZMod p)⁻¹)
  have hB : ∑ k ∈ Finset.Icc (d + 1) (p - 1), (k : ZMod p)⁻¹ =
      -(∑ k ∈ Finset.Icc (1 : ℕ) d, (k : ZMod p)⁻¹) :=
    eq_neg_of_add_eq_zero_right hsum_split
  rw [htail] at hB
  exact neg_inj.mp hB

lemma c5_prime_dvd_harmA_iff_reflect {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    (hd_le : n / p ^ Nat.log p n ≤ p - 2) :
    (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) ↔
      (p ∣ ∑ k ∈ Finset.Icc 1 (p - 1 - n / p ^ Nat.log p n),
        (Finset.Icc 1 (p - 1 - n / p ^ Nat.log p n)).lcm (fun x => x) / k) := by
  set d := n / p ^ Nat.log p n
  have hd1 : 1 ≤ d := Nat.div_pos (Nat.pow_log_le_self p (by omega)) (pow_pos hp.pos _)
  have hdp : d < p := by omega
  have hr1 : 1 ≤ p - 1 - d := by omega
  have hrp : p - 1 - d < p := by omega
  rw [c2_prime_dvd_harmA_iff_leading_digit hp hn,
      c3_prime_dvd_harmA_iff_zmod_sum hp hd1 hdp,
      c3_prime_dvd_harmA_iff_zmod_sum hp hr1 hrp,
      c5_zmod_harm_reflect hp hp3 (by omega)]

lemma c5_not_prime_dvd_harmA_sub_two {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    (hlead : n / p ^ Nat.log p n = p - 2) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  rw [c5_prime_dvd_harmA_iff_reflect hp hp3 hn (by omega)]
  have h1 : p - 1 - n / p ^ Nat.log p n = 1 := by omega
  rw [h1]
  refine c2_not_prime_dvd_harmA_of_leading_one hp (by omega) ?_
  rw [Nat.log_of_lt hp.one_lt, pow_zero, Nat.div_one]

lemma c5_not_prime_dvd_harmA_of_reflect_lt {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    (hd_le : n / p ^ Nat.log p n ≤ p - 2)
    (hgt : (p - 1 - n / p ^ Nat.log p n) * 16 ^ (p - 1 - n / p ^ Nat.log p n) < p) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  rw [c5_prime_dvd_harmA_iff_reflect hp hp3 hn hd_le]
  set r := p - 1 - n / p ^ Nat.log p n
  have hr1 : 1 ≤ r := by omega
  have hrp : r < p := lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have hlog : Nat.log p r = 0 := Nat.log_of_lt hrp
  have hgt' : (r / p ^ Nat.log p r) * 16 ^ (r / p ^ Nat.log p r) < p := by
    rw [hlog, pow_zero, Nat.div_one]
    exact hgt
  exact c4_not_prime_dvd_harmA_of_gt_sixteen_pow hp hr1 hgt'

lemma c5_not_prime_dvd_harmA_of_reflect_mul_harmL {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    (hd_le : n / p ^ Nat.log p n ≤ p - 2)
    (hgt : (p - 1 - n / p ^ Nat.log p n) *
      (Finset.Icc 1 (p - 1 - n / p ^ Nat.log p n)).lcm (fun x => x) < p) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  rw [c5_prime_dvd_harmA_iff_reflect hp hp3 hn hd_le]
  set r := p - 1 - n / p ^ Nat.log p n
  have hr1 : 1 ≤ r := by omega
  have hrp : r < p := lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have hlog : Nat.log p r = 0 := Nat.log_of_lt hrp
  have hgt' : (r / p ^ Nat.log p r) * (Finset.Icc 1 (r / p ^ Nat.log p r)).lcm (fun x => x) < p := by
    rw [hlog, pow_zero, Nat.div_one]
    exact hgt
  exact c4_not_prime_dvd_harmA_of_gt_mul_harmL hp hr1 hgt'

lemma c5_not_prime_dvd_harmA_of_leading_two {n p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n)
    (hlead : n / p ^ Nat.log p n = 2) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  refine c4_not_prime_dvd_harmA_of_gt_mul_harmL hp hn ?_
  rw [hlead]
  have hlcm : (Finset.Icc 1 2).lcm (fun x => x) = 2 := by decide
  rw [hlcm]
  omega

lemma c5_not_prime_dvd_harmA_sub_three {n p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n)
    (hlead : n / p ^ Nat.log p n = p - 3) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  refine c5_not_prime_dvd_harmA_of_reflect_mul_harmL hp (by omega) hn (by omega) ?_
  have hr : p - 1 - n / p ^ Nat.log p n = 2 := by omega
  rw [hr]
  have hlcm : (Finset.Icc 1 2).lcm (fun x => x) = 2 := by decide
  rw [hlcm]
  omega

lemma c5_prime_dvd_harmA_of_leading_three_iff {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hlead : n / p ^ Nat.log p n = 3) :
    (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) ↔ p = 11 := by
  rw [c2_prime_dvd_harmA_iff_leading_digit hp hn, hlead]
  have hval : ∑ k ∈ Finset.Icc 1 3, (Finset.Icc 1 3).lcm (fun x => x) / k = 11 := by decide
  rw [hval]
  exact Nat.prime_dvd_prime_iff_eq hp (by decide)

lemma c5_not_prime_dvd_harmA_of_leading_four {n p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hn : 1 ≤ n)
    (hlead : n / p ^ Nat.log p n = 4) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  rw [c2_prime_dvd_harmA_iff_leading_digit hp hn, hlead]
  have hval : ∑ k ∈ Finset.Icc 1 4, (Finset.Icc 1 4).lcm (fun x => x) / k = 25 := by decide
  rw [hval]
  intro hdvd
  have h25 : (25 : ℕ) = 5 * 5 := by norm_num
  rw [h25] at hdvd
  rcases hp.dvd_mul.mp hdvd with h5 | h5 <;>
  · have := Nat.le_of_dvd (by norm_num) h5
    omega

lemma c5_not_prime_dvd_harmA_sub_five {n p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hn : 1 ≤ n)
    (hlead : n / p ^ Nat.log p n = p - 5) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  rw [c5_prime_dvd_harmA_iff_reflect hp (by omega) hn (by omega)]
  have hr : p - 1 - n / p ^ Nat.log p n = 4 := by omega
  rw [hr]
  refine c5_not_prime_dvd_harmA_of_leading_four hp hp7 (by omega) ?_
  rw [Nat.log_of_lt (by omega : 4 < p), pow_zero, Nat.div_one]

lemma c5_zmod_harm_not_both_zero_succ {p d : ℕ} (hp : p.Prime) (hdp : d + 1 < p)
    (h0 : ∑ k ∈ Finset.Icc (1 : ℕ) d, (k : ZMod p)⁻¹ = 0) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (d + 1), (k : ZMod p)⁻¹ ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hsplit : Finset.Icc (1 : ℕ) (d + 1) = insert (d + 1) (Finset.Icc (1 : ℕ) d) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : d + 1 ∉ Finset.Icc (1 : ℕ) d := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnotmem, h0, add_zero]
  refine inv_ne_zero ?_
  intro hz
  have hdvd : p ∣ d + 1 := (ZMod.natCast_eq_zero_iff (d + 1) p).mp (by simpa using hz)
  have := Nat.le_of_dvd (by omega) hdvd
  omega

lemma c5_prime_dvd_harmA_of_leading_pred {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    (hlead : n / p ^ Nat.log p n = p - 1) :
    p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k := by
  rw [c2_prime_dvd_harmA_iff_leading_digit hp hn, hlead,
      c3_prime_dvd_harmA_iff_zmod_sum hp (by omega) (by omega)]
  have h := c5_zmod_harm_reflect hp hp3 (d := 0) (by omega)
  simp only [Nat.sub_zero, Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty] at h
  exact h

lemma c5_not_prime_dvd_harmA_of_large_prime {n p : ℕ} (hp : p.Prime)
    (hn : 1024 ≤ n) (hpn : p ≤ n) (hbig : n < (Nat.log 2 n / 10 + 1) * p) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  set D := Nat.log 2 n / 10
  have hlog10 : 10 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hD1 : 1 ≤ D := by omega
  have hpowD : 2 ^ (10 * D) ≤ n := by
    calc 2 ^ (10 * D) ≤ 2 ^ Nat.log 2 n :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hsq : ∀ k, 1 ≤ k → (k + 1) ^ 2 < 2 ^ (10 * k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · have h1 := ih hm
        have h2 : (m + 1 + 1) ^ 2 ≤ 4 * (m + 1) ^ 2 := by nlinarith
        have h3 : 2 ^ (10 * (m + 1)) = 1024 * 2 ^ (10 * m) := by
          rw [mul_add, mul_one, pow_add]; ring
        nlinarith
  have hmul : ∀ k, k * (k + 1) ≤ 64 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · have h1 : (m + 1) * (m + 2) ≤ 64 * (m * (m + 1)) := by nlinarith
        have h2 : 64 ^ (m + 1) = 64 * 64 ^ m := by rw [pow_succ]; ring
        nlinarith
  have hDsq : (D + 1) ^ 2 < n := lt_of_lt_of_le (hsq D hD1) hpowD
  have hDp : D + 1 < p := by nlinarith
  have hnp2 : n < p ^ 2 := by nlinarith
  have hlogp : Nat.log p n = 1 := by
    have hlo : 1 ≤ Nat.log p n :=
      Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
    have hhi : Nat.log p n < 2 :=
      Nat.log_lt_of_lt_pow (by omega) hnp2
    omega
  set d := n / p ^ Nat.log p n
  have hd_eq : d = n / p := by simp only [d, hlogp, pow_one]
  have hd_le : d ≤ D := by
    rw [hd_eq]
    have : n / p < D + 1 := Nat.div_lt_of_lt_mul (by linarith)
    omega
  have h16 : (D + 1) * (d * 16 ^ d) < (D + 1) * p := by
    calc (D + 1) * (d * 16 ^ d)
        ≤ (D + 1) * (D * 16 ^ D) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul hd_le (Nat.pow_le_pow_right (by norm_num) hd_le))
      _ = D * (D + 1) * 16 ^ D := by ring
      _ ≤ 64 ^ D * 16 ^ D := Nat.mul_le_mul_right _ (hmul D)
      _ = 2 ^ (10 * D) := by
          rw [← mul_pow]
          have h1024 : (64 * 16 : ℕ) = 2 ^ 10 := by norm_num
          rw [h1024, ← pow_mul]
      _ ≤ n := hpowD
      _ < (D + 1) * p := hbig
  have hgt : d * 16 ^ d < p := by nlinarith
  exact c4_not_prime_dvd_harmA_of_gt_sixteen_pow hp (by omega) hgt

lemma c5_target_of_open_gap
    (h_gap : ∀ N : ℕ, ∃ n ≥ max N 1024, ∀ p : ℕ, p.Prime → 3 ≤ p →
      (Nat.log 2 n / 10 + 1) * p ≤ n →
      let d := n / p ^ Nat.log p n
      d ≠ p - 1 ∧ (d * 16 ^ d < p ∨ (p - 1 - d) * 16 ^ (p - 1 - d) < p ∨
        (∑ k ∈ Finset.Icc (1 : ℕ) d, (k : ZMod p)⁻¹) ≠ 0)) :
    ∀ N : ℕ, ∃ n ≥ N, Nat.Coprime
      (∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k)
      ((Finset.Icc 1 n).lcm (fun x => x)) := by
  intro N
  obtain ⟨n, hn, hcond⟩ := h_gap N
  have hn1024 : 1024 ≤ n := le_trans (le_max_right N 1024) hn
  refine ⟨n, le_trans (le_max_left N 1024) hn, ?_⟩
  rw [c4_coprime_harmA_harmL_iff (by omega)]
  intro p hp hp3 hpn2 hd2
  set d := n / p ^ Nat.log p n
  have hdp : d < p := by
    have hlt : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
    rw [pow_succ] at hlt
    exact Nat.div_lt_of_lt_mul hlt
  have hiff : (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) ↔
      (∑ k ∈ Finset.Icc (1 : ℕ) d, (k : ZMod p)⁻¹) = 0 := by
    rw [c2_prime_dvd_harmA_iff_leading_digit hp (by omega),
        c3_prime_dvd_harmA_iff_zmod_sum hp (by omega) hdp]
  by_cases hbig : n < (Nat.log 2 n / 10 + 1) * p
  · have hndvd := c5_not_prime_dvd_harmA_of_large_prime hp hn1024 (by omega) hbig
    exact fun h0 => hndvd (hiff.mpr h0)
  · have hle : (Nat.log 2 n / 10 + 1) * p ≤ n := Nat.le_of_not_lt hbig
    obtain ⟨hne, hdisj⟩ := hcond p hp hp3 hle
    rcases hdisj with hlo | hhi | hnz
    · have hndvd := c4_not_prime_dvd_harmA_of_gt_sixteen_pow hp (by omega) hlo
      exact fun h0 => hndvd (hiff.mpr h0)
    · have hd_le : d ≤ p - 2 := by omega
      have hndvd := c5_not_prime_dvd_harmA_of_reflect_lt hp hp3 (by omega) hd_le hhi
      exact fun h0 => hndvd (hiff.mpr h0)
    · exact hnz
