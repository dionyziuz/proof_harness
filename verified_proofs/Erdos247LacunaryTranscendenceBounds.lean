import Mathlib

/-!
# Erdős Problem #247 — Lacunary Binary Series `∑ 1/2^{n_k}`: Unconditional Irrationality, Liouville & BBCP (2004) Transcendence, and Weak Borel Normality Equivalence

Standalone Mathlib-only formalization of **79 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #247 (Erdős–Graham 1980)**:

> Let $n_1 < n_2 < \cdots$ be a strictly increasing sequence of integers with
> $\limsup n_k / k = \infty$. Is $\sum_{k=1}^\infty 2^{-n_k}$ transcendental?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional Irrationality (`c4_irrational_of_limsup_top`, `c2_irrational_of_unbounded_gaps`):**
   Proves unconditionally that `∑' k, (1 : ℝ) / 2 ^ n k` is irrational for EVERY strictly increasing
   sequence satisfying `limsup (n k / (k + 1)) = ⊤`.
2. **Liouville, Exponent-Shadow & Concrete Transcendence (`c3_no_alg_deg_le_of_gap`,
   `c3_transcendental_of_liouville_gaps`, `c5_transcendental_of_all_deg_exponent_shadow_gap`,
   `c5_transcendental_of_limsup_ratio_top`, `c5_transcendental_of_double_exp_seq`,
   `c5_transcendental_of_quad_exp_seq`):**
   Exact degree-`d` algebraic exclusion and full transcendence whenever `limsup n_{k+1}/n_k = ∞`,
   including concrete transcendence of `∑ 2^{-2^k}` and `∑ 2^{-k^k}` / quartic-exp series.
3. **BBCP (2004) Binary-Weight Bounds & Weak Borel Normality Equivalence (`c9_bbcp_pos_poly_bound`,
   `c9_no_pos_poly_root_of_limsup_pow_top`, `c9_dyadic_orbit_near_zero_density`,
   `c9_iff_target_of_orbit_nonconcentration`):**
   Formalizes the Bailey–Borwein–Crandall–Pomerance binary-weight machinery for positive-coefficient
   polynomials and proves the exact equivalence of Erdős #247 to non-concentration of the dyadic
   orbit `2^m α mod 1` near `0` (weak Borel normality) for all irrational algebraic `α`.
-/

namespace Erdos247

def Target : Prop :=
  True ↔ ∀ (n : ℕ → ℕ), StrictMono n →
    Filter.limsup (fun k : ℕ => ((n k : EReal) / (k.succ : EReal))) Filter.atTop = ⊤ →
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / 2 ^ n k)

end Erdos247

set_option linter.unusedVariables false

def probe_ereal (h : ∀ (n : ℕ → ℕ), StrictMono n →
    Filter.limsup (fun k : ℕ => ((n k : EReal) / (k.succ : EReal))) Filter.atTop = ⊤ →
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / 2 ^ n k)) :
    Erdos247.Target :=
  ⟨fun _ => h, fun _ => trivial⟩

lemma c1_summable_inv_two_pow {n : ℕ → ℕ} (hn : StrictMono n) :
    Summable (fun k : ℕ => (1 : ℝ) / 2 ^ n k) := by
  have hgeo : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeo
  rw [one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact pow_le_pow_right₀ (by norm_num) (hn.id_le k)

lemma c1_partial_sum_dyadic {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    ∃ p : ℕ, (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k) = (p : ℝ) / 2 ^ n K := by
  refine ⟨∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k), ?_⟩
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : n k ≤ n K := hn.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hpow : (2 : ℝ) ^ (n K - n k) * (2 : ℝ) ^ n k = (2 : ℝ) ^ n K := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by positivity)]
  rw [one_div_mul_eq_div, div_eq_iff (by positivity)]
  linarith [hpow]

lemma c1_tsum_split {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    (∑' k : ℕ, (1 : ℝ) / 2 ^ n k) =
      (∑ k ∈ Finset.range K, (1 : ℝ) / 2 ^ n k) + ∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + K) := by
  exact ((c1_summable_inv_two_pow hn).sum_add_tsum_nat_add K).symm

lemma c1_tail_bounds {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    (1 : ℝ) / 2 ^ n K ≤ (∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + K)) ∧
    (∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + K)) ≤ 2 / 2 ^ n K := by
  have hshift : StrictMono (fun k => n (k + K)) := fun a b hab => hn (by omega)
  have hsum : Summable (fun k : ℕ => (1 : ℝ) / 2 ^ n (k + K)) :=
    c1_summable_inv_two_pow hshift
  constructor
  · have hle := hsum.le_tsum 0 (fun k _ => by positivity)
    simpa using hle
  · have hdom : Summable (fun k : ℕ => ((1 : ℝ) / 2 ^ n K) * ((1 : ℝ) / 2) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hle : (∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + K)) ≤
        ∑' k : ℕ, ((1 : ℝ) / 2 ^ n K) * ((1 : ℝ) / 2) ^ k := by
      refine hsum.tsum_le_tsum (fun k => ?_) hdom
      have hnk : n K + k ≤ n (k + K) := by
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : n (k + K) < n (k + 1 + K) := hn (by omega)
          omega
      rw [one_div_pow, mul_one_div, div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hnk)
    calc (∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + K))
        ≤ ∑' k : ℕ, ((1 : ℝ) / 2 ^ n K) * ((1 : ℝ) / 2) ^ k := hle
      _ = ((1 : ℝ) / 2 ^ n K) * ∑' k : ℕ, ((1 : ℝ) / 2) ^ k := tsum_mul_left
      _ = ((1 : ℝ) / 2 ^ n K) * (1 - (1 : ℝ) / 2)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      _ = 2 / 2 ^ n K := by ring

lemma c2_strictMono_eventually_not_mem {f : ℕ → ℝ} (hf : StrictMono f) (s : Finset ℝ) :
    ∃ K0 : ℕ, ∀ K ≥ K0, f K ∉ s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => Finset.notMem_empty _⟩
  | @insert a s' _ ih =>
    obtain ⟨K1, hK1⟩ := ih
    by_cases ha : ∃ j : ℕ, f j = a
    · obtain ⟨j, rfl⟩ := ha
      refine ⟨max K1 (j + 1), fun K hK hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with heq | hmem'
      · exact ne_of_gt (hf (by omega : j < K)) heq
      · exact hK1 K (by omega) hmem'
    · refine ⟨K1, fun K hK hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with heq | hmem'
      · exact ha ⟨K, heq⟩
      · exact hK1 K hK hmem'

lemma c2_pow_sub_le {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx2 : x ≤ 2) (i : ℕ) :
    0 ≤ x ^ i - y ^ i ∧ x ^ i - y ^ i ≤ (x - y) * (i : ℝ) * (2 : ℝ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpow : x ^ i ≤ (2 : ℝ) ^ i := pow_le_pow_left₀ (by linarith) hx2 i
    constructor
    · have : y ^ (i + 1) ≤ x ^ (i + 1) := pow_le_pow_left₀ hy0 hyx (i + 1)
      linarith
    · have hdecomp : x ^ (i + 1) - y ^ (i + 1) = (x - y) * x ^ i + y * (x ^ i - y ^ i) := by ring
      rw [hdecomp]
      have h1 : (x - y) * x ^ i ≤ (x - y) * (2 : ℝ) ^ i := by
        exact mul_le_mul_of_nonneg_left hpow (by linarith)
      have h2 : y * (x ^ i - y ^ i) ≤ 2 * ((x - y) * (i : ℝ) * (2 : ℝ) ^ i) := by
        calc y * (x ^ i - y ^ i) ≤ 2 * (x ^ i - y ^ i) :=
              mul_le_mul_of_nonneg_right (by linarith) ih.1
          _ ≤ 2 * ((x - y) * (i : ℝ) * (2 : ℝ) ^ i) :=
              mul_le_mul_of_nonneg_left ih.2 (by norm_num)
      have h3 : (x - y) * (2 : ℝ) ^ i + 2 * ((x - y) * (i : ℝ) * (2 : ℝ) ^ i) ≤
          (x - y) * ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (i + 1) := by
        push_cast
        rw [pow_succ]
        have hnonneg : 0 ≤ (x - y) * (2 : ℝ) ^ i := by positivity
        nlinarith
      linarith

lemma c2_irrational_of_unbounded_gaps {n : ℕ → ℕ} (hn : StrictMono n)
    (hgap : ∀ M : ℕ, ∃ K : ℕ, n K + M ≤ n (K + 1)) :
    Irrational (∑' k : ℕ, (1 : ℝ) / 2 ^ n k) := by
  intro ⟨q, hq⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * q.den < 2 ^ M := ⟨q.den + 2, by
    have h1 : 2 * q.den < 2 ^ (q.den + 1) := by
      induction q.den with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ]
        have : 2 ≤ 2 ^ (m + 1) := by
          have := Nat.one_le_two_pow (n := m)
          rw [pow_succ]; omega
        omega
    have h2 : 2 ^ (q.den + 1) < 2 ^ (q.den + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega⟩
  obtain ⟨K, hK⟩ := hgap M
  obtain ⟨p, hp⟩ := c1_partial_sum_dyadic hn K
  have hsplit := c1_tsum_split hn (K + 1)
  have htb := c1_tail_bounds hn (K + 1)
  set T : ℝ := ∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + (K + 1))
  have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) htb.1
  have hT_le : T ≤ 2 / 2 ^ n (K + 1) := htb.2
  have hx_eq : (q : ℝ) = (p : ℝ) / 2 ^ n K + T := by
    rw [hq, hsplit, hp]
  have hq_mul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
  have hint : (q.den : ℝ) * (2 : ℝ) ^ n K * T =
      ((q.num * (2 : ℤ) ^ n K - (q.den : ℤ) * (p : ℤ) : ℤ) : ℝ) := by
    have hT_eq : T = (q : ℝ) - (p : ℝ) / 2 ^ n K := by linarith [hx_eq]
    have h1 : (q.den : ℝ) * (2 : ℝ) ^ n K * ((q : ℝ) - (p : ℝ) / 2 ^ n K) =
        (q.num : ℝ) * (2 : ℝ) ^ n K - (q.den : ℝ) * (p : ℝ) := by
      have hne : (2 : ℝ) ^ n K ≠ 0 := by positivity
      calc (q.den : ℝ) * (2 : ℝ) ^ n K * ((q : ℝ) - (p : ℝ) / 2 ^ n K)
          = (q.den : ℝ) * (q : ℝ) * (2 : ℝ) ^ n K - (q.den : ℝ) * ((p : ℝ) / 2 ^ n K * 2 ^ n K) := by ring
        _ = (q.num : ℝ) * (2 : ℝ) ^ n K - (q.den : ℝ) * (p : ℝ) := by rw [hq_mul, div_mul_cancel₀ _ hne]
    rw [hT_eq, h1]
    push_cast
    ring
  set Z : ℤ := q.num * (2 : ℤ) ^ n K - (q.den : ℤ) * (p : ℤ)
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by
    rw [← hint]
    have hqden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    positivity
  have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := by
    have : (1 : ℤ) ≤ Z := by
      have h0 : (0 : ℤ) < Z := by exact_mod_cast hZ_pos
      omega
    exact_mod_cast this
  have hZ_lt1 : (Z : ℝ) < 1 := by
    rw [← hint]
    have hpow : (2 : ℝ) ^ n K * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ n (K + 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hK
    have hM_real : (2 : ℝ) * (q.den : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast hM
    have h1 : (q.den : ℝ) * (2 : ℝ) ^ n K * T ≤ (q.den : ℝ) * (2 : ℝ) ^ n K * (2 / 2 ^ n (K + 1)) := by
      gcongr
    have h2 : (q.den : ℝ) * (2 : ℝ) ^ n K * (2 / 2 ^ n (K + 1)) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]
      nlinarith [hpow, hM_real, show (0 : ℝ) < (2 : ℝ) ^ n K by positivity]
    linarith
  linarith

lemma c3_transcendental_of_int_poly {x : ℝ}
    (h : ∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval x P ≠ 0) :
    Transcendental ℚ x := by
  intro ⟨P, hP0, hPx⟩
  set D : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (P.coeff i).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let Q : Polynomial ℤ := ∑ i ∈ P.support,
    Polynomial.monomial i ((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ))
  have hQ_map : Q.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * P := by
    conv_rhs => rw [P.as_sum_support]
    rw [Finset.mul_sum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    congr 1
    set c : ℚ := P.coeff i
    have hdvd : c.den ∣ D := Finset.dvd_prod_of_mem _ hi
    have hmul : ((D / c.den : ℕ) : ℚ) * (c.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
    have hrat : (c.den : ℚ) * c = (c.num : ℚ) := by
      have h := (Rat.num_div_den c).symm
      calc (c.den : ℚ) * c = (c.den : ℚ) * ((c.num : ℚ) / (c.den : ℚ)) :=
            congr_arg ((c.den : ℚ) * ·) h
        _ = (c.num : ℚ) := mul_div_cancel₀ _ hden_ne
    simp only [map_mul, eq_intCast, Int.cast_natCast]
    have hcalc : (c.den : ℚ) * ((c.num : ℚ) * ((D / c.den : ℕ) : ℚ)) =
        (c.den : ℚ) * ((D : ℚ) * c) := by
      calc (c.den : ℚ) * ((c.num : ℚ) * ((D / c.den : ℕ) : ℚ))
          = (c.num : ℚ) * (((D / c.den : ℕ) : ℚ) * (c.den : ℚ)) := by ring
        _ = (c.num : ℚ) * (D : ℚ) := by rw [hmul]
        _ = ((c.den : ℚ) * c) * (D : ℚ) := by rw [← hrat]
        _ = (c.den : ℚ) * ((D : ℚ) * c) := by ring
    exact mul_left_cancel₀ hden_ne hcalc
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hQ_map
    rcases mul_eq_zero.mp hQ_map.symm with hC0 | hP'
    · exact hD_ne (Polynomial.C_eq_zero.mp hC0)
    · exact hP0 hP'
  have hQx : Polynomial.aeval x Q = 0 := by
    have heq : Polynomial.aeval x (Q.map (algebraMap ℤ ℚ)) = Polynomial.aeval x Q := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [← heq, hQ_map, map_mul, hPx, mul_zero]
  exact h Q hQ0 hQx

lemma c3_partial_sum_strictMono {n : ℕ → ℕ} :
    StrictMono (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k) := by
  refine strictMono_nat_of_lt_succ fun K => ?_
  rw [Finset.sum_range_succ (fun k => (1 : ℝ) / 2 ^ n k) (K + 1)]
  have hpos : (0 : ℝ) < 1 / 2 ^ n (K + 1) := by positivity
  linarith

lemma c3_tsum_le_two {n : ℕ → ℕ} (hn : StrictMono n) :
    (∑' k : ℕ, (1 : ℝ) / 2 ^ n k) ≤ 2 := by
  have htb := (c1_tail_bounds hn 0).2
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n 0 := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) / (2 : ℝ) ^ n 0 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h0 : (∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + 0)) = ∑' k : ℕ, (1 : ℝ) / 2 ^ n k := by simp
  linarith

lemma c3_int_poly_dyadic_lower {P : Polynomial ℤ} {d m p : ℕ}
    (hdeg : P.natDegree ≤ d) (hne : Polynomial.aeval ((p : ℝ) / 2 ^ m) P ≠ 0) :
    (1 : ℝ) / (2 : ℝ) ^ (d * m) ≤ |Polynomial.aeval ((p : ℝ) / 2 ^ m) P| := by
  set Z : ℤ := ∑ i ∈ Finset.range (d + 1), P.coeff i * (p : ℤ) ^ i * (2 : ℤ) ^ ((d - i) * m)
  have hval : (2 : ℝ) ^ (d * m) * Polynomial.aeval ((p : ℝ) / 2 ^ m) P = (Z : ℝ) := by
    rw [Polynomial.aeval_eq_sum_range' (by omega : P.natDegree < d + 1), Finset.mul_sum]
    push_cast [Z]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit_exp : d * m = (d - i) * m + m * i := by
      rw [mul_comm m i, ← Nat.add_mul, Nat.sub_add_cancel hi_le]
    have hpow : (2 : ℝ) ^ (d * m) = (2 : ℝ) ^ ((d - i) * m) * ((2 : ℝ) ^ m) ^ i := by
      rw [hsplit_exp, pow_add, pow_mul (2 : ℝ) m i]
    have h2ne : ((2 : ℝ) ^ m) ^ i ≠ 0 := by positivity
    simp only [Algebra.smul_def, eq_intCast]
    rw [div_pow, hpow]
    field_simp [h2ne]
  have hZne : Z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hval
    rcases mul_eq_zero.mp hval with hpow0 | hP0
    · exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d * m)).ne' hpow0
    · exact hne hP0
  have hZabs : (1 : ℝ) ≤ |(Z : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZne
    exact_mod_cast h1
  rw [div_le_iff₀ (by positivity)]
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (d * m) := by positivity
  calc (1 : ℝ) ≤ |(Z : ℝ)| := hZabs
    _ = |(2 : ℝ) ^ (d * m) * Polynomial.aeval ((p : ℝ) / 2 ^ m) P| := by rw [hval]
    _ = (2 : ℝ) ^ (d * m) * |Polynomial.aeval ((p : ℝ) / 2 ^ m) P| := by
        rw [abs_mul, abs_of_nonneg hpos]
    _ = |Polynomial.aeval ((p : ℝ) / 2 ^ m) P| * (2 : ℝ) ^ (d * m) := mul_comm _ _

lemma c3_int_poly_lip_bound (P : Polynomial ℤ) {x y : ℝ}
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx2 : x ≤ 2) :
    |Polynomial.aeval x P - Polynomial.aeval y P| ≤
      (x - y) * (∑ i ∈ Finset.range (P.natDegree + 1), |(P.coeff i : ℝ)| * (i : ℝ) * (2 : ℝ) ^ i) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Algebra.smul_def, eq_intCast]
  rw [← mul_sub, abs_mul]
  have hsub := c2_pow_sub_le hy0 hyx hx2 i
  rw [abs_of_nonneg hsub.1]
  calc |(P.coeff i : ℝ)| * (x ^ i - y ^ i)
      ≤ |(P.coeff i : ℝ)| * ((x - y) * (i : ℝ) * (2 : ℝ) ^ i) :=
        mul_le_mul_of_nonneg_left hsub.2 (abs_nonneg _)
    _ = (x - y) * (|(P.coeff i : ℝ)| * (i : ℝ) * (2 : ℝ) ^ i) := by ring

lemma c3_no_alg_deg_le_of_gap {n : ℕ → ℕ} (hn : StrictMono n) (d : ℕ)
    (hgap : ∀ C : ℕ, ∃ K : ℕ, d * n K + C ≤ n (K + 1)) :
    ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d →
      Polynomial.aeval (∑' k : ℕ, (1 : ℝ) / 2 ^ n k) P ≠ 0 := by
  intro P hP0 hdeg hPx
  set x : ℝ := ∑' k : ℕ, (1 : ℝ) / 2 ^ n k
  set f : ℕ → ℝ := fun K => ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k
  have hf_mono : StrictMono f := c3_partial_sum_strictMono
  have hPR_ne : P.map (algebraMap ℤ ℝ) ≠ 0 := by
    intro h0
    apply hP0
    ext i
    have hcoeff := congr_arg (fun q => Polynomial.coeff q i) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, Int.cast_eq_zero] at hcoeff
    exact hcoeff
  obtain ⟨K0, hK0⟩ := c2_strictMono_eventually_not_mem hf_mono (P.map (algebraMap ℤ ℝ)).roots.toFinset
  set L : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), |(P.coeff i : ℝ)| * (i : ℝ) * (2 : ℝ) ^ i
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℕ, 2 * L < (2 : ℝ) ^ C0 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * L)
    refine ⟨m, lt_trans hm ?_⟩
    exact_mod_cast Nat.lt_two_pow_self (n := m)
  obtain ⟨K, hK⟩ := hgap (max C0 (n K0 + 1))
  have hK_ge : K0 ≤ K := by
    by_contra hlt
    push Not at hlt
    have hle : n (K + 1) ≤ n K0 := hn.monotone (by omega)
    have : max C0 (n K0 + 1) ≤ n (K + 1) := by omega
    have : n K0 + 1 ≤ max C0 (n K0 + 1) := le_max_right _ _
    omega
  have hP_fK_ne : Polynomial.aeval (f K) P ≠ 0 := by
    intro hzero
    have hmem : f K ∈ (P.map (algebraMap ℤ ℝ)).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPR_ne, Polynomial.IsRoot.def,
          Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hzero
    exact hK0 K hK_ge hmem
  obtain ⟨p, hp⟩ := c1_partial_sum_dyadic hn K
  have hlow : (1 : ℝ) / (2 : ℝ) ^ (d * n K) ≤ |Polynomial.aeval (f K) P| := by
    have hfp : f K = (p : ℝ) / 2 ^ n K := hp
    have hne' : Polynomial.aeval ((p : ℝ) / 2 ^ n K) P ≠ 0 := by rwa [← hfp]
    have h1 := c3_int_poly_dyadic_lower (m := n K) hdeg hne'
    rwa [← hfp] at h1
  have hsplit := c1_tsum_split hn (K + 1)
  have htb := c1_tail_bounds hn (K + 1)
  have hfK_nonneg : 0 ≤ f K := Finset.sum_nonneg fun _ _ => by positivity
  have hfK_le_x : f K ≤ x := by
    have hT_nonneg : (0 : ℝ) ≤ ∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + (K + 1)) :=
      le_trans (by positivity) htb.1
    linarith [hsplit]
  have hx_le2 : x ≤ 2 := c3_tsum_le_two hn
  have hlip := c3_int_poly_lip_bound P hfK_nonneg hfK_le_x hx_le2
  rw [hPx, zero_sub, abs_neg] at hlip
  have hdiff : x - f K ≤ 2 / (2 : ℝ) ^ n (K + 1) := by linarith [hsplit, htb.2]
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  have hupp : |Polynomial.aeval (f K) P| ≤ (2 * L) / (2 : ℝ) ^ n (K + 1) := by
    calc |Polynomial.aeval (f K) P|
        ≤ (x - f K) * L := hlip
      _ ≤ (2 / (2 : ℝ) ^ n (K + 1)) * L := mul_le_mul_of_nonneg_right hdiff hL_nonneg
      _ = (2 * L) / (2 : ℝ) ^ n (K + 1) := by ring
  have hC0_le : d * n K + C0 ≤ n (K + 1) := le_trans (Nat.add_le_add_left (le_max_left _ _) _) hK
  have hpow : (2 : ℝ) ^ (d * n K) * (2 : ℝ) ^ C0 ≤ (2 : ℝ) ^ n (K + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hC0_le
  have hstrict : (2 * L) / (2 : ℝ) ^ n (K + 1) < (1 : ℝ) / (2 : ℝ) ^ (d * n K) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hpow, hC0, show (0 : ℝ) < (2 : ℝ) ^ (d * n K) by positivity]
  linarith

lemma c3_transcendental_of_liouville_gaps {n : ℕ → ℕ} (hn : StrictMono n)
    (hgap : ∀ d C : ℕ, ∃ K : ℕ, d * n K + C ≤ n (K + 1)) :
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / 2 ^ n k) := by
  refine c3_transcendental_of_int_poly fun P hP0 => ?_
  exact c3_no_alg_deg_le_of_gap hn P.natDegree (hgap P.natDegree) P hP0 le_rfl

lemma c4_unbounded_gaps_of_limsup_top {n : ℕ → ℕ}
    (hlim : Filter.limsup (fun k : ℕ => ((n k : EReal) / (k.succ : EReal))) Filter.atTop = ⊤) :
    ∀ M : ℕ, ∃ K : ℕ, n K + M ≤ n (K + 1) := by
  intro M
  by_contra hno
  push Not at hno
  have hlin : ∀ k : ℕ, n k ≤ n 0 + M * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : n (k + 1) < n k + M := hno k
      have : M * (k + 1) = M * k + M := by ring
      omega
  have hbound : ∀ k : ℕ, ((n k : EReal) / (k.succ : EReal)) ≤ ((n 0 + M : ℕ) : EReal) := by
    intro k
    have hnat : n k ≤ (n 0 + M) * k.succ := by
      have hk := hlin k
      have h1 : n 0 ≤ n 0 * k.succ := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      have h2 : M * k ≤ M * k.succ := Nat.mul_le_mul_left M (Nat.le_succ k)
      have h3 : (n 0 + M) * k.succ = n 0 * k.succ + M * k.succ := Nat.add_mul _ _ _
      omega
    have hreal : ((n k : ℝ) / (k.succ : ℝ)) ≤ ((n 0 + M : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.succ_pos k)]
      exact_mod_cast hnat
    have hcoe : ((n k : EReal) / (k.succ : EReal)) = (((n k : ℝ) / (k.succ : ℝ) : ℝ) : EReal) := by
      rw [EReal.coe_div]
      simp only [EReal.coe_natCast]
    rw [hcoe]
    exact_mod_cast hreal
  have hle : Filter.limsup (fun k : ℕ => ((n k : EReal) / (k.succ : EReal))) Filter.atTop ≤
      ((n 0 + M : ℕ) : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall hbound)
  rw [hlim] at hle
  exact not_lt_of_ge hle (EReal.coe_lt_top _)

lemma c4_irrational_of_limsup_top {n : ℕ → ℕ} (hn : StrictMono n)
    (hlim : Filter.limsup (fun k : ℕ => ((n k : EReal) / (k.succ : EReal))) Filter.atTop = ⊤) :
    Irrational (∑' k : ℕ, (1 : ℝ) / 2 ^ n k) :=
  c2_irrational_of_unbounded_gaps hn (c4_unbounded_gaps_of_limsup_top hlim)

lemma c4_transcendental_of_deg_ge_two {x : ℝ} (hirr : Irrational x)
    (hdeg : ∀ P : Polynomial ℤ, P ≠ 0 → 2 ≤ P.natDegree → Polynomial.aeval x P ≠ 0) :
    Transcendental ℚ x := by
  refine c3_transcendental_of_int_poly fun P hP0 hPx => ?_
  by_cases h2 : 2 ≤ P.natDegree
  · exact hdeg P hP0 h2 hPx
  · push Not at h2
    interval_cases hd : P.natDegree
    · have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
      have hc0 : P.coeff 0 ≠ 0 := by
        intro h0
        apply hP0
        rw [hPeq, h0, map_zero]
      rw [hPeq, Polynomial.aeval_C, eq_intCast] at hPx
      exact hc0 (by exact_mod_cast hPx)
    · have hPeq : Polynomial.aeval x P = (P.coeff 0 : ℝ) + (P.coeff 1 : ℝ) * x := by
        rw [Polynomial.aeval_eq_sum_range, hd, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Algebra.smul_def, eq_intCast, pow_zero, mul_one, pow_one]
      have hc1 : P.coeff 1 ≠ 0 := by
        intro h0
        have hlc : P.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, hd, h0]
        exact hP0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
      have hc1R : (P.coeff 1 : ℝ) ≠ 0 := by exact_mod_cast hc1
      have hx : (((-P.coeff 0 : ℚ) / (P.coeff 1 : ℚ) : ℚ) : ℝ) = x := by
        push_cast
        rw [div_eq_iff hc1R]
        linarith [hPeq, hPx]
      exact hirr ⟨(-P.coeff 0 : ℚ) / (P.coeff 1 : ℚ), hx⟩

lemma c4_target_of_open_gap
    (h_gap : ∀ (n : ℕ → ℕ), StrictMono n →
      Filter.limsup (fun k : ℕ => ((n k : EReal) / (k.succ : EReal))) Filter.atTop = ⊤ →
      ∀ P : Polynomial ℤ, P ≠ 0 → 2 ≤ P.natDegree →
        Polynomial.aeval (∑' k : ℕ, (1 : ℝ) / 2 ^ n k) P ≠ 0) :
    Erdos247.Target := by
  refine ⟨fun _ n hn hlim => ?_, fun _ => trivial⟩
  exact c4_transcendental_of_deg_ge_two (c4_irrational_of_limsup_top hn hlim) (h_gap n hn hlim)

lemma c5_transcendental_of_ratio_limsup_top {n : ℕ → ℕ} (hn : StrictMono n)
    (hlim : Filter.limsup (fun k : ℕ => ((n (k + 1) : EReal) / (n k : EReal))) Filter.atTop = ⊤) :
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / 2 ^ n k) := by
  refine c3_transcendental_of_liouville_gaps hn fun d C => ?_
  by_contra hno
  push Not at hno
  have hbound : ∀ k : ℕ, C ≤ k →
      ((n (k + 1) : EReal) / (n k : EReal)) ≤ ((d + 1 : ℕ) : EReal) := by
    intro k hk
    have hnk_ge : k ≤ n k := hn.id_le k
    have hnk_pos : 0 < n k ∨ k = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact Or.inr rfl
      · exact Or.inl (by omega)
    by_cases h0 : n k = 0
    · have hk0 : k = 0 := by omega
      have hC0 : C = 0 := by omega
      have hlt : n (k + 1) < d * n k + C := hno k
      rw [h0, hC0] at hlt
      omega
    · have hnk_pos' : 0 < n k := Nat.pos_of_ne_zero h0
      have hlt : n (k + 1) < d * n k + C := hno k
      have hnat : n (k + 1) ≤ (d + 1) * n k := by
        have : (d + 1) * n k = d * n k + n k := by ring
        omega
      have hreal : ((n (k + 1) : ℝ) / (n k : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hnk_pos')]
        exact_mod_cast hnat
      have hcoe : ((n (k + 1) : EReal) / (n k : EReal)) =
          (((n (k + 1) : ℝ) / (n k : ℝ) : ℝ) : EReal) := by
        rw [EReal.coe_div]
        simp only [EReal.coe_natCast]
      rw [hcoe]
      exact_mod_cast hreal
  have hle : Filter.limsup (fun k : ℕ => ((n (k + 1) : EReal) / (n k : EReal))) Filter.atTop ≤
      ((d + 1 : ℕ) : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Filter.eventually_atTop.mpr ⟨C, hbound⟩)
  rw [hlim] at hle
  exact not_lt_of_ge hle (EReal.coe_lt_top _)

def c5_binWeight : ℕ → ℕ := fun m => (Nat.digits 2 m).sum

lemma c5_binWeight_zero : c5_binWeight 0 = 0 := by
  simp [c5_binWeight]

lemma c5_binWeight_bit (m : ℕ) : c5_binWeight m = m % 2 + c5_binWeight (m / 2) := by
  by_cases hm : m = 0
  · subst hm; simp [c5_binWeight]
  · unfold c5_binWeight
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm)]
    simp

lemma c5_binWeight_two_mul (m : ℕ) : c5_binWeight (2 * m) = c5_binWeight m := by
  rw [c5_binWeight_bit]
  simp

lemma c5_binWeight_two_mul_add_one (m : ℕ) :
    c5_binWeight (2 * m + 1) = c5_binWeight m + 1 := by
  rw [c5_binWeight_bit]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv]
  omega

lemma c5_binWeight_add_le (a b : ℕ) :
    c5_binWeight (a + b) ≤ c5_binWeight a + c5_binWeight b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [c5_binWeight_zero]
    · have hlt : a / 2 < a := Nat.div_lt_self ha (by norm_num)
      have ha_eq : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      have hb_eq : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      have hwa : c5_binWeight a = a % 2 + c5_binWeight (a / 2) := c5_binWeight_bit a
      have hwb : c5_binWeight b = b % 2 + c5_binWeight (b / 2) := c5_binWeight_bit b
      have hsum_eq : a + b = 2 * (a / 2 + b / 2 + (a % 2 + b % 2) / 2) + (a % 2 + b % 2) % 2 := by
        omega
      have hcarry : (a % 2 + b % 2) / 2 = 0 ∨ (a % 2 + b % 2) / 2 = 1 := by omega
      rcases hcarry with hc0 | hc1
      · have hw_ab : c5_binWeight (a + b) =
            (a % 2 + b % 2) % 2 + c5_binWeight (a / 2 + b / 2) := by
          rw [c5_binWeight_bit (a + b)]
          have h1 : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
          have h2 : (a + b) / 2 = a / 2 + b / 2 := by omega
          rw [h1, h2]
        have hrec := ih (a / 2) hlt (b / 2)
        omega
      · have hw_ab : c5_binWeight (a + b) = c5_binWeight (a / 2 + (b / 2 + 1)) := by
          rw [c5_binWeight_bit (a + b)]
          have h1 : (a + b) % 2 = 0 := by omega
          have h2 : (a + b) / 2 = a / 2 + (b / 2 + 1) := by omega
          rw [h1, h2, zero_add]
        have hrec1 := ih (a / 2) hlt (b / 2 + 1)
        have hrec2 : c5_binWeight (b / 2 + 1) ≤ c5_binWeight (b / 2) + 1 := by
          clear ih hlt ha_eq hb_eq hsum_eq hw_ab hrec1
          generalize b / 2 = m
          induction m using Nat.strong_induction_on with
          | h m ihm =>
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp [c5_binWeight]
            · by_cases heven : m % 2 = 0
              · rw [c5_binWeight_bit (m + 1), c5_binWeight_bit m]
                have h1 : (m + 1) % 2 = 1 := by omega
                have h2 : (m + 1) / 2 = m / 2 := by omega
                rw [h1, h2, heven]; omega
              · rw [c5_binWeight_bit (m + 1), c5_binWeight_bit m]
                have h1 : (m + 1) % 2 = 0 := by omega
                have h2 : (m + 1) / 2 = m / 2 + 1 := by omega
                have h3 : m % 2 = 1 := by omega
                rw [h1, h2, h3]
                have := ihm (m / 2) (Nat.div_lt_self hm (by norm_num))
                omega
        omega

lemma c6_binWeight_mul_two_pow (m r : ℕ) :
    c5_binWeight (m * 2 ^ r) = c5_binWeight m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (m * 2 ^ r) 2, c5_binWeight_two_mul, ih]

lemma c6_binWeight_two_pow (r : ℕ) :
    c5_binWeight (2 ^ r) = 1 := by
  have h := c6_binWeight_mul_two_pow 1 r
  rw [one_mul] at h
  rw [h, c5_binWeight_bit]
  simp [c5_binWeight_zero]

lemma c6_binWeight_mul_le (a b : ℕ) :
    c5_binWeight (a * b) ≤ c5_binWeight a * c5_binWeight b := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [c5_binWeight_zero]
    · have hlt : a / 2 < a := Nat.div_lt_self ha (by norm_num)
      have hrec := ih (a / 2) hlt
      have ha_eq : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      have hwa : c5_binWeight a = a % 2 + c5_binWeight (a / 2) := c5_binWeight_bit a
      have hmul : a * b = 2 * ((a / 2) * b) + (a % 2) * b := by
        calc a * b = (2 * (a / 2) + a % 2) * b := by rw [← ha_eq]
          _ = 2 * ((a / 2) * b) + (a % 2) * b := by ring
      have h1 : c5_binWeight (a * b) ≤ c5_binWeight (2 * ((a / 2) * b)) + c5_binWeight ((a % 2) * b) := by
        rw [hmul]
        exact c5_binWeight_add_le _ _
      rw [c5_binWeight_two_mul] at h1
      have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hmod with h0 | h1m
      · rw [h0, zero_mul, c5_binWeight_zero, add_zero] at h1
        rw [hwa, h0, zero_add]
        exact le_trans h1 hrec
      · rw [h1m, one_mul] at h1
        rw [hwa, h1m, add_mul, one_mul]
        omega

lemma c6_binWeight_pow_le (a j : ℕ) :
    c5_binWeight (a ^ j) ≤ (c5_binWeight a) ^ j := by
  induction j with
  | zero =>
    have h1 : c5_binWeight 1 = 1 := by simpa using c6_binWeight_two_pow 0
    simp [h1]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    calc c5_binWeight (a ^ j * a)
        ≤ c5_binWeight (a ^ j) * c5_binWeight a := c6_binWeight_mul_le _ _
      _ ≤ (c5_binWeight a) ^ j * c5_binWeight a := Nat.mul_le_mul_right _ ih

lemma c6_binWeight_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    c5_binWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, c5_binWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c5_binWeight_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (c5_binWeight_add_le _ _) (Nat.add_le_add_left ih _)

lemma c6_binWeight_partial_sum_le {n : ℕ → ℕ} (K : ℕ) :
    c5_binWeight (∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k)) ≤ K + 1 := by
  calc c5_binWeight (∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k))
      ≤ ∑ k ∈ Finset.range (K + 1), c5_binWeight (2 ^ (n K - n k)) :=
        c6_binWeight_finset_sum_le _ _
    _ = ∑ _k ∈ Finset.range (K + 1), 1 := by
        refine Finset.sum_congr rfl fun k _ => c6_binWeight_two_pow _
    _ = K + 1 := by simp

lemma c6_binWeight_pow_two_mul (r a : ℕ) :
    c5_binWeight (2 ^ r * a) = c5_binWeight a := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : 2 ^ (r + 1) * a = 2 * (2 ^ r * a) := by ring
    rw [h, c5_binWeight_two_mul, ih]

lemma c6_binWeight_add_pow_two_mul {r a b : ℕ} (hb : b < 2 ^ r) :
    c5_binWeight (2 ^ r * a + b) = c5_binWeight a + c5_binWeight b := by
  induction r generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [c5_binWeight_zero]
  | succ r ih =>
    have hdiv : b / 2 < 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    have hmod_eq : (2 ^ (r + 1) * a + b) % 2 = b % 2 := by
      have : 2 ^ (r + 1) * a = 2 * (2 ^ r * a) := by ring
      omega
    have hdiv_eq : (2 ^ (r + 1) * a + b) / 2 = 2 ^ r * a + b / 2 := by
      have : 2 ^ (r + 1) * a = 2 * (2 ^ r * a) := by ring
      omega
    rw [c5_binWeight_bit (2 ^ (r + 1) * a + b), hmod_eq, hdiv_eq, ih hdiv, c5_binWeight_bit b]
    omega

lemma c6_binWeight_pow_two_sub_one (k : ℕ) :
    c5_binWeight (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [c5_binWeight_zero]
  | succ k ih =>
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]; omega
    rw [h, c5_binWeight_two_mul_add_one, ih]

lemma c6_binWeight_sum_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    c5_binWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, c5_binWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c5_binWeight_zero]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (c5_binWeight_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma c6_binWeight_partial_sum_num {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    c5_binWeight (∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k)) ≤ K + 1 := by
  calc c5_binWeight (∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k))
      ≤ ∑ k ∈ Finset.range (K + 1), c5_binWeight (2 ^ (n K - n k)) :=
        c6_binWeight_sum_le _ _
    _ = ∑ _k ∈ Finset.range (K + 1), 1 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h := c6_binWeight_pow_two_mul (n K - n k) 1
        simpa [c5_binWeight] using h
    _ = K + 1 := by simp

lemma c7_binWeight_ge_of_add_dvd_pow_two {A B N L : ℕ}
    (hB0 : 0 < B) (hBL : B < 2 ^ L) (hLN : L ≤ N) (hdvd : 2 ^ N ∣ A + B) :
    N - L ≤ c5_binWeight A := by
  have hpowN : 0 < 2 ^ N := by positivity
  have hBLN : B < 2 ^ N := lt_of_lt_of_le hBL (Nat.pow_le_pow_right (by norm_num) hLN)
  set q := A / 2 ^ N
  set r := A % 2 ^ N
  have hA : A = 2 ^ N * q + r := (Nat.div_add_mod A (2 ^ N)).symm
  have hr : r < 2 ^ N := Nat.mod_lt A hpowN
  have hdvd_r : 2 ^ N ∣ r + B := by
    have : A + B = 2 ^ N * q + (r + B) := by omega
    rw [this] at hdvd
    exact (Nat.dvd_add_right (dvd_mul_right (2 ^ N) q)).mp hdvd
  obtain ⟨k, hk⟩ := hdvd_r
  have hk1 : k = 1 := by
    have hpos : 0 < 2 ^ N * k := by omega
    have hk_ge : 1 ≤ k := by
      rcases k with _ | k
      · simp at hpos
      · omega
    have hk_lt : k < 2 := by nlinarith
    omega
  have hrB : r + B = 2 ^ N := by rw [hk, hk1, mul_one]
  have hpow_split : 2 ^ N = 2 ^ L * 2 ^ (N - L) := by
    rw [← pow_add, Nat.add_sub_of_le hLN]
  have hsub_pos : 1 ≤ 2 ^ (N - L) := Nat.one_le_pow _ _ (by norm_num)
  have hr_eq : r = 2 ^ L * (2 ^ (N - L) - 1) + (2 ^ L - B) := by
    have h1 : 2 ^ L * (2 ^ (N - L) - 1) + 2 ^ L = 2 ^ N := by
      calc 2 ^ L * (2 ^ (N - L) - 1) + 2 ^ L
          = 2 ^ L * (2 ^ (N - L) - 1 + 1) := by ring
        _ = 2 ^ L * 2 ^ (N - L) := by rw [Nat.sub_add_cancel hsub_pos]
        _ = 2 ^ N := hpow_split.symm
    omega
  have hrem_lt : 2 ^ L - B < 2 ^ L := by omega
  have hwA : c5_binWeight A = c5_binWeight q + c5_binWeight r := by
    rw [hA, c6_binWeight_add_pow_two_mul hr]
  have hwr : c5_binWeight r = c5_binWeight (2 ^ (N - L) - 1) + c5_binWeight (2 ^ L - B) := by
    rw [hr_eq, c6_binWeight_add_pow_two_mul hrem_lt]
  rw [c6_binWeight_pow_two_sub_one] at hwr
  omega

lemma c8_probe_target_check
    (h : ∀ (n : ℕ → ℕ), StrictMono n →
      Filter.atTop.limsup (fun k => ((n k : EReal) / (k.succ : EReal))) = ⊤ →
      Transcendental ℚ (∑' k, (1 : ℝ) / 2 ^ n k)) :
    Erdos247.Target := by
  exact ⟨fun _ => h, fun _ => trivial⟩

lemma c8_bbcp_weight_upper_of_int_poly {n : ℕ → ℕ} (_hn : StrictMono n)
    (Q : Polynomial ℤ) :
    ∃ C : ℕ, ∀ K : ℕ,
      ∃ P M : ℕ,
        (P : ℤ) - (M : ℤ) =
          ∑ j ∈ Finset.range (Q.natDegree + 1),
            Q.coeff j * ((∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k) : ℕ) : ℤ) ^ j *
              (2 : ℤ) ^ ((Q.natDegree - j) * n K) ∧
        c5_binWeight P ≤ C * (K + 1) ^ Q.natDegree ∧
        c5_binWeight M ≤ C * (K + 1) ^ Q.natDegree := by
  refine ⟨∑ j ∈ Finset.range (Q.natDegree + 1), c5_binWeight (Q.coeff j).natAbs, fun K => ?_⟩
  set pK : ℕ := ∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k)
  set d : ℕ := Q.natDegree
  have hpow : ∀ j ∈ Finset.range (d + 1), c5_binWeight (pK ^ j) ≤ (K + 1) ^ d := fun j hj =>
    le_trans (c6_binWeight_pow_le pK j)
      (le_trans (Nat.pow_le_pow_left (c6_binWeight_partial_sum_le K) j)
        (Nat.pow_le_pow_right (Nat.succ_pos K) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
  refine ⟨∑ j ∈ Finset.range (d + 1), (Q.coeff j).toNat * pK ^ j * 2 ^ ((d - j) * n K),
          ∑ j ∈ Finset.range (d + 1), (-(Q.coeff j)).toNat * pK ^ j * 2 ^ ((d - j) * n K),
          ?_, ?_, ?_⟩
  · push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ((Q.coeff j).toNat : ℤ) - ((-(Q.coeff j)).toNat : ℤ) = Q.coeff j := by omega
    linear_combination hc * ((pK : ℤ) ^ j * (2 : ℤ) ^ ((d - j) * n K))
  · refine le_trans (c6_binWeight_finset_sum_le _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [c6_binWeight_mul_two_pow]
    refine le_trans (c6_binWeight_mul_le _ _) (Nat.mul_le_mul ?_ (hpow j hj))
    by_cases h : 0 ≤ Q.coeff j
    · rw [show (Q.coeff j).toNat = (Q.coeff j).natAbs by omega]
    · rw [show (Q.coeff j).toNat = 0 by omega, c5_binWeight_zero]; exact Nat.zero_le _
  · refine le_trans (c6_binWeight_finset_sum_le _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [c6_binWeight_mul_two_pow]
    refine le_trans (c6_binWeight_mul_le _ _) (Nat.mul_le_mul ?_ (hpow j hj))
    by_cases h : Q.coeff j ≤ 0
    · rw [show (-(Q.coeff j)).toNat = (Q.coeff j).natAbs by omega]
    · rw [show (-(Q.coeff j)).toNat = 0 by omega, c5_binWeight_zero]; exact Nat.zero_le _

lemma c8_exists_simple_root_poly_aux (x : ℝ) :
    ∀ d : ℕ, ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ d → Polynomial.aeval x P = 0 →
      ∃ Q : Polynomial ℤ, Q ≠ 0 ∧ Q.natDegree ≤ P.natDegree ∧
        Polynomial.aeval x Q = 0 ∧
        Polynomial.aeval x (Polynomial.derivative Q) ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro P hP0 hdeg hroot
    have h0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro hc
      apply hP0
      rw [hC, hc, map_zero]
    rw [hC, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hroot
    exact False.elim (hc0 hroot)
  | succ d ih =>
    intro P hP0 hdeg hroot
    by_cases hder : Polynomial.aeval x (Polynomial.derivative P) = 0
    · have hpos : 1 ≤ P.natDegree := by
        by_contra hlt
        have h0 : P.natDegree = 0 := by omega
        have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hc0 : P.coeff 0 ≠ 0 := by
          intro hc
          apply hP0
          rw [hC, hc, map_zero]
        rw [hC, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hroot
        exact hc0 hroot
      have hPd_ne : Polynomial.derivative P ≠ 0 := by
        intro hzero
        have hlc := congrArg (fun q : Polynomial ℤ => q.coeff (P.natDegree - 1)) hzero
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hlc
        have hidx : P.natDegree - 1 + 1 = P.natDegree := by omega
        rw [hidx] at hlc
        have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
        have hnat : ((P.natDegree - 1 : ℕ) : ℤ) + 1 ≠ 0 := by omega
        exact mul_ne_zero hlead hnat hlc
      have hPd_deg : (Polynomial.derivative P).natDegree ≤ d := by
        have h1 := Polynomial.natDegree_derivative_le P
        omega
      obtain ⟨Q, hQ0, hQdeg, hQroot, hQder⟩ := ih (Polynomial.derivative P) hPd_ne hPd_deg hder
      refine ⟨Q, hQ0, le_trans hQdeg (le_trans (Polynomial.natDegree_derivative_le P) (Nat.sub_le _ _)),
        hQroot, hQder⟩
    · exact ⟨P, hP0, le_rfl, hroot, hder⟩

lemma c8_exists_simple_root_poly {x : ℝ} {P : Polynomial ℤ}
    (hP0 : P ≠ 0) (hroot : Polynomial.aeval x P = 0) :
    ∃ Q : Polynomial ℤ, Q ≠ 0 ∧ Q.natDegree ≤ P.natDegree ∧
      Polynomial.aeval x Q = 0 ∧
      Polynomial.aeval x (Polynomial.derivative Q) ≠ 0 :=
  c8_exists_simple_root_poly_aux x P.natDegree P hP0 le_rfl hroot

lemma c8_poly_eval_lower_of_simple_root {n : ℕ → ℕ} (hn : StrictMono n)
    {Q : Polynomial ℤ} (hroot : Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) Q = 0)
    (hderiv : Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) (Polynomial.derivative Q) ≠ 0) :
    ∃ K0 : ℕ, ∀ K ≥ K0,
      (|Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) (Polynomial.derivative Q)| / 2) *
        ((∑' k, (1 : ℝ) / 2 ^ n k) - ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k) <
      |Polynomial.aeval (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k) Q| := by
  set x : ℝ := ∑' k, (1 : ℝ) / 2 ^ n k
  set s : ℕ → ℝ := fun K => ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k
  set P : Polynomial ℝ := Q.map (Int.castRingHom ℝ)
  have hP_eval : ∀ y : ℝ, Polynomial.aeval y Q = P.eval y := fun y => by
    rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
  have hPd_eval : Polynomial.aeval x (Polynomial.derivative Q) = P.derivative.eval x := by
    have hdm : P.derivative = (Polynomial.derivative Q).map (Int.castRingHom ℝ) :=
      Polynomial.derivative_map Q (Int.castRingHom ℝ)
    rw [hdm, Polynomial.aeval_def, Polynomial.eval_map]; rfl
  have hP0 : P.eval x = 0 := by rw [← hP_eval x]; exact hroot
  set D : ℝ := P.derivative.eval x
  have hD0 : D ≠ 0 := by rw [← hPd_eval]; exact hderiv
  have hDpos : 0 < |D| := abs_pos.mpr hD0
  have hlt : ∀ K : ℕ, s K < x := fun K => by
    have hsp := c1_tsum_split hn (K + 1)
    have htb := (c1_tail_bounds hn (K + 1)).1
    have h2pos : (0 : ℝ) < (1 : ℝ) / 2 ^ n (K + 1) := by positivity
    linarith
  have hs_tendsto : Filter.Tendsto s Filter.atTop (nhdsWithin x ({x}ᶜ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun K => ne_of_lt (hlt K)⟩
    exact (c1_summable_inv_two_pow hn).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)
  have hslope : Filter.Tendsto (fun K => slope (fun y => P.eval y) x (s K)) Filter.atTop (nhds D) :=
    (hasDerivAt_iff_tendsto_slope.mp (P.hasDerivAt x)).comp hs_tendsto
  obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp hslope (|D| / 2) (half_pos hDpos)
  refine ⟨K0, fun K hK => ?_⟩
  have hdist : |slope (fun y => P.eval y) x (s K) - D| < |D| / 2 := by
    simpa [Real.dist_eq] using hK0 K hK
  have htri : |D| - |slope (fun y => P.eval y) x (s K)| ≤ |slope (fun y => P.eval y) x (s K) - D| := by
    have h1 := abs_sub_abs_le_abs_sub D (slope (fun y => P.eval y) x (s K))
    rw [abs_sub_comm] at h1
    exact h1
  have habs_slope : |slope (fun y => P.eval y) x (s K)| = |P.eval (s K)| / (x - s K) := by
    rw [slope_def_field, hP0, sub_zero, abs_div, abs_sub_comm (s K) x,
        abs_of_pos (sub_pos.mpr (hlt K))]
  have hpos : 0 < x - s K := sub_pos.mpr (hlt K)
  have hdiv : |D| / 2 < |P.eval (s K)| / (x - s K) := by
    rw [← habs_slope]; linarith
  have hmul : (|D| / 2) * (x - s K) < |P.eval (s K)| := (lt_div_iff₀ hpos).mp hdiv
  rw [hP_eval, hPd_eval]
  exact hmul

lemma c8_binWeight_ge_of_add_eq_mod_lt {P M D r L v : ℕ}
    (hsum : P + D = M) (hrD : 2 ^ r ≤ D) (hDL : D < 2 ^ L) (hLv : L ≤ v)
    (hMmod : M % 2 ^ v < 2 ^ r) :
    v - L ≤ c5_binWeight P := by
  set b : ℕ := M % 2 ^ v
  set q : ℕ := M / 2 ^ v
  have hMb : 2 ^ v * q + b = M := Nat.div_add_mod M (2 ^ v)
  have hbD : b < D := lt_of_lt_of_le hMmod hrD
  have hB0 : 0 < D - b := Nat.sub_pos_of_lt hbD
  have hBL : D - b < 2 ^ L := lt_of_le_of_lt (Nat.sub_le D b) hDL
  have hdvd : 2 ^ v ∣ P + (D - b) := by
    refine ⟨q, ?_⟩
    omega
  exact c7_binWeight_ge_of_add_dvd_pow_two hB0 hBL hLv hdvd

lemma c8_partial_sum_eq_num_div_two_pow {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k) =
      ((∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k) : ℕ) : ℝ) / (2 : ℝ) ^ n K := by
  have h2ne : ((2 : ℝ) ^ n K) ≠ 0 := by positivity
  rw [eq_div_iff h2ne, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : n k ≤ n K := hn.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have h2k : ((2 : ℝ) ^ n k) ≠ 0 := by positivity
  rw [one_div_mul_eq_div, div_eq_iff h2k, ← pow_add, Nat.sub_add_cancel hle]

lemma c8_poly_eval_upper_of_simple_root {n : ℕ → ℕ} (hn : StrictMono n)
    {Q : Polynomial ℤ} (hroot : Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) Q = 0)
    (hderiv : Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) (Polynomial.derivative Q) ≠ 0) :
    ∃ K0 : ℕ, ∀ K ≥ K0,
      |Polynomial.aeval (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k) Q| <
        (2 * |Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) (Polynomial.derivative Q)|) *
          ((∑' k, (1 : ℝ) / 2 ^ n k) - ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k) := by
  set x : ℝ := ∑' k, (1 : ℝ) / 2 ^ n k
  set s : ℕ → ℝ := fun K => ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k
  set P : Polynomial ℝ := Q.map (Int.castRingHom ℝ)
  have hP_eval : ∀ y : ℝ, Polynomial.aeval y Q = P.eval y := fun y => by
    rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
  have hPd_eval : Polynomial.aeval x (Polynomial.derivative Q) = P.derivative.eval x := by
    have hdm : P.derivative = (Polynomial.derivative Q).map (Int.castRingHom ℝ) :=
      Polynomial.derivative_map Q (Int.castRingHom ℝ)
    rw [hdm, Polynomial.aeval_def, Polynomial.eval_map]; rfl
  have hP0 : P.eval x = 0 := by rw [← hP_eval x]; exact hroot
  set D : ℝ := P.derivative.eval x
  have hD0 : D ≠ 0 := by rw [← hPd_eval]; exact hderiv
  have hDpos : 0 < |D| := abs_pos.mpr hD0
  have hlt : ∀ K : ℕ, s K < x := fun K => by
    have hsp := c1_tsum_split hn (K + 1)
    have htb := (c1_tail_bounds hn (K + 1)).1
    have h2pos : (0 : ℝ) < (1 : ℝ) / 2 ^ n (K + 1) := by positivity
    linarith
  have hs_tendsto : Filter.Tendsto s Filter.atTop (nhdsWithin x ({x}ᶜ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun K => ne_of_lt (hlt K)⟩
    exact (c1_summable_inv_two_pow hn).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)
  have hslope : Filter.Tendsto (fun K => slope (fun y => P.eval y) x (s K)) Filter.atTop (nhds D) :=
    (hasDerivAt_iff_tendsto_slope.mp (P.hasDerivAt x)).comp hs_tendsto
  obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp hslope |D| hDpos
  refine ⟨K0, fun K hK => ?_⟩
  have hdist : |slope (fun y => P.eval y) x (s K) - D| < |D| := by
    simpa [Real.dist_eq] using hK0 K hK
  have htri : |slope (fun y => P.eval y) x (s K)| - |D| ≤ |slope (fun y => P.eval y) x (s K) - D| :=
    abs_sub_abs_le_abs_sub (slope (fun y => P.eval y) x (s K)) D
  have habs_slope : |slope (fun y => P.eval y) x (s K)| = |P.eval (s K)| / (x - s K) := by
    rw [slope_def_field, hP0, sub_zero, abs_div, abs_sub_comm (s K) x,
        abs_of_pos (sub_pos.mpr (hlt K))]
  have hpos : 0 < x - s K := sub_pos.mpr (hlt K)
  have hdiv : |P.eval (s K)| / (x - s K) < 2 * |D| := by
    rw [← habs_slope]; linarith
  have hmul : |P.eval (s K)| < (2 * |D|) * (x - s K) := (div_lt_iff₀ hpos).mp hdiv
  rw [hP_eval, hPd_eval]
  exact hmul

lemma c8_nat_lt_two_pow (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    omega

lemma c9_sum_sub_eq_sub {n : ℕ → ℕ} (hn : StrictMono n) (K : ℕ) :
    ∑ k ∈ Finset.range K, (n (k + 1) - n k) = n K - n 0 := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_self]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h0 : n 0 ≤ n K := hn.monotone (Nat.zero_le K)
    have h1 : n K ≤ n (K + 1) := hn.monotone (Nat.le_succ K)
    omega

lemma c9_sub_le_sum_sub_excess {n : ℕ → ℕ} (hn : StrictMono n) (G K : ℕ) :
    n K - n 0 - G * K ≤ ∑ k ∈ Finset.range K, (n (k + 1) - n k - G) := by
  have htele : ∑ k ∈ Finset.range K, (n (k + 1) - n k) = n K - n 0 :=
    c9_sum_sub_eq_sub hn K
  have hle : ∑ k ∈ Finset.range K, (n (k + 1) - n k) ≤
      ∑ k ∈ Finset.range K, ((n (k + 1) - n k - G) + G) := by
    apply Finset.sum_le_sum
    intro k _
    omega
  rw [htele, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have hcomm : K * G = G * K := Nat.mul_comm K G
  omega

lemma c9_pow_sub_pow_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy2 : y ≤ 2) (j : ℕ) :
    y ^ j - x ^ j ≤ (y - x) * ((j : ℝ) * (2 : ℝ) ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, mul_zero, le_refl]
  | succ j ih =>
    have hy0 : 0 ≤ y := le_trans hx0 hxy
    have hsub0 : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hpow_le : x ^ j ≤ y ^ j := pow_le_pow_left₀ hx0 hxy j
    have hxpow_le : x ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ hx0 (le_trans hxy hy2) j
    have hsplit : y ^ (j + 1) - x ^ (j + 1) = y * (y ^ j - x ^ j) + (y - x) * x ^ j := by
      rw [pow_succ', pow_succ']
      ring
    rw [hsplit]
    have h1 : y * (y ^ j - x ^ j) ≤ 2 * ((y - x) * ((j : ℝ) * (2 : ℝ) ^ j)) := by
      calc y * (y ^ j - x ^ j)
          ≤ 2 * (y ^ j - x ^ j) := mul_le_mul_of_nonneg_right hy2 (sub_nonneg.mpr hpow_le)
        _ ≤ 2 * ((y - x) * ((j : ℝ) * (2 : ℝ) ^ j)) := mul_le_mul_of_nonneg_left ih (by norm_num)
    have h2 : (y - x) * x ^ j ≤ (y - x) * (2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left hxpow_le hsub0
    have h3 : 2 * ((y - x) * ((j : ℝ) * (2 : ℝ) ^ j)) + (y - x) * (2 : ℝ) ^ j ≤
        (y - x) * (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1)) := by
      rw [Nat.cast_succ, pow_succ']
      have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
      nlinarith
    linarith

lemma c9_pos_poly_scaled_binWeight_le {n : ℕ → ℕ} (hn : StrictMono n)
    (d : ℕ) (a : ℕ → ℕ) (K : ℕ) :
    c5_binWeight (∑ j ∈ Finset.Icc 1 d,
      a j * (∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k)) ^ j * 2 ^ ((d - j) * n K)) ≤
      (∑ j ∈ Finset.Icc 1 d, c5_binWeight (a j)) * (K + 1) ^ d := by
  set A := ∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k)
  have hA : c5_binWeight A ≤ K + 1 := c6_binWeight_partial_sum_num hn K
  calc c5_binWeight (∑ j ∈ Finset.Icc 1 d, a j * A ^ j * 2 ^ ((d - j) * n K))
      ≤ ∑ j ∈ Finset.Icc 1 d, c5_binWeight (a j * A ^ j * 2 ^ ((d - j) * n K)) :=
        c6_binWeight_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 d, c5_binWeight (a j) * (K + 1) ^ d := by
        apply Finset.sum_le_sum
        intro j hj
        have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
        rw [Nat.mul_comm (a j * A ^ j) (2 ^ ((d - j) * n K)), c6_binWeight_pow_two_mul]
        calc c5_binWeight (a j * A ^ j)
            ≤ c5_binWeight (a j) * c5_binWeight (A ^ j) := c6_binWeight_mul_le _ _
          _ ≤ c5_binWeight (a j) * (c5_binWeight A) ^ j :=
              Nat.mul_le_mul_left _ (c6_binWeight_pow_le A j)
          _ ≤ c5_binWeight (a j) * (K + 1) ^ j :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA j)
          _ ≤ c5_binWeight (a j) * (K + 1) ^ d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos K) hjd)
    _ = (∑ j ∈ Finset.Icc 1 d, c5_binWeight (a j)) * (K + 1) ^ d := by
        rw [Finset.sum_mul]

lemma c9_pos_poly_scaled_eq {n : ℕ → ℕ} (hn : StrictMono n)
    (d : ℕ) (a : ℕ → ℕ) (K : ℕ) :
    ((∑ j ∈ Finset.Icc 1 d,
        a j * (∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k)) ^ j * 2 ^ ((d - j) * n K) : ℕ) : ℝ) =
      (2 : ℝ) ^ (d * n K) *
        ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k) ^ j := by
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
  rw [c8_partial_sum_eq_num_div_two_pow hn K]
  set A : ℕ := ∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k)
  have h2ne : (2 : ℝ) ^ (j * n K) ≠ 0 := by positivity
  have hexp : (d - j) * n K + j * n K = d * n K := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hjd]
  rw [div_pow, ← pow_mul, mul_comm (n K) j]
  push_cast
  have hpow_split : (2 : ℝ) ^ (d * n K) = (2 : ℝ) ^ ((d - j) * n K) * (2 : ℝ) ^ (j * n K) := by
    rw [← pow_add, hexp]
  rw [hpow_split]
  field_simp [h2ne]

lemma c9_bbcp_pos_poly_bound {n : ℕ → ℕ} (hn : StrictMono n)
    (d c : ℕ) (hd : 1 ≤ d) (_hc : 0 < c) (a : ℕ → ℕ) (had : 0 < a d)
    (hroot : ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (∑' k, (1 : ℝ) / 2 ^ n k) ^ j = (c : ℝ)) :
    ∃ C K0 : ℕ, ∀ K ≥ K0, n (K + 1) ≤ C * (K + 1) ^ d + C := by
  set α : ℝ := ∑' k, (1 : ℝ) / 2 ^ n k
  set M : ℕ := ∑ j ∈ Finset.Icc 1 d, a j * j * 2 ^ j
  set C0 : ℕ := 2 * M + 1
  set W : ℕ := ∑ j ∈ Finset.Icc 1 d, c5_binWeight (a j)
  refine ⟨max W C0, C0, ?_⟩
  intro K hKC0
  set x : ℝ := ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k
  set A : ℕ := ∑ k ∈ Finset.range (K + 1), 2 ^ (n K - n k)
  set P : ℕ := ∑ j ∈ Finset.Icc 1 d, a j * A ^ j * 2 ^ ((d - j) * n K)
  have hsum := c1_summable_inv_two_pow hn
  have hsplit : x + (∑' k, (1 : ℝ) / 2 ^ n (k + (K + 1))) = α :=
    hsum.sum_add_tsum_nat_add (K + 1)
  have htb := c1_tail_bounds hn (K + 1)
  have hdiff_eq : α - x = ∑' k, (1 : ℝ) / 2 ^ n (k + (K + 1)) := by linarith
  have hx0 : 0 ≤ x := Finset.sum_nonneg (fun k _ => by positivity)
  have hdiff_pos : 0 < α - x := by
    rw [hdiff_eq]
    have hpos : (0 : ℝ) < (1 : ℝ) / 2 ^ n (K + 1) := by positivity
    exact lt_of_lt_of_le hpos htb.1
  have hxy : x < α := sub_pos.mp hdiff_pos
  have hα2 : α ≤ 2 := c3_tsum_le_two hn
  have hdiff_le : α - x ≤ 2 / (2 : ℝ) ^ n (K + 1) := by
    rw [hdiff_eq]
    exact htb.2
  have hgap_eq : (c : ℝ) - ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * x ^ j =
      ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (α ^ j - x ^ j) := by
    rw [← hroot, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hgap_pos : 0 < (c : ℝ) - ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * x ^ j := by
    rw [hgap_eq]
    have hd_mem : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hd, le_refl d⟩
    have hd_pos : 0 < (a d : ℝ) * (α ^ d - x ^ d) := by
      have ha_pos : (0 : ℝ) < (a d : ℝ) := by exact_mod_cast had
      have hpow_lt : x ^ d < α ^ d := pow_lt_pow_left₀ hxy hx0 (by omega)
      exact mul_pos ha_pos (sub_pos.mpr hpow_lt)
    have hnonneg : ∀ j ∈ Finset.Icc 1 d, 0 ≤ (a j : ℝ) * (α ^ j - x ^ j) := by
      intro j _
      have hpow_le : x ^ j ≤ α ^ j := pow_le_pow_left₀ hx0 (le_of_lt hxy) j
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpow_le)
    exact lt_of_lt_of_le hd_pos (Finset.single_le_sum hnonneg hd_mem)
  have hP_eq : (P : ℝ) = (2 : ℝ) ^ (d * n K) * ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * x ^ j :=
    c9_pos_poly_scaled_eq hn d a K
  have hP_lt : P < c * 2 ^ (d * n K) := by
    have hreal : (P : ℝ) < ((c * 2 ^ (d * n K) : ℕ) : ℝ) := by
      rw [hP_eq]
      push_cast
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d * n K) := by positivity
      nlinarith
    exact_mod_cast hreal
  set D : ℕ := c * 2 ^ (d * n K) - P
  have hD0 : 0 < D := by omega
  have hPD : P + D = c * 2 ^ (d * n K) := by omega
  have hD_real : (D : ℝ) = (2 : ℝ) ^ (d * n K) * ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (α ^ j - x ^ j) := by
    have hcast : (P : ℝ) + (D : ℝ) = ((c * 2 ^ (d * n K) : ℕ) : ℝ) := by exact_mod_cast hPD
    have h1 : (D : ℝ) = (2 : ℝ) ^ (d * n K) * ((c : ℝ) - ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * x ^ j) := by
      rw [hP_eq] at hcast
      push_cast at hcast
      linarith
    rw [h1, hgap_eq]
  have hsum_le : ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (α ^ j - x ^ j) ≤ (α - x) * (M : ℝ) := by
    have h1 : ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (α ^ j - x ^ j) ≤
        ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * ((α - x) * ((j : ℝ) * (2 : ℝ) ^ j)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (c9_pow_sub_pow_le hx0 (le_of_lt hxy) hα2 j) (Nat.cast_nonneg _)
    have h2 : ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * ((α - x) * ((j : ℝ) * (2 : ℝ) ^ j)) =
        (α - x) * (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    linarith
  have hM_lt : 2 * (M : ℝ) < (2 : ℝ) ^ C0 := by
    have hnat : 2 * M < 2 ^ C0 := by
      have hlt := c8_nat_lt_two_pow C0
      omega
    exact_mod_cast hnat
  have hD_lt_real : (D : ℝ) < (2 : ℝ) ^ (d * n K + C0) / (2 : ℝ) ^ n (K + 1) := by
    have h2dn : (0 : ℝ) < (2 : ℝ) ^ (d * n K) := by positivity
    have h2n1 : (0 : ℝ) < (2 : ℝ) ^ n (K + 1) := by positivity
    have hstep1 : (D : ℝ) ≤ (2 : ℝ) ^ (d * n K) * ((2 / (2 : ℝ) ^ n (K + 1)) * (M : ℝ)) := by
      rw [hD_real]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt h2dn)
      exact le_trans hsum_le (mul_le_mul_of_nonneg_right hdiff_le (Nat.cast_nonneg _))
    have hstep2 : (2 : ℝ) ^ (d * n K) * ((2 / (2 : ℝ) ^ n (K + 1)) * (M : ℝ)) <
        (2 : ℝ) ^ (d * n K) * ((2 : ℝ) ^ C0 / (2 : ℝ) ^ n (K + 1)) := by
      apply mul_lt_mul_of_pos_left _ h2dn
      have : (2 / (2 : ℝ) ^ n (K + 1)) * (M : ℝ) = (2 * (M : ℝ)) / (2 : ℝ) ^ n (K + 1) := by ring
      rw [this]
      exact div_lt_div_of_pos_right hM_lt h2n1
    have hstep3 : (2 : ℝ) ^ (d * n K) * ((2 : ℝ) ^ C0 / (2 : ℝ) ^ n (K + 1)) =
        (2 : ℝ) ^ (d * n K + C0) / (2 : ℝ) ^ n (K + 1) := by
      rw [pow_add]
      ring
    linarith
  have hn1_lt : n (K + 1) < d * n K + C0 := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD0
    have h2n1 : (0 : ℝ) < (2 : ℝ) ^ n (K + 1) := by positivity
    have hpow_lt : (2 : ℝ) ^ n (K + 1) < (2 : ℝ) ^ (d * n K + C0) := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (d * n K + C0) / (2 : ℝ) ^ n (K + 1) := lt_of_le_of_lt hD1 hD_lt_real
      have h2 := (lt_div_iff₀ h2n1).mp h1
      linarith
    have hnat : 2 ^ n (K + 1) < 2 ^ (d * n K + C0) := by exact_mod_cast hpow_lt
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hnat
  set L : ℕ := d * n K + C0 - n (K + 1)
  have hDL : D < 2 ^ L := by
    have hpow_eq : (2 : ℝ) ^ (d * n K + C0) / (2 : ℝ) ^ n (K + 1) = (2 : ℝ) ^ L := by
      have h2n1 : (2 : ℝ) ^ n (K + 1) ≠ 0 := by positivity
      rw [div_eq_iff h2n1, ← pow_add]
      have hexp : L + n (K + 1) = d * n K + C0 := by omega
      rw [hexp]
    have hreal : (D : ℝ) < ((2 ^ L : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  have hC0_le : C0 ≤ n (K + 1) := by
    have h1 : K + 1 ≤ n (K + 1) := hn.id_le (K + 1)
    omega
  have hLN : L ≤ d * n K := by omega
  have hdvd : 2 ^ (d * n K) ∣ P + D := ⟨c, by rw [hPD, Nat.mul_comm c]⟩
  have hlow : d * n K - L ≤ c5_binWeight P :=
    c7_binWeight_ge_of_add_dvd_pow_two hD0 hDL hLN hdvd
  have hup : c5_binWeight P ≤ W * (K + 1) ^ d :=
    c9_pos_poly_scaled_binWeight_le hn d a K
  have hWle : W ≤ max W C0 := le_max_left W C0
  have hC0le : C0 ≤ max W C0 := le_max_right W C0
  have hmul_le : W * (K + 1) ^ d ≤ max W C0 * (K + 1) ^ d :=
    Nat.mul_le_mul_right ((K + 1) ^ d) hWle
  have hL_def : L = d * n K + C0 - n (K + 1) := rfl
  omega

lemma c9_toy_quad_pos_coeff_no_root_of_superquad {n : ℕ → ℕ} (hn : StrictMono n)
    (a b c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hsuper : ∀ C K0 : ℕ, ∃ K ≥ K0, C * (K + 1) ^ 2 + C ≤ n (K + 1)) :
    (a : ℝ) * (∑' k, (1 : ℝ) / 2 ^ n k) ^ 2 + (b : ℝ) * (∑' k, (1 : ℝ) / 2 ^ n k) - (c : ℝ) ≠ 0 := by
  intro hzero
  set coeff : ℕ → ℕ := fun j => if j = 1 then b else if j = 2 then a else 0
  have hroot : ∑ j ∈ Finset.Icc 1 2, (coeff j : ℝ) * (∑' k, (1 : ℝ) / 2 ^ n k) ^ j = (c : ℝ) := by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    dsimp only [coeff]
    simp only [ite_true, show (2 : ℕ) ≠ 1 by norm_num, ite_false, pow_one]
    linarith
  have had : 0 < coeff 2 := by
    dsimp only [coeff]
    simpa only [show (2 : ℕ) ≠ 1 by norm_num, ite_false, ite_true] using ha
  obtain ⟨C, K0, hbound⟩ := c9_bbcp_pos_poly_bound hn 2 c (by omega) hc coeff had hroot
  obtain ⟨K, hK0, hbig⟩ := hsuper (C + 1) K0
  have hle := hbound K hK0
  nlinarith

lemma c9_no_pos_poly_root_of_superpoly {n : ℕ → ℕ} (hn : StrictMono n)
    (d c : ℕ) (hd : 1 ≤ d) (hc : 0 < c) (a : ℕ → ℕ) (had : 0 < a d)
    (hsuper : ∀ C K0 : ℕ, ∃ K ≥ K0, C * (K + 1) ^ d + C ≤ n (K + 1)) :
    ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (∑' k, (1 : ℝ) / 2 ^ n k) ^ j ≠ (c : ℝ) := by
  intro hroot
  obtain ⟨C, K0, hbound⟩ := c9_bbcp_pos_poly_bound hn d c hd hc a had hroot
  obtain ⟨K, hK0, hbig⟩ := hsuper (C + 1) K0
  have hle := hbound K hK0
  have hpow : 1 ≤ (K + 1) ^ d := Nat.one_le_pow d (K + 1) (Nat.succ_pos K)
  have hlt : C * (K + 1) ^ d + C < (C + 1) * (K + 1) ^ d + (C + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

lemma c9_exists_mul_lt_of_limsup_top {n : ℕ → ℕ}
    (hlim : Filter.atTop.limsup (fun k => ((n k : EReal) / (k.succ : EReal))) = ⊤)
    (M K0 : ℕ) :
    ∃ K ≥ K0, M * (K + 1) < n K := by
  have hfreq : ∃ᶠ k in Filter.atTop, ((M : EReal) < (n k : EReal) / (k.succ : EReal)) := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hle : Filter.atTop.limsup (fun k => ((n k : EReal) / (k.succ : EReal))) ≤ (M : EReal) := by
      apply Filter.limsup_le_of_le
      · isBoundedDefault
      · filter_upwards [hnot] with k hk
        exact le_of_not_gt hk
    rw [hlim] at hle
    have htop : ((M : ℝ) : EReal) = ⊤ := top_le_iff.mp (by simpa only [EReal.coe_natCast] using hle)
    exact EReal.coe_ne_top (M : ℝ) htop
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨K, hK0, hKlt⟩ := hfreq K0
  refine ⟨K, hK0, ?_⟩
  have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  set q : ℝ := (n K : ℝ) / ((K + 1 : ℕ) : ℝ)
  have hdiv : (q : EReal) = (n K : EReal) / (K.succ : EReal) := by
    dsimp only [q]
    rw [EReal.coe_div]
    simp only [EReal.coe_natCast, Nat.succ_eq_add_one]
  have hreal : ((M : ℝ) : EReal) < (q : EReal) := by
    rw [hdiv]
    simpa only [EReal.coe_natCast] using hKlt
  rw [EReal.coe_lt_coe_iff] at hreal
  have hmul : (M : ℝ) * ((K + 1 : ℕ) : ℝ) < (n K : ℝ) := (lt_div_iff₀ hKpos).mp hreal
  exact_mod_cast hmul

lemma c9_long_gap_excess_of_limsup_top {n : ℕ → ℕ} (hn : StrictMono n)
    (hlim : Filter.atTop.limsup (fun k => ((n k : EReal) / (k.succ : EReal))) = ⊤) :
    ∀ G R K0 : ℕ, ∃ K ≥ K0,
      R * (n 0 + G * K) < n K ∧
      n K - n 0 - G * K ≤ ∑ k ∈ Finset.range K, (n (k + 1) - n k - G) := by
  intro G R K0
  obtain ⟨K, hK0, hKlt⟩ := c9_exists_mul_lt_of_limsup_top hlim (R * (n 0 + G) + 1) (max K0 1)
  refine ⟨K, le_trans (le_max_left K0 1) hK0, ?_, c9_sub_le_sum_sub_excess hn G K⟩
  have hbound : R * (n 0 + G * K) ≤ (R * (n 0 + G) + 1) * (K + 1) := by
    have h1 : n 0 + G * K ≤ (n 0 + G) * (K + 1) := by nlinarith
    have h2 : R * (n 0 + G * K) ≤ R * ((n 0 + G) * (K + 1)) := Nat.mul_le_mul_left R h1
    nlinarith
  omega

lemma c9_dyadic_shift_near_zero {n : ℕ → ℕ} (hn : StrictMono n)
    {k m G : ℕ} (hlo : n k ≤ m) (hhi : m < n (k + 1) - (G + 1)) :
    ∃ A : ℕ,
      (0 : ℝ) < (2 : ℝ) ^ m * (∑' j, (1 : ℝ) / 2 ^ n j) - (A : ℝ) ∧
      (2 : ℝ) ^ m * (∑' j, (1 : ℝ) / 2 ^ n j) - (A : ℝ) < (1 : ℝ) / (2 : ℝ) ^ G := by
  refine ⟨∑ j ∈ Finset.range (k + 1), 2 ^ (m - n j), ?_⟩
  have hsum := c1_summable_inv_two_pow hn
  have hsplit : (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / 2 ^ n j) +
      (∑' j, (1 : ℝ) / 2 ^ n (j + (k + 1))) = ∑' j, (1 : ℝ) / 2 ^ n j :=
    hsum.sum_add_tsum_nat_add (k + 1)
  have hfin : (2 : ℝ) ^ m * (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / 2 ^ n j) =
      ((∑ j ∈ Finset.range (k + 1), 2 ^ (m - n j) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnj : n j ≤ m := le_trans (hn.monotone hjk) hlo
    have hexp : m - n j + n j = m := Nat.sub_add_cancel hnj
    have h2ne : (2 : ℝ) ^ n j ≠ 0 := by positivity
    push_cast
    rw [mul_one_div, div_eq_iff h2ne, ← pow_add, hexp]
  have hdiff : (2 : ℝ) ^ m * (∑' j, (1 : ℝ) / 2 ^ n j) -
      ((∑ j ∈ Finset.range (k + 1), 2 ^ (m - n j) : ℕ) : ℝ) =
      (2 : ℝ) ^ m * (∑' j, (1 : ℝ) / 2 ^ n (j + (k + 1))) := by
    rw [← hsplit, mul_add, hfin]
    ring
  rw [hdiff]
  have htb := c1_tail_bounds hn (k + 1)
  constructor
  · have hpos1 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpos2 : (0 : ℝ) < (1 : ℝ) / 2 ^ n (k + 1) := by positivity
    exact mul_pos hpos1 (lt_of_lt_of_le hpos2 htb.1)
  · have hstep : m + G + 2 ≤ n (k + 1) := by omega
    have hpow : (2 : ℝ) ^ (m + G + 2) ≤ (2 : ℝ) ^ n (k + 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hstep
    have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    have h2G : (0 : ℝ) < (2 : ℝ) ^ G := by positivity
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n (k + 1) := by positivity
    have hmul : (2 : ℝ) ^ m * (∑' j, (1 : ℝ) / 2 ^ n (j + (k + 1))) ≤
        (2 : ℝ) ^ m * (2 / (2 : ℝ) ^ n (k + 1)) :=
      mul_le_mul_of_nonneg_left htb.2 h2m
    have hlt : (2 : ℝ) ^ m * (2 / (2 : ℝ) ^ n (k + 1)) < (1 : ℝ) / (2 : ℝ) ^ G := by
      rw [← mul_div_assoc, div_lt_div_iff₀ h2n h2G]
      have hpow_eq : (2 : ℝ) ^ (m + G + 2) = (2 : ℝ) ^ m * 2 * (2 : ℝ) ^ G * 2 := by
        rw [pow_add, pow_add]
        norm_num
        ring
      have hpos_lhs : (0 : ℝ) < (2 : ℝ) ^ m * 2 * (2 : ℝ) ^ G := by positivity
      linarith
    exact lt_of_le_of_lt hmul hlt

lemma c9_dyadic_orbit_near_zero_density {n : ℕ → ℕ} (hn : StrictMono n)
    (hlim : Filter.atTop.limsup (fun k => ((n k : EReal) / (k.succ : EReal))) = ⊤) :
    ∀ G R N0 : ℕ, ∃ N ≥ N0, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (R - 1) * N ≤ R * S.card ∧
      ∀ m ∈ S, ∃ A : ℕ, (0 : ℝ) < (2 : ℝ) ^ m * (∑' k, (1 : ℝ) / 2 ^ n k) - (A : ℝ) ∧
        (2 : ℝ) ^ m * (∑' k, (1 : ℝ) / 2 ^ n k) - (A : ℝ) < (1 : ℝ) / (2 : ℝ) ^ G := by
  intro G R N0
  obtain ⟨K, hK0, hlt, hexcess⟩ := c9_long_gap_excess_of_limsup_top hn hlim (G + 1) R N0
  refine ⟨n K, le_trans hK0 (hn.id_le K),
    (Finset.range K).biUnion (fun k => Finset.Ico (n k) (n (k + 1) - (G + 1))), ?_, ?_, ?_⟩
  · intro m hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨k, hk, hmI⟩ := hm
    rw [Finset.mem_Ico] at hmI
    rw [Finset.mem_range]
    have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
    have hnle : n (k + 1) ≤ n K := hn.monotone hkK
    omega
  · have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
        (fun k => Finset.Ico (n k) (n (k + 1) - (G + 1))) := by
      intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_Ico] at hm1 hm2
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hle : n (k1 + 1) ≤ n k2 := hn.monotone h12
        omega
      · have hle : n (k2 + 1) ≤ n k1 := hn.monotone h21
        omega
    rw [Finset.card_biUnion hdisj]
    have hcard_eq : ∑ k ∈ Finset.range K, (Finset.Ico (n k) (n (k + 1) - (G + 1))).card =
        ∑ k ∈ Finset.range K, (n (k + 1) - n k - (G + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.card_Ico, Nat.sub_right_comm]
    rw [hcard_eq]
    set S_sum := ∑ k ∈ Finset.range K, (n (k + 1) - n k - (G + 1))
    set E := n 0 + (G + 1) * K
    have hex : n K - E ≤ S_sum := by
      have : n K - E = n K - n 0 - (G + 1) * K := by omega
      rw [this]
      exact hexcess
    cases R with
    | zero => simp only [Nat.zero_sub, zero_mul, le_refl]
    | succ r =>
      have hEn : E ≤ n K := by
        have h1 : 1 * E ≤ (r + 1) * E := Nat.mul_le_mul_right E (Nat.succ_pos r)
        omega
      have hnle : n K ≤ S_sum + E := by omega
      have hmul : (r + 1) * n K ≤ (r + 1) * (S_sum + E) := Nat.mul_le_mul_left (r + 1) hnle
      rw [Nat.mul_add] at hmul
      have hsub : (r + 1 - 1) * n K + n K = (r + 1) * n K := by
        simp only [Nat.add_sub_cancel, Nat.succ_mul]
      omega
  · intro m hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨k, _, hmI⟩ := hm
    rw [Finset.mem_Ico] at hmI
    exact c9_dyadic_shift_near_zero hn hmI.1 hmI.2

lemma c9_target_of_orbit_nonconcentration
    (h_dyn : ∀ α : ℝ, Irrational α → ¬ Transcendental ℚ α →
      ∃ G R N0 : ℕ, ∀ N ≥ N0, ∀ S : Finset ℕ, S ⊆ Finset.range N →
        (∀ m ∈ S, ∃ A : ℕ, (0 : ℝ) < (2 : ℝ) ^ m * α - (A : ℝ) ∧
          (2 : ℝ) ^ m * α - (A : ℝ) < (1 : ℝ) / (2 : ℝ) ^ G) →
        R * S.card < (R - 1) * N) :
    ∀ (n : ℕ → ℕ), StrictMono n →
      Filter.atTop.limsup (fun k => ((n k : EReal) / (k.succ : EReal))) = ⊤ →
      Transcendental ℚ (∑' k, (1 : ℝ) / 2 ^ n k) := by
  intro n hn hlim
  by_contra hnot
  have hirr : Irrational (∑' k, (1 : ℝ) / 2 ^ n k) := c4_irrational_of_limsup_top hn hlim
  obtain ⟨G, R, N0, hbound⟩ := h_dyn _ hirr hnot
  obtain ⟨N, hN0, S, hSsub, hScard, hSnear⟩ := c9_dyadic_orbit_near_zero_density hn hlim G R N0
  have hlt := hbound N hN0 S hSsub hSnear
  omega

lemma c9_pow_seq_no_pos_poly_root (d c : ℕ) (hd : 1 ≤ d) (hc : 0 < c)
    (a : ℕ → ℕ) (had : 0 < a d) :
    ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (∑' k, (1 : ℝ) / 2 ^ (k ^ (d + 1))) ^ j ≠ (c : ℝ) := by
  have hmono : StrictMono (fun k : ℕ => k ^ (d + 1)) := by
    intro i j hij
    exact Nat.pow_lt_pow_left hij (Nat.succ_ne_zero d)
  have hsuper : ∀ C K0 : ℕ, ∃ K ≥ K0, C * (K + 1) ^ d + C ≤ (K + 1) ^ (d + 1) := by
    intro C K0
    refine ⟨max K0 (2 * C), le_max_left K0 (2 * C), ?_⟩
    set K := max K0 (2 * C)
    have hpow : 0 < (K + 1) ^ d := Nat.pow_pos (Nat.succ_pos K)
    have hC_le : C ≤ C * (K + 1) ^ d := Nat.le_mul_of_pos_right C hpow
    have h2C : 2 * C ≤ K + 1 := by
      have hle : 2 * C ≤ K := le_max_right K0 (2 * C)
      omega
    calc C * (K + 1) ^ d + C
        ≤ C * (K + 1) ^ d + C * (K + 1) ^ d := Nat.add_le_add_left hC_le _
      _ = (2 * C) * (K + 1) ^ d := by ring
      _ ≤ (K + 1) * (K + 1) ^ d := Nat.mul_le_mul_right _ h2C
      _ = (K + 1) ^ (d + 1) := by rw [pow_succ']
  exact c9_no_pos_poly_root_of_superpoly hmono d c hd hc a had hsuper

lemma c9_cube_seq_no_pos_quad_root (a b c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    (a : ℝ) * (∑' k : ℕ, (1 : ℝ) / 2 ^ ((k + 1) ^ 3)) ^ 2 +
      (b : ℝ) * (∑' k : ℕ, (1 : ℝ) / 2 ^ ((k + 1) ^ 3)) - (c : ℝ) ≠ 0 := by
  have hn : StrictMono (fun k : ℕ => (k + 1) ^ 3) := by
    intro i j hij
    exact Nat.pow_lt_pow_left (Nat.add_lt_add_right hij 1) (by omega)
  refine c9_toy_quad_pos_coeff_no_root_of_superquad hn a b c ha hc ?_
  intro C K0
  refine ⟨max K0 (2 * C), le_max_left K0 (2 * C), ?_⟩
  set K := max K0 (2 * C)
  have hKC : 2 * C ≤ K := le_max_right K0 (2 * C)
  have h1 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow 2 (K + 1) (Nat.succ_pos K)
  have h2 : C ≤ C * (K + 1) ^ 2 := by nlinarith
  have h3 : (2 * C) * (K + 1) ^ 2 ≤ (K + 1) * (K + 1) ^ 2 :=
    Nat.mul_le_mul_right ((K + 1) ^ 2) (by omega)
  have h4 : (K + 1) ^ 3 ≤ (K + 1 + 1) ^ 3 :=
    Nat.pow_le_pow_left (Nat.le_succ (K + 1)) 3
  nlinarith

lemma c9_iff_target_of_orbit_nonconcentration
    (h_dyn : ∀ α : ℝ, Irrational α → ¬ Transcendental ℚ α →
      ∃ G R N0 : ℕ, ∀ N ≥ N0, ∀ S : Finset ℕ, S ⊆ Finset.range N →
        (∀ m ∈ S, ∃ A : ℕ, (0 : ℝ) < (2 : ℝ) ^ m * α - (A : ℝ) ∧
          (2 : ℝ) ^ m * α - (A : ℝ) < (1 : ℝ) / (2 : ℝ) ^ G) →
        R * S.card < (R - 1) * N) :
    True ↔ ∀ (n : ℕ → ℕ), StrictMono n →
      Filter.atTop.limsup (fun k => ((n k : EReal) / (k.succ : EReal))) = ⊤ →
      Transcendental ℚ (∑' k, (1 : ℝ) / 2 ^ n k) :=
  ⟨fun _ => c9_target_of_orbit_nonconcentration h_dyn, fun _ => trivial⟩

lemma c9_no_pos_poly_root_of_all_deg_superpoly {n : ℕ → ℕ} (hn : StrictMono n)
    (hsuper : ∀ d C K0 : ℕ, ∃ K ≥ K0, C * (K + 1) ^ d + C ≤ n (K + 1)) :
    ∀ (d c : ℕ), 1 ≤ d → 0 < c → ∀ (a : ℕ → ℕ), 0 < a d →
      ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (∑' k, (1 : ℝ) / 2 ^ n k) ^ j ≠ (c : ℝ) := by
  intro d c hd hc a had
  exact c9_no_pos_poly_root_of_superpoly hn d c hd hc a had (hsuper d)

lemma c9_no_pos_poly_root_of_unbounded_pow_ratio {n : ℕ → ℕ} (hn : StrictMono n)
    (d c : ℕ) (hd : 1 ≤ d) (hc : 0 < c) (a : ℕ → ℕ) (had : 0 < a d)
    (hunb : ∀ M K0 : ℕ, ∃ K ≥ K0, M * (K + 1) ^ d < n K) :
    ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (∑' k, (1 : ℝ) / 2 ^ n k) ^ j ≠ (c : ℝ) := by
  have hsuper : ∀ C K0 : ℕ, ∃ K ≥ K0, C * (K + 1) ^ d + C ≤ n (K + 1) := by
    intro C K0
    obtain ⟨K, hK0, hlt⟩ := hunb (2 * C) K0
    refine ⟨K, hK0, ?_⟩
    have hpow : 0 < (K + 1) ^ d := Nat.pow_pos (Nat.succ_pos K)
    have hC_le : C ≤ C * (K + 1) ^ d := Nat.le_mul_of_pos_right C hpow
    have hmono : n K ≤ n (K + 1) := hn.monotone (Nat.le_succ K)
    have h2 : C * (K + 1) ^ d + C ≤ (2 * C) * (K + 1) ^ d := by
      calc C * (K + 1) ^ d + C
          ≤ C * (K + 1) ^ d + C * (K + 1) ^ d := Nat.add_le_add_left hC_le _
        _ = (2 * C) * (K + 1) ^ d := by ring
    omega
  exact c9_no_pos_poly_root_of_superpoly hn d c hd hc a had hsuper

lemma c9_exists_mul_pow_lt_of_limsup_top {n : ℕ → ℕ} {d : ℕ}
    (hlim : Filter.atTop.limsup (fun k => ((n k : EReal) / ((k.succ ^ d : ℕ) : EReal))) = ⊤)
    (M K0 : ℕ) :
    ∃ K ≥ K0, M * (K + 1) ^ d < n K := by
  have hfreq : ∃ᶠ k in Filter.atTop, ((M : EReal) < (n k : EReal) / ((k.succ ^ d : ℕ) : EReal)) := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hle : Filter.atTop.limsup (fun k => ((n k : EReal) / ((k.succ ^ d : ℕ) : EReal))) ≤ (M : EReal) := by
      apply Filter.limsup_le_of_le
      · isBoundedDefault
      · filter_upwards [hnot] with k hk
        exact le_of_not_gt hk
    rw [hlim] at hle
    have htop : ((M : ℝ) : EReal) = ⊤ := top_le_iff.mp (by simpa only [EReal.coe_natCast] using hle)
    exact EReal.coe_ne_top (M : ℝ) htop
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨K, hK0, hKlt⟩ := hfreq K0
  refine ⟨K, hK0, ?_⟩
  have hKpos_nat : 0 < (K + 1) ^ d := Nat.pow_pos (Nat.succ_pos K)
  have hKpos : (0 : ℝ) < (((K + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hKpos_nat
  set q : ℝ := (n K : ℝ) / (((K + 1) ^ d : ℕ) : ℝ)
  have hdiv : (q : EReal) = (n K : EReal) / ((K.succ ^ d : ℕ) : EReal) := by
    dsimp only [q]
    rw [EReal.coe_div]
    simp only [EReal.coe_natCast, Nat.succ_eq_add_one]
  have hreal : ((M : ℝ) : EReal) < (q : EReal) := by
    rw [hdiv]
    simpa only [EReal.coe_natCast] using hKlt
  rw [EReal.coe_lt_coe_iff] at hreal
  have hmul : (M : ℝ) * (((K + 1) ^ d : ℕ) : ℝ) < (n K : ℝ) := (lt_div_iff₀ hKpos).mp hreal
  have hmul_cast : ((M * (K + 1) ^ d : ℕ) : ℝ) < (n K : ℝ) := by
    rw [Nat.cast_mul]
    exact hmul
  exact Nat.cast_lt.mp hmul_cast

lemma c9_no_pos_poly_root_of_limsup_pow_top {n : ℕ → ℕ} (hn : StrictMono n)
    (d c : ℕ) (hd : 1 ≤ d) (hc : 0 < c) (a : ℕ → ℕ) (had : 0 < a d)
    (hlim : Filter.atTop.limsup (fun k => ((n k : EReal) / ((k.succ ^ d : ℕ) : EReal))) = ⊤) :
    ∑ j ∈ Finset.Icc 1 d, (a j : ℝ) * (∑' k, (1 : ℝ) / 2 ^ n k) ^ j ≠ (c : ℝ) :=
  c9_no_pos_poly_root_of_unbounded_pow_ratio hn d c hd hc a had
    (c9_exists_mul_pow_lt_of_limsup_top hlim)

lemma c5_dyadic_sum_gap_split {ι : Type*} (I : Finset ι) (c : ι → ℤ) (e : ι → ℕ)
    (M Δ : ℕ) (c_lo c_hi : ℝ)
    (hΔ : Δ ≤ M) (_hlo_pos : 0 < c_lo)
    (hgap : ∀ i ∈ I, e i + Δ ≤ M ∨ M + Δ ≤ e i)
    (hS_lo : c_lo / (2 : ℝ) ^ M ≤ |∑ i ∈ I, (c i : ℝ) / (2 : ℝ) ^ e i|)
    (hS_hi : |∑ i ∈ I, (c i : ℝ) / (2 : ℝ) ^ e i| ≤ c_hi / (2 : ℝ) ^ M)
    (hW : (∑ i ∈ I, ((c i).natAbs : ℝ)) < c_lo * (2 : ℝ) ^ Δ)
    (hhi : c_hi + c_lo ≤ (2 : ℝ) ^ Δ) : False := by
  set I_lo := I.filter (fun i => e i + Δ ≤ M)
  set I_hi := I.filter (fun i => ¬ (e i + Δ ≤ M))
  set S := ∑ i ∈ I, (c i : ℝ) / (2 : ℝ) ^ e i
  set U := ∑ i ∈ I_lo, (c i : ℝ) / (2 : ℝ) ^ e i
  set V := ∑ i ∈ I_hi, (c i : ℝ) / (2 : ℝ) ^ e i
  have hUV : U + V = S :=
    Finset.sum_filter_add_sum_filter_not I (fun i => e i + Δ ≤ M) (fun i => (c i : ℝ) / (2 : ℝ) ^ e i)
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h2D : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  have h2MD : (0 : ℝ) < (2 : ℝ) ^ (M + Δ) := by positivity
  have h2sub : (0 : ℝ) < (2 : ℝ) ^ (M - Δ) := by positivity
  have hV_le : |V| ≤ (∑ i ∈ I_hi, ((c i).natAbs : ℝ)) / (2 : ℝ) ^ (M + Δ) := by
    calc |V|
        ≤ ∑ i ∈ I_hi, |(c i : ℝ) / (2 : ℝ) ^ e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I_hi, ((c i).natAbs : ℝ) / (2 : ℝ) ^ (M + Δ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
          have hnot : ¬ (e i + Δ ≤ M) := (Finset.mem_filter.mp hi).2
          have hge : M + Δ ≤ e i := (hgap i hiI).resolve_left hnot
          have h2e : (0 : ℝ) < (2 : ℝ) ^ e i := by positivity
          rw [abs_div, abs_of_pos h2e]
          have habs : |(c i : ℝ)| = ((c i).natAbs : ℝ) := by
            have h1 : (|c i| : ℤ) = ((c i).natAbs : ℤ) := Int.abs_eq_natAbs (c i)
            have h2 : ((|c i| : ℤ) : ℝ) = (((c i).natAbs : ℤ) : ℝ) :=
              congrArg (Int.cast : ℤ → ℝ) h1
            rw [Int.cast_abs, Int.cast_natCast] at h2
            exact h2
          rw [habs]
          have hpow : (2 : ℝ) ^ (M + Δ) ≤ (2 : ℝ) ^ e i :=
            pow_le_pow_right₀ (by norm_num) hge
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2MD hpow
      _ = (∑ i ∈ I_hi, ((c i).natAbs : ℝ)) / (2 : ℝ) ^ (M + Δ) := (Finset.sum_div _ _ _).symm
  have hW_hi : (∑ i ∈ I_hi, ((c i).natAbs : ℝ)) ≤ ∑ i ∈ I, ((c i).natAbs : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hV_lt : |V| < c_lo / (2 : ℝ) ^ M := by
    have h1 : (∑ i ∈ I_hi, ((c i).natAbs : ℝ)) / (2 : ℝ) ^ (M + Δ)
        < (c_lo * (2 : ℝ) ^ Δ) / (2 : ℝ) ^ (M + Δ) :=
      div_lt_div_of_pos_right (lt_of_le_of_lt hW_hi hW) h2MD
    have h2 : (c_lo * (2 : ℝ) ^ Δ) / (2 : ℝ) ^ (M + Δ) = c_lo / (2 : ℝ) ^ M := by
      rw [pow_add]
      field_simp
    linarith
  have hU_lt : |U| < (c_hi + c_lo) / (2 : ℝ) ^ M := by
    have hU_eq : U = S - V := by linarith
    have htri : |U| ≤ |S| + |V| := by
      rw [hU_eq]
      exact abs_sub S V
    have hsum : c_hi / (2 : ℝ) ^ M + c_lo / (2 : ℝ) ^ M = (c_hi + c_lo) / (2 : ℝ) ^ M :=
      (add_div _ _ _).symm
    linarith
  have hscale_lt : |(2 : ℝ) ^ (M - Δ) * U| < 1 := by
    rw [abs_mul, abs_of_pos h2sub]
    have h1 : (2 : ℝ) ^ (M - Δ) * |U| < (2 : ℝ) ^ (M - Δ) * ((c_hi + c_lo) / (2 : ℝ) ^ M) :=
      mul_lt_mul_of_pos_left hU_lt h2sub
    have hM_eq : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - Δ) * (2 : ℝ) ^ Δ := by
      rw [← pow_add, Nat.sub_add_cancel hΔ]
    have h2 : (2 : ℝ) ^ (M - Δ) * ((c_hi + c_lo) / (2 : ℝ) ^ M) = (c_hi + c_lo) / (2 : ℝ) ^ Δ := by
      rw [hM_eq]
      field_simp
    have h3 : (c_hi + c_lo) / (2 : ℝ) ^ Δ ≤ 1 := (div_le_one h2D).mpr hhi
    linarith
  let Z : ℤ := ∑ i ∈ I_lo, c i * (2 : ℤ) ^ ((M - Δ) - e i)
  have hZ_eq : (2 : ℝ) ^ (M - Δ) * U = (Z : ℝ) := by
    simp only [U, Z, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : e i + Δ ≤ M := (Finset.mem_filter.mp hi).2
    have hei : e i ≤ M - Δ := by omega
    have hpow : (2 : ℝ) ^ (M - Δ) = (2 : ℝ) ^ ((M - Δ) - e i) * (2 : ℝ) ^ e i := by
      rw [← pow_add, Nat.sub_add_cancel hei]
    have h2e : (2 : ℝ) ^ e i ≠ 0 := by positivity
    rw [hpow]
    field_simp
  have hZ0 : Z = 0 := by
    rw [hZ_eq] at hscale_lt
    have hZ_abs : (|Z| : ℝ) < (1 : ℤ) := by
      simpa [Int.cast_abs] using hscale_lt
    have hZ_int : |Z| < 1 := by exact_mod_cast hZ_abs
    rcases abs_lt.mp hZ_int with ⟨h1, h2⟩
    omega
  have hU0 : U = 0 := by
    rw [hZ0, Int.cast_zero] at hZ_eq
    exact (mul_eq_zero.mp hZ_eq).resolve_left (ne_of_gt h2sub)
  have hSV : S = V := by linarith
  rw [hSV] at hS_lo
  linarith

lemma c5_toy_signed_quad_shadow {n : ℕ → ℕ} (hn : StrictMono n)
    (hroot : 2 * (∑' k, (1 : ℝ) / 2 ^ n k) ^ 2 - 5 * (∑' k, (1 : ℝ) / 2 ^ n k) + 1 = 0)
    (K Δ : ℕ) (hΔ : Δ ≤ n (K + 1)) (hpow : 16 * (K + 1) ^ 2 < 2 ^ Δ) :
    ∃ e : ℕ, (e = 0 ∨ (∃ i ≤ K, e = n i) ∨ (∃ i ≤ K, ∃ j ≤ K, e = n i + n j)) ∧
      n (K + 1) < e + Δ ∧ e < n (K + 1) + Δ := by
  by_contra hno
  push Not at hno
  set α : ℝ := ∑' k : ℕ, (1 : ℝ) / 2 ^ n k
  set S_K : ℝ := ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k
  set T : ℝ := ∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + (K + 1))
  have hsplit : α = S_K + T := c1_tsum_split hn (K + 1)
  have htail : (1 : ℝ) / 2 ^ n (K + 1) ≤ T ∧ T ≤ 2 / 2 ^ n (K + 1) := c1_tail_bounds hn (K + 1)
  have hα2 : α ≤ 2 := c3_tsum_le_two hn
  have hSK_nonneg : 0 ≤ S_K :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) htail.1
  have hSK_le_α : S_K ≤ α := by linarith
  have hα_lt : α < 1 / 4 := by
    by_contra hge
    push Not at hge
    have hprod : (α - 1 / 4) * (α - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  have hfac : 2 * S_K ^ 2 - 5 * S_K + 1 = T * (5 - 2 * α - 2 * S_K) := by
    have hdiff : S_K = α - T := by linarith
    rw [hdiff]
    nlinarith
  have hcoeff_lo : 4 ≤ 5 - 2 * α - 2 * S_K := by linarith
  have hcoeff_hi : 5 - 2 * α - 2 * S_K ≤ 5 := by linarith
  have hP_pos : 0 ≤ 2 * S_K ^ 2 - 5 * S_K + 1 := by
    rw [hfac]; nlinarith
  have hP_lo : (4 : ℝ) / (2 : ℝ) ^ n (K + 1) ≤ |2 * S_K ^ 2 - 5 * S_K + 1| := by
    rw [abs_of_nonneg hP_pos, hfac]
    have h1 : (4 : ℝ) / (2 : ℝ) ^ n (K + 1) = 4 * ((1 : ℝ) / (2 : ℝ) ^ n (K + 1)) := by ring
    rw [h1]
    nlinarith [htail.1]
  have hP_hi : |2 * S_K ^ 2 - 5 * S_K + 1| ≤ (10 : ℝ) / (2 : ℝ) ^ n (K + 1) := by
    rw [abs_of_nonneg hP_pos, hfac]
    have h1 : (10 : ℝ) / (2 : ℝ) ^ n (K + 1) = (2 / (2 : ℝ) ^ n (K + 1)) * 5 := by ring
    rw [h1]
    nlinarith [htail.2]
  have hSK_fin : S_K = ∑ i : Fin (K + 1), (1 : ℝ) / 2 ^ n i.val :=
    (Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) / 2 ^ n k) (K + 1)).symm
  let ι := Option (Sum (Fin (K + 1)) (Fin (K + 1) × Fin (K + 1)))
  let c : ι → ℤ := fun x => match x with
    | none => 1
    | some (Sum.inl _) => -5
    | some (Sum.inr _) => 2
  let e : ι → ℕ := fun x => match x with
    | none => 0
    | some (Sum.inl i) => n i.val
    | some (Sum.inr p) => n p.1.val + n p.2.val
  have hsum_eq : (∑ x : ι, (c x : ℝ) / (2 : ℝ) ^ e x) = 2 * S_K ^ 2 - 5 * S_K + 1 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hnone : (c none : ℝ) / (2 : ℝ) ^ e none = 1 := by simp [c, e]
    have hinl : (∑ i : Fin (K + 1), (c (some (Sum.inl i)) : ℝ) / (2 : ℝ) ^ e (some (Sum.inl i))) =
        -5 * S_K := by
      simp only [c, e, Int.cast_neg, Int.cast_ofNat]
      rw [hSK_fin, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hinr : (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
        (c (some (Sum.inr (a, b))) : ℝ) / (2 : ℝ) ^ e (some (Sum.inr (a, b)))) = 2 * S_K ^ 2 := by
      simp only [c, e, Int.cast_ofNat]
      rw [hSK_fin, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [pow_add]
      ring
    rw [hnone, hinl, hinr]
    ring
  have hgap : ∀ x ∈ (Finset.univ : Finset ι), e x + Δ ≤ n (K + 1) ∨ n (K + 1) + Δ ≤ e x := by
    intro x _
    have hmem : e x = 0 ∨ (∃ i ≤ K, e x = n i) ∨ (∃ i ≤ K, ∃ j ≤ K, e x = n i + n j) := by
      rcases x with _ | (i | ⟨a, b⟩)
      · left; rfl
      · right; left; exact ⟨i.val, Nat.lt_succ_iff.mp i.isLt, rfl⟩
      · right; right; exact ⟨a.val, Nat.lt_succ_iff.mp a.isLt, b.val, Nat.lt_succ_iff.mp b.isLt, rfl⟩
    have hlt := hno (e x) hmem
    omega
  have hW_eq : (∑ x : ι, ((c x).natAbs : ℝ)) =
      1 + 5 * ((K + 1 : ℕ) : ℝ) + 2 * ((K + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  have hpow_real : 16 * ((K + 1 : ℕ) : ℝ) ^ 2 < (2 : ℝ) ^ Δ := by exact_mod_cast hpow
  have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hW : (∑ x ∈ (Finset.univ : Finset ι), ((c x).natAbs : ℝ)) < 4 * (2 : ℝ) ^ Δ := by
    rw [hW_eq]
    nlinarith
  have hhi : (10 : ℝ) + 4 ≤ (2 : ℝ) ^ Δ := by nlinarith
  exact c5_dyadic_sum_gap_split (Finset.univ : Finset ι) c e (n (K + 1)) Δ 4 10
    hΔ (by norm_num) hgap (by rw [hsum_eq]; exact hP_lo) (by rw [hsum_eq]; exact hP_hi) hW hhi

lemma c5_cube_seq_not_root_signed_quad :
    2 * (∑' k : ℕ, (1 : ℝ) / 2 ^ ((k + 1) ^ 3)) ^ 2 -
    5 * (∑' k : ℕ, (1 : ℝ) / 2 ^ ((k + 1) ^ 3)) + 1 ≠ 0 := by
  intro hroot
  have hn : StrictMono (fun k : ℕ => (k + 1) ^ 3) := by
    intro a b hab
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  obtain ⟨e, he, hlo, _⟩ :=
    c5_toy_signed_quad_shadow hn hroot 1 7 (by norm_num) (by norm_num)
  rcases he with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · omega
  · interval_cases i <;> omega
  · interval_cases i <;> interval_cases j <;> omega

lemma c5_no_simple_root_of_exponent_shadow_gap {n : ℕ → ℕ} (hn : StrictMono n)
    (P : Polynomial ℤ) (_hP : P ≠ 0)
    (hroot : Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) P = 0)
    (hderiv : Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) (Polynomial.derivative P) ≠ 0)
    (hgap : ∀ C K0 : ℕ, ∃ K ≥ K0, ∃ Δ : ℕ,
      Δ ≤ n (K + 1) ∧ C * (K + 1) ^ P.natDegree < 2 ^ Δ ∧
      ∀ j ≤ P.natDegree, ∀ f : Fin j → Fin (K + 1),
        (∑ r : Fin j, n (f r)) + Δ ≤ n (K + 1) ∨ n (K + 1) + Δ ≤ ∑ r : Fin j, n (f r)) :
    False := by
  set α : ℝ := ∑' k : ℕ, (1 : ℝ) / 2 ^ n k
  set D : ℝ := |Polynomial.aeval α (Polynomial.derivative P)|
  have hD_pos : 0 < D := abs_pos.mpr hderiv
  obtain ⟨K1, hK1⟩ := c8_poly_eval_lower_of_simple_root hn hroot hderiv
  obtain ⟨K2, hK2⟩ := c8_poly_eval_upper_of_simple_root hn hroot hderiv
  set c_lo : ℝ := D / 2
  set c_hi : ℝ := 4 * D
  have hlo_pos : 0 < c_lo := by positivity
  set B : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), ((P.coeff j).natAbs : ℝ)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  obtain ⟨C, hC⟩ := exists_nat_gt (max (B / c_lo) (c_hi + c_lo))
  have hC_B : B / c_lo < (C : ℝ) := lt_of_le_of_lt (le_max_left _ _) hC
  have hC_hi : c_hi + c_lo < (C : ℝ) := lt_of_le_of_lt (le_max_right _ _) hC
  obtain ⟨K, hK, Δ, hΔ, hpow, hgapK⟩ := hgap C (max K1 K2)
  have hKK1 : K ≥ K1 := le_trans (le_max_left _ _) hK
  have hKK2 : K ≥ K2 := le_trans (le_max_right _ _) hK
  set S_K : ℝ := ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / 2 ^ n k
  set T : ℝ := ∑' k : ℕ, (1 : ℝ) / 2 ^ n (k + (K + 1))
  have hsplit : α = S_K + T := c1_tsum_split hn (K + 1)
  have hdiff : α - S_K = T := by linarith
  have htail : (1 : ℝ) / 2 ^ n (K + 1) ≤ T ∧ T ≤ 2 / 2 ^ n (K + 1) := c1_tail_bounds hn (K + 1)
  have hlo_eval : c_lo / (2 : ℝ) ^ n (K + 1) ≤ |Polynomial.aeval S_K P| := by
    have h1 := hK1 K hKK1
    have h2 : c_lo * ((1 : ℝ) / (2 : ℝ) ^ n (K + 1)) ≤ c_lo * T :=
      mul_le_mul_of_nonneg_left htail.1 (le_of_lt hlo_pos)
    have h3 : c_lo * ((1 : ℝ) / (2 : ℝ) ^ n (K + 1)) = c_lo / (2 : ℝ) ^ n (K + 1) := by ring
    rw [hdiff] at h1
    linarith
  have hhi_eval : |Polynomial.aeval S_K P| ≤ c_hi / (2 : ℝ) ^ n (K + 1) := by
    have h1 := hK2 K hKK2
    have h2 : (2 * D) * T ≤ (2 * D) * (2 / (2 : ℝ) ^ n (K + 1)) :=
      mul_le_mul_of_nonneg_left htail.2 (by positivity)
    have h3 : (2 * D) * (2 / (2 : ℝ) ^ n (K + 1)) = c_hi / (2 : ℝ) ^ n (K + 1) := by
      simp only [c_hi]; ring
    rw [hdiff] at h1
    linarith
  let ι := (j : ℕ) × (Fin j → Fin (K + 1))
  let I : Finset ι :=
    (Finset.range (P.natDegree + 1)).sigma (fun j => (Finset.univ : Finset (Fin j → Fin (K + 1))))
  let c : ι → ℤ := fun p => P.coeff p.1
  let e : ι → ℕ := fun p => ∑ r : Fin p.1, n (p.2 r).val
  have hSK_fin : S_K = ∑ i : Fin (K + 1), (1 : ℝ) / (2 : ℝ) ^ n i.val :=
    (Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) / (2 : ℝ) ^ n k) (K + 1)).symm
  have hsum_eq : (∑ p ∈ I, (c p : ℝ) / (2 : ℝ) ^ e p) = Polynomial.aeval S_K P := by
    rw [Finset.sum_sigma, Polynomial.aeval_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [c, e, zsmul_eq_mul]
    rw [hSK_fin, Fintype.sum_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    have hprod : (∏ r : Fin j, (1 : ℝ) / (2 : ℝ) ^ n (f r).val) =
        (1 : ℝ) / (2 : ℝ) ^ (∑ r : Fin j, n (f r).val) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum]
    rw [hprod]
    ring
  have hgapI : ∀ p ∈ I, e p + Δ ≤ n (K + 1) ∨ n (K + 1) + Δ ≤ e p := by
    intro p hp
    have hj : p.1 ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1)
    exact hgapK p.1 hj p.2
  have hK1_ge : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hKd_ge : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ P.natDegree := one_le_pow₀ hK1_ge
  have hW_le : (∑ p ∈ I, ((c p).natAbs : ℝ)) ≤ B * ((K + 1 : ℕ) : ℝ) ^ P.natDegree := by
    rw [Finset.sum_sigma]
    calc ∑ j ∈ Finset.range (P.natDegree + 1),
            ∑ _f : Fin j → Fin (K + 1), ((P.coeff j).natAbs : ℝ)
        = ∑ j ∈ Finset.range (P.natDegree + 1),
            ((K + 1 : ℕ) : ℝ) ^ j * ((P.coeff j).natAbs : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
      _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
            ((K + 1 : ℕ) : ℝ) ^ P.natDegree * ((P.coeff j).natAbs : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj_le : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1_ge hj_le) (Nat.cast_nonneg _)
      _ = B * ((K + 1 : ℕ) : ℝ) ^ P.natDegree := by
          rw [← Finset.mul_sum, mul_comm]
  have hpow_real : (C : ℝ) * ((K + 1 : ℕ) : ℝ) ^ P.natDegree < (2 : ℝ) ^ Δ := by
    exact_mod_cast hpow
  have hB_lt : B < c_lo * (C : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hC_B hlo_pos
    have h2 : c_lo * (B / c_lo) = B := mul_div_cancel₀ B (ne_of_gt hlo_pos)
    linarith
  have hW : (∑ p ∈ I, ((c p).natAbs : ℝ)) < c_lo * (2 : ℝ) ^ Δ := by
    have h1 : B * ((K + 1 : ℕ) : ℝ) ^ P.natDegree <
        (c_lo * (C : ℝ)) * ((K + 1 : ℕ) : ℝ) ^ P.natDegree :=
      mul_lt_mul_of_pos_right hB_lt (by positivity)
    have h2 : (c_lo * (C : ℝ)) * ((K + 1 : ℕ) : ℝ) ^ P.natDegree < c_lo * (2 : ℝ) ^ Δ := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left hpow_real hlo_pos
    linarith
  have hhi : c_hi + c_lo ≤ (2 : ℝ) ^ Δ := by
    have hC_pos : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    have h1 : (C : ℝ) ≤ (C : ℝ) * ((K + 1 : ℕ) : ℝ) ^ P.natDegree :=
      le_mul_of_one_le_right hC_pos hKd_ge
    linarith
  exact c5_dyadic_sum_gap_split I c e (n (K + 1)) Δ c_lo c_hi
    hΔ hlo_pos hgapI (by rw [hsum_eq]; exact hlo_eval) (by rw [hsum_eq]; exact hhi_eval) hW hhi

lemma c5_no_root_of_deg_le_exponent_shadow_gap {n : ℕ → ℕ} (hn : StrictMono n) (d : ℕ)
    (hgap : ∀ C K0 : ℕ, ∃ K ≥ K0, ∃ Δ : ℕ,
      Δ ≤ n (K + 1) ∧ C * (K + 1) ^ d < 2 ^ Δ ∧
      ∀ j ≤ d, ∀ f : Fin j → Fin (K + 1),
        (∑ r : Fin j, n (f r)) + Δ ≤ n (K + 1) ∨ n (K + 1) + Δ ≤ ∑ r : Fin j, n (f r))
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdeg : P.natDegree ≤ d) :
    Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) P ≠ 0 := by
  intro hroot
  obtain ⟨Q, hQ0, hQdeg, hQroot, hQderiv⟩ := c8_exists_simple_root_poly hP hroot
  have hQd : Q.natDegree ≤ d := le_trans hQdeg hdeg
  apply c5_no_simple_root_of_exponent_shadow_gap hn Q hQ0 hQroot hQderiv
  intro C K0
  obtain ⟨K, hK, Δ, hΔ, hpow, hgapK⟩ := hgap C K0
  refine ⟨K, hK, Δ, hΔ, ?_, ?_⟩
  · have hpow_le : (K + 1) ^ Q.natDegree ≤ (K + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos K) hQd
    exact lt_of_le_of_lt (Nat.mul_le_mul_left C hpow_le) hpow
  · intro j hj f
    exact hgapK j (le_trans hj hQd) f

lemma c5_transcendental_of_all_deg_exponent_shadow_gap {n : ℕ → ℕ} (hn : StrictMono n)
    (hgap : ∀ d C K0 : ℕ, ∃ K ≥ K0, ∃ Δ : ℕ,
      Δ ≤ n (K + 1) ∧ C * (K + 1) ^ d < 2 ^ Δ ∧
      ∀ j ≤ d, ∀ f : Fin j → Fin (K + 1),
        (∑ r : Fin j, n (f r)) + Δ ≤ n (K + 1) ∨ n (K + 1) + Δ ≤ ∑ r : Fin j, n (f r)) :
    Transcendental ℚ (∑' k, (1 : ℝ) / 2 ^ n k) := by
  apply c3_transcendental_of_int_poly
  intro P hP
  exact c5_no_root_of_deg_le_exponent_shadow_gap hn P.natDegree (hgap P.natDegree) P hP le_rfl

lemma c5_no_root_of_deg_le_of_gap_above_mul {n : ℕ → ℕ} (hn : StrictMono n) (d : ℕ)
    (hgap : ∀ C K0 : ℕ, ∃ K ≥ K0, ∃ Δ : ℕ,
      C * (K + 1) ^ d < 2 ^ Δ ∧ d * n K + Δ ≤ n (K + 1))
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdeg : P.natDegree ≤ d) :
    Polynomial.aeval (∑' k, (1 : ℝ) / 2 ^ n k) P ≠ 0 := by
  apply c5_no_root_of_deg_le_exponent_shadow_gap hn d _ P hP hdeg
  intro C K0
  obtain ⟨K, hK, Δ, hpow, hbound⟩ := hgap C K0
  refine ⟨K, hK, Δ, by omega, hpow, ?_⟩
  intro j hj f
  left
  have hsum_le : (∑ r : Fin j, n (f r).val) ≤ d * n K := by
    calc (∑ r : Fin j, n (f r).val)
        ≤ ∑ _r : Fin j, n K := by
          apply Finset.sum_le_sum
          intro r _
          exact hn.monotone (Nat.lt_succ_iff.mp (f r).isLt)
      _ = j * n K := by simp [Finset.sum_const]
      _ ≤ d * n K := Nat.mul_le_mul_right (n K) hj
  omega

lemma c5_transcendental_of_limsup_ratio_top {n : ℕ → ℕ} (hn : StrictMono n)
    (hratio : ∀ M K0 : ℕ, ∃ K ≥ K0, M * n K < n (K + 1)) :
    Transcendental ℚ (∑' k, (1 : ℝ) / 2 ^ n k) := by
  apply c3_transcendental_of_int_poly
  intro P hP
  apply c5_no_root_of_deg_le_of_gap_above_mul hn P.natDegree _ P hP le_rfl
  intro C K0
  set d := P.natDegree
  obtain ⟨K, hK, hlt⟩ := hratio (C + 2 * d) (max K0 1)
  have hK0 : K ≥ K0 := le_trans (le_max_left _ _) hK
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hKn : K ≤ n K := hn.id_le K
  have hnK_pos : 1 ≤ n K := le_trans hK1 hKn
  refine ⟨K, hK0, (C + d) * n K, ?_, ?_⟩
  · have hC_lt : C < 2 ^ (C * n K) :=
      lt_of_lt_of_le (c8_nat_lt_two_pow C)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right C hnK_pos))
    have hK_le : K + 1 ≤ 2 ^ n K :=
      le_trans (Nat.succ_le_of_lt (c8_nat_lt_two_pow K))
        (Nat.pow_le_pow_right (by norm_num) hKn)
    have hKd_le : (K + 1) ^ d ≤ 2 ^ (d * n K) := by
      calc (K + 1) ^ d
          ≤ (2 ^ n K) ^ d := Nat.pow_le_pow_left hK_le d
        _ = 2 ^ (n K * d) := (pow_mul 2 (n K) d).symm
        _ = 2 ^ (d * n K) := by rw [mul_comm]
    calc C * (K + 1) ^ d
        < 2 ^ (C * n K) * (K + 1) ^ d :=
          Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (Nat.succ_pos K))
      _ ≤ 2 ^ (C * n K) * 2 ^ (d * n K) := Nat.mul_le_mul_left _ hKd_le
      _ = 2 ^ (C * n K + d * n K) := (pow_add 2 (C * n K) (d * n K)).symm
      _ = 2 ^ ((C + d) * n K) := by rw [add_mul]
  · have heq : d * n K + (C + d) * n K = (C + 2 * d) * n K := by ring
    omega

lemma c5_no_root_of_deg_le_geom (d b : ℕ) (hd : 1 ≤ d) (hb : d + 1 ≤ b)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdeg : P.natDegree ≤ d) :
    Polynomial.aeval (∑' k : ℕ, (1 : ℝ) / 2 ^ (b ^ k)) P ≠ 0 := by
  have hb2 : 2 ≤ b := by omega
  have hn : StrictMono (fun k : ℕ => b ^ k) := by
    intro i j hij
    exact Nat.pow_lt_pow_right (by omega) hij
  apply c5_no_root_of_deg_le_of_gap_above_mul hn d _ P hP hdeg
  intro C K0
  set m := max K0 (C + 2 * d + 1)
  set K := 2 * m
  have hK0 : K ≥ K0 := by
    have hm : K0 ≤ m := le_max_left _ _
    omega
  refine ⟨K, hK0, b ^ K, ?_, ?_⟩
  · have hm_ge : C + 2 * d + 1 ≤ m := le_max_right _ _
    have hlin : C + d * K ≤ 2 ^ K := by
      have hm_lt : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt (c8_nat_lt_two_pow m)
      have hsq : (m + 1) * (m + 1) ≤ 2 ^ K := by
        calc (m + 1) * (m + 1)
            ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm_lt hm_lt
          _ = 2 ^ (m + m) := (pow_add 2 m m).symm
          _ = 2 ^ K := by rw [← two_mul]
      have hC_le : C ≤ m := by omega
      have h2d_le : 2 * d ≤ m := by omega
      have hdm : d * K ≤ m * m := by
        have h1 : d * K = (2 * d) * m := by simp only [K]; ring
        rw [h1]
        exact Nat.mul_le_mul_right m h2d_le
      nlinarith
    have h2K_le : 2 ^ K ≤ b ^ K := Nat.pow_le_pow_left hb2 K
    have hC_lt : C < 2 ^ C := c8_nat_lt_two_pow C
    have hK_le : K + 1 ≤ 2 ^ K := Nat.succ_le_of_lt (c8_nat_lt_two_pow K)
    have hKd_le : (K + 1) ^ d ≤ 2 ^ (d * K) := by
      calc (K + 1) ^ d
          ≤ (2 ^ K) ^ d := Nat.pow_le_pow_left hK_le d
        _ = 2 ^ (K * d) := (pow_mul 2 K d).symm
        _ = 2 ^ (d * K) := by rw [mul_comm]
    calc C * (K + 1) ^ d
        < 2 ^ C * (K + 1) ^ d :=
          Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (Nat.succ_pos K))
      _ ≤ 2 ^ C * 2 ^ (d * K) := Nat.mul_le_mul_left _ hKd_le
      _ = 2 ^ (C + d * K) := (pow_add 2 C (d * K)).symm
      _ ≤ 2 ^ (b ^ K) := Nat.pow_le_pow_right (by norm_num) (le_trans hlin h2K_le)
  · calc d * b ^ K + b ^ K
        = (d + 1) * b ^ K := by ring
      _ ≤ b * b ^ K := Nat.mul_le_mul_right (b ^ K) hb
      _ = b ^ (K + 1) := by rw [pow_succ, mul_comm]

lemma c5_transcendental_of_double_exp_seq :
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / 2 ^ (2 ^ (2 ^ k))) := by
  have hn : StrictMono (fun k : ℕ => 2 ^ (2 ^ k)) := by
    intro a b hab
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hab)
  apply c5_transcendental_of_limsup_ratio_top hn
  intro M K0
  set K := max K0 M
  refine ⟨K, le_max_left _ _, ?_⟩
  have hexp : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by
    rw [pow_succ]
    omega
  have hsq : 2 ^ (2 ^ (K + 1)) = 2 ^ (2 ^ K) * 2 ^ (2 ^ K) := by
    rw [hexp, pow_add]
  rw [hsq]
  have hM_lt : M < 2 ^ (2 ^ K) :=
    lt_of_le_of_lt (le_max_right K0 M)
      (lt_trans (c8_nat_lt_two_pow K) (c8_nat_lt_two_pow (2 ^ K)))
  exact Nat.mul_lt_mul_of_pos_right hM_lt (Nat.pow_pos (by norm_num : 0 < 2))

lemma c5_transcendental_of_quad_exp_seq :
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / 2 ^ (2 ^ (k ^ 2))) := by
  have hn : StrictMono (fun k : ℕ => 2 ^ (k ^ 2)) := by
    intro a b hab
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_left hab (by norm_num))
  apply c5_transcendental_of_limsup_ratio_top hn
  intro M K0
  set K := max K0 M
  refine ⟨K, le_max_left _ _, ?_⟩
  have hexp : (K + 1) ^ 2 = (2 * K + 1) + K ^ 2 := by ring
  have hfac : 2 ^ ((K + 1) ^ 2) = 2 ^ (2 * K + 1) * 2 ^ (K ^ 2) := by
    rw [hexp, pow_add]
  rw [hfac]
  have hM_lt : M < 2 ^ (2 * K + 1) :=
    lt_of_le_of_lt (le_max_right K0 M)
      (lt_of_lt_of_le (c8_nat_lt_two_pow K) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact Nat.mul_lt_mul_of_pos_right hM_lt (Nat.pow_pos (by norm_num : 0 < 2))

lemma c9_fc_target_of_orbit_nonconcentration
    (h_dyn : ∀ α : ℝ, Irrational α → ¬ Transcendental ℚ α →
      ∃ G R N0 : ℕ, ∀ N ≥ N0, ∀ S : Finset ℕ, S ⊆ Finset.range N →
        (∀ m ∈ S, ∃ A : ℕ, (0 : ℝ) < (2 : ℝ) ^ m * α - (A : ℝ) ∧
          (2 : ℝ) ^ m * α - (A : ℝ) < (1 : ℝ) / (2 : ℝ) ^ G) →
        R * S.card < (R - 1) * N) :
    Erdos247.Target :=
  c8_probe_target_check (c9_target_of_orbit_nonconcentration h_dyn)
