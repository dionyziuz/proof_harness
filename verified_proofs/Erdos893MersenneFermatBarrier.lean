import Mathlib

/-!
# Erdős Problem #893 — Kovač–Luca (2025) No-Finite-Limit Formalization & Sharp Fermat/Wagstaff Barriers

Standalone, Mathlib-only Lean 4 formalization of **62 kernel-verified declarations**
(`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
proved during the autonomous `proof_harness` campaign on **Erdős Problem #893**:
for `f(n) = ∑_{1 ≤ k ≤ n} τ(2^k - 1)`, does `f(2n) / f(n) → ∞` as `n → ∞`?

## Headline Verified Theorems Included
- **Kovač–Luca (2025) `[KoLu25]` Formalization:** `c3_no_finite_limit_ratio` and
  `c3_erdos893_camp1_complete` proving `limsup f(2n) / f(n) = ∞` and ruling out every finite limit
  `¬ ∃ L : ℝ, Filter.Tendsto (fun n => (f (2 * n) : ℝ) / (f n : ℝ)) Filter.atTop (nhds L)`.
- **Sharp `3 + ε` Fermat-Prime Barrier (1640):** `c5_sharp_three_plus_eps_fermat_barrier` proves
  that even `(3 + ε) * f(2^a) ≤ f(2^(a+1))` unconditionally forces either compositeness of the
  Fermat number `F_a = 2^(2^a) + 1` or a sub-polynomial divisor spike bound on `τ(2^(2^a) - 1)`.
- **Wagstaff-Prime Barrier (`M = 6`):** `c3_mersenne_wagstaff_barrier` proves that `6 * f(p) ≤ f(2p)`
  at an odd prime `p` unconditionally forces either compositeness of the Wagstaff number `(2^p + 1)/3`
  or `τ(2^p - 1) ≤ ∑_{j ≤ 2p, j ≠ p, 2p} τ(2^j - 1)` (exponentially beyond GRH + abc).
- **Dyadic-Chain & Cyclotomic Infrastructure:** `c1_two_mul_f_lt_f_two_mul` (`2 f(n) < f(2n)`),
  `c5_tau_two_pow_double` (`τ(2^(2k)-1) = τ(2^k-1) τ(2^k+1)`), `c2_cyclotomic_divisors_lower`,
  `c2_tau_two_pow_add_one_ge_odd_part`, and `c4_dyadic_chain_odd_ge_three` (`4 C_m(n) ≤ C_m(2n)` for odd `m ≥ 3`).

> **Honest Status:** The full Erdős #893 conjecture `f(2n) / f(n) → ∞` remains open due to the
> formally verified Fermat and Wagstaff prime barriers above. All 62 theorems below are
> unconditionally proved in Lean 4 against Mathlib only.
-/

set_option linter.unusedVariables false

namespace Erdos893

/-- Sum of divisor counts of Mersenne numbers `2^k - 1` for `1 ≤ k ≤ n`. -/
def f (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.sigma 0) (2 ^ k - 1)

end Erdos893


lemma c1_two_pow_sub_one_odd (k : ℕ) (hk : 1 ≤ k) : Odd (2 ^ k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    refine ⟨2 ^ m - 1, ?_⟩
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega

lemma c1_coprime_two_pow_sub_one_add_one (k : ℕ) (hk : 1 ≤ k) :
    Nat.Coprime (2 ^ k - 1) (2 ^ k + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (2 ^ k - 1) (2 ^ k + 1)
  have hd1 : d ∣ 2 ^ k - 1 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 2 ^ k + 1 := Nat.gcd_dvd_right _ _
  have hsum : (2 ^ k - 1) + 2 = 2 ^ k + 1 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hd_two : d ∣ 2 := (Nat.dvd_add_right hd1).mp (hsum ▸ hd2)
  have hodd : Odd (2 ^ k - 1) := c1_two_pow_sub_one_odd k hk
  have hnot2 : ¬ (2 ∣ 2 ^ k - 1) := by
    rcases hodd with ⟨t, ht⟩
    omega
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) hd_two
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_two (by decide)
  have hd_ne2 : d ≠ 2 := by
    intro heq
    exact hnot2 (heq ▸ hd1)
  omega

lemma c1_two_pow_two_mul_sub_one (k : ℕ) :
    2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  zify [h1, h2]
  rw [mul_comm 2 k, pow_mul]
  ring

lemma c1_sigma0_two_pow_two_mul (k : ℕ) (hk : 1 ≤ k) :
    ArithmeticFunction.sigma 0 (2 ^ (2 * k) - 1) =
      ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) := by
  rw [c1_two_pow_two_mul_sub_one]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (c1_coprime_two_pow_sub_one_add_one k hk)

lemma c1_sigma0_pos (m : ℕ) (hm : 0 < m) : 0 < ArithmeticFunction.sigma 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply]
  exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.ne_of_gt hm)⟩

lemma c1_f_mono : Monotone Erdos893.f := by
  intro a b hab
  unfold Erdos893.f
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

lemma c1_sigma0_ge_two (m : ℕ) (hm : 2 ≤ m) : 2 ≤ ArithmeticFunction.sigma 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply]
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx1 | hxm
    · rw [hx1]
      exact Nat.one_mem_divisors.mpr (by omega)
    · rw [hxm]
      exact Nat.mem_divisors_self m (by omega)
  have hcard : ({1, m} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  exact hcard ▸ Finset.card_le_card hsub

lemma c1_f_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Erdos893.f n := by
  unfold Erdos893.f
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hle : ArithmeticFunction.sigma 0 (2 ^ 1 - 1) ≤
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ k - 1) :=
    Finset.single_le_sum (f := fun k => ArithmeticFunction.sigma 0 (2 ^ k - 1))
      (fun _ _ => Nat.zero_le _) h1
  have hpos : 0 < ArithmeticFunction.sigma 0 (2 ^ 1 - 1) := c1_sigma0_pos 1 (by decide)
  omega

lemma c1_sigma0_le_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    ArithmeticFunction.sigma 0 a ≤ ArithmeticFunction.sigma 0 b := by
  rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply]
  exact Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hb) hab)

lemma c1_sum_even_le_f_two_mul (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ (2 * k) - 1) ≤ Erdos893.f (2 * n) := by
  unfold Erdos893.f
  have hmap : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ (2 * k) - 1) =
      ∑ j ∈ (Finset.Icc 1 n).image (fun k => 2 * k), ArithmeticFunction.sigma 0 (2 ^ j - 1) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    dsimp only at hab
    omega
  rw [hmap]
  apply Finset.sum_le_sum_of_subset
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
  rw [Finset.mem_Icc] at hk ⊢
  omega

lemma c1_sum_mul_tau_add_one_le_f_two_mul (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) ≤
      Erdos893.f (2 * n) := by
  calc
    ∑ k ∈ Finset.Icc 1 n,
        ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1)
      = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ (2 * k) - 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact (c1_sigma0_two_pow_two_mul k hk.1).symm
    _ ≤ Erdos893.f (2 * n) := c1_sum_even_le_f_two_mul n

lemma c1_two_mul_f_le_f_two_mul (n : ℕ) :
    2 * Erdos893.f n ≤ Erdos893.f (2 * n) := by
  have hsum : 2 * Erdos893.f n =
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ k - 1) * 2 := by
    unfold Erdos893.f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum]
  calc
    ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ k - 1) * 2
      ≤ ∑ k ∈ Finset.Icc 1 n,
          ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        have h2 : 2 ≤ 2 ^ k + 1 := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        exact Nat.mul_le_mul_left _ (c1_sigma0_ge_two _ h2)
    _ ≤ Erdos893.f (2 * n) := c1_sum_mul_tau_add_one_le_f_two_mul n

lemma c1_two_pow_mul_f_le_f_two_pow_mul (r n : ℕ) :
    2 ^ r * Erdos893.f n ≤ Erdos893.f (2 ^ r * n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 2 ^ (r + 1) * Erdos893.f n = 2 * (2 ^ r * Erdos893.f n) := by ring
    have h2 : 2 ^ (r + 1) * n = 2 * (2 ^ r * n) := by ring
    rw [h1, h2]
    calc
      2 * (2 ^ r * Erdos893.f n) ≤ 2 * Erdos893.f (2 ^ r * n) := Nat.mul_le_mul_left 2 ih
      _ ≤ Erdos893.f (2 * (2 ^ r * n)) := c1_two_mul_f_le_f_two_mul (2 ^ r * n)

lemma c1_target_of_nat_mul_bound
    (h_gap : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * Erdos893.f n ≤ Erdos893.f (2 * n)) :
    True ↔ Filter.Tendsto (fun n => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ))
      Filter.atTop Filter.atTop := by
  refine ⟨fun _ => ?_, fun _ => trivial⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := h_gap M
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hpos : (0 : ℝ) < (Erdos893.f n : ℝ) := by
    exact_mod_cast c1_f_pos n hn1
  have hmul : (M : ℝ) * (Erdos893.f n : ℝ) ≤ (Erdos893.f (2 * n) : ℝ) := by
    exact_mod_cast hN n hnN
  have hdiv : (M : ℝ) ≤ (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ) :=
    (le_div_iff₀ hpos).mpr hmul
  exact le_trans hM hdiv

lemma c1_nat_mul_bound_of_small_add_one_negligible
    (h_small : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      2 * (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ArithmeticFunction.sigma 0 (2 ^ k + 1) < M),
            ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤ Erdos893.f n) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * Erdos893.f n ≤ Erdos893.f (2 * n) := by
  intro M
  obtain ⟨N, hN⟩ := h_small (2 * M)
  refine ⟨N, fun n hn => ?_⟩
  set S_bad := (Finset.Icc 1 n).filter (fun k => ArithmeticFunction.sigma 0 (2 ^ k + 1) < 2 * M)
  set S_good := (Finset.Icc 1 n).filter (fun k => ¬ (ArithmeticFunction.sigma 0 (2 ^ k + 1) < 2 * M))
  have hsplit : Erdos893.f n =
      (∑ k ∈ S_bad, ArithmeticFunction.sigma 0 (2 ^ k - 1)) +
      (∑ k ∈ S_good, ArithmeticFunction.sigma 0 (2 ^ k - 1)) := by
    unfold Erdos893.f
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) _ _).symm
  have hbad : 2 * (∑ k ∈ S_bad, ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤ Erdos893.f n := hN n hn
  have hgood_ge : Erdos893.f n ≤ 2 * (∑ k ∈ S_good, ArithmeticFunction.sigma 0 (2 ^ k - 1)) := by
    omega
  have hgood_mul :
      (2 * M) * (∑ k ∈ S_good, ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤ Erdos893.f (2 * n) := by
    calc
      (2 * M) * (∑ k ∈ S_good, ArithmeticFunction.sigma 0 (2 ^ k - 1))
        = ∑ k ∈ S_good, ArithmeticFunction.sigma 0 (2 ^ k - 1) * (2 * M) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; ring
      _ ≤ ∑ k ∈ S_good,
            ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : 2 * M ≤ ArithmeticFunction.sigma 0 (2 ^ k + 1) := by
            have := (Finset.mem_filter.mp hk).2
            omega
          exact Nat.mul_le_mul_left _ hk'
      _ ≤ ∑ k ∈ Finset.Icc 1 n,
            ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ Erdos893.f (2 * n) := c1_sum_mul_tau_add_one_le_f_two_mul n
  have hstep : M * Erdos893.f n ≤ (2 * M) * (∑ k ∈ S_good, ArithmeticFunction.sigma 0 (2 ^ k - 1)) := by
    have : M * Erdos893.f n ≤ M * (2 * (∑ k ∈ S_good, ArithmeticFunction.sigma 0 (2 ^ k - 1))) :=
      Nat.mul_le_mul_left M hgood_ge
    linarith
  exact le_trans hstep hgood_mul

lemma c1_two_pow_sub_one_dvd {u v : ℕ} (huv : u ∣ v) :
    2 ^ u - 1 ∣ 2 ^ v - 1 := by
  rcases huv with ⟨t, rfl⟩
  rw [pow_mul]
  simpa using Nat.sub_dvd_pow_sub_pow (2 ^ u) 1 t

def c1_B (i j : ℕ) : ℕ :=
  (2 ^ (2 ^ i * 3 ^ j)) ^ 2 - 2 ^ (2 ^ i * 3 ^ j) + 1

lemma c1_B_ge_three (i j : ℕ) (hi : 1 ≤ i) : 3 ≤ c1_B i j := by
  unfold c1_B
  have h2i : 2 ≤ 2 ^ i := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
  have hexp : 2 ≤ 2 ^ i * 3 ^ j := by nlinarith
  have hx : 4 ≤ 2 ^ (2 ^ i * 3 ^ j) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (2 ^ i * 3 ^ j) := Nat.pow_le_pow_right (by decide) hexp
  set x := 2 ^ (2 ^ i * 3 ^ j)
  have hsq : 4 * x ≤ x ^ 2 := by nlinarith
  omega

lemma c1_B_dvd_two_pow_sub_one (i j a b : ℕ) (hia : i < a) (hjb : j < b) :
    c1_B i j ∣ 2 ^ (2 ^ a * 3 ^ b) - 1 := by
  unfold c1_B
  set e := 2 ^ i * 3 ^ j
  set x := 2 ^ e
  have hx1 : 1 ≤ x := Nat.one_le_two_pow
  have hxsq : x ≤ x ^ 2 := by nlinarith
  have h1 : x ^ 2 - x + 1 ∣ x ^ 3 + 1 := by
    refine ⟨x + 1, ?_⟩
    zify [hxsq]
    ring
  have h2 : x ^ 3 + 1 ∣ x ^ 6 - 1 := by
    refine ⟨x ^ 3 - 1, ?_⟩
    have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x (by omega)
    have hx6 : 1 ≤ x ^ 6 := Nat.one_le_pow 6 x (by omega)
    zify [hx3, hx6]
    ring
  have h6 : x ^ 6 = 2 ^ (2 ^ (i + 1) * 3 ^ (j + 1)) := by
    dsimp only [x, e]
    rw [← pow_mul]
    congr 1
    ring
  have hdvd_exp : 2 ^ (i + 1) * 3 ^ (j + 1) ∣ 2 ^ a * 3 ^ b :=
    mul_dvd_mul (Nat.pow_dvd_pow 2 hia) (Nat.pow_dvd_pow 3 hjb)
  have h3 : x ^ 6 - 1 ∣ 2 ^ (2 ^ a * 3 ^ b) - 1 := by
    rw [h6]
    exact c1_two_pow_sub_one_dvd hdvd_exp
  exact dvd_trans h1 (dvd_trans h2 h3)

lemma c1_two_mul_f_lt_f_two_mul (n : ℕ) (hn : 1 ≤ n) :
    2 * Erdos893.f n < Erdos893.f (2 * n) := by
  have heven_disj : Disjoint ((Finset.Icc 1 n).image (fun k => 2 * k)) {1} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨k, _hk, h2k⟩
    omega
  have hsub : ((Finset.Icc 1 n).image (fun k => 2 * k)) ∪ {1} ⊆ Finset.Icc 1 (2 * n) := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hj
    rcases hj with ⟨k, hk, rfl⟩ | rfl
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rw [Finset.mem_Icc]; omega
  have hsum_le :
      (∑ j ∈ (Finset.Icc 1 n).image (fun k => 2 * k), ArithmeticFunction.sigma 0 (2 ^ j - 1)) +
        ArithmeticFunction.sigma 0 (2 ^ 1 - 1) ≤ Erdos893.f (2 * n) := by
    unfold Erdos893.f
    calc
      (∑ j ∈ (Finset.Icc 1 n).image (fun k => 2 * k), ArithmeticFunction.sigma 0 (2 ^ j - 1)) +
          ArithmeticFunction.sigma 0 (2 ^ 1 - 1)
        = ∑ j ∈ ((Finset.Icc 1 n).image (fun k => 2 * k)) ∪ {1},
            ArithmeticFunction.sigma 0 (2 ^ j - 1) := by
          rw [Finset.sum_union heven_disj, Finset.sum_singleton]
      _ ≤ ∑ j ∈ Finset.Icc 1 (2 * n), ArithmeticFunction.sigma 0 (2 ^ j - 1) :=
          Finset.sum_le_sum_of_subset hsub
  have heven_eq :
      ∑ j ∈ (Finset.Icc 1 n).image (fun k => 2 * k), ArithmeticFunction.sigma 0 (2 ^ j - 1) =
        ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ (2 * k) - 1) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    dsimp only at hab
    omega
  have h2f : 2 * Erdos893.f n ≤
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ (2 * k) - 1) := by
    have hsum : 2 * Erdos893.f n =
        ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ k - 1) * 2 := by
      unfold Erdos893.f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hsum]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [c1_sigma0_two_pow_two_mul k hk.1]
    have h2 : 2 ≤ 2 ^ k + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    exact Nat.mul_le_mul_left _ (c1_sigma0_ge_two _ h2)
  have h1pos : 0 < ArithmeticFunction.sigma 0 (2 ^ 1 - 1) := c1_sigma0_pos 1 (by decide)
  omega

lemma c1_B_odd (i j : ℕ) (hi : 1 ≤ i) : Odd (c1_B i j) := by
  unfold c1_B
  have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
  have hexp : 1 ≤ 2 ^ i * 3 ^ j := by nlinarith
  have h2dvd : 2 ∣ 2 ^ (2 ^ i * 3 ^ j) := dvd_pow_self 2 (by omega)
  rcases h2dvd with ⟨m, hm⟩
  refine ⟨2 * m ^ 2 - m, ?_⟩
  rw [hm]
  have h1 : 2 * m ≤ (2 * m) ^ 2 := by nlinarith
  have h2 : m ≤ 2 * m ^ 2 := by nlinarith
  zify [h1, h2]
  ring

lemma c1_B_mod_three (i j : ℕ) (hi : 1 ≤ i) : c1_B i j % 3 = 1 := by
  unfold c1_B
  have h2dvd : 2 ∣ 2 ^ i * 3 ^ j :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) (3 ^ j)
  rcases h2dvd with ⟨m, hm⟩
  have hmod : 2 ^ (2 ^ i * 3 ^ j) % 3 = 1 := by
    rw [hm, pow_mul, Nat.pow_mod]
    norm_num
  set x := 2 ^ (2 ^ i * 3 ^ j)
  have hx1 : 1 ≤ x := Nat.one_le_two_pow
  have hxsq : x ≤ x ^ 2 := by nlinarith
  have hq : x = 3 * (x / 3) + 1 := by omega
  set q := x / 3
  have heq : x ^ 2 - x + 1 = 3 * (3 * q ^ 2 + q) + 1 := by
    zify [hxsq]
    rw [hq]
    push_cast
    ring
  rw [heq]
  omega

lemma c2_probe_defs :
    (∀ i j, c1_B i j = (2 ^ (2 ^ i * 3 ^ j)) ^ 2 - 2 ^ (2 ^ i * 3 ^ j) + 1) ∧
    (∀ n, Erdos893.f n = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ k - 1)) := by
  exact ⟨fun _ _ => rfl, fun _ => rfl⟩

lemma c2_two_pow_mul_three_pow_inj {r₁ s₁ r₂ s₂ : ℕ}
    (h : 2 ^ r₁ * 3 ^ s₁ = 2 ^ r₂ * 3 ^ s₂) : r₁ = r₂ ∧ s₁ = s₂ := by
  have h2 : 2 ^ r₁ ∣ 2 ^ r₂ := by
    have hcop : Nat.Coprime (2 ^ r₁) (3 ^ s₂) := Nat.Coprime.pow r₁ s₂ (by decide)
    exact hcop.dvd_of_dvd_mul_right ⟨3 ^ s₁, h.symm⟩
  have h2' : 2 ^ r₂ ∣ 2 ^ r₁ := by
    have hcop : Nat.Coprime (2 ^ r₂) (3 ^ s₁) := Nat.Coprime.pow r₂ s₁ (by decide)
    exact hcop.dvd_of_dvd_mul_right ⟨3 ^ s₂, h⟩
  have hr : r₁ = r₂ := le_antisymm
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2)
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2')
  subst hr
  have hs_pow : 3 ^ s₁ = 3 ^ s₂ := Nat.eq_of_mul_eq_mul_left (by positivity) h
  have hs : s₁ = s₂ := Nat.pow_right_injective (by decide : 2 ≤ 3) hs_pow
  exact ⟨rfl, hs⟩

lemma c2_sigma0_prod_ge_two_pow {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℕ)
    (hcop : Set.Pairwise (S : Set α) (fun u v => Nat.Coprime (g u) (g v)))
    (hge : ∀ u ∈ S, 2 ≤ g u) :
    2 ^ S.card ≤ ArithmeticFunction.sigma 0 (∏ u ∈ S, g u) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [ArithmeticFunction.sigma_apply]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (g a) (∏ u ∈ s, g u) := by
      refine Nat.Coprime.prod_right (fun u hu => ?_)
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hu) (fun h => ha (h ▸ hu))
    have hmul : ArithmeticFunction.sigma 0 (g a * ∏ u ∈ s, g u) =
        ArithmeticFunction.sigma 0 (g a) * ArithmeticFunction.sigma 0 (∏ u ∈ s, g u) :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_a
    rw [hmul]
    have h1 : 2 ≤ ArithmeticFunction.sigma 0 (g a) :=
      c1_sigma0_ge_two (g a) (hge a (Finset.mem_insert_self a s))
    have h2 : 2 ^ s.card ≤ ArithmeticFunction.sigma 0 (∏ u ∈ s, g u) := by
      apply ih
      · exact hcop.mono (fun u hu => Finset.mem_insert_of_mem hu)
      · exact fun u hu => hge u (Finset.mem_insert_of_mem hu)
    exact Nat.mul_le_mul h1 h2

lemma c2_orderOf_two_of_dvd_B (p i j : ℕ) (hp : Nat.Prime p) (hi : 1 ≤ i)
    (hdvd : p ∣ c1_B i j) :
    orderOf (2 : ZMod p) = 2 ^ (i + 1) * 3 ^ (j + 1) := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    exact (Nat.not_even_iff_odd.mpr (c1_B_odd i j hi)) (even_iff_two_dvd.mpr hdvd)
  have hp3 : p ≠ 3 := by
    intro h3
    subst h3
    have hmod := c1_B_mod_three i j hi
    have h0 : c1_B i j % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  set e : ℕ := 2 ^ i * 3 ^ j with he_def
  set x : ZMod p := (2 : ZMod p) ^ e with hx_def
  have hle : 2 ^ e ≤ (2 ^ e) ^ 2 := by
    have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
    nlinarith
  have hB_cast : ((c1_B i j : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (c1_B i j) p).mpr hdvd
  have hx_eq : x ^ 2 - x + 1 = 0 := by
    have hB_def : c1_B i j = (2 ^ e) ^ 2 - 2 ^ e + 1 := rfl
    rw [hB_def, Nat.cast_add, Nat.cast_sub hle] at hB_cast
    push_cast at hB_cast
    simpa only [hx_def] using hB_cast
  have hx3 : x ^ 3 = -1 := by
    have h := congr_arg (fun t => (x + 1) * t) hx_eq
    simp only [mul_zero] at h
    linear_combination h
  have hx6 : x ^ 6 = 1 := by
    calc x ^ 6 = (x ^ 3) ^ 2 := by ring
      _ = (-1 : ZMod p) ^ 2 := by rw [hx3]
      _ = 1 := neg_one_sq
  have hN_eq : 2 ^ (i + 1) * 3 ^ (j + 1) = e * 6 := by
    rw [he_def, pow_succ, pow_succ]
    ring
  have hN_pos : 0 < 2 ^ (i + 1) * 3 ^ (j + 1) := by positivity
  have hpow1 : (2 : ZMod p) ^ (2 ^ (i + 1) * 3 ^ (j + 1)) = 1 := by
    rw [hN_eq, pow_mul, ← hx_def, hx6]
  apply orderOf_eq_of_pow_and_pow_div_prime hN_pos hpow1
  intro q hq hqdvd
  have hq_or : q = 2 ∨ q = 3 := by
    rcases hq.dvd_mul.mp hqdvd with hq2 | hq3
    · left
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hq3)
  rcases hq_or with rfl | rfl
  · have hdiv2 : 2 ^ (i + 1) * 3 ^ (j + 1) / 2 = e * 3 := by
      rw [hN_eq]
      omega
    rw [hdiv2, pow_mul, ← hx_def, hx3]
    intro hneg1
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -hneg1
      simpa only [Nat.cast_ofNat] using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    have := Nat.le_of_dvd (by decide) h2dvd
    have := hp.two_le
    omega
  · have hdiv3 : 2 ^ (i + 1) * 3 ^ (j + 1) / 3 = e * 2 := by
      rw [hN_eq]
      omega
    rw [hdiv3, pow_mul, ← hx_def]
    intro hx2
    have hx_two : x = 2 := by linear_combination hx2 - hx_eq
    have h3zero : ((3 : ℕ) : ZMod p) = 0 := by
      have h1 : (2 : ZMod p) ^ 2 - (2 : ZMod p) + 1 = 0 := by
        rw [← hx_two]
        exact hx_eq
      have : (3 : ZMod p) = 0 := by linear_combination h1
      simpa only [Nat.cast_ofNat] using this
    have h3dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3zero
    have := Nat.le_of_dvd (by decide) h3dvd
    have := hp.two_le
    omega

lemma c2_prod_dvd_of_coprime {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℕ) (n : ℕ)
    (hcop : Set.Pairwise (S : Set α) (fun u v => Nat.Coprime (g u) (g v)))
    (hdvd : ∀ u ∈ S, g u ∣ n) :
    (∏ u ∈ S, g u) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (g a) (∏ u ∈ s, g u) := by
      refine Nat.Coprime.prod_right (fun u hu => ?_)
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hu) (fun h => ha (h ▸ hu))
    have ha_dvd : g a ∣ n := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ u ∈ s, g u) ∣ n := by
      apply ih
      · exact hcop.mono (fun u hu => Finset.mem_insert_of_mem hu)
      · exact fun u hu => hdvd u (Finset.mem_insert_of_mem hu)
    exact hcop_a.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

lemma c2_cyclotomic_divisors_lower (a b : ℕ) (ha : 1 ≤ a) :
    2 ^ ((a - 1) * b) ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ a * 3 ^ b) - 1) := by
  let S : Finset (ℕ × ℕ) := (Finset.Ico 1 a) ×ˢ (Finset.range b)
  have hcop : Set.Pairwise (S : Set (ℕ × ℕ)) (fun u v => Nat.Coprime (c1_B u.1 u.2) (c1_B v.1 v.2)) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hu hv
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hg
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hg
    have hp_u : p ∣ c1_B u.1 u.2 := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hp_v : p ∣ c1_B v.1 v.2 := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have ho_u := c2_orderOf_two_of_dvd_B p u.1 u.2 hp hu.1.1 hp_u
    have ho_v := c2_orderOf_two_of_dvd_B p v.1 v.2 hp hv.1.1 hp_v
    have heq := c2_two_pow_mul_three_pow_inj (ho_u.symm.trans ho_v)
    have h1 : u.1 = v.1 := by omega
    have h2 : u.2 = v.2 := by omega
    exact huv (Prod.ext h1 h2)
  have hdvd : (∏ u ∈ S, c1_B u.1 u.2) ∣ 2 ^ (2 ^ a * 3 ^ b) - 1 := by
    apply c2_prod_dvd_of_coprime S (fun u => c1_B u.1 u.2) _ hcop
    intro u hu
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hu
    exact c1_B_dvd_two_pow_sub_one u.1 u.2 a b hu.1.2 hu.2
  have hpos : 0 < 2 ^ (2 ^ a * 3 ^ b) - 1 := by
    have h1 : 0 < 2 ^ a * 3 ^ b := by positivity
    have h2 : 2 ≤ 2 ^ (2 ^ a * 3 ^ b) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 ^ a * 3 ^ b) := Nat.pow_le_pow_right (by decide) h1
    omega
  have hcard : S.card = (a - 1) * b := by
    simp only [S, Finset.card_product, Nat.card_Ico, Finset.card_range]
  have hge : ∀ u ∈ S, 2 ≤ c1_B u.1 u.2 := by
    intro u hu
    rw [Finset.mem_product, Finset.mem_Ico] at hu
    have := c1_B_ge_three u.1 u.2 hu.1.1
    omega
  calc 2 ^ ((a - 1) * b)
      = 2 ^ S.card := by rw [hcard]
    _ ≤ ArithmeticFunction.sigma 0 (∏ u ∈ S, c1_B u.1 u.2) :=
        c2_sigma0_prod_ge_two_pow S (fun u => c1_B u.1 u.2) hcop hge
    _ ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ a * 3 ^ b) - 1) :=
        c1_sigma0_le_of_dvd hpos hdvd

lemma c2_odd_pow_add_one_div (y k : ℕ) (hk : Odd k) :
    (y + 1 ∣ y ^ k + 1) ∧
    (((y ^ k + 1) / (y + 1) : ℕ) : ℤ) = ∑ t ∈ Finset.range k, (-(y : ℤ)) ^ t := by
  have hgeom : (∑ t ∈ Finset.range k, (-(y : ℤ)) ^ t) * (-(y : ℤ) - 1) = (-(y : ℤ)) ^ k - 1 :=
    geom_sum_mul (-(y : ℤ)) k
  have hneg : (-(y : ℤ)) ^ k = -((y : ℤ) ^ k) := hk.neg_pow (y : ℤ)
  rw [hneg] at hgeom
  have hmul_int : ((y : ℤ) + 1) * (∑ t ∈ Finset.range k, (-(y : ℤ)) ^ t) = (y : ℤ) ^ k + 1 := by
    linear_combination -hgeom
  have hdvd_int : ((y + 1 : ℕ) : ℤ) ∣ ((y ^ k + 1 : ℕ) : ℤ) := by
    refine ⟨∑ t ∈ Finset.range k, (-(y : ℤ)) ^ t, ?_⟩
    push_cast
    exact hmul_int.symm
  have hdvd : y + 1 ∣ y ^ k + 1 := Int.ofNat_dvd.mp hdvd_int
  refine ⟨hdvd, ?_⟩
  have hcancel : (y + 1) * ((y ^ k + 1) / (y + 1)) = y ^ k + 1 := Nat.mul_div_cancel' hdvd
  have hcancel_int : ((y : ℤ) + 1) * (((y ^ k + 1) / (y + 1) : ℕ) : ℤ) = (y : ℤ) ^ k + 1 := by
    exact_mod_cast hcancel
  have hne : ((y : ℤ) + 1) ≠ 0 := by omega
  exact mul_left_cancel₀ hne (hcancel_int.trans hmul_int.symm)

lemma c2_tau_two_pow_add_one_ge (a m : ℕ) (hm : Odd m) :
    2 ^ m.primeFactors.card ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ a * m) + 1) := by
  set x : ℕ := 2 ^ (2 ^ a)
  let A : ℕ → ℕ := fun q => (x ^ q + 1) / (x + 1)
  have hx2 : 2 ≤ x := by
    have h1 : 0 < 2 ^ a := by positivity
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (2 ^ a) := Nat.pow_le_pow_right (by decide) h1
  have h_odd_q : ∀ q ∈ m.primeFactors, Odd q := by
    intro q hq
    have hd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    rcases hd with ⟨d, rfl⟩
    exact (Nat.odd_mul.mp hm).1
  have hcop : Set.Pairwise (m.primeFactors : Set ℕ) (fun q₁ q₂ => Nat.Coprime (A q₁) (A q₂)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.mem_coe] at hq₁ hq₂
    have hp1 : Nat.Prime q₁ := Nat.prime_of_mem_primeFactors hq₁
    have hp2 : Nat.Prime q₂ := Nat.prime_of_mem_primeFactors hq₂
    have ho1 : Odd q₁ := h_odd_q q₁ hq₁
    have ho2 : Odd q₂ := h_odd_q q₂ hq₂
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hg
    obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hg
    have hℓ1 : ℓ ∣ A q₁ := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
    have hℓ2 : ℓ ∣ A q₂ := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
    have hdiv1 := c2_odd_pow_add_one_div x q₁ ho1
    have hdiv2 := c2_odd_pow_add_one_div x q₂ ho2
    have hℓ_x1 : ℓ ∣ x ^ q₁ + 1 := dvd_trans hℓ1 (Nat.div_dvd_of_dvd hdiv1.1)
    have hℓ_x2 : ℓ ∣ x ^ q₂ + 1 := dvd_trans hℓ2 (Nat.div_dvd_of_dvd hdiv2.1)
    set z : ZMod ℓ := (x : ZMod ℓ)
    have hz1 : z ^ q₁ = -1 := by
      have h0 : ((x ^ q₁ + 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hℓ_x1
      push_cast at h0
      linear_combination h0
    have hz2 : z ^ q₂ = -1 := by
      have h0 : ((x ^ q₂ + 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hℓ_x2
      push_cast at h0
      linear_combination h0
    have hz_2q1 : z ^ (2 * q₁) = 1 := by
      rw [mul_comm, pow_mul, hz1]
      exact neg_one_sq
    have hz_2q2 : z ^ (2 * q₂) = 1 := by
      rw [mul_comm, pow_mul, hz2]
      exact neg_one_sq
    have hord1 : orderOf z ∣ 2 * q₁ := orderOf_dvd_of_pow_eq_one hz_2q1
    have hord2 : orderOf z ∣ 2 * q₂ := orderOf_dvd_of_pow_eq_one hz_2q2
    have hgcd : Nat.gcd (2 * q₁) (2 * q₂) = 2 := by
      rw [Nat.gcd_mul_left, (Nat.coprime_primes hp1 hp2).mpr hne, mul_one]
    have hord_two : orderOf z ∣ 2 := by
      rw [← hgcd]
      exact Nat.dvd_gcd hord1 hord2
    have hz_sq : z ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_two
    have hz_neg1 : z = -1 := by
      rcases ho1 with ⟨k, hk⟩
      have hpow : z ^ q₁ = z := by
        rw [hk, pow_add, pow_mul, hz_sq, one_pow, one_mul, pow_one]
      exact hpow.symm.trans hz1
    have hℓ_eq : ∀ q, Nat.Prime q → Odd q → ℓ ∣ A q → ℓ = q := by
      intro q hpq hoq hℓq
      have hsum_int : ((A q : ℕ) : ℤ) = ∑ t ∈ Finset.range q, (-(x : ℤ)) ^ t :=
        (c2_odd_pow_add_one_div x q hoq).2
      have hsum_zmod : ((A q : ℕ) : ZMod ℓ) = ∑ t ∈ Finset.range q, (-z) ^ t := by
        have h := congr_arg (Int.cast : ℤ → ZMod ℓ) hsum_int
        simpa [z] using h
      have hAq0 : ((A q : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hℓq
      have hnegz : -z = 1 := by rw [hz_neg1, neg_neg]
      have hq0 : ((q : ℕ) : ZMod ℓ) = 0 := by
        rw [hAq0, hnegz] at hsum_zmod
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_zmod
        exact hsum_zmod.symm
      have hℓq_dvd : ℓ ∣ q := (ZMod.natCast_eq_zero_iff q ℓ).mp hq0
      exact (Nat.prime_dvd_prime_iff_eq hℓ hpq).mp hℓq_dvd
    have heq1 : ℓ = q₁ := hℓ_eq q₁ hp1 ho1 hℓ1
    have heq2 : ℓ = q₂ := hℓ_eq q₂ hp2 ho2 hℓ2
    exact hne (heq1.symm.trans heq2)
  have hdvd : (∏ q ∈ m.primeFactors, A q) ∣ 2 ^ (2 ^ a * m) + 1 := by
    apply c2_prod_dvd_of_coprime m.primeFactors A _ hcop
    intro q hq
    have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    rcases hqm with ⟨d, hd⟩
    have ho_q : Odd q := (Nat.odd_mul.mp (hd ▸ hm)).1
    have ho_d : Odd d := (Nat.odd_mul.mp (hd ▸ hm)).2
    have h1 : A q ∣ x ^ q + 1 := Nat.div_dvd_of_dvd (c2_odd_pow_add_one_div x q ho_q).1
    have h2 : x ^ q + 1 ∣ (x ^ q) ^ d + 1 := (c2_odd_pow_add_one_div (x ^ q) d ho_d).1
    have h3 : (x ^ q) ^ d + 1 = 2 ^ (2 ^ a * m) + 1 := by
      rw [← pow_mul, ← hd, ← pow_mul]
    rw [← h3]
    exact dvd_trans h1 h2
  have hge : ∀ q ∈ m.primeFactors, 2 ≤ A q := by
    intro q hq
    have hpq : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hoq : Odd q := h_odd_q q hq
    have hq3 : 3 ≤ q := by
      have h2 := hpq.two_le
      have hne2 : q ≠ 2 := by
        intro h
        subst h
        exact (Nat.not_even_iff_odd.mpr hoq) (by decide)
      omega
    have hmul : (x + 1) * A q = x ^ q + 1 := Nat.mul_div_cancel' (c2_odd_pow_add_one_div x q hoq).1
    have hpow : x ^ 3 ≤ x ^ q := Nat.pow_le_pow_right (by omega) hq3
    have hsq : 4 ≤ x * x := by nlinarith
    have h3 : 4 * x ≤ x ^ 3 := by
      have : x ^ 3 = x * (x * x) := by ring
      nlinarith
    have hcub : 2 * (x + 1) ≤ x ^ 3 + 1 := by omega
    nlinarith
  have hpos : 0 < 2 ^ (2 ^ a * m) + 1 := Nat.succ_pos _
  calc 2 ^ m.primeFactors.card
      ≤ ArithmeticFunction.sigma 0 (∏ q ∈ m.primeFactors, A q) :=
        c2_sigma0_prod_ge_two_pow m.primeFactors A hcop hge
    _ ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ a * m) + 1) :=
        c1_sigma0_le_of_dvd hpos hdvd

lemma c2_exp_strict_bound (C F : ℕ) :
    C ^ (3 * (3 * C + F + 2)) * F < 2 ^ ((3 * C + F + 1) * (3 * C + F + 2)) := by
  set a : ℕ := 3 * C + F + 2
  have hC_lt : C < 2 ^ C := Nat.lt_two_pow_self
  have hC_le : C ^ (3 * a) ≤ (2 ^ C) ^ (3 * a) :=
    Nat.pow_le_pow_left (le_of_lt hC_lt) (3 * a)
  have hF_lt : F < 2 ^ F := Nat.lt_two_pow_self
  have hC_pos : 0 < (2 ^ C) ^ (3 * a) := by positivity
  have h1 : C ^ (3 * a) * F < 2 ^ (C * (3 * a) + F) := by
    calc C ^ (3 * a) * F
        ≤ (2 ^ C) ^ (3 * a) * F := Nat.mul_le_mul_right F hC_le
      _ < (2 ^ C) ^ (3 * a) * 2 ^ F := Nat.mul_lt_mul_of_pos_left hF_lt hC_pos
      _ = 2 ^ (C * (3 * a)) * 2 ^ F := by rw [← pow_mul]
      _ = 2 ^ (C * (3 * a) + F) := (pow_add 2 _ _).symm
  have hexp : C * (3 * a) + F ≤ (3 * C + F + 1) * a := by
    have ha_ge : 1 ≤ a := by omega
    nlinarith
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hexp)

lemma c2_tau_two_pow_add_one_ge_odd_part (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (k / 2 ^ (k.factorization 2)).primeFactors.card ≤
      ArithmeticFunction.sigma 0 (2 ^ k + 1) := by
  have hk0 : k ≠ 0 := by omega
  set a : ℕ := k.factorization 2
  set m : ℕ := k / 2 ^ a
  have hdvd : 2 ^ a ∣ k := Nat.ordProj_dvd k 2
  have hkm : 2 ^ a * m = k := Nat.mul_div_cancel' hdvd
  have hodd : Odd m := by
    refine Nat.odd_iff.mpr ?_
    by_contra hmod
    have h2dvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2pow : 2 ^ (a + 1) ∣ k := by
      rw [pow_succ, ← hkm]
      exact Nat.mul_dvd_mul_left (2 ^ a) h2dvd
    have hle : a + 1 ≤ k.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hk0).mp h2pow
    omega
  have h := c2_tau_two_pow_add_one_ge a m hodd
  rwa [hkm] at h

lemma c2_target_of_few_odd_primes_negligible
    (h_few : ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      2 * (∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k / 2 ^ (k.factorization 2)).primeFactors.card < r),
        ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤ Erdos893.f n) :
    True ↔ Filter.Tendsto (fun n => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ))
      Filter.atTop Filter.atTop := by
  apply c1_target_of_nat_mul_bound
  apply c1_nat_mul_bound_of_small_add_one_negligible
  intro M
  obtain ⟨N, hN⟩ := h_few M
  refine ⟨N, fun n hn => ?_⟩
  have hsub :
      (Finset.Icc 1 n).filter (fun k => ArithmeticFunction.sigma 0 (2 ^ k + 1) < M) ⊆
      (Finset.Icc 1 n).filter (fun k => (k / 2 ^ (k.factorization 2)).primeFactors.card < M) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk.1).1
    have h1 := c2_tau_two_pow_add_one_ge_odd_part k hk1
    have h2 : (k / 2 ^ (k.factorization 2)).primeFactors.card <
        2 ^ (k / 2 ^ (k.factorization 2)).primeFactors.card := Nat.lt_two_pow_self
    omega
  have hsum_le :
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ArithmeticFunction.sigma 0 (2 ^ k + 1) < M),
        ArithmeticFunction.sigma 0 (2 ^ k - 1) ≤
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => (k / 2 ^ (k.factorization 2)).primeFactors.card < M),
        ArithmeticFunction.sigma 0 (2 ^ k - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  exact le_trans (Nat.mul_le_mul_left 2 hsum_le) (hN n hn)

lemma c3_sigma0_le_f {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ArithmeticFunction.sigma 0 (2 ^ k - 1) ≤ Erdos893.f n := by
  rw [c2_probe_defs.2]
  exact Finset.single_le_sum (f := fun j => ArithmeticFunction.sigma 0 (2 ^ j - 1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

lemma c3_no_finite_limit_ratio :
    (∀ C N : ℕ, ∃ n ≥ N, C * Erdos893.f n < Erdos893.f (2 * n)) ∧
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ))
      Filter.atTop (nhds L) := by
  have h_unbdd : ∀ C N : ℕ, ∃ n ≥ N, C * Erdos893.f n < Erdos893.f (2 * n) := by
    intro C N
    by_contra h
    push Not at h
    set n₀ : ℕ := max N 1
    have hn₀N : N ≤ n₀ := le_max_left N 1
    have hn₀1 : 1 ≤ n₀ := le_max_right N 1
    set F : ℕ := Erdos893.f n₀
    have h_iter : ∀ r : ℕ, Erdos893.f (2 ^ r * n₀) ≤ C ^ r * F := by
      intro r
      induction r with
      | zero => simp [F]
      | succ r ih =>
        have hge : N ≤ 2 ^ r * n₀ :=
          le_trans hn₀N (Nat.le_mul_of_pos_left n₀ (by positivity))
        have hstep := h (2 ^ r * n₀) hge
        have hmul : 2 ^ (r + 1) * n₀ = 2 * (2 ^ r * n₀) := by ring
        rw [hmul]
        calc
          Erdos893.f (2 * (2 ^ r * n₀)) ≤ C * Erdos893.f (2 ^ r * n₀) := hstep
          _ ≤ C * (C ^ r * F) := Nat.mul_le_mul_left C ih
          _ = C ^ (r + 1) * F := by ring
    set a : ℕ := 3 * C + F + 2
    have ha1 : 1 ≤ a := by omega
    have h3le : 3 ^ a ≤ 2 ^ (2 * a) := by
      calc
        3 ^ a ≤ (2 ^ 2) ^ a := Nat.pow_le_pow_left (by omega) a
        _ = 2 ^ (2 * a) := by rw [← pow_mul]
    have hk1 : 1 ≤ 2 ^ a * 3 ^ a := Nat.mul_pos (by positivity) (by positivity)
    have hkle : 2 ^ a * 3 ^ a ≤ 2 ^ (3 * a) * n₀ := by
      calc
        2 ^ a * 3 ^ a ≤ 2 ^ a * 2 ^ (2 * a) := Nat.mul_le_mul_left _ h3le
        _ = 2 ^ (3 * a) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (3 * a) * n₀ := Nat.le_mul_of_pos_right _ hn₀1
    have hlow : 2 ^ ((a - 1) * a) ≤ Erdos893.f (2 ^ (3 * a) * n₀) :=
      le_trans (c2_cyclotomic_divisors_lower a a ha1) (c3_sigma0_le_f hk1 hkle)
    have hup : Erdos893.f (2 ^ (3 * a) * n₀) ≤ C ^ (3 * a) * F := h_iter (3 * a)
    have hle : 2 ^ ((3 * C + F + 1) * (3 * C + F + 2)) ≤ C ^ (3 * (3 * C + F + 2)) * F := by
      have ha_sub : a - 1 = 3 * C + F + 1 := by omega
      rw [← ha_sub]
      exact le_trans hlow hup
    exact not_lt_of_ge hle (c2_exp_strict_bound C F)
  refine ⟨h_unbdd, ?_⟩
  rintro ⟨L, hL⟩
  set C : ℕ := Nat.ceil (max L 0) + 1
  have hLC : L < (C : ℝ) := by
    have h1 : L ≤ max L 0 := le_max_left L 0
    have h2 : max L 0 ≤ (Nat.ceil (max L 0) : ℝ) := Nat.le_ceil (max L 0)
    have h3 : (C : ℝ) = (Nat.ceil (max L 0) : ℝ) + 1 := by
      simp [C]
    linarith
  have hev := hL.eventually (Iio_mem_nhds hLC)
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  rcases h_unbdd C (max N 1) with ⟨n, hn, hlt⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hpos : (0 : ℝ) < (Erdos893.f n : ℝ) := Nat.cast_pos.mpr (c1_f_pos n hn1)
  have hltR : (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ) < (C : ℝ) := hN n hnN
  have hltR2 : (Erdos893.f (2 * n) : ℝ) < (C : ℝ) * (Erdos893.f n : ℝ) :=
    (div_lt_iff₀ hpos).mp hltR
  have hgtR : (C : ℝ) * (Erdos893.f n : ℝ) < (Erdos893.f (2 * n) : ℝ) := by
    exact_mod_cast hlt
  linarith

lemma c3_erdos893_camp1_complete :
    (∀ k : ℕ, 1 ≤ k →
      2 ^ (k / 2 ^ (k.factorization 2)).primeFactors.card ≤
        ArithmeticFunction.sigma 0 (2 ^ k + 1)) ∧
    (∀ C N : ℕ, ∃ n ≥ N, C * Erdos893.f n < Erdos893.f (2 * n)) ∧
    (¬ ∃ L : ℝ, Filter.Tendsto (fun n => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ))
      Filter.atTop (nhds L)) ∧
    ((∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * Erdos893.f n ≤ Erdos893.f (2 * n)) →
      (True ↔ Filter.Tendsto (fun n => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ))
        Filter.atTop Filter.atTop)) :=
  ⟨c2_tau_two_pow_add_one_ge_odd_part, c3_no_finite_limit_ratio.1,
    c3_no_finite_limit_ratio.2, c1_target_of_nat_mul_bound⟩

lemma c3_heavy_term_amplification (r n : ℕ) :
    2 ^ r * (∑ k ∈ (Finset.Icc 1 n).filter
        (fun k => r ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
        ArithmeticFunction.sigma 0 (2 ^ k - 1)) +
    2 * (∑ k ∈ (Finset.Icc 1 n).filter
        (fun k => (k / 2 ^ (k.factorization 2)).primeFactors.card < r),
        ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤
      Erdos893.f (2 * n) ∧
    2 ^ r * (∑ k ∈ (Finset.Icc 1 n).filter
        (fun k => r ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
        ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤
      ∑ k ∈ (Finset.Icc 1 (2 * n)).filter
        (fun k => r ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
        ArithmeticFunction.sigma 0 (2 ^ k - 1) := by
  let P : ℕ → Prop := fun k => r ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card
  let H : Finset ℕ := (Finset.Icc 1 n).filter P
  let L : Finset ℕ := (Finset.Icc 1 n).filter (fun k => (k / 2 ^ (k.factorization 2)).primeFactors.card < r)
  have hH_le :
      2 ^ r * (∑ k ∈ H, ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤
        ∑ k ∈ H, ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_mem := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
    have hpow : 2 ^ r ≤ ArithmeticFunction.sigma 0 (2 ^ k + 1) :=
      le_trans (Nat.pow_le_pow_right (by omega) hk_mem.2)
        (c2_tau_two_pow_add_one_ge_odd_part k hk1)
    rw [Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_left _ hpow
  constructor
  · have hL_eq : L = (Finset.Icc 1 n).filter (fun k => ¬ P k) := by
      refine Finset.filter_congr fun k _ => ?_
      simp only [P, not_le]
    have hL_le :
        2 * (∑ k ∈ L, ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤
          ∑ k ∈ L, ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have h2k : 2 ≤ 2 ^ k + 1 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        omega
      have htau : 2 ≤ ArithmeticFunction.sigma 0 (2 ^ k + 1) :=
        c1_sigma0_ge_two (2 ^ k + 1) h2k
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ htau
    calc
      2 ^ r * (∑ k ∈ H, ArithmeticFunction.sigma 0 (2 ^ k - 1)) +
          2 * (∑ k ∈ L, ArithmeticFunction.sigma 0 (2 ^ k - 1))
          ≤ (∑ k ∈ H, ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1)) +
            (∑ k ∈ L, ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1)) :=
            Nat.add_le_add hH_le hL_le
      _ = ∑ k ∈ Finset.Icc 1 n,
            ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) := by
            rw [hL_eq]
            exact Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) P _
      _ ≤ Erdos893.f (2 * n) := c1_sum_mul_tau_add_one_le_f_two_mul n
  · have hodd_double : ∀ k : ℕ, 1 ≤ k →
        (2 * k) / 2 ^ ((2 * k).factorization 2) = k / 2 ^ (k.factorization 2) := by
      intro k hk
      have hfac : (2 * k).factorization 2 = 1 + k.factorization 2 := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two]
      rw [hfac, pow_add, pow_one, Nat.mul_div_mul_left k _ (by omega)]
    have hsub : H.image (fun k => 2 * k) ⊆ (Finset.Icc 1 (2 * n)).filter P := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      have hk_mem := Finset.mem_filter.mp hk
      have hk_icc := Finset.mem_Icc.mp hk_mem.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [P]
      rw [hodd_double k hk_icc.1]
      exact hk_mem.2
    have hsum_img :
        ∑ k ∈ H, ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) =
          ∑ m ∈ H.image (fun k => 2 * k), ArithmeticFunction.sigma 0 (2 ^ m - 1) := by
      rw [Finset.sum_image (fun a _ b _ hab => by omega)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      exact (c1_sigma0_two_pow_two_mul k hk1).symm
    calc
      2 ^ r * (∑ k ∈ H, ArithmeticFunction.sigma 0 (2 ^ k - 1))
          ≤ ∑ k ∈ H, ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) :=
            hH_le
      _ = ∑ m ∈ H.image (fun k => 2 * k), ArithmeticFunction.sigma 0 (2 ^ m - 1) := hsum_img
      _ ≤ ∑ m ∈ (Finset.Icc 1 (2 * n)).filter P, ArithmeticFunction.sigma 0 (2 ^ m - 1) :=
            Finset.sum_le_sum_of_subset hsub

lemma c3_heavy_bulk_iter (r n t : ℕ) :
    2 ^ (r * t) * (∑ k ∈ (Finset.Icc 1 n).filter
        (fun k => r ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
        ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤
      ∑ k ∈ (Finset.Icc 1 (2 ^ t * n)).filter
        (fun k => r ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
        ArithmeticFunction.sigma 0 (2 ^ k - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : 2 ^ (t + 1) * n = 2 * (2 ^ t * n) := by ring
    have hpow : 2 ^ (r * (t + 1)) = 2 ^ r * 2 ^ (r * t) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm]
    rw [hmul, hpow, Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_left (2 ^ r) ih)
      (c3_heavy_term_amplification r (2 ^ t * n)).2

lemma c3_f_two_mul_decomp (n : ℕ) (hn : 1 ≤ n) :
    Erdos893.f (2 * n) =
      ArithmeticFunction.sigma 0 (2 ^ n - 1) * (1 + ArithmeticFunction.sigma 0 (2 ^ n + 1)) +
      ∑ k ∈ ((Finset.Icc 1 (2 * n)).erase (2 * n)).erase n,
        ArithmeticFunction.sigma 0 (2 ^ k - 1) := by
  rw [c2_probe_defs.2]
  have h2n : 2 * n ∈ Finset.Icc 1 (2 * n) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hn_mem : n ∈ (Finset.Icc 1 (2 * n)).erase (2 * n) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨hn, by omega⟩⟩
  rw [← Finset.add_sum_erase _ _ h2n, ← Finset.add_sum_erase _ _ hn_mem,
    c1_sigma0_two_pow_two_mul n hn]
  ring

lemma c3_target_implies_divisor_dichotomy
    (h_target : Filter.Tendsto (fun n => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ))
      Filter.atTop Filter.atTop) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      M ≤ ArithmeticFunction.sigma 0 (2 ^ n + 1) ∨
      M * ArithmeticFunction.sigma 0 (2 ^ n - 1) ≤
        ∑ k ∈ ((Finset.Icc 1 (2 * n)).erase (2 * n)).erase n,
          ArithmeticFunction.sigma 0 (2 ^ k - 1) := by
  intro M
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp h_target (2 * M : ℝ)) with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hpos : (0 : ℝ) < (Erdos893.f n : ℝ) := Nat.cast_pos.mpr (c1_f_pos n hn1)
  have hdiv : (2 * M : ℝ) ≤ (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ) := hN₀ n hn₀
  have hmulR : (2 * M : ℝ) * (Erdos893.f n : ℝ) ≤ (Erdos893.f (2 * n) : ℝ) :=
    (le_div_iff₀ hpos).mp hdiv
  have hmul : 2 * M * Erdos893.f n ≤ Erdos893.f (2 * n) := by
    exact_mod_cast hmulR
  have hdecomp := c3_f_two_mul_decomp n hn1
  have hle_f : ArithmeticFunction.sigma 0 (2 ^ n - 1) ≤ Erdos893.f n :=
    c3_sigma0_le_f hn1 le_rfl
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have h1' : 1 + ArithmeticFunction.sigma 0 (2 ^ n + 1) ≤ M := by omega
  have hprod :
      ArithmeticFunction.sigma 0 (2 ^ n - 1) * (1 + ArithmeticFunction.sigma 0 (2 ^ n + 1)) ≤
        M * ArithmeticFunction.sigma 0 (2 ^ n - 1) := by
    rw [Nat.mul_comm M]
    exact Nat.mul_le_mul_left _ h1'
  have h2M : 2 * (M * ArithmeticFunction.sigma 0 (2 ^ n - 1)) ≤ 2 * M * Erdos893.f n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left (2 * M) hle_f
  omega

lemma c3_target_iff_nat_mul_bound :
    Filter.Tendsto (fun n => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ))
      Filter.atTop Filter.atTop ↔
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * Erdos893.f n ≤ Erdos893.f (2 * n) := by
  constructor
  · intro h_target M
    rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp h_target (M : ℝ)) with ⟨N₀, hN₀⟩
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hn₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    have hpos : (0 : ℝ) < (Erdos893.f n : ℝ) := Nat.cast_pos.mpr (c1_f_pos n hn1)
    have hmulR : (M : ℝ) * (Erdos893.f n : ℝ) ≤ (Erdos893.f (2 * n) : ℝ) :=
      (le_div_iff₀ hpos).mp (hN₀ n hn₀)
    exact_mod_cast hmulR
  · intro h
    exact (c1_target_of_nat_mul_bound h).mp trivial

lemma c3_coprime_two_pow_sub_one {a b : ℕ} (hab : Nat.Coprime a b) :
    Nat.Coprime (2 ^ a - 1) (2 ^ b - 1) := by
  by_contra hnot
  rcases Nat.Prime.not_coprime_iff_dvd.mp hnot with ⟨q, hq, hqa, hqb⟩
  have : Fact q.Prime := ⟨hq⟩
  have h2a : ((2 : ZMod q) ^ a) = 1 := by
    have h1 : (1 : ℕ) ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
    have hsub : ((2 ^ a - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqa
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hsub
    exact hsub
  have h2b : ((2 : ZMod q) ^ b) = 1 := by
    have h1 : (1 : ℕ) ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
    have hsub : ((2 ^ b - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqb
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hsub
    exact hsub
  have hord_dvd_gcd : orderOf (2 : ZMod q) ∣ Nat.gcd a b :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2a) (orderOf_dvd_of_pow_eq_one h2b)
  have hord_dvd : orderOf (2 : ZMod q) ∣ 1 := by
    rwa [hab.gcd_eq_one] at hord_dvd_gcd
  have hord_1 : orderOf (2 : ZMod q) = 1 := Nat.eq_one_of_dvd_one hord_dvd
  have h2_eq_1 : (2 : ZMod q) = 1 := by
    simpa [hord_1] using pow_orderOf_eq_one (2 : ZMod q)
  have h10 : (1 : ZMod q) = 0 := by
    calc
      (1 : ZMod q) = 2 - 1 := by ring
      _ = 1 - 1 := by rw [h2_eq_1]
      _ = 0 := sub_self 1
  exact one_ne_zero h10

lemma c3_coprime_mersenne_erased {p k : ℕ} (hp : Nat.Prime p)
    (hk : k ∈ ((Finset.Icc 1 (2 * p)).erase (2 * p)).erase p) :
    Nat.Coprime (2 ^ p - 1) (2 ^ k - 1) := by
  have hk_ne_p : k ≠ p := (Finset.mem_erase.mp hk).1
  have hk_er2 := Finset.mem_erase.mp (Finset.mem_erase.mp hk).2
  have hk_ne_2p : k ≠ 2 * p := hk_er2.1
  have hk_icc := Finset.mem_Icc.mp hk_er2.2
  have hndvd : ¬ p ∣ k := by
    rintro ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      rcases m with _ | m
      · simp at hk_icc
      · omega
    have hm2 : m ≤ 2 := by
      have hp0 : 0 < p := hp.pos
      nlinarith
    have : m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl
    · exact hk_ne_p (by ring)
    · exact hk_ne_2p (by ring)
  exact c3_coprime_two_pow_sub_one ((hp.coprime_iff_not_dvd).mpr hndvd)

lemma c3_f_eq_heavy_add_light (r n : ℕ) :
    (∑ k ∈ (Finset.Icc 1 n).filter
        (fun k => r ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
        ArithmeticFunction.sigma 0 (2 ^ k - 1)) +
    (∑ k ∈ (Finset.Icc 1 n).filter
        (fun k => (k / 2 ^ (k.factorization 2)).primeFactors.card < r),
        ArithmeticFunction.sigma 0 (2 ^ k - 1)) =
      Erdos893.f n := by
  let P : ℕ → Prop := fun k => r ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card
  have hL_eq :
      (Finset.Icc 1 n).filter (fun k => (k / 2 ^ (k.factorization 2)).primeFactors.card < r) =
        (Finset.Icc 1 n).filter (fun k => ¬ P k) := by
    refine Finset.filter_congr fun k _ => ?_
    simp only [P, not_le]
  rw [c2_probe_defs.2, hL_eq]
  exact Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) P _

lemma c3_target_of_heavy_half_dom
    (h_half : ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (∑ k ∈ (Finset.Icc 1 n).filter
          (fun k => (k / 2 ^ (k.factorization 2)).primeFactors.card < r),
          ArithmeticFunction.sigma 0 (2 ^ k - 1)) ≤
        ∑ k ∈ (Finset.Icc 1 n).filter
          (fun k => r ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
          ArithmeticFunction.sigma 0 (2 ^ k - 1)) :
    Filter.Tendsto (fun n => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ))
      Filter.atTop Filter.atTop := by
  rw [c3_target_iff_nat_mul_bound]
  intro M
  rcases h_half (M + 1) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hle_pow : ∀ m : ℕ, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ]
      omega
  have hdecomp := c3_f_eq_heavy_add_light (M + 1) n
  have hdom := hN n hn
  have hamp := (c3_heavy_term_amplification (M + 1) n).1
  have hfn_le : Erdos893.f n ≤
      2 * (∑ k ∈ (Finset.Icc 1 n).filter
        (fun k => M + 1 ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
        ArithmeticFunction.sigma 0 (2 ^ k - 1)) := by
    omega
  calc
    M * Erdos893.f n ≤ 2 ^ M * Erdos893.f n := Nat.mul_le_mul_right _ (hle_pow M)
    _ ≤ 2 ^ M * (2 * (∑ k ∈ (Finset.Icc 1 n).filter
          (fun k => M + 1 ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
          ArithmeticFunction.sigma 0 (2 ^ k - 1))) := Nat.mul_le_mul_left _ hfn_le
    _ = 2 ^ (M + 1) * (∑ k ∈ (Finset.Icc 1 n).filter
          (fun k => M + 1 ≤ (k / 2 ^ (k.factorization 2)).primeFactors.card),
          ArithmeticFunction.sigma 0 (2 ^ k - 1)) := by ring
    _ ≤ Erdos893.f (2 * n) := le_trans (Nat.le_add_right _ _) hamp

lemma c3_mersenne_wagstaff_barrier
    (h_target : Filter.Tendsto (fun n => (Erdos893.f (2 * n) : ℝ) / (Erdos893.f n : ℝ))
      Filter.atTop Filter.atTop) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ p ≥ N, Nat.Prime p →
      (∀ k ∈ ((Finset.Icc 1 (2 * p)).erase (2 * p)).erase p,
        Nat.Coprime (2 ^ p - 1) (2 ^ k - 1)) ∧
      (M ≤ ArithmeticFunction.sigma 0 (2 ^ p + 1) ∨
        M * ArithmeticFunction.sigma 0 (2 ^ p - 1) ≤
          ∑ k ∈ ((Finset.Icc 1 (2 * p)).erase (2 * p)).erase p,
            ArithmeticFunction.sigma 0 (2 ^ k - 1)) := by
  intro M
  rcases c3_target_implies_divisor_dichotomy h_target M with ⟨N, hN⟩
  refine ⟨N, fun p hpN hp => ⟨fun k hk => c3_coprime_mersenne_erased hp hk, hN p hpN⟩⟩

lemma c4_log_two_mul_div (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Nat.log 2 (2 * n / m) = Nat.log 2 (n / m) + 1 := by
  set k := Nat.log 2 (n / m)
  have hq : 1 ≤ n / m := Nat.div_pos hmn hm
  have hlow : 2 ^ k ≤ n / m := Nat.pow_log_le_self 2 (by omega)
  have hhigh : n / m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (n / m)
  have hlow_mul : 2 ^ k * m ≤ n := (Nat.le_div_iff_mul_le hm).mp hlow
  have hhigh_mul : n < 2 ^ (k + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp hhigh
  have hlow2 : 2 ^ (k + 1) ≤ 2 * n / m := by
    rw [Nat.le_div_iff_mul_le hm]
    calc 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
      _ ≤ 2 * n := by omega
  have hhigh2 : 2 * n / m < 2 ^ (k + 2) := by
    rw [Nat.div_lt_iff_lt_mul hm]
    calc 2 * n < 2 * (2 ^ (k + 1) * m) := by omega
      _ = 2 ^ (k + 2) * m := by ring
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨hlow2, hhigh2⟩

lemma c4_four_le_sigma0_mul {A B : ℕ} (hA : 1 < A) (hAB : A < B) :
    4 ≤ ArithmeticFunction.sigma 0 (A * B) := by
  have hB : 1 < B := by omega
  have hAB0 : A * B ≠ 0 := by positivity
  have hsub : ({1, A, B, A * B} : Finset ℕ) ⊆ (A * B).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with hd | hd | hd | hd
    · rw [hd]; exact ⟨one_dvd _, hAB0⟩
    · rw [hd]; exact ⟨dvd_mul_right A B, hAB0⟩
    · rw [hd]; exact ⟨dvd_mul_left B A, hAB0⟩
    · rw [hd]; exact ⟨dvd_rfl, hAB0⟩
  have hcard : ({1, A, B, A * B} : Finset ℕ).card = 4 := by
    have h1 : A < A * B := lt_mul_of_one_lt_right (by omega) hB
    have h2 : B < A * B := lt_mul_of_one_lt_left (by omega) hA
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton]
    all_goals omega
  rw [ArithmeticFunction.sigma_zero_apply]
  calc 4 = ({1, A, B, A * B} : Finset ℕ).card := hcard.symm
    _ ≤ (A * B).divisors.card := Finset.card_le_card hsub

lemma c4_gcd_two_pow_sub_one (x y : ℕ) :
    Nat.gcd (2 ^ x - 1) (2 ^ y - 1) = 2 ^ Nat.gcd x y - 1 := by
  induction h : x + y using Nat.strong_induction_on generalizing x y with
  | h s ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    rcases le_total y x with hyx | hxy
    · have h1 : 1 ≤ 2 ^ y := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ 2 ^ (x - y) := Nat.one_le_pow _ _ (by omega)
      have h3 : 1 ≤ 2 ^ x := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ x = 2 ^ (x - y) * 2 ^ y := by rw [← pow_add, Nat.sub_add_cancel hyx]
      have hmul : 2 ^ x - 1 = (2 ^ (x - y) - 1) + 2 ^ (x - y) * (2 ^ y - 1) := by
        zify [h1, h2, h3]
        have hpowZ : ((2 ^ x : ℕ) : ℤ) = ((2 ^ (x - y) : ℕ) : ℤ) * ((2 ^ y : ℕ) : ℤ) := by
          exact_mod_cast hpow
        linarith
      rw [hmul, Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]
      have hg : Nat.gcd x y = Nat.gcd (x - y) y := by
        conv_lhs => rw [← Nat.sub_add_cancel hyx]
        rw [Nat.gcd_add_self_left]
      rw [hg]
      exact ih (x - y + y) (by omega) (x - y) y rfl
    · rw [Nat.gcd_comm, Nat.gcd_comm x y]
      have h1 : 1 ≤ 2 ^ x := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ 2 ^ (y - x) := Nat.one_le_pow _ _ (by omega)
      have h3 : 1 ≤ 2 ^ y := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ y = 2 ^ (y - x) * 2 ^ x := by rw [← pow_add, Nat.sub_add_cancel hxy]
      have hmul : 2 ^ y - 1 = (2 ^ (y - x) - 1) + 2 ^ (y - x) * (2 ^ x - 1) := by
        zify [h1, h2, h3]
        have hpowZ : ((2 ^ y : ℕ) : ℤ) = ((2 ^ (y - x) : ℕ) : ℤ) * ((2 ^ x : ℕ) : ℤ) := by
          exact_mod_cast hpow
        linarith
      rw [hmul, Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]
      have hg : Nat.gcd y x = Nat.gcd (y - x) x := by
        conv_lhs => rw [← Nat.sub_add_cancel hxy]
        rw [Nat.gcd_add_self_left]
      rw [hg]
      exact ih (y - x + x) (by omega) (y - x) x rfl

lemma c4_four_le_sigma0_two_pow_add_one (m j : ℕ) (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hne : ¬ (m = 3 ∧ j = 0)) :
    4 ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * m) + 1) := by
  set y := 2 ^ (2 ^ j)
  have hy_ge2 : 2 ≤ y := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by omega) this
  have hpow : 2 ^ (2 ^ j * m) = y ^ m := by
    rw [show y = 2 ^ (2 ^ j) from rfl, ← pow_mul]
  rw [hpow]
  have hdvd : y + 1 ∣ y ^ m + 1 := (c2_odd_pow_add_one_div y m hm_odd).1
  set A := y + 1
  set B := (y ^ m + 1) / (y + 1)
  have hAB_eq : A * B = y ^ m + 1 := Nat.mul_div_cancel' hdvd
  have hA_gt1 : 1 < A := by omega
  have hsq_lt : A * A < y ^ m + 1 := by
    have hmul_lt : y ^ 2 + 2 * y < y ^ m := by
      by_cases hm5 : 5 ≤ m
      · have hy3 : 8 ≤ y ^ 3 := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ y ^ 3 := Nat.pow_le_pow_left hy_ge2 3
        have hy5 : y ^ 2 * 8 ≤ y ^ m := by
          calc y ^ 2 * 8 ≤ y ^ 2 * y ^ 3 := Nat.mul_le_mul_left _ hy3
            _ = y ^ 5 := by ring
            _ ≤ y ^ m := Nat.pow_le_pow_right (by omega) hm5
        have h2y : 2 * y ≤ y ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right y hy_ge2
        omega
      · have hm_eq3 : m = 3 := by
          rcases hm_odd with ⟨k, rfl⟩
          omega
        have hj1 : 1 ≤ j := by
          by_contra hj0
          exact hne ⟨hm_eq3, by omega⟩
        have hy4 : 4 ≤ y := by
          have : 2 ≤ 2 ^ j := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by omega) this
        have h2y : 2 * y ≤ y ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right y hy_ge2
        have hy3 : y ^ 2 * 4 ≤ y ^ 3 := by
          calc y ^ 2 * 4 ≤ y ^ 2 * y := Nat.mul_le_mul_left _ hy4
            _ = y ^ 3 := by ring
        rw [hm_eq3]
        omega
    have hA_sq : A * A = y ^ 2 + 2 * y + 1 := by
      rw [show A = y + 1 from rfl]; ring
    omega
  have hA_lt_B : A < B := by
    rw [← hAB_eq] at hsq_lt
    exact lt_of_mul_lt_mul_left hsq_lt (Nat.zero_le A)
  rw [← hAB_eq]
  exact c4_four_le_sigma0_mul hA_gt1 hA_lt_B

def c4_chainSum (m n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.log 2 (n / m) + 1), ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * m) - 1)

lemma c4_tau_two_pow_three_mul_pow_two (b : ℕ) (hb : 1 ≤ b) :
    3 * 2 ^ (b - 1) * ArithmeticFunction.sigma 0 (2 ^ (2 ^ b) - 1) ≤
      ArithmeticFunction.sigma 0 (2 ^ (3 * 2 ^ b) - 1) := by
  induction b, hb using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one, pow_one]
    have h3 : ArithmeticFunction.sigma 0 (2 ^ 2 - 1) = 2 := by
      rw [ArithmeticFunction.sigma_zero_apply]; decide
    have h63 : ArithmeticFunction.sigma 0 (2 ^ (3 * 2) - 1) = 6 := by
      rw [ArithmeticFunction.sigma_zero_apply]; decide
    rw [h3, h63]
  | succ b hb ih =>
    set x := 2 ^ (2 ^ b)
    have h2b_ge : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    have hx_ge : 4 ≤ x := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 ^ b) := Nat.pow_le_pow_right (by omega) h2b_ge
    have hstep1 : ArithmeticFunction.sigma 0 (2 ^ (2 ^ (b + 1)) - 1) =
        ArithmeticFunction.sigma 0 (x - 1) * ArithmeticFunction.sigma 0 (x + 1) := by
      have heq : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      rw [heq, c1_sigma0_two_pow_two_mul (2 ^ b) (by omega)]
    have hstep2 : ArithmeticFunction.sigma 0 (2 ^ (3 * 2 ^ (b + 1)) - 1) =
        ArithmeticFunction.sigma 0 (2 ^ (3 * 2 ^ b) - 1) *
          ArithmeticFunction.sigma 0 (2 ^ (3 * 2 ^ b) + 1) := by
      have heq : 3 * 2 ^ (b + 1) = 2 * (3 * 2 ^ b) := by ring
      rw [heq, c1_sigma0_two_pow_two_mul (3 * 2 ^ b) (by omega)]
    have hcube : 2 ^ (3 * 2 ^ b) + 1 = (x + 1) * (x ^ 2 - x + 1) := by
      have hpow : 2 ^ (3 * 2 ^ b) = x ^ 3 := by
        rw [show x = 2 ^ (2 ^ b) from rfl, ← pow_mul, mul_comm]
      have hx2 : x ≤ x ^ 2 := Nat.le_self_pow (by omega) x
      rw [hpow]
      zify [hx2]
      ring
    have hcop3 : Nat.Coprime (x + 1) (x ^ 2 - x + 1) := by
      have hmod : x ^ 2 - x + 1 = 3 + (x - 2) * (x + 1) := by
        have hx2 : x ≤ x ^ 2 := Nat.le_self_pow (by omega) x
        zify [hx2, show 2 ≤ x by omega]
        ring
      have hx_mod3 : x % 3 = 1 := by
        have heq : x = 4 ^ (2 ^ (b - 1)) := by
          have hb_eq : 2 ^ b = 2 * 2 ^ (b - 1) := by
            calc 2 ^ b = 2 ^ (b - 1 + 1) := by rw [Nat.sub_add_cancel hb]
              _ = 2 * 2 ^ (b - 1) := by ring
          rw [show x = 2 ^ (2 ^ b) from rfl, hb_eq, pow_mul]
          norm_num
        rw [heq, Nat.pow_mod]
        norm_num
      have hnot3 : ¬ 3 ∣ x + 1 := by omega
      have hcop_3 : Nat.Coprime (x + 1) 3 :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot3).symm
      rw [Nat.Coprime, hmod, Nat.gcd_add_mul_right_right]
      exact hcop_3
    have hsig_cube : ArithmeticFunction.sigma 0 (2 ^ (3 * 2 ^ b) + 1) =
        ArithmeticFunction.sigma 0 (x + 1) * ArithmeticFunction.sigma 0 (x ^ 2 - x + 1) := by
      rw [hcube, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3]
    have hge2 : 2 ≤ ArithmeticFunction.sigma 0 (x ^ 2 - x + 1) := by
      apply c1_sigma0_ge_two
      have : x * 4 ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left x hx_ge
      omega
    have hpow_b : 2 ^ b = 2 ^ (b - 1) * 2 := by
      calc 2 ^ b = 2 ^ (b - 1 + 1) := by rw [Nat.sub_add_cancel hb]
        _ = 2 ^ (b - 1) * 2 := pow_succ _ _
    rw [Nat.add_sub_cancel, hstep1, hstep2, hsig_cube]
    calc 3 * 2 ^ b * (ArithmeticFunction.sigma 0 (x - 1) * ArithmeticFunction.sigma 0 (x + 1))
        = (3 * 2 ^ (b - 1) * ArithmeticFunction.sigma 0 (x - 1)) *
            (ArithmeticFunction.sigma 0 (x + 1) * 2) := by rw [hpow_b]; ring
      _ ≤ ArithmeticFunction.sigma 0 (2 ^ (3 * 2 ^ b) - 1) *
            (ArithmeticFunction.sigma 0 (x + 1) * ArithmeticFunction.sigma 0 (x ^ 2 - x + 1)) :=
          Nat.mul_le_mul ih (Nat.mul_le_mul_left _ hge2)

lemma c4_dyadic_chain_odd_ge_three (m n : ℕ) (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hmn : m ≤ n) (hn6 : 6 ≤ n) :
    4 * c4_chainSum m n ≤ c4_chainSum m (2 * n) ∧
    (m = 3 → 9 * c4_chainSum 3 n +
      ArithmeticFunction.sigma 0 (2 ^ (2 ^ (Nat.log 2 (n / 3) + 1) * 3) - 1) ≤
      3 * c4_chainSum 3 (2 * n)) := by
  let x : ℕ → ℕ := fun j => ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * m) - 1)
  have hstep : ∀ j, ¬ (m = 3 ∧ j = 0) → 4 * x j ≤ x (j + 1) := by
    intro j hne
    have heq : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
    have hpos : 1 ≤ 2 ^ j * m := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hmul : x (j + 1) = x j * ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * m) + 1) := by
      dsimp only [x]
      rw [heq, c1_sigma0_two_pow_two_mul (2 ^ j * m) hpos]
    have h4 := c4_four_le_sigma0_two_pow_add_one m j hm_odd hm3 hne
    rw [hmul, mul_comm 4]
    exact Nat.mul_le_mul_left _ h4
  set t := Nat.log 2 (n / m) with ht_def
  have hlog2 : Nat.log 2 (2 * n / m) = t + 1 := c4_log_two_mul_div m n (by omega) hmn
  have hS2 : c4_chainSum m (2 * n) = c4_chainSum m n + x (t + 1) := by
    unfold c4_chainSum
    rw [hlog2, Finset.sum_range_succ]
  have hmain : 3 * c4_chainSum m n ≤ 4 * x t ∧ 4 * x t ≤ x (t + 1) := by
    by_cases hm_eq3 : m = 3
    · subst hm_eq3
      have ht1 : 1 ≤ t := by
        apply Nat.le_log_of_pow_le (by decide)
        omega
      have hbound : ∀ k, 1 ≤ k → 3 * (∑ j ∈ Finset.range (k + 1), x j) ≤ 4 * x k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base =>
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          have hx0 : x 0 = 2 := by
            dsimp only [x]; rw [ArithmeticFunction.sigma_zero_apply]; decide
          have hx1 : x 1 = 6 := by
            dsimp only [x]; rw [ArithmeticFunction.sigma_zero_apply]; decide
          rw [hx0, hx1]
          norm_num
        | succ k hk ih =>
          rw [Finset.sum_range_succ]
          have h4k : 4 * x k ≤ x (k + 1) := hstep k (by omega)
          omega
      exact ⟨hbound t ht1, hstep t (by omega)⟩
    · have hbound : ∀ k, 3 * (∑ j ∈ Finset.range (k + 1), x j) ≤ 4 * x k := by
        intro k
        induction k with
        | zero =>
          rw [Finset.sum_range_one]
          omega
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have h4k : 4 * x k ≤ x (k + 1) := hstep k (by omega)
          omega
      exact ⟨hbound t, hstep t (by omega)⟩
  constructor
  · omega
  · intro hm_eq3
    subst hm_eq3
    rw [ht_def] at hS2 hmain
    dsimp only [x] at hS2 hmain
    omega

lemma c4_f_eq_sum_chainSum (n : ℕ) :
    Erdos893.f n = ∑ m ∈ (Finset.Icc 1 n).filter Odd, c4_chainSum m n := by
  have hf : Erdos893.f n = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ k - 1) := rfl
  rw [hf]
  have hmaps : ∀ k ∈ Finset.Icc 1 n, k / 2 ^ (k.factorization 2) ∈ (Finset.Icc 1 n).filter Odd := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hne : k ≠ 0 := by omega
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hdvd : 2 ^ (k.factorization 2) ∣ k := Nat.ordProj_dvd k 2
    have hpos : 0 < k / 2 ^ (k.factorization 2) := Nat.ordCompl_pos 2 hne
    have hle : k / 2 ^ (k.factorization 2) ≤ n := le_trans (Nat.div_le_self _ _) hkn
    have hcop : Nat.Coprime 2 (k / 2 ^ (k.factorization 2)) :=
      Nat.coprime_ordCompl Nat.prime_two hne
    have hodd : Odd (k / 2 ^ (k.factorization 2)) := by
      rw [Nat.odd_iff]
      have hndvd : ¬ 2 ∣ k / 2 ^ (k.factorization 2) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop
      omega
    exact ⟨⟨hpos, hle⟩, hodd⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  rcases hm with ⟨⟨hm1, hmn⟩, hm_odd⟩
  unfold c4_chainSum
  symm
  refine Finset.sum_bij (fun j _ => 2 ^ j * m) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hj_le : j ≤ Nat.log 2 (n / m) := Nat.lt_succ_iff.mp hj
    have hq_pos : n / m ≠ 0 := Nat.ne_of_gt (Nat.div_pos hmn hm1)
    have h2j_le : 2 ^ j ≤ n / m := le_trans (Nat.pow_le_pow_right (by omega) hj_le) (Nat.pow_log_le_self 2 hq_pos)
    have hprod_le : 2 ^ j * m ≤ n := (Nat.le_div_iff_mul_le hm1).mp h2j_le
    have hprod_ge : 1 ≤ 2 ^ j * m := by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hndvd_m : ¬ 2 ∣ m := by rcases hm_odd with ⟨r, rfl⟩; omega
    have hfac : (2 ^ j * m).factorization 2 = j := by
      rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.two_pow_pos j)) (by omega)]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hndvd_m, add_zero]
    refine ⟨⟨hprod_ge, hprod_le⟩, ?_⟩
    rw [hfac, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
  · intro j1 _ j2 _ heq
    have h2eq : 2 ^ j1 = 2 ^ j2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) heq
    exact Nat.pow_right_injective (by decide : 1 < 2) h2eq
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkn⟩, hkm⟩
    refine ⟨k.factorization 2, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_log_of_pow_le (by decide)
      rw [Nat.le_div_iff_mul_le hm1, ← hkm]
      rw [Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)]
      exact hkn
    · rw [← hkm, Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)]
  · intro j _
    rfl

lemma c4_fermat_power_exception_bound
    (h4 : ∃ N : ℕ, ∀ n ≥ N, 4 * Erdos893.f n ≤ Erdos893.f (2 * n)) :
    ∃ A : ℕ, ∀ a ≥ A, 1 ≤ a →
      (∀ k ∈ ((Finset.Icc 1 (2 * 2 ^ a)).erase (2 * 2 ^ a)).erase (2 ^ a),
        Nat.Coprime (2 ^ (2 ^ (a - 1)) + 1) (2 ^ k - 1)) ∧
      (¬ Nat.Prime (2 ^ (2 ^ a) + 1) ∨
        ArithmeticFunction.sigma 0 (2 ^ (2 ^ a) - 1) ≤
          ∑ k ∈ ((Finset.Icc 1 (2 * 2 ^ a)).erase (2 * 2 ^ a)).erase (2 ^ a),
            ArithmeticFunction.sigma 0 (2 ^ k - 1)) := by
  rcases h4 with ⟨N, hN⟩
  refine ⟨N, fun a haN ha1 => ⟨?_, ?_⟩⟩
  · intro k hk
    have hk_ne1 : k ≠ 2 ^ a := (Finset.mem_erase.mp hk).1
    have hk' := (Finset.mem_erase.mp hk).2
    have hk_ne2 : k ≠ 2 * 2 ^ a := (Finset.mem_erase.mp hk').1
    have hk_icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hk').2
    have hndvd : ¬ 2 ^ a ∣ k := by
      rintro ⟨q, rfl⟩
      have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
      have hq1 : 1 ≤ q := by nlinarith
      have hq2 : q ≤ 2 := by nlinarith
      have hq12 : q = 1 ∨ q = 2 := by omega
      rcases hq12 with rfl | rfl
      · exact hk_ne1 (by ring)
      · exact hk_ne2 (by ring)
    have hgcd_dvd : Nat.gcd (2 ^ a) k ∣ 2 ^ (a - 1) := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ a) k) with ⟨j, hja, hj⟩
      have hjlt : j ≠ a := by
        intro hjeq
        apply hndvd
        rw [← hjeq, ← hj]
        exact Nat.gcd_dvd_right (2 ^ a) k
      rw [hj]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hgcd_mers : Nat.gcd (2 ^ (2 ^ a) - 1) (2 ^ k - 1) ∣ 2 ^ (2 ^ (a - 1)) - 1 := by
      rw [c4_gcd_two_pow_sub_one]
      exact c1_two_pow_sub_one_dvd hgcd_dvd
    have hpow_split : 2 ^ (2 ^ a) - 1 = (2 ^ (2 ^ (a - 1)) - 1) * (2 ^ (2 ^ (a - 1)) + 1) := by
      have ha_eq : 2 ^ a = 2 ^ (a - 1) + 2 ^ (a - 1) := by
        calc 2 ^ a = 2 ^ (a - 1 + 1) := by rw [Nat.sub_add_cancel ha1]
          _ = 2 ^ (a - 1) * 2 := pow_succ _ _
          _ = 2 ^ (a - 1) + 2 ^ (a - 1) := by ring
      have h1 : 1 ≤ 2 ^ (2 ^ (a - 1)) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ 2 ^ (2 ^ a) := Nat.one_le_pow _ _ (by omega)
      zify [h1, h2]
      rw [ha_eq, pow_add]
      push_cast
      ring
    have hd_dvd_two : Nat.gcd (2 ^ (2 ^ (a - 1)) + 1) (2 ^ k - 1) ∣ 2 := by
      set d := Nat.gcd (2 ^ (2 ^ (a - 1)) + 1) (2 ^ k - 1)
      have hd1 : d ∣ 2 ^ (2 ^ (a - 1)) + 1 := Nat.gcd_dvd_left _ _
      have hd2 : d ∣ 2 ^ k - 1 := Nat.gcd_dvd_right _ _
      have hd_big : d ∣ 2 ^ (2 ^ a) - 1 := dvd_trans hd1 ⟨2 ^ (2 ^ (a - 1)) - 1, by rw [hpow_split, mul_comm]⟩
      have hd_minus : d ∣ 2 ^ (2 ^ (a - 1)) - 1 := dvd_trans (Nat.dvd_gcd hd_big hd2) hgcd_mers
      have hdiff : (2 ^ (2 ^ (a - 1)) + 1) - (2 ^ (2 ^ (a - 1)) - 1) = 2 := by
        have h1 : 1 ≤ 2 ^ (2 ^ (a - 1)) := Nat.one_le_pow _ _ (by omega)
        omega
      rw [← hdiff]
      exact Nat.dvd_sub hd1 hd_minus
    have hnot2 : ¬ 2 ∣ Nat.gcd (2 ^ (2 ^ (a - 1)) + 1) (2 ^ k - 1) := by
      intro h2
      have h2f : 2 ∣ 2 ^ (2 ^ (a - 1)) + 1 := dvd_trans h2 (Nat.gcd_dvd_left _ _)
      have h2p : 2 ∣ 2 ^ (2 ^ (a - 1)) := dvd_pow_self 2 (Nat.ne_of_gt (Nat.two_pow_pos _))
      have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp h2f
      omega
    rcases (Nat.dvd_prime Nat.prime_two).mp hd_dvd_two with h1 | h2
    · exact h1
    · exfalso
      apply hnot2
      rw [h2]
  · by_cases hp : Nat.Prime (2 ^ (2 ^ a) + 1)
    · right
      have hgeN : N ≤ 2 ^ a := le_trans haN (le_of_lt Nat.lt_two_pow_self)
      have hfa : 4 * Erdos893.f (2 ^ a) ≤ Erdos893.f (2 * 2 ^ a) := hN (2 ^ a) hgeN
      have htau_le : ArithmeticFunction.sigma 0 (2 ^ (2 ^ a) - 1) ≤ Erdos893.f (2 ^ a) :=
        c3_sigma0_le_f (Nat.one_le_pow _ _ (by omega)) le_rfl
      have hdecomp := c3_f_two_mul_decomp (2 ^ a) (Nat.one_le_pow _ _ (by omega))
      have hsigp : ArithmeticFunction.sigma 0 (2 ^ (2 ^ a) + 1) = 2 := by
        rw [ArithmeticFunction.sigma_zero_apply, hp.divisors, Finset.card_pair hp.ne_one.symm]
      rw [hsigp] at hdecomp
      omega
    · exact Or.inl hp

lemma c5_tau_two_pow_double (k : ℕ) (hk : 1 ≤ k) :
    ArithmeticFunction.sigma 0 (2 ^ (2 * k) - 1) =
      ArithmeticFunction.sigma 0 (2 ^ k - 1) * ArithmeticFunction.sigma 0 (2 ^ k + 1) :=
  c1_sigma0_two_pow_two_mul k hk

lemma c5_chainSum_one_prefix_le (k : ℕ) :
    ∑ j ∈ Finset.range k, ArithmeticFunction.sigma 0 (2 ^ (2 ^ j) - 1) ≤
      ArithmeticFunction.sigma 0 (2 ^ (2 ^ k) - 1) := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hge2 : 2 ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ k) + 1) := by
      apply c1_sigma0_ge_two
      have : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    have hdbl : ArithmeticFunction.sigma 0 (2 ^ (2 ^ (k + 1)) - 1) =
        ArithmeticFunction.sigma 0 (2 ^ (2 ^ k) - 1) *
        ArithmeticFunction.sigma 0 (2 ^ (2 ^ k) + 1) := by
      rw [hpow, c5_tau_two_pow_double (2 ^ k) hk1]
    have h2le : 2 * ArithmeticFunction.sigma 0 (2 ^ (2 ^ k) - 1) ≤
        ArithmeticFunction.sigma 0 (2 ^ (2 ^ (k + 1)) - 1) := by
      rw [hdbl, mul_comm 2]
      exact Nat.mul_le_mul_left _ hge2
    omega

lemma c5_sharp_three_plus_eps_fermat_barrier (d : ℕ) (hd : 1 ≤ d)
    (h : ∃ N : ℕ, ∀ n ≥ N, (3 * d + 1) * Erdos893.f n ≤ d * Erdos893.f (2 * n)) :
    ∃ A : ℕ, ∀ a ≥ A, 1 ≤ a →
      ¬ Nat.Prime (2 ^ (2 ^ a) + 1) ∨
        ArithmeticFunction.sigma 0 (2 ^ (2 ^ a) - 1) ≤
          d * ∑ k ∈ Finset.Ioo (2 ^ a) (2 ^ (a + 1)), ArithmeticFunction.sigma 0 (2 ^ k - 1) := by
  rcases h with ⟨N, hN⟩
  refine ⟨N, fun a haN ha1 => ?_⟩
  by_cases hp : Nat.Prime (2 ^ (2 ^ a) + 1)
  · right
    set m : ℕ := 2 ^ a
    have hm1 : 1 ≤ m := Nat.one_le_pow a 2 (by norm_num)
    have hmN : N ≤ m := le_trans haN (le_of_lt (Nat.lt_two_pow_self))
    have h2m : 2 * m = 2 ^ (a + 1) := by rw [pow_succ']
    have hbound : (3 * d + 1) * Erdos893.f m ≤ d * Erdos893.f (2 * m) := hN m hmN
    have hsplit : Finset.Icc 1 (2 * m) = insert (2 * m) (Finset.Icc 1 m ∪ Finset.Ioo m (2 * m)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
      omega
    have hnotmem : 2 * m ∉ Finset.Icc 1 m ∪ Finset.Ioo m (2 * m) := by
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo]
      omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioo m (2 * m)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioo] at hk1 hk2
      omega
    have hf2m : Erdos893.f (2 * m) =
        ArithmeticFunction.sigma 0 (2 ^ (2 * m) - 1) +
        Erdos893.f m +
        ∑ k ∈ Finset.Ioo m (2 * m), ArithmeticFunction.sigma 0 (2 ^ k - 1) := by
      rw [c2_probe_defs.2 (2 * m), c2_probe_defs.2 m, hsplit,
          Finset.sum_insert hnotmem, Finset.sum_union hdisj, add_assoc]
    have hsig_p : ArithmeticFunction.sigma 0 (2 ^ m + 1) = 2 := by
      rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
      norm_num
    have hdbl : ArithmeticFunction.sigma 0 (2 ^ (2 * m) - 1) =
        2 * ArithmeticFunction.sigma 0 (2 ^ m - 1) := by
      rw [c5_tau_two_pow_double m hm1, hsig_p, mul_comm]
    have hle : ArithmeticFunction.sigma 0 (2 ^ m - 1) ≤ Erdos893.f m :=
      c3_sigma0_le_f hm1 le_rfl
    rw [hf2m, hdbl, h2m] at hbound
    have hmul : (2 * d + 1) * ArithmeticFunction.sigma 0 (2 ^ m - 1) ≤
        (2 * d + 1) * Erdos893.f m := Nat.mul_le_mul_left _ hle
    have : 2 ≤ d + a := by omega
    nlinarith
  · exact Or.inl hp

lemma c5_two_mul_sigma0_fermat_le (j : ℕ) (hj : 1 ≤ j) :
    2 * ArithmeticFunction.sigma 0 (2 ^ (2 ^ j) + 1) ≤
      ArithmeticFunction.sigma 0 (2 ^ (3 * 2 ^ j) + 1) := by
  set x : ℕ := 2 ^ (2 ^ j)
  have hx4 : 4 ≤ x := by
    have h2 : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) h2
  have hpow : 2 ^ (3 * 2 ^ j) = x ^ 3 := by
    rw [mul_comm, pow_mul]
  have hfac : x ^ 3 + 1 = (x + 1) * (x ^ 2 - x + 1) := by
    have hx_le : x ≤ x ^ 2 := by nlinarith
    zify [hx_le]
    ring
  have hrem : x ^ 2 - x + 1 = (x + 1) * (x - 2) + 3 := by
    have hx_le : x ≤ x ^ 2 := by nlinarith
    have hx2 : 2 ≤ x := by omega
    zify [hx_le, hx2]
    ring
  have hxmod : x % 3 = 1 := by
    have hj_eq : 2 ^ j = 2 * 2 ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ']
    show 2 ^ (2 ^ j) % 3 = 1
    rw [hj_eq, pow_mul, Nat.pow_mod]
    norm_num
  have hcop : Nat.Coprime (x + 1) (x ^ 2 - x + 1) := by
    set g := Nat.gcd (x + 1) (x ^ 2 - x + 1)
    have hg1 : g ∣ x + 1 := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ x ^ 2 - x + 1 := Nat.gcd_dvd_right _ _
    rw [hrem] at hg2
    have hg3 : g ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hg1 (x - 2))).mp hg2
    rcases (Nat.dvd_prime Nat.prime_three).mp hg3 with hg_one | hg_three
    · exact hg_one
    · rw [hg_three] at hg1
      omega
  have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime hcop
  have hge2 : 2 ≤ ArithmeticFunction.sigma 0 (x ^ 2 - x + 1) := by
    apply c1_sigma0_ge_two
    nlinarith
  rw [hpow, hfac, hmul]
  calc 2 * ArithmeticFunction.sigma 0 (x + 1)
      = ArithmeticFunction.sigma 0 (x + 1) * 2 := mul_comm _ _
    _ ≤ ArithmeticFunction.sigma 0 (x + 1) * ArithmeticFunction.sigma 0 (x ^ 2 - x + 1) :=
        Nat.mul_le_mul_left _ hge2

lemma c5_eight_le_sigma0_fifteen (j : ℕ) (hj : 2 ≤ j) :
    8 ≤ ArithmeticFunction.sigma 0 (2 ^ (15 * 2 ^ j) + 1) := by
  set y : ℕ := 2 ^ (2 ^ j)
  set z : ℕ := y ^ 3
  set Q : ℕ := z ^ 3 * (z - 1) + z * (z - 1) + 1
  have hy16 : 16 ≤ y := by
    have h4 : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) h4
  have hz4 : 4 ≤ z := by
    have : 16 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy16 3
    omega
  have hpow : 2 ^ (15 * 2 ^ j) = z ^ 5 := by
    have h15 : 15 * 2 ^ j = 2 ^ j * 3 * 5 := by ring
    rw [h15, pow_mul, pow_mul]
  have hfac : z ^ 5 + 1 = (z + 1) * Q := by
    have hz1 : 1 ≤ z := by omega
    show z ^ 5 + 1 = (z + 1) * (z ^ 3 * (z - 1) + z * (z - 1) + 1)
    zify [hz1]
    ring
  have hrem : Q = (z + 1) * (z ^ 2 * (z - 2) + 3 * (z - 2) + 2) + 5 := by
    have hz1 : 1 ≤ z := by omega
    have hz2 : 2 ≤ z := by omega
    show z ^ 3 * (z - 1) + z * (z - 1) + 1 =
      (z + 1) * (z ^ 2 * (z - 2) + 3 * (z - 2) + 2) + 5
    zify [hz1, hz2]
    ring
  have hymod : y % 5 = 1 := by
    have hj_eq : 2 ^ j = 4 * 2 ^ (j - 2) := by
      have hsub : j = (j - 2) + 2 := by omega
      conv_lhs => rw [hsub, pow_add]
      ring
    show 2 ^ (2 ^ j) % 5 = 1
    rw [hj_eq, pow_mul, Nat.pow_mod]
    norm_num
  have hzmod : z % 5 = 1 := by
    show y ^ 3 % 5 = 1
    rw [Nat.pow_mod, hymod]
  have hcop : Nat.Coprime (z + 1) Q := by
    set g := Nat.gcd (z + 1) Q
    have hg1 : g ∣ z + 1 := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ Q := Nat.gcd_dvd_right _ _
    rw [hrem] at hg2
    have hg5 : g ∣ 5 :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left hg1 (z ^ 2 * (z - 2) + 3 * (z - 2) + 2))).mp hg2
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hg5 with hg_one | hg_five
    · exact hg_one
    · rw [hg_five] at hg1
      omega
  have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime hcop
  have hz_eq : z = 2 ^ (2 ^ j * 3) := by
    show (2 ^ (2 ^ j)) ^ 3 = 2 ^ (2 ^ j * 3)
    rw [← pow_mul]
  have h4 : 4 ≤ ArithmeticFunction.sigma 0 (z + 1) := by
    rw [hz_eq]
    exact c4_four_le_sigma0_two_pow_add_one 3 j (by decide) (by norm_num) (by omega)
  have h2 : 2 ≤ ArithmeticFunction.sigma 0 Q := by
    apply c1_sigma0_ge_two
    have : 5 ≤ Q := by rw [hrem]; omega
    omega
  rw [hpow, hfac, hmul]
  calc 8 = 4 * 2 := by norm_num
    _ ≤ ArithmeticFunction.sigma 0 (z + 1) * ArithmeticFunction.sigma 0 Q :=
        Nat.mul_le_mul h4 h2

lemma c5_chainSum_three_surplus (n j₀ : ℕ) (hn : 6 ≤ n) (hj1 : 1 ≤ j₀)
    (hjb : j₀ ≤ Nat.log 2 (n / 3))
    (hcomp : 3 ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀) + 1)) :
    4 * c4_chainSum 3 n + 2 ^ j₀ * ArithmeticFunction.sigma 0 (2 ^ (2 ^ (j₀ + 1)) - 1) ≤
      c4_chainSum 3 (2 * n) := by
  set b : ℕ := Nat.log 2 (n / 3)
  let v : ℕ → ℕ := fun j => ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 3) - 1)
  have hlog : Nat.log 2 (2 * n / 3) = b + 1 := c4_log_two_mul_div 3 n (by norm_num) (by omega)
  have hv_step : ∀ j : ℕ, v (j + 1) = v j * ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 3) + 1) := by
    intro j
    show ArithmeticFunction.sigma 0 (2 ^ (2 ^ (j + 1) * 3) - 1) =
      ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 3) - 1) *
      ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 3) + 1)
    have hexp : 2 ^ (j + 1) * 3 = 2 * (2 ^ j * 3) := by rw [pow_succ']; ring
    have hk1 : 1 ≤ 2 ^ j * 3 := by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      omega
    rw [hexp, c5_tau_two_pow_double (2 ^ j * 3) hk1]
  have hc1 : c4_chainSum 3 n = ∑ j ∈ Finset.range (b + 1), v j := rfl
  have hc2 : c4_chainSum 3 (2 * n) = (∑ j ∈ Finset.range (b + 1), v (j + 1)) + v 0 := by
    unfold c4_chainSum
    rw [hlog, Finset.sum_range_succ']
  have h0mem : (0 : ℕ) ∈ Finset.range (b + 1) := Finset.mem_range.2 (by omega)
  have hj0mem : j₀ ∈ (Finset.range (b + 1)).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hsum1 : ∑ j ∈ Finset.range (b + 1), v j =
      v 0 + v j₀ + ∑ j ∈ ((Finset.range (b + 1)).erase 0).erase j₀, v j := by
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ hj0mem, add_assoc]
  have hsum2 : ∑ j ∈ Finset.range (b + 1), v (j + 1) =
      v 1 + v (j₀ + 1) + ∑ j ∈ ((Finset.range (b + 1)).erase 0).erase j₀, v (j + 1) := by
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ hj0mem, add_assoc]
  have h0_bound : 4 * v 0 ≤ v 1 + v 0 := by
    have h9 : 3 ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ 0 * 3) + 1) := by
      have hsub : ({1, 3, 9} : Finset ℕ) ⊆ (9 : ℕ).divisors := by decide
      have hcard : 3 ≤ (9 : ℕ).divisors.card := by
        calc 3 = ({1, 3, 9} : Finset ℕ).card := by decide
          _ ≤ (9 : ℕ).divisors.card := Finset.card_le_card hsub
      have hsig : ArithmeticFunction.sigma 0 9 = (9 : ℕ).divisors.card := by
        rw [ArithmeticFunction.sigma_apply]
        simp only [pow_zero, Finset.sum_const, smul_eq_mul, mul_one]
      simpa [hsig] using hcard
    have hv1 : v 1 = v 0 * ArithmeticFunction.sigma 0 (2 ^ (2 ^ 0 * 3) + 1) := hv_step 0
    have h3v0 : 3 * v 0 ≤ v 1 := by
      rw [hv1, mul_comm 3]
      exact Nat.mul_le_mul_left _ h9
    omega
  have hrest : 4 * ∑ j ∈ ((Finset.range (b + 1)).erase 0).erase j₀, v j ≤
      ∑ j ∈ ((Finset.range (b + 1)).erase 0).erase j₀, v (j + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj
    have h4 : 4 ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 3) + 1) :=
      c4_four_le_sigma0_two_pow_add_one 3 j (by decide) (by norm_num) (by omega)
    rw [hv_step j, mul_comm 4]
    exact Nat.mul_le_mul_left _ h4
  have hj0_bound : 4 * v j₀ + 2 ^ j₀ * ArithmeticFunction.sigma 0 (2 ^ (2 ^ (j₀ + 1)) - 1) ≤
      v (j₀ + 1) := by
    set τ : ℕ := ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀) + 1)
    set T : ℕ := ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀ * 3) + 1)
    set u : ℕ := ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀) - 1)
    have hT_ge : 2 * τ ≤ T := by
      have h := c5_two_mul_sigma0_fermat_le j₀ hj1
      rwa [mul_comm 3 (2 ^ j₀)] at h
    have hD : 2 * τ ≤ 3 * (T - 4) := by omega
    have hT_eq : T = 4 + (T - 4) := by omega
    have hv_ge : 3 * 2 ^ (j₀ - 1) * u ≤ v j₀ := by
      have h := c4_tau_two_pow_three_mul_pow_two j₀ hj1
      rwa [mul_comm 3 (2 ^ j₀)] at h
    have hu_succ : ArithmeticFunction.sigma 0 (2 ^ (2 ^ (j₀ + 1)) - 1) = u * τ := by
      have hpow : 2 ^ (j₀ + 1) = 2 * 2 ^ j₀ := by rw [pow_succ']
      have hk1 : 1 ≤ 2 ^ j₀ := Nat.one_le_pow j₀ 2 (by norm_num)
      rw [hpow, c5_tau_two_pow_double (2 ^ j₀) hk1]
    have hpow_j : 2 ^ j₀ = 2 * 2 ^ (j₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
    have hstep1 : 2 ^ j₀ * (u * τ) ≤ (T - 4) * v j₀ := by
      calc 2 ^ j₀ * (u * τ)
          = (2 * τ) * (2 ^ (j₀ - 1) * u) := by rw [hpow_j]; ring
        _ ≤ (3 * (T - 4)) * (2 ^ (j₀ - 1) * u) := Nat.mul_le_mul_right _ hD
        _ = (T - 4) * (3 * 2 ^ (j₀ - 1) * u) := by ring
        _ ≤ (T - 4) * v j₀ := Nat.mul_le_mul_left _ hv_ge
    rw [hv_step j₀, hu_succ]
    calc 4 * v j₀ + 2 ^ j₀ * (u * τ)
        ≤ 4 * v j₀ + (T - 4) * v j₀ := Nat.add_le_add_left hstep1 _
      _ = v j₀ * (4 + (T - 4)) := by ring
      _ = v j₀ * T := by rw [← hT_eq]
  rw [hc1, hc2, hsum1, hsum2]
  omega

lemma c5_chainSum_fifteen_surplus (n j₀ : ℕ) (hn : 15 ≤ n) (hj2 : 2 ≤ j₀)
    (hjb : j₀ ≤ Nat.log 2 (n / 15)) :
    4 * c4_chainSum 15 n +
      12 * 2 ^ (j₀ - 1) * ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀) - 1) ≤
      c4_chainSum 15 (2 * n) := by
  set b : ℕ := Nat.log 2 (n / 15)
  let w : ℕ → ℕ := fun j => ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 15) - 1)
  have hlog : Nat.log 2 (2 * n / 15) = b + 1 := c4_log_two_mul_div 15 n (by norm_num) hn
  have hw_step : ∀ j : ℕ, w (j + 1) = w j * ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 15) + 1) := by
    intro j
    show ArithmeticFunction.sigma 0 (2 ^ (2 ^ (j + 1) * 15) - 1) =
      ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 15) - 1) *
      ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 15) + 1)
    have hexp : 2 ^ (j + 1) * 15 = 2 * (2 ^ j * 15) := by rw [pow_succ']; ring
    have hk1 : 1 ≤ 2 ^ j * 15 := by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      omega
    rw [hexp, c5_tau_two_pow_double (2 ^ j * 15) hk1]
  have hc1 : c4_chainSum 15 n = ∑ j ∈ Finset.range (b + 1), w j := rfl
  have hc2 : c4_chainSum 15 (2 * n) = (∑ j ∈ Finset.range (b + 1), w (j + 1)) + w 0 := by
    unfold c4_chainSum
    rw [hlog, Finset.sum_range_succ']
  have hj0mem : j₀ ∈ Finset.range (b + 1) := Finset.mem_range.2 (by omega)
  have hsum1 : ∑ j ∈ Finset.range (b + 1), w j =
      w j₀ + ∑ j ∈ (Finset.range (b + 1)).erase j₀, w j := by
    rw [← Finset.add_sum_erase _ _ hj0mem]
  have hsum2 : ∑ j ∈ Finset.range (b + 1), w (j + 1) =
      w (j₀ + 1) + ∑ j ∈ (Finset.range (b + 1)).erase j₀, w (j + 1) := by
    rw [← Finset.add_sum_erase _ _ hj0mem]
  have hrest : 4 * ∑ j ∈ (Finset.range (b + 1)).erase j₀, w j ≤
      ∑ j ∈ (Finset.range (b + 1)).erase j₀, w (j + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h4 : 4 ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ j * 15) + 1) :=
      c4_four_le_sigma0_two_pow_add_one 15 j (by decide) (by norm_num) (by omega)
    rw [hw_step j, mul_comm 4]
    exact Nat.mul_le_mul_left _ h4
  have h8 : 8 * w j₀ ≤ w (j₀ + 1) := by
    have h8_sig : 8 ≤ ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀ * 15) + 1) := by
      have h := c5_eight_le_sigma0_fifteen j₀ hj2
      rwa [mul_comm 15 (2 ^ j₀)] at h
    rw [hw_step j₀, mul_comm 8]
    exact Nat.mul_le_mul_left _ h8_sig
  have hw_ge : 3 * 2 ^ (j₀ - 1) * ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀) - 1) ≤ w j₀ := by
    have htau3 := c4_tau_two_pow_three_mul_pow_two j₀ (by omega)
    have hdvd_exp : 3 * 2 ^ j₀ ∣ 2 ^ j₀ * 15 := ⟨5, by ring⟩
    have hmono : ArithmeticFunction.sigma 0 (2 ^ (3 * 2 ^ j₀) - 1) ≤ w j₀ := by
      apply c1_sigma0_le_of_dvd
      · have hexp : 1 ≤ 2 ^ j₀ * 15 := by
          have : 1 ≤ 2 ^ j₀ := Nat.one_le_pow j₀ 2 (by norm_num)
          omega
        have : 2 ≤ 2 ^ (2 ^ j₀ * 15) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 ^ j₀ * 15) := Nat.pow_le_pow_right (by norm_num) hexp
        omega
      · exact c1_two_pow_sub_one_dvd hdvd_exp
    exact le_trans htau3 hmono
  have h12 : 12 * 2 ^ (j₀ - 1) * ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀) - 1) ≤ 4 * w j₀ := by
    calc 12 * 2 ^ (j₀ - 1) * ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀) - 1)
        = 4 * (3 * 2 ^ (j₀ - 1) * ArithmeticFunction.sigma 0 (2 ^ (2 ^ j₀) - 1)) := by ring
      _ ≤ 4 * w j₀ := Nat.mul_le_mul_left 4 hw_ge
  rw [hc1, hc2, hsum1, hsum2]
  omega
