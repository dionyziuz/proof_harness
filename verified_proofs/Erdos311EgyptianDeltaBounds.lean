import Mathlib

/-!
# Erdős Problem #311 — Minimal Non-Zero Egyptian Distance `δ(N) = min |1 - ∑_{n ∈ A} 1/n|`: Chebyshev/PNT `lcm` Lower Bound, Prime-Divisibility Exclusions & Coprime-Split Framework

Standalone Mathlib-only formalization of **101 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #311 (Erdős–Graham, 1980)**:

> Let $\delta(N)$ be the minimal non-zero value of $|1 - \sum_{n \in A} 1/n|$ over subsets
> $A \subseteq \{1, \dots, N\}$. Is $\delta(N) = e^{-(c + o(1))N}$ for some $c \in (0, 1)$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Existence, Positivity & Chebyshev/PNT `lcm` Lower Bound (`c1_delta_pos`, `c1_delta_antitone`,
   `c1_inv_lcm_le_delta`, `c2_log_lcmUpTo_eq_psi`, `c2_neg_log_delta_le_psi`,
   `c2_limit_mem_Icc_zero_one_of_psi`, `c6_neg_log_delta_ge_log_N`):**
   Proves `δ(N) > 0`, `δ(N) ≥ 1 / lcm(1..N)`, `-log δ(N) ≤ ψ(N)`, and exact asymptotic sandwich
   reductions (`c2_target_of_exp_sandwich`).
2. **Unit-Fraction Embedding, Prime-Divisibility & Coprime-Split Residue Calculus
   (`c2_not_dvd_unit_sum_of_prime_gt_half`, `c2_not_dvd_unit_sum_of_prime_gt_third`,
   `c5_prime_reciprocal_sum_injOn`, `c5_lcmN_eq_Lsmall_mul_M1`, `c5_coprime_split_ne_one`,
   `c5_delta_le_of_coprime_split`).**
-/

namespace Erdos311

open Finset Filter Topology

noncomputable def delta (N : ℕ) : ℝ :=
  sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

abbrev Target : Prop :=
  ∃ c ∈ Set.Ioo (0 : ℝ) 1,
    Tendsto (fun N : ℕ => -Real.log (delta N) / N) atTop (𝓝 c)

end Erdos311

set_option linter.unusedVariables false

def c1_deltaSet (N : ℕ) : Set ℝ :=
  {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

lemma c1_one_mem_deltaSet (N : ℕ) : (1 : ℝ) ∈ c1_deltaSet N := by
  refine ⟨one_ne_zero, ∅, Finset.empty_subset _, ?_⟩
  simp

lemma c1_deltaSet_nonempty (N : ℕ) : (c1_deltaSet N).Nonempty :=
  ⟨1, c1_one_mem_deltaSet N⟩

lemma c1_deltaSet_finite (N : ℕ) : (c1_deltaSet N).Finite := by
  have hsub : c1_deltaSet N ⊆
      (fun A : Finset ℕ => |1 - ∑ n ∈ A, (1 : ℝ) / n|) ''
        ((Finset.Icc 1 N).powerset : Set (Finset ℕ)) := by
    intro x hx
    rcases hx with ⟨_, A, hA, rfl⟩
    exact ⟨A, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hA), rfl⟩
  exact (((Finset.Icc 1 N).powerset).finite_toSet.image _).subset hsub

lemma c1_deltaSet_pos (N : ℕ) {x : ℝ} (hx : x ∈ c1_deltaSet N) : 0 < x := by
  rcases hx with ⟨hne, _, _, rfl⟩
  exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)

lemma c1_deltaSet_mono {M N : ℕ} (hMN : M ≤ N) : c1_deltaSet M ⊆ c1_deltaSet N := by
  intro x hx
  rcases hx with ⟨hne, A, hA, rfl⟩
  exact ⟨hne, A, hA.trans (Finset.Icc_subset_Icc_right hMN), rfl⟩

lemma c1_delta_mem (N : ℕ) : Erdos311.delta N ∈ c1_deltaSet N :=
  (c1_deltaSet_finite N).isClosed.csInf_mem (c1_deltaSet_nonempty N)
    (c1_deltaSet_finite N).bddBelow

lemma c1_delta_pos (N : ℕ) : 0 < Erdos311.delta N :=
  c1_deltaSet_pos N (c1_delta_mem N)

lemma c1_delta_le_one (N : ℕ) : Erdos311.delta N ≤ 1 :=
  csInf_le (c1_deltaSet_finite N).bddBelow (c1_one_mem_deltaSet N)

lemma c1_delta_antitone : Antitone Erdos311.delta := by
  intro M N hMN
  exact csInf_le_csInf (c1_deltaSet_finite N).bddBelow (c1_deltaSet_nonempty M)
    (c1_deltaSet_mono hMN)

def c1_lcmUpTo (N : ℕ) : ℕ := (Finset.Icc 1 N).lcm id

lemma c1_lcmUpTo_pos (N : ℕ) : 0 < c1_lcmUpTo N := by
  apply Nat.pos_of_ne_zero
  unfold c1_lcmUpTo
  rw [ne_eq, Finset.lcm_eq_zero_iff]
  rintro ⟨n, hn, hn0⟩
  rw [Finset.mem_Icc] at hn
  simp only [id_eq] at hn0
  omega

lemma c1_mul_inv_eq_nat_div {L n : ℕ} (hn : n ≠ 0) (hdvd : n ∣ L) :
    (L : ℝ) * ((1 : ℝ) / (n : ℝ)) = ((L / n : ℕ) : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_one_div, div_eq_iff hnR]
  exact_mod_cast (Nat.div_mul_cancel hdvd).symm

lemma c1_lcm_mul_dist_ge_one (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hne : |1 - ∑ n ∈ A, (1 : ℝ) / n| ≠ 0) :
    (1 : ℝ) ≤ (c1_lcmUpTo N : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / n| := by
  set L := c1_lcmUpTo N
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (c1_lcmUpTo_pos N)
  set S : ℕ := ∑ n ∈ A, L / n
  have hsum : (L : ℝ) * ∑ n ∈ A, (1 : ℝ) / n = (S : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hnIcc : n ∈ Finset.Icc 1 N := hA hn
    have hn0 : n ≠ 0 := by
      rw [Finset.mem_Icc] at hnIcc
      omega
    have hdvd : n ∣ L := Finset.dvd_lcm hnIcc
    exact c1_mul_inv_eq_nat_div hn0 hdvd
  set k : ℤ := (L : ℤ) - (S : ℤ)
  have hk : (L : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / n) = (k : ℝ) := by
    rw [mul_sub, mul_one, hsum]
    simp only [k, Int.cast_sub, Int.cast_natCast]
  have hkne : k ≠ 0 := by
    intro hk0
    have hzero : (L : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / n) = 0 := by
      rw [hk, hk0, Int.cast_zero]
    have hdiff : 1 - ∑ n ∈ A, (1 : ℝ) / n = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hLpos)
    exact hne (by rw [hdiff, abs_zero])
  have habs_k : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
  have habs_R : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast habs_k
  rw [← hk, abs_mul, abs_of_pos hLpos] at habs_R
  exact habs_R

lemma c1_inv_lcm_le_delta (N : ℕ) : (c1_lcmUpTo N : ℝ)⁻¹ ≤ Erdos311.delta N := by
  have hmem := c1_delta_mem N
  rcases hmem with ⟨hne, A, hA, hEq⟩
  have hLpos : (0 : ℝ) < (c1_lcmUpTo N : ℝ) := Nat.cast_pos.mpr (c1_lcmUpTo_pos N)
  have h1 : (1 : ℝ) ≤ (c1_lcmUpTo N : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / n| :=
    c1_lcm_mul_dist_ge_one N A hA (hEq ▸ hne)
  rw [← hEq] at h1
  rw [inv_eq_one_div, div_le_iff₀ hLpos]
  linarith

lemma c1_neg_log_delta_le_log_lcm (N : ℕ) :
    -Real.log (Erdos311.delta N) ≤ Real.log (c1_lcmUpTo N : ℝ) := by
  have hLpos : (0 : ℝ) < (c1_lcmUpTo N : ℝ) := Nat.cast_pos.mpr (c1_lcmUpTo_pos N)
  have hle : (c1_lcmUpTo N : ℝ)⁻¹ ≤ Erdos311.delta N := c1_inv_lcm_le_delta N
  have hlog : Real.log ((c1_lcmUpTo N : ℝ)⁻¹) ≤ Real.log (Erdos311.delta N) :=
    Real.log_le_log (inv_pos.mpr hLpos) hle
  rw [Real.log_inv] at hlog
  linarith

lemma c2_lcmUpTo_zero : c1_lcmUpTo 0 = 1 := by
  simp [c1_lcmUpTo]

lemma c2_lcmUpTo_succ (N : ℕ) :
    c1_lcmUpTo (N + 1) = Nat.lcm (c1_lcmUpTo N) (N + 1) := by
  unfold c1_lcmUpTo
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.lcm_insert]
  simp only [id_eq]
  exact Nat.lcm_comm (N + 1) _

lemma c2_prime_pow_dvd_lcm_iff {p k : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hpos : ∀ m ∈ S, m ≠ 0) (hk : 0 < k) :
    p ^ k ∣ S.lcm id ↔ ∃ m ∈ S, p ^ k ∣ m := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hdvd
    have h1 : p ^ k ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (Nat.ne_of_gt hk) p)
    omega
  | @insert a s ha ih =>
    rw [Finset.lcm_insert, id_eq]
    have ha0 : a ≠ 0 := hpos a (Finset.mem_insert_self a s)
    have hspos : ∀ m ∈ s, m ≠ 0 := fun m hm => hpos m (Finset.mem_insert_of_mem hm)
    have hslcm0 : s.lcm id ≠ 0 := by
      rw [ne_eq, Finset.lcm_eq_zero_iff]
      rintro ⟨m, hm, hm0⟩
      exact hspos m hm hm0
    have hlcm_dvd : p ^ k ∣ Nat.lcm a (s.lcm id) ↔ p ^ k ∣ a ∨ p ^ k ∣ s.lcm id := by
      rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hslcm0),
          hp.pow_dvd_iff_le_factorization ha0,
          hp.pow_dvd_iff_le_factorization hslcm0,
          Nat.factorization_lcm ha0 hslcm0, Finsupp.sup_apply, le_sup_iff]
    change p ^ k ∣ Nat.lcm a (s.lcm id) ↔ _
    rw [hlcm_dvd, ih hspos]
    simp only [Finset.mem_insert, exists_eq_or_imp]

lemma c2_lcm_prime_pow_eq_mul {N p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hpk : p ^ k = N + 1) :
    Nat.lcm (c1_lcmUpTo N) (N + 1) = c1_lcmUpTo N * p := by
  set L := c1_lcmUpTo N
  have hLpos : 0 < L := c1_lcmUpTo_pos N
  have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hmem : p ^ (k - 1) ∈ Finset.Icc 1 N := by
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_pow _ _ hp.pos, by omega⟩
  have hdvd_L : p ^ (k - 1) ∣ L := Finset.dvd_lcm hmem
  have hdvd_pk : p ^ (k - 1) ∣ p ^ k := Nat.pow_dvd_pow p (Nat.sub_le k 1)
  have hdvd_gcd : p ^ (k - 1) ∣ Nat.gcd L (p ^ k) := Nat.dvd_gcd hdvd_L hdvd_pk
  have hndvd_L : ¬ (p ^ k ∣ L) := by
    change ¬ (p ^ k ∣ (Finset.Icc 1 N).lcm id)
    rw [c2_prime_pow_dvd_lcm_iff hp (Finset.Icc 1 N)
      (fun m hm => by rw [Finset.mem_Icc] at hm; omega) hk]
    rintro ⟨m, hm, hdvd⟩
    rw [Finset.mem_Icc] at hm
    have hle : p ^ k ≤ m := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨j, hjle, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right L (p ^ k))
  have hj_ge : k - 1 ≤ j := by
    rw [hgcd_eq] at hdvd_gcd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_gcd
  have hj_ne : j ≠ k := by
    intro hjk
    subst hjk
    exact hndvd_L (hgcd_eq ▸ Nat.gcd_dvd_left L (p ^ j))
  have hj_eq : j = k - 1 := by omega
  have hgcd : Nat.gcd L (p ^ k) = p ^ (k - 1) := by rw [hgcd_eq, hj_eq]
  have hmul := Nat.gcd_mul_lcm L (p ^ k)
  rw [hgcd] at hmul
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hpk] at *
  have hmul' : p ^ (k - 1) * Nat.lcm L (N + 1) = p ^ (k - 1) * (L * p) := by
    calc p ^ (k - 1) * Nat.lcm L (N + 1) = L * (N + 1) := hmul
      _ = L * (p ^ (k - 1) * p) := by rw [← hpk, hpow]
      _ = p ^ (k - 1) * (L * p) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)) hmul'

lemma c2_dvd_lcmUpTo_of_not_isPrimePow {N : ℕ} (hnot : ¬ IsPrimePow (N + 1)) :
    N + 1 ∣ c1_lcmUpTo N := by
  set L := c1_lcmUpTo N
  have hL0 : L ≠ 0 := Nat.ne_of_gt (c1_lcmUpTo_pos N)
  rw [← Nat.factorization_le_iff_dvd (Nat.succ_ne_zero N) hL0]
  intro p
  by_cases hfp : (N + 1).factorization p = 0
  · simp [hfp]
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors
      (Finsupp.mem_support_iff.mpr hfp)
    set k := (N + 1).factorization p
    have hk : 0 < k := Nat.pos_of_ne_zero hfp
    have hpk_dvd : p ^ k ∣ N + 1 := Nat.ordProj_dvd (N + 1) p
    have hpk_le : p ^ k ≤ N + 1 := Nat.le_of_dvd (Nat.succ_pos N) hpk_dvd
    have hpk_ne : p ^ k ≠ N + 1 := by
      intro heq
      apply hnot
      rw [← heq]
      exact hp.isPrimePow.pow (Nat.ne_of_gt hk)
    have hmem : p ^ k ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc]
      exact ⟨Nat.one_le_pow _ _ hp.pos, by omega⟩
    have hdvd_L : p ^ k ∣ L := Finset.dvd_lcm hmem
    exact (hp.pow_dvd_iff_le_factorization hL0).mp hdvd_L

lemma c2_log_lcmUpTo_eq_psi (N : ℕ) :
    Real.log (c1_lcmUpTo N : ℝ) = Chebyshev.psi (N : ℝ) := by
  induction N with
  | zero =>
    rw [c2_lcmUpTo_zero, Nat.cast_one, Real.log_one]
    rw [Chebyshev.psi_eq_sum_Icc]
    simp
  | succ N ih =>
    rw [Chebyshev.psi_eq_sum_Icc] at ih ⊢
    rw [Nat.floor_natCast] at ih ⊢
    have hIcc : Finset.Icc 0 (N + 1) = insert (N + 1) (Finset.Icc 0 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ← ih]
    rw [c2_lcmUpTo_succ]
    by_cases hpp : IsPrimePow (N + 1)
    · rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, k, hp, hk, hpk⟩
      rw [c2_lcm_prime_pow_eq_mul hp hk hpk, Nat.cast_mul,
          Real.log_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (c1_lcmUpTo_pos N)))
            (Nat.cast_ne_zero.mpr hp.ne_zero)]
      rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (Nat.ne_of_gt hk),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      ring
    · have hdvd : N + 1 ∣ c1_lcmUpTo N := c2_dvd_lcmUpTo_of_not_isPrimePow hpp
      rw [Nat.lcm_eq_left hdvd]
      have hvm : ArithmeticFunction.vonMangoldt (N + 1) = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
      rw [hvm, zero_add]

lemma c2_neg_log_delta_div_le_const (N : ℕ) (hN : 1 ≤ N) :
    -Real.log (Erdos311.delta N) / (N : ℝ) ≤ Real.log 4 + 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hNpos]
  calc -Real.log (Erdos311.delta N)
      ≤ Real.log (c1_lcmUpTo N : ℝ) := c1_neg_log_delta_le_log_lcm N
    _ = Chebyshev.psi (N : ℝ) := c2_log_lcmUpTo_eq_psi N
    _ ≤ (Real.log 4 + 4) * (N : ℝ) := Chebyshev.psi_le_const_mul_self (le_of_lt hNpos)

lemma c2_delta_le_inv_N (N : ℕ) (hN : 7 ≤ N) :
    Erdos311.delta N ≤ (1 : ℝ) / (N : ℝ) := by
  have hsub : ({2, 3, 6, N} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have hsum : ∑ n ∈ ({2, 3, 6, N} : Finset ℕ), (1 : ℝ) / n = 1 + (1 : ℝ) / (N : ℝ) := by
    have h23 : (2 : ℕ) ∉ ({3, 6, N} : Finset ℕ) := by simp; omega
    have h36 : (3 : ℕ) ∉ ({6, N} : Finset ℕ) := by simp; omega
    have h6N : (6 : ℕ) ∉ ({N} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h23, Finset.sum_insert h36, Finset.sum_insert h6N, Finset.sum_singleton]
    norm_num
    ring
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist : |1 - ∑ n ∈ ({2, 3, 6, N} : Finset ℕ), (1 : ℝ) / n| = (1 : ℝ) / (N : ℝ) := by
    rw [hsum]
    have h1 : (1 : ℝ) - (1 + (1 : ℝ) / (N : ℝ)) = -((1 : ℝ) / (N : ℝ)) := by ring
    rw [h1, abs_neg, abs_of_pos (one_div_pos.mpr hNpos)]
  have hmem : (1 : ℝ) / (N : ℝ) ∈ c1_deltaSet N := by
    refine ⟨ne_of_gt (one_div_pos.mpr hNpos), {2, 3, 6, N}, hsub, hdist.symm⟩
  exact csInf_le (c1_deltaSet_finite N).bddBelow hmem

lemma c2_tendsto_delta_zero :
    Filter.Tendsto Erdos311.delta Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [Filter.eventually_ge_atTop 7] with N hN
  rw [Real.norm_of_nonneg (le_of_lt (c1_delta_pos N))]
  exact c2_delta_le_inv_N N hN

def c3_egyptianChain (m : ℕ) : Finset ℕ :=
  (Finset.Ico 6 m).image (fun j => j * (j + 1))

lemma c3_mul_succ_injOn : Set.InjOn (fun j : ℕ => j * (j + 1)) (Set.univ : Set ℕ) := by
  intro a _ b _ hab
  nlinarith

lemma c3_egyptianChain_sum (m : ℕ) (hm : 6 ≤ m) :
    ∑ n ∈ c3_egyptianChain m, (1 : ℝ) / (n : ℝ) = (1 : ℝ) / 6 - (1 : ℝ) / (m : ℝ) := by
  unfold c3_egyptianChain
  rw [Finset.sum_image (fun a _ b _ hab => c3_mul_succ_injOn (Set.mem_univ a) (Set.mem_univ b) hab)]
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico 6 (k + 1) = insert k (Finset.Ico 6 k) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hk_not : k ∉ Finset.Ico 6 k := by simp
    rw [hIco, Finset.sum_insert hk_not, ih]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring

def c3_egyptianU (m : ℕ) : Finset ℕ :=
  ({2, 3, m} : Finset ℕ) ∪ c3_egyptianChain m

lemma c3_even_of_mem_egyptianChain {m n : ℕ} (hn : n ∈ c3_egyptianChain m) : Even n := by
  unfold c3_egyptianChain at hn
  rw [Finset.mem_image] at hn
  rcases hn with ⟨j, _, rfl⟩
  exact Nat.even_mul_succ_self j

lemma c3_ge_42_of_mem_egyptianChain {m n : ℕ} (hn : n ∈ c3_egyptianChain m) : 42 ≤ n := by
  unfold c3_egyptianChain at hn
  rw [Finset.mem_image] at hn
  rcases hn with ⟨j, hj, rfl⟩
  rw [Finset.mem_Ico] at hj
  nlinarith

lemma c3_le_pred_mul_of_mem_egyptianChain {m n : ℕ} (hn : n ∈ c3_egyptianChain m) :
    n ≤ (m - 1) * m := by
  unfold c3_egyptianChain at hn
  rw [Finset.mem_image] at hn
  rcases hn with ⟨j, hj, rfl⟩
  rw [Finset.mem_Ico] at hj
  have h1 : j ≤ m - 1 := by omega
  have h2 : j + 1 ≤ m := by omega
  exact Nat.mul_le_mul h1 h2

lemma c3_egyptianU_sum (m : ℕ) (hm : 7 ≤ m) (hodd : Odd m) :
    ∑ n ∈ c3_egyptianU m, (1 : ℝ) / (n : ℝ) = 1 := by
  unfold c3_egyptianU
  have hdisj : Disjoint ({2, 3, m} : Finset ℕ) (c3_egyptianChain m) := by
    rw [Finset.disjoint_left]
    intro x hx hxC
    have h42 := c3_ge_42_of_mem_egyptianChain hxC
    have heven := c3_even_of_mem_egyptianChain hxC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · omega
    · omega
    · exact (Nat.not_even_iff_odd.mpr hodd) heven
  rw [Finset.sum_union hdisj, c3_egyptianChain_sum m (by omega)]
  have h23 : (2 : ℕ) ∉ ({3, m} : Finset ℕ) := by simp; omega
  have h3m : (3 : ℕ) ∉ ({m} : Finset ℕ) := by simp; omega
  rw [Finset.sum_insert h23, Finset.sum_insert h3m, Finset.sum_singleton]
  norm_num
  ring

lemma c4_sum_image_mul_inv (S : Finset ℕ) (c : ℕ) (hc : c ≠ 0) :
    ∑ n ∈ S.image (c * ·), (1 : ℝ) / (n : ℝ) =
      (1 : ℝ) / (c : ℝ) * ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
  have hinj : Function.Injective (fun n : ℕ => c * n) := mul_right_injective₀ hc
  rw [Finset.sum_image (fun a _ b _ hab => hinj hab), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.cast_mul, one_div_mul_one_div]

lemma c5_not_dvd_prod_erase_of_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {q : ℕ} (hq : q ∈ P) : ¬ (q ∣ ∏ p ∈ P.erase q, p) := by
  have hqPrime : q.Prime := hP q hq
  rw [hqPrime.prime.dvd_finsetProd_iff]
  rintro ⟨p, hp, hqp⟩
  rw [Finset.mem_erase] at hp
  have hpPrime : p.Prime := hP p hp.2
  exact hp.1 ((Nat.prime_dvd_prime_iff_eq hqPrime hpPrime).mp hqp).symm

lemma c5_prime_reciprocal_sum_injOn {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ => ∑ p ∈ S, (1 : ℝ) / (p : ℝ))
      (P.powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ hEq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  by_contra hne
  have haux : ∀ A B : Finset ℕ, A ⊆ P → B ⊆ P →
      (∑ p ∈ A, (1 : ℝ) / (p : ℝ) = ∑ p ∈ B, (1 : ℝ) / (p : ℝ)) →
      ∀ q ∈ A, q ∈ B := by
    intro A B hAP hBP hAB q hqA
    by_contra hqB
    have hqP : q ∈ P := hAP hqA
    have hqPrime : q.Prime := hP q hqP
    set Q := P.erase q
    set M := ∏ p ∈ Q, p
    have hmul_sub : ∀ C : Finset ℕ, C ⊆ Q →
        (M : ℝ) * ∑ p ∈ C, (1 : ℝ) / (p : ℝ) = ((∑ p ∈ C, M / p : ℕ) : ℝ) := by
      intro C hCQ
      rw [Finset.mul_sum, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hpQ : p ∈ Q := hCQ hp
      have hpP : p ∈ P := Finset.mem_of_mem_erase hpQ
      exact c1_mul_inv_eq_nat_div (hP p hpP).ne_zero (Finset.dvd_prod_of_mem _ hpQ)
    have hBQ : B ⊆ Q := by
      intro p hp
      exact Finset.mem_erase.mpr ⟨fun h => hqB (h ▸ hp), hBP hp⟩
    have hAQ : A.erase q ⊆ Q := Finset.erase_subset_erase q hAP
    have hLHS : (M : ℝ) * ∑ p ∈ A, (1 : ℝ) / (p : ℝ) =
        (M : ℝ) / (q : ℝ) + ((∑ p ∈ A.erase q, M / p : ℕ) : ℝ) := by
      rw [← Finset.add_sum_erase _ _ hqA, mul_add, mul_one_div, hmul_sub _ hAQ]
    have hRHS : (M : ℝ) * ∑ p ∈ B, (1 : ℝ) / (p : ℝ) = ((∑ p ∈ B, M / p : ℕ) : ℝ) :=
      hmul_sub _ hBQ
    have hEqM : (M : ℝ) / (q : ℝ) + ((∑ p ∈ A.erase q, M / p : ℕ) : ℝ) =
        ((∑ p ∈ B, M / p : ℕ) : ℝ) := by
      rw [← hLHS, ← hRHS, hAB]
    set k : ℤ := ((∑ p ∈ B, M / p : ℕ) : ℤ) - ((∑ p ∈ A.erase q, M / p : ℕ) : ℤ)
    have hMq : (M : ℝ) = (q : ℝ) * (k : ℝ) := by
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqPrime.ne_zero
      have hdiv : (M : ℝ) / (q : ℝ) = (k : ℝ) := by
        simp only [k, Int.cast_sub, Int.cast_natCast]
        linarith
      exact ((div_eq_iff hq0).mp hdiv).trans (mul_comm _ _)
    have hMqZ : (M : ℤ) = (q : ℤ) * k := by exact_mod_cast hMq
    have hdvdZ : (q : ℤ) ∣ (M : ℤ) := ⟨k, hMqZ⟩
    have hdvdN : q ∣ M := Int.natCast_dvd_natCast.mp hdvdZ
    exact c5_not_dvd_prod_erase_of_primes hP hqP hdvdN
  exact hne (Finset.Subset.antisymm (fun q hq => haux S₁ S₂ hS₁ hS₂ hEq q hq)
    (fun q hq => haux S₂ S₁ hS₂ hS₁ hEq.symm q hq))

lemma c6_neg_log_delta_nonneg (N : ℕ) : 0 ≤ -Real.log (Erdos311.delta N) := by
  have hlog : Real.log (Erdos311.delta N) ≤ Real.log 1 :=
    Real.log_le_log (c1_delta_pos N) (c1_delta_le_one N)
  rw [Real.log_one] at hlog
  linarith

lemma c6_neg_log_delta_div_nonneg (N : ℕ) :
    0 ≤ -Real.log (Erdos311.delta N) / (N : ℝ) :=
  div_nonneg (c6_neg_log_delta_nonneg N) (Nat.cast_nonneg N)

lemma c6_neg_log_delta_ge_log_N (N : ℕ) (hN : 7 ≤ N) :
    Real.log (N : ℝ) ≤ -Real.log (Erdos311.delta N) := by
  have hle : Erdos311.delta N ≤ (N : ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    exact c2_delta_le_inv_N N hN
  have hlog : Real.log (Erdos311.delta N) ≤ Real.log ((N : ℝ)⁻¹) :=
    Real.log_le_log (c1_delta_pos N) hle
  rw [Real.log_inv] at hlog
  linarith

lemma c6_neg_log_delta_monotone :
    Monotone (fun N : ℕ => -Real.log (Erdos311.delta N)) := by
  intro M N hMN
  have hle : Erdos311.delta N ≤ Erdos311.delta M := c1_delta_antitone hMN
  have hlog : Real.log (Erdos311.delta N) ≤ Real.log (Erdos311.delta M) :=
    Real.log_le_log (c1_delta_pos N) hle
  linarith

lemma c6_neg_log_delta_div_mem_Icc (N : ℕ) (hN : 1 ≤ N) :
    -Real.log (Erdos311.delta N) / (N : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log 4 + 4) :=
  ⟨c6_neg_log_delta_div_nonneg N, c2_neg_log_delta_div_le_const N hN⟩

lemma c6_disjoint_image_mul_2_3 {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) :
    Disjoint (T.image (2 * ·)) (T.image (3 * ·)) := by
  rw [Finset.disjoint_left]
  intro x hx2 hx3
  rw [Finset.mem_image] at hx2 hx3
  rcases hx2 with ⟨p, _hp, rfl⟩
  rcases hx3 with ⟨q, hq, hEq⟩
  have hqPrime : q.Prime := (hT q hq).1
  have hq5 : 5 ≤ q := (hT q hq).2
  have h2 : Nat.Prime 2 := by decide
  have hq2 : 2 = q := (Nat.prime_dvd_prime_iff_eq h2 hqPrime).mp ⟨p - q, by omega⟩
  omega

lemma c6_disjoint_image_mul_2_6 {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) :
    Disjoint (T.image (2 * ·)) (T.image (6 * ·)) := by
  rw [Finset.disjoint_left]
  intro x hx2 hx6
  rw [Finset.mem_image] at hx2 hx6
  rcases hx2 with ⟨p, hp, rfl⟩
  rcases hx6 with ⟨q, _hq, hEq⟩
  have hpPrime : p.Prime := (hT p hp).1
  have hp5 : 5 ≤ p := (hT p hp).2
  have h3 : Nat.Prime 3 := by decide
  have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq h3 hpPrime).mp ⟨q, by omega⟩
  omega

lemma c6_disjoint_image_mul_3_6 {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) :
    Disjoint (T.image (3 * ·)) (T.image (6 * ·)) := by
  rw [Finset.disjoint_left]
  intro x hx3 hx6
  rw [Finset.mem_image] at hx3 hx6
  rcases hx3 with ⟨p, hp, rfl⟩
  rcases hx6 with ⟨q, _hq, hEq⟩
  have hpPrime : p.Prime := (hT p hp).1
  have hp5 : 5 ≤ p := (hT p hp).2
  have h2 : Nat.Prime 2 := by decide
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq h2 hpPrime).mp ⟨q, by omega⟩
  omega

lemma c2_toy_not_mem_unit_sum_of_prime_gt_half {N p : ℕ} {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 N)
    (hU_sum : ∑ n ∈ U, (1 : ℝ) / (n : ℝ) = 1)
    (hp : p.Prime) (hgt : N < 2 * p) : p ∉ U := by
  intro hpU
  have hQ_cast : ((∑ n ∈ U, (1 : ℚ) / (n : ℚ) : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
    push_cast
    exact hU_sum
  have hQ : ∑ n ∈ U, (1 : ℚ) / (n : ℚ) = 1 := Rat.cast_injective hQ_cast
  let P : ℕ := ∏ n ∈ U.erase p, n
  have hU_pos : ∀ n ∈ U, 1 ≤ n ∧ n ≤ N := fun n hn => Finset.mem_Icc.mp (hU_sub hn)
  have hndvd : ∀ n ∈ U.erase p, ¬ (p ∣ n) := by
    intro n hn hdvd
    have hne : n ≠ p := (Finset.mem_erase.mp hn).1
    have hnU : n ∈ U := (Finset.mem_erase.mp hn).2
    rcases hdvd with ⟨k, rfl⟩
    have h1 : 1 ≤ p * k := (hU_pos (p * k) hnU).1
    have h2 : p * k ≤ N := (hU_pos (p * k) hnU).2
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [mul_zero] at h1; omega
      · exact hk
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      subst hk1
      exact hne (mul_one p)
    have hk_ge2 : 2 ≤ k := by omega
    have : 2 * p ≤ p * k := by nlinarith
    omega
  have hp_ndvd_P : ¬ (p ∣ P) := by
    intro hdiv
    rw [hp.prime.dvd_finsetProd_iff] at hdiv
    rcases hdiv with ⟨n, hn, hdvd⟩
    exact hndvd n hn hdvd
  have hP_mul_sum :
      (P : ℚ) * ∑ n ∈ U.erase p, (1 : ℚ) / (n : ℚ) =
        ∑ n ∈ U.erase p, ((P / n : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn_dvd : n ∣ P := Finset.dvd_prod_of_mem (fun m => m) hn
    have hn_pos : 0 < n := (hU_pos n (Finset.mem_erase.mp hn).2).1
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    have hcast : ((P / n : ℕ) : ℚ) * (n : ℚ) = (P : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hn_dvd
    rw [mul_one_div, div_eq_iff hn_ne]
    exact hcast.symm
  have hsplit : (1 : ℚ) / (p : ℚ) + ∑ n ∈ U.erase p, (1 : ℚ) / (n : ℚ) = 1 := by
    rw [Finset.add_sum_erase U (fun n : ℕ => (1 : ℚ) / (n : ℚ)) hpU]
    exact hQ
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmul :
      (P : ℚ) + (p : ℚ) * (∑ n ∈ U.erase p, ((P / n : ℕ) : ℚ)) = (p : ℚ) * (P : ℚ) := by
    have h1 := congrArg (fun x : ℚ => ((p : ℚ) * (P : ℚ)) * x) hsplit
    simp only [mul_one, mul_add] at h1
    have hterm1 : (p : ℚ) * (P : ℚ) * ((1 : ℚ) / (p : ℚ)) = (P : ℚ) := by
      field_simp [hp_ne]
    have hterm2 :
        (p : ℚ) * (P : ℚ) * ∑ n ∈ U.erase p, (1 : ℚ) / (n : ℚ) =
          (p : ℚ) * ∑ n ∈ U.erase p, ((P / n : ℕ) : ℚ) := by
      rw [mul_assoc, hP_mul_sum]
    rw [hterm1, hterm2] at h1
    exact h1
  have hnat : P + p * ∑ n ∈ U.erase p, (P / n) = p * P := by
    exact_mod_cast hmul
  have hp_dvd_P : p ∣ P := by
    have h1 : p ∣ P + p * ∑ n ∈ U.erase p, (P / n) := by
      rw [hnat]
      exact dvd_mul_right p P
    exact (Nat.dvd_add_left (dvd_mul_right p _)).mp h1
  exact hp_ndvd_P hp_dvd_P

lemma c2_not_dvd_unit_sum_of_prime_gt_third {N p : ℕ} {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 N)
    (hU_sum : ∑ n ∈ U, (1 : ℝ) / (n : ℝ) = 1)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hgt : N < 3 * p) :
    ∀ n ∈ U, ¬ (p ∣ n) := by
  intro n₀ hn₀ hdvd₀
  have hQ_cast : ((∑ n ∈ U, (1 : ℚ) / (n : ℚ) : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
    push_cast
    exact hU_sum
  have hQ : ∑ n ∈ U, (1 : ℚ) / (n : ℚ) = 1 := Rat.cast_injective hQ_cast
  have hU_pos : ∀ n ∈ U, 1 ≤ n ∧ n ≤ N := fun n hn => Finset.mem_Icc.mp (hU_sub hn)
  let U_mult : Finset ℕ := U.filter (fun n => p ∣ n)
  let U_rest : Finset ℕ := U.filter (fun n => ¬ (p ∣ n))
  have hU_split : ∑ n ∈ U_mult, (1 : ℚ) / (n : ℚ) + ∑ n ∈ U_rest, (1 : ℚ) / (n : ℚ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not U (fun n => p ∣ n)]
    exact hQ
  have hmult_sub : U_mult ⊆ ({p, 2 * p} : Finset ℕ) := by
    intro n hn
    have hnU : n ∈ U := (Finset.mem_filter.mp hn).1
    have hpn : p ∣ n := (Finset.mem_filter.mp hn).2
    rcases hpn with ⟨k, rfl⟩
    have h1 : 1 ≤ p * k := (hU_pos (p * k) hnU).1
    have h2 : p * k ≤ N := (hU_pos (p * k) hnU).2
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [mul_zero] at h1; omega
      · exact hk
    have hk_le2 : k ≤ 2 := by
      by_contra hk3
      have : 3 * p ≤ p * k := by nlinarith
      omega
    have hk_cases : k = 1 ∨ k = 2 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hk_cases with rfl | rfl
    · left; ring
    · right; ring
  let P : ℕ := ∏ n ∈ U_rest, n
  have hp_ndvd_P : ¬ (p ∣ P) := by
    intro hdiv
    rw [hp.prime.dvd_finsetProd_iff] at hdiv
    rcases hdiv with ⟨n, hn, hdvd⟩
    exact (Finset.mem_filter.mp hn).2 hdvd
  have hP_mul_rest :
      (P : ℚ) * ∑ n ∈ U_rest, (1 : ℚ) / (n : ℚ) =
        ∑ n ∈ U_rest, ((P / n : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn_dvd : n ∣ P := Finset.dvd_prod_of_mem (fun m => m) hn
    have hn_pos : 0 < n := (hU_pos n (Finset.mem_filter.mp hn).1).1
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    have hcast : ((P / n : ℕ) : ℚ) * (n : ℚ) = (P : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hn_dvd
    rw [mul_one_div, div_eq_iff hn_ne]
    exact hcast.symm
  have hmult_ne : U_mult.Nonempty := ⟨n₀, Finset.mem_filter.mpr ⟨hn₀, hdvd₀⟩⟩
  have hcases : U_mult = {p} ∨ U_mult = {2 * p} ∨ U_mult = {p, 2 * p} := by
    by_cases hp_in : p ∈ U_mult <;> by_cases h2p_in : 2 * p ∈ U_mult
    · right; right
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; exact Finset.mem_insert.mp (hmult_sub hx) |>.imp id Finset.mem_singleton.mp
      · rintro (rfl | rfl) <;> assumption
    · left
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have := hmult_sub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · rfl
        · exact absurd hx h2p_in
      · rintro rfl; exact hp_in
    · right; left
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have := hmult_sub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd hx hp_in
        · rfl
      · rintro rfl; exact h2p_in
    · exfalso
      rcases hmult_ne with ⟨x, hx⟩
      have := hmult_sub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact hp_in hx
      · exact h2p_in hx
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_coeff : ∃ c : ℕ, (c = 1 ∨ c = 2 ∨ c = 3) ∧
      (2 * p : ℚ) * ∑ n ∈ U_mult, (1 : ℚ) / (n : ℚ) = (c : ℚ) := by
    rcases hcases with h1 | h2 | h3
    · refine ⟨2, Or.inr (Or.inl rfl), ?_⟩
      rw [h1, Finset.sum_singleton]
      push_cast
      field_simp [hp_ne]
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [h2, Finset.sum_singleton]
      push_cast
      field_simp [hp_ne]
    · refine ⟨3, Or.inr (Or.inr rfl), ?_⟩
      have hne_p2p : p ≠ 2 * p := by omega
      rw [h3, Finset.sum_pair hne_p2p]
      push_cast
      field_simp [hp_ne]
      ring
  rcases h_coeff with ⟨c, hc_val, hc_eq⟩
  have hmul :
      ((c * P : ℕ) : ℚ) + (2 * p : ℚ) * ∑ n ∈ U_rest, ((P / n : ℕ) : ℚ) =
        ((2 * p * P : ℕ) : ℚ) := by
    have h1 := congrArg (fun x : ℚ => ((2 * p : ℚ) * (P : ℚ)) * x) hU_split
    simp only [mul_one, mul_add] at h1
    have hterm1 :
        (2 * p : ℚ) * (P : ℚ) * ∑ n ∈ U_mult, (1 : ℚ) / (n : ℚ) = ((c * P : ℕ) : ℚ) := by
      have : (2 * p : ℚ) * (P : ℚ) * ∑ n ∈ U_mult, (1 : ℚ) / (n : ℚ) =
          ((2 * p : ℚ) * ∑ n ∈ U_mult, (1 : ℚ) / (n : ℚ)) * (P : ℚ) := by ring
      rw [this, hc_eq]
      push_cast
      ring
    have hterm2 :
        (2 * p : ℚ) * (P : ℚ) * ∑ n ∈ U_rest, (1 : ℚ) / (n : ℚ) =
          (2 * p : ℚ) * ∑ n ∈ U_rest, ((P / n : ℕ) : ℚ) := by
      rw [mul_assoc, hP_mul_rest]
    rw [hterm1, hterm2] at h1
    push_cast at h1 ⊢
    exact h1
  have hnat : c * P + 2 * p * ∑ n ∈ U_rest, (P / n) = 2 * p * P := by
    exact_mod_cast hmul
  have hp_dvd_cP : p ∣ c * P := by
    have h1 : p ∣ c * P + 2 * p * ∑ n ∈ U_rest, (P / n) := by
      rw [hnat]
      exact ⟨2 * P, by ring⟩
    have h2 : p ∣ 2 * p * ∑ n ∈ U_rest, (P / n) := ⟨2 * ∑ n ∈ U_rest, (P / n), by ring⟩
    exact (Nat.dvd_add_left h2).mp h1
  rcases hp.dvd_mul.mp hp_dvd_cP with hp_dvd_c | hp_dvd_P
  · have hc_pos : 0 < c := by rcases hc_val with rfl | rfl | rfl <;> omega
    have hle : p ≤ c := Nat.le_of_dvd hc_pos hp_dvd_c
    rcases hc_val with rfl | rfl | rfl <;> omega
  · exact hp_ndvd_P hp_dvd_P

lemma c2_prime_dvd_sum_quot_of_unit_sum {N p : ℕ} {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 N)
    (hU_sum : ∑ n ∈ U, (1 : ℝ) / (n : ℝ) = 1)
    (hp : p.Prime) :
    let K : Finset ℕ := (Finset.Icc 1 (N / p)).filter (fun k => p * k ∈ U)
    p ∣ ∑ k ∈ K, (∏ j ∈ K, j) / k := by
  intro K
  have hQ_cast : ((∑ n ∈ U, (1 : ℚ) / (n : ℚ) : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
    push_cast
    exact hU_sum
  have hQ : ∑ n ∈ U, (1 : ℚ) / (n : ℚ) = 1 := Rat.cast_injective hQ_cast
  have hU_pos : ∀ n ∈ U, 1 ≤ n ∧ n ≤ N := fun n hn => Finset.mem_Icc.mp (hU_sub hn)
  let U_mult : Finset ℕ := U.filter (fun n => p ∣ n)
  let U_rest : Finset ℕ := U.filter (fun n => ¬ (p ∣ n))
  have hU_split : ∑ n ∈ U_mult, (1 : ℚ) / (n : ℚ) + ∑ n ∈ U_rest, (1 : ℚ) / (n : ℚ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not U (fun n => p ∣ n)]
    exact hQ
  have hU_mult_eq : U_mult = K.image (p * ·) := by
    ext n
    simp only [U_mult, K, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hnU, ⟨k, rfl⟩⟩
      have h1 : 1 ≤ p * k := (hU_pos (p * k) hnU).1
      have h2 : p * k ≤ N := (hU_pos (p * k) hnU).2
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [mul_zero] at h1; omega
        · exact hk
      have hkN : k ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact h2)
      exact ⟨k, ⟨⟨hk1, hkN⟩, hnU⟩, rfl⟩
    · rintro ⟨k, ⟨_, hpkU⟩, rfl⟩
      exact ⟨hpkU, dvd_mul_right p k⟩
  have hK_sum : ∑ n ∈ U_mult, (1 : ℚ) / (n : ℚ) =
      (1 : ℚ) / (p : ℚ) * ∑ k ∈ K, (1 : ℚ) / (k : ℚ) := by
    rw [hU_mult_eq, Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      push_cast
      ring
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hp.pos hab
  let Q : ℕ := ∏ j ∈ K, j
  let P : ℕ := ∏ n ∈ U_rest, n
  have hQ_mul : (Q : ℚ) * ∑ k ∈ K, (1 : ℚ) / (k : ℚ) = ∑ k ∈ K, ((Q / k : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk_dvd : k ∣ Q := Finset.dvd_prod_of_mem (fun m => m) hk
    have hk_pos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
    have hcast : ((Q / k : ℕ) : ℚ) * (k : ℚ) = (Q : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hk_dvd
    rw [mul_one_div, div_eq_iff hk_ne]
    exact hcast.symm
  have hP_mul : (P : ℚ) * ∑ n ∈ U_rest, (1 : ℚ) / (n : ℚ) = ∑ n ∈ U_rest, ((P / n : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn_dvd : n ∣ P := Finset.dvd_prod_of_mem (fun m => m) hn
    have hn_pos : 0 < n := (hU_pos n (Finset.mem_filter.mp hn).1).1
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    have hcast : ((P / n : ℕ) : ℚ) * (n : ℚ) = (P : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hn_dvd
    rw [mul_one_div, div_eq_iff hn_ne]
    exact hcast.symm
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmul :
      ((P * ∑ k ∈ K, Q / k : ℕ) : ℚ) +
        ((p * Q * ∑ n ∈ U_rest, P / n : ℕ) : ℚ) =
        ((p * Q * P : ℕ) : ℚ) := by
    have h1 := congrArg (fun x : ℚ => ((p : ℚ) * (Q : ℚ) * (P : ℚ)) * x) hU_split
    simp only [mul_one, mul_add] at h1
    have hterm1 :
        (p : ℚ) * (Q : ℚ) * (P : ℚ) * ∑ n ∈ U_mult, (1 : ℚ) / (n : ℚ) =
          ((P * ∑ k ∈ K, Q / k : ℕ) : ℚ) := by
      rw [hK_sum]
      have hstep :
          (p : ℚ) * (Q : ℚ) * (P : ℚ) * ((1 : ℚ) / (p : ℚ) * ∑ k ∈ K, (1 : ℚ) / (k : ℚ)) =
            (P : ℚ) * ((Q : ℚ) * ∑ k ∈ K, (1 : ℚ) / (k : ℚ)) := by
        field_simp [hp_ne]
      rw [hstep, hQ_mul]
      push_cast
      rfl
    have hterm2 :
        (p : ℚ) * (Q : ℚ) * (P : ℚ) * ∑ n ∈ U_rest, (1 : ℚ) / (n : ℚ) =
          ((p * Q * ∑ n ∈ U_rest, P / n : ℕ) : ℚ) := by
      have hstep :
          (p : ℚ) * (Q : ℚ) * (P : ℚ) * ∑ n ∈ U_rest, (1 : ℚ) / (n : ℚ) =
            (p : ℚ) * (Q : ℚ) * ((P : ℚ) * ∑ n ∈ U_rest, (1 : ℚ) / (n : ℚ)) := by ring
      rw [hstep, hP_mul]
      push_cast
      rfl
    rw [hterm1, hterm2] at h1
    push_cast at h1 ⊢
    exact h1
  have hnat : P * ∑ k ∈ K, Q / k + p * Q * ∑ n ∈ U_rest, P / n = p * Q * P := by
    exact_mod_cast hmul
  have hp_ndvd_P : ¬ (p ∣ P) := by
    intro hdiv
    rw [hp.prime.dvd_finsetProd_iff] at hdiv
    rcases hdiv with ⟨n, hn, hdvd⟩
    exact (Finset.mem_filter.mp hn).2 hdvd
  have hp_dvd_prod : p ∣ P * ∑ k ∈ K, Q / k := by
    have h1 : p ∣ P * ∑ k ∈ K, Q / k + p * Q * ∑ n ∈ U_rest, P / n := by
      rw [hnat]
      exact ⟨Q * P, by ring⟩
    have h2 : p ∣ p * Q * ∑ n ∈ U_rest, P / n := ⟨Q * ∑ n ∈ U_rest, P / n, by ring⟩
    exact (Nat.dvd_add_left h2).mp h1
  rcases hp.dvd_mul.mp hp_dvd_prod with hpP | hpS
  · exact absurd hpP hp_ndvd_P
  · exact hpS

lemma c2_prime_le_sum_quot_of_dvd_unit_sum {N p : ℕ} {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 N)
    (hU_sum : ∑ n ∈ U, (1 : ℝ) / (n : ℝ) = 1)
    (hp : p.Prime)
    (hdiv_ex : ∃ n ∈ U, p ∣ n) :
    let K : Finset ℕ := (Finset.Icc 1 (N / p)).filter (fun k => p * k ∈ U)
    p ≤ ∑ k ∈ K, (∏ j ∈ K, j) / k := by
  intro K
  have hdvd : p ∣ ∑ k ∈ K, (∏ j ∈ K, j) / k :=
    c2_prime_dvd_sum_quot_of_unit_sum hU_sub hU_sum hp
  rcases hdiv_ex with ⟨n₀, hn₀, k₀, rfl⟩
  have hn₀_icc := Finset.mem_Icc.mp (hU_sub hn₀)
  have hk₀_pos : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with rfl | hk
    · simp only [mul_zero] at hn₀_icc; omega
    · exact hk
  have hk₀_le : k₀ ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hn₀_icc.2)
  have hk₀_mem : k₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀_pos, hk₀_le⟩, hn₀⟩
  have hQ_pos : 0 < ∏ j ∈ K, j := by
    apply Finset.prod_pos
    intro j hj
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  have hk₀_dvd : k₀ ∣ ∏ j ∈ K, j := Finset.dvd_prod_of_mem (fun m => m) hk₀_mem
  have hterm_pos : 0 < (∏ j ∈ K, j) / k₀ :=
    Nat.div_pos (Nat.le_of_dvd hQ_pos hk₀_dvd) hk₀_pos
  have hsum_pos : 0 < ∑ k ∈ K, (∏ j ∈ K, j) / k :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk₀_mem)
  exact Nat.le_of_dvd hsum_pos hdvd

lemma c2_prod_Icc_eq_factorial (m : ℕ) : ∏ j ∈ Finset.Icc 1 m, j = m.factorial := by
  induction m with
  | zero => simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty, Nat.factorial_zero]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnot, ih, Nat.factorial_succ]

lemma c2_prime_le_div_mul_factorial_of_dvd_unit_sum {N p : ℕ} {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 N)
    (hU_sum : ∑ n ∈ U, (1 : ℝ) / (n : ℝ) = 1)
    (hp : p.Prime)
    (hdiv_ex : ∃ n ∈ U, p ∣ n) :
    p ≤ (N / p) * (N / p).factorial := by
  let m : ℕ := N / p
  let K : Finset ℕ := (Finset.Icc 1 m).filter (fun k => p * k ∈ U)
  have hle : p ≤ ∑ k ∈ K, (∏ j ∈ K, j) / k :=
    c2_prime_le_sum_quot_of_dvd_unit_sum hU_sub hU_sum hp hdiv_ex
  have hK_sub : K ⊆ Finset.Icc 1 m := Finset.filter_subset _ _
  have hprod_dvd : (∏ j ∈ K, j) ∣ (∏ j ∈ Finset.Icc 1 m, j) :=
    Finset.prod_dvd_prod_of_subset K (Finset.Icc 1 m) (fun j => j) hK_sub
  rw [c2_prod_Icc_eq_factorial] at hprod_dvd
  have hprod_le : ∏ j ∈ K, j ≤ m.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos m) hprod_dvd
  have hK_card : K.card ≤ m := by
    calc
      K.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hK_sub
      _ = m := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have hsum_le : ∑ k ∈ K, (∏ j ∈ K, j) / k ≤ m * m.factorial := by
    calc
      ∑ k ∈ K, (∏ j ∈ K, j) / k ≤ ∑ _k ∈ K, m.factorial := by
        refine Finset.sum_le_sum ?_
        intro k _
        exact le_trans (Nat.div_le_self _ k) hprod_le
      _ = K.card * m.factorial := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ m * m.factorial := Nat.mul_le_mul_right m.factorial hK_card
  exact le_trans hle hsum_le

lemma c2_not_dvd_unit_sum_of_prime_gt_div_mul_factorial {N p : ℕ} {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 N)
    (hU_sum : ∑ n ∈ U, (1 : ℝ) / (n : ℝ) = 1)
    (hp : p.Prime)
    (hgt : (N / p) * (N / p).factorial < p) :
    ∀ n ∈ U, ¬ (p ∣ n) := by
  intro n hn hdvd
  have hle := c2_prime_le_div_mul_factorial_of_dvd_unit_sum hU_sub hU_sum hp ⟨n, hn, hdvd⟩
  omega

lemma c2_not_dvd_unit_sum_of_prime_gt_half {N p : ℕ} {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 N)
    (hU_sum : ∑ n ∈ U, (1 : ℝ) / (n : ℝ) = 1)
    (hp : p.Prime) (hgt : N < 2 * p) :
    ∀ n ∈ U, ¬ (p ∣ n) := by
  have hdiv_le : N / p ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ N / p := by omega
    have hmul : 2 * p ≤ (N / p) * p := Nat.mul_le_mul_right p h2
    have hle : (N / p) * p ≤ N := Nat.div_mul_le_self N p
    omega
  have hfac_lt : (N / p) * (N / p).factorial < p := by
    rcases Nat.eq_zero_or_pos (N / p) with h0 | hpos
    · rw [h0]
      simp only [Nat.factorial_zero, mul_one]
      exact hp.pos
    · have h1 : N / p = 1 := Nat.le_antisymm hdiv_le hpos
      rw [h1]
      simp only [Nat.factorial_one, mul_one]
      exact hp.one_lt
  exact c2_not_dvd_unit_sum_of_prime_gt_div_mul_factorial hU_sub hU_sum hp hfac_lt

def c2_smoothSet (N y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ y)

lemma c2_lcm_smoothSet_le {N y : ℕ} (hN : 1 ≤ N) :
    (c2_smoothSet N y).lcm id ≤ N ^ ((Finset.Icc 1 y).filter Nat.Prime).card := by
  let P : Finset ℕ := (Finset.Icc 1 y).filter Nat.Prime
  let M : ℕ := ∏ p ∈ P, p ^ (Nat.log p N)
  have hM_pos : 0 < M := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hdvd : (c2_smoothSet N y).lcm id ∣ M := by
    refine Finset.lcm_dvd ?_
    intro n hn
    dsimp only [id]
    have hn_icc : n ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hn).1
    have hn_smooth : ∀ p ∈ n.primeFactors, p ≤ y := (Finset.mem_filter.mp hn).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_icc).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn_icc).2
    have hn0 : n ≠ 0 := by omega
    have hfac : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn0
    rw [← hfac]
    have hsub : n.primeFactors ⊆ P := by
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpy : p ≤ y := hn_smooth p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpy⟩, hpr⟩
    have h1 : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) ∣
        (∏ p ∈ n.primeFactors, p ^ (Nat.log p N)) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ ?_
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpow_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hpow_le : p ^ (n.factorization p) ≤ N :=
        le_trans (Nat.le_of_dvd (by omega) hpow_dvd) hnN
      exact Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hpr.one_lt hpow_le)
    exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset n.primeFactors P (fun p => p ^ (Nat.log p N)) hsub)
  have hle_M : (c2_smoothSet N y).lcm id ≤ M := Nat.le_of_dvd hM_pos hdvd
  have hM_le : M ≤ N ^ P.card := by
    calc
      M = ∏ p ∈ P, p ^ (Nat.log p N) := rfl
      _ ≤ ∏ _p ∈ P, N := by
        refine Finset.prod_le_prod ?_
        intro p _hp
        exact Nat.pow_log_le_self p (by omega)
      _ = N ^ P.card := by simp only [Finset.prod_const]
  exact le_trans hle_M hM_le

lemma c2_card_reciprocal_sums_real_eq_rat (N : ℕ) :
    ((Finset.Icc 1 N).powerset.image (fun A : Finset ℕ => ∑ n ∈ A, (1 : ℝ) / (n : ℝ))).card =
      ((Finset.Icc 1 N).powerset.image (fun A : Finset ℕ => ∑ n ∈ A, (1 : ℚ) / (n : ℚ))).card := by
  classical
  have hcomp :
      (Finset.Icc 1 N).powerset.image (fun A : Finset ℕ => ∑ n ∈ A, (1 : ℝ) / (n : ℝ)) =
        ((Finset.Icc 1 N).powerset.image (fun A : Finset ℕ => ∑ n ∈ A, (1 : ℚ) / (n : ℚ))).image
          (fun q : ℚ => (q : ℝ)) := by
    rw [Finset.image_image]
    refine Finset.image_congr ?_
    intro A _
    dsimp only [Function.comp_apply]
    push_cast
    rfl
  rw [hcomp, Finset.card_image_of_injective _ Rat.cast_injective]

lemma c2_psi_eq_sum_Icc_vonMangoldt (N : ℕ) :
    Chebyshev.psi (N : ℝ) = ∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt k := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) ?_).symm
  intro n hn hnot
  have hn0 : n = 0 := by
    simp only [Finset.mem_Icc] at hn hnot
    omega
  subst hn0
  exact ArithmeticFunction.map_zero

lemma c2_neg_log_delta_le_psi (N : ℕ) :
    -Real.log (Erdos311.delta N) ≤ Chebyshev.psi (N : ℝ) := by
  rw [← c2_log_lcmUpTo_eq_psi N]
  exact c1_neg_log_delta_le_log_lcm N

lemma c2_neg_log_delta_div_le_psi_div (N : ℕ) :
    -Real.log (Erdos311.delta N) / (N : ℝ) ≤ Chebyshev.psi (N : ℝ) / (N : ℝ) :=
  div_le_div_of_nonneg_right (c2_neg_log_delta_le_psi N) (Nat.cast_nonneg N)

lemma c2_neg_log_delta_div_le_one_add_eps_of_psi
    (hpsi : Filter.Tendsto (fun x : ℝ => Chebyshev.psi x / x) Filter.atTop (nhds 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, -Real.log (Erdos311.delta N) / (N : ℝ) ≤ 1 + ε := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, Chebyshev.psi x / x < 1 + ε :=
    hpsi.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, Chebyshev.psi (N : ℝ) / (N : ℝ) < 1 + ε :=
    tendsto_natCast_atTop_atTop.eventually h1
  filter_upwards [h2] with N hN
  exact le_trans (c2_neg_log_delta_div_le_psi_div N) (le_of_lt hN)

lemma c2_neg_log_delta_div_le_of_eventually_psi_abs_sub_le {ε : ℝ}
    (h : ∀ᶠ N : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt k) - (N : ℝ)| ≤ ε * (N : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop, -Real.log (Erdos311.delta N) / (N : ℝ) ≤ 1 + ε := by
  filter_upwards [h, Filter.eventually_ge_atTop 1] with N hN hN1
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpsi_le : Chebyshev.psi (N : ℝ) ≤ (1 + ε) * (N : ℝ) := by
    rw [c2_psi_eq_sum_Icc_vonMangoldt]
    have h1 : (∑ k ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt k) - (N : ℝ) ≤ ε * (N : ℝ) :=
      (abs_le.mp hN).2
    linarith
  have hdiv : Chebyshev.psi (N : ℝ) / (N : ℝ) ≤ 1 + ε := by
    rw [div_le_iff₀ hpos]
    exact hpsi_le
  exact le_trans (c2_neg_log_delta_div_le_psi_div N) hdiv

lemma c2_limit_mem_Icc_zero_one_of_psi
    (hpsi : Filter.Tendsto (fun x : ℝ => Chebyshev.psi x / x) Filter.atTop (nhds 1))
    {c : ℝ}
    (hc : Filter.Tendsto (fun N : ℕ => -Real.log (Erdos311.delta N) / (N : ℝ)) Filter.atTop (nhds c)) :
    c ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto' hc (fun N => c6_neg_log_delta_div_nonneg N)
  · exact le_of_tendsto_of_tendsto' hc (hpsi.comp tendsto_natCast_atTop_atTop)
      (fun N => c2_neg_log_delta_div_le_psi_div N)

lemma c2_exp_sandwich_of_tendsto {c : ℝ}
    (hc : Filter.Tendsto (fun N : ℕ => -Real.log (Erdos311.delta N) / (N : ℝ))
      Filter.atTop (nhds c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      Real.exp (-(c + ε) * (N : ℝ)) ≤ Erdos311.delta N ∧
        Erdos311.delta N ≤ Real.exp (-(c - ε) * (N : ℝ)) := by
  have hdist : ∀ᶠ N : ℕ in Filter.atTop,
      |-Real.log (Erdos311.delta N) / (N : ℝ) - c| < ε := by
    rw [Metric.tendsto_atTop] at hc
    rcases hc ε hε with ⟨N₀, hN₀⟩
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    simpa only [Real.dist_eq] using hN₀ N hN
  filter_upwards [hdist, Filter.eventually_ge_atTop 1] with N hN hN1
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdel : 0 < Erdos311.delta N := c1_delta_pos N
  have habs := abs_lt.mp hN
  have h1 : (c - ε) * (N : ℝ) ≤ -Real.log (Erdos311.delta N) := by
    have : c - ε ≤ -Real.log (Erdos311.delta N) / (N : ℝ) := by linarith
    exact (le_div_iff₀ hpos).mp this
  have h2 : -Real.log (Erdos311.delta N) ≤ (c + ε) * (N : ℝ) := by
    have : -Real.log (Erdos311.delta N) / (N : ℝ) ≤ c + ε := by linarith
    exact (div_le_iff₀ hpos).mp this
  constructor
  · rw [← Real.exp_log hdel]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hdel]
    exact Real.exp_le_exp.mpr (by linarith)

lemma c2_tendsto_of_exp_sandwich {c : ℝ}
    (hsand : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in Filter.atTop,
        Real.exp (-(c + ε) * (N : ℝ)) ≤ Erdos311.delta N ∧
          Erdos311.delta N ≤ Real.exp (-(c - ε) * (N : ℝ))) :
    Filter.Tendsto (fun N : ℕ => -Real.log (Erdos311.delta N) / (N : ℝ))
      Filter.atTop (nhds c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hev := (hsand (ε / 2) hhalf).and (Filter.eventually_ge_atTop 1)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨⟨hlo, hhi⟩, hN1⟩
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdel : 0 < Erdos311.delta N := c1_delta_pos N
  have hlog_lo : -(c + ε / 2) * (N : ℝ) ≤ Real.log (Erdos311.delta N) := by
    have := Real.log_le_log (Real.exp_pos _) hlo
    rwa [Real.log_exp] at this
  have hlog_hi : Real.log (Erdos311.delta N) ≤ -(c - ε / 2) * (N : ℝ) := by
    have := Real.log_le_log hdel hhi
    rwa [Real.log_exp] at this
  have hdiv_lo : c - ε / 2 ≤ -Real.log (Erdos311.delta N) / (N : ℝ) := by
    rw [le_div_iff₀ hpos]
    linarith
  have hdiv_hi : -Real.log (Erdos311.delta N) / (N : ℝ) ≤ c + ε / 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma c2_target_of_exp_sandwich
    (hsand : ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in Filter.atTop,
        Real.exp (-(c + ε) * (N : ℝ)) ≤ Erdos311.delta N ∧
          Erdos311.delta N ≤ Real.exp (-(c - ε) * (N : ℝ))) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun N : ℕ => -Real.log (Erdos311.delta N) / (N : ℝ))
        Filter.atTop (nhds c) := by
  rcases hsand with ⟨c, hc, h⟩
  exact ⟨c, hc, c2_tendsto_of_exp_sandwich h⟩

lemma c2_target_of_open_gap
    (h_open : ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun N : ℕ => -Real.log (Erdos311.delta N) / (N : ℝ))
        Filter.atTop (nhds c)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun N : ℕ => -Real.log (Erdos311.delta N) / (N : ℝ))
        Filter.atTop (nhds c) :=
  h_open

lemma c3_disjoint_image_mul_of_coprime6 {S : Finset ℕ} (hS : ∀ n ∈ S, Nat.Coprime n 6)
    {a b : ℕ} (ha : a ∈ ({2, 3, 6} : Finset ℕ)) (hb : b ∈ ({2, 3, 6} : Finset ℕ)) (hab : a ≠ b) :
    Disjoint (S.image (a * ·)) (S.image (b * ·)) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rcases Finset.mem_image.mp hxA with ⟨m, hm, rfl⟩
  rcases Finset.mem_image.mp hxB with ⟨n, hn, hmn⟩
  have hm6 := hS m hm
  have hn6 := hS n hn
  have hm2 : ¬ (2 ∣ m) := fun h => by
    have : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd h (by decide)
    rw [hm6.gcd_eq_one] at this; omega
  have hm3 : ¬ (3 ∣ m) := fun h => by
    have : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd h (by decide)
    rw [hm6.gcd_eq_one] at this; omega
  have hn2 : ¬ (2 ∣ n) := fun h => by
    have : 2 ∣ Nat.gcd n 6 := Nat.dvd_gcd h (by decide)
    rw [hn6.gcd_eq_one] at this; omega
  have hn3 : ¬ (3 ∣ n) := fun h => by
    have : 3 ∣ Nat.gcd n 6 := Nat.dvd_gcd h (by decide)
    rw [hn6.gcd_eq_one] at this; omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact hab rfl
  · exact hm3 ⟨n, by omega⟩
  · exact hm3 ⟨n, by omega⟩
  · exact hn3 ⟨m, by omega⟩
  · exact hab rfl
  · exact hm2 ⟨n, by omega⟩
  · exact hn3 ⟨m, by omega⟩
  · exact hn2 ⟨m, by omega⟩
  · exact hab rfl

lemma c3_delta_le_half_abs_sub_of_unit_embed {N : ℕ} {U S A B : Finset ℕ}
    (hU_sub : U ⊆ Finset.Icc 1 N)
    (hU_sum : ∑ n ∈ U, (1 : ℝ) / (n : ℝ) = 1)
    (hS_cop : ∀ n ∈ S, Nat.Coprime n 6)
    (hS_pos : ∀ n ∈ S, 1 ≤ n ∧ 6 * n ≤ N)
    (h2S : S.image (2 * ·) ⊆ U)
    (h3S : Disjoint (S.image (3 * ·)) U)
    (h6S : Disjoint (S.image (6 * ·)) U)
    (hA : A ⊆ S) (hB : B ⊆ S)
    (hne : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ≠ ∑ n ∈ B, (1 : ℝ) / (n : ℝ)) :
    Erdos311.delta N ≤ (1 / 2 : ℝ) * |∑ n ∈ A, (1 : ℝ) / (n : ℝ) - ∑ n ∈ B, (1 : ℝ) / (n : ℝ)| := by
  let A2 := A.image (2 * ·)
  let B3 := B.image (3 * ·)
  let B6 := B.image (6 * ·)
  let C := (U \ A2) ∪ (B3 ∪ B6)
  have hA2_sub_U : A2 ⊆ U := Finset.Subset.trans (Finset.image_subset_image hA) h2S
  have hB3_disj_U : Disjoint B3 U :=
    Finset.disjoint_of_subset_left (Finset.image_subset_image hB) h3S
  have hB6_disj_U : Disjoint B6 U :=
    Finset.disjoint_of_subset_left (Finset.image_subset_image hB) h6S
  have hB3_disj_B6 : Disjoint B3 B6 := by
    have h := c3_disjoint_image_mul_of_coprime6 hS_cop (a := 3) (b := 6) (by decide) (by decide) (by decide)
    exact Disjoint.mono (Finset.image_subset_image hB) (Finset.image_subset_image hB) h
  have hC_sub : C ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [C, Finset.mem_union, Finset.mem_sdiff] at hx
    rcases hx with ⟨hxU, _⟩ | hxB3 | hxB6
    · exact hU_sub hxU
    · rcases Finset.mem_image.mp hxB3 with ⟨n, hn, rfl⟩
      have ⟨h1, h6⟩ := hS_pos n (hB hn)
      rw [Finset.mem_Icc]; omega
    · rcases Finset.mem_image.mp hxB6 with ⟨n, hn, rfl⟩
      have ⟨h1, h6⟩ := hS_pos n (hB hn)
      rw [Finset.mem_Icc]; omega
  have hdisj_left : Disjoint (U \ A2) (B3 ∪ B6) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hB3_disj_U.symm,
           Finset.disjoint_of_subset_left Finset.sdiff_subset hB6_disj_U.symm⟩
  have hsum_A2 : ∑ n ∈ A2, (1 : ℝ) / (n : ℝ) = (1 / 2 : ℝ) * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) := by
    have h := c4_sum_image_mul_inv A 2 (by decide)
    simpa [A2, div_eq_mul_inv, mul_comm] using h
  have hsum_B3 : ∑ n ∈ B3, (1 : ℝ) / (n : ℝ) = (1 / 3 : ℝ) * ∑ n ∈ B, (1 : ℝ) / (n : ℝ) := by
    have h := c4_sum_image_mul_inv B 3 (by decide)
    simpa [B3, div_eq_mul_inv, mul_comm] using h
  have hsum_B6 : ∑ n ∈ B6, (1 : ℝ) / (n : ℝ) = (1 / 6 : ℝ) * ∑ n ∈ B, (1 : ℝ) / (n : ℝ) := by
    have h := c4_sum_image_mul_inv B 6 (by decide)
    simpa [B6, div_eq_mul_inv, mul_comm] using h
  have hsum_U_sdiff : ∑ n ∈ U \ A2, (1 : ℝ) / (n : ℝ) = 1 - ∑ n ∈ A2, (1 : ℝ) / (n : ℝ) := by
    have h := Finset.sum_sdiff hA2_sub_U (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
    linarith [h, hU_sum]
  have hsum_C : ∑ n ∈ C, (1 : ℝ) / (n : ℝ) =
      1 - (1 / 2 : ℝ) * (∑ n ∈ A, (1 : ℝ) / (n : ℝ) - ∑ n ∈ B, (1 : ℝ) / (n : ℝ)) := by
    dsimp only [C]
    rw [Finset.sum_union hdisj_left, Finset.sum_union hB3_disj_B6, hsum_U_sdiff, hsum_A2, hsum_B3, hsum_B6]
    ring
  have hdiff : |1 - ∑ n ∈ C, (1 : ℝ) / (n : ℝ)| =
      (1 / 2 : ℝ) * |∑ n ∈ A, (1 : ℝ) / (n : ℝ) - ∑ n ∈ B, (1 : ℝ) / (n : ℝ)| := by
    rw [hsum_C]
    have : 1 - (1 - (1 / 2 : ℝ) * (∑ n ∈ A, (1 : ℝ) / (n : ℝ) - ∑ n ∈ B, (1 : ℝ) / (n : ℝ))) =
        (1 / 2 : ℝ) * (∑ n ∈ A, (1 : ℝ) / (n : ℝ) - ∑ n ∈ B, (1 : ℝ) / (n : ℝ)) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hne0 : |1 - ∑ n ∈ C, (1 : ℝ) / (n : ℝ)| ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero (by norm_num) (abs_ne_zero.mpr (sub_ne_zero.mpr hne))
  rw [← hdiff]
  apply csInf_le
  · exact ⟨0, by rintro x ⟨_, _, _, rfl⟩; exact abs_nonneg _⟩
  · exact ⟨hne0, C, hC_sub, rfl⟩

lemma c3_tri_reciprocal_sum_injOn {L R : ℕ} {P : Finset ℕ}
    (hL : 7 ≤ L) (hLR : 3 * R ≤ 4 * L)
    (hP_sub : P ⊆ Finset.Icc L R)
    (hP_prime : ∀ p ∈ P, p.Prime ∧ p % 12 = 1) :
    Set.InjOn (fun A : Finset ℕ => ∑ p ∈ A, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ))
      (P.powerset : Set (Finset ℕ)) := by
  intro A hA B hB hAB
  have hA_sub : A ⊆ P := Finset.mem_powerset.mp (Finset.mem_coe.mp hA)
  have hB_sub : B ⊆ P := Finset.mem_powerset.mp (Finset.mem_coe.mp hB)
  suffices hmain : ∀ X Y : Finset ℕ, X ⊆ P → Y ⊆ P →
      ∑ p ∈ X, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) =
      ∑ p ∈ Y, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) →
      ∀ p ∈ X, p ∈ Y by
    ext x
    exact ⟨hmain A B hA_sub hB_sub hAB x, hmain B A hB_sub hA_sub hAB.symm x⟩
  intro X Y hX hY hXY p hpX
  by_contra hpY
  have hpP : p ∈ P := hX hpX
  have ⟨hp_prime, hp12⟩ := hP_prime p hpP
  have hp_Icc := Finset.mem_Icc.mp (hP_sub hpP)
  let t : ℕ → ℕ := fun q => q * (q + 1) / 2
  have ht_pos : ∀ q ∈ P, 0 < t q := by
    intro q hq
    have hq_Icc := Finset.mem_Icc.mp (hP_sub hq)
    dsimp only [t]
    have hge : 2 ≤ q * (q + 1) := by nlinarith
    exact Nat.div_pos hge (by decide)
  have hp_dvd_tp : p ∣ t p := by
    have h2 : 2 ∣ p + 1 := by omega
    rcases h2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp only [t]
    rw [hk]
    have : p * (2 * k) = 2 * (p * k) := by ring
    rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hp_ndvd_tq : ∀ q ∈ P, q ≠ p → ¬ (p ∣ t q) := by
    intro q hq hqp hdiv
    have ⟨hq_prime, hq12⟩ := hP_prime q hq
    have hq_Icc := Finset.mem_Icc.mp (hP_sub hq)
    have hdiv_mul : p ∣ q * (q + 1) := by
      have h2 : 2 ∣ q + 1 := by omega
      have hmul : 2 * t q = q * (q + 1) := Nat.mul_div_cancel' (dvd_mul_of_dvd_right h2 q)
      rw [← hmul]
      exact dvd_mul_of_dvd_right hdiv 2
    rcases hp_prime.dvd_mul.mp hdiv_mul with h1 | h2
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp h1).symm
    · have hle : q + 1 < 2 * p := by omega
      rcases h2 with ⟨k, hk⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · omega
      · have hk_lt : k < 2 := by nlinarith
        have hk1 : k = 1 := by omega
        rw [hk1, mul_one] at hk
        omega
  let M : ℕ := ∏ q ∈ P.erase p, t q
  have hM_ndvd : ¬ (p ∣ M) := by
    intro hdiv
    have := (hp_prime.prime.dvd_finsetProd_iff t).mp hdiv
    rcases this with ⟨q, hq, hqdiv⟩
    exact hp_ndvd_tq q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq) hqdiv
  have hXY_rat : ∑ q ∈ X, (1 : ℚ) / (t q : ℚ) = ∑ q ∈ Y, (1 : ℚ) / (t q : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa [t] using hXY
  have hmul_eq : (M : ℚ) * (t p : ℚ) * (∑ q ∈ X, (1 : ℚ) / (t q : ℚ)) =
                 (M : ℚ) * (t p : ℚ) * (∑ q ∈ Y, (1 : ℚ) / (t q : ℚ)) := by
    rw [hXY_rat]
  have hterm_eq : ∀ q ∈ P, (M : ℚ) * (t p : ℚ) * ((1 : ℚ) / (t q : ℚ)) =
      (((∏ r ∈ P.erase q, t r) : ℕ) : ℚ) := by
    intro q hq
    have hprodP : M * t p = ∏ r ∈ P, t r := by
      dsimp only [M]
      rw [mul_comm, Finset.mul_prod_erase P t hpP]
    have hprodQ : (∏ r ∈ P.erase q, t r) * t q = ∏ r ∈ P, t r := by
      rw [mul_comm, Finset.mul_prod_erase P t hq]
    have htq0 : (t q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ht_pos q hq))
    rw [← Nat.cast_mul, hprodP, ← hprodQ, Nat.cast_mul]
    field_simp [htq0]
  have hsum_X : (M : ℚ) * (t p : ℚ) * (∑ q ∈ X, (1 : ℚ) / (t q : ℚ)) =
      ((∑ q ∈ X, ∏ r ∈ P.erase q, t r : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun q hq => hterm_eq q (hX hq)
  have hsum_Y : (M : ℚ) * (t p : ℚ) * (∑ q ∈ Y, (1 : ℚ) / (t q : ℚ)) =
      ((∑ q ∈ Y, ∏ r ∈ P.erase q, t r : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun q hq => hterm_eq q (hY hq)
  rw [hsum_X, hsum_Y] at hmul_eq
  have hnat_eq : ∑ q ∈ X, ∏ r ∈ P.erase q, t r = ∑ q ∈ Y, ∏ r ∈ P.erase q, t r :=
    Nat.cast_injective hmul_eq
  have hp_dvd_other : ∀ q ∈ P, q ≠ p → p ∣ ∏ r ∈ P.erase q, t r := by
    intro q _ hqp
    exact dvd_trans hp_dvd_tp (Finset.dvd_prod_of_mem t (Finset.mem_erase.mpr ⟨hqp.symm, hpP⟩))
  have hp_dvd_Y : p ∣ ∑ q ∈ Y, ∏ r ∈ P.erase q, t r := by
    refine Finset.dvd_sum fun q hq => hp_dvd_other q (hY hq) (fun h => hpY (h ▸ hq))
  have hp_dvd_X : p ∣ ∑ q ∈ X, ∏ r ∈ P.erase q, t r := hnat_eq ▸ hp_dvd_Y
  have hsplit : ∑ q ∈ X, ∏ r ∈ P.erase q, t r =
      M + ∑ q ∈ X.erase p, ∏ r ∈ P.erase q, t r := by
    rw [← Finset.add_sum_erase X (fun q => ∏ r ∈ P.erase q, t r) hpX]
  have hp_dvd_Xerase : p ∣ ∑ q ∈ X.erase p, ∏ r ∈ P.erase q, t r := by
    refine Finset.dvd_sum fun q hq =>
      hp_dvd_other q (hX (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq)
  rw [hsplit] at hp_dvd_X
  exact hM_ndvd ((Nat.dvd_add_left hp_dvd_Xerase).mp hp_dvd_X)

lemma c3_exists_abs_sub_le_of_card_ge_two {T : Finset ℝ} {M : ℝ}
    (hT_sub : ∀ x ∈ T, 0 ≤ x ∧ x ≤ M) (hcard : 2 ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ |x - y| ≤ M / ((T.card : ℝ) - 1) := by
  let l := T.sort (· ≤ ·)
  have hl_len : l.length = T.card := Finset.length_sort _
  have hl_sorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hl_nodup : l.Nodup := Finset.sort_nodup T (· ≤ ·)
  have hl_mem : ∀ i (hi : i < l.length), l[i] ∈ T := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  let f : ℕ → ℝ := fun i => l.getD i 0
  have hf_eq : ∀ i (hi : i < l.length), f i = l[i] := fun i hi => List.getD_eq_getElem l 0 hi
  let m := l.length - 1
  have hm_pos : 0 < m := by omega
  have htele : ∀ k : ℕ, ∑ i ∈ Finset.range k, (f (i + 1) - f i) = f k - f 0 := by
    intro k
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_le : ∑ i ∈ Finset.range m, (f (i + 1) - f i) ≤ M := by
    rw [htele m, hf_eq m (by omega), hf_eq 0 (by omega)]
    have h0 := (hT_sub (l[0]'(by omega)) (hl_mem 0 (by omega))).1
    have hm := (hT_sub (l[m]'(by omega)) (hl_mem m (by omega))).2
    linarith
  have hex : ∃ i ∈ Finset.range m, f (i + 1) - f i ≤ M / (m : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_gt : ∑ _i ∈ Finset.range m, (M / (m : ℝ)) <
        ∑ i ∈ Finset.range m, (f (i + 1) - f i) := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      intro i hi
      exact hall i hi
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ M hm_ne] at hsum_gt
    linarith
  rcases hex with ⟨i, hi, hgap⟩
  have hi_lt : i < m := Finset.mem_range.mp hi
  have hle : l[i]'(by omega) ≤ l[i + 1]'(by omega) :=
    List.pairwise_iff_getElem.mp hl_sorted i (i + 1) (by omega) (by omega) (by omega)
  have hne : l[i]'(by omega) ≠ l[i + 1]'(by omega) := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hl_nodup).mp heq
    omega
  have hlt : l[i]'(by omega) < l[i + 1]'(by omega) := lt_of_le_of_ne hle hne
  refine ⟨l[i + 1]'(by omega), hl_mem (i + 1) (by omega),
          l[i]'(by omega), hl_mem i (by omega), ne_of_gt hlt, ?_⟩
  rw [abs_of_pos (sub_pos.mpr hlt)]
  rw [hf_eq (i + 1) (by omega), hf_eq i (by omega)] at hgap
  have hm_eq : (m : ℝ) = (T.card : ℝ) - 1 := by
    dsimp only [m]
    rw [hl_len, Nat.cast_sub (by omega : 1 ≤ T.card), Nat.cast_one]
  rwa [← hm_eq]

lemma c3_neg_log_delta_div_le_log4_add_4 {N : ℕ} (hN : 1 ≤ N) :
    -Real.log (Erdos311.delta N) / (N : ℝ) ≤ Real.log 4 + 4 := by
  have h1 := c2_neg_log_delta_div_le_psi_div N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpsi : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * (N : ℝ) :=
    Chebyshev.psi_le_const_mul_self (le_of_lt hN_pos)
  have h2 : Chebyshev.psi (N : ℝ) / (N : ℝ) ≤ Real.log 4 + 4 :=
    (div_le_iff₀ hN_pos).mpr hpsi
  exact le_trans h1 h2

lemma c3_sum_Icc_inv_mul_succ (L R : ℕ) (hL : 1 ≤ L) (hLR : L ≤ R) :
    ∑ k ∈ Finset.Icc L R, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
      (1 : ℝ) / (L : ℝ) - (1 : ℝ) / ((R : ℝ) + 1) := by
  induction R, hLR using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hL0, hL1]
    ring
  | succ k hLk ih =>
    have hIcc : Finset.Icc L (k + 1) = insert (k + 1) (Finset.Icc L k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc L k := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hk1, hk2]
    ring

lemma c3_tri_sum_le_two_div {L R : ℕ} {P A : Finset ℕ}
    (hL : 1 ≤ L) (hLR_le : L ≤ R) (hP_sub : P ⊆ Finset.Icc L R) (hA_sub : A ⊆ P) :
    ∑ p ∈ A, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ≤ 2 / (L : ℝ) := by
  have h1 : ∑ p ∈ A, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ≤
      ∑ p ∈ P, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => by positivity
  have hterm : ∀ p ∈ P, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) =
      2 * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) + 1))) := by
    intro p hp
    have hpI := Finset.mem_Icc.mp (hP_sub hp)
    have h2p : 2 * (p * (p + 1) / 2) = p * (p + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self p).two_dvd
    have h2p_r : (2 : ℝ) * ((p * (p + 1) / 2 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) + 1) := by
      exact_mod_cast h2p
    have htp_pos : 0 < p * (p + 1) / 2 := by
      have : 2 ≤ p * (p + 1) := by nlinarith only [hL, hpI.1]
      omega
    have htp0 : ((p * (p + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htp_pos)
    rw [← h2p_r]
    field_simp [htp0] <;> ring
  have h2 : ∑ p ∈ P, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) ≤
      2 * ∑ k ∈ Finset.Icc L R, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => by positivity)
      (by norm_num)
  have h3 : ∑ k ∈ Finset.Icc L R, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 / (L : ℝ) := by
    rw [c3_sum_Icc_inv_mul_succ L R hL hLR_le]
    have hR0 : (0 : ℝ) ≤ 1 / ((R : ℝ) + 1) := by positivity
    linarith
  calc ∑ p ∈ A, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ)
      ≤ ∑ p ∈ P, (1 : ℝ) / ((p * (p + 1) / 2 : ℕ) : ℝ) := h1
    _ ≤ 2 * ∑ k ∈ Finset.Icc L R, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := h2
    _ ≤ 2 * (1 / (L : ℝ)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 2 / (L : ℝ) := by ring

lemma c3_tri_coprime6_and_odd_mul3 {p : ℕ} (hp12 : p % 12 = 1) :
    Nat.Coprime (p * (p + 1) / 2) 6 ∧ Odd (3 * (p * (p + 1) / 2)) := by
  obtain ⟨k, hk⟩ : ∃ k, p = 12 * k + 1 := ⟨p / 12, by omega⟩
  have heq : p * (p + 1) / 2 = (12 * k + 1) * (6 * k + 1) := by
    rw [hk]
    have : (12 * k + 1) * (12 * k + 1 + 1) = 2 * ((12 * k + 1) * (6 * k + 1)) := by ring
    rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
  constructor
  · have hmod : p * (p + 1) / 2 % 6 = 1 := by
      rw [heq]
      have h6 : (12 * k + 1) * (6 * k + 1) = 6 * (12 * k * k + 3 * k) + 1 := by ring
      rw [h6]; omega
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, hmod]
    decide
  · rw [heq]
    exact ⟨3 * (36 * k ^ 2 + 9 * k) + 1, by ring⟩

def c4_lcmN (N : ℕ) : ℕ := (Finset.Icc 1 N).lcm id

def c4_scaledSum (N : ℕ) (A : Finset ℕ) : ℕ := ∑ n ∈ A, c4_lcmN N / n

lemma c4_lcmN_pos (N : ℕ) : 0 < c4_lcmN N := by
  rw [c4_lcmN, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro n hn
  simp only [Finset.mem_Icc] at hn
  show n ≠ 0
  omega

lemma c4_scaledSum_modEq_filter_dvd {N p : ℕ} {A : Finset ℕ}
    (hp : p.Prime) (hpN : p ≤ N) (hA : A ⊆ Finset.Icc 1 N) :
    c4_scaledSum N A ≡ ∑ n ∈ A.filter (fun n => p ∣ n), c4_lcmN N / n [MOD p] := by
  rw [c4_scaledSum, ← Finset.sum_filter_add_sum_filter_not A (fun n => p ∣ n)]
  have hdvd : p ∣ ∑ n ∈ A.filter (fun n => ¬p ∣ n), c4_lcmN N / n := by
    apply Finset.dvd_sum
    intro n hn
    simp only [Finset.mem_filter] at hn
    have hnIcc : n ∈ Finset.Icc 1 N := hA hn.1
    have hpIcc : p ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpN⟩
    have hndvd : n ∣ c4_lcmN N := Finset.dvd_lcm hnIcc
    have hpdvd : p ∣ c4_lcmN N := Finset.dvd_lcm hpIcc
    have hmul : p ∣ n * (c4_lcmN N / n) := by
      rwa [Nat.mul_div_cancel' hndvd]
    exact (hp.dvd_mul.mp hmul).resolve_left hn.2
  rcases hdvd with ⟨k, hk⟩
  rw [hk, Nat.ModEq]
  exact Nat.add_mul_mod_self_left _ _ _

lemma c4_scaledSum_cast_real {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    (c4_scaledSum N A : ℝ) = (c4_lcmN N : ℝ) * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) := by
  rw [c4_scaledSum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnIcc : n ∈ Finset.Icc 1 N := hA hn
  have hn0 : (n : ℝ) ≠ 0 := by
    simp only [Finset.mem_Icc] at hnIcc
    exact Nat.cast_ne_zero.mpr (by omega)
  have hdvd : n ∣ c4_lcmN N := Finset.dvd_lcm hnIcc
  rw [Nat.cast_div hdvd hn0]
  ring

lemma c4_scaledSum_cast_rat {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    (c4_scaledSum N A : ℚ) = (c4_lcmN N : ℚ) * ∑ n ∈ A, (1 : ℚ) / (n : ℚ) := by
  rw [c4_scaledSum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnIcc : n ∈ Finset.Icc 1 N := hA hn
  have hn0 : (n : ℚ) ≠ 0 := by
    simp only [Finset.mem_Icc] at hnIcc
    exact Nat.cast_ne_zero.mpr (by omega)
  have hdvd : n ∣ c4_lcmN N := Finset.dvd_lcm hnIcc
  rw [Nat.cast_div hdvd hn0]
  ring

lemma c4_pow_dvd_lcmN_iff {N p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ^ k ∣ c4_lcmN N ↔ p ^ k ≤ N := by
  rw [c4_lcmN, c2_prime_pow_dvd_lcm_iff hp (Finset.Icc 1 N)
    (fun m hm => by simp only [Finset.mem_Icc] at hm; omega) hk]
  constructor
  · rintro ⟨m, hm, hdvd⟩
    simp only [Finset.mem_Icc] at hm
    exact le_trans (Nat.le_of_dvd (by omega) hdvd) hm.2
  · intro hle
    exact ⟨p ^ k, Finset.mem_Icc.mpr ⟨Nat.one_le_pow k p hp.pos, hle⟩, dvd_rfl⟩

lemma c4_factorization_lcmN {N p : ℕ} (hp : p.Prime) :
    (c4_lcmN N).factorization p = if p ≤ N then Nat.log p N else 0 := by
  have hL0 : c4_lcmN N ≠ 0 := (c4_lcmN_pos N).ne'
  split_ifs with hpN
  · have hge : Nat.log p N ≤ (c4_lcmN N).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hL0]
      by_cases h0 : Nat.log p N = 0
      · rw [h0, pow_zero]; exact one_dvd _
      · rw [c4_pow_dvd_lcmN_iff hp (Nat.pos_of_ne_zero h0)]
        exact Nat.pow_log_le_self p (by have := hp.two_le; omega)
    have hlt : ¬ (Nat.log p N + 1 ≤ (c4_lcmN N).factorization p) := by
      rw [← hp.pow_dvd_iff_le_factorization hL0, c4_pow_dvd_lcmN_iff hp (Nat.succ_pos _)]
      exact not_le.mpr (Nat.lt_pow_succ_log_self hp.one_lt N)
    omega
  · have hlt : ¬ (1 ≤ (c4_lcmN N).factorization p) := by
      rw [← hp.pow_dvd_iff_le_factorization hL0, c4_pow_dvd_lcmN_iff hp Nat.one_pos, pow_one]
      exact hpN
    omega

lemma c4_factorization_prod_prime_pow (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) {q : ℕ} :
    (∏ p ∈ S, p ^ f p).factorization q = if q ∈ S then f q else 0 := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hS p hp).ne_zero)]
  rw [Finset.sum_apply']
  split_ifs with hqS
  · rw [Finset.sum_eq_single_of_mem q hqS]
    · simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        (hS q hqS).factorization_self, mul_one]
    · intro p hp hpq
      simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        (hS p hp).factorization, Finsupp.single_apply, if_neg hpq, mul_zero]
  · apply Finset.sum_eq_zero
    intro p hp
    have hpq : p ≠ q := fun h => hqS (h ▸ hp)
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (hS p hp).factorization, Finsupp.single_apply, if_neg hpq, mul_zero]

lemma c4_lcmN_eq_mul_small_large {N K : ℕ} (hKN : K ≤ N) (hKsq : N < (K + 1) ^ 2) :
    c4_lcmN N =
      (∏ p ∈ (Finset.Icc 1 K).filter Nat.Prime, p ^ Nat.log p N) *
      (∏ p ∈ (Finset.Ioc K N).filter Nat.Prime, p) := by
  set Ps := (Finset.Icc 1 K).filter Nat.Prime
  set Pl := (Finset.Ioc K N).filter Nat.Prime
  have hPs_prime : ∀ p ∈ Ps, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hPl_prime : ∀ p ∈ Pl, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hPs0 : ∏ p ∈ Ps, p ^ Nat.log p N ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (hPs_prime p hp).ne_zero
  have hPl0 : ∏ p ∈ Pl, p ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (hPl_prime p hp).ne_zero
  apply Nat.eq_of_factorization_eq (c4_lcmN_pos N).ne' (mul_ne_zero hPs0 hPl0)
  intro q
  by_cases hq : q.Prime
  · rw [c4_factorization_lcmN hq, Nat.factorization_mul hPs0 hPl0, Finsupp.coe_add, Pi.add_apply]
    rw [c4_factorization_prod_prime_pow Ps (fun p => Nat.log p N) hPs_prime]
    have hPl_eq : (∏ p ∈ Pl, p) = ∏ p ∈ Pl, p ^ 1 := by
      apply Finset.prod_congr rfl; intro p _; rw [pow_one]
    rw [hPl_eq, c4_factorization_prod_prime_pow Pl (fun _ => 1) hPl_prime]
    by_cases hqN : q ≤ N
    · rw [if_pos hqN]
      by_cases hqK : q ≤ K
      · have hmemPs : q ∈ Ps := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_lt.le, hqK⟩, hq⟩
        have hnotPl : q ∉ Pl := by
          simp only [Pl, Finset.mem_filter, Finset.mem_Ioc]; omega
        rw [if_pos hmemPs, if_neg hnotPl, add_zero]
      · have hnotPs : q ∉ Ps := by
          simp only [Ps, Finset.mem_filter, Finset.mem_Icc]; omega
        have hmemPl : q ∈ Pl := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hqN⟩, hq⟩
        rw [if_neg hnotPs, if_pos hmemPl, zero_add]
        have hge1 : 1 ≤ Nat.log q N :=
          Nat.le_log_of_pow_le hq.one_lt (by rw [pow_one]; exact hqN)
        have hlt2 : Nat.log q N < 2 := by
          apply Nat.log_lt_of_lt_pow (by have := hq.two_le; omega)
          have hqK1 : K + 1 ≤ q := by omega
          nlinarith
        omega
    · rw [if_neg hqN]
      have hnotPs : q ∉ Ps := by
        simp only [Ps, Finset.mem_filter, Finset.mem_Icc]; omega
      have hnotPl : q ∉ Pl := by
        simp only [Pl, Finset.mem_filter, Finset.mem_Ioc]; omega
      rw [if_neg hnotPs, if_neg hnotPl, add_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]

lemma c4_prod_dvd_of_pairwise_coprime {S : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ a ∈ S, f a ∣ n) :
    (∏ a ∈ S, f a) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact one_dvd n
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)) :=
      hcop.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have hdvd_s : (∏ x ∈ s, f x) ∣ n :=
      ih hcop_s (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hcop_a : Nat.Coprime (f a) (∏ x ∈ s, f x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      have hne : a ≠ x := fun h => ha (h ▸ hx)
      exact hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)) hne
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s)) hdvd_s

lemma c4_abs_sub_one_ge_prod_missing_primes_div_lcm {N : ℕ} {A : Finset ℕ}
    (_hN : 1 ≤ N) (hA : A ⊆ Finset.Icc 1 N)
    (hne : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ≠ 1) :
    (∏ p ∈ (Finset.Ioc (N / 2) N).filter (fun p => p.Prime ∧ p ∉ A), (p : ℝ)) /
      (c4_lcmN N : ℝ) ≤ |1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)| := by
  set P := (Finset.Ioc (N / 2) N).filter (fun p => p.Prime ∧ p ∉ A)
  set D : ℕ := Int.natAbs ((c4_lcmN N : ℤ) - (c4_scaledSum N A : ℤ))
  have hLpos : (0 : ℝ) < (c4_lcmN N : ℝ) := Nat.cast_pos.mpr (c4_lcmN_pos N)
  have hD_cast : (D : ℝ) = (c4_lcmN N : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)| := by
    have h1 : (D : ℝ) = |(c4_lcmN N : ℝ) - (c4_scaledSum N A : ℝ)| := by
      dsimp [D]
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      push_cast
      rfl
    rw [h1, c4_scaledSum_cast_real hA]
    have hfac : (c4_lcmN N : ℝ) - (c4_lcmN N : ℝ) * ∑ n ∈ A, (1 : ℝ) / (n : ℝ) =
        (c4_lcmN N : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)) := by ring
    rw [hfac, abs_mul, abs_of_pos hLpos]
  have hD_pos : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := by omega
    have hmul0 : (c4_lcmN N : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)| = 0 := by
      rw [← hD_cast, hD0, Nat.cast_zero]
    have habs0 : |1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)| = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hLpos.ne'
    have hsub0 : 1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ) = 0 := abs_eq_zero.mp habs0
    exact hne (by linarith)
  have hprod_dvd : (∏ p ∈ P, p) ∣ D := by
    apply c4_prod_dvd_of_pairwise_coprime
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, P, Finset.mem_filter] at hp hq
      exact (Nat.coprime_primes hp.2.1 hq.2.1).mpr hpq
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hfilt : A.filter (fun n => p ∣ n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hpn
        have hnIcc : n ∈ Finset.Icc 1 N := hA hn
        simp only [Finset.mem_Icc] at hnIcc
        rcases hpn with ⟨k, rfl⟩
        have hk1 : k = 1 := by
          have hkpos : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            subst this; omega
          by_contra hk2
          have : 2 ≤ k := by omega
          have : 2 * p ≤ p * k := by nlinarith
          omega
        subst hk1
        rw [mul_one] at hn
        exact hp.2.2 hn
      have hmod : c4_scaledSum N A % p = 0 := by
        have hm := c4_scaledSum_modEq_filter_dvd hp.2.1 hp.1.2 hA
        rw [hfilt, Finset.sum_empty, Nat.ModEq, Nat.zero_mod] at hm
        exact hm
      have hp_dvd_S : p ∣ c4_scaledSum N A := Nat.dvd_of_mod_eq_zero hmod
      have hp_dvd_L : p ∣ c4_lcmN N :=
        Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.2.1.one_lt.le, hp.1.2⟩)
      have hz : (p : ℤ) ∣ (c4_lcmN N : ℤ) - (c4_scaledSum N A : ℤ) :=
        dvd_sub (Int.natCast_dvd_natCast.mpr hp_dvd_L) (Int.natCast_dvd_natCast.mpr hp_dvd_S)
      exact Int.natCast_dvd.mp hz
  have hle_nat : ∏ p ∈ P, p ≤ D := Nat.le_of_dvd hD_pos hprod_dvd
  have hle_real : (∏ p ∈ P, (p : ℝ)) ≤ (D : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr hle_nat
  rw [div_le_iff₀ hLpos]
  linarith

lemma c4_eq_of_div_mod_small_large {N K x y : ℕ} (hKN : K ≤ N) (hKsq : N < (K + 1) ^ 2)
    (hdiv : x / c4_lcmN N = y / c4_lcmN N)
    (hmodS : x % (∏ p ∈ (Finset.Icc 1 K).filter Nat.Prime, p ^ Nat.log p N) =
             y % (∏ p ∈ (Finset.Icc 1 K).filter Nat.Prime, p ^ Nat.log p N))
    (hmodL : ∀ p ∈ (Finset.Ioc K N).filter Nat.Prime, x % p = y % p) :
    x = y := by
  set Ps := (Finset.Icc 1 K).filter Nat.Prime
  set Pl := (Finset.Ioc K N).filter Nat.Prime
  set M_s := ∏ p ∈ Ps, p ^ Nat.log p N
  set M_l := ∏ p ∈ Pl, p
  set d : ℕ := Int.natAbs ((x : ℤ) - (y : ℤ))
  have hdvd_of_mod : ∀ m : ℕ, x % m = y % m → m ∣ d := by
    intro m hm
    have hmeq : (x : ℤ) ≡ (y : ℤ) [ZMOD (m : ℤ)] := Int.natCast_modEq_iff.mpr hm
    exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hmeq.symm)
  have hMs_dvd : M_s ∣ d := hdvd_of_mod M_s hmodS
  have hMl_dvd : M_l ∣ d := by
    apply c4_prod_dvd_of_pairwise_coprime
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, Pl, Finset.mem_filter] at hp hq
      exact (Nat.coprime_primes hp.2 hq.2).mpr hpq
    · intro p hp
      exact hdvd_of_mod p (hmodL p hp)
  have hcop : Nat.Coprime M_s M_l := by
    apply Nat.Coprime.prod_left
    intro q hq
    apply Nat.Coprime.prod_right
    intro p hp
    simp only [Ps, Pl, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hq hp
    have hqp : q ≠ p := by omega
    exact ((Nat.coprime_primes hq.2 hp.2).mpr hqp).pow_left _
  have hL_dvd : c4_lcmN N ∣ d := by
    rw [c4_lcmN_eq_mul_small_large hKN hKsq]
    exact hcop.mul_dvd_of_dvd_of_dvd hMs_dvd hMl_dvd
  have hmodL_eq : x % c4_lcmN N = y % c4_lcmN N := by
    have hz : (c4_lcmN N : ℤ) ∣ (x : ℤ) - (y : ℤ) := Int.natCast_dvd.mpr hL_dvd
    have hmeq : (x : ℤ) ≡ (y : ℤ) [ZMOD (c4_lcmN N : ℤ)] :=
      (Int.modEq_iff_dvd.mpr hz).symm
    exact Int.natCast_modEq_iff.mp hmeq
  calc x = c4_lcmN N * (x / c4_lcmN N) + x % c4_lcmN N := (Nat.div_add_mod x (c4_lcmN N)).symm
    _ = c4_lcmN N * (y / c4_lcmN N) + y % c4_lcmN N := by rw [hdiv, hmodL_eq]
    _ = y := Nat.div_add_mod y (c4_lcmN N)

lemma c4_scaledSum_div_lcmN_lt {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    c4_scaledSum N A / c4_lcmN N < N + 1 := by
  have hle : c4_scaledSum N A ≤ N * c4_lcmN N := by
    calc c4_scaledSum N A = ∑ n ∈ A, c4_lcmN N / n := rfl
      _ ≤ ∑ _n ∈ A, c4_lcmN N := Finset.sum_le_sum (fun n _ => Nat.div_le_self _ _)
      _ = A.card * c4_lcmN N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Finset.Icc 1 N).card * c4_lcmN N := Nat.mul_le_mul_right _ (Finset.card_le_card hA)
      _ = N * c4_lcmN N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hdiv : c4_scaledSum N A / c4_lcmN N ≤ N :=
    Nat.div_le_of_le_mul (by rw [mul_comm]; exact hle)
  omega

def c5_P1 (N : ℕ) : Finset ℕ := (Finset.Ioc (N / 2) N).filter Nat.Prime

def c5_Lsmall (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 (N / 2)).filter Nat.Prime, p ^ Nat.log p N

def c5_M1 (N : ℕ) : ℕ := ∏ p ∈ c5_P1 N, p

lemma c5_lcmN_eq_Lsmall_mul_M1 {N : ℕ} (hN : 2 ≤ N) :
    c4_lcmN N = c5_Lsmall N * c5_M1 N := by
  have hKN : N / 2 ≤ N := by omega
  have hKsq : N < (N / 2 + 1) ^ 2 := by
    have h1 : N ≤ 2 * (N / 2) + 1 := by omega
    have h2 : 1 ≤ N / 2 := by omega
    nlinarith
  exact c4_lcmN_eq_mul_small_large hKN hKsq

lemma c5_Lsmall_pos (N : ℕ) : 0 < c5_Lsmall N := by
  unfold c5_Lsmall
  refine Finset.prod_pos ?_
  intro p hp
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  exact pow_pos hpr.pos _

lemma c5_M1_pos (N : ℕ) : 0 < c5_M1 N := by
  unfold c5_M1 c5_P1
  refine Finset.prod_pos ?_
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

lemma c5_coprime_Lsmall_M1 (N : ℕ) : Nat.Coprime (c5_Lsmall N) (c5_M1 N) := by
  unfold c5_Lsmall c5_M1 c5_P1
  refine Nat.Coprime.prod_left ?_
  intro p hp
  refine Nat.Coprime.pow_left _ ?_
  refine Nat.Coprime.prod_right ?_
  intro q hq
  have hp_mem := Finset.mem_filter.mp hp
  have hq_mem := Finset.mem_filter.mp hq
  have hp_le : p ≤ N / 2 := (Finset.mem_Icc.mp hp_mem.1).2
  have hq_gt : N / 2 < q := (Finset.mem_Ioc.mp hq_mem.1).1
  have hpq : p ≠ q := by omega
  exact (Nat.coprime_primes hp_mem.2 hq_mem.2).2 hpq

lemma c5_filter_dvd_eq_singleton {N p : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hpA : p ∈ A) (hpP1 : p ∈ c5_P1 N) :
    A.filter (fun n => p ∣ n) = {p} := by
  have hp_mem := Finset.mem_filter.mp hpP1
  have hp_gt : N / 2 < p := (Finset.mem_Ioc.mp hp_mem.1).1
  ext n
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hnA, ⟨k, rfl⟩⟩
    have hn_Icc := Finset.mem_Icc.mp (hA hnA)
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      omega
    have hk2 : k < 2 := by
      by_contra hk_ge
      have h2p : 2 * p ≤ p * k := by nlinarith
      omega
    have hk_eq : k = 1 := by omega
    rw [hk_eq, mul_one]
  · rintro rfl
    exact ⟨hpA, dvd_refl _⟩

lemma c5_coprime_split_ne_one {N : ℕ} {A : Finset ℕ} (_hN : 2 ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (hP : (A ∩ c5_P1 N).Nonempty) :
    ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ≠ 1 := by
  rcases hP with ⟨p, hp⟩
  rw [Finset.mem_inter] at hp
  rcases hp with ⟨hpA, hpP1⟩
  have hp_mem := Finset.mem_filter.mp hpP1
  have hp_prime : p.Prime := hp_mem.2
  have hp_gt : N / 2 < p := (Finset.mem_Ioc.mp hp_mem.1).1
  have hp_le : p ≤ N := (Finset.mem_Ioc.mp hp_mem.1).2
  have hfilt : A.filter (fun n => p ∣ n) = {p} :=
    c5_filter_dvd_eq_singleton hA hpA hpP1
  have hmod : c4_scaledSum N A ≡ c4_lcmN N / p [MOD p] := by
    have h1 := c4_scaledSum_modEq_filter_dvd hp_prime hp_le hA
    rw [hfilt, Finset.sum_singleton] at h1
    exact h1
  have hp_dvd : p ∣ c4_lcmN N := by
    have h1 := (c4_pow_dvd_lcmN_iff (N := N) hp_prime (by norm_num : 0 < 1)).2
      (by simpa only [pow_one] using hp_le)
    simpa only [pow_one] using h1
  have hnot_dvd : ¬ p ∣ c4_lcmN N / p := by
    intro hdiv
    have hp2_dvd : p ^ 2 ∣ c4_lcmN N := by
      rw [sq]
      have hmul : p * p ∣ p * (c4_lcmN N / p) := Nat.mul_dvd_mul_left p hdiv
      rwa [Nat.mul_div_cancel' hp_dvd] at hmul
    have hp2_le : p ^ 2 ≤ N :=
      (c4_pow_dvd_lcmN_iff (N := N) hp_prime (by norm_num : 0 < 2)).1 hp2_dvd
    have hp2 : 2 ≤ p := hp_prime.two_le
    have h2p : N < 2 * p := by omega
    nlinarith
  intro hsum
  have hcast : (c4_scaledSum N A : ℝ) = (c4_lcmN N : ℝ) := by
    rw [c4_scaledSum_cast_real hA, hsum, mul_one]
  have heq : c4_scaledSum N A = c4_lcmN N := Nat.cast_injective hcast
  rw [heq] at hmod
  rw [Nat.ModEq] at hmod
  have h0 : c4_lcmN N % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
  have hrem0 : (c4_lcmN N / p) % p = 0 := by omega
  exact hnot_dvd (Nat.dvd_of_mod_eq_zero hrem0)

lemma c5_delta_le_of_coprime_split {N : ℕ} {A_s P_in : Finset ℕ} (hN : 2 ≤ N)
    (hAs : A_s ⊆ Finset.Icc 1 N \ c5_P1 N) (hPin : P_in ⊆ c5_P1 N) (hne : P_in.Nonempty) :
    Erdos311.delta N ≤ |1 - (∑ n ∈ A_s, (1 : ℝ) / (n : ℝ) + ∑ p ∈ P_in, (1 : ℝ) / (p : ℝ))| := by
  have hdisj : Disjoint A_s P_in := by
    rw [Finset.disjoint_left]
    intro x hxAs hxPin
    exact (Finset.mem_sdiff.mp (hAs hxAs)).2 (hPin hxPin)
  have hP1_sub : c5_P1 N ⊆ Finset.Icc 1 N := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_Ioc := Finset.mem_Ioc.mp hp_mem.1
    exact Finset.mem_Icc.mpr ⟨by omega, hp_Ioc.2⟩
  have hA_sub : A_s ∪ P_in ⊆ Finset.Icc 1 N := by
    refine Finset.union_subset ?_ (hPin.trans hP1_sub)
    intro x hx
    exact (Finset.mem_sdiff.mp (hAs hx)).1
  have hA_inter : ((A_s ∪ P_in) ∩ c5_P1 N).Nonempty := by
    rcases hne with ⟨p, hp⟩
    exact ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hp, hPin hp⟩⟩
  have hne_one : ∑ n ∈ A_s ∪ P_in, (1 : ℝ) / (n : ℝ) ≠ 1 :=
    c5_coprime_split_ne_one hN hA_sub hA_inter
  have hsum_union : ∑ n ∈ A_s ∪ P_in, (1 : ℝ) / (n : ℝ) =
      ∑ n ∈ A_s, (1 : ℝ) / (n : ℝ) + ∑ p ∈ P_in, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_union hdisj
  have hmem : |1 - ∑ n ∈ A_s ∪ P_in, (1 : ℝ) / (n : ℝ)| ∈
      {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)|} := by
    refine ⟨?_, A_s ∪ P_in, hA_sub, rfl⟩
    rw [abs_ne_zero, sub_ne_zero]
    exact hne_one.symm
  have hbdd : BddBelow {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / (n : ℝ)|} := by
    refine ⟨0, ?_⟩
    rintro x ⟨_, A, _, rfl⟩
    exact abs_nonneg _
  rw [← hsum_union]
  exact csInf_le hbdd hmem

lemma c5_dvd_lcmN_of_mem_Icc {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    n ∣ c4_lcmN N := by
  have hn_bounds := Finset.mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hlcm0 : c4_lcmN N ≠ 0 := (c4_lcmN_pos N).ne'
  rw [← Nat.factorization_le_iff_dvd hn0 hlcm0]
  intro p
  by_cases hp : p.Prime
  · by_cases hk : n.factorization p = 0
    · simp only [hk, Nat.zero_le]
    · have hk_pos : 0 < n.factorization p := Nat.pos_of_ne_zero hk
      have hpow_dvd_n : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
      have hpow_le_n : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) hpow_dvd_n
      have hpow_le_N : p ^ n.factorization p ≤ N := le_trans hpow_le_n hn_bounds.2
      have hpow_dvd_lcm : p ^ n.factorization p ∣ c4_lcmN N :=
        (c4_pow_dvd_lcmN_iff hp hk_pos).2 hpow_le_N
      exact (hp.pow_dvd_iff_le_factorization hlcm0).1 hpow_dvd_lcm
  · simp only [Nat.factorization_eq_zero_of_not_prime n hp, Nat.zero_le]

lemma c5_dvd_Lsmall_of_not_mem_P1 {N n : ℕ} (hN : 2 ≤ N)
    (hn : n ∈ Finset.Icc 1 N) (hnP : n ∉ c5_P1 N) :
    n ∣ c5_Lsmall N := by
  have hdvd : n ∣ c5_Lsmall N * c5_M1 N := by
    rw [← c5_lcmN_eq_Lsmall_mul_M1 hN]
    exact c5_dvd_lcmN_of_mem_Icc hn
  have hcop : Nat.Coprime n (c5_M1 N) := by
    unfold c5_M1
    refine Nat.Coprime.prod_right ?_
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := hp_mem.2
    have hp_gt : N / 2 < p := (Finset.mem_Ioc.mp hp_mem.1).1
    refine (hp_prime.coprime_iff_not_dvd.2 ?_).symm
    intro hpn
    rcases hpn with ⟨k, rfl⟩
    have hn_bounds := Finset.mem_Icc.mp hn
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      subst hkeq
      omega
    have hk2 : k < 2 := by
      by_contra hk_ge
      have h2p : 2 * p ≤ p * k := by nlinarith
      omega
    have hkeq : k = 1 := by omega
    rw [hkeq, mul_one] at hnP
    exact hnP hp
  exact hcop.dvd_of_dvd_mul_right hdvd

lemma c5_scaledSum_split {N : ℕ} {A : Finset ℕ} (hN : 2 ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) :
    c4_scaledSum N A =
      (∑ n ∈ A \ c5_P1 N, c5_Lsmall N / n) * c5_M1 N +
      c5_Lsmall N * (∑ p ∈ A ∩ c5_P1 N, c5_M1 N / p) := by
  apply Nat.cast_injective (R := ℝ)
  rw [c4_scaledSum_cast_real hA, c5_lcmN_eq_Lsmall_mul_M1 hN]
  have hsplit : A = (A \ c5_P1 N) ∪ (A ∩ c5_P1 N) := (Finset.sdiff_union_inter A (c5_P1 N)).symm
  have hdisj : Disjoint (A \ c5_P1 N) (A ∩ c5_P1 N) := Finset.disjoint_sdiff_inter A (c5_P1 N)
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  push_cast
  rw [mul_add]
  congr 1
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hn_sdiff := Finset.mem_sdiff.mp hn
    have hn_Icc := hA hn_sdiff.1
    have hn_pos : 0 < n := by
      have := (Finset.mem_Icc.mp hn_Icc).1
      omega
    have hn_dvd : n ∣ c5_Lsmall N := c5_dvd_Lsmall_of_not_mem_P1 hN hn_Icc hn_sdiff.2
    rw [Nat.cast_div hn_dvd (Nat.cast_ne_zero.mpr hn_pos.ne')]
    ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hp_P1 : p ∈ c5_P1 N := (Finset.mem_inter.mp hp).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp_P1).2
    have hp_dvd : p ∣ c5_M1 N := Finset.dvd_prod_of_mem _ hp_P1
    rw [Nat.cast_div hp_dvd (Nat.cast_ne_zero.mpr hp_prime.ne_zero)]
    ring

lemma c5_min_mod_le_natAbs_sub (t M : ℕ) (hM : 0 < M) (z : ℤ) :
    min (t % M) (M - t % M) ≤ Int.natAbs (z * (M : ℤ) - (t : ℤ)) := by
  set q : ℕ := t / M
  set r : ℕ := t % M
  have hdiv : (t : ℤ) = (q : ℤ) * (M : ℤ) + (r : ℤ) := by
    have h : M * q + r = t := Nat.div_add_mod t M
    have hz : ((M * q + r : ℕ) : ℤ) = (t : ℤ) := by rw [h]
    push_cast at hz
    linarith
  have hrem : r < M := Nat.mod_lt t hM
  have hdiff : z * (M : ℤ) - (t : ℤ) = (z - (q : ℤ)) * (M : ℤ) - (r : ℤ) := by
    rw [hdiv]; ring
  rw [hdiff]
  by_cases hle : z - (q : ℤ) ≤ 0
  · have h1 : (z - (q : ℤ)) * (M : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg M)
    have h2 : (r : ℤ) ≤ -((z - (q : ℤ)) * (M : ℤ) - (r : ℤ)) := by linarith
    have h3 : r ≤ Int.natAbs ((z - (q : ℤ)) * (M : ℤ) - (r : ℤ)) := by omega
    exact le_trans (min_le_left _ _) h3
  · have hge : 1 ≤ z - (q : ℤ) := by omega
    have h1 : (M : ℤ) ≤ (z - (q : ℤ)) * (M : ℤ) := by nlinarith
    have h2 : ((M - r : ℕ) : ℤ) ≤ (z - (q : ℤ)) * (M : ℤ) - (r : ℤ) := by omega
    have h3 : M - r ≤ Int.natAbs ((z - (q : ℤ)) * (M : ℤ) - (r : ℤ)) := by omega
    exact le_trans (min_le_right _ _) h3
