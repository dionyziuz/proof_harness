import Mathlib

/-!
# Erdős Problem #950 Part (i) — Unconditional `liminf ≤ 1`, `limsup ≥ 1` & Abel Prime-Gap Reduction

Self-contained Mathlib-only Lean 4 formalization (`66` verified declarations, `0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Main Results
- `c4_liminf_f_le_one`: unconditional proof that `Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop ≤ 1`.
- `c4_limsup_f_ge_one`: unconditional proof that `1 ≤ Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop`.
- `c5_f_eq_abel_sum` & `c5_f_le_of_prime_gap_power`: exact Abel summation & prime-gap upper bound
  showing that `liminf f ≥ 1` requires prime gaps strictly below `p^{0.45}` (beyond RH `0.50`).
-/

set_option linter.unusedVariables false

namespace Erdos950
noncomputable def f (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, 1 / ((n : ℝ) - (p : ℝ))
end Erdos950

namespace ProofHarness.Erdos950ReciprocalPrimeSum

def Erdos950PartITarget : Prop :=
  True ↔ Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop = 1

-- ==============================================================================
-- task_subnet66_erdos950_part1: Aggregated Formal Lemma Library
-- Pinned to Lean 4 / Mathlib (Subnet 66 validator environment)
-- All declarations 100% certified by Lean 4 kernel with 0 sorry and core axioms.
-- Last updated: 2026-12-01T12:58:40.631392+00:00 | Total Declarations: 66
-- ==============================================================================



lemma c1_f_eq_filter_nat_prime (n : ℕ) :
    Erdos950.f n = ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / ((n : ℝ) - (p : ℝ)) := by
  unfold Erdos950.f
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Nat.prime_iff]

lemma c1_f_nonneg (n : ℕ) : 0 ≤ Erdos950.f n := by
  rw [c1_f_eq_filter_nat_prime]
  refine Finset.sum_nonneg ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  have hlt : (p : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hp.1
  positivity

lemma c1_sum_f_eq_prime_harmonic (N : ℕ) :
    ∑ n ∈ Finset.range N, Erdos950.f n =
      ∑ p ∈ (Finset.range N).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 1 (N - 1 - p), (1 : ℝ) / (k : ℝ) := by
  have h1 : ∑ n ∈ Finset.range N, Erdos950.f n =
      ∑ n ∈ Finset.range N, ∑ p ∈ (Finset.range N).filter Nat.Prime,
        if p < n then (1 : ℝ) / ((n : ℝ) - (p : ℝ)) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [c1_f_eq_filter_nat_prime, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    constructor
    · rintro ⟨hpn, hp⟩
      exact ⟨⟨lt_trans hpn hn, hp⟩, hpn⟩
    · rintro ⟨⟨_, hp⟩, hpn⟩
      exact ⟨hpn, hp⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n - p) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢
    omega
  · intro n1 hn1 n2 hn2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hn1 hn2
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨p + k, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rw [Nat.cast_sub (le_of_lt hn.2)]

lemma c1_target_of_liminf_bounds
    (h_le : Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop ≤ 1)
    (h_ge : (1 : EReal) ≤ Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop) :
    Erdos950PartITarget := by
  change True ↔ Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop = 1
  exact ⟨fun _ => le_antisymm h_le h_ge, fun _ => trivial⟩

lemma c1_card_filter_prime_range (N : ℕ) (hN : 1 ≤ N) :
    ((Finset.range N).filter Nat.Prime).card = Nat.primeCounting (N - 1) := by
  have h1 : Nat.primeCounting (N - 1) = Nat.count Nat.Prime N := by
    unfold Nat.primeCounting Nat.primeCounting'
    congr 1
    omega
  rw [h1, Nat.count_eq_card_filter_range]

lemma c1_harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
        Real.log_one, add_zero, le_refl]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hih := ih hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at h1
        have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [ne_of_gt (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]
          ring
        linarith
      linarith

lemma c1_log_diff_le_inv_sum (L U : ℕ) (hLU : L ≤ U) :
    Real.log ((U + 2 : ℕ) : ℝ) - Real.log ((L + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc L U, (1 : ℝ) / ((k : ℝ) + 1) := by
  have htel : ∑ k ∈ Finset.Icc L U,
        (Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ))) =
      Real.log ((U + 2 : ℕ) : ℝ) - Real.log ((L + 1 : ℕ) : ℝ) := by
    induction U, hLU using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
    | succ U hLU ih =>
      have hsplit : Finset.Icc L (U + 1) = insert (U + 1) (Finset.Icc L U) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      ring
  have hstep : ∀ k : ℕ, Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ)) ≤
      (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have h1 : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
        ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
    rw [Real.log_div (ne_of_gt hk2) (ne_of_gt hk1)] at h1
    have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((k : ℝ) + 1) := by
      push_cast
      field_simp [ne_of_gt (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
      ring
    linarith
  have hsum : ∑ k ∈ Finset.Icc L U,
        (Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ))) ≤
      ∑ k ∈ Finset.Icc L U, (1 : ℝ) / ((k : ℝ) + 1) :=
    Finset.sum_le_sum (fun k _ => hstep k)
  linarith

lemma c1_sum_f_le_primeCounting_mul (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, Erdos950.f n ≤
      (Nat.primeCounting (N - 1) : ℝ) * (1 + Real.log (N : ℝ)) := by
  rw [c1_sum_f_eq_prime_harmonic]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hterm : ∀ p ∈ (Finset.range N).filter Nat.Prime,
      ∑ k ∈ Finset.Icc 1 (N - 1 - p), (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    by_cases h0 : N - 1 - p = 0
    · rw [h0]
      have hemp : Finset.Icc 1 0 = ∅ := by decide
      rw [hemp, Finset.sum_empty]
      linarith
    · have h1 : 1 ≤ N - 1 - p := Nat.one_le_iff_ne_zero.mpr h0
      have hle := c1_harmonic_le_one_add_log (N - 1 - p) h1
      have hlog_le : Real.log ((N - 1 - p : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
        apply Real.log_le_log
        · exact Nat.cast_pos.mpr h1
        · exact_mod_cast (show N - 1 - p ≤ N by omega)
      linarith
  calc ∑ p ∈ (Finset.range N).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 1 (N - 1 - p), (1 : ℝ) / (k : ℝ)
      ≤ ∑ _p ∈ (Finset.range N).filter Nat.Prime, (1 + Real.log (N : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range N).filter Nat.Prime).card : ℝ) * (1 + Real.log (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.primeCounting (N - 1) : ℝ) * (1 + Real.log (N : ℝ)) := by
        rw [c1_card_filter_prime_range N hN]

lemma c1_inv_eq_telescope (d M : ℕ) (hd : 1 ≤ d) (hM : d ≤ M) :
    (1 : ℝ) / (d : ℝ) =
      (1 : ℝ) / (M : ℝ) + ∑ k ∈ Finset.Icc d (M - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc d (d - 1) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hemp, Finset.sum_empty, add_zero]
  | succ M hM ih =>
    have hsplit : Finset.Icc d M = insert M (Finset.Icc d (M - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : M ∉ Finset.Icc d (M - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hsub : M + 1 - 1 = M := by omega
    rw [hsub, hsplit, Finset.sum_insert hnotmem]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℝ) / (M : ℝ) =
        (1 : ℝ) / ((M + 1 : ℕ) : ℝ) + (1 : ℝ) / ((M : ℝ) * ((M : ℝ) + 1)) := by
      push_cast
      field_simp [ne_of_gt hM_pos, ne_of_gt (show (0 : ℝ) < (M : ℝ) + 1 by positivity)]
    linarith

lemma c1_abel_sum_f (n : ℕ) (hn : 2 ≤ n) :
    Erdos950.f n =
      (Nat.primeCounting (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) +
      ∑ k ∈ Finset.Icc 1 (n - 2),
        ((Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - k) : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) := by
  rw [c1_f_eq_filter_nat_prime]
  have h1 : ∀ p ∈ (Finset.range n).filter Nat.Prime,
      (1 : ℝ) / ((n : ℝ) - (p : ℝ)) =
        (1 : ℝ) / ((n - 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Icc 1 (n - 2),
          if n - p ≤ k then (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    have hd1 : 1 ≤ n - p := by omega
    have hdM : n - p ≤ n - 1 := by omega
    rw [← Nat.cast_sub (le_of_lt hp.1)]
    rw [c1_inv_eq_telescope (n - p) (n - 1) hd1 hdM]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    c1_card_filter_prime_range n (by omega), mul_one_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  congr 1
  have hcard : (((Finset.range n).filter Nat.Prime).filter (fun p => n - p ≤ k)).card +
      ((Finset.range (n - k)).filter Nat.Prime).card =
      ((Finset.range n).filter Nat.Prime).card := by
    have hdisj : Disjoint
        (((Finset.range n).filter Nat.Prime).filter (fun p => n - p ≤ k))
        ((Finset.range (n - k)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_range] at hp1 hp2
      omega
    have hunion : (((Finset.range n).filter Nat.Prime).filter (fun p => n - p ≤ k)) ∪
        ((Finset.range (n - k)).filter Nat.Prime) = (Finset.range n).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases hp : Nat.Prime p
      · simp only [hp, and_true]
        omega
      · simp only [hp, and_false, false_and, or_self]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [c1_card_filter_prime_range n (by omega),
    c1_card_filter_prime_range (n - k) (by omega)] at hcard
  have hsub_eq : n - k - 1 = n - 1 - k := by omega
  rw [hsub_eq] at hcard
  have hcast : ((((Finset.range n).filter Nat.Prime).filter (fun p => n - p ≤ k)).card : ℝ) +
      (Nat.primeCounting (n - 1 - k) : ℝ) = (Nat.primeCounting (n - 1) : ℝ) := by
    exact_mod_cast hcard
  linarith

lemma c1_liminf_le_of_frequently_cesaro_le (L : ℝ)
    (hces : ∀ ε : ℝ, 0 < ε →
      ∃ᶠ N : ℕ in Filter.atTop,
        (∑ n ∈ Finset.range N, Erdos950.f n) / (N : ℝ) ≤ L + ε) :
    Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop ≤ (L : EReal) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hLc, hclim⟩ := EReal.exists_between_coe_real hlt
  have hLc_real : L < c := EReal.coe_lt_coe_iff.mp hLc
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (c : EReal) < (Erdos950.f n : EReal) :=
    Filter.eventually_lt_of_lt_liminf hclim
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  have hε : 0 < (c - L) / 2 := by linarith
  have hfreq := hces ((c - L) / 2) hε
  rw [Filter.frequently_atTop] at hfreq
  have hc_pos_or : ∃ M : ℕ, N0 < M ∧ ∀ N : ℕ, M ≤ N →
      L + (c - L) / 2 < ((N - N0 : ℕ) : ℝ) * c / (N : ℝ) := by
    by_cases hc_nonpos : c ≤ 0
    · refine ⟨N0 + 1, by omega, ?_⟩
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (N - N0 : ℕ) ≤ N := by omega
      have h2 : ((N - N0 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      have h3 : (N : ℝ) * c ≤ ((N - N0 : ℕ) : ℝ) * c :=
        mul_le_mul_of_nonpos_right h2 hc_nonpos
      have h4 : c ≤ ((N - N0 : ℕ) : ℝ) * c / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]
        linarith
      linarith
    · push_neg at hc_nonpos
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * (N0 : ℝ) * c / (c - L) + (N0 : ℝ) + 1)
      refine ⟨M, ?_, ?_⟩
      · have h0 : (0 : ℝ) ≤ 2 * (N0 : ℝ) * c / (c - L) := by positivity
        have h1 : (N0 : ℝ) < (M : ℝ) := by linarith
        exact_mod_cast h1
      · intro N hN
        have hN_gt : (N0 : ℝ) < (N : ℝ) := by
          have h0 : (0 : ℝ) ≤ 2 * (N0 : ℝ) * c / (c - L) := by positivity
          have h1 : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
        have hN0_le : N0 ≤ N := by
          have : (N0 : ℝ) ≤ (N : ℝ) := le_of_lt hN_gt
          exact_mod_cast this
        rw [lt_div_iff₀ hN_pos, Nat.cast_sub hN0_le]
        have h1 : 2 * (N0 : ℝ) * c / (c - L) < (N : ℝ) := by
          have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have h2 : 2 * (N0 : ℝ) * c < (N : ℝ) * (c - L) := by
          rwa [div_lt_iff₀ (show (0 : ℝ) < c - L by linarith)] at h1
        linarith
  obtain ⟨M, hM_gt, hM_bound⟩ := hc_pos_or
  obtain ⟨N, hNM, hN_ces⟩ := hfreq M
  have hN0_lt : N0 < N := lt_of_lt_of_le hM_gt hNM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_lower : ((N - N0 : ℕ) : ℝ) * c ≤ ∑ n ∈ Finset.range N, Erdos950.f n := by
    have hsub : Finset.Ico N0 N ⊆ Finset.range N := by
      intro n hn
      simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
      omega
    have h1 : ∑ n ∈ Finset.Ico N0 N, Erdos950.f n ≤ ∑ n ∈ Finset.range N, Erdos950.f n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => c1_f_nonneg n)
    have h2 : ∑ _n ∈ Finset.Ico N0 N, c ≤ ∑ n ∈ Finset.Ico N0 N, Erdos950.f n := by
      refine Finset.sum_le_sum ?_
      intro n hn
      simp only [Finset.mem_Ico] at hn
      exact le_of_lt (EReal.coe_lt_coe_iff.mp (hN0 n hn.1))
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
    linarith
  have hdiv_lower : ((N - N0 : ℕ) : ℝ) * c / (N : ℝ) ≤
      (∑ n ∈ Finset.range N, Erdos950.f n) / (N : ℝ) :=
    div_le_div_of_nonneg_right hsum_lower (le_of_lt hN_pos)
  have hstrict := hM_bound N hNM
  linarith

lemma c1_liminf_le_one_of_cesaro_tendsto
    (htend : Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, Erdos950.f n) / (N : ℝ))
      Filter.atTop (nhds 1)) :
    Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop ≤ 1 := by
  have hle : Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop ≤ ((1 : ℝ) : EReal) := by
    apply c1_liminf_le_of_frequently_cesaro_le 1
    intro ε hε
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        (∑ n ∈ Finset.range N, Erdos950.f n) / (N : ℝ) < 1 + ε :=
      htend.eventually (Iio_mem_nhds (by linarith))
    exact (hev.mono (fun _ h => le_of_lt h)).frequently
  exact hle

lemma c1_liminf_le_one_of_pnt_upper
    (hpnt : ∀ ε : ℝ, 0 < ε →
      ∃ᶠ N : ℕ in Filter.atTop,
        1 ≤ N ∧ (Nat.primeCounting (N - 1) : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ) ≤ 1 + ε) :
    Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop ≤ 1 := by
  have hle : Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop ≤ ((1 : ℝ) : EReal) := by
    apply c1_liminf_le_of_frequently_cesaro_le 1
    intro ε hε
    refine (hpnt ε hε).mono ?_
    rintro N ⟨hN1, hN_pnt⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hsum := c1_sum_f_le_primeCounting_mul N hN1
    have hdiv : (∑ n ∈ Finset.range N, Erdos950.f n) / (N : ℝ) ≤
        (Nat.primeCounting (N - 1) : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hsum (le_of_lt hN_pos)
    linarith
  exact hle

lemma c1_one_le_liminf_of_eventually_ge
    (hge : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, 1 - ε ≤ Erdos950.f n) :
    (1 : EReal) ≤ Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hlimc, hc1⟩ := EReal.exists_between_coe_real hlt
  have hc1_real : c < 1 := EReal.coe_lt_coe_iff.mp hc1
  have hε : 0 < (1 - c) / 2 := by linarith
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ((1 - (1 - c) / 2 : ℝ) : EReal) ≤ (Erdos950.f n : EReal) := by
    refine (hge ((1 - c) / 2) hε).mono ?_
    intro n hn
    exact EReal.coe_le_coe_iff.mpr hn
  have hle : ((1 - (1 - c) / 2 : ℝ) : EReal) ≤
      Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault) hev
  have hlt2 : ((c : ℝ) : EReal) < ((1 - (1 - c) / 2 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  exact not_lt_of_ge hle (lt_trans hlimc hlt2)

lemma c2_primeCounting_mono : Monotone Nat.primeCounting := by
  intro a b hab
  simp only [Nat.primeCounting, Nat.primeCounting']
  exact Nat.count_monotone Nat.Prime (Nat.add_le_add_right hab 1)

lemma c2_f_lower_bound_of_short_interval (n L U : ℕ) (hn : 2 ≤ n)
    (hL : 1 ≤ L) (hLU : L ≤ U) (hU : U ≤ n - 2) (c : ℝ) (hc : 0 ≤ c)
    (hdens : ∀ k ∈ Finset.Icc L U,
      c * (k : ℝ) ≤ (Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - k) : ℝ)) :
    c * (Real.log ((U + 2 : ℕ) : ℝ) - Real.log ((L + 1 : ℕ) : ℝ)) ≤ Erdos950.f n := by
  rw [c1_abel_sum_f n hn]
  have hhead : 0 ≤ (Nat.primeCounting (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) := by positivity
  have hsub : Finset.Icc L U ⊆ Finset.Icc 1 (n - 2) := Finset.Icc_subset_Icc hL hU
  have hnonneg : ∀ k ∈ Finset.Icc 1 (n - 2), k ∉ Finset.Icc L U →
      0 ≤ ((Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - k) : ℝ)) /
        ((k : ℝ) * ((k : ℝ) + 1)) := by
    intro k _ _
    have hpc : (Nat.primeCounting (n - 1 - k) : ℝ) ≤ (Nat.primeCounting (n - 1) : ℝ) := by
      exact_mod_cast c2_primeCounting_mono (Nat.sub_le (n - 1) k)
    have hnum : 0 ≤ (Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - k) : ℝ) :=
      sub_nonneg.mpr hpc
    positivity
  have hsum_sub :
      ∑ k ∈ Finset.Icc L U,
        ((Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - k) : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Icc 1 (n - 2),
        ((Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - k) : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hterm :
      ∑ k ∈ Finset.Icc L U, c * ((1 : ℝ) / ((k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Icc L U,
        ((Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - k) : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : 1 ≤ k := le_trans hL (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hrew : c * ((1 : ℝ) / ((k : ℝ) + 1)) = (c * (k : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp [hk_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (hdens k hk) (by positivity)
  have hlog : c * (Real.log ((U + 2 : ℕ) : ℝ) - Real.log ((L + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Icc L U, c * ((1 : ℝ) / ((k : ℝ) + 1)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (c1_log_diff_le_inv_sum L U hLU) hc
  linarith

lemma c2_liminf_ge_of_eventually_ge (L : ℝ)
    (hge : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, L - ε ≤ Erdos950.f n) :
    (L : EReal) ≤ Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop := by
  by_contra h
  push Not at h
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real h
  have hrL : r < L := EReal.coe_lt_coe_iff.mp hr2
  have hε : 0 < L - r := sub_pos.mpr hrL
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (r : EReal) ≤ (Erdos950.f n : EReal) := by
    filter_upwards [hge (L - r) hε] with n hn
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hle : (r : EReal) ≤ Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault) hev
  exact not_le_of_gt hr1 hle

lemma c2_liminf_f_ge_of_gap_bound (α θ : ℝ) (hα : 0 ≤ α) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hgap : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k ∈ Finset.Icc (Nat.ceil ((n : ℝ) ^ θ)) (n / 2),
        (α / Real.log (n : ℝ)) * (k : ℝ) ≤
          (Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - k) : ℝ)) :
    ((α * (1 - θ) : ℝ) : EReal) ≤
      Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop := by
  apply c2_liminf_ge_of_eventually_ge
  intro ε hε
  have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_atTop : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - θ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hθ1)).comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop,
      max 1 ((α * Real.log 6) / ε) ≤ Real.log (n : ℝ) :=
    hlog_atTop.eventually (Filter.eventually_ge_atTop _)
  have hev_rpow : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ (n : ℝ) ^ (1 - θ) :=
    hrpow_atTop.eventually (Filter.eventually_ge_atTop 4)
  have hev_n : ∀ᶠ n : ℕ in Filter.atTop, 10 ≤ n := Filter.eventually_ge_atTop 10
  filter_upwards [hgap, hev_log, hev_rpow, hev_n] with n hgn hlogn hrpown hn10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlogn)
  have hrpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ θ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hθ0
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ θ := lt_of_lt_of_le zero_lt_one hrpow_ge_one
  have hmul_rpow : (n : ℝ) ^ θ * (n : ℝ) ^ (1 - θ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    simp only [add_sub_cancel, Real.rpow_one]
  have hrpow_le_quarter : (n : ℝ) ^ θ ≤ (n : ℝ) / 4 := by
    have h4 : 4 * (n : ℝ) ^ θ ≤ (n : ℝ) ^ θ * (n : ℝ) ^ (1 - θ) := by
      nlinarith
    linarith
  set L : ℕ := Nat.ceil ((n : ℝ) ^ θ)
  set U : ℕ := n / 2
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle0 : (n : ℝ) ^ θ ≤ 0 := by
      have := Nat.le_ceil ((n : ℝ) ^ θ)
      simpa [L, h0] using this
    linarith)
  have hL_lt : (L : ℝ) < (n : ℝ) ^ θ + 1 := Nat.ceil_lt_add_one hrpow_pos.le
  have hLU : L ≤ U := by
    have hU_ge : (n : ℝ) / 2 - 1 ≤ (U : ℝ) := by
      have hnat : n ≤ 2 * U + 1 := by omega
      have hcast : (n : ℝ) ≤ 2 * (U : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hL_le_U : (L : ℝ) ≤ (U : ℝ) := by
      have hn10r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      linarith
    exact_mod_cast hL_le_U
  have hU_le : U ≤ n - 2 := by omega
  have hlow := c2_f_lower_bound_of_short_interval n L U (by omega) hL1 hLU hU_le
    (α / Real.log (n : ℝ)) (div_nonneg hα hlog_pos.le) hgn
  have hL_bound : ((L + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ θ := by
    push_cast
    linarith
  have hU_bound : (n : ℝ) / 2 ≤ ((U + 2 : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (U + 2) := by omega
    have hcast : (n : ℝ) ≤ 2 * ((U + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlogU : Real.log (n : ℝ) - Real.log 2 ≤ Real.log ((U + 2 : ℕ) : ℝ) := by
    rw [← Real.log_div hn_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hU_bound
  have hlogL : Real.log ((L + 1 : ℕ) : ℝ) ≤ Real.log 3 + θ * Real.log (n : ℝ) := by
    have h1 : Real.log ((L + 1 : ℕ) : ℝ) ≤ Real.log (3 * (n : ℝ) ^ θ) :=
      Real.log_le_log (by positivity) hL_bound
    rw [Real.log_mul (by norm_num) hrpow_pos.ne', Real.log_rpow hn_pos] at h1
    exact h1
  have hlog6 : Real.log 2 + Real.log 3 = Real.log 6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hdiff : (1 - θ) * Real.log (n : ℝ) - Real.log 6 ≤
      Real.log ((U + 2 : ℕ) : ℝ) - Real.log ((L + 1 : ℕ) : ℝ) := by
    linarith
  have hmul : (α / Real.log (n : ℝ)) * ((1 - θ) * Real.log (n : ℝ) - Real.log 6) ≤
      (α / Real.log (n : ℝ)) * (Real.log ((U + 2 : ℕ) : ℝ) - Real.log ((L + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiff (div_nonneg hα hlog_pos.le)
  have hsimp : (α / Real.log (n : ℝ)) * ((1 - θ) * Real.log (n : ℝ) - Real.log 6) =
      α * (1 - θ) - α * Real.log 6 / Real.log (n : ℝ) := by
    field_simp [hlog_pos.ne']
  have herr : α * Real.log 6 / Real.log (n : ℝ) ≤ ε := by
    have h1 : α * Real.log 6 / ε ≤ Real.log (n : ℝ) := le_trans (le_max_right _ _) hlogn
    rw [div_le_iff₀ hlog_pos]
    have h2 : α * Real.log 6 ≤ ε * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hε).mp h1
      linarith
    linarith
  linarith

lemma c2_choose_central_le_four_pow (m : ℕ) : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using h
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
    omega
  have hsum :
      ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : m ≠ m + 1), hsymm, Nat.sum_range_choose] at hsum
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

lemma c2_nat_prod_dvd_of_coprime (s : Finset ℕ) (f : ℕ → ℕ) (n : ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ n) :
    (∏ a ∈ s, f a) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_dvd]
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have hcop_t : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → Nat.Coprime (f x) (f y) := fun x hx y hy hxy =>
      hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hdvd_t : ∀ x ∈ t, f x ∣ n := fun x hx => hdvd x (Finset.mem_insert_of_mem hx)
    have h1 : f a ∣ n := hdvd a (Finset.mem_insert_self a t)
    have h2 : (∏ x ∈ t, f x) ∣ n := ih hcop_t hdvd_t
    have hcop_prod : Nat.Coprime (f a) (∏ x ∈ t, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop a (Finset.mem_insert_self a t) x (Finset.mem_insert_of_mem hx) (fun h => hat (h ▸ hx))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd h1 h2

lemma c2_prod_primes_Ioc_dvd_choose (m : ℕ) :
    (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣
      Nat.choose (2 * m + 1) m := by
  apply c2_nat_prod_dvd_of_coprime _ (fun p => p)
  · intro p hp q hq hpq
    exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
  · intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_ioc := Finset.mem_Ioc.mp hp_mem.1
    have hp_prime : Nat.Prime p := hp_mem.2
    have hmul :
        Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial = (2 * m + 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
      simpa [show 2 * m + 1 - m = m + 1 by omega] using h
    have hdvd_all : p ∣ Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial := by
      rw [hmul]
      exact hp_prime.dvd_factorial.mpr hp_ioc.2
    have hndvd_m1 : ¬ p ∣ (m + 1).factorial := by
      intro h
      have := hp_prime.dvd_factorial.mp h
      omega
    have hndvd_m : ¬ p ∣ m.factorial := by
      intro h
      have := hp_prime.dvd_factorial.mp h
      omega
    have hdvd_left : p ∣ Nat.choose (2 * m + 1) m * m.factorial :=
      (hp_prime.dvd_mul.mp hdvd_all).resolve_right hndvd_m1
    exact (hp_prime.dvd_mul.mp hdvd_left).resolve_right hndvd_m

lemma c2_theta_odd_sub_le (m : ℕ) :
    (∑ p ∈ (Finset.range (2 * m + 2)).filter Nat.Prime, Real.log (p : ℝ)) -
      (∑ p ∈ (Finset.range (m + 2)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (m : ℝ) * Real.log 4 := by
  have hunion :
      (Finset.range (2 * m + 2)).filter Nat.Prime =
      (Finset.range (m + 2)).filter Nat.Prime ∪
        (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp_lt, hp_pr⟩
      by_cases h : p < m + 2
      · exact Or.inl ⟨h, hp_pr⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp_pr⟩
    · rintro (⟨h, hp_pr⟩ | ⟨⟨h1, h2⟩, hp_pr⟩)
      · exact ⟨by omega, hp_pr⟩
      · exact ⟨by omega, hp_pr⟩
  have hdisj : Disjoint
      ((Finset.range (m + 2)).filter Nat.Prime)
      ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp1).1
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hsplit :
      (∑ p ∈ (Finset.range (2 * m + 2)).filter Nat.Prime, Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.range (m + 2)).filter Nat.Prime, Real.log (p : ℝ)) =
      ∑ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [hunion, Finset.sum_union hdisj]
    ring
  rw [hsplit]
  set S := (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime
  have hprod_pos : 0 < ∏ p ∈ S, p := by
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  have hprod_le : ∏ p ∈ S, p ≤ 4 ^ m :=
    le_trans (Nat.le_of_dvd (Nat.choose_pos (by omega)) (c2_prod_primes_Ioc_dvd_choose m))
      (c2_choose_central_le_four_pow m)
  have hsum_eq : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [hsum_eq]
  calc Real.log ((∏ p ∈ S, p : ℕ) : ℝ)
      ≤ Real.log ((4 ^ m : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le)
    _ = (m : ℝ) * Real.log 4 := by
        rw [Nat.cast_pow, Real.log_pow]
        norm_num

lemma c2_theta_sum_le_mul_log_four (N : ℕ) :
    (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (N : ℝ) * Real.log 4 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    by_cases h0 : N = 0
    · subst h0
      simp only [Nat.zero_add, Finset.range_one, Finset.filter_singleton,
        Nat.not_prime_zero, ite_false, Finset.sum_empty, Nat.cast_zero, zero_mul, le_refl]
    by_cases h1 : N = 1
    · subst h1
      have hempty : (Finset.range 2).filter Nat.Prime = ∅ := by decide
      simp only [hempty, Finset.sum_empty, Nat.cast_one, one_mul]
      exact hlog4_nonneg
    by_cases h2 : N = 2
    · subst h2
      have hset : (Finset.range 3).filter Nat.Prime = {2} := by decide
      simp only [hset, Finset.sum_singleton, Nat.cast_ofNat]
      have hlog2 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
    have hN3 : 3 ≤ N := by omega
    by_cases heven : N % 2 = 0
    · have hnotp : ¬ Nat.Prime N := by
        intro hp
        have h2dvd : 2 ∣ N := Nat.dvd_of_mod_eq_zero heven
        rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
      have hθeq :
          (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)) =
          (∑ p ∈ (Finset.range (N - 1 + 1)).filter Nat.Prime, Real.log (p : ℝ)) := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hnotp]
        rw [show N - 1 + 1 = N by omega]
      rw [hθeq]
      have hih := ih (N - 1) (by omega)
      have hcast : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.sub_le N 1)
      nlinarith
    · set m := N / 2
      have hN_eq : N = 2 * m + 1 := by omega
      rw [hN_eq]
      have hih := ih (m + 1) (by omega)
      have hdiff := c2_theta_odd_sub_le m
      have hcast : ((2 * m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + (m : ℝ) := by
        push_cast
        ring
      rw [hcast]
      have h1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      have h2 : m + 1 + 1 = m + 2 := by omega
      rw [h1]
      rw [h2] at hih
      linarith

lemma c2_pow_div_dvd_factorial (p N : ℕ) : p ^ (N / p) ∣ N.factorial := by
  induction N with
  | zero =>
    simp only [Nat.zero_div, pow_zero, one_dvd]
  | succ n ih =>
    rw [Nat.succ_div, Nat.factorial_succ]
    split_ifs with hd
    · rw [pow_succ']
      exact mul_dvd_mul hd ih
    · rw [add_zero]
      exact dvd_mul_of_dvd_right ih (n + 1)

lemma c2_mertens_log_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (N : ℝ) + Real.log 4 := by
  set S := (Finset.range (N + 1)).filter Nat.Prime
  have hdvd : (∏ p ∈ S, p ^ (N / p)) ∣ N.factorial := by
    apply c2_nat_prod_dvd_of_coprime S (fun p => p ^ (N / p))
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Finset.mem_filter.mp hp).2
        (Finset.mem_filter.mp hq).2).mpr hpq).pow (N / p) (N / q)
    · intro p _
      exact c2_pow_div_dvd_factorial p N
  have hprod_le : ∏ p ∈ S, p ^ (N / p) ≤ N ^ N :=
    le_trans (Nat.le_of_dvd (Nat.factorial_pos N) hdvd) (Nat.factorial_le_pow N)
  have hprod_pos : 0 < ∏ p ∈ S, p ^ (N / p) := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hlog_le : Real.log ((∏ p ∈ S, p ^ (N / p) : ℕ) : ℝ) ≤ Real.log ((N ^ N : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le)
  have hlhs : Real.log ((∏ p ∈ S, p ^ (N / p) : ℕ) : ℝ) =
      ∑ p ∈ S, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact_mod_cast (pow_pos (Finset.mem_filter.mp hp).2.pos _).ne'
  have hrhs : Real.log ((N ^ N : ℕ) : ℝ) = (N : ℝ) * Real.log (N : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlhs, hrhs] at hlog_le
  have hterm :
      ∑ p ∈ S, ((N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)) ≤
      ∑ p ∈ S, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
    have hlt_nat : N < p * (N / p + 1) := by
      have hdm := Nat.div_add_mod N p
      have hml := Nat.mod_lt N hp_pr.pos
      nlinarith
    have hlt_real : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
    have hdiv_le : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have h1 : (N : ℝ) / (p : ℝ) < ((N / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hp_pos).mpr (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hlog_nn
    have heq : ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) := by ring
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hterm
  have hθ := c2_theta_sum_le_mul_log_four N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmul_le : (N : ℝ) * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤
      (N : ℝ) * (Real.log (N : ℝ) + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left hmul_le hN_pos

noncomputable def c2_theta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)

lemma c2_theta_nonneg (N : ℕ) : 0 ≤ c2_theta N := by
  unfold c2_theta
  apply Finset.sum_nonneg
  intro p hp
  exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

lemma c2_theta_le_mul_log_four (N : ℕ) : c2_theta N ≤ (N : ℝ) * Real.log 4 :=
  c2_theta_sum_le_mul_log_four N

lemma c2_abel_mertens_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 1 (N - 1),
      (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) /
        ((k : ℝ) * ((k : ℝ) + 1)) ≤
      Real.log (N : ℝ) + Real.log 4 := by
  set S := (Finset.range (N + 1)).filter Nat.Prime
  have h1 :
      ∑ p ∈ S, Real.log (p : ℝ) *
        (∑ k ∈ Finset.Icc p (N - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ≤
      ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_pr : Nat.Prime p := hp_mem.2
    have hp_le : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem.1)
    have htel := c1_inv_eq_telescope p N hp_pr.one_le hp_le
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
    have hinv_nn : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
    have hle_inv :
        ∑ k ∈ Finset.Icc p (N - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ (1 : ℝ) / (p : ℝ) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle_inv hlog_nn
    simpa [div_eq_mul_inv] using hmul
  have hswap :
      ∑ p ∈ S, Real.log (p : ℝ) *
        (∑ k ∈ Finset.Icc p (N - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) =
      ∑ k ∈ Finset.Icc 1 (N - 1),
        (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) := by
    have hrew1 :
        ∀ p ∈ S, Real.log (p : ℝ) *
          (∑ k ∈ Finset.Icc p (N - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) =
        ∑ k ∈ Finset.Icc 1 (N - 1),
          if p ≤ k then Real.log (p : ℝ) * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) else 0 := by
      intro p hp
      have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
      have hfilt : Finset.Icc p (N - 1) = (Finset.Icc 1 (N - 1)).filter (fun k => p ≤ k) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_filter]
        omega
      rw [hfilt, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ N - 1 := (Finset.mem_Icc.mp hk).2
    rw [← Finset.sum_filter]
    have hSfilt : S.filter (fun p => p ≤ k) = (Finset.range (k + 1)).filter Nat.Prime := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hpk⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hpk, hp⟩
        exact ⟨⟨by omega, hp⟩, by omega⟩
    rw [hSfilt, ← Finset.sum_mul]
    ring
  rw [← hswap]
  exact le_trans h1 (c2_mertens_log_sum_le N (by omega))

lemma c2_log_sq_le_sixteen_sqrt (x : ℝ) (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hs1_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs2_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hpow : (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
    calc (Real.sqrt (Real.sqrt x)) ^ 4
        = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hs1_nn]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlog : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) := by
    linarith [Real.log_le_sub_one_of_pos hs2_pos]
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt hs1_nn
  nlinarith

lemma c2_frequently_theta_sum_le (η : ℝ) (hη : 0 < η) :
    ∃ᶠ N : ℕ in Filter.atTop,
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤ (1 + η) * (N : ℝ) := by
  by_contra h
  rw [Filter.not_frequently, Filter.eventually_atTop] at h
  obtain ⟨N0, hN0⟩ := h
  set M0 : ℕ := max N0 1
  have hM0_pos : 1 ≤ M0 := le_max_right _ _
  have hM0_ge : ∀ k, M0 ≤ k →
      (1 + η) * (k : ℝ) ≤ ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
    intro k hk
    have hlt := not_le.mp (hN0 k (le_trans (le_max_left _ _) hk))
    exact le_of_lt hlt
  have hlog_atTop : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log 4 + (1 + η) * Real.log ((M0 + 1 : ℕ) : ℝ)) / η < Real.log (N : ℝ) :=
    hlog_atTop.eventually (Filter.eventually_gt_atTop _)
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, M0 + 2 ≤ N := Filter.eventually_ge_atTop (M0 + 2)
  obtain ⟨N, hN_log, hN_ge⟩ := (hev1.and hev2).exists
  have habel := c2_abel_mertens_le N (by omega)
  have hsub : Finset.Icc M0 (N - 1) ⊆ Finset.Icc 1 (N - 1) :=
    Finset.Icc_subset_Icc hM0_pos le_rfl
  have hsum_sub :
      ∑ k ∈ Finset.Icc M0 (N - 1),
        (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Icc 1 (N - 1),
        (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro k _ _
    have hnn : 0 ≤ ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
      apply Finset.sum_nonneg
      intro p hp
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    exact div_nonneg hnn (by positivity)
  have hterm :
      ∑ k ∈ Finset.Icc M0 (N - 1), (1 + η) * ((1 : ℝ) / ((k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Icc M0 (N - 1),
        (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk_ge : M0 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hrew : (1 + η) * ((1 : ℝ) / ((k : ℝ) + 1)) =
        ((1 + η) * (k : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp [hk_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (hM0_ge k hk_ge) (by positivity)
  have hlog_lb :
      (1 + η) * (Real.log ((N - 1 + 2 : ℕ) : ℝ) - Real.log ((M0 + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Icc M0 (N - 1), (1 + η) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (c1_log_diff_le_inv_sum M0 (N - 1) (by omega)) (by linarith)
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log ((N - 1 + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast (by omega : N ≤ N - 1 + 2))
  have hineq : η * Real.log (N : ℝ) ≤ Real.log 4 + (1 + η) * Real.log ((M0 + 1 : ℕ) : ℝ) := by
    have hcomb : (1 + η) * (Real.log (N : ℝ) - Real.log ((M0 + 1 : ℕ) : ℝ)) ≤
        Real.log (N : ℝ) + Real.log 4 := by
      have h1 : (1 + η) * (Real.log (N : ℝ) - Real.log ((M0 + 1 : ℕ) : ℝ)) ≤
          (1 + η) * (Real.log ((N - 1 + 2 : ℕ) : ℝ) - Real.log ((M0 + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    linarith
  have hgt : Real.log 4 + (1 + η) * Real.log ((M0 + 1 : ℕ) : ℝ) < η * Real.log (N : ℝ) := by
    have := (div_lt_iff₀ hη).mp hN_log
    linarith
  linarith

lemma c3_primeCounting_le_of_theta_split (N M : ℕ) (hM : 2 ≤ M) (_hMN : M ≤ N) :
    (Nat.primeCounting N : ℝ) ≤
      (M : ℝ) + (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)) / Real.log (M : ℝ) := by
  set S := (Finset.range (N + 1)).filter Nat.Prime
  set S1 := S.filter (fun p => p ≤ M)
  set S2 := S.filter (fun p => M < p)
  have hcard : Nat.primeCounting N = S.card := by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, S]
  have hunion : S1 ∪ S2 = S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases h : p ≤ M
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, S1, S2] at hp1 hp2
    omega
  have hsplit : S1.card + S2.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsmall_sub : S1 ⊆ Finset.Icc 1 M := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, S1, S] at hp ⊢
    exact ⟨hp.1.2.one_le, hp.2⟩
  have hsmall_card : S1.card ≤ M := by
    calc S1.card
        ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsmall_sub
      _ = M := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have hM_gt_one : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt_one
  have hlarge_mul : (S2.card : ℝ) * Real.log (M : ℝ) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    calc (S2.card : ℝ) * Real.log (M : ℝ)
        = ∑ _p ∈ S2, Real.log (M : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S2, Real.log (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [Finset.mem_filter, S2] at hp
            apply Real.log_le_log (by positivity)
            exact_mod_cast (by omega : M ≤ p)
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro p hp _
            simp only [Finset.mem_filter, S] at hp
            exact Real.log_nonneg (by exact_mod_cast hp.2.one_le)
  have hlarge : (S2.card : ℝ) ≤ (∑ p ∈ S, Real.log (p : ℝ)) / Real.log (M : ℝ) :=
    (le_div_iff₀ hlogM_pos).2 hlarge_mul
  have hcard_cast : (Nat.primeCounting N : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by
    rw [hcard, ← hsplit]
    push_cast
    rfl
  have hsmall_cast : (S1.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsmall_card
  linarith

lemma c3_log_floor_div_log_sq_ge (N : ℕ) (δ : ℝ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hN4096 : 4096 ≤ N)
    (hlog_ge_4 : 4 ≤ Real.log (N : ℝ))
    (hlog_ge_C : 2 * (Real.log 2 + 2 * Real.log (4 / δ)) / δ ≤ Real.log (N : ℝ)) :
    let M : ℕ := Nat.floor ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)
    2 ≤ M ∧ M ≤ N ∧ (1 - δ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
  intro M
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
  have hlog_sq_ge_one : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
  have hsqrt_ge : (64 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : (64 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hN_cast : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4096
      linarith
    calc (64 : ℝ) = Real.sqrt ((64 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1
  have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / 4 := by
    have h1 := c2_log_sq_le_sixteen_sqrt (N : ℝ) hN_ge_one
    have h2 : 64 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    linarith
  have hx_ge_4 : 4 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
    (le_div_iff₀ hlog_sq_pos).2 (by linarith)
  have hM_ge_4 : 4 ≤ M := Nat.le_floor hx_ge_4
  have hM_ge_2 : 2 ≤ M := by omega
  have hM_le_x : (M : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (by linarith)
  have hx_le_N : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) :=
    (div_le_iff₀ hlog_sq_pos).2 (by nlinarith)
  have hM_le_N : M ≤ N := by exact_mod_cast (le_trans hM_le_x hx_le_N)
  have hM_ge_half : (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) ≤ (M : ℝ) := by
    have hfl : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hhalf : (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2) =
        ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) / 2 := by ring
    linarith
  have hC_pos : 0 < 4 / δ := div_pos (by norm_num) hδ_pos
  have hlog_log_bound :
      Real.log (Real.log (N : ℝ)) ≤ (δ / 4) * Real.log (N : ℝ) + Real.log (4 / δ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlog_pos hC_pos)
    rw [Real.log_div hlog_pos.ne' hC_pos.ne'] at h1
    have h2 : Real.log (N : ℝ) / (4 / δ) = (δ / 4) * Real.log (N : ℝ) := by
      rw [div_div_eq_mul_div]
      ring
    linarith
  have hlogM_ge : (1 - δ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
    have hdenom_pos : 0 < 2 * (Real.log (N : ℝ)) ^ 2 := by positivity
    have h1 : Real.log ((N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2)) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (div_pos hN_pos hdenom_pos) hM_ge_half
    have h2 : Real.log ((N : ℝ) / (2 * (Real.log (N : ℝ)) ^ 2)) =
        Real.log (N : ℝ) - (Real.log 2 + 2 * Real.log (Real.log (N : ℝ))) := by
      rw [Real.log_div hN_pos.ne' hdenom_pos.ne', Real.log_mul (by norm_num) hlog_sq_pos.ne',
          Real.log_pow]
      push_cast
      ring
    have h3 : Real.log 2 + 2 * Real.log (4 / δ) ≤ (δ / 2) * Real.log (N : ℝ) := by
      have h3' := (div_le_iff₀ hδ_pos).1 hlog_ge_C
      nlinarith
    nlinarith
  exact ⟨hM_ge_2, hM_le_N, hlogM_ge⟩

lemma c3_mul_log_sub_le_log_factorial (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      norm_num
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsucc_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hfac : (((m + 2).factorial : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) * (((m + 1).factorial : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfac_pos : (0 : ℝ) < (((m + 1).factorial : ℕ) : ℝ) := by positivity
      have hlog_fac : Real.log (((m + 2).factorial : ℕ) : ℝ) =
          Real.log ((m + 2 : ℕ) : ℝ) + Real.log (((m + 1).factorial : ℕ) : ℝ) := by
        rw [hfac, Real.log_mul hsucc_pos.ne' hfac_pos.ne']
      have hlog_step : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hsucc_pos.ne' hnpos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hsucc_pos hnpos)
        have h2 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        linarith
      have hmul_step : ((m + 1 : ℕ) : ℝ) * (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hlog_step hnpos.le
        have hcancel : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by
          field_simp
        linarith
      change ((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) ≤
          Real.log (((m + 2).factorial : ℕ) : ℝ)
      rw [hlog_fac]
      have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hmul_eq : ((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) =
          (((m + 1 : ℕ) : ℝ) + 1) * Real.log ((m + 2 : ℕ) : ℝ) :=
        congrArg (· * Real.log ((m + 2 : ℕ) : ℝ)) hcast
      linarith

lemma c3_tail_term_le (k : ℕ) (hk : 2 ≤ k) :
    Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hk_pos
  have hsk1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hk1_pos
  have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have h1 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      conv_lhs => rw [← hsq]
      rw [Real.log_pow]
      push_cast
      rfl
    have h2 : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsk_pos
    linarith
  have hk_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlhs_le : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    have hdenom1 : 0 < (k : ℝ) * ((k : ℝ) - 1) := mul_pos hk_pos (by linarith)
    have hdenom2 : 0 < (k : ℝ) * Real.sqrt (k : ℝ) := mul_pos hk_pos hsk_pos
    rw [div_le_div_iff₀ hdenom1 hdenom2]
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    nlinarith
  have hrhs_ge : 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      8 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
    have hdiff_sq : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
      have h1 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      have h2 : Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) - 1 := by
        rw [Real.sq_sqrt hk1_pos.le, hk1_eq]
      nlinarith
    have hsk1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
    have hdiff_ge : 1 / (2 * Real.sqrt (k : ℝ)) ≤
        Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hrew : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
        (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
        (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
      field_simp
    rw [hrew]
    have hmul_le : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      nlinarith
    have hdiv_ge : (1 / (2 * Real.sqrt (k : ℝ))) / (k : ℝ) ≤
        (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
        (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
      calc (1 / (2 * Real.sqrt (k : ℝ))) / (k : ℝ)
          ≤ (1 / (2 * Real.sqrt (k : ℝ))) / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hsk1_pos hsk_pos) hmul_le
        _ ≤ (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) :=
            div_le_div_of_nonneg_right hdiff_ge (by positivity)
    have hsimp : 8 * ((1 / (2 * Real.sqrt (k : ℝ))) / (k : ℝ)) = 4 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      field_simp
      ring
    linarith
  linarith

lemma c3_tail_sum_le_eight (N : ℕ) :
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : (Finset.range (N + 1)).filter Nat.Prime ⊆ Finset.Icc 2 N := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, by omega⟩
  have h1 : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ k ∈ Finset.Icc 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro k hk _
    simp only [Finset.mem_Icc] at hk
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have h2 : ∑ k ∈ Finset.Icc 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      8 * ∑ k ∈ Finset.Icc 2 N, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    simp only [Finset.mem_Icc] at hk
    exact c3_tail_term_le k hk.1
  have htel : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 2 M, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
        1 - 1 / Real.sqrt (M : ℝ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        simp only [Nat.reduceAdd, Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.sum_empty,
          Nat.cast_one, Real.sqrt_one, div_one, sub_self]
      | succ r =>
        have hih := ih (by omega)
        have hIcc : Finset.Icc 2 (r + 1 + 1) = insert (r + 1 + 1) (Finset.Icc 2 (r + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : r + 1 + 1 ∉ Finset.Icc 2 (r + 1) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIcc, Finset.sum_insert hnotmem, hih]
        have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
        rw [hsub1]
        ring
  have h3 : ∑ k ∈ Finset.Icc 2 N, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) ≤ 1 := by
    cases N with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 2), Finset.sum_empty]
      norm_num
    | succ m =>
      rw [htel (m + 1) (by omega)]
      have : 0 ≤ 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
  linarith

lemma c3_padicValNat_factorial_le (p N : ℕ) (hp : Nat.Prime p) :
    (padicValNat p N.factorial : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set b : ℕ := Nat.log p N + 1
  have hpadic : padicValNat p N.factorial = ∑ i ∈ Finset.Ico 1 b, N / p ^ i :=
    padicValNat_factorial (Nat.lt_succ_self (Nat.log p N))
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hsum_le : (padicValNat p N.factorial : ℝ) ≤
      (N : ℝ) * ∑ i ∈ Finset.Ico 1 b, (1 : ℝ) / (p : ℝ) ^ i := by
    rw [hpadic, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ i := by positivity
    have hdiv_le : ((N / p ^ i : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ i := by
      rw [le_div_iff₀ hpow_pos]
      have hnat : (N / p ^ i) * p ^ i ≤ N := Nat.div_mul_le_self N (p ^ i)
      exact_mod_cast hnat
    have hrew : (N : ℝ) * (1 / (p : ℝ) ^ i) = (N : ℝ) / (p : ℝ) ^ i := by ring
    linarith
  have hgeom : ∀ m : ℕ, 1 ≤ m →
      ((p : ℝ) - 1) * ∑ i ∈ Finset.Ico 1 m, (1 : ℝ) / (p : ℝ) ^ i = 1 - 1 / (p : ℝ) ^ (m - 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        simp only [Nat.reduceAdd, Finset.Ico_self, Finset.sum_empty, mul_zero,
          Nat.sub_self, pow_zero, div_one, sub_self]
      | succ q =>
        have hih := ih (by omega)
        have hIco : Finset.Ico 1 (q + 1 + 1) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : q + 1 ∉ Finset.Ico 1 (q + 1) := by
          simp only [Finset.mem_Ico]; omega
        rw [hIco, Finset.sum_insert hnotmem, mul_add, hih]
        have hsub1 : q + 1 - 1 = q := by omega
        have hsub2 : q + 1 + 1 - 1 = q + 1 := by omega
        rw [hsub1, hsub2, pow_succ]
        have hpow_ne : (p : ℝ) ^ q ≠ 0 := by positivity
        field_simp
        ring
  have hgeom_le : ∑ i ∈ Finset.Ico 1 b, (1 : ℝ) / (p : ℝ) ^ i ≤ 1 / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1_pos, mul_comm]
    rw [hgeom b (by omega)]
    have : 0 ≤ 1 / (p : ℝ) ^ (b - 1) := by positivity
    linarith
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  calc (padicValNat p N.factorial : ℝ)
      ≤ (N : ℝ) * ∑ i ∈ Finset.Ico 1 b, (1 : ℝ) / (p : ℝ) ^ i := hsum_le
    _ ≤ (N : ℝ) * (1 / ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_left hgeom_le hN_nonneg
    _ = (N : ℝ) / ((p : ℝ) - 1) := by ring

lemma c3_mertens_log_sum_ge (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) - 9 ≤
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
  have hfac_ne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hprod : (N.factorial.factorization.prod fun p k => p ^ k) = N.factorial :=
    Nat.prod_factorization_pow_eq_self hfac_ne
  have hlog_fac : Real.log (N.factorial : ℝ) =
      ∑ p ∈ N.factorial.factorization.support,
        (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hcast : (N.factorial : ℝ) =
        ∏ p ∈ N.factorial.factorization.support, (p : ℝ) ^ N.factorial.factorization p := by
      conv_lhs => rw [← hprod]
      rw [Finsupp.prod]
      push_cast
      rfl
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Real.log_pow]
    · intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      exact pow_ne_zero _ hp_pos.ne'
  have hsupp_sub : N.factorial.factorization.support ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ N.factorial := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ N := hp_prime.dvd_factorial.1 hp_dvd
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp_prime⟩
  have hlog_le_sum : Real.log (N.factorial : ℝ) ≤
      (N : ℝ) * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    rw [hlog_fac, Finset.mul_sum]
    calc ∑ p ∈ N.factorial.factorization.support,
            (N.factorial.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ N.factorial.factorization.support,
            (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
          rw [Nat.factorization_def N.factorial hp_prime]
          have hpad := c3_padicValNat_factorial_le p N hp_prime
          have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
          have hmul := mul_le_mul_of_nonneg_right hpad hlogp_nonneg
          have hrew : (N : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
              (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by ring
          linarith
      _ ≤ ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            (N : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub
          intro p hp _
          simp only [Finset.mem_filter] at hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
          exact mul_nonneg (by positivity)
            (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
  have hsplit_sum :
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) - 1) =
        (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
        (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hstirling := c3_mul_log_sub_le_log_factorial N hN
  have htail := c3_tail_sum_le_eight N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmul_ineq : (N : ℝ) * (Real.log (N : ℝ) - 1) ≤
      (N : ℝ) * ((∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) + 8) := by
    rw [hsplit_sum] at hlog_le_sum
    nlinarith
  have hdiv := le_of_mul_le_mul_left hmul_ineq hN_pos
  linarith

lemma c3_abel_mertens_ge (N : ℕ) (hN : 2 ≤ N) :
    Real.log (N : ℝ) - 9 - Real.log 4 ≤
      ∑ k ∈ Finset.Icc 1 (N - 1),
        (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) := by
  set S := (Finset.range (N + 1)).filter Nat.Prime
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmert := c3_mertens_log_sum_ge N hN1
  have htel_eq : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) =
      (∑ p ∈ S, Real.log (p : ℝ)) / (N : ℝ) +
      ∑ k ∈ Finset.Icc 1 (N - 1),
        (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) /
          ((k : ℝ) * ((k : ℝ) + 1)) := by
    have h1 : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) =
        ∑ p ∈ S, (Real.log (p : ℝ) / (N : ℝ) +
          ∑ k ∈ Finset.Icc 1 (N - 1),
            if p ≤ k then Real.log (p : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, S] at hp
      have hp1 : 1 ≤ p := hp.2.one_le
      have hpN : p ≤ N := by omega
      have hinv := c1_inv_eq_telescope p N hp1 hpN
      have hmul : Real.log (p : ℝ) / (p : ℝ) =
          Real.log (p : ℝ) / (N : ℝ) +
          ∑ k ∈ Finset.Icc p (N - 1), Real.log (p : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
        have h := congrArg (Real.log (p : ℝ) * ·) hinv
        simp only [mul_add, Finset.mul_sum] at h
        have hrew1 : Real.log (p : ℝ) * (1 / (p : ℝ)) = Real.log (p : ℝ) / (p : ℝ) := by ring
        have hrew2 : Real.log (p : ℝ) * (1 / (N : ℝ)) = Real.log (p : ℝ) / (N : ℝ) := by ring
        rw [hrew1, hrew2] at h
        rw [h]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hmul]
      congr 1
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, S]
    constructor
    · rintro ⟨⟨_, hp⟩, hpk⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpk, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  have htheta_ub := c2_theta_sum_le_mul_log_four N
  have hdiv_ub : (∑ p ∈ S, Real.log (p : ℝ)) / (N : ℝ) ≤ Real.log 4 := by
    rw [div_le_iff₀ hN_pos]
    linarith
  linarith

lemma c3_log_succ_le_harmonic (D : ℕ) :
    Real.log ((D + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) := by
  induction D with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, Real.log_one, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.sum_empty, le_refl]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        1 / ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hm2_pos.ne' hm1_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
      have h2 : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
        have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast, add_div, div_self hm1_pos.ne']
        ring
      linarith
    change Real.log ((m + 2 : ℕ) : ℝ) ≤ _
    linarith

lemma c4_upper_eps_algebra (L ε' : ℝ)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2) (hL : 4 / ε' ≤ L) :
    1 / L + (1 + ε' / 4) / (1 - ε' / 4) ≤ 1 + ε' := by
  have hL_pos : 0 < L := by
    have h4 : (0 : ℝ) < 4 / ε' := by positivity
    linarith
  have h1 : 1 / L ≤ ε' / 4 := by
    rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 4)]
    have hmul : 4 ≤ L * ε' := (div_le_iff₀ hε'_pos).mp hL
    linarith
  have hden : 0 < 1 - ε' / 4 := by linarith
  have h2 : (1 + ε' / 4) / (1 - ε' / 4) ≤ 1 + 3 * ε' / 4 := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

lemma c4_two_le_floor_div_log_sq (N : ℕ) (hN4096 : 4096 ≤ N) (hlog4 : 4 ≤ Real.log (N : ℝ)) :
    2 ≤ Nat.floor ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ∧
      Nat.floor ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ N := by
  have hN_ge : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4096
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
  have hsqrt_ge : (64 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h64 : Real.sqrt (4096 : ℝ) = 64 := by
      rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_le_sqrt hN_ge]
  have hsq : (Real.log (N : ℝ)) ^ 2 ≤ 16 * Real.sqrt (N : ℝ) :=
    c2_log_sq_le_sixteen_sqrt (N : ℝ) hN_one
  have htwo_le : (2 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ hlog_sq_pos]
    have hmul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    nlinarith
  have hle_N : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) := by
    rw [div_le_iff₀ hlog_sq_pos]
    have h1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    nlinarith
  constructor
  · exact Nat.le_floor (by norm_num; exact htwo_le)
  · exact Nat.floor_le_of_le (by exact_mod_cast hle_N)

lemma c4_pnt_upper_pointwise (N : ℕ) (ε' : ℝ)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 2) (hN4096 : 4096 ≤ N)
    (hlog4 : 4 ≤ Real.log (N : ℝ)) (hlog_eps : 4 / ε' ≤ Real.log (N : ℝ))
    (hlog_C : 2 * (Real.log 2 + 2 * Real.log (4 / (ε' / 4))) / (ε' / 4) ≤ Real.log (N : ℝ))
    (hθ : (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤ (1 + ε' / 4) * (N : ℝ)) :
    (Nat.primeCounting N : ℝ) ≤ (1 + ε') * (N : ℝ) / Real.log (N : ℝ) := by
  set M := Nat.floor ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)
  have hlogM_all := c3_log_floor_div_log_sq_ge N (ε' / 4) (by linarith) (by linarith) hN4096 hlog4 hlog_C
  have hM2 : 2 ≤ M := hlogM_all.1
  have hMN : M ≤ N := hlogM_all.2.1
  have hlogM : (1 - ε' / 4) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := hlogM_all.2.2
  have hsplit := c3_primeCounting_le_of_theta_split N M hM2 hMN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4096
    linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have h1_sub_pos : 0 < 1 - ε' / 4 := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := by nlinarith
  have hM_le : (M : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (by positivity)
  have hdiv : (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)) / Real.log (M : ℝ) ≤
      ((1 + ε' / 4) * (N : ℝ)) / ((1 - ε' / 4) * Real.log (N : ℝ)) :=
    le_trans (div_le_div_of_nonneg_right hθ (le_of_lt hlogM_pos))
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogM)
  have halg := c4_upper_eps_algebra (Real.log (N : ℝ)) ε' hε'_pos hε'_le hlog_eps
  have hcomb : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      ((1 + ε' / 4) * (N : ℝ)) / ((1 - ε' / 4) * Real.log (N : ℝ)) ≤
      (1 + ε') * (N : ℝ) / Real.log (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right halg (show (0 : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) by positivity)
    have hL : (1 / Real.log (N : ℝ) + (1 + ε' / 4) / (1 - ε' / 4)) * ((N : ℝ) / Real.log (N : ℝ)) =
        (N : ℝ) / (Real.log (N : ℝ)) ^ 2 + ((1 + ε' / 4) * (N : ℝ)) / ((1 - ε' / 4) * Real.log (N : ℝ)) := by
      field_simp
    have hR : (1 + ε') * ((N : ℝ) / Real.log (N : ℝ)) = (1 + ε') * (N : ℝ) / Real.log (N : ℝ) := by ring
    linarith
  linarith

lemma c4_liminf_f_le_one :
    Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop ≤ 1 := by
  apply c1_liminf_le_one_of_pnt_upper
  intro ε hε
  set ε' := min (ε / 3) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le_eps : ε' ≤ ε / 3 := min_le_left _ _
  set B := max 4 (max (4 / ε') (2 * (Real.log 2 + 2 * Real.log (4 / (ε' / 4))) / (ε' / 4)))
  set N₀ := max 4096 (Nat.ceil (Real.exp B))
  have h_ev : ∀ᶠ N : ℕ in Filter.atTop, 4096 ≤ N ∧ B ≤ Real.log (N : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN => ⟨le_trans (le_max_left _ _) hN, ?_⟩⟩
    have h_exp : Real.exp B ≤ (N : ℝ) := by
      have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp B) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hN
      linarith
    have hlog := Real.log_le_log (Real.exp_pos B) h_exp
    rwa [Real.log_exp] at hlog
  refine ((c2_frequently_theta_sum_le (ε' / 4) (by linarith)).and_eventually h_ev).mono ?_
  intro N ⟨hθ, hN4096, hlogB⟩
  have hlog4 : 4 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogB
  have hlog_eps : 4 / ε' ≤ Real.log (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogB
  have hlog_C : 2 * (Real.log 2 + 2 * Real.log (4 / (ε' / 4))) / (ε' / 4) ≤ Real.log (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogB
  have hpnt := c4_pnt_upper_pointwise N ε' hε'_pos hε'_le_half hN4096 hlog4 hlog_eps hlog_C hθ
  have hmono : (Nat.primeCounting (N - 1) : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting (Nat.sub_le N 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4096
    linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hinv : 1 / Real.log (N : ℝ) ≤ ε' / 4 := by
    rw [div_le_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 4)]
    have hmul : 4 ≤ Real.log (N : ℝ) * ε' := (div_le_iff₀ hε'_pos).mp hlog_eps
    linarith
  refine ⟨by omega, ?_⟩
  have h1 : (Nat.primeCounting (N - 1) : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ) ≤
      ((1 + ε') * (N : ℝ) / Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
    gcongr
    exact le_trans hmono hpnt
  have h2 : ((1 + ε') * (N : ℝ) / Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) / (N : ℝ) =
      (1 + ε') * (1 + 1 / Real.log (N : ℝ)) := by
    field_simp
    ring
  have h3 : (1 + ε') * (1 + 1 / Real.log (N : ℝ)) ≤ (1 + ε') * (1 + ε' / 4) := by
    gcongr
  nlinarith

lemma c4_sum_Icc_split (K N : ℕ) (hK : 1 ≤ K) (hKN : K ≤ N) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (N - 1), g k =
      (∑ k ∈ Finset.Icc 1 (K - 1), g k) + ∑ k ∈ Finset.Icc K (N - 1), g k := by
  have hunion : Finset.Icc 1 (N - 1) = Finset.Icc 1 (K - 1) ∪ Finset.Icc K (N - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K (N - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hunion, Finset.sum_union hdisj]

lemma c4_frequently_theta_sum_ge (η : ℝ) (hη : 0 < η) :
    ∃ᶠ N : ℕ in Filter.atTop,
      (1 - η) * (N : ℝ) ≤ ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
  set η' := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le_half : η' ≤ 1 / 2 := min_le_right _ _
  have hη'_le : η' ≤ η := min_le_left _ _
  suffices h : ∃ᶠ N : ℕ in Filter.atTop,
      (1 - η') * (N : ℝ) ≤ ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) by
    refine h.mono fun N hN => le_trans ?_ hN
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  by_contra hnot
  rw [Filter.frequently_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨K, hK⟩
  set K₀ := max K 2
  set C := ∑ k ∈ Finset.Icc 1 (K₀ - 1),
    (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1))
  set B := (C + 11 + Real.log 4) / η'
  set N := max (K₀ + 1) (Nat.ceil (Real.exp B))
  have hN_ge_K0 : K₀ + 1 ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := by omega
  have habel := c3_abel_mertens_ge N hN2
  have hsplit := c4_sum_Icc_split K₀ N (by omega) (by omega)
    (fun k => (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)))
  have htail : ∑ k ∈ Finset.Icc K₀ (N - 1),
      (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
      (1 - η') * (1 + Real.log (N : ℝ)) := by
    have h1 : ∑ k ∈ Finset.Icc K₀ (N - 1),
        (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.Icc K₀ (N - 1), (1 - η') * ((1 : ℝ) / (k : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_ge : K ≤ k := le_trans (le_max_left _ _) (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have : 2 ≤ k := le_trans (le_max_right _ _) (Finset.mem_Icc.mp hk).1
        exact_mod_cast (by omega : 0 < k)
      have hθk : ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ) ≤ (1 - η') * (k : ℝ) :=
        le_of_lt (hK k hk_ge)
      have hdiv1 : (∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, Real.log (p : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
          ((1 - η') * (k : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hθk (by positivity)
      have hdiv2 : ((1 - η') * (k : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) = (1 - η') * (1 / ((k : ℝ) + 1)) := by
        field_simp
      have hinv : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
        one_div_le_one_div_of_le hk_pos (by linarith)
      have hmul : (1 - η') * (1 / ((k : ℝ) + 1)) ≤ (1 - η') * (1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by linarith)
      linarith
    have h2 : ∑ k ∈ Finset.Icc K₀ (N - 1), (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have hsub : Finset.Icc K₀ (N - 1) ⊆ Finset.Icc 1 N := by
        intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      have hle : ∑ k ∈ Finset.Icc K₀ (N - 1), (1 : ℝ) / (k : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
      exact le_trans hle (c1_harmonic_le_one_add_log N (by omega))
    rw [← Finset.mul_sum] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hlog_ge : B ≤ Real.log (N : ℝ) := by
    have h_exp : Real.exp B ≤ (N : ℝ) := by
      have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp B) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right (K₀ + 1) _
      linarith
    have hlog := Real.log_le_log (Real.exp_pos B) h_exp
    rwa [Real.log_exp] at hlog
  have hmulB : C + 11 + Real.log 4 ≤ η' * Real.log (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hη'_pos)
    have hB : η' * B = C + 11 + Real.log 4 := by
      dsimp only [B]
      field_simp
    linarith
  have hexp : (1 - η') * (1 + Real.log (N : ℝ)) = 1 - η' + Real.log (N : ℝ) - η' * Real.log (N : ℝ) := by ring
  linarith

lemma c4_cesaro_lower_pointwise (N : ℕ) (ε : ℝ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hN2 : 2 ≤ N)
    (hN_inv : 8 / ε ≤ (N : ℝ))
    (hlog_N : (8 / ε) * Real.log (8 / ε) ≤ Real.log (N : ℝ))
    (hθ : (1 - ε / 8) * (N : ℝ) ≤ ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)) :
    (1 - ε) * ((N + 1 + Nat.floor ((ε / 8) * (N : ℝ)) : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.range (N + 1 + Nat.floor ((ε / 8) * (N : ℝ))), Erdos950.f n := by
  set δ := ε / 8
  set M := N + 1 + Nat.floor (δ * (N : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 1 := by dsimp only [δ]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_delta_N : (1 - δ) * Real.log (N : ℝ) ≤ Real.log (δ * (N : ℝ)) := by
    have hlog_mul : Real.log (δ * (N : ℝ)) = Real.log δ + Real.log (N : ℝ) :=
      Real.log_mul (ne_of_gt hδ_pos) (ne_of_gt hN_pos)
    have hlog_inv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    have hinv_eq : 1 / δ = 8 / ε := by dsimp only [δ]; field_simp
    have hbound : Real.log (1 / δ) ≤ δ * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_N (le_of_lt hδ_pos)
      have hL : δ * ((8 / ε) * Real.log (8 / ε)) = Real.log (1 / δ) := by
        rw [← hinv_eq]; dsimp only [δ]; field_simp
      linarith
    linarith
  have hsum_ge : (1 - δ) * (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      ∑ n ∈ Finset.range M, Erdos950.f n := by
    rw [c1_sum_f_eq_prime_harmonic M]
    have hsub : (Finset.range (N + 1)).filter Nat.Prime ⊆ (Finset.range M).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hdrop : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 (M - 1 - p), (1 : ℝ) / (k : ℝ) ≤
        ∑ p ∈ (Finset.range M).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 (M - 1 - p), (1 : ℝ) / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) hdrop
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
    have hp_le_N : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : p ≤ N)
    have hlog_p_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hp_pos hp_le_N
    have hstep1 : (1 - δ) * Real.log (p : ℝ) ≤ Real.log (δ * (N : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left hlog_p_le (by linarith)) hlog_delta_N
    have hD : δ * (N : ℝ) ≤ ((M - 1 - p + 1 : ℕ) : ℝ) := by
      have hfl : δ * (N : ℝ) < (Nat.floor (δ * (N : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hnat : Nat.floor (δ * (N : ℝ)) + 1 ≤ M - 1 - p + 1 := by omega
      have hcast : ((Nat.floor (δ * (N : ℝ)) + 1 : ℕ) : ℝ) ≤ ((M - 1 - p + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
    have hstep2 : Real.log (δ * (N : ℝ)) ≤ Real.log ((M - 1 - p + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hD
    exact le_trans hstep1 (le_trans hstep2 (c3_log_succ_le_harmonic (M - 1 - p)))
  have hM_le : (M : ℝ) ≤ (1 + 2 * δ) * (N : ℝ) := by
    have hfl : (Nat.floor (δ * (N : ℝ)) : ℝ) ≤ δ * (N : ℝ) := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ δ * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN_inv (le_of_lt hδ_pos)
      have h1 : δ * (8 / ε) = 1 := by dsimp only [δ]; field_simp
      linarith
    have hM_cast : (M : ℝ) = (N : ℝ) + 1 + (Nat.floor (δ * (N : ℝ)) : ℝ) := by
      dsimp only [M]; push_cast; ring
    linarith
  have hquad : (1 - ε) * ((1 + 2 * δ) * (N : ℝ)) ≤ (1 - δ) * ((1 - δ) * (N : ℝ)) := by
    have hdiff : (1 - δ) * (1 - δ) - (1 - ε) * (1 + 2 * δ) = ε / 2 + 17 * ε ^ 2 / 64 := by
      dsimp only [δ]; ring
    have hpos : (0 : ℝ) ≤ (1 - δ) * (1 - δ) - (1 - ε) * (1 + 2 * δ) := by rw [hdiff]; positivity
    nlinarith
  have h1 : (1 - ε) * (M : ℝ) ≤ (1 - ε) * ((1 + 2 * δ) * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hM_le (by linarith)
  have h2 : (1 - δ) * ((1 - δ) * (N : ℝ)) ≤ (1 - δ) * (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left hθ (by linarith)
  linarith

lemma c4_frequently_cesaro_ge (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ∃ᶠ M : ℕ in Filter.atTop, (1 - ε) * (M : ℝ) ≤ ∑ n ∈ Finset.range M, Erdos950.f n := by
  rw [Filter.frequently_atTop]
  intro M₀
  set B := (8 / ε) * Real.log (8 / ε)
  set N₀ := max M₀ (max 2 (max (Nat.ceil (8 / ε)) (Nat.ceil (Real.exp B))))
  have hfreq := c4_frequently_theta_sum_ge (ε / 8) (by linarith)
  rw [Filter.frequently_atTop] at hfreq
  rcases hfreq N₀ with ⟨N, hN_ge, hθ⟩
  have hN_M0 : M₀ ≤ N := le_trans (le_max_left _ _) hN_ge
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hN_inv : 8 / ε ≤ (N : ℝ) := by
    have h1 : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (8 / ε) ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN_ge
    have h3 : (Nat.ceil (8 / ε) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  have hlog_N : B ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp B ≤ (Nat.ceil (Real.exp B) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp B) ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN_ge
    have h3 : (Nat.ceil (Real.exp B) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    have hlog := Real.log_le_log (Real.exp_pos B) (le_trans h1 h3)
    rwa [Real.log_exp] at hlog
  refine ⟨N + 1 + Nat.floor ((ε / 8) * (N : ℝ)), by omega, ?_⟩
  exact c4_cesaro_lower_pointwise N ε hε_pos hε_lt hN2 hN_inv hlog_N hθ

lemma c4_limsup_ge_of_frequently_cesaro (c : ℝ)
    (hfreq : ∃ᶠ M : ℕ in Filter.atTop, c * (M : ℝ) ≤ ∑ n ∈ Finset.range M, Erdos950.f n) :
    (c : EReal) ≤ Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop := by
  by_contra hnot
  have hlt : Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop < (c : EReal) := lt_of_not_ge hnot
  have hb_ex : ∃ b : ℝ, Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop < (b : EReal) ∧ b < c := by
    generalize Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop = L at hlt
    induction L with
    | bot => exact ⟨c - 1, EReal.bot_lt_coe _, by linarith⟩
    | coe r =>
      have hrc : r < c := EReal.coe_lt_coe_iff.mp hlt
      exact ⟨(r + c) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    | top => exact absurd hlt (not_lt.mpr le_top)
  rcases hb_ex with ⟨b, hL_lt_b, hbc⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (Erdos950.f n : EReal) < (b : EReal) :=
    Filter.eventually_lt_of_limsup_lt hL_lt_b
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K, hK⟩
  set S_K := ∑ n ∈ Finset.range K, Erdos950.f n
  set M₀ := max K (Nat.ceil ((S_K - (K : ℝ) * b + 1) / (c - b)))
  rw [Filter.frequently_atTop] at hfreq
  rcases hfreq M₀ with ⟨M, hM_ge, hsum_ge⟩
  have hKM : K ≤ M := le_trans (le_max_left _ _) hM_ge
  have hsplit : ∑ n ∈ Finset.range M, Erdos950.f n = S_K + ∑ n ∈ Finset.Ico K M, Erdos950.f n := by
    have hunion : Finset.range M = Finset.range K ∪ Finset.Ico K M := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hunion, Finset.sum_union hdisj]
  have htail : ∑ n ∈ Finset.Ico K M, Erdos950.f n ≤ ((M : ℝ) - (K : ℝ)) * b := by
    have h1 : ∑ n ∈ Finset.Ico K M, Erdos950.f n ≤ ∑ _n ∈ Finset.Ico K M, b :=
      Finset.sum_le_sum fun n hn => le_of_lt (EReal.coe_lt_coe_iff.mp (hK n (Finset.mem_Ico.mp hn).1))
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have hcast : ((M - K : ℕ) : ℝ) = (M : ℝ) - (K : ℝ) := Nat.cast_sub hKM
    rw [hcast] at h1
    exact h1
  have hM_big : (S_K - (K : ℝ) * b + 1) / (c - b) ≤ (M : ℝ) := by
    have h1 : (S_K - (K : ℝ) * b + 1) / (c - b) ≤ (Nat.ceil ((S_K - (K : ℝ) * b + 1) / (c - b)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((S_K - (K : ℝ) * b + 1) / (c - b)) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hM_ge
    linarith
  have hcb_pos : 0 < c - b := by linarith
  have hcontra : S_K - (K : ℝ) * b + 1 ≤ (c - b) * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left hM_big (le_of_lt hcb_pos)
    have hL : (c - b) * ((S_K - (K : ℝ) * b + 1) / (c - b)) = S_K - (K : ℝ) * b + 1 := by field_simp
    linarith
  linarith

lemma c4_limsup_f_ge_one :
    (1 : EReal) ≤ Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop := by
  by_contra hnot
  have hlt : Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop < ((1 : ℝ) : EReal) :=
    lt_of_not_ge hnot
  have hb_ex : ∃ b : ℝ, Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop < (b : EReal) ∧ b < 1 := by
    generalize Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop = L at hlt
    induction L with
    | bot => exact ⟨0, EReal.bot_lt_coe _, by norm_num⟩
    | coe r =>
      have hr1 : r < 1 := EReal.coe_lt_coe_iff.mp hlt
      exact ⟨(r + 1) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    | top => exact absurd hlt (not_lt.mpr le_top)
  rcases hb_ex with ⟨b, hL_lt_b, hb1⟩
  set ε := min ((1 - b) / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hge : ((1 - ε : ℝ) : EReal) ≤ Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop :=
    c4_limsup_ge_of_frequently_cesaro (1 - ε) (c4_frequently_cesaro_ge ε hε_pos hε_lt)
  have hlt_real : (1 - ε : ℝ) < b := EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hge hL_lt_b)
  have hε_le : ε ≤ (1 - b) / 2 := min_le_left _ _
  linarith

lemma c4_liminf_le_one_le_limsup :
    Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop ≤ 1 ∧
      (1 : EReal) ≤ Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop :=
  ⟨c4_liminf_f_le_one, c4_limsup_f_ge_one⟩

lemma c4_one_div_eq_tail_sum (m d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    (1 : ℝ) / (d : ℝ) = (1 : ℝ) / (m : ℝ) +
      ∑ k ∈ Finset.Icc d (m - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  have hdiff : ∀ k ∈ Finset.Icc d (m - 1),
      (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := le_trans hd (Finset.mem_Icc.mp hk).1
      exact_mod_cast (by omega : 0 < k)
    field_simp
    ring
  rw [Finset.sum_congr rfl hdiff]
  clear hdiff
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hdm with rfl | hlt
    · have hemp : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [Nat.add_sub_cancel, hemp, Finset.sum_empty, add_zero]
    · have hdm' : d ≤ m := by omega
      have hsub : Finset.Icc d m = insert m (Finset.Icc d (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Icc d (m - 1) := by
        simp only [Finset.mem_Icc]; omega
      have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [Nat.add_sub_cancel, hsub, Finset.sum_insert hnotmem, hm_cast]
      have hih := ih hdm'
      linarith

lemma c4_frequently_f_lt_one_add (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in Filter.atTop, Erdos950.f n < 1 + ε := by
  have hlt : Filter.liminf (fun n => (Erdos950.f n : EReal)) Filter.atTop < ((1 + ε : ℝ) : EReal) :=
    lt_of_le_of_lt c4_liminf_f_le_one (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, (Erdos950.f n : EReal) < ((1 + ε : ℝ) : EReal) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  exact hfreq.mono fun n hn => EReal.coe_lt_coe_iff.mp hn

lemma c4_frequently_f_gt_one_sub (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in Filter.atTop, 1 - ε < Erdos950.f n := by
  have hlt : ((1 - ε : ℝ) : EReal) < Filter.limsup (fun n => (Erdos950.f n : EReal)) Filter.atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) c4_limsup_f_ge_one
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, ((1 - ε : ℝ) : EReal) < (Erdos950.f n : EReal) :=
    Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt
  exact hfreq.mono fun n hn => EReal.coe_lt_coe_iff.mp hn

lemma c4_f_eq_sum_natPrime (n : ℕ) :
    Erdos950.f n = ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / ((n : ℝ) - (p : ℝ)) := by
  unfold Erdos950.f
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.prime_iff]

lemma c5_toy_inv_le_log_diff (d : ℕ) (hd : 2 ≤ d) :
    (1 : ℝ) / (d : ℝ) ≤ Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d - 1 by omega)
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hd1_pos hd_pos)
  rw [Real.log_div (ne_of_gt hd1_pos) (ne_of_gt hd_pos)] at hlog
  have hdiv : ((d - 1 : ℕ) : ℝ) / (d : ℝ) - 1 = -((1 : ℝ) / (d : ℝ)) := by
    rw [hcast]
    field_simp
    ring
  rw [hdiv] at hlog
  linarith

lemma c5_toy_inv_mul_log_le_log_log_diff (d : ℕ) (hd : 3 ≤ d) :
    (1 : ℝ) / (((d : ℝ) + 1) * Real.log (d : ℝ)) ≤
      Real.log (Real.log (d : ℝ)) - Real.log (Real.log ((d - 1 : ℕ) : ℝ)) := by
  have h1 : (1 : ℝ) / (d : ℝ) ≤ Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ) :=
    c5_toy_inv_le_log_diff d (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1_gt : (1 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < d - 1 by omega)
  have hd_gt : (1 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 1 < d by omega)
  have hlog1_pos : (0 : ℝ) < Real.log ((d - 1 : ℕ) : ℝ) := Real.log_pos hd1_gt
  have hlog_pos : (0 : ℝ) < Real.log (d : ℝ) := Real.log_pos hd_gt
  have hlog2 := Real.log_le_sub_one_of_pos (div_pos hlog1_pos hlog_pos)
  rw [Real.log_div (ne_of_gt hlog1_pos) (ne_of_gt hlog_pos)] at hlog2
  have hdiv : (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)) / Real.log (d : ℝ) ≤
      Real.log (Real.log (d : ℝ)) - Real.log (Real.log ((d - 1 : ℕ) : ℝ)) := by
    have heq : Real.log ((d - 1 : ℕ) : ℝ) / Real.log (d : ℝ) - 1 =
        -((Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)) / Real.log (d : ℝ)) := by
      field_simp
      ring
    rw [heq] at hlog2
    linarith
  have hstep1 : (1 : ℝ) / (((d : ℝ) + 1) * Real.log (d : ℝ)) ≤
      ((1 : ℝ) / (d : ℝ)) / Real.log (d : ℝ) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (mul_pos hd_pos hlog_pos)
    nlinarith
  have hstep2 : ((1 : ℝ) / (d : ℝ)) / Real.log (d : ℝ) ≤
      (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)) / Real.log (d : ℝ) :=
    div_le_div_of_nonneg_right h1 (le_of_lt hlog_pos)
  linarith

lemma c5_sum_Icc_sub_pred (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ d ∈ Finset.Icc (a + 1) b, (f d - f (d - 1)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (a + 1) a = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, sub_self]
  | succ k hak ih =>
    have hsplit : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc (a + 1) k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma c5_card_primes_sub_le (n d : ℕ) (hn : 1 ≤ n) :
    ((Finset.range n).filter (fun p => Nat.Prime p ∧ n - p ≤ d)).card =
      Nat.primeCounting (n - 1) - Nat.primeCounting (n - 1 - d) := by
  have hsub : (Finset.range (n - 1 - d + 1)).filter Nat.Prime ⊆
      (Finset.range n).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have heq : (Finset.range n).filter (fun p => Nat.Prime p ∧ n - p ≤ d) =
      ((Finset.range n).filter Nat.Prime) \ ((Finset.range (n - 1 - d + 1)).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    constructor
    · rintro ⟨hlt, hp, hle⟩
      have hp2 := hp.two_le
      exact ⟨⟨hlt, hp⟩, fun h => by omega⟩
    · rintro ⟨⟨hlt, hp⟩, hnot⟩
      have hp2 := hp.two_le
      refine ⟨hlt, hp, ?_⟩
      by_contra hlt'
      exact hnot ⟨by omega, hp⟩
  rw [heq, Finset.card_sdiff_of_subset hsub]
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]

lemma c5_harmonic_le_one_add_log (D : ℕ) (hD : 1 ≤ D) :
    ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (D : ℝ) := by
  have hsplit : ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k : ℝ) =
      (1 : ℝ) + ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (k : ℝ) := by
    have h := c4_sum_Icc_split 2 (D + 1) (by omega) (by omega) (fun k => (1 : ℝ) / (k : ℝ))
    have h1 : D + 1 - 1 = D := by omega
    have h2 : 2 - 1 = 1 := by omega
    rw [h1, h2] at h
    rw [h]
    congr 1
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
  rw [hsplit]
  have hle : ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (k : ℝ) ≤
      ∑ k ∈ Finset.Icc 2 D, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    exact c5_toy_inv_le_log_diff k hk.1
  have htel := c5_sum_Icc_sub_pred (fun k => Real.log (k : ℝ)) 1 D hD
  simp only [Nat.cast_one, Real.log_one, sub_zero] at htel
  linarith

lemma c5_f_eq_abel_sum (n : ℕ) (hn : 2 ≤ n) :
    Erdos950.f n =
      (Nat.primeCounting (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) +
      ∑ d ∈ Finset.Icc 1 (n - 2),
        ((Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - d) : ℝ)) /
          ((d : ℝ) * ((d : ℝ) + 1)) := by
  rw [c4_f_eq_sum_natPrime]
  have hterm : ∀ p ∈ (Finset.range n).filter Nat.Prime,
      (1 : ℝ) / ((n : ℝ) - (p : ℝ)) =
        (1 : ℝ) / ((n - 1 : ℕ) : ℝ) +
        ∑ d ∈ Finset.Icc 1 (n - 2),
          if n - p ≤ d then (1 : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) else 0 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    have hsub_cast : (n : ℝ) - (p : ℝ) = ((n - p : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : p ≤ n)]
    rw [hsub_cast]
    have htail := c4_one_div_eq_tail_sum (n - 1) (n - p) (by omega) (by omega)
    have hn2 : n - 1 - 1 = n - 2 := by omega
    rw [hn2] at htail
    rw [htail]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    congr 1
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _hd => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    congr 1
    have hfilt : ((Finset.range n).filter Nat.Prime).filter (fun p => n - p ≤ d) =
        (Finset.range n).filter (fun p => Nat.Prime p ∧ n - p ≤ d) := by
      ext p
      simp only [Finset.mem_filter]
      tauto
    rw [hfilt, c5_card_primes_sub_le n d (by omega)]
    rw [Nat.cast_sub (c2_primeCounting_mono (by omega : n - 1 - d ≤ n - 1))]

lemma c5_f_le_of_prime_gap_and_density_upper
    (n Y Z : ℕ) (C D : ℝ)
    (hY : 2 ≤ Y) (hYZ : Y ≤ Z) (hZn : Z ≤ n - 2)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hgap : Nat.primeCounting (n - 1) = Nat.primeCounting (n - 1 - Y))
    (hbt : ∀ d ∈ Finset.Icc (Y + 1) Z,
      (Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - d) : ℝ) ≤
        C * (d : ℝ) / Real.log (d : ℝ))
    (hpnt : ∀ d ∈ Finset.Icc (Z + 1) (n - 2),
      (Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - d) : ℝ) ≤
        D * (d : ℝ) / Real.log (n : ℝ)) :
    Erdos950.f n ≤
      (Nat.primeCounting (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) +
      C * (Real.log (Real.log (Z : ℝ)) - Real.log (Real.log (Y : ℝ))) +
      D * (Real.log (n : ℝ) - Real.log (Z : ℝ)) / Real.log (n : ℝ) := by
  have hn4 : 4 ≤ n := by omega
  rw [c5_f_eq_abel_sum n (by omega)]
  set g : ℕ → ℝ := fun d =>
    ((Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - d) : ℝ)) /
      ((d : ℝ) * ((d : ℝ) + 1))
  have hsplit1 : ∑ d ∈ Finset.Icc 1 (n - 2), g d =
      (∑ d ∈ Finset.Icc 1 Z, g d) + ∑ d ∈ Finset.Icc (Z + 1) (n - 2), g d := by
    have h := c4_sum_Icc_split (Z + 1) (n - 1) (by omega) (by omega) g
    have h1 : n - 1 - 1 = n - 2 := by omega
    have h2 : Z + 1 - 1 = Z := by omega
    rw [h1, h2] at h
    exact h
  have hsplit2 : ∑ d ∈ Finset.Icc 1 Z, g d =
      (∑ d ∈ Finset.Icc 1 Y, g d) + ∑ d ∈ Finset.Icc (Y + 1) Z, g d := by
    have h := c4_sum_Icc_split (Y + 1) (Z + 1) (by omega) (by omega) g
    have h1 : Z + 1 - 1 = Z := by omega
    have h2 : Y + 1 - 1 = Y := by omega
    rw [h1, h2] at h
    exact h
  have hsum1 : ∑ d ∈ Finset.Icc 1 Y, g d = 0 := by
    refine Finset.sum_eq_zero (fun d hd => ?_)
    simp only [Finset.mem_Icc] at hd
    have hle1 : Nat.primeCounting (n - 1 - Y) ≤ Nat.primeCounting (n - 1 - d) :=
      c2_primeCounting_mono (by omega)
    have hle2 : Nat.primeCounting (n - 1 - d) ≤ Nat.primeCounting (n - 1) :=
      c2_primeCounting_mono (by omega)
    have heq : Nat.primeCounting (n - 1 - d) = Nat.primeCounting (n - 1) := by omega
    simp only [g, heq, sub_self, zero_div]
  have hsum2 : ∑ d ∈ Finset.Icc (Y + 1) Z, g d ≤
      C * (Real.log (Real.log (Z : ℝ)) - Real.log (Real.log (Y : ℝ))) := by
    calc ∑ d ∈ Finset.Icc (Y + 1) Z, g d
        ≤ ∑ d ∈ Finset.Icc (Y + 1) Z,
            C * (Real.log (Real.log (d : ℝ)) - Real.log (Real.log ((d - 1 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hd_mem := hd
          simp only [Finset.mem_Icc] at hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
          have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
          have hden_pos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := mul_pos hd_pos hd1_pos
          have hlog_pos : (0 : ℝ) < Real.log (d : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < d by omega))
          have h1 : g d ≤ (C * (d : ℝ) / Real.log (d : ℝ)) / ((d : ℝ) * ((d : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (hbt d hd_mem) (le_of_lt hden_pos)
          have h2 : (C * (d : ℝ) / Real.log (d : ℝ)) / ((d : ℝ) * ((d : ℝ) + 1)) =
              C * ((1 : ℝ) / (((d : ℝ) + 1) * Real.log (d : ℝ))) := by
            field_simp
          have h3 := c5_toy_inv_mul_log_le_log_log_diff d (by omega)
          have h4 := mul_le_mul_of_nonneg_left h3 hC
          linarith
      _ = C * ∑ d ∈ Finset.Icc (Y + 1) Z,
            (Real.log (Real.log (d : ℝ)) - Real.log (Real.log ((d - 1 : ℕ) : ℝ))) := by
          rw [← Finset.mul_sum]
      _ = C * (Real.log (Real.log (Z : ℝ)) - Real.log (Real.log (Y : ℝ))) := by
          rw [c5_sum_Icc_sub_pred (fun k => Real.log (Real.log (k : ℝ))) Y Z hYZ]
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsum3 : ∑ d ∈ Finset.Icc (Z + 1) (n - 2), g d ≤
      D * (Real.log (n : ℝ) - Real.log (Z : ℝ)) / Real.log (n : ℝ) := by
    have hDlog : 0 ≤ D / Real.log (n : ℝ) := div_nonneg hD (le_of_lt hlogn_pos)
    calc ∑ d ∈ Finset.Icc (Z + 1) (n - 2), g d
        ≤ ∑ d ∈ Finset.Icc (Z + 1) (n - 2),
            (D / Real.log (n : ℝ)) * (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hd_mem := hd
          simp only [Finset.mem_Icc] at hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
          have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
          have hden_pos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := mul_pos hd_pos hd1_pos
          have h1 : g d ≤ (D * (d : ℝ) / Real.log (n : ℝ)) / ((d : ℝ) * ((d : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (hpnt d hd_mem) (le_of_lt hden_pos)
          have h2 : (D * (d : ℝ) / Real.log (n : ℝ)) / ((d : ℝ) * ((d : ℝ) + 1)) =
              (D / Real.log (n : ℝ)) * ((1 : ℝ) / ((d : ℝ) + 1)) := by
            field_simp
          have hinv : (1 : ℝ) / ((d : ℝ) + 1) ≤ (1 : ℝ) / (d : ℝ) :=
            one_div_le_one_div_of_le hd_pos (by linarith)
          have h3 := le_trans hinv (c5_toy_inv_le_log_diff d (by omega))
          have h4 := mul_le_mul_of_nonneg_left h3 hDlog
          linarith
      _ = (D / Real.log (n : ℝ)) * ∑ d ∈ Finset.Icc (Z + 1) (n - 2),
            (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (D / Real.log (n : ℝ)) * (Real.log ((n - 2 : ℕ) : ℝ) - Real.log (Z : ℝ)) := by
          rw [c5_sum_Icc_sub_pred (fun k => Real.log (k : ℝ)) Z (n - 2) hZn]
      _ ≤ (D / Real.log (n : ℝ)) * (Real.log (n : ℝ) - Real.log (Z : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hDlog
          have hle : Real.log ((n - 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
            apply Real.log_le_log
            · exact_mod_cast (show 0 < n - 2 by omega)
            · exact_mod_cast (show n - 2 ≤ n by omega)
          linarith
      _ = D * (Real.log (n : ℝ) - Real.log (Z : ℝ)) / Real.log (n : ℝ) := by
          ring
  linarith

lemma c5_sum_f_eq_sum_harmonic (M : ℕ) :
    ∑ n ∈ Finset.range M, Erdos950.f n =
      ∑ p ∈ (Finset.range M).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 1 (M - 1 - p), (1 : ℝ) / (k : ℝ) := by
  have h1 : ∑ n ∈ Finset.range M, Erdos950.f n =
      ∑ n ∈ Finset.range M, ∑ p ∈ (Finset.range M).filter Nat.Prime,
        if p < n then (1 : ℝ) / ((n : ℝ) - (p : ℝ)) else 0 := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [c4_f_eq_sum_natPrime, ← Finset.sum_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    constructor
    · rintro ⟨hlt, hp⟩
      exact ⟨⟨by omega, hp⟩, hlt⟩
    · rintro ⟨⟨_, hp⟩, hlt⟩
      exact ⟨hlt, hp⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun n => n - p) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_Icc]
    omega
  · intro n1 hn1 n2 hn2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn1 hn2
    dsimp only at heq
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨p + k, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      omega
    · dsimp only
      omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rw [Nat.cast_sub (by omega : p ≤ n)]

lemma c5_sum_f_le_primeCounting_mul (M : ℕ) (hM : 2 ≤ M) :
    ∑ n ∈ Finset.range M, Erdos950.f n ≤
      (Nat.primeCounting (M - 1) : ℝ) * (1 + Real.log (M : ℝ)) := by
  rw [c5_sum_f_eq_sum_harmonic]
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hle : ∑ p ∈ (Finset.range M).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 1 (M - 1 - p), (1 : ℝ) / (k : ℝ) ≤
      ∑ _p ∈ (Finset.range M).filter Nat.Prime, (1 + Real.log (M : ℝ)) := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    by_cases hzero : M - 1 - p = 0
    · rw [hzero]
      have hempty : Finset.Icc 1 0 = ∅ := by
        ext x
        simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hempty, Finset.sum_empty]
      linarith
    · have hpos : 1 ≤ M - 1 - p := by omega
      have hharm := c5_harmonic_le_one_add_log (M - 1 - p) hpos
      have hlog_le : Real.log ((M - 1 - p : ℕ) : ℝ) ≤ Real.log (M : ℝ) := by
        apply Real.log_le_log
        · exact_mod_cast (show 0 < M - 1 - p by omega)
        · exact_mod_cast (show M - 1 - p ≤ M by omega)
      linarith
  calc ∑ p ∈ (Finset.range M).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 1 (M - 1 - p), (1 : ℝ) / (k : ℝ)
      ≤ ∑ _p ∈ (Finset.range M).filter Nat.Prime, (1 + Real.log (M : ℝ)) := hle
    _ = (((Finset.range M).filter Nat.Prime).card : ℝ) * (1 + Real.log (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.primeCounting (M - 1) : ℝ) * (1 + Real.log (M : ℝ)) := by
        congr 1
        simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        have hM1 : M - 1 + 1 = M := by omega
        rw [hM1]

lemma c5_f_le_of_prime_gap_power
    (n Y Z : ℕ) (C D θ β1 β2 : ℝ)
    (hY : 2 ≤ Y) (hYZ : Y ≤ Z) (hZn : Z ≤ n - 2)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hθ : 0 < θ) (hβ2 : 0 < β2)
    (hY_ge : (n : ℝ) ^ θ ≤ (Y : ℝ))
    (hZ_ge : (n : ℝ) ^ β1 ≤ (Z : ℝ))
    (hZ_le : (Z : ℝ) ≤ (n : ℝ) ^ β2)
    (hgap : Nat.primeCounting (n - 1) = Nat.primeCounting (n - 1 - Y))
    (hbt : ∀ d ∈ Finset.Icc (Y + 1) Z,
      (Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - d) : ℝ) ≤
        C * (d : ℝ) / Real.log (d : ℝ))
    (hpnt : ∀ d ∈ Finset.Icc (Z + 1) (n - 2),
      (Nat.primeCounting (n - 1) : ℝ) - (Nat.primeCounting (n - 1 - d) : ℝ) ≤
        D * (d : ℝ) / Real.log (n : ℝ)) :
    Erdos950.f n ≤
      (Nat.primeCounting (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) +
      C * Real.log (β2 / θ) +
      D * (1 - β1) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hY_gt1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hZ_gt1 : (1 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 1 < Z by omega)
  have hlogY_pos : (0 : ℝ) < Real.log (Y : ℝ) := Real.log_pos hY_gt1
  have hlogZ_pos : (0 : ℝ) < Real.log (Z : ℝ) := Real.log_pos hZ_gt1
  have hbase := c5_f_le_of_prime_gap_and_density_upper n Y Z C D hY hYZ hZn hC hD hgap hbt hpnt
  have hlogY_ge : θ * Real.log (n : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos θ) hY_ge
    rwa [Real.log_rpow hn_pos] at h1
  have hlogZ_ge : β1 * Real.log (n : ℝ) ≤ Real.log (Z : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos β1) hZ_ge
    rwa [Real.log_rpow hn_pos] at h1
  have hlogZ_le : Real.log (Z : ℝ) ≤ β2 * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by linarith : (0 : ℝ) < (Z : ℝ)) hZ_le
    rwa [Real.log_rpow hn_pos] at h1
  have hll_le : Real.log (Real.log (Z : ℝ)) - Real.log (Real.log (Y : ℝ)) ≤
      Real.log (β2 / θ) := by
    have h1 : Real.log (Real.log (Z : ℝ)) ≤ Real.log (β2 * Real.log (n : ℝ)) :=
      Real.log_le_log hlogZ_pos hlogZ_le
    have h2 : Real.log (θ * Real.log (n : ℝ)) ≤ Real.log (Real.log (Y : ℝ)) :=
      Real.log_le_log (mul_pos hθ hlogn_pos) hlogY_ge
    have h3 : Real.log (β2 * Real.log (n : ℝ)) - Real.log (θ * Real.log (n : ℝ)) =
        Real.log (β2 / θ) := by
      rw [Real.log_mul (ne_of_gt hβ2) (ne_of_gt hlogn_pos),
          Real.log_mul (ne_of_gt hθ) (ne_of_gt hlogn_pos),
          Real.log_div (ne_of_gt hβ2) (ne_of_gt hθ)]
      ring
    linarith
  have hrem_le : D * (Real.log (n : ℝ) - Real.log (Z : ℝ)) / Real.log (n : ℝ) ≤
      D * (1 - β1) := by
    have h1 : (Real.log (n : ℝ) - Real.log (Z : ℝ)) / Real.log (n : ℝ) ≤ 1 - β1 := by
      rw [div_le_iff₀ hlogn_pos]
      nlinarith
    have h2 : D * (Real.log (n : ℝ) - Real.log (Z : ℝ)) / Real.log (n : ℝ) =
        D * ((Real.log (n : ℝ) - Real.log (Z : ℝ)) / Real.log (n : ℝ)) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 hD
  have hmul_le : C * (Real.log (Real.log (Z : ℝ)) - Real.log (Real.log (Y : ℝ))) ≤
      C * Real.log (β2 / θ) :=
    mul_le_mul_of_nonneg_left hll_le hC
  linarith

lemma c5_f_nonneg (n : ℕ) : 0 ≤ Erdos950.f n := by
  rw [c4_f_eq_sum_natPrime]
  refine Finset.sum_nonneg (fun p hp => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  have hpos : (0 : ℝ) < (n : ℝ) - (p : ℝ) := by
    have hlt : (p : ℝ) < (n : ℝ) := by exact_mod_cast hp.1
    linarith
  exact div_nonneg zero_le_one (le_of_lt hpos)

end ProofHarness.Erdos950ReciprocalPrimeSum
