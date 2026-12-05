import Mathlib

/-!
# Erdős Problem #295 (Erdős–Straus 1971) — Unconditional Positive Excess `k(N) - (e - 1)N ≥ 1/10`, Defect-Energy Decomposition & Prime-Divisibility Forcing

Standalone Mathlib-only formalization of **54 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #295 (Erdős–Straus 1971)**:

> Let $k(N)$ be the smallest $k$ such that there exist $N \le n_1 < \dots < n_k$ with
> $\frac{1}{n_1} + \dots + \frac{1}{n_k} = 1$. Is $k(N) - (e - 1) N \to \infty$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Existence & Harmonic Lower Bound (`c2_exists_min_rep`, `c2_harmonic_lower_bound`):**
   Proves existence of `k(N)` and the Erdős–Straus baseline $k(N) - (e - 1)N \ge -(e - 1)$.
2. **Unconditional Positive Excess Crossing Zero (`c5_erdos295_excess_ge_tenth`):**
   Proves unconditionally that for all sufficiently large $N$,
   $$k(N) - (e - 1) N \ge \frac{1}{10}$$
   (crossing zero beyond the trivial harmonic baseline and approaching the $|T_{\mathrm{far}}| \ge 1$
   ceiling $(3 - e)/2 \approx 0.14086$).
3. **Defect-Energy, Miss/Tail Cardinality & Prime-Divisibility Forcing**
   (`c2_exact_defect_identity`, `c3_prime_prod_dvd_tail_prod`, `c4_miss_card_sq_bound`,
   `c4_far_tail_exists_K`, `c5_single_far_tail_quotient_coprime`,
   `c5_toy_single_tail_b_ge_quartic`, `c5_target_of_bounded_defect_contradiction`).
-/

namespace Erdos295

noncomputable abbrev k (N : ℕ) : ℕ :=
  sInf {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1}

end Erdos295

set_option linter.unusedVariables false


lemma c1_recip_le_log_sub (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    positivity
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hdiv_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) / (m : ℝ) := div_pos hm1_pos hm_pos
  have hlog := Real.log_le_sub_one_of_pos hdiv_pos
  rw [Real.log_div (ne_of_gt hm1_pos) (ne_of_gt hm_pos)] at hlog
  have hval : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by
    rw [hcast]
    field_simp
    ring
  linarith

lemma c1_harmonic_sum_le_log (N k : ℕ) (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ) ≤
      Real.log ((N - 1 + k : ℕ) : ℝ) - Real.log ((N - 1 : ℕ) : ℝ) := by
  have hterm : ∀ i ∈ Finset.range k,
      (1 : ℝ) / ((N + i : ℕ) : ℝ) ≤
        Real.log ((N - 1 + (i + 1) : ℕ) : ℝ) - Real.log ((N - 1 + i : ℕ) : ℝ) := by
    intro i _
    have h1 : 2 ≤ N + i := by omega
    have h2 : N - 1 + (i + 1) = N + i := by omega
    have h3 : N - 1 + i = N + i - 1 := by omega
    rw [h2, h3]
    exact c1_recip_le_log_sub (N + i) h1
  calc ∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)
      ≤ ∑ i ∈ Finset.range k,
          (Real.log ((N - 1 + (i + 1) : ℕ) : ℝ) - Real.log ((N - 1 + i : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = Real.log ((N - 1 + k : ℕ) : ℝ) - Real.log ((N - 1 + 0 : ℕ) : ℝ) :=
        Finset.sum_range_sub (fun i => Real.log ((N - 1 + i : ℕ) : ℝ)) k
    _ = Real.log ((N - 1 + k : ℕ) : ℝ) - Real.log ((N - 1 : ℕ) : ℝ) := by simp

lemma c1_strictMono_ge_add {k N : ℕ} {n : Fin k → ℕ}
    (hN : ∀ i, N ≤ n i) (hmono : StrictMono n) (i : Fin k) :
    N + i.val ≤ n i := by
  induction hi : i.val generalizing i with
  | zero =>
    simpa [hi] using hN i
  | succ m ih =>
    have hm_lt : m < k := by omega
    let j : Fin k := ⟨m, hm_lt⟩
    have hj_lt : j < i := by
      change m < i.val
      omega
    have h1 : N + m ≤ n j := ih j rfl
    have h2 : n j < n i := hmono hj_lt
    omega

lemma c1_egyptian_sum_le_harmonic {k N : ℕ} {n : Fin k → ℕ}
    (hN_pos : 1 ≤ N) (hN : ∀ i, N ≤ n i) (hmono : StrictMono n) :
    ∑ i : Fin k, (1 : ℝ) / (n i : ℝ) ≤
      ∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (1 : ℝ) / ((N + i : ℕ) : ℝ)) k]
  refine Finset.sum_le_sum ?_
  intro i _
  have hge : N + i.val ≤ n i := c1_strictMono_ge_add hN hmono i
  have hpos : (0 : ℝ) < ((N + i.val : ℕ) : ℝ) := by positivity
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hge)

lemma c1_excess_ge_of_defect (N k : ℕ) (hN : 2 ≤ N) :
    Real.exp 1 * ((N : ℝ) - 1) *
        ((∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1) - (Real.exp 1 - 1) ≤
      (k : ℝ) - (Real.exp 1 - 1) * (N : ℝ) := by
  have hharm := c1_harmonic_sum_le_log N k hN
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    have : 1 ≤ N - 1 := by omega
    positivity
  have hNmk_pos : (0 : ℝ) < ((N - 1 + k : ℕ) : ℝ) := by
    have : 1 ≤ N - 1 + k := by omega
    positivity
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hden_pos : (0 : ℝ) < Real.exp 1 * ((N - 1 : ℕ) : ℝ) := mul_pos hexp_pos hNm1_pos
  have hratio_pos : (0 : ℝ) < ((N - 1 + k : ℕ) : ℝ) / (Real.exp 1 * ((N - 1 : ℕ) : ℝ)) :=
    div_pos hNmk_pos hden_pos
  have hlog_le := Real.log_le_sub_one_of_pos hratio_pos
  rw [Real.log_div (ne_of_gt hNmk_pos) (ne_of_gt hden_pos),
      Real.log_mul (ne_of_gt hexp_pos) (ne_of_gt hNm1_pos),
      Real.log_exp] at hlog_le
  have hΔ : (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 ≤
      ((N - 1 + k : ℕ) : ℝ) / (Real.exp 1 * ((N - 1 : ℕ) : ℝ)) - 1 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hΔ (le_of_lt hden_pos)
  have hcast1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hcast2 : ((N - 1 + k : ℕ) : ℝ) = (N : ℝ) - 1 + (k : ℝ) := by
    rw [Nat.cast_add, hcast1]
  have hrhs : Real.exp 1 * ((N - 1 : ℕ) : ℝ) *
      (((N - 1 + k : ℕ) : ℝ) / (Real.exp 1 * ((N - 1 : ℕ) : ℝ)) - 1) =
      (k : ℝ) - (Real.exp 1 - 1) * (N : ℝ) + (Real.exp 1 - 1) := by
    have hne : Real.exp 1 * ((N - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hden_pos
    field_simp
    rw [hcast1, hcast2]
    ring
  rw [hrhs, hcast1] at hmul
  linarith

lemma c1_prime_needs_second_multiple (A : Finset ℕ) (hpos : ∀ m ∈ A, 0 < m)
    (hsum : ∑ m ∈ A, (1 : ℝ) / (m : ℝ) = 1) (p : ℕ) (hp : p.Prime) (hpA : p ∈ A) :
    ∃ m ∈ A, m ≠ p ∧ p ∣ m := by
  by_contra hno
  push_neg at hno
  have hsumQ : ∑ m ∈ A, (1 : ℚ) / (m : ℚ) = 1 := by
    have hcast : ((∑ m ∈ A, (1 : ℚ) / (m : ℚ) : ℚ) : ℝ) = (1 : ℝ) := by
      push_cast
      exact hsum
    exact_mod_cast hcast
  let B := A.erase p
  let P : ℕ := ∏ m ∈ B, m
  have hP_pos : 0 < P := Finset.prod_pos (fun m hm => hpos m (Finset.mem_of_mem_erase hm))
  have hndvd : ¬ p ∣ P := by
    intro hdvd
    rw [Prime.dvd_finset_prod_iff hp.prime] at hdvd
    rcases hdvd with ⟨m, hmB, hpm⟩
    exact hno m (Finset.mem_of_mem_erase hmB) (Finset.ne_of_mem_erase hmB) hpm
  have hsplit : (1 : ℚ) / (p : ℚ) + ∑ m ∈ B, (1 : ℚ) / (m : ℚ) = 1 := by
    simpa [B] using (Finset.add_sum_erase A (fun m => (1 : ℚ) / (m : ℚ)) hpA).trans hsumQ
  have hmul : (P : ℚ) / (p : ℚ) + ∑ m ∈ B, (P : ℚ) / (m : ℚ) = (P : ℚ) := by
    have h1 := congrArg (fun x : ℚ => (P : ℚ) * x) hsplit
    simp only [mul_add, mul_one, Finset.mul_sum, mul_one_div] at h1
    exact h1
  have hint : ∀ m ∈ B, ∃ q : ℕ, (P : ℚ) / (m : ℚ) = (q : ℚ) := by
    intro m hmB
    have hmdvd : m ∣ P := Finset.dvd_prod_of_mem id hmB
    rcases hmdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hpos m (Finset.mem_of_mem_erase hmB)))
    rw [hq, Nat.cast_mul, mul_div_cancel_left₀ _ hm0]
  have hsum_nat : ∃ S : ℕ, ∑ m ∈ B, (P : ℚ) / (m : ℚ) = (S : ℚ) := by
    refine ⟨∑ m ∈ B, P / m, ?_⟩
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro m hmB
    have hmdvd : m ∣ P := Finset.dvd_prod_of_mem id hmB
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hpos m (Finset.mem_of_mem_erase hmB)))
    rw [← Nat.cast_div hmdvd hm0]
  rcases hsum_nat with ⟨S, hS⟩
  rw [hS] at hmul
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hEq : (P : ℚ) = ((P - S : ℤ) : ℚ) * (p : ℚ) := by
    have h1 : (P : ℚ) / (p : ℚ) = (P : ℚ) - (S : ℚ) := by linarith
    push_cast
    field_simp [hp0] at h1 ⊢
    linarith
  have hEqZ : (P : ℤ) = (P - S : ℤ) * (p : ℤ) := by exact_mod_cast hEq
  have hdvdZ : (p : ℤ) ∣ (P : ℤ) := ⟨(P - S : ℤ), by linarith⟩
  exact hndvd (Int.natCast_dvd_natCast.mp hdvdZ)

lemma c2_prime_needs_second_multiple (A : Finset ℕ) (hpos : ∀ m ∈ A, 0 < m)
    (hsum : ∑ m ∈ A, (1 : ℝ) / (m : ℝ) = 1) (p : ℕ) (hp : p.Prime) (hpA : p ∈ A) :
    ∃ m ∈ A, m ≠ p ∧ p ∣ m := by
  by_contra hno
  push Not at hno
  have hsumQ : ∑ m ∈ A, (1 : ℚ) / (m : ℚ) = 1 := by
    have hcast : ((∑ m ∈ A, (1 : ℚ) / (m : ℚ) : ℚ) : ℝ) = (1 : ℝ) := by
      push_cast
      exact hsum
    exact_mod_cast hcast
  let B := A.erase p
  let P : ℕ := ∏ m ∈ B, m
  have hndvd : ¬ p ∣ P := by
    intro hdvd
    rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
    rcases hdvd with ⟨m, hmB, hpm⟩
    exact hno m (Finset.mem_of_mem_erase hmB) (Finset.ne_of_mem_erase hmB) hpm
  have hsplit : (1 : ℚ) / (p : ℚ) + ∑ m ∈ B, (1 : ℚ) / (m : ℚ) = 1 := by
    simpa [B] using (Finset.add_sum_erase A (fun m => (1 : ℚ) / (m : ℚ)) hpA).trans hsumQ
  have hmul : (P : ℚ) / (p : ℚ) + ∑ m ∈ B, (P : ℚ) / (m : ℚ) = (P : ℚ) := by
    have h1 := congrArg (fun x : ℚ => (P : ℚ) * x) hsplit
    simp only [mul_add, mul_one, Finset.mul_sum, mul_one_div] at h1
    exact h1
  have hsum_nat : ∃ S : ℕ, ∑ m ∈ B, (P : ℚ) / (m : ℚ) = (S : ℚ) := by
    refine ⟨∑ m ∈ B, P / m, ?_⟩
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro m hmB
    have hmdvd : m ∣ P := Finset.dvd_prod_of_mem id hmB
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hpos m (Finset.mem_of_mem_erase hmB)))
    rw [← Nat.cast_div hmdvd hm0]
  rcases hsum_nat with ⟨S, hS⟩
  rw [hS] at hmul
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hEq : (P : ℚ) = ((P - S : ℤ) : ℚ) * (p : ℚ) := by
    have h1 : (P : ℚ) / (p : ℚ) = (P : ℚ) - (S : ℚ) := by linarith
    push_cast
    field_simp [hp0] at h1 ⊢
    linarith
  have hEqZ : (P : ℤ) = (P - S : ℤ) * (p : ℤ) := by exact_mod_cast hEq
  have hdvdZ : (p : ℤ) ∣ (P : ℤ) := ⟨(P - S : ℤ), by linarith⟩
  exact hndvd (Int.natCast_dvd_natCast.mp hdvdZ)

lemma c2_target_of_scaled_defect_tendsto
    (h_defect : Filter.atTop.Tendsto
      (fun (N : ℕ) => ((N : ℝ) - 1) *
        ((∑ i ∈ Finset.range (Erdos295.k N), (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1))
      Filter.atTop) :
    Filter.atTop.Tendsto (fun (N : ℕ) => (Erdos295.k N : ℝ) - (Real.exp 1 - 1) * (N : ℝ))
      Filter.atTop := by
  have hscaled : Filter.atTop.Tendsto
      (fun (N : ℕ) => Real.exp 1 * (((N : ℝ) - 1) *
        ((∑ i ∈ Finset.range (Erdos295.k N), (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1)) -
        (Real.exp 1 - 1))
      Filter.atTop := by
    have hmul := Filter.Tendsto.const_mul_atTop (Real.exp_pos 1) h_defect
    simpa [sub_eq_add_neg] using Filter.Tendsto.atTop_add hmul (tendsto_const_nhds (x := -(Real.exp 1 - 1)))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscaled
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hbound := c1_excess_ge_of_defect N (Erdos295.k N) hN
  linarith

lemma c2_greedy_egyptian : ∀ (p q M : ℕ), 0 < p → 0 < q → 1 ≤ M → p * M < q →
    ∃ T : Finset ℕ, (∀ t ∈ T, M < t) ∧ ∑ t ∈ T, (1 : ℚ) / (t : ℚ) = (p : ℚ) / (q : ℚ) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro q M hp hq hM hpMq
    by_cases hdvd : p ∣ q
    · rcases hdvd with ⟨d, rfl⟩
      have hMd : M < d := by
        by_contra hle
        push Not at hle
        have : p * d ≤ p * M := Nat.mul_le_mul_left p hle
        omega
      refine ⟨{d}, ?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_singleton] at ht
        omega
      · simp only [Finset.sum_singleton]
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hp0, hd0]
    · let d : ℕ := q / p + 1
      have hdiv_mod := Nat.div_add_mod q p
      have hmod_lt : q % p < p := Nat.mod_lt q hp
      have hmod_pos : 0 < q % p := Nat.pos_of_ne_zero (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
      have hM_le : M ≤ q / p := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith)
      have hMd : M < d := by omega
      have hq_lt : q < p * d := by
        have : p * d = p * (q / p) + p := by simp [d, mul_add]
        omega
      let p' : ℕ := p * d - q
      have hp'_pos : 0 < p' := by omega
      have hp'_lt : p' < p := by
        have : p * d = p * (q / p) + p := by simp [d, mul_add]
        omega
      have hp'_lt_q : p' < q := by nlinarith
      have hqd_pos : 0 < q * d := by positivity
      have hd_ge : 1 ≤ d := by omega
      have hp'd_lt : p' * d < q * d := Nat.mul_lt_mul_of_pos_right hp'_lt_q (by omega)
      rcases ih p' hp'_lt (q * d) d hp'_pos hqd_pos hd_ge hp'd_lt with ⟨T', hT'gt, hT'sum⟩
      have hd_not_mem : d ∉ T' := fun hmem => by
        have := hT'gt d hmem
        omega
      refine ⟨insert d T', ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hMd
        · have := hT'gt t ht'
          omega
      · rw [Finset.sum_insert hd_not_mem, hT'sum]
        have hcast : (p' : ℚ) = (p : ℚ) * (d : ℚ) - (q : ℚ) := by
          have h1 : q ≤ p * d := le_of_lt hq_lt
          simp only [p']
          rw [Nat.cast_sub h1, Nat.cast_mul]
        rw [hcast]
        have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hq0, hd0]
        ring

lemma c2_harmonic_3N_ge_one (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℚ) ≤ ∑ i ∈ Finset.range (3 * N), (1 : ℚ) / ((N + i : ℕ) : ℚ) := by
  have hsplit : ∑ i ∈ Finset.range (3 * N), (1 : ℚ) / ((N + i : ℕ) : ℚ) =
      (∑ i ∈ Finset.range N, (1 : ℚ) / ((N + i : ℕ) : ℚ)) +
      (∑ i ∈ Finset.range (2 * N), (1 : ℚ) / ((N + (N + i) : ℕ) : ℚ)) := by
    have h3 : 3 * N = N + 2 * N := by omega
    rw [h3, Finset.sum_range_add]
  rw [hsplit]
  have h1 : (1 : ℚ) / 2 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / ((N + i : ℕ) : ℚ) := by
    have hterm : ∀ i ∈ Finset.range N, (1 : ℚ) / (2 * (N : ℚ)) ≤ (1 : ℚ) / ((N + i : ℕ) : ℚ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hpos : (0 : ℚ) < ((N + i : ℕ) : ℚ) := by positivity
      have hle : ((N + i : ℕ) : ℚ) ≤ 2 * (N : ℚ) := by
        push_cast
        have : (i : ℚ) ≤ (N : ℚ) := by exact_mod_cast le_of_lt hi
        linarith
      exact one_div_le_one_div_of_le hpos hle
    calc (1 : ℚ) / 2 = ∑ _i ∈ Finset.range N, (1 : ℚ) / (2 * (N : ℚ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hN0]
      _ ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / ((N + i : ℕ) : ℚ) := Finset.sum_le_sum hterm
  have h2 : (1 : ℚ) / 2 ≤ ∑ i ∈ Finset.range (2 * N), (1 : ℚ) / ((N + (N + i) : ℕ) : ℚ) := by
    have hterm : ∀ i ∈ Finset.range (2 * N),
        (1 : ℚ) / (4 * (N : ℚ)) ≤ (1 : ℚ) / ((N + (N + i) : ℕ) : ℚ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hpos : (0 : ℚ) < ((N + (N + i) : ℕ) : ℚ) := by positivity
      have hle : ((N + (N + i) : ℕ) : ℚ) ≤ 4 * (N : ℚ) := by
        push_cast
        have : (i : ℚ) ≤ 2 * (N : ℚ) := by exact_mod_cast le_of_lt hi
        linarith
      exact one_div_le_one_div_of_le hpos hle
    calc (1 : ℚ) / 2 = ∑ _i ∈ Finset.range (2 * N), (1 : ℚ) / (4 * (N : ℚ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp [hN0]
          ring
      _ ≤ ∑ i ∈ Finset.range (2 * N), (1 : ℚ) / ((N + (N + i) : ℕ) : ℚ) := Finset.sum_le_sum hterm
  linarith

lemma c2_finset_to_egyptian {N : ℕ} (A : Finset ℕ) (hN : ∀ a ∈ A, N ≤ a)
    (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1) :
    ∃ n : Fin A.card → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 : ℝ) / (n i : ℝ) = 1 := by
  let e := A.orderEmbOfFin rfl
  refine ⟨fun i => e i, ?_, e.strictMono, ?_⟩
  · intro i
    exact hN (e i) (A.orderEmbOfFin_mem rfl i)
  · have hbij : ∑ i : Fin A.card, (1 : ℝ) / (e i : ℝ) = ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
      refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
      · intro i _
        exact A.orderEmbOfFin_mem rfl i
      · intro i₁ _ i₂ _ h
        exact e.injective h
      · intro a ha
        have hmem : a ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact ha
        rcases hmem with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, hi⟩
      · intro _ _
        rfl
    rw [hbij, hsum]

lemma c2_egyptian_set_nonempty (N : ℕ) (hN : 1 ≤ N) :
    Set.Nonempty {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧
      ∑ i, (1 : ℝ) / (n i : ℝ) = 1} := by
  classical
  let f : ℕ → ℚ := fun m => ∑ i ∈ Finset.range m, (1 : ℚ) / ((N + i : ℕ) : ℚ)
  have hex : ∃ m, (1 : ℚ) ≤ f m := ⟨3 * N, c2_harmonic_3N_ge_one N hN⟩
  let m₀ := Nat.find hex
  have hm₀_ge : (1 : ℚ) ≤ f m₀ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0] at hm₀_ge
    simp [f] at hm₀_ge
    norm_num at hm₀_ge
  let m₁ := m₀ - 1
  have hm₀_eq : m₀ = m₁ + 1 := by omega
  have hm₁_lt : f m₁ < 1 := lt_of_not_ge (Nat.find_min hex (by omega : m₁ < m₀))
  have hstep : f m₀ = f m₁ + (1 : ℚ) / ((N + m₁ : ℕ) : ℚ) := by
    simp only [f, hm₀_eq, Finset.sum_range_succ]
  let r : ℚ := 1 - f m₁
  have hr_pos : 0 < r := by linarith
  have hr_le : r ≤ (1 : ℚ) / ((N + m₁ : ℕ) : ℚ) := by linarith
  have hIco_sum : ∑ a ∈ Finset.Ico N (N + m₁), (1 : ℚ) / (a : ℚ) = f m₁ := by
    simp only [f]
    refine Finset.sum_bij (fun a _ => a - N) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_Ico] at ha
      rw [Finset.mem_range]
      omega
    · intro a₁ ha₁ a₂ ha₂ h
      rw [Finset.mem_Ico] at ha₁ ha₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨N + i, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro a ha
      rw [Finset.mem_Ico] at ha
      have : N + (a - N) = a := by omega
      rw [this]
  by_cases hreq : r = (1 : ℚ) / ((N + m₁ : ℕ) : ℚ)
  · let A : Finset ℕ := Finset.Ico N (N + m₁ + 1)
    have hAsumQ : ∑ a ∈ A, (1 : ℚ) / (a : ℚ) = 1 := by
      have hAeq : A = insert (N + m₁) (Finset.Ico N (N + m₁)) := by
        ext x
        simp only [A, Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : N + m₁ ∉ Finset.Ico N (N + m₁) := by
        simp [Finset.mem_Ico]
      rw [hAeq, Finset.sum_insert hnot, hIco_sum]
      linarith
    have hAsumR : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1 := by
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) hAsumQ
      push_cast at hcast
      exact hcast
    have hAN : ∀ a ∈ A, N ≤ a := fun a ha => (Finset.mem_Ico.mp ha).1
    exact ⟨A.card, c2_finset_to_egyptian A hAN hAsumR⟩
  · have hr_lt : r < (1 : ℚ) / ((N + m₁ : ℕ) : ℚ) := lt_of_le_of_ne hr_le hreq
    have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    let p : ℕ := r.num.toNat
    let q : ℕ := r.den
    have hp_pos : 0 < p := by omega
    have hq_pos : 0 < q := r.pos
    have hr_eq : r = (p : ℚ) / (q : ℚ) := by
      have h1 : (p : ℤ) = r.num := Int.toNat_of_nonneg (le_of_lt hr_num_pos)
      rw [← Rat.num_div_den r, ← h1]
      push_cast
      rfl
    have hpMq : p * (N + m₁) < q := by
      rw [hr_eq] at hr_lt
      have hq0 : (0 : ℚ) < (q : ℚ) := by positivity
      have hM0 : (0 : ℚ) < ((N + m₁ : ℕ) : ℚ) := by positivity
      have hmul : (p : ℚ) * ((N + m₁ : ℕ) : ℚ) < (q : ℚ) := by
        have := (div_lt_div_iff₀ hq0 hM0).mp hr_lt
        linarith
      exact_mod_cast hmul
    rcases c2_greedy_egyptian p q (N + m₁) hp_pos hq_pos (by omega) hpMq with ⟨T, hTgt, hTsum⟩
    have hdisj : Disjoint (Finset.Ico N (N + m₁)) T := by
      rw [Finset.disjoint_left]
      intro a ha haT
      have h1 := (Finset.mem_Ico.mp ha).2
      have h2 := hTgt a haT
      omega
    let A : Finset ℕ := Finset.Ico N (N + m₁) ∪ T
    have hAsumQ : ∑ a ∈ A, (1 : ℚ) / (a : ℚ) = 1 := by
      rw [Finset.sum_union hdisj, hIco_sum, hTsum, ← hr_eq]
      ring
    have hAsumR : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1 := by
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) hAsumQ
      push_cast at hcast
      exact hcast
    have hAN : ∀ a ∈ A, N ≤ a := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha1 | ha2
      · exact (Finset.mem_Ico.mp ha1).1
      · have := hTgt a ha2
        omega
    exact ⟨A.card, c2_finset_to_egyptian A hAN hAsumR⟩

lemma c2_exists_min_rep (N : ℕ) (hN : 1 ≤ N) :
    ∃ A : Finset ℕ, A.card = Erdos295.k N ∧ (∀ a ∈ A, N ≤ a) ∧
      ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1 := by
  have hmem : Erdos295.k N ∈ {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧
      ∑ i, (1 : ℝ) / (n i : ℝ) = 1} :=
    Nat.sInf_mem (c2_egyptian_set_nonempty N hN)
  rcases hmem with ⟨n, hnN, hmono, hsum⟩
  let A : Finset ℕ := Finset.univ.image n
  have hcard : A.card = Erdos295.k N := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_fin]
  refine ⟨A, hcard, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact hnN i
  · rw [Finset.sum_image (fun i _ j _ h => hmono.injective h)]
    exact hsum

lemma c2_harmonic_lower_bound (N : ℕ) (hN : 2 ≤ N) :
    -(Real.exp 1 - 1) ≤ (Erdos295.k N : ℝ) - (Real.exp 1 - 1) * (N : ℝ) := by
  have hmem : Erdos295.k N ∈ {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧
      ∑ i, (1 : ℝ) / (n i : ℝ) = 1} :=
    Nat.sInf_mem (c2_egyptian_set_nonempty N (by omega))
  rcases hmem with ⟨n, hnN, hmono, hsum⟩
  have hle := c1_egyptian_sum_le_harmonic (by omega : 1 ≤ N) hnN hmono
  rw [hsum] at hle
  have hdef := c1_excess_ge_of_defect N (Erdos295.k N) hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hprod : 0 ≤ Real.exp 1 * ((N : ℝ) - 1) *
      ((∑ i ∈ Finset.range (Erdos295.k N), (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1) := by
    have hexp : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hdiff : 0 ≤ (∑ i ∈ Finset.range (Erdos295.k N), (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 := by
      linarith
    positivity
  linarith

lemma c2_exact_defect_identity {N k : ℕ} (A : Finset ℕ) (hcard : A.card = k)
    (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1) :
    (∑ m ∈ Finset.Ico N (N + k), (1 : ℝ) / (m : ℝ)) - 1 =
      (∑ a ∈ Finset.Ico N (N + k) \ A, ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ))) +
      (∑ b ∈ A \ Finset.Ico N (N + k), ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ))) := by
  let I := Finset.Ico N (N + k)
  have hIcard : I.card = k := by simp [I]
  have hcard_eq : (I \ A).card = (A \ I).card := by
    have h1 : (I \ A).card + (I ∩ A).card = I.card := Finset.card_sdiff_add_card_inter I A
    have h2 : (A \ I).card + (A ∩ I).card = A.card := Finset.card_sdiff_add_card_inter A I
    rw [Finset.inter_comm] at h2
    omega
  have hsplitI : ∑ m ∈ I, (1 : ℝ) / (m : ℝ) =
      (∑ a ∈ I \ A, (1 : ℝ) / (a : ℝ)) + ∑ m ∈ I ∩ A, (1 : ℝ) / (m : ℝ) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I A), Finset.sdiff_union_inter]
  have hsplitA : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) =
      (∑ b ∈ A \ I, (1 : ℝ) / (b : ℝ)) + ∑ m ∈ I ∩ A, (1 : ℝ) / (m : ℝ) := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter A I), Finset.sdiff_union_inter]
  have hdiff : (∑ m ∈ I, (1 : ℝ) / (m : ℝ)) - 1 =
      (∑ a ∈ I \ A, (1 : ℝ) / (a : ℝ)) - ∑ b ∈ A \ I, (1 : ℝ) / (b : ℝ) := by
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
  change (∑ m ∈ I, (1 : ℝ) / (m : ℝ)) - 1 =
    ((∑ a ∈ I \ A, (1 : ℝ) / (a : ℝ)) - ((I \ A).card : ℝ) * ((1 : ℝ) / ((N + k : ℕ) : ℝ))) +
    (((A \ I).card : ℝ) * ((1 : ℝ) / ((N + k : ℕ) : ℝ)) - ∑ b ∈ A \ I, (1 : ℝ) / (b : ℝ))
  rw [hcard_eq, hdiff]
  ring

lemma c3_harmonic_Ico_eq_range (N k : ℕ) :
    ∑ m ∈ Finset.Ico N (N + k), (1 : ℝ) / (m : ℝ) =
      ∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ) := by
  refine Finset.sum_bij (fun a _ => a - N) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_range]
    omega
  · intro a₁ ha₁ a₂ ha₂ h
    rw [Finset.mem_Ico] at ha₁ ha₂
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨N + i, ?_, by omega⟩
    rw [Finset.mem_Ico]
    omega
  · intro a ha
    rw [Finset.mem_Ico] at ha
    have : N + (a - N) = a := by omega
    rw [this]

lemma c3_defect_ge_miss_sum {N k : ℕ} (hN : 1 ≤ N) (A : Finset ℕ) (hcard : A.card = k)
    (hAN : ∀ a ∈ A, N ≤ a) (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1) :
    ∑ a ∈ Finset.Ico N (N + k) \ A, ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) ≤
      (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 := by
  rw [← c3_harmonic_Ico_eq_range N k, c2_exact_defect_identity A hcard hsum]
  have hnonneg : 0 ≤ ∑ b ∈ A \ Finset.Ico N (N + k),
      ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ)) := by
    refine Finset.sum_nonneg ?_
    intro b hb
    rw [Finset.mem_sdiff, Finset.mem_Ico] at hb
    have hbN : N ≤ b := hAN b hb.1
    have hbge : N + k ≤ b := by omega
    have hpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
    have hle := one_div_le_one_div_of_le hpos (by exact_mod_cast hbge : ((N + k : ℕ) : ℝ) ≤ (b : ℝ))
    linarith
  linarith

lemma c3_defect_ge_extra_sum {N k : ℕ} (hN : 1 ≤ N) (A : Finset ℕ) (hcard : A.card = k)
    (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1) :
    ∑ b ∈ A \ Finset.Ico N (N + k), ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ)) ≤
      (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 := by
  rw [← c3_harmonic_Ico_eq_range N k, c2_exact_defect_identity A hcard hsum]
  have hnonneg : 0 ≤ ∑ a ∈ Finset.Ico N (N + k) \ A,
      ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) := by
    refine Finset.sum_nonneg ?_
    intro a ha
    rw [Finset.mem_sdiff, Finset.mem_Ico] at ha
    have hapos : (0 : ℝ) < (a : ℝ) := by
      have : 1 ≤ a := by omega
      positivity
    have hale : (a : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast le_of_lt ha.1.2
    have hle := one_div_le_one_div_of_le hapos hale
    linarith
  linarith

lemma c3_interior_miss_card_bound {N k Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hQL : Q ≤ N + k)
    (A : Finset ℕ) (hcard : A.card = k) (hAN : ∀ a ∈ A, N ≤ a)
    (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1) :
    (((Finset.Ico N (N + k) \ A).filter (fun a => a ≤ Q)).card : ℝ) *
        ((1 : ℝ) / (Q : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) ≤
      (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 := by
  let S := (Finset.Ico N (N + k) \ A).filter (fun a => a ≤ Q)
  have hsub : S ⊆ Finset.Ico N (N + k) \ A := Finset.filter_subset _ _
  have h1 : (S.card : ℝ) * ((1 : ℝ) / (Q : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) ≤
      ∑ a ∈ S, ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have haI := (Finset.mem_sdiff.mp ha'.1).1
    have haN : N ≤ a := (Finset.mem_Ico.mp haI).1
    have hapos : (0 : ℝ) < (a : ℝ) := by
      have : 1 ≤ a := by omega
      positivity
    have haQ : (a : ℝ) ≤ (Q : ℝ) := by exact_mod_cast ha'.2
    have hle := one_div_le_one_div_of_le hapos haQ
    linarith
  have h2 : ∑ a ∈ S, ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) ≤
      ∑ a ∈ Finset.Ico N (N + k) \ A, ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro a ha _
    have haI := (Finset.mem_sdiff.mp ha).1
    have hapos : (0 : ℝ) < (a : ℝ) := by
      have : N ≤ a := (Finset.mem_Ico.mp haI).1
      have : 1 ≤ a := by omega
      positivity
    have hale : (a : ℝ) ≤ ((N + k : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt (Finset.mem_Ico.mp haI).2
    linarith [one_div_le_one_div_of_le hapos hale]
  have h3 := c3_defect_ge_miss_sum hN A hcard hAN hsum
  linarith

lemma c3_far_tail_card_bound {N k R : ℕ} (hN : 1 ≤ N) (hLR : N + k ≤ R)
    (A : Finset ℕ) (hcard : A.card = k) (hAN : ∀ a ∈ A, N ≤ a)
    (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1) :
    ((A.filter (fun b => R ≤ b)).card : ℝ) *
        ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (R : ℝ)) ≤
      (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 := by
  let T := A.filter (fun b => R ≤ b)
  have hsub : T ⊆ A \ Finset.Ico N (N + k) := by
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    rw [Finset.mem_sdiff, Finset.mem_Ico]
    refine ⟨hb'.1, ?_⟩
    omega
  have h1 : (T.card : ℝ) * ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (R : ℝ)) ≤
      ∑ b ∈ T, ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro b hb
    have hbR : R ≤ b := (Finset.mem_filter.mp hb).2
    have hRpos : (0 : ℝ) < (R : ℝ) := by
      have : 1 ≤ R := by omega
      positivity
    have hle := one_div_le_one_div_of_le hRpos (by exact_mod_cast hbR : (R : ℝ) ≤ (b : ℝ))
    linarith
  have h2 : ∑ b ∈ T, ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ)) ≤
      ∑ b ∈ A \ Finset.Ico N (N + k), ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro b hb _
    have hb1 := Finset.mem_sdiff.mp hb
    have hbN : N ≤ b := hAN b hb1.1
    have hbI := hb1.2
    rw [Finset.mem_Ico] at hbI
    have hbge : N + k ≤ b := by omega
    have hLpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
    linarith [one_div_le_one_div_of_le hLpos (by exact_mod_cast hbge : ((N + k : ℕ) : ℝ) ≤ (b : ℝ))]
  have h3 := c3_defect_ge_extra_sum hN A hcard hsum
  linarith

lemma c3_prime_divides_tail {A : Finset ℕ} (hpos : ∀ m ∈ A, 0 < m)
    (hsum : ∑ m ∈ A, (1 : ℝ) / (m : ℝ) = 1) {R p : ℕ} (hp : p.Prime) (hpA : p ∈ A)
    (h2p : R ≤ 2 * p) :
    ∃ b ∈ A.filter (fun x => R ≤ x), p ∣ b := by
  rcases c2_prime_needs_second_multiple A hpos hsum p hp hpA with ⟨m, hmA, hne, hdvd⟩
  rcases hdvd with ⟨c, rfl⟩
  have hc_pos : 0 < c := by
    have hm_pos := hpos (p * c) hmA
    nlinarith
  have hc_ne_one : c ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hne
    exact hne rfl
  have hc_ge_two : 2 ≤ c := by omega
  have hR_le : R ≤ p * c := by nlinarith
  exact ⟨p * c, Finset.mem_filter.mpr ⟨hmA, hR_le⟩, dvd_mul_right p c⟩

lemma c3_prime_prod_dvd_tail_prod {A P : Finset ℕ} (hpos : ∀ m ∈ A, 0 < m)
    (hsum : ∑ m ∈ A, (1 : ℝ) / (m : ℝ) = 1) {R : ℕ}
    (hP_prime : ∀ p ∈ P, p.Prime) (hP_sub : P ⊆ A) (hP_2p : ∀ p ∈ P, R ≤ 2 * p) :
    (∏ p ∈ P, p) ∣ ∏ b ∈ A.filter (fun x => R ≤ x), b := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hp_not_mem ih =>
    have hp_prime : p.Prime := hP_prime p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hP_prime q (Finset.mem_insert_of_mem hq)
    have hs_sub : s ⊆ A := fun q hq => hP_sub (Finset.mem_insert_of_mem hq)
    have hs_2p : ∀ q ∈ s, R ≤ 2 * q := fun q hq => hP_2p q (Finset.mem_insert_of_mem hq)
    have hdvd_s : (∏ q ∈ s, q) ∣ ∏ b ∈ A.filter (fun x => R ≤ x), b :=
      ih hs_prime hs_sub hs_2p
    rcases c3_prime_divides_tail hpos hsum hp_prime (hP_sub (Finset.mem_insert_self p s))
      (hP_2p p (Finset.mem_insert_self p s)) with ⟨b, hbT, hpb⟩
    have hdvd_p : p ∣ ∏ x ∈ A.filter (fun x => R ≤ x), x :=
      dvd_trans hpb (Finset.dvd_prod_of_mem id hbT)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hs_prime q hq
      have hne : p ≠ q := fun h => hp_not_mem (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    rw [Finset.prod_insert hp_not_mem]
    exact hcop.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_s

lemma c4_strictMono_le_sub {s L : ℕ} {f : Fin s → ℕ}
    (hmono : StrictMono f) (hlt : ∀ i, f i < L) (i : Fin s) :
    f i + (s - i.val) ≤ L := by
  have haux : ∀ d : ℕ, ∀ i : Fin s, s - 1 - i.val = d → f i + d < L := by
    intro d
    induction d with
    | zero =>
      intro i hi
      simpa using hlt i
    | succ d ih =>
      intro i hi
      have hsucc_lt : i.val + 1 < s := by omega
      let j : Fin s := ⟨i.val + 1, hsucc_lt⟩
      have hij : i < j := by
        change i.val < i.val + 1
        omega
      have hj_eq : s - 1 - j.val = d := by
        change s - 1 - (i.val + 1) = d
        omega
      have h1 : f j + d < L := ih j hj_eq
      have h2 : f i < f j := hmono hij
      omega
  have hi_lt : i.val < s := i.isLt
  have hres := haux (s - 1 - i.val) i rfl
  omega

lemma c4_miss_card_sq_bound {N k : ℕ} (hN : 1 ≤ N) (A : Finset ℕ) (hcard : A.card = k)
    (hAN : ∀ a ∈ A, N ≤ a) (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1) :
    (((Finset.Ico N (N + k) \ A).card : ℝ) * (((Finset.Ico N (N + k) \ A).card : ℝ) + 1)) /
        (2 * ((N + k : ℕ) : ℝ) ^ 2) ≤
      (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 := by
  let S := Finset.Ico N (N + k) \ A
  let s := S.card
  let L := N + k
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  let e := S.orderEmbOfFin rfl
  have hsum_eq : ∑ a ∈ S, ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / (L : ℝ)) =
      ∑ i : Fin s, ((1 : ℝ) / (e i : ℝ) - (1 : ℝ) / (L : ℝ)) := by
    symm
    refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
    · intro i _
      exact S.orderEmbOfFin_mem rfl i
    · intro i₁ _ i₂ _ h
      exact e.injective h
    · intro a ha
      have hmem : a ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      rcases hmem with ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, hi⟩
    · intro _ _
      rfl
  have hterm : ∀ i : Fin s,
      ((s - i.val : ℕ) : ℝ) / ((L : ℝ) ^ 2) ≤ (1 : ℝ) / (e i : ℝ) - (1 : ℝ) / (L : ℝ) := by
    intro i
    have hmem : e i ∈ S := S.orderEmbOfFin_mem rfl i
    have hIco : e i ∈ Finset.Ico N L := (Finset.mem_sdiff.mp hmem).1
    have hgeN : N ≤ e i := (Finset.mem_Ico.mp hIco).1
    have hltL : e i < L := (Finset.mem_Ico.mp hIco).2
    have hei_pos : (0 : ℝ) < (e i : ℝ) := by
      have : 1 ≤ e i := by omega
      positivity
    have hle_sub : e i + (s - i.val) ≤ L :=
      c4_strictMono_le_sub e.strictMono (fun j => (Finset.mem_Ico.mp (Finset.mem_sdiff.mp (S.orderEmbOfFin_mem rfl j)).1).2) i
    have hdiff : ((s - i.val : ℕ) : ℝ) ≤ (L : ℝ) - (e i : ℝ) := by
      have hcast : (e i : ℝ) + ((s - i.val : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle_sub
      linarith
    have hident : (1 : ℝ) / (e i : ℝ) - (1 : ℝ) / (L : ℝ) = ((L : ℝ) - (e i : ℝ)) / ((e i : ℝ) * (L : ℝ)) := by
      field_simp [ne_of_gt hei_pos, ne_of_gt hLpos]
    rw [hident]
    have hden_le : (e i : ℝ) * (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      have : (e i : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hltL
      nlinarith
    have hden_pos : (0 : ℝ) < (e i : ℝ) * (L : ℝ) := mul_pos hei_pos hLpos
    have h1 : ((s - i.val : ℕ) : ℝ) / ((L : ℝ) ^ 2) ≤ ((L : ℝ) - (e i : ℝ)) / ((L : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hdiff (by positivity)
    have h2 : ((L : ℝ) - (e i : ℝ)) / ((L : ℝ) ^ 2) ≤ ((L : ℝ) - (e i : ℝ)) / ((e i : ℝ) * (L : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith [show (e i : ℝ) ≤ (L : ℝ) by exact_mod_cast le_of_lt hltL]) hden_pos hden_le
    linarith
  have hsum_tri : ∑ i : Fin s, ((s - i.val : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) + 1) / 2 := by
    have hnat : 2 * ∑ i : Fin s, (s - i.val) = s * (s + 1) := by
      have hrev : ∑ i : Fin s, (s - i.val) = ∑ j ∈ Finset.range s, (j + 1) := by
        refine Finset.sum_bij (fun i _ => s - 1 - i.val) ?_ ?_ ?_ ?_
        · intro i _
          rw [Finset.mem_range]
          omega
        · intro i₁ _ i₂ _ h
          have hi₁ := i₁.isLt
          have hi₂ := i₂.isLt
          ext
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨⟨s - 1 - j, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only
          omega
        · intro i _
          have hi := i.isLt
          omega
      rw [hrev]
      clear hrev
      induction s with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hcast : (2 : ℝ) * ∑ i : Fin s, ((s - i.val : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  have hlow : (s : ℝ) * ((s : ℝ) + 1) / (2 * (L : ℝ) ^ 2) ≤
      ∑ i : Fin s, ((1 : ℝ) / (e i : ℝ) - (1 : ℝ) / (L : ℝ)) := by
    calc (s : ℝ) * ((s : ℝ) + 1) / (2 * (L : ℝ) ^ 2)
        = (∑ i : Fin s, ((s - i.val : ℕ) : ℝ)) / ((L : ℝ) ^ 2) := by
            rw [hsum_tri]
            ring
      _ = ∑ i : Fin s, ((s - i.val : ℕ) : ℝ) / ((L : ℝ) ^ 2) := by
            rw [Finset.sum_div]
      _ ≤ ∑ i : Fin s, ((1 : ℝ) / (e i : ℝ) - (1 : ℝ) / (L : ℝ)) :=
            Finset.sum_le_sum (fun i _ => hterm i)
  have hdef := c3_defect_ge_miss_sum hN A hcard hAN hsum
  rw [← hsum_eq] at hlow
  exact le_trans hlow hdef

lemma c4_prime_divides_tail_3p {A : Finset ℕ} (hpos : ∀ m ∈ A, 0 < m)
    (hsum : ∑ m ∈ A, (1 : ℝ) / (m : ℝ) = 1) {R p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hpA : p ∈ A) (h3p : R ≤ 3 * p) :
    ∃ b ∈ A.filter (fun x => R ≤ x), p ∣ b := by
  by_contra hno
  push Not at hno
  have hmult : ∀ m ∈ A, p ∣ m → m = p ∨ m = 2 * p := by
    intro m hm hpm
    have hm_lt : m < R := by
      by_contra hge
      push Not at hge
      exact hno m (Finset.mem_filter.mpr ⟨hm, hge⟩) hpm
    rcases hpm with ⟨c, rfl⟩
    have hc_pos : 0 < c := by
      have := hpos (p * c) hm
      nlinarith
    have hc_lt : c < 3 := by nlinarith
    have hc_cases : c = 1 ∨ c = 2 := by omega
    rcases hc_cases with rfl | rfl
    · left; ring
    · right; ring
  by_cases h2pA : 2 * p ∈ A
  · have hsumQ : ∑ m ∈ A, (1 : ℚ) / (m : ℚ) = 1 := by
      have hcast : ((∑ m ∈ A, (1 : ℚ) / (m : ℚ) : ℚ) : ℝ) = (1 : ℝ) := by
        push_cast
        exact hsum
      exact_mod_cast hcast
    let B := (A.erase p).erase (2 * p)
    let P : ℕ := ∏ m ∈ B, m
    have hndvd : ¬ p ∣ P := by
      intro hdvd
      rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
      rcases hdvd with ⟨m, hmB, hpm⟩
      have hm1 := Finset.mem_erase.mp hmB
      have hm2 := Finset.mem_erase.mp hm1.2
      rcases hmult m hm2.2 hpm with rfl | rfl
      · exact hm2.1 rfl
      · exact hm1.1 rfl
    have h2p_ne_p : 2 * p ≠ p := by omega
    have h2p_in_erase : 2 * p ∈ A.erase p := Finset.mem_erase.mpr ⟨h2p_ne_p, h2pA⟩
    have hsplit1 : (1 : ℚ) / (p : ℚ) + ∑ m ∈ A.erase p, (1 : ℚ) / (m : ℚ) = 1 :=
      (Finset.add_sum_erase A (fun m => (1 : ℚ) / (m : ℚ)) hpA).trans hsumQ
    have hsplit2 : (1 : ℚ) / ((2 * p : ℕ) : ℚ) + ∑ m ∈ B, (1 : ℚ) / (m : ℚ) =
        ∑ m ∈ A.erase p, (1 : ℚ) / (m : ℚ) :=
      Finset.add_sum_erase (A.erase p) (fun m => (1 : ℚ) / (m : ℚ)) h2p_in_erase
    have hsplit : (1 : ℚ) / (p : ℚ) + (1 : ℚ) / ((2 * p : ℕ) : ℚ) +
        ∑ m ∈ B, (1 : ℚ) / (m : ℚ) = 1 := by linarith
    have hmul : (2 * (P : ℚ)) / (p : ℚ) + (2 * (P : ℚ)) / ((2 * p : ℕ) : ℚ) +
        2 * ∑ m ∈ B, (P : ℚ) / (m : ℚ) = 2 * (P : ℚ) := by
      have h1 := congrArg (fun x : ℚ => (2 * (P : ℚ)) * x) hsplit
      simp only [mul_add, mul_one, Finset.mul_sum, mul_one_div] at h1
      have h2 : ∑ m ∈ B, 2 * (P : ℚ) / (m : ℚ) = 2 * ∑ m ∈ B, (P : ℚ) / (m : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      linarith
    have hsum_nat : ∃ S : ℕ, ∑ m ∈ B, (P : ℚ) / (m : ℚ) = (S : ℚ) := by
      refine ⟨∑ m ∈ B, P / m, ?_⟩
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl ?_
      intro m hmB
      have hmdvd : m ∣ P := Finset.dvd_prod_of_mem id hmB
      have hmA : m ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmB)
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hpos m hmA))
      rw [← Nat.cast_div hmdvd hm0]
    rcases hsum_nat with ⟨S, hS⟩
    rw [hS] at hmul
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hEq : (3 * (P : ℚ)) = ((2 * (P : ℤ) - 2 * (S : ℤ)) : ℚ) * (p : ℚ) := by
      have h3 : (2 * (P : ℚ)) / (p : ℚ) + (2 * (P : ℚ)) / ((2 * p : ℕ) : ℚ) =
          (3 * (P : ℚ)) / (p : ℚ) := by
        push_cast
        field_simp [hp0]
        ring
      have h4 : (3 * (P : ℚ)) / (p : ℚ) = 2 * (P : ℚ) - 2 * (S : ℚ) := by linarith
      push_cast
      field_simp [hp0] at h4 ⊢
      linarith
    have hEqZ : (3 * (P : ℤ)) = (2 * (P : ℤ) - 2 * (S : ℤ)) * (p : ℤ) := by exact_mod_cast hEq
    have hdvdZ : (p : ℤ) ∣ ((3 * P : ℕ) : ℤ) := by
      refine ⟨2 * (P : ℤ) - 2 * (S : ℤ), ?_⟩
      push_cast
      linarith
    have hdvd3P : p ∣ 3 * P := Int.natCast_dvd_natCast.mp hdvdZ
    rcases hp.dvd_mul.mp hdvd3P with hp_dvd3 | hp_dvdP
    · have : p ≤ 3 := Nat.le_of_dvd (by omega) hp_dvd3
      omega
    · exact hndvd hp_dvdP
  · rcases c2_prime_needs_second_multiple A hpos hsum p hp hpA with ⟨m, hmA, hne, hpm⟩
    rcases hmult m hmA hpm with rfl | rfl
    · exact hne rfl
    · exact h2pA hmA

lemma c4_prime_prod_dvd_tail_prod_3p {A P : Finset ℕ} (hpos : ∀ m ∈ A, 0 < m)
    (hsum : ∑ m ∈ A, (1 : ℝ) / (m : ℝ) = 1) {R : ℕ}
    (hP_prime : ∀ p ∈ P, p.Prime) (hP_gt3 : ∀ p ∈ P, 3 < p)
    (hP_sub : P ⊆ A) (hP_3p : ∀ p ∈ P, R ≤ 3 * p) :
    (∏ p ∈ P, p) ∣ ∏ b ∈ A.filter (fun x => R ≤ x), b := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hp_not_mem ih =>
    have hp_prime : p.Prime := hP_prime p (Finset.mem_insert_self p s)
    have hp_gt3 : 3 < p := hP_gt3 p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hP_prime q (Finset.mem_insert_of_mem hq)
    have hs_gt3 : ∀ q ∈ s, 3 < q := fun q hq => hP_gt3 q (Finset.mem_insert_of_mem hq)
    have hs_sub : s ⊆ A := fun q hq => hP_sub (Finset.mem_insert_of_mem hq)
    have hs_3p : ∀ q ∈ s, R ≤ 3 * q := fun q hq => hP_3p q (Finset.mem_insert_of_mem hq)
    have hdvd_s : (∏ q ∈ s, q) ∣ ∏ b ∈ A.filter (fun x => R ≤ x), b :=
      ih hs_prime hs_gt3 hs_sub hs_3p
    rcases c4_prime_divides_tail_3p hpos hsum hp_prime hp_gt3
      (hP_sub (Finset.mem_insert_self p s)) (hP_3p p (Finset.mem_insert_self p s)) with ⟨b, hbT, hpb⟩
    have hdvd_p : p ∣ ∏ x ∈ A.filter (fun x => R ≤ x), x :=
      dvd_trans hpb (Finset.dvd_prod_of_mem id hbT)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hs_prime q hq
      have hne : p ≠ q := fun h => hp_not_mem (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    rw [Finset.prod_insert hp_not_mem]
    exact hcop.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_s

lemma c5_prime_divides_tail_mp {A : Finset ℕ} (hpos : ∀ m ∈ A, 0 < m)
    (hsum : ∑ m ∈ A, (1 : ℝ) / (m : ℝ) = 1) {R m p : ℕ}
    (hp : p.Prime) (hm : 2 ≤ m) (hpfact : Nat.factorial m < p)
    (hmp : R ≤ m * p) (hex : ∃ j, 1 ≤ j ∧ j < m ∧ j * p ∈ A) :
    ∃ b ∈ A.filter (fun x => R ≤ x), p ∣ b := by
  classical
  by_contra hno
  push Not at hno
  let J : Finset ℕ := (Finset.Ico 1 m).filter (fun j => j * p ∈ A)
  let M : Finset ℕ := J.image (fun j => j * p)
  let B : Finset ℕ := A \ M
  have hMsub : M ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp hj).2
  have hB_ndvd : ∀ x ∈ B, ¬ p ∣ x := by
    intro x hx hpx
    have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
    have hxnotM : x ∉ M := (Finset.mem_sdiff.mp hx).2
    have hx_lt : x < R := by
      by_contra hge
      push Not at hge
      exact hno x (Finset.mem_filter.mpr ⟨hxA, hge⟩) hpx
    rcases hpx with ⟨c, rfl⟩
    have hc_pos : 0 < c := by
      have := hpos (p * c) hxA
      nlinarith
    have hc_lt : c < m := by nlinarith
    have hcpA : c * p ∈ A := by rwa [mul_comm]
    have hcJ : c ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc_pos, hc_lt⟩, hcpA⟩
    have hxM : p * c ∈ M := Finset.mem_image.mpr ⟨c, hcJ, mul_comm c p⟩
    exact hxnotM hxM
  let P : ℕ := ∏ x ∈ B, x
  have hndvdP : ¬ p ∣ P := by
    intro hdvd
    rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
    rcases hdvd with ⟨x, hxB, hpx⟩
    exact hB_ndvd x hxB hpx
  let F : ℕ := Nat.factorial (m - 1)
  have hF_pos : 0 < F := Nat.factorial_pos (m - 1)
  have hj_dvd_F : ∀ j ∈ J, j ∣ F := by
    intro j hj
    have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    exact Nat.dvd_factorial hjI.1 (by omega)
  let U : ℕ := ∑ j ∈ J, F / j
  have hU_pos : 0 < U := by
    rcases hex with ⟨j₀, hj₀1, hj₀m, hj₀A⟩
    have hj₀J : j₀ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj₀1, hj₀m⟩, hj₀A⟩
    have hj₀_le : j₀ ≤ F := Nat.le_of_dvd hF_pos (hj_dvd_F j₀ hj₀J)
    have hterm_pos : 0 < F / j₀ := Nat.div_pos hj₀_le hj₀1
    have hle : F / j₀ ≤ U := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₀J
    omega
  have hU_lt : U < p := by
    have h1 : U ≤ ∑ _j ∈ J, F := Finset.sum_le_sum (fun j _ => Nat.div_le_self F j)
    have h2 : ∑ _j ∈ J, F = J.card * F := by rw [Finset.sum_const, smul_eq_mul]
    have hcard : J.card ≤ m - 1 := by
      have hsub : J ⊆ Finset.Ico 1 m := Finset.filter_subset _ _
      have := Finset.card_le_card hsub
      simpa using this
    have h3 : (m - 1) * F < m * F := Nat.mul_lt_mul_of_pos_right (by omega) hF_pos
    have h4 : m * F = Nat.factorial m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, Nat.factorial_succ]
      rw [← hm_eq]
    nlinarith
  have hndvdU : ¬ p ∣ U := Nat.not_dvd_of_pos_of_lt hU_pos hU_lt
  have hsumQ : ∑ x ∈ A, (1 : ℚ) / (x : ℚ) = 1 := by
    have hcast : ((∑ x ∈ A, (1 : ℚ) / (x : ℚ) : ℚ) : ℝ) = (1 : ℝ) := by
      push_cast
      exact hsum
    exact_mod_cast hcast
  have hsplit : (∑ x ∈ M, (1 : ℚ) / (x : ℚ)) + (∑ x ∈ B, (1 : ℚ) / (x : ℚ)) = 1 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hMsub]
    exact hsumQ
  have hMsum : ∑ x ∈ M, (1 : ℚ) / (x : ℚ) = ∑ j ∈ J, (1 : ℚ) / ((j * p : ℕ) : ℚ) := by
    refine Finset.sum_image ?_
    intro j₁ _ j₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  have hmul : (F : ℚ) * (P : ℚ) * (∑ j ∈ J, (1 : ℚ) / ((j * p : ℕ) : ℚ)) +
      (F : ℚ) * (P : ℚ) * (∑ x ∈ B, (1 : ℚ) / (x : ℚ)) = (F : ℚ) * (P : ℚ) := by
    have h1 := congrArg (fun z : ℚ => (F : ℚ) * (P : ℚ) * z) hsplit
    rw [hMsum] at h1
    linarith
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpartM : (F : ℚ) * (P : ℚ) * (∑ j ∈ J, (1 : ℚ) / ((j * p : ℕ) : ℚ)) =
      ((U * P : ℕ) : ℚ) / (p : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_div (hj_dvd_F j hj) hj0, Nat.cast_mul]
    field_simp [hj0, hp0]
  have hpartB : ∃ S : ℕ, (F : ℚ) * (P : ℚ) * (∑ x ∈ B, (1 : ℚ) / (x : ℚ)) = ((F * S : ℕ) : ℚ) := by
    refine ⟨∑ x ∈ B, P / x, ?_⟩
    rw [Finset.mul_sum, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x hxB
    have hxdvd : x ∣ P := Finset.dvd_prod_of_mem id hxB
    have hxA : x ∈ A := (Finset.mem_sdiff.mp hxB).1
    have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hpos x hxA))
    rw [Nat.cast_div hxdvd hx0]
    field_simp [hx0]
  rcases hpartB with ⟨S, hS⟩
  rw [hpartM, hS] at hmul
  have hEq : ((U * P : ℕ) : ℚ) = (((F * P : ℕ) : ℤ) - ((F * S : ℕ) : ℤ) : ℚ) * (p : ℚ) := by
    have h1 : ((U * P : ℕ) : ℚ) / (p : ℚ) = (F : ℚ) * (P : ℚ) - ((F * S : ℕ) : ℚ) := by linarith
    push_cast
    field_simp [hp0] at h1 ⊢
    push_cast at h1
    linarith
  have hEqZ : ((U * P : ℕ) : ℤ) = (((F * P : ℕ) : ℤ) - ((F * S : ℕ) : ℤ)) * (p : ℤ) := by
    exact_mod_cast hEq
  have hdvdZ : (p : ℤ) ∣ ((U * P : ℕ) : ℤ) := ⟨((F * P : ℕ) : ℤ) - ((F * S : ℕ) : ℤ), by linarith⟩
  have hdvdUP : p ∣ U * P := Int.natCast_dvd_natCast.mp hdvdZ
  rcases hp.dvd_mul.mp hdvdUP with h1 | h2
  · exact hndvdU h1
  · exact hndvdP h2

lemma c5_prime_prod_dvd_tail_prod_mp {A P : Finset ℕ} (hpos : ∀ m ∈ A, 0 < m)
    (hsum : ∑ m ∈ A, (1 : ℝ) / (m : ℝ) = 1) {R m : ℕ} (hm : 2 ≤ m)
    (hP_prime : ∀ p ∈ P, p.Prime) (hP_fact : ∀ p ∈ P, Nat.factorial m < p)
    (hP_mp : ∀ p ∈ P, R ≤ m * p)
    (hP_ex : ∀ p ∈ P, ∃ j, 1 ≤ j ∧ j < m ∧ j * p ∈ A) :
    (∏ p ∈ P, p) ∣ ∏ b ∈ A.filter (fun x => R ≤ x), b := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hp_not_mem ih =>
    have hp_prime : p.Prime := hP_prime p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hP_prime q (Finset.mem_insert_of_mem hq)
    have hs_fact : ∀ q ∈ s, Nat.factorial m < q := fun q hq => hP_fact q (Finset.mem_insert_of_mem hq)
    have hs_mp : ∀ q ∈ s, R ≤ m * q := fun q hq => hP_mp q (Finset.mem_insert_of_mem hq)
    have hs_ex : ∀ q ∈ s, ∃ j, 1 ≤ j ∧ j < m ∧ j * q ∈ A :=
      fun q hq => hP_ex q (Finset.mem_insert_of_mem hq)
    have hdvd_s : (∏ q ∈ s, q) ∣ ∏ b ∈ A.filter (fun x => R ≤ x), b :=
      ih hs_prime hs_fact hs_mp hs_ex
    rcases c5_prime_divides_tail_mp hpos hsum hp_prime hm
      (hP_fact p (Finset.mem_insert_self p s))
      (hP_mp p (Finset.mem_insert_self p s))
      (hP_ex p (Finset.mem_insert_self p s)) with ⟨b, hbT, hpb⟩
    have hdvd_p : p ∣ ∏ x ∈ A.filter (fun x => R ≤ x), x :=
      dvd_trans hpb (Finset.dvd_prod_of_mem id hbT)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hs_prime q hq
      have hne : p ≠ q := fun h => hp_not_mem (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    rw [Finset.prod_insert hp_not_mem]
    exact hcop.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_s

lemma c5_tail_max_pow_ge_prime_prod {A P : Finset ℕ} (hpos : ∀ m ∈ A, 0 < m)
    (hsum : ∑ m ∈ A, (1 : ℝ) / (m : ℝ) = 1) {R m B : ℕ} (hm : 2 ≤ m)
    (hP_prime : ∀ p ∈ P, p.Prime) (hP_fact : ∀ p ∈ P, Nat.factorial m < p)
    (hP_mp : ∀ p ∈ P, R ≤ m * p)
    (hP_ex : ∀ p ∈ P, ∃ j, 1 ≤ j ∧ j < m ∧ j * p ∈ A)
    (hB : ∀ b ∈ A.filter (fun x => R ≤ x), b ≤ B) :
    ∏ p ∈ P, p ≤ B ^ (A.filter (fun x => R ≤ x)).card := by
  have hdvd := c5_prime_prod_dvd_tail_prod_mp hpos hsum hm hP_prime hP_fact hP_mp hP_ex
  have hprod_pos : 0 < ∏ b ∈ A.filter (fun x => R ≤ x), b :=
    Finset.prod_pos (fun b hb => hpos b (Finset.mem_filter.mp hb).1)
  have hle1 : ∏ p ∈ P, p ≤ ∏ b ∈ A.filter (fun x => R ≤ x), b :=
    Nat.le_of_dvd hprod_pos hdvd
  have hle2 : ∏ b ∈ A.filter (fun x => R ≤ x), b ≤ B ^ (A.filter (fun x => R ≤ x)).card := by
    calc ∏ b ∈ A.filter (fun x => R ≤ x), b
        ≤ ∏ _b ∈ A.filter (fun x => R ≤ x), B := Finset.prod_le_prod' (fun b hb => hB b hb)
      _ = B ^ (A.filter (fun x => R ≤ x)).card := by rw [Finset.prod_const]
  exact le_trans hle1 hle2

lemma c6_two_mul_le_log_div_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.log (1 + x) - Real.log (1 - x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (1 / (1 + t) - (-1) / (1 - t) - 2) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1
    have hd2 : HasDerivAt (fun s => Real.log (1 - s)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h2
    have hd3 : HasDerivAt (fun s => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact (hd1.sub hd2).sub hd3
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      have hp1 : 0 < 1 + t := by linarith [ht'.1]
      have hp2 : 0 < 1 - t := by linarith [ht'.2]
      have hsq : 0 ≤ 2 * t ^ 2 := by positivity
      have hden : 0 < (1 + t) * (1 - t) := mul_pos hp1 hp2
      have heq : 1 / (1 + t) - (-1) / (1 - t) - 2 = (2 * t ^ 2) / ((1 + t) * (1 - t)) := by
        field_simp [ne_of_gt hp1, ne_of_gt hp2]
        ring
      rw [heq]
      exact div_nonneg hsq (le_of_lt hden)
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0
  linarith

lemma c6_recip_le_log_half (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) + 1 / 2) - Real.log ((m : ℝ) - 1 / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx0 : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by positivity
  have hx1 : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have h := c6_two_mul_le_log_div_sub (1 / (2 * (m : ℝ))) hx0 hx1
  have h2x : 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) := by
    field_simp [ne_of_gt hm_pos]
  have hp1 : 1 + 1 / (2 * (m : ℝ)) = ((m : ℝ) + 1 / 2) / (m : ℝ) := by
    field_simp [ne_of_gt hm_pos]
  have hp2 : 1 - 1 / (2 * (m : ℝ)) = ((m : ℝ) - 1 / 2) / (m : ℝ) := by
    field_simp [ne_of_gt hm_pos]
  have hadd_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
  have hsub_pos : (0 : ℝ) < (m : ℝ) - 1 / 2 := by linarith
  rw [h2x, hp1, hp2, Real.log_div (ne_of_gt hadd_pos) (ne_of_gt hm_pos),
      Real.log_div (ne_of_gt hsub_pos) (ne_of_gt hm_pos)] at h
  linarith

lemma c6_harmonic_sum_le_log_half (N k : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ) ≤
      Real.log (((N + k : ℕ) : ℝ) - 1 / 2) - Real.log ((N : ℝ) - 1 / 2) := by
  have hterm : ∀ i ∈ Finset.range k,
      (1 : ℝ) / ((N + i : ℕ) : ℝ) ≤
        Real.log (((N + (i + 1) : ℕ) : ℝ) - 1 / 2) - Real.log (((N + i : ℕ) : ℝ) - 1 / 2) := by
    intro i _
    have h1 : 1 ≤ N + i := by omega
    have hstep := c6_recip_le_log_half (N + i) h1
    have heq : (((N + (i + 1) : ℕ) : ℝ) - 1 / 2) = ((N + i : ℕ) : ℝ) + 1 / 2 := by
      push_cast
      ring
    rw [heq]
    exact hstep
  calc ∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)
      ≤ ∑ i ∈ Finset.range k,
          (Real.log (((N + (i + 1) : ℕ) : ℝ) - 1 / 2) - Real.log (((N + i : ℕ) : ℝ) - 1 / 2)) :=
        Finset.sum_le_sum hterm
    _ = Real.log (((N + k : ℕ) : ℝ) - 1 / 2) - Real.log (((N + 0 : ℕ) : ℝ) - 1 / 2) :=
        Finset.sum_range_sub (fun i => Real.log (((N + i : ℕ) : ℝ) - 1 / 2)) k
    _ = Real.log (((N + k : ℕ) : ℝ) - 1 / 2) - Real.log ((N : ℝ) - 1 / 2) := by simp

lemma c6_centralBinom_lower (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 2 ^ (2 * n) :=
    Nat.sum_range_choose (2 * n)
  have hpow : 2 ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  have hle : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k ≤
      ∑ _k ∈ Finset.range (2 * n + 1), Nat.centralBinom n := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa [Nat.mul_div_cancel_left n (by omega : 0 < 2)] using Nat.choose_le_middle k (2 * n)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  omega

lemma c6_centralBinom_factorization_le_one {n p : ℕ} (hp : p.Prime) (h : 2 * n < p ^ 2) :
    (Nat.centralBinom n).factorization p ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hpos : 0 < 2 * n := by omega
    have hle : p ^ ((2 * n).choose n).factorization p ≤ 2 * n :=
      Nat.pow_factorization_choose_le hpos
    rw [Nat.centralBinom_eq_two_mul_choose]
    by_contra hgt
    push Not at hgt
    have hge2 : 2 ≤ ((2 * n).choose n).factorization p := by omega
    have hpow : p ^ 2 ≤ p ^ ((2 * n).choose n).factorization p :=
      Nat.pow_le_pow_right hp.pos hge2
    omega

lemma c6_centralBinom_factorization_mid_zero {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h1 : 2 * n < 3 * p) (h2 : p ≤ n) :
    (Nat.centralBinom n).factorization p = 0 := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  let b := Nat.log p (2 * n) + 1
  rw [Nat.factorization_choose hp (by omega : n ≤ 2 * n) (by omega : Nat.log p (2 * n) < b)]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have hsub : 2 * n - n = n := by omega
  rw [hsub]
  by_cases hi_eq : i = 1
  · subst hi_eq
    simp only [pow_one]
    have hq : n / p = 1 := by
      have hle : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have hlt : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    have hdm := Nat.div_add_mod n p
    rw [hq, mul_one] at hdm
    omega
  · have hi2 : 2 ≤ i := by omega
    have hp2 : p ^ 2 ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi2
    have h3p : 3 * p ≤ p ^ 2 := by nlinarith
    have h2n_lt : 2 * n < p ^ i := by omega
    have hmod : n % p ^ i = n := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega

lemma c2_choose_two_mul_add_one_le (k : ℕ) : (2 * k + 1).choose k ≤ 4 ^ k := by
  have hsum : ∑ i ∈ Finset.range (2 * k + 2), (2 * k + 1).choose i = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  have hle : ∑ i ∈ ({k, k + 1} : Finset ℕ), (2 * k + 1).choose i ≤ 2 ^ (2 * k + 1) := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : k ≠ k + 1)] at hle
  have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have hsub_eq : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub_eq] at h
    exact h
  rw [hsymm] at hle
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

lemma c2_prime_dvd_choose_odd {k p : ℕ} (hp : p.Prime) (hlo : k + 1 < p) (hhi : p ≤ 2 * k + 1) :
    p ∣ (2 * k + 1).choose k := by
  have hmul : (2 * k + 1).choose k * k.factorial * (k + 1).factorial = (2 * k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at h
    exact h
  have hdvd : p ∣ (2 * k + 1).factorial := Nat.dvd_factorial hp.pos hhi
  rw [← hmul] at hdvd
  have hnd1 : ¬ p ∣ (k + 1).factorial := by
    rw [hp.dvd_factorial]
    omega
  have hnd2 : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]
    omega
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact h3
    · exact absurd h4 hnd2
  · exact absurd h2 hnd1

lemma c2_prod_primes_dvd {S : Finset ℕ} {m : ℕ} (hP : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ m) :
    ∏ p ∈ S, p ∣ m := by
  induction S using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have haP : a.Prime := hP a (Finset.mem_cons_self a s)
    have hadvd : a ∣ m := hdvd a (Finset.mem_cons_self a s)
    have hsdvd : ∏ p ∈ s, p ∣ m := ih (fun p hp => hP p (Finset.mem_cons_of_mem hp))
      (fun p hp => hdvd p (Finset.mem_cons_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : p.Prime := hP p (Finset.mem_cons_of_mem hp)
      exact (Nat.coprime_primes haP hpP).mpr (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd hadvd hsdvd

lemma c2_primorial_le_four_pow (m : ℕ) :
    ∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, p ≤ 4 ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m ≤ 2
    · interval_cases m <;> decide
    · have hm2 : 2 < m := by omega
      by_cases heven : Even m
      · obtain ⟨k, hk⟩ := heven
        have hm_not_prime : ¬ m.Prime := by
          intro hp
          have h2 : 2 ∣ m := ⟨k, by omega⟩
          have := (Nat.dvd_prime hp).mp h2
          omega
        have hfilt : (Finset.Icc 1 m).filter Nat.Prime = (Finset.Icc 1 (m - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have hpeq : p = m := by omega
            exact hm_not_prime (hpeq ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hfilt]
        calc ∏ p ∈ (Finset.Icc 1 (m - 1)).filter Nat.Prime, p
            ≤ 4 ^ (m - 1) := ih (m - 1) (by omega)
          _ ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      · have hodd : Odd m := Nat.not_even_iff_odd.mp heven
        obtain ⟨k, hk⟩ := hodd
        have hsplit : (Finset.Icc 1 m).filter Nat.Prime =
            (Finset.Icc 1 (k + 1)).filter Nat.Prime ∪
            (Finset.Ioc (k + 1) m).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ k + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (k + 1)).filter Nat.Prime)
            ((Finset.Ioc (k + 1) m).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
          omega
        rw [hsplit, Finset.prod_union hdisj]
        have hleft : ∏ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, p ≤ 4 ^ (k + 1) :=
          ih (k + 1) (by omega)
        have hright_dvd : ∏ p ∈ (Finset.Ioc (k + 1) m).filter Nat.Prime, p ∣ (2 * k + 1).choose k := by
          apply c2_prod_primes_dvd
          · intro p hp
            exact (Finset.mem_filter.mp hp).2
          · intro p hp
            have hmem := Finset.mem_filter.mp hp
            have hioc := Finset.mem_Ioc.mp hmem.1
            exact c2_prime_dvd_choose_odd hmem.2 hioc.1 (by omega)
        have hright : ∏ p ∈ (Finset.Ioc (k + 1) m).filter Nat.Prime, p ≤ 4 ^ k :=
          le_trans (Nat.le_of_dvd (Nat.choose_pos (by omega)) hright_dvd)
            (c2_choose_two_mul_add_one_le k)
        calc (∏ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (k + 1) m).filter Nat.Prime, p)
            ≤ 4 ^ (k + 1) * 4 ^ k := Nat.mul_le_mul hleft hright
          _ = 4 ^ m := by rw [← pow_add, hk]; congr 1; omega

lemma c2_prime_prod_Ioc_lower (n : ℕ) (hn : 3 ≤ n) :
    4 ^ (n / 3) ≤ (2 * n + 1) * (2 * n) ^ Nat.sqrt (2 * n) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  set m := Nat.centralBinom n
  have hm0 : m ≠ 0 := Nat.centralBinom_ne_zero n
  have hfact : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm0
  have hp_le_2n : ∀ p ∈ m.primeFactors, p ≤ 2 * n := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ (2 * n).choose n := by
      rw [← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.dvd_of_mem_primeFactors hp
    have hdvd_fac : p ∣ (2 * n).factorial := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      exact dvd_trans hpdvd ⟨n.factorial * (2 * n - n).factorial, by linarith⟩
    exact (hpP.dvd_factorial).mp hdvd_fac
  set S1 := m.primeFactors.filter (fun p => p ≤ Nat.sqrt (2 * n))
  set S2 := m.primeFactors.filter (fun p => Nat.sqrt (2 * n) < p ∧ p ≤ 2 * n / 3)
  set S3 := m.primeFactors.filter (fun p => n < p)
  have hunion : m.primeFactors = S1 ∪ S2 ∪ S3 := by
    ext p
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h1 : p ≤ Nat.sqrt (2 * n)
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : p ≤ 2 * n / 3
        · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
        · by_cases h3 : n < p
          · exact Or.inr ⟨hp, h3⟩
          · exfalso
            have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hzero := c6_centralBinom_factorization_mid_zero (n := n) hpP (by omega) (by omega) (by omega)
            have hne : m.factorization p ≠ 0 :=
              Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp)
            exact hne hzero
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    omega
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h12 h3
    have hsqrt_le : Nat.sqrt (2 * n) ≤ n := by
      have hsq := Nat.sqrt_le (2 * n)
      nlinarith
    rcases h12 with ⟨_, h1⟩ | ⟨_, _, h2⟩ <;> omega
  have hm_eq : m = (∏ p ∈ S1, p ^ m.factorization p) *
      (∏ p ∈ S2, p ^ m.factorization p) *
      (∏ p ∈ S3, p ^ m.factorization p) := by
    calc m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := hfact.symm
      _ = ∏ p ∈ S1 ∪ S2 ∪ S3, p ^ m.factorization p := by rw [hunion]
      _ = (∏ p ∈ S1, p ^ m.factorization p) *
          (∏ p ∈ S2, p ^ m.factorization p) *
          (∏ p ∈ S3, p ^ m.factorization p) := by
            rw [Finset.prod_union hd12_3, Finset.prod_union hd12]
  have hS1_bound : ∏ p ∈ S1, p ^ m.factorization p ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
    have hterm : ∀ p ∈ S1, p ^ m.factorization p ≤ 2 * n := by
      intro p hp
      simpa only [m, Nat.centralBinom_eq_two_mul_choose] using
        Nat.pow_factorization_choose_le (k := n) (n := 2 * n) (p := p) (by omega)
    have hsub1 : S1 ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) := by
      intro p hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨hpP.one_lt.le, (Finset.mem_filter.mp hp).2⟩
    have hcard1 : S1.card ≤ Nat.sqrt (2 * n) := by
      calc S1.card ≤ (Finset.Icc 1 (Nat.sqrt (2 * n))).card := Finset.card_le_card hsub1
        _ = Nat.sqrt (2 * n) := by simp only [Nat.card_Icc]; omega
    calc ∏ p ∈ S1, p ^ m.factorization p
        ≤ ∏ _p ∈ S1, (2 * n) := Finset.prod_le_prod hterm
      _ = (2 * n) ^ S1.card := Finset.prod_const _
      _ ≤ (2 * n) ^ Nat.sqrt (2 * n) := Nat.pow_le_pow_right (by omega) hcard1
  have hS2_bound : ∏ p ∈ S2, p ^ m.factorization p ≤ 4 ^ (2 * n / 3) := by
    have hterm : ∀ p ∈ S2, p ^ m.factorization p ≤ p := by
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hmem.1
      have hsq : 2 * n < p ^ 2 := by
        have hlt := Nat.sqrt_lt.mp hmem.2.1
        nlinarith
      have hle1 := c6_centralBinom_factorization_le_one (n := n) hpP hsq
      calc p ^ m.factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hpP.pos hle1
        _ = p := pow_one p
    have hsub2 : S2 ⊆ (Finset.Icc 1 (2 * n / 3)).filter Nat.Prime := by
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hmem.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_lt.le, hmem.2.2⟩, hpP⟩
    calc ∏ p ∈ S2, p ^ m.factorization p
        ≤ ∏ p ∈ S2, p := Finset.prod_le_prod hterm
      _ ≤ ∏ p ∈ (Finset.Icc 1 (2 * n / 3)).filter Nat.Prime, p :=
          Finset.prod_le_prod_of_subset_of_one_le hsub2 (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)
      _ ≤ 4 ^ (2 * n / 3) := c2_primorial_le_four_pow (2 * n / 3)
  have hS3_bound : ∏ p ∈ S3, p ^ m.factorization p ≤
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
    have hterm : ∀ p ∈ S3, p ^ m.factorization p ≤ p := by
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hmem.1
      have hsq : 2 * n < p ^ 2 := by nlinarith [hmem.2]
      have hle1 := c6_centralBinom_factorization_le_one (n := n) hpP hsq
      calc p ^ m.factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hpP.pos hle1
        _ = p := pow_one p
    have hsub3 : S3 ⊆ (Finset.Ioc n (2 * n)).filter Nat.Prime := by
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hmem.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hmem.2, hp_le_2n p hmem.1⟩, hpP⟩
    calc ∏ p ∈ S3, p ^ m.factorization p
        ≤ ∏ p ∈ S3, p := Finset.prod_le_prod hterm
      _ ≤ ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p :=
          Finset.prod_le_prod_of_subset_of_one_le hsub3 (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)
  have h4n : 4 ^ (n / 3) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hmain : 4 ^ (n / 3) * 4 ^ (2 * n / 3) ≤
      ((2 * n + 1) * (2 * n) ^ Nat.sqrt (2 * n) *
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) * 4 ^ (2 * n / 3) := by
    calc 4 ^ (n / 3) * 4 ^ (2 * n / 3)
        ≤ 4 ^ n := h4n
      _ ≤ (2 * n + 1) * m := c6_centralBinom_lower n
      _ = (2 * n + 1) * ((∏ p ∈ S1, p ^ m.factorization p) *
            (∏ p ∈ S2, p ^ m.factorization p) *
            (∏ p ∈ S3, p ^ m.factorization p)) := congrArg ((2 * n + 1) * ·) hm_eq
      _ ≤ (2 * n + 1) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
            ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hS1_bound hS2_bound) hS3_bound)
      _ = ((2 * n + 1) * (2 * n) ^ Nat.sqrt (2 * n) *
            ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) * 4 ^ (2 * n / 3) := by ring
  exact Nat.le_of_mul_le_mul_right hmain (Nat.pow_pos (by omega : 0 < 4))

lemma c2_harmonic_lower_log (N k : ℕ) (hN : 1 ≤ N) :
    Real.log (((N + k : ℕ) : ℝ)) - Real.log (N : ℝ) ≤
      ∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ) := by
  induction k with
  | zero => simp only [Nat.add_zero, sub_self, Finset.sum_range_zero, le_refl]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
    have hstep : Real.log (((N + (k + 1) : ℕ) : ℝ)) - Real.log (((N + k : ℕ) : ℝ)) ≤
        (1 : ℝ) / ((N + k : ℕ) : ℝ) := by
      have hdiv : Real.log (((N + (k + 1) : ℕ) : ℝ)) - Real.log (((N + k : ℕ) : ℝ)) =
          Real.log ((((N + (k + 1) : ℕ) : ℝ)) / (((N + k : ℕ) : ℝ))) :=
        (Real.log_div (by positivity) (by positivity)).symm
      rw [hdiv]
      calc Real.log ((((N + (k + 1) : ℕ) : ℝ)) / (((N + k : ℕ) : ℝ)))
          ≤ (((N + (k + 1) : ℕ) : ℝ)) / (((N + k : ℕ) : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ = (1 : ℝ) / ((N + k : ℕ) : ℝ) := by
            push_cast
            field_simp
            ring
    linarith

lemma c2_range_bounds_of_defect {N k : ℕ} {C : ℝ} (hN : 2 ≤ N) (hNC : 20 * C ≤ (N : ℝ))
    (A : Finset ℕ) (hcard : A.card = k) (hAN : ∀ a ∈ A, N ≤ a)
    (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1)
    (hdef : (N : ℝ) * ((∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1) ≤ C) :
    2 * N < N + k ∧ N + k < 3 * N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdef_nonneg : 0 ≤ (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 := by
    have h1 := c3_defect_ge_miss_sum (by omega) A hcard hAN hsum
    have h2 : 0 ≤ ∑ a ∈ Finset.Ico N (N + k) \ A,
        ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) := by
      refine Finset.sum_nonneg fun a ha => ?_
      have hmem := (Finset.mem_sdiff.mp ha).1
      have hlt := (Finset.mem_Ico.mp hmem).2
      have hlo := (Finset.mem_Ico.mp hmem).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by
        have : 1 ≤ a := by omega
        positivity
      have hR_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
      have hle : (a : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hlt)
      have := one_div_le_one_div_of_le ha_pos hle
      linarith
    linarith
  have hlower : 2 * N < N + k := by
    have hlog := c6_harmonic_sum_le_log_half N k (by omega)
    have h1 : 1 ≤ Real.log (((N + k : ℕ) : ℝ) - 1 / 2) - Real.log ((N : ℝ) - 1 / 2) := by
      linarith
    have hNhalf : (0 : ℝ) < (N : ℝ) - 1 / 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hRhalf : (0 : ℝ) < ((N + k : ℕ) : ℝ) - 1 / 2 := by
      have : (2 : ℝ) ≤ ((N + k : ℕ) : ℝ) := by
        have : 2 ≤ N + k := by omega
        exact_mod_cast this
      linarith
    have hexp : Real.exp 1 * ((N : ℝ) - 1 / 2) ≤ ((N + k : ℕ) : ℝ) - 1 / 2 := by
      have hle : Real.exp (Real.log ((N : ℝ) - 1 / 2) + 1) ≤
          Real.exp (Real.log (((N + k : ℕ) : ℝ) - 1 / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add, Real.exp_log hNhalf, Real.exp_log hRhalf] at hle
      linarith
    have he := Real.exp_one_gt_d9
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hstrict : (2 : ℝ) * (N : ℝ) < ((N + k : ℕ) : ℝ) := by nlinarith
    exact_mod_cast hstrict
  have hupper : N + k < 3 * N := by
    have hlog := c2_harmonic_lower_log N k (by omega)
    have hdel : (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 ≤ 1 / 20 := by
      have hdiv : (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 ≤ C / (N : ℝ) :=
        (le_div_iff₀' hNpos).mpr hdef
      have hCN : C / (N : ℝ) ≤ 1 / 20 := by
        rw [div_le_iff₀ hNpos]
        linarith
      linarith
    have hlog_le : Real.log (((N + k : ℕ) : ℝ)) ≤ Real.log (N : ℝ) + (1 + 1 / 20) := by linarith
    have hexp_le : ((N + k : ℕ) : ℝ) ≤ (N : ℝ) * (Real.exp 1 * Real.exp (1 / 20)) := by
      have h1 := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity), Real.exp_add, Real.exp_log hNpos, Real.exp_add] at h1
      linarith
    have hexp_20 : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
      have h1 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 20 : ℝ))
        linarith
      have h2 : Real.exp (1 / 20 : ℝ) * Real.exp (-(1 / 20 : ℝ)) = 1 := by
        rw [← Real.exp_add]
        simp only [add_neg_cancel, Real.exp_zero]
      have hpos1 : (0 : ℝ) < Real.exp (1 / 20 : ℝ) := Real.exp_pos _
      nlinarith
    have he := Real.exp_one_lt_d9
    have hprod : Real.exp 1 * Real.exp (1 / 20 : ℝ) < 3 := by
      have hpos1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      nlinarith
    have hstrict : ((N + k : ℕ) : ℝ) < (3 : ℝ) * (N : ℝ) := by nlinarith
    exact_mod_cast hstrict
  exact ⟨hlower, hupper⟩

lemma c2_scale_exp_dominates_sqrt (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m : ℕ, ((m : ℝ) ^ 2 ≤ 18 * C * (N : ℝ)) →
      ((2 * N + 1 : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) ^ Nat.sqrt (2 * N) *
        ((12 * N ^ 2 : ℕ) : ℝ) ^ m * (5 / 4 : ℝ) ^ N ≤ (4 : ℝ) ^ (N / 3) := by
  set K : ℝ := Real.sqrt (18 * C)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  set A : ℝ := 21 + 20 * K
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((6 * A + 18) ^ 4 + 10)
  refine ⟨max N₀ 16, fun N hN m hm => ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN_gt : (6 * A + 18) ^ 4 + 10 < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast (le_trans (le_max_left _ _) hN))
  set u : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  have hu2 : u ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (N : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hu2]
      _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hu_ge : 6 * A + 18 ≤ u := by
    by_contra hlt
    push Not at hlt
    have h4 : u ^ 4 ≤ (6 * A + 18) ^ 4 := pow_le_pow_left₀ hu_pos.le hlt.le 4
    linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hu2_ge1 : 1 ≤ u ^ 2 := one_le_pow₀ hu_ge1
  have hu_le_u2 : u ≤ u ^ 2 := by
    simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hu_ge1 hu_pos.le
  have hu2_le_u3 : u ^ 2 ≤ u ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hu_ge1 (sq_nonneg u)
    simpa only [pow_succ, mul_one] using h
  have hu3_ge1 : 1 ≤ u ^ 3 := le_trans hu2_ge1 hu2_le_u3
  have hu_le_u3 : u ≤ u ^ 3 := le_trans hu_le_u2 hu2_le_u3
  have hlog_u : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hlog_N : Real.log (N : ℝ) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    push_cast
    linarith
  have hlog_2N1 : Real.log ((2 * N + 1 : ℕ) : ℝ) ≤ 3 + 4 * u := by
    have hle : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by push_cast; linarith
    have hlog3 : Real.log 3 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    calc Real.log ((2 * N + 1 : ℕ) : ℝ)
        ≤ Real.log (3 * (N : ℝ)) := Real.log_le_log (by positivity) hle
      _ = Real.log 3 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
      _ ≤ 3 + 4 * u := by linarith
  have hlog_2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 + 4 * u := by
    have hlog2 : Real.log 2 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
    rw [hcast, Real.log_mul (by norm_num) hN_pos.ne']
    linarith
  have hlog_12N2 : Real.log ((12 * N ^ 2 : ℕ) : ℝ) ≤ 12 + 8 * u := by
    have hlog12 : Real.log 12 ≤ 12 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)
      linarith
    have hcast : ((12 * N ^ 2 : ℕ) : ℝ) = 12 * (N : ℝ) ^ 2 := by push_cast; rfl
    rw [hcast, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith
  have hsqrt2N : (Nat.sqrt (2 * N) : ℝ) ≤ 2 * u ^ 2 := by
    have hsq : (Nat.sqrt (2 * N) : ℝ) ^ 2 ≤ (2 * u ^ 2) ^ 2 := by
      have hnat : Nat.sqrt (2 * N) * Nat.sqrt (2 * N) ≤ 2 * N := Nat.sqrt_le (2 * N)
      have hreal : (Nat.sqrt (2 * N) : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
        have h : ((Nat.sqrt (2 * N) * Nat.sqrt (2 * N) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at h
        linarith [show (Nat.sqrt (2 * N) : ℝ) ^ 2 = (Nat.sqrt (2 * N) : ℝ) * (Nat.sqrt (2 * N) : ℝ) by ring]
      calc (Nat.sqrt (2 * N) : ℝ) ^ 2 ≤ 2 * (N : ℝ) := hreal
        _ ≤ 4 * (N : ℝ) := by linarith
        _ = (2 * u ^ 2) ^ 2 := by rw [← hu4]; ring
    by_contra hlt
    push Not at hlt
    have hgt : (2 * u ^ 2) ^ 2 < (Nat.sqrt (2 * N) : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
    linarith
  have hm_le : (m : ℝ) ≤ K * u ^ 2 := by
    have hsq : (m : ℝ) ^ 2 ≤ (K * u ^ 2) ^ 2 := by
      have hKsq : K ^ 2 = 18 * C := Real.sq_sqrt (by positivity)
      calc (m : ℝ) ^ 2 ≤ 18 * C * (N : ℝ) := hm
        _ = K ^ 2 * u ^ 4 := by rw [hKsq, hu4]
        _ = (K * u ^ 2) ^ 2 := by ring
    by_contra hlt
    push Not at hlt
    have hgt : (K * u ^ 2) ^ 2 < (m : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
    linarith
  have hlog_gap : (1 : ℝ) / 2 ≤ Real.log 4 - 3 * Real.log (5 / 4 : ℝ) := by
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
        linarith [Real.exp_one_lt_d9]
      by_contra hle
      push Not at hle
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hle 2
      linarith
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_half
    have h256 : Real.log 2 ≤ Real.log (256 / 125 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h256_eq : Real.log (256 / 125 : ℝ) = Real.log 4 - 3 * Real.log (5 / 4 : ℝ) := by
      have h1 : (256 / 125 : ℝ) = 4 / (5 / 4 : ℝ) ^ 3 := by norm_num
      rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    linarith
  have hlog4_le : Real.log 4 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hdiv3 : (N : ℝ) - 2 ≤ 3 * ((N / 3 : ℕ) : ℝ) := by
    have hnat : N ≤ 3 * (N / 3) + 2 := by omega
    have hreal : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hLHS_log : (N : ℝ) / 6 - 3 ≤
      ((N / 3 : ℕ) : ℝ) * Real.log 4 - (N : ℝ) * Real.log (5 / 4 : ℝ) := by
    have h1 : ((N : ℝ) - 2) * Real.log 4 ≤ (3 * ((N / 3 : ℕ) : ℝ)) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hdiv3 hlog4_pos
    have h2 : (N : ℝ) * (1 / 2) ≤ (N : ℝ) * (Real.log 4 - 3 * Real.log (5 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_gap hN_pos.le
    linarith
  have hRHS_log :
      Real.log ((2 * N + 1 : ℕ) : ℝ) +
      (Nat.sqrt (2 * N) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) +
      (m : ℝ) * Real.log ((12 * N ^ 2 : ℕ) : ℝ) ≤ A * u ^ 3 := by
    have ht1 : Real.log ((2 * N + 1 : ℕ) : ℝ) ≤ 7 * u ^ 3 := by linarith
    have ht2 : (Nat.sqrt (2 * N) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) ≤ 14 * u ^ 3 := by
      have hlog_nonneg : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) :=
        Real.log_nonneg (by push_cast; linarith)
      have h1 : (Nat.sqrt (2 * N) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) ≤ (2 * u ^ 2) * (2 + 4 * u) :=
        mul_le_mul hsqrt2N hlog_2N hlog_nonneg (by positivity)
      have h2 : (2 * u ^ 2) * (2 + 4 * u) = 4 * u ^ 2 + 8 * u ^ 3 := by ring
      linarith
    have ht3 : (m : ℝ) * Real.log ((12 * N ^ 2 : ℕ) : ℝ) ≤ 20 * K * u ^ 3 := by
      have hlog_nonneg : 0 ≤ Real.log ((12 * N ^ 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by
          have h1 : (1 : ℝ) ≤ 12 * (N : ℝ) ^ 2 := by
            have := one_le_pow₀ (show (1 : ℝ) ≤ (N : ℝ) by linarith) (n := 2)
            linarith
          exact_mod_cast h1)
      have h1 : (m : ℝ) * Real.log ((12 * N ^ 2 : ℕ) : ℝ) ≤ (K * u ^ 2) * (12 + 8 * u) :=
        mul_le_mul hm_le hlog_12N2 hlog_nonneg (by positivity)
      have h2 : (K * u ^ 2) * (12 + 8 * u) = 12 * (K * u ^ 2) + 8 * K * u ^ 3 := by ring
      have h3 : K * u ^ 2 ≤ K * u ^ 3 := mul_le_mul_of_nonneg_left hu2_le_u3 hK0
      linarith
    have hA_eq : A * u ^ 3 = 7 * u ^ 3 + 14 * u ^ 3 + 20 * K * u ^ 3 := by
      simp only [A]; ring
    linarith
  have hcomp_log :
      Real.log (((2 * N + 1 : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) ^ Nat.sqrt (2 * N) *
        ((12 * N ^ 2 : ℕ) : ℝ) ^ m * (5 / 4 : ℝ) ^ N) ≤
      Real.log ((4 : ℝ) ^ (N / 3)) := by
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    have hAu : A * u ^ 3 ≤ u ^ 4 / 6 - 3 := by
      have h1 : (6 * A + 18) * u ^ 3 ≤ u * u ^ 3 := mul_le_mul_of_nonneg_right hu_ge (by positivity)
      have h2 : u * u ^ 3 = u ^ 4 := by ring
      have h3 : 18 ≤ 18 * u ^ 3 := by linarith
      linarith
    rw [hu4] at hAu
    linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hcomp_log

lemma c2_excess_of_defect {N k : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) - 1 / 2) * Real.exp 1 *
      ((∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1) - (Real.exp 1 - 1) / 2 ≤
      (k : ℝ) - (Real.exp 1 - 1) * (N : ℝ) := by
  set Δ := (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1
  have hlog := c6_harmonic_sum_le_log_half N k hN
  have hNhalf : (0 : ℝ) < (N : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hRhalf : (0 : ℝ) < ((N + k : ℕ) : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ ((N + k : ℕ) : ℝ) := by
      have : 1 ≤ N + k := by omega
      exact_mod_cast this
    linarith
  have hexp_le : Real.exp (Real.log ((N : ℝ) - 1 / 2) + (1 + Δ)) ≤
      Real.exp (Real.log (((N + k : ℕ) : ℝ) - 1 / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hNhalf, Real.exp_log hRhalf] at hexp_le
  have hadd : 1 + Δ ≤ Real.exp Δ := by linarith [Real.add_one_le_exp Δ]
  have hmul : ((N : ℝ) - 1 / 2) * (Real.exp 1 * (1 + Δ)) ≤
      ((N : ℝ) - 1 / 2) * (Real.exp 1 * Real.exp Δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd (Real.exp_pos 1).le) hNhalf.le
  have hcast : ((N + k : ℕ) : ℝ) = (N : ℝ) + (k : ℝ) := by push_cast; rfl
  rw [hcast] at hexp_le
  have hexp_eq : ((N : ℝ) - 1 / 2) * (Real.exp 1 * (1 + Δ)) =
      ((N : ℝ) - 1 / 2) * Real.exp 1 * Δ + (Real.exp 1) * (N : ℝ) - Real.exp 1 / 2 := by ring
  linarith

lemma c3_prime_divides_tail_ge_mul {A : Finset ℕ} {p B : ℕ}
    (hp : p.Prime) (hpA : p ∈ A) (hpos : ∀ a ∈ A, 0 < a)
    (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1)
    (_hB : 1 ≤ B) (hBp : B * B.factorial < p) :
    ∃ b ∈ A, B * p ≤ b ∧ p ∣ b := by
  by_contra hno
  push Not at hno
  have hsumQ : ∑ a ∈ A, (1 : ℚ) / (a : ℚ) = 1 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hsum
  set S : Finset ℕ := A.filter (fun a => p ∣ a)
  set T : Finset ℕ := A.filter (fun a => ¬ p ∣ a)
  set F : ℕ := B.factorial
  set M : ℕ := ∏ a ∈ T, a
  have hsplit : ∑ a ∈ S, (1 : ℚ) / (a : ℚ) + ∑ a ∈ T, (1 : ℚ) / (a : ℚ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hsumQ
  have hmul := congrArg (fun x : ℚ => ((p * F * M : ℕ) : ℚ) * x) hsplit
  rw [mul_one, mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
  have hS_term : ∑ a ∈ S, ((p * F * M : ℕ) : ℚ) * ((1 : ℚ) / (a : ℚ)) =
      ((M * ∑ a ∈ S, F / (a / p) : ℕ) : ℚ) := by
    trans ∑ a ∈ S, ((M * (F / (a / p)) : ℕ) : ℚ)
    · apply Finset.sum_congr rfl
      intro a ha
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      have hpa : p ∣ a := (Finset.mem_filter.mp ha).2
      have hapos : 0 < a := hpos a haA
      have ha_lt : a < B * p := lt_of_not_ge (fun hge => hno a haA hge hpa)
      have hq_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
      have hq_pos : 0 < a / p := by
        rcases Nat.eq_zero_or_pos (a / p) with h0 | hpos'
        · rw [h0, mul_zero] at hq_eq; omega
        · exact hpos'
      have hq_le : a / p ≤ B := by
        have : p * (a / p) < p * B := by rw [hq_eq, mul_comm]; exact ha_lt
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left this)
      have hq_dvd_F : a / p ∣ F := Nat.dvd_factorial hq_pos hq_le
      have hF_eq : (a / p) * (F / (a / p)) = F := Nat.mul_div_cancel' hq_dvd_F
      have hnat : p * F * M = a * (M * (F / (a / p))) := by
        calc p * F * M = p * ((a / p) * (F / (a / p))) * M := by rw [hF_eq]
          _ = (p * (a / p)) * (M * (F / (a / p))) := by ring
          _ = a * (M * (F / (a / p))) := by rw [hq_eq]
      have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hapos)
      rw [hnat, Nat.cast_mul]
      field_simp [ha_ne]
    · simp only [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
  have hT_term : ∑ a ∈ T, ((p * F * M : ℕ) : ℚ) * ((1 : ℚ) / (a : ℚ)) =
      ((p * (F * ∑ a ∈ T, M / a) : ℕ) : ℚ) := by
    trans ∑ a ∈ T, ((p * (F * (M / a)) : ℕ) : ℚ)
    · apply Finset.sum_congr rfl
      intro a ha
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      have hapos : 0 < a := hpos a haA
      have haM : a ∣ M := Finset.dvd_prod_of_mem _ ha
      have hM_eq : a * (M / a) = M := Nat.mul_div_cancel' haM
      have hnat : p * F * M = a * (p * (F * (M / a))) := by
        calc p * F * M = p * F * (a * (M / a)) := by rw [hM_eq]
          _ = a * (p * (F * (M / a))) := by ring
      have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hapos)
      rw [hnat, Nat.cast_mul]
      field_simp [ha_ne]
    · simp only [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
  rw [hS_term, hT_term, ← Nat.cast_add] at hmul
  have hnat_eq : M * (∑ a ∈ S, F / (a / p)) + p * (F * ∑ a ∈ T, M / a) = p * F * M :=
    Nat.cast_injective hmul
  have hp_dvd_prod : p ∣ M * (∑ a ∈ S, F / (a / p)) := by
    refine ⟨F * M - F * ∑ a ∈ T, M / a, ?_⟩
    have hmul_assoc : p * F * M = p * (F * M) := by ring
    rw [Nat.mul_sub_left_distrib]
    omega
  have hp_not_dvd_M : ¬ p ∣ M := by
    intro hdiv
    rw [hp.prime.dvd_finsetProd_iff] at hdiv
    rcases hdiv with ⟨a, haT, hpa⟩
    exact (Finset.mem_filter.mp haT).2 hpa
  have hp_dvd_sum : p ∣ ∑ a ∈ S, F / (a / p) :=
    (hp.dvd_mul.mp hp_dvd_prod).resolve_left hp_not_dvd_M
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpA, dvd_refl p⟩
  have hsum_pos : 0 < ∑ a ∈ S, F / (a / p) := by
    have h1 : F / (p / p) ≤ ∑ a ∈ S, F / (a / p) :=
      Finset.single_le_sum (f := fun a => F / (a / p)) (fun _ _ => Nat.zero_le _) hpS
    have hpp : p / p = 1 := Nat.div_self hp.pos
    rw [hpp, Nat.div_one] at h1
    exact lt_of_lt_of_le (Nat.factorial_pos B) h1
  have hcard_S : S.card ≤ B := by
    have hinj : Set.InjOn (fun a => a / p) (S : Set ℕ) := by
      intro a ha b hb hab
      have hpa : p ∣ a := (Finset.mem_filter.mp ha).2
      have hpb : p ∣ b := (Finset.mem_filter.mp hb).2
      have hab' : a / p = b / p := hab
      rw [← Nat.mul_div_cancel' hpa, ← Nat.mul_div_cancel' hpb, hab']
    have hsub : S.image (fun a => a / p) ⊆ Finset.range B := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, haS, rfl⟩
      rw [Finset.mem_range]
      have haA : a ∈ A := (Finset.mem_filter.mp haS).1
      have hpa : p ∣ a := (Finset.mem_filter.mp haS).2
      have ha_lt : a < B * p := lt_of_not_ge (fun hge => hno a haA hge hpa)
      have : p * (a / p) < p * B := by rw [Nat.mul_div_cancel' hpa, mul_comm]; exact ha_lt
      exact Nat.lt_of_mul_lt_mul_left this
    calc S.card = (S.image (fun a => a / p)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range B).card := Finset.card_le_card hsub
      _ = B := Finset.card_range B
  have hsum_le : ∑ a ∈ S, F / (a / p) ≤ B * F := by
    calc ∑ a ∈ S, F / (a / p) ≤ ∑ _a ∈ S, F := Finset.sum_le_sum (fun a _ => Nat.div_le_self F (a / p))
      _ = S.card * F := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ B * F := Nat.mul_le_mul_right F hcard_S
  have hp_le := Nat.le_of_dvd hsum_pos hp_dvd_sum
  omega

lemma c3_single_tail_coprime_giuga_sum {P : Finset ℕ} {Q : ℕ}
    (hP_prime : ∀ p ∈ P, p.Prime) (hQ : Q = ∏ p ∈ P, p) :
    Nat.Coprime (∑ p ∈ P, Q / p) Q := by
  rw [Nat.coprime_comm]
  have hcop_prod : Nat.Coprime (∏ p ∈ P, p) (∑ p ∈ P, Q / p) := by
    refine Nat.Coprime.prod_left ?_
    intro p hpP
    have hp : p.Prime := hP_prime p hpP
    rw [hp.coprime_iff_not_dvd]
    intro hdiv
    have hsum_split : ∑ q ∈ P, Q / q = Q / p + ∑ q ∈ P.erase p, Q / q :=
      (Finset.add_sum_erase P (fun q => Q / q) hpP).symm
    have hp_dvd_rest : p ∣ ∑ q ∈ P.erase p, Q / q := by
      apply Finset.dvd_sum
      intro q hq
      have hqP : q ∈ P := Finset.mem_of_mem_erase hq
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hQq : Q / q = ∏ r ∈ P.erase q, r := by
        have hmulQ : q * ∏ r ∈ P.erase q, r = Q := by
          rw [hQ]; exact Finset.mul_prod_erase P (fun r => r) hqP
        rw [← hmulQ, Nat.mul_div_cancel_left _ (hP_prime q hqP).pos]
      rw [hQq]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hqp.symm, hpP⟩)
    rw [hsum_split] at hdiv
    have hp_dvd_Qp : p ∣ Q / p := (Nat.dvd_add_left hp_dvd_rest).mp hdiv
    have hQp : Q / p = ∏ r ∈ P.erase p, r := by
      have hmulQ : p * ∏ r ∈ P.erase p, r = Q := by
        rw [hQ]; exact Finset.mul_prod_erase P (fun r => r) hpP
      rw [← hmulQ, Nat.mul_div_cancel_left _ hp.pos]
    rw [hQp, hp.prime.dvd_finsetProd_iff] at hp_dvd_Qp
    rcases hp_dvd_Qp with ⟨r, hr, hpr⟩
    have hrP : r ∈ P := Finset.mem_of_mem_erase hr
    have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp (hP_prime r hrP)).mp hpr).symm
  rwa [← hQ] at hcop_prod

lemma c4_far_tail_exists_K (C : ℝ) (hC : 0 < C) (K : ℕ) (hK : 2 ≤ K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
      A.card = Erdos295.k N → (∀ a ∈ A, N ≤ a) →
      ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1 →
      (N : ℝ) * ((∑ i ∈ Finset.range (Erdos295.k N), (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1) ≤ C →
      ∃ t ∈ A, K * (N + Erdos295.k N) ≤ t := by
  set C' : ℝ := 2 * C + 1
  have hC' : 0 < C' := by positivity
  obtain ⟨N₁, hN₁⟩ := c2_scale_exp_dominates_sqrt C' hC'
  set F : ℕ := Nat.ceil (6 * C)
  refine ⟨max N₁ (max (Nat.ceil (20 * C)) (max K (max (F * F) 4))), fun N hN A hcard hAN hsum hdef => ?_⟩
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_r1 : max (Nat.ceil (20 * C)) (max K (max (F * F) 4)) ≤ N := le_trans (le_max_right _ _) hN
  have hN_20C : 20 * C ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil (20 * C)) (by exact_mod_cast le_trans (le_max_left _ _) hN_r1)
  have hN_r2 : max K (max (F * F) 4) ≤ N := le_trans (le_max_right _ _) hN_r1
  have hN_K : K ≤ N := le_trans (le_max_left _ _) hN_r2
  have hN_r3 : max (F * F) 4 ≤ N := le_trans (le_max_right _ _) hN_r2
  have hN_F2 : F * F ≤ N := le_trans (le_max_left _ _) hN_r3
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN_r3
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  set k : ℕ := Erdos295.k N
  set R : ℕ := N + k
  have hrange := c2_range_bounds_of_defect hN2 hN_20C A hcard hAN hsum hdef
  have h2N_lt : 2 * N < R := hrange.1
  have hR_lt : R < 3 * N := hrange.2
  by_contra hno
  have hall_lt : ∀ t ∈ A, t < K * R := by
    intro t ht
    by_contra hge
    exact hno ⟨t, ht, Nat.le_of_not_lt hge⟩
  set I : Finset ℕ := Finset.Ico N R
  set M : Finset ℕ := I \ A
  set m : ℕ := M.card
  set T : Finset ℕ := A.filter (fun x => R ≤ x)
  have hT_eq : T = A \ I := by
    ext x
    simp only [T, I, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ico]
    constructor
    · rintro ⟨hxA, hxR⟩
      exact ⟨hxA, fun h => by omega⟩
    · rintro ⟨hxA, hxnotI⟩
      refine ⟨hxA, ?_⟩
      have hxN : N ≤ x := hAN x hxA
      by_contra hlt
      exact hxnotI ⟨hxN, Nat.lt_of_not_ge hlt⟩
  have hT_card : T.card = m := by
    rw [hT_eq]
    change (A \ I).card = (I \ A).card
    have h1 := Finset.card_sdiff_add_card_inter A I
    have h2 := Finset.card_sdiff_add_card_inter I A
    have hI_card : I.card = k := by
      simp only [I, R, Nat.card_Ico, add_tsub_cancel_left]
    rw [Finset.inter_comm] at h2
    omega
  set Δ : ℝ := (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hm_sq : (m : ℝ) ^ 2 ≤ 18 * C * (N : ℝ) := by
    have hms := c4_miss_card_sq_bound hN1 A hcard hAN hsum
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have h1 : (m : ℝ) * ((m : ℝ) + 1) ≤ 2 * (R : ℝ) ^ 2 * Δ := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (R : ℝ) ^ 2)).mp hms
      linarith
    have h2 : (m : ℝ) ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith
    have hΔ_le : Δ ≤ C / (N : ℝ) := (le_div_iff₀' hN_pos).mpr hdef
    have hR_le : (R : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (le_of_lt hR_lt)
    have hR2_le : (R : ℝ) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by nlinarith
    have h3 : 2 * (R : ℝ) ^ 2 * Δ ≤ 2 * (R : ℝ) ^ 2 * (C / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hΔ_le (by positivity)
    have h4 : 2 * (R : ℝ) ^ 2 * (C / (N : ℝ)) ≤ 2 * (9 * (N : ℝ) ^ 2) * (C / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : 2 * (9 * (N : ℝ) ^ 2) * (C / (N : ℝ)) = 18 * C * (N : ℝ) := by
      field_simp [hN_ne]
      ring
    linarith
  set T_near : Finset ℕ := T.filter (fun x => x < 2 * R)
  set T_far : Finset ℕ := T.filter (fun x => ¬ (x < 2 * R))
  have hT_far_eq : T_far = A.filter (fun b => 2 * R ≤ b) := by
    ext x
    simp only [T_far, T, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxA, _⟩, hx2⟩
      exact ⟨hxA, by omega⟩
    · rintro ⟨hxA, hx2⟩
      exact ⟨⟨hxA, by omega⟩, by omega⟩
  have hT_far_card : T_far.card ≤ F := by
    have hfar := c3_far_tail_card_bound (N := N) (k := k) (R := 2 * R) hN1 (by omega) A hcard hAN hsum
    rw [← hT_far_eq] at hfar
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
    have hdiff : (1 : ℝ) / (R : ℝ) - (1 : ℝ) / ((2 * R : ℕ) : ℝ) = 1 / (2 * (R : ℝ)) := by
      push_cast
      field_simp [hR_ne]
      ring
    rw [hdiff] at hfar
    have hΔ_le : Δ ≤ C / (N : ℝ) := (le_div_iff₀' hN_pos).mpr hdef
    have h1 : (T_far.card : ℝ) * (1 / (2 * (R : ℝ))) ≤ C / (N : ℝ) := le_trans hfar hΔ_le
    have h2 : (T_far.card : ℝ) ≤ 2 * (R : ℝ) * (C / (N : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ))
      have hsimp : (T_far.card : ℝ) * (1 / (2 * (R : ℝ))) * (2 * (R : ℝ)) = (T_far.card : ℝ) := by
        field_simp [hR_ne]
      linarith
    have hR_le : (R : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (le_of_lt hR_lt)
    have h3 : 2 * (R : ℝ) * (C / (N : ℝ)) ≤ 2 * (3 * (N : ℝ)) * (C / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : 2 * (3 * (N : ℝ)) * (C / (N : ℝ)) = 6 * C := by
      field_simp [hN_ne]
      ring
    have h5 : (T_far.card : ℝ) ≤ (F : ℝ) := le_trans (by linarith) (Nat.le_ceil (6 * C))
    exact_mod_cast h5
  have hT_prod : ∏ b ∈ T, b ≤ (6 * N) ^ m * (12 * N ^ 2) ^ F := by
    have hsplit : (∏ b ∈ T_near, b) * (∏ b ∈ T_far, b) = ∏ b ∈ T, b :=
      Finset.prod_filter_mul_prod_filter_not T (fun x => x < 2 * R) (fun x => x)
    have hnear_prod : ∏ b ∈ T_near, b ≤ (6 * N) ^ m := by
      calc ∏ b ∈ T_near, b
          ≤ ∏ _b ∈ T_near, (6 * N) := by
              refine Finset.prod_le_prod fun b hb => ?_
              have hlt : b < 2 * R := (Finset.mem_filter.mp hb).2
              omega
        _ = (6 * N) ^ T_near.card := Finset.prod_const _
        _ ≤ (6 * N) ^ m := by
              refine Nat.pow_le_pow_right (by omega) ?_
              rw [← hT_card]
              exact Finset.card_filter_le _ _
    have hfar_prod : ∏ b ∈ T_far, b ≤ (12 * N ^ 2) ^ F := by
      calc ∏ b ∈ T_far, b
          ≤ ∏ _b ∈ T_far, (12 * N ^ 2) := by
              refine Finset.prod_le_prod fun b hb => ?_
              have hbA : b ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
              have hlt : b < K * R := hall_lt b hbA
              have h1 : K * R ≤ N * (3 * N) := Nat.mul_le_mul hN_K (le_of_lt hR_lt)
              have h2 : N * (3 * N) ≤ 12 * N ^ 2 := by nlinarith
              omega
        _ = (12 * N ^ 2) ^ T_far.card := Finset.prod_const _
        _ ≤ (12 * N ^ 2) ^ F := Nat.pow_le_pow_right (by positivity) hT_far_card
    rw [← hsplit]
    exact Nat.mul_le_mul hnear_prod hfar_prod
  set P_all : Finset ℕ := (Finset.Ioc N (2 * N)).filter Nat.Prime
  set P : Finset ℕ := P_all.filter (fun p => p ∈ A)
  set P_miss : Finset ℕ := P_all.filter (fun p => p ∉ A)
  have hP_dvd : (∏ p ∈ P, p) ∣ ∏ b ∈ T, b := by
    refine c4_prime_prod_dvd_tail_prod_3p (R := R) ?_ hsum ?_ ?_ ?_ ?_
    · intro a ha
      have := hAN a ha
      omega
    · intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    · intro p hp
      have hpIoc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have := (Finset.mem_Ioc.mp hpIoc).1
      omega
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp
      have hpIoc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have := (Finset.mem_Ioc.mp hpIoc).1
      omega
  have hT_prod_pos : 0 < ∏ b ∈ T, b := by
    refine Finset.prod_pos fun b hb => ?_
    have hbA : b ∈ A := (Finset.mem_filter.mp hb).1
    have := hAN b hbA
    omega
  have hP_le_T : ∏ p ∈ P, p ≤ ∏ b ∈ T, b := Nat.le_of_dvd hT_prod_pos hP_dvd
  have hP_miss_sub : P_miss ⊆ M := by
    intro p hp
    have hp_all := (Finset.mem_filter.mp hp).1
    have hp_notA := (Finset.mem_filter.mp hp).2
    have hp_Ioc := (Finset.mem_filter.mp hp_all).1
    have hp1 : N < p := (Finset.mem_Ioc.mp hp_Ioc).1
    have hp2 : p ≤ 2 * N := (Finset.mem_Ioc.mp hp_Ioc).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp_notA⟩
  have hP_miss_prod : ∏ p ∈ P_miss, p ≤ (2 * N) ^ m := by
    calc ∏ p ∈ P_miss, p
        ≤ ∏ _p ∈ P_miss, (2 * N) := by
            refine Finset.prod_le_prod fun p hp => ?_
            have hp_Ioc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            exact (Finset.mem_Ioc.mp hp_Ioc).2
      _ = (2 * N) ^ P_miss.card := Finset.prod_const _
      _ ≤ (2 * N) ^ m := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hP_miss_sub)
  have hP_all_le : ∏ p ∈ P_all, p ≤ (12 * N ^ 2) ^ (m + F) := by
    have hsplit : (∏ p ∈ P, p) * (∏ p ∈ P_miss, p) = ∏ p ∈ P_all, p :=
      Finset.prod_filter_mul_prod_filter_not P_all (fun p => p ∈ A) (fun p => p)
    calc ∏ p ∈ P_all, p
        = (∏ p ∈ P, p) * (∏ p ∈ P_miss, p) := hsplit.symm
      _ ≤ ((6 * N) ^ m * (12 * N ^ 2) ^ F) * (2 * N) ^ m :=
            Nat.mul_le_mul (le_trans hP_le_T hT_prod) hP_miss_prod
      _ = ((6 * N) * (2 * N)) ^ m * (12 * N ^ 2) ^ F := by
            rw [mul_right_comm, ← mul_pow]
      _ = (12 * N ^ 2) ^ (m + F) := by
            have h12 : 6 * N * (2 * N) = 12 * N ^ 2 := by ring
            rw [h12, pow_add]
  have hcheb : 4 ^ (N / 3) ≤ (2 * N + 1) * (2 * N) ^ Nat.sqrt (2 * N) * (12 * N ^ 2) ^ (m + F) := by
    have hlow := c2_prime_prod_Ioc_lower N hN3
    exact le_trans hlow (Nat.mul_le_mul_left _ hP_all_le)
  have hchebR : (4 : ℝ) ^ (N / 3) ≤
      ((2 * N + 1 : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) ^ Nat.sqrt (2 * N) *
      ((12 * N ^ 2 : ℕ) : ℝ) ^ (m + F) := by
    exact_mod_cast hcheb
  have hmF_sq : ((m + F : ℕ) : ℝ) ^ 2 ≤ 18 * C' * (N : ℝ) := by
    have hF2R : (F : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : F ^ 2 ≤ N := by rw [sq]; exact hN_F2
      exact_mod_cast this
    push_cast
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    nlinarith [sq_nonneg ((m : ℝ) - (F : ℝ))]
  have hdom := hN₁ N hN_ge1 (m + F) hmF_sq
  have hpow_gt : (1 : ℝ) < (5 / 4 : ℝ) ^ N := by
    have h1 : (5 / 4 : ℝ) ^ 1 ≤ (5 / 4 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hN1
    linarith [pow_one (5 / 4 : ℝ)]
  have hX_pos : (0 : ℝ) <
      ((2 * N + 1 : ℕ) : ℝ) * ((2 * N : ℕ) : ℝ) ^ Nat.sqrt (2 * N) *
      ((12 * N ^ 2 : ℕ) : ℝ) ^ (m + F) := by
    positivity
  nlinarith

lemma c4_target_of_defect_energy_tendsto
    (h_energy : ∀ R : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
      A.card = Erdos295.k N → (∀ a ∈ A, N ≤ a) →
      ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1 →
      R ≤ (A.filter (fun a => 2 * (N + Erdos295.k N) ≤ a)).card +
          ((Finset.Ico N (N + Erdos295.k N) \ A).filter
            (fun n => 2 * n ≤ N + Erdos295.k N)).card) :
    Filter.atTop.Tendsto
      (fun (N : ℕ) => (Erdos295.k N : ℝ) - (Real.exp 1 - 1) * (N : ℝ)) Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set M : ℝ := max B 1
  have hM1 : 1 ≤ M := le_max_right B 1
  have hMB : B ≤ M := le_max_left B 1
  set R : ℕ := Nat.ceil (8 * M) + 10
  obtain ⟨N₁, hN₁⟩ := h_energy R
  refine ⟨max N₁ (max (Nat.ceil M + 10) 10), fun N hN => ?_⟩
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_rest : max (Nat.ceil M + 10) 10 ≤ N := le_trans (le_max_right _ _) hN
  have hN10 : 10 ≤ N := le_trans (le_max_right _ _) hN_rest
  have hN1 : 1 ≤ N := by omega
  have hNM : M ≤ (N : ℝ) := by
    have h1 : Nat.ceil M ≤ N := by
      have := le_trans (le_max_left _ _) hN_rest
      omega
    exact le_trans (Nat.le_ceil M) (by exact_mod_cast h1)
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  set k : ℕ := Erdos295.k N
  by_cases hk : 3 * N ≤ k
  · have hkR : 3 * (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  · have hk_lt : k < 3 * N := Nat.lt_of_not_ge hk
    obtain ⟨A, hcard, hAN, hsum⟩ := c2_exists_min_rep N hN1
    have hR := hN₁ N hN_ge1 A hcard hAN hsum
    set I : Finset ℕ := Finset.Ico N (N + k)
    set T_far : Finset ℕ := A.filter (fun a => 2 * (N + k) ≤ a)
    set M_deep : Finset ℕ := (I \ A).filter (fun n => 2 * n ≤ N + k)
    have hNk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
    have hsum_eq : ∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ) =
        ∑ m ∈ I, (1 : ℝ) / (m : ℝ) := by
      have h := Finset.sum_Ico_eq_sum_range (fun m : ℕ => (1 : ℝ) / (m : ℝ)) N (N + k)
      rw [add_tsub_cancel_left] at h
      exact h.symm
    have hdef_id := c2_exact_defect_identity (N := N) (k := k) A hcard hsum
    rw [← hsum_eq] at hdef_id
    set Δ : ℝ := (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1
    have hmiss_lb : (M_deep.card : ℝ) * (1 / (2 * ((N + k : ℕ) : ℝ))) ≤
        ∑ a ∈ I \ A, ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) := by
      calc (M_deep.card : ℝ) * (1 / (2 * ((N + k : ℕ) : ℝ)))
          = ∑ _a ∈ M_deep, (1 / (2 * ((N + k : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ M_deep, ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have haI : a ∈ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1
              have ha_pos : (0 : ℝ) < (a : ℝ) := by
                have := (Finset.mem_Ico.mp haI).1
                have : 0 < a := by omega
                positivity
              have h2a : (2 : ℝ) * (a : ℝ) ≤ ((N + k : ℕ) : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp ha).2
              have h1 : (2 : ℝ) / ((N + k : ℕ) : ℝ) ≤ 1 / (a : ℝ) := by
                rw [div_le_div_iff₀ hNk_pos ha_pos]
                linarith
              have h1' : 2 * ((1 : ℝ) / ((N + k : ℕ) : ℝ)) ≤ 1 / (a : ℝ) := by
                have : 2 * ((1 : ℝ) / ((N + k : ℕ) : ℝ)) = (2 : ℝ) / ((N + k : ℕ) : ℝ) := by ring
                linarith
              have h2 : (1 : ℝ) / (2 * ((N + k : ℕ) : ℝ)) ≤ (1 : ℝ) / ((N + k : ℕ) : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) hNk_pos]
                linarith
              linarith
        _ ≤ ∑ a ∈ I \ A, ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((N + k : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
              intro a ha _
              have haI : a ∈ I := (Finset.mem_sdiff.mp ha).1
              have ha1 : N ≤ a := (Finset.mem_Ico.mp haI).1
              have ha2 : a < N + k := (Finset.mem_Ico.mp haI).2
              have ha_pos : (0 : ℝ) < (a : ℝ) := by
                have : 0 < a := by omega
                positivity
              have ha_le : (a : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast (le_of_lt ha2)
              have : (1 : ℝ) / ((N + k : ℕ) : ℝ) ≤ (1 : ℝ) / (a : ℝ) :=
                one_div_le_one_div_of_le ha_pos ha_le
              linarith
    have hextra_lb : (T_far.card : ℝ) * (1 / (2 * ((N + k : ℕ) : ℝ))) ≤
        ∑ b ∈ A \ I, ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ)) := by
      have hsub : T_far ⊆ A \ I := by
        intro b hb
        have hbA : b ∈ A := (Finset.mem_filter.mp hb).1
        have hb2 : 2 * (N + k) ≤ b := (Finset.mem_filter.mp hb).2
        refine Finset.mem_sdiff.mpr ⟨hbA, ?_⟩
        intro hbI
        have := (Finset.mem_Ico.mp hbI).2
        omega
      calc (T_far.card : ℝ) * (1 / (2 * ((N + k : ℕ) : ℝ)))
          = ∑ _b ∈ T_far, (1 / (2 * ((N + k : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ T_far, ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ)) := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hb2 : 2 * ((N + k : ℕ) : ℝ) ≤ (b : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp hb).2
              have h1 : (1 : ℝ) / (b : ℝ) ≤ 1 / (2 * ((N + k : ℕ) : ℝ)) :=
                one_div_le_one_div_of_le (by positivity) hb2
              have h2 : (1 : ℝ) / ((N + k : ℕ) : ℝ) - 1 / (2 * ((N + k : ℕ) : ℝ)) =
                  1 / (2 * ((N + k : ℕ) : ℝ)) := by field_simp; ring
              linarith
        _ ≤ ∑ b ∈ A \ I, ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
              intro b hb _
              have hbA : b ∈ A := (Finset.mem_sdiff.mp hb).1
              have hbnotI : b ∉ I := (Finset.mem_sdiff.mp hb).2
              have hbN : N ≤ b := hAN b hbA
              have hb_ge : N + k ≤ b := by
                by_contra hlt
                exact hbnotI (Finset.mem_Ico.mpr ⟨hbN, Nat.lt_of_not_ge hlt⟩)
              have hb_geR : ((N + k : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge
              have : (1 : ℝ) / (b : ℝ) ≤ (1 : ℝ) / ((N + k : ℕ) : ℝ) :=
                one_div_le_one_div_of_le hNk_pos hb_geR
              linarith
    have hR_real : (R : ℝ) ≤ (T_far.card : ℝ) + (M_deep.card : ℝ) := by
      exact_mod_cast hR
    have hΔ_lb : (R : ℝ) / (2 * ((N + k : ℕ) : ℝ)) ≤ Δ := by
      have h1 : ((T_far.card : ℝ) + (M_deep.card : ℝ)) * (1 / (2 * ((N + k : ℕ) : ℝ))) ≤ Δ := by
        rw [hdef_id]; linarith
      have h2 : (R : ℝ) * (1 / (2 * ((N + k : ℕ) : ℝ))) ≤
          ((T_far.card : ℝ) + (M_deep.card : ℝ)) * (1 / (2 * ((N + k : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hR_real (by positivity)
      have h3 : (R : ℝ) / (2 * ((N + k : ℕ) : ℝ)) = (R : ℝ) * (1 / (2 * ((N + k : ℕ) : ℝ))) := by
        ring
      linarith
    have hNk_ub : ((N + k : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
      have : N + k ≤ 4 * N := by omega
      exact_mod_cast this
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hΔ_lb2 : (R : ℝ) / (8 * (N : ℝ)) ≤ Δ := by
      have h1 : (R : ℝ) / (8 * (N : ℝ)) ≤ (R : ℝ) / (2 * ((N + k : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hR0 : (0 : ℝ) ≤ (R : ℝ) := by positivity
        nlinarith
      linarith
    have hNΔ : M + 1 ≤ (N : ℝ) * Δ := by
      have hR_ge : 8 * M + 8 ≤ (R : ℝ) := by
        have h1 : 8 * M ≤ (Nat.ceil (8 * M) : ℝ) := Nat.le_ceil (8 * M)
        have h2 : (R : ℝ) = (Nat.ceil (8 * M) : ℝ) + 10 := by push_cast [R]; ring
        linarith
      have hmul : (R : ℝ) ≤ 8 * (N : ℝ) * Δ := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (N : ℝ))).mp hΔ_lb2
        linarith
      linarith
    have hΔ_nonneg : 0 ≤ Δ := le_trans (by positivity) hΔ_lb2
    have hN_half : (9 / 10 : ℝ) * (N : ℝ) ≤ (N : ℝ) - 1 / 2 := by
      have hN10R : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      linarith
    have hexcess := c2_excess_of_defect (N := N) (k := k) hN1
    have hprod : ((9 / 10 : ℝ) * (N : ℝ)) * (2 : ℝ) * Δ ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 * Δ := by
      have h1 : ((9 / 10 : ℝ) * (N : ℝ)) * (2 : ℝ) ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 := by
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 hΔ_nonneg
    nlinarith

lemma c5_target_of_bounded_defect_contradiction
    (h_no_bdd : ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A : Finset ℕ, A.card = Erdos295.k N → (∀ a ∈ A, N ≤ a) →
        ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1 →
        C < (N : ℝ) * ((∑ i ∈ Finset.range (Erdos295.k N), (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1)) :
    Filter.Tendsto (fun N : ℕ => ((Erdos295.k N : ℝ) - (Real.exp 1 - 1) * (N : ℝ)))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set C : ℝ := max B 0 + 2
  have hCpos : 0 < C := by
    have : (0 : ℝ) ≤ max B 0 := le_max_right B 0
    linarith
  rcases h_no_bdd C hCpos with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 1, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_right N₁ 1) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left N₁ 1) hN
  rcases c2_exists_min_rep N hN1 with ⟨A, hcard, hAN, hsum⟩
  set Δ : ℝ := (∑ i ∈ Finset.range (Erdos295.k N), (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1
  have hCΔ : C < (N : ℝ) * Δ := hN₁ N hNN₁ A hcard hAN hsum
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hΔpos : 0 < Δ := by
    by_contra hle
    push_neg at hle
    have : (N : ℝ) * Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hNpos) hle
    linarith
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hcoeff : (N : ℝ) ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 := by
    have h1 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 / 2 := by linarith
    have h2 : (N : ℝ) / 2 * 2 ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 :=
      mul_le_mul h1 (le_of_lt hexp_gt) (by norm_num) (by linarith)
    linarith
  have hmul : (N : ℝ) * Δ ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 * Δ :=
    mul_le_mul_of_nonneg_right hcoeff (le_of_lt hΔpos)
  have hex := c2_excess_of_defect (k := Erdos295.k N) hN1
  have hB : B ≤ max B 0 := le_max_left B 0
  linarith

lemma c5_defect_ge_of_far_tail_K {N k K t : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    (A : Finset ℕ) (hcard : A.card = k) (hAN : ∀ a ∈ A, N ≤ a)
    (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1) (htA : t ∈ A) (ht : K * (N + k) ≤ t) :
    ((K : ℝ) - 1) / ((K : ℝ) * ((N + k : ℕ) : ℝ)) ≤
      (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1 := by
  have hbase := c3_defect_ge_extra_sum hN A hcard hsum
  have hNk_pos : 0 < N + k := by omega
  have ht_gt : N + k < t := by
    have : 2 * (N + k) ≤ K * (N + k) := Nat.mul_le_mul_right (N + k) hK
    omega
  have ht_mem : t ∈ A \ Finset.Ico N (N + k) := by
    rw [Finset.mem_sdiff, Finset.mem_Ico]
    exact ⟨htA, fun h => by omega⟩
  have hterm_nonneg : ∀ b ∈ A \ Finset.Ico N (N + k),
      (0 : ℝ) ≤ (1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ) := by
    intro b hb
    rw [Finset.mem_sdiff, Finset.mem_Ico] at hb
    have hbN : N ≤ b := hAN b hb.1
    have hb_ge : N + k ≤ b := by omega
    have h1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast hNk_pos
    have h2 : ((N + k : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge
    have h3 : (1 : ℝ) / (b : ℝ) ≤ (1 : ℝ) / ((N + k : ℕ) : ℝ) :=
      one_div_le_one_div_of_le h1 h2
    linarith
  have hsingle : (1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (t : ℝ) ≤
      ∑ b ∈ A \ Finset.Ico N (N + k), ((1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / (b : ℝ)) :=
    Finset.single_le_sum hterm_nonneg ht_mem
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hNk_rpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast hNk_pos
  have ht_le : (1 : ℝ) / (t : ℝ) ≤ (1 : ℝ) / ((K : ℝ) * ((N + k : ℕ) : ℝ)) := by
    apply one_div_le_one_div_of_le (mul_pos hK_pos hNk_rpos)
    exact_mod_cast ht
  have hrewrite : ((K : ℝ) - 1) / ((K : ℝ) * ((N + k : ℕ) : ℝ)) =
      (1 : ℝ) / ((N + k : ℕ) : ℝ) - (1 : ℝ) / ((K : ℝ) * ((N + k : ℕ) : ℝ)) := by
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
    have hNkne : ((N + k : ℕ) : ℝ) ≠ 0 := ne_of_gt hNk_rpos
    field_simp
  linarith

lemma c5_erdos295_excess_ge_tenth :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 / 10 : ℝ) ≤ (Erdos295.k N : ℝ) - (Real.exp 1 - 1) * (N : ℝ) := by
  rcases c4_far_tail_exists_K (C := 10) (by norm_num) (K := 100) (by norm_num) with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 1000, ?_⟩
  intro N hN
  have hN1000 : 1000 ≤ N := le_trans (le_max_right N₁ 1000) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left N₁ 1000) hN
  have hN1 : 1 ≤ N := by omega
  set k := Erdos295.k N
  set Δ : ℝ := (∑ i ∈ Finset.range k, (1 : ℝ) / ((N + i : ℕ) : ℝ)) - 1
  have hex := c2_excess_of_defect (N := N) (k := k) hN1
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hN_ge : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  by_cases hdef : (N : ℝ) * Δ ≤ 10
  · rcases c2_exists_min_rep N hN1 with ⟨A, hcard, hAN, hsum⟩
    rcases hN₁ N hNN₁ A hcard hAN hsum hdef with ⟨t, htA, ht⟩
    have hΔ_lo : ((100 : ℝ) - 1) / ((100 : ℝ) * ((N + k : ℕ) : ℝ)) ≤ Δ :=
      c5_defect_ge_of_far_tail_K hN1 (by norm_num) A hcard hAN hsum htA ht
    have hNk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by
      have : 0 < N + k := by omega
      exact_mod_cast this
    have hlog : Real.log ((N + k : ℕ) : ℝ) - Real.log (N : ℝ) ≤ 1 + 10 / (N : ℝ) := by
      have h1 := c2_harmonic_lower_log N k hN1
      have h2 : Δ ≤ 10 / (N : ℝ) := (le_div_iff₀' hN_pos).mpr hdef
      linarith
    have hNk_ub : ((N + k : ℕ) : ℝ) ≤ (N : ℝ) * Real.exp 1 * Real.exp (10 / (N : ℝ)) := by
      have hlog_div : Real.log (((N + k : ℕ) : ℝ) / (N : ℝ)) ≤ 1 + 10 / (N : ℝ) := by
        rw [Real.log_div (ne_of_gt hNk_pos) (ne_of_gt hN_pos)]
        exact hlog
      have hexp_le : ((N + k : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp (1 + 10 / (N : ℝ)) := by
        calc ((N + k : ℕ) : ℝ) / (N : ℝ)
            = Real.exp (Real.log (((N + k : ℕ) : ℝ) / (N : ℝ))) :=
              (Real.exp_log (div_pos hNk_pos hN_pos)).symm
          _ ≤ Real.exp (1 + 10 / (N : ℝ)) := Real.exp_le_exp.mpr hlog_div
      rw [Real.exp_add] at hexp_le
      have hmul := (div_le_iff₀ hN_pos).mp hexp_le
      linarith
    have h_inv_exp : (99 / 100 : ℝ) ≤ Real.exp (-(10 / (N : ℝ))) := by
      have h1 : 10 / (N : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hN_pos (by norm_num)]
        linarith
      have h2 := Real.add_one_le_exp (-(10 / (N : ℝ)))
      linarith
    have hratio : (99 / 100 : ℝ) ≤ (N : ℝ) * Real.exp 1 / ((N + k : ℕ) : ℝ) := by
      rw [le_div_iff₀ hNk_pos]
      have h1 : (99 / 100 : ℝ) * ((N + k : ℕ) : ℝ) ≤
          Real.exp (-(10 / (N : ℝ))) * ((N : ℝ) * Real.exp 1 * Real.exp (10 / (N : ℝ))) :=
        mul_le_mul h_inv_exp hNk_ub (le_of_lt hNk_pos) (le_of_lt (Real.exp_pos _))
      have hcancel : Real.exp (-(10 / (N : ℝ))) * ((N : ℝ) * Real.exp 1 * Real.exp (10 / (N : ℝ))) =
          (N : ℝ) * Real.exp 1 := by
        rw [show Real.exp (-(10 / (N : ℝ))) * ((N : ℝ) * Real.exp 1 * Real.exp (10 / (N : ℝ))) =
            (N : ℝ) * Real.exp 1 * (Real.exp (-(10 / (N : ℝ))) * Real.exp (10 / (N : ℝ))) by ring]
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have hNhalf : (999 / 1000 : ℝ) * (N : ℝ) ≤ (N : ℝ) - 1 / 2 := by linarith
    have hNhalf_nonneg : (0 : ℝ) ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 :=
      mul_nonneg (by linarith) (le_of_lt (Real.exp_pos 1))
    have hprod1 : (999 / 1000 : ℝ) * (99 / 100 : ℝ) * (99 / 100 : ℝ) ≤
        ((N : ℝ) - 1 / 2) * Real.exp 1 * Δ := by
      have hΔ_nonneg : (0 : ℝ) ≤ ((100 : ℝ) - 1) / ((100 : ℝ) * ((N + k : ℕ) : ℝ)) := by positivity
      have hstep1 : ((N : ℝ) - 1 / 2) * Real.exp 1 * (((100 : ℝ) - 1) / ((100 : ℝ) * ((N + k : ℕ) : ℝ))) ≤
          ((N : ℝ) - 1 / 2) * Real.exp 1 * Δ :=
        mul_le_mul_of_nonneg_left hΔ_lo hNhalf_nonneg
      have hstep2 : (999 / 1000 : ℝ) * (N : ℝ) * Real.exp 1 *
            (((100 : ℝ) - 1) / ((100 : ℝ) * ((N + k : ℕ) : ℝ))) ≤
          ((N : ℝ) - 1 / 2) * Real.exp 1 * (((100 : ℝ) - 1) / ((100 : ℝ) * ((N + k : ℕ) : ℝ))) := by
        have h' : (999 / 1000 : ℝ) * (N : ℝ) * Real.exp 1 ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hNhalf (le_of_lt (Real.exp_pos 1))
        exact mul_le_mul_of_nonneg_right h' hΔ_nonneg
      have hstep3 : (999 / 1000 : ℝ) * (N : ℝ) * Real.exp 1 *
            (((100 : ℝ) - 1) / ((100 : ℝ) * ((N + k : ℕ) : ℝ))) =
          (999 / 1000 : ℝ) * (99 / 100 : ℝ) * ((N : ℝ) * Real.exp 1 / ((N + k : ℕ) : ℝ)) := by
        ring
      have hstep4 : (999 / 1000 : ℝ) * (99 / 100 : ℝ) * (99 / 100 : ℝ) ≤
          (999 / 1000 : ℝ) * (99 / 100 : ℝ) * ((N : ℝ) * Real.exp 1 / ((N + k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by norm_num)
      linarith
    linarith
  · have hdef' : 10 < (N : ℝ) * Δ := lt_of_not_ge hdef
    have hΔ_pos : 0 < Δ := by
      by_contra hle
      have hle' : Δ ≤ 0 := le_of_not_gt hle
      have : (N : ℝ) * Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_pos) hle'
      linarith
    have hcoeff : (N : ℝ) ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 := by
      have h1 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 / 2 := by linarith
      have h2 : (N : ℝ) / 2 * 2 ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 :=
        mul_le_mul h1 (le_of_lt hexp_gt) (by norm_num) (by linarith)
      linarith
    have hmul : (N : ℝ) * Δ ≤ ((N : ℝ) - 1 / 2) * Real.exp 1 * Δ :=
      mul_le_mul_of_nonneg_right hcoeff (le_of_lt hΔ_pos)
    linarith

lemma c5_single_far_tail_quotient_coprime
    {A : Finset ℕ} {b : ℕ} (hbA : b ∈ A) (hpos : ∀ a ∈ A, 0 < a)
    (hsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1) :
    b ∣ (A.erase b).lcm id ∧
    ∀ p ∈ A.erase b, p.Prime → (∀ a ∈ A.erase b, p ∣ a → a = p) →
      p ∣ b ∧ ¬ p ∣ ((A.erase b).lcm id / b) := by
  set S := A.erase b
  set L := S.lcm id
  have hbpos : 0 < b := hpos b hbA
  have hSpos : ∀ a ∈ S, 0 < a := fun a ha => hpos a (Finset.mem_of_mem_erase ha)
  have hLne : L ≠ 0 := by
    intro h0
    have : ∃ a ∈ S, a = 0 := by
      simpa [L, Finset.lcm_eq_zero_iff] using h0
    rcases this with ⟨a, haS, rfl⟩
    exact Nat.ne_of_gt (hSpos 0 haS) rfl
  have hL_div : ∀ a ∈ S, (L : ℝ) / (a : ℝ) = ((L / a : ℕ) : ℝ) := by
    intro a ha
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hSpos a ha))
    have hdvd : a ∣ L := Finset.dvd_lcm ha
    rw [div_eq_iff ha_ne]
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  have hsplit : (1 : ℝ) / (b : ℝ) + ∑ a ∈ S, (1 : ℝ) / (a : ℝ) = 1 := by
    simpa [S] using (Finset.add_sum_erase A (fun a => (1 : ℝ) / (a : ℝ)) hbA).trans hsum
  have hmulL : (L : ℝ) / (b : ℝ) + ((∑ a ∈ S, L / a : ℕ) : ℝ) = (L : ℝ) := by
    have h1 := congrArg (fun x : ℝ => (L : ℝ) * x) hsplit
    simp only [mul_add, mul_one, mul_one_div, Finset.mul_sum] at h1
    rw [Finset.sum_congr rfl hL_div, ← Nat.cast_sum] at h1
    exact h1
  set T := ∑ a ∈ S, L / a
  have hTL : T < L := by
    have hLpos : 0 < L := Nat.pos_of_ne_zero hLne
    have hpos_div : (0 : ℝ) < (L : ℝ) / (b : ℝ) := by positivity
    have : (T : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  set u := L - T
  have hub_real : ((u * b : ℕ) : ℝ) = (L : ℝ) := by
    have hu_real : (u : ℝ) = (L : ℝ) - (T : ℝ) := Nat.cast_sub (le_of_lt hTL)
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hbpos)
    have hdiv : (u : ℝ) = (L : ℝ) / (b : ℝ) := by linarith
    rw [Nat.cast_mul, hdiv, div_mul_cancel₀ _ hb_ne]
  have hub : u * b = L := Nat.cast_injective hub_real
  have hbL : b ∣ L := ⟨u, by rw [mul_comm]; exact hub.symm⟩
  have hLdivb : L / b = u := by
    rw [← hub, Nat.mul_div_cancel _ hbpos]
  refine ⟨hbL, ?_⟩
  intro p hpS hp huniq
  have hpL : p ∣ L := Finset.dvd_lcm hpS
  have hp2_not_dvd_L : ¬ p ^ 2 ∣ L := by
    intro hp2
    have h_ex : ∀ (F : Finset ℕ), (∀ a ∈ F, 0 < a) → p ^ 2 ∣ F.lcm id → ∃ a ∈ F, p ^ 2 ∣ a := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _ h
        simp only [Finset.lcm_empty] at h
        have hle : p ^ 2 ≤ 1 := Nat.le_of_dvd Nat.one_pos h
        have hp2_ge : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
        omega
      | @insert x s _ ih =>
        intro hFpos h
        rw [Finset.lcm_insert] at h
        have hxpos : 0 < x := hFpos x (Finset.mem_insert_self x s)
        have hspos : ∀ a ∈ s, 0 < a := fun a ha => hFpos a (Finset.mem_insert_of_mem ha)
        have hsne : s.lcm id ≠ 0 := by
          intro h0
          have : ∃ a ∈ s, a = 0 := by simpa [Finset.lcm_eq_zero_iff] using h0
          rcases this with ⟨a, has, rfl⟩
          exact Nat.ne_of_gt (hspos 0 has) rfl
        have hfac : 2 ≤ (Nat.lcm x (s.lcm id)).factorization p :=
          (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (Nat.ne_of_gt hxpos) hsne)).mp h
        rw [Nat.factorization_lcm (Nat.ne_of_gt hxpos) hsne, Finsupp.sup_apply] at hfac
        rcases le_sup_iff.mp hfac with h1 | h2
        · exact ⟨x, Finset.mem_insert_self x s,
            (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hxpos)).mpr h1⟩
        · rcases ih hspos ((hp.pow_dvd_iff_le_factorization hsne).mpr h2) with ⟨a, has, ha⟩
          exact ⟨a, Finset.mem_insert_of_mem has, ha⟩
    rcases h_ex S hSpos hp2 with ⟨a, haS, ha⟩
    have hpa : p ∣ a := dvd_trans ⟨p, by ring⟩ ha
    have hap : a = p := huniq a haS hpa
    rw [hap] at ha
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos ha
    nlinarith [hp.two_le]
  have hp_not_dvd_Lp : ¬ p ∣ L / p := by
    intro h
    rcases h with ⟨k, hk⟩
    apply hp2_not_dvd_L
    refine ⟨k, ?_⟩
    have h1 : (L / p) * p = L := Nat.div_mul_cancel hpL
    rw [hk] at h1
    linarith
  have hp_dvd_rest : p ∣ ∑ a ∈ S.erase p, L / a := by
    apply Finset.dvd_sum
    intro a ha
    have haS : a ∈ S := Finset.mem_of_mem_erase ha
    have hap : a ≠ p := (Finset.mem_erase.mp ha).1
    have haL : a ∣ L := Finset.dvd_lcm haS
    have hmul : p ∣ (L / a) * a := by
      rw [Nat.div_mul_cancel haL]
      exact hpL
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact h1
    · exact absurd (huniq a haS h2) hap
  have hT_split : L / p + ∑ a ∈ S.erase p, L / a = T :=
    Finset.add_sum_erase S (fun a => L / a) hpS
  have hp_not_dvd_u : ¬ p ∣ u := by
    intro hpu
    apply hp_not_dvd_Lp
    rcases hpL with ⟨kL, hkL⟩
    rcases hpu with ⟨ku, hku⟩
    rcases hp_dvd_rest with ⟨kr, hkr⟩
    have hsum_eq : u + (L / p + ∑ a ∈ S.erase p, L / a) = L := by
      rw [hT_split]
      exact Nat.sub_add_cancel (le_of_lt hTL)
    have hle_mul : p * (ku + kr) ≤ p * kL := by
      calc p * (ku + kr)
          = p * ku + p * kr := by ring
        _ = u + ∑ a ∈ S.erase p, L / a := by rw [← hku, ← hkr]
        _ ≤ u + (L / p + ∑ a ∈ S.erase p, L / a) := Nat.add_le_add_left (Nat.le_add_left _ _) _
        _ = L := hsum_eq
        _ = p * kL := hkL
    have hle1 : ku + kr ≤ kL := Nat.le_of_mul_le_mul_left hle_mul hp.pos
    refine ⟨kL - (ku + kr), ?_⟩
    have hdist : p * (kL - (ku + kr)) + (u + ∑ a ∈ S.erase p, L / a) = L := by
      calc p * (kL - (ku + kr)) + (u + ∑ a ∈ S.erase p, L / a)
          = p * (kL - (ku + kr)) + (p * ku + p * kr) := by rw [hku, hkr]
        _ = p * (kL - (ku + kr) + (ku + kr)) := by ring
        _ = p * kL := by rw [Nat.sub_add_cancel hle1]
        _ = L := hkL.symm
    have hsum_eq' : L / p + (u + ∑ a ∈ S.erase p, L / a) = L := by
      linarith [hsum_eq]
    exact Nat.add_right_cancel (hsum_eq'.trans hdist.symm)
  rw [hLdivb]
  refine ⟨?_, hp_not_dvd_u⟩
  rcases hp.dvd_mul.mp (hub ▸ hpL) with h1 | h2
  · exact absurd h1 hp_not_dvd_u
  · exact h2

lemma c5_log_div_sub_two_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    (2 / 3 : ℝ) * x ^ 3 ≤ Real.log (1 + x) - Real.log (1 - x) - 2 * x ∧
    Real.log (1 + x) - Real.log (1 - x) - 2 * x ≤ (32 / 45 : ℝ) * x ^ 3 := by
  have hderiv_log : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => Real.log (1 + u) - Real.log (1 - u) - 2 * u)
        (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 / 4 := le_trans ht.2 hx1
    have h1p : (1 : ℝ) + t ≠ 0 := by linarith
    have h1m : (1 : ℝ) - t ≠ 0 := by linarith
    have h1sq : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith
    have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have := (hasDerivAt_id t).const_add (1 : ℝ)
      simpa using this.log h1p
    have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((-1) / (1 - t)) t := by
      have := ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1m
      simpa using this
    have h3 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hcomb := (h1.sub h2).sub h3
    convert hcomb using 1
    field_simp [h1p, h1m, h1sq]
    ring
  constructor
  · set f : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u - (2 / 3 : ℝ) * u ^ 3
    have hf0 : f 0 = 0 := by simp [f]
    have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt f (2 * t ^ 2 / (1 - t ^ 2) - 2 * t ^ 2) t := by
      intro t ht
      have h := (hderiv_log t ht).sub ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))
      have hval : 2 * t ^ 2 / (1 - t ^ 2) - 2 / 3 * ((3 : ℕ) * t ^ (3 - 1)) =
          2 * t ^ 2 / (1 - t ^ 2) - 2 * t ^ 2 := by
        push_cast; ring
      rw [hval] at h
      exact h
    have hf_cont : ContinuousOn f (Set.Icc 0 x) := fun t ht =>
      (hf_deriv t ht).continuousAt.continuousWithinAt
    have hf_mono : MonotoneOn f (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hf_cont
      · intro t ht
        exact (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_icc : t ∈ Set.Icc 0 x := interior_subset ht
        have ht1 : t ≤ 1 / 4 := le_trans ht_icc.2 hx1
        rw [(hf_deriv t ht_icc).deriv]
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht_icc.1]
        have hrew : 2 * t ^ 2 / (1 - t ^ 2) - 2 * t ^ 2 = 2 * t ^ 4 / (1 - t ^ 2) := by
          field_simp [ne_of_gt hden]
          ring
        rw [hrew]
        positivity
    have hle := hf_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rw [hf0] at hle
    dsimp [f] at hle
    linarith
  · set g : ℝ → ℝ := fun u => (32 / 45 : ℝ) * u ^ 3 - (Real.log (1 + u) - Real.log (1 - u) - 2 * u)
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt g ((32 / 15 : ℝ) * t ^ 2 - 2 * t ^ 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h := ((hasDerivAt_pow 3 t).const_mul (32 / 45 : ℝ)).sub (hderiv_log t ht)
      have hval : 32 / 45 * ((3 : ℕ) * t ^ (3 - 1)) - 2 * t ^ 2 / (1 - t ^ 2) =
          (32 / 15 : ℝ) * t ^ 2 - 2 * t ^ 2 / (1 - t ^ 2) := by
        push_cast; ring
      rw [hval] at h
      exact h
    have hg_cont : ContinuousOn g (Set.Icc 0 x) := fun t ht =>
      (hg_deriv t ht).continuousAt.continuousWithinAt
    have hg_mono : MonotoneOn g (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hg_cont
      · intro t ht
        exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht_icc : t ∈ Set.Icc 0 x := interior_subset ht
        have ht1 : t ≤ 1 / 4 := le_trans ht_icc.2 hx1
        rw [(hg_deriv t ht_icc).deriv]
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht_icc.1]
        have hrew : (32 / 15 : ℝ) * t ^ 2 - 2 * t ^ 2 / (1 - t ^ 2) =
            2 * t ^ 2 * (1 / 15 - 16 / 15 * t ^ 2) / (1 - t ^ 2) := by
          field_simp [ne_of_gt hden]
          ring
        rw [hrew]
        have hnum : 0 ≤ 1 / 15 - 16 / 15 * t ^ 2 := by nlinarith [ht_icc.1]
        positivity
    have hle := hg_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rw [hg0] at hle
    dsimp [g] at hle
    linarith

lemma c5_toy_single_tail_b_ge_quartic :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m b : ℕ,
      N + m ≤ b →
      (∑ i ∈ Finset.range m, (1 : ℝ) / ((N + i : ℕ) : ℝ)) + (1 : ℝ) / (b : ℝ) = 1 →
      10 * (2 * N - 1) ^ 4 ≤ b := by
  rcases c2_scale_exp_dominates_sqrt (C := 1) (by norm_num) with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 20 + 1, ?_⟩
  intro N hN m b hb hsum
  have hN20 : 20 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hb_pos : 0 < b := by omega
  have hlog_ge : (9 / 10 : ℝ) ≤ Real.log (((N + m : ℕ) : ℝ) - 1 / 2) - Real.log ((N : ℝ) - 1 / 2) := by
    have hH := c6_harmonic_sum_le_log_half N m hN1
    have hb_ge20 : (20 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 20 ≤ b)
    have h1b : (1 : ℝ) / (b : ℝ) ≤ (1 / 20 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hb_ge20
    linarith
  have hNm_ge : 2 * N ≤ N + m := by
    have hNhalf : (0 : ℝ) < (N : ℝ) - 1 / 2 := by
      have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
      linarith
    have hNmhalf : (0 : ℝ) < ((N + m : ℕ) : ℝ) - 1 / 2 := by
      have : (20 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ N + m)
      linarith
    rw [← Real.log_div (ne_of_gt hNmhalf) (ne_of_gt hNhalf)] at hlog_ge
    have hexp_le : Real.exp (9 / 10 : ℝ) ≤ (((N + m : ℕ) : ℝ) - 1 / 2) / ((N : ℝ) - 1 / 2) := by
      calc Real.exp (9 / 10 : ℝ)
          ≤ Real.exp (Real.log ((((N + m : ℕ) : ℝ) - 1 / 2) / ((N : ℝ) - 1 / 2))) :=
            Real.exp_le_exp.mpr hlog_ge
        _ = (((N + m : ℕ) : ℝ) - 1 / 2) / ((N : ℝ) - 1 / 2) :=
            Real.exp_log (div_pos hNmhalf hNhalf)
    have hexp910 : (21 / 10 : ℝ) ≤ Real.exp (9 / 10 : ℝ) := by
      have h1 := Real.add_one_le_exp (9 / 20 : ℝ)
      have h2 : Real.exp (9 / 10 : ℝ) = Real.exp (9 / 20 : ℝ) * Real.exp (9 / 20 : ℝ) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (9 / 20 : ℝ)]
    have hratio : (21 / 10 : ℝ) * ((N : ℝ) - 1 / 2) ≤ ((N + m : ℕ) : ℝ) - 1 / 2 :=
      (le_div_iff₀ hNhalf).mp (le_trans hexp910 hexp_le)
    have hN_r : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
    have hreal : ((2 * N : ℕ) : ℝ) ≤ ((N + m : ℕ) : ℝ) := by
      push_cast at hratio ⊢
      linarith
    exact_mod_cast hreal
  set S : Finset ℕ := Finset.Ico N (N + m)
  set A : Finset ℕ := insert b S
  have hb_not_S : b ∉ S := by
    simp only [S, Finset.mem_Ico]
    omega
  have hA_erase : A.erase b = S := Finset.erase_insert hb_not_S
  have hA_pos : ∀ a ∈ A, 0 < a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haS
    · exact hb_pos
    · simp only [S, Finset.mem_Ico] at haS; omega
  have hS_sum : ∑ a ∈ S, (1 : ℝ) / (a : ℝ) = ∑ i ∈ Finset.range m, (1 : ℝ) / ((N + i : ℕ) : ℝ) := by
    dsimp [S]
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
  have hA_sum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = 1 := by
    dsimp [A]
    rw [Finset.sum_insert hb_not_S, hS_sum]
    linarith
  have hquot := c5_single_far_tail_quotient_coprime (Finset.mem_insert_self b S) hA_pos hA_sum
  rw [hA_erase] at hquot
  set n : ℕ := (N + m - 1) / 2
  have hn_ge : N - 1 ≤ n := by omega
  have hn_N1 : N₁ ≤ n := by omega
  have hn_19 : 19 ≤ n := by omega
  set P : Finset ℕ := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hP_dvd : ∀ p ∈ P, p ∣ b := by
    intro p hpP
    rw [Finset.mem_filter, Finset.mem_Ioc] at hpP
    have hpS : p ∈ S := by
      simp only [S, Finset.mem_Ico]
      omega
    have huniq : ∀ a ∈ S, p ∣ a → a = p := by
      intro a haS hpa
      simp only [S, Finset.mem_Ico] at haS
      rcases hpa with ⟨k, rfl⟩
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk : k = 0 := by omega
        subst hk; omega
      have hk_lt2 : k < 2 := by
        by_contra hk2
        have : 2 * p ≤ p * k := by nlinarith
        omega
      have hk1 : k = 1 := by omega
      subst hk1; ring
    exact (hquot.2 p hpS hpP.2 huniq).1
  have hprod_dvd : ∏ p ∈ P, p ∣ b :=
    c2_prod_primes_dvd (fun p hp => (Finset.mem_filter.mp hp).2) hP_dvd
  have hprod_le_b : ∏ p ∈ P, p ≤ b := Nat.le_of_dvd hb_pos hprod_dvd
  have hcheb := c2_prime_prod_Ioc_lower n (by omega)
  have hscale := hN₁ n hn_N1 2 (by
    have : (19 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_19
    push_cast; linarith)
  have hpow54 : (10 : ℝ) ≤ (5 / 4 : ℝ) ^ n := by
    have h11 : (10 : ℝ) ≤ (5 / 4 : ℝ) ^ 11 := by norm_num
    have hmono : (5 / 4 : ℝ) ^ 11 ≤ (5 / 4 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h10_le : ((10 * (2 * N - 1) ^ 4 : ℕ) : ℝ) ≤ ((12 * n ^ 2 : ℕ) : ℝ) ^ 2 * (5 / 4 : ℝ) ^ n := by
    have h2N_nat : 2 * N - 1 ≤ 3 * n := by omega
    have hpow_nat : 10 * (2 * N - 1) ^ 4 ≤ 10 * (3 * n) ^ 4 :=
      Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left h2N_nat 4)
    have h1 : ((10 * (2 * N - 1) ^ 4 : ℕ) : ℝ) ≤ ((10 * (3 * n) ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast hpow_nat
    have h2 : ((10 * (3 * n) ^ 4 : ℕ) : ℝ) ≤ ((12 * n ^ 2 : ℕ) : ℝ) ^ 2 * 10 := by
      push_cast; have : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
      linarith
    have h3 : ((12 * n ^ 2 : ℕ) : ℝ) ^ 2 * 10 ≤ ((12 * n ^ 2 : ℕ) : ℝ) ^ 2 * (5 / 4 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hpow54 (by positivity)
    linarith
  have hcheb_r : (4 : ℝ) ^ (n / 3) ≤
      ((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) * ((∏ p ∈ P, p : ℕ) : ℝ) := by
    exact_mod_cast hcheb
  have hprod_r : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hprod_le_b
  have hcoef_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) := by
    positivity
  have hchain : ((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
        ((10 * (2 * N - 1) ^ 4 : ℕ) : ℝ) ≤
      ((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) * (b : ℝ) := by
    calc ((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
            ((10 * (2 * N - 1) ^ 4 : ℕ) : ℝ)
        ≤ ((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
            (((12 * n ^ 2 : ℕ) : ℝ) ^ 2 * (5 / 4 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left h10_le (le_of_lt hcoef_pos)
      _ = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
            ((12 * n ^ 2 : ℕ) : ℝ) ^ 2 * (5 / 4 : ℝ) ^ n := by ring
      _ ≤ (4 : ℝ) ^ (n / 3) := hscale
      _ ≤ ((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
            ((∏ p ∈ P, p : ℕ) : ℝ) := hcheb_r
      _ ≤ ((2 * n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) * (b : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_r (le_of_lt hcoef_pos)
  have hreal : ((10 * (2 * N - 1) ^ 4 : ℕ) : ℝ) ≤ (b : ℝ) :=
    le_of_mul_le_mul_left hchain hcoef_pos
  exact_mod_cast hreal
