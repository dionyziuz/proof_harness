import Mathlib

/-!
# Erdős Problem #263 Part (i) — Is `2^{2^n}` an Irrationality Sequence? Second-Order `P_n`-Recurrence Obstruction & Sylvester-Boundary Irrationality Criteria (Standalone Verified Library)

Standalone Mathlib-only formalization of **53 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche for **Erdős Problem #263 Part (i)**:

> Is $a_n = 2^{2^n}$ an irrationality sequence (direct doubly-exponential sibling of Erdős #243)?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional Irrationality Regimes (`c5_irrational_of_eventually_le_two_pow`,
   `c5_irrational_of_eventually_sq_le_succ_add`, `c5_irrational_of_frequently_sq`,
   `c5_irrational_of_frequently_exp_close_to_sq`, `c5_irrational_of_small_prod_ratio_gap`):**
   Proves unconditional irrationality for sequences `b_n` satisfying `b_n ≤ 2^{2^n}`, the exact
   Sylvester quadratic-boundary inequality `b_n^2 ≤ b_{n+1} + 1`, or frequently being exponentially
   close to quadratic growth.
2. **Second-Order `P_n`-Recurrence & Base-2 Deviation Engine (`c5_P_second_order_rec`,
   `c5_P_tendsto_atTop`, `c5_P_ratio_tendsto_one`, `c5_P_base2_deviation_identity`,
   `c5_target_of_P_rec_obstruction`, `c5_target_of_strict_P_rec_obstruction`):**
   Establishes the exact reduced-orbit recurrence obstruction for any rational counterexample.
-/

set_option linter.unusedVariables false

lemma c2_tail_rec_identity (b : ℕ → ℕ) (U V : ℕ → ℤ)
    (hU : ∀ n, U (n + 1) = U n * (b n : ℤ) - V n)
    (hV : ∀ n, V (n + 1) = V n * (b n : ℤ)) (n : ℕ) :
    U (n + 1) * ((b n : ℤ) ^ 2 - (b n : ℤ) + 1 - (b (n + 1) : ℤ)) =
      (U (n + 1) - U n) * (b n : ℤ) ^ 2 - (U (n + 2) - U (n + 1)) := by
  have h1 := hU n
  have h2 := hU (n + 1)
  have h3 := hV n
  have hVn : V n = U n * (b n : ℤ) - U (n + 1) := by linarith
  rw [h2, h3, hVn]
  ring

lemma c2_summable_inv (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1)) :
    Summable (fun n => (1 : ℝ) / (b n : ℝ)) := by
  have hev : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) :=
    hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_two).mul_left (2 : ℝ))
  have h1 : (1 / 2 : ℝ) < (b (k + N) : ℝ) / (2 : ℝ) ^ (2 ^ (k + N)) := hN (k + N) (Nat.le_add_left N k)
  have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ (k + N)) ≤ (b (k + N) : ℝ) := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (k + N)) := by positivity
    rw [lt_div_iff₀ hpow] at h1
    linarith
  have hk_le : k ≤ 2 ^ (k + N) := by
    calc k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self)
      _ ≤ 2 ^ (k + N) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k N)
  have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ (k + N)) :=
    pow_le_pow_right₀ (by norm_num) hk_le
  have hb_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤ (b (k + N) : ℝ) := by linarith
  have hbn_pos : (0 : ℝ) < (b (k + N) : ℝ) := Nat.cast_pos.mpr (hpos (k + N))
  rw [div_le_iff₀ hbn_pos]
  have hgeo : (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * (2 : ℝ) ^ k) = 1 := by
    rw [one_div, inv_pow]
    field_simp
  have hmul : (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * (2 : ℝ) ^ k) ≤
      (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * (b (k + N) : ℝ) :=
    mul_le_mul_of_nonneg_left hb_ge (by positivity)
  linarith

lemma c2_no_sylvester_tail (b : ℕ → ℕ)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (N : ℕ) (hN : 1 ≤ N)
    (hsylv : ∀ k ≥ N, b (k + 1) = b k ^ 2 - b k + 1) : False := by
  let x : ℕ → ℝ := fun m => (b (N + m) : ℝ) - 1 / 2
  have hx_rec : ∀ m, x (m + 1) = x m ^ 2 + 1 / 4 := by
    intro m
    dsimp [x]
    have h1 : b (N + (m + 1)) = b (N + m) ^ 2 - b (N + m) + 1 := by
      rw [← Nat.add_assoc]
      exact hsylv (N + m) (Nat.le_add_right N m)
    rw [h1]
    have hle : b (N + m) ≤ b (N + m) ^ 2 := by
      simpa using Nat.le_self_pow (by norm_num : 2 ≠ 0) (b (N + m))
    push_cast [Nat.cast_sub hle]
    ring
  have hpow_eq : ∀ m, (2 : ℝ) ^ (2 ^ (N + m)) = ((2 : ℝ) ^ (2 ^ N)) ^ (2 ^ m) := by
    intro m
    rw [pow_add, pow_mul]
  have h2N_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ N) := by
    have h2N : 2 ≤ 2 ^ N := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    have h4 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 ^ N) :=
      pow_le_pow_right₀ (by norm_num) h2N
    linarith
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ N) := by positivity
  by_cases hcase : 2 ^ (2 ^ N) < b N
  · have hbN : (2 : ℝ) ^ (2 ^ N) + 1 ≤ (b N : ℝ) := by
      have : 2 ^ (2 ^ N) + 1 ≤ b N := hcase
      exact_mod_cast this
    let c : ℝ := (2 : ℝ) ^ (2 ^ N) + 1 / 2
    have hx_ge : ∀ m, c ^ (2 ^ m) ≤ x m := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero, pow_one, x, c, add_zero]
        linarith
      | succ m ih =>
        have hcpow : c ^ (2 ^ (m + 1)) = (c ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
        rw [hx_rec m, hcpow]
        have hcm : 0 ≤ c ^ (2 ^ m) := by positivity
        nlinarith
    have hev : ∀ᶠ n in Filter.atTop, (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) < 2 :=
      hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨M, hM⟩
    let m : ℕ := max M (2 ^ N + 1)
    have hm1 : M ≤ N + m := by omega
    have hm2 : 2 ^ N + 1 ≤ m := le_max_right _ _
    have hlt : (b (N + m) : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) < 2 := hM (N + m) hm1
    have hdiv : (c / (2 : ℝ) ^ (2 ^ N)) ^ (2 ^ m) ≤ (b (N + m) : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) := by
      rw [hpow_eq m, div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := hx_ge m
      dsimp [x] at this
      linarith
    let δ : ℝ := 1 / (2 * (2 : ℝ) ^ (2 ^ N))
    have hδ_pos : 0 < δ := by positivity
    have hcr : c / (2 : ℝ) ^ (2 ^ N) = 1 + δ := by
      dsimp [c, δ]
      field_simp
    have hbern : 1 + ((2 ^ m : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (2 ^ m) :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (2 ^ m)
    have h2m_ge : 2 * (2 : ℝ) ^ (2 ^ N) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have hnat : 2 ^ (2 ^ N + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      have hreal : ((2 ^ (2 ^ N + 1) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [pow_succ] at hreal ⊢
      linarith
    have hmul : 1 ≤ ((2 ^ m : ℕ) : ℝ) * δ := by
      dsimp [δ]
      rw [mul_one_div, one_le_div (by positivity)]
      exact h2m_ge
    rw [hcr] at hdiv
    linarith
  · have hle_case : b N ≤ 2 ^ (2 ^ N) := not_lt.mp hcase
    have hbN : (b N : ℝ) ≤ (2 : ℝ) ^ (2 ^ N) := by exact_mod_cast hle_case
    let d : ℝ := (2 : ℝ) ^ (2 ^ N) - 1 / 4
    have hd_ge : (7 / 4 : ℝ) ≤ d := by dsimp [d]; linarith
    have hd_ge1 : (1 : ℝ) ≤ d := by linarith
    have hd_pow_ge : ∀ m, (7 / 4 : ℝ) ≤ d ^ (2 ^ m) := by
      intro m
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      calc (7 / 4 : ℝ) ≤ d := hd_ge
        _ = d ^ 1 := (pow_one d).symm
        _ ≤ d ^ (2 ^ m) := pow_le_pow_right₀ hd_ge1 h1
    have hx_le : ∀ m, x m ≤ d ^ (2 ^ m) - 1 / 4 := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero, pow_one, x, d, add_zero]
        linarith
      | succ m ih =>
        have hdpow : d ^ (2 ^ (m + 1)) = (d ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
        rw [hx_rec m, hdpow]
        have hx_lo : -(1 / 2 : ℝ) ≤ x m := by
          dsimp [x]
          have : (0 : ℝ) ≤ (b (N + m) : ℝ) := Nat.cast_nonneg _
          linarith
        have hdm : (7 / 4 : ℝ) ≤ d ^ (2 ^ m) := hd_pow_ge m
        nlinarith
    have hev : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) :=
      hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨M, hM⟩
    let m : ℕ := max M (2 ^ N + 4)
    have hm1 : M ≤ N + m := by omega
    have hm2 : 2 ^ N + 4 ≤ m := le_max_right _ _
    have hgt : (1 / 2 : ℝ) < (b (N + m) : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) := hM (N + m) hm1
    have hdiv : (b (N + m) : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) ≤
        (d / (2 : ℝ) ^ (2 ^ N)) ^ (2 ^ m) + (1 / 4 : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) := by
      rw [hpow_eq m, div_pow, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := hx_le m
      dsimp [x] at this
      linarith
    let ρ : ℝ := d / (2 : ℝ) ^ (2 ^ N)
    have hρ_pos : 0 < ρ := by
      dsimp [ρ, d]
      apply div_pos (by linarith) h2N_pos
    have hρ_lt1 : ρ < 1 := by
      dsimp [ρ, d]
      rw [div_lt_one h2N_pos]
      linarith
    have hinv_sub : 1 / (4 * (2 : ℝ) ^ (2 ^ N)) ≤ ρ⁻¹ - 1 := by
      have h1 : 1 - ρ = 1 / (4 * (2 : ℝ) ^ (2 ^ N)) := by
        dsimp [ρ, d]
        field_simp
        ring
      have h2 : ρ⁻¹ - 1 = (1 - ρ) / ρ := by
        field_simp
      rw [h2, ← h1, le_div_iff₀ hρ_pos]
      nlinarith
    have hinv_nonneg : 0 ≤ ρ⁻¹ - 1 := by
      have hpos : (0 : ℝ) < 1 / (4 * (2 : ℝ) ^ (2 ^ N)) := by positivity
      linarith
    have hbern : 1 + ((2 ^ m : ℕ) : ℝ) * (ρ⁻¹ - 1) ≤ (1 + (ρ⁻¹ - 1)) ^ (2 ^ m) :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ρ⁻¹ - 1) (2 ^ m)
    have h2m_ge : 16 * (2 : ℝ) ^ (2 ^ N) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have hnat : 2 ^ (2 ^ N + 4) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      have hreal : ((2 ^ (2 ^ N + 4) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [pow_add] at hreal ⊢
      norm_num at hreal
      linarith
    have h5 : (5 : ℝ) ≤ ρ⁻¹ ^ (2 ^ m) := by
      have h1 : 1 + (ρ⁻¹ - 1) = ρ⁻¹ := by ring
      rw [h1] at hbern
      have hmul : (4 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * (ρ⁻¹ - 1) := by
        have hstep : ((2 ^ m : ℕ) : ℝ) * (1 / (4 * (2 : ℝ) ^ (2 ^ N))) ≤ ((2 ^ m : ℕ) : ℝ) * (ρ⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left hinv_sub (by positivity)
        have hval : (4 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * (1 / (4 * (2 : ℝ) ^ (2 ^ N))) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          linarith
        linarith
      linarith
    have hρ_pow : ρ ^ (2 ^ m) ≤ 1 / 5 := by
      rw [inv_pow] at h5
      have hpos : 0 < ρ ^ (2 ^ m) := by positivity
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 5) hpos] at h5
      linarith
    have htail : (1 / 4 : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) ≤ 1 / 16 := by
      have hge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (N + m)) := by
        have hle : 2 ^ N ≤ 2 ^ (N + m) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right N m)
        calc (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ N) := h2N_ge4
          _ ≤ (2 : ℝ) ^ (2 ^ (N + m)) := pow_le_pow_right₀ (by norm_num) hle
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

lemma c2_tendsto_div_symm (b : ℕ → ℕ)
    (hlim : Filter.Tendsto (fun n => ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1) := by
  have hinv := hlim.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  rw [inv_one] at hinv
  refine hinv.congr (fun n => ?_)
  push_cast
  rw [inv_div]

lemma c2_tail_le_inv_two_pow (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) ≤ 4 / ((2 : ℝ) ^ (2 ^ n)) := by
  have hsum := c2_summable_inv b hpos hlim
  have hev : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) :=
    hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev ⊢
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hsum_shift : Summable (fun k => (1 : ℝ) / (b (n + k) : ℝ)) := by
    have h1 := (summable_nat_add_iff n).mpr hsum
    exact h1.congr (fun k => by rw [Nat.add_comm])
  have hgeo_sum : Summable (fun k => (2 / (2 : ℝ) ^ (2 ^ n)) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  have hle : (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) ≤
      ∑' k, (2 / (2 : ℝ) ^ (2 ^ n)) * (1 / 2 : ℝ) ^ k := by
    refine Summable.tsum_le_tsum (fun k => ?_) hsum_shift hgeo_sum
    have h1 : (1 / 2 : ℝ) < (b (n + k) : ℝ) / (2 : ℝ) ^ (2 ^ (n + k)) := hN (n + k) (by omega)
    have hbn : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + k)) ≤ (b (n + k) : ℝ) := by
      rw [lt_div_iff₀ (by positivity)] at h1
      linarith
    have hexp : 2 ^ n + k ≤ 2 ^ (n + k) := by
      have hk : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_add]
      nlinarith
    have hpow : (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ (n + k)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hexp
    have hbn_pos : (0 : ℝ) < (b (n + k) : ℝ) := Nat.cast_pos.mpr (hpos (n + k))
    rw [div_le_iff₀ hbn_pos]
    have hprod : (2 / (2 : ℝ) ^ (2 ^ n)) * (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ k)) = 1 := by
      rw [one_div, inv_pow]
      field_simp
    have hle_b : (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ k) ≤ (b (n + k) : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle_b (by positivity : 0 ≤ (2 / (2 : ℝ) ^ (2 ^ n)) * (1 / 2 : ℝ) ^ k)
    linarith
  rw [tsum_mul_left, tsum_geometric_two] at hle
  have h4 : 2 / (2 : ℝ) ^ (2 ^ n) * 2 = 4 / (2 : ℝ) ^ (2 ^ n) := by ring
  linarith

lemma c2_reduced_tail_exists (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)))
    (q : ℚ) (hq : (∑' n, (1 : ℝ) / (b n : ℝ)) = (q : ℝ)) :
    ∃ u v : ℕ → ℕ,
      (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧ (∀ n, Nat.Coprime (u n) (v n)) ∧
      (∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ)) ∧
      (∀ n, v n < u n * b n) ∧
      (∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n)) ∧
      (∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) := by
  let rQ : ℕ → ℚ := fun n => q - ∑ k ∈ Finset.range n, (1 : ℚ) / (b k : ℚ)
  have htail_eq : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (rQ n : ℝ) := by
    intro n
    have hsplit := hsumm.sum_add_tsum_nat_add n
    have hcomm : (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = ∑' k, (1 : ℝ) / (b (k + n) : ℝ) :=
      tsum_congr (fun k => by rw [Nat.add_comm])
    rw [hcomm]
    dsimp [rQ]
    push_cast
    linarith
  have hrQ_pos : ∀ n, (0 : ℚ) < rQ n := by
    intro n
    have hreal_pos : (0 : ℝ) < (rQ n : ℝ) := by
      rw [← htail_eq n]
      have hshift : Summable (fun k => (1 : ℝ) / (b (n + k) : ℝ)) := by
        have h1 := (summable_nat_add_iff n).mpr hsumm
        exact h1.congr (fun k => by rw [Nat.add_comm])
      have hge : (1 : ℝ) / (b n : ℝ) ≤ ∑' k, (1 : ℝ) / (b (n + k) : ℝ) := by
        simpa using hshift.le_tsum 0 (fun k _ => by positivity)
      have h0 : (0 : ℝ) < 1 / (b n : ℝ) := by
        have : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (hpos n)
        positivity
      linarith
    exact_mod_cast hreal_pos
  let u : ℕ → ℕ := fun n => (rQ n).num.toNat
  let v : ℕ → ℕ := fun n => (rQ n).den
  have hnum_pos : ∀ n, 0 < (rQ n).num := fun n => Rat.num_pos.mpr (hrQ_pos n)
  have hu_pos : ∀ n, 0 < u n := fun n => by
    dsimp [u]
    have := hnum_pos n
    omega
  have hv_pos : ∀ n, 0 < v n := fun n => (rQ n).pos
  have hu_cast_int : ∀ n, ((u n : ℕ) : ℤ) = (rQ n).num := fun n => by
    dsimp [u]
    have := hnum_pos n
    omega
  have hcop : ∀ n, Nat.Coprime (u n) (v n) := fun n => by
    have hr := (rQ n).reduced
    have habs : (rQ n).num.natAbs = u n := by
      dsimp [u]
      have := hnum_pos n
      omega
    rwa [habs] at hr
  have hsum_uv : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ) := fun n => by
    rw [htail_eq n, Rat.cast_def]
    congr 1
    exact_mod_cast (hu_cast_int n).symm
  have hrQ_step : ∀ n, rQ (n + 1) = rQ n - 1 / (b n : ℚ) := fun n => by
    dsimp [rQ]
    rw [Finset.sum_range_succ]
    ring
  have hlt : ∀ n, v n < u n * b n := by
    intro n
    have h1 : (0 : ℚ) < rQ n - 1 / (b n : ℚ) := by
      rw [← hrQ_step n]
      exact hrQ_pos (n + 1)
    have hrn : rQ n = (u n : ℚ) / (v n : ℚ) := by
      have hcast := Rat.num_div_den (rQ n)
      rw [← hcast]
      congr 1
      exact_mod_cast (hu_cast_int n).symm
    rw [hrn] at h1
    have hvn : (0 : ℚ) < (v n : ℚ) := Nat.cast_pos.mpr (hv_pos n)
    have hbn : (0 : ℚ) < (b n : ℚ) := Nat.cast_pos.mpr (hpos n)
    have hmul : (0 : ℚ) < ((u n : ℚ) / (v n : ℚ) - 1 / (b n : ℚ)) * ((v n : ℚ) * (b n : ℚ)) :=
      mul_pos h1 (mul_pos hvn hbn)
    have hsimp : ((u n : ℚ) / (v n : ℚ) - 1 / (b n : ℚ)) * ((v n : ℚ) * (b n : ℚ)) =
        (u n : ℚ) * (b n : ℚ) - (v n : ℚ) := by
      field_simp
    rw [hsimp] at hmul
    have hqlt : (v n : ℚ) < (u n : ℚ) * (b n : ℚ) := by linarith
    exact_mod_cast hqlt
  have hstep_uv : ∀ n,
      u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n) ∧
      v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n) := by
    intro n
    set A := u n * b n - v n
    set B := v n * b n
    set G := Nat.gcd A B
    have hA_pos : 0 < A := Nat.sub_pos_of_lt (hlt n)
    have hB_pos : 0 < B := Nat.mul_pos (hv_pos n) (hpos n)
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
    have hcop_AB : Nat.Coprime (A / G) (B / G) := Nat.coprime_div_gcd_div_gcd hG_pos
    have hr_eq : ((u (n + 1) : ℚ) / (v (n + 1) : ℚ)) = (A : ℚ) / (B : ℚ) := by
      have hr1 : rQ (n + 1) = (u (n + 1) : ℚ) / (v (n + 1) : ℚ) := by
        rw [← Rat.num_div_den (rQ (n + 1))]
        congr 1
        exact_mod_cast (hu_cast_int (n + 1)).symm
      have hr0 : rQ n = (u n : ℚ) / (v n : ℚ) := by
        rw [← Rat.num_div_den (rQ n)]
        congr 1
        exact_mod_cast (hu_cast_int n).symm
      rw [← hr1, hrQ_step n, hr0]
      have hvn : (v n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hv_pos n))
      have hbn : (b n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos n))
      have hA_cast : (A : ℚ) = (u n : ℚ) * (b n : ℚ) - (v n : ℚ) := by
        dsimp [A]
        rw [Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul]
      have hB_cast : (B : ℚ) = (v n : ℚ) * (b n : ℚ) := by
        dsimp [B]
        rw [Nat.cast_mul]
      rw [hA_cast, hB_cast]
      field_simp
    have hcross_nat : u (n + 1) * B = A * v (n + 1) := by
      have hv1 : (v (n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hv_pos (n + 1)))
      have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB_pos)
      have hq : (u (n + 1) : ℚ) * (B : ℚ) = (A : ℚ) * (v (n + 1) : ℚ) := by
        field_simp at hr_eq
        linarith
      exact_mod_cast hq
    have hcross_div : u (n + 1) * (B / G) = (A / G) * v (n + 1) := by
      have h1 : u (n + 1) * (B / G) * G = (A / G) * v (n + 1) * G := by
        rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right A B), hcross_nat,
            mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left A B)]
      exact Nat.eq_of_mul_eq_mul_right hG_pos h1
    have hd1 : u (n + 1) ∣ A / G := by
      have hd : u (n + 1) ∣ (A / G) * v (n + 1) := ⟨B / G, hcross_div.symm⟩
      exact (hcop (n + 1)).dvd_of_dvd_mul_right hd
    have hd2 : A / G ∣ u (n + 1) := by
      have hd : A / G ∣ u (n + 1) * (B / G) := ⟨v (n + 1), hcross_div⟩
      exact hcop_AB.dvd_of_dvd_mul_right hd
    have hu_eq : u (n + 1) = A / G := Nat.dvd_antisymm hd1 hd2
    have hv_eq : v (n + 1) = B / G := by
      rw [hu_eq] at hcross_div
      have hAG_pos : 0 < A / G := by
        rw [← hu_eq]
        exact hu_pos (n + 1)
      exact (Nat.eq_of_mul_eq_mul_left hAG_pos hcross_div).symm
    exact ⟨hu_eq, hv_eq⟩
  exact ⟨u, v, hu_pos, hv_pos, hcop, hsum_uv, hlt,
    fun n => (hstep_uv n).1, fun n => (hstep_uv n).2⟩

lemma c3_reduced_ratio_tendsto_one (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n) :
    Filter.Tendsto (fun n => ((u n * b n - v n : ℕ) : ℝ) / (u n : ℝ)) Filter.atTop (nhds 1) := by
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  have hsumm_shift : ∀ n, Summable (fun k => (1 : ℝ) / (b (n + k) : ℝ)) := fun n =>
    hsumm.comp_injective (add_right_injective n)
  have hr_step : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) =
      (1 : ℝ) / (b n : ℝ) + (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)) := by
    intro n
    rw [(hsumm_shift n).tsum_eq_zero_add]
    simp only [add_zero]
    congr 1
    apply tsum_congr
    intro k
    have hk : n + (k + 1) = n + 1 + k := by omega
    rw [hk]
  have h_br_tendsto : Filter.Tendsto
      (fun n => (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + k) : ℝ))) Filter.atTop (nhds 1) := by
    have h_ev : ∀ᶠ n in Filter.atTop,
        (1 / 2 : ℝ) ≤ (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) ∧
        (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) ≤ 2 := by
      have h1 : ∀ᶠ n in Filter.atTop,
          |(b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) - 1| < (1 / 2 : ℝ) := by
        have hm := (Metric.tendsto_atTop.1 hlim) (1 / 2 : ℝ) (by norm_num)
        filter_upwards [Filter.eventually_atTop.2 hm] with n hn
        simpa only [Real.dist_eq] using hn
      filter_upwards [h1] with n hn
      rw [abs_lt] at hn
      constructor <;> linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h_ev
    have h_tail_zero : Filter.Tendsto
        (fun n => (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))) Filter.atTop (nhds 0) := by
      have h_upper_zero : Filter.Tendsto (fun n : ℕ => (8 : ℝ) / ((2 : ℝ) ^ (2 ^ n)))
          Filter.atTop (nhds 0) := by
        have h_geom : Filter.Tendsto (fun n : ℕ => (8 : ℝ) * ((1 / 2 : ℝ) ^ n))
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (8 : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_geom ?_ ?_
        · exact Filter.Eventually.of_forall (fun n => by positivity)
        · refine Filter.Eventually.of_forall (fun n => ?_)
          have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) := by
            exact pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self.le)
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hpos22 : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
          rw [one_div, inv_pow, div_le_iff₀ hpos22]
          calc (8 : ℝ) = (8 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := by field_simp
            _ ≤ (8 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (2 ^ n) := by gcongr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_zero ?_ ?_
      · refine Filter.Eventually.of_forall (fun n => ?_)
        apply mul_nonneg (Nat.cast_nonneg _)
        exact tsum_nonneg (fun k => by positivity)
      · refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        have hbn_le : (b n : ℝ) ≤ 2 * (2 : ℝ) ^ (2 ^ n) := by
          have h2 := (hN n hn).2
          rwa [div_le_iff₀ (by positivity)] at h2
        have hexp_all : ∀ k : ℕ, 2 ^ (n + 1) + k ≤ 2 ^ (n + 1 + k) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have h1 : 1 ≤ 2 ^ (n + 1 + k) := Nat.one_le_two_pow
            have hpow_step : 2 ^ (n + 1 + (k + 1)) = 2 ^ (n + 1 + k) * 2 := by
              rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, pow_succ]
            omega
        have hterm : ∀ k : ℕ, (1 : ℝ) / (b (n + 1 + k) : ℝ) ≤
            (2 / ((2 : ℝ) ^ (2 ^ (n + 1)))) * ((1 / 2 : ℝ) ^ k) := by
          intro k
          have hm : N ≤ n + 1 + k := by omega
          have hlow := (hN (n + 1 + k) hm).1
          rw [le_div_iff₀ (by positivity)] at hlow
          have hpow_le : (2 : ℝ) ^ (2 ^ (n + 1)) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ (n + 1 + k)) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (hexp_all k)
          have hbm_pos : (0 : ℝ) < (b (n + 1 + k) : ℝ) := Nat.cast_pos.2 (hpos _)
          rw [div_le_iff₀ hbm_pos]
          have h_rhs : (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k * (b (n + 1 + k) : ℝ) ≥
              (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k *
                ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 1 + k))) := by gcongr
          have h_eq : (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k *
              ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ (n + 1)) * (2 : ℝ) ^ k)) = 1 := by
            have h1 : (2 : ℝ) ^ (2 ^ (n + 1)) ≠ 0 := by positivity
            have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
            rw [one_div, inv_pow]
            field_simp
          calc (1 : ℝ) = (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k *
                ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ (n + 1)) * (2 : ℝ) ^ k)) := h_eq.symm
            _ ≤ (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k *
                ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 1 + k))) := by gcongr
            _ ≤ (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k * (b (n + 1 + k) : ℝ) := h_rhs
        have htsum_le : (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)) ≤
            4 / ((2 : ℝ) ^ (2 ^ (n + 1))) := by
          have h1 := (hsumm_shift (n + 1)).tsum_le_tsum hterm
            (summable_geometric_two.mul_left _)
          rw [tsum_mul_left, tsum_geometric_two] at h1
          calc (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))
              ≤ (2 / ((2 : ℝ) ^ (2 ^ (n + 1)))) * 2 := h1
            _ = 4 / ((2 : ℝ) ^ (2 ^ (n + 1))) := by ring
        have hpow_sq : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
          rw [← pow_mul, pow_succ]
        calc (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))
            ≤ (2 * (2 : ℝ) ^ (2 ^ n)) * (4 / ((2 : ℝ) ^ (2 ^ (n + 1)))) := by gcongr
          _ = 8 / ((2 : ℝ) ^ (2 ^ n)) := by
              rw [hpow_sq]
              have h2n : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
              field_simp
              ring
    have h_eq : ∀ n, (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) =
        1 + (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)) := by
      intro n
      rw [hr_step n, mul_add]
      have hbn : (b n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos n).ne'
      field_simp
    simp_rw [h_eq]
    simpa only [add_zero] using h_tail_zero.const_add (1 : ℝ)
  have h_b_sq_ratio : Filter.Tendsto
      (fun n => ((b n : ℝ) ^ 2) / (b (n + 1) : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n => ((b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa only [one_pow] using hlim.pow 2
    have h2 : Filter.Tendsto (fun n => (b (n + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (n + 1))))
        Filter.atTop (nhds 1) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have h3 : Filter.Tendsto
        (fun n => (((b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) ^ 2) /
          ((b (n + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (n + 1)))))
        Filter.atTop (nhds 1) := by
      have hdiv := h1.div h2 one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr (fun n => Pi.div_apply _ _ n)
    refine h3.congr (fun n => ?_)
    have hpow_sq : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have h2n : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
    have hbn1 : (b (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos (n + 1)).ne'
    rw [hpow_sq]
    field_simp
  have h_br_ratio : Filter.Tendsto
      (fun n => ((b (n + 1) : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))) /
        ((b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + k) : ℝ)))) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun n => (b (n + 1) : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)))
        Filter.atTop (nhds 1) :=
      h_br_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
    have hdiv := h1.div h_br_tendsto one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr (fun n => Pi.div_apply _ _ n)
  have h_prod : Filter.Tendsto
      (fun n => (((b n : ℝ) ^ 2) / (b (n + 1) : ℝ)) *
        (((b (n + 1) : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))) /
          ((b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + k) : ℝ))))) Filter.atTop (nhds 1) := by
    simpa only [mul_one] using h_b_sq_ratio.mul h_br_ratio
  refine h_prod.congr (fun n => ?_)
  have hun : (u n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu n).ne'
  have hvn : (v n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv n).ne'
  have hbn : (b n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos n).ne'
  have hbn1 : (b (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos (n + 1)).ne'
  have hsub : ((u n * b n - v n : ℕ) : ℝ) = (u n : ℝ) * (b n : ℝ) - (v n : ℝ) := by
    rw [Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul]
  have hrn : (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ) := hsum n
  have hrn1 : (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)) =
      (u n : ℝ) / (v n : ℝ) - (1 : ℝ) / (b n : ℝ) := by
    linarith [hr_step n, hrn]
  rw [hsub, hrn, hrn1]
  field_simp

lemma c3_u_tendsto_atTop (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) :
    Filter.Tendsto u Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨K, hK⟩ := hnot
  have hrat := c3_reduced_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt
  have hε : (0 : ℝ) < 1 / (2 * ((K : ℝ) + 1)) := by positivity
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hrat) (1 / (2 * ((K : ℝ) + 1))) hε
  obtain ⟨n0, hn0_ge, hn0_lt⟩ := hK (max N0 1)
  have hlock : ∀ m, N0 ≤ m → u m ≤ K →
      u m = 1 ∧ v m = b m - 1 ∧ u (m + 1) = 1 ∧ v (m + 1) = (b m - 1) * b m := by
    intro m hm hule
    have hdist := hN0 m hm
    rw [Real.dist_eq] at hdist
    have hum_pos : (0 : ℝ) < (u m : ℝ) := Nat.cast_pos.2 (hu m)
    have hdiff : |((u m * b m - v m : ℕ) : ℝ) - (u m : ℝ)| < (1 / 2 : ℝ) := by
      have h1 : |((u m * b m - v m : ℕ) : ℝ) - (u m : ℝ)| =
          (u m : ℝ) * |((u m * b m - v m : ℕ) : ℝ) / (u m : ℝ) - 1| := by
        have hum_ne : (u m : ℝ) ≠ 0 := hum_pos.ne'
        have heq : ((u m * b m - v m : ℕ) : ℝ) - (u m : ℝ) =
            (u m : ℝ) * (((u m * b m - v m : ℕ) : ℝ) / (u m : ℝ) - 1) := by
          field_simp
        rw [heq, abs_mul, abs_of_pos hum_pos]
      rw [h1]
      have h2 : (u m : ℝ) ≤ (K : ℝ) + 1 := by
        have hle' : (u m : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hule
        linarith
      have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
      calc (u m : ℝ) * |((u m * b m - v m : ℕ) : ℝ) / (u m : ℝ) - 1|
          < (u m : ℝ) * (1 / (2 * ((K : ℝ) + 1))) := mul_lt_mul_of_pos_left hdist hum_pos
        _ ≤ ((K : ℝ) + 1) * (1 / (2 * ((K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt hε)
        _ = 1 / 2 := by field_simp
    have heq_sub : u m * b m - v m = u m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt1 | hgt1
      · have hle : ((u m * b m - v m : ℕ) : ℝ) + 1 ≤ (u m : ℝ) := by exact_mod_cast hlt1
        rw [abs_lt] at hdiff
        linarith
      · have hle : (u m : ℝ) + 1 ≤ ((u m * b m - v m : ℕ) : ℝ) := by exact_mod_cast hgt1
        rw [abs_lt] at hdiff
        linarith
    have hvm_eq : v m = u m * (b m - 1) := by
      have hltm := hlt m
      have hbm : 1 ≤ b m := hpos m
      zify [le_of_lt hltm, hbm] at heq_sub ⊢
      linarith
    have hdvd : u m ∣ v m := ⟨b m - 1, hvm_eq⟩
    have hum_one : u m = 1 :=
      Nat.eq_one_of_dvd_one ((hcop m).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hvm_b : v m = b m - 1 := by rw [hvm_eq, hum_one, one_mul]
    have hg_one : Nat.gcd (u m * b m - v m) (v m * b m) = 1 := by
      rw [heq_sub, hum_one, Nat.gcd_one_left]
    have hu1 : u (m + 1) = 1 := by rw [hu_step m, hg_one, Nat.div_one, heq_sub, hum_one]
    have hv1 : v (m + 1) = (b m - 1) * b m := by
      rw [hv_step m, hg_one, Nat.div_one, hvm_b]
    exact ⟨hum_one, hvm_b, hu1, hv1⟩
  have hu_all : ∀ k, u (n0 + k) = 1 ∧ v (n0 + k) = b (n0 + k) - 1 := by
    intro k
    induction k with
    | zero =>
      have h := hlock n0 (le_trans (le_max_left _ _) hn0_ge) (le_of_lt hn0_lt)
      exact ⟨h.1, h.2.1⟩
    | succ k ih =>
      have hge : N0 ≤ n0 + k := le_trans (le_max_left _ _) (le_trans hn0_ge (Nat.le_add_right _ _))
      have hK_pos : 1 ≤ K := by
        have := hu n0
        omega
      have h1 := hlock (n0 + k) hge (by rw [ih.1]; exact hK_pos)
      have h2 := hlock (n0 + k + 1) (by omega) (by rw [h1.2.2.1]; exact hK_pos)
      exact ⟨h2.1, h2.2.1⟩
  have hsylv : ∀ k ≥ n0, b (k + 1) = b k ^ 2 - b k + 1 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hge : N0 ≤ n0 + j := le_trans (le_max_left _ _) (le_trans hn0_ge (Nat.le_add_right _ _))
    have hK_pos : 1 ≤ K := by
      have := hu n0
      omega
    have h1 := hlock (n0 + j) hge (by rw [(hu_all j).1]; exact hK_pos)
    have h2 := (hu_all (j + 1)).2
    have hv_eq : b (n0 + j + 1) - 1 = (b (n0 + j) - 1) * b (n0 + j) := by
      have hidx : n0 + (j + 1) = n0 + j + 1 := by omega
      rw [← hidx, ← h2, hidx, h1.2.2.2]
    have hb1 : 1 ≤ b (n0 + j) := hpos _
    have hb2 : 1 ≤ b (n0 + j + 1) := hpos _
    have hsq : b (n0 + j) ≤ b (n0 + j) ^ 2 := by nlinarith
    zify [hb1, hb2, hsq] at hv_eq ⊢
    nlinarith
  exact c2_no_sylvester_tail b hlim n0 (le_trans (le_max_right _ _) hn0_ge) hsylv

lemma c3_remainder_quad_rec (b u v : ℕ → ℕ) (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) (n : ℕ) :
    let g := Nat.gcd (u n * b n - v n) (v n * b n)
    let ρ : ℕ → ℤ := fun k => (v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ)
    let Δ : ℤ := (b (n + 1) : ℤ) - ((b n : ℤ) ^ 2 - (b n : ℤ) + 1)
    (u (n + 1) : ℤ) * (g : ℤ) = (u n : ℤ) - ρ n ∧
    ((b n : ℤ) ^ 2) * ρ n = (g : ℤ) * (Δ * (u (n + 1) : ℤ) + ρ (n + 1)) := by
  dsimp only
  have hu_nat : u (n + 1) * Nat.gcd (u n * b n - v n) (v n * b n) = u n * b n - v n := by
    rw [hu_step n]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hv_nat : v (n + 1) * Nat.gcd (u n * b n - v n) (v n * b n) = v n * b n := by
    rw [hv_step n]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hu_int : (u (n + 1) : ℤ) * (Nat.gcd (u n * b n - v n) (v n * b n) : ℤ) =
      (u n : ℤ) * (b n : ℤ) - (v n : ℤ) := by
    have h := congr_arg (fun x : ℕ => (x : ℤ)) hu_nat
    simp only [Nat.cast_mul, Nat.cast_sub (le_of_lt (hlt n))] at h
    exact h
  have hv_int : (v (n + 1) : ℤ) * (Nat.gcd (u n * b n - v n) (v n * b n) : ℤ) =
      (v n : ℤ) * (b n : ℤ) := by
    exact_mod_cast hv_nat
  constructor
  · linarith
  · linear_combination -hv_int + ((b n : ℤ) ^ 2 - (b n : ℤ)) * hu_int

lemma c3_rho_modular_congruence (b u v : ℕ → ℕ) (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) (n : ℕ) :
    let g := Nat.gcd (u n * b n - v n) (v n * b n)
    let ρ : ℕ → ℤ := fun k => (v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ)
    ((g : ℤ) * (u (n + 1) : ℤ)) ∣ ((b n : ℤ) ^ 2 * ρ n - (g : ℤ) * ρ (n + 1)) := by
  dsimp only
  have h := (c3_remainder_quad_rec b u v hlt hu_step hv_step n).2
  refine ⟨(b (n + 1) : ℤ) - ((b n : ℤ) ^ 2 - (b n : ℤ) + 1), ?_⟩
  linarith

lemma c3_toy_nonneg_rho_impossible (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hρ : ∀ᶠ n in Filter.atTop, (0 : ℤ) ≤ (v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ)) :
    False := by
  have hu_top := c3_u_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hρ
  have hle : ∀ k, u (N + k) ≤ u N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrec := (c3_remainder_quad_rec b u v hlt hu_step hv_step (N + k)).1
      have hρk := hN (N + k) (Nat.le_add_right _ _)
      have hg_pos : 0 < Nat.gcd (u (N + k) * b (N + k) - v (N + k)) (v (N + k) * b (N + k)) :=
        Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (hv _) (hpos _))
      have hstep : u (N + k + 1) ≤ u (N + k) := by
        have h1 : (u (N + k + 1) : ℤ) * 1 ≤
            (u (N + k + 1) : ℤ) *
              (Nat.gcd (u (N + k) * b (N + k) - v (N + k)) (v (N + k) * b (N + k)) : ℤ) := by
          have hg1 : (1 : ℤ) ≤
              (Nat.gcd (u (N + k) * b (N + k) - v (N + k)) (v (N + k) * b (N + k)) : ℤ) := by
            exact_mod_cast hg_pos
          nlinarith
        have h2 : (u (N + k + 1) : ℤ) ≤ (u (N + k) : ℤ) := by linarith
        exact_mod_cast h2
      have hadd : N + (k + 1) = N + k + 1 := by omega
      rw [hadd]
      exact le_trans hstep ih
  obtain ⟨M, hM⟩ := (Filter.tendsto_atTop_atTop.1 hu_top) (u N + 1)
  have h1 := hM (N + M) (Nat.le_add_left _ _)
  have h2 := hle M
  omega

lemma c3_frequently_neg_rho (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) :
    ∃ᶠ n in Filter.atTop, ((v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ)) < 0 := by
  intro hev
  apply c3_toy_nonneg_rho_impossible b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  filter_upwards [hev] with n hn
  exact not_lt.mp hn

lemma c3_telescoping_prod (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (N M : ℕ) (hNM : N ≤ M) :
    let g : ℕ → ℕ := fun k => Nat.gcd (u k * b k - v k) (v k * b k)
    let r : ℕ → ℝ := fun k => (u k : ℝ) / (v k : ℝ)
    let c : ℕ → ℝ := fun k => (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))
    ((u M : ℝ) / (u N : ℝ)) * (∏ k ∈ Finset.Ico N M, (g k : ℝ)) =
      (((b M : ℝ) * r M) / ((b N : ℝ) * r N)) * (c N / c M) *
        (∏ k ∈ Finset.Ico N M, c k) := by
  dsimp only
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  have hsumm_shift : ∀ n, Summable (fun k => (1 : ℝ) / (b (n + k) : ℝ)) := fun n =>
    hsumm.comp_injective (add_right_injective n)
  have hr_step : ∀ k, (u k : ℝ) / (v k : ℝ) =
      (1 : ℝ) / (b k : ℝ) + (u (k + 1) : ℝ) / (v (k + 1) : ℝ) := by
    intro k
    rw [← hsum k, ← hsum (k + 1), (hsumm_shift k).tsum_eq_zero_add]
    simp only [add_zero]
    congr 1
    apply tsum_congr
    intro j
    have hj : k + (j + 1) = k + 1 + j := by omega
    rw [hj]
  induction M, hNM using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    have huN : (u N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu N).ne'
    have hvN : (v N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv N).ne'
    have hbN : (b N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos N).ne'
    have h2N : (2 : ℝ) ^ (2 ^ N) ≠ 0 := by positivity
    field_simp
  | succ m hNm ih =>
    rw [Finset.prod_Ico_succ_top hNm, Finset.prod_Ico_succ_top hNm]
    have hu_nat : u (m + 1) * Nat.gcd (u m * b m - v m) (v m * b m) = u m * b m - v m := by
      rw [hu_step m]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hu_real : (u (m + 1) : ℝ) * (Nat.gcd (u m * b m - v m) (v m * b m) : ℝ) =
        (u m : ℝ) * (b m : ℝ) - (v m : ℝ) := by
      have h := congr_arg (fun x : ℕ => (x : ℝ)) hu_nat
      simp only [Nat.cast_mul, Nat.cast_sub (le_of_lt (hlt m))] at h
      exact h
    have hstep_eq : ((u (m + 1) : ℝ) * (Nat.gcd (u m * b m - v m) (v m * b m) : ℝ)) / (u m : ℝ) =
        (((b (m + 1) : ℝ) * ((u (m + 1) : ℝ) / (v (m + 1) : ℝ))) /
          ((b m : ℝ) * ((u m : ℝ) / (v m : ℝ)))) *
        ((((b m : ℝ) / ((2 : ℝ) ^ (2 ^ m))) ^ 2) /
          ((b (m + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (m + 1))))) := by
      rw [hu_real]
      have hpow_sq : (2 : ℝ) ^ (2 ^ (m + 1)) = ((2 : ℝ) ^ (2 ^ m)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have hum : (u m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu m).ne'
      have hvm : (v m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv m).ne'
      have hbm : (b m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos m).ne'
      have hbm1 : (b (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos (m + 1)).ne'
      have h2m : (2 : ℝ) ^ (2 ^ m) ≠ 0 := by positivity
      have hr1 : (u (m + 1) : ℝ) / (v (m + 1) : ℝ) =
          (u m : ℝ) / (v m : ℝ) - (1 : ℝ) / (b m : ℝ) := by linarith [hr_step m]
      rw [hr1, hpow_sq]
      field_simp
    have huN : (u N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu N).ne'
    have hum : (u m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu m).ne'
    have hvm : (v m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv m).ne'
    have hvN : (v N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv N).ne'
    have hbm : (b m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos m).ne'
    have hbN : (b N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos N).ne'
    have hbm1 : (b (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos (m + 1)).ne'
    have h2m : (2 : ℝ) ^ (2 ^ m) ≠ 0 := by positivity
    have h2m1 : (2 : ℝ) ^ (2 ^ (m + 1)) ≠ 0 := by positivity
    have h2N : (2 : ℝ) ^ (2 ^ N) ≠ 0 := by positivity
    calc ((u (m + 1) : ℝ) / (u N : ℝ)) *
          ((∏ k ∈ Finset.Ico N m, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) *
            (Nat.gcd (u m * b m - v m) (v m * b m) : ℝ))
        = (((u m : ℝ) / (u N : ℝ)) *
            (∏ k ∈ Finset.Ico N m, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ))) *
          (((u (m + 1) : ℝ) * (Nat.gcd (u m * b m - v m) (v m * b m) : ℝ)) / (u m : ℝ)) := by
            field_simp
      _ = ((((b m : ℝ) * ((u m : ℝ) / (v m : ℝ))) / ((b N : ℝ) * ((u N : ℝ) / (v N : ℝ)))) *
            (((b N : ℝ) / ((2 : ℝ) ^ (2 ^ N))) / ((b m : ℝ) / ((2 : ℝ) ^ (2 ^ m)))) *
            (∏ k ∈ Finset.Ico N m, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)))) *
          ((((b (m + 1) : ℝ) * ((u (m + 1) : ℝ) / (v (m + 1) : ℝ))) /
            ((b m : ℝ) * ((u m : ℝ) / (v m : ℝ)))) *
            ((((b m : ℝ) / ((2 : ℝ) ^ (2 ^ m))) ^ 2) /
              ((b (m + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (m + 1)))))) := by
            rw [ih, hstep_eq]
      _ = (((b (m + 1) : ℝ) * ((u (m + 1) : ℝ) / (v (m + 1) : ℝ))) /
            ((b N : ℝ) * ((u N : ℝ) / (v N : ℝ)))) *
          (((b N : ℝ) / ((2 : ℝ) ^ (2 ^ N))) / ((b (m + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (m + 1))))) *
          ((∏ k ∈ Finset.Ico N m, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) *
            ((b m : ℝ) / ((2 : ℝ) ^ (2 ^ m)))) := by
            field_simp

lemma c3_prod_ratio_tendsto_atTop (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) :
    Filter.Tendsto (fun M => ∏ k ∈ Finset.range M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)))
      Filter.atTop Filter.atTop := by
  have hu_top := c3_u_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  have hrat := c3_reduced_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt
  have h_br_le : ∀ᶠ M in Filter.atTop, (b M : ℝ) * ((u M : ℝ) / (v M : ℝ)) ≤ 2 := by
    have h_ev : ∀ᶠ M in Filter.atTop,
        |((u M * b M - v M : ℕ) : ℝ) / (u M : ℝ) - 1| < (1 / 2 : ℝ) := by
      have hm := (Metric.tendsto_atTop.1 hrat) (1 / 2 : ℝ) (by norm_num)
      filter_upwards [Filter.eventually_atTop.2 hm] with M hM
      simpa only [Real.dist_eq] using hM
    have hb_ge3 : ∀ᶠ M in Filter.atTop, (3 : ℝ) ≤ (b M : ℝ) := by
      have h1 : ∀ᶠ M in Filter.atTop, (1 / 2 : ℝ) ≤ (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by
        have hm := (Metric.tendsto_atTop.1 hlim) (1 / 2 : ℝ) (by norm_num)
        filter_upwards [Filter.eventually_atTop.2 hm] with M hM
        rw [Real.dist_eq, abs_lt] at hM
        linarith
      filter_upwards [h1, Filter.eventually_ge_atTop 3] with M hM hM3
      rw [le_div_iff₀ (by positivity)] at hM
      have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (2 ^ M) := by
        have h2m : 3 ≤ 2 ^ M := by
          calc 3 ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM3
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 ^ M) := pow_le_pow_right₀ (by norm_num) h2m
      linarith
    filter_upwards [h_ev, hb_ge3] with M hM hbM
    rw [abs_lt] at hM
    have hsub : ((u M * b M - v M : ℕ) : ℝ) / (u M : ℝ) = (b M : ℝ) - (v M : ℝ) / (u M : ℝ) := by
      rw [Nat.cast_sub (le_of_lt (hlt M)), Nat.cast_mul]
      have hum : (u M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu M).ne'
      field_simp
    have hvu : (b M : ℝ) - 3 / 2 < (v M : ℝ) / (u M : ℝ) := by linarith
    have hbm_le : (b M : ℝ) ≤ 2 * ((v M : ℝ) / (u M : ℝ)) := by linarith
    have huM_pos : (0 : ℝ) < (u M : ℝ) := Nat.cast_pos.2 (hu M)
    have hvM_pos : (0 : ℝ) < (v M : ℝ) := Nat.cast_pos.2 (hv M)
    rw [mul_div_assoc', div_le_iff₀ hvM_pos]
    have h1 := mul_le_mul_of_nonneg_right hbm_le (le_of_lt huM_pos)
    have h2 : 2 * ((v M : ℝ) / (u M : ℝ)) * (u M : ℝ) = 2 * (v M : ℝ) := by field_simp
    linarith
  have hc_ge : ∀ᶠ M in Filter.atTop, (1 / 2 : ℝ) ≤ (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by
    have hm := (Metric.tendsto_atTop.1 hlim) (1 / 2 : ℝ) (by norm_num)
    filter_upwards [Filter.eventually_atTop.2 hm] with M hM
    rw [Real.dist_eq, abs_lt] at hM
    linarith
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hb0_pos : (0 : ℝ) < (b 0 : ℝ) := Nat.cast_pos.2 (hpos 0)
  have hu0_pos : (0 : ℝ) < (u 0 : ℝ) := Nat.cast_pos.2 (hu 0)
  have hv0_pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.2 (hv 0)
  let C0 : ℝ := ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ))) / ((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0)))
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (h_br_le.and hc_ge)
  obtain ⟨N2, hN2⟩ := (Filter.tendsto_atTop_atTop.1 hu_top)
    (Nat.ceil (max 0 (B * 4 * (u 0 : ℝ) / C0)))
  refine ⟨max N1 N2, fun M hM => ?_⟩
  have hM1 : N1 ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : N2 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨hbrM, hcM⟩ := hN1 M hM1
  have hbM_pos : (0 : ℝ) < (b M : ℝ) := Nat.cast_pos.2 (hpos M)
  have htel := c3_telescoping_prod b u v hpos hlim hu hv hsum hlt hu_step 0 M (Nat.zero_le M)
  simp only [Finset.range_eq_Ico]
  have hg_ge1 : (1 : ℝ) ≤ ∏ k ∈ Finset.Ico 0 M,
      (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
    have hpos_nat : 0 < ∏ k ∈ Finset.Ico 0 M, Nat.gcd (u k * b k - v k) (v k * b k) :=
      Finset.prod_pos (fun k _ => Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (hv k) (hpos k)))
    rw [← Nat.cast_prod]
    exact_mod_cast hpos_nat
  have huM_ge : (u M : ℝ) / (u 0 : ℝ) ≤
      ((u M : ℝ) / (u 0 : ℝ)) *
        (∏ k ∈ Finset.Ico 0 M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) := by
    have : 0 ≤ (u M : ℝ) / (u 0 : ℝ) := by positivity
    nlinarith
  have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) :=
    Finset.prod_nonneg (fun k _ => by positivity)
  have hpref_le : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) /
      ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
      (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) ≤ 4 / C0 := by
    have hden_pos : 0 < (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by positivity
    have hbr0_pos : 0 < (b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)) := by positivity
    have hc0_pos : 0 < (b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0)) := by positivity
    have h1 : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) /
        ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
        (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) =
        (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) / C0 := by
      dsimp only [C0]
      field_simp
    rw [h1]
    have h2 : ((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M))) ≤ 4 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    exact div_le_div_of_nonneg_right h2 (le_of_lt hC0_pos)
  have huM_bound : B * 4 * (u 0 : ℝ) / C0 ≤ (u M : ℝ) := by
    have h1 : (Nat.ceil (max 0 (B * 4 * (u 0 : ℝ) / C0)) : ℝ) ≤ (u M : ℝ) :=
      Nat.cast_le.2 (hN2 M hM2)
    exact le_trans (le_trans (le_max_right _ _) (Nat.le_ceil _)) h1
  have hfinal : B * (4 / C0) ≤ (4 / C0) * (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) := by
    calc B * (4 / C0) = (B * 4 * (u 0 : ℝ) / C0) / (u 0 : ℝ) := by field_simp
      _ ≤ (u M : ℝ) / (u 0 : ℝ) := div_le_div_of_nonneg_right huM_bound (le_of_lt hu0_pos)
      _ ≤ (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
            (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) *
            (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) := by
            rw [← htel]
            exact huM_ge
      _ ≤ (4 / C0) * (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) := by
            exact mul_le_mul_of_nonneg_right hpref_le hprod_nonneg
  have h4C0_pos : (0 : ℝ) < 4 / C0 := by positivity
  nlinarith

lemma c3_subexp_u_mul_prod_g (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M in Filter.atTop,
      (u M : ℝ) * (∏ k ∈ Finset.range M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) ≤
        (1 + ε) ^ M := by
  have hrat := c3_reduced_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt
  have h_br_le : ∀ᶠ M in Filter.atTop, (b M : ℝ) * ((u M : ℝ) / (v M : ℝ)) ≤ 2 := by
    have h_ev : ∀ᶠ M in Filter.atTop,
        |((u M * b M - v M : ℕ) : ℝ) / (u M : ℝ) - 1| < (1 / 2 : ℝ) := by
      have hm := (Metric.tendsto_atTop.1 hrat) (1 / 2 : ℝ) (by norm_num)
      filter_upwards [Filter.eventually_atTop.2 hm] with M hM
      simpa only [Real.dist_eq] using hM
    have hb_ge3 : ∀ᶠ M in Filter.atTop, (3 : ℝ) ≤ (b M : ℝ) := by
      have h1 : ∀ᶠ M in Filter.atTop, (1 / 2 : ℝ) ≤ (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by
        have hm := (Metric.tendsto_atTop.1 hlim) (1 / 2 : ℝ) (by norm_num)
        filter_upwards [Filter.eventually_atTop.2 hm] with M hM
        rw [Real.dist_eq, abs_lt] at hM
        linarith
      filter_upwards [h1, Filter.eventually_ge_atTop 3] with M hM hM3
      rw [le_div_iff₀ (by positivity)] at hM
      have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (2 ^ M) := by
        have h2m : 3 ≤ 2 ^ M := by
          calc 3 ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM3
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 ^ M) := pow_le_pow_right₀ (by norm_num) h2m
      linarith
    filter_upwards [h_ev, hb_ge3] with M hM hbM
    rw [abs_lt] at hM
    have hsub : ((u M * b M - v M : ℕ) : ℝ) / (u M : ℝ) = (b M : ℝ) - (v M : ℝ) / (u M : ℝ) := by
      rw [Nat.cast_sub (le_of_lt (hlt M)), Nat.cast_mul]
      have hum : (u M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu M).ne'
      field_simp
    have hvu : (b M : ℝ) - 3 / 2 < (v M : ℝ) / (u M : ℝ) := by linarith
    have hbm_le : (b M : ℝ) ≤ 2 * ((v M : ℝ) / (u M : ℝ)) := by linarith
    have huM_pos : (0 : ℝ) < (u M : ℝ) := Nat.cast_pos.2 (hu M)
    have hvM_pos : (0 : ℝ) < (v M : ℝ) := Nat.cast_pos.2 (hv M)
    rw [mul_div_assoc', div_le_iff₀ hvM_pos]
    have h1 := mul_le_mul_of_nonneg_right hbm_le (le_of_lt huM_pos)
    have h2 : 2 * ((v M : ℝ) / (u M : ℝ)) * (u M : ℝ) = 2 * (v M : ℝ) := by field_simp
    linarith
  have hc_bounds : ∀ᶠ k in Filter.atTop,
      (1 / 2 : ℝ) ≤ (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) ∧
      (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) ≤ 1 + ε / 2 := by
    have hm := (Metric.tendsto_atTop.1 hlim) (min (1 / 2) (ε / 2)) (by positivity)
    filter_upwards [Filter.eventually_atTop.2 hm] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    constructor
    · linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
    · linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (h_br_le.and hc_bounds)
  have hu0_pos : (0 : ℝ) < (u 0 : ℝ) := Nat.cast_pos.2 (hu 0)
  have hv0_pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.2 (hv 0)
  have hb0_pos : (0 : ℝ) < (b 0 : ℝ) := Nat.cast_pos.2 (hpos 0)
  let C0 : ℝ := ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ))) / ((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0)))
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  let P0 : ℝ := ∏ k ∈ Finset.range N0, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))
  have hP0_nonneg : 0 ≤ P0 := Finset.prod_nonneg (fun k _ => by positivity)
  let Kconst : ℝ := (u 0 : ℝ) * (4 / C0) * P0
  have hratio_lt : (1 + ε / 2) / (1 + ε) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hratio_nonneg : 0 ≤ (1 + ε / 2) / (1 + ε) := by positivity
  have htend_zero : Filter.Tendsto
      (fun M : ℕ => Kconst * (((1 + ε / 2) / (1 + ε)) ^ M)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul Kconst
  have hev_le1 : ∀ᶠ M in Filter.atTop, Kconst * (((1 + ε / 2) / (1 + ε)) ^ M) ≤ 1 := by
    have hm := (Metric.tendsto_atTop.1 htend_zero) 1 one_pos
    filter_upwards [Filter.eventually_atTop.2 hm] with M hM
    rw [Real.dist_eq, sub_zero, abs_lt] at hM
    linarith
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 hev_le1
  refine Filter.eventually_atTop.2 ⟨max N0 N1, fun M hM => ?_⟩
  have hM0 : N0 ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : N1 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨hbrM, hcM_lo, _⟩ := hN0 M hM0
  have htel := c3_telescoping_prod b u v hpos hlim hu hv hsum hlt hu_step 0 M (Nat.zero_le M)
  simp only [Finset.range_eq_Ico]
  have hpref_le : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) /
      ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
      (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) ≤ 4 / C0 := by
    have hden_pos : 0 < (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by positivity
    have hbr0_pos : 0 < (b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)) := by positivity
    have hc0_pos : 0 < (b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0)) := by positivity
    have h1 : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) /
        ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
        (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) =
        (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) / C0 := by
      dsimp only [C0]
      field_simp
    rw [h1]
    have h2 : ((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M))) ≤ 4 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    exact div_le_div_of_nonneg_right h2 (le_of_lt hC0_pos)
  have htail_le : ∀ m, N0 ≤ m →
      (∏ k ∈ Finset.Ico N0 m, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) ≤ (1 + ε / 2) ^ (m - N0) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm]
      have hsub : m + 1 - N0 = (m - N0) + 1 := by omega
      rw [hsub, pow_succ]
      have hstep := (hN0 m hm).2.2
      have hnn1 : 0 ≤ ∏ k ∈ Finset.Ico N0 m, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) :=
        Finset.prod_nonneg (fun k _ => by positivity)
      have hnn2 : 0 ≤ (1 + ε / 2) ^ (m - N0) := by positivity
      exact mul_le_mul ih hstep (by positivity) hnn2
  have hprod_split : (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) ≤
      P0 * (1 + ε / 2) ^ M := by
    rw [← Finset.prod_Ico_consecutive _ (Nat.zero_le N0) hM0]
    have htail := htail_le M hM0
    have hpow_le : (1 + ε / 2) ^ (M - N0) ≤ (1 + ε / 2) ^ M :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le M N0)
    have hP0_eq : (∏ k ∈ Finset.Ico 0 N0, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) = P0 := by
      dsimp only [P0]
      rw [Finset.range_eq_Ico]
    rw [hP0_eq]
    exact mul_le_mul_of_nonneg_left (le_trans htail hpow_le) hP0_nonneg
  have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) :=
    Finset.prod_nonneg (fun k _ => by positivity)
  have hmul_eq : (u M : ℝ) * (∏ k ∈ Finset.Ico 0 M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) =
      (u 0 : ℝ) * (((u M : ℝ) / (u 0 : ℝ)) *
        (∏ k ∈ Finset.Ico 0 M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ))) := by
    field_simp
  have hbound1 : (u M : ℝ) * (∏ k ∈ Finset.Ico 0 M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) ≤
      Kconst * (1 + ε / 2) ^ M := by
    rw [hmul_eq, htel]
    have h1 : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
        (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) *
        (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) ≤
        (4 / C0) * (P0 * (1 + ε / 2) ^ M) := by
      calc _ ≤ (4 / C0) * (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) :=
            mul_le_mul_of_nonneg_right hpref_le hprod_nonneg
        _ ≤ (4 / C0) * (P0 * (1 + ε / 2) ^ M) :=
            mul_le_mul_of_nonneg_left hprod_split (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hu0_pos)
    dsimp only [Kconst]
    linarith
  have hbound2 : Kconst * (1 + ε / 2) ^ M ≤ (1 + ε) ^ M := by
    have h1 := hN1 M hM1
    have hpow_pos : (0 : ℝ) < (1 + ε) ^ M := by positivity
    rw [div_pow] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpow_pos)
    have hpow_ne : (1 + ε) ^ M ≠ 0 := hpow_pos.ne'
    have h3 : Kconst * ((1 + ε / 2) ^ M / (1 + ε) ^ M) * (1 + ε) ^ M =
        Kconst * (1 + ε / 2) ^ M := by
      field_simp
    linarith
  exact le_trans hbound1 hbound2

lemma c3_neg_rho_div_u_sum_tendsto_atTop (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) :
    Filter.Tendsto
      (fun M => ∑ k ∈ Finset.range M,
        max (0 : ℝ) (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ)))
      Filter.atTop Filter.atTop := by
  have hu_top := c3_u_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  have hstep_exp : ∀ k, (u (k + 1) : ℝ) ≤ (u k : ℝ) *
      Real.exp (max (0 : ℝ) (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ))) := by
    intro k
    have hrec := (c3_remainder_quad_rec b u v hlt hu_step hv_step k).1
    have hg_pos : 0 < Nat.gcd (u k * b k - v k) (v k * b k) :=
      Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (hv k) (hpos k))
    have hrec_r : (u (k + 1) : ℝ) * (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) =
        (u k : ℝ) - (((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hrec
    have hg_ge1 : (1 : ℝ) ≤ (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
      exact_mod_cast hg_pos
    have hu1_le : (u (k + 1) : ℝ) ≤
        (u k : ℝ) - (((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) := by
      have : (0 : ℝ) ≤ (u (k + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have huk_pos : (0 : ℝ) < (u k : ℝ) := Nat.cast_pos.2 (hu k)
    have h_eq : (u k : ℝ) - (((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) =
        (u k : ℝ) * (1 + (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ))) := by
      have huk_ne : (u k : ℝ) ≠ 0 := huk_pos.ne'
      field_simp
      ring
    have h1 : 1 + (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ)) ≤
        1 + max (0 : ℝ) (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ)) := by
      linarith [le_max_right (0 : ℝ)
        (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ))]
    have h2 : 1 + max (0 : ℝ) (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ)) ≤
        Real.exp (max (0 : ℝ) (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ))) := by
      linarith [Real.add_one_le_exp
        (max (0 : ℝ) (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ)))]
    calc (u (k + 1) : ℝ)
        ≤ (u k : ℝ) * (1 + (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ))) := by
          rw [← h_eq]; exact hu1_le
      _ ≤ (u k : ℝ) *
          Real.exp (max (0 : ℝ) (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt huk_pos)
  have hprod_exp : ∀ M, (u M : ℝ) ≤ (u 0 : ℝ) *
      Real.exp (∑ k ∈ Finset.range M,
        max (0 : ℝ) (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ))) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
      exact le_trans (hstep_exp M) (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _))
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.1 hu_top)
    (Nat.ceil (max 0 ((u 0 : ℝ) * Real.exp B)))
  refine ⟨N, fun M hM => ?_⟩
  have hu0_pos : (0 : ℝ) < (u 0 : ℝ) := Nat.cast_pos.2 (hu 0)
  have h1 : (u 0 : ℝ) * Real.exp B ≤ (u M : ℝ) := by
    have hle : (Nat.ceil (max 0 ((u 0 : ℝ) * Real.exp B)) : ℝ) ≤ (u M : ℝ) :=
      Nat.cast_le.2 (hN M hM)
    exact le_trans (le_trans (le_max_right _ _) (Nat.le_ceil _)) hle
  have h2 : Real.exp B ≤ Real.exp (∑ k ∈ Finset.range M,
      max (0 : ℝ) (-(((v k : ℤ) - ((b k : ℤ) - 1) * (u k : ℤ) : ℤ) : ℝ) / (u k : ℝ))) := by
    have := le_trans h1 (hprod_exp M)
    exact le_of_mul_le_mul_left this hu0_pos
  exact Real.exp_le_exp.1 h2

def c3_ReducedOrbitObstruction (b : ℕ → ℕ) : Prop :=
  ∀ u v : ℕ → ℕ,
    (∀ n, 0 < u n) →
    (∀ n, 0 < v n) →
    (∀ n, Nat.Coprime (u n) (v n)) →
    (∀ n, v n < u n * b n) →
    (∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ)) →
    (∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n)) →
    (∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) →
    Filter.Tendsto u Filter.atTop Filter.atTop →
    Filter.Tendsto (fun n => (((v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ) : ℤ) : ℝ) / (u n : ℝ))
      Filter.atTop (nhds 0) →
    Filter.Tendsto (fun M => ∏ k ∈ Finset.range M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)))
      Filter.atTop Filter.atTop →
    False

lemma c3_irrational_of_reduced_orbit_obstruction (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hgap : c3_ReducedOrbitObstruction b) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  intro ⟨q, hq⟩
  have hsumm := c2_summable_inv b hpos hlim
  obtain ⟨u, v, hu, hv, hcop, hsum, hlt, hu_step, hv_step⟩ :=
    c2_reduced_tail_exists b hpos hsumm q hq.symm
  have hu_top := c3_u_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  have hprod_top := c3_prod_ratio_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  have hrat := c3_reduced_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt
  have hrho_zero : Filter.Tendsto
      (fun n => (((v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ) : ℤ) : ℝ) / (u n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun n => (1 : ℝ) - ((u n * b n - v n : ℕ) : ℝ) / (u n : ℝ))
        Filter.atTop (nhds 0) := by
      simpa only [sub_self] using hrat.const_sub (1 : ℝ)
    refine h1.congr (fun n => ?_)
    have hun : (u n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu n).ne'
    have hsub : ((u n * b n - v n : ℕ) : ℝ) = (u n : ℝ) * (b n : ℝ) - (v n : ℝ) := by
      rw [Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul]
    rw [hsub]
    push_cast
    field_simp
    ring
  exact hgap u v hu hv hcop hlt hsum hu_step hv_step hu_top hrho_zero hprod_top

lemma c3_shifted_quad_dynamics (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) (n : ℕ) :
    let t : ℕ → ℝ := fun k => ((u k * b k - v k : ℕ) : ℝ) / (u k : ℝ)
    let X : ℕ → ℝ := fun k => (b k : ℝ) - t k / 2
    X (n + 1) = (X n) ^ 2 / t n + (2 * t (n + 1) - t n) / 4 := by
  dsimp only
  have hu_nat : u (n + 1) * Nat.gcd (u n * b n - v n) (v n * b n) = u n * b n - v n := by
    rw [hu_step n]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hv_nat : v (n + 1) * Nat.gcd (u n * b n - v n) (v n * b n) = v n * b n := by
    rw [hv_step n]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hu_real : (u (n + 1) : ℝ) * (Nat.gcd (u n * b n - v n) (v n * b n) : ℝ) =
      (u n : ℝ) * (b n : ℝ) - (v n : ℝ) := by
    have h := congr_arg (fun x : ℕ => (x : ℝ)) hu_nat
    simp only [Nat.cast_mul, Nat.cast_sub (le_of_lt (hlt n))] at h
    exact h
  have hv_real : (v (n + 1) : ℝ) * (Nat.gcd (u n * b n - v n) (v n * b n) : ℝ) =
      (v n : ℝ) * (b n : ℝ) := by
    exact_mod_cast hv_nat
  have hsub_n : ((u n * b n - v n : ℕ) : ℝ) = (u n : ℝ) * (b n : ℝ) - (v n : ℝ) := by
    rw [Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul]
  have hsub_n1 : ((u (n + 1) * b (n + 1) - v (n + 1) : ℕ) : ℝ) =
      (u (n + 1) : ℝ) * (b (n + 1) : ℝ) - (v (n + 1) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt (hlt (n + 1))), Nat.cast_mul]
  have hun : (u n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu n).ne'
  have hun1 : (u (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu (n + 1)).ne'
  have hgn : (Nat.gcd (u n * b n - v n) (v n * b n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (hv n) (hpos n))).ne'
  have hsub_ne : (u n : ℝ) * (b n : ℝ) - (v n : ℝ) ≠ 0 := by
    have hpos_sub : (0 : ℝ) < (u n : ℝ) * (b n : ℝ) - (v n : ℝ) := by
      have : (v n : ℝ) < (u n : ℝ) * (b n : ℝ) := by exact_mod_cast hlt n
      linarith
    exact hpos_sub.ne'
  have hvu1 : (v (n + 1) : ℝ) / (u (n + 1) : ℝ) =
      ((v n : ℝ) * (b n : ℝ)) / ((u n : ℝ) * (b n : ℝ) - (v n : ℝ)) := by
    rw [div_eq_div_iff hun1 hsub_ne]
    have hmul : (v (n + 1) : ℝ) * ((u n : ℝ) * (b n : ℝ) - (v n : ℝ)) *
        (Nat.gcd (u n * b n - v n) (v n * b n) : ℝ) =
        ((v n : ℝ) * (b n : ℝ)) * (u (n + 1) : ℝ) *
        (Nat.gcd (u n * b n - v n) (v n * b n) : ℝ) := by
      calc (v (n + 1) : ℝ) * ((u n : ℝ) * (b n : ℝ) - (v n : ℝ)) *
            (Nat.gcd (u n * b n - v n) (v n * b n) : ℝ)
          = ((v (n + 1) : ℝ) * (Nat.gcd (u n * b n - v n) (v n * b n) : ℝ)) *
            ((u n : ℝ) * (b n : ℝ) - (v n : ℝ)) := by ring
        _ = ((v n : ℝ) * (b n : ℝ)) *
            ((u (n + 1) : ℝ) * (Nat.gcd (u n * b n - v n) (v n * b n) : ℝ)) := by
            rw [hv_real, ← hu_real]
        _ = ((v n : ℝ) * (b n : ℝ)) * (u (n + 1) : ℝ) *
            (Nat.gcd (u n * b n - v n) (v n * b n) : ℝ) := by ring
    exact mul_right_cancel₀ hgn hmul
  rw [hsub_n, hsub_n1]
  have htn : ((u n : ℝ) * (b n : ℝ) - (v n : ℝ)) / (u n : ℝ) =
      (b n : ℝ) - (v n : ℝ) / (u n : ℝ) := by
    field_simp
  have hbr_ne : (b n : ℝ) - (v n : ℝ) / (u n : ℝ) ≠ 0 := by
    rw [← htn]
    exact div_ne_zero hsub_ne hun
  have hvu1' : (v (n + 1) : ℝ) / (u (n + 1) : ℝ) =
      ((v n : ℝ) / (u n : ℝ) * (b n : ℝ)) / ((b n : ℝ) - (v n : ℝ) / (u n : ℝ)) := by
    rw [hvu1, div_eq_div_iff hsub_ne hbr_ne]
    field_simp
  have hb1 : (b (n + 1) : ℝ) - ((u (n + 1) : ℝ) * (b (n + 1) : ℝ) - (v (n + 1) : ℝ)) /
      (u (n + 1) : ℝ) / 2 =
      (v (n + 1) : ℝ) / (u (n + 1) : ℝ) +
      ((u (n + 1) : ℝ) * (b (n + 1) : ℝ) - (v (n + 1) : ℝ)) / (u (n + 1) : ℝ) / 2 := by
    field_simp
    ring
  rw [hb1, hvu1', htn]
  have hquad : ∀ (x y : ℝ), x - y ≠ 0 →
      y * x / (x - y) = (x - (x - y) / 2) ^ 2 / (x - y) - (x - y) / 4 := by
    intro x y hxy
    field_simp [hxy]
    ring
  rw [hquad (b n : ℝ) ((v n : ℝ) / (u n : ℝ)) hbr_ne]
  ring

lemma c3_vu_eventually_near_b_sub_one (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n) :
    ∀ᶠ n in Filter.atTop, |(v n : ℝ) / (u n : ℝ) - ((b n : ℝ) - 1)| < (1 / 2 : ℝ) := by
  have hrat := c3_reduced_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt
  have hm := (Metric.tendsto_atTop.1 hrat) (1 / 2 : ℝ) (by norm_num)
  filter_upwards [Filter.eventually_atTop.2 hm] with n hn
  rw [Real.dist_eq] at hn
  have hun : (u n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu n).ne'
  have hsub : ((u n * b n - v n : ℕ) : ℝ) / (u n : ℝ) - 1 =
      -((v n : ℝ) / (u n : ℝ) - ((b n : ℝ) - 1)) := by
    rw [Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul]
    field_simp
    ring
  rw [hsub, abs_neg] at hn
  exact hn

lemma c3_eventually_two_abs_rho_lt_u (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n) :
    ∀ᶠ n in Filter.atTop, 2 * |(v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ)| < (u n : ℤ) := by
  filter_upwards [c3_vu_eventually_near_b_sub_one b u v hpos hlim hu hv hsum hlt] with n hn
  have hu_pos : (0 : ℝ) < (u n : ℝ) := Nat.cast_pos.2 (hu n)
  have h1 : |((v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ) : ℝ)| < (u n : ℝ) / 2 := by
    have heq : ((v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ) : ℝ) =
        (u n : ℝ) * ((v n : ℝ) / (u n : ℝ) - ((b n : ℝ) - 1)) := by
      have hun : (u n : ℝ) ≠ 0 := hu_pos.ne'
      push_cast
      field_simp
    rw [heq, abs_mul, abs_of_pos hu_pos]
    nlinarith
  have h2 : (2 * |(v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ)| : ℝ) < (u n : ℝ) := by
    push_cast at h1 ⊢
    linarith
  exact_mod_cast h2

lemma c3_b_eq_deterministic_round (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n) :
    ∀ᶠ n in Filter.atTop, b n = (2 * v n + u n) / (2 * u n) + 1 := by
  filter_upwards [c3_eventually_two_abs_rho_lt_u b u v hpos hlim hu hv hsum hlt] with n hn
  have hun : 0 < u n := hu n
  have hbn : 1 ≤ b n := hpos n
  have hbounds : 2 * (b n - 1) * u n < 2 * v n + u n ∧ 2 * v n + u n < 2 * b n * u n := by
    have h1 := le_abs_self ((v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ))
    have h2 := neg_le_abs ((v n : ℤ) - ((b n : ℤ) - 1) * (u n : ℤ))
    have hexp : ((b n : ℤ) - 1) * (u n : ℤ) = (b n : ℤ) * (u n : ℤ) - (u n : ℤ) := by ring
    zify [hbn]
    constructor <;> linarith
  have hdiv : (2 * v n + u n) / (2 * u n) = b n - 1 := by
    have hlo : (b n - 1) * (2 * u n) ≤ 2 * v n + u n := by linarith [hbounds.1]
    have hhi : 2 * v n + u n < ((b n - 1) + 1) * (2 * u n) := by
      have : (b n - 1) + 1 = b n := Nat.sub_add_cancel hbn
      rw [this]
      linarith [hbounds.2]
    have h1 : b n - 1 ≤ (2 * v n + u n) / (2 * u n) :=
      (Nat.le_div_iff_mul_le (by omega)).2 hlo
    have h2 : (2 * v n + u n) / (2 * u n) < (b n - 1) + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 hhi
    omega
  omega

lemma c3_coprime_g_u (b u v : ℕ → ℕ) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hlt : ∀ n, v n < u n * b n) (n : ℕ) :
    Nat.Coprime (Nat.gcd (u n * b n - v n) (v n * b n)) (u n) := by
  refine Nat.coprime_of_dvd (fun p hp hpg hpu => ?_)
  have hsub : p ∣ u n * b n - v n := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hub : p ∣ u n * b n := dvd_mul_of_dvd_left hpu (b n)
  have hv_eq : v n = u n * b n - (u n * b n - v n) := by
    have := le_of_lt (hlt n)
    omega
  have hpv : p ∣ v n := by
    rw [hv_eq]
    exact Nat.dvd_sub hub hsub
  exact hp.not_dvd_one ((hcop n).gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)

lemma c3_g_dvd_b_sq (b u v : ℕ → ℕ) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hlt : ∀ n, v n < u n * b n) (n : ℕ) :
    Nat.gcd (u n * b n - v n) (v n * b n) ∣ b n ^ 2 := by
  set g := Nat.gcd (u n * b n - v n) (v n * b n)
  have h1 : g ∣ (u n * b n - v n) * b n := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (b n)
  have h2 : g ∣ v n * b n := Nat.gcd_dvd_right _ _
  have hsum : (u n * b n - v n) * b n + v n * b n = u n * b n ^ 2 := by
    have hle : v n ≤ u n * b n := le_of_lt (hlt n)
    zify [hle]
    ring
  have hdvd : g ∣ u n * b n ^ 2 := by
    rw [← hsum]
    exact dvd_add h1 h2
  exact (c3_coprime_g_u b u v hcop hlt n).dvd_of_dvd_mul_left hdvd

lemma c4_toy_gcd_free_qr_and_mod4_lock (b u v : ℕ → ℕ)
    (_hpos : ∀ n, 0 < b n) (_hu : ∀ n, 0 < u n) (_hv : ∀ n, 0 < v n)
    (hcop : ∀ n, Nat.Coprime (u n) (v n)) (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (n : ℕ) (hg : Nat.gcd (u n * b n - v n) (v n * b n) = 1) :
    let ρ : ℕ → ℤ := fun k => (v k : ℤ) - (u k : ℤ) * ((b k : ℤ) - 1)
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u (n + 1) : ℤ) →
      ∃ x : ℤ, x ^ 2 ≡ ρ n * ρ (n + 1) [ZMOD p]) ∧
    ((4 : ℤ) ∣ (u (n + 1) : ℤ) → ρ n * ρ (n + 1) ≡ 1 [ZMOD 4]) := by
  intro ρ
  have hu1 : u (n + 1) = u n * b n - v n := by
    rw [hu_step n, hg, Nat.div_one]
  have hv1 : v (n + 1) = v n * b n := by
    rw [hv_step n, hg, Nat.div_one]
  have hu1z : (u (n + 1) : ℤ) = (u n : ℤ) * (b n : ℤ) - (v n : ℤ) := by
    rw [hu1, Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul]
  have hv1z : (v (n + 1) : ℤ) = (v n : ℤ) * (b n : ℤ) := by
    rw [hv1, Nat.cast_mul]
  have hrel : ρ (n + 1) - (b n : ℤ) ^ 2 * ρ n =
      (u (n + 1) : ℤ) * ((b n : ℤ) * ((b n : ℤ) - 1) - ((b (n + 1) : ℤ) - 1)) := by
    dsimp only [ρ]
    rw [hv1z]
    linear_combination -((b n : ℤ) * ((b n : ℤ) - 1)) * hu1z
  have hdvd : (u (n + 1) : ℤ) ∣ ρ n * ρ (n + 1) - ((b n : ℤ) * ρ n) ^ 2 := by
    refine ⟨ρ n * ((b n : ℤ) * ((b n : ℤ) - 1) - ((b (n + 1) : ℤ) - 1)), ?_⟩
    linear_combination ρ n * hrel
  refine ⟨?_, ?_⟩
  · intro p _hp hpdvd
    refine ⟨(b n : ℤ) * ρ n, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact dvd_trans hpdvd hdvd
  · intro h4dvd
    have h2u : (2 : ℕ) ∣ u (n + 1) := by
      have h2z : (2 : ℤ) ∣ (u (n + 1) : ℤ) := dvd_trans (by norm_num : (2 : ℤ) ∣ 4) h4dvd
      exact_mod_cast h2z
    have hnv : ¬ (2 : ℕ) ∣ v (n + 1) := by
      intro h2v
      have h2g : 2 ∣ Nat.gcd (u (n + 1)) (v (n + 1)) := Nat.dvd_gcd h2u h2v
      rw [(hcop (n + 1)).gcd_eq_one] at h2g
      omega
    have hnb : ¬ (2 : ℕ) ∣ b n := by
      intro h2b
      exact hnv (hv1 ▸ dvd_mul_of_dvd_right h2b (v n))
    have hnv0 : ¬ (2 : ℕ) ∣ v n := by
      intro h2v0
      exact hnv (hv1 ▸ dvd_mul_of_dvd_left h2v0 (b n))
    have hmod_b : (b n : ℤ) % 2 = 1 := by omega
    have hmod_v : (v n : ℤ) % 2 = 1 := by omega
    have hmod_u1 : (u (n + 1) : ℤ) % 2 = 0 := by omega
    have hmod_ub : ((u n : ℤ) * (b n : ℤ)) % 2 = 1 := by
      have heq : (u n : ℤ) * (b n : ℤ) = (u (n + 1) : ℤ) + (v n : ℤ) := by linarith [hu1z]
      omega
    have hmod_un : (u n : ℤ) % 2 = 1 := by
      rw [Int.mul_emod, hmod_b] at hmod_ub
      omega
    have hmod_rho : ρ n % 2 = 1 := by
      dsimp only [ρ]
      have h1 : (v n : ℤ) - (u n : ℤ) * ((b n : ℤ) - 1) = (u n : ℤ) - (u (n + 1) : ℤ) := by
        linarith [hu1z]
      rw [h1]
      omega
    have hmod_x : ((b n : ℤ) * ρ n) % 2 = 1 := by
      rw [Int.mul_emod, hmod_b, hmod_rho]
      norm_num
    have hx4 : ((b n : ℤ) * ρ n) ^ 2 ≡ 1 [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      have hodd : ∃ t : ℤ, (b n : ℤ) * ρ n = 2 * t + 1 := ⟨((b n : ℤ) * ρ n) / 2, by omega⟩
      rcases hodd with ⟨t, ht⟩
      refine ⟨-(t * (t + 1)), ?_⟩
      rw [ht]
      ring
    have h4mod : ((b n : ℤ) * ρ n) ^ 2 ≡ ρ n * ρ (n + 1) [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      exact dvd_trans h4dvd hdvd
    exact h4mod.symm.trans hx4

lemma c4_reduced_step_of_hsum (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (u n : ℝ) / (v n : ℝ) = ∑' k, (1 : ℝ) / (b (n + k) : ℝ)) :
    (∀ n, v n < u n * b n) ∧
    (∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n)) ∧
    (∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) := by
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  have htail_eq : ∀ n, (u n : ℝ) / (v n : ℝ) =
      (1 : ℝ) / (b n : ℝ) + (u (n + 1) : ℝ) / (v (n + 1) : ℝ) := by
    intro n
    rw [hsum n, hsum (n + 1)]
    have hsh : Summable (fun k => (1 : ℝ) / (b (n + k) : ℝ)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).2 hsumm
    rw [hsh.tsum_eq_zero_add]
    simp only [Nat.add_zero]
    congr 1
    apply tsum_congr
    intro k
    have hk : n + (k + 1) = (n + 1) + k := by omega
    rw [hk]
  have hlt : ∀ n, v n < u n * b n := by
    intro n
    have hbn : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.2 (hpos n)
    have hvn : (0 : ℝ) < (v n : ℝ) := Nat.cast_pos.2 (hv n)
    have hnext_pos : (0 : ℝ) < (u (n + 1) : ℝ) / (v (n + 1) : ℝ) :=
      div_pos (Nat.cast_pos.2 (hu (n + 1))) (Nat.cast_pos.2 (hv (n + 1)))
    have hgt : (1 : ℝ) / (b n : ℝ) < (u n : ℝ) / (v n : ℝ) := by
      linarith [htail_eq n]
    have hmul : (v n : ℝ) < (u n : ℝ) * (b n : ℝ) := by
      have h1 := (div_lt_div_iff₀ hbn hvn).1 hgt
      linarith
    exact_mod_cast hmul
  have hrat_eq : ∀ n, u (n + 1) * (v n * b n) = v (n + 1) * (u n * b n - v n) := by
    intro n
    have hbn : (b n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (hpos n))
    have hvn : (v n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (hv n))
    have hvn1 : (v (n + 1) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (hv (n + 1)))
    have heq : (u (n + 1) : ℝ) / (v (n + 1) : ℝ) =
        ((u n * b n - v n : ℕ) : ℝ) / ((v n * b n : ℕ) : ℝ) := by
      have h1 : (u (n + 1) : ℝ) / (v (n + 1) : ℝ) =
          (u n : ℝ) / (v n : ℝ) - (1 : ℝ) / (b n : ℝ) := by linarith [htail_eq n]
      rw [h1, Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul, Nat.cast_mul]
      field_simp [hbn, hvn]
    have hcross : (u (n + 1) : ℝ) * ((v n * b n : ℕ) : ℝ) =
        (v (n + 1) : ℝ) * ((u n * b n - v n : ℕ) : ℝ) := by
      have hden : ((v n * b n : ℕ) : ℝ) ≠ 0 := by
        rw [Nat.cast_mul]; exact mul_ne_zero hvn hbn
      rw [mul_comm (v (n + 1) : ℝ)]
      exact (div_eq_div_iff hvn1 hden).1 heq
    exact_mod_cast hcross
  have hsteps : ∀ n,
      u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n) ∧
      v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n) := by
    intro n
    set A := u n * b n - v n
    set B := v n * b n
    set g := Nat.gcd A B
    have hA_pos : 0 < A := Nat.sub_pos_of_lt (hlt n)
    have hB_pos : 0 < B := Nat.mul_pos (hv n) (hpos n)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA_pos
    have hcop_AB : Nat.Coprime (A / g) (B / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul_div : u (n + 1) * (B / g) = v (n + 1) * (A / g) := by
      have h1 : g * (u (n + 1) * (B / g)) = g * (v (n + 1) * (A / g)) := by
        calc g * (u (n + 1) * (B / g))
            = u (n + 1) * (g * (B / g)) := by ring
          _ = u (n + 1) * B := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)]
          _ = v (n + 1) * A := hrat_eq n
          _ = v (n + 1) * (g * (A / g)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)]
          _ = g * (v (n + 1) * (A / g)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hu_dvd : u (n + 1) ∣ A / g :=
      (hcop (n + 1)).dvd_of_dvd_mul_left ⟨B / g, hmul_div.symm⟩
    have hA_dvd : A / g ∣ u (n + 1) :=
      hcop_AB.dvd_of_dvd_mul_right ⟨v (n + 1), by linarith [hmul_div]⟩
    have hu_eq : u (n + 1) = A / g := Nat.dvd_antisymm hu_dvd hA_dvd
    have hv_eq : v (n + 1) = B / g := by
      have h2 : (A / g) * (B / g) = (A / g) * v (n + 1) := by
        calc (A / g) * (B / g) = u (n + 1) * (B / g) := by rw [hu_eq]
          _ = v (n + 1) * (A / g) := hmul_div
          _ = (A / g) * v (n + 1) := by ring
      have hAg_pos : 0 < A / g := hu_eq ▸ hu (n + 1)
      exact (Nat.eq_of_mul_eq_mul_left hAg_pos h2).symm
    exact ⟨hu_eq, hv_eq⟩
  exact ⟨hlt, fun n => (hsteps n).1, fun n => (hsteps n).2⟩

lemma c4_prod_deviation_tendsto_atTop (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (u n : ℝ) / (v n : ℝ) = ∑' k, (1 : ℝ) / (b (n + k) : ℝ)) :
    Filter.Tendsto (fun n => ∏ k ∈ Finset.range n, ((b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))))
      Filter.atTop Filter.atTop := by
  have ⟨hlt, hu_step, hv_step⟩ := c4_reduced_step_of_hsum b u v hpos hlim hu hv hcop hsum
  exact c3_prod_ratio_tendsto_atTop b u v hpos hlim hu hv hcop
    (fun n => (hsum n).symm) hlt hu_step hv_step

lemma c4_irrational_of_not_tendsto_prod_deviation (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hbd : ¬ Filter.Tendsto (fun n => ∏ k ∈ Finset.range n, ((b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))))
      Filter.atTop Filter.atTop) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  intro ⟨q, hq⟩
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  obtain ⟨u, v, hu, hv, hcop, hsum, _hlt, _hu_step, _hv_step⟩ :=
    c2_reduced_tail_exists b hpos hsumm q hq.symm
  exact hbd (c4_prod_deviation_tendsto_atTop b u v hpos hlim hu hv hcop (fun n => (hsum n).symm))

lemma c4_gcd_free_long_blocks (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (u n : ℝ) / (v n : ℝ) = ∑' k, (1 : ℝ) / (b (n + k) : ℝ))
    (L N₀ : ℕ) :
    ∃ N ≥ N₀, ∀ k ∈ Finset.Ico N (N + L),
      Nat.gcd (u k * b k - v k) (v k * b k) = 1 ∧
      (v k : ℤ) ≠ (u k : ℤ) * ((b k : ℤ) - 1) := by
  by_cases hL : L = 0
  · subst hL
    exact ⟨N₀, le_refl N₀, fun k hk => by simp only [Nat.add_zero, Finset.Ico_self, Finset.notMem_empty] at hk⟩
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL
  have ⟨hlt, hu_step, hv_step⟩ := c4_reduced_step_of_hsum b u v hpos hlim hu hv hcop hsum
  have hu_top : Filter.Tendsto u Filter.atTop Filter.atTop :=
    c3_u_tendsto_atTop b u v hpos hlim hu hv hcop (fun n => (hsum n).symm) hlt hu_step hv_step
  have hge2 : ∀ᶠ k in Filter.atTop, 2 ≤ u k :=
    hu_top.eventually (Filter.eventually_ge_atTop 2)
  rw [Filter.eventually_atTop] at hge2
  obtain ⟨N₁, hN₁⟩ := hge2
  set M₀ := max N₀ N₁
  have hne_rho : ∀ k ≥ M₀, (v k : ℤ) ≠ (u k : ℤ) * ((b k : ℤ) - 1) := by
    intro k hk heq
    have huk : 2 ≤ u k := hN₁ k (le_trans (le_max_right N₀ N₁) hk)
    have hdvd_z : (u k : ℤ) ∣ (v k : ℤ) := ⟨(b k : ℤ) - 1, heq⟩
    have hdvd : u k ∣ v k := Int.ofNat_dvd.1 hdvd_z
    have hg : u k ∣ Nat.gcd (u k) (v k) := Nat.dvd_gcd (dvd_refl _) hdvd
    rw [(hcop k).gcd_eq_one] at hg
    have hle : u k ≤ 1 := Nat.le_of_dvd (by norm_num) hg
    omega
  by_contra hcontra
  push Not at hcontra
  set g : ℕ → ℕ := fun k => Nat.gcd (u k * b k - v k) (v k * b k)
  have hg_pos : ∀ k, 0 < g k := fun k =>
    Nat.gcd_pos_of_pos_left (v k * b k) (Nat.sub_pos_of_lt (hlt k))
  have hblock : ∀ j : ℕ, 2 ≤ ∏ k ∈ Finset.Ico (M₀ + j * L) (M₀ + (j + 1) * L), g k := by
    intro j
    have hNj : M₀ + j * L ≥ N₀ := by
      have : N₀ ≤ M₀ := le_max_left N₀ N₁
      omega
    obtain ⟨k, hk_mem, hk_bad⟩ := hcontra (M₀ + j * L) hNj
    have hk_ge : k ≥ M₀ := by
      have h1 := (Finset.mem_Ico.1 hk_mem).1
      omega
    have hgk_ne : g k ≠ 1 := fun h1 => hne_rho k hk_ge (hk_bad h1)
    have hgk_ge2 : 2 ≤ g k := by
      have := hg_pos k
      omega
    have hk_mem' : k ∈ Finset.Ico (M₀ + j * L) (M₀ + (j + 1) * L) := by
      have h1 : M₀ + j * L + L = M₀ + (j + 1) * L := by ring
      rwa [← h1]
    have hprod_pos : 0 < ∏ i ∈ Finset.Ico (M₀ + j * L) (M₀ + (j + 1) * L), g i :=
      Finset.prod_pos (fun i _ => hg_pos i)
    have hdvd : g k ∣ ∏ i ∈ Finset.Ico (M₀ + j * L) (M₀ + (j + 1) * L), g i :=
      Finset.dvd_prod_of_mem g hk_mem'
    exact le_trans hgk_ge2 (Nat.le_of_dvd hprod_pos hdvd)
  have hprod_ge_nat : ∀ m : ℕ, 2 ^ m ≤ ∏ k ∈ Finset.range (M₀ + m * L), g k := by
    intro m
    have hico : 2 ^ m ≤ ∏ k ∈ Finset.Ico M₀ (M₀ + m * L), g k := by
      induction m with
      | zero => simp only [pow_zero, zero_mul, add_zero, Finset.Ico_self, Finset.prod_empty, le_refl]
      | succ m ih =>
        have hsplit : ∏ k ∈ Finset.Ico M₀ (M₀ + (m + 1) * L), g k =
            (∏ k ∈ Finset.Ico M₀ (M₀ + m * L), g k) *
            (∏ k ∈ Finset.Ico (M₀ + m * L) (M₀ + (m + 1) * L), g k) := by
          rw [← Finset.prod_Ico_consecutive (f := g)]
          · omega
          · nlinarith
        rw [hsplit, pow_succ]
        exact Nat.mul_le_mul ih (hblock m)
    have hsplit0 : ∏ k ∈ Finset.range (M₀ + m * L), g k =
        (∏ k ∈ Finset.range M₀, g k) *
        (∏ k ∈ Finset.Ico M₀ (M₀ + m * L), g k) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      exact (Finset.prod_Ico_consecutive (f := g) (Nat.zero_le M₀) (by omega)).symm
    have hpre : 1 ≤ ∏ k ∈ Finset.range M₀, g k :=
      Finset.prod_pos (fun k _ => hg_pos k)
    rw [hsplit0]
    exact le_trans (by simpa using hico) (Nat.mul_le_mul hpre hico)
  have hprod_ge : ∀ m : ℕ, (2 : ℝ) ^ m ≤ ∏ k ∈ Finset.range (M₀ + m * L), (g k : ℝ) := by
    intro m
    have h1 : ((2 ^ m : ℕ) : ℝ) ≤ ((∏ k ∈ Finset.range (M₀ + m * L), g k : ℕ) : ℝ) := by
      exact_mod_cast hprod_ge_nat m
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using h1
  set c : ℝ := ((3 : ℝ) / 2) ^ ((1 : ℝ) / (L : ℝ))
  have hc_gt1 : 1 < c := Real.one_lt_rpow (by norm_num) (by positivity)
  have hc_pow : c ^ L = (3 : ℝ) / 2 := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
    rw [one_div_mul_cancel hL_ne, Real.rpow_one]
  have hsub := c3_subexp_u_mul_prod_g b u v hpos hlim hu hv (fun n => (hsum n).symm) hlt hu_step
    (c - 1) (by linarith)
  rw [Filter.eventually_atTop] at hsub
  obtain ⟨M₁, hM₁⟩ := hsub
  have hgrow : Filter.Tendsto (fun m : ℕ => ((4 : ℝ) / 3) ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rw [Filter.tendsto_atTop] at hgrow
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.1 (hgrow (c ^ M₀ + 1))
  set m := max m₁ M₁
  have hm_ge1 : m₁ ≤ m := le_max_left m₁ M₁
  have hM_ge : M₁ ≤ M₀ + m * L := by
    have : M₁ ≤ m := le_max_right m₁ M₁
    have : m ≤ m * L := Nat.le_mul_of_pos_right m hL_pos
    omega
  have hub := hM₁ (M₀ + m * L) hM_ge
  have h1c : 1 + (c - 1) = c := by ring
  rw [h1c] at hub
  have hu_ge1 : (1 : ℝ) ≤ (u (M₀ + m * L) : ℝ) := by exact_mod_cast hu (M₀ + m * L)
  have h2m_le : (2 : ℝ) ^ m ≤ c ^ (M₀ + m * L) := by
    calc (2 : ℝ) ^ m
        ≤ ∏ k ∈ Finset.range (M₀ + m * L), (g k : ℝ) := hprod_ge m
      _ ≤ (u (M₀ + m * L) : ℝ) * ∏ k ∈ Finset.range (M₀ + m * L), (g k : ℝ) :=
        le_mul_of_one_le_left (by positivity) hu_ge1
      _ ≤ c ^ (M₀ + m * L) := hub
  have hcm : c ^ (M₀ + m * L) = c ^ M₀ * ((3 : ℝ) / 2) ^ m := by
    rw [pow_add, mul_comm m L, pow_mul, hc_pow]
  rw [hcm] at h2m_le
  have hdiv : ((4 : ℝ) / 3) ^ m ≤ c ^ M₀ := by
    have hpos32 : (0 : ℝ) < ((3 : ℝ) / 2) ^ m := by positivity
    have h43 : ((4 : ℝ) / 3) ^ m * ((3 : ℝ) / 2) ^ m = (2 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    nlinarith [h2m_le, h43, hpos32]
  have hcontra2 := hm₁ m hm_ge1
  linarith

def c5_P (b u v : ℕ → ℕ) (n : ℕ) : ℕ :=
  u n * ∏ k ∈ Finset.range n, Nat.gcd (u k * b k - v k) (v k * b k)

lemma c5_P_pos (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (n : ℕ) :
    0 < c5_P b u v n := by
  dsimp only [c5_P]
  apply Nat.mul_pos (hu n)
  apply Finset.prod_pos
  intro k _
  exact Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (hv k) (hpos k))

lemma c5_P_second_order_rec (b u v : ℕ → ℕ)
    (_hpos : ∀ n, 0 < b n) (_hu : ∀ n, 0 < u n) (_hv : ∀ n, 0 < v n)
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n))
    (n : ℕ) :
    c5_P b u v (n + 2) + b n ^ 2 * c5_P b u v n =
      (b (n + 1) + b n) * c5_P b u v (n + 1) := by
  let g : ℕ → ℕ := fun k => Nat.gcd (u k * b k - v k) (v k * b k)
  let G : ℕ → ℕ := fun m => ∏ k ∈ Finset.range m, g k
  have hP_step : ∀ m, c5_P b u v (m + 1) + v m * G m = b m * c5_P b u v m := by
    intro m
    have hG : G (m + 1) = G m * g m := Finset.prod_range_succ g m
    have hP1 : c5_P b u v (m + 1) = (u m * b m - v m) * G m := by
      dsimp only [c5_P, G, g] at hG ⊢
      rw [hG, hu_step m]
      have hdvd : g m ∣ u m * b m - v m := Nat.gcd_dvd_left _ _
      calc
        ((u m * b m - v m) / g m) * (G m * g m)
            = ((u m * b m - v m) / g m * g m) * G m := by ring
        _ = (u m * b m - v m) * G m := by rw [Nat.div_mul_cancel hdvd]
    rw [hP1]
    have hle : v m ≤ u m * b m := le_of_lt (hlt m)
    have hsub : (u m * b m - v m) * G m + v m * G m = (u m * b m) * G m := by
      rw [← add_mul, Nat.sub_add_cancel hle]
    rw [hsub]
    dsimp only [c5_P, G, g]
    ring
  have hQ_step : ∀ m, v (m + 1) * G (m + 1) = b m * (v m * G m) := by
    intro m
    have hG : G (m + 1) = G m * g m := Finset.prod_range_succ g m
    rw [hG, hv_step m]
    have hdvd : g m ∣ v m * b m := Nat.gcd_dvd_right _ _
    calc
      (v m * b m / g m) * (G m * g m)
          = (v m * b m / g m * g m) * G m := by ring
      _ = (v m * b m) * G m := by rw [Nat.div_mul_cancel hdvd]
      _ = b m * (v m * G m) := by ring
  have hP1 := hP_step n
  have hP2 := hP_step (n + 1)
  rw [hQ_step n] at hP2
  have hcancel :
      c5_P b u v (n + 2) + b n ^ 2 * c5_P b u v n + b n * (v n * G n) =
      (b (n + 1) + b n) * c5_P b u v (n + 1) + b n * (v n * G n) := by
    calc
      c5_P b u v (n + 2) + b n ^ 2 * c5_P b u v n + b n * (v n * G n)
          = (c5_P b u v (n + 2) + b n * (v n * G n)) + b n * (b n * c5_P b u v n) := by ring
      _ = b (n + 1) * c5_P b u v (n + 1) + b n * (c5_P b u v (n + 1) + v n * G n) := by
            rw [hP2, ← hP1]
      _ = (b (n + 1) + b n) * c5_P b u v (n + 1) + b n * (v n * G n) := by ring
  exact Nat.add_right_cancel hcancel

lemma c5_P_ne_succ_of_two_le_u (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hv : ∀ n, 0 < v n)
    (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (n : ℕ) (hu2 : 2 ≤ u n) :
    c5_P b u v (n + 1) ≠ c5_P b u v n := by
  let g : ℕ → ℕ := fun k => Nat.gcd (u k * b k - v k) (v k * b k)
  let G : ℕ → ℕ := fun m => ∏ k ∈ Finset.range m, g k
  have hGpos : 0 < G n := by
    apply Finset.prod_pos
    intro k _
    exact Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (hv k) (hpos k))
  have hP1 : c5_P b u v (n + 1) + v n * G n = b n * c5_P b u v n := by
    have hG : G (n + 1) = G n * g n := Finset.prod_range_succ g n
    have hP_eq : c5_P b u v (n + 1) = (u n * b n - v n) * G n := by
      dsimp only [c5_P, G, g] at hG ⊢
      rw [hG, hu_step n]
      have hdvd : g n ∣ u n * b n - v n := Nat.gcd_dvd_left _ _
      calc
        ((u n * b n - v n) / g n) * (G n * g n)
            = ((u n * b n - v n) / g n * g n) * G n := by ring
        _ = (u n * b n - v n) * G n := by rw [Nat.div_mul_cancel hdvd]
    rw [hP_eq, ← add_mul, Nat.sub_add_cancel (le_of_lt (hlt n))]
    dsimp only [c5_P, G, g]
    ring
  intro heq
  rw [heq] at hP1
  have hmul : (u n + v n) * G n = (b n * u n) * G n := by
    dsimp only [c5_P, G, g] at hP1
    calc
      (u n + v n) * G n = u n * G n + v n * G n := by ring
      _ = b n * (u n * G n) := hP1
      _ = (b n * u n) * G n := by ring
  have hlin : u n + v n = b n * u n := Nat.eq_of_mul_eq_mul_right hGpos hmul
  have hdvd_sum : u n ∣ u n + v n := by
    rw [hlin]
    exact dvd_mul_left (u n) (b n)
  have hdvd_v : u n ∣ v n := (Nat.dvd_add_right (dvd_refl (u n))).mp hdvd_sum
  have hdvd_one : u n ∣ 1 := by
    rw [← (hcop n).gcd_eq_one]
    exact Nat.dvd_gcd (dvd_refl (u n)) hdvd_v
  have hu1 : u n ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd_one
  omega

lemma c5_P_ne_succ_eventually (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) :
    ∀ᶠ n in Filter.atTop, c5_P b u v (n + 1) ≠ c5_P b u v n := by
  have hu_top := c3_u_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  have hu_ge2 : ∀ᶠ n in Filter.atTop, 2 ≤ u n :=
    hu_top.eventually (Filter.eventually_ge_atTop 2)
  exact hu_ge2.mono fun n hn => c5_P_ne_succ_of_two_le_u b u v hpos hv hcop hlt hu_step n hn

lemma c5_P_tendsto_atTop (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) :
    Filter.Tendsto (c5_P b u v) Filter.atTop Filter.atTop := by
  have hu_top := c3_u_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  refine Filter.tendsto_atTop_mono (fun n => ?_) hu_top
  dsimp only [c5_P]
  have hGpos : 1 ≤ ∏ k ∈ Finset.range n, Nat.gcd (u k * b k - v k) (v k * b k) :=
    Finset.prod_pos fun k _ => Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (hv k) (hpos k))
  exact Nat.le_mul_of_pos_right (u n) hGpos

lemma c5_P_ratio_tendsto_one (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) :
    Filter.Tendsto (fun n => (c5_P b u v n : ℝ) / (c5_P b u v (n + 1) : ℝ))
      Filter.atTop (nhds 1) := by
  have hb_ratio : Filter.Tendsto (fun n => (b (n + 1) : ℝ) / ((b n : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
    have hnum : Filter.Tendsto (fun n => (b (n + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (n + 1))))
        Filter.atTop (nhds 1) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have hden : Filter.Tendsto (fun n => ((b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) ^ 2)
        Filter.atTop (nhds (1 ^ 2)) :=
      hlim.pow 2
    have hdiv := hnum.div hden (by norm_num)
    have h1 : (1 : ℝ) / 1 ^ 2 = 1 := by norm_num
    rw [h1] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [Pi.div_apply]
    have hpow : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have h2ne : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
    have hbne : (b n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos n))
    rw [hpow]
    field_simp [h2ne, hbne]
  have hb_inv : Filter.Tendsto (fun n => (1 : ℝ) / (b n : ℝ)) Filter.atTop (nhds 0) := by
    have hb_ge : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 * (2 : ℝ) ^ (2 ^ n) ≤ (b n : ℝ) := by
      have hhalf : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 ≤ (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) :=
        hlim.eventually (Ici_mem_nhds (by norm_num))
      refine hhalf.mono fun n hn => (le_div_iff₀ (by positivity)).mp hn
    have hhalf_pow : Filter.Tendsto (fun n => (2 : ℝ) * ((1 : ℝ) / 2) ^ n)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).const_mul 2
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ hhalf_pow
    refine hb_ge.mono fun n hn => ?_
    have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt (Nat.lt_two_pow_self))
    have hbn_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (hpos n)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ hbn_pos hpow_pos]
    linarith
  have herr2 : Filter.Tendsto
      (fun n => (c5_P b u v (n + 2) : ℝ) / ((b n : ℝ) ^ 2 * (c5_P b u v (n + 1) : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsub := c3_subexp_u_mul_prod_g b u v hpos hlim hu hv hsum hlt hu_step 1 one_pos
    have hP2_le : ∀ᶠ n in Filter.atTop, (c5_P b u v (n + 2) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      refine ((Filter.tendsto_add_atTop_nat 2).eventually hsub).mono fun n hn => ?_
      have hcast : (c5_P b u v (n + 2) : ℝ) =
          (u (n + 2) : ℝ) *
            ∏ k ∈ Finset.range (n + 2), (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
        dsimp only [c5_P]; push_cast; rfl
      rw [hcast]
      have h11 : (1 + 1 : ℝ) = 2 := by norm_num
      rw [h11] at hn
      exact hn
    have hb_ge : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 * (2 : ℝ) ^ (2 ^ n) ≤ (b n : ℝ) := by
      have hhalf : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 ≤ (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) :=
        hlim.eventually (Ici_mem_nhds (by norm_num))
      refine hhalf.mono fun n hn => (le_div_iff₀ (by positivity)).mp hn
    have hge4 : ∀ᶠ n in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
    have hexp : ∀ m, 4 ≤ m → 2 * m + 4 ≤ 2 ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [pow_succ]
        omega
    have hdom : Filter.Tendsto (fun n => (1 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ hdom
    filter_upwards [hP2_le, hb_ge, hge4] with n hP2 hb hn4
    have hP1_ge1 : (1 : ℝ) ≤ (c5_P b u v (n + 1) : ℝ) := by
      exact_mod_cast c5_P_pos b u v hpos hu hv (n + 1)
    have hbn_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (hpos n)
    have hP1_pos : (0 : ℝ) < (c5_P b u v (n + 1) : ℝ) := by linarith
    have hbsq_ge : (1 : ℝ) / 4 * (2 : ℝ) ^ (2 ^ (n + 1)) ≤ (b n : ℝ) ^ 2 := by
      have hpow : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := by positivity
      rw [hpow]
      nlinarith
    have hpow_ge : (2 : ℝ) ^ (2 * n + 4) ≤ (2 : ℝ) ^ (2 ^ (n + 1)) :=
      pow_le_pow_right₀ (by norm_num) (hexp n hn4)
    have hmul_ge : (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n ≤ (b n : ℝ) ^ 2 := by
      have h1 : (2 : ℝ) ^ (2 * n + 4) = 4 * ((2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n) := by
        have ha : (2 : ℝ) ^ (2 * n + 4) = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [ha]
        ring
      linarith
    have hden_ge : (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n ≤ (b n : ℝ) ^ 2 * (c5_P b u v (n + 1) : ℝ) := by
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2n_pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  have hsum_lim : Filter.Tendsto
      (fun n => (b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) + (1 : ℝ) / (b n : ℝ) -
        (c5_P b u v (n + 2) : ℝ) / ((b n : ℝ) ^ 2 * (c5_P b u v (n + 1) : ℝ)))
      Filter.atTop (nhds (1 + 0 - 0)) :=
    (hb_ratio.add hb_inv).sub herr2
  have h100 : (1 : ℝ) + 0 - 0 = 1 := by norm_num
  rw [h100] at hsum_lim
  refine hsum_lim.congr fun n => ?_
  have hrec_nat := c5_P_second_order_rec b u v hpos hu hv hlt hu_step hv_step n
  have hrec : (c5_P b u v (n + 2) : ℝ) + (b n : ℝ) ^ 2 * (c5_P b u v n : ℝ) =
      ((b (n + 1) : ℝ) + (b n : ℝ)) * (c5_P b u v (n + 1) : ℝ) := by
    exact_mod_cast hrec_nat
  have hbn_ne : (b n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos n))
  have hP1_ne : (c5_P b u v (n + 1) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (c5_P_pos b u v hpos hu hv (n + 1)))
  field_simp [hbn_ne, hP1_ne]
  linarith

lemma c5_v_mul_prod_g_eq (b u v : ℕ → ℕ)
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n))
    (m : ℕ) :
    v m * (∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k)) =
      v 0 * (∏ k ∈ Finset.range m, b k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hv_step m]
    have hdvd : Nat.gcd (u m * b m - v m) (v m * b m) ∣ v m * b m := Nat.gcd_dvd_right _ _
    calc
      (v m * b m / Nat.gcd (u m * b m - v m) (v m * b m)) *
          ((∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k)) *
            Nat.gcd (u m * b m - v m) (v m * b m))
          = (v m * b m / Nat.gcd (u m * b m - v m) (v m * b m) *
              Nat.gcd (u m * b m - v m) (v m * b m)) *
              (∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k)) := by ring
      _ = (v m * b m) * (∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k)) := by
            rw [Nat.div_mul_cancel hdvd]
      _ = (v m * (∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k))) * b m := by ring
      _ = v 0 * (∏ k ∈ Finset.range m, b k) * b m := by rw [ih]
      _ = v 0 * ((∏ k ∈ Finset.range m, b k) * b m) := by ring

lemma c5_prod_two_pow_two_pow (m : ℕ) :
    (∏ k ∈ Finset.range m, (2 : ℝ) ^ (2 ^ k)) * 2 = (2 : ℝ) ^ (2 ^ m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hsq : (2 : ℝ) ^ (2 ^ (m + 1)) = (2 : ℝ) ^ (2 ^ m) * (2 : ℝ) ^ (2 ^ m) := by
      rw [← pow_add]
      congr 1
      ring
    rw [hsq, ← ih]
    ring

lemma c5_P_mul_ratio_gap_eventually_ge_half (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) :
    ∀ᶠ n in Filter.atTop,
      (1 : ℝ) / 2 ≤ (c5_P b u v (n + 1) : ℝ) * |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| := by
  have hne := c5_P_ne_succ_eventually b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  have hsub := c3_subexp_u_mul_prod_g b u v hpos hlim hu hv hsum hlt hu_step 1 one_pos
  have hP_le : ∀ᶠ m in Filter.atTop, (c5_P b u v m : ℝ) ≤ (2 : ℝ) ^ m := by
    refine hsub.mono fun m hm => ?_
    have hcast : (c5_P b u v m : ℝ) =
        (u m : ℝ) * ∏ k ∈ Finset.range m, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
      dsimp only [c5_P]; push_cast; rfl
    rw [hcast]
    have h11 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h11] at hm
    exact hm
  have hP1_le : ∀ᶠ n in Filter.atTop, (c5_P b u v (n + 1) : ℝ) ≤ (2 : ℝ) ^ (n + 1) :=
    (Filter.tendsto_add_atTop_nat 1).eventually hP_le
  have hP2_le : ∀ᶠ n in Filter.atTop, (c5_P b u v (n + 2) : ℝ) ≤ (2 : ℝ) ^ (n + 2) :=
    (Filter.tendsto_add_atTop_nat 2).eventually hP_le
  have hb_ge : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 * (2 : ℝ) ^ (2 ^ n) ≤ (b n : ℝ) := by
    have hhalf : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 ≤ (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) :=
      hlim.eventually (Ici_mem_nhds (by norm_num))
    refine hhalf.mono fun n hn => ?_
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    exact (le_div_iff₀ hpow_pos).mp hn
  have hge5 : ∀ᶠ n in Filter.atTop, 5 ≤ n := Filter.eventually_ge_atTop 5
  have hexp_all : ∀ m, 5 ≤ m → m + 5 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  filter_upwards [hne, hP1_le, hP2_le, hb_ge, hge5] with n hn hP1 hP2 hb hn5
  have hrec_nat := c5_P_second_order_rec b u v hpos hu hv hlt hu_step hv_step n
  have hrec : (c5_P b u v (n + 2) : ℝ) + (b n : ℝ) ^ 2 * (c5_P b u v n : ℝ) =
      ((b (n + 1) : ℝ) + (b n : ℝ)) * (c5_P b u v (n + 1) : ℝ) := by
    exact_mod_cast hrec_nat
  have hbn_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (hpos n)
  have hbn_ne : (b n : ℝ) ≠ 0 := ne_of_gt hbn_pos
  have hid : (c5_P b u v (n + 1) : ℝ) * ((b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1) =
      ((c5_P b u v n : ℝ) - (c5_P b u v (n + 1) : ℝ)) -
        ((c5_P b u v (n + 1) : ℝ) / (b n : ℝ) - (c5_P b u v (n + 2) : ℝ) / ((b n : ℝ) ^ 2)) := by
    field_simp [hbn_ne]
    linarith
  have hdiff_ge1 : (1 : ℝ) ≤ |(c5_P b u v n : ℝ) - (c5_P b u v (n + 1) : ℝ)| := by
    rcases lt_or_gt_of_ne hn with hltP | hgtP
    · have hle : (c5_P b u v (n + 1) : ℝ) + 1 ≤ (c5_P b u v n : ℝ) := by exact_mod_cast hltP
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hle : (c5_P b u v n : ℝ) + 1 ≤ (c5_P b u v (n + 1) : ℝ) := by exact_mod_cast hgtP
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hpow_ge : (2 : ℝ) ^ (n + 5) ≤ (2 : ℝ) ^ (2 ^ n) :=
    pow_le_pow_right₀ (by norm_num) (hexp_all n hn5)
  have hb_ge2 : 8 * (2 : ℝ) ^ (n + 1) ≤ (b n : ℝ) := by
    have h1 : (2 : ℝ) ^ (n + 5) = 16 * (2 : ℝ) ^ (n + 1) := by ring
    linarith
  have herr1 : (c5_P b u v (n + 1) : ℝ) / (b n : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hbn_pos]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    linarith
  have hb_ge1 : (1 : ℝ) ≤ (b n : ℝ) := by
    have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hbn_le_sq : (b n : ℝ) ≤ (b n : ℝ) ^ 2 := by nlinarith
  have herr2 : (c5_P b u v (n + 2) : ℝ) / ((b n : ℝ) ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos hbn_pos 2)]
    have h2 : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by ring
    linarith
  have herr_abs :
      |(c5_P b u v (n + 1) : ℝ) / (b n : ℝ) - (c5_P b u v (n + 2) : ℝ) / ((b n : ℝ) ^ 2)| ≤ 1 / 2 := by
    have hnonneg1 : 0 ≤ (c5_P b u v (n + 1) : ℝ) / (b n : ℝ) := by positivity
    have hnonneg2 : 0 ≤ (c5_P b u v (n + 2) : ℝ) / ((b n : ℝ) ^ 2) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hP_pos : (0 : ℝ) ≤ (c5_P b u v (n + 1) : ℝ) := Nat.cast_nonneg _
  have habs_eq : (c5_P b u v (n + 1) : ℝ) * |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| =
      |(c5_P b u v (n + 1) : ℝ) * ((b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1)| := by
    rw [abs_mul, abs_of_nonneg hP_pos]
  rw [habs_eq, hid]
  have htri := abs_sub_abs_le_abs_sub
    ((c5_P b u v n : ℝ) - (c5_P b u v (n + 1) : ℝ))
    ((c5_P b u v (n + 1) : ℝ) / (b n : ℝ) - (c5_P b u v (n + 2) : ℝ) / ((b n : ℝ) ^ 2))
  linarith

lemma c5_prod_mul_ratio_gap_eventually_ge (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (u n : ℝ) / (v n : ℝ) = ∑' k, (1 : ℝ) / (b (n + k) : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      c ≤ (∏ k ∈ Finset.range (n + 1), (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) *
          |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| := by
  obtain ⟨hlt, hu_step, hv_step⟩ :=
    c4_reduced_step_of_hsum b u v hpos hlim hu hv hcop hsum
  have hsum' : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ) :=
    fun n => (hsum n).symm
  have hhalf := c5_P_mul_ratio_gap_eventually_ge_half b u v hpos hlim hu hv hcop hsum' hlt hu_step hv_step
  have htail := c2_tail_le_inv_two_pow b hpos hlim
  have htail1 : ∀ᶠ n in Filter.atTop,
      (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)) ≤ 4 / ((2 : ℝ) ^ (2 ^ (n + 1))) :=
    (Filter.tendsto_add_atTop_nat 1).eventually htail
  have hv0_pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr (hv 0)
  refine ⟨1 / (4 * (v 0 : ℝ)), by positivity, ?_⟩
  filter_upwards [hhalf, htail1] with n hn ht
  have hP_le : (c5_P b u v (n + 1) : ℝ) ≤
      2 * (v 0 : ℝ) * (∏ k ∈ Finset.range (n + 1), (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) := by
    have hvG : (v (n + 1) : ℝ) *
        (∏ k ∈ Finset.range (n + 1), (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) =
        (v 0 : ℝ) * (∏ k ∈ Finset.range (n + 1), (b k : ℝ)) := by
      exact_mod_cast c5_v_mul_prod_g_eq b u v hv_step (n + 1)
    have hP_eq : (c5_P b u v (n + 1) : ℝ) =
        ((u (n + 1) : ℝ) / (v (n + 1) : ℝ)) *
          ((v 0 : ℝ) * (∏ k ∈ Finset.range (n + 1), (b k : ℝ))) := by
      have hv1_ne : (v (n + 1) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hv (n + 1)))
      rw [← hvG]
      dsimp only [c5_P]
      push_cast
      field_simp [hv1_ne]
    rw [hP_eq, hsum (n + 1)]
    have hprod_nonneg : 0 ≤ (v 0 : ℝ) * (∏ k ∈ Finset.range (n + 1), (b k : ℝ)) := by
      apply mul_nonneg (Nat.cast_nonneg _)
      exact Finset.prod_nonneg fun k _ => Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_right ht hprod_nonneg
    have h2pow := c5_prod_two_pow_two_pow (n + 1)
    have hprod_pos : (0 : ℝ) < ∏ k ∈ Finset.range (n + 1), (2 : ℝ) ^ (2 ^ k) :=
      Finset.prod_pos fun k _ => by positivity
    have hprod_div : (∏ k ∈ Finset.range (n + 1), (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) =
        (∏ k ∈ Finset.range (n + 1), (b k : ℝ)) /
          (∏ k ∈ Finset.range (n + 1), (2 : ℝ) ^ (2 ^ k)) := by
      rw [Finset.prod_div_distrib]
    have hrhs : (4 / ((2 : ℝ) ^ (2 ^ (n + 1)))) *
          ((v 0 : ℝ) * (∏ k ∈ Finset.range (n + 1), (b k : ℝ))) =
        2 * (v 0 : ℝ) * (∏ k ∈ Finset.range (n + 1), (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) := by
      rw [hprod_div, ← h2pow]
      have hne : (∏ k ∈ Finset.range (n + 1), (2 : ℝ) ^ (2 ^ k)) ≠ 0 := ne_of_gt hprod_pos
      field_simp [hne]
      ring
    linarith
  have habs_nonneg : 0 ≤ |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| := abs_nonneg _
  have hmul_le := mul_le_mul_of_nonneg_right hP_le habs_nonneg
  rw [mul_assoc] at hmul_le
  have hcomb : (1 : ℝ) / 2 ≤
      2 * (v 0 : ℝ) * ((∏ k ∈ Finset.range (n + 1), (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) *
        |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1|) := by
    linarith
  have hmul_eq : ((∏ k ∈ Finset.range (n + 1), (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) *
      |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1|) * (4 * (v 0 : ℝ)) =
      2 * (2 * (v 0 : ℝ) * ((∏ k ∈ Finset.range (n + 1), (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) *
        |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1|)) := by ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (v 0 : ℝ)), hmul_eq]
  linarith

lemma c5_ratio_gap_eventually_ge_inv_pow (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (u n : ℝ) / (v n : ℝ) = ∑' k, (1 : ℝ) / (b (n + k) : ℝ))
    (r : ℝ) (hr : 1 < r) :
    ∀ᶠ n in Filter.atTop,
      (1 : ℝ) / (r ^ n) ≤ |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| := by
  obtain ⟨hlt, hu_step, hv_step⟩ :=
    c4_reduced_step_of_hsum b u v hpos hlim hu hv hcop hsum
  have hsum' : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ) :=
    fun n => (hsum n).symm
  have hhalf :=
    c5_P_mul_ratio_gap_eventually_ge_half b u v hpos hlim hu hv hcop hsum' hlt hu_step hv_step
  set ε : ℝ := (r - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have h1ε_lt_r : 1 + ε < r := by dsimp only [ε]; linarith
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hr_pos : 0 < r := by linarith
  have hsub := c3_subexp_u_mul_prod_g b u v hpos hlim hu hv hsum' hlt hu_step ε hε
  have hP1 : ∀ᶠ n in Filter.atTop, (c5_P b u v (n + 1) : ℝ) ≤ (1 + ε) ^ (n + 1) := by
    refine ((Filter.tendsto_add_atTop_nat 1).eventually hsub).mono fun n hn => ?_
    have hcast : (c5_P b u v (n + 1) : ℝ) =
        (u (n + 1) : ℝ) *
          ∏ k ∈ Finset.range (n + 1), (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
      dsimp only [c5_P]; push_cast; rfl
    rw [hcast]
    exact hn
  have hratio_lt1 : (1 + ε) / r < 1 := (div_lt_one hr_pos).mpr h1ε_lt_r
  have hratio_nonneg : 0 ≤ (1 + ε) / r := div_nonneg (le_of_lt h1ε_pos) (le_of_lt hr_pos)
  have htend0 : Filter.Tendsto (fun n => ((1 + ε) / r) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1
  have hbound_pow : ∀ᶠ n in Filter.atTop, ((1 + ε) / r) ^ n ≤ 1 / (2 * (1 + ε)) :=
    htend0.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hhalf, hP1, hbound_pow] with n hn hPn hpow
  have hpow_le : 2 * (1 + ε) ^ (n + 1) ≤ r ^ n := by
    rw [div_pow] at hpow
    have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
    have h1 : (1 + ε) ^ n / r ^ n * (2 * (1 + ε)) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 2 * (1 + ε))
      have hne : 2 * (1 + ε) ≠ 0 := by positivity
      rwa [one_div_mul_cancel hne] at h2
    have h2 : (1 + ε) ^ n * (2 * (1 + ε)) / r ^ n ≤ 1 := by
      rwa [div_mul_eq_mul_div] at h1
    have h3 : (1 + ε) ^ n * (2 * (1 + ε)) ≤ r ^ n := (div_le_one hrn_pos).mp h2
    calc
      2 * (1 + ε) ^ (n + 1) = (1 + ε) ^ n * (2 * (1 + ε)) := by rw [pow_succ]; ring
      _ ≤ r ^ n := h3
  have habs_nonneg : 0 ≤ |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| := abs_nonneg _
  have h1 : (1 : ℝ) / 2 ≤ (1 + ε) ^ (n + 1) * |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| :=
    le_trans hn (mul_le_mul_of_nonneg_right hPn habs_nonneg)
  have h2 : (1 : ℝ) ≤ (2 * (1 + ε) ^ (n + 1)) * |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| := by
    linarith
  have h3 : (1 : ℝ) ≤ r ^ n * |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| :=
    le_trans h2 (mul_le_mul_of_nonneg_right hpow_le habs_nonneg)
  rw [div_le_iff₀ (pow_pos hr_pos n)]
  linarith

lemma c5_frequently_b_succ_add_lt_sq (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) :
    ∃ᶠ n in Filter.atTop, b (n + 1) + b n < b n ^ 2 := by
  have hP_top := c5_P_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  have hsub := c3_subexp_u_mul_prod_g b u v hpos hlim hu hv hsum hlt hu_step 1 one_pos
  have hP2_lt_bsq : ∀ᶠ n in Filter.atTop, c5_P b u v (n + 2) < b n ^ 2 := by
    have hP2_le : ∀ᶠ n in Filter.atTop, (c5_P b u v (n + 2) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      refine ((Filter.tendsto_add_atTop_nat 2).eventually hsub).mono fun n hn => ?_
      have hcast : (c5_P b u v (n + 2) : ℝ) =
          (u (n + 2) : ℝ) *
            ∏ k ∈ Finset.range (n + 2), (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
        dsimp only [c5_P]; push_cast; rfl
      rw [hcast]
      have h11 : (1 + 1 : ℝ) = 2 := by norm_num
      rw [h11] at hn
      exact hn
    have hb_ge : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 * (2 : ℝ) ^ (2 ^ n) ≤ (b n : ℝ) := by
      have hhalf : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 ≤ (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) :=
        hlim.eventually (Ici_mem_nhds (by norm_num))
      refine hhalf.mono fun n hn => (le_div_iff₀ (by positivity)).mp hn
    have hge4 : ∀ᶠ n in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
    have hexp : ∀ m, 4 ≤ m → m + 5 ≤ 2 ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [pow_succ]
        omega
    filter_upwards [hP2_le, hb_ge, hge4] with n hP2 hb hn4
    have hbsq_ge : (1 : ℝ) / 4 * (2 : ℝ) ^ (2 ^ (n + 1)) ≤ (b n : ℝ) ^ 2 := by
      have hpow : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := by positivity
      rw [hpow]
      nlinarith
    have hpow_ge : (2 : ℝ) ^ (n + 5) ≤ (2 : ℝ) ^ (2 ^ (n + 1)) :=
      pow_le_pow_right₀ (by norm_num) (hexp n hn4)
    have hltR : (c5_P b u v (n + 2) : ℝ) < (b n : ℝ) ^ 2 := by
      have h1 : (2 : ℝ) ^ (n + 5) = 8 * (2 : ℝ) ^ (n + 2) := by ring
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
      linarith
    exact_mod_cast hltR
  rw [Filter.frequently_atTop]
  intro N
  rw [Filter.eventually_atTop] at hP2_lt_bsq
  obtain ⟨M, hM⟩ := hP2_lt_bsq
  let K := max N M
  by_contra hno
  push_neg at hno
  have hdec : ∀ k, K ≤ k → c5_P b u v (k + 1) ≤ c5_P b u v k := by
    intro k hk
    by_contra hltP
    push_neg at hltP
    have hge : b k ^ 2 ≤ b (k + 1) + b k := hno k (le_trans (le_max_left N M) hk)
    have hrec := c5_P_second_order_rec b u v hpos hu hv hlt hu_step hv_step k
    have hP2_lt := hM k (le_trans (le_max_right N M) hk)
    have hP1_pos : 0 < c5_P b u v (k + 1) := c5_P_pos b u v hpos hu hv (k + 1)
    have h1 : b k ^ 2 * c5_P b u v (k + 1) ≤ (b (k + 1) + b k) * c5_P b u v (k + 1) :=
      Nat.mul_le_mul_right _ hge
    have h2 : b k ^ 2 * (c5_P b u v k + 1) ≤ b k ^ 2 * c5_P b u v (k + 1) :=
      Nat.mul_le_mul_left _ hltP
    have h3 : b k ^ 2 * c5_P b u v k + b k ^ 2 ≤ c5_P b u v (k + 2) + b k ^ 2 * c5_P b u v k := by
      calc
        b k ^ 2 * c5_P b u v k + b k ^ 2 = b k ^ 2 * (c5_P b u v k + 1) := by ring
        _ ≤ b k ^ 2 * c5_P b u v (k + 1) := h2
        _ ≤ (b (k + 1) + b k) * c5_P b u v (k + 1) := h1
        _ = c5_P b u v (k + 2) + b k ^ 2 * c5_P b u v k := hrec.symm
    omega
  have hleK : ∀ k, K ≤ k → c5_P b u v k ≤ c5_P b u v K := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_refl _
    | succ m hm ih => exact le_trans (hdec m hm) ih
  have hgt : ∀ᶠ k in Filter.atTop, c5_P b u v K + 1 ≤ c5_P b u v k :=
    hP_top.eventually (Filter.eventually_ge_atTop (c5_P b u v K + 1))
  obtain ⟨k, hkK, hkgt⟩ := ((Filter.eventually_ge_atTop K).and hgt).exists
  have := hleK k hkK
  omega

lemma c5_irrational_of_eventually_sq_le_succ_add (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hge : ∀ᶠ n in Filter.atTop, b n ^ 2 ≤ b (n + 1) + b n) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  intro ⟨q, hq⟩
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  obtain ⟨u, v, hu, hv, hcop, hsum, hlt, hu_step, hv_step⟩ :=
    c2_reduced_tail_exists b hpos hsumm q hq.symm
  have hfreq :=
    c5_frequently_b_succ_add_lt_sq b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  obtain ⟨n, hlt_n, hge_n⟩ := (hfreq.and_eventually hge).exists
  omega

lemma c5_irrational_of_small_prod_ratio_gap (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hsmall : ∀ c : ℝ, 0 < c → ∃ᶠ n in Filter.atTop,
      (∏ k ∈ Finset.range (n + 1), (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) *
        |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| < c) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  intro ⟨q, hq⟩
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  obtain ⟨u, v, hu, hv, hcop, hsum, _, _, _⟩ :=
    c2_reduced_tail_exists b hpos hsumm q hq.symm
  obtain ⟨c, hc, hev⟩ :=
    c5_prod_mul_ratio_gap_eventually_ge b u v hpos hlim hu hv hcop (fun n => (hsum n).symm)
  have hfreq := hsmall c hc
  obtain ⟨n, hlt, hge⟩ := (hfreq.and_eventually hev).exists
  linarith

lemma c5_irrational_of_frequently_sq (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hsq : ∃ᶠ n in Filter.atTop, b (n + 1) = b n ^ 2) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  apply c5_irrational_of_small_prod_ratio_gap b hpos hlim
  intro c hc
  refine hsq.mono fun n hn => ?_
  have hbn_ne : (b n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos n))
  have hcast : (b (n + 1) : ℝ) = (b n : ℝ) ^ 2 := by exact_mod_cast hn
  rw [hcast, div_self (pow_ne_zero 2 hbn_ne), sub_self, abs_zero, mul_zero]
  exact hc

lemma c5_irrational_of_frequently_exp_close_to_sq (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (r : ℝ) (hr : 1 < r)
    (hfreq : ∃ᶠ n in Filter.atTop,
      |(b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) - 1| < 1 / (r ^ n)) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  intro ⟨q, hq⟩
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  obtain ⟨u, v, hu, hv, hcop, hsum, _, _, _⟩ :=
    c2_reduced_tail_exists b hpos hsumm q hq.symm
  have hev :=
    c5_ratio_gap_eventually_ge_inv_pow b u v hpos hlim hu hv hcop (fun n => (hsum n).symm) r hr
  obtain ⟨n, hlt, hge⟩ := (hfreq.and_eventually hev).exists
  linarith

lemma c5_irrational_of_eventually_le_two_pow (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hle : ∀ᶠ n in Filter.atTop, b n ≤ 2 ^ 2 ^ n) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  apply c4_irrational_of_not_tendsto_prod_deviation b hpos hlim
  intro htend
  rw [Filter.eventually_atTop] at hle
  obtain ⟨N, hN⟩ := hle
  set M : ℝ := ∏ k ∈ Finset.range N, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))
  have hbound : ∀ n, N ≤ n →
      (∏ k ∈ Finset.range n, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) ≤ M := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_refl M
    | succ k hk ih =>
      rw [Finset.prod_range_succ]
      have hratio_le : (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) ≤ 1 := by
        have hcast : (b k : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by exact_mod_cast hN k hk
        exact (div_le_one (by positivity)).mpr hcast
      have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range k, (b j : ℝ) / ((2 : ℝ) ^ (2 ^ j)) :=
        Finset.prod_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
      calc
        (∏ j ∈ Finset.range k, (b j : ℝ) / ((2 : ℝ) ^ (2 ^ j))) *
            ((b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)))
            ≤ (∏ j ∈ Finset.range k, (b j : ℝ) / ((2 : ℝ) ^ (2 ^ j))) * 1 :=
              mul_le_mul_of_nonneg_left hratio_le hprod_nonneg
        _ = ∏ j ∈ Finset.range k, (b j : ℝ) / ((2 : ℝ) ^ (2 ^ j)) := mul_one _
        _ ≤ M := ih
  have hgt : ∀ᶠ n in Filter.atTop, M + 1 ≤ ∏ k ∈ Finset.range n, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) :=
    htend.eventually (Filter.eventually_ge_atTop (M + 1))
  obtain ⟨n, hnN, hnM⟩ := ((Filter.eventually_ge_atTop N).and hgt).exists
  linarith [hbound n hnN]

def c5_PRecObstruction (b : ℕ → ℕ) : Prop :=
  ¬ ∃ P : ℕ → ℕ,
    (∀ n, 0 < P n) ∧
    (∀ᶠ n in Filter.atTop, P (n + 1) ≠ P n) ∧
    (∀ n, P (n + 2) + b n ^ 2 * P n = (b (n + 1) + b n) * P (n + 1)) ∧
    (∀ᶠ n in Filter.atTop, (P n : ℝ) ≤ (2 : ℝ) ^ n)

lemma c5_target_of_P_rec_obstruction (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hobs : c5_PRecObstruction b) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  intro ⟨q, hq⟩
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  obtain ⟨u, v, hu, hv, hcop, hsum, hlt, hu_step, hv_step⟩ :=
    c2_reduced_tail_exists b hpos hsumm q hq.symm
  apply hobs
  refine ⟨c5_P b u v, ?_, ?_, ?_, ?_⟩
  · exact c5_P_pos b u v hpos hu hv
  · exact c5_P_ne_succ_eventually b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  · exact c5_P_second_order_rec b u v hpos hu hv hlt hu_step hv_step
  · have hsub := c3_subexp_u_mul_prod_g b u v hpos hlim hu hv hsum hlt hu_step 1 one_pos
    refine hsub.mono fun n hn => ?_
    have hcast : (c5_P b u v n : ℝ) =
        (u n : ℝ) * ∏ k ∈ Finset.range n, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
      dsimp only [c5_P]
      push_cast
      rfl
    rw [hcast]
    have h11 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h11] at hn
    exact hn

def c5_StrictPRecObstruction (b : ℕ → ℕ) : Prop :=
  ¬ ∃ P : ℕ → ℕ,
    (∀ n, 0 < P n) ∧
    Filter.Tendsto P Filter.atTop Filter.atTop ∧
    (∀ᶠ n in Filter.atTop, P (n + 1) ≠ P n) ∧
    (∀ n, P (n + 2) + b n ^ 2 * P n = (b (n + 1) + b n) * P (n + 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (P n : ℝ) ≤ (1 + ε) ^ n)

lemma c5_target_of_strict_P_rec_obstruction (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hobs : c5_StrictPRecObstruction b) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  intro ⟨q, hq⟩
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  obtain ⟨u, v, hu, hv, hcop, hsum, hlt, hu_step, hv_step⟩ :=
    c2_reduced_tail_exists b hpos hsumm q hq.symm
  apply hobs
  refine ⟨c5_P b u v, ?_, ?_, ?_, ?_, ?_⟩
  · exact c5_P_pos b u v hpos hu hv
  · exact c5_P_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  · exact c5_P_ne_succ_eventually b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  · exact c5_P_second_order_rec b u v hpos hu hv hlt hu_step hv_step
  · intro ε hε
    have hsub := c3_subexp_u_mul_prod_g b u v hpos hlim hu hv hsum hlt hu_step ε hε
    refine hsub.mono fun n hn => ?_
    have hcast : (c5_P b u v n : ℝ) =
        (u n : ℝ) * ∏ k ∈ Finset.range n, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
      dsimp only [c5_P]; push_cast; rfl
    rw [hcast]
    exact hn

lemma c5_P_base2_deviation_identity (b P : ℕ → ℕ) (n : ℕ)
    (hrec : P (n + 2) + b n ^ 2 * P n = (b (n + 1) + b n) * P (n + 1)) :
    let e : ℕ → ℤ := fun k => (b k : ℤ) - (2 : ℤ) ^ (2 ^ k)
    (2 : ℤ) ^ (2 ^ (n + 1)) * ((P (n + 1) : ℤ) - (P n : ℤ)) =
      (2 : ℤ) ^ (2 ^ n) * (2 * e n * (P n : ℤ) - (P (n + 1) : ℤ)) +
        e n ^ 2 * (P n : ℤ) - (e (n + 1) + e n) * (P (n + 1) : ℤ) + (P (n + 2) : ℤ) := by
  dsimp only
  have hrecZ : (P (n + 2) : ℤ) + (b n : ℤ) ^ 2 * (P n : ℤ) =
      ((b (n + 1) : ℤ) + (b n : ℤ)) * (P (n + 1) : ℤ) := by
    exact_mod_cast hrec
  have hpow : (2 : ℤ) ^ (2 ^ (n + 1)) = ((2 : ℤ) ^ (2 ^ n)) ^ 2 := by
    rw [← pow_mul, pow_succ]
  rw [hpow]
  linear_combination -hrecZ

lemma c5_toy_unit_step_P_divisibility (b P : ℕ → ℕ) (n : ℕ)
    (hb1 : 1 ≤ b n)
    (hrec : P (n + 2) + b n ^ 2 * P n = (b (n + 1) + b n) * P (n + 1))
    (hstep1 : P (n + 1) = P n + 1)
    (hstep2 : P (n + 2) = P (n + 1) + 1) :
    P (n + 1) ∣ b n ^ 2 - 1 ∧
      b (n + 1) + (b n ^ 2 - 1) / P (n + 1) = b n ^ 2 - b n + 1 := by
  have hb2 : 1 ≤ b n ^ 2 := by nlinarith
  have hbn_le_sq : b n ≤ b n ^ 2 := by nlinarith
  have hp_pos : 0 < P (n + 1) := by omega
  have hkey : (b (n + 1) + b n) * P (n + 1) + (b n ^ 2 - 1) = (b n ^ 2 + 1) * P (n + 1) := by
    have h1 : P (n + 1) + 1 + b n ^ 2 * P n = (b (n + 1) + b n) * P (n + 1) := by
      rw [← hstep2]; exact hrec
    have h2 : b n ^ 2 * P (n + 1) = b n ^ 2 * P n + b n ^ 2 := by
      rw [hstep1]; ring
    have h3 : (b n ^ 2 + 1) * P (n + 1) = b n ^ 2 * P (n + 1) + P (n + 1) := by ring
    omega
  have hdvd : P (n + 1) ∣ b n ^ 2 - 1 := by
    have hd1 : P (n + 1) ∣ (b (n + 1) + b n) * P (n + 1) := dvd_mul_left _ _
    have hd2 : P (n + 1) ∣ (b (n + 1) + b n) * P (n + 1) + (b n ^ 2 - 1) := by
      rw [hkey]; exact dvd_mul_left _ _
    exact (Nat.dvd_add_right hd1).mp hd2
  refine ⟨hdvd, ?_⟩
  have hmul : (b (n + 1) + b n + (b n ^ 2 - 1) / P (n + 1)) * P (n + 1) =
      (b n ^ 2 + 1) * P (n + 1) := by
    rw [add_mul, Nat.div_mul_cancel hdvd]
    exact hkey
  have hdiv : b (n + 1) + b n + (b n ^ 2 - 1) / P (n + 1) = b n ^ 2 + 1 :=
    Nat.eq_of_mul_eq_mul_right hp_pos hmul
  omega
