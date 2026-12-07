import Mathlib

/-!
# Erdős Problem #886 — Divisors in Short Intervals `(√n, √n + n^{1/2 - ε})`: Complete `ε ≥ 1/4` Closure & General-`p` Laurent–Vandermonde / Cilleruelo–Jiménez-Urroz / Bombieri–Pila Determinant Engine (Standalone Verified Library)

Standalone Mathlib-only formalization of **54 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche (`1h 55m`) for **Erdős Problem #886** (Erdős–Rosenfeld 1997; Cilleruelo–Jiménez-Urroz 1998; Cilleruelo–Granville 2007):

> For every $\varepsilon > 0$, there exists $C = C(\varepsilon)$ such that for all $n \ge 1$,
> $\#\{d \mid n : \sqrt{n} < d < \sqrt{n} + n^{1/2 - \varepsilon}\} \le C$.

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Complete $\varepsilon \ge 1/4$ Closure (`c3_finset_card_le_one_of_ge_quarter`,
   `c5_card_le_one_of_eps_ge_quarter`, `c4_finset_card_quarter_const`):**
   Unconditional `card ≤ 1` closure on $(\sqrt{n}, \sqrt{n} + n^{1/2 - \varepsilon})$ for all $\varepsilon \ge 1/4$.
2. **Pairwise GCD / LCM & Spacing Engine (`c3_lcm_dvd_prod_sub`, `c3_divisor_gap_mul_excess_ge_prod`,
   `c3_gcd_gt_rpow_div_three`, `c3_divisor_gap_gt_rpow_div_three`, `c3_finset_card_gcd_spacing_bound`,
   `c4_divisor_gap_ge_two_of_gt_sqrt`):**
   Pointwise $\gg n^\varepsilon$ divisor spacing and $O(n^{1/2 - 2\varepsilon})$ cardinality bounds.
3. **General-$p$ Laurent–Vandermonde / Cilleruelo–Jiménez-Urroz / Bombieri–Pila Determinant Engine
   (`c2_laurent_vandermonde_bound`, `c5_k_divisors_span_lower_bound`,
   `c5_finset_card_cilleruelo_jimenez_urroz`, `c5_finset_card_bombieri_pila_any_eta`,
   `c5_even_divisors_gcd_prod_dvd`):**
   Exact algebraic determinant inequality $(\prod_{i=0}^{2p} d_i)^p \le n^{p(p+1)/2} \prod_{i<j}(d_j - d_i)$,
   span lower bound $d_k - d_1 \gg_m n^{m/(4m+2)}$, and subinterval covering bound
   `card ≤ C_η · n^{1/4 - ε + η}` for every $\eta > 0$.
-/

set_option linter.unusedVariables false

lemma c1_comp_sum_strict_mono {n d₁ d₂ : ℕ}
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hlt : d₁ < d₂) (hprod : n < d₁ * d₂) :
    d₁ + n / d₁ < d₂ + n / d₂ := by
  have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁
  have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂
  by_contra hle
  have hle' : d₂ + n / d₂ ≤ d₁ + n / d₁ := le_of_not_gt hle
  have hmul : d₁ * d₂ * (d₂ + n / d₂) ≤ d₁ * d₂ * (d₁ + n / d₁) := Nat.mul_le_mul_left _ hle'
  have h1' : d₁ * d₂ * (n / d₁) = d₂ * n := by
    calc d₁ * d₂ * (n / d₁) = d₂ * (d₁ * (n / d₁)) := by ring
    _ = d₂ * n := by rw [h1]
  have h2' : d₁ * d₂ * (n / d₂) = d₁ * n := by
    calc d₁ * d₂ * (n / d₂) = d₁ * (d₂ * (n / d₂)) := by ring
    _ = d₁ * n := by rw [h2]
  rw [mul_add, mul_add, h1', h2'] at hmul
  have hstep : (d₂ - d₁) * (d₁ * d₂) ≤ (d₂ - d₁) * n := by
    zify [le_of_lt hlt] at hmul ⊢
    linarith
  have hlt2 : (d₂ - d₁) * n < (d₂ - d₁) * (d₁ * d₂) :=
    Nat.mul_lt_mul_of_pos_left hprod (Nat.sub_pos_of_lt hlt)
  omega

lemma c1_gcd_spacing_bound {n d₁ d₂ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hlt : d₁ < d₂) :
    d₁ * d₂ ≤ n * (d₂ - d₁) := by
  have hlcm : Nat.lcm d₁ d₂ ≤ n := Nat.le_of_dvd hn (Nat.lcm_dvd hd₁ hd₂)
  have hmul : d₁ * d₂ ≤ n * Nat.gcd d₁ d₂ := by
    calc d₁ * d₂ = Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ := (Nat.gcd_mul_lcm d₁ d₂).symm
    _ ≤ Nat.gcd d₁ d₂ * n := Nat.mul_le_mul_left _ hlcm
    _ = n * Nat.gcd d₁ d₂ := Nat.mul_comm _ _
  have hdvd : Nat.gcd d₁ d₂ ∣ d₂ - d₁ :=
    Nat.dvd_sub (Nat.gcd_dvd_right d₁ d₂) (Nat.gcd_dvd_left d₁ d₂)
  have hgcd : Nat.gcd d₁ d₂ ≤ d₂ - d₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
  exact le_trans hmul (Nat.mul_le_mul_left n hgcd)

lemma c1_comp_sum_real_bounds {n d : ℕ} {Δ : ℝ}
    (hn : 0 < n) (hd : d ∣ n) (hlo : Real.sqrt (n : ℝ) < (d : ℝ))
    (hhi : (d : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    2 * Real.sqrt (n : ℝ) < ((d + n / d : ℕ) : ℝ) ∧
    ((d + n / d : ℕ) : ℝ) < 2 * Real.sqrt (n : ℝ) + Δ ^ 2 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans hsqrt_pos hlo
  have hq : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) := by
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    field_simp [ne_of_gt hd_pos]
    linarith
  have hcast : ((d + n / d : ℕ) : ℝ) = (d : ℝ) + (n : ℝ) / (d : ℝ) := by
    push_cast
    rw [hq]
  rw [hcast]
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hid : (d : ℝ) + (n : ℝ) / (d : ℝ) - 2 * Real.sqrt (n : ℝ) =
      ((d : ℝ) - Real.sqrt (n : ℝ)) ^ 2 / (d : ℝ) := by
    field_simp [ne_of_gt hd_pos]
    nlinarith [hsq]
  have hdiff_pos : 0 < (d : ℝ) - Real.sqrt (n : ℝ) := sub_pos.mpr hlo
  have hdiff_lt : (d : ℝ) - Real.sqrt (n : ℝ) < Δ := by linarith
  constructor
  · have hpos : 0 < ((d : ℝ) - Real.sqrt (n : ℝ)) ^ 2 / (d : ℝ) :=
      div_pos (sq_pos_of_pos hdiff_pos) hd_pos
    linarith
  · have h1 : ((d : ℝ) - Real.sqrt (n : ℝ)) ^ 2 / (d : ℝ) <
        Δ ^ 2 / Real.sqrt (n : ℝ) := by
      have hnum : ((d : ℝ) - Real.sqrt (n : ℝ)) ^ 2 < Δ ^ 2 :=
        sq_lt_sq' (by linarith) hdiff_lt
      calc ((d : ℝ) - Real.sqrt (n : ℝ)) ^ 2 / (d : ℝ)
          < Δ ^ 2 / (d : ℝ) := div_lt_div_of_pos_right hnum hd_pos
        _ ≤ Δ ^ 2 / Real.sqrt (n : ℝ) := by
            apply div_le_div_of_nonneg_left (sq_nonneg Δ) hsqrt_pos (le_of_lt hlo)
    linarith

lemma c1_at_most_one_divisor_quarter {n d₁ d₂ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ))
    (hhi₁ : (d₁ : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 4))
    (hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ))
    (hhi₂ : (d₂ : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 4)) :
    d₁ = d₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hqsq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  have hdiv1 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / Real.sqrt (n : ℝ) = 1 := by
    rw [hqsq, div_self hsqrt_ne]
  have hb₁ := c1_comp_sum_real_bounds hn hd₁ hlo₁ hhi₁
  have hb₂ := c1_comp_sum_real_bounds hn hd₂ hlo₂ hhi₂
  rw [hdiv1] at hb₁ hb₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hprod : n < d₁ * d₂ := by
      have hmul : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
        calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
          _ < (d₁ : ℝ) * (d₂ : ℝ) :=
              mul_lt_mul'' hlo₁ hlo₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact_mod_cast hmul
    have hs : d₁ + n / d₁ < d₂ + n / d₂ := c1_comp_sum_strict_mono hd₁ hd₂ hlt hprod
    have hs' : ((d₁ + n / d₁ : ℕ) : ℝ) + 1 ≤ ((d₂ + n / d₂ : ℕ) : ℝ) := by
      exact_mod_cast hs
    linarith [hb₁.1, hb₂.2]
  · have hprod : n < d₂ * d₁ := by
      have hmul : (n : ℝ) < (d₂ : ℝ) * (d₁ : ℝ) := by
        calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
          _ < (d₂ : ℝ) * (d₁ : ℝ) :=
              mul_lt_mul'' hlo₂ hlo₁ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact_mod_cast hmul
    have hs : d₂ + n / d₂ < d₁ + n / d₁ := c1_comp_sum_strict_mono hd₂ hd₁ hgt hprod
    have hs' : ((d₂ + n / d₂ : ℕ) : ℝ) + 1 ≤ ((d₁ + n / d₁ : ℕ) : ℝ) := by
      exact_mod_cast hs
    linarith [hb₂.1, hb₁.2]

lemma c2_finset_card_le_ceil_comp_sum {n : ℕ} {Δ : ℝ} {S : Finset ℕ}
    (hn : 0 < n) (_hΔ : 0 ≤ Δ)
    (hS : ∀ d ∈ S, d ∣ n ∧ Real.sqrt (n : ℝ) < (d : ℝ) ∧ (d : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    S.card ≤ Nat.ceil (Δ ^ 2 / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set f : ℕ → ℕ := fun d => d + n / d
  set a : ℕ := Nat.floor (2 * Real.sqrt (n : ℝ)) + 1
  set M : ℕ := Nat.ceil (Δ ^ 2 / Real.sqrt (n : ℝ))
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ hfeq
    dsimp only [f] at hfeq
    rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
    · have h1 := hS d₁ hd₁
      have h2 := hS d₂ hd₂
      have hprod : n < d₁ * d₂ := by
        have hmul : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
          calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
            _ < (d₁ : ℝ) * (d₂ : ℝ) :=
                mul_lt_mul'' h1.2.1 h2.2.1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        exact_mod_cast hmul
      have hltf := c1_comp_sum_strict_mono h1.1 h2.1 hlt hprod
      omega
    · exact heq
    · have h1 := hS d₁ hd₁
      have h2 := hS d₂ hd₂
      have hprod : n < d₂ * d₁ := by
        have hmul : (n : ℝ) < (d₂ : ℝ) * (d₁ : ℝ) := by
          calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
            _ < (d₂ : ℝ) * (d₁ : ℝ) :=
                mul_lt_mul'' h2.2.1 h1.2.1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        exact_mod_cast hmul
      have hltf := c1_comp_sum_strict_mono h2.1 h1.1 hgt hprod
      omega
  have hsub : S.image f ⊆ Finset.Ico a (a + M) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
    have h := hS d hd
    have hb := c1_comp_sum_real_bounds hn h.1 h.2.1 h.2.2
    rw [Finset.mem_Ico]
    constructor
    · have hfl : (Nat.floor (2 * Real.sqrt (n : ℝ)) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) :=
        Nat.floor_le (by positivity)
      have hlt_real : (Nat.floor (2 * Real.sqrt (n : ℝ)) : ℝ) < ((d + n / d : ℕ) : ℝ) :=
        lt_of_le_of_lt hfl hb.1
      have hlt_nat : Nat.floor (2 * Real.sqrt (n : ℝ)) < d + n / d := by
        exact_mod_cast hlt_real
      dsimp only [f, a]
      omega
    · have hfl_gt : 2 * Real.sqrt (n : ℝ) < (Nat.floor (2 * Real.sqrt (n : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one (2 * Real.sqrt (n : ℝ))
      have hceil : Δ ^ 2 / Real.sqrt (n : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
      have ha : (a : ℝ) = (Nat.floor (2 * Real.sqrt (n : ℝ)) : ℝ) + 1 := by
        simp [a]
      have hadd : ((a + M : ℕ) : ℝ) = (a : ℝ) + (M : ℝ) := Nat.cast_add a M
      have hlt_real : ((d + n / d : ℕ) : ℝ) < ((a + M : ℕ) : ℝ) := by
        linarith [hb.2, hfl_gt, hceil, ha, hadd]
      have hlt_nat : d + n / d < a + M := by exact_mod_cast hlt_real
      exact hlt_nat
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico a (a + M)).card := Finset.card_le_card hsub
    _ = M := by simp

lemma c2_three_divisors_gap_lower_bound {n d₁ d₂ d₃ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃) :
    d₁ * d₂ * d₃ ≤ n * (d₂ - d₁) * (d₃ - d₁) * (d₃ - d₂) := by
  have hq1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁
  have hq2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂
  have hq3 : d₃ * (n / d₃) = n := Nat.mul_div_cancel' hd₃
  have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hn
  have hd2_pos : 0 < d₂ := lt_trans hd1_pos h12
  have hd3_pos : 0 < d₃ := lt_trans hd2_pos h23
  set q₁ : ℤ := ↑(n / d₁)
  set q₂ : ℤ := ↑(n / d₂)
  set q₃ : ℤ := ↑(n / d₃)
  set D : ℤ := ((d₃ : ℤ) - (d₁ : ℤ)) * (q₁ - q₂) - ((d₂ : ℤ) - (d₁ : ℤ)) * (q₁ - q₃)
  have h1z : (d₁ : ℤ) * q₁ = (n : ℤ) := by dsimp only [q₁]; exact_mod_cast hq1
  have h2z : (d₂ : ℤ) * q₂ = (n : ℤ) := by dsimp only [q₂]; exact_mod_cast hq2
  have h3z : (d₃ : ℤ) * q₃ = (n : ℤ) := by dsimp only [q₃]; exact_mod_cast hq3
  have hdet : (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ) * D =
      (n : ℤ) * ((d₂ : ℤ) - (d₁ : ℤ)) * ((d₃ : ℤ) - (d₁ : ℤ)) * ((d₃ : ℤ) - (d₂ : ℤ)) := by
    dsimp only [D]
    have e1 : (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ) * (((d₃ : ℤ) - (d₁ : ℤ)) * (q₁ - q₂)) =
        ((d₃ : ℤ) - (d₁ : ℤ)) * ((d₂ : ℤ) * (d₃ : ℤ) * ((d₁ : ℤ) * q₁) -
          (d₁ : ℤ) * (d₃ : ℤ) * ((d₂ : ℤ) * q₂)) := by ring
    have e2 : (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ) * (((d₂ : ℤ) - (d₁ : ℤ)) * (q₁ - q₃)) =
        ((d₂ : ℤ) - (d₁ : ℤ)) * ((d₂ : ℤ) * (d₃ : ℤ) * ((d₁ : ℤ) * q₁) -
          (d₁ : ℤ) * (d₂ : ℤ) * ((d₃ : ℤ) * q₃)) := by ring
    rw [mul_sub, e1, e2, h1z, h2z, h3z]
    ring
  have hD_pos : 0 < D := by
    have hrhs_pos : (0 : ℤ) < (n : ℤ) * ((d₂ : ℤ) - (d₁ : ℤ)) * ((d₃ : ℤ) - (d₁ : ℤ)) * ((d₃ : ℤ) - (d₂ : ℤ)) := by
      have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      have h12' : (0 : ℤ) < (d₂ : ℤ) - (d₁ : ℤ) := by omega
      have h13' : (0 : ℤ) < (d₃ : ℤ) - (d₁ : ℤ) := by omega
      have h23' : (0 : ℤ) < (d₃ : ℤ) - (d₂ : ℤ) := by omega
      positivity
    have hprod_pos : (0 : ℤ) < (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ) := by
      have : (0 : ℤ) < (d₁ : ℤ) := by exact_mod_cast hd1_pos
      have : (0 : ℤ) < (d₂ : ℤ) := by exact_mod_cast hd2_pos
      have : (0 : ℤ) < (d₃ : ℤ) := by exact_mod_cast hd3_pos
      positivity
    nlinarith [hdet]
  have hD_ge1 : (1 : ℤ) ≤ D := by omega
  have hprod_nonneg : (0 : ℤ) ≤ (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ) := by positivity
  have hineq : (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ) ≤
      (n : ℤ) * ((d₂ : ℤ) - (d₁ : ℤ)) * ((d₃ : ℤ) - (d₁ : ℤ)) * ((d₃ : ℤ) - (d₂ : ℤ)) := by
    calc (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ)
        = (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ) * 1 := by ring
      _ ≤ (d₁ : ℤ) * (d₂ : ℤ) * (d₃ : ℤ) * D := mul_le_mul_of_nonneg_left hD_ge1 hprod_nonneg
      _ = (n : ℤ) * ((d₂ : ℤ) - (d₁ : ℤ)) * ((d₃ : ℤ) - (d₁ : ℤ)) * ((d₃ : ℤ) - (d₂ : ℤ)) := hdet
  zify [le_of_lt h12, le_of_lt (lt_trans h12 h23), le_of_lt h23]
  exact hineq

lemma c3_comp_sum_sq_sub_four_mul {n d : ℕ} (hd : d ∣ n) :
    ((d + n / d : ℕ) : ℤ) ^ 2 - 4 * (n : ℤ) = ((d : ℤ) - ((n / d : ℕ) : ℤ)) ^ 2 := by
  have h : (d : ℤ) * ((n / d : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [Nat.cast_add]
  linear_combination 4 * h

lemma c3_three_divisors_delta_lower_bound {n d₁ d₂ d₃ : ℕ} {Δ : ℝ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ))
    (hhi₃ : (d₃ : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    4 * Real.sqrt (n : ℝ) < Δ ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hgap_nat := c2_three_divisors_gap_lower_bound hn hd₁ hd₂ hd₃ h12 h23
  have hgap : (d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ) ≤
      (n : ℝ) * ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₃ : ℝ) - (d₁ : ℝ)) * ((d₃ : ℝ) - (d₂ : ℝ)) := by
    have h1 : ((d₁ * d₂ * d₃ : ℕ) : ℝ) ≤
        ((n * (d₂ - d₁) * (d₃ - d₁) * (d₃ - d₂) : ℕ) : ℝ) := by exact_mod_cast hgap_nat
    simpa [Nat.cast_sub (le_of_lt h12), Nat.cast_sub (le_of_lt (lt_trans h12 h23)),
           Nat.cast_sub (le_of_lt h23)] using h1
  have hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ) := lt_trans hlo₁ (by exact_mod_cast h12)
  have hlo₃ : Real.sqrt (n : ℝ) < (d₃ : ℝ) := lt_trans hlo₂ (by exact_mod_cast h23)
  have hlhs : (n : ℝ) * Real.sqrt (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    have h12_mul : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
      rw [← hsq]
      exact mul_lt_mul'' hlo₁ hlo₂ (le_of_lt hsqrt_pos) (le_of_lt hsqrt_pos)
    exact mul_lt_mul'' h12_mul hlo₃ (le_of_lt hn_pos) (le_of_lt hsqrt_pos)
  set x : ℝ := (d₂ : ℝ) - (d₁ : ℝ)
  set y : ℝ := (d₃ : ℝ) - (d₂ : ℝ)
  have hx_pos : 0 < x := by
    have : (d₁ : ℝ) < (d₂ : ℝ) := by exact_mod_cast h12
    linarith
  have hy_pos : 0 < y := by
    have : (d₂ : ℝ) < (d₃ : ℝ) := by exact_mod_cast h23
    linarith
  have hxy_pos : 0 < x + y := by linarith
  have hxy_lt : x + y < Δ := by linarith
  have hamgm : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hcub : 4 * (x * (x + y) * y) ≤ (x + y) ^ 3 := by
    nlinarith [hamgm]
  have hcub_lt : (x + y) ^ 3 < Δ ^ 3 :=
    pow_lt_pow_left₀ hxy_lt (le_of_lt hxy_pos) (by norm_num)
  have hrhs_eq : (n : ℝ) * ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₃ : ℝ) - (d₁ : ℝ)) * ((d₃ : ℝ) - (d₂ : ℝ)) =
      (n : ℝ) * (x * (x + y) * y) := by
    dsimp only [x, y]
    ring
  rw [hrhs_eq] at hgap
  have h4 : 4 * ((n : ℝ) * Real.sqrt (n : ℝ)) < (n : ℝ) * Δ ^ 3 := by
    have h4a : 4 * ((n : ℝ) * Real.sqrt (n : ℝ)) < 4 * ((n : ℝ) * (x * (x + y) * y)) := by
      linarith [hlhs, hgap]
    have h4b : 4 * ((n : ℝ) * (x * (x + y) * y)) ≤ (n : ℝ) * (x + y) ^ 3 := by
      have : 4 * ((n : ℝ) * (x * (x + y) * y)) = (n : ℝ) * (4 * (x * (x + y) * y)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hcub (le_of_lt hn_pos)
    have h4c : (n : ℝ) * (x + y) ^ 3 < (n : ℝ) * Δ ^ 3 :=
      mul_lt_mul_of_pos_left hcub_lt hn_pos
    linarith
  nlinarith [hn_pos]

lemma c4_gcd_ge_two_of_gt_sqrt {n d₁ d₂ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ)) (hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ)) :
    2 ≤ Nat.gcd d₁ d₂ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : n < d₁ * d₂ := by
    have hmul : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
      calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            (Real.mul_self_sqrt (le_of_lt hn_pos)).symm
        _ < (d₁ : ℝ) * (d₂ : ℝ) :=
            mul_lt_mul'' hlo₁ hlo₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact_mod_cast hmul
  have hlcm : Nat.lcm d₁ d₂ ≤ n := Nat.le_of_dvd hn (Nat.lcm_dvd hd₁ hd₂)
  have hmul_eq : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
  have hlt : n < Nat.gcd d₁ d₂ * n := by
    calc n < d₁ * d₂ := hprod
      _ = Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ := hmul_eq.symm
      _ ≤ Nat.gcd d₁ d₂ * n := Nat.mul_le_mul_left _ hlcm
  have hgt1 : 1 < Nat.gcd d₁ d₂ := by
    by_contra hle
    have hle1 : Nat.gcd d₁ d₂ ≤ 1 := le_of_not_gt hle
    have : Nat.gcd d₁ d₂ * n ≤ 1 * n := Nat.mul_le_mul_right n hle1
    omega
  omega

lemma c4_divisor_gap_ge_two_of_gt_sqrt {n d₁ d₂ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hlt : d₁ < d₂)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ)) :
    d₁ + 2 ≤ d₂ := by
  have hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ) := lt_trans hlo₁ (by exact_mod_cast hlt)
  have hgcd2 : 2 ≤ Nat.gcd d₁ d₂ := c4_gcd_ge_two_of_gt_sqrt hn hd₁ hd₂ hlo₁ hlo₂
  have hdvd : Nat.gcd d₁ d₂ ∣ d₂ - d₁ :=
    Nat.dvd_sub (Nat.gcd_dvd_right d₁ d₂) (Nat.gcd_dvd_left d₁ d₂)
  have hle : Nat.gcd d₁ d₂ ≤ d₂ - d₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
  omega

lemma c2_three_divisors_quadric_elim {n d₁ d₂ d₃ : ℕ}
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n) :
    let s : ℕ → ℤ := fun d => ((d + n / d : ℕ) : ℤ)
    let y : ℕ → ℤ := fun d => (d : ℤ) - ((n / d : ℕ) : ℤ)
    (s d₂ - s d₁) * y d₃ ^ 2 - (s d₃ - s d₁) * y d₂ ^ 2 + (s d₃ - s d₂) * y d₁ ^ 2 =
      (s d₂ - s d₁) * (s d₃ - s d₁) * (s d₃ - s d₂) := by
  dsimp only
  rw [← c3_comp_sum_sq_sub_four_mul hd₁, ← c3_comp_sum_sq_sub_four_mul hd₂,
      ← c3_comp_sum_sq_sub_four_mul hd₃]
  ring

lemma c2_laurent_vandermonde_bound {n p : ℕ} {d : Fin (2 * p + 1) → ℕ}
    (hn : 0 < n) (hp : 1 ≤ p) (hd : ∀ i, d i ∣ n) (hmono : StrictMono d) :
    (∏ i : Fin (2 * p + 1), d i) ^ p ≤
      n ^ (p * (p + 1) / 2) *
        ∏ i : Fin (2 * p + 1), ∏ j ∈ Finset.Ioi i, (d j - d i) := by
  have _ := hp
  have hd_pos : ∀ i, 0 < d i := fun i => Nat.pos_of_dvd_of_pos (hd i) hn
  let M : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℤ := fun i j =>
    if j.val < p then ((n / d i : ℕ) : ℤ) ^ (p - j.val)
    else (d i : ℤ) ^ (j.val - p)
  let Drow : Fin (2 * p + 1) → ℚ := fun i => (d i : ℚ) ^ p
  let Dcol : Fin (2 * p + 1) → ℚ := fun j =>
    if j.val < p then (n : ℚ) ^ (p - j.val) else 1
  have hmat : Matrix.diagonal Drow * M.map (Int.cast : ℤ → ℚ) =
      Matrix.vandermonde (fun i => (d i : ℚ)) * Matrix.diagonal Dcol := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.vandermonde_apply]
    dsimp only [M, Drow, Dcol]
    split_ifs with hj
    · rw [Int.cast_pow, Int.cast_natCast]
      have hdiv : ((n / d i : ℕ) : ℚ) * (d i : ℚ) = (n : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hd i)
      have hsplit : (d i : ℚ) ^ p = (d i : ℚ) ^ j.val * (d i : ℚ) ^ (p - j.val) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
      rw [hsplit, mul_assoc, ← mul_pow, mul_comm (d i : ℚ), hdiv]
    · rw [Int.cast_pow, Int.cast_natCast]
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hj), mul_one]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Matrix.det_vandermonde] at hdet
  have hmapdet : (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det M).symm
  rw [hmapdet] at hdet
  have hsum_tri : ∀ m : ℕ, ∑ k ∈ Finset.range m, (m - k) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have h1 : ∑ j ∈ Finset.range (k + 1), (k + 1 - j) =
          (k + 1) + ∑ j ∈ Finset.range k, (k - j) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
      rw [h1, ih]
      obtain ⟨q, hq⟩ := Nat.even_mul_succ_self k
      have hq2 : (k + 1) * (k + 1 + 1) = (k + 1 + q) + (k + 1 + q) := by linarith
      omega
  have hDcol : ∏ j : Fin (2 * p + 1), Dcol j = (n : ℚ) ^ (p * (p + 1) / 2) := by
    have hprod_eq : ∏ j : Fin (2 * p + 1), Dcol j =
        ∏ j : Fin (2 * p + 1), (n : ℚ) ^ (if j.val < p then p - j.val else 0) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [Dcol]
      split_ifs <;> simp
    rw [hprod_eq, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < p then p - k else 0) (2 * p + 1)]
    have hsplit_sum : ∑ k ∈ Finset.range (2 * p + 1), (if k < p then p - k else 0) =
        ∑ k ∈ Finset.range p, (p - k) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (2 * p + 1)).filter (fun k => k < p) = Finset.range p := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]
    rw [hsplit_sum, hsum_tri]
  rw [hDcol] at hdet
  have hDrow_pos : (0 : ℚ) < ∏ i : Fin (2 * p + 1), Drow i := by
    refine Finset.prod_pos fun i _ => pow_pos (by exact_mod_cast hd_pos i) p
  have hvand_pos : (0 : ℚ) <
      ∏ i : Fin (2 * p + 1), ∏ j ∈ Finset.Ioi i, ((d j : ℚ) - (d i : ℚ)) := by
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    have hij : d i < d j := hmono (Finset.mem_Ioi.mp hj)
    have : (d i : ℚ) < (d j : ℚ) := by exact_mod_cast hij
    linarith
  have hn_pos : (0 : ℚ) < (n : ℚ) ^ (p * (p + 1) / 2) :=
    pow_pos (by exact_mod_cast hn) _
  have hMdet_pos : (0 : ℚ) < (M.det : ℚ) := by
    nlinarith [mul_pos hvand_pos hn_pos]
  have hMdet_int_pos : (0 : ℤ) < M.det := by exact_mod_cast hMdet_pos
  have hMdet_ge_one : (1 : ℚ) ≤ (M.det : ℚ) := by exact_mod_cast hMdet_int_pos
  have hineq : ∏ i : Fin (2 * p + 1), Drow i ≤
      (∏ i : Fin (2 * p + 1), ∏ j ∈ Finset.Ioi i, ((d j : ℚ) - (d i : ℚ))) *
        (n : ℚ) ^ (p * (p + 1) / 2) := by
    rw [← hdet]
    exact le_mul_of_one_le_right (le_of_lt hDrow_pos) hMdet_ge_one
  have hlhs_cast : ∏ i : Fin (2 * p + 1), Drow i =
      (((∏ i : Fin (2 * p + 1), d i) ^ p : ℕ) : ℚ) := by
    simp only [Drow, Finset.prod_pow]
    push_cast
    rfl
  have hrhs_cast :
      (∏ i : Fin (2 * p + 1), ∏ j ∈ Finset.Ioi i, ((d j : ℚ) - (d i : ℚ))) *
        (n : ℚ) ^ (p * (p + 1) / 2) =
      (((n ^ (p * (p + 1) / 2) *
        ∏ i : Fin (2 * p + 1), ∏ j ∈ Finset.Ioi i, (d j - d i) : ℕ) : ℚ)) := by
    rw [mul_comm]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    have hij : d i ≤ d j := le_of_lt (hmono (Finset.mem_Ioi.mp hj))
    exact (Nat.cast_sub hij).symm
  rw [hlhs_cast, hrhs_cast] at hineq
  exact_mod_cast hineq

lemma c2_toy_laurent_vandermonde_five {n : ℕ} {d : Fin 5 → ℕ}
    (hn : 0 < n) (hd : ∀ i, d i ∣ n) (hmono : StrictMono d) :
    (∏ i : Fin 5, d i) ^ 2 ≤
      n ^ 3 * ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (d j - d i) := by
  exact c2_laurent_vandermonde_bound (p := 2) hn (by omega) hd hmono

lemma c3_finset_card_le_one_of_ge_quarter {n : ℕ} {ε : ℝ} {S : Finset ℕ}
    (hn : 0 < n) (hε : (1 : ℝ) / 4 ≤ ε)
    (hS : ∀ d ∈ S, d ∣ n ∧ Real.sqrt (n : ℝ) < (d : ℝ) ∧
      (d : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) :
    S.card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro d₁ hd₁ d₂ hd₂
  obtain ⟨hdiv₁, hlo₁, hhi₁⟩ := hS d₁ hd₁
  obtain ⟨hdiv₂, hlo₂, hhi₂⟩ := hS d₂ hd₂
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hhi₁' : (d₁ : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have hhi₂' : (d₂ : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  exact c1_at_most_one_divisor_quarter hn hdiv₁ hdiv₂ hlo₁ hhi₁' hlo₂ hhi₂'

lemma c3_prod_dvd_mul_gcd {n d₁ d₂ : ℕ} (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    d₁ * d₂ ∣ n * Nat.gcd d₁ d₂ := by
  rw [← Nat.gcd_mul_lcm d₁ d₂, Nat.mul_comm n (Nat.gcd d₁ d₂)]
  exact Nat.mul_dvd_mul_left (Nat.gcd d₁ d₂) (Nat.lcm_dvd hd₁ hd₂)

lemma c3_gcd_mul_coprime_prod_dvd {n d₁ d₂ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂) ∣ n := by
  have hg_pos : 0 < Nat.gcd d₁ d₂ :=
    Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_dvd_of_pos hd₁ hn)
  have hmul : Nat.gcd d₁ d₂ * (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)) =
      Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ := by
    have h1 : Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) = d₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
    have h2 : Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂) = d₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
    rw [h1, Nat.gcd_mul_lcm]
    calc Nat.gcd d₁ d₂ * (d₁ * (d₂ / Nat.gcd d₁ d₂))
        = d₁ * (Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂)) := by ring
      _ = d₁ * d₂ := by rw [h2]
  have heq : Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂) = Nat.lcm d₁ d₂ :=
    Nat.mul_left_cancel hg_pos hmul
  rw [heq]
  exact Nat.lcm_dvd hd₁ hd₂

lemma c3_lcm_dvd_prod_sub {n d₁ d₂ : ℕ} (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    Nat.lcm d₁ d₂ ∣ d₁ * d₂ - n := by
  have h1 : Nat.lcm d₁ d₂ ∣ d₁ * d₂ :=
    ⟨Nat.gcd d₁ d₂, by rw [← Nat.gcd_mul_lcm d₁ d₂, Nat.mul_comm]⟩
  exact Nat.dvd_sub h1 (Nat.lcm_dvd hd₁ hd₂)

lemma c3_lcm_le_prod_sub {n d₁ d₂ : ℕ} (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hprod : n < d₁ * d₂) :
    Nat.lcm d₁ d₂ ≤ d₁ * d₂ - n :=
  Nat.le_of_dvd (Nat.sub_pos_of_lt hprod) (c3_lcm_dvd_prod_sub hd₁ hd₂)

lemma c3_gcd_lower_bound_of_gt_sqrt {n d₁ d₂ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hprod : n < d₁ * d₂) :
    d₁ * d₂ ≤ (d₁ * d₂ - n) * Nat.gcd d₁ d₂ := by
  obtain ⟨c, hc⟩ := Nat.lcm_dvd hd₁ hd₂
  have hmul : d₁ * d₂ * c = Nat.gcd d₁ d₂ * n := by
    calc d₁ * d₂ * c = Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ * c := by rw [Nat.gcd_mul_lcm]
      _ = Nat.gcd d₁ d₂ * (Nat.lcm d₁ d₂ * c) := by ring
      _ = Nat.gcd d₁ d₂ * n := by rw [← hc]
  have hclt : c < Nat.gcd d₁ d₂ := by
    by_contra hge
    have hge' : Nat.gcd d₁ d₂ ≤ c := Nat.le_of_not_lt hge
    have hgpos : 0 < Nat.gcd d₁ d₂ :=
      Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_dvd_of_pos hd₁ hn)
    have h1 : Nat.gcd d₁ d₂ * n < Nat.gcd d₁ d₂ * (d₁ * d₂) :=
      Nat.mul_lt_mul_of_pos_left hprod hgpos
    have h2 : Nat.gcd d₁ d₂ * (d₁ * d₂) ≤ d₁ * d₂ * c := by
      calc Nat.gcd d₁ d₂ * (d₁ * d₂) = d₁ * d₂ * Nat.gcd d₁ d₂ := Nat.mul_comm _ _
        _ ≤ d₁ * d₂ * c := Nat.mul_le_mul_left _ hge'
    omega
  have hc1 : c + 1 ≤ Nat.gcd d₁ d₂ := hclt
  have hstep : d₁ * d₂ * c + d₁ * d₂ ≤ d₁ * d₂ * Nat.gcd d₁ d₂ := by
    calc d₁ * d₂ * c + d₁ * d₂ = d₁ * d₂ * (c + 1) := by ring
      _ ≤ d₁ * d₂ * Nat.gcd d₁ d₂ := Nat.mul_le_mul_left _ hc1
  have hsub : (d₁ * d₂ - n) * Nat.gcd d₁ d₂ = d₁ * d₂ * Nat.gcd d₁ d₂ - n * Nat.gcd d₁ d₂ :=
    Nat.sub_mul (d₁ * d₂) n (Nat.gcd d₁ d₂)
  have hcomm : n * Nat.gcd d₁ d₂ = Nat.gcd d₁ d₂ * n := Nat.mul_comm _ _
  rw [hsub]
  omega

lemma c3_divisor_gap_mul_excess_ge_prod {n d₁ d₂ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hlt : d₁ < d₂) (hprod : n < d₁ * d₂) :
    d₁ * d₂ ≤ (d₁ * d₂ - n) * (d₂ - d₁) := by
  have hgcd := c3_gcd_lower_bound_of_gt_sqrt hn hd₁ hd₂ hprod
  have hdvd : Nat.gcd d₁ d₂ ∣ d₂ - d₁ :=
    Nat.dvd_sub (Nat.gcd_dvd_right d₁ d₂) (Nat.gcd_dvd_left d₁ d₂)
  have hle : Nat.gcd d₁ d₂ ≤ d₂ - d₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
  exact le_trans hgcd (Nat.mul_le_mul_left _ hle)

lemma c3_gcd_mul_window_gt {n d₁ d₂ : ℕ} {Δ : ℝ}
    (hn : 0 < n) (_hΔ : 0 ≤ Δ) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ)) (hhi₁ : (d₁ : ℝ) < Real.sqrt (n : ℝ) + Δ)
    (hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ)) (hhi₂ : (d₂ : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    (n : ℝ) < (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2) * (Nat.gcd d₁ d₂ : ℝ) := by
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hprod_real : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₁, hlo₂]
  have hprod : n < d₁ * d₂ := by exact_mod_cast hprod_real
  have hgcd : d₁ * d₂ ≤ (d₁ * d₂ - n) * Nat.gcd d₁ d₂ :=
    c3_gcd_lower_bound_of_gt_sqrt hn hd₁ hd₂ hprod
  have hgcd_cast : ((d₁ * d₂ : ℕ) : ℝ) ≤ (((d₁ * d₂ - n) * Nat.gcd d₁ d₂ : ℕ) : ℝ) := by
    exact_mod_cast hgcd
  have hsub_cast : ((d₁ * d₂ - n : ℕ) : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ) := by
    rw [Nat.cast_sub hprod.le, Nat.cast_mul]
  rw [Nat.cast_mul, Nat.cast_mul, hsub_cast] at hgcd_cast
  have hupper : (d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ) < 2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2 := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₁, hlo₂, hhi₁, hhi₂]
  have hgpos : (0 : ℝ) < (Nat.gcd d₁ d₂ : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_dvd_of_pos hd₁ hn)
  have hmul_lt : ((d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ)) * (Nat.gcd d₁ d₂ : ℝ) <
      (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2) * (Nat.gcd d₁ d₂ : ℝ) := by
    nlinarith
  linarith

lemma c3_gcd_gt_rpow_div_three {n d₁ d₂ : ℕ} {ε : ℝ}
    (hn : 0 < n) (hε : 0 ≤ ε) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ))
    (hhi₁ : (d₁ : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε))
    (hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ))
    (hhi₂ : (d₂ : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) :
    (n : ℝ) ^ ε < 3 * (Nat.gcd d₁ d₂ : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have hΔ : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.rpow_nonneg hn_pos.le _
  have hwin := c3_gcd_mul_window_gt hn hΔ hd₁ hd₂ hlo₁ hhi₁ hlo₂ hhi₂
  have hprod1 : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 - ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hsq1 : ((n : ℝ) ^ ((1 : ℝ) / 2 - ε)) ^ 2 = (n : ℝ) ^ (1 - 2 * ε) := by
    rw [sq, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hle : (n : ℝ) ^ (1 - 2 * ε) ≤ (n : ℝ) ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsum : 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ) +
      ((n : ℝ) ^ ((1 : ℝ) / 2 - ε)) ^ 2 ≤ 3 * (n : ℝ) ^ (1 - ε) := by
    have h2 : 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ) = 2 * (n : ℝ) ^ (1 - ε) := by
      calc 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ)
          = 2 * ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * (n : ℝ) ^ (1 - ε) := by rw [hprod1]
    linarith
  have hgpos : (0 : ℝ) < (Nat.gcd d₁ d₂ : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_dvd_of_pos hd₁ hn)
  have h3 : (n : ℝ) < 3 * (n : ℝ) ^ (1 - ε) * (Nat.gcd d₁ d₂ : ℝ) := by
    nlinarith [hwin, hsum, hgpos]
  have hsplit : (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    have h1 : (1 - ε) + ε = (1 : ℝ) := by ring
    rw [h1, Real.rpow_one]
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hn_pos _
  have h3' : (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε <
      (n : ℝ) ^ (1 - ε) * (3 * (Nat.gcd d₁ d₂ : ℝ)) := by
    calc (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε = (n : ℝ) := hsplit
      _ < 3 * (n : ℝ) ^ (1 - ε) * (Nat.gcd d₁ d₂ : ℝ) := h3
      _ = (n : ℝ) ^ (1 - ε) * (3 * (Nat.gcd d₁ d₂ : ℝ)) := by ring
  exact lt_of_mul_lt_mul_left h3' hrpow_pos.le

lemma c3_divisor_gap_gt_rpow_div_three {n d₁ d₂ : ℕ} {ε : ℝ}
    (hn : 0 < n) (hε : 0 ≤ ε) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hlt : d₁ < d₂)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ))
    (hhi₁ : (d₁ : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε))
    (hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ))
    (hhi₂ : (d₂ : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) :
    (n : ℝ) ^ ε < 3 * ((d₂ - d₁ : ℕ) : ℝ) := by
  have hgcd := c3_gcd_gt_rpow_div_three hn hε hd₁ hd₂ hlo₁ hhi₁ hlo₂ hhi₂
  have hdvd : Nat.gcd d₁ d₂ ∣ d₂ - d₁ :=
    Nat.dvd_sub (Nat.gcd_dvd_right d₁ d₂) (Nat.gcd_dvd_left d₁ d₂)
  have hle : Nat.gcd d₁ d₂ ≤ d₂ - d₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
  have hle_real : (Nat.gcd d₁ d₂ : ℝ) ≤ ((d₂ - d₁ : ℕ) : ℝ) := by exact_mod_cast hle
  linarith

lemma c3_finset_spacing_card_bound {S : Finset ℕ} {δ : ℝ}
    (hne : S.Nonempty)
    (hgap : ∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁ < d₂ → δ ≤ (d₂ : ℝ) - (d₁ : ℝ)) :
    ((S.card - 1 : ℕ) : ℝ) * δ ≤ (S.max' hne : ℝ) - (S.min' hne : ℝ) := by
  induction hk : S.card generalizing S with
  | zero =>
    exact absurd hk (Finset.card_pos.mpr hne).ne'
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
      have hle : S.min' hne ≤ S.max' hne := Finset.min'_le S _ (Finset.max'_mem S hne)
      have hle' : (S.min' hne : ℝ) ≤ (S.max' hne : ℝ) := by exact_mod_cast hle
      linarith
    | succ m' =>
      let M := S.max' hne
      have hM_mem : M ∈ S := Finset.max'_mem S hne
      let T := S.erase M
      have hT_card : T.card = m' + 1 := by
        rw [Finset.card_erase_of_mem hM_mem, hk]
        omega
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hT_gap : ∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁ < d₂ → δ ≤ (d₂ : ℝ) - (d₁ : ℝ) := by
        intro d₁ hd₁ d₂ hd₂ hlt
        exact hgap d₁ (Finset.mem_erase.mp hd₁).2 d₂ (Finset.mem_erase.mp hd₂).2 hlt
      have hih := ih hT_ne hT_gap hT_card
      have hTmax_memT : T.max' hT_ne ∈ T := Finset.max'_mem T hT_ne
      have hTmax_memS : T.max' hT_ne ∈ S := (Finset.mem_erase.mp hTmax_memT).2
      have hTmax_ne : T.max' hT_ne ≠ M := (Finset.mem_erase.mp hTmax_memT).1
      have hTmax_lt : T.max' hT_ne < M :=
        lt_of_le_of_ne (Finset.le_max' S _ hTmax_memS) hTmax_ne
      have hstep : δ ≤ (S.max' hne : ℝ) - (T.max' hT_ne : ℝ) :=
        hgap (T.max' hT_ne) hTmax_memS M hM_mem hTmax_lt
      have hTmin_memS : T.min' hT_ne ∈ S :=
        (Finset.mem_erase.mp (Finset.min'_mem T hT_ne)).2
      have hmin_le : (S.min' hne : ℝ) ≤ (T.min' hT_ne : ℝ) := by
        exact_mod_cast Finset.min'_le S _ hTmin_memS
      have hsubS : m' + 1 + 1 - 1 = m' + 1 := Nat.add_sub_cancel (m' + 1) 1
      have hsubT : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
      rw [hsubS]
      rw [hsubT] at hih
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith

lemma c3_finset_card_gcd_spacing_bound {n : ℕ} {ε : ℝ} {S : Finset ℕ}
    (hn : 0 < n) (hε : 0 ≤ ε)
    (hS : ∀ d ∈ S, d ∣ n ∧ Real.sqrt (n : ℝ) < (d : ℝ) ∧
      (d : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) :
    ((S.card - 1 : ℕ) : ℝ) * (n : ℝ) ^ ε ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
  by_cases hne : S.Nonempty
  · have hgap : ∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁ < d₂ → (n : ℝ) ^ ε / 3 ≤ (d₂ : ℝ) - (d₁ : ℝ) := by
      intro d₁ hd₁ d₂ hd₂ hlt
      obtain ⟨hdiv₁, hlo₁, hhi₁⟩ := hS d₁ hd₁
      obtain ⟨hdiv₂, hlo₂, hhi₂⟩ := hS d₂ hd₂
      have hgt := c3_divisor_gap_gt_rpow_div_three hn hε hdiv₁ hdiv₂ hlt hlo₁ hhi₁ hlo₂ hhi₂
      rw [Nat.cast_sub hlt.le] at hgt
      linarith
    have hsp := c3_finset_spacing_card_bound hne hgap
    obtain ⟨_, _, hmax_hi⟩ := hS (S.max' hne) (Finset.max'_mem S hne)
    obtain ⟨_, hmin_lo, _⟩ := hS (S.min' hne) (Finset.min'_mem S hne)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.zero_sub, Nat.cast_zero, zero_mul]
    have hrpow : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - ε) :=
      Real.rpow_nonneg (Nat.cast_nonneg n) _
    linarith

lemma c3_finset_card_le_one_add_three_rpow {n : ℕ} {ε : ℝ} {S : Finset ℕ}
    (hn : 0 < n) (hε : 0 ≤ ε)
    (hS : ∀ d ∈ S, d ∣ n ∧ Real.sqrt (n : ℝ) < (d : ℝ) ∧
      (d : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) :
    (S.card : ℝ) ≤ 1 + 3 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hcard : S.card = 0
  · rw [hcard, Nat.cast_zero]
    have hrpow : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) :=
      Real.rpow_nonneg hn_pos.le _
    linarith
  · have h1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr hcard
    have hsp := c3_finset_card_gcd_spacing_bound hn hε hS
    have hsplit : (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) * (n : ℝ) ^ ε =
        (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      ring
    have hmul : ((S.card - 1 : ℕ) : ℝ) * (n : ℝ) ^ ε ≤
        (3 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε)) * (n : ℝ) ^ ε := by
      calc ((S.card - 1 : ℕ) : ℝ) * (n : ℝ) ^ ε
          ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := hsp
        _ = 3 * ((n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) * (n : ℝ) ^ ε) := by rw [hsplit]
        _ = (3 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε)) * (n : ℝ) ^ ε := by ring
    have hle : ((S.card - 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * ε) :=
      le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn_pos ε)
    rw [Nat.cast_sub h1, Nat.cast_one] at hle
    linarith

lemma c3_toy_three_divisors_gcd_lcm_bound {n d₁ d₂ d₃ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n) :
    d₁ * d₂ * d₃ * Nat.gcd d₁ (Nat.gcd d₂ d₃) ≤
      n * Nat.gcd d₁ d₂ * Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃ := by
  have hd₁0 : d₁ ≠ 0 := (Nat.pos_of_dvd_of_pos hd₁ hn).ne'
  have hd₂0 : d₂ ≠ 0 := (Nat.pos_of_dvd_of_pos hd₂ hn).ne'
  have hd₃0 : d₃ ≠ 0 := (Nat.pos_of_dvd_of_pos hd₃ hn).ne'
  have hg₁₂ : Nat.gcd d₁ d₂ ≠ 0 :=
    (Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_dvd_of_pos hd₁ hn)).ne'
  have hg₁₃ : Nat.gcd d₁ d₃ ≠ 0 :=
    (Nat.gcd_pos_of_pos_left d₃ (Nat.pos_of_dvd_of_pos hd₁ hn)).ne'
  have hg₂₃ : Nat.gcd d₂ d₃ ≠ 0 :=
    (Nat.gcd_pos_of_pos_left d₃ (Nat.pos_of_dvd_of_pos hd₂ hn)).ne'
  have hg₁₂₃ : Nat.gcd d₁ (Nat.gcd d₂ d₃) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hd₁ hn)).ne'
  have hl₂₃ : Nat.lcm d₂ d₃ ≠ 0 := Nat.lcm_ne_zero hd₂0 hd₃0
  have hl₁₂₃ : Nat.lcm d₁ (Nat.lcm d₂ d₃) ≠ 0 := Nat.lcm_ne_zero hd₁0 hl₂₃
  have heq : d₁ * d₂ * d₃ * Nat.gcd d₁ (Nat.gcd d₂ d₃) =
      Nat.lcm d₁ (Nat.lcm d₂ d₃) * Nat.gcd d₁ d₂ * Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃ := by
    apply Nat.eq_of_factorization_eq
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd₁0 hd₂0) hd₃0) hg₁₂₃
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl₁₂₃ hg₁₂) hg₁₃) hg₂₃
    · intro p
      rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hd₁0 hd₂0) hd₃0) hg₁₂₃,
          Nat.factorization_mul (mul_ne_zero hd₁0 hd₂0) hd₃0,
          Nat.factorization_mul hd₁0 hd₂0,
          Nat.factorization_gcd hd₁0 hg₂₃,
          Nat.factorization_mul (mul_ne_zero (mul_ne_zero hl₁₂₃ hg₁₂) hg₁₃) hg₂₃,
          Nat.factorization_mul (mul_ne_zero hl₁₂₃ hg₁₂) hg₁₃,
          Nat.factorization_mul hl₁₂₃ hg₁₂,
          Nat.factorization_lcm hd₁0 hl₂₃,
          Nat.factorization_lcm hd₂0 hd₃0,
          Nat.factorization_gcd hd₁0 hd₂0,
          Nat.factorization_gcd hd₁0 hd₃0,
          Nat.factorization_gcd hd₂0 hd₃0]
      simp only [Finsupp.add_apply, Finsupp.inf_apply, Finsupp.sup_apply]
      omega
  have hlcm_le : Nat.lcm d₁ (Nat.lcm d₂ d₃) ≤ n :=
    Nat.le_of_dvd hn (Nat.lcm_dvd hd₁ (Nat.lcm_dvd hd₂ hd₃))
  rw [heq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlcm_le))

lemma c3_three_divisors_gcd_window_lower_bound {n d₁ d₂ d₃ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ))
    (hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ))
    (hlo₃ : Real.sqrt (n : ℝ) < (d₃ : ℝ)) :
    Real.sqrt (n : ℝ) * (Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℝ) <
      (Nat.gcd d₁ d₂ : ℝ) * (Nat.gcd d₁ d₃ : ℝ) * (Nat.gcd d₂ d₃ : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h12 : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₁, hlo₂]
  have h12_pos : (0 : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := lt_trans hn_pos h12
  have h1 : (n : ℝ) * Real.sqrt (n : ℝ) < ((d₁ : ℝ) * (d₂ : ℝ)) * Real.sqrt (n : ℝ) :=
    mul_lt_mul_of_pos_right h12 (Real.sqrt_pos.mpr hn_pos)
  have h2 : ((d₁ : ℝ) * (d₂ : ℝ)) * Real.sqrt (n : ℝ) < ((d₁ : ℝ) * (d₂ : ℝ)) * (d₃ : ℝ) :=
    mul_lt_mul_of_pos_left hlo₃ h12_pos
  have h123 : (n : ℝ) * Real.sqrt (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ) := lt_trans h1 h2
  have hgpos : (0 : ℝ) < (Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hd₁ hn)
  have hlt : (n : ℝ) * (Real.sqrt (n : ℝ) * (Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℝ)) <
      ((d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ)) * (Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℝ) := by
    calc (n : ℝ) * (Real.sqrt (n : ℝ) * (Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℝ))
        = ((n : ℝ) * Real.sqrt (n : ℝ)) * (Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℝ) := by ring
      _ < ((d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ)) * (Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℝ) :=
          mul_lt_mul_of_pos_right h123 hgpos
  have hbound : ((d₁ * d₂ * d₃ * Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℕ) : ℝ) ≤
      ((n * Nat.gcd d₁ d₂ * Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃ : ℕ) : ℝ) := by
    exact_mod_cast c3_toy_three_divisors_gcd_lcm_bound hn hd₁ hd₂ hd₃
  push_cast at hbound
  have hbound' : ((d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ)) * (Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℝ) ≤
      (n : ℝ) * ((Nat.gcd d₁ d₂ : ℝ) * (Nat.gcd d₁ d₃ : ℝ) * (Nat.gcd d₂ d₃ : ℝ)) := by
    calc ((d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ)) * (Nat.gcd d₁ (Nat.gcd d₂ d₃) : ℝ)
        ≤ (n : ℝ) * (Nat.gcd d₁ d₂ : ℝ) * (Nat.gcd d₁ d₃ : ℝ) * (Nat.gcd d₂ d₃ : ℝ) := hbound
      _ = (n : ℝ) * ((Nat.gcd d₁ d₂ : ℝ) * (Nat.gcd d₁ d₃ : ℝ) * (Nat.gcd d₂ d₃ : ℝ)) := by ring
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hbound') hn_pos.le

lemma c3_comp_sum_diff_mul_prod {n d₁ d₂ : ℕ} (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    (d₁ : ℤ) * (d₂ : ℤ) * (((d₂ + n / d₂ : ℕ) : ℤ) - ((d₁ + n / d₁ : ℕ) : ℤ)) =
      ((d₂ : ℤ) - (d₁ : ℤ)) * ((d₁ : ℤ) * (d₂ : ℤ) - (n : ℤ)) := by
  have h1 : (d₁ : ℤ) * ((n / d₁ : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hd₁
  have h2 : (d₂ : ℤ) * ((n / d₂ : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hd₂
  rw [Nat.cast_add, Nat.cast_add]
  linear_combination (d₁ : ℤ) * h2 - (d₂ : ℤ) * h1

lemma c3_comp_diff_diff_mul_prod {n d₁ d₂ : ℕ} (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    (d₁ : ℤ) * (d₂ : ℤ) *
        (((d₂ : ℤ) - ((n / d₂ : ℕ) : ℤ)) - ((d₁ : ℤ) - ((n / d₁ : ℕ) : ℤ))) =
      ((d₂ : ℤ) - (d₁ : ℤ)) * ((d₁ : ℤ) * (d₂ : ℤ) + (n : ℤ)) := by
  have h1 : (d₁ : ℤ) * ((n / d₁ : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hd₁
  have h2 : (d₂ : ℤ) * ((n / d₂ : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hd₂
  linear_combination (d₂ : ℤ) * h1 - (d₁ : ℤ) * h2

lemma c3_comp_diff_sq_sub_comp_sum_sq {n d₁ d₂ : ℕ} :
    let s : ℕ → ℤ := fun d => ((d + n / d : ℕ) : ℤ)
    let u : ℕ → ℤ := fun d => (d : ℤ) - ((n / d : ℕ) : ℤ)
    (u d₂ - u d₁) ^ 2 - (s d₂ - s d₁) ^ 2 =
      4 * ((d₂ : ℤ) - (d₁ : ℤ)) * (((n / d₁ : ℕ) : ℤ) - ((n / d₂ : ℕ) : ℤ)) := by
  intro s u
  simp only [s, u, Nat.cast_add]
  ring

lemma c3_comp_sum_diff_lt_comp_diff_diff {n d₁ d₂ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hlt : d₁ < d₂) :
    ((d₂ + n / d₂ : ℕ) : ℤ) - ((d₁ + n / d₁ : ℕ) : ℤ) <
      ((d₂ : ℤ) - ((n / d₂ : ℕ) : ℤ)) - ((d₁ : ℤ) - ((n / d₁ : ℕ) : ℤ)) := by
  have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁
  have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂
  have hq2_pos : 0 < n / d₂ :=
    Nat.div_pos (Nat.le_of_dvd hn hd₂) (Nat.pos_of_dvd_of_pos hd₂ hn)
  have hq_lt : n / d₂ < n / d₁ := by
    by_contra hge
    have hge' : n / d₁ ≤ n / d₂ := Nat.le_of_not_lt hge
    have hmul : d₁ * (n / d₁) < d₂ * (n / d₂) := by
      calc d₁ * (n / d₁) ≤ d₁ * (n / d₂) := Nat.mul_le_mul_left d₁ hge'
        _ < d₂ * (n / d₂) := Nat.mul_lt_mul_of_pos_right hlt hq2_pos
    rw [h1, h2] at hmul
    exact Nat.lt_irrefl n hmul
  have hq_lt_int : ((n / d₂ : ℕ) : ℤ) < ((n / d₁ : ℕ) : ℤ) := Nat.cast_lt.mpr hq_lt
  rw [Nat.cast_add, Nat.cast_add]
  linarith

lemma c3_comp_sum_diff_mul_n_lt {n d₁ d₂ : ℕ} {Δ : ℝ}
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hlt : d₁ < d₂)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ)) (hhi₁ : (d₁ : ℝ) < Real.sqrt (n : ℝ) + Δ)
    (hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ)) (hhi₂ : (d₂ : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    (n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) <
      Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2) := by
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hprod_real : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₁, hlo₂]
  have hprod : n < d₁ * d₂ := by exact_mod_cast hprod_real
  have hs_lt : ((d₁ + n / d₁ : ℕ) : ℝ) < ((d₂ + n / d₂ : ℕ) : ℝ) := by
    exact_mod_cast c1_comp_sum_strict_mono hd₁ hd₂ hlt hprod
  have hs_pos : (0 : ℝ) < ((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ) := by linarith
  have h1 : (d₁ : ℝ) * ((n / d₁ : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd₁
  have h2 : (d₂ : ℝ) * ((n / d₂ : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd₂
  have hid : (d₁ : ℝ) * (d₂ : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) =
      ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_add]
    linear_combination (d₁ : ℝ) * h2 - (d₂ : ℝ) * h1
  have hstep1 : (n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) <
      (d₁ : ℝ) * (d₂ : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) :=
    mul_lt_mul_of_pos_right hprod_real hs_pos
  have hlt_real : (d₁ : ℝ) < (d₂ : ℝ) := by exact_mod_cast hlt
  have hgap_pos : (0 : ℝ) < (d₂ : ℝ) - (d₁ : ℝ) := by linarith
  have hgap_lt : (d₂ : ℝ) - (d₁ : ℝ) < Δ := by linarith
  have hexcess_pos : (0 : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ) := by linarith
  have hexcess_lt : (d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ) < 2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2 := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₁, hlo₂, hhi₁, hhi₂]
  have hstep2 : ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ)) <
      Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2) := by
    nlinarith
  linarith

lemma c3_comp_sum_excess_mul_sqrt_lt {n d : ℕ} {Δ : ℝ}
    (hn : 0 < n) (hd : d ∣ n)
    (hlo : Real.sqrt (n : ℝ) < (d : ℝ)) (hhi : (d : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    0 < ((d + n / d : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) ∧
      Real.sqrt (n : ℝ) * (((d + n / d : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ)) < Δ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd hn
  have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hid : (d : ℝ) * (((d + n / d : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ)) =
      ((d : ℝ) - Real.sqrt (n : ℝ)) ^ 2 := by
    rw [Nat.cast_add]
    linear_combination hmul - hsq
  have hdiff_pos : 0 < (d : ℝ) - Real.sqrt (n : ℝ) := by linarith
  have hdiff_lt : (d : ℝ) - Real.sqrt (n : ℝ) < Δ := by linarith
  have hsq_pos : 0 < ((d : ℝ) - Real.sqrt (n : ℝ)) ^ 2 := sq_pos_of_pos hdiff_pos
  have hexcess_pos : 0 < ((d + n / d : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
    nlinarith [hid, hd_pos, hsq_pos]
  constructor
  · exact hexcess_pos
  · have hlt1 : Real.sqrt (n : ℝ) * (((d + n / d : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ)) <
        (d : ℝ) * (((d + n / d : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ)) :=
      mul_lt_mul_of_pos_right hlo hexcess_pos
    have hlt2 : ((d : ℝ) - Real.sqrt (n : ℝ)) ^ 2 < Δ ^ 2 := by
      nlinarith [hdiff_pos, hdiff_lt]
    linarith [hlt1, hid, hlt2]

lemma c3_comp_sum_diff_mul_sqrt_lt {n d₁ d₂ : ℕ} {Δ : ℝ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ))
    (hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ)) (hhi₂ : (d₂ : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    Real.sqrt (n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) < Δ ^ 2 := by
  have h1 := (c3_comp_sum_excess_mul_sqrt_lt
    (Δ := (d₁ : ℝ) - Real.sqrt (n : ℝ) + 1) hn hd₁ hlo₁ (by linarith)).1
  have h2 := (c3_comp_sum_excess_mul_sqrt_lt hn hd₂ hlo₂ hhi₂).2
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  nlinarith [h1, h2, hsqrt_pos]

lemma c3_comp_diff_real_bounds {n d : ℕ} {Δ : ℝ}
    (hn : 0 < n) (_hΔ : 0 ≤ Δ) (hd : d ∣ n)
    (hlo : Real.sqrt (n : ℝ) < (d : ℝ)) (hhi : (d : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    0 < (d : ℝ) - ((n / d : ℕ) : ℝ) ∧ (d : ℝ) - ((n / d : ℕ) : ℝ) < 2 * Δ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd hn
  have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  constructor
  · have hlt : (d : ℝ) * ((n / d : ℕ) : ℝ) < (d : ℝ) * (d : ℝ) := by
      nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo, hmul]
    exact sub_pos.mpr (lt_of_mul_lt_mul_left hlt hd_pos.le)
  · by_cases hle : Δ ≤ (d : ℝ)
    · have hsub_nonneg : 0 ≤ (d : ℝ) - Δ := by linarith
      have hsub_lt : (d : ℝ) - Δ < Real.sqrt (n : ℝ) := by linarith
      have hsq_lt : ((d : ℝ) - Δ) * ((d : ℝ) - Δ) < (n : ℝ) := by
        nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hsub_nonneg, hsub_lt]
      have hmul_lt : (d : ℝ) * ((d : ℝ) - ((n / d : ℕ) : ℝ)) < (d : ℝ) * (2 * Δ) := by
        nlinarith [hsq_lt, hmul, sq_nonneg Δ]
      exact lt_of_mul_lt_mul_left hmul_lt hd_pos.le
    · have hq_nonneg : (0 : ℝ) ≤ ((n / d : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith

lemma c3_two_divisors_n_elim_sq_diff {n d₁ d₂ : ℕ}
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    let s : ℕ → ℤ := fun d => ((d + n / d : ℕ) : ℤ)
    let u : ℕ → ℤ := fun d => (d : ℤ) - ((n / d : ℕ) : ℤ)
    (s d₂ - s d₁) * (s d₂ + s d₁) = (u d₂ - u d₁) * (u d₂ + u d₁) := by
  intro s u
  have h1 : (s d₁) ^ 2 - 4 * (n : ℤ) = (u d₁) ^ 2 := c3_comp_sum_sq_sub_four_mul hd₁
  have h2 : (s d₂) ^ 2 - 4 * (n : ℤ) = (u d₂) ^ 2 := c3_comp_sum_sq_sub_four_mul hd₂
  calc (s d₂ - s d₁) * (s d₂ + s d₁)
      = ((s d₂) ^ 2 - 4 * (n : ℤ)) - ((s d₁) ^ 2 - 4 * (n : ℤ)) := by ring
    _ = (u d₂) ^ 2 - (u d₁) ^ 2 := by rw [h2, h1]
    _ = (u d₂ - u d₁) * (u d₂ + u d₁) := by ring

lemma c3_three_divisors_n_elim_identity {n d₁ d₂ d₃ : ℕ}
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n) :
    let s : ℕ → ℤ := fun d => ((d + n / d : ℕ) : ℤ)
    let u : ℕ → ℤ := fun d => (d : ℤ) - ((n / d : ℕ) : ℤ)
    (s d₃ - s d₂) * (u d₁) ^ 2 + (s d₂ - s d₁) * (u d₃) ^ 2 -
      (s d₃ - s d₁) * (u d₂) ^ 2 =
      (s d₂ - s d₁) * (s d₃ - s d₁) * (s d₃ - s d₂) := by
  intro s u
  have h1 : (u d₁) ^ 2 = (s d₁) ^ 2 - 4 * (n : ℤ) := (c3_comp_sum_sq_sub_four_mul hd₁).symm
  have h2 : (u d₂) ^ 2 = (s d₂) ^ 2 - 4 * (n : ℤ) := (c3_comp_sum_sq_sub_four_mul hd₂).symm
  have h3 : (u d₃) ^ 2 = (s d₃) ^ 2 - 4 * (n : ℤ) := (c3_comp_sum_sq_sub_four_mul hd₃).symm
  rw [h1, h2, h3]
  ring

lemma c3_four_divisors_n_elim_syzygy {n d₁ d₂ d₃ d₄ : ℕ}
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n) (hd₄ : d₄ ∣ n) :
    let s : ℕ → ℤ := fun d => ((d + n / d : ℕ) : ℤ)
    let u : ℕ → ℤ := fun d => (d : ℤ) - ((n / d : ℕ) : ℤ)
    (s d₃ - s d₂) * (s d₄ - s d₂) * (s d₄ - s d₃) * (u d₁) ^ 2 -
      (s d₃ - s d₁) * (s d₄ - s d₁) * (s d₄ - s d₃) * (u d₂) ^ 2 +
      (s d₂ - s d₁) * (s d₄ - s d₁) * (s d₄ - s d₂) * (u d₃) ^ 2 -
      (s d₂ - s d₁) * (s d₃ - s d₁) * (s d₃ - s d₂) * (u d₄) ^ 2 = 0 := by
  intro s u
  have h1 : (u d₁) ^ 2 = (s d₁) ^ 2 - 4 * (n : ℤ) := (c3_comp_sum_sq_sub_four_mul hd₁).symm
  have h2 : (u d₂) ^ 2 = (s d₂) ^ 2 - 4 * (n : ℤ) := (c3_comp_sum_sq_sub_four_mul hd₂).symm
  have h3 : (u d₃) ^ 2 = (s d₃) ^ 2 - 4 * (n : ℤ) := (c3_comp_sum_sq_sub_four_mul hd₃).symm
  have h4 : (u d₄) ^ 2 = (s d₄) ^ 2 - 4 * (n : ℤ) := (c3_comp_sum_sq_sub_four_mul hd₄).symm
  rw [h1, h2, h3, h4]
  ring

lemma c3_three_divisors_n_elim_strict_pos {n d₁ d₂ d₃ : ℕ}
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ)) :
    let s : ℕ → ℤ := fun d => ((d + n / d : ℕ) : ℤ)
    let u : ℕ → ℤ := fun d => (d : ℤ) - ((n / d : ℕ) : ℤ)
    0 < (s d₃ - s d₂) * (u d₁) ^ 2 + (s d₂ - s d₁) * (u d₃) ^ 2 -
      (s d₃ - s d₁) * (u d₂) ^ 2 := by
  intro s u
  rw [c3_three_divisors_n_elim_identity hd₁ hd₂ hd₃]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ) := lt_trans hlo₁ (Nat.cast_lt.mpr h12)
  have hlo₃ : Real.sqrt (n : ℝ) < (d₃ : ℝ) := lt_trans hlo₂ (Nat.cast_lt.mpr h23)
  have hprod12_real : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₁, hlo₂]
  have hprod23_real : (n : ℝ) < (d₂ : ℝ) * (d₃ : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₂, hlo₃]
  have hprod12 : n < d₁ * d₂ := by exact_mod_cast hprod12_real
  have hprod23 : n < d₂ * d₃ := by exact_mod_cast hprod23_real
  have hs12 : s d₁ < s d₂ :=
    Nat.cast_lt.mpr (c1_comp_sum_strict_mono hd₁ hd₂ h12 hprod12)
  have hs23 : s d₂ < s d₃ :=
    Nat.cast_lt.mpr (c1_comp_sum_strict_mono hd₂ hd₃ h23 hprod23)
  have hpos12 : 0 < s d₂ - s d₁ := by omega
  have hpos13 : 0 < s d₃ - s d₁ := by omega
  have hpos23 : 0 < s d₃ - s d₂ := by omega
  exact mul_pos (mul_pos hpos12 hpos13) hpos23

lemma c3_three_divisors_n_elim_sharp_bound {n d₁ d₂ d₃ : ℕ} {Δ : ℝ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ))
    (hhi₃ : (d₃ : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    let s : ℕ → ℤ := fun d => ((d + n / d : ℕ) : ℤ)
    let u : ℕ → ℤ := fun d => (d : ℤ) - ((n / d : ℕ) : ℤ)
    (n : ℝ) * Real.sqrt (n : ℝ) * (((s d₃ - s d₂) * (u d₁) ^ 2 + (s d₂ - s d₁) * (u d₃) ^ 2 -
      (s d₃ - s d₁) * (u d₂) ^ 2 : ℤ) : ℝ) < Δ ^ 6 := by
  intro s u
  rw [c3_three_divisors_n_elim_identity hd₁ hd₂ hd₃]
  have hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ) := lt_trans hlo₁ (Nat.cast_lt.mpr h12)
  have hlo₃ : Real.sqrt (n : ℝ) < (d₃ : ℝ) := lt_trans hlo₂ (Nat.cast_lt.mpr h23)
  have hhi₂ : (d₂ : ℝ) < Real.sqrt (n : ℝ) + Δ := lt_trans (Nat.cast_lt.mpr h23) hhi₃
  have hb12 := c3_comp_sum_diff_mul_sqrt_lt hn hd₁ hd₂ hlo₁ hlo₂ hhi₂
  have hb13 := c3_comp_sum_diff_mul_sqrt_lt hn hd₁ hd₃ hlo₁ hlo₃ hhi₃
  have hb23 := c3_comp_sum_diff_mul_sqrt_lt hn hd₂ hd₃ hlo₂ hlo₃ hhi₃
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hprod12_real : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₁, hlo₂]
  have hprod23_real : (n : ℝ) < (d₂ : ℝ) * (d₃ : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₂, hlo₃]
  have hprod12 : n < d₁ * d₂ := by exact_mod_cast hprod12_real
  have hprod23 : n < d₂ * d₃ := by exact_mod_cast hprod23_real
  have hs12 : ((d₁ + n / d₁ : ℕ) : ℝ) < ((d₂ + n / d₂ : ℕ) : ℝ) := by
    exact_mod_cast c1_comp_sum_strict_mono hd₁ hd₂ h12 hprod12
  have hs23 : ((d₂ + n / d₂ : ℕ) : ℝ) < ((d₃ + n / d₃ : ℕ) : ℝ) := by
    exact_mod_cast c1_comp_sum_strict_mono hd₂ hd₃ h23 hprod23
  have hp12 : 0 < Real.sqrt (n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) :=
    mul_pos hsqrt_pos (by linarith)
  have hp13 : 0 < Real.sqrt (n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) :=
    mul_pos hsqrt_pos (by linarith)
  have hp23 : 0 < Real.sqrt (n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₂ + n / d₂ : ℕ) : ℝ)) :=
    mul_pos hsqrt_pos (by linarith)
  have hΔ2_pos : 0 < Δ ^ 2 := lt_trans hp12 hb12
  have hΔ4_pos : 0 < Δ ^ 4 := by
    have h4eq : Δ ^ 4 = (Δ ^ 2) ^ 2 := by ring
    rw [h4eq]
    exact sq_pos_of_pos hΔ2_pos
  have hmul1 :
      (Real.sqrt (n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ))) *
        (Real.sqrt (n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ))) <
      Δ ^ 4 := by
    have h1 := mul_lt_mul_of_pos_right hb12 hp13
    have h2 := mul_lt_mul_of_pos_left hb13 hΔ2_pos
    have h4 : Δ ^ 2 * Δ ^ 2 = Δ ^ 4 := by ring
    linarith
  have hmul2 :
      ((Real.sqrt (n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ))) *
        (Real.sqrt (n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)))) *
        (Real.sqrt (n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₂ + n / d₂ : ℕ) : ℝ))) <
      Δ ^ 6 := by
    have h1 := mul_lt_mul_of_pos_right hmul1 hp23
    have h2 := mul_lt_mul_of_pos_left hb23 hΔ4_pos
    have h6 : Δ ^ 4 * Δ ^ 2 = Δ ^ 6 := by ring
    linarith
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  have heq :
      (n : ℝ) * Real.sqrt (n : ℝ) *
        ((((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) *
          (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) *
          (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₂ + n / d₂ : ℕ) : ℝ))) =
      ((Real.sqrt (n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ))) *
        (Real.sqrt (n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)))) *
        (Real.sqrt (n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₂ + n / d₂ : ℕ) : ℝ))) := by
    have hcube : (n : ℝ) * Real.sqrt (n : ℝ) =
        Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      congrArg (· * Real.sqrt (n : ℝ)) hsq.symm
    rw [hcube]
    ring
  rw [heq]
  exact hmul2

lemma c3_three_divisors_n_elim_upper_bound {n d₁ d₂ d₃ : ℕ} {Δ : ℝ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ))
    (hhi₃ : (d₃ : ℝ) < Real.sqrt (n : ℝ) + Δ) :
    let s : ℕ → ℤ := fun d => ((d + n / d : ℕ) : ℤ)
    let u : ℕ → ℤ := fun d => (d : ℤ) - ((n / d : ℕ) : ℤ)
    (n : ℝ) ^ 3 * (((s d₃ - s d₂) * (u d₁) ^ 2 + (s d₂ - s d₁) * (u d₃) ^ 2 -
      (s d₃ - s d₁) * (u d₂) ^ 2 : ℤ) : ℝ) <
      (Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2)) ^ 3 := by
  intro s u
  rw [c3_three_divisors_n_elim_identity hd₁ hd₂ hd₃]
  have hlo₂ : Real.sqrt (n : ℝ) < (d₂ : ℝ) := lt_trans hlo₁ (Nat.cast_lt.mpr h12)
  have hlo₃ : Real.sqrt (n : ℝ) < (d₃ : ℝ) := lt_trans hlo₂ (Nat.cast_lt.mpr h23)
  have hhi₂ : (d₂ : ℝ) < Real.sqrt (n : ℝ) + Δ := lt_trans (Nat.cast_lt.mpr h23) hhi₃
  have hhi₁ : (d₁ : ℝ) < Real.sqrt (n : ℝ) + Δ := lt_trans (Nat.cast_lt.mpr h12) hhi₂
  have h13 : d₁ < d₃ := lt_trans h12 h23
  have hb12 := c3_comp_sum_diff_mul_n_lt hd₁ hd₂ h12 hlo₁ hhi₁ hlo₂ hhi₂
  have hb13 := c3_comp_sum_diff_mul_n_lt hd₁ hd₃ h13 hlo₁ hhi₁ hlo₃ hhi₃
  have hb23 := c3_comp_sum_diff_mul_n_lt hd₂ hd₃ h23 hlo₂ hhi₂ hlo₃ hhi₃
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hprod12_real : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₁, hlo₂]
  have hprod23_real : (n : ℝ) < (d₂ : ℝ) * (d₃ : ℝ) := by
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsq, hlo₂, hlo₃]
  have hprod12 : n < d₁ * d₂ := by exact_mod_cast hprod12_real
  have hprod23 : n < d₂ * d₃ := by exact_mod_cast hprod23_real
  have hs12 : ((d₁ + n / d₁ : ℕ) : ℝ) < ((d₂ + n / d₂ : ℕ) : ℝ) := by
    exact_mod_cast c1_comp_sum_strict_mono hd₁ hd₂ h12 hprod12
  have hs23 : ((d₂ + n / d₂ : ℕ) : ℝ) < ((d₃ + n / d₃ : ℕ) : ℝ) := by
    exact_mod_cast c1_comp_sum_strict_mono hd₂ hd₃ h23 hprod23
  have hp12 : 0 < (n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) :=
    mul_pos hn_pos (by linarith)
  have hp13 : 0 < (n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) :=
    mul_pos hn_pos (by linarith)
  have hp23 : 0 < (n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₂ + n / d₂ : ℕ) : ℝ)) :=
    mul_pos hn_pos (by linarith)
  have hB_pos : 0 < Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2) := lt_trans hp12 hb12
  have hmul1 :
      ((n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ))) *
        ((n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ))) <
      (Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2)) ^ 2 := by
    have h1 := mul_lt_mul_of_pos_right hb12 hp13
    have h2 := mul_lt_mul_of_pos_left hb13 hB_pos
    have hsqB : (Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2)) *
        (Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2)) =
        (Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2)) ^ 2 := by ring
    linarith
  have hmul2 :
      (((n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ))) *
        ((n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)))) *
        ((n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₂ + n / d₂ : ℕ) : ℝ))) <
      (Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2)) ^ 3 := by
    have h1 := mul_lt_mul_of_pos_right hmul1 hp23
    have h2 := mul_lt_mul_of_pos_left hb23 (sq_pos_of_pos hB_pos)
    have hpow : (Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2)) ^ 2 *
        (Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2)) =
        (Δ * (2 * Δ * Real.sqrt (n : ℝ) + Δ ^ 2)) ^ 3 := by ring
    linarith
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  have heq :
      (n : ℝ) ^ 3 * ((((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) *
        (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)) *
        (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₂ + n / d₂ : ℕ) : ℝ))) =
      (((n : ℝ) * (((d₂ + n / d₂ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ))) *
        ((n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₁ + n / d₁ : ℕ) : ℝ)))) *
        ((n : ℝ) * (((d₃ + n / d₃ : ℕ) : ℝ) - ((d₂ + n / d₂ : ℕ) : ℝ))) := by ring
  rw [heq]
  exact hmul2

lemma c3_three_divisors_n_elim_rpow_bound {n d₁ d₂ d₃ : ℕ} {ε : ℝ}
    (hn : 0 < n) (hε : 0 ≤ ε) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n)
    (h12 : d₁ < d₂) (h23 : d₂ < d₃)
    (hlo₁ : Real.sqrt (n : ℝ) < (d₁ : ℝ))
    (hhi₃ : (d₃ : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) :
    let s : ℕ → ℤ := fun d => ((d + n / d : ℕ) : ℤ)
    let u : ℕ → ℤ := fun d => (d : ℤ) - ((n / d : ℕ) : ℤ)
    (((s d₃ - s d₂) * (u d₁) ^ 2 + (s d₂ - s d₁) * (u d₃) ^ 2 -
      (s d₃ - s d₁) * (u d₂) ^ 2 : ℤ) : ℝ) <
      27 * (n : ℝ) ^ ((3 : ℝ) / 2 - 6 * ε) := by
  intro s u
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have hΔ_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.rpow_pos_of_pos hn_pos _
  have hub := c3_three_divisors_n_elim_upper_bound hn hd₁ hd₂ hd₃ h12 h23 hlo₁ hhi₃
  have hprod1 : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 - ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hsq1 : ((n : ℝ) ^ ((1 : ℝ) / 2 - ε)) ^ 2 = (n : ℝ) ^ (1 - 2 * ε) := by
    rw [sq, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hle : (n : ℝ) ^ (1 - 2 * ε) ≤ (n : ℝ) ^ (1 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsum : 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ) +
      ((n : ℝ) ^ ((1 : ℝ) / 2 - ε)) ^ 2 ≤ 3 * (n : ℝ) ^ (1 - ε) := by
    have h2 : 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ) = 2 * (n : ℝ) ^ (1 - ε) := by
      calc 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ)
          = 2 * ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * (n : ℝ) ^ (1 - ε) := by rw [hprod1]
    linarith
  have hprod2 : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * (n : ℝ) ^ (1 - ε) =
      (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  let A : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 - ε) *
    (2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ) + ((n : ℝ) ^ ((1 : ℝ) / 2 - ε)) ^ 2)
  let B : ℝ := 3 * (n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)
  have hAB : A ≤ B := by
    calc A ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * (3 * (n : ℝ) ^ (1 - ε)) :=
          mul_le_mul_of_nonneg_left hsum hΔ_pos.le
      _ = 3 * ((n : ℝ) ^ ((1 : ℝ) / 2 - ε) * (n : ℝ) ^ (1 - ε)) := by ring
      _ = B := by rw [hprod2]
  have hA_nonneg : 0 ≤ A := by
    have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hinner : 0 ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) * Real.sqrt (n : ℝ) +
        ((n : ℝ) ^ ((1 : ℝ) / 2 - ε)) ^ 2 := by
      nlinarith [hΔ_pos, hsqrt_nn, sq_nonneg ((n : ℝ) ^ ((1 : ℝ) / 2 - ε))]
    exact mul_nonneg hΔ_pos.le hinner
  have hpow3 : A ^ 3 ≤ B ^ 3 := by
    have hfac : B ^ 3 - A ^ 3 = (B - A) * (B ^ 2 + A * B + A ^ 2) := by ring
    have hquad : 0 ≤ B ^ 2 + A * B + A ^ 2 := by
      nlinarith [sq_nonneg A, sq_nonneg B, hA_nonneg, hAB]
    nlinarith [hfac, hquad, hAB]
  have hrpow3 : ((n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) ^ 3 = (n : ℝ) ^ ((9 : ℝ) / 2 - 6 * ε) := by
    have h3 : ∀ x : ℝ, x ^ 3 = x * x * x := fun x => by ring
    rw [h3, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hn3 : (n : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 2 - 6 * ε) = (n : ℝ) ^ ((9 : ℝ) / 2 - 6 * ε) := by
    have hn3_eq : (n : ℝ) ^ (3 : ℕ) = (n : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast (n : ℝ) 3).symm
    rw [hn3_eq, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hB3 : B ^ 3 = (n : ℝ) ^ 3 * (27 * (n : ℝ) ^ ((3 : ℝ) / 2 - 6 * ε)) := by
    calc B ^ 3 = 27 * ((n : ℝ) ^ ((3 : ℝ) / 2 - 2 * ε)) ^ 3 := by ring
      _ = 27 * (n : ℝ) ^ ((9 : ℝ) / 2 - 6 * ε) := by rw [hrpow3]
      _ = 27 * ((n : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 2 - 6 * ε)) := by rw [← hn3]
      _ = (n : ℝ) ^ 3 * (27 * (n : ℝ) ^ ((3 : ℝ) / 2 - 6 * ε)) := by ring
  have hlt : (n : ℝ) ^ 3 * (((s d₃ - s d₂) * (u d₁) ^ 2 + (s d₂ - s d₁) * (u d₃) ^ 2 -
      (s d₃ - s d₁) * (u d₂) ^ 2 : ℤ) : ℝ) <
      (n : ℝ) ^ 3 * (27 * (n : ℝ) ^ ((3 : ℝ) / 2 - 6 * ε)) := by
    linarith [hub, hpow3, hB3]
  exact lt_of_mul_lt_mul_left hlt (pow_pos hn_pos 3).le

lemma c4_finset_card_of_step_span {S : Finset ℕ} {L : ℕ} {a Δ δ : ℝ}
    (hL : 0 < L) (_hΔ : 0 < Δ) (hδ : 0 < δ)
    (hmem : ∀ x ∈ S, a < (x : ℝ) ∧ (x : ℝ) < a + Δ)
    (hspan : ∀ (f : Fin S.card ↪o ℕ), (∀ i, f i ∈ S) →
      ∀ (i : ℕ) (hi : i + L < S.card),
        δ < (f ⟨i + L, hi⟩ : ℝ) - (f ⟨i, by omega⟩ : ℝ)) :
    S.card ≤ L * (Nat.floor (Δ / δ) + 1) := by
  by_cases hle : S.card ≤ L
  · exact le_trans hle (Nat.le_mul_of_pos_right L (Nat.succ_pos _))
  · push_neg at hle
    have hpos : 0 < S.card := lt_trans hL hle
    set q : ℕ := (S.card - 1) / L with hq_def
    set f : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
    have hf : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
    have hqL : q * L < S.card := by
      have h1 : q * L ≤ S.card - 1 := Nat.div_mul_le_self (S.card - 1) L
      omega
    let g : ℕ → ℝ := fun r =>
      if hr : r * L < S.card then (f ⟨r * L, hr⟩ : ℝ) else 0
    have hstep : ∀ r ∈ Finset.range q, δ ≤ g (r + 1) - g r := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hr1 : (r + 1) * L < S.card := by
        have : (r + 1) * L ≤ q * L := Nat.mul_le_mul_right L hr
        omega
      have hr0 : r * L < S.card := by
        have : r * L ≤ (r + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ r)
        omega
      have hsub := hspan f hf (r * L) (by simpa [Nat.add_mul] using hr1)
      have hgr1 : g (r + 1) = (f ⟨r * L + L, by simpa [Nat.add_mul] using hr1⟩ : ℝ) := by
        simp only [g, dif_pos hr1]
        congr 2
        ext
        ring
      have hgr0 : g r = (f ⟨r * L, hr0⟩ : ℝ) := by
        simp only [g, dif_pos hr0]
      rw [hgr1, hgr0]
      exact le_of_lt hsub
    have hsum : (q : ℝ) * δ ≤ g q - g 0 := by
      calc (q : ℝ) * δ
          = ∑ _r ∈ Finset.range q, δ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.range q, (g (r + 1) - g r) := Finset.sum_le_sum hstep
        _ = g q - g 0 := Finset.sum_range_sub g q
    have hgq : g q < a + Δ := by
      simp only [g, dif_pos hqL]
      exact (hmem _ (hf ⟨q * L, hqL⟩)).2
    have hg0 : a < g 0 := by
      have h0 : 0 * L < S.card := by simpa using hpos
      simp only [g, dif_pos h0]
      exact (hmem _ (hf ⟨0 * L, h0⟩)).1
    have hq_le : (q : ℝ) ≤ Δ / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have hq_floor : q ≤ Nat.floor (Δ / δ) := Nat.le_floor hq_le
    have hdiv : S.card - 1 = L * q + (S.card - 1) % L := by
      rw [hq_def, Nat.div_add_mod]
    have hmod : (S.card - 1) % L < L := Nat.mod_lt _ hL
    have hcard : S.card ≤ L * (q + 1) := by
      have : L * (q + 1) = L * q + L := by ring
      omega
    exact le_trans hcard (Nat.mul_le_mul_left L (Nat.add_le_add_right hq_floor 1))

lemma c4_card_ioi_sum (k : ℕ) :
    ∑ i : Fin (2 * k + 1), (Finset.Ioi i).card = k * (2 * k + 1) := by
  have h1 : ∀ i : Fin (2 * k + 1), (Finset.Ioi i).card = 2 * k - i.val := by
    intro i
    rw [Fin.card_Ioi]
    omega
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 * k - j) (2 * k + 1)]
  have h2 : ∑ j ∈ Finset.range (2 * k + 1), (2 * k - j) =
      ∑ j ∈ Finset.range (2 * k + 1), j := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    omega
  rw [h2, Finset.sum_range_id]
  have h3 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
    have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this]
    ring
  rw [h3, Nat.mul_div_right _ (by omega)]

lemma c4_finset_card_quarter_const {n : ℕ} {C : ℝ} (hn : 0 < n) (hC : 0 < C) :
    ((n.divisors).filter (fun d : ℕ => Real.sqrt (n : ℝ) < (d : ℝ) ∧
      (d : ℝ) < Real.sqrt (n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4))).card ≤
    Nat.ceil (C ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΔ : 0 ≤ C * (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hbound := c2_finset_card_le_ceil_comp_sum (n := n) (Δ := C * (n : ℝ) ^ ((1 : ℝ) / 4))
    (S := (n.divisors).filter (fun d : ℕ => Real.sqrt (n : ℝ) < (d : ℝ) ∧
      (d : ℝ) < Real.sqrt (n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)))
    hn hΔ (by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      exact ⟨hd.1.1, hd.2.1, hd.2.2⟩)
  have hsq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul hn_pos.le]
    norm_num
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  have hEq : (C * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / Real.sqrt (n : ℝ) = C ^ 2 := by
    rw [mul_pow, hsq, mul_div_cancel_right₀ _ hsqrt_ne]
  rwa [hEq] at hbound

lemma c4_finset_card_of_step_span_v2 {S : Finset ℕ} {L : ℕ} {a Δ δ : ℝ}
    (hL : 0 < L) (_hΔ : 0 < Δ) (hδ : 0 < δ)
    (hmem : ∀ x ∈ S, a < (x : ℝ) ∧ (x : ℝ) < a + Δ)
    (hspan : ∀ (f : Fin S.card ↪o ℕ), (∀ i, f i ∈ S) →
      ∀ (i : ℕ) (hi : i + L < S.card),
        δ < (f ⟨i + L, hi⟩ : ℝ) - (f ⟨i, by omega⟩ : ℝ)) :
    S.card ≤ L * (Nat.floor (Δ / δ) + 1) := by
  by_cases hle : S.card ≤ L
  · exact le_trans hle (Nat.le_mul_of_pos_right L (Nat.succ_pos _))
  · have hlt : L < S.card := Nat.lt_of_not_ge hle
    have hpos : 0 < S.card := lt_trans hL hlt
    set q : ℕ := (S.card - 1) / L with hq_def
    set f : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
    have hf : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
    have hqL : q * L < S.card := by
      have h1 : q * L ≤ S.card - 1 := Nat.div_mul_le_self (S.card - 1) L
      omega
    let g : ℕ → ℝ := fun r =>
      if hr : r * L < S.card then (f ⟨r * L, hr⟩ : ℝ) else 0
    have hstep : ∀ r ∈ Finset.range q, δ ≤ g (r + 1) - g r := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hr1 : (r + 1) * L < S.card := by
        have : (r + 1) * L ≤ q * L := Nat.mul_le_mul_right L hr
        omega
      have hr0 : r * L < S.card := by
        have : r * L ≤ (r + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ r)
        omega
      have hsub := hspan f hf (r * L) (by simpa [Nat.add_mul] using hr1)
      have hgr1 : g (r + 1) = (f ⟨r * L + L, by simpa [Nat.add_mul] using hr1⟩ : ℝ) := by
        simp only [g, dite_eq_left, hr1]
        congr 2
        ext
        ring
      have hgr0 : g r = (f ⟨r * L, hr0⟩ : ℝ) := by
        simp only [g, dite_eq_left, hr0]
      rw [hgr1, hgr0]
      exact le_of_lt hsub
    have hsum : (q : ℝ) * δ ≤ g q - g 0 := by
      calc (q : ℝ) * δ
          = ∑ _r ∈ Finset.range q, δ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.range q, (g (r + 1) - g r) := Finset.sum_le_sum hstep
        _ = g q - g 0 := Finset.sum_range_sub g q
    have hgq : g q < a + Δ := by
      simp only [g, dite_eq_left, hqL]
      exact (hmem _ (hf ⟨q * L, hqL⟩)).2
    have hg0 : a < g 0 := by
      have h0 : 0 * L < S.card := by simpa using hpos
      simp only [g, dite_eq_left, h0]
      exact (hmem _ (hf ⟨0 * L, h0⟩)).1
    have hq_le : (q : ℝ) ≤ Δ / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have hq_floor : q ≤ Nat.floor (Δ / δ) := Nat.le_floor hq_le
    have hdiv : S.card - 1 = L * q + (S.card - 1) % L := by
      rw [hq_def, Nat.div_add_mod]
    have hmod : (S.card - 1) % L < L := Nat.mod_lt _ hL
    have hcard : S.card ≤ L * (q + 1) := by
      have : L * (q + 1) = L * q + L := by ring
      omega
    exact le_trans hcard (Nat.mul_le_mul_left L (Nat.add_le_add_right hq_floor 1))

lemma c5_card_le_one_of_eps_ge_quarter {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : (1 : ℝ) / 4 ≤ ε) :
    ((n.divisors).filter (fun d : ℕ => Real.sqrt (n : ℝ) < (d : ℝ) ∧
      (d : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε))).card ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsub :
      (n.divisors).filter (fun d : ℕ => Real.sqrt (n : ℝ) < (d : ℝ) ∧
        (d : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) ⊆
      (n.divisors).filter (fun d : ℕ => Real.sqrt (n : ℝ) < (d : ℝ) ∧
        (d : ℝ) < Real.sqrt (n : ℝ) + 1 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
    intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, hd.2.1, by linarith⟩
  have hcard := c4_finset_card_quarter_const (n := n) (C := 1) hn (by norm_num)
  have hceil : Nat.ceil ((1 : ℝ) ^ 2) = 1 := by norm_num
  rw [hceil] at hcard
  exact (Finset.card_le_card hsub).trans hcard

lemma c5_pairwise_gcd_defect_ratio {n d₁ d₂ : ℕ} (hn : 0 < n)
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hlo₁ : n < d₁ * d₁) (hlo₂ : n < d₂ * d₂) :
    let g := Nat.gcd d₁ d₂
    let w := n / Nat.lcm d₁ d₂
    d₁ * d₂ * w = n * g ∧ 0 < w ∧ w < g := by
  intro g w
  have hlcm_dvd : Nat.lcm d₁ d₂ ∣ n := Nat.lcm_dvd hd₁ hd₂
  have hwl : w * Nat.lcm d₁ d₂ = n := Nat.div_mul_cancel hlcm_dvd
  have hgl : g * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
  have heq : d₁ * d₂ * w = n * g := by
    calc d₁ * d₂ * w = g * Nat.lcm d₁ d₂ * w := by rw [hgl]
      _ = (w * Nat.lcm d₁ d₂) * g := by ring
      _ = n * g := by rw [hwl]
  have hw_pos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with hw0 | hwpos
    · rw [hw0, zero_mul] at hwl; omega
    · exact hwpos
  have hn_lt : n < d₁ * d₂ := by
    by_contra hle
    push_neg at hle
    have h1 : (d₁ * d₂) * (d₁ * d₂) ≤ n * n := Nat.mul_le_mul hle hle
    have h2 : n * n < (d₁ * d₁) * (d₂ * d₂) := Nat.mul_lt_mul_of_lt_of_lt hlo₁ hlo₂
    have h3 : (d₁ * d₁) * (d₂ * d₂) = (d₁ * d₂) * (d₁ * d₂) := by ring
    omega
  have hw_lt_g : w < g := by
    by_contra hle
    push_neg at hle
    have h1 : n * g ≤ n * w := Nat.mul_le_mul_left n hle
    have h2 : n * w < d₁ * d₂ * w := Nat.mul_lt_mul_of_pos_right hn_lt hw_pos
    omega
  exact ⟨heq, hw_pos, hw_lt_g⟩

lemma c5_toy_three_divisors_lcm_identity {n d₁ d₂ d₃ : ℕ}
    (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) (hd₃ : d₃ ∣ n) :
    let L := Nat.lcm (Nat.lcm d₁ d₂) d₃
    n * Nat.gcd d₁ d₂ * Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃ =
      (n / L) * Nat.gcd (Nat.gcd d₁ d₂) d₃ * d₁ * d₂ * d₃ := by
  intro L
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hn
  have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hn
  have hd₃_pos : 0 < d₃ := Nat.pos_of_dvd_of_pos hd₃ hn
  have hL_dvd : L ∣ n := Nat.lcm_dvd (Nat.lcm_dvd hd₁ hd₂) hd₃
  have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd hn
  have hg12_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
  have hg13_pos : 0 < Nat.gcd d₁ d₃ := Nat.gcd_pos_of_pos_left d₃ hd₁_pos
  have hg23_pos : 0 < Nat.gcd d₂ d₃ := Nat.gcd_pos_of_pos_left d₃ hd₂_pos
  have hg123_pos : 0 < Nat.gcd (Nat.gcd d₁ d₂) d₃ := Nat.gcd_pos_of_pos_left d₃ hg12_pos
  have hlcm_eq : L * Nat.gcd d₁ d₂ * Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃ =
      Nat.gcd (Nat.gcd d₁ d₂) d₃ * d₁ * d₂ * d₃ := by
    apply Nat.eq_of_factorization_eq
    · positivity
    · positivity
    · intro p
      have hd₁0 : d₁ ≠ 0 := hd₁_pos.ne'
      have hd₂0 : d₂ ≠ 0 := hd₂_pos.ne'
      have hd₃0 : d₃ ≠ 0 := hd₃_pos.ne'
      have h12_0 : Nat.lcm d₁ d₂ ≠ 0 := Nat.lcm_ne_zero hd₁0 hd₂0
      rw [Nat.factorization_mul (by positivity) hg23_pos.ne',
          Nat.factorization_mul (by positivity) hg13_pos.ne',
          Nat.factorization_mul hL_pos.ne' hg12_pos.ne',
          Nat.factorization_mul (by positivity) hd₃0,
          Nat.factorization_mul (by positivity) hd₂0,
          Nat.factorization_mul hg123_pos.ne' hd₁0]
      simp only [L, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_lcm hd₁0 hd₂0, Nat.factorization_lcm h12_0 hd₃0,
        Nat.factorization_gcd hd₁0 hd₂0, Nat.factorization_gcd hd₁0 hd₃0,
        Nat.factorization_gcd hd₂0 hd₃0, Nat.factorization_gcd hg12_pos.ne' hd₃0,
        Finsupp.sup_apply, Finsupp.inf_apply]
      omega
  have hdiv : (n / L) * L = n := Nat.div_mul_cancel hL_dvd
  have hmul : (n / L) * (L * Nat.gcd d₁ d₂ * Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃) =
      (n / L) * (Nat.gcd (Nat.gcd d₁ d₂) d₃ * d₁ * d₂ * d₃) :=
    congr_arg (fun x => (n / L) * x) hlcm_eq
  calc n * Nat.gcd d₁ d₂ * Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃
      = (n / L) * L * Nat.gcd d₁ d₂ * Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃ := by rw [hdiv]
    _ = (n / L) * (L * Nat.gcd d₁ d₂ * Nat.gcd d₁ d₃ * Nat.gcd d₂ d₃) := by ring
    _ = (n / L) * (Nat.gcd (Nat.gcd d₁ d₂) d₃ * d₁ * d₂ * d₃) := hmul
    _ = (n / L) * Nat.gcd (Nat.gcd d₁ d₂) d₃ * d₁ * d₂ * d₃ := by ring

lemma c5_k_divisors_span_lower_bound {n m : ℕ} {d : Fin (2 * m + 1) → ℕ}
    (hn : 0 < n) (hm : 1 ≤ m) (hd : ∀ i, d i ∣ n) (hmono : StrictMono d)
    (hlo : ∀ i, Real.sqrt (n : ℝ) < (d i : ℝ)) :
    (n : ℝ) ^ ((m : ℝ) / (4 * (m : ℝ) + 2)) <
      (d ⟨2 * m, by omega⟩ : ℝ) - (d ⟨0, by omega⟩ : ℝ) := by
  set D : ℕ := d ⟨2 * m, by omega⟩ - d ⟨0, by omega⟩
  have hbase := c2_laurent_vandermonde_bound hn hm hd hmono
  have hsq : ((∏ i : Fin (2 * m + 1), d i) ^ m) ^ 2 ≤
      (n ^ (m * (m + 1) / 2) * ∏ i : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi i, (d j - d i)) ^ 2 :=
    Nat.pow_le_pow_left hbase 2
  have heven : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    have h2 : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    omega
  have hterm : ∀ i : Fin (2 * m + 1), n < d i ^ 2 := by
    intro i
    have hsq_r : (n : ℝ) < (d i : ℝ) ^ 2 := by
      have h := hlo i
      have hnn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hmul := mul_lt_mul'' h h hnn hnn
      rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hmul
      linarith
    exact_mod_cast hsq_r
  have hprod_gt : n ^ (2 * m + 1) < (∏ i : Fin (2 * m + 1), d i) ^ 2 := by
    rw [← Finset.prod_pow]
    have hconst : n ^ (2 * m + 1) = ∏ _i : Fin (2 * m + 1), n := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
    have hgen : ∀ s : Finset (Fin (2 * m + 1)), s.Nonempty →
        ∏ _i ∈ s, n < ∏ i ∈ s, d i ^ 2 := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simp only [Finset.prod_singleton]
        exact hterm a
      | cons a t ha ht ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact Nat.mul_lt_mul_of_lt_of_lt (hterm a) ih
    exact hgen Finset.univ Finset.univ_nonempty
  have hlhs_gt : n ^ (m * (m + 1)) * n ^ (m * m) < ((∏ i : Fin (2 * m + 1), d i) ^ m) ^ 2 := by
    have hpow := Nat.pow_lt_pow_left hprod_gt (by omega : m ≠ 0)
    have h1 : (n ^ (2 * m + 1)) ^ m = n ^ (m * (m + 1)) * n ^ (m * m) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h2 : ((∏ i : Fin (2 * m + 1), d i) ^ 2) ^ m = ((∏ i : Fin (2 * m + 1), d i) ^ m) ^ 2 := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    omega
  have hrhs_eq : (n ^ (m * (m + 1) / 2) *
      ∏ i : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi i, (d j - d i)) ^ 2 =
      n ^ (m * (m + 1)) * (∏ i : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi i, (d j - d i)) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (m * (m + 1) / 2) 2, heven]
  have hmid : n ^ (m * m) < (∏ i : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi i, (d j - d i)) ^ 2 := by
    have hlt : n ^ (m * (m + 1)) * n ^ (m * m) <
        n ^ (m * (m + 1)) * (∏ i : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi i, (d j - d i)) ^ 2 := by
      rw [← hrhs_eq]; exact lt_of_lt_of_le hlhs_gt hsq
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hprod_le : ∏ i : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi i, (d j - d i) ≤ D ^ (m * (2 * m + 1)) := by
    calc ∏ i : Fin (2 * m + 1), ∏ j ∈ Finset.Ioi i, (d j - d i)
        ≤ ∏ i : Fin (2 * m + 1), ∏ _j ∈ Finset.Ioi i, D := by
          apply Finset.prod_le_prod
          intro i _
          apply Finset.prod_le_prod
          intro j _
          have hi0 : d ⟨0, by omega⟩ ≤ d i := hmono.monotone (Fin.zero_le i)
          have hjmax : d j ≤ d ⟨2 * m, by omega⟩ :=
            hmono.monotone (show j ≤ ⟨2 * m, by omega⟩ by exact Nat.le_of_lt_succ j.isLt)
          omega
      _ = ∏ i : Fin (2 * m + 1), D ^ (Finset.Ioi i).card := by
          simp only [Finset.prod_const]
      _ = D ^ (∑ i : Fin (2 * m + 1), (Finset.Ioi i).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = D ^ (m * (2 * m + 1)) := by rw [c4_card_ioi_sum m]
  have hD_pow : (n ^ m) ^ m < (D ^ (4 * m + 2)) ^ m := by
    have h1 : n ^ (m * m) < (D ^ (m * (2 * m + 1))) ^ 2 :=
      lt_of_lt_of_le hmid (Nat.pow_le_pow_left hprod_le 2)
    have h2 : (n ^ m) ^ m = n ^ (m * m) := by rw [← pow_mul]
    have h3 : (D ^ (4 * m + 2)) ^ m = (D ^ (m * (2 * m + 1))) ^ 2 := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    omega
  have hD_nat : n ^ m < D ^ (4 * m + 2) := by
    by_contra hle
    have hle' : D ^ (4 * m + 2) ≤ n ^ m := Nat.le_of_not_lt hle
    have := Nat.pow_le_pow_left hle' m
    omega
  have hd_le : d ⟨0, by omega⟩ ≤ d ⟨2 * m, by omega⟩ :=
    hmono.monotone (show (⟨0, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * m, by omega⟩ by simp)
  have hD_cast : (D : ℝ) = (d ⟨2 * m, by omega⟩ : ℝ) - (d ⟨0, by omega⟩ : ℝ) := by
    simp only [D, Nat.cast_sub hd_le]
  have hD_real : ((n : ℝ) ^ m) < (D : ℝ) ^ (4 * m + 2) := by exact_mod_cast hD_nat
  have h4m2_pos : (0 : ℝ) < 4 * (m : ℝ) + 2 := by positivity
  have hrpow := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ m) hD_real
    (by positivity : (0 : ℝ) < (4 * (m : ℝ) + 2)⁻¹)
  have hlhs_r : ((n : ℝ) ^ m) ^ ((4 * (m : ℝ) + 2)⁻¹) = (n : ℝ) ^ ((m : ℝ) / (4 * (m : ℝ) + 2)) := by
    rw [← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg n), div_eq_mul_inv]
  have hrhs_r : ((D : ℝ) ^ (4 * m + 2)) ^ ((4 * (m : ℝ) + 2)⁻¹) = (D : ℝ) := by
    rw [← Real.rpow_natCast (D : ℝ) (4 * m + 2), ← Real.rpow_mul (Nat.cast_nonneg D)]
    have hcast : ((4 * m + 2 : ℕ) : ℝ) = 4 * (m : ℝ) + 2 := by push_cast; ring
    rw [hcast, mul_inv_cancel₀ h4m2_pos.ne', Real.rpow_one]
  rw [hlhs_r, hrhs_r, hD_cast] at hrpow
  exact hrpow

lemma c5_finset_card_cilleruelo_jimenez_urroz {n m : ℕ} {ε : ℝ}
    (hn : 0 < n) (hm : 1 ≤ m) :
    ((n.divisors).filter (fun d : ℕ => Real.sqrt (n : ℝ) < (d : ℝ) ∧
      (d : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε))).card ≤
      2 * m * (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4 - ε + 1 / (8 * (m : ℝ) + 4))) + 1) := by
  set S := (n.divisors).filter (fun d : ℕ => Real.sqrt (n : ℝ) < (d : ℝ) ∧
    (d : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΔ : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2 - ε) := Real.rpow_pos_of_pos hn_pos _
  have hδ : (0 : ℝ) < (n : ℝ) ^ ((m : ℝ) / (4 * (m : ℝ) + 2)) := Real.rpow_pos_of_pos hn_pos _
  have hcard := c4_finset_card_of_step_span (S := S) (L := 2 * m)
    (a := Real.sqrt (n : ℝ)) (Δ := (n : ℝ) ^ ((1 : ℝ) / 2 - ε))
    (δ := (n : ℝ) ^ ((m : ℝ) / (4 * (m : ℝ) + 2)))
    (by omega) hΔ hδ
    (by
      intro x hx
      simp only [S, Finset.mem_filter] at hx
      exact hx.2)
    (by
      intro f hf i hi
      let g : Fin (2 * m + 1) → ℕ := fun j => f ⟨i + j.val, by omega⟩
      have hg_dvd : ∀ j, g j ∣ n := by
        intro j
        have hmem := hf ⟨i + j.val, by omega⟩
        simp only [S, Finset.mem_filter, Nat.mem_divisors] at hmem
        exact hmem.1.1
      have hg_mono : StrictMono g := by
        intro j₁ j₂ hj
        exact f.strictMono (show (⟨i + j₁.val, by omega⟩ : Fin S.card) < ⟨i + j₂.val, by omega⟩ by
          exact Fin.mk_lt_mk.mpr (by omega))
      have hg_lo : ∀ j, Real.sqrt (n : ℝ) < (g j : ℝ) := by
        intro j
        have hmem := hf ⟨i + j.val, by omega⟩
        simp only [S, Finset.mem_filter] at hmem
        exact hmem.2.1
      have hspan := c5_k_divisors_span_lower_bound hn hm hg_dvd hg_mono hg_lo
      simpa only [g, Nat.add_zero] using hspan)
  have hdiv : (n : ℝ) ^ ((1 : ℝ) / 2 - ε) / (n : ℝ) ^ ((m : ℝ) / (4 * (m : ℝ) + 2)) =
      (n : ℝ) ^ ((1 : ℝ) / 4 - ε + 1 / (8 * (m : ℝ) + 4)) := by
    rw [← Real.rpow_sub hn_pos]
    congr 1
    have h4m2 : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
    have h8m4 : (8 * (m : ℝ) + 4) ≠ 0 := by positivity
    field_simp
    ring
  rw [hdiv] at hcard
  exact hcard

lemma c5_finset_card_bombieri_pila_any_eta {ε η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      ((n.divisors).filter (fun d : ℕ => Real.sqrt (n : ℝ) < (d : ℝ) ∧
        (d : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε))).card ≤
        C * (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4 - ε + η)) + 1) := by
  obtain ⟨m, hm_lt⟩ := exists_nat_gt (1 / (8 * η))
  let m' : ℕ := max m 1
  refine ⟨2 * m', fun n hn => ?_⟩
  have hm'1 : 1 ≤ m' := le_max_right m 1
  have hbase := c5_finset_card_cilleruelo_jimenez_urroz (n := n) (m := m') (ε := ε) hn hm'1
  have hm_le : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast le_max_left m 1
  have h8m4_pos : (0 : ℝ) < 8 * (m' : ℝ) + 4 := by positivity
  have hfrac : 1 / (8 * (m' : ℝ) + 4) ≤ η := by
    rw [div_le_iff₀ h8m4_pos]
    have h1 : 1 < 8 * η * (m : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * η)).mp hm_lt
      linarith
    nlinarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / 4 - ε + 1 / (8 * (m' : ℝ) + 4)) ≤
      (n : ℝ) ^ ((1 : ℝ) / 4 - ε + η) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hfloor : Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4 - ε + 1 / (8 * (m' : ℝ) + 4))) ≤
      Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4 - ε + η)) :=
    Nat.floor_mono hrpow
  calc ((n.divisors).filter (fun d : ℕ => Real.sqrt (n : ℝ) < (d : ℝ) ∧
        (d : ℝ) < Real.sqrt (n : ℝ) + (n : ℝ) ^ ((1 : ℝ) / 2 - ε))).card
      ≤ 2 * m' * (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4 - ε + 1 / (8 * (m' : ℝ) + 4))) + 1) := hbase
    _ ≤ 2 * m' * (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4 - ε + η)) + 1) := by
        exact Nat.mul_le_mul_left (2 * m') (Nat.add_le_add_right hfloor 1)

lemma c5_even_divisors_gcd_prod_dvd {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (f : Fin (2 * m) ↪o ℕ) (hdvd : ∀ i, f i ∣ n) :
    (∏ i : Fin (2 * m), f i) ^ (2 * (m - 1)) ∣
      n ^ (m * (m - 1)) * (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, Nat.gcd (f i) (f j)) ^ 2 := by
  have hf_pos : ∀ i, 0 < f i := fun i => Nat.pos_of_dvd_of_pos (hdvd i) hn
  have hf_ne : ∀ i, f i ≠ 0 := fun i => (hf_pos i).ne'
  have hgcd_pos : ∀ i j, 0 < Nat.gcd (f i) (f j) := fun i j => Nat.gcd_pos_of_pos_left _ (hf_pos i)
  have hprod_f_ne : (∏ i : Fin (2 * m), f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hf_ne i)
  have hprod_g_ne : (∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, Nat.gcd (f i) (f j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ =>
      Finset.prod_ne_zero_iff.mpr (fun j _ => (hgcd_pos i j).ne'))
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hprod_f_ne)
    (mul_ne_zero (pow_ne_zero _ hn.ne') (pow_ne_zero _ hprod_g_ne))]
  intro p
  rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero _ hn.ne') (pow_ne_zero _ hprod_g_ne),
      Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Nat.factorization_prod (fun i _ => hf_ne i),
      Nat.factorization_prod (fun i _ =>
        Finset.prod_ne_zero_iff.mpr (fun j _ => (hgcd_pos i j).ne'))]
  simp only [Finset.sum_apply']
  have hinner : ∀ i : Fin (2 * m),
      (∏ j ∈ Finset.Ioi i, Nat.gcd (f i) (f j)).factorization p =
      ∑ j ∈ Finset.Ioi i, min ((f i).factorization p) ((f j).factorization p) := by
    intro i
    rw [Nat.factorization_prod (fun j _ => (hgcd_pos i j).ne')]
    simp only [Finset.sum_apply']
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Nat.factorization_gcd (hf_ne i) (hf_ne j), Finsupp.inf_apply]
  simp_rw [hinner]
  set E : ℕ := n.factorization p
  set e : Fin (2 * m) → ℕ := fun i => (f i).factorization p
  have he_le : ∀ i, e i ≤ E := fun i =>
    (Nat.factorization_le_iff_dvd (hf_ne i) hn.ne').mpr (hdvd i) p
  have hlayer : ∀ a : ℕ, a ≤ E → a = ∑ x ∈ Finset.range E, if x < a then 1 else 0 := by
    intro a ha
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.range E).filter (fun x => x < a) = Finset.range a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.card_range]
  have hsum_e : ∑ i : Fin (2 * m), e i =
      ∑ x ∈ Finset.range E, (Finset.univ.filter (fun i : Fin (2 * m) => x < e i)).card := by
    trans ∑ i : Fin (2 * m), ∑ x ∈ Finset.range E, if x < e i then 1 else 0
    · exact Finset.sum_congr rfl (fun i _ => hlayer (e i) (he_le i))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_boole, Nat.cast_id]
  have hsum_min : 2 * ∑ i : Fin (2 * m), ∑ j ∈ Finset.Ioi i, min (e i) (e j) =
      ∑ x ∈ Finset.range E,
        let c := (Finset.univ.filter (fun i : Fin (2 * m) => x < e i)).card
        c * (c - 1) := by
    have hpair : ∀ i j : Fin (2 * m),
        min (e i) (e j) = ∑ x ∈ Finset.range E, if x < e i ∧ x < e j then 1 else 0 := by
      intro i j
      have hmin_le : min (e i) (e j) ≤ E := le_trans (min_le_left _ _) (he_le i)
      rw [hlayer (min (e i) (e j)) hmin_le]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [lt_min_iff]
    have hdouble : 2 * ∑ i : Fin (2 * m), ∑ j ∈ Finset.Ioi i, min (e i) (e j) =
        ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, min (e i) (e j) := by
      have hsplit : ∀ i : Fin (2 * m),
          ∑ j ∈ Finset.univ.erase i, min (e i) (e j) =
          ∑ j ∈ Finset.Ioi i, min (e i) (e j) + ∑ j ∈ Finset.Iio i, min (e i) (e j) := by
        intro i
        rw [← Finset.sum_union]
        · congr 1
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_Ioi, Finset.mem_Iio]
          exact ne_iff_lt_or_gt.trans Or.comm
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2
          exact lt_asymm hj1 hj2
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsymm : ∑ i : Fin (2 * m), ∑ j ∈ Finset.Iio i, min (e i) (e j) =
          ∑ i : Fin (2 * m), ∑ j ∈ Finset.Ioi i, min (e i) (e j) := by
        calc ∑ i : Fin (2 * m), ∑ j ∈ Finset.Iio i, min (e i) (e j)
            = ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), if j < i then min (e i) (e j) else 0 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [← Finset.sum_filter]
              congr 1; ext j; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and]
          _ = ∑ j : Fin (2 * m), ∑ i : Fin (2 * m), if j < i then min (e j) (e i) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
              split_ifs <;> simp only [min_comm]
          _ = ∑ j : Fin (2 * m), ∑ i ∈ Finset.Ioi j, min (e j) (e i) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [← Finset.sum_filter]
              congr 1; ext i; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsymm, two_mul]
    rw [hdouble]
    simp_rw [hpair]
    calc ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ Finset.range E, (if x < e i ∧ x < e j then 1 else 0)
        = ∑ i : Fin (2 * m), ∑ x ∈ Finset.range E,
          ∑ j ∈ Finset.univ.erase i, (if x < e i ∧ x < e j then 1 else 0) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ x ∈ Finset.range E, ∑ i : Fin (2 * m),
          ∑ j ∈ Finset.univ.erase i, (if x < e i ∧ x < e j then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ Finset.range E,
            let c := (Finset.univ.filter (fun i : Fin (2 * m) => x < e i)).card
            c * (c - 1) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          set A := Finset.univ.filter (fun i : Fin (2 * m) => x < e i)
          have h1 : ∀ i : Fin (2 * m),
              ∑ j ∈ Finset.univ.erase i, (if x < e i ∧ x < e j then 1 else 0) =
              if i ∈ A then A.card - 1 else 0 := by
            intro i
            by_cases hi : i ∈ A
            · have hxi : x < e i := (Finset.mem_filter.mp hi).2
              simp only [hi, ↓reduceIte, hxi, true_and]
              rw [Finset.sum_boole, Nat.cast_id]
              have hfilt : (Finset.univ.erase i).filter (fun j => x < e j) = A.erase i := by
                ext j
                simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
                tauto
              rw [hfilt, Finset.card_erase_of_mem hi]
            · have hxi : ¬ (x < e i) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp only [hi, ↓reduceIte, hxi, false_and, Finset.sum_const_zero]
          simp_rw [h1]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  rw [hsum_e, hsum_min, Finset.mul_sum]
  have hE_sum : m * (m - 1) * E = ∑ _x ∈ Finset.range E, m * (m - 1) := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  rw [hE_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x _ => ?_)
  set c := (Finset.univ.filter (fun i : Fin (2 * m) => x < e i)).card
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · simp only [hc0, mul_zero, zero_mul, Nat.zero_le]
  · zify [hm, hcpos]
    rcases le_or_gt (c : ℤ) (m : ℤ) with hcm | hmc
    · have hprod : 0 ≤ ((m : ℤ) - (c : ℤ)) * ((m : ℤ) - (c : ℤ) - 1) := by
        by_cases hEq : (c : ℤ) = (m : ℤ)
        · rw [hEq]; norm_num
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
    · have hprod : 0 ≤ ((c : ℤ) - (m : ℤ)) * ((c : ℤ) - (m : ℤ) + 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
