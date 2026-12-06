import Mathlib

/-!
# Erdős Problem #324 Variant — Distinct Sums of Two Fifth Powers (`a^5 + b^5 = c^5 + d^5`): Cyclotomic `Φ_5` Rigidity, `p`-adic Fiber Bounds & `ℤ[φ]` Norm-Coupling Engine (Standalone Verified Library)

Standalone Mathlib-only formalization of **93 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche for **Erdős Problem #324 (Quintic Variant / Lander–Parkin–Selfridge `(5,2,2)`)**:

> Does $f(x) = x^5$ have the property that all sums $a^5 + b^5$ with $0 \le a < b$ are distinct?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Cyclotomic `Φ_5` Prime-Factor & `p`-adic Rigidity (`c8_cyclotomic_five_prime_factor`,
   `c8_fiber_two_five_adic_rigidity`, `c4_int_sum_pow_five_padic_rigidity`, `c4_pow_five_mod_thirty`,
   `c8_fiber_lower_bound_u`):**
   Proves prime divisors of `(a^5 + b^5)/(a + b)` are `5` or `≡ 1 (mod 10)`, establishes exact
   `2`-adic, `5`-adic, and general `p`-adic valuation rigidity across fibers `(u₁, u₂)`, and forces
   explicit lower bounds (`≥ 31, 41`) on primitive mod-10 fiber parameters.
2. **`ℤ[φ]` Golden-Ratio Quadratic Ring & Triple-Axis Norm Coupling (`c5_zphi_norm_and_symmetric_identities`,
   `c5_triple_axis_zphi_norm_coupling`, `c5_zphi_global_quartic_gap_and_divisibility`,
   `c5_zphi_quadratic_sandwich`, `c5_zphi_linear_sum_and_fiber_ratio_bound`):**
   Constructs `ℤ[φ]` unit-cone arithmetic (`N(x + yφ) = x^2 + xy - y^2`) and proves coupled
   triple-axis norm divisibility, quartic gap bounds, and quadratic sandwich inequalities on any
   nontrivial solution `a^5 + b^5 = c^5 + d^5`.
3. **Small-Range & Fiber Exclusions (`c7_sum_pow_five_lt_16`, `c8_toy_fiber_no_sol_3_2_and_5_3`,
   `c8_distinct_sums_of_no_fiber_solution`).**
-/

set_option linter.unusedVariables false

lemma c1_add_pow_five_factor (a b : ℤ) :
    a ^ 5 + b ^ 5 = (a + b) * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) := by
  ring

lemma c1_sub_pow_five_factor (a b : ℤ) :
    a ^ 5 - b ^ 5 = (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) := by
  ring

lemma c1_diff_pow_five_factor_eq (a b c d : ℤ) (h : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    (b - d) * (b ^ 4 + b ^ 3 * d + b ^ 2 * d ^ 2 + b * d ^ 3 + d ^ 4) =
      (c - a) * (c ^ 4 + c ^ 3 * a + c ^ 2 * a ^ 2 + c * a ^ 3 + a ^ 4) := by
  have h1 : b ^ 5 - d ^ 5 = c ^ 5 - a ^ 5 := by linarith
  calc
    (b - d) * (b ^ 4 + b ^ 3 * d + b ^ 2 * d ^ 2 + b * d ^ 3 + d ^ 4) = b ^ 5 - d ^ 5 := by ring
    _ = c ^ 5 - a ^ 5 := h1
    _ = (c - a) * (c ^ 4 + c ^ 3 * a + c ^ 2 * a ^ 2 + c * a ^ 3 + a ^ 4) := by ring

lemma c1_pow_five_strictMono {x y : ℕ} (h : x < y) : x ^ 5 < y ^ 5 :=
  Nat.pow_lt_pow_left h (by decide)

lemma c1_pow_five_inj {x y : ℕ} (h : x ^ 5 = y ^ 5) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (ne_of_lt (Nat.pow_lt_pow_left hlt (by decide)))
  · exact heq
  · exact absurd h (ne_of_gt (Nat.pow_lt_pow_left hgt (by decide)))

lemma c1_interleave_of_lt {a b c d : ℕ} (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : c < a ∧ a < b ∧ b < d := by
  refine ⟨?_, hab, hbd⟩
  by_contra hca
  have hac : a ≤ c := Nat.le_of_not_lt hca
  have h1 : a ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hac 5
  have h2 : b ^ 5 < d ^ 5 := Nat.pow_lt_pow_left hbd (by decide)
  omega

lemma c1_eq_or_interleave {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    (a = c ∧ b = d) ∨ (c < a ∧ a < b ∧ b < d) ∨ (a < c ∧ c < d ∧ d < b) := by
  rcases lt_trichotomy b d with hlt | hbd | hgt
  · right; left
    exact c1_interleave_of_lt hab hlt heq
  · left
    subst hbd
    have hac : a ^ 5 = c ^ 5 := by omega
    exact ⟨c1_pow_five_inj hac, rfl⟩
  · right; right
    exact c1_interleave_of_lt hcd hgt heq.symm

lemma c1_pow_five_mod_30 (x : ℕ) : x ^ 5 % 30 = x % 30 := by
  have hsmall : ∀ r < 30, r ^ 5 % 30 = r := by decide
  rw [Nat.pow_mod]
  exact hsmall (x % 30) (Nat.mod_lt x (by decide))

lemma c1_sum_mod_30_eq {a b c d : ℕ} (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    (a + b) % 30 = (c + d) % 30 := by
  have h1 : (a + b) % 30 = (a ^ 5 + b ^ 5) % 30 := by
    rw [Nat.add_mod, ← c1_pow_five_mod_30 a, ← c1_pow_five_mod_30 b, ← Nat.add_mod]
  have h2 : (c + d) % 30 = (c ^ 5 + d ^ 5) % 30 := by
    rw [Nat.add_mod, ← c1_pow_five_mod_30 c, ← c1_pow_five_mod_30 d, ← Nat.add_mod]
  rw [h1, h2, heq]

lemma c1_pow_five_mod_11 (x : ℕ) :
    x ^ 5 % 11 = 0 ∨ x ^ 5 % 11 = 1 ∨ x ^ 5 % 11 = 10 := by
  have hsmall : ∀ r < 11, r ^ 5 % 11 = 0 ∨ r ^ 5 % 11 = 1 ∨ r ^ 5 % 11 = 10 := by decide
  rw [Nat.pow_mod]
  exact hsmall (x % 11) (Nat.mod_lt x (by decide))

lemma c1_pow_five_mod_25 (x : ℕ) : x ^ 5 % 25 = (x % 5) ^ 5 % 25 := by
  have hx : x = 5 * (x / 5) + x % 5 := (Nat.div_add_mod x 5).symm
  have hexp : (5 * (x / 5) + x % 5) ^ 5 =
      (x % 5) ^ 5 + 25 * ((x / 5) * (125 * (x / 5) ^ 4 + 125 * (x / 5) ^ 3 * (x % 5) +
        50 * (x / 5) ^ 2 * (x % 5) ^ 2 + 10 * (x / 5) * (x % 5) ^ 3 + (x % 5) ^ 4)) := by
    ring
  conv_lhs => rw [hx, hexp]
  rw [Nat.add_mul_mod_self_left]

lemma c1_upper_bound_d_pow_five {a b c d : ℕ} (hab : a < b)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : d ^ 5 < 2 * b ^ 5 := by
  have h1 : a ^ 5 < b ^ 5 := Nat.pow_lt_pow_left hab (by decide)
  omega

lemma c1_lower_bound_b {a b c d : ℕ} (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : 7 ≤ b := by
  have h1 : d ^ 5 < 2 * b ^ 5 := c1_upper_bound_d_pow_five hab heq
  have h2 : (b + 1) ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left hbd 5
  have hsmall : ∀ n < 7, 2 * n ^ 5 ≤ (n + 1) ^ 5 := by decide
  by_contra hlt
  have h3 := hsmall b (by omega)
  omega

lemma c2_sum_gt_of_interleave {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : c + d < a + b := by
  by_contra hle
  have hdiff : (a : ℤ) - c ≤ (d : ℤ) - b := by omega
  have ha_pos : (0 : ℤ) < (a : ℤ) - c := by omega
  have h1 : ((a : ℤ) - c) * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) =
      ((d : ℤ) - b) * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) := by
    have hz : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 + (d : ℤ) ^ 5 := by exact_mod_cast heq
    linarith [c1_sub_pow_five_factor (a : ℤ) (c : ℤ), c1_sub_pow_five_factor (d : ℤ) (b : ℤ)]
  have hQ_lt : (a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4 <
      (d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4 := by
    have had : (a : ℤ) < d := by omega
    have hcb : (c : ℤ) ≤ b := by omega
    have h0a : (0 : ℤ) ≤ a := Nat.cast_nonneg a
    have h0c : (0 : ℤ) ≤ c := Nat.cast_nonneg c
    have t4 : (a : ℤ) ^ 4 < (d : ℤ) ^ 4 := by gcongr
    have t3 : (a : ℤ) ^ 3 * c ≤ (d : ℤ) ^ 3 * b := by gcongr
    have t2 : (a : ℤ) ^ 2 * c ^ 2 ≤ (d : ℤ) ^ 2 * b ^ 2 := by gcongr
    have t1 : (a : ℤ) * c ^ 3 ≤ (d : ℤ) * b ^ 3 := by gcongr
    have t0 : (c : ℤ) ^ 4 ≤ (b : ℤ) ^ 4 := by gcongr
    linarith
  have hQ_pos : (0 : ℤ) < (d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4 := by
    have h0b : (0 : ℤ) ≤ b := Nat.cast_nonneg b
    have h0d : (0 : ℤ) < d := by omega
    positivity
  nlinarith

lemma c2_sum_gap_30 {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : c + d + 30 ≤ a + b := by
  have hgt : c + d < a + b := c2_sum_gt_of_interleave hca hab hbd heq
  have hmod : (a + b) % 30 = (c + d) % 30 := c1_sum_mod_30_eq heq
  omega

lemma c2_lower_bounds_31_32_33 {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : c + 31 ≤ a ∧ 31 ≤ a ∧ 32 ≤ b ∧ 33 ≤ d := by
  have hgap : c + d + 30 ≤ a + b := c2_sum_gap_30 hca hab hbd heq
  omega

lemma c2_ratio_bound_100_115 {a b c d : ℕ} (hab : a < b)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : 100 * d < 115 * b := by
  have h1 : d ^ 5 < 2 * b ^ 5 := c1_upper_bound_d_pow_five hab heq
  by_contra hle
  have hge : 115 * b ≤ 100 * d := Nat.le_of_not_lt hle
  have hpow : (115 * b) ^ 5 ≤ (100 * d) ^ 5 := Nat.pow_le_pow_left hge 5
  have hmul1 : (115 * b) ^ 5 = 115 ^ 5 * b ^ 5 := Nat.mul_pow 115 b 5
  have hmul2 : (100 * d) ^ 5 = 100 ^ 5 * d ^ 5 := Nat.mul_pow 100 d 5
  rw [hmul1, hmul2] at hpow
  have hconst : 2 * 100 ^ 5 < 115 ^ 5 := by decide
  have hb_pos : 0 < b ^ 5 := by
    have hb : 0 < b := by omega
    exact Nat.pow_pos hb
  nlinarith

lemma c2_dvd_25_iff_dvd_5 (a b : ℕ) : 25 ∣ a ^ 5 + b ^ 5 ↔ 5 ∣ a + b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have h1 : (a ^ 5 + b ^ 5) % 25 = ((a % 5) ^ 5 % 25 + (b % 5) ^ 5 % 25) % 25 := by
    rw [Nat.add_mod, c1_pow_five_mod_25 a, c1_pow_five_mod_25 b]
  have h2 : (a + b) % 5 = (a % 5 + b % 5) % 5 := Nat.add_mod a b 5
  rw [h1, h2]
  have hsmall : ∀ r < 5, ∀ s < 5, (r ^ 5 % 25 + s ^ 5 % 25) % 25 = 0 ↔ (r + s) % 5 = 0 := by
    decide
  exact hsmall (a % 5) (Nat.mod_lt a (by decide)) (b % 5) (Nat.mod_lt b (by decide))

lemma c2_pow_five_mod_31 (x : ℕ) :
    x ^ 5 % 31 = 0 ∨ x ^ 5 % 31 = 1 ∨ x ^ 5 % 31 = 5 ∨ x ^ 5 % 31 = 6 ∨
      x ^ 5 % 31 = 25 ∨ x ^ 5 % 31 = 26 ∨ x ^ 5 % 31 = 30 := by
  have hsmall : ∀ r < 31,
      r ^ 5 % 31 = 0 ∨ r ^ 5 % 31 = 1 ∨ r ^ 5 % 31 = 5 ∨ r ^ 5 % 31 = 6 ∨
        r ^ 5 % 31 = 25 ∨ r ^ 5 % 31 = 26 ∨ r ^ 5 % 31 = 30 := by
    decide
  rw [Nat.pow_mod]
  exact hsmall (x % 31) (Nat.mod_lt x (by decide))

lemma c2_cyclotomic_five_pos {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 := by
  have hclean : 2 * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) =
      (a ^ 2 - a * b) ^ 2 + (b ^ 2 - a * b) ^ 2 + a ^ 4 + b ^ 4 := by
    ring
  rcases h with ha | hb
  · have hpos : 0 < a ^ 4 := by positivity
    nlinarith [sq_nonneg (a ^ 2 - a * b), sq_nonneg (b ^ 2 - a * b), sq_nonneg (b ^ 2)]
  · have hpos : 0 < b ^ 4 := by positivity
    nlinarith [sq_nonneg (a ^ 2 - a * b), sq_nonneg (b ^ 2 - a * b), sq_nonneg (a ^ 2)]

lemma c2_primitive_reduction {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    ∃ a' b' c' d' : ℕ,
      c' < a' ∧ a' < b' ∧ b' < d' ∧
      a' ^ 5 + b' ^ 5 = c' ^ 5 + d' ^ 5 ∧
      Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = 1 := by
  let g := Nat.gcd (Nat.gcd a b) (Nat.gcd c d)
  have hd_pos : 0 < d := by omega
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have hcd0 : Nat.gcd c d = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
    have hd0 : d = 0 := (Nat.gcd_eq_zero_iff.mp hcd0).2
    omega
  have hga : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgc : g ∣ c := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgd : g ∣ d := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  refine ⟨a / g, b / g, c / g, d / g, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_lt_div_of_lt_of_dvd hga hca
  · exact Nat.div_lt_div_of_lt_of_dvd hgb hab
  · exact Nat.div_lt_div_of_lt_of_dvd hgd hbd
  · have hg5_pos : 0 < g ^ 5 := Nat.pow_pos hg_pos
    apply Nat.eq_of_mul_eq_mul_left hg5_pos
    have h1 : g ^ 5 * ((a / g) ^ 5 + (b / g) ^ 5) = a ^ 5 + b ^ 5 := by
      rw [mul_add, ← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
    have h2 : g ^ 5 * ((c / g) ^ 5 + (d / g) ^ 5) = c ^ 5 + d ^ 5 := by
      rw [mul_add, ← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_div_cancel' hgc, Nat.mul_div_cancel' hgd]
    rw [h1, h2, heq]
  · apply Nat.eq_one_of_dvd_one
    have hmul : g * Nat.gcd (Nat.gcd (a / g) (b / g)) (Nat.gcd (c / g) (d / g)) ∣ g := by
      apply Nat.dvd_gcd
      · apply Nat.dvd_gcd
        · have h1 : Nat.gcd (Nat.gcd (a / g) (b / g)) (Nat.gcd (c / g) (d / g)) ∣ a / g :=
            dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
          simpa [Nat.mul_div_cancel' hga] using Nat.mul_dvd_mul_left g h1
        · have h2 : Nat.gcd (Nat.gcd (a / g) (b / g)) (Nat.gcd (c / g) (d / g)) ∣ b / g :=
            dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          simpa [Nat.mul_div_cancel' hgb] using Nat.mul_dvd_mul_left g h2
      · apply Nat.dvd_gcd
        · have h3 : Nat.gcd (Nat.gcd (a / g) (b / g)) (Nat.gcd (c / g) (d / g)) ∣ c / g :=
            dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
          simpa [Nat.mul_div_cancel' hgc] using Nat.mul_dvd_mul_left g h3
        · have h4 : Nat.gcd (Nat.gcd (a / g) (b / g)) (Nat.gcd (c / g) (d / g)) ∣ d / g :=
            dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
          simpa [Nat.mul_div_cancel' hgd] using Nat.mul_dvd_mul_left g h4
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa using hmul)

lemma c3_prod_lt_of_interleave {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : c * d < a * b := by
  have hsum : c + d < a + b := c2_sum_gt_of_interleave hca hab hbd heq
  have hsum_z : (c : ℤ) + d < a + b := by exact_mod_cast hsum
  have hdiff_z : (b : ℤ) - a < d - c := by omega
  have hba_pos : (0 : ℤ) < (b : ℤ) - a := by omega
  have hcd_pos : (0 : ℤ) < (c : ℤ) + d := by omega
  have hsq1 : ((c : ℤ) + d) ^ 2 < ((a : ℤ) + b) ^ 2 := by nlinarith
  have hsq2 : ((b : ℤ) - a) ^ 2 < ((d : ℤ) - c) ^ 2 := by nlinarith
  have h4 : 4 * ((c : ℤ) * d) < 4 * ((a : ℤ) * b) := by linarith
  exact_mod_cast (by linarith : (c : ℤ) * d < (a : ℤ) * b)

lemma c3_a_pow_five_gt_five_b_pow_four {a b c d : ℕ} (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : 5 * b ^ 4 < a ^ 5 := by
  have h1 : (b + 1) ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left hbd 5
  have h2 : (b + 1) ^ 5 = b ^ 5 + 5 * b ^ 4 + 10 * b ^ 3 + 10 * b ^ 2 + 5 * b + 1 := by ring
  omega

lemma c3_waring_pow_five_identity (a b : ℤ) :
    a ^ 5 + b ^ 5 = (a + b) * ((a + b) ^ 4 - 5 * a * b * (a + b) ^ 2 + 5 * (a * b) ^ 2) := by
  ring

lemma c3_waring_pow_five_sub_identity (a b : ℤ) :
    (a + b) ^ 5 - (a ^ 5 + b ^ 5) = 5 * a * b * (a + b) * ((a + b) ^ 2 - a * b) := by
  ring

lemma c3_dvd_sum_pow_five (a b : ℕ) : a + b ∣ a ^ 5 + b ^ 5 := by
  have hz : ((a : ℤ) + b) ∣ (a : ℤ) ^ 5 + (b : ℤ) ^ 5 := by
    refine ⟨(a : ℤ) ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4, ?_⟩
    exact c1_add_pow_five_factor (a : ℤ) (b : ℤ)
  exact_mod_cast hz

lemma c4_sum_pow_two_gt_of_interleave {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : c ^ 2 + d ^ 2 < a ^ 2 + b ^ 2 := by
  have hca_z : (c : ℤ) < a := by exact_mod_cast hca
  have hab_z : (a : ℤ) < b := by exact_mod_cast hab
  have hbd_z : (b : ℤ) < d := by exact_mod_cast hbd
  have h0c : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have h0a : (0 : ℤ) < a := by omega
  have h0b : (0 : ℤ) < b := by omega
  have h0d : (0 : ℤ) < d := by omega
  have h_ac_poly : 2 * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) <
      5 * (a : ℤ) ^ 3 * (a + c) := by
    have hid : 5 * (a : ℤ) ^ 3 * (a + c) -
        2 * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) =
        ((a : ℤ) - c) * (3 * a ^ 3 + 6 * a ^ 2 * c + 4 * a * c ^ 2 + 2 * c ^ 3) := by ring
    have hpos1 : (0 : ℤ) < (a : ℤ) - c := by omega
    have hpos2 : (0 : ℤ) < 3 * (a : ℤ) ^ 3 + 6 * a ^ 2 * c + 4 * a * c ^ 2 + 2 * c ^ 3 := by
      positivity
    nlinarith
  have h_db_poly : 5 * (b : ℤ) ^ 3 * (d + b) <
      2 * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) := by
    have hid : 2 * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) -
        5 * (b : ℤ) ^ 3 * (d + b) =
        ((d : ℤ) - b) * (2 * d ^ 3 + 4 * d ^ 2 * b + 6 * d * b ^ 2 + 3 * b ^ 3) := by ring
    have hpos1 : (0 : ℤ) < (d : ℤ) - b := by omega
    have hpos2 : (0 : ℤ) < 2 * (d : ℤ) ^ 3 + 4 * d ^ 2 * b + 6 * d * b ^ 2 + 3 * b ^ 3 := by
      positivity
    nlinarith
  have hab3 : (a : ℤ) ^ 3 < b ^ 3 := by gcongr
  have h_mid : ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) * (d + b) <
      ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) * (a + c) := by
    have h1 : 2 * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) * (d + b) <
        5 * (a : ℤ) ^ 3 * (a + c) * (d + b) := by
      nlinarith [add_pos h0d h0b]
    have h2 : 5 * (a : ℤ) ^ 3 * (a + c) * (d + b) <
        5 * (b : ℤ) ^ 3 * (a + c) * (d + b) := by
      have hpos : (0 : ℤ) < 5 * ((a : ℤ) + c) * (d + b) := by positivity
      nlinarith
    have h3 : 5 * (b : ℤ) ^ 3 * (d + b) * (a + c) <
        2 * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) * (a + c) := by
      have hpos : (0 : ℤ) < (a : ℤ) + c := by omega
      nlinarith
    linarith
  have h5 : (a : ℤ) ^ 5 - c ^ 5 = (d : ℤ) ^ 5 - b ^ 5 := by
    have hz : (a : ℤ) ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 := by exact_mod_cast heq
    linarith
  have hfac1 : ((a : ℤ) ^ 5 - c ^ 5) * ((d : ℤ) ^ 2 - b ^ 2) =
      ((a : ℤ) - c) * ((d : ℤ) - b) *
        (((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) * (d + b)) := by ring
  have hfac2 : ((d : ℤ) ^ 5 - b ^ 5) * ((a : ℤ) ^ 2 - c ^ 2) =
      ((a : ℤ) - c) * ((d : ℤ) - b) *
        (((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) * (a + c)) := by ring
  have hpos_diff : (0 : ℤ) < ((a : ℤ) - c) * ((d : ℤ) - b) := by
    have h1 : (0 : ℤ) < (a : ℤ) - c := by omega
    have h2 : (0 : ℤ) < (d : ℤ) - b := by omega
    positivity
  have hmul : ((a : ℤ) ^ 5 - c ^ 5) * ((d : ℤ) ^ 2 - b ^ 2) <
      ((d : ℤ) ^ 5 - b ^ 5) * ((a : ℤ) ^ 2 - c ^ 2) := by
    rw [hfac1, hfac2]
    exact mul_lt_mul_of_pos_left h_mid hpos_diff
  have h5_pos : (0 : ℤ) < (d : ℤ) ^ 5 - b ^ 5 := by
    have : (b : ℤ) ^ 5 < d ^ 5 := by gcongr
    linarith
  rw [h5] at hmul
  have hlt_z : (d : ℤ) ^ 2 - b ^ 2 < (a : ℤ) ^ 2 - c ^ 2 := by nlinarith
  exact_mod_cast (by linarith : (c : ℤ) ^ 2 + d ^ 2 < a ^ 2 + b ^ 2)

lemma c4_sum_pow_three_gt_of_interleave {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : c ^ 3 + d ^ 3 < a ^ 3 + b ^ 3 := by
  have hca_z : (c : ℤ) < a := by exact_mod_cast hca
  have hab_z : (a : ℤ) < b := by exact_mod_cast hab
  have hbd_z : (b : ℤ) < d := by exact_mod_cast hbd
  have h0c : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have h0a : (0 : ℤ) < a := by omega
  have h0b : (0 : ℤ) < b := by omega
  have h0d : (0 : ℤ) < d := by omega
  have h_ac_poly : 3 * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) <
      5 * (a : ℤ) ^ 2 * (a ^ 2 + a * c + c ^ 2) := by
    have hid : 5 * (a : ℤ) ^ 2 * (a ^ 2 + a * c + c ^ 2) -
        3 * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) =
        ((a : ℤ) - c) * (2 * a ^ 3 + 4 * a ^ 2 * c + 6 * a * c ^ 2 + 3 * c ^ 3) := by ring
    have hpos1 : (0 : ℤ) < (a : ℤ) - c := by omega
    have hpos2 : (0 : ℤ) < 2 * (a : ℤ) ^ 3 + 4 * a ^ 2 * c + 6 * a * c ^ 2 + 3 * c ^ 3 := by
      positivity
    nlinarith
  have h_db_poly : 5 * (b : ℤ) ^ 2 * (d ^ 2 + d * b + b ^ 2) <
      3 * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) := by
    have hid : 3 * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) -
        5 * (b : ℤ) ^ 2 * (d ^ 2 + d * b + b ^ 2) =
        ((d : ℤ) - b) * (3 * d ^ 3 + 6 * d ^ 2 * b + 4 * d * b ^ 2 + 2 * b ^ 3) := by ring
    have hpos1 : (0 : ℤ) < (d : ℤ) - b := by omega
    have hpos2 : (0 : ℤ) < 3 * (d : ℤ) ^ 3 + 6 * d ^ 2 * b + 4 * d * b ^ 2 + 2 * b ^ 3 := by
      positivity
    nlinarith
  have hab2 : (a : ℤ) ^ 2 < b ^ 2 := by gcongr
  have h_mid : ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) *
      (d ^ 2 + d * b + b ^ 2) <
      ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) *
      (a ^ 2 + a * c + c ^ 2) := by
    have hpos_db : (0 : ℤ) < (d : ℤ) ^ 2 + d * b + b ^ 2 := by positivity
    have hpos_ac : (0 : ℤ) < (a : ℤ) ^ 2 + a * c + c ^ 2 := by positivity
    have h1 : 3 * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) *
        (d ^ 2 + d * b + b ^ 2) <
        5 * (a : ℤ) ^ 2 * (a ^ 2 + a * c + c ^ 2) * (d ^ 2 + d * b + b ^ 2) := by nlinarith
    have h2 : 5 * (a : ℤ) ^ 2 * (a ^ 2 + a * c + c ^ 2) * (d ^ 2 + d * b + b ^ 2) <
        5 * (b : ℤ) ^ 2 * (a ^ 2 + a * c + c ^ 2) * (d ^ 2 + d * b + b ^ 2) := by
      have hpos : (0 : ℤ) < 5 * ((a : ℤ) ^ 2 + a * c + c ^ 2) * (d ^ 2 + d * b + b ^ 2) := by
        positivity
      nlinarith
    have h3 : 5 * (b : ℤ) ^ 2 * (d ^ 2 + d * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2) <
        3 * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) *
        (a ^ 2 + a * c + c ^ 2) := by nlinarith
    linarith
  have h5 : (a : ℤ) ^ 5 - c ^ 5 = (d : ℤ) ^ 5 - b ^ 5 := by
    have hz : (a : ℤ) ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 := by exact_mod_cast heq
    linarith
  have hfac1 : ((a : ℤ) ^ 5 - c ^ 5) * ((d : ℤ) ^ 3 - b ^ 3) =
      ((a : ℤ) - c) * ((d : ℤ) - b) *
        (((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) *
          (d ^ 2 + d * b + b ^ 2)) := by ring
  have hfac2 : ((d : ℤ) ^ 5 - b ^ 5) * ((a : ℤ) ^ 3 - c ^ 3) =
      ((a : ℤ) - c) * ((d : ℤ) - b) *
        (((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) *
          (a ^ 2 + a * c + c ^ 2)) := by ring
  have hpos_diff : (0 : ℤ) < ((a : ℤ) - c) * ((d : ℤ) - b) := by
    have h1 : (0 : ℤ) < (a : ℤ) - c := by omega
    have h2 : (0 : ℤ) < (d : ℤ) - b := by omega
    positivity
  have hmul : ((a : ℤ) ^ 5 - c ^ 5) * ((d : ℤ) ^ 3 - b ^ 3) <
      ((d : ℤ) ^ 5 - b ^ 5) * ((a : ℤ) ^ 3 - c ^ 3) := by
    rw [hfac1, hfac2]
    exact mul_lt_mul_of_pos_left h_mid hpos_diff
  have h5_pos : (0 : ℤ) < (d : ℤ) ^ 5 - b ^ 5 := by
    have : (b : ℤ) ^ 5 < d ^ 5 := by gcongr
    linarith
  rw [h5] at hmul
  have hlt_z : (d : ℤ) ^ 3 - b ^ 3 < (a : ℤ) ^ 3 - c ^ 3 := by nlinarith
  exact_mod_cast (by linarith : (c : ℤ) ^ 3 + d ^ 3 < a ^ 3 + b ^ 3)

lemma c4_sum_pow_four_gt_of_interleave {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : c ^ 4 + d ^ 4 < a ^ 4 + b ^ 4 := by
  have hca_z : (c : ℤ) < a := by exact_mod_cast hca
  have hab_z : (a : ℤ) < b := by exact_mod_cast hab
  have hbd_z : (b : ℤ) < d := by exact_mod_cast hbd
  have h0c : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have h0a : (0 : ℤ) < a := by omega
  have h0b : (0 : ℤ) < b := by omega
  have h0d : (0 : ℤ) < d := by omega
  have h_ac_poly : 4 * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) <
      5 * (a : ℤ) * (a ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3) := by
    have hid : 5 * (a : ℤ) * (a ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3) -
        4 * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) =
        ((a : ℤ) - c) * (a ^ 3 + 2 * a ^ 2 * c + 3 * a * c ^ 2 + 4 * c ^ 3) := by ring
    have hpos1 : (0 : ℤ) < (a : ℤ) - c := by omega
    have hpos2 : (0 : ℤ) < (a : ℤ) ^ 3 + 2 * a ^ 2 * c + 3 * a * c ^ 2 + 4 * c ^ 3 := by
      positivity
    nlinarith
  have h_db_poly : 5 * (b : ℤ) * (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3) <
      4 * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) := by
    have hid : 4 * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) -
        5 * (b : ℤ) * (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3) =
        ((d : ℤ) - b) * (4 * d ^ 3 + 3 * d ^ 2 * b + 2 * d * b ^ 2 + b ^ 3) := by ring
    have hpos1 : (0 : ℤ) < (d : ℤ) - b := by omega
    have hpos2 : (0 : ℤ) < 4 * (d : ℤ) ^ 3 + 3 * d ^ 2 * b + 2 * d * b ^ 2 + b ^ 3 := by
      positivity
    nlinarith
  have h_mid : ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) *
      (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3) <
      ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) *
      (a ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3) := by
    have hpos_db : (0 : ℤ) < (d : ℤ) ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3 := by positivity
    have hpos_ac : (0 : ℤ) < (a : ℤ) ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3 := by positivity
    have h1 : 4 * ((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) *
        (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3) <
        5 * (a : ℤ) * (a ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3) *
        (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3) := by nlinarith
    have h2 : 5 * (a : ℤ) * (a ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3) *
        (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3) <
        5 * (b : ℤ) * (a ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3) *
        (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3) := by
      have hpos : (0 : ℤ) < 5 * ((a : ℤ) ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3) *
          (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3) := by positivity
      nlinarith
    have h3 : 5 * (b : ℤ) * (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3) *
        (a ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3) <
        4 * ((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) *
        (a ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3) := by nlinarith
    linarith
  have h5 : (a : ℤ) ^ 5 - c ^ 5 = (d : ℤ) ^ 5 - b ^ 5 := by
    have hz : (a : ℤ) ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 := by exact_mod_cast heq
    linarith
  have hfac1 : ((a : ℤ) ^ 5 - c ^ 5) * ((d : ℤ) ^ 4 - b ^ 4) =
      ((a : ℤ) - c) * ((d : ℤ) - b) *
        (((a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) *
          (d ^ 3 + d ^ 2 * b + d * b ^ 2 + b ^ 3)) := by ring
  have hfac2 : ((d : ℤ) ^ 5 - b ^ 5) * ((a : ℤ) ^ 4 - c ^ 4) =
      ((a : ℤ) - c) * ((d : ℤ) - b) *
        (((d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) *
          (a ^ 3 + a ^ 2 * c + a * c ^ 2 + c ^ 3)) := by ring
  have hpos_diff : (0 : ℤ) < ((a : ℤ) - c) * ((d : ℤ) - b) := by
    have h1 : (0 : ℤ) < (a : ℤ) - c := by omega
    have h2 : (0 : ℤ) < (d : ℤ) - b := by omega
    positivity
  have hmul : ((a : ℤ) ^ 5 - c ^ 5) * ((d : ℤ) ^ 4 - b ^ 4) <
      ((d : ℤ) ^ 5 - b ^ 5) * ((a : ℤ) ^ 4 - c ^ 4) := by
    rw [hfac1, hfac2]
    exact mul_lt_mul_of_pos_left h_mid hpos_diff
  have h5_pos : (0 : ℤ) < (d : ℤ) ^ 5 - b ^ 5 := by
    have : (b : ℤ) ^ 5 < d ^ 5 := by gcongr
    linarith
  rw [h5] at hmul
  have hlt_z : (d : ℤ) ^ 4 - b ^ 4 < (a : ℤ) ^ 4 - c ^ 4 := by nlinarith
  exact_mod_cast (by linarith : (c : ℤ) ^ 4 + d ^ 4 < a ^ 4 + b ^ 4)

lemma c4_ratio_bound_1000_1149 {a b c d : ℕ} (hab : a < b)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : 1000 * d < 1149 * b := by
  have h1 : d ^ 5 < 2 * b ^ 5 := c1_upper_bound_d_pow_five hab heq
  by_contra hle
  have hge : 1149 * b ≤ 1000 * d := Nat.le_of_not_lt hle
  have hpow : (1149 * b) ^ 5 ≤ (1000 * d) ^ 5 := Nat.pow_le_pow_left hge 5
  have hmul1 : (1149 * b) ^ 5 = 1149 ^ 5 * b ^ 5 := Nat.mul_pow 1149 b 5
  have hmul2 : (1000 * d) ^ 5 = 1000 ^ 5 * d ^ 5 := Nat.mul_pow 1000 d 5
  rw [hmul1, hmul2] at hpow
  have hconst : 2 * 1000 ^ 5 < 1149 ^ 5 := by decide
  have hb_pos : 0 < b ^ 5 := Nat.pow_pos (by omega)
  nlinarith

lemma c4_odd_pow_five_mod_8 (x : ℕ) (hx : x % 2 = 1) : x ^ 5 % 8 = x % 8 := by
  have hsmall : ∀ r < 8, r % 2 = 1 → r ^ 5 % 8 = r := by decide
  rw [Nat.pow_mod]
  exact hsmall (x % 8) (Nat.mod_lt x (by decide)) (by omega)

lemma c4_even_pow_five_mod_32 (x : ℕ) (hx : x % 2 = 0) : x ^ 5 % 32 = 0 := by
  have h2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx
  rcases h2 with ⟨k, rfl⟩
  have hpow : (2 * k) ^ 5 = 32 * k ^ 5 := by ring
  rw [hpow, Nat.mul_mod_right]

lemma c4_not_all_even_of_primitive {a b c d : ℕ}
    (hgcd : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1) :
    ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d) := by
  rintro ⟨ha, hb, hc, hd⟩
  have h2 : 2 ∣ Nat.gcd (Nat.gcd a b) (Nat.gcd c d) :=
    Nat.dvd_gcd (Nat.dvd_gcd ha hb) (Nat.dvd_gcd hc hd)
  rw [hgcd] at h2
  omega

lemma c4_dvd_partner_sum_pow_five {a b c d : ℕ} (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    a + b ∣ c ^ 5 + d ^ 5 ∧ c + d ∣ a ^ 5 + b ^ 5 := by
  constructor
  · rw [← heq]; exact c3_dvd_sum_pow_five a b
  · rw [heq]; exact c3_dvd_sum_pow_five c d

lemma c4_dvd_partner_diff_pow_five {a b c d : ℕ} (hca : c < a) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    a - c ∣ d ^ 5 - b ^ 5 ∧ d - b ∣ a ^ 5 - c ^ 5 := by
  have heq_sub : a ^ 5 - c ^ 5 = d ^ 5 - b ^ 5 := by
    have h1 : c ^ 5 ≤ a ^ 5 := Nat.pow_le_pow_left (le_of_lt hca) 5
    have h2 : b ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left (le_of_lt hbd) 5
    omega
  have hdvd1 : a - c ∣ a ^ 5 - c ^ 5 := by
    have hz : ((a : ℤ) - c) ∣ (a : ℤ) ^ 5 - (c : ℤ) ^ 5 :=
      ⟨(a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4,
        c1_sub_pow_five_factor (a : ℤ) (c : ℤ)⟩
    have hca_le : c ≤ a := le_of_lt hca
    have hca5_le : c ^ 5 ≤ a ^ 5 := Nat.pow_le_pow_left hca_le 5
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub hca_le, Nat.cast_sub hca5_le]
    simpa using hz
  have hdvd2 : d - b ∣ d ^ 5 - b ^ 5 := by
    have hz : ((d : ℤ) - b) ∣ (d : ℤ) ^ 5 - (b : ℤ) ^ 5 :=
      ⟨(d : ℤ) ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4,
        c1_sub_pow_five_factor (d : ℤ) (b : ℤ)⟩
    have hbd_le : b ≤ d := le_of_lt hbd
    have hbd5_le : b ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left hbd_le 5
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub hbd_le, Nat.cast_sub hbd5_le]
    simpa using hz
  exact ⟨heq_sub ▸ hdvd1, heq_sub.symm ▸ hdvd2⟩

lemma c4_c_pos_of_flt5 (hflt : FermatLastTheoremFor 5) {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d) (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    0 < c := by
  by_contra hc0
  have hc : c = 0 := by omega
  subst hc
  have hflt_eq : a ^ 5 + b ^ 5 = d ^ 5 := by simpa using heq
  exact hflt a b d (by omega) (by omega) (by omega) hflt_eq

lemma c5_odd_pow_five_mod_16 (x : ℕ) (hx : x % 2 = 1) : x ^ 5 % 16 = x % 16 := by
  have hsmall : ∀ r < 16, r % 2 = 1 → r ^ 5 % 16 = r := by decide
  rw [Nat.pow_mod]
  exact hsmall (x % 16) (Nat.mod_lt x (by decide)) (by omega)

lemma c5_all_odd_sum_mod_16 {a b c d : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    (a + b) % 16 = (c + d) % 16 := by
  have h1 : (a + b) % 16 = (a ^ 5 + b ^ 5) % 16 := by
    rw [Nat.add_mod, ← c5_odd_pow_five_mod_16 a ha, ← c5_odd_pow_five_mod_16 b hb, ← Nat.add_mod]
  have h2 : (c + d) % 16 = (c ^ 5 + d ^ 5) % 16 := by
    rw [Nat.add_mod, ← c5_odd_pow_five_mod_16 c hc, ← c5_odd_pow_five_mod_16 d hd, ← Nat.add_mod]
  rw [h1, h2, heq]

lemma c5_all_odd_sum_gap_240 {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    c + d + 240 ≤ a + b := by
  have hgt : c + d < a + b := c2_sum_gt_of_interleave hca hab hbd heq
  have hm30 : (a + b) % 30 = (c + d) % 30 := c1_sum_mod_30_eq heq
  have hm16 : (a + b) % 16 = (c + d) % 16 := c5_all_odd_sum_mod_16 ha hb hc hd heq
  omega

lemma c5_all_odd_lower_bounds {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) (hd : d % 2 = 1)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    c + 241 ≤ a ∧ 241 ≤ a ∧ 242 ≤ b ∧ 243 ≤ d := by
  have hgap := c5_all_odd_sum_gap_240 hca hab hbd ha hb hc hd heq
  omega

lemma c5_mixed_parity_odd_mod_16 {a b c d : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 1) (hd : d % 2 = 0)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    a % 16 = c % 16 := by
  have hb16 : b ^ 5 % 16 = 0 := by
    have h32 := c4_even_pow_five_mod_32 b hb
    omega
  have hd16 : d ^ 5 % 16 = 0 := by
    have h32 := c4_even_pow_five_mod_32 d hd
    omega
  have h1 : (a ^ 5 + b ^ 5) % 16 = a % 16 := by
    rw [Nat.add_mod, c5_odd_pow_five_mod_16 a ha, hb16]
    omega
  have h2 : (c ^ 5 + d ^ 5) % 16 = c % 16 := by
    rw [Nat.add_mod, c5_odd_pow_five_mod_16 c hc, hd16]
    omega
  rw [← h1, ← h2, heq]

lemma c5_sum_pow_five_mod_11 (a b : ℕ) :
    (a ^ 5 + b ^ 5) % 11 = 0 ∨ (a ^ 5 + b ^ 5) % 11 = 1 ∨
      (a ^ 5 + b ^ 5) % 11 = 2 ∨ (a ^ 5 + b ^ 5) % 11 = 9 ∨ (a ^ 5 + b ^ 5) % 11 = 10 := by
  have ha := c1_pow_five_mod_11 a
  have hb := c1_pow_five_mod_11 b
  rw [Nat.add_mod]
  omega

def c5_check_c (a b d : ℕ) : ℕ → Bool
  | 0 => a ^ 5 + b ^ 5 != d ^ 5
  | k + 1 =>
    let c := k + 1
    (a ^ 5 + b ^ 5 != c ^ 5 + d ^ 5) &&
      (if 30 ≤ c then c5_check_c a b d (c - 30) else true)

lemma c5_check_c_sound (a b d : ℕ) :
    ∀ m, c5_check_c a b d m = true →
      ∀ c ≤ m, (m - c) % 30 = 0 → a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hchk c hcm hmod
    cases m with
    | zero =>
      have hc0 : c = 0 := by omega
      subst hc0
      simpa [c5_check_c] using hchk
    | succ k =>
      simp only [c5_check_c, Bool.and_eq_true, bne_iff_ne] at hchk
      by_cases hceq : c = k + 1
      · subst hceq; exact hchk.1
      · have hle30 : 30 ≤ k + 1 := by omega
        have hcle : c ≤ k + 1 - 30 := by omega
        have hmod' : (k + 1 - 30 - c) % 30 = 0 := by omega
        have hsub : k + 1 - 30 < k + 1 := by omega
        have hchk2 : c5_check_c a b d (k + 1 - 30) = true := by
          simpa [hle30] using hchk.2
        exact ih (k + 1 - 30) hsub hchk2 c hcle hmod'

def c5_check_all_le (D : ℕ) : Bool :=
  (List.range' 33 (D + 1 - 33)).all fun d =>
    let bMin := (1000 * d) / 1149 + 1
    (List.range' bMin (d - bMin)).all fun b =>
      let aMin := d - b + 30
      (List.range' aMin (b - aMin)).all fun a =>
        c5_check_c a b d (a + b - d - 30)

lemma c5_no_interleaved_of_check_all (D : ℕ) (hchk : c5_check_all_le D = true)
    {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d) (hdD : d ≤ D)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : False := by
  have hgap : c + d + 30 ≤ a + b := c2_sum_gap_30 hca hab hbd heq
  have ⟨_, _, _, hd33⟩ := c2_lower_bounds_31_32_33 hca hab hbd heq
  have hrat : 1000 * d < 1149 * b := c4_ratio_bound_1000_1149 hab heq
  have hmod30 : (a + b) % 30 = (c + d) % 30 := c1_sum_mod_30_eq heq
  simp only [c5_check_all_le, List.all_eq_true, List.mem_range'] at hchk
  have hchk_c := hchk d ⟨d - 33, by omega, by omega⟩ b ⟨b - ((1000 * d) / 1149 + 1), by omega, by omega⟩
    a ⟨a - (d - b + 30), by omega, by omega⟩
  exact c5_check_c_sound a b d (a + b - d - 30) hchk_c c (by omega) (by omega) heq

lemma c6_cyclotomic_five_odd {a b : ℤ} (h : a % 2 = 1 ∨ b % 2 = 1) :
    (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) % 2 = 1 := by
  have ha : a = 2 * (a / 2) + a % 2 := by omega
  have hb : b = 2 * (b / 2) + b % 2 := by omega
  have ha01 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb01 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  set qa := a / 2
  set qb := b / 2
  rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
  · exfalso; rcases h with h1 | h2 <;> omega
  · have ha' : a = 2 * qa := by omega
    have hb' : b = 2 * qb + 1 := by omega
    rw [ha', hb']
    have hid : (2 * qa) ^ 4 - (2 * qa) ^ 3 * (2 * qb + 1) + (2 * qa) ^ 2 * (2 * qb + 1) ^ 2 -
        (2 * qa) * (2 * qb + 1) ^ 3 + (2 * qb + 1) ^ 4 =
        2 * (8 * qa ^ 4 - 8 * qa ^ 3 * qb - 4 * qa ^ 3 + 8 * qa ^ 2 * qb ^ 2 + 8 * qa ^ 2 * qb +
          2 * qa ^ 2 - 8 * qa * qb ^ 3 - 12 * qa * qb ^ 2 - 6 * qa * qb - qa +
          8 * qb ^ 4 + 16 * qb ^ 3 + 12 * qb ^ 2 + 4 * qb) + 1 := by ring
    rw [hid]; omega
  · have ha' : a = 2 * qa + 1 := by omega
    have hb' : b = 2 * qb := by omega
    rw [ha', hb']
    have hid : (2 * qa + 1) ^ 4 - (2 * qa + 1) ^ 3 * (2 * qb) + (2 * qa + 1) ^ 2 * (2 * qb) ^ 2 -
        (2 * qa + 1) * (2 * qb) ^ 3 + (2 * qb) ^ 4 =
        2 * (8 * qa ^ 4 + 16 * qa ^ 3 + 12 * qa ^ 2 + 4 * qa - 8 * qa ^ 3 * qb - 12 * qa ^ 2 * qb -
          6 * qa * qb - qb + 8 * qa ^ 2 * qb ^ 2 + 8 * qa * qb ^ 2 + 2 * qb ^ 2 -
          8 * qa * qb ^ 3 - 4 * qb ^ 3 + 8 * qb ^ 4) + 1 := by ring
    rw [hid]; omega
  · have ha' : a = 2 * qa + 1 := by omega
    have hb' : b = 2 * qb + 1 := by omega
    rw [ha', hb']
    have hid : (2 * qa + 1) ^ 4 - (2 * qa + 1) ^ 3 * (2 * qb + 1) +
        (2 * qa + 1) ^ 2 * (2 * qb + 1) ^ 2 - (2 * qa + 1) * (2 * qb + 1) ^ 3 +
        (2 * qb + 1) ^ 4 =
        2 * (8 * qa ^ 4 + 12 * qa ^ 3 + 8 * qa ^ 2 + 2 * qa - 8 * qa ^ 3 * qb - 4 * qa ^ 2 * qb +
          8 * qa ^ 2 * qb ^ 2 - 4 * qa * qb - 4 * qa * qb ^ 2 - 8 * qa * qb ^ 3 +
          8 * qb ^ 4 + 12 * qb ^ 3 + 8 * qb ^ 2 + 2 * qb) + 1 := by ring
    rw [hid]; omega

lemma c6_cyclotomic_five_mod_5 (a b : ℤ) :
    (5 : ℤ) ∣ a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 ↔ (5 : ℤ) ∣ a + b := by
  have hid : a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 =
      (a + b) ^ 4 - 5 * a * b * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [hid]
  constructor
  · intro h
    have h4 : (5 : ℤ) ∣ (a + b) ^ 4 := by
      have h1 : (a + b) ^ 4 =
          ((a + b) ^ 4 - 5 * a * b * (a ^ 2 + a * b + b ^ 2)) +
            5 * (a * b * (a ^ 2 + a * b + b ^ 2)) := by ring
      rw [h1]
      exact dvd_add h (dvd_mul_right 5 _)
    exact Int.Prime.dvd_pow' (by decide : Nat.Prime 5) h4
  · intro h
    have h4 : (5 : ℤ) ∣ (a + b) ^ 4 := dvd_pow h (by decide)
    have h5 : (5 : ℤ) ∣ 5 * a * b * (a ^ 2 + a * b + b ^ 2) := by
      refine ⟨a * b * (a ^ 2 + a * b + b ^ 2), ?_⟩
      ring
    exact dvd_sub h4 h5

lemma c6_cyclotomic_five_not_dvd_25 {a b : ℤ} (hcop : ¬ ((5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b)) :
    ¬ ((25 : ℤ) ∣ a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) := by
  intro h25
  have h5_phi : (5 : ℤ) ∣ a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 :=
    dvd_trans (by decide : (5 : ℤ) ∣ 25) h25
  have h5_sum : (5 : ℤ) ∣ a + b := (c6_cyclotomic_five_mod_5 a b).mp h5_phi
  rcases h5_sum with ⟨k, hk⟩
  have hb : b = 5 * k - a := by linarith
  rw [hb] at h25
  have hid : a ^ 4 - a ^ 3 * (5 * k - a) + a ^ 2 * (5 * k - a) ^ 2 -
      a * (5 * k - a) ^ 3 + (5 * k - a) ^ 4 =
      5 * a ^ 4 + 25 * (25 * k ^ 4 - 25 * k ^ 3 * a + 10 * k ^ 2 * a ^ 2 - 2 * k * a ^ 3) := by
    ring
  rw [hid] at h25
  have h5a4 : (25 : ℤ) ∣ 5 * a ^ 4 := by
    have h1 : 5 * a ^ 4 =
        (5 * a ^ 4 + 25 * (25 * k ^ 4 - 25 * k ^ 3 * a + 10 * k ^ 2 * a ^ 2 - 2 * k * a ^ 3)) -
          25 * (25 * k ^ 4 - 25 * k ^ 3 * a + 10 * k ^ 2 * a ^ 2 - 2 * k * a ^ 3) := by ring
    rw [h1]
    exact dvd_sub h25 (dvd_mul_right 25 _)
  have ha4 : (5 : ℤ) ∣ a ^ 4 := by
    rcases h5a4 with ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  have h5a : (5 : ℤ) ∣ a := Int.Prime.dvd_pow' (by decide : Nat.Prime 5) ha4
  have h5b : (5 : ℤ) ∣ b := by
    rw [hb]
    exact dvd_sub (dvd_mul_right 5 k) h5a
  exact hcop ⟨h5a, h5b⟩

lemma c6_gcd_sum_cyclotomic_five_dvd_five {a b : ℤ} {d : ℤ}
    (hcop : IsCoprime a b)
    (hd1 : d ∣ a + b)
    (hd2 : d ∣ a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) :
    d ∣ 5 := by
  have h5a4 : d ∣ 5 * a ^ 4 := by
    have hid : 5 * a ^ 4 =
        (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) +
          (a + b) * (4 * a ^ 3 - 3 * a ^ 2 * b + 2 * a * b ^ 2 - b ^ 3) := by ring
    rw [hid]
    exact dvd_add hd2 (dvd_mul_of_dvd_left hd1 _)
  have h5b4 : d ∣ 5 * b ^ 4 := by
    have hid : 5 * b ^ 4 =
        (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) +
          (a + b) * (-a ^ 3 + 2 * a ^ 2 * b - 3 * a * b ^ 2 + 4 * b ^ 3) := by ring
    rw [hid]
    exact dvd_add hd2 (dvd_mul_of_dvd_left hd1 _)
  have hcop4 : IsCoprime (a ^ 4) (b ^ 4) := hcop.pow
  rcases hcop4 with ⟨u, v, huv⟩
  have h5 : 5 = u * (5 * a ^ 4) + v * (5 * b ^ 4) := by
    calc
      5 = 5 * 1 := by ring
      _ = 5 * (u * a ^ 4 + v * b ^ 4) := by rw [huv]
      _ = u * (5 * a ^ 4) + v * (5 * b ^ 4) := by ring
  rw [h5]
  exact dvd_add (dvd_mul_of_dvd_right h5a4 u) (dvd_mul_of_dvd_right h5b4 v)

def c6_check_c_fast (target m : ℕ) : Bool :=
  (List.range (m / 30 + 1)).all fun j =>
    (m - 30 * j) ^ 5 != target

lemma c6_check_c_fast_sound (target : ℕ) :
    ∀ m, c6_check_c_fast target m = true →
      ∀ c ≤ m, (m - c) % 30 = 0 → c ^ 5 ≠ target := by
  intro m hchk c hcm hmod
  simp only [c6_check_c_fast, List.all_eq_true, List.mem_range, bne_iff_ne] at hchk
  have hj_lt : (m - c) / 30 < m / 30 + 1 := by omega
  have hne := hchk ((m - c) / 30) hj_lt
  have hceq : m - 30 * ((m - c) / 30) = c := by omega
  rw [hceq] at hne
  exact hne

def c6_check_range (dLo dHi : ℕ) : Bool :=
  (List.range' dLo (dHi + 1 - dLo)).all fun d =>
    let d5 := d ^ 5
    let bMin := (1000 * d) / 1149 + 1
    (List.range' bMin (d - bMin)).all fun b =>
      let b5 := b ^ 5
      let b4_5 := 5 * b ^ 4
      let aMin := d - b + 30
      (List.range' aMin (b - aMin)).all fun a =>
        let a5 := a ^ 5
        if a5 ≤ b4_5 then true
        else if a5 + b5 < d5 then true
        else c6_check_c_fast (a5 + b5 - d5) (a + b - d - 30)

lemma c6_no_interleaved_of_check_range (dLo dHi : ℕ) (hchk : c6_check_range dLo dHi = true)
    {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (hdLo : dLo ≤ d) (hdHi : d ≤ dHi)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : False := by
  have hgap : c + d + 30 ≤ a + b := c2_sum_gap_30 hca hab hbd heq
  have hrat : 1000 * d < 1149 * b := c4_ratio_bound_1000_1149 hab heq
  have hmod30 : (a + b) % 30 = (c + d) % 30 := c1_sum_mod_30_eq heq
  have ha5 : 5 * b ^ 4 < a ^ 5 := c3_a_pow_five_gt_five_b_pow_four hbd heq
  simp only [c6_check_range, List.all_eq_true, List.mem_range'] at hchk
  have hchk_a := hchk d ⟨d - dLo, by omega, by omega⟩
    b ⟨b - ((1000 * d) / 1149 + 1), by omega, by omega⟩
    a ⟨a - (d - b + 30), by omega, by omega⟩
  have hnotle : ¬ (a ^ 5 ≤ 5 * b ^ 4) := by omega
  have hnotlt : ¬ (a ^ 5 + b ^ 5 < d ^ 5) := by omega
  simp only [hnotle, hnotlt, ↓reduceIte] at hchk_a
  have hne := c6_check_c_fast_sound (a ^ 5 + b ^ 5 - d ^ 5) (a + b - d - 30) hchk_a c (by omega) (by omega)
  have htarget : c ^ 5 = a ^ 5 + b ^ 5 - d ^ 5 := by omega
  exact hne htarget

lemma c6_lower_bound_d_gt_60 {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : 61 ≤ d := by
  by_contra hle
  have ⟨_, _, _, hd33⟩ := c2_lower_bounds_31_32_33 hca hab hbd heq
  have hchk : c6_check_range 33 60 = true := by decide
  exact c6_no_interleaved_of_check_range 33 60 hchk hca hab hbd hd33 (by omega) heq

lemma c6_lower_bound_d_gt_75 {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : 76 ≤ d := by
  by_contra hle
  have hd61 : 61 ≤ d := c6_lower_bound_d_gt_60 hca hab hbd heq
  have hchk : c6_check_range 61 75 = true := by decide
  exact c6_no_interleaved_of_check_range 61 75 hchk hca hab hbd hd61 (by omega) heq

lemma c6_lower_bound_b_gt_66 {a b c d : ℕ} (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : 67 ≤ b := by
  have hd76 : 76 ≤ d := c6_lower_bound_d_gt_75 hca hab hbd heq
  have hrat : 1000 * d < 1149 * b := c4_ratio_bound_1000_1149 hab heq
  omega

lemma c7_cyclotomic_five_quad_form (a b : ℤ) :
    4 * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) =
      (2 * a ^ 2 - a * b + 2 * b ^ 2) ^ 2 - 5 * (a * b) ^ 2 ∧
    16 * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) =
      ((a + b) ^ 2 + 5 * (a - b) ^ 2) ^ 2 - 20 * (a - b) ^ 4 := by
  constructor <;> ring

lemma c7_ring_cyclotomic_five_sub {R : Type*} [CommRing R] (A B x : R) (hxb : x * B + A = 0) :
    (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) * B ^ 4 =
      A ^ 4 - A ^ 3 * B + A ^ 2 * B ^ 2 - A * B ^ 3 + B ^ 4 := by
  have h : x * B = -A := by linear_combination hxb
  calc (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) * B ^ 4
      = (x * B) ^ 4 + (x * B) ^ 3 * B + (x * B) ^ 2 * B ^ 2 + (x * B) * B ^ 3 + B ^ 4 := by ring
    _ = (-A) ^ 4 + (-A) ^ 3 * B + (-A) ^ 2 * B ^ 2 + (-A) * B ^ 3 + B ^ 4 := by rw [h]
    _ = A ^ 4 - A ^ 3 * B + A ^ 2 * B ^ 2 - A * B ^ 3 + B ^ 4 := by ring

lemma c7_sum_pow_five_lt_16 {a b c d : ℕ} (hab : a < b)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    (a + b) ^ 5 < 16 * (c + d) ^ 5 := by
  have h1 : (a + b) ^ 5 < 16 * (a ^ 5 + b ^ 5) := by
    zify
    have hpos : (0 : ℤ) < ((b : ℤ) - a) ^ 2 *
        (15 * (a : ℤ) ^ 3 + 25 * (a : ℤ) ^ 2 * b + 25 * (a : ℤ) * (b : ℤ) ^ 2 + 15 * (b : ℤ) ^ 3) := by
      have hba : (0 : ℤ) < (b : ℤ) - a := by omega
      have hb : (0 : ℤ) < (b : ℤ) := by omega
      positivity
    nlinarith
  have h2 : c ^ 5 + d ^ 5 ≤ (c + d) ^ 5 := by
    have : (c + d) ^ 5 = c ^ 5 + d ^ 5 +
        (5 * c ^ 4 * d + 10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 5 * c * d ^ 4) := by ring
    omega
  omega

lemma c7_mod_ten_eq_one_of_prime_factors :
    ∀ n : ℕ, n ≠ 0 → (∀ p, Nat.Prime p → p ∣ n → p % 10 = 1) → n % 10 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hprime
    by_cases h1 : n = 1
    · subst h1; rfl
    · have hgt1 : 1 < n := by omega
      set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpd : p ∣ n := Nat.minFac_dvd n
      have hp10 : p % 10 = 1 := hprime p hp hpd
      set m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpd
      have hm_ne : m ≠ 0 := by intro hm0; rw [hm0, mul_zero] at hpm; exact hn hpm.symm
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
      have hm10 : m % 10 = 1 := ih m hm_lt hm_ne (fun q hq hqm => hprime q hq (dvd_trans hqm ⟨p, by rw [mul_comm, hpm]⟩))
      rw [← hpm, Nat.mul_mod, hp10, hm10]

lemma c7_ge_31_41_of_mod10 {u₁ u₂ : ℕ}
    (h1 : u₁ % 10 = 1) (h2 : u₂ % 10 = 1) (hlt : u₂ < u₁)
    (hne1 : u₂ ≠ 1) (hne11 : u₂ ≠ 11) (hne21 : u₂ ≠ 21) :
    31 ≤ u₂ ∧ 41 ≤ u₁ := by
  omega

lemma c8_conic_and_quartic_fiber {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d) (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    let g := Nat.gcd (a + b) (c + d)
    let u₁ := (a + b) / g
    let u₂ := (c + d) / g
    let X := a ^ 2 + b ^ 2
    let Y := c ^ 2 + d ^ 2
    let t₂ := d - c
    0 < g ∧ u₂ < u₁ ∧
    5 * u₁ * X ^ 2 + g ^ 4 * u₂ ^ 5 = 5 * u₂ * Y ^ 2 + g ^ 4 * u₁ ^ 5 ∧
    20 * u₁ * X ^ 2 = 5 * u₂ * t₂ ^ 4 + 10 * g ^ 2 * u₂ ^ 3 * t₂ ^ 2 + g ^ 4 * (4 * u₁ ^ 5 + u₂ ^ 5) := by
  intro g u₁ u₂ X Y t₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (c + d) (by omega)
  have hg1 : g * u₁ = a + b := Nat.mul_div_cancel' (Nat.gcd_dvd_left (a + b) (c + d))
  have hg2 : g * u₂ = c + d := Nat.mul_div_cancel' (Nat.gcd_dvd_right (a + b) (c + d))
  have hsum_lt : c + d < a + b := by
    have hdb : (d - b) * (d ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) =
        (a - c) * (a ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) := by
      zify [Nat.le_of_lt hbd, Nat.le_of_lt hca]
      have hz : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 + (d : ℤ) ^ 5 := by exact_mod_cast heq
      linear_combination -hz
    have hfac_lt : a ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4 <
        d ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4 := by
      have had : a < d := lt_trans hab hbd
      have hcb : c < b := lt_trans hca hab
      have h1 : a ^ 4 < d ^ 4 := Nat.pow_lt_pow_left had (by omega)
      have h2 : a ^ 3 * c ≤ d ^ 3 * b := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt had) 3) (Nat.le_of_lt hcb)
      have h3 : a ^ 2 * c ^ 2 ≤ d ^ 2 * b ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt had) 2) (Nat.pow_le_pow_left (Nat.le_of_lt hcb) 2)
      have h4 : a * c ^ 3 ≤ d * b ^ 3 := Nat.mul_le_mul (Nat.le_of_lt had) (Nat.pow_le_pow_left (Nat.le_of_lt hcb) 3)
      have h5 : c ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (Nat.le_of_lt hcb) 4
      omega
    have hdiff_lt : d - b < a - c := by
      by_contra hge
      have hle : a - c ≤ d - b := by omega
      have hpos : 0 < d - b := by omega
      have hmul : (a - c) * (a ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) <
          (d - b) * (d ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) := by
        calc (a - c) * (a ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4)
            ≤ (d - b) * (a ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) := Nat.mul_le_mul_right _ hle
          _ < (d - b) * (d ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) := Nat.mul_lt_mul_of_pos_left hfac_lt hpos
      omega
    omega
  have hu_lt : u₂ < u₁ := by
    by_contra hge
    have hle : u₁ ≤ u₂ := by omega
    have : g * u₁ ≤ g * u₂ := Nat.mul_le_mul_left g hle
    omega
  have hconic : 5 * u₁ * X ^ 2 + g ^ 4 * u₂ ^ 5 = 5 * u₂ * Y ^ 2 + g ^ 4 * u₁ ^ 5 := by
    apply Nat.mul_left_cancel hg_pos
    have h1 : 4 * (a ^ 5 + b ^ 5) + (a + b) ^ 5 = 5 * (a + b) * X ^ 2 := by
      dsimp only [X]; ring
    have h2 : 4 * (c ^ 5 + d ^ 5) + (c + d) ^ 5 = 5 * (c + d) * Y ^ 2 := by
      dsimp only [Y]; ring
    have h3 : 5 * (a + b) * X ^ 2 + (c + d) ^ 5 = 5 * (c + d) * Y ^ 2 + (a + b) ^ 5 := by
      linarith [h1, h2, heq]
    have h4 : g * (5 * u₁ * X ^ 2 + g ^ 4 * u₂ ^ 5) = 5 * (g * u₁) * X ^ 2 + (g * u₂) ^ 5 := by ring
    have h5 : g * (5 * u₂ * Y ^ 2 + g ^ 4 * u₁ ^ 5) = 5 * (g * u₂) * Y ^ 2 + (g * u₁) ^ 5 := by ring
    rw [h4, h5, hg1, hg2]
    exact h3
  have hquartic : 20 * u₁ * X ^ 2 = 5 * u₂ * t₂ ^ 4 + 10 * g ^ 2 * u₂ ^ 3 * t₂ ^ 2 + g ^ 4 * (4 * u₁ ^ 5 + u₂ ^ 5) := by
    have h2Y : 2 * Y = (c + d) ^ 2 + t₂ ^ 2 := by
      have hcd : c ≤ d := Nat.le_of_lt (lt_trans hca (lt_trans hab hbd))
      dsimp only [Y, t₂]
      zify [hcd]
      ring
    have h2Y' : 2 * Y = g ^ 2 * u₂ ^ 2 + t₂ ^ 2 := by
      rw [h2Y, ← hg2]
      ring
    have hstep : 20 * u₁ * X ^ 2 + 4 * g ^ 4 * u₂ ^ 5 =
        5 * u₂ * (2 * Y) ^ 2 + 4 * g ^ 4 * u₁ ^ 5 := by
      have := congrArg (4 * ·) hconic
      linarith
    rw [h2Y'] at hstep
    have hstep2 : 20 * u₁ * X ^ 2 + 4 * g ^ 4 * u₂ ^ 5 =
        (5 * u₂ * t₂ ^ 4 + 10 * g ^ 2 * u₂ ^ 3 * t₂ ^ 2 + g ^ 4 * (4 * u₁ ^ 5 + u₂ ^ 5)) + 4 * g ^ 4 * u₂ ^ 5 := by
      linarith [hstep, show 5 * u₂ * (g ^ 2 * u₂ ^ 2 + t₂ ^ 2) ^ 2 + 4 * g ^ 4 * u₁ ^ 5 =
        (5 * u₂ * t₂ ^ 4 + 10 * g ^ 2 * u₂ ^ 3 * t₂ ^ 2 + g ^ 4 * (4 * u₁ ^ 5 + u₂ ^ 5)) + 4 * g ^ 4 * u₂ ^ 5 by ring]
    omega
  exact ⟨hg_pos, hu_lt, hconic, hquartic⟩

lemma c8_factorization_two_sum_pow_five (a b : ℕ) (hpos : 0 < a + b) :
    (a ^ 5 + b ^ 5).factorization 2 = (a + b).factorization 2 + 4 * (Nat.gcd a b).factorization 2 := by
  set d := Nat.gcd a b
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hab0 := Nat.gcd_eq_zero_iff.mp hd0
      omega
    · exact hdpos
  set a₀ := a / d
  set b₀ := b / d
  have ha : d * a₀ = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb : d * b₀ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop : Nat.Coprime a₀ b₀ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hsum_eq : d * (a₀ + b₀) = a + b := by rw [mul_add, ha, hb]
  have hab_pos : 0 < a₀ + b₀ := by
    rcases Nat.eq_zero_or_pos (a₀ + b₀) with h0 | hpos'
    · rw [h0, mul_zero] at hsum_eq
      omega
    · exact hpos'
  have hab_ne : (a₀ : ℤ) ≠ 0 ∨ (b₀ : ℤ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos a₀ with ha0 | ha0
    · right
      have hb0_pos : 0 < b₀ := by omega
      exact_mod_cast (ne_of_gt hb0_pos)
    · left
      exact_mod_cast (ne_of_gt ha0)
  set qz : ℤ := (a₀ : ℤ) ^ 4 - (a₀ : ℤ) ^ 3 * (b₀ : ℤ) + (a₀ : ℤ) ^ 2 * (b₀ : ℤ) ^ 2 - (a₀ : ℤ) * (b₀ : ℤ) ^ 3 + (b₀ : ℤ) ^ 4
  have hqz_pos : 0 < qz := c2_cyclotomic_five_pos hab_ne
  set q : ℕ := qz.toNat
  have hq_cast : (q : ℤ) = qz := Int.toNat_of_nonneg (le_of_lt hqz_pos)
  have hq_pos : 0 < q := by omega
  have hfac : a ^ 5 + b ^ 5 = d ^ 4 * (a + b) * q := by
    zify
    rw [hq_cast, ← ha, ← hb]
    push_cast
    dsimp only [qz]
    ring
  have hodd_ab : (a₀ : ℤ) % 2 = 1 ∨ (b₀ : ℤ) % 2 = 1 := by
    by_contra h
    have ha2 : 2 ∣ a₀ := by omega
    have hb2 : 2 ∣ b₀ := by omega
    have h2 : 2 ∣ Nat.gcd a₀ b₀ := Nat.dvd_gcd ha2 hb2
    rw [hcop.gcd_eq_one] at h2
    omega
  have hq_odd : qz % 2 = 1 := c6_cyclotomic_five_odd hodd_ab
  have hq_not2 : ¬ 2 ∣ q := by omega
  have hq_v2 : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hq_not2
  rw [hfac, Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_pow]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq_v2]
  omega

lemma c8_factorization_five_sum_pow_five (a b : ℕ) (hpos : 0 < a + b) :
    (a ^ 5 + b ^ 5).factorization 5 =
      (a + b).factorization 5 + 4 * (Nat.gcd a b).factorization 5 +
      if (Nat.gcd a b).factorization 5 < (a + b).factorization 5 then 1 else 0 := by
  set d := Nat.gcd a b
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hab0 := Nat.gcd_eq_zero_iff.mp hd0
      omega
    · exact hdpos
  set a₀ := a / d
  set b₀ := b / d
  have ha : d * a₀ = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb : d * b₀ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop : Nat.Coprime a₀ b₀ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hsum_eq : d * (a₀ + b₀) = a + b := by rw [mul_add, ha, hb]
  have hab_pos : 0 < a₀ + b₀ := by
    rcases Nat.eq_zero_or_pos (a₀ + b₀) with h0 | hpos'
    · rw [h0, mul_zero] at hsum_eq
      omega
    · exact hpos'
  have hab_ne : (a₀ : ℤ) ≠ 0 ∨ (b₀ : ℤ) ≠ 0 := by
    rcases Nat.eq_zero_or_pos a₀ with ha0 | ha0
    · right
      have hb0_pos : 0 < b₀ := by omega
      exact_mod_cast (ne_of_gt hb0_pos)
    · left
      exact_mod_cast (ne_of_gt ha0)
  set qz : ℤ := (a₀ : ℤ) ^ 4 - (a₀ : ℤ) ^ 3 * (b₀ : ℤ) + (a₀ : ℤ) ^ 2 * (b₀ : ℤ) ^ 2 - (a₀ : ℤ) * (b₀ : ℤ) ^ 3 + (b₀ : ℤ) ^ 4
  have hqz_pos : 0 < qz := c2_cyclotomic_five_pos hab_ne
  set q : ℕ := qz.toNat
  have hq_cast : (q : ℤ) = qz := Int.toNat_of_nonneg (le_of_lt hqz_pos)
  have hq_pos : 0 < q := by omega
  have hfac : a ^ 5 + b ^ 5 = d ^ 4 * (a + b) * q := by
    zify
    rw [hq_cast, ← ha, ← hb]
    push_cast
    dsimp only [qz]
    ring
  have hcop5 : ¬ ((5 : ℤ) ∣ (a₀ : ℤ) ∧ (5 : ℤ) ∣ (b₀ : ℤ)) := by
    rintro ⟨h5a, h5b⟩
    have ha5 : 5 ∣ a₀ := Int.ofNat_dvd.mp h5a
    have hb5 : 5 ∣ b₀ := Int.ofNat_dvd.mp h5b
    have h5 : 5 ∣ Nat.gcd a₀ b₀ := Nat.dvd_gcd ha5 hb5
    rw [hcop.gcd_eq_one] at h5
    omega
  have hnot25 : ¬ 25 ∣ q := by
    intro h25
    have h25z : (25 : ℤ) ∣ qz := by
      rw [← hq_cast]
      exact_mod_cast h25
    exact c6_cyclotomic_five_not_dvd_25 hcop5 h25z
  have hq_le1 : q.factorization 5 ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ q.factorization 5 := by omega
    have hdvd : 5 ^ 2 ∣ q := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by omega)).mpr h2
    exact hnot25 (by simpa only [Nat.reducePow] using hdvd)
  have h5_iff : 5 ∣ q ↔ 5 ∣ a₀ + b₀ := by
    have hz : (5 : ℤ) ∣ qz ↔ (5 : ℤ) ∣ (a₀ : ℤ) + (b₀ : ℤ) := c6_cyclotomic_five_mod_5 (a₀ : ℤ) (b₀ : ℤ)
    rw [← hq_cast] at hz
    have h1 : 5 ∣ q ↔ (5 : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.symm
    have h2 : 5 ∣ a₀ + b₀ ↔ (5 : ℤ) ∣ ((a₀ + b₀ : ℕ) : ℤ) := Int.ofNat_dvd.symm
    rw [h1, h2]
    simpa only [Nat.cast_add] using hz
  have hv_sum : (a + b).factorization 5 = d.factorization 5 + (a₀ + b₀).factorization 5 := by
    rw [← hsum_eq, Nat.factorization_mul (by omega) (by omega)]
    rfl
  have hq_v5 : q.factorization 5 = if d.factorization 5 < (a + b).factorization 5 then 1 else 0 := by
    split_ifs with hlt
    · have h5ab : 5 ∣ a₀ + b₀ := by
        have hpos5 : 1 ≤ (a₀ + b₀).factorization 5 := by omega
        have hdvd := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) (by omega)).mpr hpos5
        simpa only [pow_one] using hdvd
      have h5q : 5 ∣ q := h5_iff.mpr h5ab
      have hge1 : 1 ≤ q.factorization 5 :=
        (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) (by omega)).mp (by simpa only [pow_one] using h5q)
      omega
    · have hnot5ab : ¬ 5 ∣ a₀ + b₀ := by
        intro h5ab
        have hge1 : 1 ≤ (a₀ + b₀).factorization 5 :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) (by omega)).mp (by simpa only [pow_one] using h5ab)
        omega
      have hnot5q : ¬ 5 ∣ q := fun h => hnot5ab (h5_iff.mp h)
      exact Nat.factorization_eq_zero_of_not_dvd hnot5q
  rw [hfac, Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_pow]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq_v5]
  omega

lemma c8_fiber_two_five_adic_rigidity {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (hprim : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    let g := Nat.gcd (a + b) (c + d)
    let u₁ := (a + b) / g
    let u₂ := (c + d) / g
    let X := a ^ 2 + b ^ 2
    let Y := c ^ 2 + d ^ 2
    (2 ∣ u₁ → 16 ∣ u₁) ∧ (2 ∣ u₂ → 16 ∣ u₂) ∧
    (5 ∣ u₁ → 125 ∣ u₁) ∧ (5 ∣ u₂ → 125 ∣ u₂) ∧
    ((5 ∣ g ∧ (125 : ℤ) ∣ (u₁ : ℤ) * (X : ℤ) ^ 2 - (u₂ : ℤ) * (Y : ℤ) ^ 2) ∨
     (¬ 5 ∣ g ∧ (5 : ℤ) ∣ (u₁ : ℤ) - u₂ ∧ (5 : ℤ) ∣ (X : ℤ) ^ 2 - (Y : ℤ) ^ 2)) := by
  intro g u₁ u₂ X Y
  rcases c8_conic_and_quartic_fiber hca hab hbd heq with ⟨hg_pos, hu_lt, hconic, _⟩
  have hg_ne : g ≠ 0 := ne_of_gt hg_pos
  have hg1 : g * u₁ = a + b := Nat.mul_div_cancel' (Nat.gcd_dvd_left (a + b) (c + d))
  have hg2 : g * u₂ = c + d := Nat.mul_div_cancel' (Nat.gcd_dvd_right (a + b) (c + d))
  have hcop_u : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu2_pos : 0 < u₂ := by
    rcases Nat.eq_zero_or_pos u₂ with hu20 | hu2p
    · rw [hu20, mul_zero] at hg2
      omega
    · exact hu2p
  have hu2_ne : u₂ ≠ 0 := ne_of_gt hu2_pos
  have hu1_pos : 0 < u₁ := lt_trans hu2_pos hu_lt
  have hu1_ne : u₁ ≠ 0 := ne_of_gt hu1_pos
  set d₁ := Nat.gcd a b
  set d₂ := Nat.gcd c d
  have hd1_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right a (by omega)
  have hd2_pos : 0 < d₂ := Nat.gcd_pos_of_pos_right c (by omega)
  have hd1_ne : d₁ ≠ 0 := ne_of_gt hd1_pos
  have hd2_ne : d₂ ≠ 0 := ne_of_gt hd2_pos
  have hcop_disj : ∀ {m n p : ℕ}, Nat.Prime p → m ≠ 0 → n ≠ 0 → Nat.gcd m n = 1 →
      m.factorization p = 0 ∨ n.factorization p = 0 := by
    intro m n p hp hm hn hgcd
    by_contra h
    have h1 : 1 ≤ m.factorization p := by omega
    have h2 : 1 ≤ n.factorization p := by omega
    have hpm : p ∣ m := by
      simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization hm).mpr h1
    have hpn : p ∣ n := by
      simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization hn).mpr h2
    have hp1 : p ∣ 1 := by
      rw [← hgcd]
      exact Nat.dvd_gcd hpm hpn
    exact hp.not_dvd_one hp1
  have hv_sum1 : ∀ p, (a + b).factorization p = g.factorization p + u₁.factorization p := by
    intro p
    rw [← hg1, Nat.factorization_mul hg_ne hu1_ne]
    rfl
  have hv_sum2 : ∀ p, (c + d).factorization p = g.factorization p + u₂.factorization p := by
    intro p
    rw [← hg2, Nat.factorization_mul hg_ne hu2_ne]
    rfl
  have hv2_eq : u₁.factorization 2 + 4 * d₁.factorization 2 = u₂.factorization 2 + 4 * d₂.factorization 2 := by
    have h1 := c8_factorization_two_sum_pow_five a b (by omega)
    have h2 := c8_factorization_two_sum_pow_five c d (by omega)
    rw [heq] at h1
    rw [hv_sum1 2] at h1
    rw [hv_sum2 2] at h2
    dsimp only [d₁, d₂]
    omega
  have hu_disj2 : u₁.factorization 2 = 0 ∨ u₂.factorization 2 = 0 :=
    hcop_disj (by decide) hu1_ne hu2_ne hcop_u.gcd_eq_one
  have hd_disj2 : d₁.factorization 2 = 0 ∨ d₂.factorization 2 = 0 :=
    hcop_disj (by decide) hd1_ne hd2_ne hprim
  have h2u1 : 2 ∣ u₁ → 16 ∣ u₁ := by
    intro h2
    have hge1 : 1 ≤ u₁.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) hu1_ne).mp (by simpa only [pow_one] using h2)
    have hge4 : 4 ≤ u₁.factorization 2 := by omega
    have h16 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) hu1_ne).mpr hge4
    simpa only [Nat.reducePow] using h16
  have h2u2 : 2 ∣ u₂ → 16 ∣ u₂ := by
    intro h2
    have hge1 : 1 ≤ u₂.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) hu2_ne).mp (by simpa only [pow_one] using h2)
    have hge4 : 4 ≤ u₂.factorization 2 := by omega
    have h16 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) hu2_ne).mpr hge4
    simpa only [Nat.reducePow] using h16
  have hv5_eq :
      u₁.factorization 5 + 4 * d₁.factorization 5 +
        (if d₁.factorization 5 < g.factorization 5 + u₁.factorization 5 then 1 else 0) =
      u₂.factorization 5 + 4 * d₂.factorization 5 +
        (if d₂.factorization 5 < g.factorization 5 + u₂.factorization 5 then 1 else 0) := by
    have h1 := c8_factorization_five_sum_pow_five a b (by omega)
    have h2 := c8_factorization_five_sum_pow_five c d (by omega)
    rw [heq] at h1
    rw [hv_sum1 5] at h1
    rw [hv_sum2 5] at h2
    dsimp only [d₁, d₂]
    omega
  have hu_disj5 : u₁.factorization 5 = 0 ∨ u₂.factorization 5 = 0 :=
    hcop_disj (by decide) hu1_ne hu2_ne hcop_u.gcd_eq_one
  have hd_disj5 : d₁.factorization 5 = 0 ∨ d₂.factorization 5 = 0 :=
    hcop_disj (by decide) hd1_ne hd2_ne hprim
  have h5u1 : 5 ∣ u₁ → 125 ∣ u₁ := by
    intro h5
    have hge1 : 1 ≤ u₁.factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hu1_ne).mp (by simpa only [pow_one] using h5)
    have hge3 : 3 ≤ u₁.factorization 5 := by
      split_ifs at hv5_eq <;> omega
    have h125 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hu1_ne).mpr hge3
    simpa only [Nat.reducePow] using h125
  have h5u2 : 5 ∣ u₂ → 125 ∣ u₂ := by
    intro h5
    have hge1 : 1 ≤ u₂.factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hu2_ne).mp (by simpa only [pow_one] using h5)
    have hge3 : 3 ≤ u₂.factorization 5 := by
      split_ifs at hv5_eq <;> omega
    have h125 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hu2_ne).mpr hge3
    simpa only [Nat.reducePow] using h125
  have hconic_z : 5 * ((u₁ : ℤ) * (X : ℤ) ^ 2 - (u₂ : ℤ) * (Y : ℤ) ^ 2) =
      (g : ℤ) ^ 4 * ((u₁ : ℤ) ^ 5 - (u₂ : ℤ) ^ 5) := by
    have hz : (5 * u₁ * X ^ 2 + g ^ 4 * u₂ ^ 5 : ℤ) = (5 * u₂ * Y ^ 2 + g ^ 4 * u₁ ^ 5 : ℤ) := by
      exact_mod_cast hconic
    linarith
  have hdich : (5 ∣ g ∧ (125 : ℤ) ∣ (u₁ : ℤ) * (X : ℤ) ^ 2 - (u₂ : ℤ) * (Y : ℤ) ^ 2) ∨
      (¬ 5 ∣ g ∧ (5 : ℤ) ∣ (u₁ : ℤ) - u₂ ∧ (5 : ℤ) ∣ (X : ℤ) ^ 2 - (Y : ℤ) ^ 2) := by
    by_cases h5g : 5 ∣ g
    · left
      refine ⟨h5g, ?_⟩
      rcases h5g with ⟨k, hk⟩
      have h625 : (5 : ℤ) * (125 * ((k : ℤ) ^ 4 * ((u₁ : ℤ) ^ 5 - (u₂ : ℤ) ^ 5))) =
          (5 * k : ℤ) ^ 4 * ((u₁ : ℤ) ^ 5 - (u₂ : ℤ) ^ 5) := by ring
      have hdiv : (u₁ : ℤ) * (X : ℤ) ^ 2 - (u₂ : ℤ) * (Y : ℤ) ^ 2 =
          125 * ((k : ℤ) ^ 4 * ((u₁ : ℤ) ^ 5 - (u₂ : ℤ) ^ 5)) := by
        have : 5 * ((u₁ : ℤ) * (X : ℤ) ^ 2 - (u₂ : ℤ) * (Y : ℤ) ^ 2) =
            5 * (125 * ((k : ℤ) ^ 4 * ((u₁ : ℤ) ^ 5 - (u₂ : ℤ) ^ 5))) := by
          rw [hconic_z, hk]
          push_cast
          exact h625.symm
        omega
      exact ⟨(k : ℤ) ^ 4 * ((u₁ : ℤ) ^ 5 - (u₂ : ℤ) ^ 5), hdiv⟩
    · right
      have hpow5 : ∀ n : ℕ, n ^ 5 % 5 = n % 5 := by
        intro n
        rw [Nat.pow_mod]
        have hlt : n % 5 < 5 := Nat.mod_lt n (by omega)
        interval_cases (n % 5) <;> decide
      have hmod5 : (a + b) % 5 = (c + d) % 5 := by
        have h1 : (a ^ 5 + b ^ 5) % 5 = (a + b) % 5 := by
          rw [Nat.add_mod, hpow5 a, hpow5 b, ← Nat.add_mod]
        have h2 : (c ^ 5 + d ^ 5) % 5 = (c + d) % 5 := by
          rw [Nat.add_mod, hpow5 c, hpow5 d, ← Nat.add_mod]
        rw [← h1, heq, h2]
      have h5_prod : (5 : ℤ) ∣ (g : ℤ) * ((u₁ : ℤ) - (u₂ : ℤ)) := by
        have hsub : (g : ℤ) * ((u₁ : ℤ) - (u₂ : ℤ)) = ((a + b : ℕ) : ℤ) - ((c + d : ℕ) : ℤ) := by
          rw [← hg1, ← hg2]
          push_cast
          ring
        rw [hsub]
        omega
      have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
      have h5u_sub : (5 : ℤ) ∣ (u₁ : ℤ) - (u₂ : ℤ) := by
        rcases hp5.dvd_or_dvd h5_prod with h5gz | h5u
        · exact absurd (Int.ofNat_dvd.mp h5gz) h5g
        · exact h5u
      rcases h5u_sub with ⟨k, hk⟩
      have h25_diff : (25 : ℤ) ∣ (u₁ : ℤ) ^ 5 - (u₂ : ℤ) ^ 5 := by
        have hu1_eq : (u₁ : ℤ) = (u₂ : ℤ) + 5 * k := by linarith
        refine ⟨k * ((u₂ : ℤ) ^ 4 + 10 * k * (u₂ : ℤ) ^ 3 + 50 * k ^ 2 * (u₂ : ℤ) ^ 2 + 125 * k ^ 3 * (u₂ : ℤ) + 125 * k ^ 4), ?_⟩
        rw [hu1_eq]
        ring
      have h5_conic : (5 : ℤ) ∣ (u₁ : ℤ) * (X : ℤ) ^ 2 - (u₂ : ℤ) * (Y : ℤ) ^ 2 := by
        rcases h25_diff with ⟨m, hm⟩
        have : 5 * ((u₁ : ℤ) * (X : ℤ) ^ 2 - (u₂ : ℤ) * (Y : ℤ) ^ 2) = 5 * (5 * ((g : ℤ) ^ 4 * m)) := by
          rw [hconic_z, hm]
          ring
        exact ⟨(g : ℤ) ^ 4 * m, by omega⟩
      have h5_u1_xy : (5 : ℤ) ∣ (u₁ : ℤ) * ((X : ℤ) ^ 2 - (Y : ℤ) ^ 2) := by
        have heq_xy : (u₁ : ℤ) * ((X : ℤ) ^ 2 - (Y : ℤ) ^ 2) =
            ((u₁ : ℤ) * (X : ℤ) ^ 2 - (u₂ : ℤ) * (Y : ℤ) ^ 2) - ((u₁ : ℤ) - (u₂ : ℤ)) * (Y : ℤ) ^ 2 := by ring
        rw [heq_xy]
        exact dvd_sub h5_conic (dvd_mul_of_dvd_left ⟨k, hk⟩ _)
      have hnot5_u1 : ¬ (5 : ℤ) ∣ (u₁ : ℤ) := by
        intro h5u1z
        have h5u2z : (5 : ℤ) ∣ (u₂ : ℤ) := by
          have : (u₂ : ℤ) = (u₁ : ℤ) - 5 * k := by linarith
          rw [this]
          exact dvd_sub h5u1z ⟨k, rfl⟩
        have h5g_u : 5 ∣ Nat.gcd u₁ u₂ := Nat.dvd_gcd (Int.ofNat_dvd.mp h5u1z) (Int.ofNat_dvd.mp h5u2z)
        rw [hcop_u.gcd_eq_one] at h5g_u
        omega
      have h5_xy : (5 : ℤ) ∣ (X : ℤ) ^ 2 - (Y : ℤ) ^ 2 :=
        (hp5.dvd_or_dvd h5_u1_xy).resolve_left hnot5_u1
      exact ⟨h5g, ⟨k, hk⟩, h5_xy⟩
  exact ⟨h2u1, h2u2, h5u1, h5u2, hdich⟩

lemma c8_toy_fiber_no_sol_3_2_and_5_3 {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (hprim : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    let g := Nat.gcd (a + b) (c + d)
    ¬ ((a + b) / g = 3 ∧ (c + d) / g = 2) ∧
    ¬ ((a + b) / g = 5 ∧ (c + d) / g = 3) := by
  intro g
  rcases c8_fiber_two_five_adic_rigidity hca hab hbd hprim heq with ⟨_, h2u2, h5u1, _, _⟩
  constructor
  · rintro ⟨_, hu2⟩
    rw [hu2] at h2u2
    have h16 : 16 ∣ 2 := h2u2 (by decide)
    omega
  · rintro ⟨hu1, _⟩
    rw [hu1] at h5u1
    have h125 : 125 ∣ 5 := h5u1 (by decide)
    omega

lemma c8_cyclotomic_five_prime_factor {a b : ℤ} {p : ℕ} (hp : Nat.Prime p)
    (hcop : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b))
    (hdvd : (p : ℤ) ∣ a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) :
    p = 5 ∨ p % 10 = 1 := by
  by_cases hp5 : p = 5
  · exact Or.inl hp5
  right
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have hodd : a % 2 = 1 ∨ b % 2 = 1 := by omega
    have h1 := c6_cyclotomic_five_odd hodd
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro hb
    have hpb : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
    have hpa4 : (p : ℤ) ∣ a ^ 4 := by
      have hsub : (p : ℤ) ∣ b * (-a ^ 3 + a ^ 2 * b - a * b ^ 2 + b ^ 3) := dvd_mul_of_dvd_left hpb _
      have heq : a ^ 4 = (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) - b * (-a ^ 3 + a ^ 2 * b - a * b ^ 2 + b ^ 3) := by ring
      rw [heq]
      exact dvd_sub hdvd hsub
    have hpa : (p : ℤ) ∣ a := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpa4
    exact hcop ⟨hpa, hpb⟩
  set x : ZMod p := -(a : ZMod p) * (b : ZMod p)⁻¹
  have hxb : x * (b : ZMod p) + (a : ZMod p) = 0 := by
    dsimp only [x]
    rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]
    exact neg_add_cancel (a : ZMod p)
  have hphi0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) * (b : ZMod p) ^ 4 = 0 := by
    rw [c7_ring_cyclotomic_five_sub (a : ZMod p) (b : ZMod p) x hxb]
    have hcast : ((a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at hcast
    exact hcast
  have hxpoly : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 = 0 :=
    (mul_eq_zero.mp hphi0).resolve_right (pow_ne_zero 4 hb0)
  have hx5 : x ^ 5 = 1 := by
    have h1 : x ^ 5 - 1 = (x - 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by ring
    rw [hxpoly, mul_zero] at h1
    exact sub_eq_zero.mp h1
  have hx1 : x ≠ 1 := by
    intro h1
    rw [h1] at hxpoly
    have h5 : ((5 : ℕ) : ZMod p) = 0 := by
      rw [← hxpoly]
      norm_num
    have hp_dvd5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h5
    have hp_eq5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp_dvd5
    exact hp5 hp_eq5
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx5
    norm_num at hx5
  let u : (ZMod p)ˣ := Units.mk0 x hx0
  have hu5 : u ^ 5 = 1 := by
    apply Units.ext
    dsimp only [u]
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact hx5
  have hu1 : u ≠ 1 := by
    intro h
    apply hx1
    have hval := congrArg Units.val h
    dsimp only [u] at hval
    rwa [Units.val_mk0, Units.val_one] at hval
  have hord : orderOf u = 5 := by
    have hd : orderOf u ∣ 5 := orderOf_dvd_of_pow_eq_one hu5
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h1 | h5
    · exact absurd (orderOf_eq_one_iff.mp h1) hu1
    · exact h5
  have hdvd_card : 5 ∣ p - 1 := by
    have hcard := orderOf_dvd_card (x := u)
    rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hcard
    exact hcard
  omega

lemma c8_fiber_lower_bound_u {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (hprim : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    let g := Nat.gcd (a + b) (c + d)
    let u₁ := (a + b) / g
    let u₂ := (c + d) / g
    u₁ ^ 5 < 16 * u₂ ^ 5 ∧ 7 ≤ u₂ ∧ 9 ≤ u₁ := by
  intro g u₁ u₂
  rcases c8_conic_and_quartic_fiber hca hab hbd heq with ⟨_, hu_lt, _, _⟩
  rcases c8_fiber_two_five_adic_rigidity hca hab hbd hprim heq with ⟨h2u1, h2u2, h5u1, h5u2, _⟩
  have hu_lt' : u₂ < u₁ := hu_lt
  have h2u1' : 2 ∣ u₁ → 16 ∣ u₁ := h2u1
  have h2u2' : 2 ∣ u₂ → 16 ∣ u₂ := h2u2
  have h5u1' : 5 ∣ u₁ → 125 ∣ u₁ := h5u1
  have h5u2' : 5 ∣ u₂ → 125 ∣ u₂ := h5u2
  have hg1 : g * u₁ = a + b := Nat.mul_div_cancel' (Nat.gcd_dvd_left (a + b) (c + d))
  have hg2 : g * u₂ = c + d := Nat.mul_div_cancel' (Nat.gcd_dvd_right (a + b) (c + d))
  have hu5 : u₁ ^ 5 < 16 * u₂ ^ 5 := by
    have hlt := c7_sum_pow_five_lt_16 hab heq
    rw [← hg1, ← hg2, mul_pow, mul_pow] at hlt
    have hlt' : g ^ 5 * u₁ ^ 5 < g ^ 5 * (16 * u₂ ^ 5) := by
      have hmul : 16 * (g ^ 5 * u₂ ^ 5) = g ^ 5 * (16 * u₂ ^ 5) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt'
  have hu2_pos : 0 < u₂ := by
    rcases Nat.eq_zero_or_pos u₂ with hu20 | hu2p
    · rw [hu20, mul_zero] at hg2
      omega
    · exact hu2p
  have hu2_ge7 : 7 ≤ u₂ := by
    by_contra hlt7
    have hcases : u₂ = 1 ∨ u₂ = 2 ∨ u₂ = 3 ∨ u₂ = 4 ∨ u₂ = 5 ∨ u₂ = 6 := by omega
    rcases hcases with h | h | h | h | h | h
    · rw [h] at hu5 hu_lt'
      have : 2 ^ 5 ≤ u₁ ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    · rw [h] at h2u2'
      have h16 : 16 ∣ 2 := h2u2' (by decide)
      omega
    · rw [h] at hu5 hu_lt'
      have hu1_le5 : u₁ ≤ 5 := by
        by_contra hgt5
        have : 6 ^ 5 ≤ u₁ ^ 5 := Nat.pow_le_pow_left (by omega) 5
        omega
      have hc1 : u₁ = 4 ∨ u₁ = 5 := by omega
      rcases hc1 with h1 | h1
      · rw [h1] at h2u1'
        have h16 : 16 ∣ 4 := h2u1' (by decide)
        omega
      · rw [h1] at h5u1'
        have h125 : 125 ∣ 5 := h5u1' (by decide)
        omega
    · rw [h] at h2u2'
      have h16 : 16 ∣ 4 := h2u2' (by decide)
      omega
    · rw [h] at h5u2'
      have h125 : 125 ∣ 5 := h5u2' (by decide)
      omega
    · rw [h] at h2u2'
      have h16 : 16 ∣ 6 := h2u2' (by decide)
      omega
  have hu1_ge9 : 9 ≤ u₁ := by
    by_contra hlt9
    have hu1_eq8 : u₁ = 8 := by omega
    rw [hu1_eq8] at h2u1'
    have h16 : 16 ∣ 8 := h2u1' (by decide)
    omega
  exact ⟨hu5, hu2_ge7, hu1_ge9⟩

lemma c8_distinct_sums_of_no_fiber_solution
    (h_no_fiber : ∀ a b c d : ℕ,
      c < a → a < b → b < d →
      67 ≤ b → 76 ≤ d →
      Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
      a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 →
      let g := Nat.gcd (a + b) (c + d)
      let u₁ := (a + b) / g
      let u₂ := (c + d) / g
      let X := a ^ 2 + b ^ 2
      let Y := c ^ 2 + d ^ 2
      let t₂ := d - c
      0 < g → 7 ≤ u₂ → 9 ≤ u₁ → u₂ < u₁ → u₁ ^ 5 < 16 * u₂ ^ 5 →
      5 * u₁ * X ^ 2 + g ^ 4 * u₂ ^ 5 = 5 * u₂ * Y ^ 2 + g ^ 4 * u₁ ^ 5 →
      20 * u₁ * X ^ 2 = 5 * u₂ * t₂ ^ 4 + 10 * g ^ 2 * u₂ ^ 3 * t₂ ^ 2 + g ^ 4 * (4 * u₁ ^ 5 + u₂ ^ 5) →
      (2 ∣ u₁ → 16 ∣ u₁) → (2 ∣ u₂ → 16 ∣ u₂) →
      (5 ∣ u₁ → 125 ∣ u₁) → (5 ∣ u₂ → 125 ∣ u₂) →
      False) :
    ∀ a b c d : ℕ, a < b → c < d → a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → a = c ∧ b = d := by
  intro a b c d hab hcd heq
  rcases c1_eq_or_interleave hab hcd heq with h | ⟨hca, hab', hbd⟩ | ⟨hac, hcd', hdb⟩
  · exact h
  · exfalso
    rcases c2_primitive_reduction hca hab' hbd heq with ⟨a', b', c', d', hca', hab'', hbd', heq', hprim'⟩
    have hb67 := c6_lower_bound_b_gt_66 hca' hab'' hbd' heq'
    have hd76 := c6_lower_bound_d_gt_75 hca' hab'' hbd' heq'
    rcases c8_conic_and_quartic_fiber hca' hab'' hbd' heq' with ⟨hg_pos, hu_lt, hconic, hquartic⟩
    rcases c8_fiber_two_five_adic_rigidity hca' hab'' hbd' hprim' heq' with ⟨h2u1, h2u2, h5u1, h5u2, _⟩
    rcases c8_fiber_lower_bound_u hca' hab'' hbd' hprim' heq' with ⟨hu5, hu2_ge7, hu1_ge9⟩
    exact h_no_fiber a' b' c' d' hca' hab'' hbd' hb67 hd76 hprim' heq'
      hg_pos hu2_ge7 hu1_ge9 hu_lt hu5 hconic hquartic h2u1 h2u2 h5u1 h5u2
  · exfalso
    rcases c2_primitive_reduction hac hcd' hdb heq.symm with ⟨a', b', c', d', hca', hab'', hbd', heq', hprim'⟩
    have hb67 := c6_lower_bound_b_gt_66 hca' hab'' hbd' heq'
    have hd76 := c6_lower_bound_d_gt_75 hca' hab'' hbd' heq'
    rcases c8_conic_and_quartic_fiber hca' hab'' hbd' heq' with ⟨hg_pos, hu_lt, hconic, hquartic⟩
    rcases c8_fiber_two_five_adic_rigidity hca' hab'' hbd' hprim' heq' with ⟨h2u1, h2u2, h5u1, h5u2, _⟩
    rcases c8_fiber_lower_bound_u hca' hab'' hbd' hprim' heq' with ⟨hu5, hu2_ge7, hu1_ge9⟩
    exact h_no_fiber a' b' c' d' hca' hab'' hbd' hb67 hd76 hprim' heq'
      hg_pos hu2_ge7 hu1_ge9 hu_lt hu5 hconic hquartic h2u1 h2u2 h5u1 h5u2

lemma c4_int_sum_pow_five_factorization_p {x y : ℤ} {p : ℕ}
    (hp : Nat.Prime p) (hp5 : p ≠ 5) (hp10 : p % 10 ≠ 1)
    (hxy : x + y ≠ 0) :
    (x ^ 5 + y ^ 5).natAbs.factorization p =
      (x + y).natAbs.factorization p + 4 * (Int.gcd x y).factorization p := by
  set h : ℕ := Int.gcd x y with hh_def
  have hh_ne : h ≠ 0 := by
    intro h0
    have hxy0 := Int.gcd_eq_zero_iff.mp (hh_def ▸ h0)
    omega
  obtain ⟨x₀, hx₀⟩ := Int.gcd_dvd_left (a := x) (b := y)
  obtain ⟨y₀, hy₀⟩ := Int.gcd_dvd_right (a := x) (b := y)
  rw [← hh_def] at hx₀ hy₀
  have hcop_nat : Int.gcd x₀ y₀ = 1 := by
    have hmul : h * Int.gcd x₀ y₀ = h := by
      have h1 : Int.gcd ((h : ℤ) * x₀) ((h : ℤ) * y₀) = h * Int.gcd x₀ y₀ := by
        simpa [Int.natAbs_natCast] using Int.gcd_mul_left (h : ℤ) x₀ y₀
      rw [← hx₀, ← hy₀] at h1
      exact h1.symm.trans hh_def.symm
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hh_ne) (by simpa using hmul)
  have hcop : ¬ ((p : ℤ) ∣ x₀ ∧ (p : ℤ) ∣ y₀) := by
    rintro ⟨hpx, hpy⟩
    have hdvd : p ∣ Int.gcd x₀ y₀ := Int.dvd_gcd hpx hpy
    rw [hcop_nat] at hdvd
    exact hp.not_dvd_one hdvd
  set Q : ℤ := x₀ ^ 4 - x₀ ^ 3 * y₀ + x₀ ^ 2 * y₀ ^ 2 - x₀ * y₀ ^ 3 + y₀ ^ 4
  have hQ_pos : 0 < Q := by
    have h4Q : 4 * Q = (2 * x₀ ^ 2 - x₀ * y₀) ^ 2 + (x₀ * y₀ - 2 * y₀ ^ 2) ^ 2 + 2 * (x₀ * y₀) ^ 2 := by
      dsimp only [Q]; ring
    by_contra hle
    have hA : 2 * x₀ ^ 2 - x₀ * y₀ = 0 := by
      nlinarith [sq_nonneg (2 * x₀ ^ 2 - x₀ * y₀), sq_nonneg (x₀ * y₀ - 2 * y₀ ^ 2),
                 sq_nonneg (x₀ * y₀)]
    have hB : x₀ * y₀ - 2 * y₀ ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * x₀ ^ 2 - x₀ * y₀), sq_nonneg (x₀ * y₀ - 2 * y₀ ^ 2),
                 sq_nonneg (x₀ * y₀)]
    have hC : x₀ * y₀ = 0 := by
      nlinarith [sq_nonneg (2 * x₀ ^ 2 - x₀ * y₀), sq_nonneg (x₀ * y₀ - 2 * y₀ ^ 2),
                 sq_nonneg (x₀ * y₀)]
    have hx₀_eq : x₀ = 0 := by nlinarith
    have hy₀_eq : y₀ = 0 := by nlinarith
    rw [hx₀_eq, mul_zero] at hx₀
    rw [hy₀_eq, mul_zero] at hy₀
    omega
  have hQ_ne : Q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hQ_pos)
  have hp_not_Q : ¬ (p ∣ Q.natAbs) := by
    intro hdvd
    have hdvdZ : (p : ℤ) ∣ Q := Int.natCast_dvd.mpr hdvd
    rcases c8_cyclotomic_five_prime_factor hp hcop hdvdZ with rfl | h10
    · exact hp5 rfl
    · exact hp10 h10
  have hfac : x ^ 5 + y ^ 5 = (x + y) * (h : ℤ) ^ 4 * Q := by
    rw [hx₀, hy₀]; dsimp only [Q]; ring
  have habs : (x ^ 5 + y ^ 5).natAbs = (x + y).natAbs * h ^ 4 * Q.natAbs := by
    rw [hfac, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hxy_ne : (x + y).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hxy
  have hh4_ne : h ^ 4 ≠ 0 := pow_ne_zero 4 hh_ne
  rw [habs, Nat.factorization_mul (mul_ne_zero hxy_ne hh4_ne) hQ_ne,
      Nat.factorization_mul hxy_ne hh4_ne, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hQ0 : Q.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_not_Q
  omega

lemma c4_int_sum_pow_five_padic_rigidity {x y z w : ℤ} {p : ℕ}
    (hp : Nat.Prime p) (hp5 : p ≠ 5) (hp10 : p % 10 ≠ 1)
    (hxy : x + y ≠ 0) (hzw : z + w ≠ 0)
    (hprim : Nat.gcd (Int.gcd x y) (Int.gcd z w) = 1)
    (heq : x ^ 5 + y ^ 5 = z ^ 5 + w ^ 5) :
    let g := Nat.gcd (x + y).natAbs (z + w).natAbs
    let u₁ := (x + y).natAbs / g
    let u₂ := (z + w).natAbs / g
    (p ∣ u₁ → p ^ 4 ∣ u₁ ∧ 4 ∣ u₁.factorization p) ∧
    (p ∣ u₂ → p ^ 4 ∣ u₂ ∧ 4 ∣ u₂.factorization p) := by
  intro g u₁ u₂
  have hxy_ne : (x + y).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hxy
  have hzw_ne : (z + w).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hzw
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hxy_ne)
  have hg_ne : g ≠ 0 := ne_of_gt hg_pos
  have hgu₁ : g * u₁ = (x + y).natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgu₂ : g * u₂ = (z + w).natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu₁_ne : u₁ ≠ 0 := fun h0 => hxy_ne (by rw [← hgu₁, h0, mul_zero])
  have hu₂_ne : u₂ ≠ 0 := fun h0 => hzw_ne (by rw [← hgu₂, h0, mul_zero])
  have hcop_u : Nat.gcd u₁ u₂ = 1 := by
    have hmul : g * Nat.gcd u₁ u₂ = g := by
      rw [← Nat.gcd_mul_left, hgu₁, hgu₂]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  have hfac_eq :
      (x + y).natAbs.factorization p + 4 * (Int.gcd x y).factorization p =
      (z + w).natAbs.factorization p + 4 * (Int.gcd z w).factorization p := by
    have h1 := c4_int_sum_pow_five_factorization_p hp hp5 hp10 hxy
    have h2 := c4_int_sum_pow_five_factorization_p hp hp5 hp10 hzw
    rw [heq] at h1
    omega
  have hfac_xy : (x + y).natAbs.factorization p = g.factorization p + u₁.factorization p := by
    rw [← hgu₁, Nat.factorization_mul hg_ne hu₁_ne, Finsupp.coe_add, Pi.add_apply]
  have hfac_zw : (z + w).natAbs.factorization p = g.factorization p + u₂.factorization p := by
    rw [← hgu₂, Nat.factorization_mul hg_ne hu₂_ne, Finsupp.coe_add, Pi.add_apply]
  have hu_eq :
      u₁.factorization p + 4 * (Int.gcd x y).factorization p =
      u₂.factorization p + 4 * (Int.gcd z w).factorization p := by
    omega
  have hcop_h_zero : (Int.gcd x y).factorization p = 0 ∨ (Int.gcd z w).factorization p = 0 := by
    by_contra h
    have h1 : (Int.gcd x y).factorization p ≠ 0 := fun h0 => h (Or.inl h0)
    have h2 : (Int.gcd z w).factorization p ≠ 0 := fun h0 => h (Or.inr h0)
    have hd1 : p ∣ Int.gcd x y := Nat.dvd_of_factorization_pos h1
    have hd2 : p ∣ Int.gcd z w := Nat.dvd_of_factorization_pos h2
    have hdg : p ∣ Nat.gcd (Int.gcd x y) (Int.gcd z w) := Nat.dvd_gcd hd1 hd2
    rw [hprim] at hdg
    exact hp.not_dvd_one hdg
  have hcop_u_zero : u₁.factorization p = 0 ∨ u₂.factorization p = 0 := by
    by_contra h
    have h1 : u₁.factorization p ≠ 0 := fun h0 => h (Or.inl h0)
    have h2 : u₂.factorization p ≠ 0 := fun h0 => h (Or.inr h0)
    have hd1 : p ∣ u₁ := Nat.dvd_of_factorization_pos h1
    have hd2 : p ∣ u₂ := Nat.dvd_of_factorization_pos h2
    have hdg : p ∣ Nat.gcd u₁ u₂ := Nat.dvd_gcd hd1 hd2
    rw [hcop_u] at hdg
    exact hp.not_dvd_one hdg
  constructor
  · intro hpu₁
    have hpos1 : 1 ≤ u₁.factorization p :=
      (hp.pow_dvd_iff_le_factorization hu₁_ne).mp (by simpa using hpu₁)
    have hu₂0 : u₂.factorization p = 0 := by omega
    have hh₁0 : (Int.gcd x y).factorization p = 0 := by omega
    have h4le : 4 ≤ u₁.factorization p := by omega
    have h4dvd : 4 ∣ u₁.factorization p := ⟨(Int.gcd z w).factorization p, by omega⟩
    exact ⟨(hp.pow_dvd_iff_le_factorization hu₁_ne).mpr h4le, h4dvd⟩
  · intro hpu₂
    have hpos2 : 1 ≤ u₂.factorization p :=
      (hp.pow_dvd_iff_le_factorization hu₂_ne).mp (by simpa using hpu₂)
    have hu₁0 : u₁.factorization p = 0 := by omega
    have hh₂0 : (Int.gcd z w).factorization p = 0 := by omega
    have h4le : 4 ≤ u₂.factorization p := by omega
    have h4dvd : 4 ∣ u₂.factorization p := ⟨(Int.gcd x y).factorization p, by omega⟩
    exact ⟨(hp.pow_dvd_iff_le_factorization hu₂_ne).mpr h4le, h4dvd⟩

lemma c4_pow_five_mod_thirty (n : ℕ) : n ^ 5 % 30 = n % 30 := by
  have h2 : (n ^ 5) % 2 = n % 2 := by
    have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h <;> rw [h]
  have h3 : (n ^ 5) % 3 = n % 3 := by
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h | h <;> rw [h]
  have h5 : (n ^ 5) % 5 = n % 5 := by
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h | h | h | h <;> rw [h]
  omega

lemma c4_triple_axis_factorization_and_gap {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (hprim : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    let Δ := (a + b) - (c + d)
    0 < Δ ∧ 30 ∣ Δ ∧
    (a - c = (d - b) + Δ) ∧ (b - c = (d - a) + Δ) ∧
    (d - b) * (d ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) =
      (a - c) * (a ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) ∧
    (d - a) * (d ^ 4 + d ^ 3 * a + d ^ 2 * a ^ 2 + d * a ^ 3 + a ^ 4) =
      (b - c) * (b ^ 4 + b ^ 3 * c + b ^ 2 * c ^ 2 + b * c ^ 3 + c ^ 4) ∧
    Nat.gcd (Nat.gcd a c) (Nat.gcd d b) = 1 ∧
    Nat.gcd (Nat.gcd b c) (Nat.gcd d a) = 1 := by
  intro Δ
  have hlt_sum : c + d < a + b := by
    have hc := c8_conic_and_quartic_fiber hca hab hbd heq
    have hg_pos : 0 < (a + b).gcd (c + d) := hc.1
    have hu_lt : (c + d) / (a + b).gcd (c + d) < (a + b) / (a + b).gcd (c + d) := hc.2.1
    have hmul1 : (a + b).gcd (c + d) * ((a + b) / (a + b).gcd (c + d)) = a + b :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hmul2 : (a + b).gcd (c + d) * ((c + d) / (a + b).gcd (c + d)) = c + d :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hlt := Nat.mul_lt_mul_of_pos_left hu_lt hg_pos
    omega
  have hΔ_pos : 0 < Δ := by omega
  have h30 : 30 ∣ Δ := by
    have hmod : (a ^ 5 + b ^ 5) % 30 = (c ^ 5 + d ^ 5) % 30 := congrArg (· % 30) heq
    have ha := c4_pow_five_mod_thirty a
    have hb := c4_pow_five_mod_thirty b
    have hc := c4_pow_five_mod_thirty c
    have hd := c4_pow_five_mod_thirty d
    omega
  have heqZ : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 + (d : ℤ) ^ 5 := by exact_mod_cast heq
  have hfac1 :
      (d - b) * (d ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) =
      (a - c) * (a ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) := by
    zify [le_of_lt hbd, le_of_lt hca]
    nlinarith [heqZ]
  have hfac2 :
      (d - a) * (d ^ 4 + d ^ 3 * a + d ^ 2 * a ^ 2 + d * a ^ 3 + a ^ 4) =
      (b - c) * (b ^ 4 + b ^ 3 * c + b ^ 2 * c ^ 2 + b * c ^ 3 + c ^ 4) := by
    zify [le_of_lt (lt_trans hab hbd), le_of_lt (lt_trans hca hab)]
    nlinarith [heqZ]
  have hgcd1 : Nat.gcd (Nat.gcd a c) (Nat.gcd d b) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hprim]
    rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    exact ⟨⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
            (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)⟩,
           ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
            (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)⟩⟩
  have hgcd2 : Nat.gcd (Nat.gcd b c) (Nat.gcd d a) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hprim]
    rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    exact ⟨⟨(Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _),
            (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)⟩,
           ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
            (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)⟩⟩
  exact ⟨hΔ_pos, h30, by omega, by omega, hfac1, hfac2, hgcd1, hgcd2⟩

def c5_zphi_norm (x y : ℤ) : ℤ := x ^ 2 + x * y - y ^ 2

def c5_zphi_mul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

def c5_zphi_unit_pow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => c5_zphi_mul (1, 1) (c5_zphi_unit_pow n)

def c5_zphi_unit_inv_pow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => c5_zphi_mul (2, -1) (c5_zphi_unit_inv_pow n)

def c5_zphi_conj (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, -p.2)

lemma c5_zphi_norm_and_symmetric_identities (a b : ℤ) (p q : ℤ × ℤ) :
    c5_zphi_norm (c5_zphi_mul p q).1 (c5_zphi_mul p q).2 =
      c5_zphi_norm p.1 p.2 * c5_zphi_norm q.1 q.2 ∧
    a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 =
      c5_zphi_norm (a ^ 2 + b ^ 2) (-a * b) ∧
    a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 =
      c5_zphi_norm (a ^ 2 + b ^ 2) (a * b) ∧
    4 * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) =
      5 * (a ^ 2 + b ^ 2) ^ 2 - (a + b) ^ 4 ∧
    4 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) =
      5 * (a ^ 2 + b ^ 2) ^ 2 - (a - b) ^ 4 := by
  refine ⟨?_, ?_, ?_, by ring, by ring⟩ <;> simp only [c5_zphi_norm, c5_zphi_mul] <;> ring

lemma c5_zphi_conj_properties (p q : ℤ × ℤ) :
    c5_zphi_conj (c5_zphi_conj p) = p ∧
    c5_zphi_norm (c5_zphi_conj p).1 (c5_zphi_conj p).2 = c5_zphi_norm p.1 p.2 ∧
    c5_zphi_mul p (c5_zphi_conj p) = (c5_zphi_norm p.1 p.2, 0) ∧
    c5_zphi_conj (c5_zphi_mul p q) = c5_zphi_mul (c5_zphi_conj p) (c5_zphi_conj q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Prod.ext <;> simp only [c5_zphi_conj] <;> ring
  · simp only [c5_zphi_conj, c5_zphi_norm]; ring
  · apply Prod.ext <;> simp only [c5_zphi_conj, c5_zphi_mul, c5_zphi_norm] <;> ring
  · apply Prod.ext <;> simp only [c5_zphi_conj, c5_zphi_mul] <;> ring

lemma c5_power_sum_and_product_monotonicity {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    c + d < a + b ∧ c ^ 2 + d ^ 2 < a ^ 2 + b ^ 2 ∧ c * d < a * b ∧ b - a < d - c := by
  have hdiff : b - a < d - c := by omega
  have hprod : c * d < a * b := by
    have ha5 : c ^ 5 < a ^ 5 := Nat.pow_lt_pow_left hca (by omega)
    have hb5 : a ^ 5 < b ^ 5 := Nat.pow_lt_pow_left hab (by omega)
    have hd5 : b ^ 5 < d ^ 5 := Nat.pow_lt_pow_left hbd (by omega)
    have h4 : 4 * (c * d) ^ 5 < 4 * (a * b) ^ 5 := by
      zify at heq ha5 hb5 hd5 ⊢
      have hab5 : 4 * ((a : ℤ) * b) ^ 5 =
          ((a : ℤ) ^ 5 + b ^ 5) ^ 2 - ((b : ℤ) ^ 5 - a ^ 5) ^ 2 := by ring
      have hcd5 : 4 * ((c : ℤ) * d) ^ 5 =
          ((c : ℤ) ^ 5 + d ^ 5) ^ 2 - ((d : ℤ) ^ 5 - c ^ 5) ^ 2 := by ring
      have hsqeq : ((a : ℤ) ^ 5 + b ^ 5) ^ 2 = ((c : ℤ) ^ 5 + d ^ 5) ^ 2 := by rw [heq]
      nlinarith
    by_contra hlt
    have hle : a * b ≤ c * d := Nat.le_of_not_lt hlt
    have hpow : (a * b) ^ 5 ≤ (c * d) ^ 5 := Nat.pow_le_pow_left hle 5
    omega
  have hsq : c ^ 2 + d ^ 2 < a ^ 2 + b ^ 2 := by
    let Φ : ℤ → ℤ → ℤ := fun x y => x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4
    have hmono : ∀ x₁ x₂ y : ℤ, 0 ≤ x₁ → x₁ < x₂ → 0 ≤ y → 0 < x₁ + y →
        Φ x₁ y * (x₂ + y) < Φ x₂ y * (x₁ + y) := by
      intro x₁ x₂ y hx₁ hlt hy hpos
      have hid : Φ x₂ y * (x₁ + y) - Φ x₁ y * (x₂ + y) =
          (x₂ - x₁) * ((x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2) * (x₁ + y) * (x₂ + y) +
            y ^ 2 * (x₁ * x₂ + x₁ * y + x₂ * y)) := by
        dsimp only [Φ]; ring
      have hq : 0 < x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2 := by nlinarith
      have hx2y : 0 < x₂ + y := by linarith
      have ht1 : 0 < (x₂ ^ 2 + x₂ * x₁ + x₁ ^ 2) * (x₁ + y) * (x₂ + y) := by positivity
      have hxy : 0 ≤ x₁ * x₂ + x₁ * y + x₂ * y := by nlinarith
      have ht2 : 0 ≤ y ^ 2 * (x₁ * x₂ + x₁ * y + x₂ * y) := by positivity
      nlinarith
    have h1 : Φ (a : ℤ) (c : ℤ) * ((d : ℤ) + c) < Φ (d : ℤ) (c : ℤ) * ((a : ℤ) + c) :=
      hmono a d c (by positivity) (by omega) (by positivity) (by omega)
    have h2 : Φ (c : ℤ) (d : ℤ) * ((b : ℤ) + d) < Φ (b : ℤ) (d : ℤ) * ((c : ℤ) + d) :=
      hmono c b d (by positivity) (by omega) (by positivity) (by omega)
    have hsym1 : Φ (c : ℤ) (d : ℤ) = Φ (d : ℤ) (c : ℤ) := by dsimp only [Φ]; ring
    have hsym2 : Φ (b : ℤ) (d : ℤ) = Φ (d : ℤ) (b : ℤ) := by dsimp only [Φ]; ring
    rw [hsym1, hsym2] at h2
    have hchain : Φ (a : ℤ) (c : ℤ) * ((d : ℤ) + b) < Φ (d : ℤ) (b : ℤ) * ((a : ℤ) + c) := by
      have hdc : (0 : ℤ) < (d : ℤ) + c := by omega
      have hdb : (0 : ℤ) < (d : ℤ) + b := by omega
      have hac : (0 : ℤ) < (a : ℤ) + c := by omega
      have hm1 : Φ (a : ℤ) (c : ℤ) * ((d : ℤ) + c) * ((d : ℤ) + b) <
          Φ (d : ℤ) (c : ℤ) * ((a : ℤ) + c) * ((d : ℤ) + b) :=
        mul_lt_mul_of_pos_right h1 hdb
      have hm2 : Φ (d : ℤ) (c : ℤ) * ((b : ℤ) + d) * ((a : ℤ) + c) <
          Φ (d : ℤ) (b : ℤ) * ((c : ℤ) + d) * ((a : ℤ) + c) :=
        mul_lt_mul_of_pos_right h2 hac
      nlinarith
    have hfac : ((d : ℤ) - b) * Φ (d : ℤ) (b : ℤ) = ((a : ℤ) - c) * Φ (a : ℤ) (c : ℤ) := by
      dsimp only [Φ]
      have heqZ : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 + (d : ℤ) ^ 5 := by exact_mod_cast heq
      linarith [show ((d : ℤ) - b) * (d ^ 4 + d ^ 3 * b + d ^ 2 * b ^ 2 + d * b ^ 3 + b ^ 4) =
          (d : ℤ) ^ 5 - b ^ 5 by ring,
        show ((a : ℤ) - c) * (a ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4) =
          (a : ℤ) ^ 5 - c ^ 5 by ring]
    have hΦac : 0 < Φ (a : ℤ) (c : ℤ) := by
      dsimp only [Φ]
      have ha' : (0 : ℤ) < a := by omega
      have hc' : (0 : ℤ) ≤ c := by omega
      positivity
    have hsqZ : ((d : ℤ) - b) * ((d : ℤ) + b) < ((a : ℤ) - c) * ((a : ℤ) + c) := by
      have hdb' : (0 : ℤ) < (d : ℤ) - b := by omega
      have hmul : ((d : ℤ) - b) * (Φ (a : ℤ) (c : ℤ) * ((d : ℤ) + b)) <
          ((d : ℤ) - b) * (Φ (d : ℤ) (b : ℤ) * ((a : ℤ) + c)) :=
        mul_lt_mul_of_pos_left hchain hdb'
      have hlhs : ((d : ℤ) - b) * (Φ (a : ℤ) (c : ℤ) * ((d : ℤ) + b)) =
          Φ (a : ℤ) (c : ℤ) * (((d : ℤ) - b) * ((d : ℤ) + b)) := by ring
      have hrhs : ((d : ℤ) - b) * (Φ (d : ℤ) (b : ℤ) * ((a : ℤ) + c)) =
          Φ (a : ℤ) (c : ℤ) * (((a : ℤ) - c) * ((a : ℤ) + c)) := by
        calc ((d : ℤ) - b) * (Φ (d : ℤ) (b : ℤ) * ((a : ℤ) + c))
            = (((d : ℤ) - b) * Φ (d : ℤ) (b : ℤ)) * ((a : ℤ) + c) := by ring
          _ = (((a : ℤ) - c) * Φ (a : ℤ) (c : ℤ)) * ((a : ℤ) + c) := by rw [hfac]
          _ = Φ (a : ℤ) (c : ℤ) * (((a : ℤ) - c) * ((a : ℤ) + c)) := by ring
      rw [hlhs, hrhs] at hmul
      nlinarith
    zify
    nlinarith
  have hsum : c + d < a + b := by
    nlinarith
  exact ⟨hsum, hsq, hprod, hdiff⟩

lemma c5_zphi_quintic_squeezing {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    let Q₁ : ℤ := (a : ℤ) ^ 2 + (b : ℤ) ^ 2
    let P₁ : ℤ := (a : ℤ) * (b : ℤ)
    let Q₂ : ℤ := (c : ℤ) ^ 2 + (d : ℤ) ^ 2
    let P₂ : ℤ := (c : ℤ) * (d : ℤ)
    2 * P₁ < Q₁ ∧ 2 * P₂ < Q₂ ∧ P₂ * Q₁ < P₁ * Q₂ ∧
    c5_zphi_norm Q₁ (-P₁) < c5_zphi_norm Q₂ (-P₂) := by
  intro Q₁ P₁ Q₂ P₂
  have hW₁ : 2 * P₁ < Q₁ := by
    have : ((b : ℤ) - a) ^ 2 > 0 := by nlinarith
    dsimp only [Q₁, P₁]; nlinarith
  have hW₂ : 2 * P₂ < Q₂ := by
    have : ((d : ℤ) - c) ^ 2 > 0 := by nlinarith
    dsimp only [Q₂, P₂]; nlinarith
  have hratio : P₂ * Q₁ < P₁ * Q₂ := by
    have hid : P₁ * Q₂ - P₂ * Q₁ = ((b : ℤ) * d - a * c) * ((a : ℤ) * d - b * c) := by
      dsimp only [Q₁, P₁, Q₂, P₂]; ring
    have h1 : (a : ℤ) * c < (b : ℤ) * d := by nlinarith
    have h2 : (b : ℤ) * c < (a : ℤ) * d := by nlinarith
    nlinarith
  have hnorm : c5_zphi_norm Q₁ (-P₁) < c5_zphi_norm Q₂ (-P₂) := by
    have hmon := c5_power_sum_and_product_monotonicity hca hab hbd heq
    have hsumZ : (c : ℤ) + d < (a : ℤ) + b := by exact_mod_cast hmon.1
    have hN1 : c5_zphi_norm Q₁ (-P₁) =
        (a : ℤ) ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 := by
      dsimp only [Q₁, P₁, c5_zphi_norm]; ring
    have hN2 : c5_zphi_norm Q₂ (-P₂) =
        (c : ℤ) ^ 4 - c ^ 3 * d + c ^ 2 * d ^ 2 - c * d ^ 3 + d ^ 4 := by
      dsimp only [Q₂, P₂, c5_zphi_norm]; ring
    have hfac : ((a : ℤ) + b) * c5_zphi_norm Q₁ (-P₁) =
        ((c : ℤ) + d) * c5_zphi_norm Q₂ (-P₂) := by
      rw [hN1, hN2]
      have heqZ : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 + (d : ℤ) ^ 5 := by exact_mod_cast heq
      linarith [show ((a : ℤ) + b) * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) =
          (a : ℤ) ^ 5 + b ^ 5 by ring,
        show ((c : ℤ) + d) * (c ^ 4 - c ^ 3 * d + c ^ 2 * d ^ 2 - c * d ^ 3 + d ^ 4) =
          (c : ℤ) ^ 5 + d ^ 5 by ring]
    have hN1pos : 0 < c5_zphi_norm Q₁ (-P₁) := by
      dsimp only [c5_zphi_norm]
      have hP1nn : 0 ≤ P₁ := by dsimp only [P₁]; positivity
      nlinarith
    have hcdpos : (0 : ℤ) < (c : ℤ) + d := by omega
    nlinarith
  exact ⟨hW₁, hW₂, hratio, hnorm⟩

lemma c5_toy_zphi_unit_cone_uniqueness {Q₁ P₁ Q₂ P₂ : ℤ}
    (hP₁ : 0 < P₁) (hW₁ : 2 * P₁ < Q₁) (hP₂ : 0 < P₂) (hW₂ : 2 * P₂ < Q₂) :
    (∀ n : ℕ, c5_zphi_mul (c5_zphi_unit_pow n) (Q₂, -P₂) = (Q₁, -P₁) →
      n = 0 ∧ Q₁ = Q₂ ∧ P₁ = P₂) ∧
    (∀ n : ℕ, c5_zphi_mul (c5_zphi_unit_inv_pow n) (Q₂, -P₂) = (Q₁, -P₁) →
      n = 0 ∧ Q₁ = Q₂ ∧ P₁ = P₂) := by
  have hmul_assoc : ∀ p q r : ℤ × ℤ,
      c5_zphi_mul (c5_zphi_mul p q) r = c5_zphi_mul p (c5_zphi_mul q r) := by
    intro p q r; apply Prod.ext <;> simp only [c5_zphi_mul] <;> ring
  have hpos_pow : ∀ m : ℕ,
      let z := c5_zphi_mul (c5_zphi_unit_pow (m + 1)) (Q₂, -P₂)
      0 < z.1 ∧ 0 < z.2 := by
    intro m
    induction m with
    | zero =>
      simp only [c5_zphi_unit_pow, c5_zphi_mul]
      constructor <;> omega
    | succ k ih =>
      dsimp only at ih ⊢
      have hstep : c5_zphi_mul (c5_zphi_unit_pow (k + 2)) (Q₂, -P₂) =
          c5_zphi_mul (1, 1) (c5_zphi_mul (c5_zphi_unit_pow (k + 1)) (Q₂, -P₂)) := by
        simpa only [c5_zphi_unit_pow] using
          hmul_assoc (1, 1) (c5_zphi_unit_pow (k + 1)) (Q₂, -P₂)
      rw [hstep]
      generalize c5_zphi_mul (c5_zphi_unit_pow (k + 1)) (Q₂, -P₂) = prev at ih ⊢
      simp only [c5_zphi_mul]
      constructor <;> omega
  have hinv_pow : ∀ m : ℕ,
      let w := c5_zphi_mul (c5_zphi_unit_inv_pow (m + 1)) (Q₂, -P₂)
      0 < w.1 ∧ w.1 + 2 * w.2 < 0 := by
    intro m
    induction m with
    | zero =>
      simp only [c5_zphi_unit_inv_pow, c5_zphi_mul]
      constructor <;> omega
    | succ k ih =>
      dsimp only at ih ⊢
      have hstep : c5_zphi_mul (c5_zphi_unit_inv_pow (k + 2)) (Q₂, -P₂) =
          c5_zphi_mul (2, -1) (c5_zphi_mul (c5_zphi_unit_inv_pow (k + 1)) (Q₂, -P₂)) := by
        simpa only [c5_zphi_unit_inv_pow] using
          hmul_assoc (2, -1) (c5_zphi_unit_inv_pow (k + 1)) (Q₂, -P₂)
      rw [hstep]
      generalize c5_zphi_mul (c5_zphi_unit_inv_pow (k + 1)) (Q₂, -P₂) = prev at ih ⊢
      simp only [c5_zphi_mul]
      constructor <;> omega
  constructor
  · intro n hn
    cases n with
    | zero =>
      simp only [c5_zphi_unit_pow, c5_zphi_mul] at hn
      have h1 : Q₂ = Q₁ := by
        have := congrArg Prod.fst hn; dsimp at this; omega
      have h2 : -P₂ = -P₁ := by
        have := congrArg Prod.snd hn; dsimp at this; omega
      exact ⟨rfl, h1.symm, by omega⟩
    | succ m =>
      have hpos := (hpos_pow m).2
      rw [hn] at hpos
      dsimp at hpos
      omega
  · intro n hn
    cases n with
    | zero =>
      simp only [c5_zphi_unit_inv_pow, c5_zphi_mul] at hn
      have h1 : Q₂ = Q₁ := by
        have := congrArg Prod.fst hn; dsimp at this; omega
      have h2 : -P₂ = -P₁ := by
        have := congrArg Prod.snd hn; dsimp at this; omega
      exact ⟨rfl, h1.symm, by omega⟩
    | succ m =>
      have hinv := (hinv_pow m).2
      rw [hn] at hinv
      dsimp at hinv
      omega

lemma c5_zphi_diff_axis_unit_cone_uniqueness {Q₁ P₁ Q₂ P₂ : ℤ}
    (hP₁ : 0 ≤ P₁) (hW₁ : 2 * P₁ < Q₁) (hP₂ : 0 ≤ P₂) (hW₂ : 2 * P₂ < Q₂) :
    (∀ n : ℕ, c5_zphi_mul (c5_zphi_unit_pow n) (Q₂, P₂) = (Q₁, P₁) →
      n = 0 ∧ Q₁ = Q₂ ∧ P₁ = P₂) ∧
    (∀ n : ℕ, c5_zphi_mul (c5_zphi_unit_inv_pow n) (Q₂, P₂) = (Q₁, P₁) →
      n = 0 ∧ Q₁ = Q₂ ∧ P₁ = P₂) := by
  have hmul_assoc : ∀ p q r : ℤ × ℤ,
      c5_zphi_mul (c5_zphi_mul p q) r = c5_zphi_mul p (c5_zphi_mul q r) := by
    intro p q r; apply Prod.ext <;> simp only [c5_zphi_mul] <;> ring
  have hpos_pow : ∀ m : ℕ,
      let z := c5_zphi_mul (c5_zphi_unit_pow (m + 1)) (Q₂, P₂)
      0 < z.1 ∧ z.1 < 2 * z.2 := by
    intro m
    induction m with
    | zero =>
      simp only [c5_zphi_unit_pow, c5_zphi_mul]
      constructor <;> omega
    | succ k ih =>
      dsimp only at ih ⊢
      have hstep : c5_zphi_mul (c5_zphi_unit_pow (k + 2)) (Q₂, P₂) =
          c5_zphi_mul (1, 1) (c5_zphi_mul (c5_zphi_unit_pow (k + 1)) (Q₂, P₂)) := by
        simpa only [c5_zphi_unit_pow] using
          hmul_assoc (1, 1) (c5_zphi_unit_pow (k + 1)) (Q₂, P₂)
      rw [hstep]
      generalize c5_zphi_mul (c5_zphi_unit_pow (k + 1)) (Q₂, P₂) = prev at ih ⊢
      simp only [c5_zphi_mul]
      constructor <;> omega
  have hinv_pow : ∀ m : ℕ,
      let w := c5_zphi_mul (c5_zphi_unit_inv_pow (m + 1)) (Q₂, P₂)
      w.2 < 0 ∧ 0 < w.1 + w.2 := by
    intro m
    induction m with
    | zero =>
      simp only [c5_zphi_unit_inv_pow, c5_zphi_mul]
      constructor <;> omega
    | succ k ih =>
      dsimp only at ih ⊢
      have hstep : c5_zphi_mul (c5_zphi_unit_inv_pow (k + 2)) (Q₂, P₂) =
          c5_zphi_mul (2, -1) (c5_zphi_mul (c5_zphi_unit_inv_pow (k + 1)) (Q₂, P₂)) := by
        simpa only [c5_zphi_unit_inv_pow] using
          hmul_assoc (2, -1) (c5_zphi_unit_inv_pow (k + 1)) (Q₂, P₂)
      rw [hstep]
      generalize c5_zphi_mul (c5_zphi_unit_inv_pow (k + 1)) (Q₂, P₂) = prev at ih ⊢
      simp only [c5_zphi_mul]
      constructor <;> omega
  constructor
  · intro n hn
    cases n with
    | zero =>
      simp only [c5_zphi_unit_pow, c5_zphi_mul] at hn
      have h1 : Q₂ = Q₁ := by
        have := congrArg Prod.fst hn; dsimp at this; omega
      have h2 : P₂ = P₁ := by
        have := congrArg Prod.snd hn; dsimp at this; omega
      exact ⟨rfl, h1.symm, h2.symm⟩
    | succ m =>
      have hpos := (hpos_pow m).2
      rw [hn] at hpos
      dsimp at hpos
      omega
  · intro n hn
    cases n with
    | zero =>
      simp only [c5_zphi_unit_inv_pow, c5_zphi_mul] at hn
      have h1 : Q₂ = Q₁ := by
        have := congrArg Prod.fst hn; dsimp at this; omega
      have h2 : P₂ = P₁ := by
        have := congrArg Prod.snd hn; dsimp at this; omega
      exact ⟨rfl, h1.symm, h2.symm⟩
    | succ m =>
      have hinv := (hinv_pow m).1
      rw [hn] at hinv
      dsimp at hinv
      omega

lemma c5_zphi_cone_norm_bounds {Q P : ℤ} (hP : 0 ≤ P) (hW : 2 * P < Q) :
    Q ^ 2 < 4 * c5_zphi_norm Q (-P) ∧
    c5_zphi_norm Q (-P) ≤ Q ^ 2 ∧
    Q ^ 2 ≤ c5_zphi_norm Q P ∧
    4 * c5_zphi_norm Q P < 5 * Q ^ 2 := by
  have h1 : 4 * c5_zphi_norm Q (-P) - Q ^ 2 = (3 * Q + 2 * P) * (Q - 2 * P) := by
    simp only [c5_zphi_norm]; ring
  have h2 : Q ^ 2 - c5_zphi_norm Q (-P) = P * (Q + P) := by
    simp only [c5_zphi_norm]; ring
  have h3 : c5_zphi_norm Q P - Q ^ 2 = P * (Q - P) := by
    simp only [c5_zphi_norm]; ring
  have h4 : 5 * Q ^ 2 - 4 * c5_zphi_norm Q P = (Q - 2 * P) ^ 2 := by
    simp only [c5_zphi_norm]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma c5_triple_axis_zphi_norm_coupling {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    ((a : ℤ) + b) * c5_zphi_norm ((a : ℤ) ^ 2 + b ^ 2) (-((a : ℤ) * b)) =
      ((c : ℤ) + d) * c5_zphi_norm ((c : ℤ) ^ 2 + d ^ 2) (-((c : ℤ) * d)) ∧
    ((a : ℤ) - c) * c5_zphi_norm ((a : ℤ) ^ 2 + c ^ 2) ((a : ℤ) * c) =
      ((d : ℤ) - b) * c5_zphi_norm ((d : ℤ) ^ 2 + b ^ 2) ((d : ℤ) * b) ∧
    ((b : ℤ) - c) * c5_zphi_norm ((b : ℤ) ^ 2 + c ^ 2) ((b : ℤ) * c) =
      ((d : ℤ) - a) * c5_zphi_norm ((d : ℤ) ^ 2 + a ^ 2) ((d : ℤ) * a) ∧
    c5_zphi_norm ((a : ℤ) ^ 2 + b ^ 2) (-((a : ℤ) * b)) <
      c5_zphi_norm ((c : ℤ) ^ 2 + d ^ 2) (-((c : ℤ) * d)) ∧
    c5_zphi_norm ((a : ℤ) ^ 2 + c ^ 2) ((a : ℤ) * c) <
      c5_zphi_norm ((d : ℤ) ^ 2 + b ^ 2) ((d : ℤ) * b) ∧
    c5_zphi_norm ((b : ℤ) ^ 2 + c ^ 2) ((b : ℤ) * c) <
      c5_zphi_norm ((d : ℤ) ^ 2 + a ^ 2) ((d : ℤ) * a) := by
  have heqZ : (a : ℤ) ^ 5 + (b : ℤ) ^ 5 = (c : ℤ) ^ 5 + (d : ℤ) ^ 5 := by exact_mod_cast heq
  have hax1 : ((a : ℤ) + b) * c5_zphi_norm ((a : ℤ) ^ 2 + b ^ 2) (-((a : ℤ) * b)) =
      ((c : ℤ) + d) * c5_zphi_norm ((c : ℤ) ^ 2 + d ^ 2) (-((c : ℤ) * d)) := by
    simp only [c5_zphi_norm]; linarith [
      show ((a : ℤ) + b) * (((a : ℤ) ^ 2 + b ^ 2) ^ 2 + ((a : ℤ) ^ 2 + b ^ 2) * -((a : ℤ) * b) -
        (-((a : ℤ) * b)) ^ 2) = (a : ℤ) ^ 5 + b ^ 5 by ring,
      show ((c : ℤ) + d) * (((c : ℤ) ^ 2 + d ^ 2) ^ 2 + ((c : ℤ) ^ 2 + d ^ 2) * -((c : ℤ) * d) -
        (-((c : ℤ) * d)) ^ 2) = (c : ℤ) ^ 5 + d ^ 5 by ring]
  have hax2 : ((a : ℤ) - c) * c5_zphi_norm ((a : ℤ) ^ 2 + c ^ 2) ((a : ℤ) * c) =
      ((d : ℤ) - b) * c5_zphi_norm ((d : ℤ) ^ 2 + b ^ 2) ((d : ℤ) * b) := by
    simp only [c5_zphi_norm]; linarith [
      show ((a : ℤ) - c) * (((a : ℤ) ^ 2 + c ^ 2) ^ 2 + ((a : ℤ) ^ 2 + c ^ 2) * ((a : ℤ) * c) -
        ((a : ℤ) * c) ^ 2) = (a : ℤ) ^ 5 - c ^ 5 by ring,
      show ((d : ℤ) - b) * (((d : ℤ) ^ 2 + b ^ 2) ^ 2 + ((d : ℤ) ^ 2 + b ^ 2) * ((d : ℤ) * b) -
        ((d : ℤ) * b) ^ 2) = (d : ℤ) ^ 5 - b ^ 5 by ring]
  have hax3 : ((b : ℤ) - c) * c5_zphi_norm ((b : ℤ) ^ 2 + c ^ 2) ((b : ℤ) * c) =
      ((d : ℤ) - a) * c5_zphi_norm ((d : ℤ) ^ 2 + a ^ 2) ((d : ℤ) * a) := by
    simp only [c5_zphi_norm]; linarith [
      show ((b : ℤ) - c) * (((b : ℤ) ^ 2 + c ^ 2) ^ 2 + ((b : ℤ) ^ 2 + c ^ 2) * ((b : ℤ) * c) -
        ((b : ℤ) * c) ^ 2) = (b : ℤ) ^ 5 - c ^ 5 by ring,
      show ((d : ℤ) - a) * (((d : ℤ) ^ 2 + a ^ 2) ^ 2 + ((d : ℤ) ^ 2 + a ^ 2) * ((d : ℤ) * a) -
        ((d : ℤ) * a) ^ 2) = (d : ℤ) ^ 5 - a ^ 5 by ring]
  have hmon := c5_power_sum_and_product_monotonicity hca hab hbd heq
  have hsumZ : (c : ℤ) + d < (a : ℤ) + b := by exact_mod_cast hmon.1
  have hsqz := c5_zphi_quintic_squeezing hca hab hbd heq
  have hN_ac_pos : 0 < c5_zphi_norm ((a : ℤ) ^ 2 + c ^ 2) ((a : ℤ) * c) := by
    have hid : c5_zphi_norm ((a : ℤ) ^ 2 + c ^ 2) ((a : ℤ) * c) =
        (a : ℤ) ^ 4 + a ^ 3 * c + a ^ 2 * c ^ 2 + a * c ^ 3 + c ^ 4 := by
      simp only [c5_zphi_norm]; ring
    rw [hid]
    have ha' : (0 : ℤ) < a := by omega
    have hc' : (0 : ℤ) ≤ c := by omega
    positivity
  have hN_bc_pos : 0 < c5_zphi_norm ((b : ℤ) ^ 2 + c ^ 2) ((b : ℤ) * c) := by
    have hid : c5_zphi_norm ((b : ℤ) ^ 2 + c ^ 2) ((b : ℤ) * c) =
        (b : ℤ) ^ 4 + b ^ 3 * c + b ^ 2 * c ^ 2 + b * c ^ 3 + c ^ 4 := by
      simp only [c5_zphi_norm]; ring
    rw [hid]
    have hb' : (0 : ℤ) < b := by omega
    have hc' : (0 : ℤ) ≤ c := by omega
    positivity
  have hlt2 : c5_zphi_norm ((a : ℤ) ^ 2 + c ^ 2) ((a : ℤ) * c) <
      c5_zphi_norm ((d : ℤ) ^ 2 + b ^ 2) ((d : ℤ) * b) := by
    have hdb : (0 : ℤ) < (d : ℤ) - b := by omega
    nlinarith
  have hlt3 : c5_zphi_norm ((b : ℤ) ^ 2 + c ^ 2) ((b : ℤ) * c) <
      c5_zphi_norm ((d : ℤ) ^ 2 + a ^ 2) ((d : ℤ) * a) := by
    have hda : (0 : ℤ) < (d : ℤ) - a := by omega
    nlinarith
  exact ⟨hax1, hax2, hax3, hsqz.2.2.2, hlt2, hlt3⟩

lemma c5_zphi_unit_norm_and_inverse (n : ℕ) :
    c5_zphi_norm (c5_zphi_unit_pow n).1 (c5_zphi_unit_pow n).2 = 1 ∧
    c5_zphi_norm (c5_zphi_unit_inv_pow n).1 (c5_zphi_unit_inv_pow n).2 = 1 ∧
    c5_zphi_mul (c5_zphi_unit_pow n) (c5_zphi_unit_inv_pow n) = (1, 0) ∧
    c5_zphi_mul (c5_zphi_unit_inv_pow n) (c5_zphi_unit_pow n) = (1, 0) := by
  have hmul_comm : ∀ p q : ℤ × ℤ, c5_zphi_mul p q = c5_zphi_mul q p := by
    intro p q; apply Prod.ext <;> simp only [c5_zphi_mul] <;> ring
  have hmul_assoc : ∀ p q r : ℤ × ℤ,
      c5_zphi_mul (c5_zphi_mul p q) r = c5_zphi_mul p (c5_zphi_mul q r) := by
    intro p q r; apply Prod.ext <;> simp only [c5_zphi_mul] <;> ring
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [c5_zphi_unit_pow, c5_zphi_unit_inv_pow, c5_zphi_norm, c5_zphi_mul] <;> norm_num
  | succ k ih =>
    rcases ih with ⟨hn1, hn2, hinv1, _⟩
    have h1 : c5_zphi_norm (c5_zphi_unit_pow (k + 1)).1 (c5_zphi_unit_pow (k + 1)).2 = 1 := by
      simp only [c5_zphi_unit_pow]
      rw [(c5_zphi_norm_and_symmetric_identities 0 0 (1, 1) (c5_zphi_unit_pow k)).1, hn1]
      simp only [c5_zphi_norm]; norm_num
    have h2 : c5_zphi_norm (c5_zphi_unit_inv_pow (k + 1)).1 (c5_zphi_unit_inv_pow (k + 1)).2 = 1 := by
      simp only [c5_zphi_unit_inv_pow]
      rw [(c5_zphi_norm_and_symmetric_identities 0 0 (2, -1) (c5_zphi_unit_inv_pow k)).1, hn2]
      simp only [c5_zphi_norm]; norm_num
    have h3 : c5_zphi_mul (c5_zphi_unit_pow (k + 1)) (c5_zphi_unit_inv_pow (k + 1)) = (1, 0) := by
      simp only [c5_zphi_unit_pow, c5_zphi_unit_inv_pow]
      calc c5_zphi_mul (c5_zphi_mul (1, 1) (c5_zphi_unit_pow k))
              (c5_zphi_mul (2, -1) (c5_zphi_unit_inv_pow k))
          = c5_zphi_mul (c5_zphi_mul (1, 1) (2, -1))
              (c5_zphi_mul (c5_zphi_unit_pow k) (c5_zphi_unit_inv_pow k)) := by
            rw [hmul_assoc, ← hmul_assoc (c5_zphi_unit_pow k), hmul_comm (c5_zphi_unit_pow k) (2, -1),
              hmul_assoc (2, -1), ← hmul_assoc (1, 1)]
        _ = c5_zphi_mul (1, 0) (1, 0) := by
            rw [hinv1]; congr 1
        _ = (1, 0) := by simp only [c5_zphi_mul]; norm_num
    exact ⟨h1, h2, h3, by rw [hmul_comm, h3]⟩

lemma c5_zphi_global_quartic_gap_and_divisibility {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    let Q₁ : ℤ := (a : ℤ) ^ 2 + (b : ℤ) ^ 2
    let Q₂ : ℤ := (c : ℤ) ^ 2 + (d : ℤ) ^ 2
    let S₁ : ℤ := (a : ℤ) + b
    let S₂ : ℤ := (c : ℤ) + d
    let g : ℕ := Nat.gcd (a + b) (c + d)
    let u₁ : ℕ := (a + b) / g
    let u₂ : ℕ := (c + d) / g
    5 * (Q₁ ^ 2 - Q₂ ^ 2) < S₁ ^ 4 - S₂ ^ 4 ∧
    (u₁ : ℤ) ∣ c5_zphi_norm Q₂ (-((c : ℤ) * d)) ∧
    (u₂ : ℤ) ∣ c5_zphi_norm Q₁ (-((a : ℤ) * b)) := by
  intro Q₁ Q₂ S₁ S₂ g u₁ u₂
  have hsqz := c5_zphi_quintic_squeezing hca hab hbd heq
  have hnorm_lt : c5_zphi_norm Q₁ (-((a : ℤ) * b)) < c5_zphi_norm Q₂ (-((c : ℤ) * d)) := hsqz.2.2.2
  have h41 : 4 * c5_zphi_norm Q₁ (-((a : ℤ) * b)) = 5 * Q₁ ^ 2 - S₁ ^ 4 := by
    dsimp only [Q₁, S₁, c5_zphi_norm]; ring
  have h42 : 4 * c5_zphi_norm Q₂ (-((c : ℤ) * d)) = 5 * Q₂ ^ 2 - S₂ ^ 4 := by
    dsimp only [Q₂, S₂, c5_zphi_norm]; ring
  have hgap : 5 * (Q₁ ^ 2 - Q₂ ^ 2) < S₁ ^ 4 - S₂ ^ 4 := by linarith
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left (c + d) (by omega)
  have hu1 : g * u₁ = a + b := Nat.mul_div_cancel' (Nat.gcd_dvd_left (a + b) (c + d))
  have hu2 : g * u₂ = c + d := Nat.mul_div_cancel' (Nat.gcd_dvd_right (a + b) (c + d))
  have hax := (c5_triple_axis_zphi_norm_coupling hca hab hbd heq).1
  have hbal : (u₁ : ℤ) * c5_zphi_norm Q₁ (-((a : ℤ) * b)) =
      (u₂ : ℤ) * c5_zphi_norm Q₂ (-((c : ℤ) * d)) := by
    have hu1Z : (g : ℤ) * u₁ = (a : ℤ) + b := by exact_mod_cast hu1
    have hu2Z : (g : ℤ) * u₂ = (c : ℤ) + d := by exact_mod_cast hu2
    have hgZ : (0 : ℤ) < g := by exact_mod_cast hgpos
    have hmul : (g : ℤ) * ((u₁ : ℤ) * c5_zphi_norm Q₁ (-((a : ℤ) * b))) =
        (g : ℤ) * ((u₂ : ℤ) * c5_zphi_norm Q₂ (-((c : ℤ) * d))) := by
      calc (g : ℤ) * ((u₁ : ℤ) * c5_zphi_norm Q₁ (-((a : ℤ) * b)))
          = ((g : ℤ) * u₁) * c5_zphi_norm Q₁ (-((a : ℤ) * b)) := by ring
        _ = ((a : ℤ) + b) * c5_zphi_norm Q₁ (-((a : ℤ) * b)) := by rw [hu1Z]
        _ = ((c : ℤ) + d) * c5_zphi_norm Q₂ (-((c : ℤ) * d)) := hax
        _ = ((g : ℤ) * u₂) * c5_zphi_norm Q₂ (-((c : ℤ) * d)) := by rw [hu2Z]
        _ = (g : ℤ) * ((u₂ : ℤ) * c5_zphi_norm Q₂ (-((c : ℤ) * d))) := by ring
    exact mul_left_cancel₀ (ne_of_gt hgZ) hmul
  have hcop : IsCoprime (u₁ : ℤ) (u₂ : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hgpos)
  have hdvd1 : (u₁ : ℤ) ∣ c5_zphi_norm Q₂ (-((c : ℤ) * d)) :=
    hcop.dvd_of_dvd_mul_left ⟨c5_zphi_norm Q₁ (-((a : ℤ) * b)), hbal.symm⟩
  have hdvd2 : (u₂ : ℤ) ∣ c5_zphi_norm Q₁ (-((a : ℤ) * b)) :=
    hcop.symm.dvd_of_dvd_mul_left ⟨c5_zphi_norm Q₂ (-((c : ℤ) * d)), hbal⟩
  exact ⟨hgap, hdvd1, hdvd2⟩

lemma c5_triple_axis_zphi_coprime_divisibility {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    let g₂ : ℕ := Nat.gcd (a - c) (d - b)
    let g₃ : ℕ := Nat.gcd (b - c) (d - a)
    (((a - c) / g₂ : ℕ) : ℤ) ∣ c5_zphi_norm ((d : ℤ) ^ 2 + b ^ 2) ((d : ℤ) * b) ∧
    (((d - b) / g₂ : ℕ) : ℤ) ∣ c5_zphi_norm ((a : ℤ) ^ 2 + c ^ 2) ((a : ℤ) * c) ∧
    (((b - c) / g₃ : ℕ) : ℤ) ∣ c5_zphi_norm ((d : ℤ) ^ 2 + a ^ 2) ((d : ℤ) * a) ∧
    (((d - a) / g₃ : ℕ) : ℤ) ∣ c5_zphi_norm ((b : ℤ) ^ 2 + c ^ 2) ((b : ℤ) * c) := by
  intro g₂ g₃
  have hcoup := c5_triple_axis_zphi_norm_coupling hca hab hbd heq
  have hdiv_cancel : ∀ (x y : ℕ) (Nx Ny : ℤ), 0 < x →
      (x : ℤ) * Nx = (y : ℤ) * Ny →
      (((x / Nat.gcd x y : ℕ) : ℤ) ∣ Ny ∧ ((y / Nat.gcd x y : ℕ) : ℤ) ∣ Nx) := by
    intro x y Nx Ny hx hxy
    set g := Nat.gcd x y
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left y hx
    have hx' : (g : ℤ) * ((x / g : ℕ) : ℤ) = (x : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have hy' : (g : ℤ) * ((y / g : ℕ) : ℤ) = (y : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have hbal : ((x / g : ℕ) : ℤ) * Nx = ((y / g : ℕ) : ℤ) * Ny := by
      have hgZ : (0 : ℤ) < g := by exact_mod_cast hgpos
      have hmul : (g : ℤ) * (((x / g : ℕ) : ℤ) * Nx) = (g : ℤ) * (((y / g : ℕ) : ℤ) * Ny) := by
        calc (g : ℤ) * (((x / g : ℕ) : ℤ) * Nx)
            = ((g : ℤ) * ((x / g : ℕ) : ℤ)) * Nx := by ring
          _ = (x : ℤ) * Nx := by rw [hx']
          _ = (y : ℤ) * Ny := hxy
          _ = ((g : ℤ) * ((y / g : ℕ) : ℤ)) * Ny := by rw [hy']
          _ = (g : ℤ) * (((y / g : ℕ) : ℤ) * Ny) := by ring
      exact mul_left_cancel₀ (ne_of_gt hgZ) hmul
    have hcop : IsCoprime ((x / g : ℕ) : ℤ) ((y / g : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hgpos)
    exact ⟨hcop.dvd_of_dvd_mul_left ⟨Nx, hbal.symm⟩, hcop.symm.dvd_of_dvd_mul_left ⟨Ny, hbal⟩⟩
  have hax2 : (((a - c : ℕ) : ℤ)) * c5_zphi_norm ((a : ℤ) ^ 2 + c ^ 2) ((a : ℤ) * c) =
      (((d - b : ℕ) : ℤ)) * c5_zphi_norm ((d : ℤ) ^ 2 + b ^ 2) ((d : ℤ) * b) := by
    have h1 : (((a - c : ℕ) : ℤ)) = (a : ℤ) - c := by omega
    have h2 : (((d - b : ℕ) : ℤ)) = (d : ℤ) - b := by omega
    rw [h1, h2]; exact hcoup.2.1
  have hax3 : (((b - c : ℕ) : ℤ)) * c5_zphi_norm ((b : ℤ) ^ 2 + c ^ 2) ((b : ℤ) * c) =
      (((d - a : ℕ) : ℤ)) * c5_zphi_norm ((d : ℤ) ^ 2 + a ^ 2) ((d : ℤ) * a) := by
    have h1 : (((b - c : ℕ) : ℤ)) = (b : ℤ) - c := by omega
    have h2 : (((d - a : ℕ) : ℤ)) = (d : ℤ) - a := by omega
    rw [h1, h2]; exact hcoup.2.2.1
  have h2 := hdiv_cancel (a - c) (d - b) _ _ (by omega) hax2
  have h3 := hdiv_cancel (b - c) (d - a) _ _ (by omega) hax3
  exact ⟨h2.1, h2.2, h3.1, h3.2⟩

lemma c5_zphi_quintic_norm_mod_twenty (a b : ℤ) :
    (¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) → ((4 : ℤ) ∣ a ∨ (4 : ℤ) ∣ b ∨ (2 : ℤ) ∣ a + b) →
      c5_zphi_norm (a ^ 2 + b ^ 2) (-a * b) % 4 = 1 ∧
      c5_zphi_norm (a ^ 2 + b ^ 2) (a * b) % 4 = 1) ∧
    (¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) → ¬ ((4 : ℤ) ∣ a ∨ (4 : ℤ) ∣ b ∨ (2 : ℤ) ∣ a + b) →
      c5_zphi_norm (a ^ 2 + b ^ 2) (-a * b) % 4 = 3 ∧
      c5_zphi_norm (a ^ 2 + b ^ 2) (a * b) % 4 = 3) ∧
    (¬ ((5 : ℤ) ∣ a + b) → c5_zphi_norm (a ^ 2 + b ^ 2) (-a * b) % 5 = 1) ∧
    (¬ ((5 : ℤ) ∣ a - b) → c5_zphi_norm (a ^ 2 + b ^ 2) (a * b) % 5 = 1) := by
  have hmod4_both : ∀ (hnot2 : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b)),
      (((4 : ℤ) ∣ a ∨ (4 : ℤ) ∣ b ∨ (2 : ℤ) ∣ a + b) →
        c5_zphi_norm (a ^ 2 + b ^ 2) (-a * b) % 4 = 1 ∧
        c5_zphi_norm (a ^ 2 + b ^ 2) (a * b) % 4 = 1) ∧
      (¬ ((4 : ℤ) ∣ a ∨ (4 : ℤ) ∣ b ∨ (2 : ℤ) ∣ a + b) →
        c5_zphi_norm (a ^ 2 + b ^ 2) (-a * b) % 4 = 3 ∧
        c5_zphi_norm (a ^ 2 + b ^ 2) (a * b) % 4 = 3) := by
    intro hnot2
    have h1 : c5_zphi_norm (a ^ 2 + b ^ 2) (-a * b) =
        a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 := by
      simp only [c5_zphi_norm]; ring
    have h2 : c5_zphi_norm (a ^ 2 + b ^ 2) (a * b) =
        a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 := by
      simp only [c5_zphi_norm]; ring
    rw [h1, h2]
    set r := a % 4
    set s := b % 4
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    have hcong1 : (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) % 4 =
        (r ^ 4 - r ^ 3 * s + r ^ 2 * s ^ 2 - r * s ^ 3 + s ^ 4) % 4 := by
      have ha' : a - r = 4 * (a / 4) := by omega
      have hb' : b - s = 4 * (b / 4) := by omega
      have hd : (4 : ℤ) ∣ (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) -
          (r ^ 4 - r ^ 3 * s + r ^ 2 * s ^ 2 - r * s ^ 3 + s ^ 4) := by
        refine ⟨(a / 4) * ((a + r) * (a ^ 2 + r ^ 2) - (a ^ 2 + a * r + r ^ 2) * b +
            (a + r) * b ^ 2 - b ^ 3) +
            (b / 4) * (-r ^ 3 + r ^ 2 * (b + s) - r * (b ^ 2 + b * s + s ^ 2) +
            (b + s) * (b ^ 2 + s ^ 2)), ?_⟩
        linear_combination (a ^ 3 + a ^ 2 * r + a * r ^ 2 + r ^ 3 - (a ^ 2 + a * r + r ^ 2) * b +
          (a + r) * b ^ 2 - b ^ 3) * ha' +
          (-r ^ 3 + r ^ 2 * (b + s) - r * (b ^ 2 + b * s + s ^ 2) +
            (b + s) * (b ^ 2 + s ^ 2)) * hb'
      omega
    have hcong2 : (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) % 4 =
        (r ^ 4 + r ^ 3 * s + r ^ 2 * s ^ 2 + r * s ^ 3 + s ^ 4) % 4 := by
      have ha' : a - r = 4 * (a / 4) := by omega
      have hb' : b - s = 4 * (b / 4) := by omega
      have hd : (4 : ℤ) ∣ (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) -
          (r ^ 4 + r ^ 3 * s + r ^ 2 * s ^ 2 + r * s ^ 3 + s ^ 4) := by
        refine ⟨(a / 4) * ((a + r) * (a ^ 2 + r ^ 2) + (a ^ 2 + a * r + r ^ 2) * b +
            (a + r) * b ^ 2 + b ^ 3) +
            (b / 4) * (r ^ 3 + r ^ 2 * (b + s) + r * (b ^ 2 + b * s + s ^ 2) +
            (b + s) * (b ^ 2 + s ^ 2)), ?_⟩
        linear_combination (a ^ 3 + a ^ 2 * r + a * r ^ 2 + r ^ 3 + (a ^ 2 + a * r + r ^ 2) * b +
          (a + r) * b ^ 2 + b ^ 3) * ha' +
          (r ^ 3 + r ^ 2 * (b + s) + r * (b ^ 2 + b * s + s ^ 2) +
            (b + s) * (b ^ 2 + s ^ 2)) * hb'
      omega
    rw [hcong1, hcong2]
    constructor
    · intro hcond
      rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs <;>
        (try (exfalso; omega)) <;>
        (rw [hr, hs]; constructor <;> norm_num)
    · intro hcond
      rcases hr with hr | hr | hr | hr <;> rcases hs with hs | hs | hs | hs <;>
        (try (exfalso; apply hcond; omega)) <;>
        (try (exfalso; omega)) <;>
        (rw [hr, hs]; constructor <;> norm_num)
  have hmod5_minus : ¬ ((5 : ℤ) ∣ a + b) → c5_zphi_norm (a ^ 2 + b ^ 2) (-a * b) % 5 = 1 := by
    intro h5
    have hid : 4 * c5_zphi_norm (a ^ 2 + b ^ 2) (-a * b) = 5 * (a ^ 2 + b ^ 2) ^ 2 - (a + b) ^ 4 := by
      simp only [c5_zphi_norm]; ring
    set r := (a + b) % 5
    have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    have hcong : ((a + b) ^ 4) % 5 = (r ^ 4) % 5 := by
      have ha' : (a + b) - r = 5 * ((a + b) / 5) := by omega
      have hd : (5 : ℤ) ∣ (a + b) ^ 4 - r ^ 4 :=
        ⟨((a + b) / 5) * ((a + b + r) * ((a + b) ^ 2 + r ^ 2)), by
          linear_combination ((a + b + r) * ((a + b) ^ 2 + r ^ 2)) * ha'⟩
      omega
    have hr4 : (r ^ 4) % 5 = 1 := by rcases hr with hr | hr | hr | hr <;> (rw [hr]; norm_num)
    omega
  have hmod5_plus : ¬ ((5 : ℤ) ∣ a - b) → c5_zphi_norm (a ^ 2 + b ^ 2) (a * b) % 5 = 1 := by
    intro h5
    have hid : 4 * c5_zphi_norm (a ^ 2 + b ^ 2) (a * b) = 5 * (a ^ 2 + b ^ 2) ^ 2 - (a - b) ^ 4 := by
      simp only [c5_zphi_norm]; ring
    set r := (a - b) % 5
    have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    have hcong : ((a - b) ^ 4) % 5 = (r ^ 4) % 5 := by
      have ha' : (a - b) - r = 5 * ((a - b) / 5) := by omega
      have hd : (5 : ℤ) ∣ (a - b) ^ 4 - r ^ 4 :=
        ⟨((a - b) / 5) * ((a - b + r) * ((a - b) ^ 2 + r ^ 2)), by
          linear_combination ((a - b + r) * ((a - b) ^ 2 + r ^ 2)) * ha'⟩
      omega
    have hr4 : (r ^ 4) % 5 = 1 := by rcases hr with hr | hr | hr | hr <;> (rw [hr]; norm_num)
    omega
  exact ⟨fun h1 h2 => (hmod4_both h1).1 h2, fun h1 h2 => (hmod4_both h1).2 h2, hmod5_minus, hmod5_plus⟩

lemma c5_zphi_quadratic_sandwich {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    c ^ 2 + d ^ 2 < a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 < 2 * (c ^ 2 + d ^ 2) := by
  have hmon := c5_power_sum_and_product_monotonicity hca hab hbd heq
  have hsqz := c5_zphi_quintic_squeezing hca hab hbd heq
  have hb1 := c5_zphi_cone_norm_bounds (by positivity : (0 : ℤ) ≤ (a : ℤ) * b) hsqz.1
  have hb2 := c5_zphi_cone_norm_bounds (by positivity : (0 : ℤ) ≤ (c : ℤ) * d) hsqz.2.1
  have hsq_lt : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) ^ 2 < 4 * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) ^ 2 := by
    linarith [hb1.1, hsqz.2.2.2, hb2.2.1]
  have hltZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 < 2 * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
    have hQ1 : (0 : ℤ) ≤ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by positivity
    have hQ2 : (0 : ℤ) ≤ (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by positivity
    nlinarith
  exact ⟨hmon.2.1, by exact_mod_cast hltZ⟩

lemma c5_zphi_linear_sum_and_fiber_ratio_bound {a b c d : ℕ}
    (hca : c < a) (hab : a < b) (hbd : b < d)
    (heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    let g : ℕ := Nat.gcd (a + b) (c + d)
    let u₁ : ℕ := (a + b) / g
    let u₂ : ℕ := (c + d) / g
    c + d < a + b ∧ a + b < 2 * (c + d) ∧ u₂ < u₁ ∧ u₁ < 2 * u₂ := by
  intro g u₁ u₂
  have hmon := c5_power_sum_and_product_monotonicity hca hab hbd heq
  have hsand := c5_zphi_quadratic_sandwich hca hab hbd heq
  have hsum_lt : a + b < 2 * (c + d) := by
    have hsand2 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 < 2 * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
      exact_mod_cast hsand.2
    have hba : (0 : ℤ) < ((b : ℤ) - a) ^ 2 := by
      have : (a : ℤ) < b := by exact_mod_cast hab
      nlinarith
    have hcd : (0 : ℤ) ≤ (c : ℤ) * d := by positivity
    have hsqZ : ((a : ℤ) + b) ^ 2 < (2 * ((c : ℤ) + d)) ^ 2 := by nlinarith
    have hsqN : (a + b) ^ 2 < (2 * (c + d)) ^ 2 := by exact_mod_cast hsqZ
    nlinarith
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left (c + d) (by omega)
  have hu1 : g * u₁ = a + b := Nat.mul_div_cancel' (Nat.gcd_dvd_left (a + b) (c + d))
  have hu2 : g * u₂ = c + d := Nat.mul_div_cancel' (Nat.gcd_dvd_right (a + b) (c + d))
  have hu_lt1 : u₂ < u₁ := by nlinarith
  have hu_lt2 : u₁ < 2 * u₂ := by nlinarith
  exact ⟨hmon.1, hsum_lt, hu_lt1, hu_lt2⟩
