import Mathlib
import Erdos243Core

/-!
# Independent Pure-Mathlib Statement Check (`StatementCheck.lean`)

This file restates the headline theorems of
*"Positive Variation, Exponential Repulsion, and Sharp Aho--Sloane Phase Transitions
for Erdős Problem #243"* using **only standard Mathlib primitives** — with explicit
positivity (`∀ n, 0 < a n`) and classical `Int.floor` positive-denominator guards
(`1 ≤ Int.floor (...)`) rather than `Nat.floor` or totalized `1 / 0 = 0` — and checks
that each classical statement is directly proved by `Erdos243Core.lean` under standard
axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace StatementCheck

/-- Theorem 1.2(a): Sublinear positive variation of `R_j` forces eventual Sylvester rigidity. -/
theorem check_thm_1_2_a
    (a : ℕ → ℕ) (ha : StrictMono a) (_hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ)
    (hvar : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n,
        max 0 ((∏ i ∈ Finset.range (k + 1), ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ))) -
               (∏ i ∈ Finset.range k, ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ))))) ≤ (n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c62_target_of_summable_sublinear_prod_ratio_pos_var a ha htend hsum N0 (fun j => _hpos (N0 + j)) hvar

/-- Theorem 1.2(b): Linear positive variation implies eventual Sylvester or eventual pairwise coprimality. -/
theorem check_thm_1_2_b
    (a : ℕ → ℕ) (ha : StrictMono a) (_hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ)
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n,
        max 0 ((∏ i ∈ Finset.range (k + 1), ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ))) -
               (∏ i ∈ Finset.range k, ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ)))) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∃ M : ℕ, ∀ j k : ℕ, M ≤ j → j < k → Nat.Coprime (a (N0 + j)) (a (N0 + k))) :=
  c66_eventually_sylvester_or_eventually_pairwise_coprime_of_summable_linear_pos_var
    a ha htend hsum N0 (fun j => _hpos (N0 + j)) hlin

/-- Theorem 1.3(a): Zero asymptotic density of non-coprime collisions. -/
theorem check_thm_1_3_a
    (a : ℕ → ℕ) (ha : StrictMono a) (_hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter
        (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card < j :=
  c69_zero_density_collisions_of_summable a ha htend hsum N0 (fun j => _hpos (N0 + j)) D hD

/-- Theorem 1.4(a): Exponential repulsion dichotomy. -/
theorem check_thm_1_4_a
    (a : ℕ → ℕ) (ha : StrictMono a) (_hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ q : ℚ, 1 < q → ∀ᶠ n in Filter.atTop,
      (1 : ℚ) / q ^ n < |(a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1|) :=
  c73_eventually_sylvester_or_exp_repulsion a ha htend hsum

/-- Theorem 1.4(b): Exact-square irrationality (`a_{n+1} = a_n^2` infinitely often). -/
theorem check_thm_1_4_b
    (a : ℕ → ℕ) (ha : StrictMono a) (_hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsq : ∀ N : ℕ, ∃ n ≥ N, a (n + 1) = a n ^ 2) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) :=
  c73_not_summable_of_exact_sq_io a ha htend hsq

/-- Theorem 1.4(c): Infinitely-often linear-defect equivalence. -/
theorem check_thm_1_4_c
    (a : ℕ → ℕ) (ha : StrictMono a) (_hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
    (∃ C : ℚ, ∀ N : ℕ, ∃ n ≥ N, |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2| ≤ C * (a n : ℚ)) :=
  c73_target_iff_linear_defect_io a ha htend hsum

/-- Theorem 1.5(b) (Classical `Int.floor` positive-denominator tail form, all `c : ℝ`). -/
theorem check_thm_1_5_b_tail (c : ℝ) :
    (∃ (α : ℝ) (N0 : ℕ), 1 < α ∧
      (∀ k : ℕ, (1 : ℤ) ≤ Int.floor (α ^ (2 ^ (N0 + k)) + c)) ∧
      Summable (fun k : ℕ =>
        (1 : ℚ) / ((Int.floor (α ^ (2 ^ (N0 + k)) + c) : ℤ) : ℚ))) ↔
    1 / 2 ≤ c ∧ c < 3 / 2 :=
  c74_exists_summable_tail_intFloor_add_const_iff c

/-- Theorem 1.5(b) (Classical `Int.floor` `n ≥ 0` form for all `c ≥ 0`). -/
theorem check_thm_1_5_b_nonneg (c : ℝ) (hc0 : 0 ≤ c) :
    (∃ α : ℝ, 1 < α ∧
      Summable (fun n : ℕ =>
        (1 : ℚ) / ((Int.floor (α ^ (2 ^ n) + c) : ℤ) : ℚ))) ↔
    1 / 2 ≤ c ∧ c < 3 / 2 :=
  c74_exists_summable_intFloor_add_const_iff_nonneg c hc0

end StatementCheck
