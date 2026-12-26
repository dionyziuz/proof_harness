import Mathlib

/-!
# Public Number Theory Demo: Korselt's Criterion & Carmichael Numbers

A self-contained Lean 4 + Mathlib challenge demonstrating the `proof_harness`
autonomous proving loop, pre-Cycle-1 preflight gate, subgoal cache,
`EVOLVE-VALUE`, diversity branching, and automatic library tree-shaking.

Three targets are left with `sorry` for the autonomous prover to close:
1. `target_korselt_implies_carmichael`: Every composite Korselt number is a Carmichael number.
2. `target_carmichael_561`: 561 (= 3 * 11 * 17) is a Carmichael number.
3. `target_carmichael_odd`: Every Carmichael number is odd.
-/

/-- Korselt's arithmetic condition: `n > 1` is squarefree and `(p - 1) ∣ (n - 1)`
    for every prime divisor `p` of `n`. -/
def IsKorselt (n : ℕ) : Prop :=
  1 < n ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1)

/-- A Carmichael number is a composite integer `n > 1` satisfying Fermat's
    congruence `a ^ (n - 1) ≡ 1 [MOD n]` for every `a` coprime to `n`. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]

/-- Target 1 (Sufficiency direction of Korselt's Criterion):
    Every composite Korselt number is a Carmichael number. -/
theorem target_korselt_implies_carmichael (n : ℕ) (hn : IsKorselt n) (hcomp : ¬ n.Prime) :
    IsCarmichael n := by
  sorry

/-- Target 2 (Smallest Carmichael number):
    `561 = 3 * 11 * 17` is a Carmichael number. -/
theorem target_carmichael_561 : IsCarmichael 561 := by
  sorry

/-- Target 3 (Parity obstruction):
    Every Carmichael number is odd (since `a = n - 1` gives `(-1)^(n - 1) ≡ 1 [MOD n]`). -/
theorem target_carmichael_odd (n : ℕ) (hn : IsCarmichael n) : Odd n := by
  sorry
