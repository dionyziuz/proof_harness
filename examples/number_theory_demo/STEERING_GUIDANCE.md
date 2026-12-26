# Steering Guidance — Korselt's Criterion & Carmichael Numbers

## Active Priority Targets
1. `target_korselt_implies_carmichael` — Prove sufficiency via Fermat's Little Theorem (`Nat.ModEq.pow_card_sub_one_eq_one` or `ZMod.pow_card_sub_one_eq_one`) for each prime divisor `p ∣ n`, then lift from prime divisors to `n` using squarefreeness and the Chinese Remainder Theorem / pairwise coprime divisibility.
2. `target_carmichael_561` — Apply `target_korselt_implies_carmichael` to `561 = 3 * 11 * 17` after proving `IsKorselt 561` and `¬ Nat.Prime 561`.
3. `target_carmichael_odd` — Instantiate `a = n - 1` (which is coprime to `n` for `n > 1`). If `n` were even, `n - 1` would be odd, so `(n - 1) ^ (n - 1) ≡ -1 [MOD n]`, contradicting `≡ 1 [MOD n]` for `n > 2`; handle `n = 2` via `¬ Nat.Prime 2`.

## Proof Hygiene & Tactics
- Prefer clean, modular Mathlib lemmas in `Verified_Library.lean` so they can be reused across cycles and indexed by the subgoal cache.
- Keep helper lemmas focused (`<= 60` lines each); avoid `native_decide` or custom axioms.
- If a proof stalls for 3 consecutive cycles, allow diversity branching to propose an alternative algebraic route (e.g., working directly in `ZMod n` via `ZMod.chineseRemainder` vs. `Nat.ModEq` induction on `n.primeFactors`).
