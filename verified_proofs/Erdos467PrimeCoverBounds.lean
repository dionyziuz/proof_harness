import Mathlib

/-!
# Erdős Problem #467 — Prime Congruence Cover Bounds & Sieve/Rankin Library

Standalone, Mathlib-only Lean 4 formalization of **102 kernel-verified declarations**
(`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
discovered during the autonomous `proof_harness` campaign on **Erdős Problem #467**
(Erdős–Graham 1980, p. 93).

## Key Verified Results Included
- **Covering & Greedy API:** `c1_greedy_residue_step`, `c1_iterated_greedy_exp_bound`,
  `c1_cover_of_uncovered_le_remaining_primes`, `c1_congruenceCover_of_disjoint_covers`,
  `c4_sequential_greedy_prod_bound`, `c4_sequential_greedy_real_bound`.
- **Chung–Erdős & Multi-Hit Combinatorics:** `c4_chung_erdos_residue_cover_bound`,
  `c4_chung_erdos_large_primes_bound`, `c3_toy_concentrated_fiber_beats_greedy`,
  `c4_toy_multi_hit_beats_greedy_and_mopping`, `c4_exists_multi_hit_residue_of_divisible_pairs`.
- **Small-x Necessary Conditions & Obstructions:** `c1_double_cover_necessary_sum_bound`,
  `c1_no_double_cover_of_sum_lt`, `c1_no_double_cover_at_100`.
- **Rankin Smooth-Number & Chebyshev Bounds:** `c5_rankin_uncovered_subset`,
  `c5_smooth_count_le_rankin`, `c2_rankin_sqrt_log_bound`,
  `c5_prod_primes_Ioc_dvd_centralBinom`, `c5_chebyshev_lower_centralBinom`.

> **Honest Status:** The full Erdős #467 conjecture (`Erdos467.erdos_467_stmt`) remains open
> (hits the half-dimensional/linear sieve barrier and Fundamental Lemma vs. Hardy–Littlewood
> $k$-tuple wall). All 102 partial theorems, obstructions, and analytic bounds below are
> unconditionally proved in Lean 4 against Mathlib.
-/


set_option linter.unusedVariables false

namespace Erdos467

/-- The finset of primes `p` with `2 ≤ p ≤ x`. -/
def primesUpTo (x : ℕ) : Finset ℕ :=
  Finset.filter Nat.Prime (Finset.Icc 2 x)

/-- A partition of `primesUpTo x` into two nonempty disjoint subsets `A` and `B`. -/
def PrimePartitionUpTo (x : ℕ) (A B : Finset ℕ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ A ∪ B = primesUpTo x ∧ A ∩ B = ∅

/-- Every `n < x` is covered simultaneously by a residue class from `A` and from `B`. -/
def CongruenceCover (x : ℕ) (residue : ℕ → ℕ) (A B : Finset ℕ) : Prop :=
  ∀ n < x, (∃ p ∈ A, n % p = residue p % p) ∧ ∃ q ∈ B, n % q = residue q % q

/-- Statement of Erdős Problem #467 (Erdős–Graham 1980, p. 93). -/
def erdos_467_stmt : Prop :=
  ∀ᶠ (x : ℕ) in Filter.atTop,
    ∃ residue A B, PrimePartitionUpTo x A B ∧ CongruenceCover x residue A B

end Erdos467


lemma c1_congruenceCover_of_disjoint_covers {x : ℕ} {A B : Finset ℕ}
    (hdisj : A ∩ B = ∅) {resA resB : ℕ → ℕ}
    (hA : ∀ n < x, ∃ p ∈ A, n % p = resA p % p)
    (hB : ∀ n < x, ∃ q ∈ B, n % q = resB q % q) :
    ∃ residue : ℕ → ℕ, Erdos467.CongruenceCover x residue A B := by
  classical
  refine ⟨fun p => if p ∈ A then resA p else resB p, fun n hn => ?_⟩
  constructor
  · obtain ⟨p, hp, hmod⟩ := hA n hn
    exact ⟨p, hp, by simp only [hp, ↓reduceIte, hmod]⟩
  · obtain ⟨q, hq, hmod⟩ := hB n hn
    have hqA : q ∉ A := by
      intro hq'
      have hmem : q ∈ A ∩ B := Finset.mem_inter.mpr ⟨hq', hq⟩
      rw [hdisj] at hmem
      simp at hmem
    exact ⟨q, hq, by simp only [hqA, ↓reduceIte, hmod]⟩

lemma c1_primePartition_of_subset {x : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Erdos467.primesUpTo x) (hAne : A.Nonempty)
    (hBne : (Erdos467.primesUpTo x \ A).Nonempty) :
    Erdos467.PrimePartitionUpTo x A (Erdos467.primesUpTo x \ A) := by
  refine ⟨hAne, hBne, ?_, ?_⟩
  · exact Finset.union_sdiff_of_subset hsub
  · exact Finset.inter_sdiff_self A (Erdos467.primesUpTo x)

lemma c1_finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

lemma c1_greedy_residue_step (U : Finset ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ r < p, p * (U.filter (fun n => n % p ≠ r)).card ≤ (p - 1) * U.card := by
  have hp0 : 0 < p := by omega
  have hne : (Finset.range p).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨r, hr_mem, hr_min⟩ :=
    Finset.exists_min_image (Finset.range p) (fun r => (U.filter (fun n => n % p ≠ r)).card) hne
  refine ⟨r, Finset.mem_range.mp hr_mem, ?_⟩
  have hle : p * (U.filter (fun n => n % p ≠ r)).card ≤
      ∑ s ∈ Finset.range p, (U.filter (fun n => n % p ≠ s)).card := by
    calc p * (U.filter (fun n => n % p ≠ r)).card
        = ∑ _s ∈ Finset.range p, (U.filter (fun n => n % p ≠ r)).card := by
            simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range p, (U.filter (fun n => n % p ≠ s)).card :=
            Finset.sum_le_sum (fun s hs => hr_min s hs)
  have hsum_eq : ∑ s ∈ Finset.range p, (U.filter (fun n => n % p = s)).card = U.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun n => n % p) (t := Finset.range p)]
    intro n _
    exact Finset.mem_range.mpr (Nat.mod_lt n hp0)
  have hsum_add :
      (∑ s ∈ Finset.range p, (U.filter (fun n => n % p = s)).card) +
      (∑ s ∈ Finset.range p, (U.filter (fun n => n % p ≠ s)).card) = p * U.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ s ∈ Finset.range p,
          ((U.filter (fun n => n % p = s)).card + (U.filter (fun n => n % p ≠ s)).card)
        = ∑ _s ∈ Finset.range p, U.card := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            exact Finset.card_filter_add_card_filter_not (fun n => n % p = s)
      _ = p * U.card := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum_ne : ∑ s ∈ Finset.range p, (U.filter (fun n => n % p ≠ s)).card = (p - 1) * U.card := by
    have hmul : (p - 1) * U.card + U.card = p * U.card := by
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp
      calc (p - 1) * U.card + U.card = (p - 1 + 1) * U.card := by ring
        _ = p * U.card := by rw [this]
    omega
  omega

lemma c1_iterated_greedy_step (U S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    ∃ res : ℕ → ℕ,
      (∏ p ∈ S, p) * (U.filter (fun n => ∀ p ∈ S, n % p ≠ res p % p)).card ≤
      (∏ p ∈ S, (p - 1)) * U.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp
  | @insert p S hpS ih =>
    have hp1 : 1 ≤ p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, 1 ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨resS, hresS⟩ := ih hS'
    set U1 := U.filter (fun n => ∀ q ∈ S, n % q ≠ resS q % q)
    obtain ⟨r, hr_lt, hr_step⟩ := c1_greedy_residue_step U1 hp1
    let res : ℕ → ℕ := fun q => if q = p then r else resS q
    refine ⟨res, ?_⟩
    have hfilt : U.filter (fun n => ∀ q ∈ insert p S, n % q ≠ res q % q) =
        U1.filter (fun n => n % p ≠ r) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_insert, U1]
      constructor
      · rintro ⟨hnU, hall⟩
        refine ⟨⟨hnU, fun q hq => ?_⟩, ?_⟩
        · have hqp : q ≠ p := fun h => hpS (h ▸ hq)
          simpa only [res, hqp, ↓reduceIte] using hall q (Or.inr hq)
        · have h1 := hall p (Or.inl rfl)
          simpa only [res, ↓reduceIte, Nat.mod_eq_of_lt hr_lt] using h1
      · rintro ⟨⟨hnU, hallS⟩, hnp⟩
        refine ⟨hnU, fun q hq => ?_⟩
        rcases hq with rfl | hqS
        · simpa only [res, ↓reduceIte, Nat.mod_eq_of_lt hr_lt] using hnp
        · have hqp : q ≠ p := fun h => hpS (h ▸ hqS)
          simpa only [res, hqp, ↓reduceIte] using hallS q hqS
    rw [hfilt, Finset.prod_insert hpS, Finset.prod_insert hpS]
    calc (p * ∏ q ∈ S, q) * (U1.filter (fun n => n % p ≠ r)).card
        = (∏ q ∈ S, q) * (p * (U1.filter (fun n => n % p ≠ r)).card) := by ring
      _ ≤ (∏ q ∈ S, q) * ((p - 1) * U1.card) := Nat.mul_le_mul_left _ hr_step
      _ = (p - 1) * ((∏ q ∈ S, q) * U1.card) := by ring
      _ ≤ (p - 1) * ((∏ q ∈ S, (q - 1)) * U.card) := Nat.mul_le_mul_left _ hresS
      _ = ((p - 1) * ∏ q ∈ S, (q - 1)) * U.card := by ring

lemma c1_iterated_greedy_exp_bound (U S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    ∃ res : ℕ → ℕ,
      ((U.filter (fun n => ∀ p ∈ S, n % p ≠ res p % p)).card : ℝ) ≤
        (U.card : ℝ) * Real.exp (- ∑ p ∈ S, (p : ℝ)⁻¹) := by
  obtain ⟨res, hres⟩ := c1_iterated_greedy_step U S hS
  refine ⟨res, ?_⟩
  have hprod_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hS p hp)))
  have hreal :
      (∏ p ∈ S, (p : ℝ)) * ((U.filter (fun n => ∀ p ∈ S, n % p ≠ res p % p)).card : ℝ) ≤
        (∏ p ∈ S, ((p - 1 : ℕ) : ℝ)) * (U.card : ℝ) := by
    have h1 : (((∏ p ∈ S, p) * (U.filter (fun n => ∀ p ∈ S, n % p ≠ res p % p)).card : ℕ) : ℝ) ≤
        (((∏ p ∈ S, (p - 1)) * U.card : ℕ) : ℝ) := Nat.cast_le.mpr hres
    simpa only [Nat.cast_mul, Nat.cast_prod] using h1
  have hdiv :
      ((U.filter (fun n => ∀ p ∈ S, n % p ≠ res p % p)).card : ℝ) ≤
        ((∏ p ∈ S, ((p - 1 : ℕ) : ℝ)) / (∏ p ∈ S, (p : ℝ))) * (U.card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hprod_pos, mul_comm]
    exact hreal
  have hquot :
      (∏ p ∈ S, ((p - 1 : ℕ) : ℝ)) / (∏ p ∈ S, (p : ℝ)) =
        ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp1 : 1 ≤ p := hS p hp
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [Nat.cast_sub hp1, Nat.cast_one, sub_div, div_self hp_ne, one_div]
  have hexp : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ Real.exp (- ∑ p ∈ S, (p : ℝ)⁻¹) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine c1_finset_prod_le_prod S _ _ (fun p hp => ?_) (fun p _ => ?_)
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp)
      have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      linarith
    · have h := Real.add_one_le_exp (-(p : ℝ)⁻¹)
      linarith
  calc ((U.filter (fun n => ∀ p ∈ S, n % p ≠ res p % p)).card : ℝ)
      ≤ ((∏ p ∈ S, ((p - 1 : ℕ) : ℝ)) / (∏ p ∈ S, (p : ℝ))) * (U.card : ℝ) := hdiv
    _ = (U.card : ℝ) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) := by rw [hquot, mul_comm]
    _ ≤ (U.card : ℝ) * Real.exp (- ∑ p ∈ S, (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)

lemma c1_cover_of_uncovered_le_remaining_primes {x : ℕ} {A S : Finset ℕ}
    (hSA : S ⊆ A) (resS : ℕ → ℕ)
    (hcard : ((Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ resS p % p)).card ≤
      (A \ S).card) :
    ∃ res : ℕ → ℕ, ∀ n < x, ∃ p ∈ A, n % p = res p % p := by
  classical
  set U := (Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ resS p % p)
  have hcard' : Fintype.card U ≤ Fintype.card (A \ S : Finset ℕ) := by
    simpa only [Fintype.card_coe] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard'
  let res : ℕ → ℕ := fun p =>
    if hp : p ∈ S then resS p
    else if hmem : p ∈ A \ S then
      if hex : ∃ u : U, (e u).1 = p then (Classical.choose hex).1 else 0
    else 0
  refine ⟨res, fun n hn => ?_⟩
  by_cases hcov : ∃ p ∈ S, n % p = resS p % p
  · obtain ⟨p, hpS, hmod⟩ := hcov
    refine ⟨p, hSA hpS, ?_⟩
    simp only [res, hpS, ↓reduceDIte, hmod]
  · have hcov' : ∀ p ∈ S, n % p ≠ resS p % p := fun p hpS h => hcov ⟨p, hpS, h⟩
    have hnU : n ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hcov'⟩
    let u : U := ⟨n, hnU⟩
    let q : ℕ := (e u).1
    have hq_diff : q ∈ A \ S := (e u).2
    have hqA : q ∈ A := (Finset.mem_sdiff.mp hq_diff).1
    have hqS : q ∉ S := (Finset.mem_sdiff.mp hq_diff).2
    have hex : ∃ v : U, (e v).1 = q := ⟨u, rfl⟩
    have hchoose : Classical.choose hex = u := by
      apply e.injective
      exact Subtype.ext (Classical.choose_spec hex)
    refine ⟨q, hqA, ?_⟩
    have hresq : res q = n := by
      simp only [res, hqS, ↓reduceDIte, hq_diff, hex, hchoose]
      rfl
    rw [hresq]

lemma c1_cover_of_iterated_greedy_and_mopping {x : ℕ} {A S : Finset ℕ}
    (hSA : S ⊆ A) (hS : ∀ p ∈ S, 1 ≤ p)
    (hbound : ((∏ p ∈ S, (p - 1)) * x) / (∏ p ∈ S, p) ≤ (A \ S).card) :
    ∃ res : ℕ → ℕ, ∀ n < x, ∃ p ∈ A, n % p = res p % p := by
  obtain ⟨resS, hresS⟩ := c1_iterated_greedy_step (Finset.range x) S hS
  rw [Finset.card_range] at hresS
  have hprod_pos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos (fun p hp => Nat.lt_of_lt_of_le Nat.zero_lt_one (hS p hp))
  have hcard_div :
      ((Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ resS p % p)).card ≤
        ((∏ p ∈ S, (p - 1)) * x) / (∏ p ∈ S, p) := by
    refine (Nat.le_div_iff_mul_le hprod_pos).mpr ?_
    rw [mul_comm]
    exact hresS
  exact c1_cover_of_uncovered_le_remaining_primes hSA resS (le_trans hcard_div hbound)

lemma c1_cover_of_greedy_harmonic_sum {x : ℕ} {A S : Finset ℕ}
    (hSA : S ⊆ A) (hS : ∀ p ∈ S, 1 ≤ p)
    (hbound : (x : ℝ) * Real.exp (- ∑ p ∈ S, (p : ℝ)⁻¹) ≤ ((A \ S).card : ℝ)) :
    ∃ res : ℕ → ℕ, ∀ n < x, ∃ p ∈ A, n % p = res p % p := by
  obtain ⟨resS, hresS⟩ := c1_iterated_greedy_exp_bound (Finset.range x) S hS
  rw [Finset.card_range] at hresS
  have hle_real :
      (((Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ resS p % p)).card : ℝ) ≤
        ((A \ S).card : ℝ) := le_trans hresS hbound
  have hle_nat :
      ((Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ resS p % p)).card ≤ (A \ S).card := by
    exact_mod_cast hle_real
  exact c1_cover_of_uncovered_le_remaining_primes hSA resS hle_nat

lemma c1_cover_of_two_stage_sieve_and_mopping {x : ℕ} {A S₁ S₂ : Finset ℕ}
    (hS₁A : S₁ ⊆ A) (hS₂A : S₂ ⊆ A) (hdisj : Disjoint S₁ S₂)
    (hS₂ : ∀ p ∈ S₂, 1 ≤ p) (res₁ : ℕ → ℕ)
    (hbound :
      ((∏ p ∈ S₂, (p - 1)) *
        ((Finset.range x).filter (fun n => ∀ p ∈ S₁, n % p ≠ res₁ p % p)).card) /
      (∏ p ∈ S₂, p) ≤ (A \ (S₁ ∪ S₂)).card) :
    ∃ res : ℕ → ℕ, ∀ n < x, ∃ p ∈ A, n % p = res p % p := by
  classical
  set U₁ := (Finset.range x).filter (fun n => ∀ p ∈ S₁, n % p ≠ res₁ p % p)
  obtain ⟨res₂, hres₂⟩ := c1_iterated_greedy_step U₁ S₂ hS₂
  have hprod_pos : 0 < ∏ p ∈ S₂, p :=
    Finset.prod_pos (fun p hp => Nat.lt_of_lt_of_le Nat.zero_lt_one (hS₂ p hp))
  let resS : ℕ → ℕ := fun p => if p ∈ S₁ then res₁ p else res₂ p
  have hfilt :
      (Finset.range x).filter (fun n => ∀ p ∈ S₁ ∪ S₂, n % p ≠ resS p % p) =
        U₁.filter (fun n => ∀ p ∈ S₂, n % p ≠ res₂ p % p) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, U₁]
    constructor
    · rintro ⟨hnx, hall⟩
      refine ⟨⟨hnx, fun p hp₁ => ?_⟩, fun p hp₂ => ?_⟩
      · simpa only [resS, hp₁, ↓reduceIte] using hall p (Or.inl hp₁)
      · have hp₁ : p ∉ S₁ := Finset.disjoint_right.mp hdisj hp₂
        simpa only [resS, hp₁, ↓reduceIte] using hall p (Or.inr hp₂)
    · rintro ⟨⟨hnx, hall₁⟩, hall₂⟩
      refine ⟨hnx, fun p hp => ?_⟩
      rcases hp with hp₁ | hp₂
      · simpa only [resS, hp₁, ↓reduceIte] using hall₁ p hp₁
      · have hp₁ : p ∉ S₁ := Finset.disjoint_right.mp hdisj hp₂
        simpa only [resS, hp₁, ↓reduceIte] using hall₂ p hp₂
  have hcard_div :
      ((Finset.range x).filter (fun n => ∀ p ∈ S₁ ∪ S₂, n % p ≠ resS p % p)).card ≤
        ((∏ p ∈ S₂, (p - 1)) * U₁.card) / (∏ p ∈ S₂, p) := by
    rw [hfilt]
    refine (Nat.le_div_iff_mul_le hprod_pos).mpr ?_
    rw [mul_comm]
    exact hres₂
  exact c1_cover_of_uncovered_le_remaining_primes (Finset.union_subset hS₁A hS₂A) resS
    (le_trans hcard_div hbound)

lemma c1_card_residue_class_le (x p r : ℕ) (hp : 1 ≤ p) :
    ((Finset.range x).filter (fun n => n % p = r % p)).card ≤ (x + p - 1) / p := by
  have hp0 : 0 < p := by omega
  have hcard :
      ((Finset.range x).filter (fun n => n % p = r % p)).card ≤
        (Finset.range ((x + p - 1) / p)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n / p) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
      have hnx : n < x := hn.1
      have hmul : (n / p) * p ≤ n := Nat.div_mul_le_self n p
      have hle : (n / p + 1) * p ≤ x + p - 1 := by
        have h1 : (n / p + 1) * p = (n / p) * p + p := by ring
        omega
      have hdiv : n / p + 1 ≤ (x + p - 1) / p := (Nat.le_div_iff_mul_le hp0).mpr hle
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      have h1 := Nat.div_add_mod n₁ p
      have h2 := Nat.div_add_mod n₂ p
      rw [heq, hn₁.2, ← hn₂.2] at h1
      omega
  simpa only [Finset.card_range] using hcard

lemma c1_cover_necessary_sum_bound {x : ℕ} {A : Finset ℕ} {res : ℕ → ℕ}
    (hA1 : ∀ p ∈ A, 1 ≤ p)
    (hcov : ∀ n < x, ∃ p ∈ A, n % p = res p % p) :
    x ≤ ∑ p ∈ A, (x + p - 1) / p := by
  have hsub : Finset.range x ⊆
      A.biUnion (fun p => (Finset.range x).filter (fun n => n % p = res p % p)) := by
    intro n hn
    rw [Finset.mem_biUnion]
    obtain ⟨p, hpA, hmod⟩ := hcov n (Finset.mem_range.mp hn)
    exact ⟨p, hpA, Finset.mem_filter.mpr ⟨hn, hmod⟩⟩
  calc x = (Finset.range x).card := (Finset.card_range x).symm
    _ ≤ (A.biUnion (fun p => (Finset.range x).filter (fun n => n % p = res p % p))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p ∈ A, ((Finset.range x).filter (fun n => n % p = res p % p)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ p ∈ A, (x + p - 1) / p :=
          Finset.sum_le_sum (fun p hp => c1_card_residue_class_le x p (res p) (hA1 p hp))

lemma c1_double_cover_necessary_sum_bound {x : ℕ} {residue : ℕ → ℕ} {A B : Finset ℕ}
    (hpart : Erdos467.PrimePartitionUpTo x A B)
    (hcov : Erdos467.CongruenceCover x residue A B) :
    2 * x ≤ ∑ p ∈ Erdos467.primesUpTo x, (x + p - 1) / p := by
  obtain ⟨_, _, hunion, hinter⟩ := hpart
  have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hinter
  have hA1 : ∀ p ∈ A, 1 ≤ p := by
    intro p hp
    have hp_mem : p ∈ Erdos467.primesUpTo x := hunion ▸ Finset.mem_union_left B hp
    simp only [Erdos467.primesUpTo, Finset.mem_filter] at hp_mem
    exact hp_mem.2.one_le
  have hB1 : ∀ q ∈ B, 1 ≤ q := by
    intro q hq
    have hq_mem : q ∈ Erdos467.primesUpTo x := hunion ▸ Finset.mem_union_right A hq
    simp only [Erdos467.primesUpTo, Finset.mem_filter] at hq_mem
    exact hq_mem.2.one_le
  have hA_bound : x ≤ ∑ p ∈ A, (x + p - 1) / p :=
    c1_cover_necessary_sum_bound hA1 (fun n hn => (hcov n hn).1)
  have hB_bound : x ≤ ∑ q ∈ B, (x + q - 1) / q :=
    c1_cover_necessary_sum_bound hB1 (fun n hn => (hcov n hn).2)
  rw [← hunion, Finset.sum_union hdisj]
  omega

lemma c1_no_double_cover_of_sum_lt {x : ℕ}
    (hlt : ∑ p ∈ Erdos467.primesUpTo x, (x + p - 1) / p < 2 * x) :
    ¬ ∃ residue A B, Erdos467.PrimePartitionUpTo x A B ∧
        Erdos467.CongruenceCover x residue A B := by
  rintro ⟨residue, A, B, hpart, hcov⟩
  have hle := c1_double_cover_necessary_sum_bound hpart hcov
  omega

lemma c1_no_double_cover_at_100 :
    ¬ ∃ residue A B, Erdos467.PrimePartitionUpTo 100 A B ∧
        Erdos467.CongruenceCover 100 residue A B := by
  refine c1_no_double_cover_of_sum_lt ?_
  decide

lemma c1_uncovered_by_two_and_interval_are_even_smooth {x y : ℕ} (hy : 2 ≤ y) :
    let S := insert 2 ((Erdos467.primesUpTo x).filter (fun p => y < p ∧ p ≤ x / 2))
    let res : ℕ → ℕ := fun p => if p = 2 then 1 else 0
    ∀ n ∈ (Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ res p % p),
      2 ∣ n ∧ (0 < n → ∀ p : ℕ, p.Prime → p ∣ n → p ≤ y) := by
  intro S res n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  obtain ⟨hnx, huncov⟩ := hn
  have h2_mem : 2 ∈ S := Finset.mem_insert_self 2 _
  have h2_mod : n % 2 ≠ 1 := by
    have h := huncov 2 h2_mem
    simpa only [res, ↓reduceIte] using h
  have hn_even : 2 ∣ n := by omega
  refine ⟨hn_even, fun hn0 p hp hpn => ?_⟩
  by_contra hpy
  have hy_lt_p : y < p := by omega
  have hp_ne_2 : p ≠ 2 := by omega
  have h2p_dvd : 2 * p ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hp).mpr hp_ne_2.symm)
      hn_even hpn
  have h2p_le_n : 2 * p ≤ n := Nat.le_of_dvd hn0 h2p_dvd
  have hp_le_half : p ≤ x / 2 := by omega
  have hp_in_primes : p ∈ Erdos467.primesUpTo x := by
    simp only [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, by omega⟩, hp⟩
  have hp_mem_S : p ∈ S := by
    refine Finset.mem_insert_of_mem ?_
    exact Finset.mem_filter.mpr ⟨hp_in_primes, hy_lt_p, hp_le_half⟩
  have hmod_ne := huncov p hp_mem_S
  have hmod_eq : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
  simp only [res, hp_ne_2, ↓reduceIte, Nat.zero_mod] at hmod_ne
  exact hmod_ne hmod_eq

def c1_evenSmoothUpTo (x y : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun n => 2 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ y)

def c1_smoothUpTo (x y : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y)

def c1_posSmoothUpTo (x y : ℕ) : Finset ℕ :=
  (Finset.Ico 1 x).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y)

lemma c1_cover_of_even_smooth_le_large_primes {x y : ℕ} {A : Finset ℕ} (hy : 2 ≤ y)
    (hsub : insert 2 ((Erdos467.primesUpTo x).filter (fun p => y < p ∧ p ≤ x / 2)) ⊆ A)
    (hcard : (c1_evenSmoothUpTo x y).card ≤
      (A \ insert 2 ((Erdos467.primesUpTo x).filter (fun p => y < p ∧ p ≤ x / 2))).card) :
    ∃ res : ℕ → ℕ, ∀ n < x, ∃ p ∈ A, n % p = res p % p := by
  let S := insert 2 ((Erdos467.primesUpTo x).filter (fun p => y < p ∧ p ≤ x / 2))
  let resS : ℕ → ℕ := fun p => if p = 2 then 1 else 0
  have hU_sub :
      (Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ resS p % p) ⊆
        c1_evenSmoothUpTo x y := by
    intro n hn
    have hprop := c1_uncovered_by_two_and_interval_are_even_smooth hy n hn
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hprop.1, fun p hp => ?_⟩
    rw [Nat.mem_primeFactors] at hp
    exact hprop.2 (Nat.pos_of_ne_zero hp.2.2) p hp.1 hp.2.1
  have hU_card :
      ((Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ resS p % p)).card ≤ (A \ S).card :=
    le_trans (Finset.card_le_card hU_sub) hcard
  exact c1_cover_of_uncovered_le_remaining_primes hsub resS hU_card

lemma c1_evenSmooth_card_le_half_smooth (x y : ℕ) :
    (c1_evenSmoothUpTo x y).card ≤ (c1_smoothUpTo ((x + 1) / 2) y).card := by
  refine Finset.card_le_card_of_injOn (fun n => n / 2) ?_ ?_
  · intro n hn
    simp only [c1_evenSmoothUpTo, c1_smoothUpTo, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range] at hn ⊢
    obtain ⟨hnx, ⟨k, rfl⟩, hsmooth⟩ := hn
    refine ⟨by omega, fun p hp => ?_⟩
    rw [Nat.mem_primeFactors] at hp
    have h2k_ne : 2 * k ≠ 0 := by omega
    have hdiv : 2 * k / 2 ∣ 2 * k := ⟨2, by omega⟩
    have hpn : p ∣ 2 * k := dvd_trans hp.2.1 hdiv
    exact hsmooth p (Nat.mem_primeFactors.mpr ⟨hp.1, hpn, h2k_ne⟩)
  · intro n₁ hn₁ n₂ hn₂ heq
    dsimp only at heq
    simp only [c1_evenSmoothUpTo, Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    obtain ⟨_, ⟨k₁, rfl⟩, _⟩ := hn₁
    obtain ⟨_, ⟨k₂, rfl⟩, _⟩ := hn₂
    omega

lemma c1_smoothUpTo_card_le_posSmooth_add_one (x y : ℕ) :
    (c1_smoothUpTo x y).card ≤ (c1_posSmoothUpTo x y).card + 1 := by
  have hsub : c1_smoothUpTo x y ⊆ insert 0 (c1_posSmoothUpTo x y) := by
    intro m hm
    simp only [c1_smoothUpTo, c1_posSmoothUpTo, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Ico] at hm ⊢
    by_cases h0 : m = 0
    · exact Or.inl h0
    · exact Or.inr ⟨⟨by omega, hm.1⟩, hm.2⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le 0 _)

lemma c1_rankin_posSmooth_sum_le (x y : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    ((c1_posSmoothUpTo x y).card : ℝ) ≤
      (x : ℝ) ^ σ * ∑ m ∈ c1_posSmoothUpTo x y, ((m : ℝ) ^ σ)⁻¹ := by
  rw [Finset.mul_sum]
  calc ((c1_posSmoothUpTo x y).card : ℝ)
      = ∑ _m ∈ c1_posSmoothUpTo x y, (1 : ℝ) := by simp
    _ ≤ ∑ m ∈ c1_posSmoothUpTo x y, (x : ℝ) ^ σ * ((m : ℝ) ^ σ)⁻¹ := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        simp only [c1_posSmoothUpTo, Finset.mem_filter, Finset.mem_Ico] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1.1
        have hmx : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_of_lt hm.1.2)
        have hpow_pos : (0 : ℝ) < (m : ℝ) ^ σ := Real.rpow_pos_of_pos hm_pos σ
        have hpow_le : (m : ℝ) ^ σ ≤ (x : ℝ) ^ σ :=
          Real.rpow_le_rpow (le_of_lt hm_pos) hmx (le_of_lt hσ)
        rw [← div_eq_mul_inv, one_le_div hpow_pos]
        exact hpow_le

lemma c1_geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, q ^ k ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [geom_sum_eq (ne_of_lt hq1)]
  rw [show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by
    rw [← neg_div_neg_eq]; ring_nf]
  rw [div_eq_mul_inv]
  have hle1 : 1 - q ^ K ≤ 1 := by
    have : 0 ≤ q ^ K := pow_nonneg hq0 K
    linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (le_of_lt h1q))

lemma c1_inv_one_sub_le_exp {u : ℝ} (hu1 : u < 1) :
    (1 - u)⁻¹ ≤ Real.exp (u / (1 - u)) := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu1
  have hne : 1 - u ≠ 0 := ne_of_gt hpos
  have heq : (1 - u)⁻¹ = u / (1 - u) + 1 := by
    field_simp [hne]
    ring
  rw [heq]
  exact Real.add_one_le_exp (u / (1 - u))

lemma c1_inv_rpow_sum_le_div (y : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∑ n ∈ Finset.Icc 1 y, ((n : ℝ) ^ σ)⁻¹ ≤ (y : ℝ) ^ (1 - σ) / (1 - σ) := by
  have hα : 0 < 1 - σ := sub_pos.mpr hσ1
  have hstep : ∀ k : ℕ,
      (1 - σ) * (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹ ≤
        ((k + 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ) := by
    intro k
    have hab : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - σ)) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      (Real.continuous_rpow_const (le_of_lt hα)).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (1 - σ)) ((1 - σ) * t ^ ((1 - σ) - 1)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg k) ht.1
      simpa only [mul_one] using Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl (ne_of_gt ht_pos))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - σ))
      (fun t => (1 - σ) * t ^ ((1 - σ) - 1)) hab hcont hderiv
    have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hdiff, div_one] at hslope
    rw [← hslope]
    have hc_pos : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg k) hc.1
    have hpow_le : c ^ σ ≤ ((k + 1 : ℕ) : ℝ) ^ σ :=
      Real.rpow_le_rpow (le_of_lt hc_pos) (le_of_lt hc.2) (le_of_lt hσ0)
    have hinv_le : (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹ ≤ (c ^ σ)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hc_pos σ) hpow_le
    have hrew : c ^ ((1 - σ) - 1) = (c ^ σ)⁻¹ := by
      rw [show (1 - σ) - 1 = -σ by ring, Real.rpow_neg (le_of_lt hc_pos)]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hinv_le (le_of_lt hα)
  have hsum_range :
      ∑ k ∈ Finset.range y, (1 - σ) * (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹ ≤ (y : ℝ) ^ (1 - σ) := by
    calc ∑ k ∈ Finset.range y, (1 - σ) * (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹
        ≤ ∑ k ∈ Finset.range y, (((k + 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) :=
            Finset.sum_le_sum (fun k _ => hstep k)
      _ = (y : ℝ) ^ (1 - σ) - ((0 : ℕ) : ℝ) ^ (1 - σ) :=
            Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ (1 - σ)) y
      _ = (y : ℝ) ^ (1 - σ) := by rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt hα), sub_zero]
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 y, ((n : ℝ) ^ σ)⁻¹ =
        ∑ k ∈ Finset.range y, (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹ := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro k hk
      refine ⟨k + 1, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1]
  rw [hsum_eq, le_div_iff₀ hα, mul_comm, Finset.mul_sum]
  exact hsum_range

def c1_twoIntervalPrimes (x M y : ℕ) : Finset ℕ :=
  (Erdos467.primesUpTo x).filter (fun p => p ≤ M ∨ (y < p ∧ p ≤ x / M))

lemma c1_target_of_eventually_split_covers
    (h_gap : ∀ᶠ (x : ℕ) in Filter.atTop,
      ∃ A : Finset ℕ, A ⊆ Erdos467.primesUpTo x ∧ A.Nonempty ∧
        (Erdos467.primesUpTo x \ A).Nonempty ∧
        (∃ resA : ℕ → ℕ, ∀ n < x, ∃ p ∈ A, n % p = resA p % p) ∧
        (∃ resB : ℕ → ℕ, ∀ n < x, ∃ q ∈ Erdos467.primesUpTo x \ A, n % q = resB q % q)) :
    ∀ᶠ (x : ℕ) in Filter.atTop,
      ∃ residue A B, Erdos467.PrimePartitionUpTo x A B ∧
        Erdos467.CongruenceCover x residue A B := by
  filter_upwards [h_gap] with x hx
  obtain ⟨A, hsub, hAne, hBne, ⟨resA, hA⟩, ⟨resB, hB⟩⟩ := hx
  have hpart := c1_primePartition_of_subset hsub hAne hBne
  obtain ⟨residue, hcov⟩ := c1_congruenceCover_of_disjoint_covers hpart.2.2.2 hA hB
  exact ⟨residue, A, Erdos467.primesUpTo x \ A, hpart, hcov⟩

lemma c1_target_of_eventually_mopping_split
    (h_gap : ∀ᶠ (x : ℕ) in Filter.atTop,
      ∃ A SA SB : Finset ℕ, ∃ resA resB : ℕ → ℕ,
        A ⊆ Erdos467.primesUpTo x ∧ A.Nonempty ∧
        (Erdos467.primesUpTo x \ A).Nonempty ∧
        SA ⊆ A ∧ SB ⊆ Erdos467.primesUpTo x \ A ∧
        ((Finset.range x).filter (fun n => ∀ p ∈ SA, n % p ≠ resA p % p)).card ≤
          (A \ SA).card ∧
        ((Finset.range x).filter (fun n => ∀ q ∈ SB, n % q ≠ resB q % q)).card ≤
          ((Erdos467.primesUpTo x \ A) \ SB).card) :
    ∀ᶠ (x : ℕ) in Filter.atTop,
      ∃ residue A B, Erdos467.PrimePartitionUpTo x A B ∧
        Erdos467.CongruenceCover x residue A B := by
  refine c1_target_of_eventually_split_covers ?_
  filter_upwards [h_gap] with x hx
  obtain ⟨A, SA, SB, resA, resB, hsub, hAne, hBne, hSA, hSB, hcardA, hcardB⟩ := hx
  exact ⟨A, hsub, hAne, hBne,
    c1_cover_of_uncovered_le_remaining_primes hSA resA hcardA,
    c1_cover_of_uncovered_le_remaining_primes hSB resB hcardB⟩

lemma c1_target_of_eventually_two_stage_split
    (h_gap : ∀ᶠ (x : ℕ) in Filter.atTop,
      ∃ A SA₁ SA₂ SB₁ SB₂ : Finset ℕ, ∃ resA₁ resB₁ : ℕ → ℕ,
        A ⊆ Erdos467.primesUpTo x ∧ A.Nonempty ∧
        (Erdos467.primesUpTo x \ A).Nonempty ∧
        SA₁ ⊆ A ∧ SA₂ ⊆ A ∧ Disjoint SA₁ SA₂ ∧
        SB₁ ⊆ Erdos467.primesUpTo x \ A ∧ SB₂ ⊆ Erdos467.primesUpTo x \ A ∧ Disjoint SB₁ SB₂ ∧
        ((∏ p ∈ SA₂, (p - 1)) *
          ((Finset.range x).filter (fun n => ∀ p ∈ SA₁, n % p ≠ resA₁ p % p)).card) /
          (∏ p ∈ SA₂, p) ≤ (A \ (SA₁ ∪ SA₂)).card ∧
        ((∏ q ∈ SB₂, (q - 1)) *
          ((Finset.range x).filter (fun n => ∀ q ∈ SB₁, n % q ≠ resB₁ q % q)).card) /
          (∏ q ∈ SB₂, q) ≤ ((Erdos467.primesUpTo x \ A) \ (SB₁ ∪ SB₂)).card) :
    ∀ᶠ (x : ℕ) in Filter.atTop,
      ∃ residue A B, Erdos467.PrimePartitionUpTo x A B ∧
        Erdos467.CongruenceCover x residue A B := by
  refine c1_target_of_eventually_split_covers ?_
  filter_upwards [h_gap] with x hx
  obtain ⟨A, SA₁, SA₂, SB₁, SB₂, resA₁, resB₁, hsub, hAne, hBne,
    hSA₁, hSA₂, hdisjA, hSB₁, hSB₂, hdisjB, hboundA, hboundB⟩ := hx
  have hSA₂_pos : ∀ p ∈ SA₂, 1 ≤ p := fun p hp => by
    have hmem : p ∈ Erdos467.primesUpTo x := hsub (hSA₂ hp)
    simp only [Erdos467.primesUpTo, Finset.mem_filter] at hmem
    exact hmem.2.one_le
  have hSB₂_pos : ∀ q ∈ SB₂, 1 ≤ q := fun q hq => by
    have hmem : q ∈ Erdos467.primesUpTo x := (Finset.mem_sdiff.mp (hSB₂ hq)).1
    simp only [Erdos467.primesUpTo, Finset.mem_filter] at hmem
    exact hmem.2.one_le
  exact ⟨A, hsub, hAne, hBne,
    c1_cover_of_two_stage_sieve_and_mopping hSA₁ hSA₂ hdisjA hSA₂_pos resA₁ hboundA,
    c1_cover_of_two_stage_sieve_and_mopping hSB₁ hSB₂ hdisjB hSB₂_pos resB₁ hboundB⟩

lemma c2_partition_sieve_uncovered_bound {x : ℕ} {A B : Finset ℕ}
    (hpart : Erdos467.PrimePartitionUpTo x A B) :
    (∏ p ∈ A, (1 - (p : ℝ)⁻¹)) * (∏ q ∈ B, (1 - (q : ℝ)⁻¹)) =
      ∏ p ∈ Erdos467.primesUpTo x, (1 - (p : ℝ)⁻¹) := by
  have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hpart.2.2.2
  rw [← Finset.prod_union hdisj, hpart.2.2.1]

lemma c2_erdos467_sieve_reduction {x : ℕ} {A S R : Finset ℕ}
    (hS : S ⊆ A) (hR : R ⊆ A) (hdisj : Disjoint S R) (resS : ℕ → ℕ)
    (hcoverR : ∃ resR : ℕ → ℕ,
      ∀ n ∈ (Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ resS p % p),
        ∃ q ∈ R, n % q = resR q % q) :
    ∃ resA : ℕ → ℕ, ∀ n < x, ∃ p ∈ A, n % p = resA p % p := by
  rcases hcoverR with ⟨resR, hresR⟩
  refine ⟨fun p => if p ∈ S then resS p else resR p, fun n hn => ?_⟩
  by_cases hcovS : ∃ p ∈ S, n % p = resS p % p
  · rcases hcovS with ⟨p, hpS, hmod⟩
    refine ⟨p, hS hpS, ?_⟩
    simp only [hpS, ↓reduceIte]
    exact hmod
  · push_neg at hcovS
    have hn_mem : n ∈ (Finset.range x).filter (fun n => ∀ p ∈ S, n % p ≠ resS p % p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hcovS⟩
    rcases hresR n hn_mem with ⟨q, hqR, hmod⟩
    have hqNotS : q ∉ S := Finset.disjoint_right.mp hdisj hqR
    refine ⟨q, hR hqR, ?_⟩
    simp only [hqNotS, ↓reduceIte]
    exact hmod

lemma c2_multi_hit_residue_step {U : Finset ℕ} {p : ℕ} (_hU : U.Nonempty) (hp : 0 < p) :
    ∃ r < p,
      ∑ j ∈ Finset.range p, ((U.filter (fun n => n % p = j)).card) ^ 2 ≤
        U.card * (U.filter (fun n => n % p = r)).card := by
  have hne : (Finset.range p).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hp)
  obtain ⟨r, hr_mem, hr_max⟩ :=
    Finset.exists_max_image (Finset.range p) (fun j => (U.filter (fun n => n % p = j)).card) hne
  refine ⟨r, Finset.mem_range.mp hr_mem, ?_⟩
  have hsum : U.card = ∑ j ∈ Finset.range p, (U.filter (fun n => n % p = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp))
  calc
    ∑ j ∈ Finset.range p, ((U.filter (fun n => n % p = j)).card) ^ 2
        ≤ ∑ j ∈ Finset.range p, (U.filter (fun n => n % p = j)).card *
            (U.filter (fun n => n % p = r)).card := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [sq]
          exact Nat.mul_le_mul_left _ (hr_max j hj)
    _ = (∑ j ∈ Finset.range p, (U.filter (fun n => n % p = j)).card) *
          (U.filter (fun n => n % p = r)).card := (Finset.sum_mul _ _ _).symm
    _ = U.card * (U.filter (fun n => n % p = r)).card := by rw [← hsum]

lemma c2_sum_sq_fiber_eq_card_add_collisions (U : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ∑ j ∈ Finset.range p, ((U.filter (fun n => n % p = j)).card) ^ 2 =
      U.card + ((U ×ˢ U).filter (fun ab => ab.1 ≠ ab.2 ∧ ab.1 % p = ab.2 % p)).card := by
  have h1 : ∑ j ∈ Finset.range p, ((U.filter (fun n => n % p = j)).card) ^ 2 =
      ((U ×ˢ U).filter (fun ab => ab.1 % p = ab.2 % p)).card := by
    have hsq : ∀ j ∈ Finset.range p,
        ((U.filter (fun n => n % p = j)).card) ^ 2 =
          ((U.filter (fun n => n % p = j)) ×ˢ (U.filter (fun n => n % p = j))).card := by
      intro j _
      rw [Finset.card_product, sq]
    rw [Finset.sum_congr rfl hsq]
    have hpw : ((Finset.range p : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun j => (U.filter (fun n => n % p = j)) ×ˢ (U.filter (fun n => n % p = j))) := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun ab h₁ h₂ => ?_
      simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
      exact hne (h₁.1.2.symm.trans h₂.1.2)
    rw [← Finset.card_biUnion hpw]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨j, _, ⟨ha, haj⟩, ⟨hb, hbj⟩⟩
      exact ⟨⟨ha, hb⟩, haj.trans hbj.symm⟩
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨a % p, Nat.mod_lt a hp, ⟨ha, rfl⟩, ⟨hb, hab.symm⟩⟩
  rw [h1]
  have hsplit : (U ×ˢ U).filter (fun ab => ab.1 % p = ab.2 % p) =
      ((U ×ˢ U).filter (fun ab => ab.1 = ab.2)) ∪
        ((U ×ˢ U).filter (fun ab => ab.1 ≠ ab.2 ∧ ab.1 % p = ab.2 % p)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hab, hmod⟩
      by_cases heq : a = b
      · exact Or.inl ⟨hab, heq⟩
      · exact Or.inr ⟨hab, heq, hmod⟩
    · rintro (⟨hab, rfl⟩ | ⟨hab, _, hmod⟩)
      · exact ⟨hab, rfl⟩
      · exact ⟨hab, hmod⟩
  have hdisj : Disjoint ((U ×ˢ U).filter (fun ab => ab.1 = ab.2))
      ((U ×ˢ U).filter (fun ab => ab.1 ≠ ab.2 ∧ ab.1 % p = ab.2 % p)) := by
    refine Finset.disjoint_left.mpr fun ab h₁ h₂ => ?_
    simp only [Finset.mem_filter] at h₁ h₂
    exact h₂.2.1 h₁.2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  symm
  refine Finset.card_bij (fun u _ => (u, u)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hu, hu⟩, trivial⟩
  · intro u₁ _ u₂ _ h
    exact (Prod.mk.inj h).1
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨ha, _⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

lemma c2_multi_hit_collision_bound {U : Finset ℕ} {p : ℕ} (hU : U.Nonempty) (hp : 0 < p) :
    ∃ r < p,
      U.card + ((U ×ˢ U).filter (fun ab => ab.1 ≠ ab.2 ∧ ab.1 % p = ab.2 % p)).card ≤
        U.card * (U.filter (fun n => n % p = r)).card := by
  obtain ⟨r, hr, hle⟩ := c2_multi_hit_residue_step hU hp
  refine ⟨r, hr, ?_⟩
  rwa [c2_sum_sq_fiber_eq_card_add_collisions U p hp] at hle

lemma c2_toy_disjoint_large_primes_cover {x : ℕ} {S : Finset ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlarge : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ≤ p * q) :
    ((Finset.range x).filter (fun n => ∃ p ∈ S, n % p = 0)).card =
      (if S.Nonempty ∧ 0 < x then 1 else 0) + ∑ p ∈ S, (x - 1) / p := by
  by_cases hcond : S.Nonempty ∧ 0 < x
  · rcases hcond with ⟨hSne, hx⟩
    have hcond' : S.Nonempty ∧ 0 < x := ⟨hSne, hx⟩
    simp only [hcond', ↓reduceIte]
    have hsplit : (Finset.range x).filter (fun n => ∃ p ∈ S, n % p = 0) =
        insert 0 ((Finset.Ico 1 x).filter (fun n => ∃ p ∈ S, n % p = 0)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      constructor
      · rintro ⟨hnx, hdiv⟩
        by_cases hn0 : n = 0
        · exact Or.inl hn0
        · exact Or.inr ⟨⟨by omega, hnx⟩, hdiv⟩
      · rintro (rfl | ⟨⟨_, hnx⟩, hdiv⟩)
        · rcases hSne with ⟨p, hp⟩
          exact ⟨hx, p, hp, Nat.zero_mod p⟩
        · exact ⟨hnx, hdiv⟩
    have h0not : (0 : ℕ) ∉ (Finset.Ico 1 x).filter (fun n => ∃ p ∈ S, n % p = 0) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.card_insert_of_notMem h0not]
    have hbi : (Finset.Ico 1 x).filter (fun n => ∃ p ∈ S, n % p = 0) =
        S.biUnion (fun p => (Finset.Ico 1 x).filter (fun n => n % p = 0)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      tauto
    have hpw : (S : Set ℕ).PairwiseDisjoint
        (fun p => (Finset.Ico 1 x).filter (fun n => n % p = 0)) := by
      intro p hp q hq hpq
      refine Finset.disjoint_left.mpr fun n hnp hnq => ?_
      rw [Finset.mem_filter, Finset.mem_Ico] at hnp hnq
      have hcop : Nat.Coprime p q :=
        (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
      have hdvd : p * q ∣ n :=
        hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hnp.2) (Nat.dvd_of_mod_eq_zero hnq.2)
      have hle : p * q ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hbig : x ≤ p * q := hlarge p hp q hq hpq
      omega
    rw [hbi, Finset.card_biUnion hpw, Nat.add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : 0 < p := (hprime p hp).pos
    have hbij : ((Finset.Ico 1 x).filter (fun n => n % p = 0)).card =
        (Finset.range ((x - 1) / p)).card := by
      symm
      refine Finset.card_bij (fun k _ => p * (k + 1)) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_filter, Finset.mem_Ico]
        have hmul_le : p * (k + 1) ≤ x - 1 :=
          le_trans (Nat.mul_le_mul_left p hk) (Nat.mul_div_le (x - 1) p)
        refine ⟨⟨Nat.mul_pos hp_pos (Nat.succ_pos k), by omega⟩, Nat.mul_mod_right p (k + 1)⟩
      · intro k₁ _ k₂ _ heq
        have := Nat.eq_of_mul_eq_mul_left hp_pos heq
        omega
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Ico] at hn
        have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hn.2
        have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp_pos
        have hle : n / p ≤ (x - 1) / p := Nat.div_le_div_right (by omega)
        refine ⟨n / p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hsub : n / p - 1 + 1 = n / p := Nat.sub_add_cancel hpos
        rw [hsub]
        exact Nat.mul_div_cancel' hdvd
    rw [hbij, Finset.card_range]
  · simp only [hcond, ↓reduceIte, Nat.zero_add]
    by_cases hx : x = 0
    · subst hx
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.zero_sub,
        Nat.zero_div, Finset.sum_const_zero]
    · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hne => hcond ⟨hne, by omega⟩)
      subst hS
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
        Finset.card_empty, Finset.sum_empty]

lemma c2_disjoint_shifted_large_primes_cover {x a : ℕ} {S : Finset ℕ}
    (ha : a < x)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlarge : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ≤ p * q) :
    ((Finset.range x).filter (fun n => ∃ p ∈ S, n % p = a % p)).card =
      (if S.Nonempty then 1 else 0) + ∑ p ∈ S, (a / p + (x - 1 - a) / p) := by
  by_cases hSne : S.Nonempty
  · simp only [hSne, ↓reduceIte]
    set R : Finset ℕ := (Finset.range x).erase a
    have hsplit : (Finset.range x).filter (fun n => ∃ p ∈ S, n % p = a % p) =
        insert a (R.filter (fun n => ∃ p ∈ S, n % p = a % p)) := by
      ext n
      simp only [R, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hnx, hex⟩
        by_cases hna : n = a
        · exact Or.inl hna
        · exact Or.inr ⟨⟨hna, hnx⟩, hex⟩
      · rintro (rfl | ⟨⟨_, hnx⟩, hex⟩)
        · rcases hSne with ⟨p, hp⟩
          exact ⟨ha, p, hp, rfl⟩
        · exact ⟨hnx, hex⟩
    have hanot : a ∉ R.filter (fun n => ∃ p ∈ S, n % p = a % p) := by
      simp only [R, Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hsplit, Finset.card_insert_of_notMem hanot]
    have hbi : R.filter (fun n => ∃ p ∈ S, n % p = a % p) =
        S.biUnion (fun p => R.filter (fun n => n % p = a % p)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      tauto
    have hmod_dvd : ∀ p u v : ℕ, u ≤ v → u % p = v % p → p ∣ v - u := by
      intro p u v huv hmod
      refine ⟨v / p - u / p, ?_⟩
      have hu := Nat.div_add_mod u p
      have hv := Nat.div_add_mod v p
      have hdiv : u / p ≤ v / p := Nat.div_le_div_right huv
      rw [Nat.mul_sub_left_distrib]
      omega
    have hpw : (S : Set ℕ).PairwiseDisjoint (fun p => R.filter (fun n => n % p = a % p)) := by
      intro p hp q hq hpq
      refine Finset.disjoint_left.mpr fun n hnp hnq => ?_
      simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hnp hnq
      have hcop : Nat.Coprime p q :=
        (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
      have hbig : x ≤ p * q := hlarge p hp q hq hpq
      by_cases hna : n < a
      · have hdvd : p * q ∣ a - n :=
          hcop.mul_dvd_of_dvd_of_dvd
            (hmod_dvd p n a (le_of_lt hna) hnp.2)
            (hmod_dvd q n a (le_of_lt hna) hnq.2)
        have hle : p * q ≤ a - n := Nat.le_of_dvd (by omega) hdvd
        omega
      · have han : a < n := by omega
        have hdvd : p * q ∣ n - a :=
          hcop.mul_dvd_of_dvd_of_dvd
            (hmod_dvd p a n (le_of_lt han) hnp.2.symm)
            (hmod_dvd q a n (le_of_lt han) hnq.2.symm)
        have hle : p * q ≤ n - a := Nat.le_of_dvd (by omega) hdvd
        omega
    rw [hbi, Finset.card_biUnion hpw, Nat.add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : 0 < p := (hprime p hp).pos
    have hside_split : R.filter (fun n => n % p = a % p) =
        (R.filter (fun n => n < a ∧ n % p = a % p)) ∪
          (R.filter (fun n => a < n ∧ n % p = a % p)) := by
      ext n
      simp only [R, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      constructor
      · rintro ⟨⟨hne, hnx⟩, hmod⟩
        by_cases hlt : n < a
        · exact Or.inl ⟨⟨hne, hnx⟩, hlt, hmod⟩
        · exact Or.inr ⟨⟨hne, hnx⟩, by omega, hmod⟩
      · rintro (⟨hR, _, hmod⟩ | ⟨hR, _, hmod⟩) <;> exact ⟨hR, hmod⟩
    have hside_disj : Disjoint (R.filter (fun n => n < a ∧ n % p = a % p))
        (R.filter (fun n => a < n ∧ n % p = a % p)) := by
      refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
      have := (Finset.mem_filter.mp h1).2.1
      have := (Finset.mem_filter.mp h2).2.1
      omega
    rw [hside_split, Finset.card_union_of_disjoint hside_disj]
    have hleft : (R.filter (fun n => n < a ∧ n % p = a % p)).card = a / p := by
      rw [← Finset.card_range (a / p)]
      symm
      refine Finset.card_bij (fun k _ => a - p * (k + 1)) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        have hmul_le : p * (k + 1) ≤ a :=
          le_trans (Nat.mul_le_mul_left p hk) (Nat.mul_div_le a p)
        have hmul_pos : 0 < p * (k + 1) := Nat.mul_pos hp_pos (Nat.succ_pos k)
        simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
        have hsum : (a - p * (k + 1)) + p * (k + 1) = a := Nat.sub_add_cancel hmul_le
        have hmod := Nat.add_mul_mod_self_left (a - p * (k + 1)) p (k + 1)
        rw [hsum] at hmod
        exact hmod.symm
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_range] at hk₁ hk₂
        have h1 : p * (k₁ + 1) ≤ a := le_trans (Nat.mul_le_mul_left p hk₁) (Nat.mul_div_le a p)
        have h2 : p * (k₂ + 1) ≤ a := le_trans (Nat.mul_le_mul_left p hk₂) (Nat.mul_div_le a p)
        have hmul_eq : p * (k₁ + 1) = p * (k₂ + 1) := by omega
        have := Nat.eq_of_mul_eq_mul_left hp_pos hmul_eq
        omega
      · intro n hn
        simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hn
        have hdvd : p ∣ a - n := hmod_dvd p n a (le_of_lt hn.2.1) hn.2.2
        have hpos : 1 ≤ (a - n) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp_pos
        have hle : (a - n) / p ≤ a / p := Nat.div_le_div_right (by omega)
        refine ⟨(a - n) / p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hsub : (a - n) / p - 1 + 1 = (a - n) / p := Nat.sub_add_cancel hpos
        rw [hsub, Nat.mul_div_cancel' hdvd]
        omega
    have hright : (R.filter (fun n => a < n ∧ n % p = a % p)).card = (x - 1 - a) / p := by
      rw [← Finset.card_range ((x - 1 - a) / p)]
      symm
      refine Finset.card_bij (fun k _ => a + p * (k + 1)) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        have hmul_le : p * (k + 1) ≤ x - 1 - a :=
          le_trans (Nat.mul_le_mul_left p hk) (Nat.mul_div_le (x - 1 - a) p)
        have hmul_pos : 0 < p * (k + 1) := Nat.mul_pos hp_pos (Nat.succ_pos k)
        simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega, Nat.add_mul_mod_self_left a p (k + 1)⟩
      · intro k₁ _ k₂ _ heq
        have hmul_eq : p * (k₁ + 1) = p * (k₂ + 1) := by omega
        have := Nat.eq_of_mul_eq_mul_left hp_pos hmul_eq
        omega
      · intro n hn
        simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hn
        have hdvd : p ∣ n - a := hmod_dvd p a n (le_of_lt hn.2.1) hn.2.2.symm
        have hpos : 1 ≤ (n - a) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp_pos
        have hle : (n - a) / p ≤ (x - 1 - a) / p := Nat.div_le_div_right (by omega)
        refine ⟨(n - a) / p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hsub : (n - a) / p - 1 + 1 = (n - a) / p := Nat.sub_add_cancel hpos
        rw [hsub, Nat.mul_div_cancel' hdvd]
        omega
    rw [hleft, hright]
  · simp only [hSne, ↓reduceIte, Nat.zero_add]
    have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hS
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
      Finset.card_empty, Finset.sum_empty]

def c2_posSmoothBy (x : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.Ico 1 x).filter (fun m => m.primeFactors ⊆ P)

lemma c2_posSmoothBy_inv_rpow_sum_le (x : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {σ : ℝ} (hσ : 0 < σ) :
    ∑ m ∈ c2_posSmoothBy x P, ((m : ℝ) ^ σ)⁻¹ ≤
      ∏ p ∈ P, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : c2_posSmoothBy x ∅ ⊆ {1} := by
      intro m hm
      simp only [c2_posSmoothBy, Finset.mem_filter, Finset.mem_Ico] at hm
      rw [Finset.mem_singleton]
      by_contra hm1
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hm1
      have hmem : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
      exact Finset.notMem_empty p (hm.2 hmem)
    calc
      ∑ m ∈ c2_posSmoothBy x ∅, ((m : ℝ) ^ σ)⁻¹
          ≤ ∑ m ∈ ({1} : Finset ℕ), ((m : ℝ) ^ σ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp only [Finset.sum_singleton, Nat.cast_one, Real.one_rpow, inv_one]
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have ihP := ih hP'
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpσ_gt : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
    have hq0 : 0 ≤ ((p : ℝ) ^ σ)⁻¹ := by positivity
    have hq1 : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpσ_gt
    let f : ℕ → ℕ × ℕ := fun m => (m.factorization p, m / p ^ (m.factorization p))
    have hf_maps : ∀ m ∈ c2_posSmoothBy x (insert p P),
        f m ∈ Finset.range x ×ˢ c2_posSmoothBy x P := by
      intro m hm
      simp only [c2_posSmoothBy, Finset.mem_filter, Finset.mem_Ico] at hm
      have hm1 : 1 ≤ m := hm.1.1
      have hmx : m < x := hm.1.2
      have hm_pos : 0 < m := by omega
      have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
      have hmul : p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m :=
        Nat.mul_div_cancel' hdvd
      have hk_lt : m.factorization p < x := by
        have h1 : m.factorization p < 2 ^ (m.factorization p) := Nat.lt_two_pow_self
        have h2 : 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) :=
          Nat.pow_le_pow_left hp.two_le _
        have h3 : p ^ (m.factorization p) ≤ m := Nat.le_of_dvd hm_pos hdvd
        exact lt_trans (lt_of_lt_of_le (lt_of_lt_of_le h1 h2) h3) hmx
      have hm'_pos : 1 ≤ m / p ^ (m.factorization p) :=
        Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) (Nat.pow_pos hp.pos)
      have hm'_lt : m / p ^ (m.factorization p) < x :=
        lt_of_le_of_lt (Nat.div_le_self m _) hmx
      have hm'_smooth : (m / p ^ (m.factorization p)).primeFactors ⊆ P := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        have hqm : q ∣ m := dvd_trans hq.2.1 ⟨p ^ (m.factorization p), by rw [mul_comm, hmul]⟩
        have hqins : q ∈ insert p P := hm.2 (Nat.mem_primeFactors.mpr ⟨hq.1, hqm, by omega⟩)
        rcases Finset.mem_insert.mp hqins with rfl | hqP
        · exact False.elim ((Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hm_pos)) hq.2.1)
        · exact hqP
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm'_pos, hm'_lt⟩, hm'_smooth⟩⟩
    have hf_inj : Set.InjOn f (c2_posSmoothBy x (insert p P)) := by
      intro m₁ _ m₂ _ heq
      have h1 : p ^ (m₁.factorization p) * (m₁ / p ^ (m₁.factorization p)) = m₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ p)
      have h2 : p ^ (m₂.factorization p) * (m₂ / p ^ (m₂.factorization p)) = m₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ p)
      have hk := (Prod.mk.inj heq).1
      have hq := (Prod.mk.inj heq).2
      rw [← h1, ← h2, hq, hk]
    have hterm : ∀ m ∈ c2_posSmoothBy x (insert p P),
        ((m : ℝ) ^ σ)⁻¹ = (((p : ℝ) ^ σ)⁻¹) ^ (f m).1 * (((f m).2 : ℝ) ^ σ)⁻¹ := by
      intro m _
      have hmul : (m : ℝ) = (p : ℝ) ^ (m.factorization p) * ((m / p ^ (m.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
      rw [hmul, Real.mul_rpow (by positivity) (by positivity), mul_inv]
      congr 1
      rw [← Real.rpow_natCast (p : ℝ) (m.factorization p), ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast, inv_pow]
    have hsum_eq : ∑ m ∈ c2_posSmoothBy x (insert p P), ((m : ℝ) ^ σ)⁻¹ =
        ∑ km ∈ (c2_posSmoothBy x (insert p P)).image f,
          (((p : ℝ) ^ σ)⁻¹) ^ km.1 * ((km.2 : ℝ) ^ σ)⁻¹ := by
      rw [Finset.sum_image (fun a ha b hb h => hf_inj ha hb h)]
      exact Finset.sum_congr rfl hterm
    have himg_sub : (c2_posSmoothBy x (insert p P)).image f ⊆ Finset.range x ×ˢ c2_posSmoothBy x P := by
      intro km hkm
      rcases Finset.mem_image.mp hkm with ⟨m, hm, rfl⟩
      exact hf_maps m hm
    have hsum_le_prod :
        ∑ km ∈ Finset.range x ×ˢ c2_posSmoothBy x P,
          (((p : ℝ) ^ σ)⁻¹) ^ km.1 * ((km.2 : ℝ) ^ σ)⁻¹ =
        (∑ k ∈ Finset.range x, (((p : ℝ) ^ σ)⁻¹) ^ k) *
          (∑ m' ∈ c2_posSmoothBy x P, ((m' : ℝ) ^ σ)⁻¹) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have hgeom : ∑ k ∈ Finset.range x, (((p : ℝ) ^ σ)⁻¹) ^ k ≤ (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ :=
      c1_geom_sum_le_inv_one_sub hq0 hq1 x
    have hsum_nonneg : 0 ≤ ∑ m' ∈ c2_posSmoothBy x P, ((m' : ℝ) ^ σ)⁻¹ :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hgeom_nonneg : 0 ≤ (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := inv_nonneg.mpr (by linarith)
    rw [Finset.prod_insert hpP, hsum_eq]
    calc
      ∑ km ∈ (c2_posSmoothBy x (insert p P)).image f,
          (((p : ℝ) ^ σ)⁻¹) ^ km.1 * ((km.2 : ℝ) ^ σ)⁻¹
          ≤ ∑ km ∈ Finset.range x ×ˢ c2_posSmoothBy x P,
              (((p : ℝ) ^ σ)⁻¹) ^ km.1 * ((km.2 : ℝ) ^ σ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
      _ = (∑ k ∈ Finset.range x, (((p : ℝ) ^ σ)⁻¹) ^ k) *
            (∑ m' ∈ c2_posSmoothBy x P, ((m' : ℝ) ^ σ)⁻¹) := hsum_le_prod
      _ ≤ (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ * ∏ q ∈ P, (1 - ((q : ℝ) ^ σ)⁻¹)⁻¹ :=
            mul_le_mul hgeom ihP hsum_nonneg hgeom_nonneg

lemma c2_posSmooth_inv_rpow_sum_le_euler (x y : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ m ∈ c1_posSmoothUpTo x y, ((m : ℝ) ^ σ)⁻¹ ≤
      ∏ p ∈ Erdos467.primesUpTo y, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
  have heq : c1_posSmoothUpTo x y = c2_posSmoothBy x (Erdos467.primesUpTo y) := by
    ext m
    simp only [c1_posSmoothUpTo, c2_posSmoothBy, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hsmooth⟩
      refine ⟨hm, fun p hp => ?_⟩
      have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
      simp only [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hprime.two_le, hsmooth p hp⟩, hprime⟩
    · rintro ⟨hm, hsub⟩
      refine ⟨hm, fun p hp => ?_⟩
      have hmem : p ∈ Erdos467.primesUpTo y := hsub hp
      simp only [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hmem
      exact hmem.1.2
  rw [heq]
  refine c2_posSmoothBy_inv_rpow_sum_le x (Erdos467.primesUpTo y) ?_ hσ
  intro p hp
  simp only [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
  exact hp.2

lemma c2_rankin_exp_bound (x y : ℕ) {σ : ℝ} (hσ_half : (1 / 2 : ℝ) ≤ σ) (hσ_lt : σ < 1) :
    ((c1_posSmoothUpTo x y).card : ℝ) ≤
      (x : ℝ) ^ σ * Real.exp (4 * (y : ℝ) ^ (1 - σ) / (1 - σ)) := by
  have hσ_pos : 0 < σ := by linarith
  have h1 := c1_rankin_posSmooth_sum_le x y σ hσ_pos
  have h2 := c2_posSmooth_inv_rpow_sum_le_euler x y hσ_pos
  have h2_pow : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h43 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hnn : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have hterm : ∀ p ∈ Erdos467.primesUpTo y,
      (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ ≤ Real.exp (4 * ((p : ℝ) ^ σ)⁻¹) := by
    intro p hp
    simp only [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
    have hpow_ge : (4 / 3 : ℝ) ≤ (p : ℝ) ^ σ :=
      le_trans h43 (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_half)
        (Real.rpow_le_rpow (by norm_num) hp2 (le_of_lt hσ_pos)))
    have hinv_mul : ((p : ℝ) ^ σ)⁻¹ * (p : ℝ) ^ σ = 1 :=
      inv_mul_cancel₀ (by linarith)
    have hu_nn : 0 ≤ ((p : ℝ) ^ σ)⁻¹ := by positivity
    have hu_le : ((p : ℝ) ^ σ)⁻¹ ≤ 3 / 4 := by nlinarith
    have hu_lt : ((p : ℝ) ^ σ)⁻¹ < 1 := by linarith
    have hfrac : ((p : ℝ) ^ σ)⁻¹ / (1 - ((p : ℝ) ^ σ)⁻¹) ≤ 4 * ((p : ℝ) ^ σ)⁻¹ :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    exact le_trans (c1_inv_one_sub_le_exp hu_lt) (Real.exp_le_exp.mpr hfrac)
  have hnonneg : ∀ p ∈ Erdos467.primesUpTo y, 0 ≤ (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ := by
    intro p hp
    simp only [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.one_lt
    have hpσ : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ_pos
    have hu1 : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpσ
    exact inv_nonneg.mpr (by linarith)
  have hprod_aux : ∀ S : Finset ℕ,
      (∀ p ∈ S, 0 ≤ (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹) →
      (∀ p ∈ S, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ ≤ Real.exp (4 * ((p : ℝ) ^ σ)⁻¹)) →
      ∏ p ∈ S, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ ≤ Real.exp (∑ p ∈ S, 4 * ((p : ℝ) ^ σ)⁻¹) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.prod_empty, Finset.sum_empty, Real.exp_zero, le_refl]
    | @insert a s has ih =>
      intro h0 h1s
      rw [Finset.prod_insert has, Finset.sum_insert has, Real.exp_add]
      exact mul_le_mul (h1s a (Finset.mem_insert_self a s))
        (ih (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
            (fun p hp => h1s p (Finset.mem_insert_of_mem hp)))
        (Finset.prod_nonneg fun p hp => h0 p (Finset.mem_insert_of_mem hp))
        (le_of_lt (Real.exp_pos _))
  have hprod := hprod_aux (Erdos467.primesUpTo y) hnonneg hterm
  have hsub : Erdos467.primesUpTo y ⊆ Finset.Icc 1 y := by
    intro p hp
    simp only [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    exact Finset.mem_Icc.mpr ⟨by omega, hp.1.2⟩
  have hsum_le : ∑ p ∈ Erdos467.primesUpTo y, 4 * ((p : ℝ) ^ σ)⁻¹ ≤
      4 * (y : ℝ) ^ (1 - σ) / (1 - σ) := by
    rw [← Finset.mul_sum, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (c1_inv_rpow_sum_le_div y hσ_pos hσ_lt)
  calc
    ((c1_posSmoothUpTo x y).card : ℝ)
        ≤ (x : ℝ) ^ σ * ∑ m ∈ c1_posSmoothUpTo x y, ((m : ℝ) ^ σ)⁻¹ := h1
    _ ≤ (x : ℝ) ^ σ * ∏ p ∈ Erdos467.primesUpTo y, (1 - ((p : ℝ) ^ σ)⁻¹)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (x : ℝ) ^ σ * Real.exp (∑ p ∈ Erdos467.primesUpTo y, 4 * ((p : ℝ) ^ σ)⁻¹) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (x : ℝ) ^ σ * Real.exp (4 * (y : ℝ) ^ (1 - σ) / (1 - σ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (by positivity)

lemma c2_rankin_sqrt_log_bound {x : ℕ} (hx : Real.exp 1600 ≤ (x : ℝ)) :
    let y : ℕ := Nat.floor (Real.exp (Real.sqrt (Real.log (x : ℝ)) / 20))
    ((c1_posSmoothUpTo x y).card : ℝ) ≤
      (x : ℝ) * Real.exp (-19 * Real.sqrt (Real.log (x : ℝ))) := by
  intro y
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (Real.exp_pos 1600) hx
  have hlog_ge : (1600 : ℝ) ≤ Real.log (x : ℝ) := (Real.le_log_iff_exp_le hx_pos).mpr hx
  set L : ℝ := Real.sqrt (Real.log (x : ℝ))
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  have hL_sq : L ^ 2 = Real.log (x : ℝ) := Real.sq_sqrt (by linarith)
  have hL_ge : (40 : ℝ) ≤ L := by nlinarith
  have hL_pos : 0 < L := by linarith
  set δ : ℝ := 20 / L
  set σ : ℝ := 1 - δ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := (div_le_iff₀ hL_pos).mpr (by linarith)
  have hσ_half : (1 / 2 : ℝ) ≤ σ := by linarith
  have hσ_lt : σ < 1 := by linarith
  have h1sub : 1 - σ = δ := by ring
  have hmain := c2_rankin_exp_bound x y hσ_half hσ_lt
  rw [h1sub] at hmain
  have hx_rpow : (x : ℝ) ^ σ = (x : ℝ) * Real.exp (-20 * L) := by
    rw [Real.rpow_def_of_pos hx_pos]
    have hexp_eq : Real.log (x : ℝ) * σ = Real.log (x : ℝ) + (-20 * L) := by
      have hmul : Real.log (x : ℝ) * δ = 20 * L := by
        rw [← hL_sq]
        dsimp only [δ]
        field_simp
      dsimp only [σ]
      linarith
    rw [hexp_eq, Real.exp_add, Real.exp_log hx_pos]
  have hy_le : (y : ℝ) ≤ Real.exp (L / 20) := Nat.floor_le (Real.exp_nonneg _)
  have hy_rpow : (y : ℝ) ^ δ ≤ 3 := by
    calc
      (y : ℝ) ^ δ ≤ (Real.exp (L / 20)) ^ δ :=
        Real.rpow_le_rpow (Nat.cast_nonneg y) hy_le (le_of_lt hδ_pos)
      _ = Real.exp (L / 20 * δ) := (Real.exp_mul (L / 20) δ).symm
      _ = Real.exp 1 := by
        congr 1
        dsimp only [δ]
        field_simp
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexp_tail : 4 * (y : ℝ) ^ δ / δ ≤ L := by
    have hnum : 4 * (y : ℝ) ^ δ ≤ 12 := by linarith
    have hdiv : 4 * (y : ℝ) ^ δ / δ ≤ 12 / δ := div_le_div_of_nonneg_right hnum (le_of_lt hδ_pos)
    have h12 : 12 / δ = 3 * L / 5 := by
      dsimp only [δ]
      field_simp
      ring
    linarith
  calc
    ((c1_posSmoothUpTo x y).card : ℝ)
        ≤ (x : ℝ) ^ σ * Real.exp (4 * (y : ℝ) ^ δ / δ) := hmain
    _ = (x : ℝ) * Real.exp (-20 * L) * Real.exp (4 * (y : ℝ) ^ δ / δ) := by rw [hx_rpow]
    _ ≤ (x : ℝ) * Real.exp (-20 * L) * Real.exp L :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_tail) (by positivity)
    _ = (x : ℝ) * Real.exp (-19 * L) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

lemma c2_four_pow_le_centralBinom (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m :=
  Nat.four_pow_le_two_mul_add_one_mul_centralBinom m

lemma c2_primeFactors_centralBinom_le {m p : ℕ}
    (hp : p ∈ (Nat.centralBinom m).primeFactors) : p ≤ 2 * m := by
  have hmem := Nat.mem_primeFactors.mp hp
  have hmul := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hdvd : p ∣ (2 * m).factorial :=
    dvd_trans hmem.2.1 ⟨m.factorial * (2 * m - m).factorial, by
      rw [Nat.centralBinom, ← mul_assoc, hmul]⟩
  exact hmem.1.dvd_factorial.mp hdvd

lemma c2_posSmoothUpTo_mono {x₁ x₂ y : ℕ} (hx : x₁ ≤ x₂) :
    (c1_posSmoothUpTo x₁ y).card ≤ (c1_posSmoothUpTo x₂ y).card := by
  refine Finset.card_le_card fun m hm => ?_
  simp only [c1_posSmoothUpTo, Finset.mem_filter, Finset.mem_Ico] at hm ⊢
  exact ⟨⟨hm.1.1, lt_of_lt_of_le hm.1.2 hx⟩, hm.2⟩

lemma c2_log_le_four_sqrt_sqrt {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by
  set s : ℝ := Real.sqrt (Real.sqrt u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu)
  have hs2 : s ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have hs4 : s ^ 4 = u := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt u) ^ 2 := by rw [hs2]
      _ = u := Real.sq_sqrt (le_of_lt hu)
  have hlog : Real.log u = 4 * Real.log s := by
    rw [← hs4, Real.log_pow]
    norm_num
  have hle : Real.log s ≤ s := by
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  linarith

lemma c2_exp_19_ge_8640_sq {L : ℝ} (hL : 40 ≤ L) :
    8640 * L ^ 2 ≤ Real.exp (19 * L) := by
  have h1 : 6 * L ≤ Real.exp (6 * L) := by linarith [Real.add_one_le_exp (6 * L)]
  have h2 : 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h6_nn : 0 ≤ 6 * L := by linarith
  have hexp_eq : Real.exp (19 * L) =
      Real.exp (6 * L) * Real.exp (6 * L) * Real.exp (6 * L) * Real.exp L := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hsq : (6 * L) * (6 * L) ≤ Real.exp (6 * L) * Real.exp (6 * L) :=
    mul_le_mul h1 h1 h6_nn (le_of_lt (Real.exp_pos _))
  have hcube : (6 * L) * (6 * L) * (6 * L) ≤
      Real.exp (6 * L) * Real.exp (6 * L) * Real.exp (6 * L) :=
    mul_le_mul hsq h1 h6_nn (by positivity)
  have hprod : (6 * L) * (6 * L) * (6 * L) * 1 ≤
      Real.exp (6 * L) * Real.exp (6 * L) * Real.exp (6 * L) * Real.exp L :=
    mul_le_mul hcube h2 (by norm_num) (by positivity)
  rw [← hexp_eq] at hprod
  nlinarith

lemma c2_centralBinom_le_prime_split_prod {x : ℕ} (hx : 6 ≤ x) :
    let m := x / 2
    4 ^ m ≤ (2 * m + 1) * (2 * m) ^ ((2 * m).sqrt + 1) * 4 ^ (2 * m / 3) *
      (2 * m) ^ ((Erdos467.primesUpTo x).filter (fun p => x / 2 < p)).card := by
  intro m
  have hm3 : 3 ≤ m := by omega
  have h2m_le : 2 * m ≤ x := by omega
  have h2m_pos : 0 < 2 * m := by omega
  have hcb := c2_four_pow_le_centralBinom m
  suffices hmain : m.centralBinom ≤
      (2 * m) ^ ((2 * m).sqrt + 1) * 4 ^ (2 * m / 3) *
        (2 * m) ^ ((Erdos467.primesUpTo x).filter (fun p => x / 2 < p)).card by
    have hmul := Nat.mul_le_mul_left (2 * m + 1) hmain
    calc
      4 ^ m ≤ (2 * m + 1) * m.centralBinom := hcb
      _ ≤ (2 * m + 1) * ((2 * m) ^ ((2 * m).sqrt + 1) * 4 ^ (2 * m / 3) *
            (2 * m) ^ ((Erdos467.primesUpTo x).filter (fun p => x / 2 < p)).card) := hmul
      _ = (2 * m + 1) * (2 * m) ^ ((2 * m).sqrt + 1) * 4 ^ (2 * m / 3) *
            (2 * m) ^ ((Erdos467.primesUpTo x).filter (fun p => x / 2 < p)).card := by ring
  set S : Finset ℕ := m.centralBinom.primeFactors
  have hprod_eq : ∏ p ∈ S, p ^ (m.centralBinom.factorization p) = m.centralBinom := by
    dsimp only [S]
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (Nat.centralBinom_pos m))
  have hp_pow_le : ∀ p ∈ S, p ^ (m.centralBinom.factorization p) ≤ 2 * m := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hlog : m.centralBinom.factorization p ≤ Nat.log p (2 * m) := by
      rw [Nat.centralBinom]
      exact Nat.factorization_choose_le_log
    exact le_trans (Nat.pow_le_pow_right hp_prime.pos hlog)
      (Nat.pow_log_le_self p (Nat.ne_of_gt h2m_pos))
  have hsqrt_le_m : (2 * m).sqrt ≤ m := by
    by_contra hlt
    have hge : m + 1 ≤ (2 * m).sqrt := by omega
    have hsq : (m + 1) * (m + 1) ≤ (2 * m).sqrt * (2 * m).sqrt := Nat.mul_le_mul hge hge
    have hle : (2 * m).sqrt * (2 * m).sqrt ≤ 2 * m := Nat.sqrt_le (2 * m)
    nlinarith
  set S₁ : Finset ℕ := S.filter (fun p => p ≤ (2 * m).sqrt)
  set S₂ : Finset ℕ := S.filter (fun p => (2 * m).sqrt < p ∧ p ≤ 2 * m / 3)
  set S₃ : Finset ℕ := S.filter (fun p => m < p)
  have hdisj12 : Disjoint S₁ S₂ := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have hp1 : p ≤ (2 * m).sqrt := (Finset.mem_filter.mp h1).2
    have hp2 : (2 * m).sqrt < p := (Finset.mem_filter.mp h2).2.1
    omega
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
    refine Finset.disjoint_left.mpr fun p h12 h3 => ?_
    have hp3 : m < p := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have hp1 : p ≤ (2 * m).sqrt := (Finset.mem_filter.mp h1).2
      omega
    · have hp2 : p ≤ 2 * m / 3 := (Finset.mem_filter.mp h2).2.2
      omega
  have hS_eq : S = S₁ ∪ S₂ ∪ S₃ := by
    ext p
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpS
      by_cases h1 : p ≤ (2 * m).sqrt
      · exact Or.inl (Or.inl ⟨hpS, h1⟩)
      · by_cases h2 : p ≤ 2 * m / 3
        · exact Or.inl (Or.inr ⟨hpS, by omega, h2⟩)
        · by_cases h3 : m < p
          · exact Or.inr ⟨hpS, h3⟩
          · exfalso
            have hzero : m.centralBinom.factorization p = 0 :=
              Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
                (by omega) (by omega) (by omega)
            have hmem_supp : p ∈ m.centralBinom.factorization.support := by
              rw [Nat.support_factorization]
              exact hpS
            exact (Finsupp.mem_support_iff.mp hmem_supp) hzero
    · rintro ((⟨hpS, _⟩ | ⟨hpS, _⟩) | ⟨hpS, _⟩) <;> exact hpS
  have hS1_le : ∏ p ∈ S₁, p ^ (m.centralBinom.factorization p) ≤
      (2 * m) ^ ((2 * m).sqrt + 1) := by
    have hsub1 : S₁ ⊆ Finset.range ((2 * m).sqrt + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
    have hcard1 : S₁.card ≤ (2 * m).sqrt + 1 := by
      calc
        S₁.card ≤ (Finset.range ((2 * m).sqrt + 1)).card := Finset.card_le_card hsub1
        _ = (2 * m).sqrt + 1 := Finset.card_range _
    calc
      ∏ p ∈ S₁, p ^ (m.centralBinom.factorization p)
          ≤ ∏ _p ∈ S₁, (2 * m) :=
            Finset.prod_le_prod' fun p hp => hp_pow_le p (Finset.mem_filter.mp hp).1
      _ = (2 * m) ^ S₁.card := Finset.prod_const (2 * m)
      _ ≤ (2 * m) ^ ((2 * m).sqrt + 1) := Nat.pow_le_pow_right h2m_pos hcard1
  have hS2_le : ∏ p ∈ S₂, p ^ (m.centralBinom.factorization p) ≤ 4 ^ (2 * m / 3) := by
    have hpow1 : ∀ p ∈ S₂, p ^ (m.centralBinom.factorization p) ≤ p := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hp_gt : (2 * m).sqrt < p := (Finset.mem_filter.mp hp).2.1
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpS).1
      have hfac_le1 : m.centralBinom.factorization p ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ m.centralBinom.factorization p := by omega
        have hp2_le : p ^ 2 ≤ 2 * m :=
          le_trans (Nat.pow_le_pow_right hp_prime.pos h2) (hp_pow_le p hpS)
        have hlt : 2 * m < ((2 * m).sqrt + 1) * ((2 * m).sqrt + 1) := Nat.lt_succ_sqrt (2 * m)
        have hsq : ((2 * m).sqrt + 1) * ((2 * m).sqrt + 1) ≤ p * p :=
          Nat.mul_le_mul (by omega) (by omega)
        have hpsq : p ^ 2 = p * p := sq p
        omega
      calc
        p ^ (m.centralBinom.factorization p) ≤ p ^ 1 :=
          Nat.pow_le_pow_right hp_prime.pos hfac_le1
        _ = p := pow_one p
    have hsub2 : S₂ ⊆ (Finset.range (2 * m / 3 + 1)).filter Nat.Prime := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hp_le : p ≤ 2 * m / 3 := (Finset.mem_filter.mp hp).2.2
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpS).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩
    calc
      ∏ p ∈ S₂, p ^ (m.centralBinom.factorization p)
          ≤ ∏ p ∈ S₂, p := Finset.prod_le_prod' hpow1
      _ ≤ ∏ p ∈ (Finset.range (2 * m / 3 + 1)).filter Nat.Prime, p :=
          Finset.prod_le_prod_of_subset_of_one_le hsub2 fun p hp _ =>
            (Finset.mem_filter.mp hp).2.pos
      _ = primorial (2 * m / 3) := rfl
      _ ≤ 4 ^ (2 * m / 3) := primorial_le_four_pow (2 * m / 3)
  have hS3_le : ∏ p ∈ S₃, p ^ (m.centralBinom.factorization p) ≤
      (2 * m) ^ ((Erdos467.primesUpTo x).filter (fun p => x / 2 < p)).card := by
    have hsub3 : S₃ ⊆ (Erdos467.primesUpTo x).filter (fun p => x / 2 < p) := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hp_gt : m < p := (Finset.mem_filter.mp hp).2
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpS).1
      have hp_le : p ≤ 2 * m := c2_primeFactors_centralBinom_le hpS
      refine Finset.mem_filter.mpr ⟨?_, hp_gt⟩
      simp only [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_prime.two_le, le_trans hp_le h2m_le⟩, hp_prime⟩
    have hcard3 : S₃.card ≤ ((Erdos467.primesUpTo x).filter (fun p => x / 2 < p)).card :=
      Finset.card_le_card hsub3
    calc
      ∏ p ∈ S₃, p ^ (m.centralBinom.factorization p)
          ≤ ∏ _p ∈ S₃, (2 * m) :=
            Finset.prod_le_prod' fun p hp => hp_pow_le p (Finset.mem_filter.mp hp).1
      _ = (2 * m) ^ S₃.card := Finset.prod_const (2 * m)
      _ ≤ (2 * m) ^ ((Erdos467.primesUpTo x).filter (fun p => x / 2 < p)).card :=
            Nat.pow_le_pow_right h2m_pos hcard3
  rw [← hprod_eq, hS_eq, Finset.prod_union hdisj123, Finset.prod_union hdisj12]
  exact Nat.mul_le_mul (Nat.mul_le_mul hS1_le hS2_le) hS3_le

lemma c3_toy_concentrated_fiber_beats_greedy {U R : Finset ℕ} {p : ℕ}
    (_hU : U.Nonempty) (hR : R.Nonempty) (hR_sub : R ⊆ Finset.range p)
    (hsupp : ∀ n ∈ U, n % p ∈ R) :
    ∃ r < p, U.card ≤ R.card * (U.filter (fun n => n % p = r)).card := by
  obtain ⟨r, hrR, hmax⟩ :=
    Finset.exists_max_image R (fun j => (U.filter (fun n => n % p = j)).card) hR
  refine ⟨r, Finset.mem_range.mp (hR_sub hrR), ?_⟩
  have hfib : U.card = ∑ j ∈ R, (U.filter (fun n => n % p = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun n hn => hsupp n hn)
  calc
    U.card = ∑ j ∈ R, (U.filter (fun n => n % p = j)).card := hfib
    _ ≤ ∑ _j ∈ R, (U.filter (fun n => n % p = r)).card :=
      Finset.sum_le_sum (fun j hj => hmax j hj)
    _ = R.card * (U.filter (fun n => n % p = r)).card := by
      simp only [Finset.sum_const, smul_eq_mul]

lemma c3_multi_hit_excess_step {U : Finset ℕ} {p k : ℕ} (hU : U.Nonempty) (hp : 0 < p)
    (hcoll : k * U.card ≤ U.card +
      ((U ×ˢ U).filter (fun ab => ab.1 ≠ ab.2 ∧ ab.1 % p = ab.2 % p)).card) :
    ∃ r < p, (U.filter (fun n => n % p ≠ r)).card + k ≤ U.card := by
  obtain ⟨r, hrp, hbound⟩ := c2_multi_hit_collision_bound hU hp
  have hmul : U.card * k ≤ U.card * (U.filter (fun n => n % p = r)).card := by
    calc
      U.card * k = k * U.card := Nat.mul_comm _ _
      _ ≤ U.card + ((U ×ˢ U).filter (fun ab => ab.1 ≠ ab.2 ∧ ab.1 % p = ab.2 % p)).card := hcoll
      _ ≤ U.card * (U.filter (fun n => n % p = r)).card := hbound
  have hk : k ≤ (U.filter (fun n => n % p = r)).card :=
    Nat.le_of_mul_le_mul_left hmul hU.card_pos
  have hdisj : Disjoint (U.filter (fun n => n % p = r)) (U.filter (fun n => n % p ≠ r)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    exact (Finset.mem_filter.mp hn2).2 (Finset.mem_filter.mp hn1).2
  have hunion :
      (U.filter (fun n => n % p = r)) ∪ (U.filter (fun n => n % p ≠ r)) = U := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, ne_eq]
    constructor
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    · intro hn
      by_cases h : n % p = r
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨hn, h⟩
  have hsplit :
      (U.filter (fun n => n % p = r)).card + (U.filter (fun n => n % p ≠ r)).card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨r, hrp, ?_⟩
  omega

lemma c3_log_le_harmonic_Ico (y : ℕ) (hy : 1 ≤ y) :
    Real.log (y : ℝ) ≤ ∑ m ∈ Finset.Ico 1 y, ((m : ℝ))⁻¹ := by
  induction y, hy using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, Real.log_one, Finset.Ico_self, Finset.sum_empty, le_refl]
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ ((k : ℝ))⁻¹ := by
      rw [← Real.log_div hk1pos.ne' hkpos.ne']
      have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + ((k : ℝ))⁻¹ := by
        push_cast
        field_simp [hkpos.ne']
      rw [hdiv]
      have hpos : (0 : ℝ) < 1 + ((k : ℝ))⁻¹ := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    rw [Finset.sum_Ico_succ_top hk]
    linarith

lemma c3_odd_primes_prod_one_sub_inv_le {y : ℕ} (hy : 2 ≤ y) :
    ∏ p ∈ (Erdos467.primesUpTo y).filter (fun p => p ≠ 2), (1 - (p : ℝ)⁻¹) ≤
      2 / Real.log (y : ℝ) := by
  have hlog_le : Real.log (y : ℝ) ≤ ∑ m ∈ Finset.Ico 1 y, ((m : ℝ))⁻¹ :=
    c3_log_le_harmonic_Ico y (by omega)
  have hsub : Finset.Ico 1 y ⊆ c1_posSmoothUpTo y y := by
    intro m hm
    unfold c1_posSmoothUpTo
    rw [Finset.mem_filter]
    refine ⟨hm, ?_⟩
    rw [Finset.mem_Ico] at hm
    intro p hp
    have hple : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hsum_le :
      ∑ m ∈ Finset.Ico 1 y, ((m : ℝ))⁻¹ ≤
        ∑ m ∈ c1_posSmoothUpTo y y, (((m : ℝ) ^ (1 : ℝ)))⁻¹ := by
    have h1 :
        ∑ m ∈ Finset.Ico 1 y, ((m : ℝ))⁻¹ =
          ∑ m ∈ Finset.Ico 1 y, (((m : ℝ) ^ (1 : ℝ)))⁻¹ := by
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [Real.rpow_one]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
  have heuler := c2_posSmooth_inv_rpow_sum_le_euler y y zero_lt_one
  have heuler' :
      ∑ m ∈ c1_posSmoothUpTo y y, (((m : ℝ) ^ (1 : ℝ)))⁻¹ ≤
        (∏ p ∈ Erdos467.primesUpTo y, (1 - (p : ℝ)⁻¹))⁻¹ := by
    calc
      ∑ m ∈ c1_posSmoothUpTo y y, (((m : ℝ) ^ (1 : ℝ)))⁻¹
          ≤ ∏ p ∈ Erdos467.primesUpTo y, (1 - ((p : ℝ) ^ (1 : ℝ))⁻¹)⁻¹ := heuler
      _ = ∏ p ∈ Erdos467.primesUpTo y, (1 - (p : ℝ)⁻¹)⁻¹ := by
        refine Finset.prod_congr rfl ?_
        intro p _
        rw [Real.rpow_one]
      _ = (∏ p ∈ Erdos467.primesUpTo y, (1 - (p : ℝ)⁻¹))⁻¹ := by
        rw [Finset.prod_inv_distrib]
  have h2mem : 2 ∈ Erdos467.primesUpTo y := by
    unfold Erdos467.primesUpTo
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_refl 2, hy⟩, Nat.prime_two⟩
  have hsplit :
      Erdos467.primesUpTo y =
        insert 2 ((Erdos467.primesUpTo y).filter (fun p => p ≠ 2)) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨hp, h2⟩
    · rintro (rfl | ⟨hp, _⟩)
      · exact h2mem
      · exact hp
  have h2notmem : 2 ∉ (Erdos467.primesUpTo y).filter (fun p => p ≠ 2) := by
    simp only [Finset.mem_filter, ne_eq, not_true_eq_false, and_false, not_false_eq_true]
  have hprod_split :
      ∏ p ∈ Erdos467.primesUpTo y, (1 - (p : ℝ)⁻¹) =
        (1 / 2 : ℝ) * ∏ p ∈ (Erdos467.primesUpTo y).filter (fun p => p ≠ 2), (1 - (p : ℝ)⁻¹) := by
    conv_lhs => rw [hsplit]
    rw [Finset.prod_insert h2notmem]
    norm_num
  have hprod_pos :
      0 < ∏ p ∈ (Erdos467.primesUpTo y).filter (fun p => p ≠ 2), (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_pos ?_
    intro p hp
    have hp_prime : Nat.Prime p := by
      have hp' := (Finset.mem_filter.mp hp).1
      unfold Erdos467.primesUpTo at hp'
      exact (Finset.mem_filter.mp hp').2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp_prime.two_le
    have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have hlog_pos : 0 < Real.log (y : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < y)
  have hcomb :
      Real.log (y : ℝ) ≤
        ((1 / 2 : ℝ) * ∏ p ∈ (Erdos467.primesUpTo y).filter (fun p => p ≠ 2), (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [← hprod_split]
    exact le_trans hlog_le (le_trans hsum_le heuler')
  have hmul :
      Real.log (y : ℝ) *
        ((1 / 2 : ℝ) * ∏ p ∈ (Erdos467.primesUpTo y).filter (fun p => p ≠ 2), (1 - (p : ℝ)⁻¹)) ≤ 1 := by
    have hpos_all :
        0 < (1 / 2 : ℝ) * ∏ p ∈ (Erdos467.primesUpTo y).filter (fun p => p ≠ 2), (1 - (p : ℝ)⁻¹) := by
      positivity
    have h := mul_le_mul_of_nonneg_right hcomb hpos_all.le
    rwa [inv_mul_cancel₀ hpos_all.ne'] at h
  rw [le_div_iff₀ hlog_pos]
  linarith

lemma c4_toy_multi_hit_beats_greedy_and_mopping :
    let U : Finset ℕ := {1, 2, 4, 7}
    let Q : Finset ℕ := {3, 5}
    (Q.card < U.card) ∧
    (∃ r : ℕ → ℕ, ∀ u ∈ U, ∃ q ∈ Q, u % q = r q % q) := by
  dsimp only
  refine ⟨by decide, ⟨fun q => if q = 3 then 1 else 2, ?_⟩⟩
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩

lemma c4_exists_residue_of_congruent_fibers {U Q : Finset ℕ}
    (assign : ℕ → ℕ)
    (hmem : ∀ u ∈ U, assign u ∈ Q)
    (hcong : ∀ u ∈ U, ∀ v ∈ U, assign u = assign v → u % assign u = v % assign u) :
    ∃ r : ℕ → ℕ, ∀ u ∈ U, ∃ q ∈ Q, u % q = r q % q := by
  classical
  refine ⟨fun q =>
    if h : (U.filter (fun u => assign u = q)).Nonempty then h.choose else 0, ?_⟩
  intro u hu
  refine ⟨assign u, hmem u hu, ?_⟩
  have hne : (U.filter (fun v => assign v = assign u)).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  have hspec := Finset.mem_filter.mp hne.choose_spec
  exact hcong u hu hne.choose hspec.1 hspec.2.symm

lemma c4_exists_residue_card_ge_sum_disjoint_fibers {U Q : Finset ℕ}
    (F : ℕ → Finset ℕ)
    (hsub : ∀ q ∈ Q, F q ⊆ U)
    (hdisj : Set.PairwiseDisjoint (Q : Set ℕ) F)
    (hcong : ∀ q ∈ Q, ∀ u ∈ F q, ∀ v ∈ F q, u % q = v % q) :
    ∃ r : ℕ → ℕ,
      ∑ q ∈ Q, (F q).card ≤ (U.filter (fun u => ∃ q ∈ Q, u % q = r q % q)).card := by
  classical
  let r : ℕ → ℕ := fun q => if h : (F q).Nonempty then h.choose else 0
  refine ⟨r, ?_⟩
  calc
    ∑ q ∈ Q, (F q).card = (Q.biUnion F).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.filter (fun u => ∃ q ∈ Q, u % q = r q % q)).card := by
      refine Finset.card_le_card ?_
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨q, hq, huF⟩
      refine Finset.mem_filter.mpr ⟨hsub q hq huF, ⟨q, hq, ?_⟩⟩
      have hne : (F q).Nonempty := ⟨u, huF⟩
      dsimp only [r]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact hcong q hq u huF hne.choose hne.choose_spec

lemma c4_large_primes_inter_card_le_one {x p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (hprod : x ≤ p * q) :
    ((Finset.range x).filter (fun n => n % p = a % p ∧ n % q = b % q)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun m hm n hn => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hm hn
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hdvd_eq : ∀ u v : ℕ, u < x → v < x → u ≤ v →
      u % p = v % p → u % q = v % q → u = v := by
    intro u v _ hv huv hp_eq hq_eq
    have hp_dvd : p ∣ v - u := by
      refine ⟨v / p - u / p, ?_⟩
      rw [Nat.mul_sub]
      have h1 := Nat.div_add_mod u p
      have h2 := Nat.div_add_mod v p
      omega
    have hq_dvd : q ∣ v - u := by
      refine ⟨v / q - u / q, ?_⟩
      rw [Nat.mul_sub]
      have h1 := Nat.div_add_mod u q
      have h2 := Nat.div_add_mod v q
      omega
    have hpq_dvd : p * q ∣ v - u := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
    have hlt : v - u < p * q := by omega
    have hzero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hpq_dvd hlt
    omega
  rcases le_total m n with hmn | hnm
  · exact hdvd_eq m n hm.1 hn.1 hmn (hm.2.1.trans hn.2.1.symm) (hm.2.2.trans hn.2.2.symm)
  · exact (hdvd_eq n m hn.1 hm.1 hnm (hn.2.1.trans hm.2.1.symm) (hn.2.2.trans hm.2.2.symm)).symm

lemma c4_residue_class_card_ge_div {x q a : ℕ} (hq : 0 < q) (ha : a < q) :
    x / q ≤ ((Finset.range x).filter (fun n => n % q = a)).card := by
  have hcard : (Finset.range (x / q)).card = x / q := Finset.card_range (x / q)
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun t => q * t + a) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_range] at ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hmul : q * (t + 1) ≤ q * (x / q) := Nat.mul_le_mul_left q ht
      have hdiv : q * (x / q) ≤ x := Nat.mul_div_le x q
      have hsucc : q * (t + 1) = q * t + q := Nat.mul_succ q t
      omega
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  · intro t₁ _ t₂ _ heq
    dsimp only at heq
    have hmul : q * t₁ = q * t₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hq hmul

lemma c4_residue_class_card_le_ceil_div {x q a : ℕ} (hq : 0 < q) :
    ((Finset.range x).filter (fun n => n % q = a)).card ≤ (x + q - 1) / q := by
  have hcard : (Finset.range ((x + q - 1) / q)).card = (x + q - 1) / q :=
    Finset.card_range ((x + q - 1) / q)
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun n => n / q) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_coe, Finset.mem_range]
    have hmul_le : q * (n / q) ≤ n := Nat.mul_div_le n q
    have hdivmod := Nat.div_add_mod (x + q - 1) q
    have hmodlt : (x + q - 1) % q < q := Nat.mod_lt (x + q - 1) hq
    have hx_le : x ≤ q * ((x + q - 1) / q) := by omega
    have hlt_mul : q * (n / q) < q * ((x + q - 1) / q) := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    dsimp only at heq
    rw [← Nat.div_add_mod n₁ q, ← Nat.div_add_mod n₂ q, heq, hn₁.2, hn₂.2]

lemma c4_large_primes_union_card_add_choose_two_ge {x : ℕ} {S : Finset ℕ} (r : ℕ → ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlarge : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ≤ p * q) :
    ∑ p ∈ S, ((Finset.range x).filter (fun n => n % p = r p % p)).card ≤
      ((Finset.range x).filter (fun n => ∃ p ∈ S, n % p = r p % p)).card + S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Nat.zero_le _
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hprime p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hs_large : ∀ q₁ ∈ s, ∀ q₂ ∈ s, q₁ ≠ q₂ → x ≤ q₁ * q₂ := fun q₁ h1 q₂ h2 hne =>
      hlarge q₁ (Finset.mem_insert_of_mem h1) q₂ (Finset.mem_insert_of_mem h2) hne
    have hih := ih hs_prime hs_large
    let Ap : Finset ℕ := (Finset.range x).filter (fun n => n % p = r p % p)
    let Us : Finset ℕ := (Finset.range x).filter (fun n => ∃ q ∈ s, n % q = r q % q)
    have hih' : ∑ q ∈ s, ((Finset.range x).filter (fun n => n % q = r q % q)).card ≤
        Us.card + s.card.choose 2 := hih
    have hunion :
        (Finset.range x).filter (fun n => ∃ q ∈ insert p s, n % q = r q % q) = Ap ∪ Us := by
      ext n
      simp only [Ap, Us, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hnx, q, rfl | hqs, hmod⟩
        · exact Or.inl ⟨hnx, hmod⟩
        · exact Or.inr ⟨hnx, q, hqs, hmod⟩
      · rintro (⟨hnx, hmod⟩ | ⟨hnx, q, hqs, hmod⟩)
        · exact ⟨hnx, p, Or.inl rfl, hmod⟩
        · exact ⟨hnx, q, Or.inr hqs, hmod⟩
    have hinter : Ap ∩ Us ⊆
        s.biUnion (fun q => (Finset.range x).filter (fun n => n % p = r p % p ∧ n % q = r q % q)) := by
      intro n hn
      simp only [Ap, Us, Finset.mem_inter, Finset.mem_filter] at hn
      rcases hn with ⟨⟨hnx, hmodp⟩, ⟨_, q, hqs, hmodq⟩⟩
      exact Finset.mem_biUnion.mpr ⟨q, hqs, Finset.mem_filter.mpr ⟨hnx, hmodp, hmodq⟩⟩
    have hinter_card : (Ap ∩ Us).card ≤ s.card := by
      calc
        (Ap ∩ Us).card
            ≤ (s.biUnion (fun q => (Finset.range x).filter
                (fun n => n % p = r p % p ∧ n % q = r q % q))).card :=
          Finset.card_le_card hinter
        _ ≤ ∑ q ∈ s, ((Finset.range x).filter
              (fun n => n % p = r p % p ∧ n % q = r q % q)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ s, 1 := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          have hne : p ≠ q := fun heq => hp (heq ▸ hq)
          exact c4_large_primes_inter_card_le_one hp_prime (hs_prime q hq) hne
            (hlarge p (Finset.mem_insert_self p s) q (Finset.mem_insert_of_mem hq) hne)
        _ = s.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_union : (Ap ∪ Us).card + (Ap ∩ Us).card = Ap.card + Us.card :=
      Finset.card_union_add_card_inter Ap Us
    have hchoose : (insert p s).card.choose 2 = s.card.choose 2 + s.card := by
      rw [Finset.card_insert_of_notMem hp, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Finset.sum_insert hp, hunion, hchoose]
    change Ap.card + ∑ q ∈ s, ((Finset.range x).filter (fun n => n % q = r q % q)).card ≤
      (Ap ∪ Us).card + (s.card.choose 2 + s.card)
    omega

lemma c4_large_primes_cover_card_ge_sum_div_sub_choose_two {x : ℕ} {S : Finset ℕ} (r : ℕ → ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlarge : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ≤ p * q) :
    ∑ p ∈ S, x / p ≤
      ((Finset.range x).filter (fun n => ∃ p ∈ S, n % p = r p % p)).card + S.card.choose 2 := by
  calc
    ∑ p ∈ S, x / p
        ≤ ∑ p ∈ S, ((Finset.range x).filter (fun n => n % p = r p % p)).card := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hpos : 0 < p := (hprime p hp).pos
          exact c4_residue_class_card_ge_div hpos (Nat.mod_lt (r p) hpos)
    _ ≤ ((Finset.range x).filter (fun n => ∃ p ∈ S, n % p = r p % p)).card + S.card.choose 2 :=
      c4_large_primes_union_card_add_choose_two_ge r hprime hlarge

lemma c4_two_sets_large_primes_inter_le_mul {x : ℕ} {S T : Finset ℕ} (r : ℕ → ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : ∀ q ∈ T, Nat.Prime q)
    (hdisj : Disjoint S T)
    (hlarge : ∀ p ∈ S, ∀ q ∈ T, x ≤ p * q) :
    (((Finset.range x).filter (fun n => ∃ p ∈ S, n % p = r p % p)) ∩
      ((Finset.range x).filter (fun n => ∃ q ∈ T, n % q = r q % q))).card ≤ S.card * T.card := by
  classical
  have hsub :
      (((Finset.range x).filter (fun n => ∃ p ∈ S, n % p = r p % p)) ∩
        ((Finset.range x).filter (fun n => ∃ q ∈ T, n % q = r q % q))) ⊆
      (S ×ˢ T).biUnion (fun pq =>
        (Finset.range x).filter (fun n => n % pq.1 = r pq.1 % pq.1 ∧ n % pq.2 = r pq.2 % pq.2)) := by
    intro n hn
    simp only [Finset.mem_inter, Finset.mem_filter] at hn
    rcases hn with ⟨⟨hnx, p, hpS, hmodp⟩, ⟨_, q, hqT, hmodq⟩⟩
    exact Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hpS, hqT⟩,
      Finset.mem_filter.mpr ⟨hnx, hmodp, hmodq⟩⟩
  calc
    (((Finset.range x).filter (fun n => ∃ p ∈ S, n % p = r p % p)) ∩
        ((Finset.range x).filter (fun n => ∃ q ∈ T, n % q = r q % q))).card
        ≤ ((S ×ˢ T).biUnion (fun pq =>
            (Finset.range x).filter
              (fun n => n % pq.1 = r pq.1 % pq.1 ∧ n % pq.2 = r pq.2 % pq.2))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ pq ∈ S ×ˢ T, ((Finset.range x).filter
          (fun n => n % pq.1 = r pq.1 % pq.1 ∧ n % pq.2 = r pq.2 % pq.2)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _pq ∈ S ×ˢ T, 1 := by
          refine Finset.sum_le_sum (fun pq hpq => ?_)
          rcases Finset.mem_product.mp hpq with ⟨hpS, hqT⟩
          have hne : pq.1 ≠ pq.2 := fun heq =>
            Finset.disjoint_left.mp hdisj hpS (heq ▸ hqT)
          exact c4_large_primes_inter_card_le_one (hS pq.1 hpS) (hT pq.2 hqT) hne
            (hlarge pq.1 hpS pq.2 hqT)
    _ = (S ×ˢ T).card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ = S.card * T.card := Finset.card_product S T

lemma c4_uncovered_card_after_disjoint_fibers {U Q : Finset ℕ}
    (F : ℕ → Finset ℕ)
    (hsub : ∀ q ∈ Q, F q ⊆ U)
    (hdisj : Set.PairwiseDisjoint (Q : Set ℕ) F)
    (hcong : ∀ q ∈ Q, ∀ u ∈ F q, ∀ v ∈ F q, u % q = v % q) :
    ∃ r : ℕ → ℕ,
      (U.filter (fun u => ∀ q ∈ Q, u % q ≠ r q % q)).card + ∑ q ∈ Q, (F q).card ≤ U.card := by
  classical
  rcases c4_exists_residue_card_ge_sum_disjoint_fibers F hsub hdisj hcong with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  let C : Finset ℕ := U.filter (fun u => ∃ q ∈ Q, u % q = r q % q)
  let R : Finset ℕ := U.filter (fun u => ∀ q ∈ Q, u % q ≠ r q % q)
  have hdisjCR : Disjoint R C := by
    refine Finset.disjoint_left.mpr (fun u huR huC => ?_)
    have h1 := (Finset.mem_filter.mp huR).2
    rcases (Finset.mem_filter.mp huC).2 with ⟨q, hq, hmod⟩
    exact h1 q hq hmod
  have hunionCR : R ∪ C = U := by
    ext u
    simp only [R, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      by_cases h : ∃ q ∈ Q, u % q = r q % q
      · exact Or.inr ⟨hu, h⟩
      · exact Or.inl ⟨hu, fun q hq hmod => h ⟨q, hq, hmod⟩⟩
  have hpart : R.card + C.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisjCR, hunionCR]
  change R.card + ∑ q ∈ Q, (F q).card ≤ U.card
  change ∑ q ∈ Q, (F q).card ≤ C.card at hr
  omega

lemma c4_double_cover_of_two_stage_congruent_fibers {x : ℕ}
    {A1 A2 B1 B2 : Finset ℕ}
    (hpart : Erdos467.PrimePartitionUpTo x (A1 ∪ A2) (B1 ∪ B2))
    (hA_disj : A1 ∩ A2 = ∅) (hB_disj : B1 ∩ B2 = ∅)
    (rA1 rB1 : ℕ → ℕ)
    (assignA assignB : ℕ → ℕ)
    (hA_mem : ∀ u ∈ (Finset.range x).filter (fun n => ∀ p ∈ A1, n % p ≠ rA1 p % p),
      assignA u ∈ A2)
    (hA_cong : ∀ u ∈ (Finset.range x).filter (fun n => ∀ p ∈ A1, n % p ≠ rA1 p % p),
      ∀ v ∈ (Finset.range x).filter (fun n => ∀ p ∈ A1, n % p ≠ rA1 p % p),
      assignA u = assignA v → u % assignA u = v % assignA u)
    (hB_mem : ∀ u ∈ (Finset.range x).filter (fun n => ∀ q ∈ B1, n % q ≠ rB1 q % q),
      assignB u ∈ B2)
    (hB_cong : ∀ u ∈ (Finset.range x).filter (fun n => ∀ q ∈ B1, n % q ≠ rB1 q % q),
      ∀ v ∈ (Finset.range x).filter (fun n => ∀ q ∈ B1, n % q ≠ rB1 q % q),
      assignB u = assignB v → u % assignB u = v % assignB u) :
    ∃ residue, Erdos467.CongruenceCover x residue (A1 ∪ A2) (B1 ∪ B2) := by
  classical
  rcases c4_exists_residue_of_congruent_fibers assignA hA_mem hA_cong with ⟨rA2, hrA2⟩
  rcases c4_exists_residue_of_congruent_fibers assignB hB_mem hB_cong with ⟨rB2, hrB2⟩
  let rA : ℕ → ℕ := fun p => if p ∈ A1 then rA1 p else rA2 p
  let rB : ℕ → ℕ := fun q => if q ∈ B1 then rB1 q else rB2 q
  have hcovA : ∀ n < x, ∃ p ∈ A1 ∪ A2, n % p = rA p % p := by
    intro n hn
    by_cases h1 : ∃ p ∈ A1, n % p = rA1 p % p
    · rcases h1 with ⟨p, hp1, hmod⟩
      refine ⟨p, Finset.mem_union_left A2 hp1, ?_⟩
      dsimp only [rA]
      rw [if_pos hp1]
      exact hmod
    · have h1' : ∀ p ∈ A1, n % p ≠ rA1 p % p := fun p hp hmod => h1 ⟨p, hp, hmod⟩
      have hu : n ∈ (Finset.range x).filter (fun m => ∀ p ∈ A1, m % p ≠ rA1 p % p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, h1'⟩
      rcases hrA2 n hu with ⟨p, hp2, hmod⟩
      have hp1 : p ∉ A1 := by
        intro hmem
        have : p ∈ A1 ∩ A2 := Finset.mem_inter.mpr ⟨hmem, hp2⟩
        rw [hA_disj] at this
        exact Finset.notMem_empty p this
      refine ⟨p, Finset.mem_union_right A1 hp2, ?_⟩
      dsimp only [rA]
      rw [if_neg hp1]
      exact hmod
  have hcovB : ∀ n < x, ∃ q ∈ B1 ∪ B2, n % q = rB q % q := by
    intro n hn
    by_cases h1 : ∃ q ∈ B1, n % q = rB1 q % q
    · rcases h1 with ⟨q, hq1, hmod⟩
      refine ⟨q, Finset.mem_union_left B2 hq1, ?_⟩
      dsimp only [rB]
      rw [if_pos hq1]
      exact hmod
    · have h1' : ∀ q ∈ B1, n % q ≠ rB1 q % q := fun q hq hmod => h1 ⟨q, hq, hmod⟩
      have hu : n ∈ (Finset.range x).filter (fun m => ∀ q ∈ B1, m % q ≠ rB1 q % q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, h1'⟩
      rcases hrB2 n hu with ⟨q, hq2, hmod⟩
      have hq1 : q ∉ B1 := by
        intro hmem
        have : q ∈ B1 ∩ B2 := Finset.mem_inter.mpr ⟨hmem, hq2⟩
        rw [hB_disj] at this
        exact Finset.notMem_empty q this
      refine ⟨q, Finset.mem_union_right B1 hq2, ?_⟩
      dsimp only [rB]
      rw [if_neg hq1]
      exact hmod
  exact c1_congruenceCover_of_disjoint_covers hpart.2.2.2 hcovA hcovB

lemma c4_triple_inter_card_le_one {x p q s a b c : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hs : Nat.Prime s)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s)
    (hprod : x ≤ p * q * s) :
    ((Finset.range x).filter
      (fun n => n % p = a % p ∧ n % q = b % q ∧ n % s = c % s)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun m hm n hn => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hm hn
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_ps : Nat.Coprime p s := (Nat.coprime_primes hp hs).mpr hps
  have hcop_qs : Nat.Coprime q s := (Nat.coprime_primes hq hs).mpr hqs
  have hcop_pqs : Nat.Coprime (p * q) s := hcop_ps.mul_left hcop_qs
  have hdvd_eq : ∀ u v : ℕ, u < x → v < x → u ≤ v →
      u % p = v % p → u % q = v % q → u % s = v % s → u = v := by
    intro u v _ hv huv hp_eq hq_eq hs_eq
    have hp_dvd : p ∣ v - u := by
      refine ⟨v / p - u / p, ?_⟩
      rw [Nat.mul_sub]
      have h1 := Nat.div_add_mod u p
      have h2 := Nat.div_add_mod v p
      omega
    have hq_dvd : q ∣ v - u := by
      refine ⟨v / q - u / q, ?_⟩
      rw [Nat.mul_sub]
      have h1 := Nat.div_add_mod u q
      have h2 := Nat.div_add_mod v q
      omega
    have hs_dvd : s ∣ v - u := by
      refine ⟨v / s - u / s, ?_⟩
      rw [Nat.mul_sub]
      have h1 := Nat.div_add_mod u s
      have h2 := Nat.div_add_mod v s
      omega
    have hpq_dvd : p * q ∣ v - u := hcop_pq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
    have hpqs_dvd : p * q * s ∣ v - u := hcop_pqs.mul_dvd_of_dvd_of_dvd hpq_dvd hs_dvd
    have hlt : v - u < p * q * s := by omega
    have hzero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hpqs_dvd hlt
    omega
  rcases le_total m n with hmn | hnm
  · exact hdvd_eq m n hm.1 hn.1 hmn
      (hm.2.1.trans hn.2.1.symm) (hm.2.2.1.trans hn.2.2.1.symm) (hm.2.2.2.trans hn.2.2.2.symm)
  · exact (hdvd_eq n m hn.1 hm.1 hnm
      (hn.2.1.trans hm.2.1.symm) (hn.2.2.1.trans hm.2.2.1.symm) (hn.2.2.2.trans hm.2.2.2.symm)).symm

lemma c4_pigeonhole_residue_ceil {U : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∃ r < p, (U.card + p - 1) / p ≤ (U.filter (fun n => n % p = r)).card := by
  have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  rcases Finset.exists_max_image (Finset.range p)
      (fun r => (U.filter (fun n => n % p = r)).card) hne with ⟨r, hr_mem, hr_max⟩
  have hr_lt : r < p := Finset.mem_range.mp hr_mem
  refine ⟨r, hr_lt, ?_⟩
  have hsum : ∑ j ∈ Finset.range p, (U.filter (fun n => n % p = j)).card = U.card := by
    have hmaps : ∀ n ∈ U, n % p ∈ Finset.range p := fun n _ =>
      Finset.mem_range.mpr (Nat.mod_lt n hp)
    exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hle : U.card ≤ p * (U.filter (fun n => n % p = r)).card := by
    calc
      U.card = ∑ j ∈ Finset.range p, (U.filter (fun n => n % p = j)).card := hsum.symm
      _ ≤ ∑ _j ∈ Finset.range p, (U.filter (fun n => n % p = r)).card :=
        Finset.sum_le_sum (fun j hj => hr_max j hj)
      _ = p * (U.filter (fun n => n % p = r)).card := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hmul_le : p * ((U.card + p - 1) / p) ≤ U.card + p - 1 :=
    Nat.mul_div_le (U.card + p - 1) p
  have hsucc : p * ((U.filter (fun n => n % p = r)).card + 1) =
      p * (U.filter (fun n => n % p = r)).card + p := Nat.mul_succ p _
  have hlt : p * ((U.card + p - 1) / p) < p * ((U.filter (fun n => n % p = r)).card + 1) := by
    omega
  have hdiv_lt : (U.card + p - 1) / p < (U.filter (fun n => n % p = r)).card + 1 :=
    Nat.lt_of_mul_lt_mul_left hlt
  omega

lemma c4_large_primes_union_on_subset_add_choose_two_ge {x : ℕ} {U S : Finset ℕ} (r : ℕ → ℕ)
    (hU : U ⊆ Finset.range x)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlarge : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ≤ p * q) :
    ∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card ≤
      (U.filter (fun n => ∃ p ∈ S, n % p = r p % p)).card + S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Nat.zero_le _
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hprime p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hs_large : ∀ q₁ ∈ s, ∀ q₂ ∈ s, q₁ ≠ q₂ → x ≤ q₁ * q₂ := fun q₁ h1 q₂ h2 hne =>
      hlarge q₁ (Finset.mem_insert_of_mem h1) q₂ (Finset.mem_insert_of_mem h2) hne
    have hih := ih hs_prime hs_large
    let Ap : Finset ℕ := U.filter (fun n => n % p = r p % p)
    let Us : Finset ℕ := U.filter (fun n => ∃ q ∈ s, n % q = r q % q)
    have hih' : ∑ q ∈ s, (U.filter (fun n => n % q = r q % q)).card ≤
        Us.card + s.card.choose 2 := hih
    have hunion : U.filter (fun n => ∃ q ∈ insert p s, n % q = r q % q) = Ap ∪ Us := by
      ext n
      simp only [Ap, Us, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hnU, q, rfl | hqs, hmod⟩
        · exact Or.inl ⟨hnU, hmod⟩
        · exact Or.inr ⟨hnU, q, hqs, hmod⟩
      · rintro (⟨hnU, hmod⟩ | ⟨hnU, q, hqs, hmod⟩)
        · exact ⟨hnU, p, Or.inl rfl, hmod⟩
        · exact ⟨hnU, q, Or.inr hqs, hmod⟩
    have hinter : Ap ∩ Us ⊆
        s.biUnion (fun q => (Finset.range x).filter (fun n => n % p = r p % p ∧ n % q = r q % q)) := by
      intro n hn
      simp only [Ap, Us, Finset.mem_inter, Finset.mem_filter] at hn
      rcases hn with ⟨⟨hnU, hmodp⟩, ⟨_, q, hqs, hmodq⟩⟩
      exact Finset.mem_biUnion.mpr ⟨q, hqs, Finset.mem_filter.mpr ⟨hU hnU, hmodp, hmodq⟩⟩
    have hinter_card : (Ap ∩ Us).card ≤ s.card := by
      calc
        (Ap ∩ Us).card
            ≤ (s.biUnion (fun q => (Finset.range x).filter
                (fun n => n % p = r p % p ∧ n % q = r q % q))).card :=
          Finset.card_le_card hinter
        _ ≤ ∑ q ∈ s, ((Finset.range x).filter
              (fun n => n % p = r p % p ∧ n % q = r q % q)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ s, 1 := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          have hne : p ≠ q := fun heq => hp (heq ▸ hq)
          exact c4_large_primes_inter_card_le_one hp_prime (hs_prime q hq) hne
            (hlarge p (Finset.mem_insert_self p s) q (Finset.mem_insert_of_mem hq) hne)
        _ = s.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_union : (Ap ∪ Us).card + (Ap ∩ Us).card = Ap.card + Us.card :=
      Finset.card_union_add_card_inter Ap Us
    have hchoose : (insert p s).card.choose 2 = s.card.choose 2 + s.card := by
      rw [Finset.card_insert_of_notMem hp, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Finset.sum_insert hp, hunion, hchoose]
    change Ap.card + ∑ q ∈ s, (U.filter (fun n => n % q = r q % q)).card ≤
      (Ap ∪ Us).card + (s.card.choose 2 + s.card)
    omega

lemma c4_large_primes_uncovered_add_sum_le {x : ℕ} {U S : Finset ℕ} (r : ℕ → ℕ)
    (hU : U ⊆ Finset.range x)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlarge : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ≤ p * q) :
    (U.filter (fun n => ∀ p ∈ S, n % p ≠ r p % p)).card +
      ∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card ≤
      U.card + S.card.choose 2 := by
  classical
  have hcov := c4_large_primes_union_on_subset_add_choose_two_ge r hU hprime hlarge
  let C : Finset ℕ := U.filter (fun n => ∃ p ∈ S, n % p = r p % p)
  let R : Finset ℕ := U.filter (fun n => ∀ p ∈ S, n % p ≠ r p % p)
  have hdisjCR : Disjoint R C := by
    refine Finset.disjoint_left.mpr (fun u huR huC => ?_)
    have h1 := (Finset.mem_filter.mp huR).2
    rcases (Finset.mem_filter.mp huC).2 with ⟨p, hp, hmod⟩
    exact h1 p hp hmod
  have hunionCR : R ∪ C = U := by
    ext u
    simp only [R, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      by_cases h : ∃ p ∈ S, u % p = r p % p
      · exact Or.inr ⟨hu, h⟩
      · exact Or.inl ⟨hu, fun p hp hmod => h ⟨p, hp, hmod⟩⟩
  have hpart : R.card + C.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisjCR, hunionCR]
  change R.card + ∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card ≤ U.card + S.card.choose 2
  change ∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card ≤ C.card + S.card.choose 2 at hcov
  omega

lemma c4_exists_residue_large_primes_parallel_uncovered_le {x : ℕ} {U S : Finset ℕ}
    (hU : U ⊆ Finset.range x)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlarge : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ≤ p * q) :
    ∃ r : ℕ → ℕ,
      (U.filter (fun n => ∀ p ∈ S, n % p ≠ r p % p)).card +
        ∑ p ∈ S, (U.card + p - 1) / p ≤
        U.card + S.card.choose 2 := by
  classical
  let r : ℕ → ℕ := fun p =>
    if hp : 0 < p then (c4_pigeonhole_residue_ceil (U := U) hp).choose else 0
  refine ⟨r, ?_⟩
  have hsum_le : ∑ p ∈ S, (U.card + p - 1) / p ≤
      ∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card := by
    refine Finset.sum_le_sum (fun p hpS => ?_)
    have hpos : 0 < p := (hprime p hpS).pos
    have hspec := (c4_pigeonhole_residue_ceil (U := U) hpos).choose_spec
    have hr_eq : r p = (c4_pigeonhole_residue_ceil (U := U) hpos).choose := by
      dsimp only [r]
      exact dite_eq_left_of_eq_true (eq_true hpos)
    rw [hr_eq, Nat.mod_eq_of_lt hspec.1]
    exact hspec.2
  have huncov := c4_large_primes_uncovered_add_sum_le r hU hprime hlarge
  omega

lemma c4_multi_hit_k_fiber_properties {x a q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hlt : a + (k - 1) * q < x) :
    let F : Finset ℕ := (Finset.range k).image (fun t => a + t * q)
    F.card = k ∧ F ⊆ Finset.range x ∧ ∀ u ∈ F, ∀ v ∈ F, u % q = v % q := by
  dsimp only
  have hinj : Set.InjOn (fun t : ℕ => a + t * q) (Finset.range k : Set ℕ) := by
    intro t₁ _ t₂ _ heq
    dsimp only at heq
    have hmul : t₁ * q = t₂ * q := by omega
    exact Nat.eq_of_mul_eq_mul_right hq hmul
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have ht_lt : t < k := Finset.mem_range.mp ht
    have hmul_le : t * q ≤ (k - 1) * q := Nat.mul_le_mul_right q (by omega)
    exact Finset.mem_range.mpr (by omega)
  · intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨t₂, _, rfl⟩
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]

lemma c4_sum_fiber_card_eq_sum_multiplicity (U S : Finset ℕ) (r : ℕ → ℕ) :
    ∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card =
      ∑ n ∈ U, (S.filter (fun p => n % p = r p % p)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma c4_sum_sq_multiplicity_eq_sum_pair_inter (U S : Finset ℕ) (r : ℕ → ℕ) :
    ∑ n ∈ U, ((S.filter (fun p => n % p = r p % p)).card) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, (U.filter (fun n => n % p = r p % p ∧ n % q = r q % q)).card := by
  have hsq : ∀ n ∈ U,
      ((S.filter (fun p => n % p = r p % p)).card) ^ 2 =
        ∑ p ∈ S, ∑ q ∈ S, if n % p = r p % p ∧ n % q = r q % q then 1 else 0 := by
    intro n _
    rw [sq, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases hp : n % p = r p % p <;> by_cases hq : n % q = r q % q <;>
      simp only [hp, hq, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
  calc
    ∑ n ∈ U, ((S.filter (fun p => n % p = r p % p)).card) ^ 2
        = ∑ n ∈ U, ∑ p ∈ S, ∑ q ∈ S,
            if n % p = r p % p ∧ n % q = r q % q then 1 else 0 :=
          Finset.sum_congr rfl hsq
    _ = ∑ p ∈ S, ∑ n ∈ U, ∑ q ∈ S,
            if n % p = r p % p ∧ n % q = r q % q then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ n ∈ U,
            if n % p = r p % p ∧ n % q = r q % q then 1 else 0 :=
          Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = ∑ p ∈ S, ∑ q ∈ S, (U.filter (fun n => n % p = r p % p ∧ n % q = r q % q)).card := by
          simp only [Finset.card_filter]

lemma c4_chung_erdos_residue_cover_bound (U S : Finset ℕ) (r : ℕ → ℕ) :
    (∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card) ^ 2 ≤
      (U.filter (fun n => ∃ p ∈ S, n % p = r p % p)).card *
        ∑ p ∈ S, ∑ q ∈ S, (U.filter (fun n => n % p = r p % p ∧ n % q = r q % q)).card := by
  classical
  let C : Finset ℕ := U.filter (fun n => ∃ p ∈ S, n % p = r p % p)
  let d : ℕ → ℕ := fun n => (S.filter (fun p => n % p = r p % p)).card
  have hzero : ∀ n ∈ U, n ∉ C → d n = 0 := by
    intro n hnU hnC
    have hnone : ∀ p ∈ S, n % p ≠ r p % p := by
      intro p hpS hmod
      exact hnC (Finset.mem_filter.mpr ⟨hnU, ⟨p, hpS, hmod⟩⟩)
    have hemp : S.filter (fun p => n % p = r p % p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact hnone
    dsimp only [d]
    rw [hemp, Finset.card_empty]
  have hsum1 : ∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card = ∑ n ∈ C, d n := by
    rw [c4_sum_fiber_card_eq_sum_multiplicity]
    exact (Finset.sum_subset (Finset.filter_subset _ U) hzero).symm
  have hsum2 :
      ∑ p ∈ S, ∑ q ∈ S, (U.filter (fun n => n % p = r p % p ∧ n % q = r q % q)).card =
        ∑ n ∈ C, (d n) ^ 2 := by
    rw [← c4_sum_sq_multiplicity_eq_sum_pair_inter]
    refine (Finset.sum_subset (Finset.filter_subset _ U) ?_).symm
    intro n hnU hnC
    change (d n) ^ 2 = 0
    rw [hzero n hnU hnC]
    rfl
  rw [hsum1, hsum2]
  change (∑ n ∈ C, d n) ^ 2 ≤ C.card * ∑ n ∈ C, (d n) ^ 2
  have hineq : (∑ n ∈ C, (d n : ℤ)) ^ 2 ≤ (C.card : ℤ) * ∑ n ∈ C, (d n : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ u ∈ C, ∑ v ∈ C, ((d u : ℤ) - (d v : ℤ)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ u ∈ C, ∑ v ∈ C, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
        2 * ((C.card : ℤ) * ∑ n ∈ C, (d n : ℤ) ^ 2 - (∑ n ∈ C, (d n : ℤ)) ^ 2) := by
      have h1 : ∀ u ∈ C, ∑ v ∈ C, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
          (C.card : ℤ) * (d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (∑ v ∈ C, (d v : ℤ)) +
            ∑ v ∈ C, (d v : ℤ) ^ 2 := by
        intro u _
        have hterm : ∀ v ∈ C, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
            (d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (d v : ℤ) + (d v : ℤ) ^ 2 := fun v _ => by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hcast : (((∑ n ∈ C, d n) ^ 2 : ℕ) : ℤ) ≤ ((C.card * ∑ n ∈ C, (d n) ^ 2 : ℕ) : ℤ) := by
    push_cast
    exact hineq
  exact Int.ofNat_le.mp hcast

lemma c4_chung_erdos_large_primes_bound {x : ℕ} {U S : Finset ℕ} (r : ℕ → ℕ)
    (hU : U ⊆ Finset.range x)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlarge : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ≤ p * q) :
    (∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card) ^ 2 ≤
      (U.filter (fun n => ∃ p ∈ S, n % p = r p % p)).card *
        ((∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card) + S.card * (S.card - 1)) := by
  classical
  have hce := c4_chung_erdos_residue_cover_bound U S r
  have hpair :
      ∑ p ∈ S, ∑ q ∈ S, (U.filter (fun n => n % p = r p % p ∧ n % q = r q % q)).card ≤
        (∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card) + S.card * (S.card - 1) := by
    have hinner : ∀ p ∈ S,
        ∑ q ∈ S, (U.filter (fun n => n % p = r p % p ∧ n % q = r q % q)).card ≤
          (U.filter (fun n => n % p = r p % p)).card + (S.card - 1) := by
      intro p hpS
      rw [← Finset.add_sum_erase _ _ hpS]
      have hdiag :
          (U.filter (fun n => n % p = r p % p ∧ n % p = r p % p)).card =
            (U.filter (fun n => n % p = r p % p)).card := by
        congr 1
        ext n
        simp only [Finset.mem_filter, and_self]
      rw [hdiag]
      refine Nat.add_le_add_left ?_ _
      calc
        ∑ q ∈ S.erase p, (U.filter (fun n => n % p = r p % p ∧ n % q = r q % q)).card
            ≤ ∑ q ∈ S.erase p,
                ((Finset.range x).filter (fun n => n % p = r p % p ∧ n % q = r q % q)).card := by
              refine Finset.sum_le_sum (fun q _ => Finset.card_le_card ?_)
              intro n hn
              simp only [Finset.mem_filter] at hn ⊢
              exact ⟨hU hn.1, hn.2⟩
        _ ≤ ∑ _q ∈ S.erase p, 1 := by
              refine Finset.sum_le_sum (fun q hq => ?_)
              have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
              have hqS : q ∈ S := Finset.mem_of_mem_erase hq
              exact c4_large_primes_inter_card_le_one (hprime p hpS) (hprime q hqS) hne
                (hlarge p hpS q hqS hne)
        _ = (S.erase p).card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ = S.card - 1 := Finset.card_erase_of_mem hpS
    calc
      ∑ p ∈ S, ∑ q ∈ S, (U.filter (fun n => n % p = r p % p ∧ n % q = r q % q)).card
          ≤ ∑ p ∈ S, ((U.filter (fun n => n % p = r p % p)).card + (S.card - 1)) :=
            Finset.sum_le_sum hinner
      _ = (∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card) + S.card * (S.card - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  exact hce.trans (Nat.mul_le_mul_left _ hpair)

lemma c4_chung_erdos_pigeonhole_large_primes_bound {x : ℕ} {U S : Finset ℕ}
    (hU : U ⊆ Finset.range x)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlarge : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → x ≤ p * q) :
    ∃ r : ℕ → ℕ,
      (∑ p ∈ S, (U.card + p - 1) / p) ^ 2 ≤
        (U.filter (fun n => ∃ p ∈ S, n % p = r p % p)).card *
          ((∑ p ∈ S, (U.card + p - 1) / p) + S.card * (S.card - 1)) := by
  classical
  let r : ℕ → ℕ := fun p =>
    if hp : 0 < p then (c4_pigeonhole_residue_ceil (U := U) hp).choose else 0
  refine ⟨r, ?_⟩
  set M0 : ℕ := ∑ p ∈ S, (U.card + p - 1) / p
  set M : ℕ := ∑ p ∈ S, (U.filter (fun n => n % p = r p % p)).card
  set K : ℕ := S.card * (S.card - 1)
  set C : ℕ := (U.filter (fun n => ∃ p ∈ S, n % p = r p % p)).card
  have hM0_le : M0 ≤ M := by
    refine Finset.sum_le_sum (fun p hpS => ?_)
    have hpos : 0 < p := (hprime p hpS).pos
    have hspec := (c4_pigeonhole_residue_ceil (U := U) hpos).choose_spec
    have hr_eq : r p = (c4_pigeonhole_residue_ceil (U := U) hpos).choose := by
      dsimp only [r]
      exact dite_eq_left_of_eq_true (eq_true hpos)
    rw [hr_eq, Nat.mod_eq_of_lt hspec.1]
    exact hspec.2
  have hce : M ^ 2 ≤ C * (M + K) := c4_chung_erdos_large_primes_bound r hU hprime hlarge
  by_cases hMK : M + K = 0
  · have hM : M = 0 := by omega
    have hM0 : M0 = 0 := by omega
    rw [hM0]
    exact Nat.zero_le _
  · have hMK_pos : 0 < M + K := Nat.pos_of_ne_zero hMK
    have hmono : M0 ^ 2 * (M + K) ≤ M ^ 2 * (M0 + K) := by
      have h1 : M0 ^ 2 * M ≤ M ^ 2 * M0 := by
        calc
          M0 ^ 2 * M = M0 * M * M0 := by ring
          _ ≤ M0 * M * M := Nat.mul_le_mul_left (M0 * M) hM0_le
          _ = M ^ 2 * M0 := by ring
      have h2 : M0 ^ 2 * K ≤ M ^ 2 * K := by
        calc
          M0 ^ 2 * K = M0 * M0 * K := by ring
          _ ≤ M * M * K := Nat.mul_le_mul_right K (Nat.mul_le_mul hM0_le hM0_le)
          _ = M ^ 2 * K := by ring
      calc
        M0 ^ 2 * (M + K) = M0 ^ 2 * M + M0 ^ 2 * K := by ring
        _ ≤ M ^ 2 * M0 + M ^ 2 * K := Nat.add_le_add h1 h2
        _ = M ^ 2 * (M0 + K) := by ring
    have hmul : M0 ^ 2 * (M + K) ≤ C * (M0 + K) * (M + K) := by
      calc
        M0 ^ 2 * (M + K) ≤ M ^ 2 * (M0 + K) := hmono
        _ ≤ C * (M + K) * (M0 + K) := Nat.mul_le_mul_right (M0 + K) hce
        _ = C * (M0 + K) * (M + K) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hMK_pos

lemma c4_sequential_greedy_prod_bound (U S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p) :
    ∃ r : ℕ → ℕ,
      (∏ p ∈ S, p) * (U.filter (fun n => ∀ p ∈ S, n % p ≠ r p % p)).card ≤
        (∏ p ∈ S, (p - 1)) * U.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      Finset.filter_true, one_mul, le_rfl]
  | @insert p s hp ih =>
    have hp_pos : 0 < p := hpos p (Finset.mem_insert_self p s)
    have hs_pos : ∀ q ∈ s, 0 < q := fun q hq => hpos q (Finset.mem_insert_of_mem hq)
    rcases ih hs_pos with ⟨r_s, hr_s⟩
    let Us : Finset ℕ := U.filter (fun n => ∀ q ∈ s, n % q ≠ r_s q % q)
    rcases c4_pigeonhole_residue_ceil (U := Us) hp_pos with ⟨a, ha_lt, ha_card⟩
    let r : ℕ → ℕ := fun q => if q = p then a else r_s q
    refine ⟨r, ?_⟩
    have hfilt : U.filter (fun n => ∀ q ∈ insert p s, n % q ≠ r q % q) =
        Us.filter (fun n => n % p ≠ a) := by
      ext n
      simp only [Us, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hnU, hall⟩
        refine ⟨⟨hnU, fun q hqs => ?_⟩, ?_⟩
        · have hne : q ≠ p := fun heq => hp (heq ▸ hqs)
          have h := hall q (Or.inr hqs)
          dsimp only [r] at h
          rw [if_neg hne] at h
          exact h
        · have h := hall p (Or.inl rfl)
          dsimp only [r] at h
          rw [if_pos rfl, Nat.mod_eq_of_lt ha_lt] at h
          exact h
      · rintro ⟨⟨hnU, hall⟩, hnp⟩
        refine ⟨hnU, fun q hq => ?_⟩
        rcases hq with rfl | hqs
        · dsimp only [r]
          rw [if_pos rfl, Nat.mod_eq_of_lt ha_lt]
          exact hnp
        · have hne : q ≠ p := fun heq => hp (heq ▸ hqs)
          dsimp only [r]
          rw [if_neg hne]
          exact hall q hqs
    have hpart : (Us.filter (fun n => n % p ≠ a)).card +
        (Us.filter (fun n => n % p = a)).card = Us.card := by
      have hdisj : Disjoint (Us.filter (fun n => n % p ≠ a)) (Us.filter (fun n => n % p = a)) := by
        refine Finset.disjoint_left.mpr (fun n h1 h2 => ?_)
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : Us.filter (fun n => n % p ≠ a) ∪ Us.filter (fun n => n % p = a) = Us := by
        ext n
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
        · intro hn
          by_cases h : n % p = a
          · exact Or.inr ⟨hn, h⟩
          · exact Or.inl ⟨hn, h⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hdivmod := Nat.div_add_mod (Us.card + p - 1) p
    have hmodlt : (Us.card + p - 1) % p < p := Nat.mod_lt (Us.card + p - 1) hp_pos
    have hUs_le_p_hit : Us.card ≤ p * (Us.filter (fun n => n % p = a)).card := by
      have h1 : Us.card ≤ p * ((Us.card + p - 1) / p) := by omega
      have h2 : p * ((Us.card + p - 1) / p) ≤ p * (Us.filter (fun n => n % p = a)).card :=
        Nat.mul_le_mul_left p ha_card
      omega
    have hstep : p * (Us.filter (fun n => n % p ≠ a)).card ≤ (p - 1) * Us.card := by
      have hmul_part : p * (Us.filter (fun n => n % p ≠ a)).card +
          p * (Us.filter (fun n => n % p = a)).card = p * Us.card := by
        rw [← Nat.mul_add, hpart]
      have hsub_mul : (p - 1) * Us.card + Us.card = p * Us.card := by
        calc
          (p - 1) * Us.card + Us.card = (p - 1) * Us.card + 1 * Us.card := by rw [one_mul]
          _ = (p - 1 + 1) * Us.card := (Nat.add_mul (p - 1) 1 Us.card).symm
          _ = p * Us.card := by rw [Nat.sub_add_cancel hp_pos]
      omega
    rw [Finset.prod_insert hp, Finset.prod_insert hp, hfilt]
    calc
      p * (∏ q ∈ s, q) * (Us.filter (fun n => n % p ≠ a)).card
          = (∏ q ∈ s, q) * (p * (Us.filter (fun n => n % p ≠ a)).card) := by ring
      _ ≤ (∏ q ∈ s, q) * ((p - 1) * Us.card) := Nat.mul_le_mul_left _ hstep
      _ = (p - 1) * ((∏ q ∈ s, q) * Us.card) := by ring
      _ ≤ (p - 1) * ((∏ q ∈ s, (q - 1)) * U.card) := Nat.mul_le_mul_left _ hr_s
      _ = (p - 1) * (∏ q ∈ s, (q - 1)) * U.card := by ring

lemma c4_sequential_greedy_real_bound (U S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p) :
    ∃ r : ℕ → ℕ,
      ((U.filter (fun n => ∀ p ∈ S, n % p ≠ r p % p)).card : ℝ) ≤
        (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * (U.card : ℝ) := by
  rcases c4_sequential_greedy_prod_bound U S hpos with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have hprod_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos (fun p hp => Nat.cast_pos.mpr (hpos p hp))
  have hprod_eq : (∏ p ∈ S, (p : ℝ)) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) =
      ∏ p ∈ S, ((p - 1 : ℕ) : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp_pos : 0 < p := hpos p hp
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    rw [Nat.cast_sub (Nat.succ_le_of_lt hp_pos), Nat.cast_one]
    field_simp [hp_ne]
  have hr_real : ((∏ p ∈ S, p : ℕ) : ℝ) *
      ((U.filter (fun n => ∀ p ∈ S, n % p ≠ r p % p)).card : ℝ) ≤
      ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) * (U.card : ℝ) := by
    exact_mod_cast hr
  rw [Nat.cast_prod, Nat.cast_prod] at hr_real
  have hmul_le : (∏ p ∈ S, (p : ℝ)) *
      ((U.filter (fun n => ∀ p ∈ S, n % p ≠ r p % p)).card : ℝ) ≤
      (∏ p ∈ S, (p : ℝ)) * ((∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * (U.card : ℝ)) := by
    calc
      (∏ p ∈ S, (p : ℝ)) * ((U.filter (fun n => ∀ p ∈ S, n % p ≠ r p % p)).card : ℝ)
          ≤ (∏ p ∈ S, ((p - 1 : ℕ) : ℝ)) * (U.card : ℝ) := hr_real
      _ = ((∏ p ∈ S, (p : ℝ)) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹))) * (U.card : ℝ) := by
          rw [hprod_eq]
      _ = (∏ p ∈ S, (p : ℝ)) * ((∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * (U.card : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul_le hprod_pos

lemma c4_double_cover_sum_ceil_ge_two_mul {x : ℕ} {residue : ℕ → ℕ} {A B : Finset ℕ}
    (hpart : Erdos467.PrimePartitionUpTo x A B)
    (hcov : Erdos467.CongruenceCover x residue A B) :
    2 * x ≤ ∑ p ∈ Erdos467.primesUpTo x, (x + p - 1) / p := by
  have hsingle : ∀ S : Finset ℕ, S ⊆ Erdos467.primesUpTo x →
      (∀ n < x, ∃ p ∈ S, n % p = residue p % p) →
      x ≤ ∑ p ∈ S, (x + p - 1) / p := by
    intro S hS hScov
    have hsub : Finset.range x ⊆
        S.biUnion (fun p => (Finset.range x).filter (fun n => n % p = residue p % p)) := by
      intro n hn
      have hnx : n < x := Finset.mem_range.mp hn
      rcases hScov n hnx with ⟨p, hpS, hmod⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_filter.mpr ⟨hn, hmod⟩⟩
    calc
      x = (Finset.range x).card := (Finset.card_range x).symm
      _ ≤ (S.biUnion (fun p =>
            (Finset.range x).filter (fun n => n % p = residue p % p))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ S, ((Finset.range x).filter (fun n => n % p = residue p % p)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ S, (x + p - 1) / p := by
          refine Finset.sum_le_sum (fun p hpS => ?_)
          have hp_mem : p ∈ Erdos467.primesUpTo x := hS hpS
          have hp_prime : Nat.Prime p := by
            simp only [Erdos467.primesUpTo, Finset.mem_filter] at hp_mem
            exact hp_mem.2
          exact c4_residue_class_card_le_ceil_div hp_prime.pos
  have hA_sub : A ⊆ Erdos467.primesUpTo x := by
    rw [← hpart.2.2.1]
    exact Finset.subset_union_left
  have hB_sub : B ⊆ Erdos467.primesUpTo x := by
    rw [← hpart.2.2.1]
    exact Finset.subset_union_right
  have hA_le : x ≤ ∑ p ∈ A, (x + p - 1) / p :=
    hsingle A hA_sub (fun n hn => (hcov n hn).1)
  have hB_le : x ≤ ∑ q ∈ B, (x + q - 1) / q :=
    hsingle B hB_sub (fun n hn => (hcov n hn).2)
  have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hpart.2.2.2
  have hsum : ∑ p ∈ Erdos467.primesUpTo x, (x + p - 1) / p =
      (∑ p ∈ A, (x + p - 1) / p) + ∑ q ∈ B, (x + q - 1) / q := by
    rw [← hpart.2.2.1, Finset.sum_union hdisj]
  omega

lemma c4_primePartitionUpTo_sdiff {x : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Erdos467.primesUpTo x)
    (hAne : A.Nonempty)
    (hBne : (Erdos467.primesUpTo x \ A).Nonempty) :
    Erdos467.PrimePartitionUpTo x A (Erdos467.primesUpTo x \ A) := by
  refine ⟨hAne, hBne, Finset.union_sdiff_of_subset hsub, ?_⟩
  ext p
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
  rintro ⟨hpA, _, hnpA⟩
  exact hnpA hpA

lemma c4_single_cover_of_split {x : ℕ} {S1 S2 : Finset ℕ}
    (hdisj : S1 ∩ S2 = ∅)
    (r1 r2 : ℕ → ℕ)
    (hcov2 : ∀ n ∈ (Finset.range x).filter (fun m => ∀ p ∈ S1, m % p ≠ r1 p % p),
      ∃ q ∈ S2, n % q = r2 q % q) :
    ∃ r : ℕ → ℕ, ∀ n < x, ∃ p ∈ S1 ∪ S2, n % p = r p % p := by
  classical
  let r : ℕ → ℕ := fun p => if p ∈ S1 then r1 p else r2 p
  refine ⟨r, fun n hn => ?_⟩
  by_cases h1 : ∃ p ∈ S1, n % p = r1 p % p
  · rcases h1 with ⟨p, hp1, hmod⟩
    refine ⟨p, Finset.mem_union_left S2 hp1, ?_⟩
    dsimp only [r]
    rw [if_pos hp1]
    exact hmod
  · have h1' : ∀ p ∈ S1, n % p ≠ r1 p % p := fun p hp hmod => h1 ⟨p, hp, hmod⟩
    have hnU : n ∈ (Finset.range x).filter (fun m => ∀ p ∈ S1, m % p ≠ r1 p % p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, h1'⟩
    rcases hcov2 n hnU with ⟨q, hq2, hmod⟩
    have hq1 : q ∉ S1 := by
      intro hmem
      have : q ∈ S1 ∩ S2 := Finset.mem_inter.mpr ⟨hmem, hq2⟩
      rw [hdisj] at this
      exact Finset.notMem_empty q this
    refine ⟨q, Finset.mem_union_right S1 hq2, ?_⟩
    dsimp only [r]
    rw [if_neg hq1]
    exact hmod

lemma c4_exists_double_cover_of_disjoint_subcovers {x : ℕ} {A0 B0 : Finset ℕ}
    (hA0_sub : A0 ⊆ Erdos467.primesUpTo x)
    (hB0_sub : B0 ⊆ Erdos467.primesUpTo x)
    (hA0_ne : A0.Nonempty) (hB0_ne : B0.Nonempty)
    (hdisj : A0 ∩ B0 = ∅)
    (rA rB : ℕ → ℕ)
    (hcovA : ∀ n < x, ∃ p ∈ A0, n % p = rA p % p)
    (hcovB : ∀ n < x, ∃ q ∈ B0, n % q = rB q % q) :
    ∃ residue A B, Erdos467.PrimePartitionUpTo x A B ∧ Erdos467.CongruenceCover x residue A B := by
  classical
  let A : Finset ℕ := Erdos467.primesUpTo x \ B0
  have hA0_le_A : A0 ⊆ A := by
    intro p hpA0
    refine Finset.mem_sdiff.mpr ⟨hA0_sub hpA0, fun hpB0 => ?_⟩
    have hmem : p ∈ A0 ∩ B0 := Finset.mem_inter.mpr ⟨hpA0, hpB0⟩
    rw [hdisj] at hmem
    exact Finset.notMem_empty p hmem
  have hA_ne : A.Nonempty := hA0_ne.mono hA0_le_A
  have hpart : Erdos467.PrimePartitionUpTo x A B0 := by
    refine ⟨hA_ne, hB0_ne, ?_, ?_⟩
    · rw [Finset.union_comm]
      exact Finset.union_sdiff_of_subset hB0_sub
    · ext p
      simp only [A, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hnpB0⟩, hpB0⟩
      exact hnpB0 hpB0
  have hcovA' : ∀ n < x, ∃ p ∈ A, n % p = rA p % p := by
    intro n hn
    rcases hcovA n hn with ⟨p, hpA0, hmod⟩
    exact ⟨p, hA0_le_A hpA0, hmod⟩
  rcases c1_congruenceCover_of_disjoint_covers hpart.2.2.2 hcovA' hcovB with ⟨residue, hcov⟩
  exact ⟨residue, A, B0, hpart, hcov⟩

lemma c4_double_cover_no_solution_of_sum_ceil_lt {x : ℕ}
    (hlt : ∑ p ∈ Erdos467.primesUpTo x, (x + p - 1) / p < 2 * x) :
    ¬ ∃ residue A B,
      Erdos467.PrimePartitionUpTo x A B ∧ Erdos467.CongruenceCover x residue A B := by
  rintro ⟨residue, A, B, hpart, hcov⟩
  have hge := c4_double_cover_sum_ceil_ge_two_mul hpart hcov
  omega

lemma c4_congruenceCover_mono_x {x1 x2 : ℕ} {residue : ℕ → ℕ} {A B : Finset ℕ}
    (hx : x1 ≤ x2) (hcov : Erdos467.CongruenceCover x2 residue A B) :
    Erdos467.CongruenceCover x1 residue A B :=
  fun n hn => hcov n (lt_of_lt_of_le hn hx)

lemma c4_single_cover_shift_iff {x a : ℕ} {S : Finset ℕ} (hpos : ∀ p ∈ S, 0 < p) :
    (∃ r : ℕ → ℕ, ∀ n < x, ∃ p ∈ S, n % p = r p % p) ↔
    (∃ r : ℕ → ℕ, ∀ n ∈ Finset.Ico a (a + x), ∃ p ∈ S, n % p = r p % p) := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨fun p => r p + a, fun n hn => ?_⟩
    rcases Finset.mem_Ico.mp hn with ⟨han, hnx⟩
    have hm : n - a < x := by omega
    rcases hr (n - a) hm with ⟨p, hpS, hmod⟩
    refine ⟨p, hpS, ?_⟩
    have hdecomp : n = (n - a) + a := by omega
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mod, hmod, ← Nat.add_mod]
  · rintro ⟨r, hr⟩
    refine ⟨fun p => r p + p - a % p, fun m hm => ?_⟩
    have hmem : m + a ∈ Finset.Ico a (a + x) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rcases hr (m + a) hmem with ⟨p, hpS, hmod⟩
    refine ⟨p, hpS, ?_⟩
    have hp : 0 < p := hpos p hpS
    have hamp_lt : a % p < p := Nat.mod_lt a hp
    have h1 : (m + a % p) % p = r p % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact hmod
    have h2 : (m + a % p + (p - a % p)) % p = (r p + (p - a % p)) % p := by
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    have hleft : m + a % p + (p - a % p) = m + p := by omega
    have hright : r p + (p - a % p) = r p + p - a % p := by omega
    rw [hleft, Nat.add_mod_right, hright] at h2
    exact h2

lemma c4_exists_residue_of_card_le {U Q : Finset ℕ} (hle : U.card ≤ Q.card) :
    ∃ r : ℕ → ℕ, ∀ u ∈ U, ∃ q ∈ Q, u % q = r q % q := by
  classical
  induction U using Finset.induction_on generalizing Q with
  | empty =>
    exact ⟨fun _ => 0, fun _ hu => False.elim (Finset.notMem_empty _ hu)⟩
  | @insert u s hu ih =>
    have hcard_ins : (insert u s).card = s.card + 1 := Finset.card_insert_of_notMem hu
    have hQpos : 0 < Q.card := by omega
    rcases Finset.card_pos.mp hQpos with ⟨q0, hq0⟩
    have hs_le : s.card ≤ (Q.erase q0).card := by
      have herase : (Q.erase q0).card = Q.card - 1 := Finset.card_erase_of_mem hq0
      omega
    rcases ih hs_le with ⟨r_s, hr_s⟩
    refine ⟨fun q => if q = q0 then u else r_s q, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · refine ⟨q0, hq0, ?_⟩
      simp only [↓reduceIte]
    · rcases hr_s v hvs with ⟨q, hq_er, hmod⟩
      have hne : q ≠ q0 := Finset.ne_of_mem_erase hq_er
      refine ⟨q, Finset.mem_of_mem_erase hq_er, ?_⟩
      simp only [hne, ↓reduceIte]
      exact hmod

lemma c4_single_cover_of_fibers_and_mop {x : ℕ} {S1 S2 S3 : Finset ℕ}
    (h12 : S1 ∩ S2 = ∅) (h13 : S1 ∩ S3 = ∅) (h23 : S2 ∩ S3 = ∅)
    (r1 : ℕ → ℕ)
    (F : ℕ → Finset ℕ)
    (hsub : ∀ q ∈ S2, F q ⊆ (Finset.range x).filter (fun n => ∀ p ∈ S1, n % p ≠ r1 p % p))
    (hdisjF : Set.PairwiseDisjoint (S2 : Set ℕ) F)
    (hcong : ∀ q ∈ S2, ∀ u ∈ F q, ∀ v ∈ F q, u % q = v % q)
    (hcard : ((Finset.range x).filter (fun n => ∀ p ∈ S1, n % p ≠ r1 p % p)).card ≤
      (∑ q ∈ S2, (F q).card) + S3.card) :
    ∃ r : ℕ → ℕ, ∀ n < x, ∃ p ∈ S1 ∪ S2 ∪ S3, n % p = r p % p := by
  classical
  let U1 : Finset ℕ := (Finset.range x).filter (fun n => ∀ p ∈ S1, n % p ≠ r1 p % p)
  rcases c4_uncovered_card_after_disjoint_fibers F hsub hdisjF hcong with ⟨r2, hr2⟩
  let U2 : Finset ℕ := U1.filter (fun u => ∀ q ∈ S2, u % q ≠ r2 q % q)
  have hU2_le : U2.card ≤ S3.card := by
    change U2.card + ∑ q ∈ S2, (F q).card ≤ U1.card at hr2
    change U1.card ≤ (∑ q ∈ S2, (F q).card) + S3.card at hcard
    omega
  rcases c4_exists_residue_of_card_le hU2_le with ⟨r3, hr3⟩
  let r : ℕ → ℕ := fun p => if p ∈ S1 then r1 p else if p ∈ S2 then r2 p else r3 p
  refine ⟨r, fun n hn => ?_⟩
  by_cases h1 : ∃ p ∈ S1, n % p = r1 p % p
  · rcases h1 with ⟨p, hp1, hmod⟩
    refine ⟨p, Finset.mem_union_left S3 (Finset.mem_union_left S2 hp1), ?_⟩
    dsimp only [r]
    simp only [hp1, ↓reduceIte]
    exact hmod
  · have h1' : ∀ p ∈ S1, n % p ≠ r1 p % p := fun p hp hmod => h1 ⟨p, hp, hmod⟩
    have hnU1 : n ∈ U1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, h1'⟩
    by_cases h2 : ∃ q ∈ S2, n % q = r2 q % q
    · rcases h2 with ⟨q, hq2, hmod⟩
      have hq1 : q ∉ S1 := by
        intro hmem
        have : q ∈ S1 ∩ S2 := Finset.mem_inter.mpr ⟨hmem, hq2⟩
        rw [h12] at this
        exact Finset.notMem_empty q this
      refine ⟨q, Finset.mem_union_left S3 (Finset.mem_union_right S1 hq2), ?_⟩
      dsimp only [r]
      simp only [hq1, hq2, ↓reduceIte]
      exact hmod
    · have h2' : ∀ q ∈ S2, n % q ≠ r2 q % q := fun q hq hmod => h2 ⟨q, hq, hmod⟩
      have hnU2 : n ∈ U2 := Finset.mem_filter.mpr ⟨hnU1, h2'⟩
      rcases hr3 n hnU2 with ⟨s, hs3, hmod⟩
      have hs1 : s ∉ S1 := by
        intro hmem
        have : s ∈ S1 ∩ S3 := Finset.mem_inter.mpr ⟨hmem, hs3⟩
        rw [h13] at this
        exact Finset.notMem_empty s this
      have hs2 : s ∉ S2 := by
        intro hmem
        have : s ∈ S2 ∩ S3 := Finset.mem_inter.mpr ⟨hmem, hs3⟩
        rw [h23] at this
        exact Finset.notMem_empty s this
      refine ⟨s, Finset.mem_union_right (S1 ∪ S2) hs3, ?_⟩
      dsimp only [r]
      simp only [hs1, hs2, ↓reduceIte]
      exact hmod

lemma c4_weighted_pigeonhole_residue {U : Finset ℕ} {p : ℕ} (w : ℕ → ℕ) (hp : 0 < p) :
    ∃ r < p, ∑ n ∈ U, w n ≤ p * ∑ n ∈ U.filter (fun n => n % p = r), w n := by
  have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  rcases Finset.exists_max_image (Finset.range p)
      (fun r => ∑ n ∈ U.filter (fun n => n % p = r), w n) hne with ⟨r, hr_mem, hr_max⟩
  refine ⟨r, Finset.mem_range.mp hr_mem, ?_⟩
  have hmaps : ∀ n ∈ U, n % p ∈ Finset.range p := fun n _ =>
    Finset.mem_range.mpr (Nat.mod_lt n hp)
  have hsum : ∑ j ∈ Finset.range p, ∑ n ∈ U.filter (fun n => n % p = j), w n = ∑ n ∈ U, w n :=
    Finset.sum_fiberwise_of_maps_to hmaps w
  calc
    ∑ n ∈ U, w n = ∑ j ∈ Finset.range p, ∑ n ∈ U.filter (fun n => n % p = j), w n := hsum.symm
    _ ≤ ∑ _j ∈ Finset.range p, ∑ n ∈ U.filter (fun n => n % p = r), w n :=
        Finset.sum_le_sum (fun j hj => hr_max j hj)
    _ = p * ∑ n ∈ U.filter (fun n => n % p = r), w n := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma c4_sum_choose_two_fibers_eq_divisible_pairs (U : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    ∑ r ∈ Finset.range q, ((U.filter (fun n => n % q = r)).card).choose 2 =
      ((U ×ˢ U).filter (fun ab => ab.1 < ab.2 ∧ q ∣ ab.2 - ab.1)).card := by
  have hchoose_lt : ∀ A : Finset ℕ,
      A.card.choose 2 = ((A ×ˢ A).filter (fun ab => ab.1 < ab.2)).card := by
    intro A
    let L : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun ab => ab.1 < ab.2)
    let G : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun ab => ab.2 < ab.1)
    let D : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun ab => ab.1 ≠ ab.2)
    have hLG_card : L.card = G.card := by
      refine Finset.card_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_
      · intro ab hab
        simp only [L, G, Finset.mem_filter, Finset.mem_product] at hab ⊢
        exact ⟨⟨hab.1.2, hab.1.1⟩, hab.2⟩
      · intro ab₁ _ ab₂ _ heq
        rcases ab₁ with ⟨a₁, b₁⟩
        rcases ab₂ with ⟨a₂, b₂⟩
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
      · intro ab hab
        refine ⟨(ab.2, ab.1), ?_, rfl⟩
        simp only [L, G, Finset.mem_filter, Finset.mem_product] at hab ⊢
        exact ⟨⟨hab.1.2, hab.1.1⟩, hab.2⟩
    have hdisjLG : Disjoint L G := by
      refine Finset.disjoint_left.mpr (fun ab h1 h2 => ?_)
      have hlt1 := (Finset.mem_filter.mp h1).2
      have hlt2 := (Finset.mem_filter.mp h2).2
      omega
    have hunionLG : L ∪ G = D := by
      ext ab
      simp only [L, G, D, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩)
        · exact ⟨h, Nat.ne_of_lt hlt⟩
        · exact ⟨h, Nat.ne_of_gt hgt⟩
      · rintro ⟨h, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    have hD_eq : D = A.offDiag := by
      ext ab
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, and_assoc]
    have hD_card : D.card = A.card * (A.card - 1) := by
      rw [hD_eq, Finset.offDiag_card, Nat.mul_sub, mul_one]
    have htwo : 2 * L.card = A.card * (A.card - 1) := by
      have hsum : L.card + G.card = D.card := by
        rw [← Finset.card_union_of_disjoint hdisjLG, hunionLG]
      omega
    rw [Nat.choose_two_right]
    change A.card * (A.card - 1) / 2 = L.card
    rw [← htwo]
    omega
  have hdvd_iff : ∀ a b : ℕ, a < b → (q ∣ b - a ↔ a % q = b % q) := by
    intro a b hab
    constructor
    · rintro ⟨k, hk⟩
      have hb : b = a + q * k := by omega
      rw [hb, Nat.add_mul_mod_self_left]
    · intro hmod
      refine ⟨b / q - a / q, ?_⟩
      rw [Nat.mul_sub]
      have h1 := Nat.div_add_mod a q
      have h2 := Nat.div_add_mod b q
      omega
  let P : ℕ → Finset (ℕ × ℕ) := fun r =>
    ((U.filter (fun n => n % q = r)) ×ˢ (U.filter (fun n => n % q = r))).filter
      (fun ab => ab.1 < ab.2)
  have hdisjP : Set.PairwiseDisjoint (Finset.range q : Set ℕ) P := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr (fun ab h1 h2 => ?_)
    simp only [P, Finset.mem_filter, Finset.mem_product] at h1 h2
    exact hne (h1.1.1.2.symm.trans h2.1.1.2)
  have hbiUnion : (Finset.range q).biUnion P =
      (U ×ˢ U).filter (fun ab => ab.1 < ab.2 ∧ q ∣ ab.2 - ab.1) := by
    ext ab
    simp only [P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨r, _, ⟨⟨⟨h1U, h1r⟩, ⟨h2U, h2r⟩⟩, hlt⟩⟩
      exact ⟨⟨h1U, h2U⟩, hlt, (hdvd_iff ab.1 ab.2 hlt).mpr (h1r.trans h2r.symm)⟩
    · rintro ⟨⟨h1U, h2U⟩, hlt, hdvd⟩
      have hmod := (hdvd_iff ab.1 ab.2 hlt).mp hdvd
      exact ⟨ab.1 % q, Nat.mod_lt ab.1 hq, ⟨⟨h1U, rfl⟩, ⟨h2U, hmod.symm⟩⟩, hlt⟩
  calc
    ∑ r ∈ Finset.range q, ((U.filter (fun n => n % q = r)).card).choose 2
        = ∑ r ∈ Finset.range q, (P r).card := by
          refine Finset.sum_congr rfl (fun r _ => hchoose_lt _)
    _ = ((Finset.range q).biUnion P).card := (Finset.card_biUnion hdisjP).symm
    _ = ((U ×ˢ U).filter (fun ab => ab.1 < ab.2 ∧ q ∣ ab.2 - ab.1)).card := by rw [hbiUnion]

lemma c4_exists_multi_hit_residue_of_divisible_pairs (U : Finset ℕ) {q k : ℕ}
    (hq : 0 < q)
    (hgt : q * (k - 1).choose 2 <
      ((U ×ˢ U).filter (fun ab => ab.1 < ab.2 ∧ q ∣ ab.2 - ab.1)).card) :
    ∃ r < q, k ≤ (U.filter (fun n => n % q = r)).card := by
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  have hle : ∑ r ∈ Finset.range q, ((U.filter (fun n => n % q = r)).card).choose 2 ≤
      q * (k - 1).choose 2 := by
    calc
      ∑ r ∈ Finset.range q, ((U.filter (fun n => n % q = r)).card).choose 2
          ≤ ∑ _r ∈ Finset.range q, (k - 1).choose 2 := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            have hlt : (U.filter (fun n => n % q = r)).card < k := hno r (Finset.mem_range.mp hr)
            exact Nat.choose_le_choose 2 (by omega)
      _ = q * (k - 1).choose 2 := by
            simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [c4_sum_choose_two_fibers_eq_divisible_pairs U hq] at hle
  omega

lemma c5_geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (∑ k ∈ Finset.range K, r ^ k) * (1 - r) = 1 - r ^ K := by
    have h := geom_sum_mul r K
    linarith
  have hle : (∑ k ∈ Finset.range K, r ^ k) * (1 - r) ≤ 1 := by
    rw [hmul]
    have hpow : 0 ≤ r ^ K := pow_nonneg hr0 K
    linarith
  rw [← one_div, le_div_iff₀ h1r]
  exact hle

lemma c5_inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have h1t : 0 < 1 - t := by linarith
  rw [← one_div, div_le_iff₀ h1t]
  have hexp : 2 * t + 1 ≤ Real.exp (2 * t) := Real.add_one_le_exp (2 * t)
  nlinarith

lemma c5_rankin_uncovered_subset_general {x z k : ℕ} (hz : 1 ≤ z) (hk : 2 ≤ k) (hx : 2 * k * z ≤ x) :
    let B2 : Finset ℕ := (Finset.Ioc z (x / k)).filter Nat.Prime
    (Finset.range x).filter (fun n => ∀ p ∈ B2, n % p ≠ 0) ⊆
      (Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ z) ∪
      ((Finset.Ico 1 k) ×ˢ ((Finset.Ioo (x / k) x).filter Nat.Prime)).image (fun mq => mq.1 * mq.2) := by
  intro B2 n hn
  rw [Finset.mem_filter, Finset.mem_range] at hn
  rcases hn with ⟨hnx, hnotdiv⟩
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨p, hp, hzp, hp2z⟩ := Nat.exists_prime_lt_and_le_two_mul z (by omega)
    have h2z_le : 2 * z ≤ x / k := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    have hp_mem : p ∈ B2 := by
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hzp, le_trans hp2z h2z_le⟩, hp⟩
    exact hnotdiv p hp_mem (Nat.zero_mod p)
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  by_cases hsmooth : ∀ p ∈ n.primeFactors, p ≤ z
  · left
    exact ⟨⟨by omega, hnx⟩, hsmooth⟩
  · right
    push Not at hsmooth
    rcases hsmooth with ⟨q, hq_pf, hqz⟩
    have hq : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_pf
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq_pf
    have hq_gt : x / k < q := by
      by_contra hle
      push Not at hle
      have hq_mem : q ∈ B2 := by
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hqz, hle⟩, hq⟩
      exact hnotdiv q hq_mem (Nat.dvd_iff_mod_eq_zero.mp hqn)
    rcases hqn with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      simp at hn0
    have hq_lt : q < x := by
      have : q * 1 ≤ q * m := Nat.mul_le_mul_left q hm1
      omega
    have hm_lt : m < k := by
      by_contra hge
      push Not at hge
      have h1 : x < k * q := by
        have := Nat.div_add_mod x k
        have := Nat.mod_lt x (by omega : 0 < k)
        nlinarith
      have h2 : k * q ≤ m * q := Nat.mul_le_mul_right q hge
      nlinarith
    refine ⟨(m, q), ?_, mul_comm m q⟩
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨hm1, hm_lt⟩, ⟨hq_gt, hq_lt⟩, hq⟩

lemma c5_rankin_uncovered_subset {x z : ℕ} (hz : 1 ≤ z) (hx : 4 * z ≤ x) :
    let B2 : Finset ℕ := (Finset.Ioc z (x / 2)).filter Nat.Prime
    (Finset.range x).filter (fun n => ∀ p ∈ B2, n % p ≠ 0) ⊆
      (Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ z) ∪
      (Finset.Ioo (x / 2) x).filter Nat.Prime := by
  intro B2
  have hgen := c5_rankin_uncovered_subset_general (x := x) (z := z) (k := 2) hz (le_refl 2) (by omega)
  refine hgen.trans ?_
  intro n hn
  rw [Finset.mem_union] at hn ⊢
  rcases hn with h1 | h2
  · exact Or.inl h1
  · right
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨⟨m, q⟩, hmq, rfl⟩
    rw [Finset.mem_product, Finset.mem_Ico] at hmq
    have hm1 : m = 1 := by omega
    subst hm1
    simpa only [one_mul] using hmq.2

lemma c5_sum_rpow_neg_smooth_le_euler (x : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (σ : ℝ) (hσ : 0 < σ) :
    ∑ n ∈ (Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ P),
      (n : ℝ) ^ (-σ) ≤
    ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub :
        (Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆
          ({1} : Finset ℕ) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne
      have hp_pf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      exact Finset.notMem_empty p (hn.2 p hp_pf)
    calc
      ∑ n ∈ (Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)),
          (n : ℝ) ^ (-σ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = 1 := by simp
  | @insert q P hqP ih =>
    have hq : Nat.Prime q := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hih := ih hP'
    rw [Finset.prod_insert hqP]
    set S_new := (Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ insert q P)
    set S_old := (Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ P)
    let g : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ (n.factorization q))
    have hg_mul : ∀ n : ℕ, q ^ (g n).1 * (g n).2 = n := fun n =>
      Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
    have hg_inj : Set.InjOn g (S_new : Set ℕ) := by
      intro a _ b _ hab
      have ha := hg_mul a
      have hb := hg_mul b
      rw [hab] at ha
      exact ha.symm.trans hb
    have hg_maps : S_new.image g ⊆ (Finset.range x) ×ˢ S_old := by
      intro km hkm
      rw [Finset.mem_image] at hkm
      rcases hkm with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨hn1, hnx⟩, hnf⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
      have hmul := hg_mul n
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · change n.factorization q < x
        have h1 : 2 ≤ q := hq.two_le
        have h2 : n.factorization q < 2 ^ (n.factorization q) := Nat.lt_two_pow_self
        have h3 : 2 ^ (n.factorization q) ≤ q ^ (n.factorization q) := Nat.pow_le_pow_left h1 _
        have h4 : q ^ (n.factorization q) ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n q)
        omega
      · by_contra h0
        have hm0 : (g n).2 = 0 := by omega
        rw [hm0, mul_zero] at hmul
        omega
      · exact lt_of_le_of_lt (Nat.div_le_self n _) hnx
      · intro p hp_pf
        have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_pf
        have hpm : p ∣ (g n).2 := Nat.dvd_of_mem_primeFactors hp_pf
        have hmn : (g n).2 ∣ n := ⟨q ^ (g n).1, by rw [mul_comm]; exact hmul.symm⟩
        have hpn : p ∣ n := dvd_trans hpm hmn
        have hp_ins := hnf p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
        rw [Finset.mem_insert] at hp_ins
        rcases hp_ins with hpeq | hpP
        · exfalso
          rw [hpeq] at hpm
          rcases hpm with ⟨t, ht⟩
          have hpow_dvd : q ^ (n.factorization q + 1) ∣ n := by
            refine ⟨t, ?_⟩
            calc
              n = q ^ (n.factorization q) * (g n).2 := hmul.symm
              _ = q ^ (n.factorization q) * (q * t) := by rw [ht]
              _ = q ^ (n.factorization q + 1) * t := by rw [pow_succ]; ring
          have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd
          omega
        · exact hpP
    have hterm : ∀ n ∈ S_new, (n : ℝ) ^ (-σ) = ((q : ℝ) ^ (-σ)) ^ (g n).1 * ((g n).2 : ℝ) ^ (-σ) := by
      intro n _
      conv_lhs => rw [← hg_mul n]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast (q : ℝ) (g n).1, ← Real.rpow_mul (Nat.cast_nonneg q),
        ← Real.rpow_natCast ((q : ℝ) ^ (-σ)) (g n).1, ← Real.rpow_mul (Nat.cast_nonneg q), mul_comm]
    let f : ℕ × ℕ → ℝ := fun km => ((q : ℝ) ^ (-σ)) ^ km.1 * (km.2 : ℝ) ^ (-σ)
    have hsum_img : ∑ km ∈ S_new.image g, f km = ∑ n ∈ S_new, f (g n) :=
      Finset.sum_image hg_inj
    have hsum_le :
        ∑ n ∈ S_new, (n : ℝ) ^ (-σ) ≤
          (∑ k ∈ Finset.range x, ((q : ℝ) ^ (-σ)) ^ k) * (∑ m ∈ S_old, (m : ℝ) ^ (-σ)) := by
      calc
        ∑ n ∈ S_new, (n : ℝ) ^ (-σ)
          = ∑ n ∈ S_new, f (g n) := Finset.sum_congr rfl hterm
        _ = ∑ km ∈ S_new.image g, f km := hsum_img.symm
        _ ≤ ∑ km ∈ (Finset.range x) ×ˢ S_old, f km :=
            Finset.sum_le_sum_of_subset_of_nonneg hg_maps (fun km _ _ =>
              mul_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) _)
                (Real.rpow_nonneg (Nat.cast_nonneg km.2) _))
        _ = (∑ k ∈ Finset.range x, ((q : ℝ) ^ (-σ)) ^ k) * (∑ m ∈ S_old, (m : ℝ) ^ (-σ)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
    have hr0 : 0 ≤ (q : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    have hr1 : (q : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg q)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 hσ)
    have hgeom : ∑ k ∈ Finset.range x, ((q : ℝ) ^ (-σ)) ^ k ≤ (1 - (q : ℝ) ^ (-σ))⁻¹ :=
      c5_geom_sum_le_inv_one_sub hr0 hr1 x
    have hinv_nn : 0 ≤ (1 - (q : ℝ) ^ (-σ))⁻¹ := inv_nonneg.mpr (by linarith)
    have hS_old_nn : 0 ≤ ∑ m ∈ S_old, (m : ℝ) ^ (-σ) :=
      Finset.sum_nonneg (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
    exact hsum_le.trans (mul_le_mul hgeom hih hS_old_nn hinv_nn)

lemma c5_smooth_count_le_rankin (x z : ℕ) (σ : ℝ) (hσ0 : 0 < σ) (_hσ1 : σ ≤ 1) :
    (((Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ z)).card : ℝ) ≤
      (x : ℝ) ^ σ * ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  set P := (Finset.Icc 2 z).filter Nat.Prime
  set S := (Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ z)
  have hS_eq : S = (Finset.Ico 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ P) := by
    ext n
    simp only [S, P, Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
    intro _
    constructor
    · intro h p hp_pf
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_pf
      exact ⟨⟨hp.two_le, h p hp_pf⟩, hp⟩
    · intro h p hp_pf
      exact (h p hp_pf).1.2
  have hcard_le : (S.card : ℝ) ≤ (x : ℝ) ^ σ * ∑ n ∈ S, (n : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum]
    calc
      (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ S, (x : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        rw [Finset.mem_filter, Finset.mem_Ico] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnx : (n : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_of_lt hn.1.2
        have hrpow : (n : ℝ) ^ σ ≤ (x : ℝ) ^ σ := Real.rpow_le_rpow hn_pos.le hnx hσ0.le
        rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn_pos σ)]
        exact hrpow
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have heuler := c5_sum_rpow_neg_smooth_le_euler x P hP σ hσ0
  rw [← hS_eq] at heuler
  exact hcard_le.trans (mul_le_mul_of_nonneg_left heuler (Real.rpow_nonneg (Nat.cast_nonneg x) σ))

lemma c5_prod_primes_dvd {S : Finset ℕ} {N : ℕ}
    (hP : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hqS ih =>
    rw [Finset.prod_insert hqS]
    have hq : Nat.Prime q := hP q (Finset.mem_insert_self q S)
    have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ S, p) :=
      Nat.Coprime.prod_right (fun p hp =>
        (hq.coprime_iff_not_dvd).mpr (fun h =>
          hqS ((Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp h ▸ hp)))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q S))
      (ih hS (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

lemma c5_prod_primes_Ioc_dvd_centralBinom (m : ℕ) :
    (∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p) ∣ Nat.centralBinom m := by
  refine c5_prod_primes_dvd (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => ?_)
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  rcases hp with ⟨⟨hmp, hp2m⟩, hprime⟩
  have hmul : Nat.centralBinom m * (m.factorial * m.factorial) = (2 * m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at h
    linarith
  have hdvd_num : p ∣ (2 * m).factorial := hprime.dvd_factorial.mpr hp2m
  rw [← hmul] at hdvd_num
  have hnot_fac : ¬ p ∣ m.factorial := by
    rw [hprime.dvd_factorial]
    omega
  have hnot_sq : ¬ p ∣ m.factorial * m.factorial := fun h =>
    (hprime.dvd_mul.mp h).elim hnot_fac hnot_fac
  exact (hprime.dvd_mul.mp hdvd_num).resolve_right hnot_sq

lemma c5_card_primes_Ioc_two_pow (j : ℕ) :
    j * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 * 2 ^ j := by
  set P := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have h1 : (2 ^ j) ^ P.card ≤ ∏ p ∈ P, p := by
    calc
      (2 ^ j) ^ P.card = ∏ _p ∈ P, 2 ^ j := by simp
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod (fun p hp => by
          rw [Finset.mem_filter, Finset.mem_Ioc] at hp
          omega)
  have h2 : ∏ p ∈ P, p ≤ Nat.centralBinom (2 ^ j) := by
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    have hPeq : P = (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter Nat.Prime := by
      simp only [P, hpow]
    rw [hPeq]
    exact Nat.le_of_dvd (Nat.centralBinom_pos _) (c5_prod_primes_Ioc_dvd_centralBinom (2 ^ j))
  have h3 : Nat.centralBinom (2 ^ j) ≤ 4 ^ (2 ^ j) := Nat.centralBinom_le_four_pow (2 ^ j)
  have h4 : 2 ^ (j * P.card) ≤ 2 ^ (2 * 2 ^ j) := by
    calc
      2 ^ (j * P.card) = (2 ^ j) ^ P.card := by rw [pow_mul]
      _ ≤ 4 ^ (2 ^ j) := h1.trans (h2.trans h3)
      _ = (2 ^ 2) ^ (2 ^ j) := by norm_num
      _ = 2 ^ (2 * 2 ^ j) := by rw [← pow_mul]
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h4

lemma c5_harmonic_le_one_add_log {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.Icc 1 J, ((j : ℝ)⁻¹) ≤ 1 + Real.log (J : ℝ) := by
  induction J with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · norm_num
    · have hk1 : 1 ≤ k := hk
      have hih := ih hk1
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
      have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hstep : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hfrac : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

lemma c5_chebyshev_lower_centralBinom {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log 4 - Real.log ((2 * m + 1 : ℕ) : ℝ) ≤
      ((Erdos467.primesUpTo (2 * m)).card : ℝ) * Real.log ((2 * m : ℕ) : ℝ) := by
  have hcb_pos : 0 < Nat.centralBinom m := Nat.centralBinom_pos m
  have hsub : (Nat.centralBinom m).primeFactors ⊆ Erdos467.primesUpTo (2 * m) := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Nat.centralBinom m := Nat.dvd_of_mem_primeFactors hp
    have hfac_pos : 1 ≤ (Nat.centralBinom m).factorization p :=
      (hprime.dvd_iff_one_le_factorization hcb_pos.ne').mp hdvd
    have hle_pow : p ≤ p ^ (Nat.centralBinom m).factorization p := by
      calc
        p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (Nat.centralBinom m).factorization p := Nat.pow_le_pow_right hprime.pos hfac_pos
    have hpow_le : p ^ (Nat.centralBinom m).factorization p ≤ 2 * m := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.pow_factorization_choose_le (by omega)
    rw [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hprime.two_le, hle_pow.trans hpow_le⟩, hprime⟩
  have hcb_le : Nat.centralBinom m ≤ (2 * m) ^ (Erdos467.primesUpTo (2 * m)).card := by
    calc
      Nat.centralBinom m
        = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p := by
            have h := Nat.factorization_prod_pow_eq_self hcb_pos.ne'
            simpa only [Finsupp.prod, Nat.support_factorization] using h.symm
      _ ≤ ∏ _p ∈ (Nat.centralBinom m).primeFactors, (2 * m) := by
            refine Finset.prod_le_prod (fun p _ => ?_)
            rw [Nat.centralBinom_eq_two_mul_choose]
            exact Nat.pow_factorization_choose_le (by omega)
      _ = (2 * m) ^ (Nat.centralBinom m).primeFactors.card := by simp
      _ ≤ (2 * m) ^ (Erdos467.primesUpTo (2 * m)).card :=
            Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  have h4 : 4 ^ m ≤ (2 * m + 1) * (2 * m) ^ (Erdos467.primesUpTo (2 * m)).card := by
    have h1 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
    exact h1.trans (Nat.mul_le_mul_left (2 * m + 1) hcb_le)
  have h4_real : ((4 : ℝ) ^ m) ≤ ((2 * m + 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) ^ (Erdos467.primesUpTo (2 * m)).card) := by
    exact_mod_cast h4
  have hlog := Real.log_le_log (by positivity) h4_real
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  linarith

def c5_SharedMediumScaleCoverGap : Prop :=
  ∀ᶠ x : ℕ in Filter.atTop,
    ∃ A1 B1 A2 B2 : Finset ℕ,
      A1 ∪ A2 ⊆ Erdos467.primesUpTo x ∧ B1 ∪ B2 ⊆ Erdos467.primesUpTo x ∧
      (A1 ∪ A2) ∩ (B1 ∪ B2) = ∅ ∧ A1 ∩ A2 = ∅ ∧ B1 ∩ B2 = ∅ ∧
      (A1 ∪ A2).Nonempty ∧ (B1 ∪ B2).Nonempty ∧
      (∀ r1 : ℕ → ℕ,
        ((Finset.range x).filter (fun n => ∀ p ∈ A1, n % p ≠ r1 p % p)).card ≤
          Nat.ceil ((∏ p ∈ A1, (1 - (p : ℝ)⁻¹)) * x) →
        ∃ r2 : ℕ → ℕ, ∀ n ∈ (Finset.range x).filter (fun m => ∀ p ∈ A1, m % p ≠ r1 p % p),
          ∃ q ∈ A2, n % q = r2 q % q) ∧
      (∀ r1 : ℕ → ℕ,
        ((Finset.range x).filter (fun n => ∀ p ∈ B1, n % p ≠ r1 p % p)).card ≤
          Nat.ceil ((∏ p ∈ B1, (1 - (p : ℝ)⁻¹)) * x) →
        ∃ r2 : ℕ → ℕ, ∀ n ∈ (Finset.range x).filter (fun m => ∀ p ∈ B1, m % p ≠ r1 p % p),
          ∃ q ∈ B2, n % q = r2 q % q)

lemma c5_target_of_open_gap (h_gap : c5_SharedMediumScaleCoverGap) :
    Erdos467.erdos_467_stmt := by
  refine h_gap.mono (fun x hx => ?_)
  rcases hx with ⟨A1, B1, A2, B2, hAsub, hBsub, hABdisj, hAdisj, hBdisj, hAne, hBne, hA2, hB2⟩
  have hA1_pos : ∀ p ∈ A1, 0 < p := fun p hp =>
    (Finset.mem_filter.mp (hAsub (Finset.mem_union_left A2 hp))).2.pos
  have hB1_pos : ∀ p ∈ B1, 0 < p := fun p hp =>
    (Finset.mem_filter.mp (hBsub (Finset.mem_union_left B2 hp))).2.pos
  obtain ⟨rA1, hrA1⟩ := c4_sequential_greedy_real_bound (Finset.range x) A1 hA1_pos
  obtain ⟨rB1, hrB1⟩ := c4_sequential_greedy_real_bound (Finset.range x) B1 hB1_pos
  rw [Finset.card_range] at hrA1 hrB1
  have hrA1_nat :
      ((Finset.range x).filter (fun n => ∀ p ∈ A1, n % p ≠ rA1 p % p)).card ≤
        Nat.ceil ((∏ p ∈ A1, (1 - (p : ℝ)⁻¹)) * x) := by
    exact_mod_cast hrA1.trans (Nat.le_ceil _)
  have hrB1_nat :
      ((Finset.range x).filter (fun n => ∀ p ∈ B1, n % p ≠ rB1 p % p)).card ≤
        Nat.ceil ((∏ p ∈ B1, (1 - (p : ℝ)⁻¹)) * x) := by
    exact_mod_cast hrB1.trans (Nat.le_ceil _)
  obtain ⟨rA2, hrA2⟩ := hA2 rA1 hrA1_nat
  obtain ⟨rB2, hrB2⟩ := hB2 rB1 hrB1_nat
  obtain ⟨rA, hrA⟩ := c4_single_cover_of_split hAdisj rA1 rA2 hrA2
  obtain ⟨rB, hrB⟩ := c4_single_cover_of_split hBdisj rB1 rB2 hrB2
  exact c4_exists_double_cover_of_disjoint_subcovers hAsub hBsub hAne hBne hABdisj rA rB hrA hrB

lemma c6_primesUpTo_subset_dyadic (y : ℕ) (m k : ℕ) (hy : y ≤ 2 ^ (k + 1)) :
    Erdos467.primesUpTo y ⊆
      Finset.Icc 1 (2 ^ m) ∪
        (Finset.Icc m k).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
  intro p hp
  rw [Erdos467.primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
  rcases hp with ⟨⟨hp2, hpy⟩, hp_prime⟩
  rw [Finset.mem_union]
  by_cases hle : p ≤ 2 ^ m
  · left
    rw [Finset.mem_Icc]
    exact ⟨by omega, hle⟩
  · right
    push_neg at hle
    have hp_pos : 0 < p := by omega
    let j := Nat.log 2 (p - 1)
    have hpow_le : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
    have hj_ge : m ≤ j := by
      by_contra hlt
      push_neg at hlt
      have h1 : j + 1 ≤ m := by omega
      have h2 : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h1
      omega
    have hj_le : j ≤ k := by
      by_contra hgt
      push_neg at hgt
      have h1 : k + 1 ≤ j := by omega
      have h2 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h1
      omega
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj_ge, hj_le⟩, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, hp_prime⟩
