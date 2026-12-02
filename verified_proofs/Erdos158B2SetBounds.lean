import Mathlib

/-!
# Erdős Problem #158 — Erdős (1955) `B₂[1]` Sidon Theorem, Exact `B₂[2]` Sidon-Fiber Lift & Beta-Convolution `liminf ≤ 23/10`

Standalone, Mathlib-only Lean 4 formalization of **69 kernel-verified declarations**
(`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
proved across 2 tranches (`10` cycles, `61%` Headwall) in the autonomous `proof_harness` campaign on
**Erdős Problem #158**: for an infinite `B₂[2]` set `A ⊆ ℕ`, must `liminf |A ∩ [0, N)| · N^{-1/2} = 0`?

## Headline Verified Theorems Included
- **Full Erdős (1955) `B₂[1]` Sidon Theorem:** `c6_b2_one_liminf_zero` proves unconditionally
  `Filter.liminf (fun N => ↑(S ∩ Set.Iio N).ncard * ↑N ^ (-1 / 2)) Filter.atTop = 0` for every
  infinite `B₂[1]` (Sidon) set `S`.
- **Exact `B₂[2]` Sidon-Fiber Lift:** `c6_b2_two_Xd_liminf_zero` proves unconditionally that for
  every `B₂[2]` set `A` and every shift `d > 0`, the fiber `X_d = {a ∈ A | a + d ∈ A}` satisfies
  `liminf |X_d ∩ [0, N)| · N^{-1/2} = 0`.
- **Infinite Beta-Convolution Abel-Summation Bound:** `c7_b2_two_liminf_le_const` proves
  `liminf |A ∩ [0, N)| · N^{-1/2} ≤ 23/10` (beating trivial `2√2 ≈ 2.828`) via pure finite Abel
  summation with zero integrals or `Real.pi`.
- **Additive Energy & Global Shift-Cover Capacity:** `c1_additive_energy_le`,
  `c9_b2_two_diff_l2_le`, and `c10_global_shift_cover_recip_le`.

> **Honest Status:** The full Erdős #158 conjecture for `B₂[2]` remains open (multi-scale `C_j + S_j`
> product-Sidon packings block single-block reciprocal-difference & shift-cover methods). All 69
> theorems below are unconditionally proved in Lean 4 against Mathlib only.
-/

set_option linter.unusedVariables false

namespace Erdos158

/-- A set `A ⊆ ℕ` is a `B₂[g]` set if every `n : ℕ` has at most `g` unordered representations
`a + b = n` with `a ≤ b` and `a, b ∈ A`. -/
def B2 (g : ℕ) (A : Set ℕ) : Prop :=
  ∀ (n : ℕ), {x : ℕ × ℕ | x.1 + x.2 = n ∧ x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A}.encard ≤ (g : ℕ∞)

end Erdos158


lemma c1_b2_pair_count (g : ℕ) (A : Set ℕ) (hB : Erdos158.B2 g A) (N : ℕ) :
    (A ∩ Set.Iio N).ncard * ((A ∩ Set.Iio N).ncard + 1) ≤ 4 * g * N := by
  have hfin : (A ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  set S : Finset ℕ := hfin.toFinset
  have hScard : (A ∩ Set.Iio N).ncard = S.card := Set.ncard_eq_toFinset_card _ hfin
  rw [hScard]
  set P : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.1 ≤ p.2)
  have hPcard : 2 * P.card = S.card * (S.card + 1) := by
    have hdisj : Disjoint ((S ×ˢ S).filter (fun p => p.1 < p.2))
        ((S ×ˢ S).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; omega
    have hlt_eq : ((S ×ˢ S).filter (fun p => p.1 < p.2)).card =
        ((S ×ˢ S).filter (fun p => p.2 < p.1)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p1 _ p2 _ h
        ext <;> simp_all
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
        ext <;> omega
      · intro a ha
        exact ⟨(a, a), by simp [ha], rfl⟩
    have hPsplit : P.card = ((S ×ˢ S).filter (fun p => p.1 < p.2)).card + S.card := by
      rw [← hdiag, ← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_union]
        constructor
        · intro ⟨hmem, hle⟩
          rcases Nat.eq_or_lt_of_le hle with h | h
          · exact Or.inr ⟨hmem, h⟩
          · exact Or.inl ⟨hmem, h⟩
        · rintro (⟨hmem, hlt⟩ | ⟨hmem, heq⟩)
          · exact ⟨hmem, hlt.le⟩
          · exact ⟨hmem, heq.le⟩
      · rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hS2 : (S ×ˢ S).card = ((S ×ˢ S).filter (fun p => p.1 < p.2)).card +
        ((S ×ˢ S).filter (fun p => p.2 < p.1)).card + S.card := by
      rw [← hdiag, ← Finset.card_union_of_disjoint hdisj, ← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hmem
          rcases lt_trichotomy p.1 p.2 with h | h | h
          · exact Or.inl (Or.inl ⟨hmem, h⟩)
          · exact Or.inr ⟨hmem, h⟩
          · exact Or.inl (Or.inr ⟨hmem, h⟩)
        · rintro ((⟨hmem, _⟩ | ⟨hmem, _⟩) | ⟨hmem, _⟩) <;> exact hmem
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_union, Finset.mem_filter] at hp1 hp2
        omega
    rw [Finset.card_product] at hS2
    nlinarith
  have hmaps : ∀ p ∈ P, p.1 + p.2 ∈ Finset.range (2 * N) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product, S, Set.Finite.mem_toFinset,
      Set.mem_inter_iff, Set.mem_Iio, Finset.mem_range] at hp ⊢
    omega
  have hfib : ∀ n ∈ Finset.range (2 * N), (P.filter (fun p => p.1 + p.2 = n)).card ≤ g := by
    intro n _
    have hsub : (↑(P.filter (fun p => p.1 + p.2 = n)) : Set (ℕ × ℕ)) ⊆
        {x | x.1 + x.2 = n ∧ x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A} := by
      intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, P, Finset.mem_product, S,
        Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iio] at hp
      exact ⟨hp.2, hp.1.2, hp.1.1.1.1, hp.1.1.2.1⟩
    have hle := (Set.encard_le_encard hsub).trans (hB n)
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle
  have hPbound : P.card ≤ 2 * N * g := by
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum]
    calc ∑ n ∈ Finset.range (2 * N), (P.filter (fun p => p.1 + p.2 = n)).card
        ≤ ∑ _n ∈ Finset.range (2 * N), g := Finset.sum_le_sum hfib
      _ = 2 * N * g := by simp
  nlinarith

lemma c1_Xd_partition_sidon (A : Set ℕ) (hB : Erdos158.B2 2 A) (d : ℕ) (hd : 0 < d) (r : ℕ) :
    Erdos158.B2 1 {a : ℕ | a ∈ A ∧ a + d ∈ A ∧ (a / d) % 2 = r} := by
  intro n
  rw [Nat.cast_one, Set.encard_le_one_iff]
  intro x y hx hy
  rcases hx with ⟨hsumx, hlex, ⟨hx1A, hx1dA, hx1r⟩, ⟨hx2A, hx2dA, hx2r⟩⟩
  rcases hy with ⟨hsumy, hley, ⟨hy1A, hy1dA, hy1r⟩, ⟨hy2A, hy2dA, hy2r⟩⟩
  by_contra hne
  have hcase : x.1 < y.1 ∨ y.1 < x.1 := by
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact Or.inl h
    · exfalso; exact hne (Prod.ext h (by omega))
    · exact Or.inr h
  suffices hmain : ∀ (a b c e : ℕ),
      a ∈ A → a + d ∈ A → (a / d) % 2 = r →
      b ∈ A → b + d ∈ A → (b / d) % 2 = r →
      c ∈ A → c + d ∈ A → (c / d) % 2 = r →
      e ∈ A → e + d ∈ A → (e / d) % 2 = r →
      a + b = c + e → a ≤ b → c ≤ e → a < c → False by
    rcases hcase with hlt | hlt
    · exact hmain x.1 x.2 y.1 y.2 hx1A hx1dA hx1r hx2A hx2dA hx2r hy1A hy1dA hy1r hy2A hy2dA hy2r
        (hsumx.trans hsumy.symm) hlex hley hlt
    · exact hmain y.1 y.2 x.1 x.2 hy1A hy1dA hy1r hy2A hy2dA hy2r hx1A hx1dA hx1r hx2A hx2dA hx2r
        (hsumy.trans hsumx.symm) hley hlex hlt
  intro a b c e ha had har hb hbd _ hc hcd hcr he hed _ hsum hab hce hac
  have heb : e < b := by omega
  let Sset : Set (ℕ × ℕ) := {p | p.1 + p.2 = a + b + d ∧ p.1 ≤ p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A}
  have hp1 : (a, b + d) ∈ Sset := ⟨by omega, by omega, ha, hbd⟩
  have hp2 : (min (a + d) b, max (a + d) b) ∈ Sset := by
    refine ⟨by omega, min_le_max, ?_, ?_⟩
    · rcases min_choice (a + d) b with h | h <;> rw [h] <;> assumption
    · rcases max_choice (a + d) b with h | h <;> rw [h] <;> assumption
  have hp3 : (c, e + d) ∈ Sset := ⟨by omega, by omega, hc, hed⟩
  have hp4 : (min (c + d) e, max (c + d) e) ∈ Sset := by
    refine ⟨by omega, min_le_max, ?_, ?_⟩
    · rcases min_choice (c + d) e with h | h <;> rw [h] <;> assumption
    · rcases max_choice (c + d) e with h | h <;> rw [h] <;> assumption
  have h12 : (a, b + d) ≠ (min (a + d) b, max (a + d) b) := by
    intro h; have := congrArg Prod.fst h; dsimp only at this; omega
  have h13 : (a, b + d) ≠ (c, e + d) := by
    intro h; have := congrArg Prod.fst h; dsimp only at this; omega
  have h14 : (a, b + d) ≠ (min (c + d) e, max (c + d) e) := by
    intro h; have := congrArg Prod.fst h; dsimp only at this; omega
  have hcard_le : ∀ (q1 q2 q3 : ℕ × ℕ), q1 ∈ Sset → q2 ∈ Sset → q3 ∈ Sset →
      q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 → False := by
    intro q1 q2 q3 hq1 hq2 hq3 hq12 hq13 hq23
    have hsub : (↑({q1, q2, q3} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆ Sset := by
      intro q hq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hle := (Set.encard_le_encard hsub).trans (hB (a + b + d))
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    have h3 : ({q1, q2, q3} : Finset (ℕ × ℕ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hq23]
      · simp [hq12, hq13]
    rw [h3] at hle
    norm_cast at hle
  have h34 : (c, e + d) = (min (c + d) e, max (c + d) e) := by
    by_contra hne34
    exact hcard_le _ _ _ hp1 hp3 hp4 h13 h14 hne34
  have h23 : (min (a + d) b, max (a + d) b) = (c, e + d) := by
    by_contra hne23
    exact hcard_le _ _ _ hp1 hp2 hp3 h12 h13 hne23
  have hce_eq : c = e := by
    have := congrArg Prod.fst h34
    dsimp only at this
    omega
  have had_eq : a + d = c := by
    have := congrArg Prod.fst h23
    dsimp only at this
    omega
  have hdiv : c / d = a / d + 1 := by
    rw [← had_eq, Nat.add_div_right a hd]
  omega

lemma c1_Xd_card_bound (A : Set ℕ) (hB : Erdos158.B2 2 A) (d : ℕ) (hd : 0 < d) (N : ℕ) :
    ({a : ℕ | a ∈ A ∧ a + d ∈ A} ∩ Set.Iio N).ncard ^ 2 ≤ 16 * N := by
  let X0 : Set ℕ := {a : ℕ | a ∈ A ∧ a + d ∈ A ∧ (a / d) % 2 = 0}
  let X1 : Set ℕ := {a : ℕ | a ∈ A ∧ a + d ∈ A ∧ (a / d) % 2 = 1}
  have hB0 : Erdos158.B2 1 X0 := c1_Xd_partition_sidon A hB d hd 0
  have hB1 : Erdos158.B2 1 X1 := c1_Xd_partition_sidon A hB d hd 1
  have h0 := c1_b2_pair_count 1 X0 hB0 N
  have h1 := c1_b2_pair_count 1 X1 hB1 N
  have hsub : {a : ℕ | a ∈ A ∧ a + d ∈ A} ∩ Set.Iio N ⊆ (X0 ∩ Set.Iio N) ∪ (X1 ∩ Set.Iio N) := by
    intro a ⟨⟨ha, had⟩, haN⟩
    have hmod : (a / d) % 2 = 0 ∨ (a / d) % 2 = 1 := by omega
    rcases hmod with h | h
    · exact Or.inl ⟨⟨ha, had, h⟩, haN⟩
    · exact Or.inr ⟨⟨ha, had, h⟩, haN⟩
  have hfin0 : (X0 ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  have hfin1 : (X1 ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  have hle : ({a : ℕ | a ∈ A ∧ a + d ∈ A} ∩ Set.Iio N).ncard ≤
      (X0 ∩ Set.Iio N).ncard + (X1 ∩ Set.Iio N).ncard := by
    calc ({a : ℕ | a ∈ A ∧ a + d ∈ A} ∩ Set.Iio N).ncard
        ≤ ((X0 ∩ Set.Iio N) ∪ (X1 ∩ Set.Iio N)).ncard := Set.ncard_le_ncard hsub (hfin0.union hfin1)
      _ ≤ (X0 ∩ Set.Iio N).ncard + (X1 ∩ Set.Iio N).ncard := Set.ncard_union_le _ _
  have hk0 : (X0 ∩ Set.Iio N).ncard ^ 2 ≤ 4 * N := by nlinarith
  have hk1 : (X1 ∩ Set.Iio N).ncard ^ 2 ≤ 4 * N := by nlinarith
  have hsq : ((X0 ∩ Set.Iio N).ncard + (X1 ∩ Set.Iio N).ncard) ^ 2 ≤
      2 * ((X0 ∩ Set.Iio N).ncard ^ 2 + (X1 ∩ Set.Iio N).ncard ^ 2) := by
    zify
    nlinarith [sq_nonneg (((X0 ∩ Set.Iio N).ncard : ℤ) - (X1 ∩ Set.Iio N).ncard)]
  have hle2 : ({a : ℕ | a ∈ A ∧ a + d ∈ A} ∩ Set.Iio N).ncard ^ 2 ≤
      ((X0 ∩ Set.Iio N).ncard + (X1 ∩ Set.Iio N).ncard) ^ 2 := Nat.pow_le_pow_left hle 2
  omega

lemma c1_term_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2) := by
  positivity

lemma c1_term_le_three (A : Set ℕ) (hB : Erdos158.B2 2 A) (N : ℕ) :
    ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2) ≤ 3 := by
  by_cases hN : N = 0
  · subst hN
    simp [Real.zero_rpow (by norm_num : ((-1 : ℝ) / 2) ≠ 0)]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hpc := c1_b2_pair_count 2 A hB N
    set k : ℕ := (A ∩ Set.Iio N).ncard
    have hk2 : (k : ℝ) ^ 2 ≤ 8 * (N : ℝ) := by
      have : k ^ 2 ≤ 8 * N := by nlinarith
      exact_mod_cast this
    have hrpow : (N : ℝ) ^ ((-1 : ℝ) / 2) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [neg_div, Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    rw [← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]
    have hsq : (k : ℝ) ^ 2 ≤ (3 * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNpos.le]
      nlinarith
    nlinarith [Real.sqrt_nonneg (N : ℝ)]

lemma c1_target_of_frequently_small
    (h_main : ∀ (A : Set ℕ), A.Infinite → Erdos158.B2 2 A →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ N in Filter.atTop,
        ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2) < ε) :
    True ↔ ∀ (A : Set ℕ), A.Infinite → Erdos158.B2 2 A →
      Filter.liminf (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2))
        Filter.atTop = 0 := by
  simp only [true_iff]
  intro A hInf hB
  set f : ℕ → ℝ := fun N => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)
  have hge0 : 0 ≤ Filter.liminf f Filter.atTop := by
    apply Filter.le_liminf_of_le
    · exact Filter.isCoboundedUnder_ge_of_le Filter.atTop (c1_term_le_three A hB)
    · exact Filter.Eventually.of_forall (c1_term_nonneg A)
  have hle0 : Filter.liminf f Filter.atTop ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    apply Filter.liminf_le_of_frequently_le
    · exact (h_main A hInf hB ε hε).mono (fun _ h => h.le)
    · exact Filter.isBoundedUnder_of ⟨0, c1_term_nonneg A⟩
  exact le_antisymm hle0 hge0

lemma c1_additive_energy_le (g : ℕ) (A : Set ℕ) (hB : Erdos158.B2 g A) (N : ℕ) :
    let hfin : (A ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
    let S : Finset ℕ := hfin.toFinset
    2 * ∑ d ∈ Finset.Ico 1 N, ((S.filter (fun a => a + d ∈ S)).card) ^ 2 + S.card ^ 2 ≤
      2 * g * S.card ^ 2 := by
  intro hfin S
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q => q.1.1 + q.2.2 = q.1.2 + q.2.1)
  have hQ_upper : Q.card ≤ 2 * g * S.card ^ 2 := by
    let Q_sum : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    have hQ_eq : Q.card = Q_sum.card := by
      refine Finset.card_bij (fun q _ => ((q.1.1, q.2.2), (q.1.2, q.2.1))) ?_ ?_ ?_
      · intro q hq
        simp only [Q, Q_sum, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.1.2, hq.1.2.1⟩⟩, hq.2⟩
      · intro q1 _ q2 _ h
        simp only [Prod.mk.injEq] at h
        ext <;> simp [h]
      · intro q hq
        simp only [Q, Q_sum, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨((q.1.1, q.2.1), (q.2.2, q.1.2)),
          by simp only [Q, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.2.2, hq.1.1.2⟩⟩, hq.2⟩,
          rfl⟩
    rw [hQ_eq]
    have hmaps : ∀ q ∈ Q_sum, q.1 ∈ S ×ˢ S := by
      intro q hq
      simp only [Q_sum, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact hq.1.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ p1 ∈ S ×ˢ S, (Q_sum.filter (fun q => q.1 = p1)).card ≤ 2 * g := by
      intro p1 _
      let n := p1.1 + p1.2
      let F := (S ×ˢ S).filter (fun p => p.1 + p.2 = n)
      have hcard_eq : (Q_sum.filter (fun q => q.1 = p1)).card ≤ F.card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_filter, Q_sum, Finset.mem_product] at hq
          simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_product, n]
          have h1 := congrArg Prod.fst hq.2
          have h2 := congrArg Prod.snd hq.2
          exact ⟨hq.1.1.2, by omega⟩
        · intro q1 hq1 q2 hq2 heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
          exact Prod.ext (hq1.2.trans hq2.2.symm) heq
      have hF_le : F.card ≤ 2 * g := by
        let F1 := F.filter (fun p => p.1 ≤ p.2)
        let F2 := F.filter (fun p => p.2 ≤ p.1)
        have hF_sub : F ⊆ F1 ∪ F2 := by
          intro p hp
          simp only [F1, F2, Finset.mem_union, Finset.mem_filter]
          rcases le_total p.1 p.2 with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
        have hF1 : F1.card ≤ g := by
          have hsub : (↑F1 : Set (ℕ × ℕ)) ⊆ {x | x.1 + x.2 = n ∧ x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A} := by
            intro p hp
            simp only [Finset.mem_coe, F1, F, Finset.mem_filter, Finset.mem_product, S,
              Set.Finite.mem_toFinset, Set.mem_inter_iff] at hp
            exact ⟨hp.1.2, hp.2, hp.1.1.1.1, hp.1.1.2.1⟩
          have hle := (Set.encard_le_encard hsub).trans (hB n)
          rw [Set.encard_coe_eq_coe_finsetCard] at hle
          exact_mod_cast hle
        have hF2 : F2.card ≤ F1.card := by
          refine Finset.card_le_card_of_injOn (fun p => (p.2, p.1)) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, F2, F1, F, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega⟩, hp.2⟩
          · intro p1 _ p2 _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.2 h.1
        calc F.card ≤ (F1 ∪ F2).card := Finset.card_le_card hF_sub
          _ ≤ F1.card + F2.card := Finset.card_union_le _ _
          _ ≤ 2 * g := by omega
      exact hcard_eq.trans hF_le
    calc ∑ p1 ∈ S ×ˢ S, (Q_sum.filter (fun q => q.1 = p1)).card
        ≤ ∑ _p1 ∈ S ×ˢ S, 2 * g := Finset.sum_le_sum hfib
      _ = (S ×ˢ S).card * (2 * g) := by simp
      _ = 2 * g * S.card ^ 2 := by rw [Finset.card_product, sq]; ring
  let Q0 := Q.filter (fun q => q.1.1 = q.1.2)
  let Qpos := Q.filter (fun q => q.1.1 < q.1.2)
  let Qneg := Q.filter (fun q => q.1.2 < q.1.1)
  have hQ0_card : Q0.card = S.card ^ 2 := by
    have hbij : Q0.card = (S ×ˢ S).card := by
      refine Finset.card_bij (fun q _ => (q.1.1, q.2.1)) ?_ ?_ ?_
      · intro q hq
        simp only [Q0, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨hq.1.1.1.1, hq.1.1.2.1⟩
      · intro q1 hq1 q2 hq2 h
        simp only [Q0, Q, Finset.mem_filter, Finset.mem_product] at hq1 hq2
        simp only [Prod.mk.injEq] at h
        ext <;> omega
      · intro p hp
        simp only [Finset.mem_product] at hp
        exact ⟨((p.1, p.1), (p.2, p.2)), by simp [Q0, Q, hp.1, hp.2], rfl⟩
    rw [hbij, Finset.card_product, sq]
  have hQpos_eq_neg : Qpos.card = Qneg.card := by
    refine Finset.card_bij (fun q _ => ((q.1.2, q.1.1), (q.2.2, q.2.1))) ?_ ?_ ?_
    · intro q hq
      simp only [Qpos, Qneg, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨⟨hq.1.1.1.2, hq.1.1.1.1⟩, ⟨hq.1.1.2.2, hq.1.1.2.1⟩⟩, by omega⟩, hq.2⟩
    · intro q1 _ q2 _ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h]
    · intro q hq
      simp only [Qpos, Qneg, Q, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨((q.1.2, q.1.1), (q.2.2, q.2.1)),
        by simp only [Qpos, Q, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨⟨⟨hq.1.1.1.2, hq.1.1.1.1⟩, ⟨hq.1.1.2.2, hq.1.1.2.1⟩⟩, by omega⟩, hq.2⟩,
        rfl⟩
  have hQpos_card : Qpos.card = ∑ d ∈ Finset.Ico 1 N, ((S.filter (fun a => a + d ∈ S)).card) ^ 2 := by
    have hmaps : ∀ q ∈ Qpos, q.1.2 - q.1.1 ∈ Finset.Ico 1 N := by
      intro q hq
      simp only [Qpos, Q, Finset.mem_filter, Finset.mem_product, S, Set.Finite.mem_toFinset,
        Set.mem_inter_iff, Set.mem_Iio, Finset.mem_Ico] at hq ⊢
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl ?_
    intro d hd
    rw [sq, ← Finset.card_product]
    refine Finset.card_bij (fun q _ => (q.1.1, q.2.1)) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Qpos, Q, Finset.mem_product] at hq ⊢
      have hb : q.1.1 + d = q.1.2 := by omega
      have he : q.2.1 + d = q.2.2 := by omega
      exact ⟨⟨hq.1.1.1.1.1, hb ▸ hq.1.1.1.1.2⟩, ⟨hq.1.1.1.2.1, he ▸ hq.1.1.1.2.2⟩⟩
    · intro q1 hq1 q2 hq2 h
      simp only [Finset.mem_filter, Qpos, Q, Finset.mem_product] at hq1 hq2
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp hd
      exact ⟨((p.1, p.1 + d), (p.2, p.2 + d)),
        by simp only [Finset.mem_filter, Qpos, Q, Finset.mem_product]
           exact ⟨⟨⟨⟨⟨hp.1.1, hp.1.2⟩, ⟨hp.2.1, hp.2.2⟩⟩, by omega⟩, by omega⟩, by omega⟩,
        rfl⟩
  have hQ_split : Q0.card + Qpos.card + Qneg.card ≤ Q.card := by
    have hd1 : Disjoint Q0 Qpos := by rw [Finset.disjoint_filter]; intro q _ h1 h2; omega
    have hd2 : Disjoint (Q0 ∪ Qpos) Qneg := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_union, Q0, Qpos, Qneg, Finset.mem_filter] at h1 h2
      omega
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
    refine Finset.card_le_card ?_
    intro q hq
    simp only [Finset.mem_union, Q0, Qpos, Qneg, Finset.mem_filter] at hq
    rcases hq with (⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩ <;> exact hq
  omega

lemma c2_nat_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have h := @sq_sum_le_card_mul_sum_sq ι ℤ _ _ _ _ s (fun i => (f i : ℤ))
  exact_mod_cast h

lemma c2_card_sq_eq_card_add_two_lt (T : Finset ℕ) :
    T.card ^ 2 = T.card + 2 * ((T ×ˢ T).filter (fun p => p.1 < p.2)).card := by
  have h1 : (T ×ˢ T).card = T.card ^ 2 := by rw [Finset.card_product, sq]
  let P_eq := (T ×ˢ T).filter (fun p => p.1 = p.2)
  let P_lt := (T ×ˢ T).filter (fun p => p.1 < p.2)
  let P_gt := (T ×ˢ T).filter (fun p => p.2 < p.1)
  have hpart : T ×ˢ T = P_eq ∪ P_lt ∪ P_gt := by
    ext ⟨a, b⟩
    simp only [P_eq, P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · left; right; exact ⟨h, hlt⟩
      · left; left; exact ⟨h, heq⟩
      · right; exact ⟨h, hgt⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint P_eq P_lt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P_eq, P_lt, Finset.mem_filter] at hp1 hp2
    omega
  have hd2 : Disjoint (P_eq ∪ P_lt) P_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P_eq, P_lt, P_gt, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have heq_card : P_eq.card = T.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; simp only [P_eq, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
    · intro p1 hp1 p2 hp2 h
      simp only [P_eq, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      exact Prod.ext h (by omega)
    · intro x hx
      refine ⟨(x, x), ?_, rfl⟩
      simp only [P_eq, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hx⟩, trivial⟩
  have hgt_card : P_gt.card = P_lt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h
      rcases Prod.mk.inj h with ⟨h2, h1⟩
      exact Prod.ext h1 h2
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have htot : (T ×ˢ T).card = P_eq.card + P_lt.card + P_gt.card := by
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rw [← h1, htot, heq_card, hgt_card]
  dsimp only [P_lt]
  omega

lemma c2_card_pairs_diff_lt (S : Finset ℕ) (M : ℕ) :
    ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < M)).card =
      ∑ d ∈ Finset.Ico 1 M, (S.filter (fun x => x + d ∈ S)).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < M))
    (t := Finset.Ico 1 M) (f := fun p : ℕ × ℕ => p.2 - p.1)
  rw [hfib]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Ico] at hd
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨hp.1.1.1, ?_⟩
      have : p.1 + d = p.2 := by omega
      rw [this]; exact hp.1.1.2
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      exact Prod.ext h (by omega)
    · intro x hx
      simp only [Finset.mem_filter] at hx
      refine ⟨(x, x + d), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hx.1, hx.2⟩, by omega, by omega⟩, by omega⟩
  · intro p hp
    rw [Finset.mem_coe] at hp
    rw [Finset.mem_coe, Finset.mem_Ico]
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    dsimp only
    omega

lemma c2_b2_two_window_l2_bound (S : Finset ℕ) (a M K : ℕ) (hM : 0 < M)
    (hS : ∀ x ∈ S, a ≤ x ∧ x < a + K * M) :
    S.card ^ 2 ≤ K * (S.card + 2 * ∑ d ∈ Finset.Ico 1 M, (S.filter (fun x => x + d ∈ S)).card) := by
  let B : ℕ → Finset ℕ := fun i => S.filter (fun x => (x - a) / M = i)
  have hcard : S.card = ∑ i ∈ Finset.range K, (B i).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun x => (x - a) / M) ?_
    intro x hx
    rw [Finset.mem_coe] at hx
    rw [Finset.mem_coe, Finset.mem_range]
    have hx' := hS x hx
    rw [Nat.mul_comm] at hx'
    exact Nat.div_lt_of_lt_mul (by omega)
  have hcs : S.card ^ 2 ≤ K * ∑ i ∈ Finset.range K, (B i).card ^ 2 := by
    rw [hcard]
    have h := c2_nat_sq_sum_le_card_mul_sum_sq (Finset.range K) (fun i => (B i).card)
    rwa [Finset.card_range] at h
  let P : ℕ → Finset (ℕ × ℕ) := fun i => (B i ×ˢ B i).filter (fun p => p.1 < p.2)
  have hsum_sq : ∑ i ∈ Finset.range K, (B i).card ^ 2 =
      S.card + 2 * ∑ i ∈ Finset.range K, (P i).card := by
    have h1 : ∑ i ∈ Finset.range K, (B i).card ^ 2 =
        ∑ i ∈ Finset.range K, ((B i).card + 2 * (P i).card) :=
      Finset.sum_congr rfl fun i _ => c2_card_sq_eq_card_add_two_lt (B i)
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← hcard]
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) P := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [P, B, Finset.mem_filter, Finset.mem_product] at hpi hpj
    exact hij (hpi.1.1.2.symm.trans hpj.1.1.2)
  have hsub : (Finset.range K).biUnion P ⊆
      (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < M) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨i, _, hpi⟩
    simp only [P, B, Finset.mem_filter, Finset.mem_product] at hpi ⊢
    refine ⟨⟨hpi.1.1.1, hpi.1.2.1⟩, hpi.2, ?_⟩
    have h1 := hS p.1 hpi.1.1.1
    have h2 := hS p.2 hpi.1.2.1
    have hd1 := Nat.div_add_mod (p.1 - a) M
    have hd2 := Nat.div_add_mod (p.2 - a) M
    have hm1 := Nat.mod_lt (p.1 - a) hM
    have hm2 := Nat.mod_lt (p.2 - a) hM
    rw [hpi.1.1.2] at hd1
    rw [hpi.1.2.2] at hd2
    omega
  have hP_le : ∑ i ∈ Finset.range K, (P i).card ≤
      ∑ d ∈ Finset.Ico 1 M, (S.filter (fun x => x + d ∈ S)).card := by
    rw [← Finset.card_biUnion hdisj, ← c2_card_pairs_diff_lt S M]
    exact Finset.card_le_card hsub
  calc
    S.card ^ 2 ≤ K * ∑ i ∈ Finset.range K, (B i).card ^ 2 := hcs
    _ = K * (S.card + 2 * ∑ i ∈ Finset.range K, (P i).card) := by rw [hsum_sq]
    _ ≤ K * (S.card + 2 * ∑ d ∈ Finset.Ico 1 M, (S.filter (fun x => x + d ∈ S)).card) := by
      exact Nat.mul_le_mul_left K (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hP_le) _)

lemma c2_b2_two_diff_collision_bound (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (X Y : Finset ℕ) (hX : (X : Set ℕ) ⊆ A) (hY : (Y : Set ℕ) ⊆ A)
    (hdisj : Disjoint X Y) (M : ℕ) :
    2 * ∑ d ∈ Finset.Ico 1 M,
      (X.filter (fun a => a + d ∈ X)).card * (Y.filter (fun b => b + d ∈ Y)).card ≤
    X.card * Y.card := by
  let Q := ((X ×ˢ Y) ×ˢ (X ×ˢ Y)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let F : ℕ → Finset (ℕ × ℕ) := fun s => (X ×ˢ Y).filter (fun p => p.1 + p.2 = s)
  let S_sum := (X ×ˢ Y).image (fun p => p.1 + p.2)
  have hF_le : ∀ s : ℕ, (F s).card ≤ 2 := by
    intro s
    let g : ℕ × ℕ → ℕ × ℕ := fun p => (min p.1 p.2, max p.1 p.2)
    have hinj : Set.InjOn g (F s : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 hgp
      rw [Finset.mem_coe] at hp1 hp2
      simp only [F, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      have hmin : min p1.1 p1.2 = min p2.1 p2.2 := congrArg Prod.fst hgp
      have hmax : max p1.1 p1.2 = max p2.1 p2.2 := congrArg Prod.snd hgp
      have hne1 : p1.1 ≠ p2.2 := fun heq =>
        Finset.disjoint_left.mp hdisj hp1.1.1 (heq ▸ hp2.1.2)
      have hne2 : p2.1 ≠ p1.2 := fun heq =>
        Finset.disjoint_left.mp hdisj hp2.1.1 (heq ▸ hp1.1.2)
      exact Prod.ext (by omega) (by omega)
    have hsub : ((F s).image g : Set (ℕ × ℕ)) ⊆
        {x : ℕ × ℕ | x.1 + x.2 = s ∧ x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A} := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨p, hp, rfl⟩
      simp only [F, Finset.mem_filter, Finset.mem_product] at hp
      have hp1A : p.1 ∈ A := hX (Finset.mem_coe.mpr hp.1.1)
      have hp2A : p.2 ∈ A := hY (Finset.mem_coe.mpr hp.1.2)
      refine ⟨by dsimp only [g]; omega, by dsimp only [g]; omega, ?_, ?_⟩
      · dsimp only [g]
        rcases le_total p.1 p.2 with hle | hle
        · rwa [min_eq_left hle]
        · rwa [min_eq_right hle]
      · dsimp only [g]
        rcases le_total p.1 p.2 with hle | hle
        · rwa [max_eq_right hle]
        · rwa [max_eq_left hle]
    have henc : (((F s).image g).card : ENat) ≤ 2 := by
      calc
        (((F s).image g).card : ENat) = ((F s).image g : Set (ℕ × ℕ)).encard :=
          (Set.encard_coe_eq_coe_finsetCard _).symm
        _ ≤ {x : ℕ × ℕ | x.1 + x.2 = s ∧ x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A}.encard :=
          Set.encard_le_encard hsub
        _ ≤ 2 := hB s
    rw [Finset.card_image_of_injOn hinj] at henc
    exact_mod_cast henc
  have hQ_eq : Q.card = ∑ s ∈ S_sum, (F s).card ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Q) (t := S_sum) (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2)
    rw [hfib]
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hEq : Q.filter (fun q => q.1.1 + q.1.2 = s) = F s ×ˢ F s := by
        ext ⟨p1, p2⟩
        simp only [Q, F, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro ⟨⟨⟨hp1, hp2⟩, heq⟩, hs⟩
          exact ⟨⟨hp1, hs⟩, ⟨hp2, by omega⟩⟩
        · intro ⟨⟨hp1, hs1⟩, ⟨hp2, hs2⟩⟩
          exact ⟨⟨⟨hp1, hp2⟩, by omega⟩, hs1⟩
      rw [hEq, Finset.card_product, sq]
    · intro q hq
      rw [Finset.mem_coe] at hq
      rw [Finset.mem_coe, Finset.mem_image]
      simp only [Q, Finset.mem_filter] at hq
      exact ⟨q.1, (Finset.mem_product.mp hq.1).1, rfl⟩
  have hXY_eq : X.card * Y.card = ∑ s ∈ S_sum, (F s).card := by
    rw [← Finset.card_product]
    refine Finset.card_eq_sum_card_fiberwise (s := X ×ˢ Y) (t := S_sum)
      (f := fun p : ℕ × ℕ => p.1 + p.2) ?_
    intro p hp
    rw [Finset.mem_coe] at hp
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨p, hp, rfl⟩
  have hQ_upper : Q.card ≤ 2 * (X.card * Y.card) := by
    rw [hQ_eq, hXY_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hle := hF_le s
    nlinarith
  let Q0 := Q.filter (fun q => q.1.1 = q.2.1)
  let Qpos := Q.filter (fun q => q.1.1 < q.2.1 ∧ q.2.1 - q.1.1 < M)
  let Qneg := Q.filter (fun q => q.2.1 < q.1.1 ∧ q.1.1 - q.2.1 < M)
  have hQ0_card : Q0.card = X.card * Y.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq
      simp only [Q0, Q, Finset.mem_filter] at hq
      exact (Finset.mem_product.mp hq.1.1).1
    · intro q1 hq1 q2 hq2 heq
      simp only [Q0, Q, Finset.mem_filter] at hq1 hq2
      have h11 : q1.1.1 = q2.1.1 := congrArg Prod.fst heq
      have h12 : q1.1.2 = q2.1.2 := congrArg Prod.snd heq
      exact Prod.ext heq (Prod.ext (by omega) (by omega))
    · intro p hp
      refine ⟨(p, p), ?_, rfl⟩
      simp only [Q0, Q, Finset.mem_filter]
      exact ⟨⟨Finset.mem_product.mpr ⟨hp, hp⟩, trivial⟩, trivial⟩
  have hQneg_card : Qneg.card = Qpos.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [Qneg, Qpos, Q, Finset.mem_filter] at hq ⊢
      have hmem := Finset.mem_product.mp hq.1.1
      exact ⟨⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, hq.1.2.symm⟩, hq.2⟩
    · intro q1 _ q2 _ h
      rcases Prod.mk.inj h with ⟨h2, h1⟩
      exact Prod.ext h1 h2
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Qneg, Qpos, Q, Finset.mem_filter] at hq ⊢
      have hmem := Finset.mem_product.mp hq.1.1
      exact ⟨⟨Finset.mem_product.mpr ⟨hmem.2, hmem.1⟩, hq.1.2.symm⟩, hq.2⟩
  have hQpos_card : Qpos.card =
      ∑ d ∈ Finset.Ico 1 M,
        (X.filter (fun a => a + d ∈ X)).card * (Y.filter (fun b => b + d ∈ Y)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Qpos) (t := Finset.Ico 1 M) (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 - q.1.1)
    rw [hfib]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Ico] at hd
      rw [← Finset.card_product]
      refine Finset.card_bij (fun q _ => (q.1.1, q.2.2)) ?_ ?_ ?_
      · intro q hq
        simp only [Qpos, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        refine ⟨⟨hq.1.1.1.1.1, ?_⟩, ⟨hq.1.1.1.2.2, ?_⟩⟩
        · have hx : q.1.1 + d = q.2.1 := by omega
          rw [hx]; exact hq.1.1.1.2.1
        · have hy : q.2.2 + d = q.1.2 := by omega
          rw [hy]; exact hq.1.1.1.1.2
      · intro q1 hq1 q2 hq2 heq
        simp only [Qpos, Q, Finset.mem_filter, Finset.mem_product] at hq1 hq2
        rcases Prod.mk.inj heq with ⟨ha, hb⟩
        exact Prod.ext (Prod.ext ha (by omega)) (Prod.ext (by omega) hb)
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter] at hp
        refine ⟨((p.1, p.2 + d), (p.1 + d, p.2)), ?_, rfl⟩
        simp only [Qpos, Q, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨⟨⟨hp.1.1, hp.2.2⟩, ⟨hp.1.2, hp.2.1⟩⟩, by omega⟩, by omega, by omega⟩, by omega⟩
    · intro q hq
      rw [Finset.mem_coe] at hq
      rw [Finset.mem_coe, Finset.mem_Ico]
      simp only [Qpos, Q, Finset.mem_filter, Finset.mem_product] at hq
      dsimp only
      omega
  have hd01 : Disjoint Q0 Qpos := by
    rw [Finset.disjoint_left]
    intro q h0 h1
    simp only [Q0, Qpos, Finset.mem_filter] at h0 h1
    omega
  have hd012 : Disjoint (Q0 ∪ Qpos) Qneg := by
    rw [Finset.disjoint_left]
    intro q h01 h2
    simp only [Q0, Qpos, Qneg, Finset.mem_union, Finset.mem_filter] at h01 h2
    rcases h01 with ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
  have hsubQ : Q0 ∪ Qpos ∪ Qneg ⊆ Q := by
    intro q hq
    simp only [Q0, Qpos, Qneg, Finset.mem_union, Finset.mem_filter] at hq
    rcases hq with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
  have hQ_lower : Q0.card + Qpos.card + Qneg.card ≤ Q.card := by
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
    exact Finset.card_le_card hsubQ
  rw [hQ0_card, hQneg_card, hQpos_card] at hQ_lower
  omega

lemma c2_b2_two_prefix_le_sqrt (A : Set ℕ) (hB : Erdos158.B2 2 A) (N : ℕ) :
    ((A ∩ Set.Iio N).ncard - 1) ^ 2 ≤ 6 * N := by
  have hfin : (A ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  set S : Finset ℕ := hfin.toFinset
  have hcard_eq : (A ∩ Set.Iio N).ncard = S.card := Set.ncard_eq_toFinset_card _ hfin
  rw [hcard_eq]
  by_cases hk : S.card ≤ 1
  · have h0 : S.card - 1 = 0 := by omega
    rw [h0]; omega
  · have hk2 : 2 ≤ S.card := by omega
    have hS_sub : S ⊆ Finset.range N := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      exact Finset.mem_range.mpr hx.2
    have hN_ge : 2 ≤ N := by
      have hle := Finset.card_le_card hS_sub
      rw [Finset.card_range] at hle
      omega
    have henergy := c1_additive_energy_le 2 A hB N
    change 2 * ∑ d ∈ Finset.Ico 1 N, (S.filter (fun a => a + d ∈ S)).card ^ 2 + S.card ^ 2 ≤
      2 * 2 * S.card ^ 2 at henergy
    have hsum_sq : 2 * ∑ d ∈ Finset.Ico 1 N, (S.filter (fun a => a + d ∈ S)).card ^ 2 ≤
        3 * S.card ^ 2 := by
      omega
    have hpairs_eq : ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < N)).card =
        ((S ×ˢ S).filter (fun p => p.1 < p.2)).card := by
      congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · intro ⟨hab, hlt, _⟩; exact ⟨hab, hlt⟩
      · intro ⟨hab, hlt⟩
        have hb : b < N := Finset.mem_range.mp (hS_sub hab.2)
        exact ⟨hab, hlt, by omega⟩
    have hsum_lin : 2 * ∑ d ∈ Finset.Ico 1 N, (S.filter (fun a => a + d ∈ S)).card =
        S.card * (S.card - 1) := by
      rw [← c2_card_pairs_diff_lt S N, hpairs_eq]
      have hsq := c2_card_sq_eq_card_add_two_lt S
      have hmul : S.card ^ 2 = S.card + S.card * (S.card - 1) := by
        cases hsc : S.card with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    have hcs := c2_nat_sq_sum_le_card_mul_sum_sq (Finset.Ico 1 N)
      (fun d => (S.filter (fun a => a + d ∈ S)).card)
    rw [Nat.card_Ico] at hcs
    have h4 : S.card ^ 2 * (S.card - 1) ^ 2 ≤ S.card ^ 2 * (6 * N) := by
      have hlhs : S.card ^ 2 * (S.card - 1) ^ 2 =
          4 * (∑ d ∈ Finset.Ico 1 N, (S.filter (fun a => a + d ∈ S)).card) ^ 2 := by
        calc
          S.card ^ 2 * (S.card - 1) ^ 2 = (S.card * (S.card - 1)) ^ 2 := by ring
          _ = (2 * ∑ d ∈ Finset.Ico 1 N, (S.filter (fun a => a + d ∈ S)).card) ^ 2 := by
                rw [hsum_lin]
          _ = 4 * (∑ d ∈ Finset.Ico 1 N, (S.filter (fun a => a + d ∈ S)).card) ^ 2 := by ring
      rw [hlhs]
      calc
        4 * (∑ d ∈ Finset.Ico 1 N, (S.filter (fun a => a + d ∈ S)).card) ^ 2
            ≤ 4 * ((N - 1) * ∑ d ∈ Finset.Ico 1 N, (S.filter (fun a => a + d ∈ S)).card ^ 2) :=
              Nat.mul_le_mul_left 4 hcs
        _ = 2 * (N - 1) * (2 * ∑ d ∈ Finset.Ico 1 N, (S.filter (fun a => a + d ∈ S)).card ^ 2) := by
              ring
        _ ≤ 2 * (N - 1) * (3 * S.card ^ 2) := Nat.mul_le_mul_left _ hsum_sq
        _ = S.card ^ 2 * (6 * (N - 1)) := by ring
        _ ≤ S.card ^ 2 * (6 * N) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_left h4 (by nlinarith)

noncomputable def c2_harm (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)

lemma c2_harm_mono {m n : ℕ} (h : m ≤ n) : c2_harm m ≤ c2_harm n := by
  unfold c2_harm
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) ?_
  intro k _ _
  positivity

lemma c2_b2_one_recip_diff_sum_le (S : Set ℕ) (hS : Erdos158.B2 1 S)
    (T : Finset ℕ) (hT : (T : Set ℕ) ⊆ S) (N : ℕ) (hTN : ∀ x ∈ T, x ≤ N) :
    ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ≤ c2_harm N := by
  let P := (T ×ˢ T).filter (fun p => p.1 < p.2)
  let diff : ℕ × ℕ → ℕ := fun p => p.2 - p.1
  have hinj : ∀ p1 ∈ P, ∀ p2 ∈ P, diff p1 = diff p2 → p1 = p2 := by
    intro p1 hp1 p2 hp2 hdiff
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    dsimp only [diff] at hdiff
    have hsum : p1.1 + p2.2 = p1.2 + p2.1 := by omega
    let s := p1.1 + p2.2
    let u1 : ℕ × ℕ := (min p1.1 p2.2, max p1.1 p2.2)
    let u2 : ℕ × ℕ := (min p1.2 p2.1, max p1.2 p2.1)
    let R : Set (ℕ × ℕ) := {x | x.1 + x.2 = s ∧ x.1 ≤ x.2 ∧ x.1 ∈ S ∧ x.2 ∈ S}
    have hu1 : u1 ∈ R := by
      have ha : p1.1 ∈ S := hT (Finset.mem_coe.mpr hp1.1.1)
      have hd : p2.2 ∈ S := hT (Finset.mem_coe.mpr hp2.1.2)
      refine ⟨by dsimp only [u1, s]; omega, by dsimp only [u1]; omega, ?_, ?_⟩
      · dsimp only [u1]; rcases le_total p1.1 p2.2 with h | h
        · rwa [min_eq_left h]
        · rwa [min_eq_right h]
      · dsimp only [u1]; rcases le_total p1.1 p2.2 with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
    have hu2 : u2 ∈ R := by
      have hb : p1.2 ∈ S := hT (Finset.mem_coe.mpr hp1.1.2)
      have hc : p2.1 ∈ S := hT (Finset.mem_coe.mpr hp2.1.1)
      refine ⟨by dsimp only [u2, s]; omega, by dsimp only [u2]; omega, ?_, ?_⟩
      · dsimp only [u2]; rcases le_total p1.2 p2.1 with h | h
        · rwa [min_eq_left h]
        · rwa [min_eq_right h]
      · dsimp only [u2]; rcases le_total p1.2 p2.1 with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
    have hsub : R.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (hS s)
    have heq : u1 = u2 := hsub hu1 hu2
    have hmin : min p1.1 p2.2 = min p1.2 p2.1 := congrArg Prod.fst heq
    have hmax : max p1.1 p2.2 = max p1.2 p2.1 := congrArg Prod.snd heq
    exact Prod.ext (by omega) (by omega)
  have hsub : P.image diff ⊆ Finset.Icc 1 N := by
    intro d hd
    rw [Finset.mem_image] at hd
    rcases hd with ⟨p, hp, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_Icc]
    have hb := hTN p.2 hp.1.2
    dsimp only [diff]
    omega
  have heq_sum : ∑ p ∈ P, (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) =
      ∑ d ∈ P.image diff, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.sum_image (fun p1 hp1 p2 hp2 h => hinj p1 hp1 p2 hp2 h)]
  rw [heq_sum]
  unfold c2_harm
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

lemma c3_toy_b2_two_triple_gap_disjoint
    (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (X Y : Finset ℕ) (hX : (X : Set ℕ) ⊆ A) (hY : (Y : Set ℕ) ⊆ A) (hdisj : Disjoint X Y)
    (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (a : ℕ) (ha0 : a ∈ X) (ha1 : a + u ∈ X) (ha2 : a + u + v ∈ X)
    (b : ℕ) (hb0 : b ∈ Y) (hb1 : b + v ∈ Y) (hb2 : b + v + u ∈ Y) : False := by
  let s : ℕ := a + b + u + v
  let p1 : ℕ × ℕ := (min a (b + v + u), max a (b + v + u))
  let p2 : ℕ × ℕ := (min (a + u) (b + v), max (a + u) (b + v))
  let p3 : ℕ × ℕ := (min (a + u + v) b, max (a + u + v) b)
  let S : Set (ℕ × ℕ) := {x | x.1 + x.2 = s ∧ x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A}
  have hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  have h12 : p1 ≠ p2 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [p1, p2] at h1 h2
    have hne1 : a ≠ b + v := hXY a ha0 (b + v) hb1
    omega
  have h13 : p1 ≠ p3 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [p1, p3] at h1 h2
    have hne1 : a ≠ b := hXY a ha0 b hb0
    omega
  have h23 : p2 ≠ p3 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [p2, p3] at h1 h2
    have hne1 : a + u ≠ b := hXY (a + u) ha1 b hb0
    omega
  have hsub : (({p1, p2, p3} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆ S := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨by simp only [p1, s]; omega, min_le_max, ?_, ?_⟩
      · simp only [p1]; rcases min_choice a (b + v + u) with h | h <;> rw [h]
        · exact hX ha0
        · exact hY hb2
      · simp only [p1]; rcases max_choice a (b + v + u) with h | h <;> rw [h]
        · exact hX ha0
        · exact hY hb2
    · refine ⟨by simp only [p2, s]; omega, min_le_max, ?_, ?_⟩
      · simp only [p2]; rcases min_choice (a + u) (b + v) with h | h <;> rw [h]
        · exact hX ha1
        · exact hY hb1
      · simp only [p2]; rcases max_choice (a + u) (b + v) with h | h <;> rw [h]
        · exact hX ha1
        · exact hY hb1
    · refine ⟨by simp only [p3, s]; omega, min_le_max, ?_, ?_⟩
      · simp only [p3]; rcases min_choice (a + u + v) b with h | h <;> rw [h]
        · exact hX ha2
        · exact hY hb0
      · simp only [p3]; rcases max_choice (a + u + v) b with h | h <;> rw [h]
        · exact hX ha2
        · exact hY hb0
  have hcard : ({p1, p2, p3} : Finset (ℕ × ℕ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact h23
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  have hle : (({p1, p2, p3} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).encard ≤ S.encard :=
    Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hcard] at hle
  have hB2 : S.encard ≤ (2 : ℕ) := hB s
  have h32 : (3 : ℕ) ≤ 2 := Nat.cast_le.mp (le_trans hle hB2)
  omega

lemma c3_toy_b2_two_3ap_disjoint
    (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (X Y : Finset ℕ) (hX : (X : Set ℕ) ⊆ A) (hY : (Y : Set ℕ) ⊆ A) (hdisj : Disjoint X Y)
    (u : ℕ) (hu : 0 < u)
    (a : ℕ) (ha0 : a ∈ X) (ha1 : a + u ∈ X) (ha2 : a + 2 * u ∈ X)
    (b : ℕ) (hb0 : b ∈ Y) (hb1 : b + u ∈ Y) (hb2 : b + 2 * u ∈ Y) : False := by
  have ha2' : a + u + u ∈ X := by rwa [show a + u + u = a + 2 * u by omega]
  have hb2' : b + u + u ∈ Y := by rwa [show b + u + u = b + 2 * u by omega]
  exact c3_toy_b2_two_triple_gap_disjoint A hB X Y hX hY hdisj u u hu hu a ha0 ha1 ha2' b hb0 hb1 hb2'

lemma c3_b2_two_lower_density_setup
    (A : Set ℕ) (hB : Erdos158.B2 2 A) (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ)
    (hlb : ∀ N ≥ N₀, ε * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((A ∩ Set.Iio N).ncard : ℝ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ j : ℕ, N₀ ≤ m ^ (2 * j) →
      (ε / 2) * (m : ℝ) ^ (j + 1) ≤
        ((A ∩ Set.Ico (m ^ (2 * j)) (m ^ (2 * (j + 1)))).ncard : ℝ) := by
  let m : ℕ := max 2 (Nat.ceil (6 / ε))
  refine ⟨m, le_max_left _ _, ?_⟩
  intro j hj
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_ge : 6 / ε ≤ (m : ℝ) := by
    have h1 : (Nat.ceil (6 / ε) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 (Nat.ceil (6 / ε))
    exact le_trans (Nat.le_ceil _) h1
  have hm_eps : 6 ≤ ε * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_ge (le_of_lt hε)
    rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
  have hpow_le : m ^ (2 * j) ≤ m ^ (2 * (j + 1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hj1 : N₀ ≤ m ^ (2 * (j + 1)) := le_trans hj hpow_le
  have hlower := hlb (m ^ (2 * (j + 1))) hj1
  have hupper_raw := c1_term_le_three A hB (m ^ (2 * j))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hrpow_eq : ∀ k : ℕ, ((m ^ (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = (m : ℝ) ^ k := by
    intro k
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos)]
    have hmul : ((2 * k : ℕ) : ℝ) * ((1 : ℝ) / 2) = (k : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hrpow_neg : ((m ^ (2 * j) : ℕ) : ℝ) ^ ((-1 : ℝ) / 2) = ((m : ℝ) ^ j)⁻¹ := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos)]
    have hmul : ((2 * j : ℕ) : ℝ) * ((-1 : ℝ) / 2) = -(j : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast]
  rw [hrpow_eq (j + 1)] at hlower
  rw [hrpow_neg] at hupper_raw
  have hmj_pos : (0 : ℝ) < (m : ℝ) ^ j := pow_pos hm_pos j
  have hupper : ((A ∩ Set.Iio (m ^ (2 * j))).ncard : ℝ) ≤ 3 * (m : ℝ) ^ j := by
    have := mul_le_mul_of_nonneg_right hupper_raw (le_of_lt hmj_pos)
    rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hmj_pos), mul_one] at this
  have hsplit : A ∩ Set.Iio (m ^ (2 * (j + 1))) =
      (A ∩ Set.Iio (m ^ (2 * j))) ∪ (A ∩ Set.Ico (m ^ (2 * j)) (m ^ (2 * (j + 1)))) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨hxA, hxc⟩
      by_cases hxa : x < m ^ (2 * j)
      · exact Or.inl ⟨hxA, hxa⟩
      · exact Or.inr ⟨hxA, le_of_not_gt hxa, hxc⟩
    · rintro (⟨hxA, hxa⟩ | ⟨hxA, _, hxc⟩)
      · exact ⟨hxA, lt_of_lt_of_le hxa hpow_le⟩
      · exact ⟨hxA, hxc⟩
  have hdisj : Disjoint (A ∩ Set.Iio (m ^ (2 * j))) (A ∩ Set.Ico (m ^ (2 * j)) (m ^ (2 * (j + 1)))) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico] at hx1 hx2
    omega
  have hfin1 : (A ∩ Set.Iio (m ^ (2 * j))).Finite :=
    (Set.finite_Iio _).subset Set.inter_subset_right
  have hfin2 : (A ∩ Set.Ico (m ^ (2 * j)) (m ^ (2 * (j + 1)))).Finite :=
    (Set.finite_Ico _ _).subset Set.inter_subset_right
  have hncard : (A ∩ Set.Iio (m ^ (2 * (j + 1)))).ncard =
      (A ∩ Set.Iio (m ^ (2 * j))).ncard + (A ∩ Set.Ico (m ^ (2 * j)) (m ^ (2 * (j + 1)))).ncard := by
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2]
  have hncardR : ((A ∩ Set.Iio (m ^ (2 * (j + 1)))).ncard : ℝ) =
      ((A ∩ Set.Iio (m ^ (2 * j))).ncard : ℝ) +
      ((A ∩ Set.Ico (m ^ (2 * j)) (m ^ (2 * (j + 1)))).ncard : ℝ) := by
    exact_mod_cast hncard
  have hpow_succ : (m : ℝ) ^ (j + 1) = (m : ℝ) ^ j * (m : ℝ) := pow_succ (m : ℝ) j
  nlinarith

lemma c3_b2_one_diff_unique (S : Set ℕ) (hS : Erdos158.B2 1 S)
    {d x y : ℕ} (hd : 0 < d) (hx : x ∈ S) (hxd : x + d ∈ S) (hy : y ∈ S) (hyd : y + d ∈ S) :
    x = y := by
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hyd hx hxd (Ne.symm hne) (by omega)
  let s : ℕ := x + y + d
  let p1 : ℕ × ℕ := (x, y + d)
  let p2 : ℕ × ℕ := (min y (x + d), max y (x + d))
  let F : Set (ℕ × ℕ) := {p | p.1 + p.2 = s ∧ p.1 ≤ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S}
  have hp12 : p1 ≠ p2 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp only [p1, p2] at h1
    omega
  have hsub : (({p1, p2} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆ F := by
    intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp only [p1, s]; omega, by simp only [p1]; omega, hx, hyd⟩
    · refine ⟨by simp only [p2, s]; omega, min_le_max, ?_, ?_⟩
      · simp only [p2]; rcases min_choice y (x + d) with h | h <;> rw [h] <;> assumption
      · simp only [p2]; rcases max_choice y (x + d) with h | h <;> rw [h] <;> assumption
  have hcard : ({p1, p2} : Finset (ℕ × ℕ)).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton]; exact hp12
  have hle : (({p1, p2} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).encard ≤ F.encard :=
    Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hcard] at hle
  have h21 : (2 : ℕ) ≤ 1 := Nat.cast_le.mp (le_trans hle (hS s))
  omega

lemma c3_b2_two_sum_pairs_le (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (F : Finset ℕ) (hF : (F : Set ℕ) ⊆ A) (M : ℕ) :
    ((F ×ˢ F).filter (fun p => p.1 + p.2 < M)).card ≤ 4 * M := by
  let P := (F ×ˢ F).filter (fun p => p.1 + p.2 < M)
  have hsub : P ⊆ (Finset.range M).biUnion (fun s => (F ×ˢ F).filter (fun p => p.1 + p.2 = s)) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range] at hp ⊢
    exact ⟨p.1 + p.2, hp.2, hp.1, rfl⟩
  have hle1 : P.card ≤ ∑ s ∈ Finset.range M, ((F ×ˢ F).filter (fun p => p.1 + p.2 = s)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hfib : ∀ s ∈ Finset.range M, ((F ×ˢ F).filter (fun p => p.1 + p.2 = s)).card ≤ 4 := by
    intro s _
    let Q := (F ×ˢ F).filter (fun p => p.1 + p.2 = s)
    let Q1 := Q.filter (fun p => p.1 ≤ p.2)
    let Q2 := Q.filter (fun p => p.2 ≤ p.1)
    let T : Set (ℕ × ℕ) := {p | p.1 + p.2 = s ∧ p.1 ≤ p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A}
    have hQsub : Q ⊆ Q1 ∪ Q2 := by
      intro p hp
      simp only [Q1, Q2, Finset.mem_union, Finset.mem_filter]
      rcases le_total p.1 p.2 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    have hQ1 : Q1.card ≤ 2 := by
      have h1 : (Q1 : Set (ℕ × ℕ)) ⊆ T := by
        intro p hp
        simp only [Q1, Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨hp.1.2, hp.2, hF hp.1.1.1, hF hp.1.1.2⟩
      have h2 := Set.encard_le_encard h1
      rw [Set.encard_coe_eq_coe_finsetCard] at h2
      exact Nat.cast_le.mp (le_trans h2 (hB s))
    have hQ2 : Q2.card ≤ 2 := by
      have h1 : ((Q2.image Prod.swap : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆ T := by
        intro p hp
        simp only [Finset.mem_coe, Finset.mem_image, Q2, Q, Finset.mem_filter,
          Finset.mem_product] at hp
        rcases hp with ⟨q, ⟨⟨⟨hq1, hq2⟩, hqs⟩, hqle⟩, rfl⟩
        exact ⟨by dsimp [Prod.swap]; omega, hqle, hF hq2, hF hq1⟩
      have h2 := Set.encard_le_encard h1
      rw [Set.encard_coe_eq_coe_finsetCard,
        Finset.card_image_of_injective _ Prod.swap_injective] at h2
      exact Nat.cast_le.mp (le_trans h2 (hB s))
    exact le_trans (Finset.card_le_card hQsub) (le_trans (Finset.card_union_le Q1 Q2) (by omega))
  calc
    P.card ≤ ∑ s ∈ Finset.range M, ((F ×ˢ F).filter (fun p => p.1 + p.2 = s)).card := hle1
    _ ≤ ∑ _s ∈ Finset.range M, 4 := Finset.sum_le_sum hfib
    _ = 4 * M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

def c4_check_b2 (g : ℕ) (A : Set ℕ) : Prop := Erdos158.B2 g A

lemma c4_dyadic_indicator_sum_le (t₀ r d : ℕ) (hd : 1 ≤ d) :
    ∑ t ∈ (Finset.Icc t₀ r).filter (fun t => d < 2 ^ t), ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) ≤
      (1 : ℝ) / (d : ℝ) := by
  set S := (Finset.Icc t₀ r).filter (fun t => d < 2 ^ t)
  by_cases hS : S.Nonempty
  · set k := S.min' hS
    have hk_mem : k ∈ S := Finset.min'_mem S hS
    have hk_lt : d < 2 ^ k := (Finset.mem_filter.mp hk_mem).2
    have hkr : k ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).2
    have hsub : S ⊆ Finset.Icc k r := fun t ht =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S t ht, (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2⟩
    have hsum_le : ∑ t ∈ S, ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) ≤
        ∑ t ∈ Finset.Icc k r, ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have htele : ∀ n : ℕ, ∑ t ∈ Finset.Icc k (k + n), ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) =
        (1 : ℝ) / (2 : ℝ) ^ k - (1 : ℝ) / (2 : ℝ) ^ (k + n + 1) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, pow_succ]
        ring
      | succ n ih =>
        rw [show k + (n + 1) = (k + n) + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : k ≤ k + n + 1), ih, pow_succ]
        ring
    have htel := htele (r - k)
    rw [Nat.add_sub_of_le hkr] at htel
    have hdk : (1 : ℝ) / (2 : ℝ) ^ k ≤ (1 : ℝ) / (d : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast (le_of_lt hk_lt))
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (r + 1) := by positivity
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    positivity

lemma c4_probe_harm (n : ℕ) : c2_harm n = ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) := by
  rfl

lemma c4_dyadic_recip_lower_bound (T : Finset ℕ) (a L t₀ r : ℕ)
    (htr : t₀ ≤ r) (h2r : 2 ^ r ≤ L) (hT : ∀ x ∈ T, a ≤ x ∧ x < a + L)
    (hbig : 4 * L ≤ 2 ^ t₀ * T.card) :
    ((r - t₀ + 1 : ℕ) : ℝ) * (T.card : ℝ) ^ 2 / (16 * (L : ℝ)) ≤
      ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
  set P := (T ×ˢ T).filter (fun p => p.1 < p.2)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity : 0 < 2 ^ r) h2r
  have hstep1 :
      ∑ p ∈ P, ∑ t ∈ (Finset.Icc t₀ r).filter (fun t => p.2 - p.1 < 2 ^ t),
        ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) ≤
      ∑ p ∈ P, (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact c4_dyadic_indicator_sum_le t₀ r (p.2 - p.1) (by omega)
  have hswap :
      ∑ p ∈ P, ∑ t ∈ (Finset.Icc t₀ r).filter (fun t => p.2 - p.1 < 2 ^ t),
        ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) =
      ∑ t ∈ Finset.Icc t₀ r,
        (((T ×ˢ T).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < 2 ^ t)).card : ℝ) *
          ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) := by
    trans (∑ p ∈ P, ∑ t ∈ Finset.Icc t₀ r,
      if p.2 - p.1 < 2 ^ t then ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) else 0)
    · apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_filter]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hset : P.filter (fun p => p.2 - p.1 < 2 ^ t) =
          (T ×ˢ T).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < 2 ^ t) := by
        ext p
        simp only [P, Finset.mem_filter, and_assoc]
      rw [hset]
  have hterm : ∀ t ∈ Finset.Icc t₀ r,
      (T.card : ℝ) ^ 2 / (16 * (L : ℝ)) ≤
        (((T ×ˢ T).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < 2 ^ t)).card : ℝ) *
          ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) := by
    intro t ht
    have ht0 : t₀ ≤ t := (Finset.mem_Icc.mp ht).1
    have htr' : t ≤ r := (Finset.mem_Icc.mp ht).2
    set M := 2 ^ t
    have hMpos : 0 < M := by positivity
    have hML : M ≤ L := le_trans (Nat.pow_le_pow_right (by omega) htr') h2r
    set K := L / M + 1
    have hKM_ge : L < K * M := by
      have hdiv := Nat.div_add_mod L M
      have hmod := Nat.mod_lt L hMpos
      have hmul : K * M = M * (L / M) + M := by simp only [K]; ring
      omega
    have hKM_le : K * M ≤ 2 * L := by
      have hdiv := Nat.div_mul_le_self L M
      have hmul : K * M = (L / M) * M + M := by simp only [K]; ring
      omega
    have hT' : ∀ x ∈ T, a ≤ x ∧ x < a + K * M := fun x hx =>
      ⟨(hT x hx).1, lt_trans (hT x hx).2 (Nat.add_lt_add_left hKM_ge a)⟩
    have hl2 := c2_b2_two_window_l2_bound T a M K hMpos hT'
    rw [← c2_card_pairs_diff_lt T M] at hl2
    set ct := ((T ×ˢ T).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < M)).card
    have hM_mul : M * T.card ^ 2 ≤ (K * M) * (T.card + 2 * ct) := by
      calc M * T.card ^ 2 ≤ M * (K * (T.card + 2 * ct)) := Nat.mul_le_mul_left M hl2
        _ = (K * M) * (T.card + 2 * ct) := by ring
    have h2L_mul : M * T.card ^ 2 ≤ 2 * L * (T.card + 2 * ct) :=
      le_trans hM_mul (Nat.mul_le_mul_right _ hKM_le)
    have hbig_t : 4 * L ≤ M * T.card :=
      le_trans hbig (Nat.mul_le_mul_right T.card (Nat.pow_le_pow_right (by omega) ht0))
    have h4LT : 4 * L * T.card ≤ M * T.card ^ 2 := by
      calc 4 * L * T.card ≤ (M * T.card) * T.card := Nat.mul_le_mul_right T.card hbig_t
        _ = M * T.card ^ 2 := by ring
    have hnat : M * T.card ^ 2 ≤ 8 * L * ct := by
      have h1 : 2 * (M * T.card ^ 2) ≤ 4 * L * T.card + 8 * L * ct := by
        calc 2 * (M * T.card ^ 2) ≤ 2 * (2 * L * (T.card + 2 * ct)) := Nat.mul_le_mul_left 2 h2L_mul
          _ = 4 * L * T.card + 8 * L * ct := by ring
      omega
    have hreal : ((2 : ℝ) ^ t) * (T.card : ℝ) ^ 2 ≤ 8 * (L : ℝ) * (ct : ℝ) := by
      exact_mod_cast hnat
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (L : ℝ))]
    have hpow : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by ring
    rw [hpow]
    have hcalc : (ct : ℝ) * (1 / (2 * (2 : ℝ) ^ t)) * (16 * (L : ℝ)) =
        8 * (L : ℝ) * (ct : ℝ) / (2 : ℝ) ^ t := by ring
    rw [hcalc, le_div_iff₀ h2t_pos]
    linarith
  have hsum_lb : ((r - t₀ + 1 : ℕ) : ℝ) * (T.card : ℝ) ^ 2 / (16 * (L : ℝ)) ≤
      ∑ t ∈ Finset.Icc t₀ r,
        (((T ×ˢ T).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < 2 ^ t)).card : ℝ) *
          ((1 : ℝ) / (2 : ℝ) ^ (t + 1)) := by
    calc ((r - t₀ + 1 : ℕ) : ℝ) * (T.card : ℝ) ^ 2 / (16 * (L : ℝ))
        = ∑ _t ∈ Finset.Icc t₀ r, (T.card : ℝ) ^ 2 / (16 * (L : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : r + 1 - t₀ = r - t₀ + 1 := by omega
          rw [hcard]
          ring
      _ ≤ _ := Finset.sum_le_sum hterm
  linarith

lemma c4_b2_mono {g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) {A : Set ℕ} (hA : Erdos158.B2 g₁ A) :
    Erdos158.B2 g₂ A := by
  intro n
  exact le_trans (hA n) (by exact_mod_cast hg)

lemma c4_b2_subset {g : ℕ} {A B : Set ℕ} (hBA : B ⊆ A) (hA : Erdos158.B2 g A) :
    Erdos158.B2 g B := by
  intro n
  refine le_trans (Set.encard_le_encard ?_) (hA n)
  intro x hx
  exact ⟨hx.1, hx.2.1, hBA hx.2.2.1, hBA hx.2.2.2⟩

lemma c4_b2_two_prefix_le_four_sqrt (A : Set ℕ) (hB : Erdos158.B2 2 A) (N : ℕ) (hN : 1 ≤ N) :
    ((A ∩ Set.Iio N).ncard : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
  have hsq : (((A ∩ Set.Iio N).ncard - 1 : ℕ) : ℝ) ^ 2 ≤ 6 * (N : ℝ) := by
    exact_mod_cast c2_b2_two_prefix_le_sqrt A hB N
  have hsqrt : (N : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow (N : ℝ)).symm
  rw [hsqrt]
  have hN1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hle3 : (((A ∩ Set.Iio N).ncard - 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (N : ℝ) := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ)), Real.sqrt_nonneg (N : ℝ)]
  by_cases h0 : (A ∩ Set.Iio N).ncard = 0
  · rw [h0, Nat.cast_zero]
    positivity
  · have hsub : (((A ∩ Set.Iio N).ncard - 1 : ℕ) : ℝ) = ((A ∩ Set.Iio N).ncard : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ (A ∩ Set.Iio N).ncard), Nat.cast_one]
    linarith

lemma c4_harm_two_pow_le (k : ℕ) : c2_harm (2 ^ k) ≤ (k : ℝ) + 1 := by
  induction k with
  | zero =>
    rw [c4_probe_harm]
    simp only [pow_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
      Nat.cast_zero, zero_add, le_refl]
  | succ k ih =>
    have hsplit : c2_harm (2 ^ (k + 1)) =
        c2_harm (2 ^ k) + ∑ d ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℝ) / (d : ℝ) := by
      rw [c4_probe_harm, c4_probe_harm]
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_Icc.mp hx1).2
        have h2 := (Finset.mem_Ioc.mp hx2).1
        omega
      have hunion : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
          Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        omega
      rw [hunion, Finset.sum_union hdisj]
    have hblock : ∑ d ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℝ) / (d : ℝ) ≤ 1 := by
      have hle : ∑ d ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℝ) / (d : ℝ) ≤
          ∑ _d ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd_gt : 2 ^ k < d := (Finset.mem_Ioc.mp hd).1
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (le_of_lt hd_gt))
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hle
      have hcard : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
        rw [pow_succ]
        omega
      rw [hcard] at hle
      have hpos : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      have heq : ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) = 1 := by field_simp
      linarith
    rw [hsplit]
    push_cast
    linarith

lemma c5_liminf_le_of_frequently_le (A : Set ℕ) (hB : Erdos158.B2 2 A) (c : ℝ)
    (hfreq : ∀ N₀ : ℕ, ∃ N ≥ N₀, ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2) ≤ c) :
    Filter.liminf (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) Filter.atTop ≤ c := by
  apply Filter.liminf_le_of_frequently_le
  · rw [Filter.frequently_atTop]
    exact hfreq
  · exact ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun N => c1_term_nonneg A N))⟩

lemma c5_liminf_eq_zero_of_frequently_lt (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2) < ε) :
    Filter.liminf (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) Filter.atTop = 0 := by
  have hge : 0 ≤ Filter.liminf (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) Filter.atTop := by
    apply Filter.le_liminf_of_le
    · exact Filter.isCoboundedUnder_ge_of_le Filter.atTop (fun N => c1_term_le_three A hB N)
    · exact Filter.Eventually.of_forall (fun N => c1_term_nonneg A N)
  have hle : Filter.liminf (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) Filter.atTop ≤ 0 := by
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    rw [zero_add]
    apply c5_liminf_le_of_frequently_le A hB ε
    intro N₀
    obtain ⟨N, hN, hlt⟩ := hfreq ε hε N₀
    exact ⟨N, hN, le_of_lt hlt⟩
  exact le_antisymm hle hge

lemma c6_sum_disjoint_blocks_recip_le {ι : Type*} (I : Finset ι) (T : ι → Finset ℕ) (F : Finset ℕ)
    (hsub : ∀ i ∈ I, T i ⊆ F)
    (hdisj : (I : Set ι).PairwiseDisjoint T) :
    ∑ i ∈ I, ∑ p ∈ (T i ×ˢ T i).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ≤
      ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
  let P : ι → Finset (ℕ × ℕ) := fun i => (T i ×ˢ T i).filter (fun p => p.1 < p.2)
  have hPdisj : (I : Set ι).PairwiseDisjoint P := by
    intro i hi j hj hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p.1 ∈ T i := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
    have h2 : p.1 ∈ T j := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
    exact Finset.disjoint_left.mp (hdisj hi hj hij) h1 h2
  have hPsub : I.biUnion P ⊆ (F ×ˢ F).filter (fun p => p.1 < p.2) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
    have hpi' := Finset.mem_filter.mp hpi
    have hprod := Finset.mem_product.mp hpi'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub i hi hprod.1, hsub i hi hprod.2⟩, hpi'.2⟩
  rw [← Finset.sum_biUnion hPdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)

lemma c6_two_pow_even_rpow_half (k : ℕ) :
    ((2 ^ (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ k := by
  have h1 : ((2 ^ (2 * k) : ℕ) : ℝ) = ((2 : ℝ) ^ k) ^ (2 : ℕ) := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma c6_mul_rpow_half_le_of_le_neg_half {c x : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h : c ≤ x * (N : ℝ) ^ ((-1 : ℝ) / 2)) :
    c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmul : c * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (x * (N : ℝ) ^ ((-1 : ℝ) / 2)) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  have hcancel : (N : ℝ) ^ ((-1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hNpos]
    norm_num
  rw [mul_assoc, hcancel, mul_one] at hmul
  exact hmul

lemma c6_b2_one_blocks_contradiction (S : Set ℕ) (hS : Erdos158.B2 1 S)
    (m k₀ j₀ J : ℕ) (hm : 1 ≤ m) (hk₀ : k₀ ≤ j₀) (hJ1 : 1 ≤ J)
    (δ : ℝ) (hδ : 0 < δ) (hδk : 4 ≤ δ * (2 : ℝ) ^ k₀)
    (hJ_gt : (2 * (m : ℝ) * (j₀ : ℝ) + 1 + 4 * (m : ℝ)) * 32 / δ ^ 2 < (J : ℝ))
    (T : ℕ → Finset ℕ)
    (hT_sub : ∀ j, (T j : Set ℕ) ⊆ S)
    (hT_Ico : ∀ j, ∀ x ∈ T j, 2 ^ (2 * m * j) ≤ x ∧ x < 2 ^ (2 * m * (j + 1)))
    (I : Finset ℕ) (hI_sub : I ⊆ Finset.Ico (j₀ + J) (j₀ + 2 * J))
    (hI_card : J ≤ 2 * I.card)
    (hI_lb : ∀ j ∈ I, δ * (2 : ℝ) ^ (m * (j + 1)) ≤ ((T j).card : ℝ)) :
    False := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
  have hblock_lb : ∀ j ∈ I,
      (J : ℝ) * (δ ^ 2 / 16) ≤
        ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
    intro j hj
    have hjIco := Finset.mem_Ico.mp (hI_sub hj)
    have hcard : δ * (2 : ℝ) ^ (m * (j + 1)) ≤ ((T j).card : ℝ) := hI_lb j hj
    let L : ℕ := 2 ^ (2 * m * (j + 1))
    let r : ℕ := 2 * m * (j + 1)
    let t₀ : ℕ := m * (j + 1) + k₀
    have hmj : j + 1 ≤ m * (j + 1) := Nat.le_mul_of_pos_left (j + 1) (by omega)
    have h2mj : 2 * m * (j + 1) = m * (j + 1) + m * (j + 1) := by ring
    have htr : t₀ ≤ r := by dsimp only [t₀, r]; omega
    have hJle : J ≤ r - t₀ + 1 := by dsimp only [t₀, r]; omega
    have hL_eq : (L : ℝ) = (2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1)) := by
      dsimp only [L]
      push_cast
      rw [← pow_add, h2mj]
    have hbig : 4 * L ≤ 2 ^ t₀ * (T j).card := by
      have hbigR : ((4 * L : ℕ) : ℝ) ≤ ((2 ^ t₀ * (T j).card : ℕ) : ℝ) := by
        push_cast
        rw [hL_eq]
        have ht₀_eq : (2 : ℝ) ^ t₀ = (2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ k₀ := by
          dsimp only [t₀]; rw [pow_add]
        rw [ht₀_eq]
        have hstep1 : 4 * ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1))) ≤
            (δ * (2 : ℝ) ^ k₀) * ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1))) :=
          mul_le_mul_of_nonneg_right hδk (by positivity)
        have hstep2 : (δ * (2 : ℝ) ^ k₀) * ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1))) =
            ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ k₀) * (δ * (2 : ℝ) ^ (m * (j + 1))) := by ring
        have hstep3 : ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ k₀) * (δ * (2 : ℝ) ^ (m * (j + 1))) ≤
            ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ k₀) * ((T j).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
        linarith
      exact_mod_cast hbigR
    have hdyad := c4_dyadic_recip_lower_bound (T j) 0 L t₀ r htr le_rfl
      (fun x hx => ⟨Nat.zero_le x, by simpa only [zero_add] using (hT_Ico j x hx).2⟩) hbig
    have hLHS : (J : ℝ) * (δ ^ 2 / 16) ≤
        ((r - t₀ + 1 : ℕ) : ℝ) * ((T j).card : ℝ) ^ 2 / (16 * (L : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : δ ^ 2 * (L : ℝ) ≤ ((T j).card : ℝ) ^ 2 := by
        rw [hL_eq]
        have hrew : δ ^ 2 * ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1))) =
            (δ * (2 : ℝ) ^ (m * (j + 1))) ^ 2 := by ring
        rw [hrew]
        exact pow_le_pow_left₀ (by positivity) hcard 2
      have hJleR : (J : ℝ) ≤ ((r - t₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hJle
      have hmul1 : (J : ℝ) * (δ ^ 2 * (L : ℝ)) ≤ ((r - t₀ + 1 : ℕ) : ℝ) * ((T j).card : ℝ) ^ 2 :=
        mul_le_mul hJleR hsq (by positivity) (by positivity)
      calc (J : ℝ) * (δ ^ 2 / 16) * (16 * (L : ℝ))
          = (J : ℝ) * (δ ^ 2 * (L : ℝ)) := by ring
        _ ≤ ((r - t₀ + 1 : ℕ) : ℝ) * ((T j).card : ℝ) ^ 2 := hmul1
    exact le_trans hLHS hdyad
  have hsum_lb : (I.card : ℝ) * ((J : ℝ) * (δ ^ 2 / 16)) ≤
      ∑ j ∈ I, ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
    calc (I.card : ℝ) * ((J : ℝ) * (δ ^ 2 / 16))
        = ∑ _j ∈ I, ((J : ℝ) * (δ ^ 2 / 16)) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ I, ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) :=
          Finset.sum_le_sum hblock_lb
  let F : Finset ℕ := I.biUnion T
  have hF_sub : (F : Set ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨j, _, hxj⟩
    exact hT_sub j hxj
  have hF_le : ∀ x ∈ F, x ≤ 2 ^ (2 * m * (j₀ + 2 * J)) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj2 : j < j₀ + 2 * J := (Finset.mem_Ico.mp (hI_sub hj)).2
    have hlt : x < 2 ^ (2 * m * (j + 1)) := (hT_Ico j x hxj).2
    have hpow : 2 ^ (2 * m * (j + 1)) ≤ 2 ^ (2 * m * (j₀ + 2 * J)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega
  have hdisj : (I : Set ℕ).PairwiseDisjoint T := by
    intro j₁ _ j₂ _ hne
    change Disjoint (T j₁) (T j₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x < 2 ^ (2 * m * (j₁ + 1)) := (hT_Ico j₁ x hx1).2
      have h2 : 2 ^ (2 * m * j₂) ≤ x := (hT_Ico j₂ x hx2).1
      have hpow : 2 ^ (2 * m * (j₁ + 1)) ≤ 2 ^ (2 * m * j₂) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      omega
    · have h1 : x < 2 ^ (2 * m * (j₂ + 1)) := (hT_Ico j₂ x hx2).2
      have h2 : 2 ^ (2 * m * j₁) ≤ x := (hT_Ico j₁ x hx1).1
      have hpow : 2 ^ (2 * m * (j₂ + 1)) ≤ 2 ^ (2 * m * j₁) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      omega
  have hsum_ub1 := c6_sum_disjoint_blocks_recip_le I T F (fun j hj => Finset.subset_biUnion_of_mem T hj) hdisj
  have hsum_ub2 := c2_b2_one_recip_diff_sum_le S hS F hF_sub (2 ^ (2 * m * (j₀ + 2 * J))) hF_le
  have hsum_ub3 := c4_harm_two_pow_le (2 * m * (j₀ + 2 * J))
  have hcomb : (I.card : ℝ) * ((J : ℝ) * (δ ^ 2 / 16)) ≤ ((2 * m * (j₀ + 2 * J) : ℕ) : ℝ) + 1 :=
    le_trans hsum_lb (le_trans hsum_ub1 (le_trans hsum_ub2 hsum_ub3))
  have hI_cardR : (J : ℝ) ≤ 2 * (I.card : ℝ) := by exact_mod_cast hI_card
  have hquad : (J : ℝ) ^ 2 * (δ ^ 2 / 32) ≤ (2 * (m : ℝ) * (j₀ : ℝ) + 1) + 4 * (m : ℝ) * (J : ℝ) := by
    have hcast : ((2 * m * (j₀ + 2 * J) : ℕ) : ℝ) + 1 =
        (2 * (m : ℝ) * (j₀ : ℝ) + 1) + 4 * (m : ℝ) * (J : ℝ) := by push_cast; ring
    rw [hcast] at hcomb
    have hhalf : (J : ℝ) ^ 2 * (δ ^ 2 / 32) ≤ (I.card : ℝ) * ((J : ℝ) * (δ ^ 2 / 16)) := by
      have : (J : ℝ) * ((J : ℝ) * (δ ^ 2 / 32)) ≤ (2 * (I.card : ℝ)) * ((J : ℝ) * (δ ^ 2 / 32)) :=
        mul_le_mul_of_nonneg_right hI_cardR (by positivity)
      linarith
    linarith
  have hlin_le : (2 * (m : ℝ) * (j₀ : ℝ) + 1) + 4 * (m : ℝ) * (J : ℝ) ≤
      (2 * (m : ℝ) * (j₀ : ℝ) + 1 + 4 * (m : ℝ)) * (J : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 2 * (m : ℝ) * (j₀ : ℝ) + 1 := by positivity
    nlinarith
  have hlt_J : (2 * (m : ℝ) * (j₀ : ℝ) + 1 + 4 * (m : ℝ)) < (J : ℝ) * (δ ^ 2 / 32) := by
    rw [div_lt_iff₀ (by positivity)] at hJ_gt
    linarith
  have hstrict : (2 * (m : ℝ) * (j₀ : ℝ) + 1 + 4 * (m : ℝ)) * (J : ℝ) < (J : ℝ) ^ 2 * (δ ^ 2 / 32) := by
    nlinarith
  linarith

lemma c6_block_card_lower_bound (S : Set ℕ) (hS : Erdos158.B2 2 S)
    (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ)
    (hlb : ∀ N ≥ N₀, ε ≤ ((S ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) :
    ∃ m j₀ : ℕ, 1 ≤ m ∧
      ∀ j ≥ j₀, ∀ (T : Finset ℕ),
        (∀ x, x ∈ T ↔ 2 ^ (2 * m * j) ≤ x ∧ x < 2 ^ (2 * m * (j + 1)) ∧ x ∈ S) →
        (ε / 2) * (2 : ℝ) ^ (m * (j + 1)) ≤ (T.card : ℝ) := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (8 / ε)
  refine ⟨n + 1, N₀, by omega, ?_⟩
  have h2m : 8 ≤ ε * (2 : ℝ) ^ (n + 1) := by
    have hnat : n ≤ 2 ^ (n + 1) := le_trans (le_of_lt (Nat.lt_two_pow_self)) (Nat.pow_le_pow_right (by omega) (by omega))
    have hR : (n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hnat
    have hdiv : 8 / ε < (2 : ℝ) ^ (n + 1) := lt_of_lt_of_le hn hR
    rw [div_lt_iff₀ hε] at hdiv
    linarith
  intro j hj T hT
  let a := 2 ^ (2 * (n + 1) * j)
  let b := 2 ^ (2 * (n + 1) * (j + 1))
  have hab : a ≤ b := Nat.pow_le_pow_right (by omega) (by nlinarith)
  let Fa : Finset ℕ := (Finset.Iio a).filter (· ∈ S)
  let Fb : Finset ℕ := (Finset.Iio b).filter (· ∈ S)
  have hFa_eq : (Fa : Set ℕ) = S ∩ Set.Iio a := by
    ext x
    simp only [Fa, Finset.mem_coe, Finset.mem_filter, Finset.mem_Iio, Set.mem_inter_iff, Set.mem_Iio]
    exact and_comm
  have hFb_eq : (Fb : Set ℕ) = S ∩ Set.Iio b := by
    ext x
    simp only [Fb, Finset.mem_coe, Finset.mem_filter, Finset.mem_Iio, Set.mem_inter_iff, Set.mem_Iio]
    exact and_comm
  have hFa_card : Fa.card = (S ∩ Set.Iio a).ncard := by
    rw [← hFa_eq, Set.ncard_coe_finset]
  have hFb_card : Fb.card = (S ∩ Set.Iio b).ncard := by
    rw [← hFb_eq, Set.ncard_coe_finset]
  have hFb_union : Fb = Fa ∪ T := by
    ext x
    simp only [Fb, Fa, Finset.mem_union, Finset.mem_filter, Finset.mem_Iio, hT]
    constructor
    · rintro ⟨hxb, hxS⟩
      by_cases hxa : x < a
      · exact Or.inl ⟨hxa, hxS⟩
      · exact Or.inr ⟨by dsimp only [a] at hxa; omega, hxb, hxS⟩
    · rintro (⟨hxa, hxS⟩ | ⟨_, hxb, hxS⟩)
      · exact ⟨by omega, hxS⟩
      · exact ⟨hxb, hxS⟩
  have hdisj : Disjoint Fa T := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have h1' : x < a := Finset.mem_Iio.mp (Finset.mem_filter.mp h1).1
    have h2' := (hT x).mp h2
    dsimp only [a] at h1'
    omega
  have hcard_eq : Fb.card = Fa.card + T.card := by
    rw [hFb_union, Finset.card_union_of_disjoint hdisj]
  have hb_ge_N₀ : N₀ ≤ b := by
    have h1 : N₀ ≤ 2 ^ N₀ := le_of_lt Nat.lt_two_pow_self
    have h2 : N₀ ≤ 2 * (n + 1) * (j + 1) := by nlinarith
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) h2)
  have hb_ge1 : 1 ≤ b := Nat.one_le_two_pow
  have ha_ge1 : 1 ≤ a := Nat.one_le_two_pow
  have hFb_lb : ε * (b : ℝ) ^ ((1 : ℝ) / 2) ≤ (Fb.card : ℝ) := by
    rw [hFb_card]
    exact c6_mul_rpow_half_le_of_le_neg_half hb_ge1 (hlb b hb_ge_N₀)
  have hFa_ub : (Fa.card : ℝ) ≤ 4 * (a : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [hFa_card]
    exact c4_b2_two_prefix_le_four_sqrt S hS a ha_ge1
  have hb_half : (b : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((n + 1) * (j + 1)) := by
    dsimp only [b]
    rw [mul_assoc]
    exact c6_two_pow_even_rpow_half ((n + 1) * (j + 1))
  have ha_half : (a : ℝ) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((n + 1) * j) := by
    dsimp only [a]
    rw [mul_assoc]
    exact c6_two_pow_even_rpow_half ((n + 1) * j)
  rw [hb_half] at hFb_lb
  rw [ha_half] at hFa_ub
  have hFa_half : 4 * (2 : ℝ) ^ ((n + 1) * j) ≤ (ε / 2) * (2 : ℝ) ^ ((n + 1) * (j + 1)) := by
    have hpow : (2 : ℝ) ^ ((n + 1) * (j + 1)) = (2 : ℝ) ^ ((n + 1) * j) * (2 : ℝ) ^ (n + 1) := by
      rw [← pow_add, show (n + 1) * j + (n + 1) = (n + 1) * (j + 1) by ring]
    rw [hpow]
    have hmul : 8 * (2 : ℝ) ^ ((n + 1) * j) ≤ (ε * (2 : ℝ) ^ (n + 1)) * (2 : ℝ) ^ ((n + 1) * j) :=
      mul_le_mul_of_nonneg_right h2m (by positivity)
    linarith
  have hcardR : (Fb.card : ℝ) = (Fa.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hcard_eq
  linarith

lemma c6_b2_one_liminf_zero (S : Set ℕ) (hS : Erdos158.B2 1 S) :
    Filter.liminf (fun N : ℕ => ((S ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) Filter.atTop = 0 := by
  classical
  apply c5_liminf_eq_zero_of_frequently_lt S (c4_b2_mono (by decide) hS)
  intro ε hε N₀
  by_contra h
  push_neg at h
  obtain ⟨m, j₀, hm, hblock⟩ := c6_block_card_lower_bound S (c4_b2_mono (by decide) hS) ε hε N₀ h
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 / δ)
  have hδk : 4 ≤ δ * (2 : ℝ) ^ k₀ := by
    have hnat : k₀ ≤ 2 ^ k₀ := le_of_lt Nat.lt_two_pow_self
    have hR : (k₀ : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast hnat
    have hdiv : 4 / δ < (2 : ℝ) ^ k₀ := lt_of_lt_of_le hk₀ hR
    rw [div_lt_iff₀ hδ] at hdiv
    linarith
  let j₁ : ℕ := max j₀ k₀
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ((2 * (m : ℝ) * (j₁ : ℝ) + 1 + 4 * (m : ℝ)) * 32 / δ ^ 2)
  let J : ℕ := J₀ + 1
  have hJ_gt : (2 * (m : ℝ) * (j₁ : ℝ) + 1 + 4 * (m : ℝ)) * 32 / δ ^ 2 < (J : ℝ) := by
    have : (J₀ : ℝ) < (J : ℝ) := by exact_mod_cast Nat.lt_succ_self J₀
    linarith
  let T : ℕ → Finset ℕ := fun j => (Finset.Ico (2 ^ (2 * m * j)) (2 ^ (2 * m * (j + 1)))).filter (· ∈ S)
  let I : Finset ℕ := Finset.Ico (j₁ + J) (j₁ + 2 * J)
  have hI_card : J ≤ 2 * I.card := by
    have hcard : I.card = J := by
      dsimp only [I]
      rw [Nat.card_Ico]
      omega
    omega
  exact c6_b2_one_blocks_contradiction S hS m k₀ j₁ J hm (le_max_right j₀ k₀) (by omega)
    δ hδ hδk hJ_gt T
    (fun j x hx => (Finset.mem_filter.mp hx).2)
    (fun j x hx => Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1)
    I (Finset.Subset.refl I) hI_card
    (fun j hj => by
      have hj1 : j₀ ≤ j := le_trans (le_max_left j₀ k₀) (le_trans (Nat.le_add_right j₁ J) (Finset.mem_Ico.mp hj).1)
      exact hblock j hj1 (T j) (fun x => by
        simp only [T, Finset.mem_filter, Finset.mem_Ico]
        tauto))

lemma c6_b2_two_Xd_liminf_zero (A : Set ℕ) (hB : Erdos158.B2 2 A) (d : ℕ) (hd : 0 < d) :
    Filter.liminf (fun N : ℕ => (({a : ℕ | a ∈ A ∧ a + d ∈ A} ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) Filter.atTop = 0 := by
  classical
  let Xd : Set ℕ := {a : ℕ | a ∈ A ∧ a + d ∈ A}
  have hBXd : Erdos158.B2 2 Xd := c4_b2_subset (fun _ hx => hx.1) hB
  apply c5_liminf_eq_zero_of_frequently_lt Xd hBXd
  intro ε hε N₀
  by_contra h
  push_neg at h
  obtain ⟨m, j₀, hm, hblock⟩ := c6_block_card_lower_bound Xd hBXd ε hε N₀ h
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 / δ)
  have hδk : 4 ≤ δ * (2 : ℝ) ^ k₀ := by
    have hnat : k₀ ≤ 2 ^ k₀ := le_of_lt Nat.lt_two_pow_self
    have hR : (k₀ : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast hnat
    have hdiv : 4 / δ < (2 : ℝ) ^ k₀ := lt_of_lt_of_le hk₀ hR
    rw [div_lt_iff₀ hδ] at hdiv
    linarith
  let j₁ : ℕ := max j₀ k₀
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ((2 * (m : ℝ) * (j₁ : ℝ) + 1 + 4 * (m : ℝ)) * 32 / δ ^ 2)
  let J : ℕ := J₀ + 1
  have hJ_gt : (2 * (m : ℝ) * (j₁ : ℝ) + 1 + 4 * (m : ℝ)) * 32 / δ ^ 2 < (J : ℝ) := by
    have : (J₀ : ℝ) < (J : ℝ) := by exact_mod_cast Nat.lt_succ_self J₀
    linarith
  let S0 : Set ℕ := {a : ℕ | a ∈ A ∧ a + d ∈ A ∧ (a / d) % 2 = 0}
  let S1 : Set ℕ := {a : ℕ | a ∈ A ∧ a + d ∈ A ∧ (a / d) % 2 = 1}
  have hS0 : Erdos158.B2 1 S0 := c1_Xd_partition_sidon A hB d hd 0
  have hS1 : Erdos158.B2 1 S1 := c1_Xd_partition_sidon A hB d hd 1
  let T : ℕ → Finset ℕ := fun j => (Finset.Ico (2 ^ (2 * m * j)) (2 ^ (2 * m * (j + 1)))).filter (· ∈ Xd)
  let T0 : ℕ → Finset ℕ := fun j => (T j).filter (fun a => (a / d) % 2 = 0)
  let T1 : ℕ → Finset ℕ := fun j => (T j).filter (fun a => (a / d) % 2 = 1)
  let Iall : Finset ℕ := Finset.Ico (j₁ + J) (j₁ + 2 * J)
  let I0 : Finset ℕ := Iall.filter (fun j => δ * (2 : ℝ) ^ (m * (j + 1)) ≤ ((T0 j).card : ℝ))
  let I1 : Finset ℕ := Iall.filter (fun j => δ * (2 : ℝ) ^ (m * (j + 1)) ≤ ((T1 j).card : ℝ))
  have hIcov : Iall ⊆ I0 ∪ I1 := by
    intro j hj
    have hj1 : j₀ ≤ j := le_trans (le_max_left j₀ k₀) (le_trans (Nat.le_add_right j₁ J) (Finset.mem_Ico.mp hj).1)
    have hTj : (ε / 2) * (2 : ℝ) ^ (m * (j + 1)) ≤ ((T j).card : ℝ) :=
      hblock j hj1 (T j) (fun x => by simp only [T, Finset.mem_filter, Finset.mem_Ico]; tauto)
    have hTcov : T j ⊆ T0 j ∪ T1 j := by
      intro x hx
      rw [Finset.mem_union]
      have hmod : (x / d) % 2 = 0 ∨ (x / d) % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h0⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx, h1⟩)
    have hcard_le : (T j).card ≤ (T0 j).card + (T1 j).card :=
      le_trans (Finset.card_le_card hTcov) (Finset.card_union_le (T0 j) (T1 j))
    have hcard_leR : ((T j).card : ℝ) ≤ ((T0 j).card : ℝ) + ((T1 j).card : ℝ) := by exact_mod_cast hcard_le
    rw [Finset.mem_union]
    by_cases h0 : δ * (2 : ℝ) ^ (m * (j + 1)) ≤ ((T0 j).card : ℝ)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hj, h0⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨hj, ?_⟩)
      dsimp only [δ] at h0 ⊢
      linarith
  have hIall_card : Iall.card = J := by dsimp only [Iall]; rw [Nat.card_Ico]; omega
  have hsum_card : J ≤ I0.card + I1.card := by
    rw [← hIall_card]
    exact le_trans (Finset.card_le_card hIcov) (Finset.card_union_le I0 I1)
  by_cases hbig0 : J ≤ 2 * I0.card
  · exact c6_b2_one_blocks_contradiction S0 hS0 m k₀ j₁ J hm (le_max_right j₀ k₀) (by omega)
      δ hδ hδk hJ_gt T0
      (fun j x hx => by
        have hx' := Finset.mem_filter.mp hx
        have hXd := (Finset.mem_filter.mp hx'.1).2
        exact ⟨hXd.1, hXd.2, hx'.2⟩)
      (fun j x hx => Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      I0 (Finset.filter_subset _ Iall) hbig0
      (fun j hj => (Finset.mem_filter.mp hj).2)
  · have hbig1 : J ≤ 2 * I1.card := by omega
    exact c6_b2_one_blocks_contradiction S1 hS1 m k₀ j₁ J hm (le_max_right j₀ k₀) (by omega)
      δ hδ hδk hJ_gt T1
      (fun j x hx => by
        have hx' := Finset.mem_filter.mp hx
        have hXd := (Finset.mem_filter.mp hx'.1).2
        exact ⟨hXd.1, hXd.2, hx'.2⟩)
      (fun j x hx => Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      I1 (Finset.filter_subset _ Iall) hbig1
      (fun j hj => (Finset.mem_filter.mp hj).2)

lemma c6_erdos158_camp1_complete (A : Set ℕ) (hB : Erdos158.B2 2 A) :
    (∀ N ≥ 1, ((A ∩ Set.Iio N).ncard : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 2)) ∧
    (∀ N : ℕ, ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2) ≤ 3) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
       ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2) < ε) →
     Filter.liminf (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) Filter.atTop = 0) :=
  ⟨fun N hN => c4_b2_two_prefix_le_four_sqrt A hB N hN,
   fun N => c1_term_le_three A hB N,
   fun hfreq => c5_liminf_eq_zero_of_frequently_lt A hB hfreq⟩

lemma c6_b2_two_abel_pairs_le (A : Set ℕ) (hB : Erdos158.B2 2 A) (K Δ : ℕ) :
    ∑ i ∈ Finset.range K,
      ((((A ∩ Set.Iio ((i + 1) * Δ)).ncard : ℝ) - ((A ∩ Set.Iio (i * Δ)).ncard : ℝ)) *
        ((A ∩ Set.Iio ((K - 1 - i) * Δ)).ncard : ℝ)) ≤ 4 * ((K * Δ : ℕ) : ℝ) := by
  classical
  let F : Finset ℕ := (Finset.Iio (K * Δ)).filter (· ∈ A)
  let B : ℕ → Finset ℕ := fun i => (Finset.Ico (i * Δ) ((i + 1) * Δ)).filter (· ∈ A)
  let P : ℕ → Finset ℕ := fun i => (Finset.Iio ((K - 1 - i) * Δ)).filter (· ∈ A)
  have hP_card : ∀ i, (P i).card = (A ∩ Set.Iio ((K - 1 - i) * Δ)).ncard := by
    intro i
    have hset : (P i : Set ℕ) = A ∩ Set.Iio ((K - 1 - i) * Δ) := by
      ext x
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_Iio, Set.mem_inter_iff, Set.mem_Iio]
      exact and_comm
    rw [← hset, Set.ncard_coe_finset]
  have hB_card : ∀ i, ((B i).card : ℝ) =
      ((A ∩ Set.Iio ((i + 1) * Δ)).ncard : ℝ) - ((A ∩ Set.Iio (i * Δ)).ncard : ℝ) := by
    intro i
    let Fi : Finset ℕ := (Finset.Iio (i * Δ)).filter (· ∈ A)
    let Fi1 : Finset ℕ := (Finset.Iio ((i + 1) * Δ)).filter (· ∈ A)
    have hFi_card : Fi.card = (A ∩ Set.Iio (i * Δ)).ncard := by
      have hset : (Fi : Set ℕ) = A ∩ Set.Iio (i * Δ) := by
        ext x
        simp only [Fi, Finset.mem_coe, Finset.mem_filter, Finset.mem_Iio, Set.mem_inter_iff, Set.mem_Iio]
        exact and_comm
      rw [← hset, Set.ncard_coe_finset]
    have hFi1_card : Fi1.card = (A ∩ Set.Iio ((i + 1) * Δ)).ncard := by
      have hset : (Fi1 : Set ℕ) = A ∩ Set.Iio ((i + 1) * Δ) := by
        ext x
        simp only [Fi1, Finset.mem_coe, Finset.mem_filter, Finset.mem_Iio, Set.mem_inter_iff, Set.mem_Iio]
        exact and_comm
      rw [← hset, Set.ncard_coe_finset]
    have hunion : Fi1 = Fi ∪ B i := by
      ext x
      simp only [Fi1, Fi, B, Finset.mem_union, Finset.mem_filter, Finset.mem_Iio, Finset.mem_Ico]
      have hle : i * Δ ≤ (i + 1) * Δ := Nat.mul_le_mul_right Δ (Nat.le_succ i)
      constructor
      · rintro ⟨hx1, hxA⟩
        by_cases hx0 : x < i * Δ
        · exact Or.inl ⟨hx0, hxA⟩
        · exact Or.inr ⟨⟨by omega, hx1⟩, hxA⟩
      · rintro (⟨hx0, hxA⟩ | ⟨⟨_, hx1⟩, hxA⟩)
        · exact ⟨by omega, hxA⟩
        · exact ⟨hx1, hxA⟩
    have hdisj : Disjoint Fi (B i) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have h1' := Finset.mem_Iio.mp (Finset.mem_filter.mp h1).1
      have h2' := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hceq : Fi1.card = Fi.card + (B i).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hceqR : (Fi1.card : ℝ) = (Fi.card : ℝ) + ((B i).card : ℝ) := by exact_mod_cast hceq
    rw [hFi_card, hFi1_card] at hceqR
    linarith
  have hBP_sub : (Finset.range K).biUnion (fun i => B i ×ˢ P i) ⊆ (F ×ˢ F).filter (fun p => p.1 + p.2 < K * Δ) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
    have hiK : i < K := Finset.mem_range.mp hi
    have hprod := Finset.mem_product.mp hpi
    have h1 := Finset.mem_filter.mp hprod.1
    have h2 := Finset.mem_filter.mp hprod.2
    have h1_lt : p.1 < (i + 1) * Δ := (Finset.mem_Ico.mp h1.1).2
    have h2_lt : p.2 < (K - 1 - i) * Δ := Finset.mem_Iio.mp h2.1
    have hsum_eq : (i + 1) * Δ + (K - 1 - i) * Δ = K * Δ := by
      rw [← Nat.add_mul, show i + 1 + (K - 1 - i) = K by omega]
    have hsum_lt : p.1 + p.2 < K * Δ := by omega
    have h1_F : p.1 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr (by omega), h1.2⟩
    have h2_F : p.2 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr (by omega), h2.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1_F, h2_F⟩, hsum_lt⟩
  have hBP_disj : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i => B i ×ˢ P i) := by
    intro i₁ _ i₂ _ hne
    change Disjoint (B i₁ ×ˢ P i₁) (B i₂ ×ˢ P i₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ + 1) * Δ ≤ i₂ * Δ := Nat.mul_le_mul_right Δ hlt
      omega
    · have : (i₂ + 1) * Δ ≤ i₁ * Δ := Nat.mul_le_mul_right Δ hgt
      omega
  have hnat_le : ∑ i ∈ Finset.range K, (B i).card * (P i).card ≤ 4 * (K * Δ) := by
    calc ∑ i ∈ Finset.range K, (B i).card * (P i).card
        = ∑ i ∈ Finset.range K, (B i ×ˢ P i).card := by
            refine Finset.sum_congr rfl (fun i _ => (Finset.card_product (B i) (P i)).symm)
      _ = ((Finset.range K).biUnion (fun i => B i ×ˢ P i)).card := (Finset.card_biUnion hBP_disj).symm
      _ ≤ ((F ×ˢ F).filter (fun p => p.1 + p.2 < K * Δ)).card := Finset.card_le_card hBP_sub
      _ ≤ 4 * (K * Δ) := c3_b2_two_sum_pairs_le A hB F (fun x hx => (Finset.mem_filter.mp hx).2) (K * Δ)
  have hR_le : (∑ i ∈ Finset.range K, ((B i).card : ℝ) * ((P i).card : ℝ)) ≤ 4 * ((K * Δ : ℕ) : ℝ) := by
    exact_mod_cast hnat_le
  have hrew : ∑ i ∈ Finset.range K, ((B i).card : ℝ) * ((P i).card : ℝ) =
      ∑ i ∈ Finset.range K,
        ((((A ∩ Set.Iio ((i + 1) * Δ)).ncard : ℝ) - ((A ∩ Set.Iio (i * Δ)).ncard : ℝ)) *
          ((A ∩ Set.Iio ((K - 1 - i) * Δ)).ncard : ℝ)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hB_card i, hP_card i]
  linarith

lemma c6_low_mult_recip_le (F : Finset ℕ) (N M : ℕ) (hFN : ∀ x ∈ F, x ≤ N) :
    ∑ p ∈ (F ×ˢ F).filter (fun p =>
        p.1 < p.2 ∧ ((F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = p.2 - p.1)).card ≤ M),
      (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ≤ (M : ℝ) * c2_harm N := by
  let P : Finset (ℕ × ℕ) := (F ×ˢ F).filter (fun p =>
      p.1 < p.2 ∧ ((F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = p.2 - p.1)).card ≤ M)
  have hmaps : ∀ p ∈ P, p.2 - p.1 ∈ Finset.Icc 1 N := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprod := Finset.mem_product.mp hp'.1
    have h2 : p.2 ≤ N := hFN p.2 hprod.2
    have hlt : p.1 < p.2 := hp'.2.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, c4_probe_harm N, Finset.mul_sum]
  refine Finset.sum_le_sum (fun d _ => ?_)
  let Fib : Finset (ℕ × ℕ) := P.filter (fun p => p.2 - p.1 = d)
  have hconst : ∑ p ∈ Fib, (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) = (Fib.card : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
    have hcongr : ∑ p ∈ Fib, (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) = ∑ _p ∈ Fib, (1 : ℝ) / (d : ℝ) :=
      Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcard_le : Fib.card ≤ M := by
    by_cases hne : Fib.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_fib := Finset.mem_filter.mp hp₀
      have hp₀_P := Finset.mem_filter.mp hp₀_fib.1
      have hsub : Fib ⊆ (F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = d) := by
        intro q hq
        have hq_fib := Finset.mem_filter.mp hq
        have hq_P := Finset.mem_filter.mp hq_fib.1
        exact Finset.mem_filter.mpr ⟨hq_P.1, hq_P.2.1, hq_fib.2⟩
      have hM : ((F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = d)).card ≤ M := by
        simpa only [hp₀_fib.2] using hp₀_P.2.2
      exact le_trans (Finset.card_le_card hsub) hM
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le M
  have hcard_leR : (Fib.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard_le
  exact mul_le_mul_of_nonneg_right hcard_leR (by positivity)

lemma c6_sum_disjoint_blocks_low_mult_le {ι : Type*} (I : Finset ι) (T : ι → Finset ℕ) (F : Finset ℕ) (M : ℕ)
    (hsub : ∀ i ∈ I, T i ⊆ F)
    (hdisj : (I : Set ι).PairwiseDisjoint T) :
    ∑ i ∈ I, ∑ p ∈ (T i ×ˢ T i).filter (fun p =>
        p.1 < p.2 ∧ ((F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = p.2 - p.1)).card ≤ M),
        (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ≤
      ∑ p ∈ (F ×ˢ F).filter (fun p =>
        p.1 < p.2 ∧ ((F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = p.2 - p.1)).card ≤ M),
        (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
  let P : ι → Finset (ℕ × ℕ) := fun i => (T i ×ˢ T i).filter (fun p =>
    p.1 < p.2 ∧ ((F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = p.2 - p.1)).card ≤ M)
  have hPdisj : (I : Set ι).PairwiseDisjoint P := by
    intro i hi j hj hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p.1 ∈ T i := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
    have h2 : p.1 ∈ T j := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
    exact Finset.disjoint_left.mp (hdisj hi hj hij) h1 h2
  have hPsub : I.biUnion P ⊆ (F ×ˢ F).filter (fun p =>
      p.1 < p.2 ∧ ((F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = p.2 - p.1)).card ≤ M) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
    have hpi' := Finset.mem_filter.mp hpi
    have hprod := Finset.mem_product.mp hpi'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub i hi hprod.1, hsub i hi hprod.2⟩, hpi'.2⟩
  rw [← Finset.sum_biUnion hPdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)

def c6_NoHighMultDyadicCapture : Prop :=
  ∀ (A : Set ℕ), A.Infinite → Erdos158.B2 2 A →
    ∀ (ε : ℝ), 0 < ε → ∀ (N₀ : ℕ),
      (∀ N ≥ N₀, ε ≤ ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) →
      ∀ (m j₁ : ℕ), 1 ≤ m →
        ∃ (J M : ℕ), 1 ≤ J ∧
          (M : ℝ) * (((2 * m * (j₁ + 2 * J) : ℕ) : ℝ) + 1) < (J : ℝ) ^ 2 * (ε ^ 2 / 128) ∧
          ∀ (F : Finset ℕ) (T : ℕ → Finset ℕ),
            (∀ x, x ∈ F ↔ x < 2 ^ (2 * m * (j₁ + 2 * J)) ∧ x ∈ A) →
            (∀ j x, x ∈ T j ↔ 2 ^ (2 * m * j) ≤ x ∧ x < 2 ^ (2 * m * (j + 1)) ∧ x ∈ A) →
            (1 / 2 : ℝ) * (∑ j ∈ Finset.Ico (j₁ + J) (j₁ + 2 * J),
                ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)) ≤
              ∑ j ∈ Finset.Ico (j₁ + J) (j₁ + 2 * J),
                ∑ p ∈ (T j ×ˢ T j).filter (fun p =>
                  p.1 < p.2 ∧ ((F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = p.2 - p.1)).card ≤ M),
                  (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)

lemma c6_target_of_no_high_mult_capture (hcap : c6_NoHighMultDyadicCapture) :
    True ↔ ∀ (A : Set ℕ), A.Infinite → Erdos158.B2 2 A →
      Filter.liminf (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) Filter.atTop = 0 := by
  classical
  simp only [true_iff]
  intro A hInf hB
  apply c5_liminf_eq_zero_of_frequently_lt A hB
  intro ε hε N₀
  by_contra h
  push Not at h
  obtain ⟨m, j₀, hm, hblock⟩ := c6_block_card_lower_bound A hB ε hε N₀ h
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 / δ)
  have hδk : 4 ≤ δ * (2 : ℝ) ^ k₀ := by
    have hnat : k₀ ≤ 2 ^ k₀ := le_of_lt Nat.lt_two_pow_self
    have hR : (k₀ : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast hnat
    have hdiv : 4 / δ < (2 : ℝ) ^ k₀ := lt_of_lt_of_le hk₀ hR
    rw [div_lt_iff₀ hδ] at hdiv
    linarith
  let j₁ : ℕ := max j₀ k₀
  obtain ⟨J, M, _hJ1, hJM, hsplit⟩ := hcap A hInf hB ε hε N₀ h m j₁ hm
  let I : Finset ℕ := Finset.Ico (j₁ + J) (j₁ + 2 * J)
  let F : Finset ℕ := (Finset.Iio (2 ^ (2 * m * (j₁ + 2 * J)))).filter (· ∈ A)
  let T : ℕ → Finset ℕ := fun j => (Finset.Ico (2 ^ (2 * m * j)) (2 ^ (2 * m * (j + 1)))).filter (· ∈ A)
  have hblock_lb : ∀ j ∈ I,
      (J : ℝ) * (δ ^ 2 / 16) ≤
        ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
    intro j hj
    have hjIco := Finset.mem_Ico.mp hj
    have hj0 : j₀ ≤ j := le_trans (le_max_left j₀ k₀) (by omega)
    have hcard : δ * (2 : ℝ) ^ (m * (j + 1)) ≤ ((T j).card : ℝ) :=
      hblock j hj0 (T j) (fun x => by simp only [T, Finset.mem_filter, Finset.mem_Ico]; tauto)
    let L : ℕ := 2 ^ (2 * m * (j + 1))
    let r : ℕ := 2 * m * (j + 1)
    let t₀ : ℕ := m * (j + 1) + k₀
    have hmj : j + 1 ≤ m * (j + 1) := Nat.le_mul_of_pos_left (j + 1) (by omega)
    have h2mj : 2 * m * (j + 1) = m * (j + 1) + m * (j + 1) := by ring
    have hk₀j₁ : k₀ ≤ j₁ := le_max_right j₀ k₀
    have htr : t₀ ≤ r := by dsimp only [t₀, r]; omega
    have hJle : J ≤ r - t₀ + 1 := by dsimp only [t₀, r]; omega
    have hL_eq : (L : ℝ) = (2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1)) := by
      dsimp only [L]; push_cast; rw [← pow_add, h2mj]
    have hbig : 4 * L ≤ 2 ^ t₀ * (T j).card := by
      have hbigR : ((4 * L : ℕ) : ℝ) ≤ ((2 ^ t₀ * (T j).card : ℕ) : ℝ) := by
        push_cast; rw [hL_eq]
        have ht₀_eq : (2 : ℝ) ^ t₀ = (2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ k₀ := by
          dsimp only [t₀]; rw [pow_add]
        rw [ht₀_eq]
        have hstep1 : 4 * ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1))) ≤
            (δ * (2 : ℝ) ^ k₀) * ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1))) :=
          mul_le_mul_of_nonneg_right hδk (by positivity)
        have hstep2 : (δ * (2 : ℝ) ^ k₀) * ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1))) =
            ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ k₀) * (δ * (2 : ℝ) ^ (m * (j + 1))) := by ring
        have hstep3 : ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ k₀) * (δ * (2 : ℝ) ^ (m * (j + 1))) ≤
            ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ k₀) * ((T j).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
        linarith
      exact_mod_cast hbigR
    have hdyad := c4_dyadic_recip_lower_bound (T j) 0 L t₀ r htr le_rfl
      (fun x hx => ⟨Nat.zero_le x, by simpa only [zero_add] using (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2⟩) hbig
    have hLHS : (J : ℝ) * (δ ^ 2 / 16) ≤
        ((r - t₀ + 1 : ℕ) : ℝ) * ((T j).card : ℝ) ^ 2 / (16 * (L : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : δ ^ 2 * (L : ℝ) ≤ ((T j).card : ℝ) ^ 2 := by
        rw [hL_eq]
        have hrew : δ ^ 2 * ((2 : ℝ) ^ (m * (j + 1)) * (2 : ℝ) ^ (m * (j + 1))) =
            (δ * (2 : ℝ) ^ (m * (j + 1))) ^ 2 := by ring
        rw [hrew]
        exact pow_le_pow_left₀ (by positivity) hcard 2
      have hJleR : (J : ℝ) ≤ ((r - t₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hJle
      have hmul1 : (J : ℝ) * (δ ^ 2 * (L : ℝ)) ≤ ((r - t₀ + 1 : ℕ) : ℝ) * ((T j).card : ℝ) ^ 2 :=
        mul_le_mul hJleR hsq (by positivity) (by positivity)
      calc (J : ℝ) * (δ ^ 2 / 16) * (16 * (L : ℝ))
          = (J : ℝ) * (δ ^ 2 * (L : ℝ)) := by ring
        _ ≤ ((r - t₀ + 1 : ℕ) : ℝ) * ((T j).card : ℝ) ^ 2 := hmul1
    exact le_trans hLHS hdyad
  have hI_card : I.card = J := by dsimp only [I]; rw [Nat.card_Ico]; omega
  have hsum_lb : (J : ℝ) ^ 2 * (ε ^ 2 / 64) ≤
      ∑ j ∈ I, ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
    have h1 : (I.card : ℝ) * ((J : ℝ) * (δ ^ 2 / 16)) ≤
        ∑ j ∈ I, ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
      calc (I.card : ℝ) * ((J : ℝ) * (δ ^ 2 / 16))
          = ∑ _j ∈ I, ((J : ℝ) * (δ ^ 2 / 16)) := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ I, ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) :=
            Finset.sum_le_sum hblock_lb
    rw [hI_card] at h1
    have hrew : (J : ℝ) ^ 2 * (ε ^ 2 / 64) = (J : ℝ) * ((J : ℝ) * (δ ^ 2 / 16)) := by dsimp only [δ]; ring
    linarith
  have hlow_lb : (J : ℝ) ^ 2 * (ε ^ 2 / 128) ≤
      ∑ j ∈ I, ∑ p ∈ (T j ×ˢ T j).filter (fun p =>
        p.1 < p.2 ∧ ((F ×ˢ F).filter (fun q => q.1 < q.2 ∧ q.2 - q.1 = p.2 - p.1)).card ≤ M),
        (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) := by
    have hsp := hsplit F T
      (fun x => by simp only [F, Finset.mem_filter, Finset.mem_Iio])
      (fun j x => by simp only [T, Finset.mem_filter, Finset.mem_Ico]; tauto)
    linarith
  have hsub : ∀ j ∈ I, T j ⊆ F := by
    intro j hj x hx
    have hj2 : j < j₁ + 2 * J := (Finset.mem_Ico.mp hj).2
    have hx' := Finset.mem_filter.mp hx
    have hlt : x < 2 ^ (2 * m * (j + 1)) := (Finset.mem_Ico.mp hx'.1).2
    have hpow : 2 ^ (2 * m * (j + 1)) ≤ 2 ^ (2 * m * (j₁ + 2 * J)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr (lt_of_lt_of_le hlt hpow), hx'.2⟩
  have hdisj : (I : Set ℕ).PairwiseDisjoint T := by
    intro j₁' _ j₂' _ hne
    change Disjoint (T j₁') (T j₂')
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (2 * m * (j₁' + 1)) ≤ 2 ^ (2 * m * j₂') :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      omega
    · have hpow : 2 ^ (2 * m * (j₂' + 1)) ≤ 2 ^ (2 * m * j₁') :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      omega
  have hub1 := c6_sum_disjoint_blocks_low_mult_le I T F M hsub hdisj
  have hub2 := c6_low_mult_recip_le F (2 ^ (2 * m * (j₁ + 2 * J))) M
    (fun x hx => le_of_lt (Finset.mem_Iio.mp (Finset.mem_filter.mp hx).1))
  have hub3 : (M : ℝ) * c2_harm (2 ^ (2 * m * (j₁ + 2 * J))) ≤
      (M : ℝ) * (((2 * m * (j₁ + 2 * J) : ℕ) : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (c4_harm_two_pow_le (2 * m * (j₁ + 2 * J))) (by positivity)
  linarith

def c6_sqrt16_table : ℕ → ℕ
  | 0 => 0
  | 1 => 1000
  | 2 => 1414
  | 3 => 1732
  | 4 => 2000
  | 5 => 2236
  | 6 => 2449
  | 7 => 2645
  | 8 => 2828
  | 9 => 3000
  | 10 => 3162
  | 11 => 3316
  | 12 => 3464
  | 13 => 3605
  | 14 => 3741
  | 15 => 3872
  | 16 => 4000
  | _ => 0

lemma c7_abel_summation_range (a b : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (a (i + 1) - a i) * b i =
      a K * b K - a 0 * b 0 + ∑ i ∈ Finset.range K, a (i + 1) * (b i - b (i + 1)) := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

lemma c7_sqrt16_weighted_sum_ge :
    (121 : ℝ) / 10 ≤
      ∑ i ∈ Finset.range 15,
        Real.sqrt ((i + 1 : ℕ) : ℝ) *
          (Real.sqrt ((15 - i : ℕ) : ℝ) - Real.sqrt ((14 - i : ℕ) : ℝ)) := by
  have hlo : ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ^ 2 ≤ (n : ℝ) → p ≤ Real.sqrt (n : ℝ) :=
    fun _ _ _ h => Real.le_sqrt_of_sq_le h
  have hhi : ∀ (n : ℕ) (q : ℝ), 0 ≤ q → (n : ℝ) ≤ q ^ 2 → Real.sqrt (n : ℝ) ≤ q :=
    fun _ _ hq h => Real.sqrt_le_iff.mpr ⟨hq, h⟩
  have hm : ∀ a b : ℕ, Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) = Real.sqrt ((a * b : ℕ) : ℝ) := by
    intro a b
    rw [← Real.sqrt_mul (Nat.cast_nonneg a), Nat.cast_mul]
  have h15 : (3872 : ℝ) / 1000 ≤ Real.sqrt ((15 : ℕ) : ℝ) := hlo 15 _ (by norm_num) (by norm_num)
  have h28 : (5291 : ℝ) / 1000 ≤ Real.sqrt ((28 : ℕ) : ℝ) := hlo 28 _ (by norm_num) (by norm_num)
  have h39 : (6244 : ℝ) / 1000 ≤ Real.sqrt ((39 : ℕ) : ℝ) := hlo 39 _ (by norm_num) (by norm_num)
  have h48 : (6928 : ℝ) / 1000 ≤ Real.sqrt ((48 : ℕ) : ℝ) := hlo 48 _ (by norm_num) (by norm_num)
  have h55 : (7416 : ℝ) / 1000 ≤ Real.sqrt ((55 : ℕ) : ℝ) := hlo 55 _ (by norm_num) (by norm_num)
  have h60 : (7745 : ℝ) / 1000 ≤ Real.sqrt ((60 : ℕ) : ℝ) := hlo 60 _ (by norm_num) (by norm_num)
  have h63 : (7937 : ℝ) / 1000 ≤ Real.sqrt ((63 : ℕ) : ℝ) := hlo 63 _ (by norm_num) (by norm_num)
  have h64 : (8 : ℝ) ≤ Real.sqrt ((64 : ℕ) : ℝ) := hlo 64 _ (by norm_num) (by norm_num)
  have u14 : Real.sqrt ((14 : ℕ) : ℝ) ≤ (3742 : ℝ) / 1000 := hhi 14 _ (by norm_num) (by norm_num)
  have u26 : Real.sqrt ((26 : ℕ) : ℝ) ≤ (5100 : ℝ) / 1000 := hhi 26 _ (by norm_num) (by norm_num)
  have u36 : Real.sqrt ((36 : ℕ) : ℝ) ≤ (6 : ℝ) := hhi 36 _ (by norm_num) (by norm_num)
  have u44 : Real.sqrt ((44 : ℕ) : ℝ) ≤ (6634 : ℝ) / 1000 := hhi 44 _ (by norm_num) (by norm_num)
  have u50 : Real.sqrt ((50 : ℕ) : ℝ) ≤ (7072 : ℝ) / 1000 := hhi 50 _ (by norm_num) (by norm_num)
  have u54 : Real.sqrt ((54 : ℕ) : ℝ) ≤ (7349 : ℝ) / 1000 := hhi 54 _ (by norm_num) (by norm_num)
  have u56 : Real.sqrt ((56 : ℕ) : ℝ) ≤ (7484 : ℝ) / 1000 := hhi 56 _ (by norm_num) (by norm_num)
  have h0 : Real.sqrt ((0 : ℕ) : ℝ) = 0 := by simp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [mul_sub, hm]
  norm_num only
  linarith

lemma c7_b2_two_liminf_le_const (A : Set ℕ) (hB : Erdos158.B2 2 A) :
    Filter.liminf (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2))
      Filter.atTop ≤ (23 : ℝ) / 10 := by
  apply c5_liminf_le_of_frequently_le A hB ((23 : ℝ) / 10)
  intro N₀
  by_contra h
  push Not at h
  set Δ : ℕ := max N₀ 1
  have hΔ1 : 1 ≤ Δ := le_max_right N₀ 1
  have hΔN0 : N₀ ≤ Δ := le_max_left N₀ 1
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by positivity
  set a : ℕ → ℝ := fun i => ((A ∩ Set.Iio (i * Δ)).ncard : ℝ)
  set b : ℕ → ℝ := fun i => Real.sqrt ((15 - i : ℕ) : ℝ)
  have ha0 : a 0 = 0 := by
    simp [a]
  have ha_mono : ∀ i : ℕ, a i ≤ a (i + 1) := by
    intro i
    dsimp only [a]
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_right A (Set.Iio_subset_Iio (by nlinarith)))
      ((Set.finite_lt_nat ((i + 1) * Δ)).subset Set.inter_subset_right)
  have ha_lb : ∀ k : ℕ, ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) * Real.sqrt (k : ℝ) ≤ a k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      exact Nat.cast_nonneg _
    · have hkΔ1 : 1 ≤ k * Δ := Nat.mul_le_mul hk hΔ1
      have hkΔN0 : N₀ ≤ k * Δ := le_trans hΔN0 (Nat.le_mul_of_pos_left Δ hk)
      have hlt := h (k * Δ) hkΔN0
      have hmul := c6_mul_rpow_half_le_of_le_neg_half hkΔ1 (le_of_lt hlt)
      have hsq : ((k * Δ : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (Δ : ℝ) * Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg k), mul_comm]
      rw [hsq] at hmul
      linarith
  have habel := c6_b2_two_abel_pairs_le A hB 16 Δ
  have hstep1 :
      ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) *
        ∑ i ∈ Finset.range 15, (a (i + 1) - a i) * b i ≤
      ∑ i ∈ Finset.range 16,
        ((((A ∩ Set.Iio ((i + 1) * Δ)).ncard : ℝ) - ((A ∩ Set.Iio (i * Δ)).ncard : ℝ)) *
          ((A ∩ Set.Iio ((16 - 1 - i) * Δ)).ncard : ℝ)) := by
    have hlast : 0 ≤ (a (15 + 1) - a 15) * a (16 - 1 - 15) :=
      mul_nonneg (sub_nonneg.mpr (ha_mono 15)) (Nat.cast_nonneg _)
    have hle15 :
        ∑ i ∈ Finset.range 15, ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) * ((a (i + 1) - a i) * b i) ≤
        ∑ i ∈ Finset.range 15, (a (i + 1) - a i) * a (16 - 1 - i) := by
      apply Finset.sum_le_sum
      intro i _
      have hdiff : 0 ≤ a (i + 1) - a i := sub_nonneg.mpr (ha_mono i)
      have hbi : ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) * b i ≤ a (16 - 1 - i) := by
        simpa only [b] using ha_lb (15 - i)
      have hmul := mul_le_mul_of_nonneg_left hbi hdiff
      linarith
    calc
      ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) *
          ∑ i ∈ Finset.range 15, (a (i + 1) - a i) * b i
        = ∑ i ∈ Finset.range 15, ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) * ((a (i + 1) - a i) * b i) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range 15, (a (i + 1) - a i) * a (16 - 1 - i) := hle15
      _ ≤ (∑ i ∈ Finset.range 15, (a (i + 1) - a i) * a (16 - 1 - i)) +
            (a (15 + 1) - a 15) * a (16 - 1 - 15) := le_add_of_nonneg_right hlast
      _ = ∑ i ∈ Finset.range 16, (a (i + 1) - a i) * a (16 - 1 - i) :=
          (Finset.sum_range_succ (fun i => (a (i + 1) - a i) * a (16 - 1 - i)) 15).symm
  have habp := c7_abel_summation_range a b 15
  have hb15 : b 15 = 0 := by simp [b]
  have hsum_eq :
      ∑ i ∈ Finset.range 15, (a (i + 1) - a i) * b i =
        ∑ i ∈ Finset.range 15, a (i + 1) * (b i - b (i + 1)) := by
    rw [habp, ha0, hb15]
    ring
  have hstep2 :
      ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) *
        ∑ i ∈ Finset.range 15,
          Real.sqrt ((i + 1 : ℕ) : ℝ) *
            (Real.sqrt ((15 - i : ℕ) : ℝ) - Real.sqrt ((14 - i : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.range 15, a (i + 1) * (b i - b (i + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hbi_eq : b i - b (i + 1) =
        Real.sqrt ((15 - i : ℕ) : ℝ) - Real.sqrt ((14 - i : ℕ) : ℝ) := by
      dsimp only [b]
      have hsub : 15 - (i + 1) = 14 - i := by omega
      rw [hsub]
    rw [hbi_eq]
    have hdb : 0 ≤ Real.sqrt ((15 - i : ℕ) : ℝ) - Real.sqrt ((14 - i : ℕ) : ℝ) := by
      apply sub_nonneg.mpr
      apply Real.sqrt_le_sqrt
      exact_mod_cast (by omega : 14 - i ≤ 15 - i)
    have hai := ha_lb (i + 1)
    have hmul := mul_le_mul_of_nonneg_right hai hdb
    linarith
  have hsqrt := c7_sqrt16_weighted_sum_ge
  have hcoeff_nn : 0 ≤ ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) := by positivity
  have hlow :
      ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) *
        (((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) * ((121 : ℝ) / 10)) ≤
      4 * ((16 * Δ : ℕ) : ℝ) := by
    have h1 : ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) * ((121 : ℝ) / 10) ≤
        ∑ i ∈ Finset.range 15, a (i + 1) * (b i - b (i + 1)) :=
      le_trans (mul_le_mul_of_nonneg_left hsqrt hcoeff_nn) hstep2
    have h2 := mul_le_mul_of_nonneg_left h1 hcoeff_nn
    rw [← hsum_eq] at h2
    exact le_trans (le_trans h2 hstep1) habel
  have hsqΔ : Real.sqrt (Δ : ℝ) * Real.sqrt (Δ : ℝ) = (Δ : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg Δ)
  have hcast : ((16 * Δ : ℕ) : ℝ) = 16 * (Δ : ℝ) := by push_cast; ring
  rw [hcast] at hlow
  have hlow2 : ((64009 : ℝ) / 1000) * (Δ : ℝ) ≤ 64 * (Δ : ℝ) := by
    have heq :
        ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) *
          (((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) * ((121 : ℝ) / 10)) =
        ((64009 : ℝ) / 1000) * (Δ : ℝ) := by
      calc
        ((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) *
            (((23 : ℝ) / 10) * Real.sqrt (Δ : ℝ) * ((121 : ℝ) / 10))
          = ((23 : ℝ) / 10) * ((23 : ℝ) / 10) * ((121 : ℝ) / 10) *
              (Real.sqrt (Δ : ℝ) * Real.sqrt (Δ : ℝ)) := by ring
        _ = ((64009 : ℝ) / 1000) * (Δ : ℝ) := by rw [hsqΔ]; ring
    linarith
  linarith

lemma c7_toy_b2_two_Xd_diff_unique (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (Δ d a₁ a₂ : ℕ) (hΔ : 0 < Δ) (hd : 0 < d) (hne : d ≠ Δ)
    (h1 : a₁ ∈ A) (h1Δ : a₁ + Δ ∈ A) (h1d : a₁ + d ∈ A) (h1dΔ : a₁ + d + Δ ∈ A)
    (h2 : a₂ ∈ A) (h2Δ : a₂ + Δ ∈ A) (h2d : a₂ + d ∈ A) (h2dΔ : a₂ + d + Δ ∈ A) :
    a₁ = a₂ := by
  have haux :
      ∀ (x y : ℕ), x < y →
        x ∈ A → x + Δ ∈ A → x + d ∈ A →
        y + Δ ∈ A → y + d ∈ A → y + d + Δ ∈ A → False := by
    intro x y hxy hx hxΔ hxd hyΔ hyd hydΔ
    set S : Set (ℕ × ℕ) :=
      {p | p.1 + p.2 = x + y + d + Δ ∧ p.1 ≤ p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A}
    set p0 : ℕ × ℕ := (x, y + d + Δ)
    set p1 : ℕ × ℕ := (min (x + Δ) (y + d), max (x + Δ) (y + d))
    set p2 : ℕ × ℕ := (min (x + d) (y + Δ), max (x + d) (y + Δ))
    have hp0 : p0 ∈ S := ⟨by dsimp [p0]; omega, by dsimp [p0]; omega, hx, hydΔ⟩
    have hp1 : p1 ∈ S := by
      refine ⟨by dsimp [p1]; omega, min_le_max, ?_, ?_⟩
      · rcases le_total (x + Δ) (y + d) with h | h
        · simpa [p1, min_eq_left h] using hxΔ
        · simpa [p1, min_eq_right h] using hyd
      · rcases le_total (x + Δ) (y + d) with h | h
        · simpa [p1, max_eq_right h] using hyd
        · simpa [p1, max_eq_left h] using hxΔ
    have hp2 : p2 ∈ S := by
      refine ⟨by dsimp [p2]; omega, min_le_max, ?_, ?_⟩
      · rcases le_total (x + d) (y + Δ) with h | h
        · simpa [p2, min_eq_left h] using hxd
        · simpa [p2, min_eq_right h] using hyΔ
      · rcases le_total (x + d) (y + Δ) with h | h
        · simpa [p2, max_eq_right h] using hyΔ
        · simpa [p2, max_eq_left h] using hxd
    have h01 : p0 ≠ p1 := by
      intro heq
      have hfst := congrArg Prod.fst heq
      simp only [p0, p1, min_def] at hfst
      split_ifs at hfst <;> omega
    have h02 : p0 ≠ p2 := by
      intro heq
      have hfst := congrArg Prod.fst heq
      simp only [p0, p2, min_def] at hfst
      split_ifs at hfst <;> omega
    have h12 : p1 ≠ p2 := by
      intro heq
      have hfst := congrArg Prod.fst heq
      simp only [p1, p2, min_def] at hfst
      split_ifs at hfst <;> omega
    have hsub : (({p0, p1, p2} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆ S := by
      intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact hp0
      · exact hp1
      · exact hp2
    have hcard : ({p0, p1, p2} : Finset (ℕ × ℕ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h02]
    have hle : (({p0, p1, p2} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).encard ≤ S.encard :=
      Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, hcard] at hle
    have hB2 := hB (x + y + d + Δ)
    have h32 : (3 : ENat) ≤ (2 : ENat) := le_trans hle hB2
    exact absurd h32 (by decide)
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · exact False.elim (haux a₁ a₂ hlt h1 h1Δ h1d h2Δ h2d h2dΔ)
  · exact heq
  · exact False.elim (haux a₂ a₁ hgt h2 h2Δ h2d h1Δ h1d h1dΔ)

lemma c7_toy_b2_two_Xd_recip_diff_sum_le (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (Δ N : ℕ) (hΔ : 0 < Δ) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x ∈ A ∧ x + Δ ∈ A) (hTN : ∀ x ∈ T, x ≤ N) :
    ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≠ Δ),
        (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ≤ c2_harm N := by
  set P := (T ×ˢ T).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≠ Δ)
  set f : ℕ × ℕ → ℕ := fun p => p.2 - p.1
  have hinj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at hp hq
    dsimp only [f] at heq
    set d := p.2 - p.1
    have hd : 0 < d := by omega
    have hne : d ≠ Δ := hp.2.2
    have hp2 : p.1 + d = p.2 := by omega
    have hq2 : q.1 + d = q.2 := by omega
    have hp1A := hT p.1 hp.1.1
    have hp2A := hT p.2 hp.1.2
    have hq1A := hT q.1 hq.1.1
    have hq2A := hT q.2 hq.1.2
    rw [← hp2] at hp2A
    rw [← hq2] at hq2A
    have hfst : p.1 = q.1 :=
      c7_toy_b2_two_Xd_diff_unique A hB Δ d p.1 q.1 hΔ hd hne
        hp1A.1 hp1A.2 hp2A.1 hp2A.2 hq1A.1 hq1A.2 hq2A.1 hq2A.2
    exact Prod.ext hfst (by omega)
  have hsub : P.image f ⊆ Finset.Icc 1 N := by
    intro d hd
    simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_product] at hd
    rcases hd with ⟨p, ⟨⟨_, hp2⟩, hlt, _⟩, rfl⟩
    have hp2N : p.2 ≤ N := hTN p.2 hp2
    simp only [Finset.mem_Icc, f]
    omega
  calc
    ∑ p ∈ P, (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
      = ∑ d ∈ P.image f, (1 : ℝ) / (d : ℝ) := by
          symm
          exact Finset.sum_image (fun p hp q hq heq => hinj hp hq heq)
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _
          positivity
    _ = c2_harm N := rfl

lemma c8_b2_two_three_ap_card_le_two (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (Δ : ℕ) (hΔ : 0 < Δ) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ∈ A ∧ a + Δ ∈ A ∧ a + 2 * Δ ∈ A) :
    S.card ≤ 2 := by
  by_contra hcard
  have hS1 : S.Nonempty := Finset.card_pos.mp (by omega)
  set a₁ := S.min' hS1
  have ha₁ : a₁ ∈ S := Finset.min'_mem S hS1
  set S' := S.erase a₁
  have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem ha₁
  have hS2 : S'.Nonempty := Finset.card_pos.mp (by omega)
  set a₂ := S'.min' hS2
  have ha₂' : a₂ ∈ S' := Finset.min'_mem S' hS2
  have ha₂ : a₂ ∈ S := Finset.mem_of_mem_erase ha₂'
  have ha₁₂ : a₁ < a₂ :=
    lt_of_le_of_ne (Finset.min'_le S a₂ ha₂) (Ne.symm (Finset.ne_of_mem_erase ha₂'))
  set S'' := S'.erase a₂
  have hS''card : S''.card = S'.card - 1 := Finset.card_erase_of_mem ha₂'
  have hS3 : S''.Nonempty := Finset.card_pos.mp (by omega)
  set a₃ := S''.min' hS3
  have ha₃'' : a₃ ∈ S'' := Finset.min'_mem S'' hS3
  have ha₃' : a₃ ∈ S' := Finset.mem_of_mem_erase ha₃''
  have ha₃ : a₃ ∈ S := Finset.mem_of_mem_erase ha₃'
  have ha₂₃ : a₂ < a₃ :=
    lt_of_le_of_ne (Finset.min'_le S' a₃ ha₃') (Ne.symm (Finset.ne_of_mem_erase ha₃''))
  set y := if a₂ = a₁ + Δ then a₃ else a₂
  have hy : y ∈ S := by
    dsimp only [y]; split_ifs <;> assumption
  have hlt : a₁ < y := by
    dsimp only [y]; split_ifs <;> omega
  have hne : y - a₁ ≠ Δ := by
    dsimp only [y]; split_ifs <;> omega
  obtain ⟨ha1A, ha1Δ, ha12Δ⟩ := hS a₁ ha₁
  obtain ⟨hyA, hyΔ, hy2Δ⟩ := hS y hy
  have heq := c7_toy_b2_two_Xd_diff_unique A hB Δ (y - a₁) a₁ (a₁ + Δ) hΔ (by omega) hne
    ha1A ha1Δ
    ((show y = a₁ + (y - a₁) by omega) ▸ hyA)
    ((show y + Δ = a₁ + (y - a₁) + Δ by omega) ▸ hyΔ)
    ha1Δ
    ((show a₁ + 2 * Δ = a₁ + Δ + Δ by omega) ▸ ha12Δ)
    ((show y + Δ = a₁ + Δ + (y - a₁) by omega) ▸ hyΔ)
    ((show y + 2 * Δ = a₁ + Δ + (y - a₁) + Δ by omega) ▸ hy2Δ)
  omega

lemma c8_b2_two_Xd_full_recip_sum_le (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (Δ N : ℕ) (hΔ : 0 < Δ) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x ∈ A ∧ x + Δ ∈ A) (hTN : ∀ x ∈ T, x ≤ N) :
    ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ≤
      c2_harm N + (2 : ℝ) / (Δ : ℝ) := by
  let P := (T ×ˢ T).filter (fun p => p.1 < p.2)
  have hsplit : ∑ p ∈ P, (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) =
      ∑ p ∈ P.filter (fun p => p.2 - p.1 ≠ Δ), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) +
      ∑ p ∈ P.filter (fun p => ¬ p.2 - p.1 ≠ Δ), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p.2 - p.1 ≠ Δ) _).symm
  rw [hsplit]
  have h1_eq : P.filter (fun p => p.2 - p.1 ≠ Δ) =
      (T ×ˢ T).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≠ Δ) := by
    simp only [P, Finset.filter_filter]
  have h1 : ∑ p ∈ P.filter (fun p => p.2 - p.1 ≠ Δ), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ≤
      c2_harm N := by
    rw [h1_eq]
    exact c7_toy_b2_two_Xd_recip_diff_sum_le A hB Δ N hΔ T hT hTN
  let Q := P.filter (fun p => ¬ p.2 - p.1 ≠ Δ)
  have hQ_sum : ∑ p ∈ Q, (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) = (Q.card : ℝ) / (Δ : ℝ) := by
    have hconst : ∑ p ∈ Q, (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) = ∑ _p ∈ Q, (1 : ℝ) / (Δ : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Q, Finset.mem_filter, not_not] at hp
      rw [hp.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hQ_card : Q.card ≤ 2 := by
    let S := T.filter (fun a => a + Δ ∈ T)
    have hleS : Q.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Q, P, S, Finset.mem_filter, Finset.mem_product, not_not] at hp ⊢
        obtain ⟨⟨⟨hp1, hp2⟩, hlt⟩, hdiff⟩ := hp
        have heq : p.1 + Δ = p.2 := by omega
        exact ⟨hp1, heq.symm ▸ hp2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Q, P, Finset.mem_filter, not_not] at hp₁ hp₂
        exact Prod.ext heq (by omega)
    have hS_le : S.card ≤ 2 := by
      refine c8_b2_two_three_ap_card_le_two A hB Δ hΔ S fun a ha => ?_
      simp only [S, Finset.mem_filter] at ha
      obtain ⟨haA, haΔA⟩ := hT a ha.1
      obtain ⟨_, ha2ΔA⟩ := hT (a + Δ) ha.2
      refine ⟨haA, haΔA, ?_⟩
      have heq : a + 2 * Δ = a + Δ + Δ := by omega
      rw [heq]; exact ha2ΔA
    exact le_trans hleS hS_le
  have h2 : ∑ p ∈ Q, (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) ≤ (2 : ℝ) / (Δ : ℝ) := by
    rw [hQ_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hQ_card) (by positivity)
  exact add_le_add h1 h2

lemma c8_b2_two_three_sum_pairs_absurd (A : Set ℕ) (hB : Erdos158.B2 2 A) (n : ℕ)
    (p₀ p₁ p₂ : ℕ × ℕ)
    (hp₀ : p₀.1 ∈ A ∧ p₀.2 ∈ A ∧ p₀.1 ≤ p₀.2 ∧ p₀.1 + p₀.2 = n)
    (hp₁ : p₁.1 ∈ A ∧ p₁.2 ∈ A ∧ p₁.1 ≤ p₁.2 ∧ p₁.1 + p₁.2 = n)
    (hp₂ : p₂.1 ∈ A ∧ p₂.2 ∈ A ∧ p₂.1 ≤ p₂.2 ∧ p₂.1 + p₂.2 = n)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) : False := by
  have hle : ({p₀, p₁, p₂} : Finset (ℕ × ℕ)).card ≤ 2 := by
    have hsub : (({p₀, p₁, p₂} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆
        {x : ℕ × ℕ | x.1 + x.2 = n ∧ x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A} := by
      intro p hp
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨hp₀.2.2.2, hp₀.2.2.1, hp₀.1, hp₀.2.1⟩
      · exact ⟨hp₁.2.2.2, hp₁.2.2.1, hp₁.1, hp₁.2.1⟩
      · exact ⟨hp₂.2.2.2, hp₂.2.2.1, hp₂.1, hp₂.2.1⟩
    have henc := le_trans (Set.encard_le_encard hsub) (hB n)
    rw [Set.encard_coe_eq_coe_finsetCard] at henc
    exact_mod_cast henc
  have hcard : ({p₀, p₁, p₂} : Finset (ℕ × ℕ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact h12
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
  omega

lemma c8_b2_two_shift_second_moment_le (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (T F : Finset ℕ) (N : ℕ) (hTF : T ⊆ F) (hFA : ∀ x ∈ F, x ∈ A) (hFN : ∀ x ∈ F, x ≤ N) :
    ∑ Δ ∈ Finset.Icc 1 N,
      ((T.filter (fun a => a + Δ ∈ F)).card * ((T.filter (fun a => a + Δ ∈ F)).card - 1) +
       (T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card * ((T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card - 1)) ≤
      2 * T.card * F.card := by
  let Tp : ℕ → Finset ℕ := fun Δ => T.filter (fun a => a + Δ ∈ F)
  let Tm : ℕ → Finset ℕ := fun Δ => T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)
  have hoff : ∀ S : Finset ℕ, S.card * (S.card - 1) = S.offDiag.card := by
    intro S
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  change ∑ Δ ∈ Finset.Icc 1 N, ((Tp Δ).card * ((Tp Δ).card - 1) + (Tm Δ).card * ((Tm Δ).card - 1)) ≤ _
  have hrew : ∑ Δ ∈ Finset.Icc 1 N, ((Tp Δ).card * ((Tp Δ).card - 1) + (Tm Δ).card * ((Tm Δ).card - 1)) =
      ((Finset.Icc 1 N).sigma (fun Δ => (Tp Δ).offDiag)).card +
      ((Finset.Icc 1 N).sigma (fun Δ => (Tm Δ).offDiag)).card := by
    rw [Finset.sum_add_distrib, Finset.card_sigma, Finset.card_sigma]
    congr 1
    · exact Finset.sum_congr rfl fun Δ _ => hoff (Tp Δ)
    · exact Finset.sum_congr rfl fun Δ _ => hoff (Tm Δ)
  rw [hrew]
  let Bp : ℕ × ℕ → Finset ℕ := fun p => T.filter (fun b => b ≠ p.1 ∧ b < p.2 ∧ p.1 + (p.2 - b) ∈ F)
  let Bm : ℕ × ℕ → Finset ℕ := fun p => T.filter (fun b => b ≠ p.1 ∧ p.2 < b ∧ b - p.2 ≤ p.1 ∧ p.1 - (b - p.2) ∈ F)
  have hpos_bij : ((Finset.Icc 1 N).sigma (fun Δ => (Tp Δ).offDiag)).card =
      ((T ×ˢ F).sigma Bp).card := by
    refine Finset.card_bij (fun x _ => ⟨(x.2.1, x.2.2 + x.1), x.2.2⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_offDiag, Finset.mem_product,
        Tp, Bp, Finset.mem_filter] at hx ⊢
      obtain ⟨⟨h1, _⟩, ⟨haT, haΔ⟩, ⟨hbT, hbΔ⟩, hne⟩ := hx
      refine ⟨⟨haT, hbΔ⟩, hbT, Ne.symm hne, by omega, ?_⟩
      have h : x.2.1 + (x.2.2 + x.1 - x.2.2) = x.2.1 + x.1 := by omega
      rw [h]; exact haΔ
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      obtain ⟨⟨ha, hy⟩, hb⟩ := heq
      have hΔ : x₁.1 = x₂.1 := by omega
      exact Sigma.ext hΔ (heq_of_eq (Prod.ext ha hb))
    · rintro ⟨⟨a, y⟩, b⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_product, Bp, Finset.mem_filter] at hz
      obtain ⟨⟨haT, hyF⟩, hbT, hba, hby, hsumF⟩ := hz
      have hyN := hFN y hyF
      refine ⟨⟨y - b, (a, b)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_offDiag, Tp, Finset.mem_filter]
        refine ⟨⟨by omega, by omega⟩, ⟨haT, hsumF⟩, ⟨hbT, ?_⟩, Ne.symm hba⟩
        have h : b + (y - b) = y := by omega
        rw [h]; exact hyF
      · dsimp only
        have h : b + (y - b) = y := by omega
        rw [h]
  have hneg_bij : ((Finset.Icc 1 N).sigma (fun Δ => (Tm Δ).offDiag)).card =
      ((T ×ˢ F).sigma Bm).card := by
    refine Finset.card_bij (fun x _ => ⟨(x.2.1, x.2.2 - x.1), x.2.2⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_offDiag, Finset.mem_product,
        Tm, Bm, Finset.mem_filter] at hx ⊢
      obtain ⟨⟨h1, _⟩, ⟨haT, hΔa, haΔ⟩, ⟨hbT, hΔb, hbΔ⟩, hne⟩ := hx
      refine ⟨⟨haT, hbΔ⟩, hbT, Ne.symm hne, by omega, by omega, ?_⟩
      have h : x.2.1 - (x.2.2 - (x.2.2 - x.1)) = x.2.1 - x.1 := by omega
      rw [h]; exact haΔ
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_offDiag, Tm, Finset.mem_filter] at hx₁ hx₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      obtain ⟨⟨ha, hy⟩, hb⟩ := heq
      have hΔ : x₁.1 = x₂.1 := by omega
      exact Sigma.ext hΔ (heq_of_eq (Prod.ext ha hb))
    · rintro ⟨⟨a, y⟩, b⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_product, Bm, Finset.mem_filter] at hz
      obtain ⟨⟨haT, hyF⟩, hbT, hba, hyb, hle, hsubF⟩ := hz
      have hbN := hFN b (hTF hbT)
      refine ⟨⟨b - y, (a, b)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_offDiag, Tm, Finset.mem_filter]
        refine ⟨⟨by omega, by omega⟩, ⟨haT, hle, hsubF⟩, ⟨hbT, by omega, ?_⟩, Ne.symm hba⟩
        have h : b - (b - y) = y := by omega
        rw [h]; exact hyF
      · dsimp only
        have h : b - (b - y) = y := by omega
        rw [h]
  rw [hpos_bij, hneg_bij, Finset.card_sigma, Finset.card_sigma, ← Finset.sum_add_distrib]
  calc ∑ p ∈ T ×ˢ F, ((Bp p).card + (Bm p).card)
      ≤ ∑ _p ∈ T ×ˢ F, 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [Finset.mem_product] at hp
        have hdisj : Disjoint (Bp p) (Bm p) := by
          rw [Finset.disjoint_left]
          intro b hbp hbm
          simp only [Bp, Bm, Finset.mem_filter] at hbp hbm
          omega
        rw [← Finset.card_union_of_disjoint hdisj]
        let U := Bp p ∪ Bm p
        change U.card ≤ 2
        by_contra hgt
        have hU1 : U.Nonempty := Finset.card_pos.mp (by omega)
        set b₁ := U.min' hU1
        have hb₁ : b₁ ∈ U := Finset.min'_mem U hU1
        set U' := U.erase b₁
        have hU'c : U'.card = U.card - 1 := Finset.card_erase_of_mem hb₁
        have hU2 : U'.Nonempty := Finset.card_pos.mp (by omega)
        set b₂ := U'.min' hU2
        have hb₂' : b₂ ∈ U' := Finset.min'_mem U' hU2
        have hb₂ : b₂ ∈ U := Finset.mem_of_mem_erase hb₂'
        have hb₁₂ : b₁ < b₂ :=
          lt_of_le_of_ne (Finset.min'_le U b₂ hb₂) (Ne.symm (Finset.ne_of_mem_erase hb₂'))
        set U'' := U'.erase b₂
        have hU''c : U''.card = U'.card - 1 := Finset.card_erase_of_mem hb₂'
        have hU3 : U''.Nonempty := Finset.card_pos.mp (by omega)
        set b₃ := U''.min' hU3
        have hb₃'' : b₃ ∈ U'' := Finset.min'_mem U'' hU3
        have hb₃' : b₃ ∈ U' := Finset.mem_of_mem_erase hb₃''
        have hb₃ : b₃ ∈ U := Finset.mem_of_mem_erase hb₃'
        have hb₂₃ : b₂ < b₃ :=
          lt_of_le_of_ne (Finset.min'_le U' b₃ hb₃') (Ne.symm (Finset.ne_of_mem_erase hb₃''))
        set b' := if b₁ + b₂ = p.1 + p.2 then b₃ else b₂
        have hb' : b' ∈ U := by dsimp only [b']; split_ifs <;> assumption
        have hlt_b : b₁ < b' := by dsimp only [b']; split_ifs <;> omega
        have hsum_ne : b₁ + b' ≠ p.1 + p.2 := by dsimp only [b']; split_ifs <;> omega
        have hprop : ∀ b ∈ U, b ∈ A ∧ p.1 + p.2 - b ∈ A ∧ b ≤ p.1 + p.2 ∧
            b ≠ p.1 ∧ p.1 + p.2 - b ≠ p.1 := by
          intro b hb
          simp only [U, Finset.mem_union, Bp, Bm, Finset.mem_filter] at hb
          rcases hb with ⟨hbT, hba, hby, hxF⟩ | ⟨hbT, hba, hyb, hle, hxF⟩
          · refine ⟨hFA b (hTF hbT), ?_, by omega, hba, by omega⟩
            have h : p.1 + p.2 - b = p.1 + (p.2 - b) := by omega
            rw [h]; exact hFA _ hxF
          · refine ⟨hFA b (hTF hbT), ?_, by omega, hba, by omega⟩
            have h : p.1 + p.2 - b = p.1 - (b - p.2) := by omega
            rw [h]; exact hFA _ hxF
        obtain ⟨hb1A, hx1A, hle1, hne1a, hnex1a⟩ := hprop b₁ hb₁
        obtain ⟨hb'A, hx'A, hle', hne'a, hnex'a⟩ := hprop b' hb'
        have hp1A : p.1 ∈ A := hFA p.1 (hTF hp.1)
        have hp2A : p.2 ∈ A := hFA p.2 hp.2
        have hmin_mem : ∀ x y : ℕ, x ∈ A → y ∈ A → min x y ∈ A ∧ max x y ∈ A := by
          intro x y hx hy
          rcases le_total x y with h | h
          · rw [min_eq_left h, max_eq_right h]; exact ⟨hx, hy⟩
          · rw [min_eq_right h, max_eq_left h]; exact ⟨hy, hx⟩
        obtain ⟨h0min, h0max⟩ := hmin_mem p.1 p.2 hp1A hp2A
        obtain ⟨h1min, h1max⟩ := hmin_mem b₁ (p.1 + p.2 - b₁) hb1A hx1A
        obtain ⟨h2min, h2max⟩ := hmin_mem b' (p.1 + p.2 - b') hb'A hx'A
        refine c8_b2_two_three_sum_pairs_absurd A hB (p.1 + p.2)
          (min p.1 p.2, max p.1 p.2)
          (min b₁ (p.1 + p.2 - b₁), max b₁ (p.1 + p.2 - b₁))
          (min b' (p.1 + p.2 - b'), max b' (p.1 + p.2 - b'))
          ⟨h0min, h0max, min_le_max, by omega⟩
          ⟨h1min, h1max, min_le_max, by omega⟩
          ⟨h2min, h2max, min_le_max, by omega⟩
          ?_ ?_ ?_
        · intro heq; simp only [Prod.mk.injEq] at heq; omega
        · intro heq; simp only [Prod.mk.injEq] at heq; omega
        · intro heq; simp only [Prod.mk.injEq] at heq; omega
    _ = 2 * T.card * F.card := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product]
        ring

lemma c8_b2_two_heavy_shift_card_le (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (T F : Finset ℕ) (N K : ℕ) (hTF : T ⊆ F) (hFA : ∀ x ∈ F, x ∈ A) (hFN : ∀ x ∈ F, x ≤ N) :
    K * (K - 1) *
      (((Finset.Icc 1 N).filter (fun Δ => K ≤ (T.filter (fun a => a + Δ ∈ F)).card)).card +
       ((Finset.Icc 1 N).filter (fun Δ => K ≤ (T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card)).card) ≤
      2 * T.card * F.card := by
  let Up := (Finset.Icc 1 N).filter (fun Δ => K ≤ (T.filter (fun a => a + Δ ∈ F)).card)
  let Um := (Finset.Icc 1 N).filter (fun Δ => K ≤ (T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card)
  have h1 : K * (K - 1) * Up.card ≤
      ∑ Δ ∈ Finset.Icc 1 N, (T.filter (fun a => a + Δ ∈ F)).card * ((T.filter (fun a => a + Δ ∈ F)).card - 1) := by
    calc K * (K - 1) * Up.card
        = ∑ _Δ ∈ Up, K * (K - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Δ ∈ Up, (T.filter (fun a => a + Δ ∈ F)).card * ((T.filter (fun a => a + Δ ∈ F)).card - 1) := by
          refine Finset.sum_le_sum fun Δ hΔ => ?_
          simp only [Up, Finset.mem_filter] at hΔ
          exact Nat.mul_le_mul hΔ.2 (Nat.sub_le_sub_right hΔ.2 1)
      _ ≤ ∑ Δ ∈ Finset.Icc 1 N, (T.filter (fun a => a + Δ ∈ F)).card * ((T.filter (fun a => a + Δ ∈ F)).card - 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2 : K * (K - 1) * Um.card ≤
      ∑ Δ ∈ Finset.Icc 1 N, (T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card * ((T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card - 1) := by
    calc K * (K - 1) * Um.card
        = ∑ _Δ ∈ Um, K * (K - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Δ ∈ Um, (T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card * ((T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card - 1) := by
          refine Finset.sum_le_sum fun Δ hΔ => ?_
          simp only [Um, Finset.mem_filter] at hΔ
          exact Nat.mul_le_mul hΔ.2 (Nat.sub_le_sub_right hΔ.2 1)
      _ ≤ ∑ Δ ∈ Finset.Icc 1 N, (T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card * ((T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card - 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 := c8_b2_two_shift_second_moment_le A hB T F N hTF hFA hFN
  rw [Finset.sum_add_distrib] at h3
  change K * (K - 1) * (Up.card + Um.card) ≤ 2 * T.card * F.card
  calc K * (K - 1) * (Up.card + Um.card)
      = K * (K - 1) * Up.card + K * (K - 1) * Um.card := Nat.mul_add _ _ _
    _ ≤ (∑ Δ ∈ Finset.Icc 1 N, (T.filter (fun a => a + Δ ∈ F)).card * ((T.filter (fun a => a + Δ ∈ F)).card - 1)) +
        (∑ Δ ∈ Finset.Icc 1 N, (T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card * ((T.filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card - 1)) :=
          Nat.add_le_add h1 h2
    _ ≤ 2 * T.card * F.card := h3

def c8_BoundedActiveShiftSupport : Prop :=
  ∀ (A : Set ℕ), A.Infinite → Erdos158.B2 2 A →
    ∀ (ε : ℝ), 0 < ε → ∀ (N₀ : ℕ),
      (∀ N ≥ N₀, ε ≤ ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) →
        ∀ (m j₁ : ℕ), 1 ≤ m →
          ∃ J M : ℕ, 1 ≤ J ∧ 1 ≤ M ∧
            (M : ℝ) * (((2 * m * (j₁ + 2 * J) : ℕ) : ℝ) + 1) < (J : ℝ) ^ 2 * (ε ^ 2 / 128) ∧
            ∀ (F : Finset ℕ) (T : ℕ → Finset ℕ),
              (∀ x : ℕ, x ∈ F ↔ x < 2 ^ (2 * m * (j₁ + 2 * J)) ∧ x ∈ A) →
              (∀ j x : ℕ, x ∈ T j ↔ 2 ^ (2 * m * j) ≤ x ∧ x < 2 ^ (2 * m * (j + 1)) ∧ x ∈ A) →
                ∑ j ∈ Finset.Ico (j₁ + J) (j₁ + 2 * J),
                  ((((Finset.Icc 1 (2 ^ (2 * m * (j₁ + 2 * J)))).filter
                        (fun Δ => 2 ≤ ((T j).filter (fun a => a + Δ ∈ F)).card)).card +
                    ((Finset.Icc 1 (2 ^ (2 * m * (j₁ + 2 * J)))).filter
                        (fun Δ => 2 ≤ ((T j).filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card)).card : ℕ) : ℝ) *
                    (c2_harm (2 ^ (2 * m * (j + 1))) + 2) / (M : ℝ) ≤
                  (1 : ℝ) / 2 *
                    ∑ j ∈ Finset.Ico (j₁ + J) (j₁ + 2 * J),
                      ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2),
                        (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)

def c8_LightShiftRecipBound : Prop :=
  ∀ (A : Set ℕ), A.Infinite → Erdos158.B2 2 A →
    ∀ (ε : ℝ), 0 < ε → ∀ (N₀ : ℕ),
      (∀ N ≥ N₀, ε ≤ ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ ((-1 : ℝ) / 2)) →
        ∀ (m j₁ : ℕ), 1 ≤ m →
          ∃ J M K : ℕ, 1 ≤ J ∧ 1 ≤ M ∧ 2 ≤ K ∧
            (M : ℝ) * (((2 * m * (j₁ + 2 * J) : ℕ) : ℝ) + 1) < (J : ℝ) ^ 2 * (ε ^ 2 / 128) ∧
            ∀ (F : Finset ℕ) (T : ℕ → Finset ℕ),
              (∀ x : ℕ, x ∈ F ↔ x < 2 ^ (2 * m * (j₁ + 2 * J)) ∧ x ∈ A) →
              (∀ j x : ℕ, x ∈ T j ↔ 2 ^ (2 * m * j) ≤ x ∧ x < 2 ^ (2 * m * (j + 1)) ∧ x ∈ A) →
                ∑ j ∈ Finset.Ico (j₁ + J) (j₁ + 2 * J),
                  ((2 * ((T j).card : ℝ) * (F.card : ℝ)) / ((K : ℝ) * ((K : ℝ) - 1)) *
                      (c2_harm (2 ^ (2 * m * (j + 1))) + 2) +
                   ∑ Δ ∈ (Finset.Icc 1 (2 ^ (2 * m * (j₁ + 2 * J)))).filter (fun Δ =>
                       2 ≤ ((T j).filter (fun a => a + Δ ∈ F)).card ∧
                       ((T j).filter (fun a => a + Δ ∈ F)).card < K),
                     ∑ p ∈ (((T j).filter (fun a => a + Δ ∈ F)) ×ˢ
                           ((T j).filter (fun a => a + Δ ∈ F))).filter (fun p => p.1 < p.2),
                       (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) +
                   ∑ Δ ∈ (Finset.Icc 1 (2 ^ (2 * m * (j₁ + 2 * J)))).filter (fun Δ =>
                       2 ≤ ((T j).filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card ∧
                       ((T j).filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)).card < K),
                     ∑ p ∈ (((T j).filter (fun a => Δ ≤ a ∧ a - Δ ∈ F)) ×ˢ
                           ((T j).filter (fun a => Δ ≤ a ∧ a - Δ ∈ F))).filter (fun p => p.1 < p.2),
                       (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)) / (M : ℝ) ≤
                  (1 : ℝ) / 2 *
                    ∑ j ∈ Finset.Ico (j₁ + J) (j₁ + 2 * J),
                      ∑ p ∈ (T j ×ˢ T j).filter (fun p => p.1 < p.2),
                        (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)

lemma c9_b2_two_ordered_sum_card_le_four (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (F : Finset ℕ) (hFA : ∀ x ∈ F, x ∈ A) (n : ℕ) :
    ((F ×ˢ F).filter (fun p => p.1 + p.2 = n)).card ≤ 4 := by
  have hle : ((F ×ˢ F).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = n)).card ≤ 2 := by
    by_contra hgt
    have hgt' : 2 < ((F ×ˢ F).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = n)).card :=
      Nat.lt_of_not_ge hgt
    obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, h01, h02, h12⟩ := Finset.two_lt_card.mp hgt'
    simp only [Finset.mem_filter, Finset.mem_product] at hp₀ hp₁ hp₂
    exact c8_b2_two_three_sum_pairs_absurd A hB n p₀ p₁ p₂
      ⟨hFA _ hp₀.1.1, hFA _ hp₀.1.2, hp₀.2.1, hp₀.2.2⟩
      ⟨hFA _ hp₁.1.1, hFA _ hp₁.1.2, hp₁.2.1, hp₁.2.2⟩
      ⟨hFA _ hp₂.1.1, hFA _ hp₂.1.2, hp₂.2.1, hp₂.2.2⟩
      h01 h02 h12
  have hgt_card : ((F ×ˢ F).filter (fun p => p.2 < p.1 ∧ p.1 + p.2 = n)).card ≤
      ((F ×ˢ F).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = n)).card := by
    refine Finset.card_le_card_of_injOn Prod.swap (fun p hp => ?_) (fun p _ q _ h => Prod.swap_injective h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, le_of_lt hp.2.1, by omega⟩
  have hsub : (F ×ˢ F).filter (fun p => p.1 + p.2 = n) ⊆
      (F ×ˢ F).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = n) ∪
      (F ×ˢ F).filter (fun p => p.2 < p.1 ∧ p.1 + p.2 = n) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases le_or_gt p.1 p.2 with h | h
    · left; exact ⟨hp.1, h, hp.2⟩
    · right; exact ⟨hp.1, h, hp.2⟩
  calc ((F ×ˢ F).filter (fun p => p.1 + p.2 = n)).card
      ≤ ((F ×ˢ F).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = n) ∪
         (F ×ˢ F).filter (fun p => p.2 < p.1 ∧ p.1 + p.2 = n)).card := Finset.card_le_card hsub
    _ ≤ ((F ×ˢ F).filter (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 = n)).card +
        ((F ×ˢ F).filter (fun p => p.2 < p.1 ∧ p.1 + p.2 = n)).card := Finset.card_union_le _ _
    _ ≤ 4 := by omega

lemma c9_sum_sq_Ico_le (N : ℕ) : 3 * ∑ j ∈ Finset.Ico 1 N, j ^ 2 ≤ N ^ 3 := by
  induction N with
  | zero =>
    have h0 : Finset.Ico 1 0 = ∅ := by decide
    rw [h0]; simp only [Finset.sum_empty, mul_zero, zero_le]
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, zero_le]
    · have h1 : 1 ≤ n := by omega
      rw [Finset.sum_Ico_succ_top h1, mul_add]
      have hexp : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
      omega

lemma c9_sum_sqrt_le (M N : ℕ) (hMN : M ≤ N) :
    3 * ∑ k ∈ Finset.Ico M N, Real.sqrt (k : ℝ) ≤
      2 * ((N : ℝ) * Real.sqrt (N : ℝ) - (M : ℝ) * Real.sqrt (M : ℝ)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, sub_self, le_refl]
  | succ n hMn ih =>
    rw [Finset.sum_Ico_succ_top hMn, mul_add]
    have hstep : 3 * Real.sqrt (n : ℝ) ≤
        2 * (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.sqrt (n : ℝ)) := by
      have hnonneg1 : 0 ≤ (2 * (n : ℝ) + 3) * Real.sqrt (n : ℝ) := by positivity
      have hnonneg2 : 0 ≤ 2 * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by positivity
      have hsq : ((2 * (n : ℝ) + 3) * Real.sqrt (n : ℝ)) ^ 2 ≤
          (2 * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hle : (2 * (n : ℝ) + 3) * Real.sqrt (n : ℝ) ≤
          2 * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
        nlinarith
      push_cast
      linarith
    linarith

lemma c9_b2_two_diff_l2_le (A : Set ℕ) (hB : Erdos158.B2 2 A) (N : ℕ) (F : Finset ℕ)
    (hFA : ∀ x ∈ F, x ∈ A) (_hFN : ∀ x ∈ F, x < N) :
    2 * ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2 ≤ 3 * F.card ^ 2 := by
  let Q := ((F ×ˢ F) ×ˢ (F ×ˢ F)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  have hQ_ub : Q.card ≤ 4 * F.card ^ 2 := by
    calc Q.card
        = ∑ q ∈ (F ×ˢ F) ×ˢ (F ×ˢ F), if q.1.1 + q.1.2 = q.2.1 + q.2.2 then 1 else 0 := by
            rw [Finset.card_filter]
      _ = ∑ p ∈ F ×ˢ F, ∑ r ∈ F ×ˢ F, if p.1 + p.2 = r.1 + r.2 then 1 else 0 := by
            rw [Finset.sum_product]
      _ = ∑ p ∈ F ×ˢ F, ((F ×ˢ F).filter (fun r => r.1 + r.2 = p.1 + p.2)).card := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun r _ => by simp only [eq_comm]
      _ ≤ ∑ _p ∈ F ×ˢ F, 4 :=
            Finset.sum_le_sum fun p _ => c9_b2_two_ordered_sum_card_le_four A hB F hFA (p.1 + p.2)
      _ = 4 * F.card ^ 2 := by
            simp only [Finset.sum_const, Finset.card_product, smul_eq_mul]; ring
  let Qeq := Q.filter (fun q => q.1.1 = q.2.1)
  let Qlt := Q.filter (fun q => q.1.1 < q.2.1)
  let Qgt := Q.filter (fun q => q.2.1 < q.1.1)
  have hdisj1 : Disjoint Qeq Qlt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Qeq, Qlt, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint (Qeq ∪ Qlt) Qgt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Qeq, Qlt, Qgt, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hsubQ : (Qeq ∪ Qlt) ∪ Qgt ⊆ Q := by
    intro q hq
    simp only [Qeq, Qlt, Qgt, Finset.mem_union, Finset.mem_filter] at hq
    rcases hq with (h | h) | h <;> exact h.1
  have hsplit : Qeq.card + Qlt.card + Qgt.card ≤ Q.card := by
    have h1 := Finset.card_le_card hsubQ
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1
    exact h1
  have hQeq : F.card ^ 2 ≤ Qeq.card := by
    have hcard : F.card ^ 2 = (F ×ˢ F).card := by rw [Finset.card_product]; ring
    rw [hcard]
    refine Finset.card_le_card_of_injOn (fun p => (p, p)) (fun p hp => ?_) (fun p _ q _ h => ?_)
    · simp only [Finset.mem_coe, Qeq, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp, hp⟩, trivial⟩, trivial⟩
    · exact (Prod.mk.inj h).1
  have hQgt : Qlt.card ≤ Qgt.card := by
    refine Finset.card_le_card_of_injOn Prod.swap (fun q hq => ?_) (fun p _ q _ h => Prod.swap_injective h)
    simp only [Finset.mem_coe, Qlt, Qgt, Q, Finset.mem_filter, Finset.mem_product, Prod.swap] at hq ⊢
    exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩
  have hQlt : ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2 ≤ Qlt.card := by
    have hfib : ∀ d ∈ Finset.Ico 1 N,
        ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2 ≤
          (Qlt.filter (fun q => q.1.1 + d = q.2.1)).card := by
      intro d hd
      rw [Finset.mem_Ico] at hd
      let D := (F ×ˢ F).filter (fun p => p.1 + d = p.2)
      have hcard : D.card ^ 2 = (D ×ˢ D).card := by rw [Finset.card_product]; ring
      rw [hcard]
      refine Finset.card_le_card_of_injOn (fun r => ((r.1.1, r.2.2), (r.1.2, r.2.1)))
        (fun r hr => ?_) (fun r₁ _ r₂ _ h => ?_)
      · simp only [Finset.mem_coe, D, Qlt, Q, Finset.mem_filter, Finset.mem_product] at hr ⊢
        refine ⟨⟨⟨⟨⟨hr.1.1.1, hr.2.1.2⟩, ⟨hr.1.1.2, hr.2.1.1⟩⟩, ?_⟩, ?_⟩, hr.1.2⟩
        · omega
        · omega
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h11, h12⟩ := Prod.mk.inj h1
        obtain ⟨h21, h22⟩ := Prod.mk.inj h2
        exact Prod.ext (Prod.ext h11 h21) (Prod.ext h22 h12)
    calc ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2
        ≤ ∑ d ∈ Finset.Ico 1 N, (Qlt.filter (fun q => q.1.1 + d = q.2.1)).card :=
            Finset.sum_le_sum hfib
      _ = ((Finset.Ico 1 N).biUnion (fun d => Qlt.filter (fun q => q.1.1 + d = q.2.1))).card := by
            symm
            refine Finset.card_biUnion fun d₁ _ d₂ _ hne => ?_
            show Disjoint _ _
            rw [Finset.disjoint_left]
            intro q h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact hne (by omega)
      _ ≤ Qlt.card := by
            refine Finset.card_le_card fun q hq => ?_
            simp only [Finset.mem_biUnion, Finset.mem_filter] at hq
            rcases hq with ⟨_, _, hq, _⟩
            exact hq
  omega

lemma c9_b2_two_prefix_le_sqrt6 (A : Set ℕ) (hB : Erdos158.B2 2 A) (N : ℕ) (F : Finset ℕ)
    (hFA : ∀ x ∈ F, x ∈ A) (hFN : ∀ x ∈ F, x < N) :
    (F.card - 1) ^ 2 ≤ 6 * (N - 1) := by
  by_cases hF : F.card ≤ 1
  · have h0 : F.card - 1 = 0 := by omega
    rw [h0]; simp only [sq, mul_zero, Nat.zero_le]
  have hF' : 1 < F.card := Nat.lt_of_not_ge hF
  have hsum_diff : 2 * ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card =
      F.card * (F.card - 1) := by
    have hbi : ((Finset.Ico 1 N).biUnion (fun d => (F ×ˢ F).filter (fun p => p.1 + d = p.2))) =
        (F ×ˢ F).filter (fun p => p.1 < p.2) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨d, ⟨hd1, _⟩, hpF, hpd⟩
        exact ⟨hpF, by omega⟩
      · rintro ⟨hpF, hlt⟩
        refine ⟨p.2 - p.1, ⟨by omega, ?_⟩, hpF, by omega⟩
        have h2 := hFN p.2 hpF.2; omega
    have hcard_lt : ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card =
        ((F ×ˢ F).filter (fun p => p.1 < p.2)).card := by
      rw [← hbi, Finset.card_biUnion]
      intro d₁ _ d₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (by omega)
    rw [hcard_lt]
    have hgt_eq : ((F ×ˢ F).filter (fun p => p.2 < p.1)).card =
        ((F ×ˢ F).filter (fun p => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => Prod.swap_injective h)
        (fun p hp => ⟨p.swap, ?_, Prod.swap_swap p⟩)
      · simp only [Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    have heq_card : ((F ×ˢ F).filter (fun p => p.1 = p.2)).card = F.card := by
      refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq h => ?_)
        (fun a ha => ⟨(a, a), ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
      · simp only [Finset.mem_filter] at hp hq
        exact Prod.ext h (by rw [← hp.2, ← hq.2, h])
      · simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha, ha⟩, trivial⟩
    have htot : ((F ×ˢ F).filter (fun p => p.1 = p.2)).card +
        ((F ×ˢ F).filter (fun p => p.1 < p.2)).card +
        ((F ×ˢ F).filter (fun p => p.2 < p.1)).card = (F ×ˢ F).card := by
      have hd1 : Disjoint ((F ×ˢ F).filter (fun p => p.1 = p.2))
          ((F ×ˢ F).filter (fun p => p.1 < p.2)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hd2 : Disjoint (((F ×ˢ F).filter (fun p => p.1 = p.2)) ∪
          ((F ×ˢ F).filter (fun p => p.1 < p.2)))
          ((F ×ˢ F).filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      congr 1; ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hp
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · left; right; exact ⟨hp, h⟩
        · left; left; exact ⟨hp, h⟩
        · right; exact ⟨hp, h⟩
    rw [heq_card, hgt_eq, Finset.card_product] at htot
    have hmul : F.card * F.card = F.card * (F.card - 1) + F.card := by
      have : F.card = (F.card - 1) + 1 := by omega
      nth_rw 2 [this]; rw [mul_add, mul_one]
    omega
  have hcs := c2_nat_sq_sum_le_card_mul_sum_sq (Finset.Ico 1 N)
    (fun d => ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card)
  rw [Nat.card_Ico] at hcs
  have hl2 := c9_b2_two_diff_l2_le A hB N F hFA hFN
  have hmain : 2 * F.card ^ 2 * (F.card - 1) ^ 2 ≤ 12 * (N - 1) * F.card ^ 2 := by
    have h1 : 2 * (F.card * (F.card - 1)) ^ 2 =
        8 * (∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card) ^ 2 := by
      rw [← hsum_diff]; ring
    have h2 : 8 * (∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card) ^ 2 ≤
        4 * (N - 1) * (2 * ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2) := by
      calc 8 * (∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card) ^ 2
          ≤ 8 * ((N - 1) * ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2) :=
            Nat.mul_le_mul_left 8 hcs
        _ = 4 * (N - 1) * (2 * ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2) := by
            ring
    have h3 : 4 * (N - 1) * (2 * ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2) ≤
        4 * (N - 1) * (3 * F.card ^ 2) := Nat.mul_le_mul_left _ hl2
    nlinarith
  have hpos : 0 < 2 * F.card ^ 2 := by positivity
  have hmain' : (2 * F.card ^ 2) * (F.card - 1) ^ 2 ≤ (2 * F.card ^ 2) * (6 * (N - 1)) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmain' hpos

lemma c9_window_sq_sum_eq_tent_diff (N : ℕ) (F : Finset ℕ) (hFN : ∀ x ∈ F, x < N) :
    F.card ^ 2 + ∑ k ∈ Finset.Ico 1 N,
      ((F.filter (· < k)).card ^ 2 + (F.filter (k ≤ ·)).card ^ 2) =
    N * F.card + 2 * ∑ d ∈ Finset.Ico 1 N, (N - d) * ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card := by
  have hsq_lt : ∀ k : ℕ, (F.filter (· < k)).card ^ 2 =
      ∑ p ∈ F ×ˢ F, if p.1 < k ∧ p.2 < k then 1 else 0 := by
    intro k
    have h1 : (F.filter (· < k)).card ^ 2 = ((F.filter (· < k)) ×ˢ (F.filter (· < k))).card := by
      rw [Finset.card_product]; ring
    have h2 : (F.filter (· < k)) ×ˢ (F.filter (· < k)) =
        (F ×ˢ F).filter (fun p => p.1 < k ∧ p.2 < k) := by
      ext p; simp only [Finset.mem_product, Finset.mem_filter]; tauto
    rw [h1, h2, Finset.card_filter]
  have hsq_ge : ∀ k : ℕ, (F.filter (k ≤ ·)).card ^ 2 =
      ∑ p ∈ F ×ˢ F, if k ≤ p.1 ∧ k ≤ p.2 then 1 else 0 := by
    intro k
    have h1 : (F.filter (k ≤ ·)).card ^ 2 = ((F.filter (k ≤ ·)) ×ˢ (F.filter (k ≤ ·))).card := by
      rw [Finset.card_product]; ring
    have h2 : (F.filter (k ≤ ·)) ×ˢ (F.filter (k ≤ ·)) =
        (F ×ˢ F).filter (fun p => k ≤ p.1 ∧ k ≤ p.2) := by
      ext p; simp only [Finset.mem_product, Finset.mem_filter]; tauto
    rw [h1, h2, Finset.card_filter]
  have hFsq : F.card ^ 2 = ∑ _p ∈ F ×ˢ F, (1 : ℕ) := by
    rw [Finset.sum_const, Finset.card_product, smul_eq_mul, mul_one]; ring
  have hlhs : F.card ^ 2 + ∑ k ∈ Finset.Ico 1 N,
        ((F.filter (· < k)).card ^ 2 + (F.filter (k ≤ ·)).card ^ 2) =
      ∑ p ∈ F ×ˢ F, (N - (max p.1 p.2 - min p.1 p.2)) := by
    rw [hFsq]
    have hsum1 : ∑ k ∈ Finset.Ico 1 N, ((F.filter (· < k)).card ^ 2 + (F.filter (k ≤ ·)).card ^ 2) =
        ∑ p ∈ F ×ˢ F, ∑ k ∈ Finset.Ico 1 N,
          ((if p.1 < k ∧ p.2 < k then 1 else 0) + (if k ≤ p.1 ∧ k ≤ p.2 then 1 else 0)) := by
      calc ∑ k ∈ Finset.Ico 1 N, ((F.filter (· < k)).card ^ 2 + (F.filter (k ≤ ·)).card ^ 2)
          = ∑ k ∈ Finset.Ico 1 N, ∑ p ∈ F ×ˢ F,
              ((if p.1 < k ∧ p.2 < k then 1 else 0) + (if k ≤ p.1 ∧ k ≤ p.2 then 1 else 0)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [hsq_lt k, hsq_ge k, ← Finset.sum_add_distrib]
        _ = _ := Finset.sum_comm
    rw [hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_product] at hp
    have h1 := hFN p.1 hp.1
    have h2 := hFN p.2 hp.2
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
    have hf1 : (Finset.Ico 1 N).filter (fun k => p.1 < k ∧ p.2 < k) = Finset.Ico (max p.1 p.2 + 1) N := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have hf2 : (Finset.Ico 1 N).filter (fun k => k ≤ p.1 ∧ k ≤ p.2) = Finset.Ico 1 (min p.1 p.2 + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hf1, hf2, Nat.card_Ico, Nat.card_Ico]
    omega
  have hd1 : Disjoint ((F ×ˢ F).filter (fun p => p.1 = p.2)) ((F ×ˢ F).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (((F ×ˢ F).filter (fun p => p.1 = p.2)) ∪ ((F ×ˢ F).filter (fun p => p.1 < p.2)))
      ((F ×ˢ F).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hunion : (((F ×ˢ F).filter (fun p => p.1 = p.2)) ∪ ((F ×ˢ F).filter (fun p => p.1 < p.2))) ∪
      ((F ×ˢ F).filter (fun p => p.2 < p.1)) = F ×ˢ F := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · left; right; exact ⟨hp, h⟩
      · left; left; exact ⟨hp, h⟩
      · right; exact ⟨hp, h⟩
  have hdiag : ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 = p.2), (N - (max p.1 p.2 - min p.1 p.2)) =
      N * F.card := by
    have hcongr : ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 = p.2), (N - (max p.1 p.2 - min p.1 p.2)) =
        ∑ _p ∈ (F ×ˢ F).filter (fun p => p.1 = p.2), N := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp; omega
    have hcard : ((F ×ˢ F).filter (fun p => p.1 = p.2)).card = F.card := by
      refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq h => ?_)
        (fun a ha => ⟨(a, a), ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
      · simp only [Finset.mem_filter] at hp hq; exact Prod.ext h (by rw [← hp.2, ← hq.2, h])
      · simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha, ha⟩, trivial⟩
    rw [hcongr, Finset.sum_const, hcard, smul_eq_mul, mul_comm]
  have hgt_eq : ∑ p ∈ (F ×ˢ F).filter (fun p => p.2 < p.1), (N - (max p.1 p.2 - min p.1 p.2)) =
      ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 < p.2), (N - (max p.1 p.2 - min p.1 p.2)) := by
    refine Finset.sum_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => Prod.swap_injective h)
      (fun p hp => ⟨p.swap, ?_, Prod.swap_swap p⟩) (fun p _ => by simp only [Prod.swap]; omega)
    · simp only [Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hlt_eq : ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 < p.2), (N - (max p.1 p.2 - min p.1 p.2)) =
      ∑ d ∈ Finset.Ico 1 N, (N - d) * ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card := by
    have hbi : ((Finset.Ico 1 N).biUnion (fun d => (F ×ˢ F).filter (fun p => p.1 + d = p.2))) =
        (F ×ˢ F).filter (fun p => p.1 < p.2) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨d, ⟨hd1, _⟩, hpF, hpd⟩; exact ⟨hpF, by omega⟩
      · rintro ⟨hpF, hlt⟩
        have h2 := hFN p.2 hpF.2
        exact ⟨p.2 - p.1, ⟨by omega, by omega⟩, hpF, by omega⟩
    rw [← hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hc : ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 + d = p.2), (N - (max p.1 p.2 - min p.1 p.2)) =
          ∑ _p ∈ (F ×ˢ F).filter (fun p => p.1 + d = p.2), (N - d) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter] at hp; omega
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro d₁ _ d₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hne (by omega)
  calc F.card ^ 2 + ∑ k ∈ Finset.Ico 1 N,
        ((F.filter (· < k)).card ^ 2 + (F.filter (k ≤ ·)).card ^ 2)
      = ∑ p ∈ F ×ˢ F, (N - (max p.1 p.2 - min p.1 p.2)) := hlhs
    _ = ∑ p ∈ (((F ×ˢ F).filter (fun p => p.1 = p.2)) ∪ ((F ×ˢ F).filter (fun p => p.1 < p.2))) ∪
          ((F ×ˢ F).filter (fun p => p.2 < p.1)), (N - (max p.1 p.2 - min p.1 p.2)) := by
            rw [hunion]
    _ = (∑ p ∈ (F ×ˢ F).filter (fun p => p.1 = p.2), (N - (max p.1 p.2 - min p.1 p.2)) +
         ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 < p.2), (N - (max p.1 p.2 - min p.1 p.2))) +
        ∑ p ∈ (F ×ˢ F).filter (fun p => p.2 < p.1), (N - (max p.1 p.2 - min p.1 p.2)) := by
            rw [Finset.sum_union hd2, Finset.sum_union hd1]
    _ = N * F.card + 2 * ∑ d ∈ Finset.Ico 1 N,
          (N - d) * ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card := by
            rw [hdiag, hgt_eq, hlt_eq]; omega

lemma c9_b2_two_tent_sq_le (A : Set ℕ) (hB : Erdos158.B2 2 A) (N : ℕ) (F : Finset ℕ)
    (hFA : ∀ x ∈ F, x ∈ A) (hFN : ∀ x ∈ F, x < N) :
    2 * (∑ d ∈ Finset.Ico 1 N, (N - d) * ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card) ^ 2 ≤
      N ^ 3 * F.card ^ 2 := by
  have hrev : ∑ d ∈ Finset.Ico 1 N, (N - d) ^ 2 = ∑ j ∈ Finset.Ico 1 N, j ^ 2 := by
    refine Finset.sum_bij (fun d _ => N - d) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ h => ?_)
      (fun j hj => ⟨N - j, ?_, ?_⟩) (fun _ _ => rfl)
    · rw [Finset.mem_Ico] at hd ⊢; omega
    · rw [Finset.mem_Ico] at hd₁ hd₂; omega
    · rw [Finset.mem_Ico] at hj ⊢; omega
    · rw [Finset.mem_Ico] at hj; omega
  have hsq_ub : 3 * ∑ d ∈ Finset.Ico 1 N, (N - d) ^ 2 ≤ N ^ 3 := by
    rw [hrev]; exact c9_sum_sq_Ico_le N
  have hl2 := c9_b2_two_diff_l2_le A hB N F hFA hFN
  have hcs_z := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 N)
    (fun d => ((N - d : ℕ) : ℤ))
    (fun d => (((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card : ℤ))
  have hcs : (∑ d ∈ Finset.Ico 1 N, (N - d) * ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card) ^ 2 ≤
      (∑ d ∈ Finset.Ico 1 N, (N - d) ^ 2) *
      (∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2) := by
    rw [← Int.ofNat_le]
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_sum] using hcs_z
  have h6 : 3 * (2 * (∑ d ∈ Finset.Ico 1 N, (N - d) * ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card) ^ 2) ≤
      3 * (N ^ 3 * F.card ^ 2) := by
    calc 3 * (2 * (∑ d ∈ Finset.Ico 1 N, (N - d) * ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card) ^ 2)
        = 6 * (∑ d ∈ Finset.Ico 1 N, (N - d) * ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card) ^ 2 := by
            ring
      _ ≤ 6 * ((∑ d ∈ Finset.Ico 1 N, (N - d) ^ 2) *
            (∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2)) :=
            Nat.mul_le_mul_left 6 hcs
      _ = (3 * ∑ d ∈ Finset.Ico 1 N, (N - d) ^ 2) *
            (2 * ∑ d ∈ Finset.Ico 1 N, ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card ^ 2) := by
            ring
      _ ≤ N ^ 3 * (3 * F.card ^ 2) := Nat.mul_le_mul hsq_ub hl2
      _ = 3 * (N ^ 3 * F.card ^ 2) := by ring
  omega

lemma c9_two_mul_sum_Ico (M N : ℕ) (hMN : M ≤ N) :
    2 * ∑ k ∈ Finset.Ico M N, k + M * (M - 1) = N * (N - 1) := by
  induction N, hMN using Nat.le_induction with
  | base => simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, zero_add]
  | succ n hMn ih =>
    rw [Finset.sum_Ico_succ_top hMn, mul_add]
    have hstep : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel]
    omega

lemma c10_window_l2_quad_absurd (L : ℝ) (hL : (11 / 5 : ℝ) ≤ L) :
    (1 / 500 : ℝ) <
      ((1081 / 1250 : ℝ) + (362064 / 390625 : ℝ)) * (L - 1 / 5000) ^ 2
        - (17904 / 15625 : ℝ) * (L - 1 / 5000) * (L + 1 / 5000)
        - (283 / 200 : ℝ) * (L + 1 / 5000) := by
  nlinarith [sq_nonneg (L - 11 / 5)]

lemma c10_window_l2_finite_step (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (M N : ℕ) (hMN : M ≤ N) (hM1 : 1 ≤ M) (F : Finset ℕ)
    (hFA : ∀ x ∈ F, x ∈ A) (hFN : ∀ x ∈ F, x < N)
    (c1 c2 : ℝ) (hc1 : 0 ≤ c1)
    (hlow : ∀ k ∈ Finset.Ico M N, c1 * Real.sqrt (k : ℝ) ≤ ((F.filter (· < k)).card : ℝ))
    (hFhi : (F.card : ℝ) ≤ c2 * Real.sqrt (N : ℝ))
    (hmid : c2 * Real.sqrt (N : ℝ) ≤ 2 * c1 * Real.sqrt (M : ℝ)) :
    ((N : ℝ) - (M : ℝ) / 2) * (F.card : ℝ) ^ 2
      + c1 ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) - (M : ℝ) * ((M : ℝ) - 1))
      - (4 / 3 : ℝ) * c1 * (F.card : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ) - (M : ℝ) * Real.sqrt (M : ℝ))
    ≤ (N : ℝ) * (F.card : ℝ) + (283 / 200 : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) * (F.card : ℝ) := by
  set S : ℝ := (F.card : ℝ)
  have hS_nn : 0 ≤ S := Nat.cast_nonneg F.card
  have hN1 : 1 ≤ N := le_trans hM1 hMN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpart : ∀ k : ℕ, ((F.filter (· < k)).card : ℝ) + ((F.filter (k ≤ ·)).card : ℝ) = S := by
    intro k
    have hcard : (F.filter (· < k)).card + (F.filter (k ≤ ·)).card = F.card := by
      have hdisj : Disjoint (F.filter (· < k)) (F.filter (k ≤ ·)) := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hlt : x < k
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, Nat.le_of_not_lt hlt⟩
    dsimp only [S]
    exact_mod_cast hcard
  set Tnat : ℕ := ∑ d ∈ Finset.Ico 1 N, (N - d) * ((F ×ˢ F).filter (fun p => p.1 + d = p.2)).card
  set T : ℝ := (Tnat : ℝ)
  have hT_nn : 0 ≤ T := Nat.cast_nonneg Tnat
  have hid_nat : F.card ^ 2 + ∑ k ∈ Finset.Ico 1 N,
      ((F.filter (· < k)).card ^ 2 + (F.filter (k ≤ ·)).card ^ 2)
      = N * F.card + 2 * Tnat := c9_window_sq_sum_eq_tent_diff N F hFN
  have hid : S ^ 2 + ∑ k ∈ Finset.Ico 1 N,
      (((F.filter (· < k)).card : ℝ) ^ 2 + ((F.filter (k ≤ ·)).card : ℝ) ^ 2)
      = (N : ℝ) * S + 2 * T := by
    have hcast : ((F.card ^ 2 + ∑ k ∈ Finset.Ico 1 N,
        ((F.filter (· < k)).card ^ 2 + (F.filter (k ≤ ·)).card ^ 2) : ℕ) : ℝ)
      = ((N * F.card + 2 * Tnat : ℕ) : ℝ) := by
      exact_mod_cast hid_nat
    simpa only [S, T, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Nat.cast_ofNat] using hcast
  have hT_sq_nat : 2 * Tnat ^ 2 ≤ N ^ 3 * F.card ^ 2 := c9_b2_two_tent_sq_le A hB N F hFA hFN
  have hT_sq : 2 * T ^ 2 ≤ (N : ℝ) ^ 3 * S ^ 2 := by
    dsimp only [T, S]
    exact_mod_cast hT_sq_nat
  have h2T : 2 * T ≤ (283 / 200 : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) * S := by
    set R : ℝ := (283 / 200 : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) * S
    have hRHS_nn : 0 ≤ R := by positivity
    have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_nn
    have hsq_le : (2 * T) ^ 2 ≤ R ^ 2 := by
      have h1 : R ^ 2 = (80089 / 40000 : ℝ) * ((N : ℝ) ^ 3 * S ^ 2) := by
        calc R ^ 2
            = (80089 / 40000 : ℝ) * ((N : ℝ) ^ 2 * (Real.sqrt (N : ℝ)) ^ 2 * S ^ 2) := by ring
          _ = (80089 / 40000 : ℝ) * ((N : ℝ) ^ 2 * (N : ℝ) * S ^ 2) := by rw [hsqN]
          _ = (80089 / 40000 : ℝ) * ((N : ℝ) ^ 3 * S ^ 2) := by ring
      rw [h1]
      have hN3S2 : 0 ≤ (N : ℝ) ^ 3 * S ^ 2 := by positivity
      nlinarith
    by_contra hlt
    have hgt : R < 2 * T := lt_of_not_ge hlt
    nlinarith
  have hsplit : ∑ k ∈ Finset.Ico 1 N,
      (((F.filter (· < k)).card : ℝ) ^ 2 + ((F.filter (k ≤ ·)).card : ℝ) ^ 2)
    = (∑ k ∈ Finset.Ico 1 M,
        (((F.filter (· < k)).card : ℝ) ^ 2 + ((F.filter (k ≤ ·)).card : ℝ) ^ 2))
      + (∑ k ∈ Finset.Ico M N,
        (((F.filter (· < k)).card : ℝ) ^ 2 + ((F.filter (k ≤ ·)).card : ℝ) ^ 2)) := by
    rw [← Finset.sum_Ico_consecutive _ hM1 hMN]
  have hlow1 : ((M : ℝ) - 1) / 2 * S ^ 2 ≤ ∑ k ∈ Finset.Ico 1 M,
      (((F.filter (· < k)).card : ℝ) ^ 2 + ((F.filter (k ≤ ·)).card : ℝ) ^ 2) := by
    have hterm : ∀ k ∈ Finset.Ico 1 M,
        S ^ 2 / 2 ≤ ((F.filter (· < k)).card : ℝ) ^ 2 + ((F.filter (k ≤ ·)).card : ℝ) ^ 2 := by
      intro k _
      have hk := hpart k
      nlinarith [sq_nonneg (((F.filter (· < k)).card : ℝ) - ((F.filter (k ≤ ·)).card : ℝ))]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
    rw [hMsub] at hsum
    linarith
  have hlow2 : ((N : ℝ) - (M : ℝ)) * S ^ 2
      + 2 * c1 ^ 2 * (∑ k ∈ Finset.Ico M N, (k : ℝ))
      - 2 * c1 * S * (∑ k ∈ Finset.Ico M N, Real.sqrt (k : ℝ))
    ≤ ∑ k ∈ Finset.Ico M N,
      (((F.filter (· < k)).card : ℝ) ^ 2 + ((F.filter (k ≤ ·)).card : ℝ) ^ 2) := by
    have hterm : ∀ k ∈ Finset.Ico M N,
        S ^ 2 + 2 * c1 ^ 2 * (k : ℝ) - 2 * c1 * S * Real.sqrt (k : ℝ)
          ≤ ((F.filter (· < k)).card : ℝ) ^ 2 + ((F.filter (k ≤ ·)).card : ℝ) ^ 2 := by
      intro k hk
      have hk_ge : M ≤ k := (Finset.mem_Ico.mp hk).1
      have hsq_mono : Real.sqrt (M : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr hk_ge)
      have ha_ge : c1 * Real.sqrt (k : ℝ) ≤ ((F.filter (· < k)).card : ℝ) := hlow k hk
      have h2y_ge : S ≤ 2 * (c1 * Real.sqrt (k : ℝ)) := by
        have h1 : 2 * c1 * Real.sqrt (M : ℝ) ≤ 2 * c1 * Real.sqrt (k : ℝ) := by
          nlinarith
        linarith
      have hpartk := hpart k
      have hsqk : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      set a : ℝ := ((F.filter (· < k)).card : ℝ)
      set y : ℝ := c1 * Real.sqrt (k : ℝ)
      have hdiff : (a ^ 2 + (S - a) ^ 2) - (y ^ 2 + (S - y) ^ 2) = 2 * (a - y) * (a + y - S) := by ring
      have hge0 : 0 ≤ 2 * (a - y) * (a + y - S) := by nlinarith
      have hy_expand : y ^ 2 + (S - y) ^ 2 = S ^ 2 + 2 * c1 ^ 2 * (k : ℝ) - 2 * c1 * S * Real.sqrt (k : ℝ) := by
        calc y ^ 2 + (S - y) ^ 2
            = S ^ 2 + 2 * (c1 ^ 2 * (Real.sqrt (k : ℝ)) ^ 2) - 2 * c1 * S * Real.sqrt (k : ℝ) := by ring
          _ = S ^ 2 + 2 * c1 ^ 2 * (k : ℝ) - 2 * c1 * S * Real.sqrt (k : ℝ) := by rw [hsqk]; ring
      have hb : ((F.filter (k ≤ ·)).card : ℝ) = S - a := by linarith
      rw [hb]
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hNMsub : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hMN
    rw [hNMsub] at hsum
    exact hsum
  have hsumk : 2 * (∑ k ∈ Finset.Ico M N, (k : ℝ))
      = (N : ℝ) * ((N : ℝ) - 1) - (M : ℝ) * ((M : ℝ) - 1) := by
    have hnat := c9_two_mul_sum_Ico M N hMN
    have hcast : ((2 * ∑ k ∈ Finset.Ico M N, k + M * (M - 1) : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [Nat.cast_sub hM1, Nat.cast_sub hN1, Nat.cast_one] at hcast
    linarith
  have hsqrt := c9_sum_sqrt_le M N hMN
  have hsqrt_mul : 2 * c1 * S * (∑ k ∈ Finset.Ico M N, Real.sqrt (k : ℝ))
      ≤ (4 / 3 : ℝ) * c1 * S * ((N : ℝ) * Real.sqrt (N : ℝ) - (M : ℝ) * Real.sqrt (M : ℝ)) := by
    have hcs : 0 ≤ c1 * S := mul_nonneg hc1 hS_nn
    nlinarith
  have hS2_nn : 0 ≤ S ^ 2 := sq_nonneg S
  have hcomb : ((N : ℝ) - (M : ℝ) / 2) * S ^ 2 + S ^ 2 / 2
      = S ^ 2 + ((M : ℝ) - 1) / 2 * S ^ 2 + ((N : ℝ) - (M : ℝ)) * S ^ 2 := by ring
  have hmulk : 2 * c1 ^ 2 * (∑ k ∈ Finset.Ico M N, (k : ℝ))
      = c1 ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) - (M : ℝ) * ((M : ℝ) - 1)) := by
    calc 2 * c1 ^ 2 * (∑ k ∈ Finset.Ico M N, (k : ℝ))
        = c1 ^ 2 * (2 * (∑ k ∈ Finset.Ico M N, (k : ℝ))) := by ring
      _ = c1 ^ 2 * ((N : ℝ) * ((N : ℝ) - 1) - (M : ℝ) * ((M : ℝ) - 1)) := by rw [hsumk]
  linarith

lemma c10_b2_two_neg_shift_recip_sum_le (A : Set ℕ) (hB : Erdos158.B2 2 A)
    (Δ N : ℕ) (hΔ : 0 < Δ) (T : Finset ℕ)
    (hT : ∀ x ∈ T, x ∈ A ∧ Δ ≤ x ∧ x - Δ ∈ A) (hTN : ∀ x ∈ T, x ≤ N) :
    ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
      ≤ c2_harm N + (2 : ℝ) / (Δ : ℝ) := by
  set S : Finset ℕ := T.image (fun x => x - Δ)
  have hS : ∀ y ∈ S, y ∈ A ∧ y + Δ ∈ A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxT, rfl⟩
    rcases hT x hxT with ⟨hxA, hΔx, hsubA⟩
    exact ⟨hsubA, by simpa only [Nat.sub_add_cancel hΔx] using hxA⟩
  have hSN : ∀ y ∈ S, y ≤ N := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxT, rfl⟩
    exact le_trans (Nat.sub_le x Δ) (hTN x hxT)
  have hsum_eq :
      ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2), (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
      = ∑ q ∈ (S ×ˢ S).filter (fun q => q.1 < q.2), (1 : ℝ) / ((q.2 - q.1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun p _ => (p.1 - Δ, p.2 - Δ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨hp1, hp2⟩, hlt⟩
      have h1 := (hT p.1 hp1).2.1
      have h2 := (hT p.2 hp2).2.1
      refine ⟨⟨Finset.mem_image.mpr ⟨p.1, hp1, rfl⟩, Finset.mem_image.mpr ⟨p.2, hp2, rfl⟩⟩, ?_⟩
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have h11 := (hT p₁.1 hp₁.1.1).2.1
      have h12 := (hT p₁.2 hp₁.1.2).2.1
      have h21 := (hT p₂.1 hp₂.1.1).2.1
      have h22 := (hT p₂.2 hp₂.1.2).2.1
      have heq1 : p₁.1 - Δ = p₂.1 - Δ := congrArg Prod.fst heq
      have heq2 : p₁.2 - Δ = p₂.2 - Δ := congrArg Prod.snd heq
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      rcases hq with ⟨⟨hq1, hq2⟩, hlt⟩
      rcases Finset.mem_image.mp hq1 with ⟨x₁, hx₁, hx₁eq⟩
      rcases Finset.mem_image.mp hq2 with ⟨x₂, hx₂, hx₂eq⟩
      have h1 := (hT x₁ hx₁).2.1
      have h2 := (hT x₂ hx₂).2.1
      refine ⟨(x₁, x₂), ?_, Prod.ext hx₁eq hx₂eq⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx₁, hx₂⟩, by omega⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      have h1 := (hT p.1 hp.1.1).2.1
      have h2 := (hT p.2 hp.1.2).2.1
      have hsub : (p.2 - Δ) - (p.1 - Δ) = p.2 - p.1 := by omega
      rw [hsub]
  rw [hsum_eq]
  exact c8_b2_two_Xd_full_recip_sum_le A hB Δ N hΔ S hS hSN

lemma c10_global_shift_cover_recip_le {ι : Type*} (I : Finset ι) (T : ι → Finset ℕ)
    (A : Set ℕ) (hB : Erdos158.B2 2 A) (F U : Finset ℕ) (N k : ℕ)
    (hN1 : 1 ≤ N)
    (hTF : ∀ i ∈ I, T i ⊆ F) (hdisj : (I : Set ι).PairwiseDisjoint T)
    (hFA : ∀ x ∈ F, x ∈ A) (hFN : ∀ x ∈ F, x ≤ N)
    (hUpos : ∀ Δ ∈ U, 0 < Δ) :
    (k : ℝ) * ∑ i ∈ I, ∑ p ∈ (T i ×ˢ T i).filter (fun p =>
        p.1 < p.2 ∧
        k ≤ (U.filter (fun Δ => p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F)).card
          + (U.filter (fun Δ => Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F)).card),
        (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
      ≤ 6 * (U.card : ℝ) * c2_harm N := by
  have hharm1 : (1 : ℝ) ≤ c2_harm N := by
    have h1 : c2_harm 1 ≤ c2_harm N := c2_harm_mono hN1
    have hval : c2_harm 1 = 1 := by
      unfold c2_harm
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
    linarith only [h1, hval]
  have hstep_i : ∀ i ∈ I,
      (k : ℝ) * ∑ p ∈ (T i ×ˢ T i).filter (fun p =>
          p.1 < p.2 ∧
          k ≤ (U.filter (fun Δ => p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F)).card
            + (U.filter (fun Δ => Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F)).card),
          (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
      ≤ ∑ Δ ∈ U,
          (∑ p ∈ ((T i).filter (fun x => x + Δ ∈ F) ×ˢ (T i).filter (fun x => x + Δ ∈ F)).filter (fun p => p.1 < p.2),
            (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
          + ∑ p ∈ ((T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F) ×ˢ (T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F)).filter (fun p => p.1 < p.2),
            (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)) := by
    intro i _hi
    rw [Finset.mul_sum]
    have h1 :
        ∑ p ∈ (T i ×ˢ T i).filter (fun p =>
            p.1 < p.2 ∧
            k ≤ (U.filter (fun Δ => p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F)).card
              + (U.filter (fun Δ => Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F)).card),
            (k : ℝ) * ((1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ))
        ≤ ∑ p ∈ (T i ×ˢ T i).filter (fun p => p.1 < p.2),
            ∑ Δ ∈ U,
              ((if p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F then (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) else 0)
               + (if Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F then (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) else 0)) := by
      have hterm : ∀ p ∈ (T i ×ˢ T i).filter (fun p =>
            p.1 < p.2 ∧
            k ≤ (U.filter (fun Δ => p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F)).card
              + (U.filter (fun Δ => Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F)).card),
          (k : ℝ) * ((1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ))
          ≤ ∑ Δ ∈ U,
              ((if p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F then (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) else 0)
               + (if Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F then (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ) else 0)) := by
        intro p hp
        have hk_le : k ≤ (U.filter (fun Δ => p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F)).card
            + (U.filter (fun Δ => Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F)).card :=
          (Finset.mem_filter.mp hp).2.2
        have hk_real : (k : ℝ) ≤ ((U.filter (fun Δ => p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F)).card : ℝ)
            + ((U.filter (fun Δ => Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F)).card : ℝ) := by
          exact_mod_cast hk_le
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right hk_real (by positivity)
      have hsub : (T i ×ˢ T i).filter (fun p =>
            p.1 < p.2 ∧
            k ≤ (U.filter (fun Δ => p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F)).card
              + (U.filter (fun Δ => Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F)).card)
          ⊆ (T i ×ˢ T i).filter (fun p => p.1 < p.2) := by
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.1⟩
      exact le_trans (Finset.sum_le_sum hterm)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
          Finset.sum_nonneg fun Δ _ => add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)))
    refine le_trans h1 ?_
    rw [Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl fun Δ _ => ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hlt⟩, hΔ1, h1F, h2F⟩
        exact ⟨⟨⟨h1, hΔ1, h1F⟩, ⟨h2, le_trans hΔ1 (le_of_lt hlt), h2F⟩⟩, hlt⟩
      · rintro ⟨⟨⟨h1, hΔ1, h1F⟩, ⟨h2, _, h2F⟩⟩, hlt⟩
        exact ⟨⟨⟨h1, h2⟩, hlt⟩, hΔ1, h1F, h2F⟩
  have hsum_I :
      (k : ℝ) * ∑ i ∈ I, ∑ p ∈ (T i ×ˢ T i).filter (fun p =>
          p.1 < p.2 ∧
          k ≤ (U.filter (fun Δ => p.1 + Δ ∈ F ∧ p.2 + Δ ∈ F)).card
            + (U.filter (fun Δ => Δ ≤ p.1 ∧ p.1 - Δ ∈ F ∧ p.2 - Δ ∈ F)).card),
          (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
      ≤ ∑ Δ ∈ U,
          ((∑ i ∈ I, ∑ p ∈ ((T i).filter (fun x => x + Δ ∈ F) ×ˢ (T i).filter (fun x => x + Δ ∈ F)).filter (fun p => p.1 < p.2),
              (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ))
           + (∑ i ∈ I, ∑ p ∈ ((T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F) ×ˢ (T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F)).filter (fun p => p.1 < p.2),
              (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ))) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ i ∈ I, ∑ Δ ∈ U,
              (∑ p ∈ ((T i).filter (fun x => x + Δ ∈ F) ×ˢ (T i).filter (fun x => x + Δ ∈ F)).filter (fun p => p.1 < p.2),
                (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
              + ∑ p ∈ ((T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F) ×ˢ (T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F)).filter (fun p => p.1 < p.2),
                (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)) := Finset.sum_le_sum hstep_i
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun Δ _ => Finset.sum_add_distrib
  refine le_trans hsum_I ?_
  have hper_Δ : ∀ Δ ∈ U,
      (∑ i ∈ I, ∑ p ∈ ((T i).filter (fun x => x + Δ ∈ F) ×ˢ (T i).filter (fun x => x + Δ ∈ F)).filter (fun p => p.1 < p.2),
          (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ))
      + (∑ i ∈ I, ∑ p ∈ ((T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F) ×ˢ (T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F)).filter (fun p => p.1 < p.2),
          (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ))
      ≤ 6 * c2_harm N := by
    intro Δ hΔU
    have hΔpos : 0 < Δ := hUpos Δ hΔU
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔpos
    have h2div : (2 : ℝ) / (Δ : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Δ : ℝ))]
      linarith only [hΔ1]
    have hpos_part :
        ∑ i ∈ I, ∑ p ∈ ((T i).filter (fun x => x + Δ ∈ F) ×ˢ (T i).filter (fun x => x + Δ ∈ F)).filter (fun p => p.1 < p.2),
            (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
        ≤ c2_harm N + (2 : ℝ) / (Δ : ℝ) := by
      have hdisj' : (I : Set ι).PairwiseDisjoint (fun i => (T i).filter (fun x => x + Δ ∈ F)) := by
        intro i hi j hj hij
        exact (hdisj hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsub' : ∀ i ∈ I, (T i).filter (fun x => x + Δ ∈ F) ⊆ F.filter (fun x => x + Δ ∈ F) :=
        fun i hi => Finset.filter_subset_filter _ (hTF i hi)
      refine le_trans (c6_sum_disjoint_blocks_recip_le I _ (F.filter (fun x => x + Δ ∈ F)) hsub' hdisj') ?_
      exact c8_b2_two_Xd_full_recip_sum_le A hB Δ N hΔpos (F.filter (fun x => x + Δ ∈ F))
        (fun x hx => ⟨hFA x (Finset.mem_filter.mp hx).1, hFA (x + Δ) (Finset.mem_filter.mp hx).2⟩)
        (fun x hx => hFN x (Finset.mem_filter.mp hx).1)
    have hneg_part :
        ∑ i ∈ I, ∑ p ∈ ((T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F) ×ˢ (T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F)).filter (fun p => p.1 < p.2),
            (1 : ℝ) / ((p.2 - p.1 : ℕ) : ℝ)
        ≤ c2_harm N + (2 : ℝ) / (Δ : ℝ) := by
      have hdisj' : (I : Set ι).PairwiseDisjoint (fun i => (T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F)) := by
        intro i hi j hj hij
        exact (hdisj hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsub' : ∀ i ∈ I, (T i).filter (fun x => Δ ≤ x ∧ x - Δ ∈ F) ⊆ F.filter (fun x => Δ ≤ x ∧ x - Δ ∈ F) :=
        fun i hi => Finset.filter_subset_filter _ (hTF i hi)
      refine le_trans (c6_sum_disjoint_blocks_recip_le I _ (F.filter (fun x => Δ ≤ x ∧ x - Δ ∈ F)) hsub' hdisj') ?_
      exact c10_b2_two_neg_shift_recip_sum_le A hB Δ N hΔpos (F.filter (fun x => Δ ≤ x ∧ x - Δ ∈ F))
        (fun x hx => ⟨hFA x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1,
                      hFA (x - Δ) (Finset.mem_filter.mp hx).2.2⟩)
        (fun x hx => hFN x (Finset.mem_filter.mp hx).1)
    linarith only [hpos_part, hneg_part, h2div, hharm1]
  have htot := Finset.sum_le_sum hper_Δ
  rw [Finset.sum_const, nsmul_eq_mul] at htot
  linarith only [htot]
