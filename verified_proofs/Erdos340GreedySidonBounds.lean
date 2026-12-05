import Mathlib

/-!
# Erdős Problem #340 — Mian–Chowla Greedy Sidon Sequence Bounds, Forbidden-Triple Covering & Box-Volume Overshoot Framework

Standalone Mathlib-only formalization of **69 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #340 (Mian–Chowla 1944)**:

> Let $A = \{1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, \dots\}$ be the greedy Sidon sequence.
> Is $|A \cap \{1, \dots, N\}| \gg_\varepsilon N^{1/2 - \varepsilon}$ for all $\varepsilon > 0$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Exact Greedy Sidon Characterization & Mian–Chowla (1944) Cubic Bound**
   (`c3_greedySidon_strictMono`, `c5_isSidon_image`, `c5_greedy_forb_cover`,
   `c5_greedySidon_cubic_upper`, `c5_greedySidon_step_le_two_mul`, `c6_isBigO_cbrt`).
2. **Multiplicity-Freeze Obstruction & Box-Volume Overshoot Machinery**
   (`c5_toy_mult_freeze_obstruction`, `c5_lowMult_card_ge_prefix`,
   `c8_overshoot_cap_bound`, `c8_twelve_mul_le_of_cap`, `c8_forb_l_choose_bound`,
   `c9_boxVol_le_specVol2`, `c10_box_cube_bound`, `c10_box_sound`).
-/

section SidonDefs

open Function Set

variable {α : Type*} [AddCommMonoid α]

def IsSidon (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Set

theorem IsSidon.insert {A : Set α} {m : α} [IsRightCancelAdd α] [IsLeftCancelAdd α]
    (hA : IsSidon A) :
    IsSidon (A ∪ {m}) ↔ (m ∈ A ∨ ∀ᵉ (a ∈ A) (b ∈ A), m + m ≠ a + b ∧ ∀ c ∈ A, m + a ≠ b + c) := by
  by_cases h_mem : m ∈ A
  · exact ⟨fun _ ↦ .inl h_mem, fun _ ↦ by rwa [union_singleton, insert_eq_of_mem h_mem]⟩
  refine ⟨fun h ↦ .inr fun a ha b hb ↦ ⟨fun hc ↦ ?_, fun c hc h_contr ↦ ?_⟩, fun hm ↦ ?_⟩
  · exact h m (by simp) a (by simp [ha]) m (by simp) b (by simp [hb]) hc
      |>.elim (fun _ ↦ by simp_all) (fun _ ↦ by simp_all)
  · exact h m (by simp) b (by simp [hb]) a (by simp [ha]) c (by simp [hc]) h_contr
      |>.elim (fun _ ↦ by simp_all) (fun _ ↦ by simp_all)
  · intro i₁ hi₁
    rcases hi₁ with (hi₁ | hi₁)
    · intro j₁ hj₁
      rcases hj₁ with (hj₁ | hj₁)
      · intro i₂ hi₂
        rcases hi₂ with (hi₂ | hi₂)
        · intro j₂ hj₂
          rcases hj₂ with (hj₂ | hj₂)
          · exact fun h ↦ hA i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
          · simp_all
            exact fun h ↦ by cases (hm j₁ hj₁ i₁ hi₁).2 i₂ hi₂ (add_comm j₁ m ▸ h.symm)
        · simp_all
          exact fun a ha h ↦ by cases (hm i₁ hi₁ j₁ hj₁).2 a ha (add_comm i₁ m ▸ h)
      · simp_all
        refine ⟨fun b hb h ↦ .inr <| by simp_all [add_comm], fun b hb ↦ ⟨fun h ↦ ?_, ?_⟩⟩
        · cases (hm i₁ hi₁ b hb).1 h.symm
        · exact fun c hc h ↦ by cases ((hm c hc i₁ hi₁).2 b hb) h.symm
    · simp_all
      exact fun _ _ _ _ _ ↦ by simp_all [add_comm]


/-!
Maximal Sidon sets in an interval.

We follow the convention that `IsMaximalSidonSetIn A N` means `A ⊆ {1, …, N}` is Sidon and
is inclusion-maximal among subsets of `Set.Icc 1 N` with the Sidon property.
-/

/-- `IsMaximalSidonSetIn A N` means `A ⊆ {1, …, N}` is Sidon and cannot be extended within
`{1, …, N}` while remaining Sidon. -/
def IsMaximalSidonSetIn (A : Set ℕ) (N : ℕ) : Prop :=
  A ⊆ Set.Icc 1 N ∧ IsSidon A ∧
    ∀ ⦃x : ℕ⦄, x ∈ Set.Icc 1 N → x ∉ A → ¬ IsSidon (A ∪ {x})

/-- Ordered-pair characterisation of the Sidon property: `A` is Sidon iff whenever `a₁ ≤ b₁`,
`a₂ ≤ b₂` are elements of `A` with `a₁ + b₁ = a₂ + b₂`, then `a₁ = a₂` and `b₁ = b₂`. -/
theorem isSidon_iff_le [LinearOrder α] (A : Set α) :
    IsSidon A ↔
      ∀ a₁ ∈ A, ∀ b₁ ∈ A, ∀ a₂ ∈ A, ∀ b₂ ∈ A,
        a₁ ≤ b₁ → a₂ ≤ b₂ → a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro hS a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hab₁ hab₂ hsum
    rcases hS a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ hsum with h | ⟨h₁, h₂⟩
    · exact h
    · obtain rfl : a₁ = b₁ := le_antisymm hab₁ (h₂ ▸ h₁ ▸ hab₂)
      exact ⟨h₂, h₁⟩
  · intro hS i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    rcases le_total i₁ i₂ with h₁ | h₁ <;> rcases le_total j₁ j₂ with h₂ | h₂
    · exact .inl (hS i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ h₁ h₂ hsum)
    · have := hS i₁ hi₁ i₂ hi₂ j₂ hj₂ j₁ hj₁ h₁ h₂ (hsum.trans (add_comm _ _))
      exact .inr ⟨this.1, this.2⟩
    · have := hS i₂ hi₂ i₁ hi₁ j₁ hj₁ j₂ hj₂ h₁ h₂ ((add_comm _ _).trans hsum)
      exact .inr ⟨this.2, this.1⟩
    · have := hS i₂ hi₂ i₁ hi₁ j₂ hj₂ j₁ hj₁ h₁ h₂
        ((add_comm _ _).trans (hsum.trans (add_comm _ _)))
      exact .inl ⟨this.2, this.1⟩

namespace IsMaximalSidonSetIn

/-- If `A` is a maximal Sidon set in `{1, …, N}`, then `A ⊆ {1, …, N}`. -/
theorem subset {A : Set ℕ} {N : ℕ} (hA : IsMaximalSidonSetIn A N) :
    A ⊆ Set.Icc 1 N := hA.1

/-- If `A` is a maximal Sidon set in `{1, …, N}`, then `A` is Sidon. -/
theorem isSidon {A : Set ℕ} {N : ℕ} (hA : IsMaximalSidonSetIn A N) : IsSidon A := hA.2.1

/-- Maximality condition unpacked. -/
theorem maximal {A : Set ℕ} {N : ℕ} (hA : IsMaximalSidonSetIn A N) {x : ℕ}
    (hx : x ∈ Set.Icc 1 N) (hxA : x ∉ A) : ¬ IsSidon (A ∪ {x}) := hA.2.2 hx hxA

end IsMaximalSidonSetIn

end Set

namespace Finset

instance (A : Finset α) [DecidableEq α] : Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

/-- In a Sidon set, a positive difference determines its endpoints: if `a₁ - b₁ = a₂ - b₂` with
`b₁ < a₁` and `b₂ < a₂`, then `a₁ = a₂` and `b₁ = b₂`. -/
theorem IsSidon.eq_of_tsub {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [ExistsAddOfLE β] [AddLeftMono β] [Sub β] [OrderedSub β]
    {A : Finset β} (hS : IsSidon (A : Set β))
    {a₁ b₁ a₂ b₂ : β} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (hlt₁ : b₁ < a₁) (hlt₂ : b₂ < a₂) (heq : a₁ - b₁ = a₂ - b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₂ = a₂ + b₁ := by
    calc
      a₁ + b₂ = (a₁ - b₁ + b₁) + b₂ := by rw [tsub_add_cancel_of_le hlt₁.le]
      _ = (a₂ - b₂ + b₂) + b₁ := by rw [heq]; ac_rfl
      _ = a₂ + b₁ := by rw [tsub_add_cancel_of_le hlt₂.le]
  rcases hS a₁ ha₁ a₂ ha₂ b₂ hb₂ b₁ hb₁ hsum with h | h
  · exact ⟨h.1, h.2.symm⟩
  · exact (hlt₁.ne' h.1).elim

/-- The maximum size of a Sidon set in the supplied `Finset`. -/
def maxSidonSubsetCard (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

/-- If `A` is finite Sidon, then `A ∪ {s}` is also Sidon provided `s ≥ A.max + 1`. -/
theorem IsSidon.insert_ge_max' {A : Finset ℕ} (h : A.Nonempty) (hA : IsSidon (A : Set ℕ)) {s : ℕ}
    (hs : 2 * A.max' h + 1 ≤ s) :
    IsSidon (A ∪ {s}) := by
  have h₁ {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
        a + b < 2 * A.max' h + 1 + c := by linarith [A.le_max' _ ha, A.le_max' _ hb]
  have : s ∉ A := by
    exact mt (A.le_max' _) <| not_le.2 <| Finset.max'_lt_iff _ ‹_› |>.2 fun a ha ↦ by
      linarith [A.le_max' _ ha]
  exact (IsSidon.insert hA).2 <| by simpa [this] using fun a ha b hb ↦
    ⟨by linarith [A.le_max' _ ha, A.le_max' _ hb], fun c hc ↦ by linarith [h₁ hc hb ha]⟩

theorem IsSidon.exists_insert {A : Finset ℕ} (h : A.Nonempty) (hA : IsSidon (A : Set ℕ)) :
    ∃ m ∉ A, IsSidon (A ∪ {m}) := by
  refine ⟨2 * A.max' h + 1, ?_, insert_ge_max' h hA le_rfl⟩
  exact mt (A.le_max' _) <| not_le.2 <| Finset.max'_lt_iff _ ‹_› |>.2 fun a ha ↦ by
    linarith [A.le_max' _ ha]

theorem IsSidon.exists_insert_ge {A : Finset ℕ} (h : A.Nonempty) (hA : IsSidon (A : Set ℕ)) (s : ℕ) :
    ∃ m ≥ s, m ∉ A ∧ IsSidon (A ∪ {m}) := by
  refine ⟨if s ≥ 2 * A.max' h + 1 then s else 2 * A.max' h + 1, ?_, ?_, ?_⟩
  · split_ifs <;> linarith
  · split_ifs <;>
    exact mt (A.le_max' _) <| not_le.2 <| Finset.max'_lt_iff _ ‹_› |>.2 fun a ha ↦ by
      linarith [A.le_max' _ ha]
  · split_ifs with hs
    · exact insert_ge_max' h hA hs
    · exact insert_ge_max' h hA le_rfl

/-- Given a finite Sidon set `A` and a lower bound `m`, `go` finds the smallest number `m' ≥ m`
such that `A ∪ {m'}` is Sidon. If `A` is empty then this returns the value `m`. Note that
the lower bound is required to avoid `0` being a contender in some cases. -/
def greedySidon.go (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (m : ℕ) :
    {m' : ℕ // m' ≥ m ∧ m' ∉ A ∧ IsSidon (↑(A ∪ {m'}) : Set ℕ)} :=
  if h : A.Nonempty then
    have : ∃ m', m' ≥ m ∧ m' ∉ A ∧ IsSidon (↑(A ∪ {m'}) : Set ℕ) := by
      simpa [and_assoc] using Finset.IsSidon.exists_insert_ge h hA m
    ⟨Nat.find this, Nat.find_spec this⟩
  else ⟨m, by simp_all [IsSidon]⟩

/-- Main search loop for generating the greedy Sidon sequence. The return value for step `n` is the
finite set of numbers generated so far, a proof that it is Sidon, and the greatest element of
the finite set at that point. This is initialised at `{1}`, then `greedySidon.go` is
called iteratively using the lower bound `max + 1` to find the next smallest Sidon preserving
number. -/
def greedySidon.aux (n : ℕ) : ({A : Finset ℕ // IsSidon (A : Set ℕ)} × ℕ) :=
  match n with
  | 0 => (⟨{1}, by simp [IsSidon]⟩, 1)
  | k + 1 =>
    let (A, s) := greedySidon.aux k
    let s := if h : A.1.Nonempty then A.1.max' h + 1 else s
    let s' := greedySidon.go A.1 A.2 s
    (⟨A.1 ∪ {s'.1}, s'.2.2.2⟩, s'.1)

/-- `greedySidon` is the sequence obtained by the initial set $\{1\}$ and iteratively obtaining
the next smallest integer that preserves the Sidon property of the set. This gives the
sequence `1, 2, 4, 8, 13, 21, 31, ...`. -/
def greedySidon (n : ℕ) : ℕ := greedySidon.aux n |>.2

/-- The greedy Sidon set in `{1, …, N}`: starting from `∅`, iterate through `1, …, N` and
include `x` if and only if `A ∪ {x}` remains Sidon.
Alternatively, this is precisely the set of elements in the greedy Sidon sequence that are `≤ N`. -/
def greedySidonBelow (N : ℕ) : Finset ℕ :=
  (greedySidon.aux N).1.1.filter (· ≤ N)

end Finset

end SidonDefs

set_option linter.unusedVariables false


lemma c1_ncard_ge_of_strictMono (f : ℕ → ℕ) (hf : StrictMono f) (h0 : 1 ≤ f 0)
    (m n : ℕ) (hm : f m ≤ n) :
    m + 1 ≤ (Set.range f ∩ Set.Icc 1 n).ncard := by
  have hsub : (((Finset.range (m + 1)).image f : Finset ℕ) : Set ℕ) ⊆ Set.range f ∩ Set.Icc 1 n := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    rcases hx with ⟨i, hi, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_, ?_⟩
    · exact le_trans h0 (hf.monotone (Nat.zero_le i))
    · exact le_trans (hf.monotone (Nat.lt_succ_iff.mp hi)) hm
  have hfin : (Set.range f ∩ Set.Icc 1 n).Finite :=
    (Set.finite_Icc 1 n).subset Set.inter_subset_right
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hle
  exact hle

lemma c1_isBigO_pow_of_poly_upper (f : ℕ → ℕ) (hf : StrictMono f) (h0 : 1 ≤ f 0)
    (α C : ℝ) (hα : 0 < α) (hC : 1 ≤ C)
    (hbound : ∀ k : ℕ, (f k : ℝ) ≤ C * ((k + 1 : ℝ) ^ α)) :
    (fun n : ℕ ↦ (n : ℝ) ^ (1 / α)) =O[Filter.atTop]
      (fun n : ℕ ↦ ((Set.range f ∩ Set.Icc 1 n).ncard : ℝ)) := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine Asymptotics.IsBigO.of_bound (2 * C ^ (1 / α)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (C * (2 : ℝ) ^ α) + 1, fun n hn ↦ ?_⟩
  have hn_real : C * (2 : ℝ) ^ α ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (C * (2 : ℝ) ^ α) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) hn)
    exact le_trans (Nat.le_ceil _) h1
  have hdiv : (2 : ℝ) ^ α ≤ (n : ℝ) / C := (le_div_iff₀ hCpos).2 (by linarith)
  set x : ℝ := ((n : ℝ) / C) ^ (1 / α)
  have hx2 : (2 : ℝ) ≤ x := by
    have h1 : ((2 : ℝ) ^ α) ^ (1 / α) ≤ x :=
      Real.rpow_le_rpow (by positivity) hdiv (by positivity)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel (ne_of_gt hα), Real.rpow_one] at h1
    exact h1
  set m : ℕ := Nat.floor x
  have hm2 : 2 ≤ m := Nat.le_floor hx2
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm2
  have hfk_le : f (m - 1) ≤ n := by
    have hcast : (f (m - 1) : ℝ) ≤ (n : ℝ) := by
      have hsub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
        ring
      calc (f (m - 1) : ℝ)
          ≤ C * (((m - 1 : ℕ) : ℝ) + 1) ^ α := hbound (m - 1)
        _ = C * (m : ℝ) ^ α := by rw [hsub]
        _ ≤ C * x ^ α := by
            gcongr
            exact Nat.floor_le (by linarith)
        _ = C * ((n : ℝ) / C) := by
            congr 1
            dsimp only [x]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]
        _ = (n : ℝ) := mul_div_cancel₀ _ (ne_of_gt hCpos)
    exact_mod_cast hcast
  have hcard : m ≤ (Set.range f ∩ Set.Icc 1 n).ncard := by
    have hc := c1_ncard_ge_of_strictMono f hf h0 (m - 1) n hfk_le
    rwa [Nat.sub_add_cancel hm1] at hc
  have hm_ge : x / 2 ≤ (m : ℝ) := by
    have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hx_eq : x = (n : ℝ) ^ (1 / α) / C ^ (1 / α) :=
    Real.div_rpow (Nat.cast_nonneg n) (le_of_lt hCpos) (1 / α)
  have hcard_real : x / 2 ≤ ((Set.range f ∩ Set.Icc 1 n).ncard : ℝ) :=
    le_trans hm_ge (by exact_mod_cast hcard)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hCpow : 0 < C ^ (1 / α) := Real.rpow_pos_of_pos hCpos _
  have hmul : (n : ℝ) ^ (1 / α) ≤ (2 * C ^ (1 / α)) * (x / 2) := by
    rw [hx_eq]
    field_simp [ne_of_gt hCpow]
    exact le_rfl
  exact le_trans hmul (mul_le_mul_of_nonneg_left hcard_real (by positivity))

lemma c2_sqrt_div_rpow_eq (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) :
    √(n : ℝ) / (n : ℝ) ^ ε = (n : ℝ) ^ ((1 / 2 : ℝ) - ε) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hnpos]

lemma c2_isBigO_target_of_poly_upper (f : ℕ → ℕ) (hf : StrictMono f) (h0 : 1 ≤ f 0)
    (hpoly : ∀ α : ℝ, 2 < α → ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, (f k : ℝ) ≤ C * ((k + 1 : ℝ) ^ α)) :
    ∀ ε : ℝ, ε > 0 →
      (fun n : ℕ ↦ √(n : ℝ) / (n : ℝ) ^ ε) =O[Filter.atTop]
        fun n : ℕ ↦ ((Set.range f ∩ Set.Icc 1 n).ncard : ℝ) := by
  intro ε hε
  by_cases hεhalf : ε < (1 / 2 : ℝ)
  · have hpos : 0 < (1 / 2 : ℝ) - ε := by linarith
    set α : ℝ := 1 / ((1 / 2 : ℝ) - ε)
    have hα2 : 2 < α := by
      dsimp only [α]
      rw [lt_div_iff₀ hpos]
      linarith
    have hαpos : 0 < α := by linarith
    rcases hpoly α hα2 with ⟨C, hC, hbound⟩
    have hbig := c1_isBigO_pow_of_poly_upper f hf h0 α C hαpos hC hbound
    have h1div : (1 : ℝ) / α = (1 / 2 : ℝ) - ε := by
      dsimp only [α]
      exact one_div_one_div _
    rw [h1div] at hbig
    refine hbig.congr' ?_ Filter.EventuallyEq.rfl
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ (c2_sqrt_div_rpow_eq n hn ε).symm⟩
  · push_neg at hεhalf
    refine Asymptotics.IsBigO.of_bound 1 ?_
    rw [Filter.eventually_atTop]
    refine ⟨f 0, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans h0 hn
    have hcard : 1 ≤ (Set.range f ∩ Set.Icc 1 n).ncard := by
      simpa using c1_ncard_ge_of_strictMono f hf h0 0 n hn
    have hcard_r : (1 : ℝ) ≤ ((Set.range f ∩ Set.Icc 1 n).ncard : ℝ) := by exact_mod_cast hcard
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hle1 : √(n : ℝ) / (n : ℝ) ^ ε ≤ 1 := by
      rw [c2_sqrt_div_rpow_eq n hn1 ε]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn_r (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact le_trans hle1 hcard_r

lemma c2_greedySidon_zero : Finset.greedySidon 0 = 1 := by
  simp only [Finset.greedySidon, Finset.greedySidon.aux.eq_1]

lemma c3_aux_nonempty (k : ℕ) : (Finset.greedySidon.aux k).1.1.Nonempty := by
  induction k with
  | zero =>
    rw [Finset.greedySidon.aux.eq_1]
    exact Finset.singleton_nonempty 1
  | succ k _ =>
    rw [Finset.greedySidon.aux.eq_2]
    rcases Finset.greedySidon.aux k with ⟨A, s⟩
    exact Finset.Nonempty.mono Finset.subset_union_right (Finset.singleton_nonempty _)

lemma c3_aux_snd_mem (k : ℕ) : (Finset.greedySidon.aux k).2 ∈ (Finset.greedySidon.aux k).1.1 := by
  cases k with
  | zero =>
    rw [Finset.greedySidon.aux.eq_1]
    exact Finset.mem_singleton_self 1
  | succ k =>
    rw [Finset.greedySidon.aux.eq_2]
    rcases Finset.greedySidon.aux k with ⟨A, s⟩
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

lemma c3_greedySidon_strictMono : StrictMono Finset.greedySidon := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  change (Finset.greedySidon.aux k).2 < (Finset.greedySidon.aux (k + 1)).2
  have hne : (Finset.greedySidon.aux k).1.1.Nonempty := c3_aux_nonempty k
  have hmem : (Finset.greedySidon.aux k).2 ∈ (Finset.greedySidon.aux k).1.1 := c3_aux_snd_mem k
  rw [Finset.greedySidon.aux.eq_2]
  generalize Finset.greedySidon.aux k = p at hne hmem ⊢
  rcases p with ⟨⟨A, hA⟩, s⟩
  dsimp only at hne hmem ⊢
  rw [dif_pos hne]
  have hle : s ≤ A.max' hne := Finset.le_max' A s hmem
  have hgo : A.max' hne + 1 ≤ (Finset.greedySidon.go A hA (A.max' hne + 1)).1 :=
    (Finset.greedySidon.go A hA (A.max' hne + 1)).2.1
  omega

def c3_tripleSet (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range k ×ˢ (Finset.range k ×ˢ Finset.range k)).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2)

def c3_forbVal (t : ℕ × ℕ × ℕ) : ℕ :=
  Finset.greedySidon t.2.1 + Finset.greedySidon t.2.2 - Finset.greedySidon t.1

lemma c3_sum_range_eq_choose_two (k : ℕ) :
    ∑ j ∈ Finset.range k, j = Nat.choose k 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma c3_tripleSet_card (k : ℕ) :
    (c3_tripleSet k).card = Nat.choose (k + 1) 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let S_new : Finset (ℕ × ℕ × ℕ) :=
      (Finset.range (k + 1)).biUnion (fun j => (Finset.range j).image (fun i => (i, j, k)))
    have hsplit : c3_tripleSet (k + 1) = c3_tripleSet k ∪ S_new := by
      ext ⟨i, j, l⟩
      simp only [c3_tripleSet, S_new, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj, hl⟩, hij, hjl⟩
        by_cases hlk : l < k
        · left
          exact ⟨⟨by omega, by omega, hlk⟩, hij, hjl⟩
        · right
          refine ⟨j, hj, i, hij, rfl, rfl, by omega⟩
      · rintro (⟨⟨hi, hj, hl⟩, hij, hjl⟩ | ⟨j', hj', i', hi', rfl, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega, by omega⟩, hij, hjl⟩
        · exact ⟨⟨by omega, hj', by omega⟩, hi', by omega⟩
    have hdisj : Disjoint (c3_tripleSet k) S_new := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j, l⟩ h1 h2
      simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [S_new, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq] at h2
      rcases h2 with ⟨j', _, i', _, _, _, rfl⟩
      omega
    have hnew_card : S_new.card = Nat.choose (k + 1) 2 := by
      rw [Finset.card_biUnion]
      · trans ∑ j ∈ Finset.range (k + 1), j
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_image_of_injective]
          · exact Finset.card_range j
          · intro a b hab
            exact (Prod.mk.inj hab).1
        · exact c3_sum_range_eq_choose_two (k + 1)
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨i, j, l⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, _, rfl, _⟩
        rcases h2 with ⟨_, _, _, hjj, _⟩
        exact hne hjj.symm
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hnew_card,
      Nat.choose_succ_succ (k + 1) 2, add_comm]

def c4_mult (k x : ℕ) : ℕ :=
  ((c3_tripleSet k).filter (fun t => c3_forbVal t = x)).card

def c4_lowMult (k r : ℕ) : Finset ℕ :=
  ((Finset.Ico 1 (Finset.greedySidon k)) \ (Finset.range k).image Finset.greedySidon).filter
    (fun x => c4_mult k x < r)

lemma c4_multiplicity_split_bound (k r : ℕ) :
    r * (Finset.greedySidon k - 1 - k - (c4_lowMult k r).card) ≤
      ((c3_tripleSet k).filter (fun t => c3_forbVal t < Finset.greedySidon k)).card := by
  let S : Finset ℕ :=
    (Finset.Ico 1 (Finset.greedySidon k)) \ (Finset.range k).image Finset.greedySidon
  have hsub_Ico : (Finset.range k).image Finset.greedySidon ⊆ Finset.Ico 1 (Finset.greedySidon k) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico]
    constructor
    · rw [← c2_greedySidon_zero]
      exact c3_greedySidon_strictMono.monotone (Nat.zero_le j)
    · exact c3_greedySidon_strictMono (Finset.mem_range.mp hj)
  have hS_card : S.card = Finset.greedySidon k - 1 - k := by
    dsimp only [S]
    rw [Finset.card_sdiff_of_subset hsub_Ico, Nat.card_Ico,
      Finset.card_image_of_injective _ c3_greedySidon_strictMono.injective, Finset.card_range]
  let H : Finset ℕ := S \ c4_lowMult k r
  have hlow_sub : c4_lowMult k r ⊆ S := Finset.filter_subset _ _
  have hH_card : H.card = Finset.greedySidon k - 1 - k - (c4_lowMult k r).card := by
    dsimp only [H]
    rw [Finset.card_sdiff_of_subset hlow_sub, hS_card]
  have hmul : r * H.card ≤ ∑ x ∈ H, c4_mult k x := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro x hx
    simp only [H, c4_lowMult, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hx
    exact hx.2 (Finset.mem_sdiff.mp hx.1)
  have hdisj : (H : Set ℕ).PairwiseDisjoint
      (fun x => (c3_tripleSet k).filter (fun t => c3_forbVal t = x)) := by
    intro x₁ _ x₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_filter] at ht₁ ht₂
    exact hne (ht₁.2.symm.trans ht₂.2)
  have hbi : ∑ x ∈ H, c4_mult k x =
      (H.biUnion (fun x => (c3_tripleSet k).filter (fun t => c3_forbVal t = x))).card := by
    rw [Finset.card_biUnion hdisj]
    rfl
  have hbi_sub : H.biUnion (fun x => (c3_tripleSet k).filter (fun t => c3_forbVal t = x)) ⊆
      (c3_tripleSet k).filter (fun t => c3_forbVal t < Finset.greedySidon k) := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨x, hxH, htx⟩
    simp only [Finset.mem_filter] at htx ⊢
    refine ⟨htx.1, ?_⟩
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hxH).1
    have hxIco : x ∈ Finset.Ico 1 (Finset.greedySidon k) := (Finset.mem_sdiff.mp hxS).1
    rw [htx.2]
    exact (Finset.mem_Ico.mp hxIco).2
  rw [← hH_card]
  exact hmul.trans (hbi ▸ Finset.card_le_card hbi_sub)

lemma c5_aux_fst_eq_image (k : ℕ) :
    (Finset.greedySidon.aux k).1.1 = (Finset.range (k + 1)).image Finset.greedySidon := by
  induction k with
  | zero =>
    rw [Finset.greedySidon.aux.eq_1, Finset.range_one, Finset.image_singleton, c2_greedySidon_zero]
  | succ k ih =>
    have hstep : (Finset.greedySidon.aux (k + 1)).1.1 =
        (Finset.greedySidon.aux k).1.1 ∪ {Finset.greedySidon (k + 1)} := by
      change (Finset.greedySidon.aux k.succ).1.1 =
        (Finset.greedySidon.aux k).1.1 ∪ {(Finset.greedySidon.aux k.succ).2}
      rw [Finset.greedySidon.aux.eq_2]
    rw [hstep, ih]
    symm
    rw [Finset.range_add_one, Finset.image_insert, Finset.insert_eq, Finset.union_comm]

lemma c5_aux_max'_eq (k : ℕ) :
    (Finset.greedySidon.aux k).1.1.max' (c3_aux_nonempty k) = Finset.greedySidon k := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro y hy
    rw [c5_aux_fst_eq_image, Finset.mem_image] at hy
    rcases hy with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    exact c3_greedySidon_strictMono.monotone (Nat.lt_succ_iff.mp hi)
  · exact Finset.le_max' _ _ (c3_aux_snd_mem k)

lemma c5_isSidon_image (k : ℕ) :
    IsSidon (((Finset.range (k + 1)).image Finset.greedySidon : Finset ℕ) : Set ℕ) := by
  rw [← c5_aux_fst_eq_image k]
  exact (Finset.greedySidon.aux k).1.2

lemma c5_triple_of_add_eq (m x a b c : ℕ)
    (hlo : Finset.greedySidon m < x)
    (ha : a ∈ (Finset.range (m + 1)).image Finset.greedySidon)
    (hb : b ∈ (Finset.range (m + 1)).image Finset.greedySidon)
    (hc : c ∈ (Finset.range (m + 1)).image Finset.greedySidon)
    (heq : x + c = a + b) :
    ∃ t ∈ c3_tripleSet (m + 1), c3_forbVal t = x := by
  rw [Finset.mem_image] at ha hb hc
  rcases ha with ⟨p, hp, rfl⟩
  rcases hb with ⟨q, hq, rfl⟩
  rcases hc with ⟨l, hl, rfl⟩
  rw [Finset.mem_range] at hp hq hl
  have hsum : Finset.greedySidon (min p q) + Finset.greedySidon (max p q) =
      Finset.greedySidon p + Finset.greedySidon q := by
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  refine ⟨(l, min p q, max p q), ?_, ?_⟩
  · have hmax_le : Finset.greedySidon (max p q) ≤ Finset.greedySidon m :=
      c3_greedySidon_strictMono.monotone (by omega)
    have hlt_val : Finset.greedySidon l < Finset.greedySidon (min p q) := by omega
    have hl_lt : l < min p q := c3_greedySidon_strictMono.lt_iff_lt.mp hlt_val
    simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hl, by omega, by omega⟩, hl_lt, by omega⟩
  · dsimp only [c3_forbVal]
    omega

lemma c5_toy_mult_freeze_obstruction (k m x : ℕ) (_hm : m ≤ k)
    (hx : x < Finset.greedySidon m) : c4_mult k x ≤ m - 1 := by
  unfold c4_mult
  have hcard : ({t ∈ c3_tripleSet k | c3_forbVal t = x}).card ≤ (Finset.range (m - 1)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, c3_tripleSet, Finset.mem_product,
        Finset.mem_range] at ht ⊢
      rcases ht with ⟨⟨⟨_, _, _⟩, hli, hij⟩, hval⟩
      have hlt_li : Finset.greedySidon t.1 < Finset.greedySidon t.2.1 :=
        c3_greedySidon_strictMono hli
      have hlt_jm : Finset.greedySidon t.2.2 < Finset.greedySidon m := by
        dsimp only [c3_forbVal] at hval; omega
      have hjm : t.2.2 < m := c3_greedySidon_strictMono.lt_iff_lt.mp hlt_jm
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, c3_tripleSet, Finset.mem_product,
        Finset.mem_range] at ht₁ ht₂
      rcases ht₁ with ⟨⟨⟨_, hi₁, hj₁⟩, hli₁, hij₁⟩, hval₁⟩
      rcases ht₂ with ⟨⟨⟨_, hi₂, hj₂⟩, hli₂, hij₂⟩, hval₂⟩
      have h1 : Finset.greedySidon t₁.1 < Finset.greedySidon t₁.2.1 :=
        c3_greedySidon_strictMono hli₁
      have h2 : Finset.greedySidon t₂.1 < Finset.greedySidon t₂.2.1 :=
        c3_greedySidon_strictMono hli₂
      have hsum : Finset.greedySidon t₁.2.1 + Finset.greedySidon t₁.2.2 =
          Finset.greedySidon t₂.2.1 + Finset.greedySidon t₂.2.2 := by
        dsimp only [c3_forbVal] at hval₁ hval₂
        rw [heq] at hval₁ h1
        omega
      have hmem : ∀ u < k, Finset.greedySidon u ∈
          (((Finset.range (k + 1)).image Finset.greedySidon : Finset ℕ) : Set ℕ) := by
        intro u hu
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨u, Finset.mem_range.mpr (by omega), rfl⟩
      rcases c5_isSidon_image k _ (hmem _ hi₁) _ (hmem _ hi₂) _ (hmem _ hj₁) _ (hmem _ hj₂)
          hsum with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hi : t₁.2.1 = t₂.2.1 := c3_greedySidon_strictMono.injective ha
        have hj : t₁.2.2 = t₂.2.2 := c3_greedySidon_strictMono.injective hb
        exact Prod.ext heq (Prod.ext hi hj)
      · have ha' : t₁.2.1 = t₂.2.2 := c3_greedySidon_strictMono.injective ha
        have hb' : t₁.2.2 = t₂.2.1 := c3_greedySidon_strictMono.injective hb
        exact Prod.ext heq (Prod.ext (by omega) (by omega))
  simpa only [Finset.card_range] using hcard

lemma c5_mult_eq_zero_of_mem (k m : ℕ) (hm : m ≤ k) :
    c4_mult k (Finset.greedySidon m) = 0 := by
  unfold c4_mult
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  simp only [Finset.mem_filter, c3_tripleSet, Finset.mem_product, Finset.mem_range] at ht
  rcases ht with ⟨⟨⟨hl, hi, hj⟩, hli, hij⟩, hval⟩
  have hlt_li : Finset.greedySidon t.1 < Finset.greedySidon t.2.1 :=
    c3_greedySidon_strictMono hli
  have hsum : Finset.greedySidon t.2.1 + Finset.greedySidon t.2.2 =
      Finset.greedySidon m + Finset.greedySidon t.1 := by
    dsimp only [c3_forbVal] at hval; omega
  have hmem : ∀ u ≤ k, Finset.greedySidon u ∈
      (((Finset.range (k + 1)).image Finset.greedySidon : Finset ℕ) : Set ℕ) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨u, Finset.mem_range.mpr (by omega), rfl⟩
  rcases c5_isSidon_image k _ (hmem _ (by omega)) _ (hmem _ hm) _ (hmem _ (by omega))
      _ (hmem _ (by omega)) hsum with ⟨_, hb⟩ | ⟨ha, _⟩
  · have := c3_greedySidon_strictMono.injective hb; omega
  · have := c3_greedySidon_strictMono.injective ha; omega

lemma c5_not_isSidon_between (m x : ℕ)
    (hlo : Finset.greedySidon m < x) (hhi : x < Finset.greedySidon (m + 1)) :
    ¬ IsSidon ((((Finset.range (m + 1)).image Finset.greedySidon ∪ {x}) : Finset ℕ) : Set ℕ) := by
  intro hS
  have hlt : x < (Finset.greedySidon.aux (m + 1)).2 := hhi
  change x < (Finset.greedySidon.aux m.succ).2 at hlt
  rw [Finset.greedySidon.aux.eq_2] at hlt
  dsimp only at hlt
  rw [dite_eq_left_of_eq_true (eq_true (c3_aux_nonempty m))] at hlt
  rw [Finset.greedySidon.go] at hlt
  dsimp only at hlt
  rw [dite_eq_left_of_eq_true (eq_true (c3_aux_nonempty m))] at hlt
  have hmin := Nat.find_min _ hlt
  have hge : (Finset.greedySidon.aux m).1.1.max' (c3_aux_nonempty m) + 1 ≤ x := by
    rw [c5_aux_max'_eq m]
    omega
  have hnotmem : x ∉ (Finset.greedySidon.aux m).1.1 := by
    intro hx
    have hle := Finset.le_max' _ _ hx
    rw [c5_aux_max'_eq m] at hle
    omega
  rw [← c5_aux_fst_eq_image m] at hS
  exact hmin ⟨hge, hnotmem, hS⟩

lemma c5_lowMult_card_ge_prefix (k r : ℕ) (hr : r ≤ k) :
    Finset.greedySidon r - 1 - r ≤ (c4_lowMult k r).card := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rw [c2_greedySidon_zero]; omega
  · have hsub : (Finset.Ico 1 (Finset.greedySidon r)) \ (Finset.range r).image Finset.greedySidon ⊆
        c4_lowMult k r := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_Ico] at hx
      rcases hx with ⟨⟨hx1, hxr⟩, hxnot⟩
      unfold c4_lowMult
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ico]
      refine ⟨⟨⟨hx1, lt_of_lt_of_le hxr (c3_greedySidon_strictMono.monotone hr)⟩, ?_⟩, ?_⟩
      · intro hmem
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨i, hi, rfl⟩
        have hir : i < r := c3_greedySidon_strictMono.lt_iff_lt.mp hxr
        exact hxnot (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hir, rfl⟩)
      · have hfr := c5_toy_mult_freeze_obstruction k r x hr hxr
        omega
    have hcard_le := Finset.card_le_card hsub
    have himg_sub : (Finset.range r).image Finset.greedySidon ⊆ Finset.Ico 1 (Finset.greedySidon r) := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico]
      refine ⟨?_, c3_greedySidon_strictMono hi⟩
      rw [← c2_greedySidon_zero]
      exact c3_greedySidon_strictMono.monotone (Nat.zero_le i)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, Nat.card_Ico,
      Finset.card_image_of_injective _ c3_greedySidon_strictMono.injective,
      Finset.card_range] at hcard_le
    exact hcard_le

lemma c5_exists_triple_between (m x : ℕ)
    (hlo : Finset.greedySidon m < x) (hhi : x < Finset.greedySidon (m + 1)) :
    ∃ t ∈ c3_tripleSet (m + 1), c3_forbVal t = x := by
  have hns := c5_not_isSidon_between m x hlo hhi
  set A : Finset ℕ := (Finset.range (m + 1)).image Finset.greedySidon
  have hltA : ∀ y ∈ A, y < x := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    have := c3_greedySidon_strictMono.monotone (Nat.lt_succ_iff.mp hi)
    omega
  unfold IsSidon at hns
  push Not at hns
  rcases hns with ⟨i₁, hi₁, j₁, hj₁, i₂, hi₂, j₂, hj₂, heq, hne1, hne2⟩
  simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe,
    Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
  rcases hi₁ with hi₁ | ei₁ <;> rcases hi₂ with hi₂ | ei₂ <;>
    rcases hj₁ with hj₁ | ej₁ <;> rcases hj₂ with hj₂ | ej₂
  · exfalso
    rcases c5_isSidon_image m i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne1 h1 h2
    · exact hne2 h1 h2
  · exact c5_triple_of_add_eq m x i₁ i₂ j₁ hlo hi₁ hi₂ hj₁ (by omega)
  · exact c5_triple_of_add_eq m x i₁ i₂ j₂ hlo hi₁ hi₂ hj₂ (by omega)
  · exfalso; have := hltA i₁ hi₁; have := hltA i₂ hi₂; omega
  · exact c5_triple_of_add_eq m x j₁ j₂ i₁ hlo hj₁ hj₂ hi₁ (by omega)
  · exfalso; exact hne1 (by omega) (by omega)
  · exfalso; exact hne2 (by omega) (by omega)
  · exfalso; have := hltA i₁ hi₁; omega
  · exact c5_triple_of_add_eq m x j₁ j₂ i₂ hlo hj₁ hj₂ hi₂ (by omega)
  · exfalso; exact hne2 (by omega) (by omega)
  · exfalso; exact hne1 (by omega) (by omega)
  · exfalso; have := hltA i₂ hi₂; omega
  · exfalso; have := hltA j₁ hj₁; have := hltA j₂ hj₂; omega
  · exfalso; have := hltA j₁ hj₁; omega
  · exfalso; have := hltA j₂ hj₂; omega
  · exfalso; exact hne1 (by omega) (by omega)

lemma c5_greedy_forb_cover (k x : ℕ)
    (hx : x ∈ (Finset.Ico 1 (Finset.greedySidon k)) \ (Finset.range k).image Finset.greedySidon) :
    1 ≤ c4_mult k x := by
  rw [Finset.mem_sdiff, Finset.mem_Ico] at hx
  rcases hx with ⟨⟨hx1, hxk⟩, hxnot⟩
  have hex : ∃ r, x < Finset.greedySidon r := ⟨k, hxk⟩
  set r := Nat.find hex
  have hr_lt : x < Finset.greedySidon r := Nat.find_spec hex
  have hr_le : r ≤ k := Nat.find_min' hex hxk
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, c2_greedySidon_zero] at hr_lt
    omega
  set m := r - 1
  have hm_succ : m + 1 = r := by omega
  have hle : Finset.greedySidon m ≤ x :=
    not_lt.mp (Nat.find_min hex (by omega : m < r))
  have hne : Finset.greedySidon m ≠ x := by
    intro h
    apply hxnot
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), h⟩
  have hlo : Finset.greedySidon m < x := by omega
  have hhi : x < Finset.greedySidon (m + 1) := by rw [hm_succ]; exact hr_lt
  rcases c5_exists_triple_between m x hlo hhi with ⟨t, ht, hval⟩
  have ht' : t ∈ (c3_tripleSet k).filter (fun t => c3_forbVal t = x) := by
    simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
    exact ⟨⟨⟨by omega, by omega, by omega⟩, ht.2⟩, hval⟩
  exact Finset.card_pos.mpr ⟨t, ht'⟩

lemma c5_lowMult_one_eq_empty (k : ℕ) : c4_lowMult k 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  unfold c4_lowMult at hx
  rw [Finset.mem_filter] at hx
  have hge := c5_greedy_forb_cover k x hx.1
  omega

lemma c5_greedySidon_cubic_upper (k : ℕ) :
    Finset.greedySidon k ≤ Nat.choose (k + 1) 3 + k + 1 := by
  have hsplit := c4_multiplicity_split_bound k 1
  rw [c5_lowMult_one_eq_empty k, Finset.card_empty, Nat.sub_zero, one_mul] at hsplit
  have hfilt : ((c3_tripleSet k).filter (fun t => c3_forbVal t < Finset.greedySidon k)).card ≤
      (c3_tripleSet k).card := Finset.card_filter_le _ _
  rw [c3_tripleSet_card k] at hfilt
  omega

lemma c5_greedySidon_step_le_two_mul (k : ℕ) :
    Finset.greedySidon (k + 1) ≤ 2 * Finset.greedySidon k := by
  by_contra hlt
  push Not at hlt
  have hpos : 1 ≤ Finset.greedySidon k := by
    rw [← c2_greedySidon_zero]
    exact c3_greedySidon_strictMono.monotone (Nat.zero_le k)
  rcases c5_exists_triple_between k (2 * Finset.greedySidon k) (by omega) hlt with ⟨t, ht, hval⟩
  simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
  have hi : Finset.greedySidon t.2.1 ≤ Finset.greedySidon k :=
    c3_greedySidon_strictMono.monotone (by omega)
  have hj : Finset.greedySidon t.2.2 ≤ Finset.greedySidon k :=
    c3_greedySidon_strictMono.monotone (by omega)
  have hl : 1 ≤ Finset.greedySidon t.1 := by
    rw [← c2_greedySidon_zero]
    exact c3_greedySidon_strictMono.monotone (Nat.zero_le t.1)
  dsimp only [c3_forbVal] at hval
  omega

lemma c6_exact_forb_sum_eq (k : ℕ) :
    ∑ x ∈ (Finset.Ico 1 (Finset.greedySidon k)) \ (Finset.range k).image Finset.greedySidon,
      c4_mult k x =
    ((c3_tripleSet k).filter (fun t => c3_forbVal t < Finset.greedySidon k)).card := by
  set S := (Finset.Ico 1 (Finset.greedySidon k)) \ (Finset.range k).image Finset.greedySidon
  set T := (c3_tripleSet k).filter (fun t => c3_forbVal t < Finset.greedySidon k)
  have hmaps : ∀ t ∈ T, c3_forbVal t ∈ S := by
    intro t ht
    simp only [T, Finset.mem_filter, c3_tripleSet, Finset.mem_product, Finset.mem_range] at ht
    rcases ht with ⟨⟨⟨h1, h2, h3⟩, hlt, hle⟩, hltak⟩
    simp only [S, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    refine ⟨⟨?_, hltak⟩, ?_⟩
    · have ha1 : Finset.greedySidon t.1 < Finset.greedySidon t.2.1 :=
        c3_greedySidon_strictMono hlt
      have ha2 : 1 ≤ Finset.greedySidon t.2.2 := by
        rw [← c2_greedySidon_zero]
        exact c3_greedySidon_strictMono.monotone (Nat.zero_le _)
      unfold c3_forbVal
      omega
    · rintro ⟨m, hm, hmeq⟩
      have hzero := c5_mult_eq_zero_of_mem k m (le_of_lt hm)
      have hpos : 0 < c4_mult k (Finset.greedySidon m) := by
        unfold c4_mult
        rw [Finset.card_pos]
        refine ⟨t, Finset.mem_filter.mpr ⟨?_, hmeq.symm⟩⟩
        simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨h1, h2, h3⟩, hlt, hle⟩
      omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hxlt : x < Finset.greedySidon k := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).2
  unfold c4_mult
  congr 1
  ext t
  simp only [T, Finset.mem_filter]
  constructor
  · rintro ⟨ht, heq⟩
    exact ⟨⟨ht, heq ▸ hxlt⟩, heq⟩
  · rintro ⟨⟨ht, _⟩, heq⟩
    exact ⟨ht, heq⟩

lemma c6_choose_three_mul_six (k : ℕ) :
    6 * Nat.choose (k + 1) 3 = (k + 1) * k * (k - 1) := by
  cases k with
  | zero => decide
  | succ m =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial,
      Nat.sub_zero, Nat.mul_one] at h
    have h1 : m + 2 - 1 = m + 1 := by omega
    have h2 : m + 2 - 2 = m := by omega
    have h3 : m + 1 - 1 = m := by omega
    rw [h1, h2] at h
    rw [h3]
    change m * ((m + 1) * (m + 2)) = 6 * (m + 2).choose 3 at h
    linarith

lemma c6_choose_two_mul_two (n : ℕ) :
    2 * Nat.choose n 2 = n * (n - 1) := by
  cases n with
  | zero => decide
  | succ m =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial,
      Nat.sub_zero, Nat.mul_one] at h
    have h1 : m + 1 - 1 = m := by omega
    rw [h1] at h ⊢
    change m * (m + 1) = 2 * (m + 1).choose 2 at h
    linarith

lemma c6_mult_freeze_eq (k m x : ℕ) (hm : m ≤ k) (hx : x < Finset.greedySidon m) :
    c4_mult k x = c4_mult m x := by
  unfold c4_mult
  congr 1
  ext t
  simp only [Finset.mem_filter, c3_tripleSet, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, hlt, hle⟩, hval⟩
    have ha1 : Finset.greedySidon t.1 < Finset.greedySidon t.2.1 :=
      c3_greedySidon_strictMono hlt
    have hv : Finset.greedySidon t.2.2 < c3_forbVal t := by
      unfold c3_forbVal
      omega
    have hltm : Finset.greedySidon t.2.2 < Finset.greedySidon m := by omega
    have h3m : t.2.2 < m := c3_greedySidon_strictMono.lt_iff_lt.mp hltm
    exact ⟨⟨⟨by omega, by omega, h3m⟩, hlt, hle⟩, hval⟩
  · rintro ⟨⟨⟨h1, h2, h3⟩, hlt, hle⟩, hval⟩
    exact ⟨⟨⟨lt_of_lt_of_le h1 hm, lt_of_lt_of_le h2 hm, lt_of_lt_of_le h3 hm⟩, hlt, hle⟩, hval⟩

lemma c6_exact_triple_budget (k : ℕ) :
    (Finset.greedySidon k - 1 - k) +
    (∑ x ∈ (Finset.Ico 1 (Finset.greedySidon k)) \ (Finset.range k).image Finset.greedySidon,
      (c4_mult k x - 1)) +
    ((c3_tripleSet k).filter (fun t => Finset.greedySidon k ≤ c3_forbVal t)).card =
    Nat.choose (k + 1) 3 := by
  set S := (Finset.Ico 1 (Finset.greedySidon k)) \ (Finset.range k).image Finset.greedySidon
  have hsub : (Finset.range k).image Finset.greedySidon ⊆ Finset.Ico 1 (Finset.greedySidon k) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Ico]
    exact ⟨by rw [← c2_greedySidon_zero]; exact c3_greedySidon_strictMono.monotone (Nat.zero_le _),
      c3_greedySidon_strictMono hm⟩
  have hcardS : S.card = Finset.greedySidon k - 1 - k := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Ico,
      Finset.card_image_of_injective _ c3_greedySidon_strictMono.injective, Finset.card_range]
  have hsplit : S.card + ∑ x ∈ S, (c4_mult k x - 1) = ∑ x ∈ S, c4_mult k x := by
    have h1 : ∑ x ∈ S, (1 + (c4_mult k x - 1)) = ∑ x ∈ S, c4_mult k x :=
      Finset.sum_congr rfl (fun x hx => by have hc := c5_greedy_forb_cover k x hx; omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1
  have hsum : ∑ x ∈ S, c4_mult k x =
      ((c3_tripleSet k).filter (fun t => c3_forbVal t < Finset.greedySidon k)).card :=
    c6_exact_forb_sum_eq k
  have hpart := Finset.card_filter_add_card_filter_not (s := c3_tripleSet k)
    (p := fun t => c3_forbVal t < Finset.greedySidon k)
  have hnot : (c3_tripleSet k).filter (fun t => ¬ c3_forbVal t < Finset.greedySidon k) =
      (c3_tripleSet k).filter (fun t => Finset.greedySidon k ≤ c3_forbVal t) := by
    congr 1; ext t; omega
  rw [hnot, c3_tripleSet_card] at hpart
  omega

lemma c6_six_mul_cubic_upper (n : ℕ) :
    6 * Finset.greedySidon n ≤ n ^ 3 + 5 * n + 6 := by
  have h1 := c5_greedySidon_cubic_upper n
  have h6 := c6_choose_three_mul_six n
  cases n with
  | zero =>
    rw [c2_greedySidon_zero]
    decide
  | succ m =>
    have hm : m + 1 - 1 = m := by omega
    rw [hm] at h6
    nlinarith

lemma c6_overshoot_box_card (k m L : ℕ) (hLm : L < m) (hmk : m < k)
    (hcond : Finset.greedySidon k + Finset.greedySidon L ≤ 2 * Finset.greedySidon m) :
    (L + 1) * Nat.choose (k - m + 1) 2 ≤
      ((c3_tripleSet k).filter (fun t => Finset.greedySidon k ≤ c3_forbVal t)).card := by
  let P : Finset (ℕ × ℕ) :=
    ((Finset.range (k - m)).sigma (fun d => Finset.range (d + 1))).image (fun p => (m + p.2, m + p.1))
  let B : Finset (ℕ × ℕ × ℕ) := Finset.range (L + 1) ×ˢ P
  have hPcard : P.card = Nat.choose (k - m + 1) 2 := by
    have hinj : Function.Injective (fun p : Σ _ : ℕ, ℕ => (m + p.2, m + p.1)) := by
      rintro ⟨d1, c1⟩ ⟨d2, c2⟩ h
      simp only [Prod.mk.injEq] at h
      have hd : d1 = d2 := by omega
      have hc : c1 = c2 := by omega
      subst hd; subst hc; rfl
    rw [Finset.card_image_of_injective _ hinj, Finset.card_sigma]
    have hsum : ∑ d ∈ Finset.range (k - m), (Finset.range (d + 1)).card =
        ∑ d ∈ Finset.range (k - m), (d + 1) :=
      Finset.sum_congr rfl (fun d _ => Finset.card_range (d + 1))
    rw [hsum]
    have h2 := c3_sum_range_eq_choose_two (k - m + 1)
    rw [Finset.sum_range_succ'] at h2
    omega
  have hBcard : B.card = (L + 1) * Nat.choose (k - m + 1) 2 := by
    rw [Finset.card_product, Finset.card_range, hPcard]
  rw [← hBcard]
  refine Finset.card_le_card ?_
  intro t ht
  simp only [B, P, Finset.mem_product, Finset.mem_range, Finset.mem_image, Finset.mem_sigma] at ht
  rcases ht with ⟨hl, ⟨⟨d, c⟩, ⟨hd, hc⟩, hp⟩⟩
  dsimp only at hd hc hp
  have hi : t.2.1 = m + c := (congrArg Prod.fst hp).symm
  have hj : t.2.2 = m + d := (congrArg Prod.snd hp).symm
  simp only [Finset.mem_filter, c3_tripleSet, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, ?_⟩
  have hal : Finset.greedySidon t.1 ≤ Finset.greedySidon L :=
    c3_greedySidon_strictMono.monotone (by omega)
  have hai : Finset.greedySidon m ≤ Finset.greedySidon t.2.1 :=
    c3_greedySidon_strictMono.monotone (by omega)
  have haj : Finset.greedySidon m ≤ Finset.greedySidon t.2.2 :=
    c3_greedySidon_strictMono.monotone (by omega)
  unfold c3_forbVal
  omega

lemma c6_cubic_sub_overshoot (k m L : ℕ) (hLm : L < m) (hmk : m < k)
    (hcond : Finset.greedySidon k + Finset.greedySidon L ≤ 2 * Finset.greedySidon m) :
    Finset.greedySidon k - 1 - k + (L + 1) * Nat.choose (k - m + 1) 2 ≤ Nat.choose (k + 1) 3 := by
  have hb := c6_exact_triple_budget k
  have ho := c6_overshoot_box_card k m L hLm hmk hcond
  omega

lemma c6_block_beat_mian_chowla (k : ℕ) (hk : 8 ≤ k) :
    180 * Finset.greedySidon k ≤ 29 * (k + 1) ^ 3 ∨
    180 * Finset.greedySidon (5 * k / 6) ≤ 29 * (5 * k / 6 + 1) ^ 3 := by
  set m := 5 * k / 6
  set L := 2 * k / 5
  have hLm : L < m := by omega
  have hmk : m < k := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  by_cases h1 : 20 * Finset.greedySidon m < 11 * Finset.greedySidon (8 + r)
  · right
    have hak := c6_six_mul_cubic_upper (8 + r)
    have hm_ge : 5 * (8 + r) + 1 ≤ 6 * (m + 1) := by omega
    have hpow : (5 * (8 + r) + 1) ^ 3 ≤ (6 * (m + 1)) ^ 3 := Nat.pow_le_pow_left hm_ge 3
    have hpow2 : (6 * (m + 1)) ^ 3 = 216 * (m + 1) ^ 3 := by ring
    have hpoly : 7128 * ((8 + r) ^ 3 + 5 * (8 + r) + 6) ≤ 58 * (5 * (8 + r) + 1) ^ 3 := by
      ring_nf
      omega
    have hstep : 120 * Finset.greedySidon m ≤ 11 * ((8 + r) ^ 3 + 5 * (8 + r) + 6) := by omega
    omega
  · left
    by_cases h2 : Finset.greedySidon (8 + r) < 10 * Finset.greedySidon L
    · have haL := c6_six_mul_cubic_upper L
      have hL_le : 5 * L ≤ 2 * (8 + r) := by omega
      have hpow : (5 * L) ^ 3 ≤ (2 * (8 + r)) ^ 3 := Nat.pow_le_pow_left hL_le 3
      have hpowL : (5 * L) ^ 3 = 125 * L ^ 3 := by ring
      have hpowk : (2 * (8 + r)) ^ 3 = 8 * (8 + r) ^ 3 := by ring
      have h750 : 750 * Finset.greedySidon L ≤ 8 * (8 + r) ^ 3 + 250 * (8 + r) + 750 := by omega
      have hpoly : 12 * (8 * (8 + r) ^ 3 + 250 * (8 + r) + 750) ≤ 145 * (8 + r + 1) ^ 3 := by
        ring_nf
        omega
      omega
    · have hcond : Finset.greedySidon (8 + r) + Finset.greedySidon L ≤ 2 * Finset.greedySidon m := by
        omega
      have hsub := c6_cubic_sub_overshoot (8 + r) m L hLm hmk hcond
      have h6 := c6_choose_three_mul_six (8 + r)
      have h2c := c6_choose_two_mul_two (8 + r - m + 1)
      have hrsub : 8 + r - 1 = 7 + r := by omega
      have hkm1 : 8 + r - m + 1 - 1 = 8 + r - m := by omega
      rw [hrsub] at h6
      rw [hkm1] at h2c
      have hL_ge : 2 * (8 + r) + 1 ≤ 5 * (L + 1) := by omega
      have hkm_ge : 8 + r ≤ 6 * (8 + r - m) := by omega
      have hkm_ge1 : 8 + r + 6 ≤ 6 * (8 + r - m + 1) := by omega
      have hbox_mul : (2 * (8 + r) + 1) * (8 + r + 6) * (8 + r) ≤
          (5 * (L + 1)) * (6 * (8 + r - m + 1)) * (6 * (8 + r - m)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hL_ge hkm_ge1) hkm_ge
      have hbox_eq : (5 * (L + 1)) * (6 * (8 + r - m + 1)) * (6 * (8 + r - m)) =
          180 * ((L + 1) * ((8 + r - m + 1) * (8 + r - m))) := by ring
      have hbox_eq2 : 360 * ((L + 1) * Nat.choose (8 + r - m + 1) 2) =
          180 * ((L + 1) * (2 * Nat.choose (8 + r - m + 1) 2)) := by ring
      have hbox : (2 * (8 + r) + 1) * (8 + r + 6) * (8 + r) ≤
          360 * ((L + 1) * Nat.choose (8 + r - m + 1) 2) := by
        rw [hbox_eq2, h2c, ← hbox_eq]
        exact hbox_mul
      have hpoly : 60 * ((8 + r + 1) * (8 + r) * (7 + r)) + 360 * (8 + r + 1) ≤
          58 * (8 + r + 1) ^ 3 + (2 * (8 + r) + 1) * (8 + r + 6) * (8 + r) := by
        ring_nf
        omega
      omega

lemma c6_frequently_beat_mian_chowla (N : ℕ) :
    ∃ n, N ≤ n ∧ 180 * Finset.greedySidon n ≤ 29 * (n + 1) ^ 3 := by
  let k := max (2 * N) 8
  have hk : 8 ≤ k := le_max_right _ _
  rcases c6_block_beat_mian_chowla k hk with h1 | h2
  · exact ⟨k, by omega, h1⟩
  · exact ⟨5 * k / 6, by omega, h2⟩

lemma c6_frequently_ncard_beat_mian_chowla (M : ℕ) :
    ∃ n, M ≤ n ∧ 180 * n ≤ 29 * (Set.range Finset.greedySidon ∩ Set.Icc 1 n).ncard ^ 3 := by
  rcases c6_frequently_beat_mian_chowla M with ⟨m, hm, hbound⟩
  refine ⟨Finset.greedySidon m, ?_, ?_⟩
  · have hge : m ≤ Finset.greedySidon m := c3_greedySidon_strictMono.id_le m
    omega
  · have hnc : m + 1 ≤ (Set.range Finset.greedySidon ∩ Set.Icc 1 (Finset.greedySidon m)).ncard :=
      c1_ncard_ge_of_strictMono Finset.greedySidon c3_greedySidon_strictMono
        (by rw [c2_greedySidon_zero]) m (Finset.greedySidon m) le_rfl
    have hpow : (m + 1) ^ 3 ≤ (Set.range Finset.greedySidon ∩ Set.Icc 1 (Finset.greedySidon m)).ncard ^ 3 :=
      Nat.pow_le_pow_left hnc 3
    omega

lemma c7_isBigO_cbrt :
    (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun N : ℕ => ((Set.range Finset.greedySidon ∩ Set.Icc 1 N).ncard : ℝ)) := by
  have h0 : 1 ≤ Finset.greedySidon 0 := by
    rw [c2_greedySidon_zero]
  have hbound : ∀ k : ℕ, (Finset.greedySidon k : ℝ) ≤ (1 : ℝ) * (((k : ℝ) + 1) ^ (3 : ℝ)) := by
    intro k
    have h6 : 6 * Finset.greedySidon k ≤ k ^ 3 + 5 * k + 6 := c6_six_mul_cubic_upper k
    have hle : Finset.greedySidon k ≤ (k + 1) ^ 3 := by
      have hpoly : k ^ 3 + 5 * k + 6 ≤ 6 * (k + 1) ^ 3 := by
        ring_nf
        omega
      omega
    have hreal : (Finset.greedySidon k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 : ℕ) := by
      exact_mod_cast hle
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [one_mul, h3, Real.rpow_natCast]
    simpa only [Nat.cast_add, Nat.cast_one] using hreal
  exact c1_isBigO_pow_of_poly_upper Finset.greedySidon c3_greedySidon_strictMono h0 3 1
    (by norm_num) (by norm_num) hbound

lemma c7_prefix_excess_lower (k r : ℕ) (hrk : r ≤ k) :
    (Finset.greedySidon k - 1 - k) + Nat.choose (r + 1) 3 ≤
      Nat.choose (k + 1) 3 + 2 * Finset.greedySidon r := by
  by_cases h2 : 2 * Finset.greedySidon r ≤ Finset.greedySidon k
  · set S := (Finset.Ico 1 (Finset.greedySidon k)) \ (Finset.range k).image Finset.greedySidon
    set U := S.filter (fun x => x < 2 * Finset.greedySidon r)
    have hsub : c3_tripleSet r ⊆ (c3_tripleSet k).filter (fun t => c3_forbVal t ∈ U) := by
      intro t ht
      simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      rcases ht with ⟨⟨h1, h2r, h3r⟩, hlt, hle⟩
      have hmono := c3_greedySidon_strictMono
      have h0 : 1 ≤ Finset.greedySidon 0 := by rw [c2_greedySidon_zero]
      have ha_pos : 1 ≤ Finset.greedySidon t.2.2 := le_trans h0 (hmono.monotone (Nat.zero_le _))
      have ha12 : Finset.greedySidon t.1 < Finset.greedySidon t.2.1 := hmono hlt
      have ha_r1 : Finset.greedySidon t.2.1 < Finset.greedySidon r := hmono h2r
      have ha_r2 : Finset.greedySidon t.2.2 < Finset.greedySidon r := hmono h3r
      have hf_ge1 : 1 ≤ c3_forbVal t := by
        simp only [c3_forbVal]
        omega
      have hf_lt2r : c3_forbVal t < 2 * Finset.greedySidon r := by
        simp only [c3_forbVal]
        omega
      have hf_ltk : c3_forbVal t < Finset.greedySidon k := lt_of_lt_of_le hf_lt2r h2
      have htk : t ∈ c3_tripleSet k := by
        simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨lt_of_lt_of_le h1 hrk, lt_of_lt_of_le h2r hrk, lt_of_lt_of_le h3r hrk⟩, hlt, hle⟩
      have hnot_img : c3_forbVal t ∉ (Finset.range k).image Finset.greedySidon := by
        intro himg
        rw [Finset.mem_image] at himg
        rcases himg with ⟨m, hm, hmeq⟩
        rw [Finset.mem_range] at hm
        have hzero : c4_mult k (Finset.greedySidon m) = 0 := c5_mult_eq_zero_of_mem k m (le_of_lt hm)
        have hpos : 0 < c4_mult k (Finset.greedySidon m) := by
          rw [c4_mult, Finset.card_pos]
          exact ⟨t, Finset.mem_filter.mpr ⟨htk, hmeq.symm⟩⟩
        omega
      refine ⟨⟨⟨lt_of_lt_of_le h1 hrk, lt_of_lt_of_le h2r hrk, lt_of_lt_of_le h3r hrk⟩, hlt, hle⟩, ?_⟩
      simp only [U, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ico]
      exact ⟨⟨⟨hf_ge1, hf_ltk⟩, hnot_img⟩, hf_lt2r⟩
    have hcard_le : Nat.choose (r + 1) 3 ≤ ∑ x ∈ U, c4_mult k x := by
      rw [← c3_tripleSet_card r]
      calc (c3_tripleSet r).card
          ≤ ((c3_tripleSet k).filter (fun t => c3_forbVal t ∈ U)).card := Finset.card_le_card hsub
        _ = ∑ x ∈ U, c4_mult k x := by
            rw [← Finset.sum_card_fiberwise_eq_card_filter (s := c3_tripleSet k) (t := U) (g := c3_forbVal)]
            rfl
    have hsum_split : ∑ x ∈ U, c4_mult k x = U.card + ∑ x ∈ U, (c4_mult k x - 1) := by
      have h1 : ∀ x ∈ U, c4_mult k x = 1 + (c4_mult k x - 1) := by
        intro x hx
        have hge : 1 ≤ c4_mult k x := c5_greedy_forb_cover k x (Finset.mem_filter.mp hx).1
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hU_card : U.card ≤ 2 * Finset.greedySidon r := by
      have hU_sub : U ⊆ Finset.range (2 * Finset.greedySidon r) := by
        intro x hx
        rw [Finset.mem_range]
        exact (Finset.mem_filter.mp hx).2
      exact le_trans (Finset.card_le_card hU_sub) (by rw [Finset.card_range])
    have hexcess : ∑ x ∈ U, (c4_mult k x - 1) ≤ ∑ x ∈ S, (c4_mult k x - 1) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hbud : (Finset.greedySidon k - 1 - k) + (∑ x ∈ S, (c4_mult k x - 1)) +
        ((c3_tripleSet k).filter (fun t => Finset.greedySidon k ≤ c3_forbVal t)).card =
        Nat.choose (k + 1) 3 := c6_exact_triple_budget k
    omega
  · have hup : Finset.greedySidon k ≤ Nat.choose (k + 1) 3 + k + 1 := c5_greedySidon_cubic_upper k
    have hch : Nat.choose (r + 1) 3 ≤ Nat.choose (k + 1) 3 := Nat.choose_le_choose 3 (Nat.add_le_add_right hrk 1)
    omega

lemma c7_tail_triples_card (k m : ℕ) (hmk : m ≤ k) :
    ((c3_tripleSet k).filter (fun t => m ≤ t.2.2)).card =
      Nat.choose (k + 1) 3 - Nat.choose (m + 1) 3 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := c3_tripleSet k) (p := fun t => m ≤ t.2.2)
  have heq : (c3_tripleSet k).filter (fun t => ¬ m ≤ t.2.2) = c3_tripleSet m := by
    ext t
    simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  rw [heq, c3_tripleSet_card k, c3_tripleSet_card m] at hsplit
  omega

lemma c7_high_box_card_le (k a b c d L : ℕ) :
    ((c3_tripleSet k).filter (fun t =>
        t.1 < L ∧ a ≤ t.2.1 ∧ t.2.1 < b ∧ c ≤ t.2.2 ∧ t.2.2 < d)).card ≤
      L * (if a = c ∧ b = d then Nat.choose (b - a + 1) 2 else (b - a) * (d - c)) := by
  split_ifs with hdiag
  · rcases hdiag with ⟨rfl, rfl⟩
    have hsub : (c3_tripleSet k).filter (fun t =>
          t.1 < L ∧ a ≤ t.2.1 ∧ t.2.1 < b ∧ a ≤ t.2.2 ∧ t.2.2 < b) ⊆
        Finset.range L ×ˢ ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.1 ≤ p.2)) := by
      intro t ht
      simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at ht ⊢
      exact ⟨ht.2.1, ⟨⟨ht.2.2.1, ht.2.2.2.1⟩, ⟨ht.2.2.2.2.1, ht.2.2.2.2.2⟩⟩, ht.1.2.2⟩
    have hcard_tri : ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.1 ≤ p.2)).card =
        Nat.choose (b - a + 1) 2 := by
      have h2 : 2 * ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.1 ≤ p.2)).card =
          (b - a + 1) * (b - a) := by
        have hge : ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.2 ≤ p.1)).card =
            ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.1 ≤ p.2)).card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
          · intro p1 _ p2 _ heq
            exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · intro p hp
            refine ⟨(p.2, p.1), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        have hunion := Finset.card_union_add_card_inter
          ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.1 ≤ p.2))
          ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.2 ≤ p.1))
        have hu_eq : ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.1 ≤ p.2)) ∪
            ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.2 ≤ p.1)) =
            Finset.Ico a b ×ˢ Finset.Ico a b := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases le_total p.1 p.2 with hle | hle; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, hle⟩
        have hi_eq : ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.1 ≤ p.2)) ∩
            ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.2 ≤ p.1)) =
            (Finset.Ico a b).image (fun x => (x, x)) := by
          ext p
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨hp1, _⟩, h12⟩, ⟨_, h21⟩⟩
            have heq : p.1 = p.2 := le_antisymm h12 h21
            exact ⟨p.1, hp1, Prod.ext rfl heq⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨⟨hx, hx⟩, le_rfl⟩⟩
        have hdiag_card : ((Finset.Ico a b).image (fun x => (x, x))).card = b - a := by
          rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h), Nat.card_Ico]
        rw [hu_eq, hi_eq, hge, Finset.card_product, Nat.card_Ico, hdiag_card] at hunion
        ring_nf at hunion ⊢
        omega
      have hc := c6_choose_two_mul_two (b - a + 1)
      have hsub1 : b - a + 1 - 1 = b - a := by omega
      rw [hsub1] at hc
      omega
    calc ((c3_tripleSet k).filter (fun t =>
            t.1 < L ∧ a ≤ t.2.1 ∧ t.2.1 < b ∧ a ≤ t.2.2 ∧ t.2.2 < b)).card
        ≤ (Finset.range L ×ˢ ((Finset.Ico a b ×ˢ Finset.Ico a b).filter (fun p => p.1 ≤ p.2))).card :=
          Finset.card_le_card hsub
      _ = L * Nat.choose (b - a + 1) 2 := by
          rw [Finset.card_product, Finset.card_range, hcard_tri]
  · have hsub : (c3_tripleSet k).filter (fun t =>
          t.1 < L ∧ a ≤ t.2.1 ∧ t.2.1 < b ∧ c ≤ t.2.2 ∧ t.2.2 < d) ⊆
        Finset.range L ×ˢ (Finset.Ico a b ×ˢ Finset.Ico c d) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at ht ⊢
      exact ⟨ht.2.1, ⟨ht.2.2.1, ht.2.2.2.1⟩, ⟨ht.2.2.2.2.1, ht.2.2.2.2.2⟩⟩
    calc ((c3_tripleSet k).filter (fun t =>
            t.1 < L ∧ a ≤ t.2.1 ∧ t.2.1 < b ∧ c ≤ t.2.2 ∧ t.2.2 < d)).card
        ≤ (Finset.range L ×ˢ (Finset.Ico a b ×ˢ Finset.Ico c d)).card := Finset.card_le_card hsub
      _ = L * ((b - a) * (d - c)) := by
          rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico, Nat.card_Ico]

lemma c7_high_interval_cover_card (k u_num u_den : ℕ) (hu_pos : 0 < u_num) (hu_le : u_num ≤ u_den) :
    (u_den - u_num) * Finset.greedySidon k ≤
      u_den * (((c3_tripleSet k).filter (fun t => u_num * Finset.greedySidon k ≤ u_den * c3_forbVal t)).card + k + 1) := by
  set a := Finset.greedySidon k
  set lo := (u_num * a + u_den - 1) / u_den
  set S_high := (Finset.Ico lo a) \ (Finset.range k).image Finset.greedySidon
  have ha_pos : 1 ≤ a := by
    have h0 : 1 ≤ Finset.greedySidon 0 := by rw [c2_greedySidon_zero]
    exact le_trans h0 (c3_greedySidon_strictMono.monotone (Nat.zero_le k))
  have hlo_pos : 1 ≤ lo := by
    have h1 : 1 ≤ u_num * a := Nat.mul_pos hu_pos ha_pos
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlo_le_a : lo ≤ a := by
    have hmul : u_num * a ≤ u_den * a := Nat.mul_le_mul_right a hu_le
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
  have hlo_mul_ge : u_num * a ≤ u_den * lo := by
    have hrem : u_den * lo + (u_num * a + u_den - 1) % u_den = u_num * a + u_den - 1 :=
      Nat.div_add_mod (u_num * a + u_den - 1) u_den
    have hlt := Nat.mod_lt (u_num * a + u_den - 1) (by omega : 0 < u_den)
    omega
  have hlo_mul_le : u_den * lo ≤ u_num * a + u_den - 1 := Nat.mul_div_le _ _
  have hS_card : a - lo ≤ S_high.card + k := by
    have hsub_card : (Finset.Ico lo a).card - ((Finset.range k).image Finset.greedySidon).card ≤ S_high.card :=
      Finset.le_card_sdiff _ _
    have hico : (Finset.Ico lo a).card = a - lo := Nat.card_Ico lo a
    have himg : ((Finset.range k).image Finset.greedySidon).card ≤ k :=
      le_trans Finset.card_image_le (by rw [Finset.card_range])
    omega
  have hS_le_triples : S_high.card ≤
      ((c3_tripleSet k).filter (fun t => u_num * a ≤ u_den * c3_forbVal t)).card := by
    have h1 : S_high.card ≤ ∑ x ∈ S_high, c4_mult k x := by
      calc S_high.card = ∑ _x ∈ S_high, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ S_high, c4_mult k x := by
            refine Finset.sum_le_sum fun x hx => ?_
            apply c5_greedy_forb_cover k x
            simp only [S_high, Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢
            exact ⟨⟨le_trans hlo_pos hx.1.1, hx.1.2⟩, hx.2⟩
    have h2 : ∑ x ∈ S_high, c4_mult k x = ((c3_tripleSet k).filter (fun t => c3_forbVal t ∈ S_high)).card := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter (s := c3_tripleSet k) (t := S_high) (g := c3_forbVal)]
      rfl
    have h3 : (c3_tripleSet k).filter (fun t => c3_forbVal t ∈ S_high) ⊆
        (c3_tripleSet k).filter (fun t => u_num * a ≤ u_den * c3_forbVal t) := by
      intro t ht
      simp only [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      have hxlo : lo ≤ c3_forbVal t := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp ht.2).1).1
      exact le_trans hlo_mul_ge (Nat.mul_le_mul_left u_den hxlo)
    exact le_trans (le_trans h1 (le_of_eq h2)) (Finset.card_le_card h3)
  have hmul_sub : (u_den - u_num) * a = u_den * a - u_num * a := Nat.sub_mul u_den u_num a
  have hmul_a : u_den * a ≤ u_den * (S_high.card + k) + u_den * lo := by
    have : a ≤ S_high.card + k + lo := by omega
    calc u_den * a ≤ u_den * (S_high.card + k + lo) := Nat.mul_le_mul_left u_den this
      _ = u_den * (S_high.card + k) + u_den * lo := Nat.mul_add _ _ _
  have hmul_tr : u_den * (S_high.card + k + 1) ≤
      u_den * (((c3_tripleSet k).filter (fun t => u_num * a ≤ u_den * c3_forbVal t)).card + k + 1) :=
    Nat.mul_le_mul_left u_den (by omega)
  have hmul_step : u_den * (S_high.card + k) + u_den = u_den * (S_high.card + k + 1) := by ring
  omega

lemma c8_overshoot_cap_bound (k m L : ℕ) (hLm : L < m) (hmk : m < k)
    (h_big : Nat.choose (k + 1) 3 < (Finset.greedySidon k - 1 - k) + (L + 1) * Nat.choose (k - m + 1) 2) :
    2 * Finset.greedySidon m < Finset.greedySidon k + Finset.greedySidon L := by
  by_contra h
  push Not at h
  have h1 := c6_cubic_sub_overshoot k m L hLm hmk h
  omega

lemma c8_twelve_mul_le_of_cap (k m L j : ℕ) (hjm : j ≤ m)
    (hcap : 2 * Finset.greedySidon m < Finset.greedySidon k + Finset.greedySidon L) :
    12 * Finset.greedySidon j ≤ k ^ 3 + L ^ 3 + 5 * k + 5 * L + 12 := by
  have hj : Finset.greedySidon j ≤ Finset.greedySidon m := c3_greedySidon_strictMono.monotone hjm
  have hk := c6_six_mul_cubic_upper k
  have hL := c6_six_mul_cubic_upper L
  omega

lemma c8_card_filter_le_boxes_aux (k : ℕ)
    (Q : ℕ × ℕ × ℕ → Prop) [DecidablePred Q]
    (boxes : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hcov : ∀ t ∈ c3_tripleSet k, Q t →
      ∃ bx ∈ boxes, t.1 < bx.2.2.2.2 ∧ bx.1 ≤ t.2.1 ∧ t.2.1 < bx.2.1 ∧ bx.2.2.1 ≤ t.2.2 ∧ t.2.2 < bx.2.2.2.1) :
    ((c3_tripleSet k).filter Q).card ≤
      (boxes.map (fun bx => bx.2.2.2.2 *
        (if bx.1 = bx.2.2.1 ∧ bx.2.1 = bx.2.2.2.1
         then Nat.choose (bx.2.1 - bx.1 + 1) 2
         else (bx.2.1 - bx.1) * (bx.2.2.2.1 - bx.2.2.1)))).sum := by
  induction boxes generalizing Q with
  | nil =>
    have hempty : (c3_tripleSet k).filter Q = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht hQ
      obtain ⟨bx, hmem, _⟩ := hcov t ht hQ
      simp only [List.not_mem_nil] at hmem
    rw [hempty, Finset.card_empty]
    simp only [List.map_nil, List.sum_nil, le_refl]
  | cons bx rest ih =>
    rcases bx with ⟨a, b, c, d, L⟩
    let Pbx : ℕ × ℕ × ℕ → Prop := fun t => t.1 < L ∧ a ≤ t.2.1 ∧ t.2.1 < b ∧ c ≤ t.2.2 ∧ t.2.2 < d
    have hsplit : ((c3_tripleSet k).filter Q).card ≤
        ((c3_tripleSet k).filter Pbx).card + ((c3_tripleSet k).filter (fun t => Q t ∧ ¬ Pbx t)).card := by
      calc ((c3_tripleSet k).filter Q).card
          ≤ (((c3_tripleSet k).filter Pbx) ∪ ((c3_tripleSet k).filter (fun t => Q t ∧ ¬ Pbx t))).card := by
            apply Finset.card_le_card
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_union] at ht ⊢
            by_cases hP : Pbx t
            · exact Or.inl ⟨ht.1, hP⟩
            · exact Or.inr ⟨ht.1, ht.2, hP⟩
        _ ≤ _ := Finset.card_union_le _ _
    have h1 := c7_high_box_card_le k a b c d L
    have h2 := ih (fun t => Q t ∧ ¬ Pbx t) (by
      intro t ht hQn
      obtain ⟨bx', hmem, hcond⟩ := hcov t ht hQn.1
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact (hQn.2 hcond).elim
      · exact ⟨bx', hmem', hcond⟩)
    simp only [List.map_cons, List.sum_cons]
    exact le_trans hsplit (Nat.add_le_add h1 h2)

lemma c8_forb_l_choose_bound (k u_num u_den : ℕ)
    (t : ℕ × ℕ × ℕ) (ht : t ∈ c3_tripleSet k)
    (hhigh : u_num * Finset.greedySidon k ≤ u_den * c3_forbVal t) :
    u_den * (Finset.greedySidon k - 1 - k + Nat.choose (t.1 + 1) 3) + 2 * u_num * Finset.greedySidon k ≤
      u_den * Nat.choose (k + 1) 3 + 2 * u_den * (Finset.greedySidon t.2.1 + Finset.greedySidon t.2.2) := by
  have ht_mem : t.1 < k ∧ t.1 < t.2.1 := by
    simp only [c3_tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    exact ⟨ht.1.1, ht.2.1⟩
  have hlt : Finset.greedySidon t.1 < Finset.greedySidon t.2.1 :=
    c3_greedySidon_strictMono ht_mem.2
  have hforb_add : c3_forbVal t + Finset.greedySidon t.1 =
      Finset.greedySidon t.2.1 + Finset.greedySidon t.2.2 := by
    simp only [c3_forbVal]
    omega
  have h1 : u_num * Finset.greedySidon k + u_den * Finset.greedySidon t.1 ≤
      u_den * (Finset.greedySidon t.2.1 + Finset.greedySidon t.2.2) := by
    rw [← hforb_add, Nat.mul_add]
    exact Nat.add_le_add_right hhigh _
  have h2 := Nat.mul_le_mul_left u_den (c7_prefix_excess_lower k t.1 (le_of_lt ht_mem.1))
  linarith

lemma c8_card_filter_le_boxes (k m_tail : ℕ) (hmk : m_tail ≤ k)
    (Q : ℕ × ℕ × ℕ → Prop) [DecidablePred Q]
    (boxes : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hcov : ∀ t ∈ c3_tripleSet k, Q t → m_tail ≤ t.2.2 ∨
      ∃ bx ∈ boxes, t.1 < bx.2.2.2.2 ∧ bx.1 ≤ t.2.1 ∧ t.2.1 < bx.2.1 ∧ bx.2.2.1 ≤ t.2.2 ∧ t.2.2 < bx.2.2.2.1) :
    ((c3_tripleSet k).filter Q).card ≤
      (Nat.choose (k + 1) 3 - Nat.choose (m_tail + 1) 3) +
      (boxes.map (fun bx => bx.2.2.2.2 *
        (if bx.1 = bx.2.2.1 ∧ bx.2.1 = bx.2.2.2.1
         then Nat.choose (bx.2.1 - bx.1 + 1) 2
         else (bx.2.1 - bx.1) * (bx.2.2.2.1 - bx.2.2.1)))).sum := by
  have hsplit : ((c3_tripleSet k).filter Q).card ≤
      ((c3_tripleSet k).filter (fun t => m_tail ≤ t.2.2)).card +
      ((c3_tripleSet k).filter (fun t => Q t ∧ ¬ (m_tail ≤ t.2.2))).card := by
    calc ((c3_tripleSet k).filter Q).card
        ≤ (((c3_tripleSet k).filter (fun t => m_tail ≤ t.2.2)) ∪
           ((c3_tripleSet k).filter (fun t => Q t ∧ ¬ (m_tail ≤ t.2.2)))).card := by
          apply Finset.card_le_card
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_union] at ht ⊢
          by_cases hmt : m_tail ≤ t.2.2
          · exact Or.inl ⟨ht.1, hmt⟩
          · exact Or.inr ⟨ht.1, ht.2, hmt⟩
      _ ≤ _ := Finset.card_union_le _ _
  have htail := c7_tail_triples_card k m_tail hmk
  have hbox := c8_card_filter_le_boxes_aux k (fun t => Q t ∧ ¬ (m_tail ≤ t.2.2)) boxes (by
    intro t ht hQn
    rcases hcov t ht hQn.1 with hmt | hex
    · exact (hQn.2 hmt).elim
    · exact hex)
  rw [htail] at hsplit
  exact le_trans hsplit (Nat.add_le_add_left hbox _)

lemma c9_probe_triple (k : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ c3_tripleSet k) :
    t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < k := by
  unfold c3_tripleSet at ht
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
  omega

def c9_adjPairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: rest => (a, b) :: c9_adjPairs (b :: rest)
  | _ => []

lemma c9_mem_adjPairs (k G x : ℕ) :
    ∀ (a : ℕ) (rest : List ℕ),
      a * k / G ≤ x →
      x < (a :: rest).getLast (List.cons_ne_nil a rest) * k / G →
      ∃ p ∈ c9_adjPairs (a :: rest), p.1 * k / G ≤ x ∧ x < p.2 * k / G := by
  intro a rest
  induction rest generalizing a with
  | nil =>
    intro hlo hhi
    simp only [List.getLast_singleton] at hhi
    omega
  | cons b rest ih =>
    intro hlo hhi
    by_cases hx : x < b * k / G
    · exact ⟨(a, b), by simp only [c9_adjPairs, List.mem_cons, true_or], hlo, hx⟩
    · have hhi' : x < (b :: rest).getLast (List.cons_ne_nil b rest) * k / G := by
        simpa only [List.getLast_cons (List.cons_ne_nil b rest)] using hhi
      obtain ⟨p, hp, hp1, hp2⟩ := ih b (by omega) hhi'
      exact ⟨p, by simp only [c9_adjPairs, List.mem_cons]; exact Or.inr hp, hp1, hp2⟩

def c9_cap (B : ℕ) : ℕ := min (2 * B ^ 3) (1000 ^ 3 + 50 ^ 3)

def c9_boxOk (B D_hi Z : ℕ) : Bool :=
  decide (25 * (c9_cap B + c9_cap D_hi) + 50000 ≤ 38000000000 + 25 * Z ^ 3)

lemma c9_greedySidon_ge_succ (n : ℕ) : n + 1 ≤ Finset.greedySidon n := by
  induction n with
  | zero =>
    rw [c2_greedySidon_zero]
  | succ n ih =>
    have hlt : Finset.greedySidon n < Finset.greedySidon (n + 1) :=
      c3_greedySidon_strictMono (Nat.lt_succ_self n)
    omega

lemma c9_twelve_mul_cap_le (k B x : ℕ)
    (hcap : 2 * Finset.greedySidon (1999 * k / 2000) <
      Finset.greedySidon k + Finset.greedySidon (k / 20))
    (hxB : x < B * k / 1000) (hxtail : x < 1999 * k / 2000) :
    12 * 1000 ^ 3 * Finset.greedySidon x ≤ c9_cap B * k ^ 3 + (10 * k + 12) * 1000 ^ 3 := by
  have hxk : x ≤ k := by omega
  have h1 : 12 * 1000 ^ 3 * Finset.greedySidon x ≤ 2 * B ^ 3 * k ^ 3 + (10 * k + 12) * 1000 ^ 3 := by
    have h6 := c6_six_mul_cubic_upper x
    have hgx : 1000 * x ≤ B * k := by omega
    have hpow : (1000 * x) ^ 3 ≤ (B * k) ^ 3 := Nat.pow_le_pow_left hgx 3
    have hpow' : 1000 ^ 3 * x ^ 3 ≤ B ^ 3 * k ^ 3 := by
      simpa only [Nat.mul_pow] using hpow
    nlinarith
  have h2 : 12 * 1000 ^ 3 * Finset.greedySidon x ≤
      (1000 ^ 3 + 50 ^ 3) * k ^ 3 + (10 * k + 12) * 1000 ^ 3 := by
    have h12 := c8_twelve_mul_le_of_cap k (1999 * k / 2000) (k / 20) x (by omega) hcap
    have hgL : 1000 * (k / 20) ≤ 50 * k := by omega
    have hpow : (1000 * (k / 20)) ^ 3 ≤ (50 * k) ^ 3 := Nat.pow_le_pow_left hgL 3
    have hpow' : 1000 ^ 3 * (k / 20) ^ 3 ≤ 50 ^ 3 * k ^ 3 := by
      simpa only [Nat.mul_pow] using hpow
    have hLk : k / 20 ≤ k := by omega
    nlinarith
  unfold c9_cap
  rcases le_total (2 * B ^ 3) (1000 ^ 3 + 50 ^ 3) with hle | hle
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right hle]; exact h2

lemma c9_six_choose_le_cube (k : ℕ) : 6 * Nat.choose (k + 1) 3 ≤ k ^ 3 := by
  rw [c6_choose_three_mul_six]
  rcases k with _ | m
  · decide
  · have h : (m + 1 + 1) * (m + 1) * m ≤ (m + 1) ^ 3 := by nlinarith
    simpa only [Nat.add_sub_cancel] using h

lemma c9_cube_le_six_choose_add (n : ℕ) : n ^ 3 ≤ 6 * Nat.choose (n + 1) 3 + n := by
  rw [c6_choose_three_mul_six]
  rcases n with _ | m
  · decide
  · have h : (m + 1) ^ 3 = (m + 1 + 1) * (m + 1) * m + (m + 1) := by ring
    simpa only [Nat.add_sub_cancel] using le_of_eq h

def c9_scaleBox (k : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (s.1 * k / 1000, s.2.1 * k / 1000, s.2.2.1 * k / 1000, s.2.2.2.1 * k / 1000, s.2.2.2.2 * k / 1000 + 1)

def c9_boxVol (bx : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  bx.2.2.2.2 *
    (if bx.1 = bx.2.2.1 ∧ bx.2.1 = bx.2.2.2.1 then Nat.choose (bx.2.1 - bx.1 + 1) 2
     else (bx.2.1 - bx.1) * (bx.2.2.2.1 - bx.2.2.1))

def c9_specVol2 (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if s.1 = s.2.2.1 ∧ s.2.1 = s.2.2.2.1 then
    s.2.2.2.2 * (s.2.1 - s.1) * (s.2.1 - s.1)
  else
    2 * s.2.2.2.2 * (s.2.1 - s.1) * (s.2.2.2.1 - s.2.2.1)

lemma c9_mul_div_eq_iff (k a b : ℕ) (hk : 1000 ≤ k) :
    a * k / 1000 = b * k / 1000 ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a * k + 1000 ≤ b * k := by nlinarith only [hk, hlt]
      omega
    · have : b * k + 1000 ≤ a * k := by nlinarith only [hk, hgt]
      omega
  · rintro rfl; rfl

lemma c9_div_sub_bound (k a b : ℕ) (hab : a ≤ b) :
    1000 * (b * k / 1000 - a * k / 1000) ≤ (b - a) * k + 1000 := by
  have hle : a * k / 1000 ≤ b * k / 1000 := Nat.div_le_div_right (Nat.mul_le_mul_right k hab)
  have hba : (b - a) * k + a * k = b * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hab]
  omega

lemma c9_boxVol_le_specVol2 (k : ℕ) (hk : 1000 ≤ k) (s : ℕ × ℕ × ℕ × ℕ × ℕ)
    (hZ : s.2.2.2.2 ≤ 1000) (hab : s.1 ≤ s.2.1) (hb : s.2.1 ≤ 1000)
    (hcd : s.2.2.1 ≤ s.2.2.2.1) (hd : s.2.2.2.1 ≤ 1000) :
    2 * 1000 ^ 3 * c9_boxVol (c9_scaleBox k s) ≤ c9_specVol2 s * k ^ 3 + 14 * 1000 ^ 3 * k ^ 2 := by
  unfold c9_boxVol c9_scaleBox c9_specVol2
  simp only [c9_mul_div_eq_iff k _ _ hk]
  have hL : 1000 * (s.2.2.2.2 * k / 1000 + 1) ≤ s.2.2.2.2 * k + 1000 := by omega
  have hAB : 1000 * (s.2.1 * k / 1000 - s.1 * k / 1000) ≤ (s.2.1 - s.1) * k + 1000 :=
    c9_div_sub_bound k s.1 s.2.1 hab
  have hCD : 1000 * (s.2.2.2.1 * k / 1000 - s.2.2.1 * k / 1000) ≤ (s.2.2.2.1 - s.2.2.1) * k + 1000 :=
    c9_div_sub_bound k s.2.2.1 s.2.2.2.1 hcd
  set L := s.2.2.2.2 * k / 1000 + 1
  set dx := s.2.1 * k / 1000 - s.1 * k / 1000
  set dy := s.2.2.2.1 * k / 1000 - s.2.2.1 * k / 1000
  set Z := s.2.2.2.2
  set wx := s.2.1 - s.1
  set wy := s.2.2.2.1 - s.2.2.1
  have hwx : wx ≤ 1000 := by omega
  have hwy : wy ≤ 1000 := by omega
  have hk1 : k ≤ k ^ 2 := by nlinarith only [hk]
  have hk0 : 1 ≤ k ^ 2 := by nlinarith only [hk]
  split_ifs with hdiag
  · have hch := c6_choose_two_mul_two (dx + 1)
    have hch' : 2 * Nat.choose (dx + 1) 2 = (dx + 1) * dx := by
      simpa only [Nat.add_sub_cancel] using hch
    have hLHS : 2 * 1000 ^ 3 * (L * Nat.choose (dx + 1) 2) =
        (1000 * L) * (1000 * dx + 1000) * (1000 * dx) := by
      have h1 : 2 * 1000 ^ 3 * (L * Nat.choose (dx + 1) 2) =
          1000 ^ 3 * L * (2 * Nat.choose (dx + 1) 2) := by ring
      rw [h1, hch']; ring
    rw [hLHS]
    have hprod : (1000 * L) * (1000 * dx + 1000) * (1000 * dx) ≤
        (Z * k + 1000) * (wx * k + 2000) * (wx * k + 1000) :=
      Nat.mul_le_mul (Nat.mul_le_mul hL (by omega)) hAB
    have hexp : (Z * k + 1000) * (wx * k + 2000) * (wx * k + 1000) =
        Z * wx * wx * k ^ 3 + (3000 * Z * wx + 1000 * wx * wx) * k ^ 2 +
          (2000000 * Z + 3000000 * wx) * k + 2000000000 := by ring
    have hc2 : (3000 * Z * wx + 1000 * wx * wx) * k ^ 2 ≤ 4 * 1000 ^ 3 * k ^ 2 := by
      have h : 3000 * Z * wx + 1000 * wx * wx ≤ 4 * 1000 ^ 3 := by nlinarith only [hZ, hwx]
      exact Nat.mul_le_mul_right (k ^ 2) h
    have hc1 : (2000000 * Z + 3000000 * wx) * k ≤ 5 * 1000 ^ 3 * k ^ 2 := by
      have h : 2000000 * Z + 3000000 * wx ≤ 5 * 1000 ^ 3 := by omega
      exact Nat.mul_le_mul h hk1
    linarith only [hprod, hexp, hc2, hc1, hk0]
  · have hLHS : 2 * 1000 ^ 3 * (L * (dx * dy)) =
        2 * ((1000 * L) * (1000 * dx) * (1000 * dy)) := by ring
    rw [hLHS]
    have hprod : 2 * ((1000 * L) * (1000 * dx) * (1000 * dy)) ≤
        2 * ((Z * k + 1000) * (wx * k + 1000) * (wy * k + 1000)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul hL hAB) hCD)
    have hexp : 2 * ((Z * k + 1000) * (wx * k + 1000) * (wy * k + 1000)) =
        2 * Z * wx * wy * k ^ 3 +
          2000 * (Z * wx + Z * wy + wx * wy) * k ^ 2 +
          2000000 * (Z + wx + wy) * k + 2000000000 := by ring
    have hc2 : 2000 * (Z * wx + Z * wy + wx * wy) * k ^ 2 ≤ 6 * 1000 ^ 3 * k ^ 2 := by
      have h : 2000 * (Z * wx + Z * wy + wx * wy) ≤ 6 * 1000 ^ 3 := by nlinarith only [hZ, hwx, hwy]
      exact Nat.mul_le_mul_right (k ^ 2) h
    have hc1 : 2000000 * (Z + wx + wy) * k ≤ 6 * 1000 ^ 3 * k ^ 2 := by
      have h : 2000000 * (Z + wx + wy) ≤ 6 * 1000 ^ 3 := by omega
      exact Nat.mul_le_mul h hk1
    linarith only [hprod, hexp, hc2, hc1, hk0]

lemma c9_sum_boxVol_le (k : ℕ) (hk : 1000 ≤ k) :
    ∀ (specs : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
      (∀ s ∈ specs, s.2.2.2.2 ≤ 1000 ∧ s.1 ≤ s.2.1 ∧ s.2.1 ≤ 1000 ∧
        s.2.2.1 ≤ s.2.2.2.1 ∧ s.2.2.2.1 ≤ 1000) →
      2 * 1000 ^ 3 * ((specs.map (c9_scaleBox k)).map c9_boxVol).sum ≤
        (specs.map c9_specVol2).sum * k ^ 3 + 14 * specs.length * 1000 ^ 3 * k ^ 2 := by
  intro specs
  induction specs with
  | nil =>
    intro _
    simp only [List.map_nil, List.sum_nil, List.length_nil, mul_zero, zero_mul, add_zero, le_refl]
  | cons s rest ih =>
    intro hmem
    have hs := hmem s (List.mem_cons_self)
    have hrest := ih (fun x hx => hmem x (List.mem_cons_of_mem s hx))
    have h1 := c9_boxVol_le_specVol2 k hk s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hL : 2 * 1000 ^ 3 * (c9_boxVol (c9_scaleBox k s) +
        ((rest.map (c9_scaleBox k)).map c9_boxVol).sum) =
        2 * 1000 ^ 3 * c9_boxVol (c9_scaleBox k s) +
        2 * 1000 ^ 3 * ((rest.map (c9_scaleBox k)).map c9_boxVol).sum := by ring
    have hR : (c9_specVol2 s + (rest.map c9_specVol2).sum) * k ^ 3 +
        14 * (rest.length + 1) * 1000 ^ 3 * k ^ 2 =
        (c9_specVol2 s * k ^ 3 + 14 * 1000 ^ 3 * k ^ 2) +
        ((rest.map c9_specVol2).sum * k ^ 3 + 14 * rest.length * 1000 ^ 3 * k ^ 2) := by ring
    omega

lemma c9_tail_bound (k : ℕ) (hk : 1000 ≤ k) :
    6 * 1000 ^ 3 * (Nat.choose (k + 1) 3 - Nat.choose (1999 * k / 2000 + 1) 3) ≤
      1500000 * k ^ 3 + 4 * 1000 ^ 3 * k ^ 2 := by
  set m := 1999 * k / 2000
  have hmk : m ≤ k := by omega
  have hch_k := c9_six_choose_le_cube k
  have hch_m := c9_cube_le_six_choose_add m
  have hsub : 6 * (Nat.choose (k + 1) 3 - Nat.choose (m + 1) 3) + 6 * Nat.choose (m + 1) 3 =
      6 * Nat.choose (k + 1) 3 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.choose_le_choose 3 (by omega))]
  have hm_ge : 1999 * k ≤ 2000 * m + 2000 := by omega
  have hpow : (1999 * k) ^ 3 ≤ (2000 * m + 2000) ^ 3 := Nat.pow_le_pow_left hm_ge 3
  have hexp : (2000 * m + 2000) ^ 3 =
      8 * 1000 ^ 3 * m ^ 3 + 24 * 1000 ^ 3 * m ^ 2 + 24 * 1000 ^ 3 * m + 8 * 1000 ^ 3 := by ring
  have hm2 : m ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hmk 2
  have hk1 : 1000 * k ≤ k ^ 2 := by nlinarith only [hk]
  have hk0 : 1000 ≤ k ^ 2 := by nlinarith only [hk]
  have h1999 : (1999 * k) ^ 3 = 7988005999 * k ^ 3 := by ring
  have h8 : 8 * (6 * 1000 ^ 3 * (Nat.choose (k + 1) 3 - Nat.choose (m + 1) 3)) ≤
      8 * (1500000 * k ^ 3 + 4 * 1000 ^ 3 * k ^ 2) := by
    linarith only [hch_k, hch_m, hsub, hpow, hexp, hm2, hk1, hk0, h1999, hmk]
  omega

lemma c10_box_cube_bound (k B D_hi Z : ℕ) (hk : 1000000 ≤ k)
    (hcap : 2 * Finset.greedySidon (1999 * k / 2000) <
      Finset.greedySidon k + Finset.greedySidon (k / 20))
    (hbig : 49999999 * k ^ 3 < 300000000 * Finset.greedySidon k)
    (hok : c9_boxOk B D_hi Z = true)
    (t : ℕ × ℕ × ℕ) (ht : t ∈ c3_tripleSet k)
    (hthi : 19 * Finset.greedySidon k ≤ 25 * c3_forbVal t)
    (hi : t.2.1 < B * k / 1000) (hj : t.2.2 < D_hi * k / 1000)
    (hjtail : t.2.2 < 1999 * k / 2000) :
    1000 ^ 3 * t.1 ^ 3 < Z ^ 3 * k ^ 3 := by
  have hpr := c9_probe_triple k t ht
  have hitail : t.2.1 < 1999 * k / 2000 := lt_of_le_of_lt hpr.2.1 hjtail
  have hforb := c8_forb_l_choose_bound k 19 25 t ht hthi
  have hge := c9_greedySidon_ge_succ k
  have hcube_l := c9_cube_le_six_choose_add t.1
  have hch_k := c9_six_choose_le_cube k
  have hci := c9_twelve_mul_cap_le k B t.2.1 hcap hi hitail
  have hcj := c9_twelve_mul_cap_le k D_hi t.2.2 hcap hj hjtail
  have hok' : 25 * (c9_cap B + c9_cap D_hi) + 50000 ≤ 38000000000 + 25 * Z ^ 3 := by
    simpa only [c9_boxOk, decide_eq_true_eq] using hok
  have hok_mul : (25 * (c9_cap B + c9_cap D_hi) + 50000) * k ^ 3 ≤
      (38000000000 + 25 * Z ^ 3) * k ^ 3 := Nat.mul_le_mul_right (k ^ 3) hok'
  have hk2 : 1000 ^ 3 ≤ k ^ 2 := by nlinarith
  have hk3 : 1000 ^ 3 * k ≤ k ^ 3 := by
    calc 1000 ^ 3 * k ≤ k ^ 2 * k := Nat.mul_le_mul_right k hk2
      _ = k ^ 3 := by ring
  have hk3' : 1000 ^ 3 ≤ k ^ 3 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hk3
  have hsub : 63 * Finset.greedySidon k + 25 * Nat.choose (t.1 + 1) 3 ≤
      25 * (k + 1) + 25 * Nat.choose (k + 1) 3 +
      50 * (Finset.greedySidon t.2.1 + Finset.greedySidon t.2.2) := by omega
  have hmul : 6 * 1000 ^ 3 * (63 * Finset.greedySidon k + 25 * Nat.choose (t.1 + 1) 3) ≤
      6 * 1000 ^ 3 * (25 * (k + 1) + 25 * Nat.choose (k + 1) 3 +
      50 * (Finset.greedySidon t.2.1 + Finset.greedySidon t.2.2)) :=
    Nat.mul_le_mul_left (6 * 1000 ^ 3) hsub
  have hl_lt : t.1 < k := lt_trans hpr.1 (lt_of_le_of_lt hpr.2.1 hpr.2.2)
  have hcap_sum : 25 * (c9_cap B + c9_cap D_hi) * k ^ 3 =
      25 * (c9_cap B * k ^ 3) + 25 * (c9_cap D_hi * k ^ 3) := by ring
  linarith only [hmul, hcube_l, hch_k, hci, hcj, hbig, hok_mul, hcap_sum, hk3, hk3', hl_lt]

lemma c10_box_empty (k B D_hi : ℕ) (hk : 1000000 ≤ k)
    (hcap : 2 * Finset.greedySidon (1999 * k / 2000) <
      Finset.greedySidon k + Finset.greedySidon (k / 20))
    (hbig : 49999999 * k ^ 3 < 300000000 * Finset.greedySidon k)
    (hok : c9_boxOk B D_hi 0 = true)
    (t : ℕ × ℕ × ℕ) (ht : t ∈ c3_tripleSet k)
    (hthi : 19 * Finset.greedySidon k ≤ 25 * c3_forbVal t)
    (hi : t.2.1 < B * k / 1000) (hj : t.2.2 < D_hi * k / 1000)
    (hjtail : t.2.2 < 1999 * k / 2000) : False := by
  have h := c10_box_cube_bound k B D_hi 0 hk hcap hbig hok t ht hthi hi hj hjtail
  omega

lemma c10_box_sound (k B D_hi Z : ℕ) (hk : 1000000 ≤ k)
    (hcap : 2 * Finset.greedySidon (1999 * k / 2000) <
      Finset.greedySidon k + Finset.greedySidon (k / 20))
    (hbig : 49999999 * k ^ 3 < 300000000 * Finset.greedySidon k)
    (hok : c9_boxOk B D_hi Z = true)
    (t : ℕ × ℕ × ℕ) (ht : t ∈ c3_tripleSet k)
    (hthi : 19 * Finset.greedySidon k ≤ 25 * c3_forbVal t)
    (hi : t.2.1 < B * k / 1000) (hj : t.2.2 < D_hi * k / 1000)
    (hjtail : t.2.2 < 1999 * k / 2000) :
    t.1 < Z * k / 1000 + 1 := by
  have h := c10_box_cube_bound k B D_hi Z hk hcap hbig hok t ht hthi hi hj hjtail
  by_contra hge
  push Not at hge
  have hzk : Z * k ≤ 1000 * t.1 := by omega
  have hpow : (Z * k) ^ 3 ≤ (1000 * t.1) ^ 3 := Nat.pow_le_pow_left hzk 3
  rw [mul_pow, mul_pow] at hpow
  omega
