import Mathlib

/-!
# Erdős Problem #774 (Pisier 1983) — Compactness, Non-Matroidal Witness, Dyadic-Block Unions & Linear-Independence Bridges

Standalone Mathlib-only formalization of **109 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #774 (Pisier's Problem, 1983)**:

> Is every proportionately dissociated infinite set $A \subseteq \mathbb{N}$ a finite union
> of dissociated sets?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Ultrafilter / Tychonoff Compactness Reduction** (`c1_compactness_dissociated_coloring`,
   `c1_target_of_finite_uniform_coloring`, `c4_finite_cover_of_uniform_finset_coloring`):
   reduces infinite finite-union cover to uniform finite `k`-colorability.
2. **Non-Matroidality & Logarithmic Density Bounds** (`c1_non_matroid_witness`,
   `c3_toy_matroid_defect_five`, `c1_pow_card_le_sum_add_one`, `c4_card_le_log_bound`,
   `c4_greedy_log_coloring`).
3. **Structured Closures & Linear-Independence Bridges** (`c2_finite_union_of_bounded_dyadic_blocks`,
   `c3_isDissociated_of_factorization_inj`, `c3_finite_union_of_bounded_factorization_fibers`,
   `c4_isDissociated_of_divisible_blocks`, `c4_coloring_of_divisible_blocks`,
   `c5_isDissociated_of_linearIndependent_rat`).
-/

open Finset

def Set.IsDissociated (A : Set ℕ) : Prop :=
  { S : Finset ℕ | (S : Set ℕ) ⊆ A }.InjOn fun S ↦ ∑ n ∈ S, n

def Set.IsProportionatelyDissociated (A : Set ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∀ (B : Finset ℕ), (B : Set ℕ) ⊆ A →
    ∃ S ⊆ B, #S ≥ c * #B ∧ (S : Set ℕ).IsDissociated

set_option linter.unusedVariables false


lemma c1_isDissociated_mono {S₁ S₂ : Set ℕ} (hsub : S₁ ⊆ S₂) (h : S₂.IsDissociated) :
    S₁.IsDissociated := by
  intro X hX Y hY hsum
  exact h (Set.Subset.trans hX hsub) (Set.Subset.trans hY hsub) hsum

lemma c1_isDissociated_empty : (∅ : Set ℕ).IsDissociated := by
  intro X hX Y hY _
  ext a
  constructor <;> intro ha
  · exact False.elim (hX (Finset.mem_coe.mpr ha))
  · exact False.elim (hY (Finset.mem_coe.mpr ha))

lemma c1_zero_not_mem_of_isDissociated {S : Set ℕ} (hS : S.IsDissociated) : (0 : ℕ) ∉ S := by
  intro h0
  have h1 : ((∅ : Finset ℕ) : Set ℕ) ⊆ S := by
    simp only [Finset.coe_empty, Set.empty_subset]
  have h2 : (({0} : Finset ℕ) : Set ℕ) ⊆ S := by
    simp only [Finset.coe_singleton, Set.singleton_subset_iff]
    exact h0
  have hsum : (∑ n ∈ (∅ : Finset ℕ), n) = ∑ n ∈ ({0} : Finset ℕ), n := by
    simp only [Finset.sum_empty, Finset.sum_singleton]
  have heq : (∅ : Finset ℕ) = {0} := hS h1 h2 hsum
  exact (by decide : (∅ : Finset ℕ) ≠ {0}) heq

lemma c1_isDissociated_iff_forall_finset (S : Set ℕ) :
    S.IsDissociated ↔ ∀ F : Finset ℕ, (F : Set ℕ) ⊆ S → (F : Set ℕ).IsDissociated := by
  constructor
  · intro hS F hF
    exact c1_isDissociated_mono hF hS
  · intro h X hX Y hY hsum
    have hXY : ((X ∪ Y : Finset ℕ) : Set ℕ) ⊆ S := by
      rw [Finset.coe_union]
      exact Set.union_subset hX hY
    have hX' : (X : Set ℕ) ⊆ ((X ∪ Y : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_union]
      exact Set.subset_union_left
    have hY' : (Y : Set ℕ) ⊆ ((X ∪ Y : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_union]
      exact Set.subset_union_right
    exact h (X ∪ Y) hXY hX' hY' hsum

lemma c1_pow_card_le_sum_add_one {S : Finset ℕ} (hS : (S : Set ℕ).IsDissociated) :
    2 ^ S.card ≤ (∑ n ∈ S, n) + 1 := by
  let f : Finset ℕ → ℕ := fun X => ∑ n ∈ X, n
  have hinj : Set.InjOn f (S.powerset : Set (Finset ℕ)) := by
    intro X hX Y hY hsum
    have hXS : (X : Set ℕ) ⊆ (S : Set ℕ) :=
      Finset.coe_subset.mpr (Finset.mem_powerset.mp (Finset.mem_coe.mp hX))
    have hYS : (Y : Set ℕ) ⊆ (S : Set ℕ) :=
      Finset.coe_subset.mpr (Finset.mem_powerset.mp (Finset.mem_coe.mp hY))
    exact hS hXS hYS hsum
  have hsub : S.powerset.image f ⊆ Finset.range ((∑ n ∈ S, n) + 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨X, hX, rfl⟩
    have hXS : X ⊆ S := Finset.mem_powerset.mp hX
    have hle : (∑ n ∈ S \ X, n) + (∑ n ∈ X, n) = ∑ n ∈ S, n := Finset.sum_sdiff hXS
    exact Finset.mem_range.mpr (by dsimp only [f]; omega)
  have hcard : S.powerset.card ≤ (Finset.range ((∑ n ∈ S, n) + 1)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  rw [Finset.card_powerset, Finset.card_range] at hcard
  exact hcard

lemma c1_pow_card_le_mul_add_one {S : Finset ℕ} {N : ℕ}
    (hS : (S : Set ℕ).IsDissociated) (hN : ∀ x ∈ S, x ≤ N) :
    2 ^ S.card ≤ N * S.card + 1 := by
  have h1 := c1_pow_card_le_sum_add_one hS
  have h2 : ∑ n ∈ S, n ≤ ∑ _ ∈ S, N := Finset.sum_le_sum hN
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2
  omega

lemma c1_isDissociated_of_finset_powerset {S : Finset ℕ}
    (h : ∀ X ∈ S.powerset, ∀ Y ∈ S.powerset, (∑ n ∈ X, n) = (∑ n ∈ Y, n) → X = Y) :
    (S : Set ℕ).IsDissociated := by
  intro X hX Y hY hsum
  exact h X (Finset.mem_powerset.mpr (Finset.coe_subset.mp hX))
    Y (Finset.mem_powerset.mpr (Finset.coe_subset.mp hY)) hsum

lemma c1_non_matroid_witness :
    (({1, 3} : Finset ℕ) : Set ℕ).IsDissociated ∧
    (({2, 3, 4} : Finset ℕ) : Set ℕ).IsDissociated ∧
    ({1, 3} : Finset ℕ).card < ({2, 3, 4} : Finset ℕ).card ∧
    ∀ x ∈ ({2, 3, 4} : Finset ℕ) \ ({1, 3} : Finset ℕ),
      ¬ ((insert x ({1, 3} : Finset ℕ) : Finset ℕ) : Set ℕ).IsDissociated := by
  refine ⟨c1_isDissociated_of_finset_powerset (by decide),
    c1_isDissociated_of_finset_powerset (by decide), by decide, ?_⟩
  intro x hx hdis
  have hx' : x = 2 ∨ x = 4 := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  rcases hx' with rfl | rfl
  · have h1 : (({1, 2} : Finset ℕ) : Set ℕ) ⊆ ((insert 2 ({1, 3} : Finset ℕ) : Finset ℕ) : Set ℕ) :=
      Finset.coe_subset.mpr (by decide)
    have h2 : (({3} : Finset ℕ) : Set ℕ) ⊆ ((insert 2 ({1, 3} : Finset ℕ) : Finset ℕ) : Set ℕ) :=
      Finset.coe_subset.mpr (by decide)
    have hsum : (∑ n ∈ ({1, 2} : Finset ℕ), n) = ∑ n ∈ ({3} : Finset ℕ), n := by decide
    exact (by decide : ({1, 2} : Finset ℕ) ≠ {3}) (hdis h1 h2 hsum)
  · have h1 : (({1, 3} : Finset ℕ) : Set ℕ) ⊆ ((insert 4 ({1, 3} : Finset ℕ) : Finset ℕ) : Set ℕ) :=
      Finset.coe_subset.mpr (by decide)
    have h2 : (({4} : Finset ℕ) : Set ℕ) ⊆ ((insert 4 ({1, 3} : Finset ℕ) : Finset ℕ) : Set ℕ) :=
      Finset.coe_subset.mpr (by decide)
    have hsum : (∑ n ∈ ({1, 3} : Finset ℕ), n) = ∑ n ∈ ({4} : Finset ℕ), n := by decide
    exact (by decide : ({1, 3} : Finset ℕ) ≠ {4}) (hdis h1 h2 hsum)

lemma c1_lacunary_sum_lt {S : Set ℕ}
    (hpos : ∀ x ∈ S, 0 < x)
    (hlac : ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x ≤ y) :
    ∀ (n : ℕ) (X : Finset ℕ), X.card = n → (X : Set ℕ) ⊆ S →
      ∀ m ∈ S, (∀ x ∈ X, x < m) → (∑ x ∈ X, x) < m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hcard hXS m hm hlt
    rcases X.eq_empty_or_nonempty with rfl | hne
    · simpa only [Finset.sum_empty] using hpos m hm
    · let a := X.max' hne
      have haX : a ∈ X := Finset.max'_mem X hne
      have haS : a ∈ S := hXS (Finset.mem_coe.mpr haX)
      have h2a : 2 * a ≤ m := hlac a haS m hm (hlt a haX)
      have hcard' : (X.erase a).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem haX
      have hXS' : ((X.erase a : Finset ℕ) : Set ℕ) ⊆ S := fun x hx =>
        hXS (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
      have hlt' : ∀ x ∈ X.erase a, x < a := by
        intro x hx
        have hne_xa : x ≠ a := Finset.ne_of_mem_erase hx
        have hle_xa : x ≤ a := Finset.le_max' X x (Finset.mem_of_mem_erase hx)
        omega
      have hsum' : (∑ x ∈ X.erase a, x) < a :=
        ih (X.erase a).card hcard' (X.erase a) rfl hXS' a haS hlt'
      have hsum_eq : (∑ x ∈ X.erase a, x) + a = ∑ x ∈ X, x :=
        Finset.sum_erase_add X (fun x => x) haX
      omega

lemma c1_isDissociated_of_lacunary {S : Set ℕ}
    (hpos : ∀ x ∈ S, 0 < x)
    (hlac : ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x ≤ y) :
    S.IsDissociated := by
  intro X hX Y hY hsum
  dsimp only at hsum
  by_contra hne
  have hsymm_ne : ((X \ Y) ∪ (Y \ X)).Nonempty := by
    by_contra hempty
    apply hne
    ext a
    constructor <;> intro ha
    · by_contra haY
      exact hempty ⟨a, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, haY⟩)⟩
    · by_contra haX
      exact hempty ⟨a, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, haX⟩)⟩
  have hsdiff_sum : (∑ x ∈ X \ Y, x) = ∑ y ∈ Y \ X, y := by
    have hEqX : X \ (X ∩ Y) = X \ Y := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hEqY : Y \ (Y ∩ X) = Y \ X := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h1 : (∑ x ∈ X \ Y, x) + (∑ x ∈ X ∩ Y, x) = ∑ x ∈ X, x := by
      rw [← hEqX]; exact Finset.sum_sdiff Finset.inter_subset_left
    have h2 : (∑ y ∈ Y \ X, y) + (∑ y ∈ Y ∩ X, y) = ∑ y ∈ Y, y := by
      rw [← hEqY]; exact Finset.sum_sdiff Finset.inter_subset_left
    rw [Finset.inter_comm Y X] at h2
    omega
  let m := ((X \ Y) ∪ (Y \ X)).max' hsymm_ne
  have hm_mem : m ∈ (X \ Y) ∪ (Y \ X) := Finset.max'_mem _ hsymm_ne
  rcases Finset.mem_union.mp hm_mem with hmXY | hmYX
  · have hmS : m ∈ S := hX (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hmXY).1)
    have hm_notY : m ∉ Y := (Finset.mem_sdiff.mp hmXY).2
    have hY'S : ((Y \ X : Finset ℕ) : Set ℕ) ⊆ S := fun y hy =>
      hY (Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).1)
    have hlt : ∀ y ∈ Y \ X, y < m := by
      intro y hy
      have hle : y ≤ m := Finset.le_max' _ y (Finset.mem_union_right _ hy)
      have hne_ym : y ≠ m := fun heq => hm_notY (heq ▸ (Finset.mem_sdiff.mp hy).1)
      omega
    have hsum_lt := c1_lacunary_sum_lt hpos hlac (Y \ X).card (Y \ X) rfl hY'S m hmS hlt
    have hm_le : m ≤ ∑ x ∈ X \ Y, x :=
      Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hmXY
    omega
  · have hmS : m ∈ S := hY (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hmYX).1)
    have hm_notX : m ∉ X := (Finset.mem_sdiff.mp hmYX).2
    have hX'S : ((X \ Y : Finset ℕ) : Set ℕ) ⊆ S := fun x hx =>
      hX (Finset.mem_coe.mpr (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1)
    have hlt : ∀ x ∈ X \ Y, x < m := by
      intro x hx
      have hle : x ≤ m := Finset.le_max' _ x (Finset.mem_union_left _ hx)
      have hne_xm : x ≠ m := fun heq => hm_notX (heq ▸ (Finset.mem_sdiff.mp hx).1)
      omega
    have hsum_lt := c1_lacunary_sum_lt hpos hlac (X \ Y).card (X \ Y) rfl hX'S m hmS hlt
    have hm_le : m ≤ ∑ y ∈ Y \ X, y :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hmYX
    omega

lemma c1_ultrafilter_mem_biUnion_finset {α β : Type*} (U : Ultrafilter α)
    (s : Finset β) (P : β → Set α)
    (h : (⋃ b ∈ s, P b) ∈ (U : Filter α)) :
    ∃ b ∈ s, P b ∈ (U : Filter α) := by
  induction s using Finset.cons_induction with
  | empty =>
    rcases Filter.nonempty_of_mem h with ⟨x, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨b, hb⟩
    rcases Set.mem_iUnion.mp hb with ⟨hb_mem, _⟩
    exact False.elim (Finset.notMem_empty b hb_mem)
  | cons a s has ih =>
    have hunion : (⋃ b ∈ Finset.cons a s has, P b) = P a ∪ (⋃ b ∈ s, P b) := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨b, hb⟩
        rcases Set.mem_iUnion.mp hb with ⟨hbs, hxb⟩
        rcases Finset.mem_cons.mp hbs with rfl | hmem
        · exact Or.inl hxb
        · exact Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hmem, hxb⟩⟩)
      · rintro (hxa | hxs)
        · exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨Finset.mem_cons_self a s, hxa⟩⟩
        · rcases Set.mem_iUnion.mp hxs with ⟨b, hb⟩
          rcases Set.mem_iUnion.mp hb with ⟨hbs, hxb⟩
          exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨Finset.mem_cons.mpr (Or.inr hbs), hxb⟩⟩
    rw [hunion] at h
    rcases Ultrafilter.union_mem_iff.mp h with ha | hs
    · exact ⟨a, Finset.mem_cons_self a s, ha⟩
    · rcases ih hs with ⟨b, hbs, hb⟩
      exact ⟨b, Finset.mem_cons.mpr (Or.inr hbs), hb⟩

def c1_HasFiniteDissociatedColoring (k : ℕ) (B : Finset ℕ) : Prop :=
  ∃ f : ℕ → Fin k, ∀ i : Fin k, ({n ∈ (B : Set ℕ) | f n = i}).IsDissociated

lemma c1_compactness_dissociated_coloring (A : Set ℕ) (k : ℕ)
    (hfin : ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A → c1_HasFiniteDissociatedColoring k B) :
    ∃ f : A → Fin k, ∀ i : Fin k, ({n : ℕ | ∃ hn : n ∈ A, f ⟨n, hn⟩ = i}).IsDissociated := by
  have hBsub : ∀ B : Finset A, ((B.image Subtype.val : Finset ℕ) : Set ℕ) ⊆ A := by
    intro B n hn
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hn) with ⟨a, _, rfl⟩
    exact a.2
  let g : Finset A → ℕ → Fin k := fun B => Classical.choose (hfin (B.image Subtype.val) (hBsub B))
  have hg : ∀ B : Finset A, ∀ i : Fin k,
      ({n ∈ ((B.image Subtype.val : Finset ℕ) : Set ℕ) | g B n = i}).IsDissociated :=
    fun B => Classical.choose_spec (hfin (B.image Subtype.val) (hBsub B))
  let U : Ultrafilter (Finset A) := Ultrafilter.of (Filter.atTop : Filter (Finset A))
  have hU : (U : Filter (Finset A)) ≤ Filter.atTop := Ultrafilter.of_le _
  have hex : ∀ a : A, ∃ i : Fin k, {B : Finset A | g B a.val = i} ∈ (U : Filter (Finset A)) := by
    intro a
    have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin k)), {B : Finset A | g B a.val = i}) = Set.univ := by
      ext B
      simp only [Set.mem_univ, iff_true]
      exact Set.mem_iUnion.mpr ⟨g B a.val, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hmem : (⋃ i ∈ (Finset.univ : Finset (Fin k)), {B : Finset A | g B a.val = i}) ∈ (U : Filter (Finset A)) := by
      rw [huniv]
      exact Filter.univ_mem
    rcases c1_ultrafilter_mem_biUnion_finset U Finset.univ (fun i => {B : Finset A | g B a.val = i}) hmem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let f : A → Fin k := fun a => Classical.choose (hex a)
  have hf : ∀ a : A, {B : Finset A | g B a.val = f a} ∈ (U : Filter (Finset A)) :=
    fun a => Classical.choose_spec (hex a)
  refine ⟨f, ?_⟩
  intro i X hX Y hY hsum
  have hXY : ∀ n ∈ X ∪ Y, ∃ hn : n ∈ A, f ⟨n, hn⟩ = i := by
    intro n hn
    rcases Finset.mem_union.mp hn with hnX | hnY
    · exact hX (Finset.mem_coe.mpr hnX)
    · exact hY (Finset.mem_coe.mpr hnY)
  let Z : Finset A := (X ∪ Y).attach.image (fun x => ⟨x.1, (hXY x.1 x.2).1⟩)
  have hS_top : {B : Finset A | Z ⊆ B} ∈ (U : Filter (Finset A)) :=
    hU (Filter.mem_atTop Z)
  have hS_col : (⋂ a ∈ Z, {B : Finset A | g B a.val = i}) ∈ (U : Filter (Finset A)) := by
    refine (Filter.biInter_finset_mem Z).mpr ?_
    intro a haZ
    rcases Finset.mem_image.mp haZ with ⟨x, _, rfl⟩
    have hfa : f ⟨x.1, (hXY x.1 x.2).1⟩ = i := (hXY x.1 x.2).2
    simpa only [hfa] using hf ⟨x.1, (hXY x.1 x.2).1⟩
  rcases Filter.nonempty_of_mem (Filter.inter_mem hS_top hS_col) with ⟨B, hZB, hBcol⟩
  have hX_col : (X : Set ℕ) ⊆ {n ∈ ((B.image Subtype.val : Finset ℕ) : Set ℕ) | g B n = i} := by
    intro n hn
    have hnXY : n ∈ X ∪ Y := Finset.mem_union_left Y (Finset.mem_coe.mp hn)
    let a : A := ⟨n, (hXY n hnXY).1⟩
    have haZ : a ∈ Z := Finset.mem_image.mpr ⟨⟨n, hnXY⟩, Finset.mem_attach _ _, rfl⟩
    have haB : a ∈ B := hZB haZ
    have hgn : g B n = i := (Set.mem_iInter₂.mp hBcol) a haZ
    exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, haB, rfl⟩), hgn⟩
  have hY_col : (Y : Set ℕ) ⊆ {n ∈ ((B.image Subtype.val : Finset ℕ) : Set ℕ) | g B n = i} := by
    intro n hn
    have hnXY : n ∈ X ∪ Y := Finset.mem_union_right X (Finset.mem_coe.mp hn)
    let a : A := ⟨n, (hXY n hnXY).1⟩
    have haZ : a ∈ Z := Finset.mem_image.mpr ⟨⟨n, hnXY⟩, Finset.mem_attach _ _, rfl⟩
    have haB : a ∈ B := hZB haZ
    have hgn : g B n = i := (Set.mem_iInter₂.mp hBcol) a haZ
    exact ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, haB, rfl⟩), hgn⟩
  exact hg B i hX_col hY_col hsum

def c1_FiniteUniformColoringBound : Prop :=
  ∀ (A : Set ℕ), A.Infinite → A.IsProportionatelyDissociated →
    ∃ k : ℕ, ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A → c1_HasFiniteDissociatedColoring k B

lemma c1_target_of_finite_uniform_coloring (h_core : c1_FiniteUniformColoringBound) :
    True ↔ ∀ (A : Set ℕ), A.Infinite → A.IsProportionatelyDissociated →
      ∃ (T : Set (Set ℕ)), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T := by
  rw [true_iff]
  intro A hInf hProp
  rcases h_core A hInf hProp with ⟨k, hk⟩
  rcases c1_compactness_dissociated_coloring A k hk with ⟨f, hf⟩
  let S : Fin k → Set ℕ := fun i => {n : ℕ | ∃ hn : n ∈ A, f ⟨n, hn⟩ = i}
  refine ⟨Set.range S, ?_, Set.finite_range S, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hf i
  · ext a
    simp only [Set.mem_sUnion, Set.mem_range]
    constructor
    · intro ha
      exact ⟨S (f ⟨a, ha⟩), ⟨f ⟨a, ha⟩, rfl⟩, ⟨ha, rfl⟩⟩
    · rintro ⟨_, ⟨i, rfl⟩, ⟨ha, _⟩⟩
      exact ha

lemma c2_isDissociated_image_mul {S : Set ℕ} {m : ℕ} (hm : 0 < m) (hS : S.IsDissociated) :
    ((fun x => m * x) '' S).IsDissociated := by
  intro X hX Y hY hsum
  dsimp only at hsum
  have hXdiv : ∀ x ∈ X, m ∣ x ∧ x / m ∈ S := by
    intro x hx
    rcases hX (Finset.mem_coe.mpr hx) with ⟨a, haS, rfl⟩
    exact ⟨dvd_mul_right m a, by rwa [Nat.mul_div_cancel_left a hm]⟩
  have hYdiv : ∀ y ∈ Y, m ∣ y ∧ y / m ∈ S := by
    intro y hy
    rcases hY (Finset.mem_coe.mpr hy) with ⟨a, haS, rfl⟩
    exact ⟨dvd_mul_right m a, by rwa [Nat.mul_div_cancel_left a hm]⟩
  let X' : Finset ℕ := X.image (fun x => x / m)
  let Y' : Finset ℕ := Y.image (fun y => y / m)
  have hX'sub : (X' : Set ℕ) ⊆ S := by
    intro a ha
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
    exact (hXdiv x hx).2
  have hY'sub : (Y' : Set ℕ) ⊆ S := by
    intro a ha
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨y, hy, rfl⟩
    exact (hYdiv y hy).2
  have hinjX : Set.InjOn (fun x => x / m) (X : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have h1 := Nat.mul_div_cancel' (hXdiv x₁ (Finset.mem_coe.mp hx₁)).1
    have h2 := Nat.mul_div_cancel' (hXdiv x₂ (Finset.mem_coe.mp hx₂)).1
    rw [← h1, ← h2, heq]
  have hinjY : Set.InjOn (fun y => y / m) (Y : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    dsimp only at heq
    have h1 := Nat.mul_div_cancel' (hYdiv y₁ (Finset.mem_coe.mp hy₁)).1
    have h2 := Nat.mul_div_cancel' (hYdiv y₂ (Finset.mem_coe.mp hy₂)).1
    rw [← h1, ← h2, heq]
  have hsumX' : m * ∑ a ∈ X', a = ∑ x ∈ X, x := by
    dsimp only [X']
    rw [Finset.sum_image hinjX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => Nat.mul_div_cancel' (hXdiv x hx).1
  have hsumY' : m * ∑ a ∈ Y', a = ∑ y ∈ Y, y := by
    dsimp only [Y']
    rw [Finset.sum_image hinjY, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => Nat.mul_div_cancel' (hYdiv y hy).1
  have hsum' : ∑ a ∈ X', a = ∑ a ∈ Y', a :=
    Nat.eq_of_mul_eq_mul_left hm (by rw [hsumX', hsumY', hsum])
  have hEq' : X' = Y' := hS hX'sub hY'sub hsum'
  ext z
  constructor <;> intro hz
  · have hz' : z / m ∈ Y' := hEq' ▸ Finset.mem_image_of_mem (fun x => x / m) hz
    rcases Finset.mem_image.mp hz' with ⟨y, hy, hyz⟩
    have h1 := Nat.mul_div_cancel' (hXdiv z hz).1
    have h2 := Nat.mul_div_cancel' (hYdiv y hy).1
    have hzy : y = z := by rw [← h1, ← h2, hyz]
    exact hzy ▸ hy
  · have hz' : z / m ∈ X' := hEq'.symm ▸ Finset.mem_image_of_mem (fun y => y / m) hz
    rcases Finset.mem_image.mp hz' with ⟨x, hx, hxz⟩
    have h1 := Nat.mul_div_cancel' (hYdiv z hz).1
    have h2 := Nat.mul_div_cancel' (hXdiv x hx).1
    have hzx : x = z := by rw [← h1, ← h2, hxz]
    exact hzx ▸ hx

lemma c2_isDissociated_preimage_mul {S : Set ℕ} {m : ℕ} (hm : 0 < m) (hS : S.IsDissociated) :
    ((fun x => m * x) ⁻¹' S).IsDissociated := by
  intro X hX Y hY hsum
  dsimp only at hsum
  have hinj : Function.Injective (fun x => m * x) := fun a b h => Nat.eq_of_mul_eq_mul_left hm h
  have hX' : ((X.image (fun x => m * x) : Finset ℕ) : Set ℕ) ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨x, hx, rfl⟩
    exact hX (Finset.mem_coe.mpr hx)
  have hY' : ((Y.image (fun x => m * x) : Finset ℕ) : Set ℕ) ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨y, hy, rfl⟩
    exact hY (Finset.mem_coe.mpr hy)
  have hsum' : (∑ z ∈ X.image (fun x => m * x), z) = ∑ z ∈ Y.image (fun x => m * x), z := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_image (fun _ _ _ _ h => hinj h),
      ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  have hEq : X.image (fun x => m * x) = Y.image (fun x => m * x) := hS hX' hY' hsum'
  ext a
  constructor <;> intro ha
  · have : m * a ∈ Y.image (fun x => m * x) := hEq ▸ Finset.mem_image_of_mem _ ha
    rcases Finset.mem_image.mp this with ⟨b, hb, hba⟩
    exact hinj hba ▸ hb
  · have : m * a ∈ X.image (fun x => m * x) := hEq.symm ▸ Finset.mem_image_of_mem _ ha
    rcases Finset.mem_image.mp this with ⟨b, hb, hba⟩
    exact hinj hba ▸ hb

lemma c2_isProportionatelyDissociated_of_finite_union {A : Set ℕ} {T : Set (Set ℕ)}
    (hdis : ∀ S ∈ T, S.IsDissociated) (hfin : T.Finite) (hcov : A = ⋃₀ T) :
    A.IsProportionatelyDissociated := by
  classical
  let Tf : Finset (Set ℕ) := hfin.toFinset
  refine ⟨(1 : ℝ) / ((Tf.card : ℝ) + 1), by positivity, ?_⟩
  intro B hBA
  by_cases hBe : B = ∅
  · subst hBe
    refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩
    simpa only [Finset.coe_empty] using c1_isDissociated_empty
  · have hcovB : B ⊆ Tf.biUnion (fun S => B.filter (fun x => x ∈ S)) := by
      intro x hx
      have hxA : x ∈ ⋃₀ T := hcov ▸ hBA (Finset.mem_coe.mpr hx)
      rcases Set.mem_sUnion.mp hxA with ⟨S, hST, hxS⟩
      exact Finset.mem_biUnion.mpr ⟨S, hfin.mem_toFinset.mpr hST, Finset.mem_filter.mpr ⟨hx, hxS⟩⟩
    have hcard_le : (B.card : ℝ) ≤ ∑ S ∈ Tf, ((B.filter (fun x => x ∈ S)).card : ℝ) := by
      have h1 : B.card ≤ (Tf.biUnion (fun S => B.filter (fun x => x ∈ S))).card :=
        Finset.card_le_card hcovB
      have h2 : (Tf.biUnion (fun S => B.filter (fun x => x ∈ S))).card ≤
          ∑ S ∈ Tf, (B.filter (fun x => x ∈ S)).card := Finset.card_biUnion_le
      exact_mod_cast le_trans h1 h2
    have hTf_ne : Tf.Nonempty := by
      rcases Finset.nonempty_iff_ne_empty.mpr hBe with ⟨x, hx⟩
      rcases Set.mem_sUnion.mp (hcov ▸ hBA (Finset.mem_coe.mpr hx)) with ⟨S, hST, _⟩
      exact ⟨S, hfin.mem_toFinset.mpr hST⟩
    have hex : ∃ S ∈ Tf, (1 : ℝ) / ((Tf.card : ℝ) + 1) * (B.card : ℝ) ≤
        ((B.filter (fun x => x ∈ S)).card : ℝ) := by
      by_contra hno
      push Not at hno
      have hsum_lt : ∑ S ∈ Tf, ((B.filter (fun x => x ∈ S)).card : ℝ) <
          ∑ _S ∈ Tf, ((1 : ℝ) / ((Tf.card : ℝ) + 1) * (B.card : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hTf_ne (fun S hS => hno S hS)
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
      have hden_pos : (0 : ℝ) < (Tf.card : ℝ) + 1 := by positivity
      have hle1 : (Tf.card : ℝ) * ((1 : ℝ) / ((Tf.card : ℝ) + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one hden_pos]
        linarith
      have hB_nonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      have hleB : (Tf.card : ℝ) * ((1 : ℝ) / ((Tf.card : ℝ) + 1) * (B.card : ℝ)) ≤ (B.card : ℝ) := by
        calc (Tf.card : ℝ) * ((1 : ℝ) / ((Tf.card : ℝ) + 1) * (B.card : ℝ))
            = ((Tf.card : ℝ) * ((1 : ℝ) / ((Tf.card : ℝ) + 1))) * (B.card : ℝ) := by ring
          _ ≤ 1 * (B.card : ℝ) := mul_le_mul_of_nonneg_right hle1 hB_nonneg
          _ = (B.card : ℝ) := one_mul _
      linarith
    rcases hex with ⟨S, hSTf, hScard⟩
    refine ⟨B.filter (fun x => x ∈ S), Finset.filter_subset _ _, hScard, ?_⟩
    refine c1_isDissociated_mono ?_ (hdis S (hfin.mem_toFinset.mp hSTf))
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2

lemma c2_pow_ceil_le_of_prop_dissociated {A : Set ℕ} {c : ℝ} (_hc : 0 < c)
    (hprop : ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A →
      ∃ S ⊆ B, (S.card : ℝ) ≥ c * (B.card : ℝ) ∧ (S : Set ℕ).IsDissociated)
    {B : Finset ℕ} {N : ℕ} (hBA : (B : Set ℕ) ⊆ A) (hN : ∀ x ∈ B, x ≤ N) :
    2 ^ Nat.ceil (c * (B.card : ℝ)) ≤ N * B.card + 1 := by
  rcases hprop B hBA with ⟨S, hSB, hScard, hSdis⟩
  have hceil : Nat.ceil (c * (B.card : ℝ)) ≤ S.card := Nat.ceil_le.mpr hScard
  have hpow : 2 ^ Nat.ceil (c * (B.card : ℝ)) ≤ 2 ^ S.card :=
    Nat.pow_le_pow_right (by norm_num) hceil
  have hbound := c1_pow_card_le_mul_add_one hSdis (fun x hx => hN x (hSB hx))
  have hcard_le : S.card ≤ B.card := Finset.card_le_card hSB
  have hmul_le : N * S.card ≤ N * B.card := Nat.mul_le_mul_left N hcard_le
  omega

lemma c2_finite_union_of_bounded_dyadic_blocks {A : Set ℕ} {M : ℕ}
    (hpos : ∀ x ∈ A, 0 < x)
    (hdyad : ∀ j : ℕ, ∃ F : Finset ℕ, F.card ≤ M ∧
      ∀ x ∈ A, Nat.log 2 x = j → x ∈ F) :
    ∃ (T : Set (Set ℕ)), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T := by
  classical
  let F : ℕ → Finset ℕ := fun j => Classical.choose (hdyad j)
  have hFcard : ∀ j : ℕ, (F j).card ≤ M := fun j => (Classical.choose_spec (hdyad j)).1
  have hFcov : ∀ j : ℕ, ∀ x ∈ A, Nat.log 2 x = j → x ∈ F j :=
    fun j => (Classical.choose_spec (hdyad j)).2
  let rank : ℕ → ℕ → ℕ := fun j x => ((F j).filter (fun y => y < x)).card
  have hrank_lt : ∀ j x, x ∈ F j → rank j x < M := by
    intro j x hx
    have hss : (F j).filter (fun y => y < x) ⊂ F j := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      rw [← heq] at hx
      exact Nat.lt_irrefl x (Finset.mem_filter.mp hx).2
    exact lt_of_lt_of_le (Finset.card_lt_card hss) (hFcard j)
  have hrank_inj : ∀ j x y, x ∈ F j → y ∈ F j → x < y → rank j x < rank j y := by
    intro j x y hx hy hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hxy⟩
    · intro heq
      have hx' : x ∈ (F j).filter (fun z => z < x) := by
        rw [heq]
        exact Finset.mem_filter.mpr ⟨hx, hxy⟩
      exact Nat.lt_irrefl x (Finset.mem_filter.mp hx').2
  let S : Fin 2 × Fin M → Set ℕ := fun pr =>
    {x ∈ A | Nat.log 2 x % 2 = pr.1.val ∧ rank (Nat.log 2 x) x = pr.2.val}
  refine ⟨Set.range S, ?_, Set.finite_range S, ?_⟩
  · rintro _ ⟨pr, rfl⟩
    refine c1_isDissociated_of_lacunary (fun x hx => hpos x hx.1) ?_
    intro x hx y hy hxy
    have hlog_le : Nat.log 2 x ≤ Nat.log 2 y := Nat.log_mono_right (le_of_lt hxy)
    have hlog_ne : Nat.log 2 x ≠ Nat.log 2 y := by
      intro heq
      have hxF : x ∈ F (Nat.log 2 x) := hFcov (Nat.log 2 x) x hx.1 rfl
      have hyF : y ∈ F (Nat.log 2 x) := hFcov (Nat.log 2 x) y hy.1 heq.symm
      have hlt := hrank_inj (Nat.log 2 x) x y hxF hyF hxy
      have hr_eq : rank (Nat.log 2 x) x = rank (Nat.log 2 x) y := by
        rw [hx.2.2, ← hy.2.2, heq]
      omega
    have hmod_eq : Nat.log 2 x % 2 = Nat.log 2 y % 2 := by
      rw [hx.2.1, hy.2.1]
    have hlog_gap : Nat.log 2 x + 2 ≤ Nat.log 2 y := by omega
    have hx_lt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have hy_ge : 2 ^ (Nat.log 2 y) ≤ y := Nat.pow_log_le_self 2 (Nat.ne_of_gt (hpos y hy.1))
    have hpow_le : 2 ^ (Nat.log 2 x + 2) ≤ 2 ^ (Nat.log 2 y) :=
      Nat.pow_le_pow_right (by norm_num) hlog_gap
    have h2x : 2 * x < 2 ^ (Nat.log 2 x + 2) := by
      rw [pow_succ, mul_comm (2 ^ (Nat.log 2 x + 1)) 2]
      exact Nat.mul_lt_mul_of_pos_left hx_lt (by norm_num)
    omega
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range]
    constructor
    · intro hxA
      have hxF : x ∈ F (Nat.log 2 x) := hFcov (Nat.log 2 x) x hxA rfl
      have hltM : rank (Nat.log 2 x) x < M := hrank_lt (Nat.log 2 x) x hxF
      let pr : Fin 2 × Fin M := (⟨Nat.log 2 x % 2, Nat.mod_lt _ (by norm_num)⟩, ⟨rank (Nat.log 2 x) x, hltM⟩)
      exact ⟨S pr, ⟨pr, rfl⟩, ⟨hxA, rfl, rfl⟩⟩
    · rintro ⟨_, ⟨pr, rfl⟩, ⟨hxA, _⟩⟩
      exact hxA

def c2_IsFinsetPropDissociated (c : ℝ) (B : Finset ℕ) : Prop :=
  ∀ C ⊆ B, ∃ S ⊆ C, (S.card : ℝ) ≥ c * (C.card : ℝ) ∧ (S : Set ℕ).IsDissociated

def c2_QuantitativeFiniteColoringConjecture : Prop :=
  ∀ c : ℝ, 0 < c → ∃ k : ℕ, ∀ B : Finset ℕ,
    c2_IsFinsetPropDissociated c B → c1_HasFiniteDissociatedColoring k B

lemma c2_finite_uniform_of_quantitative (h : c2_QuantitativeFiniteColoringConjecture) :
    c1_FiniteUniformColoringBound := by
  intro A _hInf ⟨c, hc, hprop⟩
  rcases h c hc with ⟨k, hk⟩
  refine ⟨k, fun B hBA => hk B ?_⟩
  intro C hCB
  exact hprop C (Set.Subset.trans (Finset.coe_subset.mpr hCB) hBA)

lemma c2_block_union_isDissociated {B : ℕ → Finset ℕ} {M : ℕ → ℕ}
    (hposB : ∀ k, ∀ x ∈ B k, 0 < x)
    (hMpos : ∀ k, 0 < M k)
    (hMgap : ∀ k, (∑ j ∈ Finset.range k, M j * (∑ x ∈ B j, x)) < M k)
    {S : ℕ → Finset ℕ} (hSB : ∀ k, S k ⊆ B k) (hSdis : ∀ k, ((S k : Finset ℕ) : Set ℕ).IsDissociated) :
    (⋃ k : ℕ, (fun x => M k * x) '' ((S k : Finset ℕ) : Set ℕ)).IsDissociated := by
  classical
  have hlt_block : ∀ j k, j < k → ∀ x ∈ B j, ∀ y ∈ B k, M j * x < M k * y := by
    intro j k hjk x hx y hy
    have hle1 : x ≤ ∑ z ∈ B j, z :=
      Finset.single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hx
    have hle2 : M j * x ≤ M j * ∑ z ∈ B j, z := Nat.mul_le_mul_left (M j) hle1
    have hle3 : M j * (∑ z ∈ B j, z) ≤ ∑ i ∈ Finset.range k, M i * (∑ z ∈ B i, z) :=
      Finset.single_le_sum (f := fun i => M i * ∑ z ∈ B i, z) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hjk)
    have hlt4 : M j * x < M k := lt_of_le_of_lt (le_trans hle2 hle3) (hMgap k)
    have hy1 : 1 ≤ y := hposB k y hy
    have hle5 : M k ≤ M k * y := by simpa using Nat.mul_le_mul_left (M k) hy1
    exact lt_of_lt_of_le hlt4 hle5
  let A_blk : ℕ → Finset ℕ := fun k => (S k).image (fun x => M k * x)
  have hblk_disj : ∀ j k, j ≠ k → Disjoint (A_blk j) (A_blk k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro z hzj hzk
    rcases Finset.mem_image.mp hzj with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hzk with ⟨y, hy, hxy⟩
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact absurd hxy.symm (ne_of_lt (hlt_block j k hlt x (hSB j hx) y (hSB k hy)))
    · exact absurd hxy (ne_of_lt (hlt_block k j hgt y (hSB k hy) x (hSB j hx)))
  intro X hX Y hY hsum
  dsimp only at hsum
  have hmem_blk : ∀ z ∈ X ∪ Y, ∃ k, z ∈ A_blk k := by
    intro z hz
    have hzU : z ∈ ⋃ k : ℕ, (fun x => M k * x) '' ((S k : Finset ℕ) : Set ℕ) := by
      rcases Finset.mem_union.mp hz with hzX | hzY
      · exact hX (Finset.mem_coe.mpr hzX)
      · exact hY (Finset.mem_coe.mpr hzY)
    rcases Set.mem_iUnion.mp hzU with ⟨k, a, ha, rfl⟩
    exact ⟨k, Finset.mem_image.mpr ⟨a, Finset.mem_coe.mp ha, rfl⟩⟩
  let idx : ℕ → ℕ := fun z => if hz : z ∈ X ∪ Y then Classical.choose (hmem_blk z hz) else 0
  let N : ℕ := ((X ∪ Y).image idx).sup id + 1
  have hX_sub : X ⊆ (Finset.range N).biUnion A_blk := by
    intro z hz
    have hzXY : z ∈ X ∪ Y := Finset.mem_union_left Y hz
    have hk : z ∈ A_blk (idx z) := by
      simp only [idx, hzXY, ↓reduceDIte]
      exact Classical.choose_spec (hmem_blk z hzXY)
    have hkN : idx z < N := by
      have hle : idx z ≤ ((X ∪ Y).image idx).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem idx hzXY)
      omega
    exact Finset.mem_biUnion.mpr ⟨idx z, Finset.mem_range.mpr hkN, hk⟩
  have hY_sub : Y ⊆ (Finset.range N).biUnion A_blk := by
    intro z hz
    have hzXY : z ∈ X ∪ Y := Finset.mem_union_right X hz
    have hk : z ∈ A_blk (idx z) := by
      simp only [idx, hzXY, ↓reduceDIte]
      exact Classical.choose_spec (hmem_blk z hzXY)
    have hkN : idx z < N := by
      have hle : idx z ≤ ((X ∪ Y).image idx).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem idx hzXY)
      omega
    exact Finset.mem_biUnion.mpr ⟨idx z, Finset.mem_range.mpr hkN, hk⟩
  have hpartX : ∀ n, X ⊆ (Finset.range n).biUnion A_blk →
      ∑ z ∈ X, z = ∑ k ∈ Finset.range n, ∑ z ∈ X ∩ A_blk k, z := by
    intro n hXn
    have hEq : X = (Finset.range n).biUnion (fun k => X ∩ A_blk k) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hz
        rcases Finset.mem_biUnion.mp (hXn hz) with ⟨k, hkn, hzk⟩
        exact ⟨k, hkn, hz, hzk⟩
      · rintro ⟨_, _, hz, _⟩
        exact hz
    conv_lhs => rw [hEq]
    refine Finset.sum_biUnion ?_
    intro j _ k _ hjk
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hblk_disj j k hjk)
  have hpartY : ∀ n, Y ⊆ (Finset.range n).biUnion A_blk →
      ∑ z ∈ Y, z = ∑ k ∈ Finset.range n, ∑ z ∈ Y ∩ A_blk k, z := by
    intro n hYn
    have hEq : Y = (Finset.range n).biUnion (fun k => Y ∩ A_blk k) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hz
        rcases Finset.mem_biUnion.mp (hYn hz) with ⟨k, hkn, hzk⟩
        exact ⟨k, hkn, hz, hzk⟩
      · rintro ⟨_, _, hz, _⟩
        exact hz
    conv_lhs => rw [hEq]
    refine Finset.sum_biUnion ?_
    intro j _ k _ hjk
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hblk_disj j k hjk)
  have hsum_blk : ∑ k ∈ Finset.range N, ∑ z ∈ X ∩ A_blk k, z =
      ∑ k ∈ Finset.range N, ∑ z ∈ Y ∩ A_blk k, z := by
    rw [← hpartX N hX_sub, ← hpartY N hY_sub, hsum]
  have hle_blk : ∀ Z : Finset ℕ, ∀ k, ∑ z ∈ Z ∩ A_blk k, z ≤ M k * (∑ x ∈ B k, x) := by
    intro Z k
    have h1 : ∑ z ∈ Z ∩ A_blk k, z ≤ ∑ z ∈ A_blk k, z :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have hinj : Function.Injective (fun x : ℕ => M k * x) :=
      fun a b hab => Nat.eq_of_mul_eq_mul_left (hMpos k) hab
    have h2 : ∑ z ∈ A_blk k, z = M k * ∑ x ∈ S k, x := by
      dsimp only [A_blk]
      rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum]
    have h3 : ∑ x ∈ S k, x ≤ ∑ x ∈ B k, x := Finset.sum_le_sum_of_subset (hSB k)
    have h4 : M k * ∑ x ∈ S k, x ≤ M k * ∑ x ∈ B k, x := Nat.mul_le_mul_left (M k) h3
    omega
  have hdiv_blk : ∀ Z : Finset ℕ, ∀ k, M k ∣ ∑ z ∈ Z ∩ A_blk k, z := by
    intro Z k
    refine Finset.dvd_sum fun z hz => ?_
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hz).2 with ⟨x, _, rfl⟩
    exact dvd_mul_right (M k) x
  have hagree : ∀ n,
      (∑ k ∈ Finset.range n, ∑ z ∈ X ∩ A_blk k, z =
        ∑ k ∈ Finset.range n, ∑ z ∈ Y ∩ A_blk k, z) →
      ∀ k < n, X ∩ A_blk k = Y ∩ A_blk k := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro hsn k hk
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsn
      have hrX : ∑ j ∈ Finset.range n, ∑ z ∈ X ∩ A_blk j, z < M n :=
        lt_of_le_of_lt (Finset.sum_le_sum fun j _ => hle_blk X j) (hMgap n)
      have hrY : ∑ j ∈ Finset.range n, ∑ z ∈ Y ∩ A_blk j, z < M n :=
        lt_of_le_of_lt (Finset.sum_le_sum fun j _ => hle_blk Y j) (hMgap n)
      rcases hdiv_blk X n with ⟨qX, hqX⟩
      rcases hdiv_blk Y n with ⟨qY, hqY⟩
      have hq_eq : qX = qY := by
        rw [hqX, hqY] at hsn
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : M n * (qX + 1) ≤ M n * qY := Nat.mul_le_mul_left (M n) hlt
          rw [mul_add, mul_one] at this
          omega
        · have : M n * (qY + 1) ≤ M n * qX := Nat.mul_le_mul_left (M n) hgt
          rw [mul_add, mul_one] at this
          omega
      have htop_sum : ∑ z ∈ X ∩ A_blk n, z = ∑ z ∈ Y ∩ A_blk n, z := by
        rw [hqX, hqY, hq_eq]
      have hrem_sum : ∑ j ∈ Finset.range n, ∑ z ∈ X ∩ A_blk j, z =
          ∑ j ∈ Finset.range n, ∑ z ∈ Y ∩ A_blk j, z := by omega
      have htop_eq : X ∩ A_blk n = Y ∩ A_blk n := by
        have hdis_n : ((fun x => M n * x) '' ((S n : Finset ℕ) : Set ℕ)).IsDissociated :=
          c2_isDissociated_image_mul (hMpos n) (hSdis n)
        have hXn' : ((X ∩ A_blk n : Finset ℕ) : Set ℕ) ⊆ (fun x => M n * x) '' ((S n : Finset ℕ) : Set ℕ) := by
          intro z hz
          rcases Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hz)).2 with ⟨a, ha, rfl⟩
          exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
        have hYn' : ((Y ∩ A_blk n : Finset ℕ) : Set ℕ) ⊆ (fun x => M n * x) '' ((S n : Finset ℕ) : Set ℕ) := by
          intro z hz
          rcases Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hz)).2 with ⟨a, ha, rfl⟩
          exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
        exact hdis_n hXn' hYn' htop_sum
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih hrem_sum k hlt
      · exact htop_eq
  have hall := hagree N hsum_blk
  ext z
  constructor <;> intro hz
  · rcases Finset.mem_biUnion.mp (hX_sub hz) with ⟨k, hkN, hzk⟩
    have hmem : z ∈ Y ∩ A_blk k := hall k (Finset.mem_range.mp hkN) ▸ Finset.mem_inter.mpr ⟨hz, hzk⟩
    exact (Finset.mem_inter.mp hmem).1
  · rcases Finset.mem_biUnion.mp (hY_sub hz) with ⟨k, hkN, hzk⟩
    have hmem : z ∈ X ∩ A_blk k := (hall k (Finset.mem_range.mp hkN)).symm ▸ Finset.mem_inter.mpr ⟨hz, hzk⟩
    exact (Finset.mem_inter.mp hmem).1

def c2_scaleSeqAux (B : ℕ → Finset ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, ∑ x ∈ B 0, x)
  | k + 1 =>
    let prev := c2_scaleSeqAux B k
    let m := prev.2 + 1
    (m, prev.2 + m * ∑ x ∈ B (k + 1), x)

def c2_scaleSeq (B : ℕ → Finset ℕ) (k : ℕ) : ℕ :=
  (c2_scaleSeqAux B k).1

lemma c2_scaleSeqAux_snd (B : ℕ → Finset ℕ) (k : ℕ) :
    (c2_scaleSeqAux B k).2 = ∑ j ∈ Finset.range (k + 1), c2_scaleSeq B j * (∑ x ∈ B j, x) := by
  induction k with
  | zero =>
    rw [Nat.zero_add, Finset.sum_range_one]
    simp only [c2_scaleSeqAux, c2_scaleSeq, one_mul]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [c2_scaleSeqAux, c2_scaleSeq]

lemma c2_scaleSeq_pos (B : ℕ → Finset ℕ) (k : ℕ) : 0 < c2_scaleSeq B k := by
  cases k with
  | zero => simp only [c2_scaleSeq, c2_scaleSeqAux, Nat.zero_lt_one]
  | succ k => simp only [c2_scaleSeq, c2_scaleSeqAux, Nat.succ_pos]

lemma c2_scaleSeq_gap (B : ℕ → Finset ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range k, c2_scaleSeq B j * (∑ x ∈ B j, x)) < c2_scaleSeq B k := by
  cases k with
  | zero => simp only [Finset.sum_range_zero, c2_scaleSeq, c2_scaleSeqAux, Nat.zero_lt_one]
  | succ k =>
    rw [← c2_scaleSeqAux_snd B k]
    simp only [c2_scaleSeq, c2_scaleSeqAux, Nat.lt_succ_self]

lemma c3_isDissociated_iff_disjoint_sum (S : Set ℕ) :
    S.IsDissociated ↔
      ∀ X Y : Finset ℕ, (X : Set ℕ) ⊆ S → (Y : Set ℕ) ⊆ S →
        Disjoint X Y → (∑ x ∈ X, x) = (∑ y ∈ Y, y) → X = ∅ ∧ Y = ∅ := by
  constructor
  · intro hS X Y hX hY hdisj hsum
    have heq : X = Y := hS hX hY hsum
    subst heq
    have hXempty : X = ∅ := by
      ext a
      simp only [Finset.notMem_empty, iff_false]
      intro ha
      exact Finset.disjoint_left.mp hdisj ha ha
    exact ⟨hXempty, hXempty⟩
  · intro h X hX Y hY hsum
    dsimp only at hsum
    have hXY_sub : ((X \ Y : Finset ℕ) : Set ℕ) ⊆ S :=
      Set.Subset.trans (Finset.coe_subset.mpr Finset.sdiff_subset) hX
    have hYX_sub : ((Y \ X : Finset ℕ) : Set ℕ) ⊆ S :=
      Set.Subset.trans (Finset.coe_subset.mpr Finset.sdiff_subset) hY
    have hEqX : X \ (X ∩ Y) = X \ Y := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hEqY : Y \ (Y ∩ X) = Y \ X := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h1 : (∑ x ∈ X \ Y, x) + (∑ x ∈ X ∩ Y, x) = ∑ x ∈ X, x := by
      rw [← hEqX]; exact Finset.sum_sdiff Finset.inter_subset_left
    have h2 : (∑ y ∈ Y \ X, y) + (∑ y ∈ Y ∩ X, y) = ∑ y ∈ Y, y := by
      rw [← hEqY]; exact Finset.sum_sdiff Finset.inter_subset_left
    rw [Finset.inter_comm Y X] at h2
    have hdiff_sum : (∑ x ∈ X \ Y, x) = ∑ y ∈ Y \ X, y := by omega
    have hdisj : Disjoint (X \ Y) (Y \ X) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact (Finset.mem_sdiff.mp ha1).2 (Finset.mem_sdiff.mp ha2).1
    rcases h (X \ Y) (Y \ X) hXY_sub hYX_sub hdisj hdiff_sum with ⟨h1e, h2e⟩
    ext a
    constructor <;> intro ha
    · by_contra haY
      have : a ∈ X \ Y := Finset.mem_sdiff.mpr ⟨ha, haY⟩
      rw [h1e] at this
      exact Finset.notMem_empty a this
    · by_contra haX
      have : a ∈ Y \ X := Finset.mem_sdiff.mpr ⟨ha, haX⟩
      rw [h2e] at this
      exact Finset.notMem_empty a this

lemma c3_isDissociated_of_factorization_inj {S : Set ℕ} {p : ℕ} (hp : p.Prime)
    (hpos : ∀ x ∈ S, 0 < x)
    (hinj : Set.InjOn (fun x => x.factorization p) S) :
    S.IsDissociated := by
  rw [c3_isDissociated_iff_disjoint_sum]
  intro X Y hX hY hdisj hsum
  by_contra hne
  have hunion_ne : (X ∪ Y).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hempty
    exact hne hempty
  rcases Finset.exists_min_image (X ∪ Y) (fun z => z.factorization p) hunion_ne with ⟨m, hmU, hm_min⟩
  let k := m.factorization p
  have hmS : m ∈ S := by
    rcases Finset.mem_union.mp hmU with hmX | hmY
    · exact hX (Finset.mem_coe.mpr hmX)
    · exact hY (Finset.mem_coe.mpr hmY)
  have hdvd_other : ∀ z ∈ X ∪ Y, z ≠ m → p ^ (k + 1) ∣ z := by
    intro z hzU hzm
    have hzS : z ∈ S := by
      rcases Finset.mem_union.mp hzU with hzX | hzY
      · exact hX (Finset.mem_coe.mpr hzX)
      · exact hY (Finset.mem_coe.mpr hzY)
    have hle : k ≤ z.factorization p := hm_min z hzU
    have hne_val : k ≠ z.factorization p := fun heq => hzm (hinj hzS hmS heq.symm)
    have hlt : k + 1 ≤ z.factorization p := by omega
    exact dvd_trans (Nat.pow_dvd_pow p hlt) (Nat.ordProj_dvd z p)
  have hm_ndvd : ¬ (p ^ (k + 1) ∣ m) :=
    Nat.pow_succ_factorization_not_dvd (Nat.ne_of_gt (hpos m hmS)) hp
  rcases Finset.mem_union.mp hmU with hmX | hmY
  · have hdvdY : p ^ (k + 1) ∣ ∑ y ∈ Y, y := by
      refine Finset.dvd_sum fun y hy => hdvd_other y (Finset.mem_union_right X hy) ?_
      intro heq
      subst heq
      exact Finset.disjoint_left.mp hdisj hmX hy
    have hdvdXe : p ^ (k + 1) ∣ ∑ x ∈ X.erase m, x := by
      refine Finset.dvd_sum fun x hx =>
        hdvd_other x (Finset.mem_union_left Y (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    have hsum_eq : (∑ x ∈ X.erase m, x) + m = ∑ y ∈ Y, y := by
      rw [Finset.sum_erase_add X (fun x => x) hmX, hsum]
    rw [← hsum_eq] at hdvdY
    exact hm_ndvd ((Nat.dvd_add_right hdvdXe).mp hdvdY)
  · have hdvdX : p ^ (k + 1) ∣ ∑ x ∈ X, x := by
      refine Finset.dvd_sum fun x hx => hdvd_other x (Finset.mem_union_left Y hx) ?_
      intro heq
      subst heq
      exact Finset.disjoint_left.mp hdisj hx hmY
    have hdvdYe : p ^ (k + 1) ∣ ∑ y ∈ Y.erase m, y := by
      refine Finset.dvd_sum fun y hy =>
        hdvd_other y (Finset.mem_union_right X (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
    have hsum_eq : (∑ y ∈ Y.erase m, y) + m = ∑ x ∈ X, x := by
      rw [Finset.sum_erase_add Y (fun y => y) hmY, ← hsum]
    rw [← hsum_eq] at hdvdX
    exact hm_ndvd ((Nat.dvd_add_right hdvdYe).mp hdvdX)

lemma c3_finite_union_of_bounded_factorization_fibers {A : Set ℕ} {p M : ℕ} (hp : p.Prime)
    (hpos : ∀ x ∈ A, 0 < x)
    (hfib : ∀ k : ℕ, ∃ F : Finset ℕ, F.card ≤ M ∧
      ∀ x ∈ A, x.factorization p = k → x ∈ F) :
    ∃ (T : Set (Set ℕ)), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T := by
  classical
  let F : ℕ → Finset ℕ := fun k => Classical.choose (hfib k)
  have hFcard : ∀ k : ℕ, (F k).card ≤ M := fun k => (Classical.choose_spec (hfib k)).1
  have hFcov : ∀ k : ℕ, ∀ x ∈ A, x.factorization p = k → x ∈ F k :=
    fun k => (Classical.choose_spec (hfib k)).2
  let rank : ℕ → ℕ → ℕ := fun k x => ((F k).filter (fun y => y < x)).card
  have hrank_lt : ∀ k x, x ∈ F k → rank k x < M := by
    intro k x hx
    have hss : (F k).filter (fun y => y < x) ⊂ F k := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      rw [← heq] at hx
      exact Nat.lt_irrefl x (Finset.mem_filter.mp hx).2
    exact lt_of_lt_of_le (Finset.card_lt_card hss) (hFcard k)
  have hrank_inj : ∀ k x y, x ∈ F k → y ∈ F k → x < y → rank k x < rank k y := by
    intro k x y hx hy hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hxy⟩
    · intro heq
      have hx' : x ∈ (F k).filter (fun z => z < x) := by
        rw [heq]
        exact Finset.mem_filter.mpr ⟨hx, hxy⟩
      exact Nat.lt_irrefl x (Finset.mem_filter.mp hx').2
  let S : Fin M → Set ℕ := fun i =>
    {x ∈ A | rank (x.factorization p) x = i.val}
  refine ⟨Set.range S, ?_, Set.finite_range S, ?_⟩
  · rintro _ ⟨i, rfl⟩
    refine c3_isDissociated_of_factorization_inj hp (fun x hx => hpos x hx.1) ?_
    intro x hx y hy hveq
    dsimp only at hveq
    by_contra hxy
    have hxF : x ∈ F (x.factorization p) := hFcov (x.factorization p) x hx.1 rfl
    have hyF : y ∈ F (x.factorization p) := hFcov (x.factorization p) y hy.1 hveq.symm
    have hreq : rank (x.factorization p) x = rank (x.factorization p) y := by
      rw [hx.2, ← hy.2, hveq]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact absurd hreq (ne_of_lt (hrank_inj (x.factorization p) x y hxF hyF hlt))
    · exact absurd hreq.symm (ne_of_lt (hrank_inj (x.factorization p) y x hyF hxF hgt))
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range]
    constructor
    · intro hxA
      have hxF : x ∈ F (x.factorization p) := hFcov (x.factorization p) x hxA rfl
      let i : Fin M := ⟨rank (x.factorization p) x, hrank_lt (x.factorization p) x hxF⟩
      exact ⟨S i, ⟨i, rfl⟩, ⟨hxA, rfl⟩⟩
    · rintro ⟨_, ⟨i, rfl⟩, ⟨hxA, _⟩⟩
      exact hxA

lemma c3_greedy_coloring_of_prop_dissociated {c : ℝ} (_hc : 0 < c) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (B : Finset ℕ),
      c2_IsFinsetPropDissociated c B →
      (1 - c) ^ k * (B.card : ℝ) < 1 →
      c1_HasFiniteDissociatedColoring k B := by
  classical
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ B hB hlt
    by_cases hBe : B = ∅
    · subst hBe
      refine ⟨fun _ => ⟨0, Nat.succ_pos k⟩, fun _ => ?_⟩
      refine c1_isDissociated_mono ?_ c1_isDissociated_empty
      intro x hx
      exact False.elim (by simpa using hx.1)
    · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBe
      rcases hB B (Finset.Subset.refl B) with ⟨S, hSB, hScard, hSdis⟩
      have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
      have hS_le_B : (S.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hSB
      have hc_le_one : c ≤ 1 := by nlinarith
      have h1mc_nonneg : 0 ≤ 1 - c := by linarith
      have hsdiff_card : ((B \ S).card : ℝ) = (B.card : ℝ) - (S.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hSB]
        exact Nat.cast_sub (Finset.card_le_card hSB)
      have hsdiff_le : ((B \ S).card : ℝ) ≤ (1 - c) * (B.card : ℝ) := by
        linarith
      cases k with
      | zero =>
        have hlt1 : ((B \ S).card : ℝ) < 1 := by
          rw [Nat.zero_add, pow_one] at hlt
          linarith
        have hcard0 : (B \ S).card = 0 := by
          have : (B \ S).card < 1 := by exact_mod_cast hlt1
          omega
        have hBS_eq : B = S := by
          have hsub : B \ S = ∅ := Finset.card_eq_zero.mp hcard0
          exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsub) hSB
        refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => ?_⟩
        refine c1_isDissociated_mono ?_ hSdis
        intro x hx
        rw [← hBS_eq]
        exact hx.1
      | succ m =>
        have hB'prop : c2_IsFinsetPropDissociated c (B \ S) := by
          intro C hC
          exact hB C (Finset.Subset.trans hC Finset.sdiff_subset)
        have hpow_nonneg : 0 ≤ (1 - c) ^ (m + 1) := pow_nonneg h1mc_nonneg (m + 1)
        have hlt' : (1 - c) ^ (m + 1) * ((B \ S).card : ℝ) < 1 := by
          have hmul : (1 - c) ^ (m + 1) * ((B \ S).card : ℝ) ≤
              (1 - c) ^ (m + 1) * ((1 - c) * (B.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsdiff_le hpow_nonneg
          have hpow_eq : (1 - c) ^ (m + 1) * ((1 - c) * (B.card : ℝ)) =
              (1 - c) ^ (m + 2) * (B.card : ℝ) := by ring
          linarith
        rcases ih (Nat.succ_pos m) (B \ S) hB'prop hlt' with ⟨f, hf⟩
        let g : ℕ → Fin (m + 2) := fun n =>
          if n ∈ S then ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ else (f n).castSucc
        refine ⟨g, fun i => ?_⟩
        by_cases hi : i.val < m + 1
        · let j : Fin (m + 1) := ⟨i.val, hi⟩
          refine c1_isDissociated_mono ?_ (hf j)
          intro x ⟨hxB, hgx⟩
          have hx_notS : x ∉ S := by
            intro hxS
            simp only [g, hxS, ↓reduceIte] at hgx
            have hval : m + 1 = i.val := congrArg Fin.val hgx
            omega
          simp only [g, hx_notS, ↓reduceIte] at hgx
          refine ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hxB, hx_notS⟩), ?_⟩
          apply Fin.ext
          have hval : (f x).val = i.val := congrArg Fin.val hgx
          exact hval
        · refine c1_isDissociated_mono ?_ hSdis
          intro x ⟨_, hgx⟩
          by_contra hx_notS
          have hx_notS' : x ∉ S := fun h => hx_notS (Finset.mem_coe.mpr h)
          simp only [g, hx_notS', ↓reduceIte] at hgx
          have hval : (f x).val = i.val := congrArg Fin.val hgx
          have hlt_i : i.val < m + 1 := hval ▸ (f x).isLt
          exact hi hlt_i

lemma c4_sq_le_two_pow_succ (m : ℕ) : m * m ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> decide
    · have h1 : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
      have h2 : 2 * k + 1 ≤ k * k := by nlinarith
      have h3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
      omega

lemma c4_pow_ceil_le_explicit {A : Set ℕ} {c : ℝ} (hc : 0 < c)
    (hprop : ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A →
      ∃ S ⊆ B, (S.card : ℝ) ≥ c * (B.card : ℝ) ∧ (S : Set ℕ).IsDissociated)
    {B : Finset ℕ} {N : ℕ} (hBA : (B : Set ℕ) ⊆ A) (hN : ∀ x ∈ B, x ≤ N) :
    (2 : ℝ) ^ Nat.ceil (c * (B.card : ℝ)) ≤ 4 * (N : ℝ) ^ 2 / c ^ 2 + 2 := by
  let m : ℕ := Nat.ceil (c * (B.card : ℝ))
  have h1 : (2 : ℝ) ^ m ≤ (N : ℝ) * (B.card : ℝ) + 1 := by
    exact_mod_cast c2_pow_ceil_le_of_prop_dissociated hc hprop hBA hN
  have hcm : c * (B.card : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have h2 : c * (2 : ℝ) ^ m ≤ (N : ℝ) * (m : ℝ) + c := by
    have hmul : c * (2 : ℝ) ^ m ≤ c * ((N : ℝ) * (B.card : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
    have hNm : (N : ℝ) * (c * (B.card : ℝ)) ≤ (N : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hcm (Nat.cast_nonneg N)
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
  have hsq : (c * (2 : ℝ) ^ m) ^ 2 ≤ ((N : ℝ) * (m : ℝ) + c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have hmsq : (m : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ m := by
    have hnat := c4_sq_le_two_pow_succ m
    have hcast : ((m * m : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    rw [pow_succ] at hcast
    nlinarith
  have hupper : ((N : ℝ) * (m : ℝ) + c) ^ 2 ≤ (4 * (N : ℝ) ^ 2 + 2 * c ^ 2) * (2 : ℝ) ^ m := by
    have hsplit : ((N : ℝ) * (m : ℝ) + c) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * (m : ℝ) ^ 2 + 2 * c ^ 2 := by
      nlinarith [sq_nonneg ((N : ℝ) * (m : ℝ) - c)]
    have hN2 : 0 ≤ 2 * (N : ℝ) ^ 2 := by positivity
    have hc2 : 0 ≤ 2 * c ^ 2 := by positivity
    nlinarith
  have hcomb : c ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ m ≤ (4 * (N : ℝ) ^ 2 + 2 * c ^ 2) * (2 : ℝ) ^ m := by
    have hsq_eq : (c * (2 : ℝ) ^ m) ^ 2 = c ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ m := by ring
    linarith
  have hcancel : c ^ 2 * (2 : ℝ) ^ m ≤ 4 * (N : ℝ) ^ 2 + 2 * c ^ 2 :=
    le_of_mul_le_mul_right hcomb hpow_pos
  have hc2_pos : 0 < c ^ 2 := by positivity
  rw [le_iff_lt_or_eq] at hcancel
  have hdiv : (2 : ℝ) ^ m ≤ (4 * (N : ℝ) ^ 2 + 2 * c ^ 2) / c ^ 2 := by
    rw [le_div_iff₀ hc2_pos]
    rcases hcancel with hlt | heq <;> linarith
  have hEq : (4 * (N : ℝ) ^ 2 + 2 * c ^ 2) / c ^ 2 = 4 * (N : ℝ) ^ 2 / c ^ 2 + 2 := by
    field_simp
  linarith

lemma c4_card_le_log_bound {A : Set ℕ} {c : ℝ} (hc : 0 < c)
    (hprop : ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A →
      ∃ S ⊆ B, (S.card : ℝ) ≥ c * (B.card : ℝ) ∧ (S : Set ℕ).IsDissociated)
    {B : Finset ℕ} {N : ℕ} (hBA : (B : Set ℕ) ⊆ A) (hN : ∀ x ∈ B, x ≤ N) :
    (B.card : ℝ) ≤ Real.log (4 * (N : ℝ) ^ 2 / c ^ 2 + 2) / (c * Real.log 2) := by
  let m : ℕ := Nat.ceil (c * (B.card : ℝ))
  have hexp := c4_pow_ceil_le_explicit hc hprop hBA hN
  have hlog_le : Real.log ((2 : ℝ) ^ m) ≤ Real.log (4 * (N : ℝ) ^ 2 / c ^ 2 + 2) :=
    Real.log_le_log (by positivity) hexp
  rw [Real.log_pow] at hlog_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcm : c * (B.card : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hprod : (B.card : ℝ) * (c * Real.log 2) ≤ Real.log (4 * (N : ℝ) ^ 2 / c ^ 2 + 2) := by
    have hmul : c * (B.card : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcm (le_of_lt hlog2_pos)
    linarith
  exact (le_div_iff₀ (mul_pos hc hlog2_pos)).mpr hprod

lemma c4_greedy_log_coloring {c : ℝ} (hc : 0 < c) {B : Finset ℕ}
    (hBne : B.Nonempty) (hB : c2_IsFinsetPropDissociated c B) :
    c1_HasFiniteDissociatedColoring (Nat.floor (Real.log (B.card : ℝ) / c) + 1) B := by
  let k : ℕ := Nat.floor (Real.log (B.card : ℝ) / c) + 1
  refine c3_greedy_coloring_of_prop_dissociated hc k (Nat.succ_pos _) B hB ?_
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  rcases hB B (Finset.Subset.refl B) with ⟨S, hSB, hScard, _⟩
  have hS_le_B : (S.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hSB
  have hc_le1 : c ≤ 1 := by nlinarith
  rcases eq_or_lt_of_le hc_le1 with rfl | hclt1
  · dsimp only [k]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_lt_one]
  · have h1mc_nonneg : 0 ≤ 1 - c := by linarith
    have h1mc_exp : 1 - c ≤ Real.exp (-c) := by
      have h := Real.add_one_le_exp (-c)
      linarith
    have hpow_le : (1 - c) ^ k ≤ Real.exp (-(k : ℝ) * c) := by
      have h1 : (1 - c) ^ k ≤ (Real.exp (-c)) ^ k := pow_le_pow_left₀ h1mc_nonneg h1mc_exp k
      rw [← Real.exp_nat_mul] at h1
      have hmul : (k : ℝ) * -c = -(k : ℝ) * c := by ring
      rwa [hmul] at h1
    have hk_gt : Real.log (B.card : ℝ) / c < (k : ℝ) := by
      dsimp only [k]
      exact_mod_cast Nat.lt_floor_add_one (Real.log (B.card : ℝ) / c)
    have hlog_lt : Real.log (B.card : ℝ) < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk_gt
    have hexp_lt : Real.exp (-(k : ℝ) * c) < (B.card : ℝ)⁻¹ := by
      have hneg : -(k : ℝ) * c < -Real.log (B.card : ℝ) := by linarith
      have h1 : Real.exp (-(k : ℝ) * c) < Real.exp (-Real.log (B.card : ℝ)) :=
        Real.exp_lt_exp.mpr hneg
      rw [Real.exp_neg, Real.exp_log hBpos] at h1
      exact h1
    have hlt1 : Real.exp (-(k : ℝ) * c) * (B.card : ℝ) < 1 := by
      have h1 := mul_lt_mul_of_pos_right hexp_lt hBpos
      rwa [inv_mul_cancel₀ (ne_of_gt hBpos)] at h1
    have hle2 : (1 - c) ^ k * (B.card : ℝ) ≤ Real.exp (-(k : ℝ) * c) * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_le (le_of_lt hBpos)
    linarith

lemma c4_no_small_circuit_of_prop_dissociated {c : ℝ} {r : ℕ} (hr : 0 < r)
    (hc : ((r - 1 : ℕ) : ℝ) / (r : ℝ) < c) {B : Finset ℕ}
    (hB : c2_IsFinsetPropDissociated c B) :
    ∀ X Y : Finset ℕ, X ⊆ B → Y ⊆ B → Disjoint X Y →
      (X ∪ Y).card ≤ r → (∑ x ∈ X, x) = (∑ y ∈ Y, y) → X = ∅ ∧ Y = ∅ := by
  intro X Y hXB hYB hdisj hcard hsum
  by_contra hne
  have hXY_ne : (X ∪ Y).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hempty
    exact hne hempty
  have hXY_sub : X ∪ Y ⊆ B := Finset.union_subset hXB hYB
  rcases hB (X ∪ Y) hXY_sub with ⟨S, hSsub, hScard, hSdis⟩
  have hXY_pos : 0 < (X ∪ Y).card := Finset.card_pos.mpr hXY_ne
  have hS_ne_XY : S ≠ X ∪ Y := by
    intro heq
    subst heq
    have hXsub : (X : Set ℕ) ⊆ ((X ∪ Y : Finset ℕ) : Set ℕ) :=
      Finset.coe_subset.mpr Finset.subset_union_left
    have hYsub : (Y : Set ℕ) ⊆ ((X ∪ Y : Finset ℕ) : Set ℕ) :=
      Finset.coe_subset.mpr Finset.subset_union_right
    exact hne ((c3_isDissociated_iff_disjoint_sum _).mp hSdis X Y hXsub hYsub hdisj hsum)
  have hS_lt : S.card < (X ∪ Y).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, hS_ne_XY⟩)
  have hS_le : S.card + 1 ≤ (X ∪ Y).card := hS_lt
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hXY_pos_r : (0 : ℝ) < ((X ∪ Y).card : ℝ) := by exact_mod_cast hXY_pos
  have h1 : ((r - 1 : ℕ) : ℝ) / (r : ℝ) * ((X ∪ Y).card : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hc hXY_pos_r) hScard
  have h2 : ((r - 1 : ℕ) : ℝ) * ((X ∪ Y).card : ℝ) < (r : ℝ) * (S.card : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left h1 hr_pos
    field_simp at hmul
    linarith
  have h2_nat : (r - 1) * (X ∪ Y).card < r * S.card := by exact_mod_cast h2
  have h3 : (r - 1) * (X ∪ Y).card + (X ∪ Y).card = r * (X ∪ Y).card := by
    cases r with
    | zero => omega
    | succ r' => simp only [Nat.add_sub_cancel]; ring
  have h4 : r * S.card + r ≤ r * (X ∪ Y).card := by
    have := Nat.mul_le_mul_left r hS_le
    linarith
  omega

lemma c4_two_coloring_of_gt_ratio_card_le {c : ℝ} {r : ℕ} (hr : 0 < r)
    (hc : ((r - 1 : ℕ) : ℝ) / (r : ℝ) < c) {B : Finset ℕ}
    (hB : c2_IsFinsetPropDissociated c B) (hcard : B.card ≤ r * (r + 1)) :
    c1_HasFiniteDissociatedColoring 2 B := by
  classical
  by_cases hBe : B = ∅
  · subst hBe
    refine ⟨fun _ => ⟨0, by decide⟩, fun _ => ?_⟩
    refine c1_isDissociated_mono ?_ c1_isDissociated_empty
    intro x hx
    exact False.elim (by simpa using hx.1)
  · have hBpos : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBe)
    rcases hB B (Finset.Subset.refl B) with ⟨S, hSB, hScard, hSdis⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hBpos_r : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos
    have h1 : ((r - 1 : ℕ) : ℝ) / (r : ℝ) * (B.card : ℝ) < (S.card : ℝ) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hc hBpos_r) hScard
    have h2 : ((r - 1 : ℕ) : ℝ) * (B.card : ℝ) < (r : ℝ) * (S.card : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left h1 hr_pos
      field_simp at hmul
      linarith
    have h2_nat : (r - 1) * B.card < r * S.card := by exact_mod_cast h2
    have hS_le_B : S.card ≤ B.card := Finset.card_le_card hSB
    have hsdiff_eq : (B \ S).card = B.card - S.card := Finset.card_sdiff_of_subset hSB
    have hr_mul : r * (B \ S).card < B.card := by
      rw [hsdiff_eq]
      cases r with
      | zero => omega
      | succ r' =>
        simp only [Nat.add_sub_cancel] at h2_nat
        zify [hS_le_B]
        zify at h2_nat
        linarith
    have hsdiff_le_r : (B \ S).card ≤ r := by nlinarith
    have hBS_dis : ((B \ S : Finset ℕ) : Set ℕ).IsDissociated := by
      rw [c3_isDissociated_iff_disjoint_sum]
      intro X Y hX hY hdisj hsum
      have hX' : X ⊆ B \ S := Finset.coe_subset.mp hX
      have hY' : Y ⊆ B \ S := Finset.coe_subset.mp hY
      have hXY_card : (X ∪ Y).card ≤ r :=
        le_trans (Finset.card_le_card (Finset.union_subset hX' hY')) hsdiff_le_r
      exact c4_no_small_circuit_of_prop_dissociated hr hc hB X Y
        (Finset.Subset.trans hX' Finset.sdiff_subset)
        (Finset.Subset.trans hY' Finset.sdiff_subset) hdisj hXY_card hsum
    let col : ℕ → Fin 2 := fun n => if n ∈ S then ⟨0, by decide⟩ else ⟨1, by decide⟩
    refine ⟨col, fun i => ?_⟩
    fin_cases i
    · refine c1_isDissociated_mono ?_ hSdis
      intro x ⟨_, hcx⟩
      by_contra hxS
      have hxS' : x ∉ S := fun h => hxS (Finset.mem_coe.mpr h)
      simp only [col, hxS', ↓reduceIte] at hcx
      exact (by decide : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩) hcx
    · refine c1_isDissociated_mono ?_ hBS_dis
      intro x ⟨hxB, hcx⟩
      have hx_notS : x ∉ S := by
        intro hxS
        simp only [col, hxS, ↓reduceIte] at hcx
        exact (by decide : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩) hcx
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hxB, hx_notS⟩)

lemma c4_finite_union_union_closure {A₁ A₂ : Set ℕ}
    (h₁ : ∃ (T : Set (Set ℕ)), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A₁ = ⋃₀ T)
    (h₂ : ∃ (T : Set (Set ℕ)), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A₂ = ⋃₀ T) :
    ∃ (T : Set (Set ℕ)), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A₁ ∪ A₂ = ⋃₀ T := by
  rcases h₁ with ⟨T₁, hdis₁, hfin₁, rfl⟩
  rcases h₂ with ⟨T₂, hdis₂, hfin₂, rfl⟩
  refine ⟨T₁ ∪ T₂, ?_, hfin₁.union hfin₂, (Set.sUnion_union T₁ T₂).symm⟩
  rintro S (hS₁ | hS₂)
  · exact hdis₁ S hS₁
  · exact hdis₂ S hS₂

lemma c4_singleton_isDissociated_of_pos {a : ℕ} (ha : 0 < a) :
    ({a} : Set ℕ).IsDissociated := by
  refine c1_isDissociated_of_lacunary (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · rw [Set.mem_singleton_iff.mp hx]; exact ha
  · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at hxy
    exact False.elim (lt_irrefl a hxy)

def c4_HasFractionalDissociatedColoring (W : ℝ) (B : Finset ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → Finset ℕ) (w : ι → ℝ),
    (∀ i, S i ⊆ B ∧ ((S i : Finset ℕ) : Set ℕ).IsDissociated ∧ 0 ≤ w i) ∧
    (∑ i, w i) ≤ W ∧
    (∀ x ∈ B, 1 ≤ ∑ i, if x ∈ S i then w i else 0)

lemma c4_fractional_coloring_implies_prop_dissociated {W : ℝ} (hW : 0 < W) {B : Finset ℕ}
    (hfrac : c4_HasFractionalDissociatedColoring W B) :
    c2_IsFinsetPropDissociated (1 / W) B := by
  rcases hfrac with ⟨ι, hfin, S, w, hS, hsumW, hcov⟩
  intro C hCB
  by_cases hCe : C = ∅
  · subst hCe
    refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩
    simpa only [Finset.coe_empty] using c1_isDissociated_empty
  · have hCpos : (0 : ℝ) < (C.card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hCe)
    have hdouble : (C.card : ℝ) ≤ ∑ i : ι, w i * ((C ∩ S i).card : ℝ) := by
      have h1 : (C.card : ℝ) = ∑ _x ∈ C, (1 : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      calc ∑ _x ∈ C, (1 : ℝ)
          ≤ ∑ x ∈ C, ∑ i : ι, if x ∈ S i then w i else 0 :=
            Finset.sum_le_sum fun x hx => hcov x (hCB hx)
        _ = ∑ i : ι, ∑ x ∈ C, if x ∈ S i then w i else 0 := Finset.sum_comm
        _ = ∑ i : ι, w i * ((C ∩ S i).card : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hfilt : C.filter (fun x => x ∈ S i) = C ∩ S i := by
              ext x; simp only [Finset.mem_filter, Finset.mem_inter]
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hex : ∃ i : ι, (1 / W) * (C.card : ℝ) ≤ ((C ∩ S i).card : ℝ) := by
      by_contra hno
      push Not at hno
      have hW_pos : (0 : ℝ) < (1 / W) * (C.card : ℝ) := by positivity
      have hstrict : ∑ i : ι, w i * ((C ∩ S i).card : ℝ) < (C.card : ℝ) := by
        by_cases hsum0 : (∑ i : ι, w i) = 0
        · have hw0 : ∀ i : ι, w i = 0 := fun i =>
            le_antisymm (by
              have hle : w i ≤ ∑ j : ι, w j :=
                Finset.single_le_sum (fun j _ => (hS j).2.2) (Finset.mem_univ i)
              linarith) (hS i).2.2
          have h0 : ∑ i : ι, w i * ((C ∩ S i).card : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [hw0 i, zero_mul]
          linarith
        · have hne_i : ∃ i : ι, 0 < w i := by
            by_contra hall
            push Not at hall
            have h0 : ∑ i : ι, w i = 0 :=
              Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hS i).2.2
            exact hsum0 h0
          rcases hne_i with ⟨i₀, hi₀⟩
          have hlt_strict : ∑ i : ι, w i * ((C ∩ S i).card : ℝ) <
              ∑ i : ι, w i * ((1 / W) * (C.card : ℝ)) := by
            refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hno i)) (hS i).2.2)
              ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hno i₀) hi₀⟩
          rw [← Finset.sum_mul] at hlt_strict
          have hleW : (∑ i : ι, w i) * ((1 / W) * (C.card : ℝ)) ≤ W * ((1 / W) * (C.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hsumW (le_of_lt hW_pos)
          have hcancel : W * ((1 / W) * (C.card : ℝ)) = (C.card : ℝ) := by field_simp
          linarith
      linarith
    rcases hex with ⟨i, hi⟩
    refine ⟨C ∩ S i, Finset.inter_subset_left, hi, ?_⟩
    exact c1_isDissociated_mono (Finset.coe_subset.mpr Finset.inter_subset_right) (hS i).2.1

lemma c5_sum_free_of_isDissociated {S : Set ℕ} (hS : S.IsDissociated)
    {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) :
    x + y ≠ z := by
  intro heq
  have h1 : (({x, y} : Finset ℕ) : Set ℕ) ⊆ S := by
    intro a ha
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
    · exact hx
    · rw [Finset.mem_singleton.mp ha']; exact hy
  have h2 : (({z} : Finset ℕ) : Set ℕ) ⊆ S := by
    simp only [Finset.coe_singleton, Set.singleton_subset_iff]
    exact hz
  have hsum : (∑ n ∈ ({x, y} : Finset ℕ), n) = ∑ n ∈ ({z} : Finset ℕ), n := by
    rw [Finset.sum_pair hxy, Finset.sum_singleton, heq]
  have hfeq : ({x, y} : Finset ℕ) = {z} := hS h1 h2 hsum
  have hcard : ({x, y} : Finset ℕ).card = ({z} : Finset ℕ).card := congrArg Finset.card hfeq
  rw [Finset.card_pair hxy, Finset.card_singleton] at hcard
  omega

lemma c5_no_four_distinct_add_eq {S : Set ℕ} (hS : S.IsDissociated)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) :
    a + b ≠ c + d := by
  intro heq
  have h1 : (({a, b} : Finset ℕ) : Set ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
    · exact ha
    · rw [Finset.mem_singleton.mp hx']; exact hb
  have h2 : (({c, d} : Finset ℕ) : Set ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
    · exact hc
    · rw [Finset.mem_singleton.mp hx']; exact hd
  have hsum : (∑ n ∈ ({a, b} : Finset ℕ), n) = ∑ n ∈ ({c, d} : Finset ℕ), n := by
    rw [Finset.sum_pair hab, Finset.sum_pair hcd, heq]
  have hfeq : ({a, b} : Finset ℕ) = {c, d} := hS h1 h2 hsum
  have ha_mem : a ∈ ({c, d} : Finset ℕ) := hfeq ▸ Finset.mem_insert_self a {b}
  rcases Finset.mem_insert.mp ha_mem with h1' | h2'
  · exact hac h1'
  · exact had (Finset.mem_singleton.mp h2')

lemma c5_no_four_term_ap_of_isDissociated {S : Set ℕ} (hS : S.IsDissociated)
    {a d : ℕ} (hd : 0 < d)
    (h0 : a ∈ S) (h1 : a + d ∈ S) (h2 : a + 2 * d ∈ S) (h3 : a + 3 * d ∈ S) :
    False := by
  have hne := c5_no_four_distinct_add_eq hS h0 h3 h1 h2
    (by omega) (by omega) (by omega) (by omega)
  omega

lemma c5_shift_does_not_preserve_dissociated :
    (({1, 2, 4} : Finset ℕ) : Set ℕ).IsDissociated ∧
    ¬ ((({1, 2, 4} : Finset ℕ).image (· + 1) : Finset ℕ) : Set ℕ).IsDissociated := by
  refine ⟨c1_isDissociated_of_finset_powerset (by decide), ?_⟩
  intro hdis
  have h1 : (({2, 3} : Finset ℕ) : Set ℕ) ⊆ ((({1, 2, 4} : Finset ℕ).image (· + 1) : Finset ℕ) : Set ℕ) :=
    Finset.coe_subset.mpr (by decide)
  have h2 : (({5} : Finset ℕ) : Set ℕ) ⊆ ((({1, 2, 4} : Finset ℕ).image (· + 1) : Finset ℕ) : Set ℕ) :=
    Finset.coe_subset.mpr (by decide)
  have hsum : (∑ n ∈ ({2, 3} : Finset ℕ), n) = ∑ n ∈ ({5} : Finset ℕ), n := by decide
  exact (by decide : ({2, 3} : Finset ℕ) ≠ {5}) (hdis h1 h2 hsum)

lemma c5_isProportionatelyDissociated_mono {A₁ A₂ : Set ℕ} (hsub : A₁ ⊆ A₂)
    (h : A₂.IsProportionatelyDissociated) : A₁.IsProportionatelyDissociated := by
  rcases h with ⟨c, hc, hprop⟩
  exact ⟨c, hc, fun B hB => hprop B (Set.Subset.trans hB hsub)⟩

lemma c5_isProportionatelyDissociated_union {A₁ A₂ : Set ℕ}
    (h₁ : A₁.IsProportionatelyDissociated) (h₂ : A₂.IsProportionatelyDissociated) :
    (A₁ ∪ A₂).IsProportionatelyDissociated := by
  classical
  rcases h₁ with ⟨c₁, hc₁, hprop₁⟩
  rcases h₂ with ⟨c₂, hc₂, hprop₂⟩
  let c : ℝ := min c₁ c₂ / 2
  have hc : 0 < c := by
    dsimp only [c]
    have : 0 < min c₁ c₂ := lt_min hc₁ hc₂
    linarith
  refine ⟨c, hc, fun B hBA => ?_⟩
  let B₁ : Finset ℕ := B.filter (fun x => x ∈ A₁)
  let B₂ : Finset ℕ := B.filter (fun x => x ∈ A₂)
  have hcov : B ⊆ B₁ ∪ B₂ := by
    intro x hx
    rcases hBA (Finset.mem_coe.mpr hx) with hx1 | hx2
    · exact Finset.mem_union_left B₂ (Finset.mem_filter.mpr ⟨hx, hx1⟩)
    · exact Finset.mem_union_right B₁ (Finset.mem_filter.mpr ⟨hx, hx2⟩)
  have hcard_le : B.card ≤ B₁.card + B₂.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le B₁ B₂)
  by_cases hhalf : B.card ≤ 2 * B₁.card
  · have hB₁sub : (B₁ : Set ℕ) ⊆ A₁ := fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    rcases hprop₁ B₁ hB₁sub with ⟨S, hSB₁, hScard, hSdis⟩
    refine ⟨S, Finset.Subset.trans hSB₁ (Finset.filter_subset _ _), ?_, hSdis⟩
    have hhalf_r : (B.card : ℝ) ≤ 2 * (B₁.card : ℝ) := by exact_mod_cast hhalf
    have hc_le : c ≤ c₁ / 2 := by
      dsimp only [c]
      have : min c₁ c₂ ≤ c₁ := min_le_left c₁ c₂
      linarith
    have hB1_nonneg : (0 : ℝ) ≤ (B₁.card : ℝ) := Nat.cast_nonneg _
    have hB_nonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hhalf2 : B.card ≤ 2 * B₂.card := by omega
    have hB₂sub : (B₂ : Set ℕ) ⊆ A₂ := fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    rcases hprop₂ B₂ hB₂sub with ⟨S, hSB₂, hScard, hSdis⟩
    refine ⟨S, Finset.Subset.trans hSB₂ (Finset.filter_subset _ _), ?_, hSdis⟩
    have hhalf_r : (B.card : ℝ) ≤ 2 * (B₂.card : ℝ) := by exact_mod_cast hhalf2
    have hc_le : c ≤ c₂ / 2 := by
      dsimp only [c]
      have : min c₁ c₂ ≤ c₂ := min_le_right c₁ c₂
      linarith
    have hB2_nonneg : (0 : ℝ) ≤ (B₂.card : ℝ) := Nat.cast_nonneg _
    have hB_nonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
    nlinarith

lemma c5_finite_isProportionatelyDissociated_of_zero_not_mem {A : Set ℕ}
    (hfin : A.Finite) (h0 : (0 : ℕ) ∉ A) : A.IsProportionatelyDissociated := by
  let T : Set (Set ℕ) := (fun x : ℕ => ({x} : Set ℕ)) '' A
  refine c2_isProportionatelyDissociated_of_finite_union (T := T) ?_ (hfin.image _) ?_
  · rintro _ ⟨a, haA, rfl⟩
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ haA)
    exact c4_singleton_isDissociated_of_pos ha_pos
  · ext x
    simp only [T, Set.mem_sUnion, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, haA, rfl⟩, rfl⟩
      exact haA

lemma c5_finite_coloring_implies_fractional {k : ℕ} (hk : 0 < k) {B : Finset ℕ}
    (hcol : c1_HasFiniteDissociatedColoring k B) :
    c4_HasFractionalDissociatedColoring (k : ℝ) B := by
  classical
  rcases hcol with ⟨f, hf⟩
  refine ⟨Fin k, inferInstance, fun i => B.filter (fun x => f x = i), fun _ => (1 : ℝ), ?_, ?_, ?_⟩
  · intro i
    refine ⟨Finset.filter_subset _ _, ?_, by norm_num⟩
    refine c1_isDissociated_mono ?_ (hf i)
    intro x hx
    have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    exact ⟨Finset.mem_coe.mpr hmem.1, hmem.2⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, le_refl]
  · intro x hx
    have hle : (if x ∈ B.filter (fun y => f y = f x) then (1 : ℝ) else 0) ≤
        ∑ i : Fin k, if x ∈ B.filter (fun y => f y = i) then (1 : ℝ) else 0 :=
      Finset.single_le_sum (f := fun i : Fin k => if x ∈ B.filter (fun y => f y = i) then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ (f x))
    have hx_in : x ∈ B.filter (fun y => f y = f x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
    simp only [hx_in, ↓reduceIte] at hle
    exact hle

lemma c5_coloring_mono_k {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {B : Finset ℕ}
    (hcol : c1_HasFiniteDissociatedColoring k₁ B) :
    c1_HasFiniteDissociatedColoring k₂ B := by
  rcases hcol with ⟨f, hf⟩
  refine ⟨fun n => Fin.castLE h (f n), fun i => ?_⟩
  by_cases hi : i.val < k₁
  · let j : Fin k₁ := ⟨i.val, hi⟩
    refine c1_isDissociated_mono ?_ (hf j)
    intro x ⟨hxB, hfx⟩
    refine ⟨hxB, ?_⟩
    apply Fin.ext
    have hval : (f x).val = i.val := congrArg Fin.val hfx
    exact hval
  · refine c1_isDissociated_mono ?_ c1_isDissociated_empty
    intro x ⟨_, hfx⟩
    have hval : (f x).val = i.val := congrArg Fin.val hfx
    have hlt : i.val < k₁ := hval ▸ (f x).isLt
    exact False.elim (hi hlt)

def c5_PropDissociatedImpliesFractional : Prop :=
  ∀ c : ℝ, 0 < c → ∃ W : ℝ, 0 < W ∧ ∀ B : Finset ℕ,
    c2_IsFinsetPropDissociated c B → c4_HasFractionalDissociatedColoring W B

def c5_FractionalImpliesIntegralColoring : Prop :=
  ∀ W : ℝ, 0 < W → ∃ k : ℕ, ∀ B : Finset ℕ,
    c4_HasFractionalDissociatedColoring W B → c1_HasFiniteDissociatedColoring k B

lemma c5_distinct_pair_sums_of_isDissociated {S : Set ℕ} (hS : S.IsDissociated)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hcd : c ≠ d) (hsum : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : (({a, b} : Finset ℕ) : Set ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
    · exact ha
    · rw [Finset.mem_singleton.mp hx']; exact hb
  have h2 : (({c, d} : Finset ℕ) : Set ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
    · exact hc
    · rw [Finset.mem_singleton.mp hx']; exact hd
  have hsum' : (∑ x ∈ ({a, b} : Finset ℕ), x) = ∑ x ∈ ({c, d} : Finset ℕ), x := by
    rw [Finset.sum_pair hab, Finset.sum_pair hcd]
    exact hsum
  have heq : ({a, b} : Finset ℕ) = {c, d} := hS h1 h2 hsum'
  have ha_in : a ∈ ({c, d} : Finset ℕ) := heq ▸ Finset.mem_insert_self a {b}
  rcases Finset.mem_insert.mp ha_in with rfl | ha_d
  · left; exact ⟨rfl, by omega⟩
  · right
    have had : a = d := Finset.mem_singleton.mp ha_d
    exact ⟨had, by omega⟩

lemma c5_hasFiniteDissociatedColoring_mono_set {k : ℕ} {B₁ B₂ : Finset ℕ} (hsub : B₁ ⊆ B₂)
    (h : c1_HasFiniteDissociatedColoring k B₂) :
    c1_HasFiniteDissociatedColoring k B₁ := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, fun i => c1_isDissociated_mono ?_ (hf i)⟩
  intro x ⟨hxB₁, hfx⟩
  exact ⟨Finset.coe_subset.mpr hsub hxB₁, hfx⟩

lemma c5_coloring_implies_prop_dissociated {k : ℕ} (hk : 0 < k) {B : Finset ℕ}
    (hcol : c1_HasFiniteDissociatedColoring k B) :
    c2_IsFinsetPropDissociated (1 / (k : ℝ)) B := by
  classical
  rcases hcol with ⟨f, hf⟩
  intro C hCB
  have hCcov : C ⊆ (Finset.univ : Finset (Fin k)).biUnion (fun i => C.filter (fun x => f x = i)) := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨f x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hcard_le : (C.card : ℝ) ≤ ∑ i : Fin k, ((C.filter (fun x => f x = i)).card : ℝ) := by
    have hnat : C.card ≤ ∑ i : Fin k, (C.filter (fun x => f x = i)).card :=
      le_trans (Finset.card_le_card hCcov) Finset.card_biUnion_le
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hex : ∃ i : Fin k, (1 / (k : ℝ)) * (C.card : ℝ) ≤ ((C.filter (fun x => f x = i)).card : ℝ) := by
    by_contra hno
    push Not at hno
    let i₀ : Fin k := ⟨0, hk⟩
    have hlt : ∑ i : Fin k, ((C.filter (fun x => f x = i)).card : ℝ) <
        ∑ _i : Fin k, (1 / (k : ℝ)) * (C.card : ℝ) :=
      Finset.sum_lt_sum (fun i _ => le_of_lt (hno i)) ⟨i₀, Finset.mem_univ i₀, hno i₀⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hEq : (k : ℝ) * ((1 / (k : ℝ)) * (C.card : ℝ)) = (C.card : ℝ) := by field_simp
    linarith
  rcases hex with ⟨i, hi⟩
  refine ⟨C.filter (fun x => f x = i), Finset.filter_subset _ _, hi, ?_⟩
  refine c1_isDissociated_mono ?_ (hf i)
  intro x hx
  rcases Finset.mem_filter.mp (Finset.mem_coe.mp hx) with ⟨hxC, hfx⟩
  exact ⟨Finset.mem_coe.mpr (hCB hxC), hfx⟩

def c5_IsFinsetPropDissociated (c : ℝ) (B : Finset ℕ) : Prop :=
  ∀ C ⊆ B, ∃ S ⊆ C, (S.card : ℝ) ≥ c * (C.card : ℝ) ∧ (S : Set ℕ).IsDissociated

def c5_HasFiniteDissociatedColoring (k : ℕ) (B : Finset ℕ) : Prop :=
  ∃ f : ℕ → Fin k, ∀ i : Fin k, ({n ∈ (B : Set ℕ) | f n = i}).IsDissociated

lemma c5_isDissociated_mono {S₁ S₂ : Set ℕ} (hsub : S₁ ⊆ S₂) (h : S₂.IsDissociated) :
    S₁.IsDissociated := by
  intro X hX Y hY hsum
  exact h (Set.Subset.trans hX hsub) (Set.Subset.trans hY hsub) hsum

lemma c5_isDissociated_empty : (∅ : Set ℕ).IsDissociated := by
  intro X hX Y hY _
  ext a
  constructor <;> intro ha
  · exact False.elim (hX (Finset.mem_coe.mpr ha))
  · exact False.elim (hY (Finset.mem_coe.mpr ha))

lemma c5_isDissociated_of_distinct_valuation {S : Set ℕ} {b : ℕ} (hb : 2 ≤ b)
    (v : ℕ → ℕ)
    (hval : ∀ x ∈ S, b ^ v x ∣ x ∧ ¬ b ^ (v x + 1) ∣ x)
    (hinj : Set.InjOn v S) :
    S.IsDissociated := by
  intro X hX Y hY hsum
  dsimp only at hsum
  by_contra hne
  let D : Finset ℕ := (X \ Y) ∪ (Y \ X)
  have hDne : D.Nonempty := by
    by_contra hempty
    apply hne
    ext a
    constructor <;> intro ha
    · by_contra haY
      exact hempty ⟨a, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, haY⟩)⟩
    · by_contra haX
      exact hempty ⟨a, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, haX⟩)⟩
  have hDsub : ∀ z ∈ D, z ∈ S := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzXY | hzYX
    · exact hX (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hzXY).1)
    · exact hY (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hzYX).1)
  have hsdiff_sum : (∑ x ∈ X \ Y, x) = ∑ y ∈ Y \ X, y := by
    have hEqX : X \ (X ∩ Y) = X \ Y := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hEqY : Y \ (Y ∩ X) = Y \ X := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have h1 : (∑ x ∈ X \ Y, x) + (∑ x ∈ X ∩ Y, x) = ∑ x ∈ X, x := by
      rw [← hEqX]; exact Finset.sum_sdiff Finset.inter_subset_left
    have h2 : (∑ y ∈ Y \ X, y) + (∑ y ∈ Y ∩ X, y) = ∑ y ∈ Y, y := by
      rw [← hEqY]; exact Finset.sum_sdiff Finset.inter_subset_left
    rw [Finset.inter_comm Y X] at h2
    omega
  rcases Finset.exists_min_image D v hDne with ⟨m, hmD, hm_min⟩
  have hmS : m ∈ S := hDsub m hmD
  have hdiv_other : ∀ z ∈ D, z ≠ m → b ^ (v m + 1) ∣ z := by
    intro z hzD hzm
    have hzS : z ∈ S := hDsub z hzD
    have hle : v m ≤ v z := hm_min z hzD
    have hne_v : v z ≠ v m := fun heq => hzm (hinj hzS hmS heq)
    have hlt : v m + 1 ≤ v z := by omega
    exact dvd_trans (Nat.pow_dvd_pow b hlt) (hval z hzS).1
  have hm_notdiv : ¬ b ^ (v m + 1) ∣ m := (hval m hmS).2
  rcases Finset.mem_union.mp hmD with hmXY | hmYX
  · have hm_notYX : m ∉ Y \ X := fun h => (Finset.mem_sdiff.mp hmXY).2 (Finset.mem_sdiff.mp h).1
    have hdiv_Y : b ^ (v m + 1) ∣ ∑ y ∈ Y \ X, y :=
      Finset.dvd_sum fun y hy => hdiv_other y (Finset.mem_union_right _ hy) (fun heq => hm_notYX (heq ▸ hy))
    have hdiv_Xe : b ^ (v m + 1) ∣ ∑ x ∈ (X \ Y).erase m, x :=
      Finset.dvd_sum fun x hx =>
        hdiv_other x (Finset.mem_union_left _ (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    have hsum_eq : (∑ x ∈ (X \ Y).erase m, x) + m = ∑ y ∈ Y \ X, y := by
      rw [Finset.sum_erase_add _ (fun x => x) hmXY, hsdiff_sum]
    have hdiv_m : b ^ (v m + 1) ∣ m :=
      (Nat.dvd_add_right hdiv_Xe).mp (hsum_eq.symm ▸ hdiv_Y)
    exact hm_notdiv hdiv_m
  · have hm_notXY : m ∉ X \ Y := fun h => (Finset.mem_sdiff.mp hmYX).2 (Finset.mem_sdiff.mp h).1
    have hdiv_X : b ^ (v m + 1) ∣ ∑ x ∈ X \ Y, x :=
      Finset.dvd_sum fun x hx => hdiv_other x (Finset.mem_union_left _ hx) (fun heq => hm_notXY (heq ▸ hx))
    have hdiv_Ye : b ^ (v m + 1) ∣ ∑ y ∈ (Y \ X).erase m, y :=
      Finset.dvd_sum fun y hy =>
        hdiv_other y (Finset.mem_union_right _ (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
    have hsum_eq : (∑ y ∈ (Y \ X).erase m, y) + m = ∑ x ∈ X \ Y, x := by
      rw [Finset.sum_erase_add _ (fun y => y) hmYX, hsdiff_sum]
    have hdiv_m : b ^ (v m + 1) ∣ m :=
      (Nat.dvd_add_right hdiv_Ye).mp (hsum_eq.symm ▸ hdiv_X)
    exact hm_notdiv hdiv_m

lemma c5_weighted_prop_of_coloring {k : ℕ} (hk : 0 < k) {B : Finset ℕ}
    (hcol : ∃ f : ℕ → Fin k, ∀ i : Fin k, ({n ∈ (B : Set ℕ) | f n = i}).IsDissociated)
    (w : ℕ → ℝ) (hw : ∀ x ∈ B, 0 ≤ w x) :
    ∃ S ⊆ B, (∑ x ∈ S, w x) ≥ (1 / (k : ℝ)) * (∑ x ∈ B, w x) ∧ (S : Set ℕ).IsDissociated := by
  classical
  rcases hcol with ⟨f, hf⟩
  let P : Fin k → Finset ℕ := fun i => B.filter (fun x => f x = i)
  have hsum : ∑ i : Fin k, ∑ x ∈ P i, w x = ∑ x ∈ B, w x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (Finset.univ : Finset (Fin k)))
      (fun _ _ => Finset.mem_univ _)]
  have hex : ∃ i : Fin k, (1 / (k : ℝ)) * (∑ x ∈ B, w x) ≤ ∑ x ∈ P i, w x := by
    by_contra hno
    push Not at hno
    have hlt : ∑ i : Fin k, ∑ x ∈ P i, w x <
        ∑ _i : Fin k, (1 / (k : ℝ)) * (∑ x ∈ B, w x) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        (fun i _ => hno i)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
    have heq : (k : ℝ) * ((1 / (k : ℝ)) * ∑ x ∈ B, w x) = ∑ x ∈ B, w x := by
      field_simp
    linarith
  rcases hex with ⟨i, hi⟩
  refine ⟨P i, Finset.filter_subset _ B, hi, ?_⟩
  have hsub : ((P i : Finset ℕ) : Set ℕ) ⊆ {n ∈ (B : Set ℕ) | f n = i} := by
    intro x hx
    have hxf := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    exact ⟨Finset.mem_coe.mpr hxf.1, hxf.2⟩
  intro X hX Y hY hsumXY
  exact hf i (Set.Subset.trans hX hsub) (Set.Subset.trans hY hsub) hsumXY

def c2_arith_subsetSumEnergy (S : Finset ℕ) : ℕ :=
  ((S.powerset ×ˢ S.powerset).filter fun p => (∑ x ∈ p.1, x) = ∑ x ∈ p.2, x).card

lemma c2_arith_subsetSumEnergy_eq_pow_iff (S : Finset ℕ) :
    c2_arith_subsetSumEnergy S = 2 ^ S.card ↔ (S : Set ℕ).IsDissociated := by
  let E := (S.powerset ×ˢ S.powerset).filter fun p => (∑ x ∈ p.1, x) = ∑ x ∈ p.2, x
  let D := S.powerset.image (fun X => (X, X))
  have hDsub : D ⊆ E := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨X, hX, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX, hX⟩, rfl⟩
  have hDcard : D.card = 2 ^ S.card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_powerset]
  have hEq : E.card = 2 ^ S.card ↔ D = E := by
    rw [← hDcard]
    constructor
    · intro h
      exact Finset.eq_of_subset_of_card_le hDsub h.le
    · intro h
      rw [h]
  change E.card = 2 ^ S.card ↔ _
  rw [hEq]
  constructor
  · intro hDE X hX Y hY hsum
    have hX' : X ∈ S.powerset := Finset.mem_powerset.mpr (Finset.coe_subset.mp hX)
    have hY' : Y ∈ S.powerset := Finset.mem_powerset.mpr (Finset.coe_subset.mp hY)
    have hmem : (X, Y) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX', hY'⟩, hsum⟩
    rw [← hDE] at hmem
    rcases Finset.mem_image.mp hmem with ⟨Z, _, hZ⟩
    exact ((Prod.mk.inj hZ).1).symm.trans (Prod.mk.inj hZ).2
  · intro hS
    apply Finset.Subset.antisymm hDsub
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hsum⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    have h1' : (p.1 : Set ℕ) ⊆ (S : Set ℕ) := Finset.coe_subset.mpr (Finset.mem_powerset.mp h1)
    have h2' : (p.2 : Set ℕ) ⊆ (S : Set ℕ) := Finset.coe_subset.mpr (Finset.mem_powerset.mp h2)
    have heq : p.1 = p.2 := hS h1' h2' hsum
    exact Finset.mem_image.mpr ⟨p.1, h1, Prod.ext rfl heq⟩

lemma c2_toy_isDissociated_triple {x y z : ℕ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    ({x, y, z} : Set ℕ).IsDissociated ↔ x + y ≠ z := by
  constructor
  · intro hS
    exact c5_sum_free_of_isDissociated hS (by simp) (by simp) (by simp) (by omega)
  · intro hne X hX Y hY hsum
    dsimp only at hsum
    have hsum_eq : ∀ W : Finset ℕ, (W : Set ℕ) ⊆ {x, y, z} →
        ∑ n ∈ W, n = (if x ∈ W then x else 0) + (if y ∈ W then y else 0) + (if z ∈ W then z else 0) := by
      intro W hW
      have hsub : W ⊆ ({x, y, z} : Finset ℕ) := by
        intro n hn
        have := hW (Finset.mem_coe.mpr hn)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact this
      have hinter : ({x, y, z} : Finset ℕ).filter (· ∈ W) = W := by
        ext n
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      calc ∑ n ∈ W, n
          = ∑ n ∈ ({x, y, z} : Finset ℕ).filter (· ∈ W), n := by rw [hinter]
        _ = ∑ n ∈ ({x, y, z} : Finset ℕ), if n ∈ W then n else 0 := Finset.sum_filter _ _
        _ = (if x ∈ W then x else 0) + (if y ∈ W then y else 0) + (if z ∈ W then z else 0) := by
            rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
                Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
                Finset.sum_singleton]
            omega
    have hXsum := hsum_eq X hX
    have hYsum := hsum_eq Y hY
    have hmem_iff : (x ∈ X ↔ x ∈ Y) ∧ (y ∈ X ↔ y ∈ Y) ∧ (z ∈ X ↔ z ∈ Y) := by
      by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X <;> by_cases hzX : z ∈ X <;>
      by_cases hxY : x ∈ Y <;> by_cases hyY : y ∈ Y <;> by_cases hzY : z ∈ Y <;>
      simp only [hxX, hyX, hzX, hxY, hyY, hzY, ↓reduceIte, iff_self, true_iff, false_iff,
        not_true_eq_false, and_self] at hXsum hYsum ⊢ <;>
      omega
    ext n
    constructor
    · intro hn
      have := hX (Finset.mem_coe.mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl | rfl
      · exact hmem_iff.1.mp hn
      · exact hmem_iff.2.1.mp hn
      · exact hmem_iff.2.2.mp hn
    · intro hn
      have := hY (Finset.mem_coe.mpr hn)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl | rfl
      · exact hmem_iff.1.mpr hn
      · exact hmem_iff.2.1.mpr hn
      · exact hmem_iff.2.2.mpr hn

lemma c2_arith_choose_le_ap_slice {S : Finset ℕ} (hS : (S : Set ℕ).IsDissociated)
    {a d L : ℕ} (hd : 0 < d) (hsub : ∀ x ∈ S, ∃ j < L, x = a + j * d) :
    Nat.choose S.card (S.card / 2) ≤ (S.card / 2) * L + 1 := by
  let k : ℕ := S.card / 2
  let f : ℕ → ℕ := fun x => (x - a) / d
  let g : Finset ℕ → ℕ := fun X => ∑ x ∈ X, f x
  have hfx : ∀ x ∈ S, f x < L ∧ a + f x * d = x := by
    intro x hx
    rcases hsub x hx with ⟨j, hjL, rfl⟩
    have hf : f (a + j * d) = j := by
      dsimp only [f]
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel j hd]
    rw [hf]
    exact ⟨hjL, rfl⟩
  have hmaps : Set.MapsTo g (S.powersetCard k : Set (Finset ℕ))
      (Finset.range (k * L + 1) : Set ℕ) := by
    intro X hX
    rcases Finset.mem_powersetCard.mp (Finset.mem_coe.mp hX) with ⟨hXS, hXc⟩
    apply Finset.mem_coe.mpr
    apply Finset.mem_range.mpr
    have hle : g X ≤ k * L := by
      calc g X = ∑ x ∈ X, f x := rfl
        _ ≤ ∑ _x ∈ X, L := Finset.sum_le_sum (fun x hx => le_of_lt (hfx x (hXS hx)).1)
        _ = X.card * L := by rw [Finset.sum_const, smul_eq_mul]
        _ = k * L := by rw [hXc]
    omega
  have hsum : ∀ X ∈ S.powersetCard k, (∑ x ∈ X, x) = k * a + g X * d := by
    intro X hX
    rcases Finset.mem_powersetCard.mp hX with ⟨hXS, hXc⟩
    calc ∑ x ∈ X, x
        = ∑ x ∈ X, (a + f x * d) := Finset.sum_congr rfl (fun x hx => (hfx x (hXS hx)).2.symm)
      _ = (∑ _x ∈ X, a) + ∑ x ∈ X, f x * d := Finset.sum_add_distrib
      _ = X.card * a + (∑ x ∈ X, f x) * d := by
          rw [Finset.sum_const, smul_eq_mul, Finset.sum_mul]
      _ = k * a + g X * d := by rw [hXc]
  have hinj : Set.InjOn g (S.powersetCard k : Set (Finset ℕ)) := by
    intro X hX Y hY hXY
    have hX' : X ∈ S.powersetCard k := Finset.mem_coe.mp hX
    have hY' : Y ∈ S.powersetCard k := Finset.mem_coe.mp hY
    have hXS : (X : Set ℕ) ⊆ (S : Set ℕ) :=
      Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hX').1
    have hYS : (Y : Set ℕ) ⊆ (S : Set ℕ) :=
      Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hY').1
    apply hS hXS hYS
    change (∑ x ∈ X, x) = ∑ x ∈ Y, x
    rw [hsum X hX', hsum Y hY', hXY]
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_powersetCard, Finset.card_range] at hcard
  exact hcard

lemma c2_arith_prop_dissociated_ap_bound {c : ℝ} {B C : Finset ℕ}
    (hB : c2_IsFinsetPropDissociated c B) (hCB : C ⊆ B)
    {a d L : ℕ} (hd : 0 < d) (hsub : ∀ x ∈ C, ∃ j < L, x = a + j * d) :
    2 ^ Nat.ceil (c * (C.card : ℝ)) ≤
      (Nat.ceil (c * (C.card : ℝ)) + 1) * ((Nat.ceil (c * (C.card : ℝ)) / 2) * L + 1) := by
  let k : ℕ := Nat.ceil (c * (C.card : ℝ))
  rcases hB C hCB with ⟨S, hSC, hScard, hS⟩
  have hkS : k ≤ S.card := Nat.ceil_le.mpr hScard
  rcases Finset.exists_subset_card_eq hkS with ⟨S', hS'S, hS'card⟩
  have hS' : (S' : Set ℕ).IsDissociated :=
    c5_isDissociated_mono (Finset.coe_subset.mpr hS'S) hS
  have hS'sub : ∀ x ∈ S', ∃ j < L, x = a + j * d :=
    fun x hx => hsub x (hSC (hS'S hx))
  have hslice : Nat.choose k (k / 2) ≤ (k / 2) * L + 1 := by
    have h := c2_arith_choose_le_ap_slice hS' hd hS'sub
    rwa [hS'card] at h
  calc 2 ^ k
      = ∑ i ∈ Finset.range (k + 1), Nat.choose k i := (Nat.sum_range_choose k).symm
    _ ≤ ∑ _i ∈ Finset.range (k + 1), Nat.choose k (k / 2) :=
        Finset.sum_le_sum (fun i _ => Nat.choose_le_middle i k)
    _ = (k + 1) * Nat.choose k (k / 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (k + 1) * ((k / 2) * L + 1) := Nat.mul_le_mul_left (k + 1) hslice

lemma c2_arith_subsetSumEnergy_ge_pow (S : Finset ℕ) :
    2 ^ S.card ≤ c2_arith_subsetSumEnergy S := by
  let E := (S.powerset ×ˢ S.powerset).filter fun p => (∑ x ∈ p.1, x) = ∑ x ∈ p.2, x
  let D := S.powerset.image (fun X => (X, X))
  have hDsub : D ⊆ E := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨X, hX, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX, hX⟩, rfl⟩
  have hDcard : D.card = 2 ^ S.card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_powerset]
  rw [← hDcard]
  exact Finset.card_le_card hDsub

lemma c2_toy_two_coloring_of_card_le_six {B : Finset ℕ}
    (h0 : (0 : ℕ) ∉ B) (hcard : B.card ≤ 6) :
    c1_HasFiniteDissociatedColoring 2 B := by
  have hpad : ∀ n : ℕ, B.card ≤ n → ∃ B' : Finset ℕ, B ⊆ B' ∧ (0 : ℕ) ∉ B' ∧ B'.card = n := by
    intro n hn
    induction hn with
    | refl => exact ⟨B, Finset.Subset.rfl, h0, rfl⟩
    | @step k hk ih =>
      rcases ih with ⟨B', hBB', h0B', hcardB'⟩
      let m : ℕ := B'.sup id + 1
      have hm_not : m ∉ B' := by
        intro hm
        have hle : m ≤ B'.sup id := Finset.le_sup (f := id) hm
        omega
      refine ⟨insert m B', hBB'.trans (Finset.subset_insert m B'), ?_, ?_⟩
      · intro h0m
        rcases Finset.mem_insert.mp h0m with h0eq | h0in
        · omega
        · exact h0B' h0in
      · rw [Finset.card_insert_of_notMem hm_not, hcardB']
  rcases hpad 6 hcard with ⟨B', hBB', h0B', hcardB'⟩
  apply c5_hasFiniteDissociatedColoring_mono_set hBB'
  have hlen : (B'.sort (· ≤ ·)).length = 6 := by
    rw [Finset.length_sort, hcardB']
  have hle : (B'.sort (· ≤ ·)).Pairwise (· ≤ ·) := B'.pairwise_sort (· ≤ ·)
  have hnd : (B'.sort (· ≤ ·)).Nodup := B'.sort_nodup (· ≤ ·)
  have hmem_sort : ∀ x, x ∈ B'.sort (· ≤ ·) ↔ x ∈ B' := fun x => Finset.mem_sort (· ≤ ·)
  have hstep : ∀ {x y : ℕ} {t : List ℕ},
      (x :: y :: t).Pairwise (· ≤ ·) → (x :: y :: t).Nodup →
      x < y ∧ (y :: t).Pairwise (· ≤ ·) ∧ (y :: t).Nodup := by
    intro x y t hp hn
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hn
    refine ⟨lt_of_le_of_ne (hp.1 y (by simp)) (fun h => hn.1 (by simp [h])), hp.2, hn.2⟩
  rcases hl : B'.sort (· ≤ ·) with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · rw [hl] at hle hnd
    rcases hstep hle hnd with ⟨h12, hle2, hnd2⟩
    rcases hstep hle2 hnd2 with ⟨h23, hle3, hnd3⟩
    rcases hstep hle3 hnd3 with ⟨h34, hle4, hnd4⟩
    rcases hstep hle4 hnd4 with ⟨h45, hle5, hnd5⟩
    rcases hstep hle5 hnd5 with ⟨h56, _, _⟩
    have ha1_pos : 0 < a1 := by
      have ha1_mem : a1 ∈ B' := (hmem_sort a1).mp (by rw [hl]; simp)
      by_contra h
      have h0eq : a1 = 0 := by omega
      exact h0B' (h0eq ▸ ha1_mem)
    have hcover : ∀ x ∈ B', x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 ∨ x = a5 ∨ x = a6 := by
      intro x hx
      have hx' := (hmem_sort x).mpr hx
      rw [hl] at hx'
      simpa [List.mem_cons] using hx'
    have hmk : ∀ (S₁ S₂ : Finset ℕ),
        (∀ x ∈ B', x ∈ S₁ ∨ x ∈ S₂) →
        (S₁ : Set ℕ).IsDissociated → (S₂ : Set ℕ).IsDissociated →
        c1_HasFiniteDissociatedColoring 2 B' := by
      intro S₁ S₂ hcov hS₁ hS₂
      refine ⟨fun n => if n ∈ S₁ then 0 else 1, fun i => ?_⟩
      fin_cases i
      · apply c5_isDissociated_mono _ hS₁
        intro n hn
        rcases hn with ⟨_, hnf⟩
        by_cases h1 : n ∈ S₁
        · exact Finset.mem_coe.mpr h1
        · simp [h1] at hnf
      · apply c5_isDissociated_mono _ hS₂
        intro n hn
        rcases hn with ⟨hnB, hnf⟩
        have hnB' : n ∈ B' := Finset.mem_coe.mp hnB
        by_cases h1 : n ∈ S₁
        · simp [h1] at hnf
        · rcases hcov n hnB' with h1' | h2'
          · exact absurd h1' h1
          · exact Finset.mem_coe.mpr h2'
    have hcases : (a1 + a2 ≠ a3 ∧ a4 + a5 ≠ a6) ∨
        (a1 + a2 ≠ a4 ∧ a3 + a5 ≠ a6) ∨
        (a1 + a2 ≠ a5 ∧ a3 + a4 ≠ a6) := by omega
    rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · apply hmk {a1, a2, a3} {a4, a5, a6}
      · intro x hx
        rcases hcover x hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simpa [Finset.coe_insert, Finset.coe_singleton] using
          (c2_toy_isDissociated_triple ha1_pos h12 h23).mpr hc1
      · simpa [Finset.coe_insert, Finset.coe_singleton] using
          (c2_toy_isDissociated_triple (by omega) h45 h56).mpr hc2
    · apply hmk {a1, a2, a4} {a3, a5, a6}
      · intro x hx
        rcases hcover x hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simpa [Finset.coe_insert, Finset.coe_singleton] using
          (c2_toy_isDissociated_triple ha1_pos h12 (by omega)).mpr hc1
      · simpa [Finset.coe_insert, Finset.coe_singleton] using
          (c2_toy_isDissociated_triple (by omega) (by omega) h56).mpr hc2
    · apply hmk {a1, a2, a5} {a3, a4, a6}
      · intro x hx
        rcases hcover x hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simpa [Finset.coe_insert, Finset.coe_singleton] using
          (c2_toy_isDissociated_triple ha1_pos h12 (by omega)).mpr hc1
      · simpa [Finset.coe_insert, Finset.coe_singleton] using
          (c2_toy_isDissociated_triple (by omega) h34 (by omega)).mpr hc2
  · simp [hl] at hlen

lemma c2_arith_subsetSumEnergy_insert {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) :
    c2_arith_subsetSumEnergy (insert a S) =
      2 * c2_arith_subsetSumEnergy S +
      2 * ((S.powerset ×ˢ S.powerset).filter fun p => (∑ x ∈ p.1, x) + a = ∑ x ∈ p.2, x).card := by
  let E_ins := ((insert a S).powerset ×ˢ (insert a S).powerset).filter
    fun p => (∑ x ∈ p.1, x) = ∑ x ∈ p.2, x
  let E_S := (S.powerset ×ˢ S.powerset).filter fun p => (∑ x ∈ p.1, x) = ∑ x ∈ p.2, x
  let C_S := (S.powerset ×ˢ S.powerset).filter fun p => (∑ x ∈ p.1, x) + a = ∑ x ∈ p.2, x
  let E1 := E_ins.filter fun p => a ∈ p.1
  let E0 := E_ins.filter fun p => a ∉ p.1
  let E11 := E1.filter fun p => a ∈ p.2
  let E10 := E1.filter fun p => a ∉ p.2
  let E01 := E0.filter fun p => a ∈ p.2
  let E00 := E0.filter fun p => a ∉ p.2
  have hpart : ∀ (A : Finset (Finset ℕ × Finset ℕ)) (P : Finset ℕ × Finset ℕ → Prop)
      [DecidablePred P],
      (A.filter P).card + (A.filter (fun x => ¬ P x)).card = A.card := by
    intro A P _
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hx : P x <;> simp [hx]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hsplit : E_ins.card = E11.card + E10.card + (E01.card + E00.card) := by
    have h1 : E1.card + E0.card = E_ins.card := hpart E_ins (fun p => a ∈ p.1)
    have h2 : E11.card + E10.card = E1.card := hpart E1 (fun p => a ∈ p.2)
    have h3 : E01.card + E00.card = E0.card := hpart E0 (fun p => a ∈ p.2)
    omega
  have hsub_of_not_mem : ∀ X : Finset ℕ, X ⊆ insert a S → a ∉ X → X ⊆ S := by
    intro X hX haX x hx
    rcases Finset.mem_insert.mp (hX hx) with rfl | hxS
    · exact absurd hx haX
    · exact hxS
  have herase_sub : ∀ X : Finset ℕ, X ⊆ insert a S → X.erase a ⊆ S := by
    intro X hX x hx
    rcases Finset.mem_erase.mp hx with ⟨hxa, hxX⟩
    rcases Finset.mem_insert.mp (hX hxX) with rfl | hxS
    · exact absurd rfl hxa
    · exact hxS
  have hnot_mem_sub : ∀ X : Finset ℕ, X ⊆ S → a ∉ X := fun X hX haX => ha (hX haX)
  have hE00 : E00.card = E_S.card := by
    congr 1
    ext p
    simp only [E00, E0, E_ins, E_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, hsum⟩, ha1⟩, ha2⟩
      exact ⟨⟨hsub_of_not_mem p.1 h1 ha1, hsub_of_not_mem p.2 h2 ha2⟩, hsum⟩
    · rintro ⟨⟨h1, h2⟩, hsum⟩
      exact ⟨⟨⟨⟨h1.trans (Finset.subset_insert a S), h2.trans (Finset.subset_insert a S)⟩, hsum⟩,
        hnot_mem_sub p.1 h1⟩, hnot_mem_sub p.2 h2⟩
  have hE11 : E_S.card = E11.card := by
    refine Finset.card_bij (fun p _ => (insert a p.1, insert a p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [E_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      rcases hp with ⟨⟨h1, h2⟩, hsum⟩
      have ha1 := hnot_mem_sub p.1 h1
      have ha2 := hnot_mem_sub p.2 h2
      simp only [E11, E1, E_ins, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      refine ⟨⟨⟨⟨Finset.insert_subset_insert a h1, Finset.insert_subset_insert a h2⟩, ?_⟩,
        Finset.mem_insert_self a p.1⟩, Finset.mem_insert_self a p.2⟩
      rw [Finset.sum_insert ha1, Finset.sum_insert ha2, hsum]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [E_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
      have h1 : insert a p₁.1 = insert a p₂.1 := (Prod.mk.inj heq).1
      have h2 : insert a p₁.2 = insert a p₂.2 := (Prod.mk.inj heq).2
      have ha11 := hnot_mem_sub p₁.1 hp₁.1.1
      have ha21 := hnot_mem_sub p₂.1 hp₂.1.1
      have ha12 := hnot_mem_sub p₁.2 hp₁.1.2
      have ha22 := hnot_mem_sub p₂.2 hp₂.1.2
      apply Prod.ext
      · rw [← Finset.erase_insert ha11, h1, Finset.erase_insert ha21]
      · rw [← Finset.erase_insert ha12, h2, Finset.erase_insert ha22]
    · intro q hq
      simp only [E11, E1, E_ins, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hq
      rcases hq with ⟨⟨⟨⟨h1, h2⟩, hsum⟩, ha1⟩, ha2⟩
      refine ⟨(q.1.erase a, q.2.erase a), ?_, ?_⟩
      · simp only [E_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        refine ⟨⟨herase_sub q.1 h1, herase_sub q.2 h2⟩, ?_⟩
        have hs1 := Finset.add_sum_erase q.1 (fun x => x) ha1
        have hs2 := Finset.add_sum_erase q.2 (fun x => x) ha2
        omega
      · exact Prod.ext (Finset.insert_erase ha1) (Finset.insert_erase ha2)
  have hE10 : C_S.card = E10.card := by
    refine Finset.card_bij (fun p _ => (insert a p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [C_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      rcases hp with ⟨⟨h1, h2⟩, hsum⟩
      have ha1 := hnot_mem_sub p.1 h1
      have ha2 := hnot_mem_sub p.2 h2
      simp only [E10, E1, E_ins, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      refine ⟨⟨⟨⟨Finset.insert_subset_insert a h1, h2.trans (Finset.subset_insert a S)⟩, ?_⟩,
        Finset.mem_insert_self a p.1⟩, ha2⟩
      rw [Finset.sum_insert ha1]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [C_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
      have h1 : insert a p₁.1 = insert a p₂.1 := (Prod.mk.inj heq).1
      have h2 : p₁.2 = p₂.2 := (Prod.mk.inj heq).2
      have ha11 := hnot_mem_sub p₁.1 hp₁.1.1
      have ha21 := hnot_mem_sub p₂.1 hp₂.1.1
      exact Prod.ext (by rw [← Finset.erase_insert ha11, h1, Finset.erase_insert ha21]) h2
    · intro q hq
      simp only [E10, E1, E_ins, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hq
      rcases hq with ⟨⟨⟨⟨h1, h2⟩, hsum⟩, ha1⟩, ha2⟩
      refine ⟨(q.1.erase a, q.2), ?_, ?_⟩
      · simp only [C_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        refine ⟨⟨herase_sub q.1 h1, hsub_of_not_mem q.2 h2 ha2⟩, ?_⟩
        have hs1 := Finset.add_sum_erase q.1 (fun x => x) ha1
        omega
      · exact Prod.ext (Finset.insert_erase ha1) rfl
  have hE01 : C_S.card = E01.card := by
    refine Finset.card_bij (fun p _ => (p.2, insert a p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [C_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      rcases hp with ⟨⟨h1, h2⟩, hsum⟩
      have ha1 := hnot_mem_sub p.1 h1
      have ha2 := hnot_mem_sub p.2 h2
      simp only [E01, E0, E_ins, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      refine ⟨⟨⟨⟨h2.trans (Finset.subset_insert a S), Finset.insert_subset_insert a h1⟩, ?_⟩,
        ha2⟩, Finset.mem_insert_self a p.1⟩
      rw [Finset.sum_insert ha1]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [C_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
      have h1 : p₁.2 = p₂.2 := (Prod.mk.inj heq).1
      have h2 : insert a p₁.1 = insert a p₂.1 := (Prod.mk.inj heq).2
      have ha11 := hnot_mem_sub p₁.1 hp₁.1.1
      have ha21 := hnot_mem_sub p₂.1 hp₂.1.1
      exact Prod.ext (by rw [← Finset.erase_insert ha11, h2, Finset.erase_insert ha21]) h1
    · intro q hq
      simp only [E01, E0, E_ins, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hq
      rcases hq with ⟨⟨⟨⟨h1, h2⟩, hsum⟩, ha1⟩, ha2⟩
      refine ⟨(q.2.erase a, q.1), ?_, ?_⟩
      · simp only [C_S, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        refine ⟨⟨herase_sub q.2 h2, hsub_of_not_mem q.1 h1 ha1⟩, ?_⟩
        have hs2 := Finset.add_sum_erase q.2 (fun x => x) ha2
        omega
      · exact Prod.ext rfl (Finset.insert_erase ha2)
  change E_ins.card = 2 * E_S.card + 2 * C_S.card
  omega

lemma c2_arith_isDissociated_insert_iff {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) :
    ((insert a S : Finset ℕ) : Set ℕ).IsDissociated ↔
      (S : Set ℕ).IsDissociated ∧
      ((S.powerset ×ˢ S.powerset).filter fun p => (∑ x ∈ p.1, x) + a = ∑ x ∈ p.2, x).card = 0 := by
  rw [← c2_arith_subsetSumEnergy_eq_pow_iff, ← c2_arith_subsetSumEnergy_eq_pow_iff,
      Finset.card_insert_of_notMem ha, c2_arith_subsetSumEnergy_insert ha, pow_succ']
  have hge := c2_arith_subsetSumEnergy_ge_pow S
  omega

lemma c3_zero_not_mem_of_isDissociated {S : Set ℕ} (hS : S.IsDissociated) : (0 : ℕ) ∉ S := by
  intro h0
  have h1 : (∅ : Finset ℕ) ∈ {X : Finset ℕ | (X : Set ℕ) ⊆ S} := by
    intro x hx
    exact False.elim (Finset.notMem_empty x hx)
  have h2 : ({0} : Finset ℕ) ∈ {X : Finset ℕ | (X : Set ℕ) ⊆ S} := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx
    exact hx ▸ h0
  have hsum : (∑ n ∈ (∅ : Finset ℕ), n) = ∑ n ∈ ({0} : Finset ℕ), n := by
    simp only [Finset.sum_empty, Finset.sum_singleton]
  have heq : (∅ : Finset ℕ) = {0} := hS h1 h2 hsum
  have hmem : (0 : ℕ) ∈ (∅ : Finset ℕ) := heq ▸ Finset.mem_singleton_self 0
  exact Finset.notMem_empty 0 hmem

lemma c3_zero_not_mem_of_prop_dissociated {A : Set ℕ} (hA : A.IsProportionatelyDissociated) :
    (0 : ℕ) ∉ A := by
  intro h0
  rcases hA with ⟨c, hc, hB⟩
  have hsub : (({0} : Finset ℕ) : Set ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_singleton] at hx
    exact hx ▸ h0
  rcases hB {0} hsub with ⟨S, hSsub, hScard, hSdiss⟩
  have h0S : (0 : ℕ) ∉ S := fun h => c3_zero_not_mem_of_isDissociated hSdiss h
  have hSempty : S = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hx0 : x = 0 := Finset.mem_singleton.mp (hSsub hx)
    exact h0S (hx0 ▸ hx)
  rw [hSempty, Finset.card_empty, Finset.card_singleton] at hScard
  simp only [Nat.cast_zero, Nat.cast_one, mul_one] at hScard
  linarith

lemma c3_toy_matroid_defect_five :
    let S : Finset ℕ := {1, 3, 5, 12}
    (S : Set ℕ).IsDissociated ∧
    ¬ ((insert 4 S : Finset ℕ) : Set ℕ).IsDissociated ∧
    ∀ s ∈ S, ¬ ((insert 4 (S.erase s) : Finset ℕ) : Set ℕ).IsDissociated := by
  dsimp only
  have hnot : ∀ (T X Y : Finset ℕ), X ⊆ T → Y ⊆ T → X ≠ Y →
      (∑ n ∈ X, n) = (∑ n ∈ Y, n) → ¬ (T : Set ℕ).IsDissociated := by
    intro T X Y hX hY hne hsum hT
    exact hne (hT (Finset.coe_subset.mpr hX) (Finset.coe_subset.mpr hY) hsum)
  refine ⟨?_, ?_, ?_⟩
  · exact (c2_arith_subsetSumEnergy_eq_pow_iff {1, 3, 5, 12}).mp (by decide)
  · exact hnot (insert 4 {1, 3, 5, 12}) {1, 3} {4} (by decide) (by decide) (by decide) (by decide)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hnot (insert 4 (({1, 3, 5, 12} : Finset ℕ).erase 1)) {3, 4, 5} {12}
        (by decide) (by decide) (by decide) (by decide)
    · exact hnot (insert 4 (({1, 3, 5, 12} : Finset ℕ).erase 3)) {1, 4} {5}
        (by decide) (by decide) (by decide) (by decide)
    · exact hnot (insert 4 (({1, 3, 5, 12} : Finset ℕ).erase 5)) {1, 3} {4}
        (by decide) (by decide) (by decide) (by decide)
    · exact hnot (insert 4 (({1, 3, 5, 12} : Finset ℕ).erase 12)) {1, 3} {4}
        (by decide) (by decide) (by decide) (by decide)

def c3_IsTwoDissociated (S : Finset ℕ) : Prop :=
  ∀ a b : ℕ → ℕ, (∀ x ∈ S, a x ≤ 2) → (∀ x ∈ S, b x ≤ 2) →
    (∑ x ∈ S, a x * x) = (∑ x ∈ S, b x * x) → ∀ x ∈ S, a x = b x

lemma c3_isDissociated_of_isTwoDissociated {S : Finset ℕ} (h2 : c3_IsTwoDissociated S) :
    (S : Set ℕ).IsDissociated := by
  classical
  have hsum_ind : ∀ T : Finset ℕ, T ⊆ S →
      (∑ x ∈ S, (if x ∈ T then 1 else 0) * x) = ∑ x ∈ T, x := by
    intro T hT
    rw [← Finset.sum_subset hT (fun x _ hx => by simp only [hx, ↓reduceIte, zero_mul])]
    refine Finset.sum_congr rfl (fun x hx => by simp only [hx, ↓reduceIte, one_mul])
  intro X hX Y hY hsum
  have hXS : X ⊆ S := Finset.coe_subset.mp hX
  have hYS : Y ⊆ S := Finset.coe_subset.mp hY
  let a : ℕ → ℕ := fun x => if x ∈ X then 1 else 0
  let b : ℕ → ℕ := fun x => if x ∈ Y then 1 else 0
  have hab : ∀ x ∈ S, a x = b x := by
    refine h2 a b ?_ ?_ ?_
    · intro x _; dsimp only [a]; split_ifs <;> omega
    · intro x _; dsimp only [b]; split_ifs <;> omega
    · rw [hsum_ind X hXS, hsum_ind Y hYS]
      exact hsum
  ext x
  constructor
  · intro hx
    have h := hab x (hXS hx)
    dsimp only [a, b] at h
    simp only [hx, ↓reduceIte] at h
    by_contra hny
    simp only [hny, ↓reduceIte] at h
    omega
  · intro hx
    have h := hab x (hYS hx)
    dsimp only [a, b] at h
    simp only [hx, ↓reduceIte] at h
    by_contra hnx
    simp only [hnx, ↓reduceIte] at h
    omega

lemma c3_isTwoDissociated_mono {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) (h2 : c3_IsTwoDissociated S₂) :
    c3_IsTwoDissociated S₁ := by
  classical
  intro a b ha hb hsum
  let a' : ℕ → ℕ := fun x => if x ∈ S₁ then a x else 0
  let b' : ℕ → ℕ := fun x => if x ∈ S₁ then b x else 0
  have ha' : ∀ x ∈ S₂, a' x ≤ 2 := by
    intro x _
    dsimp only [a']
    by_cases hx : x ∈ S₁
    · simp only [hx, ↓reduceIte]; exact ha x hx
    · simp only [hx, ↓reduceIte]; omega
  have hb' : ∀ x ∈ S₂, b' x ≤ 2 := by
    intro x _
    dsimp only [b']
    by_cases hx : x ∈ S₁
    · simp only [hx, ↓reduceIte]; exact hb x hx
    · simp only [hx, ↓reduceIte]; omega
  have hsum' : (∑ x ∈ S₂, a' x * x) = ∑ x ∈ S₂, b' x * x := by
    have hA : (∑ x ∈ S₂, a' x * x) = ∑ x ∈ S₁, a x * x := by
      rw [← Finset.sum_subset hsub (fun x _ hx => by simp only [a', hx, ↓reduceIte, zero_mul])]
      exact Finset.sum_congr rfl (fun x hx => by simp only [a', hx, ↓reduceIte])
    have hB : (∑ x ∈ S₂, b' x * x) = ∑ x ∈ S₁, b x * x := by
      rw [← Finset.sum_subset hsub (fun x _ hx => by simp only [b', hx, ↓reduceIte, zero_mul])]
      exact Finset.sum_congr rfl (fun x hx => by simp only [b', hx, ↓reduceIte])
    rw [hA, hB]
    exact hsum
  have hab' := h2 a' b' ha' hb' hsum'
  intro x hx
  have h := hab' x (hsub hx)
  simpa only [a', b', hx, ↓reduceIte] using h

lemma c3_card_bound_of_isTwoDissociated {S : Finset ℕ} (h2 : c3_IsTwoDissociated S) :
    3 ^ S.card ≤ 2 * (∑ x ∈ S, x) + 1 := by
  classical
  let φ : (S → Fin 3) → ℕ := fun a => ∑ x ∈ S, (if h : x ∈ S then (a ⟨x, h⟩).1 else 0) * x
  have hinj : Function.Injective φ := by
    intro a b hab
    funext ⟨x, hx⟩
    let a' : ℕ → ℕ := fun z => if h : z ∈ S then (a ⟨z, h⟩).1 else 0
    let b' : ℕ → ℕ := fun z => if h : z ∈ S then (b ⟨z, h⟩).1 else 0
    have hval : a' x = b' x := by
      refine h2 a' b' ?_ ?_ hab x hx
      · intro z hz
        dsimp only [a']
        simp only [hz, dite_true]
        have := (a ⟨z, hz⟩).2
        omega
      · intro z hz
        dsimp only [b']
        simp only [hz, dite_true]
        have := (b ⟨z, hz⟩).2
        omega
    dsimp only [a', b'] at hval
    simp only [hx, dite_true] at hval
    exact Fin.ext hval
  have hmaps : Set.MapsTo φ (Finset.univ : Finset (S → Fin 3))
      (Finset.range (2 * (∑ x ∈ S, x) + 1)) := by
    intro a _
    simp only [Finset.mem_coe, Finset.mem_range]
    have hle : φ a ≤ 2 * ∑ x ∈ S, x := by
      dsimp only [φ]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun x hx => ?_)
      simp only [hx, dite_true]
      have := (a ⟨x, hx⟩).2
      exact Nat.mul_le_mul_right x (by omega)
    omega
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj.injOn
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_range] at hcard
  exact hcard

lemma c3_card_bound_of_isTwoDissociated_le {S : Finset ℕ} {N : ℕ}
    (h2 : c3_IsTwoDissociated S) (hN : ∀ x ∈ S, x ≤ N) :
    3 ^ S.card ≤ 2 * (S.card * N) + 1 := by
  have h1 : 3 ^ S.card ≤ 2 * (∑ x ∈ S, x) + 1 := c3_card_bound_of_isTwoDissociated h2
  have h2' : ∑ x ∈ S, x ≤ S.card * N := by
    calc
      ∑ x ∈ S, x ≤ ∑ _x ∈ S, N := Finset.sum_le_sum (fun x hx => hN x hx)
      _ = S.card * N := by rw [Finset.sum_const, smul_eq_mul]
  omega

lemma c3_isTwoDissociated_iff_int (S : Finset ℕ) :
    c3_IsTwoDissociated S ↔
    ∀ c : ℕ → ℤ, (∀ x ∈ S, -2 ≤ c x ∧ c x ≤ 2) →
      (∑ x ∈ S, c x * (x : ℤ)) = 0 → ∀ x ∈ S, c x = 0 := by
  constructor
  · intro h2 c hc hsum
    let a : ℕ → ℕ := fun x => (c x).toNat
    let b : ℕ → ℕ := fun x => (-c x).toNat
    have hsplit : ∀ x ∈ S, (a x : ℤ) - (b x : ℤ) = c x := by
      intro x hx
      dsimp only [a, b]
      have hcx := hc x hx
      omega
    have ha : ∀ x ∈ S, a x ≤ 2 := by
      intro x hx; dsimp only [a]; have := hc x hx; omega
    have hb : ∀ x ∈ S, b x ≤ 2 := by
      intro x hx; dsimp only [b]; have := hc x hx; omega
    have hsumZ : ((∑ x ∈ S, a x * x : ℕ) : ℤ) = ((∑ x ∈ S, b x * x : ℕ) : ℤ) := by
      have hdiff : ((∑ x ∈ S, a x * x : ℕ) : ℤ) - ((∑ x ∈ S, b x * x : ℕ) : ℤ) = 0 := by
        push_cast
        rw [← Finset.sum_sub_distrib]
        calc
          ∑ x ∈ S, ((a x : ℤ) * (x : ℤ) - (b x : ℤ) * (x : ℤ))
              = ∑ x ∈ S, c x * (x : ℤ) := by
                refine Finset.sum_congr rfl (fun x hx => ?_)
                rw [← sub_mul, hsplit x hx]
          _ = 0 := hsum
      omega
    have hsumN : (∑ x ∈ S, a x * x) = ∑ x ∈ S, b x * x := Nat.cast_injective hsumZ
    have hab := h2 a b ha hb hsumN
    intro x hx
    have h1 := hsplit x hx
    have h2' := hab x hx
    omega
  · intro hint a b ha hb hsum x hx
    let c : ℕ → ℤ := fun z => (a z : ℤ) - (b z : ℤ)
    have hc : ∀ z ∈ S, -2 ≤ c z ∧ c z ≤ 2 := by
      intro z hz
      dsimp only [c]
      have h1 := ha z hz
      have h2 := hb z hz
      omega
    have hsumZ : (∑ z ∈ S, c z * (z : ℤ)) = 0 := by
      calc
        ∑ z ∈ S, c z * (z : ℤ)
            = ∑ z ∈ S, ((a z : ℤ) * (z : ℤ) - (b z : ℤ) * (z : ℤ)) := by
              refine Finset.sum_congr rfl (fun z _ => ?_)
              dsimp only [c]; rw [sub_mul]
        _ = (∑ z ∈ S, (a z : ℤ) * (z : ℤ)) - (∑ z ∈ S, (b z : ℤ) * (z : ℤ)) :=
              Finset.sum_sub_distrib _ _
        _ = ((∑ z ∈ S, a z * z : ℕ) : ℤ) - ((∑ z ∈ S, b z * z : ℕ) : ℤ) := by push_cast; rfl
        _ = 0 := by rw [hsum, sub_self]
    have h0 := hint c hc hsumZ x hx
    dsimp only [c] at h0
    omega

lemma c3_isDissociated_pair {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    ({x, y} : Set ℕ).IsDissociated := by
  have hsub : ∀ X : Finset ℕ, (X : Set ℕ) ⊆ {x, y} →
      X = ∅ ∨ X = {x} ∨ X = {y} ∨ X = {x, y} := by
    intro X hX
    by_cases hxm : x ∈ X <;> by_cases hym : y ∈ X
    · right; right; right
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz => hX hz, fun hz => by rcases hz with rfl | rfl <;> assumption⟩
    · right; left
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        rcases hX hz with rfl | rfl
        · rfl
        · exact False.elim (hym hz)
      · rintro rfl; exact hxm
    · right; right; left
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        rcases hX hz with rfl | rfl
        · exact False.elim (hxm hz)
        · rfl
      · rintro rfl; exact hym
    · left
      ext z
      simp only [Finset.notMem_empty, iff_false]
      intro hz
      rcases hX hz with rfl | rfl
      · exact hxm hz
      · exact hym hz
  intro X hX Y hY hsum
  dsimp only at hsum
  rcases hsub X hX with rfl | rfl | rfl | rfl <;>
  rcases hsub Y hY with rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair hxy] at hsum
  all_goals omega

lemma c3_coloring_union {k₁ k₂ : ℕ} {B₁ B₂ : Finset ℕ}
    (h₁ : c5_HasFiniteDissociatedColoring k₁ B₁)
    (h₂ : c5_HasFiniteDissociatedColoring k₂ B₂) :
    c5_HasFiniteDissociatedColoring (k₁ + k₂) (B₁ ∪ B₂) := by
  classical
  rcases h₁ with ⟨f₁, hf₁⟩
  rcases h₂ with ⟨f₂, hf₂⟩
  let f : ℕ → Fin (k₁ + k₂) := fun n =>
    if n ∈ B₁ then ⟨(f₁ n).1, by have := (f₁ n).2; omega⟩
    else ⟨k₁ + (f₂ n).1, by have := (f₂ n).2; omega⟩
  refine ⟨f, ?_⟩
  intro i
  by_cases hi : i.1 < k₁
  · refine c5_isDissociated_mono ?_ (hf₁ ⟨i.1, hi⟩)
    intro n hn
    rcases hn with ⟨hnU, hfn⟩
    have hval : (f n).1 = i.1 := congrArg Fin.val hfn
    have hn1 : n ∈ B₁ := by
      by_contra hn1
      have hfn' : f n = ⟨k₁ + (f₂ n).1, by have := (f₂ n).2; omega⟩ := by
        dsimp only [f]; simp only [hn1, ↓reduceIte]
      rw [hfn'] at hval
      change k₁ + (f₂ n).1 = i.1 at hval
      omega
    have hfn' : f n = ⟨(f₁ n).1, by have := (f₁ n).2; omega⟩ := by
      dsimp only [f]; simp only [hn1, ↓reduceIte]
    rw [hfn'] at hval
    change (f₁ n).1 = i.1 at hval
    exact ⟨hn1, Fin.ext hval⟩
  · have hi2 : i.1 - k₁ < k₂ := by have := i.2; omega
    refine c5_isDissociated_mono ?_ (hf₂ ⟨i.1 - k₁, hi2⟩)
    intro n hn
    rcases hn with ⟨hnU, hfn⟩
    have hval : (f n).1 = i.1 := congrArg Fin.val hfn
    have hn1 : n ∉ B₁ := by
      intro hn1
      have hfn' : f n = ⟨(f₁ n).1, by have := (f₁ n).2; omega⟩ := by
        dsimp only [f]; simp only [hn1, ↓reduceIte]
      rw [hfn'] at hval
      change (f₁ n).1 = i.1 at hval
      have := (f₁ n).2
      omega
    have hfn' : f n = ⟨k₁ + (f₂ n).1, by have := (f₂ n).2; omega⟩ := by
      dsimp only [f]; simp only [hn1, ↓reduceIte]
    rw [hfn'] at hval
    change k₁ + (f₂ n).1 = i.1 at hval
    have hn2 : n ∈ B₂ := by
      simp only [Finset.mem_coe, Finset.mem_union] at hnU
      exact hnU.resolve_left hn1
    exact ⟨hn2, Fin.ext (by change (f₂ n).1 = i.1 - k₁; omega)⟩

lemma c3_finite_dissociated_cover_of_coloring {A : Set ℕ} {k : ℕ}
    (hcol : ∃ f : ℕ → Fin k, ∀ i : Fin k, ({n ∈ A | f n = i}).IsDissociated) :
    ∃ (T : Set (Set ℕ)), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T := by
  rcases hcol with ⟨f, hf⟩
  refine ⟨Set.range (fun i : Fin k => {n ∈ A | f n = i}), ?_, Set.finite_range _, ?_⟩
  · rintro S ⟨i, rfl⟩
    exact hf i
  · ext n
    constructor
    · intro hn
      exact ⟨{m ∈ A | f m = f n}, ⟨f n, rfl⟩, hn, rfl⟩
    · rintro ⟨S, ⟨i, rfl⟩, hn⟩
      exact hn.1

lemma c3_isTwoDissociated_of_three_lacunary {S : Finset ℕ}
    (hpos : ∀ x ∈ S, 0 < x)
    (hlac : ∀ x ∈ S, ∀ y ∈ S, x < y → 3 * x ≤ y) :
    c3_IsTwoDissociated S := by
  have hsum_lt : ∀ n : ℕ, ∀ T : Finset ℕ, T.card = n → T ⊆ S →
      (hT : T.Nonempty) → 2 * (∑ z ∈ T, z) < 3 * T.max' hT := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hTS hT
      let m := T.max' hT
      have hmT : m ∈ T := Finset.max'_mem T hT
      have hmS : m ∈ S := hTS hmT
      have hm_pos : 0 < m := hpos m hmS
      let T' := T.erase m
      have hsplit : ∑ z ∈ T, z = (∑ z ∈ T', z) + m := by
        dsimp only [T']
        rw [add_comm, Finset.add_sum_erase T (fun z => z) hmT]
      by_cases hT' : T'.Nonempty
      · let m' := T'.max' hT'
        have hm'T' : m' ∈ T' := Finset.max'_mem T' hT'
        have hm'T : m' ∈ T := Finset.mem_of_mem_erase hm'T'
        have hm'lt : m' < m := lt_of_le_of_ne (Finset.le_max' T m' hm'T) (Finset.ne_of_mem_erase hm'T')
        have h3m' : 3 * m' ≤ m := hlac m' (hTS hm'T) m hmS hm'lt
        have hcard' : T'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hmT
        have hT'S : T' ⊆ S := Finset.Subset.trans (Finset.erase_subset m T) hTS
        have hlt' : 2 * (∑ z ∈ T', z) < 3 * m' := ih T'.card hcard' T' rfl hT'S hT'
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hT'
        rw [hT', Finset.sum_empty] at hsplit
        omega
  intro a b ha hb hsum
  classical
  by_contra hne
  have hdiff_ne : (S.filter fun x => a x ≠ b x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    apply hne
    intro x hx
    by_contra hneq
    have hmem : x ∈ S.filter (fun x => a x ≠ b x) := Finset.mem_filter.mpr ⟨hx, hneq⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty x hmem
  let m := (S.filter fun x => a x ≠ b x).max' hdiff_ne
  have hmF : m ∈ S.filter (fun x => a x ≠ b x) := Finset.max'_mem _ hdiff_ne
  have hmS : m ∈ S := (Finset.mem_filter.mp hmF).1
  have hm_neq : a m ≠ b m := (Finset.mem_filter.mp hmF).2
  have hm_pos : 0 < m := hpos m hmS
  let Slt := S.filter fun x => x < m
  let Sgt := S.filter fun x => m < x
  have hpart : ∀ f : ℕ → ℕ, (∑ x ∈ S, f x * x) =
      (∑ x ∈ Slt, f x * x) + f m * m + (∑ x ∈ Sgt, f x * x) := by
    intro f
    have h1 : S = (Slt ∪ Sgt) ∪ {m} := by
      ext x
      simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hx
        rcases lt_trichotomy x m with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hx, hlt⟩)
        · exact Or.inr heq
        · exact Or.inl (Or.inr ⟨hx, hgt⟩)
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | rfl)
        · exact hx
        · exact hx
        · exact hmS
    have hd1 : Disjoint (Slt ∪ Sgt) {m} := by
      rw [Finset.disjoint_singleton_right]
      simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
      omega
    have hd2 : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1' := (Finset.mem_filter.mp hx1).2
      have h2' := (Finset.mem_filter.mp hx2).2
      omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    omega
  have hgt_eq : ∑ x ∈ Sgt, a x * x = ∑ x ∈ Sgt, b x * x := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hxm : m < x := (Finset.mem_filter.mp hx).2
    have hax : a x = b x := by
      by_contra hneq
      have hmem : x ∈ S.filter (fun x => a x ≠ b x) := Finset.mem_filter.mpr ⟨hxS, hneq⟩
      have hle : x ≤ m := Finset.le_max' _ x hmem
      omega
    rw [hax]
  have hsum_a := hpart a
  have hsum_b := hpart b
  have hlt_bound : ∀ f : ℕ → ℕ, (∀ x ∈ S, f x ≤ 2) →
      (∑ x ∈ Slt, f x * x) ≤ 2 * (∑ x ∈ Slt, x) := by
    intro f hf
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    exact Nat.mul_le_mul_right x (hf x hxS)
  have hSlt_lt_m : 2 * (∑ x ∈ Slt, x) < m := by
    by_cases hne' : Slt.Nonempty
    · let m' := Slt.max' hne'
      have hm'Slt : m' ∈ Slt := Finset.max'_mem Slt hne'
      have hm'S : m' ∈ S := (Finset.mem_filter.mp hm'Slt).1
      have hm'lt : m' < m := (Finset.mem_filter.mp hm'Slt).2
      have h3m' : 3 * m' ≤ m := hlac m' hm'S m hmS hm'lt
      have hSltS : Slt ⊆ S := Finset.filter_subset _ S
      have hlt' : 2 * (∑ z ∈ Slt, z) < 3 * m' := hsum_lt Slt.card Slt rfl hSltS hne'
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne'
      rw [hne', Finset.sum_empty]
      omega
  have ha_le : ∑ x ∈ Slt, a x * x < m := lt_of_le_of_lt (hlt_bound a ha) hSlt_lt_m
  have hb_le : ∑ x ∈ Slt, b x * x < m := lt_of_le_of_lt (hlt_bound b hb) hSlt_lt_m
  have hkey : (∑ x ∈ Slt, a x * x) + a m * m = (∑ x ∈ Slt, b x * x) + b m * m := by omega
  rcases lt_or_gt_of_ne hm_neq with hlt | hgt
  · have hstep : (a m + 1) * m ≤ b m * m := Nat.mul_le_mul_right m hlt
    have hmul : (a m + 1) * m = a m * m + m := by rw [add_mul, one_mul]
    omega
  · have hstep : (b m + 1) * m ≤ a m * m := Nat.mul_le_mul_right m hgt
    have hmul : (b m + 1) * m = b m * m + m := by rw [add_mul, one_mul]
    omega

def c3_HasFiniteTwoDissociatedColoring (k : ℕ) (B : Finset ℕ) : Prop :=
  ∃ f : ℕ → Fin k, ∀ i : Fin k, c3_IsTwoDissociated (B.filter fun n => f n = i)

lemma c3_two_dissociated_coloring_implies_dissociated_coloring {k : ℕ} {B : Finset ℕ}
    (h : c3_HasFiniteTwoDissociatedColoring k B) :
    c5_HasFiniteDissociatedColoring k B := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, fun i => ?_⟩
  have hEq : {n : ℕ | n ∈ (B : Set ℕ) ∧ f n = i} =
      ((B.filter fun n => f n = i : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Finset.mem_coe, Finset.mem_filter]
    rfl
  rw [hEq]
  exact c3_isDissociated_of_isTwoDissociated (hf i)

lemma c3_two_dissociated_coloring_of_bounded_dyadic_density {B : Finset ℕ} {M : ℕ}
    (h0 : (0 : ℕ) ∉ B) (hM : 0 < M)
    (hdense : ∀ j : ℕ, (B.filter fun x => Nat.log 2 x = j).card ≤ M) :
    c3_HasFiniteTwoDissociatedColoring (3 * M) B := by
  let r : ℕ → ℕ := fun x => (B.filter fun z => Nat.log 2 z = Nat.log 2 x ∧ z < x).card
  have hr_lt : ∀ x ∈ B, r x < M := by
    intro x hx
    have hss : (B.filter fun z => Nat.log 2 z = Nat.log 2 x ∧ z < x) ⊂
        (B.filter fun z => Nat.log 2 z = Nat.log 2 x) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, ?_⟩
        intro hmem
        exact lt_irrefl x (Finset.mem_filter.mp hmem).2.2
      · intro z hz
        have hzf := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzf.1, hzf.2.1⟩
    exact lt_of_lt_of_le (Finset.card_lt_card hss) (hdense (Nat.log 2 x))
  have hdiv : ∀ q₁ r₁ q₂ r₂ : ℕ, r₁ < M → r₂ < M →
      q₁ * M + r₁ = q₂ * M + r₂ → q₁ = q₂ ∧ r₁ = r₂ := by
    intro q₁ r₁ q₂ r₂ hr₁ hr₂ heq
    have hq : q₁ = q₂ := by
      rcases lt_trichotomy q₁ q₂ with hlt | hEq | hgt
      · have hstep : (q₁ + 1) * M ≤ q₂ * M := Nat.mul_le_mul_right M hlt
        rw [add_mul, one_mul] at hstep
        omega
      · exact hEq
      · have hstep : (q₂ + 1) * M ≤ q₁ * M := Nat.mul_le_mul_right M hgt
        rw [add_mul, one_mul] at hstep
        omega
    subst hq
    exact ⟨rfl, by omega⟩
  let f : ℕ → Fin (3 * M) := fun x =>
    if hx : x ∈ B then
      ⟨(Nat.log 2 x % 3) * M + r x, by
        have hr : r x < M := hr_lt x hx
        have hmod : Nat.log 2 x % 3 ≤ 2 := by omega
        have hmul : (Nat.log 2 x % 3) * M ≤ 2 * M := Nat.mul_le_mul_right M hmod
        omega⟩
    else ⟨0, by omega⟩
  refine ⟨f, ?_⟩
  intro i
  refine c3_isTwoDissociated_of_three_lacunary ?_ ?_
  · intro x hx
    have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxB)
    omega
  · intro x hx y hy hxy
    have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
    have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
    have hfx : f x = i := (Finset.mem_filter.mp hx).2
    have hfy : f y = i := (Finset.mem_filter.mp hy).2
    have hval : (f x).1 = (f y).1 := congrArg Fin.val (hfx.trans hfy.symm)
    simp only [f, hxB, hyB, dite_true] at hval
    have hpar_r : Nat.log 2 x % 3 = Nat.log 2 y % 3 ∧ r x = r y :=
      hdiv (Nat.log 2 x % 3) (r x) (Nat.log 2 y % 3) (r y) (hr_lt x hxB) (hr_lt y hyB) hval
    have hlog_ne : Nat.log 2 x ≠ Nat.log 2 y := by
      intro hlog_eq
      have hss : (B.filter fun z => Nat.log 2 z = Nat.log 2 x ∧ z < x) ⊂
          (B.filter fun z => Nat.log 2 z = Nat.log 2 y ∧ z < y) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x, Finset.mem_filter.mpr ⟨hxB, hlog_eq, hxy⟩, ?_⟩
          intro hmem
          exact lt_irrefl x (Finset.mem_filter.mp hmem).2.2
        · intro z hz
          have hzf := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzf.1, hzf.2.1.trans hlog_eq, lt_trans hzf.2.2 hxy⟩
      have hlt : r x < r y := Finset.card_lt_card hss
      omega
    have hlog_le : Nat.log 2 x ≤ Nat.log 2 y := Nat.log_mono_right (Nat.le_of_lt hxy)
    have hlog_gap : Nat.log 2 x + 3 ≤ Nat.log 2 y := by omega
    have hx_lt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by omega) x
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hyB)
    have hy_ge : 2 ^ (Nat.log 2 y) ≤ y := Nat.pow_log_le_self 2 hy0
    have hpow_le : 2 ^ (Nat.log 2 x + 3) ≤ 2 ^ (Nat.log 2 y) :=
      Nat.pow_le_pow_right (by omega) hlog_gap
    have hpow_eq : 2 ^ (Nat.log 2 x + 3) = 4 * 2 ^ (Nat.log 2 x + 1) := by
      have h1 : Nat.log 2 x + 3 = (Nat.log 2 x + 1) + 2 := by omega
      rw [h1, pow_add]
      ring
    omega

def c4_IsBalancedDissociated (S : Finset ℕ) : Prop :=
  ∀ X Y : Finset ℕ, X ⊆ S → Y ⊆ S → X.card = Y.card →
    (∑ x ∈ X, x) = (∑ y ∈ Y, y) → X = Y

lemma c4_isBalancedDissociated_of_isDissociated {S : Finset ℕ}
    (hS : (S : Set ℕ).IsDissociated) :
    c4_IsBalancedDissociated S := by
  intro X Y hXS hYS _hcard hsum
  exact hS (Finset.coe_subset.mpr hXS) (Finset.coe_subset.mpr hYS) hsum

lemma c4_isBalancedDissociated_image_affine {S : Finset ℕ} {d t : ℕ} (hd : 0 < d) :
    c4_IsBalancedDissociated (S.image fun x => d * x + t) ↔ c4_IsBalancedDissociated S := by
  have hinj : Function.Injective (fun x : ℕ => d * x + t) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel hab)
  constructor
  · intro hbal X Y hXS hYS hcard hsum
    have hXsub : X.image (fun x => d * x + t) ⊆ S.image (fun x => d * x + t) :=
      Finset.image_subset_image hXS
    have hYsub : Y.image (fun x => d * x + t) ⊆ S.image (fun x => d * x + t) :=
      Finset.image_subset_image hYS
    have hcard' : (X.image (fun x => d * x + t)).card = (Y.image (fun x => d * x + t)).card := by
      rw [Finset.card_image_of_injective X hinj, Finset.card_image_of_injective Y hinj, hcard]
    have hsum' : (∑ z ∈ X.image (fun x => d * x + t), z) =
        (∑ z ∈ Y.image (fun x => d * x + t), z) := by
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab),
          Finset.sum_image (fun a _ b _ hab => hinj hab),
          Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hcard, hsum]
    have himg := hbal _ _ hXsub hYsub hcard' hsum'
    ext x
    constructor
    · intro hx
      have hmem : d * x + t ∈ Y.image (fun y => d * y + t) := by
        rw [← himg]
        exact Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      rw [← hinj hyx]
      exact hy
    · intro hy
      have hmem : d * x + t ∈ X.image (fun y => d * y + t) := by
        rw [himg]
        exact Finset.mem_image_of_mem _ hy
      rcases Finset.mem_image.mp hmem with ⟨y, hx, hyx⟩
      rw [← hinj hyx]
      exact hx
  · intro hbal X' Y' hX' hY' hcard' hsum'
    rcases Finset.subset_image_iff.mp hX' with ⟨X, hXS, rfl⟩
    rcases Finset.subset_image_iff.mp hY' with ⟨Y, hYS, rfl⟩
    have hcard : X.card = Y.card := by
      rw [Finset.card_image_of_injective X hinj, Finset.card_image_of_injective Y hinj] at hcard'
      exact hcard'
    have hsum_eq : d * (∑ x ∈ X, x) + X.card * t = d * (∑ y ∈ Y, y) + Y.card * t := by
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab),
          Finset.sum_image (fun a _ b _ hab => hinj hab),
          Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum'
      exact hsum'
    rw [hcard] at hsum_eq
    have hsum : (∑ x ∈ X, x) = (∑ y ∈ Y, y) :=
      Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel hsum_eq)
    rw [hbal X Y hXS hYS hcard hsum]

lemma c4_isDissociated_mono_set {S₁ S₂ : Set ℕ} (hsub : S₁ ⊆ S₂) (h₂ : S₂.IsDissociated) :
    S₁.IsDissociated := by
  intro X hX Y hY hsum
  exact h₂ (Set.Subset.trans hX hsub) (Set.Subset.trans hY hsub) hsum

lemma c4_coe_filter_eq (B : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((B.filter p : Finset ℕ) : Set ℕ) = {n | n ∈ (B : Set ℕ) ∧ p n} := by
  ext n
  simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq]

lemma c4_hasFiniteDissociatedColoring_iff (k : ℕ) (B : Finset ℕ) :
    c5_HasFiniteDissociatedColoring k B ↔
      ∃ f : ℕ → Fin k, ∀ c : Fin k,
        ({n | n ∈ (B : Set ℕ) ∧ f n = c}).IsDissociated :=
  Iff.rfl

lemma c4_hasFiniteDissociatedColoring_mono_c5 {k : ℕ} {B₁ B₂ : Finset ℕ}
    (hsub : B₁ ⊆ B₂) (hcol : c5_HasFiniteDissociatedColoring k B₂) :
    c5_HasFiniteDissociatedColoring k B₁ := by
  rcases hcol with ⟨f, hf⟩
  refine ⟨f, fun c => ?_⟩
  refine c4_isDissociated_mono_set ?_ (hf c)
  intro x hx
  exact ⟨Finset.coe_subset.mpr hsub hx.1, hx.2⟩

lemma c4_finite_cover_of_uniform_finset_coloring {A : Set ℕ} {k : ℕ}
    (hunif : ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A → c5_HasFiniteDissociatedColoring k B) :
    ∃ T : Set (Set ℕ), (∀ S ∈ T, S.IsDissociated) ∧ T.Finite ∧ A = ⋃₀ T := by
  classical
  let ι := {B : Finset ℕ // (B : Set ℕ) ⊆ A}
  have hne_ι : Nonempty ι := ⟨⟨∅, by rw [Finset.coe_empty]; exact Set.empty_subset A⟩⟩
  let K : ι → Set (ℕ → Fin k) := fun B =>
    {f : ℕ → Fin k | ∀ c : Fin k, ({n | n ∈ (B.1 : Set ℕ) ∧ f n = c}).IsDissociated}
  have hclosed : ∀ B : ι, IsClosed (K B) := by
    intro B
    let res : (ℕ → Fin k) → (B.1 → Fin k) := fun f x => f x.1
    have hcont : Continuous res := continuous_pi fun x => continuous_apply x.1
    have hpre : K B = res ⁻¹' (res '' K B) := by
      ext f
      constructor
      · intro hf
        exact ⟨f, hf, rfl⟩
      · rintro ⟨g, hg, hfg⟩
        intro c
        have hset : {n | n ∈ (B.1 : Set ℕ) ∧ f n = c} = {n | n ∈ (B.1 : Set ℕ) ∧ g n = c} := by
          ext x
          simp only [Set.mem_setOf_eq, Finset.mem_coe]
          constructor
          · rintro ⟨hx, hfx⟩
            have hgx : g x = f x := congrFun hfg ⟨x, hx⟩
            exact ⟨hx, hgx.trans hfx⟩
          · rintro ⟨hx, hgx⟩
            have hfx : f x = g x := (congrFun hfg ⟨x, hx⟩).symm
            exact ⟨hx, hfx.trans hgx⟩
        rw [hset]
        exact hg c
    rw [hpre]
    exact (Set.toFinite (res '' K B)).isClosed.preimage hcont
  have hcomp : ∀ B : ι, IsCompact (K B) := fun B => (hclosed B).isCompact
  have hne : ∀ B : ι, (K B).Nonempty := by
    intro B
    rcases hunif B.1 B.2 with ⟨f, hf⟩
    exact ⟨f, hf⟩
  have hdir : Directed (· ⊇ ·) K := by
    intro B₁ B₂
    refine ⟨⟨B₁.1 ∪ B₂.1, ?_⟩, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset B₁.2 B₂.2
    · intro f hf c
      refine c4_isDissociated_mono_set ?_ (hf c)
      intro x hx
      exact ⟨Finset.coe_subset.mpr Finset.subset_union_left hx.1, hx.2⟩
    · intro f hf c
      refine c4_isDissociated_mono_set ?_ (hf c)
      intro x hx
      exact ⟨Finset.coe_subset.mpr Finset.subset_union_right hx.1, hx.2⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hdir hne hcomp hclosed
  apply c3_finite_dissociated_cover_of_coloring
  refine ⟨f, fun c => ?_⟩
  intro X hX Y hY hsum
  have hXA : (X : Set ℕ) ⊆ A := fun x hx => (hX hx).1
  have hYA : (Y : Set ℕ) ⊆ A := fun y hy => (hY hy).1
  have hBA : ((X ∪ Y : Finset ℕ) : Set ℕ) ⊆ A := by
    rw [Finset.coe_union]
    exact Set.union_subset hXA hYA
  have hfB : ∀ d : Fin k, ({n | n ∈ ((X ∪ Y : Finset ℕ) : Set ℕ) ∧ f n = d}).IsDissociated :=
    Set.mem_iInter.mp hf ⟨X ∪ Y, hBA⟩
  have hXf : (X : Set ℕ) ⊆ {n | n ∈ ((X ∪ Y : Finset ℕ) : Set ℕ) ∧ f n = c} := by
    intro x hx
    exact ⟨Finset.mem_coe.mpr (Finset.mem_union_left Y (Finset.mem_coe.mp hx)), (hX hx).2⟩
  have hYf : (Y : Set ℕ) ⊆ {n | n ∈ ((X ∪ Y : Finset ℕ) : Set ℕ) ∧ f n = c} := by
    intro y hy
    exact ⟨Finset.mem_coe.mpr (Finset.mem_union_right X (Finset.mem_coe.mp hy)), (hY hy).2⟩
  exact hfB c hXf hYf hsum

lemma c4_isDissociated_of_balanced_tight {S : Finset ℕ} {M : ℕ}
    (hge : ∀ x ∈ S, M ≤ x)
    (hsum : (∑ x ∈ S, (x - M)) < M)
    (hbal : c4_IsBalancedDissociated S) :
    (S : Set ℕ).IsDissociated := by
  intro X hX Y hY hEq
  have hXS : X ⊆ S := Finset.coe_subset.mp hX
  have hYS : Y ⊆ S := Finset.coe_subset.mp hY
  have hdecomp : ∀ Z : Finset ℕ, Z ⊆ S → (∑ z ∈ Z, z) = Z.card * M + ∑ z ∈ Z, (z - M) := by
    intro Z hZS
    calc
      ∑ z ∈ Z, z = ∑ z ∈ Z, (M + (z - M)) := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hMz : M ≤ z := hge z (hZS hz)
        omega
      _ = (∑ _z ∈ Z, M) + ∑ z ∈ Z, (z - M) := Finset.sum_add_distrib
      _ = Z.card * M + ∑ z ∈ Z, (z - M) := by
        rw [Finset.sum_const, smul_eq_mul]
  have hXrem : (∑ x ∈ X, (x - M)) < M :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hXS) hsum
  have hYrem : (∑ y ∈ Y, (y - M)) < M :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hYS) hsum
  have hEq' : X.card * M + ∑ x ∈ X, (x - M) = Y.card * M + ∑ y ∈ Y, (y - M) := by
    rw [← hdecomp X hXS, ← hdecomp Y hYS]
    exact hEq
  have hcard : X.card = Y.card := by
    rcases lt_trichotomy X.card Y.card with hlt | heq | hgt
    · have hmul : (X.card + 1) * M ≤ Y.card * M := Nat.mul_le_mul_right M hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · exact heq
    · have hmul : (Y.card + 1) * M ≤ X.card * M := Nat.mul_le_mul_right M hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  exact hbal X Y hXS hYS hcard hEq

lemma c4_isDissociated_of_divisible_blocks {S : Finset ℕ} {v D : ℕ → ℕ}
    (hdvd : ∀ x ∈ S, D (v x) ∣ x)
    (hsum : ∀ j : ℕ, (∑ x ∈ S.filter (fun x => v x < j), x) < D j)
    (hfib : ∀ j : ℕ, ((S.filter fun x => v x = j : Finset ℕ) : Set ℕ).IsDissociated) :
    (S : Set ℕ).IsDissociated := by
  classical
  intro X hX Y hY hEq
  by_contra hne
  have hXS : X ⊆ S := Finset.coe_subset.mp hX
  have hYS : Y ⊆ S := Finset.coe_subset.mp hY
  let Δ : Finset ℕ := (X \ Y) ∪ (Y \ X)
  have hΔne : Δ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 : X \ Y = ∅ := (Finset.union_eq_empty.mp hemp).1
    have h2 : Y \ X = ∅ := (Finset.union_eq_empty.mp hemp).2
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
      (Finset.sdiff_eq_empty_iff_subset.mp h2))
  let j : ℕ := (Δ.image v).max' (hΔne.image v)
  have hj_mem : j ∈ Δ.image v := Finset.max'_mem (Δ.image v) (hΔne.image v)
  have hj_ge : ∀ x ∈ Δ, v x ≤ j := fun x hx =>
    Finset.le_max' (Δ.image v) (v x) (Finset.mem_image_of_mem v hx)
  have hsplit : ∀ Z : Finset ℕ,
      (∑ z ∈ Z, z) =
        (∑ z ∈ Z.filter (fun z => v z < j), z) +
        (∑ z ∈ Z.filter (fun z => v z = j), z) +
        (∑ z ∈ Z.filter (fun z => j < v z), z) := by
    intro Z
    have h1 := (Finset.sum_filter_add_sum_filter_not Z (fun z => v z < j) (fun z => z)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (Z.filter fun z => ¬ v z < j)
      (fun z => v z = j) (fun z => z)).symm
    have hfilt1 : (Z.filter fun z => ¬ v z < j).filter (fun z => v z = j) =
        Z.filter (fun z => v z = j) := by
      ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz, _⟩, heq⟩; exact ⟨hz, heq⟩
      · rintro ⟨hz, heq⟩; exact ⟨⟨hz, by omega⟩, heq⟩
    have hfilt2 : (Z.filter fun z => ¬ v z < j).filter (fun z => ¬ v z = j) =
        Z.filter (fun z => j < v z) := by
      ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz, hge⟩, hne'⟩; exact ⟨hz, by omega⟩
      · rintro ⟨hz, hgt⟩; exact ⟨⟨hz, by omega⟩, by omega⟩
    rw [hfilt1, hfilt2] at h2
    omega
  have hgt_eq : X.filter (fun z => j < v z) = Y.filter (fun z => j < v z) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hzX, hgt⟩
      refine ⟨?_, hgt⟩
      by_contra hzY
      have hzΔ : z ∈ Δ := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzX, hzY⟩)
      have hle := hj_ge z hzΔ
      omega
    · rintro ⟨hzY, hgt⟩
      refine ⟨?_, hgt⟩
      by_contra hzX
      have hzΔ : z ∈ Δ := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzY, hzX⟩)
      have hle := hj_ge z hzΔ
      omega
  have hEq_le : (∑ z ∈ X.filter (fun z => v z < j), z) + (∑ z ∈ X.filter (fun z => v z = j), z) =
      (∑ z ∈ Y.filter (fun z => v z < j), z) + (∑ z ∈ Y.filter (fun z => v z = j), z) := by
    have hXsp := hsplit X
    have hYsp := hsplit Y
    rw [hgt_eq] at hXsp
    have hEq' : (∑ x ∈ X, x) = ∑ y ∈ Y, y := hEq
    omega
  have hX_ne_Y_j : X.filter (fun z => v z = j) ≠ Y.filter (fun z => v z = j) := by
    rcases Finset.mem_image.mp hj_mem with ⟨z, hzΔ, hvz⟩
    intro hfeq
    rcases Finset.mem_union.mp hzΔ with hz1 | hz2
    · rcases Finset.mem_sdiff.mp hz1 with ⟨hzX, hzY⟩
      have hmem : z ∈ X.filter (fun x => v x = j) := Finset.mem_filter.mpr ⟨hzX, hvz⟩
      rw [hfeq] at hmem
      exact hzY (Finset.mem_filter.mp hmem).1
    · rcases Finset.mem_sdiff.mp hz2 with ⟨hzY, hzX⟩
      have hmem : z ∈ Y.filter (fun x => v x = j) := Finset.mem_filter.mpr ⟨hzY, hvz⟩
      rw [← hfeq] at hmem
      exact hzX (Finset.mem_filter.mp hmem).1
  have hsum_ne : (∑ z ∈ X.filter (fun z => v z = j), z) ≠
      ∑ z ∈ Y.filter (fun z => v z = j), z := by
    intro hseq
    have hXsub : ((X.filter fun z => v z = j : Finset ℕ) : Set ℕ) ⊆
        ((S.filter fun z => v z = j : Finset ℕ) : Set ℕ) :=
      Finset.coe_subset.mpr (Finset.filter_subset_filter _ hXS)
    have hYsub : ((Y.filter fun z => v z = j : Finset ℕ) : Set ℕ) ⊆
        ((S.filter fun z => v z = j : Finset ℕ) : Set ℕ) :=
      Finset.coe_subset.mpr (Finset.filter_subset_filter _ hYS)
    exact hX_ne_Y_j (hfib j hXsub hYsub hseq)
  have hXdvd : D j ∣ ∑ z ∈ X.filter (fun z => v z = j), z := by
    refine Finset.dvd_sum fun z hz => ?_
    rcases Finset.mem_filter.mp hz with ⟨hzX, hvz⟩
    rw [← hvz]
    exact hdvd z (hXS hzX)
  have hYdvd : D j ∣ ∑ z ∈ Y.filter (fun z => v z = j), z := by
    refine Finset.dvd_sum fun z hz => ?_
    rcases Finset.mem_filter.mp hz with ⟨hzY, hvz⟩
    rw [← hvz]
    exact hdvd z (hYS hzY)
  rcases hXdvd with ⟨a, ha⟩
  rcases hYdvd with ⟨b, hb⟩
  have hab : a ≠ b := by
    intro heq
    apply hsum_ne
    rw [ha, hb, heq]
  have hXlt : (∑ z ∈ X.filter (fun z => v z < j), z) < D j :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hXS)) (hsum j)
  have hYlt : (∑ z ∈ Y.filter (fun z => v z < j), z) < D j :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hYS)) (hsum j)
  rw [ha, hb] at hEq_le
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hmul : D j * (a + 1) ≤ D j * b := Nat.mul_le_mul_left (D j) hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · exact hab heq
  · have hmul : D j * (b + 1) ≤ D j * a := Nat.mul_le_mul_left (D j) hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

lemma c4_coloring_of_divisible_blocks {B : Finset ℕ} {v D : ℕ → ℕ} {k : ℕ}
    (hdvd : ∀ x ∈ B, D (v x) ∣ x)
    (hsum : ∀ j : ℕ, (∑ x ∈ B.filter (fun x => v x < j), x) < D j)
    (hcol : ∀ j : ℕ, c5_HasFiniteDissociatedColoring k (B.filter fun x => v x = j)) :
    c5_HasFiniteDissociatedColoring k B := by
  classical
  choose f hf using hcol
  refine ⟨fun x => f (v x) x, fun c => ?_⟩
  rw [← c4_coe_filter_eq B (fun x => f (v x) x = c)]
  refine c4_isDissociated_of_divisible_blocks (v := v) (D := D) ?_ ?_ ?_
  · intro x hx
    exact hdvd x (Finset.mem_filter.mp hx).1
  · intro j
    have hsub : (B.filter fun x => f (v x) x = c).filter (fun x => v x < j) ⊆
        B.filter (fun x => v x < j) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) (hsum j)
  · intro j
    have hfilt : (B.filter fun x => f (v x) x = c).filter (fun x => v x = j) =
        (B.filter fun x => v x = j).filter (fun x => f j x = c) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxB, hfx⟩, hvx⟩
        rw [hvx] at hfx
        exact ⟨⟨hxB, hvx⟩, hfx⟩
      · rintro ⟨⟨hxB, hvx⟩, hfx⟩
        refine ⟨⟨hxB, ?_⟩, hvx⟩
        rw [hvx]
        exact hfx
    rw [hfilt, c4_coe_filter_eq]
    exact hf j c

lemma c4_sum_biUnion_range_le (F : ℕ → Finset ℕ) :
    ∀ j : ℕ, (∑ x ∈ (Finset.range j).biUnion F, x) ≤ ∑ i ∈ Finset.range j, ∑ x ∈ F i, x
  | 0 => by simp only [Finset.range_zero, Finset.biUnion_empty, Finset.sum_empty, le_refl]
  | j + 1 => by
      classical
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
      have hunion : (∑ x ∈ F j ∪ (Finset.range j).biUnion F, x) ≤
          (∑ x ∈ F j, x) + ∑ x ∈ (Finset.range j).biUnion F, x := by
        have h := Finset.sum_union_inter (s₁ := F j) (s₂ := (Finset.range j).biUnion F) (f := fun x => x)
        omega
      exact le_trans hunion (Nat.add_le_add_left (c4_sum_biUnion_range_le F j) _)

lemma c4_isDissociated_mono_finset {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂)
    (h₂ : (S₂ : Set ℕ).IsDissociated) : (S₁ : Set ℕ).IsDissociated := by
  intro X hX Y hY hsum
  exact h₂ (Set.Subset.trans hX (Finset.coe_subset.mpr hsub))
    (Set.Subset.trans hY (Finset.coe_subset.mpr hsub)) hsum

lemma c5_finrank_span_eq_card {α : Type*} [DecidableEq α] {d : ℕ}
    (I : Finset α) (v : α → (Fin d → ℚ))
    (hli : LinearIndependent ℚ (fun x : I => v x.1)) :
    Module.finrank ℚ (Submodule.span ℚ (v '' (I : Set α))) = I.card := by
  have hrange : Set.range (fun x : I => v x.1) = v '' (I : Set α) := by
    ext y; simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

lemma c5_linearIndependent_of_card_le_finrank_span {α : Type*} [DecidableEq α] {d : ℕ}
    (I : Finset α) (v : α → (Fin d → ℚ))
    (hcard : I.card ≤ Module.finrank ℚ (Submodule.span ℚ (v '' (I : Set α)))) :
    LinearIndependent ℚ (fun x : I => v x.1) := by
  have hrange : Set.range (fun x : I => v x.1) = v '' (I : Set α) := by
    ext y; simp
  rw [← hrange] at hcard
  have hle : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun x : I => v x.1))) ≤ Fintype.card I := by
    have h1 := finrank_span_le_card (R := ℚ) (Set.range (fun x : I => v x.1))
    have h2 : (Set.range (fun x : I => v x.1)).toFinset.card ≤ Fintype.card I := by
      have heq : (Set.range (fun x : I => v x.1)).toFinset = Finset.univ.image (fun x : I => v x.1) := by
        ext y; simp
      rw [heq]
      exact Finset.card_image_le.trans (by simp)
    exact h1.trans h2
  have heq : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun x : I => v x.1))) = Fintype.card I := by
    rw [Fintype.card_coe] at hle ⊢
    omega
  exact linearIndependent_iff_card_eq_finrank_span.mpr heq.symm

lemma c5_mem_span_insert_exchange {d : ℕ} {s : Set (Fin d → ℚ)} {x y : Fin d → ℚ}
    (h1 : y ∈ Submodule.span ℚ (insert x s)) (h2 : y ∉ Submodule.span ℚ s) :
    x ∈ Submodule.span ℚ (insert y s) := by
  rw [Submodule.mem_span_insert] at h1 ⊢
  rcases h1 with ⟨a, z, hz, hy⟩
  have ha : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hy
    exact h2 (hy ▸ hz)
  refine ⟨a⁻¹, (-a⁻¹) • z, Submodule.smul_mem _ _ hz, ?_⟩
  rw [hy, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, neg_smul, add_assoc, add_neg_cancel, add_zero]

lemma c5_mem_span_finset_iff {α : Type*} [DecidableEq α] {d : ℕ}
    (I : Finset α) (v : α → (Fin d → ℚ)) (w : Fin d → ℚ) :
    w ∈ Submodule.span ℚ (v '' (I : Set α)) ↔ ∃ c : I → ℚ, (∑ x : I, c x • v x.1) = w := by
  have hrange : Set.range (fun x : I => v x.1) = v '' (I : Set α) := by
    ext y; simp
  rw [← hrange, Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x => f x, ?_⟩
    simpa [Finsupp.sum_fintype] using hf
  · rintro ⟨c, hc⟩
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_⟩
    simpa [Finsupp.sum_fintype] using hc

lemma c5_isDissociated_of_linearIndependent_rat {d : ℕ} {S : Finset ℕ}
    (ψ : ℕ → (Fin d → ℚ))
    (hfaith : ∀ ε : ℕ → ℤ, (∀ x ∈ S, ε x = -1 ∨ ε x = 0 ∨ ε x = 1) →
      (∑ x ∈ S, ε x * (x : ℤ)) = 0 → (∑ x ∈ S, (ε x : ℚ) • ψ x) = 0)
    (hli : LinearIndependent ℚ (fun x : S => ψ x.1)) :
    (S : Set ℕ).IsDissociated := by
  intro X hX Y hY hsum
  dsimp only at hsum
  have hXS : X ⊆ S := fun x hx => hX hx
  have hYS : Y ⊆ S := fun y hy => hY hy
  let ε : ℕ → ℤ := fun x => (if x ∈ X then (1 : ℤ) else 0) - (if x ∈ Y then (1 : ℤ) else 0)
  have hε_vals : ∀ x ∈ S, ε x = -1 ∨ ε x = 0 ∨ ε x = 1 := by
    intro x _
    dsimp only [ε]
    by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [hx, hy]
  have hε_sum : (∑ x ∈ S, ε x * (x : ℤ)) = 0 := by
    have h1 : (∑ x ∈ S, ε x * (x : ℤ)) =
        (∑ x ∈ S, (if x ∈ X then (x : ℤ) else 0)) - (∑ x ∈ S, (if x ∈ Y then (x : ℤ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [ε]
      by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [hx, hy]
    rw [h1]
    have hXsum : (∑ x ∈ S, (if x ∈ X then (x : ℤ) else 0)) = ∑ x ∈ X, (x : ℤ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXS]
    have hYsum : (∑ x ∈ S, (if x ∈ Y then (x : ℤ) else 0)) = ∑ y ∈ Y, (y : ℤ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hYS]
    rw [hXsum, hYsum]
    have hsumZ : (∑ x ∈ X, (x : ℤ)) = ∑ y ∈ Y, (y : ℤ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, hsum]
    omega
  have hlin : (∑ x ∈ S, (ε x : ℚ) • ψ x) = 0 := hfaith ε hε_vals hε_sum
  have hlin_sub : (∑ x : S, (ε x.1 : ℚ) • ψ x.1) = 0 := by
    rw [Finset.sum_coe_sort S (fun x => (ε x : ℚ) • ψ x)]
    exact hlin
  have hcoeff := Fintype.linearIndependent_iff.mp hli (fun x => (ε x.1 : ℚ)) hlin_sub
  ext x
  constructor
  · intro hx
    have hmem : x ∈ S := hXS hx
    have h0 : (ε x : ℚ) = 0 := hcoeff ⟨x, hmem⟩
    have h0Z : ε x = 0 := by exact_mod_cast h0
    dsimp only [ε] at h0Z
    by_contra hy
    simp [hx, hy] at h0Z
  · intro hy
    have hmem : x ∈ S := hYS hy
    have h0 : (ε x : ℚ) = 0 := hcoeff ⟨x, hmem⟩
    have h0Z : ε x = 0 := by exact_mod_cast h0
    dsimp only [ε] at h0Z
    by_contra hx
    simp [hx, hy] at h0Z

lemma c5_mem_span_sdiff_of_forall_erase {α : Type*} [DecidableEq α] {d : ℕ}
    {I D : Finset α} {v : α → (Fin d → ℚ)} {w : Fin d → ℚ}
    (hli : LinearIndependent ℚ (fun x : I => v x.1))
    (hw : w ∈ Submodule.span ℚ (v '' (I : Set α)))
    (herase : ∀ z ∈ D, w ∈ Submodule.span ℚ (v '' ((I.erase z : Finset α) : Set α))) :
    w ∈ Submodule.span ℚ (v '' ((I \ D : Finset α) : Set α)) := by
  rw [c5_mem_span_finset_iff] at hw ⊢
  rcases hw with ⟨c, hc⟩
  let cfun : α → ℚ := fun y => if h : y ∈ I then c ⟨y, h⟩ else 0
  have hcfun : (∑ y ∈ I, cfun y • v y) = w := by
    rw [← Finset.sum_coe_sort I (fun y => cfun y • v y), ← hc]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : y.1 ∈ I := y.2
    simp only [cfun, hy, ↓reduceDIte]
  have hc_zero : ∀ x : I, x.1 ∈ D → c x = 0 := by
    intro x hxD
    have hwx := herase x.1 hxD
    rw [c5_mem_span_finset_iff] at hwx
    rcases hwx with ⟨c', hc'⟩
    let c'fun : α → ℚ := fun y => if h : y ∈ I.erase x.1 then c' ⟨y, h⟩ else 0
    have hc'fun_erase : (∑ y ∈ I.erase x.1, c'fun y • v y) = w := by
      rw [← Finset.sum_coe_sort (I.erase x.1) (fun y => c'fun y • v y), ← hc']
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : y.1 ∈ I.erase x.1 := y.2
      simp only [c'fun, hy, ↓reduceDIte]
    have hc'x : c'fun x.1 = 0 := by
      have hnot : x.1 ∉ I.erase x.1 := Finset.notMem_erase x.1 I
      simp only [c'fun, hnot, ↓reduceDIte]
    have hc'fun : (∑ y ∈ I, c'fun y • v y) = w := by
      rw [← Finset.add_sum_erase I (fun y => c'fun y • v y) x.2, hc'fun_erase, hc'x, zero_smul, zero_add]
    have hsum0 : (∑ y : I, (cfun y.1 - c'fun y.1) • v y.1) = 0 := by
      rw [Finset.sum_coe_sort I (fun y => (cfun y - c'fun y) • v y)]
      simp only [sub_smul, Finset.sum_sub_distrib, hcfun, hc'fun, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hli (fun y => cfun y.1 - c'fun y.1) hsum0 x
    have hcfx : cfun x.1 = c x := by
      have hxI : x.1 ∈ I := x.2
      simp only [cfun, hxI, ↓reduceDIte]
    rw [hcfx, hc'x, sub_zero] at h0
    exact h0
  refine ⟨fun y => cfun y.1, ?_⟩
  rw [Finset.sum_coe_sort (I \ D) (fun y => cfun y • v y), ← hcfun]
  refine Finset.sum_subset Finset.sdiff_subset ?_
  intro y hyI hyNot
  have hyD : y ∈ D := by
    by_contra hyNotD
    exact hyNot (Finset.mem_sdiff.mpr ⟨hyI, hyNotD⟩)
  have h0 : c ⟨y, hyI⟩ = 0 := hc_zero ⟨y, hyI⟩ hyD
  simp only [cfun, hyI, ↓reduceDIte, h0, zero_smul]

lemma c5_linearIndependent_subset {α : Type*} [DecidableEq α] {d : ℕ}
    {I J : Finset α} {v : α → (Fin d → ℚ)}
    (hsub : J ⊆ I)
    (hli : LinearIndependent ℚ (fun x : I => v x.1)) :
    LinearIndependent ℚ (fun x : J => v x.1) := by
  have hinj : Function.Injective (fun x : J => (⟨x.1, hsub x.2⟩ : I)) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    exact Subtype.ext (by simpa using hab)
  exact hli.comp (fun x : J => (⟨x.1, hsub x.2⟩ : I)) hinj

lemma c5_probe_horn_api {α : Type*} [DecidableEq α] {d : ℕ}
    (I : Finset α) (v : α → (Fin d → ℚ))
    (hli : LinearIndependent ℚ (fun x : I => v x.1)) :
    Module.finrank ℚ (Submodule.span ℚ (v '' (I : Set α))) = I.card := by
  have hrange : Set.range (fun x : I => v x.1) = v '' (I : Set α) := by
    ext y; simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
