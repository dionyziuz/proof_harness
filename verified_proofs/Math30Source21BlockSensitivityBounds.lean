import Mathlib

/-!
# Math30Catalog.source21 — Cubic Block Sensitivity vs. Sensitivity of Boolean Functions (Standalone Verified Library)

Standalone Mathlib-only formalization of the verified partial-progress library for **Math30Catalog.source21**
(uniform cubic ordinary-sensitivity upper bound for block sensitivity, `bs(f) ≤ C · s(f)^3`,
ECCC TR26-010).

## Highlights (53 kernel-verified declarations, `0 sorry`, `0 native_decide`, standard axioms only)
1. **Hao Huang's (2019) Induced-Subgraph Matrix Theorem (`c4_huangMatrix_mul_self`, `c5_huang_exists_eigenvector`, `c5_huang_induced_max_deg`)**:
   Constructs the signed hypercube adjacency matrix `A_d` satisfying `A_d^2 = d · I`, proves existence of a
   `√d`-eigenvector supported on any subset `S ⊆ {0,1}^d` of size `> 2^{d-1}`, and derives that every induced
   subgraph of `Q_d` on `> 2^{d-1}` vertices has maximum degree `≥ √d`, plus Fourier level extraction
   (`c6_exists_large_chi_level`).
2. **Minimal-Block & Kenyon–Kutin Decomposition (`c2_minimal_sensitive_block_card_le_sensitivity`, `c2_blockSensitivity_le_one_of_sensitivity_le_one`, `c3_card_emb_constrained_step`)**:
   Establishes minimal sensitive block structure, `s(f) ≤ 1 ⇒ bs(f) ≤ 1`, small-block (`|B| ≤ 3`) vs. large-block
   (`|B| ≥ 4`) decomposition, and pure-`ℕ` target reduction (`c1_statement21_of_nat_cubic`, `c5_target_of_huang_and_bs_s_deg`).
-/

set_option linter.unusedVariables false

namespace Math30
namespace MatrixBoolean

abbrev BooleanInput (n : ℕ) := Fin n → Bool
abbrev BooleanFunction (n : ℕ) := BooleanInput n → Bool

def boolReal (b : Bool) : ℝ := if b then 1 else 0

def zeroInput (n : ℕ) : BooleanInput n := fun _ => false

def unitInput {n : ℕ} (i : Fin n) : BooleanInput n := fun j => decide (j = i)

def flipBlock {n : ℕ} (x : BooleanInput n) (B : Finset (Fin n)) : BooleanInput n :=
  fun i => if i ∈ B then !(x i) else x i

def flipBit {n : ℕ} (x : BooleanInput n) (i : Fin n) : BooleanInput n :=
  flipBlock x {i}

noncomputable def sensitivityAt {n : ℕ} (f : BooleanFunction n)
    (x : BooleanInput n) : ℕ :=
  (Finset.univ.filter fun i => f (flipBit x i) ≠ f x).card

noncomputable def sensitivity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

def SensitiveBlockFamily {n : ℕ} (f : BooleanFunction n) (x : BooleanInput n)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C) ∧
  ∀ B ∈ F, f (flipBlock x B) ≠ f x

noncomputable def blockSensitivityAt {n : ℕ} (f : BooleanFunction n)
    (x : BooleanInput n) : ℕ := by
  classical
  exact Finset.univ.sup fun F : Finset (Finset (Fin n)) =>
    if SensitiveBlockFamily f x F then F.card else 0

noncomputable def blockSensitivity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def Statement21 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ f : BooleanFunction n,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 3

end MatrixBoolean
end Math30

theorem check_C_type : Math30.MatrixBoolean.Statement21 → True := by
  rintro ⟨C, hC, h⟩
  have : C = C := rfl
  trivial

lemma c1_blockSensitivityAt_le_blockSensitivity {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) :
    Math30.MatrixBoolean.blockSensitivityAt f x ≤ Math30.MatrixBoolean.blockSensitivity f := by
  exact Finset.le_sup (f := Math30.MatrixBoolean.blockSensitivityAt f) (Finset.mem_univ x)

lemma c1_sensitivityAt_le_sensitivity {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) :
    Math30.MatrixBoolean.sensitivityAt f x ≤ Math30.MatrixBoolean.sensitivity f := by
  exact Finset.le_sup (f := Math30.MatrixBoolean.sensitivityAt f) (Finset.mem_univ x)

lemma c1_blockSensitivity_le_iff {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n) (k : ℕ) :
    Math30.MatrixBoolean.blockSensitivity f ≤ k ↔
      ∀ x : Math30.MatrixBoolean.BooleanInput n, Math30.MatrixBoolean.blockSensitivityAt f x ≤ k := by
  unfold Math30.MatrixBoolean.blockSensitivity
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

lemma c1_sensitivity_le_iff {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n) (k : ℕ) :
    Math30.MatrixBoolean.sensitivity f ≤ k ↔
      ∀ x : Math30.MatrixBoolean.BooleanInput n, Math30.MatrixBoolean.sensitivityAt f x ≤ k := by
  unfold Math30.MatrixBoolean.sensitivity
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

lemma c1_statement21_of_nat_cubic
    (h : ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (f : Math30.MatrixBoolean.BooleanFunction n),
      Math30.MatrixBoolean.blockSensitivity f ≤ C * Math30.MatrixBoolean.sensitivity f ^ 3) :
    Math30.MatrixBoolean.Statement21 := by
  rcases h with ⟨C, hC, hbound⟩
  refine ⟨(C : ℝ), Nat.cast_pos.mpr hC, ?_⟩
  intro n f
  exact_mod_cast hbound n f

lemma c1_statement21_of_pointwise_cubic
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Math30.MatrixBoolean.BooleanFunction n)
      (x : Math30.MatrixBoolean.BooleanInput n),
      (Math30.MatrixBoolean.blockSensitivityAt f x : ℝ) ≤
        C * (Math30.MatrixBoolean.sensitivity f : ℝ) ^ 3) :
    Math30.MatrixBoolean.Statement21 := by
  rcases h with ⟨C, hC, hbound⟩
  refine ⟨C, hC, ?_⟩
  intro n f
  have hle : Math30.MatrixBoolean.blockSensitivity f ≤
      Nat.floor (C * (Math30.MatrixBoolean.sensitivity f : ℝ) ^ 3) := by
    rw [c1_blockSensitivity_le_iff]
    intro x
    exact Nat.le_floor (hbound n f x)
  have hnonneg : 0 ≤ C * (Math30.MatrixBoolean.sensitivity f : ℝ) ^ 3 := by
    positivity
  calc
    (Math30.MatrixBoolean.blockSensitivity f : ℝ)
        ≤ (Nat.floor (C * (Math30.MatrixBoolean.sensitivity f : ℝ) ^ 3) : ℝ) := by
          exact_mod_cast hle
    _ ≤ C * (Math30.MatrixBoolean.sensitivity f : ℝ) ^ 3 := Nat.floor_le hnonneg

lemma c2_flipBlock_apply {n : ℕ} (x : Math30.MatrixBoolean.BooleanInput n)
    (B : Finset (Fin n)) (i : Fin n) :
    Math30.MatrixBoolean.flipBlock x B i = if i ∈ B then !(x i) else x i := by
  rfl

lemma c2_flipBlock_empty {n : ℕ} (x : Math30.MatrixBoolean.BooleanInput n) :
    Math30.MatrixBoolean.flipBlock x ∅ = x := by
  funext i
  simp [Math30.MatrixBoolean.flipBlock]

lemma c2_flipBlock_involutive {n : ℕ} (x : Math30.MatrixBoolean.BooleanInput n)
    (B : Finset (Fin n)) :
    Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.flipBlock x B) B = x := by
  funext i
  by_cases hi : i ∈ B <;> simp [Math30.MatrixBoolean.flipBlock, hi]

lemma c2_flipBlock_flipBit_of_mem {n : ℕ} (x : Math30.MatrixBoolean.BooleanInput n)
    (B : Finset (Fin n)) {i : Fin n} (hi : i ∈ B) :
    Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.flipBlock x B) i =
      Math30.MatrixBoolean.flipBlock x (B.erase i) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock, hi]
  · by_cases hjB : j ∈ B <;>
      simp [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock, hji, hjB]

lemma c2_exists_sensitiveBlockFamily_card_eq {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) :
    ∃ F : Finset (Finset (Fin n)),
      Math30.MatrixBoolean.SensitiveBlockFamily f x F ∧
        F.card = Math30.MatrixBoolean.blockSensitivityAt f x := by
  classical
  have hne : (Finset.univ : Finset (Finset (Finset (Fin n)))).Nonempty := Finset.univ_nonempty
  obtain ⟨F, _, hFmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun G => if Math30.MatrixBoolean.SensitiveBlockFamily f x G then G.card else 0)
  by_cases hF : Math30.MatrixBoolean.SensitiveBlockFamily f x F
  · refine ⟨F, hF, ?_⟩
    simpa [Math30.MatrixBoolean.blockSensitivityAt, hF] using hFmax.symm
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    simpa [Math30.MatrixBoolean.blockSensitivityAt, hF] using hFmax.symm

lemma c2_sensitiveBlockFamily_nonempty_mem {n : ℕ}
    {f : Math30.MatrixBoolean.BooleanFunction n}
    {x : Math30.MatrixBoolean.BooleanInput n}
    {F : Finset (Finset (Fin n))}
    (hF : Math30.MatrixBoolean.SensitiveBlockFamily f x F)
    {B : Finset (Fin n)} (hB : B ∈ F) : B.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  have hne := hF.2 ∅ hB
  rw [c2_flipBlock_empty] at hne
  exact hne rfl

lemma c2_blockSensitivityAt_le_dim {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) :
    Math30.MatrixBoolean.blockSensitivityAt f x ≤ n := by
  classical
  obtain ⟨F, hF, hcard⟩ := c2_exists_sensitiveBlockFamily_card_eq f x
  rw [← hcard]
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A hA B hB hAB
    exact hF.1 A hA B hB hAB
  have h1 : F.card ≤ ∑ B ∈ F, B.card := by
    calc
      F.card = ∑ _B ∈ F, 1 := by simp
      _ ≤ ∑ B ∈ F, B.card := by
        refine Finset.sum_le_sum ?_
        intro B hB
        exact Finset.card_pos.mpr (c2_sensitiveBlockFamily_nonempty_mem hF hB)
  have h2 : ∑ B ∈ F, B.card = (F.biUnion id).card := by
    exact (Finset.card_biUnion hdisj).symm
  have h3 : (F.biUnion id).card ≤ n := by
    calc
      (F.biUnion id).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  omega

lemma c2_sensitiveBlockFamily_card_le_blockSensitivityAt {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n)
    (F : Finset (Finset (Fin n)))
    (hF : Math30.MatrixBoolean.SensitiveBlockFamily f x F) :
    F.card ≤ Math30.MatrixBoolean.blockSensitivityAt f x := by
  classical
  unfold Math30.MatrixBoolean.blockSensitivityAt
  have hle : (if Math30.MatrixBoolean.SensitiveBlockFamily f x F then F.card else 0) ≤
      Finset.univ.sup (fun G => if Math30.MatrixBoolean.SensitiveBlockFamily f x G then G.card else 0) :=
    Finset.le_sup (f := fun G =>
      if Math30.MatrixBoolean.SensitiveBlockFamily f x G then G.card else 0) (Finset.mem_univ F)
  simpa [hF] using hle

lemma c2_blockSensitivity_le_dim {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n) :
    Math30.MatrixBoolean.blockSensitivity f ≤ n := by
  rw [c1_blockSensitivity_le_iff]
  intro x
  exact c2_blockSensitivityAt_le_dim f x

lemma c2_exists_minimal_sensitive_block {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n)
    (B : Finset (Fin n))
    (hB : f (Math30.MatrixBoolean.flipBlock x B) ≠ f x) :
    ∃ B' ⊆ B, f (Math30.MatrixBoolean.flipBlock x B') ≠ f x ∧
      ∀ i ∈ B', f (Math30.MatrixBoolean.flipBlock x (B'.erase i)) = f x := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | h k ih =>
    by_cases hmin : ∀ i ∈ B, f (Math30.MatrixBoolean.flipBlock x (B.erase i)) = f x
    · exact ⟨B, Finset.Subset.rfl, hB, hmin⟩
    · push_neg at hmin
      rcases hmin with ⟨i, hiB, hne⟩
      have hlt : (B.erase i).card < k := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hiB
      obtain ⟨B', hB'sub, hB'sens, hB'min⟩ := ih (B.erase i).card hlt (B.erase i) hne rfl
      exact ⟨B', Finset.Subset.trans hB'sub (Finset.erase_subset i B), hB'sens, hB'min⟩

lemma c2_minimal_sensitive_block_card_le_sensitivityAt {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n)
    (B : Finset (Fin n))
    (hB : f (Math30.MatrixBoolean.flipBlock x B) ≠ f x)
    (hmin : ∀ i ∈ B, f (Math30.MatrixBoolean.flipBlock x (B.erase i)) = f x) :
    B.card ≤ Math30.MatrixBoolean.sensitivityAt f (Math30.MatrixBoolean.flipBlock x B) := by
  classical
  unfold Math30.MatrixBoolean.sensitivityAt
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [c2_flipBlock_flipBit_of_mem x B hi, hmin i hi]
  exact hB.symm

lemma c2_minimal_sensitive_block_card_le_sensitivity {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n)
    (B : Finset (Fin n))
    (hB : f (Math30.MatrixBoolean.flipBlock x B) ≠ f x)
    (hmin : ∀ i ∈ B, f (Math30.MatrixBoolean.flipBlock x (B.erase i)) = f x) :
    B.card ≤ Math30.MatrixBoolean.sensitivity f :=
  le_trans (c2_minimal_sensitive_block_card_le_sensitivityAt f x B hB hmin)
    (c1_sensitivityAt_le_sensitivity f (Math30.MatrixBoolean.flipBlock x B))

lemma c2_blockSensitivity_le_one_of_sensitivity_le_one {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (hs : Math30.MatrixBoolean.sensitivity f ≤ 1) :
    Math30.MatrixBoolean.blockSensitivity f ≤ 1 := by
  classical
  rw [c1_blockSensitivity_le_iff]
  intro x
  obtain ⟨F, hF, hcard⟩ := c2_exists_sensitiveBlockFamily_card_eq f x
  rw [← hcard]
  have hsub : ∀ B : {B // B ∈ F}, ∃ i ∈ B.1, f (Math30.MatrixBoolean.flipBit x i) ≠ f x := by
    rintro ⟨B, hBF⟩
    obtain ⟨B', hB'sub, hB'sens, hB'min⟩ := c2_exists_minimal_sensitive_block f x B (hF.2 B hBF)
    have hB'ne : B'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      rw [c2_flipBlock_empty] at hB'sens
      exact hB'sens rfl
    have hB'le : B'.card ≤ 1 :=
      le_trans (c2_minimal_sensitive_block_card_le_sensitivity f x B' hB'sens hB'min) hs
    have hB'eq : B'.card = 1 := le_antisymm hB'le (Finset.card_pos.mpr hB'ne)
    rcases Finset.card_eq_one.mp hB'eq with ⟨i, rfl⟩
    exact ⟨i, hB'sub (Finset.mem_singleton_self i), hB'sens⟩
  choose g hgmem hgsens using hsub
  have hle_s : F.card ≤ Math30.MatrixBoolean.sensitivityAt f x := by
    unfold Math30.MatrixBoolean.sensitivityAt
    rw [← Finset.card_attach (s := F)]
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro B _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hgsens B
    · intro B _ C _ heq
      apply Subtype.ext
      by_contra hBC
      have hdisj := hF.1 B.1 B.2 C.1 C.2 hBC
      have hmemC : g B ∈ C.1 := heq ▸ hgmem C
      exact Finset.disjoint_left.mp hdisj (hgmem B) hmemC
  exact le_trans hle_s (le_trans (c1_sensitivityAt_le_sensitivity f x) hs)

lemma c2_flipBlock_union_disjoint {n : ℕ}
    (x : Math30.MatrixBoolean.BooleanInput n) {B₁ B₂ : Finset (Fin n)}
    (hdisj : Disjoint B₁ B₂) :
    Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.flipBlock x B₁) B₂ =
      Math30.MatrixBoolean.flipBlock x (B₁ ∪ B₂) := by
  funext i
  simp only [c2_flipBlock_apply, Finset.mem_union]
  by_cases h1 : i ∈ B₁
  · have h2 : i ∉ B₂ := Finset.disjoint_left.mp hdisj h1
    simp only [h1, h2, ↓reduceIte, true_or]
  · by_cases h2 : i ∈ B₂
    · simp only [h1, h2, ↓reduceIte, or_true]
    · simp only [h1, h2, ↓reduceIte, or_self]

lemma c2_flipBlock_flipBit_of_not_mem {n : ℕ}
    (x : Math30.MatrixBoolean.BooleanInput n) (B : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ B) :
    Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.flipBlock x B) i =
      Math30.MatrixBoolean.flipBlock x (insert i B) := by
  funext j
  simp only [Math30.MatrixBoolean.flipBit, c2_flipBlock_apply, Finset.mem_singleton,
    Finset.mem_insert]
  by_cases hji : j = i
  · subst hji
    simp only [hi, ↓reduceIte, true_or]
  · by_cases hjB : j ∈ B
    · simp only [hji, hjB, ↓reduceIte, or_true]
    · simp only [hji, hjB, ↓reduceIte, or_self]

lemma c2_flipBit_flipBlock_comm {n : ℕ}
    (x : Math30.MatrixBoolean.BooleanInput n) (B : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ B) :
    Math30.MatrixBoolean.flipBlock (Math30.MatrixBoolean.flipBit x i) B =
      Math30.MatrixBoolean.flipBit (Math30.MatrixBoolean.flipBlock x B) i := by
  funext j
  simp only [Math30.MatrixBoolean.flipBit, c2_flipBlock_apply, Finset.mem_singleton]
  by_cases hji : j = i
  · subst hji
    simp only [hi, ↓reduceIte]
  · by_cases hjB : j ∈ B
    · simp only [hji, hjB, ↓reduceIte]
    · simp only [hji, hjB, ↓reduceIte]

noncomputable def c2_boundedBlockSensitivityAt {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) (l : ℕ) : ℕ :=
  open Classical in
  Finset.univ.sup fun F : Finset (Finset (Fin n)) =>
    if Math30.MatrixBoolean.SensitiveBlockFamily f x F ∧ ∀ B ∈ F, B.card ≤ l then F.card else 0

noncomputable def c2_boundedBlockSensitivity {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n) (l : ℕ) : ℕ :=
  Finset.sup Finset.univ fun x => c2_boundedBlockSensitivityAt f x l

lemma c2_card_le_boundedBlockSensitivityAt {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) (l : ℕ)
    (F : Finset (Finset (Fin n)))
    (hF : Math30.MatrixBoolean.SensitiveBlockFamily f x F)
    (hcard : ∀ B ∈ F, B.card ≤ l) :
    F.card ≤ c2_boundedBlockSensitivityAt f x l := by
  classical
  unfold c2_boundedBlockSensitivityAt
  have hle := Finset.le_sup (s := Finset.univ)
    (f := fun G : Finset (Finset (Fin n)) =>
      if Math30.MatrixBoolean.SensitiveBlockFamily f x G ∧ ∀ B ∈ G, B.card ≤ l then G.card else 0)
    (Finset.mem_univ F)
  split_ifs at hle with h
  · exact hle
  · exact absurd ⟨hF, hcard⟩ h

lemma c2_boundedBlockSensitivityAt_le_boundedBlockSensitivity {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) (l : ℕ) :
    c2_boundedBlockSensitivityAt f x l ≤ c2_boundedBlockSensitivity f l := by
  unfold c2_boundedBlockSensitivity
  exact Finset.le_sup (f := fun y => c2_boundedBlockSensitivityAt f y l) (Finset.mem_univ x)

lemma c2_boundedBlockSensitivity_one_le {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n) :
    c2_boundedBlockSensitivity f 1 ≤ Math30.MatrixBoolean.sensitivity f := by
  classical
  unfold c2_boundedBlockSensitivity
  apply Finset.sup_le
  intro x _
  unfold c2_boundedBlockSensitivityAt
  apply Finset.sup_le
  intro F _
  split_ifs with hcond
  · rcases hcond with ⟨hF, hcard⟩
    have h1 : ∀ B ∈ F, B.card = 1 := by
      intro B hB
      have hne := c2_sensitiveBlockFamily_nonempty_mem hF hB
      have hpos : 0 < B.card := Finset.card_pos.mpr hne
      have hle : B.card ≤ 1 := hcard B hB
      omega
    have hbi : (F.biUnion id).card = F.card := by
      rw [Finset.card_biUnion]
      · calc ∑ B ∈ F, (id B).card = ∑ _B ∈ F, 1 := Finset.sum_congr rfl (fun B hB => h1 B hB)
          _ = F.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      · intro B₁ hB₁ B₂ hB₂ hne
        exact hF.1 B₁ hB₁ B₂ hB₂ hne
    have hsub : F.biUnion id ⊆ Finset.univ.filter (fun i => f (Math30.MatrixBoolean.flipBit x i) ≠ f x) := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨B, hB, hiB⟩
      rcases Finset.card_eq_one.mp (h1 B hB) with ⟨j, rfl⟩
      have hij : i = j := Finset.mem_singleton.mp hiB
      subst hij
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hF.2 {i} hB⟩
    calc F.card = (F.biUnion id).card := hbi.symm
      _ ≤ (Finset.univ.filter (fun i => f (Math30.MatrixBoolean.flipBit x i) ≠ f x)).card :=
          Finset.card_le_card hsub
      _ = Math30.MatrixBoolean.sensitivityAt f x := rfl
      _ ≤ Math30.MatrixBoolean.sensitivity f := c1_sensitivityAt_le_sensitivity f x
  · exact Nat.zero_le _

lemma c2_exists_minimal_sensitiveBlockFamily {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n)
    (F : Finset (Finset (Fin n)))
    (hF : Math30.MatrixBoolean.SensitiveBlockFamily f x F) :
    ∃ F' : Finset (Finset (Fin n)),
      Math30.MatrixBoolean.SensitiveBlockFamily f x F' ∧
      F'.card = F.card ∧
      (∀ B' ∈ F', ∃ B ∈ F, B' ⊆ B) ∧
      (∀ B' ∈ F', ∀ i ∈ B', f (Math30.MatrixBoolean.flipBlock x (B'.erase i)) = f x) := by
  classical
  let g : Finset (Fin n) → Finset (Fin n) := fun B =>
    if hB : f (Math30.MatrixBoolean.flipBlock x B) ≠ f x then
      Classical.choose (c2_exists_minimal_sensitive_block f x B hB)
    else B
  have hg_spec : ∀ B ∈ F,
      g B ⊆ B ∧ f (Math30.MatrixBoolean.flipBlock x (g B)) ≠ f x ∧
      (∀ i ∈ g B, f (Math30.MatrixBoolean.flipBlock x ((g B).erase i)) = f x) := by
    intro B hB
    have hsens : f (Math30.MatrixBoolean.flipBlock x B) ≠ f x := hF.2 B hB
    have hg_eq : g B = Classical.choose (c2_exists_minimal_sensitive_block f x B hsens) := by
      dsimp only [g]
      split_ifs
      rfl
    rw [hg_eq]
    exact Classical.choose_spec (c2_exists_minimal_sensitive_block f x B hsens)
  have hg_ne : ∀ B ∈ F, (g B).Nonempty := by
    intro B hB
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsens := (hg_spec B hB).2.1
    rw [hemp, c2_flipBlock_empty] at hsens
    exact hsens rfl
  have hg_inj : Set.InjOn g ↑F := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hdisj : Disjoint B₁ B₂ := hF.1 B₁ hB₁ B₂ hB₂ hne
    rcases hg_ne B₁ hB₁ with ⟨i, hi⟩
    have hi1 : i ∈ B₁ := (hg_spec B₁ hB₁).1 hi
    have hi2 : i ∈ B₂ := (hg_spec B₂ hB₂).1 (heq ▸ hi)
    exact Finset.disjoint_left.mp hdisj hi1 hi2
  refine ⟨F.image g, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro B₁' hB₁' B₂' hB₂' hne'
      rcases Finset.mem_image.mp hB₁' with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.mp hB₂' with ⟨B₂, hB₂, rfl⟩
      have hne : B₁ ≠ B₂ := fun h => hne' (congrArg g h)
      exact Disjoint.mono (hg_spec B₁ hB₁).1 (hg_spec B₂ hB₂).1 (hF.1 B₁ hB₁ B₂ hB₂ hne)
    · intro B' hB'
      rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
      exact (hg_spec B hB).2.1
  · exact Finset.card_image_of_injOn hg_inj
  · intro B' hB'
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    exact ⟨B, hB, (hg_spec B hB).1⟩
  · intro B' hB' i hi
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    exact (hg_spec B hB).2.2 i hi

lemma c2_exists_step_change {r : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (h0 : P 1) (hr : ¬ P (r + 1)) :
    ∃ k : Fin r, P (k.val + 1) ∧ ¬ P (k.val + 2) := by
  induction r with
  | zero => exact absurd h0 hr
  | succ r ih =>
    by_cases hmid : P (r + 1)
    · exact ⟨⟨r, Nat.lt_succ_self r⟩, hmid, hr⟩
    · rcases ih hmid with ⟨k, hk1, hk2⟩
      exact ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, hk1, hk2⟩

noncomputable def c2_swapTailEmb {α : Type*} [DecidableEq α] {r : ℕ}
    (K : Fin (r + 1)) (t : Fin (r + 1) ↪ α) (a : α)
    (ha : ∀ j : Fin (r + 1), j.val < K.val → t j ≠ a) : Fin (r + 1) ↪ α :=
  open Classical in
  if h : ∃ j₀ : Fin (r + 1), t j₀ = a then
    (Equiv.swap K (Classical.choose h)).toEmbedding.trans t
  else
    ⟨fun j => if j = K then a else t j, by
      intro j₁ j₂ heq
      by_cases h1 : j₁ = K <;> by_cases h2 : j₂ = K
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at heq
        exact absurd ⟨j₂, heq.symm⟩ h
      · simp only [h1, h2, ↓reduceIte] at heq
        exact absurd ⟨j₁, heq⟩ h
      · simp only [h1, h2, ↓reduceIte] at heq
        exact t.injective heq⟩

lemma c3_blockSensitivity_eq_zero_of_sensitivity_eq_zero {n : ℕ}
    (f : Math30.MatrixBoolean.BooleanFunction n)
    (hs : Math30.MatrixBoolean.sensitivity f = 0) :
    Math30.MatrixBoolean.blockSensitivity f = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [c1_blockSensitivity_le_iff]
  intro x
  obtain ⟨F, hF, hcard⟩ := c2_exists_sensitiveBlockFamily_card_eq f x
  obtain ⟨F', hF', hcard', _, hmin⟩ := c2_exists_minimal_sensitiveBlockFamily f x F hF
  rw [← hcard, ← hcard']
  have hEmpty : F' = ∅ := by
    by_contra hne
    obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos : 0 < B.card := Finset.Nonempty.card_pos (c2_sensitiveBlockFamily_nonempty_mem hF' hB)
    have hle : B.card ≤ Math30.MatrixBoolean.sensitivity f :=
      c2_minimal_sensitive_block_card_le_sensitivity f x B (hF'.2 B hB) (hmin B hB)
    omega
  rw [hEmpty, Finset.card_empty]

lemma c3_card_emb_constrained_step {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (kIdx : Fin (r + 1))
    (bad : (Fin (r + 1) → α) → Finset α)
    (hbad_dep : ∀ f g : Fin (r + 1) → α, (∀ j, j ≠ kIdx → f j = g j) → bad f = bad g)
    (hbad_card : ∀ f, (bad f).card ≤ r) :
    (Fintype.card α - r) *
      (Finset.univ.filter (fun t : Fin (r + 1) ↪ α => t kIdx ∈ bad t)).card
    ≤ r * Fintype.card (Fin (r + 1) ↪ α) := by
  classical
  let A : Finset (Fin (r + 1) ↪ α) := Finset.univ.filter (fun t => t kIdx ∈ bad t)
  let B : Finset (Fin (r + 1) ↪ α) := Finset.univ
  let R : (Fin (r + 1) ↪ α) → (Fin (r + 1) ↪ α) → Prop :=
    fun t t' => ∀ j : Fin (r + 1), j ≠ kIdx → t' j = t j
  have h1 : ∀ t ∈ A, Fintype.card α - r ≤ (Finset.bipartiteAbove R B t).card := by
    intro t _
    let S : Finset α := (Finset.univ.erase kIdx).image t
    have hScard : S.card ≤ r := by
      calc S.card ≤ (Finset.univ.erase kIdx).card := Finset.card_image_le
        _ = r := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ kIdx), Finset.card_univ, Fintype.card_fin]
          omega
    let avail : Finset α := Finset.univ \ S
    have havail : Fintype.card α - r ≤ avail.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    have hle : avail.card ≤ (Finset.bipartiteAbove R B t).card := by
      apply Finset.card_le_card_of_surjOn (fun t' : Fin (r + 1) ↪ α => t' kIdx)
      intro a ha
      have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
      let t' : Fin (r + 1) ↪ α :=
        ⟨fun j => if j = kIdx then a else t j, by
          intro j₁ j₂ hjeq
          by_cases h1k : j₁ = kIdx <;> by_cases h2k : j₂ = kIdx
          · exact h1k.trans h2k.symm
          · exfalso
            simp only [h1k, h2k, ↓reduceIte] at hjeq
            apply haS
            exact Finset.mem_image.mpr ⟨j₂, Finset.mem_erase.mpr ⟨h2k, Finset.mem_univ _⟩, hjeq.symm⟩
          · exfalso
            simp only [h1k, h2k, ↓reduceIte] at hjeq
            apply haS
            exact Finset.mem_image.mpr ⟨j₁, Finset.mem_erase.mpr ⟨h1k, Finset.mem_univ _⟩, hjeq⟩
          · simp only [h1k, h2k, ↓reduceIte] at hjeq
            exact t.injective hjeq⟩
      refine ⟨t', ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_bipartiteAbove]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro j hj
        change (if j = kIdx then a else t j) = t j
        exact if_neg hj
      · change (if kIdx = kIdx then a else t kIdx) = a
        exact if_pos rfl
    exact le_trans havail hle
  have h2 : ∀ t' ∈ B, (Finset.bipartiteBelow R A t').card ≤ r := by
    intro t' _
    have hle : (Finset.bipartiteBelow R A t').card ≤ (bad t').card := by
      apply Finset.card_le_card_of_injOn (fun t => t kIdx)
      · intro t ht
        rw [Finset.mem_coe] at ht ⊢
        rw [Finset.mem_bipartiteBelow] at ht
        have hbad_eq : bad t = bad t' :=
          hbad_dep t t' (fun j hj => (ht.2 j hj).symm)
        rw [← hbad_eq]
        exact (Finset.mem_filter.mp ht.1).2
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe, Finset.mem_bipartiteBelow] at ht₁ ht₂
        ext j
        by_cases hj : j = kIdx
        · subst hj; exact heq
        · rw [← ht₁.2 j hj, ← ht₂.2 j hj]
    exact le_trans hle (hbad_card t')
  have hmul := Finset.card_mul_le_card_mul R h1 h2
  simpa only [mul_comm, B, Finset.card_univ] using hmul

def c4_fourierZ {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Math30.MatrixBoolean.BooleanInput n,
    (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if f x then (-1 : ℤ) else 1)

def c4_deg {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) => c4_fourierZ f S ≠ 0)).sup Finset.card

def c4_huangMatrix : (d : ℕ) →
    Matrix (Math30.MatrixBoolean.BooleanInput d) (Math30.MatrixBoolean.BooleanInput d) ℝ
  | 0 => 0
  | d + 1 => fun x y =>
      let x' : Math30.MatrixBoolean.BooleanInput d := fun i => x i.castSucc
      let y' : Math30.MatrixBoolean.BooleanInput d := fun i => y i.castSucc
      match x (Fin.last d), y (Fin.last d) with
      | false, false => c4_huangMatrix d x' y'
      | true, true => - c4_huangMatrix d x' y'
      | false, true => if x' = y' then 1 else 0
      | true, false => if x' = y' then 1 else 0

example : True := trivial

lemma c4_sum_boolInput_succ {d : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Math30.MatrixBoolean.BooleanInput (d + 1) → M) :
    ∑ z : Math30.MatrixBoolean.BooleanInput (d + 1), g z =
      (∑ z' : Math30.MatrixBoolean.BooleanInput d, g (Fin.snoc z' false)) +
      (∑ z' : Math30.MatrixBoolean.BooleanInput d, g (Fin.snoc z' true)) := by
  let e : (Math30.MatrixBoolean.BooleanInput d × Bool) ≃
      Math30.MatrixBoolean.BooleanInput (d + 1) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun x => (fun i => x i.castSucc, x (Fin.last d))
      left_inv := fun ⟨x', b⟩ => by
        ext i
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun x => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
  rfl

def c4_paritySign {d : ℕ} (x : Math30.MatrixBoolean.BooleanInput d) : ℝ :=
  ∏ i : Fin d, if x i then (-1 : ℝ) else 1

lemma c4_paritySign_sq {d : ℕ} (x : Math30.MatrixBoolean.BooleanInput d) :
    c4_paritySign x * c4_paritySign x = 1 := by
  unfold c4_paritySign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> norm_num

lemma c4_paritySign_succ {d : ℕ} (x : Math30.MatrixBoolean.BooleanInput (d + 1)) :
    c4_paritySign x =
      c4_paritySign (fun i : Fin d => x i.castSucc) *
        (if x (Fin.last d) then (-1 : ℝ) else 1) := by
  unfold c4_paritySign
  rw [Fin.prod_univ_castSucc]

lemma c4_huangMatrix_abs_le_one (d : ℕ) (x y : Math30.MatrixBoolean.BooleanInput d) :
    |c4_huangMatrix d x y| ≤ 1 := by
  induction d with
  | zero => simp [c4_huangMatrix]
  | succ d ih =>
    cases hx : x (Fin.last d) <;> cases hy : y (Fin.last d) <;>
      simp [c4_huangMatrix, hx, hy]
    · exact ih _ _
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · exact ih _ _

lemma c4_huangMatrix_parity (d : ℕ) (x y : Math30.MatrixBoolean.BooleanInput d) :
    c4_paritySign x * c4_huangMatrix d x y * c4_paritySign y = - c4_huangMatrix d x y := by
  induction d with
  | zero => simp [c4_huangMatrix]
  | succ d ih =>
    rw [c4_paritySign_succ x, c4_paritySign_succ y]
    set x' : Math30.MatrixBoolean.BooleanInput d := fun i => x i.castSucc
    set y' : Math30.MatrixBoolean.BooleanInput d := fun i => y i.castSucc
    have hih := ih x' y'
    cases hx : x (Fin.last d) <;> cases hy : y (Fin.last d) <;>
      simp [c4_huangMatrix, x', y', hx, hy]
    · exact hih
    · split_ifs with h
      · rw [h]; have hsq := c4_paritySign_sq y'; linarith
      · ring
    · split_ifs with h
      · rw [h]; have hsq := c4_paritySign_sq y'; linarith
      · ring
    · linarith

def c4_parityEquiv (d : ℕ) :
    (Math30.MatrixBoolean.BooleanInput d → ℝ) ≃ₗ[ℝ]
      (Math30.MatrixBoolean.BooleanInput d → ℝ) where
  toFun v x := c4_paritySign x * v x
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c v := by ext x; simp [mul_left_comm]
  invFun v x := c4_paritySign x * v x
  left_inv v := by
    ext x
    simp only [← mul_assoc, c4_paritySign_sq, one_mul]
  right_inv v := by
    ext x
    simp only [← mul_assoc, c4_paritySign_sq, one_mul]

lemma c4_huangMatrix_mul_self (d : ℕ) :
    c4_huangMatrix d * c4_huangMatrix d =
      (d : ℝ) • (1 : Matrix (Math30.MatrixBoolean.BooleanInput d)
        (Math30.MatrixBoolean.BooleanInput d) ℝ) := by
  induction d with
  | zero =>
    ext x y
    simp [c4_huangMatrix]
  | succ d ih =>
    ext x y
    rw [Matrix.mul_apply, c4_sum_boolInput_succ]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    set x' : Math30.MatrixBoolean.BooleanInput d := fun i => x i.castSucc
    set y' : Math30.MatrixBoolean.BooleanInput d := fun i => y i.castSucc
    have hxy : (x = y) ↔ (x' = y' ∧ x (Fin.last d) = y (Fin.last d)) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; ext i; refine Fin.lastCases h2 (fun j => congrFun h1 j) i
    have hmul : ∑ z' : Math30.MatrixBoolean.BooleanInput d,
        c4_huangMatrix d x' z' * c4_huangMatrix d z' y' =
        (d : ℝ) * (if x' = y' then 1 else 0) := by
      have h := congrFun (congrFun ih x') y'
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hdelta : ∑ z' : Math30.MatrixBoolean.BooleanInput d,
        (if x' = z' then (1 : ℝ) else 0) * (if z' = y' then 1 else 0) =
        if x' = y' then 1 else 0 := by
      simp [ite_mul]
    cases hx : x (Fin.last d) <;> cases hy : y (Fin.last d) <;>
      simp only [c4_huangMatrix, hx, hy, hxy, Fin.snoc_castSucc, Fin.snoc_last,
        Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, ite_false]
    · change (∑ z' : Math30.MatrixBoolean.BooleanInput d,
        c4_huangMatrix d x' z' * c4_huangMatrix d z' y') +
        (∑ z' : Math30.MatrixBoolean.BooleanInput d,
          (if x' = z' then (1 : ℝ) else 0) * (if z' = y' then 1 else 0)) =
        ((d + 1 : ℕ) : ℝ) * (if x' = y' then 1 else 0)
      rw [hmul, hdelta]
      by_cases h : x' = y' <;> simp [h] <;> push_cast <;> ring
    · change (∑ z' : Math30.MatrixBoolean.BooleanInput d,
        c4_huangMatrix d x' z' * (if z' = y' then (1 : ℝ) else 0)) +
        (∑ z' : Math30.MatrixBoolean.BooleanInput d,
          (if x' = z' then (1 : ℝ) else 0) * (- c4_huangMatrix d z' y')) =
        ((d + 1 : ℕ) : ℝ) * 0
      simp [mul_ite, ite_mul]
    · change (∑ z' : Math30.MatrixBoolean.BooleanInput d,
        (if x' = z' then (1 : ℝ) else 0) * c4_huangMatrix d z' y') +
        (∑ z' : Math30.MatrixBoolean.BooleanInput d,
          (- c4_huangMatrix d x' z') * (if z' = y' then (1 : ℝ) else 0)) =
        ((d + 1 : ℕ) : ℝ) * 0
      simp [mul_ite, ite_mul]
    · change (∑ z' : Math30.MatrixBoolean.BooleanInput d,
        (if x' = z' then (1 : ℝ) else 0) * (if z' = y' then 1 else 0)) +
        (∑ z' : Math30.MatrixBoolean.BooleanInput d,
          (- c4_huangMatrix d x' z') * (- c4_huangMatrix d z' y')) =
        ((d + 1 : ℕ) : ℝ) * (if x' = y' then 1 else 0)
      simp only [neg_mul_neg]
      rw [hmul, hdelta]
      by_cases h : x' = y' <;> simp [h] <;> push_cast <;> ring

lemma c5_target_of_huang_and_bs_s_deg
    (h_deg : ∀ {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n),
      c4_deg f ≤ (Math30.MatrixBoolean.sensitivity f) ^ 2)
    (h_bs : ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n),
      Math30.MatrixBoolean.blockSensitivity f ≤
        C * Math30.MatrixBoolean.sensitivity f * c4_deg f) :
    Math30.MatrixBoolean.Statement21 := by
  rcases h_bs with ⟨C, hC, h_bs⟩
  apply c1_statement21_of_nat_cubic
  refine ⟨C, hC, fun n f => ?_⟩
  have h1 := h_bs f
  have h2 := h_deg f
  calc Math30.MatrixBoolean.blockSensitivity f
      ≤ C * Math30.MatrixBoolean.sensitivity f * c4_deg f := h1
    _ ≤ C * Math30.MatrixBoolean.sensitivity f * (Math30.MatrixBoolean.sensitivity f ^ 2) :=
        Nat.mul_le_mul_left _ h2
    _ = C * Math30.MatrixBoolean.sensitivity f ^ 3 := by ring

lemma c5_huang_exists_eigenvector {d : ℕ} (hd : 0 < d)
    (S : Finset (Math30.MatrixBoolean.BooleanInput d))
    (hS : 2 ^ (d - 1) < S.card) :
    ∃ v : Math30.MatrixBoolean.BooleanInput d → ℝ,
      v ≠ 0 ∧ (∀ x, x ∉ S → v x = 0) ∧
      (c4_huangMatrix d).mulVec v = Real.sqrt (d : ℝ) • v := by
  let A := c4_huangMatrix d
  let T : (Math30.MatrixBoolean.BooleanInput d → ℝ) →ₗ[ℝ]
      (Math30.MatrixBoolean.BooleanInput d → ℝ) := Matrix.mulVecLin A
  let r : ℝ := Real.sqrt (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have h2r_ne : (2 * r : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hr_ne
  have hr_sq : r * r = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
  have hTT : ∀ v, T (T v) = (d : ℝ) • v := by
    intro v
    change A.mulVec (A.mulVec v) = (d : ℝ) • v
    rw [Matrix.mulVec_mulVec, c4_huangMatrix_mul_self d, Matrix.smul_mulVec, Matrix.one_mulVec]
  let Epos : Submodule ℝ (Math30.MatrixBoolean.BooleanInput d → ℝ) :=
    LinearMap.ker (T - r • LinearMap.id)
  let Eneg : Submodule ℝ (Math30.MatrixBoolean.BooleanInput d → ℝ) :=
    LinearMap.ker (T + r • LinearMap.id)
  have hmem_pos : ∀ v, v ∈ Epos ↔ T v = r • v := by
    intro v
    simp only [Epos, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
  have hmem_neg : ∀ v, v ∈ Eneg ↔ T v = -(r • v) := by
    intro v
    simp only [Eneg, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  have hinf : Epos ⊓ Eneg = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, hmem_pos, hmem_neg] at hv
    rw [Submodule.mem_bot]
    have hsum : (2 * r) • v = 0 := by
      ext x
      have hx := congrFun (hv.1.symm.trans hv.2) x
      simp only [Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢
      linarith
    exact (smul_eq_zero.mp hsum).resolve_left h2r_ne
  have hsup : Epos ⊔ Eneg = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let v1 := (2 * r)⁻¹ • (T v + r • v)
    let v2 := (2 * r)⁻¹ • (r • v - T v)
    have hv1 : v1 ∈ Epos := by
      rw [hmem_pos]
      change T ((2 * r)⁻¹ • (T v + r • v)) = r • ((2 * r)⁻¹ • (T v + r • v))
      rw [map_smul, map_add, hTT, map_smul]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hr_sq]
      ring
    have hv2 : v2 ∈ Eneg := by
      rw [hmem_neg]
      change T ((2 * r)⁻¹ • (r • v - T v)) = -(r • ((2 * r)⁻¹ • (r • v - T v)))
      rw [map_smul, map_sub, map_smul, hTT]
      ext x
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hr_sq]
      ring
    have hv_eq : v = v1 + v2 := by
      dsimp only [v1, v2]
      rw [← smul_add]
      have hadd : (T v + r • v) + (r • v - T v) = (2 * r) • v := by
        ext x
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hadd, inv_smul_smul₀ h2r_ne]
    rw [hv_eq]
    exact Submodule.add_mem_sup hv1 hv2
  have hparity_anti : ∀ v, T (c4_parityEquiv d v) = -(c4_parityEquiv d (T v)) := by
    intro v
    ext x
    change ∑ y, A x y * (c4_paritySign y * v y) = -(c4_paritySign x * ∑ y, A x y * v y)
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hp := c4_huangMatrix_parity d x y
    have hsq := c4_paritySign_sq x
    have hmul : c4_paritySign x * (c4_paritySign x * A x y * c4_paritySign y) =
        c4_paritySign x * (-A x y) := congrArg (c4_paritySign x * ·) hp
    have h1 : A x y * c4_paritySign y = -(c4_paritySign x * A x y) := by
      calc A x y * c4_paritySign y
          = (c4_paritySign x * c4_paritySign x) * (A x y * c4_paritySign y) := by rw [hsq, one_mul]
        _ = c4_paritySign x * (c4_paritySign x * A x y * c4_paritySign y) := by ring
        _ = c4_paritySign x * (-A x y) := hmul
        _ = -(c4_paritySign x * A x y) := by ring
    calc A x y * (c4_paritySign y * v y)
        = (A x y * c4_paritySign y) * v y := by ring
      _ = -(c4_paritySign x * A x y) * v y := by rw [h1]
      _ = -(c4_paritySign x * (A x y * v y)) := by ring
  let e : Epos ≃ₗ[ℝ] Eneg :=
    { toFun := fun v => ⟨c4_parityEquiv d v.1, by
        rw [hmem_neg, hparity_anti, (hmem_pos v.1).mp v.2, map_smul]⟩
      map_add' := fun u v => Subtype.ext (map_add (c4_parityEquiv d) u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul (c4_parityEquiv d) c v.1)
      invFun := fun v => ⟨c4_parityEquiv d v.1, by
        rw [hmem_pos, hparity_anti, (hmem_neg v.1).mp v.2, map_neg, map_smul, neg_neg]⟩
      left_inv := fun v => Subtype.ext (by
        ext x
        change c4_paritySign x * (c4_paritySign x * v.1 x) = v.1 x
        rw [← mul_assoc, c4_paritySign_sq, one_mul])
      right_inv := fun v => Subtype.ext (by
        ext x
        change c4_paritySign x * (c4_paritySign x * v.1 x) = v.1 x
        rw [← mul_assoc, c4_paritySign_sq, one_mul]) }
  have hfin_eq : Module.finrank ℝ Epos = Module.finrank ℝ Eneg := e.finrank_eq
  have hfin_sum : Module.finrank ℝ Epos + Module.finrank ℝ Eneg = 2 ^ d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Epos Eneg
    rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at h
    rw [← h, Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel, pow_succ, mul_comm]
  have hpow_pos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
  have hfin_pos : Module.finrank ℝ Epos = 2 ^ (d - 1) := by omega
  let res : Epos →ₗ[ℝ] ({x : Math30.MatrixBoolean.BooleanInput d // x ∉ S} → ℝ) :=
    { toFun := fun v x => v.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker res) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker res
    have hle : Module.finrank ℝ (LinearMap.range res) ≤
        Module.finrank ℝ ({x : Math30.MatrixBoolean.BooleanInput d // x ∉ S} → ℝ) :=
      Submodule.finrank_le (LinearMap.range res)
    have hcod : Module.finrank ℝ ({x : Math30.MatrixBoolean.BooleanInput d // x ∉ S} → ℝ) =
        2 ^ d - S.card := by
      rw [Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  have hker_ne : LinearMap.ker res ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨w.1, ?_, ?_, ?_⟩
  · intro hv0
    exact hw_ne (Subtype.ext hv0)
  · intro x hx
    have h0 := congrFun (LinearMap.mem_ker.mp hw_mem) ⟨x, hx⟩
    exact h0
  · exact (hmem_pos w.1).mp w.2

lemma c5_flipBit_injective {d : ℕ} (x : Math30.MatrixBoolean.BooleanInput d) :
    Function.Injective (Math30.MatrixBoolean.flipBit x) := by
  intro i j hij
  by_contra hne
  have h := congrFun hij i
  simp only [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
    Finset.mem_singleton, ite_true, hne, ite_false] at h
  cases hx : x i <;> rw [hx] at h <;> cases h

lemma c5_huangMatrix_eq_zero_of_ne_flipBit : ∀ (d : ℕ)
    (x y : Math30.MatrixBoolean.BooleanInput d),
    (∀ i : Fin d, y ≠ Math30.MatrixBoolean.flipBit x i) →
    c4_huangMatrix d x y = 0
  | 0, _, _, _ => by simp only [c4_huangMatrix.eq_1, Matrix.zero_apply]
  | d + 1, x, y, h => by
    rw [c4_huangMatrix.eq_2]
    dsimp only
    let x' : Math30.MatrixBoolean.BooleanInput d := fun i => x i.castSucc
    let y' : Math30.MatrixBoolean.BooleanInput d := fun i => y i.castSucc
    have h_ih : x (Fin.last d) = y (Fin.last d) →
        ∀ i : Fin d, y' ≠ Math30.MatrixBoolean.flipBit x' i := by
      intro hlast i hEq
      apply h i.castSucc
      ext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [← hlast]
        simp only [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
          Finset.mem_singleton, (Fin.castSucc_ne_last i).symm, ite_false]
      · have hk := congrFun hEq k
        simpa only [x', y', Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
          Finset.mem_singleton, Fin.castSucc_inj] using hk
    have h_ne_prefix : x (Fin.last d) ≠ y (Fin.last d) → x' ≠ y' := by
      intro hlast hEq
      apply h (Fin.last d)
      ext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
          Finset.mem_singleton, ite_true]
        cases hx : x (Fin.last d) <;> cases hy : y (Fin.last d) <;> simp_all
      · have hk := congrFun hEq k
        simp only [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
          Finset.mem_singleton, Fin.castSucc_ne_last k, ite_false]
        exact hk.symm
    cases hx : x (Fin.last d) <;> cases hy : y (Fin.last d)
    · exact c5_huangMatrix_eq_zero_of_ne_flipBit d x' y' (h_ih (hx.trans hy.symm))
    · have hne : x' ≠ y' := h_ne_prefix (by rw [hx, hy]; decide)
      exact ite_eq_right_iff.mpr fun hEq => (hne hEq).elim
    · have hne : x' ≠ y' := h_ne_prefix (by rw [hx, hy]; decide)
      exact ite_eq_right_iff.mpr fun hEq => (hne hEq).elim
    · rw [c5_huangMatrix_eq_zero_of_ne_flipBit d x' y' (h_ih (hx.trans hy.symm)), neg_zero]

lemma c5_huang_induced_max_deg {d : ℕ} (hd : 0 < d)
    (S : Finset (Math30.MatrixBoolean.BooleanInput d))
    (hS : 2 ^ (d - 1) < S.card) :
    ∃ x ∈ S, d ≤ (Finset.univ.filter
      (fun i : Fin d => Math30.MatrixBoolean.flipBit x i ∈ S)).card ^ 2 := by
  obtain ⟨v, hv_ne, hv_supp, hv_eig⟩ := c5_huang_exists_eigenvector hd S hS
  obtain ⟨x0, _, hx0_max⟩ :=
    Finset.exists_max_image Finset.univ (fun x => |v x|) Finset.univ_nonempty
  have hv_x0_pos : 0 < |v x0| := by
    have hex : ∃ x, v x ≠ 0 := by
      by_contra hall
      exact hv_ne (funext fun x => by
        by_contra hx
        exact hall ⟨x, hx⟩)
    obtain ⟨x1, hx1⟩ := hex
    exact lt_of_lt_of_le (abs_pos.mpr hx1) (hx0_max x1 (Finset.mem_univ x1))
  have hx0_mem : x0 ∈ S := by
    by_contra hnot
    have h0 := hv_supp x0 hnot
    rw [h0, abs_zero] at hv_x0_pos
    exact lt_irrefl 0 hv_x0_pos
  let nbrs : Finset (Fin d) :=
    Finset.univ.filter (fun i : Fin d => Math30.MatrixBoolean.flipBit x0 i ∈ S)
  refine ⟨x0, hx0_mem, ?_⟩
  have hsqrt_le : Real.sqrt (d : ℝ) * |v x0| ≤ (nbrs.card : ℝ) * |v x0| := by
    have heig_x0 : ∑ y, c4_huangMatrix d x0 y * v y = Real.sqrt (d : ℝ) * v x0 :=
      congrFun hv_eig x0
    have h1 : Real.sqrt (d : ℝ) * |v x0| = |∑ y, c4_huangMatrix d x0 y * v y| := by
      rw [heig_x0, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : |∑ y, c4_huangMatrix d x0 y * v y| ≤ ∑ y, |c4_huangMatrix d x0 y * v y| :=
      Finset.abs_sum_le_sum_abs _ _
    have h3 : ∑ y ∈ Finset.univ, |c4_huangMatrix d x0 y * v y| =
        ∑ y ∈ nbrs.image (Math30.MatrixBoolean.flipBit x0), |c4_huangMatrix d x0 y * v y| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy_not => ?_
      by_cases hyS : y ∈ S
      · have hne_flip : ∀ i : Fin d, y ≠ Math30.MatrixBoolean.flipBit x0 i := by
          intro i hEq
          apply hy_not
          refine Finset.mem_image.mpr ⟨i, ?_, hEq.symm⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ i, hEq ▸ hyS⟩
        rw [c5_huangMatrix_eq_zero_of_ne_flipBit d x0 y hne_flip, zero_mul, abs_zero]
      · rw [hv_supp y hyS, mul_zero, abs_zero]
    have h4 : ∑ y ∈ nbrs.image (Math30.MatrixBoolean.flipBit x0), |c4_huangMatrix d x0 y * v y| ≤
        ∑ _y ∈ nbrs.image (Math30.MatrixBoolean.flipBit x0), |v x0| := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul]
      calc |c4_huangMatrix d x0 y| * |v y|
          ≤ 1 * |v x0| := mul_le_mul (c4_huangMatrix_abs_le_one d x0 y)
            (hx0_max y (Finset.mem_univ y)) (abs_nonneg _) zero_le_one
        _ = |v x0| := one_mul _
    have h5 : ∑ _y ∈ nbrs.image (Math30.MatrixBoolean.flipBit x0), |v x0| =
        (nbrs.card : ℝ) * |v x0| := by
      rw [Finset.sum_const, nsmul_eq_mul,
        Finset.card_image_of_injective nbrs (c5_flipBit_injective x0)]
    linarith
  have hsqrt : Real.sqrt (d : ℝ) ≤ (nbrs.card : ℝ) :=
    le_of_mul_le_mul_right hsqrt_le hv_x0_pos
  have hsq : (d : ℝ) ≤ (nbrs.card : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg (d : ℝ)) hsqrt 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at h1
  exact_mod_cast hsq

lemma c5_parityZ_flipBit {d : ℕ} (y : Math30.MatrixBoolean.BooleanInput d) (j : Fin d) :
    (∏ k : Fin d, if Math30.MatrixBoolean.flipBit y j k = true then (-1 : ℤ) else 1) =
      -(∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) := by
  have hsplit1 := Finset.mul_prod_erase Finset.univ
    (fun k : Fin d => if Math30.MatrixBoolean.flipBit y j k = true then (-1 : ℤ) else 1)
    (Finset.mem_univ j)
  have hsplit2 := Finset.mul_prod_erase Finset.univ
    (fun k : Fin d => if y k = true then (-1 : ℤ) else 1)
    (Finset.mem_univ j)
  rw [← hsplit1, ← hsplit2]
  have hrest :
      (∏ k ∈ Finset.univ.erase j,
        if Math30.MatrixBoolean.flipBit y j k = true then (-1 : ℤ) else 1) =
      ∏ k ∈ Finset.univ.erase j, if y k = true then (-1 : ℤ) else 1 := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    simp only [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
      Finset.mem_singleton, hne, ite_false]
  rw [hrest, ← neg_mul]
  congr 1
  simp only [Math30.MatrixBoolean.flipBit, Math30.MatrixBoolean.flipBlock,
    Finset.mem_singleton, ite_true]
  cases hy : y j <;> decide

lemma c6_parityZ_eq_one_or_neg_one {d : ℕ} (y : Math30.MatrixBoolean.BooleanInput d) :
    (∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) = 1 ∨
    (∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) = -1 := by
  have hsq : (∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro k _
    cases y k <;> decide
  have h0 : ((∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) - 1) *
      ((∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) + 1) = 0 := by
    linarith
  rcases mul_eq_zero.mp h0 with h1 | h2
  · left; omega
  · right; omega

lemma c6_chi_eq_one_or_neg_one {d : ℕ} (g : Math30.MatrixBoolean.BooleanFunction d)
    (y : Math30.MatrixBoolean.BooleanInput d) :
    ((∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) *
      (if g y = true then (-1 : ℤ) else 1)) = 1 ∨
    ((∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) *
      (if g y = true then (-1 : ℤ) else 1)) = -1 := by
  rcases c6_parityZ_eq_one_or_neg_one y with h | h <;> rw [h] <;> cases g y <;> simp

def c6_MinimalSensitiveBlockFamily {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) (F : Finset (Finset (Fin n))) : Prop :=
  Math30.MatrixBoolean.SensitiveBlockFamily f x F ∧
    ∀ B ∈ F, ∀ C ⊂ B, f (Math30.MatrixBoolean.flipBlock x C) = f x

lemma c6_exists_large_chi_level {d : ℕ} (hd : 0 < d)
    (g : Math30.MatrixBoolean.BooleanFunction d)
    (hsum : ∑ y : Math30.MatrixBoolean.BooleanInput d,
      (∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) *
        (if g y = true then (-1 : ℤ) else 1) ≠ 0) :
    ∃ ε : ℤ, 2 ^ (d - 1) <
      (Finset.univ.filter (fun y : Math30.MatrixBoolean.BooleanInput d =>
        (∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) *
          (if g y = true then (-1 : ℤ) else 1) = ε)).card := by
  let chi : Math30.MatrixBoolean.BooleanInput d → ℤ := fun y =>
    (∏ k : Fin d, if y k = true then (-1 : ℤ) else 1) *
      (if g y = true then (-1 : ℤ) else 1)
  let Apos := Finset.univ.filter (fun y => chi y = 1)
  let Aneg := Finset.univ.filter (fun y => chi y = -1)
  have hdisj : Disjoint Apos Aneg := by
    rw [Finset.disjoint_filter]
    intro y _ h1 h2
    omega
  have hunion : Apos ∪ Aneg = Finset.univ := by
    ext y
    simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact c6_chi_eq_one_or_neg_one g y
  have hcard_sum : Apos.card + Aneg.card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp only [Math30.MatrixBoolean.BooleanInput, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum_eq : ∑ y : Math30.MatrixBoolean.BooleanInput d, chi y =
      (Apos.card : ℤ) - (Aneg.card : ℤ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ y ∈ Apos, chi y = (Apos.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2)]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ y ∈ Aneg, chi y = -(Aneg.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2)]
      rw [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
    rw [h1, h2]
    ring
  have hne : Apos.card ≠ Aneg.card := by
    intro heq
    apply hsum
    change ∑ y : Math30.MatrixBoolean.BooleanInput d, chi y = 0
    rw [hsum_eq, heq, sub_self]
  have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, pow_succ, mul_two]
  by_cases hlt : Aneg.card < Apos.card
  · refine ⟨1, ?_⟩
    change 2 ^ (d - 1) < Apos.card
    omega
  · refine ⟨-1, ?_⟩
    change 2 ^ (d - 1) < Aneg.card
    omega

def c6_bsAt_le3 {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) : ℕ :=
  (Finset.univ.filter (fun F : Finset (Finset (Fin n)) =>
    (∀ B ∈ F, f (Math30.MatrixBoolean.flipBlock x B) ≠ f x) ∧
    (∀ B₁ ∈ F, ∀ B₂ ∈ F, B₁ ≠ B₂ → B₁ ∩ B₂ = ∅) ∧
    (∀ B ∈ F, ∀ C ∈ B.powerset.erase B, f (Math30.MatrixBoolean.flipBlock x C) = f x) ∧
    (∀ B ∈ F, B.card ≤ 3))).sup Finset.card

def c6_bsAt_ge4 {n : ℕ} (f : Math30.MatrixBoolean.BooleanFunction n)
    (x : Math30.MatrixBoolean.BooleanInput n) : ℕ :=
  (Finset.univ.filter (fun F : Finset (Finset (Fin n)) =>
    (∀ B ∈ F, f (Math30.MatrixBoolean.flipBlock x B) ≠ f x) ∧
    (∀ B₁ ∈ F, ∀ B₂ ∈ F, B₁ ≠ B₂ → B₁ ∩ B₂ = ∅) ∧
    (∀ B ∈ F, ∀ C ∈ B.powerset.erase B, f (Math30.MatrixBoolean.flipBlock x C) = f x) ∧
    (∀ B ∈ F, 4 ≤ B.card))).sup Finset.card
