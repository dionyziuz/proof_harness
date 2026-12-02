import Mathlib

/-!
# Erdős Problem #151 — Clique Transversal Bounds Beyond `√(2n)` & Witness-Partition Edge-Clearing

Standalone, Mathlib-only Lean 4 formalization of **138 kernel-verified declarations**
(`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
proved during the 2-tranche (`10`-cycle) autonomous `proof_harness` campaign on **Erdős Problem #151**
(Erdős–Gallai–Tuza 1992).

## Headline Verified Theorems Included
- **Exact Triangle-Free Closure:** `c2_cliqueTransversal_triangleFree_le` (`τ_C(G) ≤ n - H(n)` for every triangle-free graph `G`).
- **Erdős–Gallai–Tuza (1992) `√(2n)` + Parity Refinement:** `c2_egt_sqrt_bound` and `c2_egt_parity_bound`.
- **Beyond the Classical `√(2n)` Ceiling:** `c9_complement_set_beats_sqrt` and
  `c9_complement_set_beats_sqrt_real` (`τ_C(G) ≤ n - (√2 + 10⁻⁴)√n` for all `n ≥ 10⁶`),
  powered by rational Shearer bounds (`c7_ratShearer_*`) and max-codegree independence (`c8_indep_ge_of_maxCodegree`).
- **Witness-Partition Edge-Clearing Primitive:** `c6_witnessPartition_noBigMaxClique` (strictly subsuming independent sets, neighborhoods, and `SafeRest`).
- **Exact Small-`n` Closures & Clebsch Graph:** `c2_target_of_n_le_thirteen` (all graphs on `n ≤ 13`),
  `c10_toy_n18_cliqueTransversal_le_sub_H` (`n = 18`, first non-EGT size), and `c10_clebschGraph_triangleFree`.

> **Honest Status:** The full Erdős #151 conjecture `τ_C(G) ≤ n - H(n)` remains open — on `K₄`-free
> graphs it unconditionally implies the open Erdős–Rogers lower bound `f_{3,4}(n) ≥ H(n) = Ω(√(n ln n))`.
> All 138 partial theorems below are unconditionally proved in Lean 4 against Mathlib only.
-/

set_option linter.unusedVariables false

namespace Erdos151

/-- A clique of size at least `2` that is inclusion-maximal among cliques of `G`. -/
def IsBigMaximalClique {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V => G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- A vertex subset `T` intersecting every inclusion-maximal clique of `G` of size at least `2`. -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s : Finset V, IsBigMaximalClique G s → ∃ v ∈ s, v ∈ T

/-- Minimum cardinality of a clique transversal of `G`. -/
noncomputable def cliqueTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T, IsCliqueTransversal G T ∧ T.card = k}

/-- Maximum `k` such that every triangle-free graph on `n` vertices has an independent set of size `k`. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

end Erdos151


lemma c1_H_zero_mem (n : ℕ) :
    0 ∈ {k | ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
  intro G _
  exact ⟨∅, ⟨by simp, rfl⟩⟩

lemma c1_H_mem_le {n k : ℕ}
    (hk : k ∈ {k | ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}) :
    k ≤ n := by
  have hbot : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := by
    intro s hs
    have hcard : s.card = 3 := hs.card_eq
    have h1 : 1 < s.card := by omega
    rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
    exact hs.1 ha hb hab
  rcases hk ⊥ hbot with ⟨s, hs⟩
  calc k = s.card := hs.card_eq.symm
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ s
    _ = n := Fintype.card_fin n

lemma c1_H_bddAbove (n : ℕ) :
    BddAbove {k | ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
  refine ⟨n, ?_⟩
  intro k hk
  exact c1_H_mem_le hk

lemma c1_H_le (n : ℕ) : Erdos151.H n ≤ n := by
  unfold Erdos151.H
  exact csSup_le ⟨0, c1_H_zero_mem n⟩ (fun k hk => c1_H_mem_le hk)

lemma c1_H_spec (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    ∃ s, G.IsNIndepSet (Erdos151.H n) s := by
  have hmem : Erdos151.H n ∈
      {k | ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} :=
    Nat.sSup_mem ⟨0, c1_H_zero_mem n⟩ (c1_H_bddAbove n)
  exact hmem G hG

lemma c1_le_H {n k : ℕ}
    (hk : ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s) :
    k ≤ Erdos151.H n := by
  unfold Erdos151.H
  exact le_csSup (c1_H_bddAbove n) hk

lemma c1_H_mono {m n : ℕ} (hmn : m ≤ n) : Erdos151.H m ≤ Erdos151.H n := by
  apply c1_le_H
  intro G hG
  let f : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  let G' : SimpleGraph (Fin m) := G.comap f
  have hG' : G'.CliqueFree 3 := by
    intro s hs
    apply hG (s.map f)
    refine ⟨?_, by simp [hs.card_eq]⟩
    intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg f h)
    exact hs.1 ha hb hab
  rcases c1_H_spec m G' hG' with ⟨t, ht⟩
  refine ⟨t.map f, ⟨?_, by simp [ht.card_eq]⟩⟩
  intro x hx y hy hxy
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h => hxy (congrArg f h)
  exact ht.1 ha hb hab

lemma c1_H_zero : Erdos151.H 0 = 0 := by
  exact Nat.eq_zero_of_le_zero (c1_H_le 0)

lemma c1_H_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Erdos151.H n := by
  apply c1_le_H
  intro G _
  let v : Fin n := ⟨0, by omega⟩
  refine ⟨{v}, ⟨?_, by simp⟩⟩
  intro x hx y hy hxy
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  exact absurd (hx.trans hy.symm) hxy

lemma c1_H_one : Erdos151.H 1 = 1 := by
  exact le_antisymm (c1_H_le 1) (c1_H_ge_one le_rfl)

lemma c1_H_two_le : Erdos151.H 2 ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ Erdos151.H 2 := by omega
  have htop : (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 := by
    intro s hs
    have hle : s.card ≤ 2 := by
      simpa using Finset.card_le_univ s
    have h3 : s.card = 3 := hs.card_eq
    omega
  rcases c1_H_spec 2 ⊤ htop with ⟨s, hs⟩
  have hcard : 2 ≤ s.card := by
    rw [hs.card_eq]
    exact h2
  have h1 : 1 < s.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
  exact hs.1 ha hb hab hab

lemma c1_H_two : Erdos151.H 2 = 1 := by
  exact le_antisymm c1_H_two_le (c1_H_ge_one (by omega))

lemma c1_H_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Erdos151.H n := by
  apply c1_le_H
  intro G hG
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
  have h02 : v0 ≠ v2 := by simp [v0, v2, Fin.ext_iff]
  have h12 : v1 ≠ v2 := by simp [v1, v2, Fin.ext_iff]
  by_cases e01 : G.Adj v0 v1
  · by_cases e02 : G.Adj v0 v2
    · by_cases e12 : G.Adj v1 v2
      · exfalso
        apply hG ({v0, v1, v2} : Finset (Fin n))
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact e01
          · exact e02
          · exact e01.symm
          · exact absurd rfl hxy
          · exact e12
          · exact e02.symm
          · exact e12.symm
          · exact absurd rfl hxy
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h12]
          · simp [h01, h02]
      · refine ⟨{v1, v2}, ⟨?_, ?_⟩⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact e12
          · exact fun h => e12 h.symm
          · exact absurd rfl hxy
        · rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    · refine ⟨{v0, v2}, ⟨?_, ?_⟩⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact e02
        · exact fun h => e02 h.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [h02]), Finset.card_singleton]
  · refine ⟨{v0, v1}, ⟨?_, ?_⟩⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact e01
      · exact fun h => e01 h.symm
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]

lemma c1_univ_isCliqueTransversal {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Erdos151.IsCliqueTransversal G Finset.univ := by
  intro s hs
  have hpos : 0 < s.card := by
    have := hs.2
    omega
  rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
  exact ⟨v, hv, Finset.mem_univ v⟩

lemma c1_cliqueTransversalNumber_le {V : Type*} {G : SimpleGraph V} {T : Finset V}
    (hT : Erdos151.IsCliqueTransversal G T) :
    Erdos151.cliqueTransversalNumber G ≤ T.card := by
  unfold Erdos151.cliqueTransversalNumber
  exact Nat.sInf_le ⟨T, hT, rfl⟩

lemma c1_cliqueTransversalNumber_le_card (n : ℕ) (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n := by
  calc Erdos151.cliqueTransversalNumber G
      ≤ (Finset.univ : Finset (Fin n)).card :=
        c1_cliqueTransversalNumber_le (c1_univ_isCliqueTransversal G)
    _ = n := by simp

lemma c1_exists_cliqueTransversal_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ T : Finset V, Erdos151.IsCliqueTransversal G T ∧
      T.card = Erdos151.cliqueTransversalNumber G := by
  have hne : {k | ∃ T, Erdos151.IsCliqueTransversal G T ∧ T.card = k}.Nonempty :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, c1_univ_isCliqueTransversal G, rfl⟩
  exact Nat.sInf_mem hne

def c1_NoBigMaxClique {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ s : Finset V, Erdos151.IsBigMaximalClique G s → ¬ s ⊆ S

lemma c1_isCliqueTransversal_sdiff_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    Erdos151.IsCliqueTransversal G (Finset.univ \ S) ↔ c1_NoBigMaxClique G S := by
  constructor
  · intro hT s hs hsub
    rcases hT s hs with ⟨v, hvs, hvT⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hvT
    exact hvT (hsub hvs)
  · intro hS s hs
    have hnot : ¬ s ⊆ S := hS s hs
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨v, hvs, hvS⟩
    exact ⟨v, hvs, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩

lemma c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique {n : ℕ}
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (hS : c1_NoBigMaxClique G S) :
    Erdos151.cliqueTransversalNumber G ≤ n - S.card := by
  have hT : Erdos151.IsCliqueTransversal G (Finset.univ \ S) :=
    (c1_isCliqueTransversal_sdiff_iff G S).mpr hS
  calc Erdos151.cliqueTransversalNumber G
      ≤ (Finset.univ \ S).card := c1_cliqueTransversalNumber_le hT
    _ = (Finset.univ : Finset (Fin n)).card - (S ∩ Finset.univ).card := Finset.card_sdiff
    _ = n - S.card := by simp

lemma c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card {n k : ℕ}
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : c1_NoBigMaxClique G S) (hk : k ≤ S.card) :
    Erdos151.cliqueTransversalNumber G ≤ n - k := by
  calc Erdos151.cliqueTransversalNumber G
      ≤ n - S.card := c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique G S hS
    _ ≤ n - k := Nat.sub_le_sub_left hk n

lemma c1_noBigMaxClique_of_isIndepSet {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (hI : G.IsIndepSet (S : Set V)) : c1_NoBigMaxClique G S := by
  intro s hs hsub
  have h1 : 1 < s.card := by
    have := hs.2
    omega
  rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
  exact hI (hsub ha) (hsub hb) hab (hs.1.1 ha hb hab)

lemma c1_target_of_cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  rcases c1_H_spec n G hG with ⟨S, hS⟩
  exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G S
    (c1_noBigMaxClique_of_isIndepSet G S hS.isIndepSet) (le_of_eq hS.card_eq.symm)

lemma c1_noBigMaxClique_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    c1_NoBigMaxClique G {v} := by
  intro s hs hsub
  have hle : s.card ≤ ({v} : Finset V).card := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hle
  have := hs.2
  omega

lemma c1_noBigMaxClique_map {n m : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n)
    (S' : Finset (Fin m)) (hS' : c1_NoBigMaxClique (G.comap f) S') :
    c1_NoBigMaxClique G (S'.map f) := by
  classical
  intro s hs hsub
  let s' : Finset (Fin m) := S'.filter (fun i => f i ∈ s)
  have hs'_map : s'.map f = s := by
    ext u
    simp only [s', Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hfi⟩, rfl⟩
      exact hfi
    · intro hu
      rcases Finset.mem_map.mp (hsub hu) with ⟨i, hiS, rfl⟩
      exact ⟨i, ⟨hiS, hu⟩, rfl⟩
  have hs'_sub : s' ⊆ S' := Finset.filter_subset _ _
  have hs'_big : Erdos151.IsBigMaximalClique (G.comap f) s' := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      have hfa : f a ∈ s := (Finset.mem_filter.mp ha).2
      have hfb : f b ∈ s := (Finset.mem_filter.mp hb).2
      exact hs.1.1 hfa hfb (fun h => hab (f.injective h))
    · intro t' ht' hst'
      have ht_clique : G.IsClique ((t'.map f : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h => hxy (congrArg f h)
        exact ht' ha hb hab
      have hs_le_t : s ≤ t'.map f := by
        rw [← hs'_map]
        exact Finset.map_subset_map.mpr hst'
      have ht_le_s : t'.map f ≤ s := hs.1.2 ht_clique hs_le_t
      intro i hi
      have hfi : f i ∈ s := ht_le_s (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      rw [← hs'_map] at hfi
      rcases Finset.mem_map.mp hfi with ⟨j, hj, hji⟩
      rwa [← f.injective hji]
    · have hcard : s'.card = s.card := by
        rw [← hs'_map, Finset.card_map]
      rw [hcard]
      exact hs.2
  exact hS' s' hs'_big hs'_sub

lemma c1_noBigMaxClique_union_of_nonadj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V)
    (hdisj : Disjoint A B)
    (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hA : c1_NoBigMaxClique G A) (hB : c1_NoBigMaxClique G B) :
    c1_NoBigMaxClique G (A ∪ B) := by
  intro s hs hsub
  by_cases hsA : s ⊆ A
  · exact hA s hs hsA
  · by_cases hsB : s ⊆ B
    · exact hB s hs hsB
    · rw [Finset.not_subset] at hsA hsB
      rcases hsA with ⟨b, hbs, hbnotA⟩
      rcases hsB with ⟨a, has, hanotB⟩
      have hbB : b ∈ B := by
        rcases Finset.mem_union.mp (hsub hbs) with hbA | hbB
        · exact absurd hbA hbnotA
        · exact hbB
      have haA : a ∈ A := by
        rcases Finset.mem_union.mp (hsub has) with haA | haB
        · exact haA
        · exact absurd haB hanotB
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
      exact hnoedge a haA b hbB (hs.1.1 has hbs hab)

lemma c1_noBigMaxClique_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    c1_NoBigMaxClique G (Finset.univ.filter (fun u => G.Adj v u)) := by
  intro s hs hsub
  have hv_not : v ∉ s := by
    intro hvs
    have hv_mem := hsub hvs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
    exact G.ne_of_adj hv_mem rfl
  have hclique : G.IsClique ((insert v s : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · have hy' := hsub hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
      exact hy'
    · have hx' := hsub hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      exact hx'.symm
    · exact hs.1.1 hx hy hxy
  have hle : insert v s ≤ s := hs.1.2 hclique (Finset.subset_insert v s)
  exact hv_not (hle (Finset.mem_insert_self v s))

lemma c1_cliqueTransversalNumber_le_sub_deg {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Erdos151.cliqueTransversalNumber G ≤
      n - (Finset.univ.filter (fun u => G.Adj v u)).card :=
  c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique G
    (Finset.univ.filter (fun u => G.Adj v u))
    (c1_noBigMaxClique_neighborFinset G v)

lemma c1_noBigMaxClique_insert_nonadj {n m : ℕ}
    (G : SimpleGraph (Fin n)) (v : Fin n) (f : Fin m ↪ Fin n)
    (hf : ∀ i : Fin m, f i ≠ v ∧ ¬ G.Adj v (f i))
    (S' : Finset (Fin m)) (hS' : c1_NoBigMaxClique (G.comap f) S') :
    c1_NoBigMaxClique G (insert v (S'.map f)) := by
  have hdisj : Disjoint ({v} : Finset (Fin n)) (S'.map f) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_map, not_exists, not_and]
    intro i _ hfi
    exact (hf i).1 hfi
  have hnoedge : ∀ a ∈ ({v} : Finset (Fin n)), ∀ b ∈ S'.map f, ¬ G.Adj a b := by
    intro a ha b hb
    rw [Finset.mem_singleton] at ha
    subst ha
    rcases Finset.mem_map.mp hb with ⟨i, _, rfl⟩
    exact (hf i).2
  simpa [Finset.singleton_union] using
    c1_noBigMaxClique_union_of_nonadj G {v} (S'.map f) hdisj hnoedge
      (c1_noBigMaxClique_singleton G v) (c1_noBigMaxClique_map G f S' hS')

lemma c1_tri_succ (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
  rw [h1, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

lemma c1_sum_deg_even {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Even (∑ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card) := by
  have hsum : ∑ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card =
      ∑ v : Fin n, G.degree v := by
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [hsum, G.sum_degrees_eq_twice_card_edges]
  exact ⟨G.edgeFinset.card, by ring⟩

lemma c1_exists_deg_lt_of_odd_mul {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card ≤ d)
    (hodd : Odd (n * d)) :
    ∃ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card < d := by
  by_contra h
  have hall : ∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card = d := by
    intro v
    have hge : d ≤ (Finset.univ.filter (fun u => G.Adj v u)).card :=
      Nat.le_of_not_lt (fun hlt => h ⟨v, hlt⟩)
    exact le_antisymm (hmax v) hge
  have heven : Even (n * d) := by
    have hsum := c1_sum_deg_even G
    have heq : (∑ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card) = n * d := by
      simp only [hall, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rwa [heq] at hsum
  exact (Nat.not_even_iff_odd.mpr hodd) heven

def c1_OpenCoreProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (¬ G.CliqueFree 3) →
    (∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card < Erdos151.H n) →
    ∃ S : Finset (Fin n), c1_NoBigMaxClique G S ∧ Erdos151.H n ≤ S.card

lemma c1_target_of_openCoreProp (h_gap : c1_OpenCoreProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  intro n G
  classical
  by_cases htf : G.CliqueFree 3
  · exact c1_target_of_cliqueFree_three n G htf
  · by_cases hdeg : ∃ v : Fin n,
        Erdos151.H n ≤ (Finset.univ.filter (fun u => G.Adj v u)).card
    · rcases hdeg with ⟨v, hv⟩
      calc Erdos151.cliqueTransversalNumber G
          ≤ n - (Finset.univ.filter (fun u => G.Adj v u)).card :=
            c1_cliqueTransversalNumber_le_sub_deg G v
        _ ≤ n - Erdos151.H n := Nat.sub_le_sub_left hv n
    · have hlt : ∀ v : Fin n,
          (Finset.univ.filter (fun u => G.Adj v u)).card < Erdos151.H n := by
        intro v
        exact Nat.lt_of_not_ge (fun h => hdeg ⟨v, h⟩)
      rcases h_gap n G htf hlt with ⟨S, hS, hcard⟩
      exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G S hS hcard

def c1_C5Adj (a b : Fin 5) : Prop :=
  (a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val

def c1_G8Adj (a b : Fin 8) : Prop :=
  (a.val + 1) % 8 = b.val ∨ (b.val + 1) % 8 = a.val ∨ (a.val + 4) % 8 = b.val

def c2_IndepRest {n : ℕ} (G : SimpleGraph (Fin n)) (I R : Finset (Fin n)) : Prop :=
  G.IsIndepSet (I : Set (Fin n)) ∧ Disjoint I R ∧ ∀ x ∈ I, ∀ y ∈ R, ¬ G.Adj x y

lemma c2_cliqueTransversal_triangleFree_le (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n :=
  c1_target_of_cliqueFree_three n G hG

lemma c2_cliqueTransversal_delete_step {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I R : Finset (Fin n)) (hIR : c2_IndepRest G I R) (v : Fin n) (hv : v ∈ R) :
    c2_IndepRest G (insert v I) (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)) ∧
    (insert v I).card = I.card + 1 ∧
    R.card ≤ (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card + 1 +
      (R.filter (fun u => G.Adj v u)).card := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact fun h => hIR.2.2 y hy x hv (G.symm.symm _ _ h)
    · exact hIR.2.2 x hx y hv
    · exact hIR.1 hx hy hxy
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert] at hx
    simp only [Finset.mem_filter] at hx'
    rcases hx with rfl | hx
    · exact hx'.2.1 rfl
    · exact Finset.disjoint_left.mp hIR.2.1 hx hx'.1
  · intro x hx y hy
    simp only [Finset.mem_insert] at hx
    simp only [Finset.mem_filter] at hy
    rcases hx with rfl | hx
    · exact hy.2.2
    · exact hIR.2.2 x hx y hy.1
  · have hvI : v ∉ I := fun h => Finset.disjoint_left.mp hIR.2.1 h hv
    exact Finset.card_insert_of_notMem hvI
  · have hsub : R ⊆ R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) ∪
        insert v (R.filter (fun u => G.Adj v u)) := by
      intro u hu
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      by_cases huv : u = v
      · exact Or.inr (Or.inl huv)
      · by_cases hadj : G.Adj v u
        · exact Or.inr (Or.inr ⟨hu, hadj⟩)
        · exact Or.inl ⟨hu, huv, hadj⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u))
      (insert v (R.filter (fun u => G.Adj v u)))
    have h3 := Finset.card_insert_le v (R.filter (fun u => G.Adj v u))
    omega

lemma c2_noBigMaxClique_subset {V : Type*} (G : SimpleGraph V) {S₁ S₂ : Finset V}
    (hsub : S₁ ⊆ S₂) (hS₂ : c1_NoBigMaxClique G S₂) : c1_NoBigMaxClique G S₁ :=
  fun s hs hss => hS₂ s hs (Finset.Subset.trans hss hsub)

lemma c2_noBigMaxClique_union_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I R : Finset (Fin n)) (hIR : c2_IndepRest G I R) (v : Fin n) :
    c1_NoBigMaxClique G (I ∪ R.filter (fun u => G.Adj v u)) ∧
    (I ∪ R.filter (fun u => G.Adj v u)).card = I.card + (R.filter (fun u => G.Adj v u)).card := by
  have hdisj : Disjoint I (R.filter (fun u => G.Adj v u)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact Finset.disjoint_left.mp hIR.2.1 hx (Finset.mem_filter.mp hx').1
  refine ⟨?_, Finset.card_union_of_disjoint hdisj⟩
  refine c1_noBigMaxClique_union_of_nonadj G I (R.filter (fun u => G.Adj v u)) hdisj ?_
    (c1_noBigMaxClique_of_isIndepSet G I hIR.1) ?_
  · intro x hx y hy
    exact hIR.2.2 x hx y (Finset.mem_filter.mp hy).1
  · refine c2_noBigMaxClique_subset G ?_ (c1_noBigMaxClique_neighborFinset G v)
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2

lemma c2_exists_noBigMaxClique_triangular {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ r (I R : Finset (Fin n)), c2_IndepRest G I R → r * (r + 1) / 2 ≤ R.card →
    ∃ S : Finset (Fin n), c1_NoBigMaxClique G S ∧ I.card + r ≤ S.card := by
  intro r
  induction r with
  | zero =>
    intro I R hIR _
    exact ⟨I, c1_noBigMaxClique_of_isIndepSet G I hIR.1, by omega⟩
  | succ r ih =>
    intro I R hIR hR
    rw [c1_tri_succ] at hR
    by_cases hdeg : ∃ v ∈ R, r + 1 ≤ (R.filter (fun u => G.Adj v u)).card
    · rcases hdeg with ⟨v, _hv, hdv⟩
      have hun := c2_noBigMaxClique_union_neighbor G I R hIR v
      exact ⟨I ∪ R.filter (fun u => G.Adj v u), hun.1, by omega⟩
    · have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      rcases hRne with ⟨v, hv⟩
      have hdv : (R.filter (fun u => G.Adj v u)).card ≤ r := by
        by_contra hlt
        exact hdeg ⟨v, hv, by omega⟩
      have hstep := c2_cliqueTransversal_delete_step G I R hIR v hv
      obtain ⟨S, hS, hScard⟩ := ih (insert v I) (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u))
        hstep.1 (by omega)
      exact ⟨S, hS, by omega⟩

lemma c2_egt_sqrt_bound {n k : ℕ} (hk : k * (k + 1) / 2 ≤ n) (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n - k := by
  classical
  have hIR0 : c2_IndepRest G ∅ Finset.univ := by
    refine ⟨?_, Finset.disjoint_empty_left _, ?_⟩
    · intro x hx
      simp only [Finset.coe_empty, Set.mem_empty_iff_false] at hx
    · intro x hx
      simp only [Finset.notMem_empty] at hx
  have hcard : k * (k + 1) / 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact hk
  obtain ⟨S, hS, hScard⟩ := c2_exists_noBigMaxClique_triangular G k ∅ Finset.univ hIR0 hcard
  simp only [Finset.card_empty, zero_add] at hScard
  exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G S hS hScard

lemma c2_tri_sub_step (r : ℕ) (hr : 1 ≤ r) :
    (r + 1) * r / 2 = r * (r - 1) / 2 + r ∧ 2 * ((r + 1) * r / 2) = (r + 1) * r := by
  have heven : 2 ∣ (r + 1) * r := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k + 1) * k, by ring⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  have h2 : 2 * ((r + 1) * r / 2) = (r + 1) * r := Nat.mul_div_cancel' heven
  have heven' : 2 ∣ r * (r - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
    · exact ⟨(k + 1) * (2 * k + 1), by simp only [Nat.add_sub_cancel]; ring⟩
  have h2' : 2 * (r * (r - 1) / 2) = r * (r - 1) := Nat.mul_div_cancel' heven'
  have hmul : (r + 1) * r = r * (r - 1) + 2 * r := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

lemma c2_exists_low_common_neighbor {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Finset (Fin n)) (v : Fin n) (hv : v ∈ R)
    (hmax : ∀ u ∈ R, (R.filter (fun x => G.Adj u x)).card ≤ r)
    (hvdeg : (R.filter (fun u => G.Adj v u)).card = r)
    (hR : (r + 1) * r / 2 + 2 ≤ R.card) (hr : 1 ≤ r) :
    ∃ w ∈ R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u),
      ((R.filter (fun u => G.Adj v u)).filter (fun u => G.Adj w u)).card ≤ 1 := by
  set A := R.filter (fun u => G.Adj v u)
  set B := R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
  have hRB : R.card ≤ B.card + 1 + A.card := by
    have hsub : R ⊆ B ∪ insert v A := by
      intro u hu
      simp only [Finset.mem_union, Finset.mem_insert, B, A, Finset.mem_filter]
      by_cases huv : u = v
      · exact Or.inr (Or.inl huv)
      · by_cases hadj : G.Adj v u
        · exact Or.inr (Or.inr ⟨hu, hadj⟩)
        · exact Or.inl ⟨hu, huv, hadj⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le B (insert v A)
    have h3 := Finset.card_insert_le v A
    omega
  have hsum_eq : ∑ w ∈ B, (A.filter (fun u => G.Adj w u)).card =
      ∑ u ∈ A, (B.filter (fun w => G.Adj u w)).card := by
    have hL : ∀ w ∈ B, (A.filter (fun u => G.Adj w u)).card =
        ∑ u ∈ A, if G.Adj w u then 1 else 0 := fun w _ => by
      rw [Finset.card_filter]
    have hR' : ∀ u ∈ A, (B.filter (fun w => G.Adj u w)).card =
        ∑ w ∈ B, if G.Adj w u then 1 else 0 := fun u _ => by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      simp only [G.adj_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR', Finset.sum_comm]
  have hsum_le : ∑ u ∈ A, (B.filter (fun w => G.Adj u w)).card ≤ r * (r - 1) := by
    calc ∑ u ∈ A, (B.filter (fun w => G.Adj u w)).card
        ≤ ∑ _u ∈ A, (r - 1) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have huR : u ∈ R := (Finset.mem_filter.mp hu).1
          have huv : G.Adj v u := (Finset.mem_filter.mp hu).2
          have hsub : B.filter (fun w => G.Adj u w) ⊆ (R.filter (fun w => G.Adj u w)).erase v := by
            intro w hw
            simp only [Finset.mem_filter, B, Finset.mem_erase] at hw ⊢
            exact ⟨hw.1.2.1, hw.1.1, hw.2⟩
          have hvmem : v ∈ R.filter (fun w => G.Adj u w) := by
            simp only [Finset.mem_filter]
            exact ⟨hv, G.symm.symm _ _ huv⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_of_mem hvmem
          have h3 := hmax u huR
          omega
      _ = A.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = r * (r - 1) := by rw [hvdeg]
  have hstrict : ∑ w ∈ B, (A.filter (fun u => G.Adj w u)).card < ∑ _w ∈ B, 2 := by
    rw [Finset.sum_const, smul_eq_mul, hsum_eq]
    have hmul : (r + 1) * r = r * (r - 1) + 2 * r := by
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have h2 := (c2_tri_sub_step r hr).2
    omega
  by_contra hall
  push_neg at hall
  have hge : ∑ _w ∈ B, 2 ≤ ∑ w ∈ B, (A.filter (fun u => G.Adj w u)).card :=
    Finset.sum_le_sum (fun w hw => hall w hw)
  omega

lemma c2_common_neighbor_clique_avoidance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I R : Finset (Fin n)) (hIR : c2_IndepRest G I R)
    (v w : Fin n) (_hv : v ∈ R) (hw : w ∈ R) (_hvw : w ≠ v) (_hnadj : ¬ G.Adj v w)
    (hext : ∀ K : Finset (Fin n), K.Nonempty →
      K ⊆ R.filter (fun u => G.Adj v u ∧ G.Adj w u) → G.IsClique (K : Set (Fin n)) →
      ∃ z : Fin n, z ≠ w ∧ ¬ (z ∈ R ∧ G.Adj v z) ∧ G.Adj w z ∧ ∀ x ∈ K, G.Adj x z) :
    c1_NoBigMaxClique G (I ∪ insert w (R.filter (fun u => G.Adj v u))) := by
  set A := R.filter (fun u => G.Adj v u)
  intro C hC hCsub
  have hCnoI : ∀ x ∈ C, x ∉ I := by
    intro x hxC hxI
    have hcard : 2 ≤ C.card := hC.2
    have herase : (C.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hxC]
      omega
    rcases herase with ⟨y, hy⟩
    have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyC : y ∈ C := (Finset.mem_erase.mp hy).2
    have hxy : G.Adj x y := hC.1.1 hxC hyC hyne.symm
    have hyU := hCsub hyC
    simp only [Finset.mem_union, Finset.mem_insert] at hyU
    rcases hyU with hyI | hyw | hyA
    · exact hIR.1 hxI hyI hyne.symm hxy
    · rw [hyw] at hxy
      exact hIR.2.2 x hxI w hw hxy
    · exact hIR.2.2 x hxI y (Finset.mem_filter.mp hyA).1 hxy
  have hCwA : C ⊆ insert w A := by
    intro x hxC
    have hxU := Finset.mem_union.mp (hCsub hxC)
    rcases hxU with hxI | hxwA
    · exact (hCnoI x hxC hxI).elim
    · exact hxwA
  by_cases hwC : w ∈ C
  · set K := C.erase w
    have hKne : K.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hwC]
      have hcard : 2 ≤ C.card := hC.2
      omega
    have hKsub : K ⊆ R.filter (fun u => G.Adj v u ∧ G.Adj w u) := by
      intro u hu
      have hune : u ≠ w := (Finset.mem_erase.mp hu).1
      have huC : u ∈ C := (Finset.mem_erase.mp hu).2
      have huA : u ∈ A := by
        have h1 := Finset.mem_insert.mp (hCwA huC)
        rcases h1 with rfl | h2
        · exact (hune rfl).elim
        · exact h2
      have huR : u ∈ R := (Finset.mem_filter.mp huA).1
      have hvu : G.Adj v u := (Finset.mem_filter.mp huA).2
      have hwu : G.Adj w u := hC.1.1 hwC huC hune.symm
      simp only [Finset.mem_filter]
      exact ⟨huR, hvu, hwu⟩
    have hKclique : G.IsClique (K : Set (Fin n)) := by
      intro a ha b hb hab
      exact hC.1.1 (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 hab
    obtain ⟨z, hzne, hznotA, hzw, hzK⟩ := hext K hKne hKsub hKclique
    have hznotC : z ∉ C := by
      intro hzC
      have h1 := Finset.mem_insert.mp (hCwA hzC)
      rcases h1 with hzw' | hzA
      · exact hzne hzw'
      · exact hznotA (Finset.mem_filter.mp hzA)
    have hclique : G.IsClique ((insert z C : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | haC <;> rcases hb with rfl | hbC
      · exact (hab rfl).elim
      · by_cases hbw : b = w
        · subst hbw; exact G.symm.symm _ _ hzw
        · exact G.symm.symm _ _ (hzK b (Finset.mem_erase.mpr ⟨hbw, hbC⟩))
      · by_cases haw : a = w
        · subst haw; exact hzw
        · exact hzK a (Finset.mem_erase.mpr ⟨haw, haC⟩)
      · exact hC.1.1 haC hbC hab
    have hzC : z ∈ C := hC.1.2 hclique (Finset.subset_insert z C) (Finset.mem_insert_self z C)
    exact hznotC hzC
  · have hCA : C ⊆ A := by
      intro x hxC
      have h1 := Finset.mem_insert.mp (hCwA hxC)
      rcases h1 with rfl | hxA
      · exact (hwC hxC).elim
      · exact hxA
    have hvnotC : v ∉ C := by
      intro hvC
      exact G.ne_of_adj (Finset.mem_filter.mp (hCA hvC)).2 rfl
    have hclique : G.IsClique ((insert v C : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | haC <;> rcases hb with rfl | hbC
      · exact (hab rfl).elim
      · exact (Finset.mem_filter.mp (hCA hbC)).2
      · exact G.symm.symm _ _ (Finset.mem_filter.mp (hCA haC)).2
      · exact hC.1.1 haC hbC hab
    have hvC : v ∈ C := hC.1.2 hclique (Finset.subset_insert v C) (Finset.mem_insert_self v C)
    exact hvnotC hvC

lemma c2_common_neighbor_insert_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I R : Finset (Fin n)) (hIR : c2_IndepRest G I R)
    (v w : Fin n) (hw : w ∈ R) (hnadj : ¬ G.Adj v w) :
    (I ∪ insert w (R.filter (fun u => G.Adj v u))).card =
      I.card + (R.filter (fun u => G.Adj v u)).card + 1 := by
  have hdisj : Disjoint I (insert w (R.filter (fun u => G.Adj v u))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_filter] at hx'
    rcases hx' with rfl | hx'
    · exact Finset.disjoint_left.mp hIR.2.1 hx hw
    · exact Finset.disjoint_left.mp hIR.2.1 hx hx'.1
  have hwnot : w ∉ R.filter (fun u => G.Adj v u) := by
    intro hmem
    exact hnadj (Finset.mem_filter.mp hmem).2
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hwnot]
  omega

lemma c2_exists_noBigMaxClique_allEdgesInTriangle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htri : ∀ u w : Fin n, G.Adj u w → ∃ z : Fin n, G.Adj u z ∧ G.Adj w z) :
    ∀ m (I R : Finset (Fin n)), c2_IndepRest G I R →
      (m + 2) * (m + 1) / 2 + 2 ≤ R.card →
      ∃ S : Finset (Fin n), c1_NoBigMaxClique G S ∧ I.card + (m + 2) ≤ S.card := by
  intro m
  induction m with
  | zero =>
    intro I R hIR hR
    by_cases hdeg : ∃ v ∈ R, 2 ≤ (R.filter (fun u => G.Adj v u)).card
    · rcases hdeg with ⟨v, _hv, hdv⟩
      have hun := c2_noBigMaxClique_union_neighbor G I R hIR v
      exact ⟨I ∪ R.filter (fun u => G.Adj v u), hun.1, by omega⟩
    · have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      rcases hRne with ⟨v, hv⟩
      have hdv : (R.filter (fun u => G.Adj v u)).card ≤ 1 := by
        by_contra hlt
        exact hdeg ⟨v, hv, by omega⟩
      have hstep1 := c2_cliqueTransversal_delete_step G I R hIR v hv
      set R' := R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
      have hR'ne : R'.Nonempty := Finset.card_pos.mp (by omega)
      rcases hR'ne with ⟨w, hw⟩
      have hstep2 := c2_cliqueTransversal_delete_step G (insert v I) R' hstep1.1 w hw
      exact ⟨insert w (insert v I), c1_noBigMaxClique_of_isIndepSet G _ hstep2.1.1, by omega⟩
  | succ m ih =>
    intro I R hIR hR
    have hRr : (m + 2 + 1) * (m + 2) / 2 + 2 ≤ R.card := by
      have heq : (m + 1 + 2) * (m + 1 + 1) = (m + 2 + 1) * (m + 2) := by ring
      rw [← heq]
      exact hR
    set r := m + 2
    have hr1 : 1 ≤ r := by omega
    by_cases hdeg : ∃ v ∈ R, r + 1 ≤ (R.filter (fun u => G.Adj v u)).card
    · rcases hdeg with ⟨v, _hv, hdv⟩
      have hun := c2_noBigMaxClique_union_neighbor G I R hIR v
      exact ⟨I ∪ R.filter (fun u => G.Adj v u), hun.1, by omega⟩
    · have hmax : ∀ u ∈ R, (R.filter (fun x => G.Adj u x)).card ≤ r := by
        intro u hu
        by_contra hlt
        exact hdeg ⟨u, hu, by omega⟩
      by_cases heq : ∃ v ∈ R, (R.filter (fun u => G.Adj v u)).card = r
      · rcases heq with ⟨v, hv, hvdeg⟩
        obtain ⟨w, hwB, hcomm⟩ := c2_exists_low_common_neighbor G R v hv hmax hvdeg hRr hr1
        have hwR : w ∈ R := (Finset.mem_filter.mp hwB).1
        have hvw : w ≠ v := (Finset.mem_filter.mp hwB).2.1
        have hnadj : ¬ G.Adj v w := (Finset.mem_filter.mp hwB).2.2
        have hS := c2_common_neighbor_clique_avoidance G I R hIR v w hv hwR hvw hnadj (by
          intro K hKne hKsub _hKclique
          rcases hKne with ⟨u, huK⟩
          have hsubC : K ⊆ (R.filter (fun x => G.Adj v x)).filter (fun x => G.Adj w x) := by
            intro x hx
            have hx' := Finset.mem_filter.mp (hKsub hx)
            simp only [Finset.mem_filter]
            exact ⟨⟨hx'.1, hx'.2.1⟩, hx'.2.2⟩
          have huC := hsubC huK
          have hwu : G.Adj w u := (Finset.mem_filter.mp huC).2
          obtain ⟨z, huz, hwz⟩ := htri u w (G.symm.symm _ _ hwu)
          refine ⟨z, ?_, ?_, hwz, ?_⟩
          · intro hzw
            subst hzw
            exact G.ne_of_adj hwz rfl
          · intro hz
            have hzC : z ∈ (R.filter (fun x => G.Adj v x)).filter (fun x => G.Adj w x) := by
              simp only [Finset.mem_filter]
              exact ⟨⟨hz.1, hz.2⟩, hwz⟩
            have hzu : z = u := Finset.card_le_one.mp hcomm z hzC u huC
            subst hzu
            exact G.ne_of_adj huz rfl
          · intro x hxK
            have hxu : x = u := Finset.card_le_one.mp hcomm x (hsubC hxK) u huC
            subst hxu
            exact huz)
        have hcard := c2_common_neighbor_insert_card G I R hIR v w hwR hnadj
        exact ⟨I ∪ insert w (R.filter (fun u => G.Adj v u)), hS, by omega⟩
      · have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
        rcases hRne with ⟨v, hv⟩
        have hdv : (R.filter (fun u => G.Adj v u)).card ≤ r - 1 := by
          have hle := hmax v hv
          have hne : (R.filter (fun u => G.Adj v u)).card ≠ r := fun h => heq ⟨v, hv, h⟩
          omega
        have hstep := c2_cliqueTransversal_delete_step G I R hIR v hv
        have htri_eq : (r + 1) * r / 2 = (m + 2) * (m + 1) / 2 + r := by
          have h1 := (c2_tri_sub_step r hr1).1
          have h2 : r * (r - 1) = (m + 2) * (m + 1) := by dsimp only [r]; rfl
          rw [h1, h2]
        have hR' : (m + 2) * (m + 1) / 2 + 2 ≤
            (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card := by
          omega
        obtain ⟨S, hS, hScard⟩ := ih (insert v I) (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u))
          hstep.1 hR'
        exact ⟨S, hS, by omega⟩

lemma c2_toy_allEdgesInTriangle_beats_egt {n k : ℕ} (G : SimpleGraph (Fin n))
    (htri : ∀ u w : Fin n, G.Adj u w → ∃ z : Fin n, G.Adj u z ∧ G.Adj w z)
    (hk : 2 ≤ k) (hn : k * (k - 1) / 2 + 2 ≤ n) :
    Erdos151.cliqueTransversalNumber G ≤ n - k := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hIR0 : c2_IndepRest G ∅ Finset.univ := by
    refine ⟨?_, Finset.disjoint_empty_left _, ?_⟩
    · intro x hx
      simp only [Finset.coe_empty, Set.mem_empty_iff_false] at hx
    · intro x hx
      simp only [Finset.notMem_empty] at hx
  have hcard : (m + 2) * (m + 1) / 2 + 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub] at hn
    exact hn
  obtain ⟨S, hS, hScard⟩ :=
    c2_exists_noBigMaxClique_allEdgesInTriangle G htri m ∅ Finset.univ hIR0 hcard
  simp only [Finset.card_empty, zero_add] at hScard
  exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G S hS hScard

lemma c2_sum_deg_subset_even {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Finset (Fin n)) :
    Even (∑ v ∈ R, (R.filter (fun u => G.Adj v u)).card) := by
  have hsplit : ∀ v ∈ R, (R.filter (fun u => G.Adj v u)).card =
      (R.filter (fun u => G.Adj v u ∧ v < u)).card +
      (R.filter (fun u => G.Adj v u ∧ u < v)).card := by
    intro v _
    have hdisj : Disjoint (R.filter (fun u => G.Adj v u ∧ v < u))
        (R.filter (fun u => G.Adj v u ∧ u < v)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact lt_asymm (Finset.mem_filter.mp hu1).2.2 (Finset.mem_filter.mp hu2).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨huR, hadj⟩
      rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
      · exact Or.inl ⟨huR, hadj, hlt⟩
      · exact Or.inr ⟨huR, hadj, hgt⟩
    · rintro (⟨huR, hadj, _⟩ | ⟨huR, hadj, _⟩) <;> exact ⟨huR, hadj⟩
  have hsymm : ∑ v ∈ R, (R.filter (fun u => G.Adj v u ∧ u < v)).card =
      ∑ v ∈ R, (R.filter (fun u => G.Adj v u ∧ v < u)).card := by
    have h1 : ∀ v ∈ R, (R.filter (fun u => G.Adj v u ∧ u < v)).card =
        ∑ u ∈ R, if G.Adj u v ∧ u < v then 1 else 0 := fun v _ => by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [G.adj_comm]
    have h2 : ∀ u ∈ R, (R.filter (fun v => G.Adj u v ∧ u < v)).card =
        ∑ v ∈ R, if G.Adj u v ∧ u < v then 1 else 0 := fun u _ => by
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
  refine ⟨∑ v ∈ R, (R.filter (fun u => G.Adj v u ∧ v < u)).card, ?_⟩
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsymm]

lemma c2_exists_deg_lt_on_subset {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Finset (Fin n)) (hmax : ∀ v ∈ R, (R.filter (fun u => G.Adj v u)).card ≤ d)
    (hodd : Odd (R.card * d)) :
    ∃ v ∈ R, (R.filter (fun u => G.Adj v u)).card < d := by
  by_contra hall
  have heq : ∀ v ∈ R, (R.filter (fun u => G.Adj v u)).card = d := by
    intro v hv
    have hle := hmax v hv
    have hge : d ≤ (R.filter (fun u => G.Adj v u)).card := by
      by_contra hlt
      exact hall ⟨v, hv, by omega⟩
    omega
  have hsum : ∑ v ∈ R, (R.filter (fun u => G.Adj v u)).card = R.card * d := by
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
  have heven := c2_sum_deg_subset_even G R
  rw [hsum] at heven
  rcases heven with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  omega

lemma c2_exists_noBigMaxClique_parity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ m (I R : Finset (Fin n)), c2_IndepRest G I R →
      (m + 2) * (m + 2) / 2 + 1 + (m + 2) % 2 ≤ R.card →
      ∃ S : Finset (Fin n), c1_NoBigMaxClique G S ∧ I.card + (m + 2) ≤ S.card := by
  intro m
  induction m with
  | zero =>
    intro I R hIR hR
    have h3 : 2 * (2 + 1) / 2 ≤ R.card := by omega
    exact c2_exists_noBigMaxClique_triangular G 2 I R hIR h3
  | succ m ih =>
    intro I R hIR hR
    set k := m + 2
    by_cases hdeg : ∃ v ∈ R, k + 1 ≤ (R.filter (fun u => G.Adj v u)).card
    · rcases hdeg with ⟨v, _hv, hdv⟩
      have hun := c2_noBigMaxClique_union_neighbor G I R hIR v
      exact ⟨I ∪ R.filter (fun u => G.Adj v u), hun.1, by omega⟩
    · have hmax : ∀ u ∈ R, (R.filter (fun x => G.Adj u x)).card ≤ k := by
        intro u hu
        by_contra hlt
        exact hdeg ⟨u, hu, by omega⟩
      have hRks : (k + 1) * (k + 1) / 2 + 1 + (k + 1) % 2 ≤ R.card := by
        have hk1 : m + 1 + 2 = k + 1 := by omega
        rw [hk1] at hR
        exact hR
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hsq0 : k * k = 2 * (2 * (t * t)) := by rw [ht]; ring
        have hsq1 : (k + 1) * (k + 1) = 2 * (2 * (t * t) + 2 * t) + 1 := by rw [ht]; ring
        have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
        rcases hRne with ⟨v, hv⟩
        have hdv := hmax v hv
        have hstep := c2_cliqueTransversal_delete_step G I R hIR v hv
        have hR' : k * k / 2 + 1 + k % 2 ≤
            (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card := by omega
        obtain ⟨S, hS, hScard⟩ := ih (insert v I) (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u))
          hstep.1 hR'
        exact ⟨S, hS, by omega⟩
      · have hsq0 : k * k = 2 * (2 * (t * t) + 2 * t) + 1 := by rw [ht]; ring
        have hsq1 : (k + 1) * (k + 1) = 2 * (2 * (t * t) + 4 * t + 2) := by rw [ht]; ring
        by_cases hgt : (k + 1) * (k + 1) / 2 + 2 + (k + 1) % 2 ≤ R.card
        · have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
          rcases hRne with ⟨v, hv⟩
          have hdv := hmax v hv
          have hstep := c2_cliqueTransversal_delete_step G I R hIR v hv
          have hR' : k * k / 2 + 1 + k % 2 ≤
              (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card := by omega
          obtain ⟨S, hS, hScard⟩ := ih (insert v I) (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u))
            hstep.1 hR'
          exact ⟨S, hS, by omega⟩
        · have hReq : R.card = 2 * (t * t + 2 * t + 1) + 1 := by omega
          have hodd : Odd (R.card * k) := by
            rw [hReq, ht]
            refine ⟨(t * t + 2 * t + 1) * (2 * t + 1) + t, ?_⟩
            ring
          obtain ⟨v, hv, hdv⟩ := c2_exists_deg_lt_on_subset G R hmax hodd
          have hstep := c2_cliqueTransversal_delete_step G I R hIR v hv
          have hR' : k * k / 2 + 1 + k % 2 ≤
              (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card := by omega
          obtain ⟨S, hS, hScard⟩ := ih (insert v I) (R.filter (fun u => u ≠ v ∧ ¬ G.Adj v u))
            hstep.1 hR'
          exact ⟨S, hS, by omega⟩

lemma c2_egt_parity_bound {n k : ℕ} (hk : 2 ≤ k) (hn : k * k / 2 + 1 + k % 2 ≤ n)
    (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n - k := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hIR0 : c2_IndepRest G ∅ Finset.univ := by
    refine ⟨?_, Finset.disjoint_empty_left _, ?_⟩
    · intro x hx
      simp only [Finset.coe_empty, Set.mem_empty_iff_false] at hx
    · intro x hx
      simp only [Finset.notMem_empty] at hx
  have hcard : (m + 2) * (m + 2) / 2 + 1 + (m + 2) % 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact hn
  obtain ⟨S, hS, hScard⟩ :=
    c2_exists_noBigMaxClique_parity G m ∅ Finset.univ hIR0 hcard
  simp only [Finset.card_empty, zero_add] at hScard
  exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G S hS hScard

lemma c2_indep_inter_edge_le_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (t : Finset V) (ht : G.IsIndepSet (t : Set V)) (u v : V) (huv : G.Adj u v) :
    (t ∩ ({u, v} : Finset V)).card ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ (t ∩ ({u, v} : Finset V)).card := by omega
  have hcard : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  have heq : t ∩ ({u, v} : Finset V) = ({u, v} : Finset V) :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hu : u ∈ t := by
    have hmem : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
    rw [← heq] at hmem
    exact (Finset.mem_inter.mp hmem).1
  have hv : v ∈ t := by
    have hmem : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    rw [← heq] at hmem
    exact (Finset.mem_inter.mp hmem).1
  exact ht hu hv (G.ne_of_adj huv) huv

lemma c2_indep_inter_C5_le_two {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (t : Finset V) (ht : G.IsIndepSet (t : Set V)) (v0 v1 v2 v3 v4 : V)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h40 : G.Adj v4 v0) :
    (t ∩ ({v0, v1, v2, v3, v4} : Finset V)).card ≤ 2 := by
  by_cases h0 : v0 ∈ t
  · have hsub : t ∩ ({v0, v1, v2, v3, v4} : Finset V) ⊆
        insert v0 (t ∩ ({v2, v3} : Finset V)) := by
      intro x hx
      have hxt : x ∈ t := (Finset.mem_inter.mp hx).1
      have hxs : x ∈ ({v0, v1, v2, v3, v4} : Finset V) := (Finset.mem_inter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter] at hxs ⊢
      rcases hxs with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (ht h0 hxt (G.ne_of_adj h01) h01).elim
      · exact Or.inr ⟨hxt, Or.inl rfl⟩
      · exact Or.inr ⟨hxt, Or.inr rfl⟩
      · exact (ht hxt h0 (G.ne_of_adj h40) h40).elim
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le v0 (t ∩ ({v2, v3} : Finset V))
    have h3 := c2_indep_inter_edge_le_one G t ht v2 v3 h23
    omega
  · have hsub : t ∩ ({v0, v1, v2, v3, v4} : Finset V) ⊆
        (t ∩ ({v1, v2} : Finset V)) ∪ (t ∩ ({v3, v4} : Finset V)) := by
      intro x hx
      have hxt : x ∈ t := (Finset.mem_inter.mp hx).1
      have hxs : x ∈ ({v0, v1, v2, v3, v4} : Finset V) := (Finset.mem_inter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_inter] at hxs ⊢
      rcases hxs with rfl | rfl | rfl | rfl | rfl
      · exact (h0 hxt).elim
      · exact Or.inl ⟨hxt, Or.inl rfl⟩
      · exact Or.inl ⟨hxt, Or.inr rfl⟩
      · exact Or.inr ⟨hxt, Or.inl rfl⟩
      · exact Or.inr ⟨hxt, Or.inr rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (t ∩ ({v1, v2} : Finset V)) (t ∩ ({v3, v4} : Finset V))
    have h3 := c2_indep_inter_edge_le_one G t ht v1 v2 h12
    have h4 := c2_indep_inter_edge_le_one G t ht v3 v4 h34
    omega

lemma c2_H_two_le : Erdos151.H 2 ≤ 1 := by
  classical
  have hcf : (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 := by
    intro s hs
    have h1 : s.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ s
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : s.card = 3 := hs.2
    omega
  obtain ⟨s, hs⟩ := c1_H_spec 2 (⊤ : SimpleGraph (Fin 2)) hcf
  have hle : s.card ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < s.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    exact hs.1 ha hb hab hab
  have h2 : s.card = Erdos151.H 2 := hs.2
  omega

def c2_C5 : SimpleGraph (Fin 5) where
  Adj a b := (b.val + 5 - a.val) % 5 = 1 ∨ (b.val + 5 - a.val) % 5 = 4
  symm := ⟨by intro a b h; omega⟩
  loopless := ⟨by intro a h; omega⟩

lemma c2_C5_cliqueFree_three : c2_C5.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 : c2_C5.Adj a b := hs.1 (by simp only [Finset.mem_coe, Finset.mem_insert, true_or])
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hab
  have h2 : c2_C5.Adj b c := hs.1
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true]) hbc
  have h3 : c2_C5.Adj a c := hs.1 (by simp only [Finset.mem_coe, Finset.mem_insert, true_or])
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true]) hac
  dsimp only [c2_C5] at h1 h2 h3
  omega

lemma c2_H_five_le : Erdos151.H 5 ≤ 2 := by
  classical
  obtain ⟨s, hs⟩ := c1_H_spec 5 c2_C5 c2_C5_cliqueFree_three
  have hcov : s ⊆ s ∩ ({0, 1, 2, 3, 4} : Finset (Fin 5)) := by
    intro x hx
    refine Finset.mem_inter.mpr ⟨hx, ?_⟩
    fin_cases x <;> decide
  have h1 := Finset.card_le_card hcov
  have h2 := c2_indep_inter_C5_le_two c2_C5 s hs.1 0 1 2 3 4
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    (Or.inl (by decide)) (Or.inl (by decide))
  have h3 : s.card = Erdos151.H 5 := hs.2
  omega

def c2_G8 : SimpleGraph (Fin 8) where
  Adj a b := (b.val + 8 - a.val) % 8 = 1 ∨ (b.val + 8 - a.val) % 8 = 4 ∨
    (b.val + 8 - a.val) % 8 = 7
  symm := ⟨by intro a b h; omega⟩
  loopless := ⟨by intro a h; omega⟩

lemma c2_G8_cliqueFree_three : c2_G8.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 : c2_G8.Adj a b := hs.1 (by simp only [Finset.mem_coe, Finset.mem_insert, true_or])
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hab
  have h2 : c2_G8.Adj b c := hs.1
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true]) hbc
  have h3 : c2_G8.Adj a c := hs.1 (by simp only [Finset.mem_coe, Finset.mem_insert, true_or])
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true]) hac
  dsimp only [c2_G8] at h1 h2 h3
  omega

lemma c2_H_eight_le : Erdos151.H 8 ≤ 3 := by
  classical
  obtain ⟨s, hs⟩ := c1_H_spec 8 c2_G8 c2_G8_cliqueFree_three
  by_contra hlt
  have h4 : 4 ≤ s.card := by rw [hs.2]; omega
  rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨a, ha⟩
  let shift : Fin 8 → Fin 8 := fun x => ⟨(x.val + 8 - a.val) % 8, Nat.mod_lt _ (by decide)⟩
  have hshift_inj : Function.Injective shift := by
    intro x y h
    have hv := congrArg Fin.val h
    dsimp only [shift] at hv
    exact Fin.ext (by omega)
  set t := s.image shift
  have htcard : t.card = s.card := Finset.card_image_of_injective s hshift_inj
  have htind : c2_G8.IsIndepSet (t : Set (Fin 8)) := by
    intro u hu v hv huv hadj
    simp only [Finset.mem_coe, t, Finset.mem_image] at hu hv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    have hadj' : c2_G8.Adj x y := by
      dsimp only [c2_G8, shift] at hadj ⊢
      omega
    exact hs.1 hx hy hxy hadj'
  have h0t : (0 : Fin 8) ∈ t := Finset.mem_image.mpr ⟨a, ha, Fin.ext (by dsimp only [shift]; omega)⟩
  have hcov : t.erase 0 ⊆ (t ∩ ({2, 3} : Finset (Fin 8))) ∪ (t ∩ ({5, 6} : Finset (Fin 8))) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hxt : x ∈ t := (Finset.mem_erase.mp hx).2
    have hnadj : ¬ c2_G8.Adj 0 x := htind h0t hxt hx0.symm
    fin_cases x
    · exact (hx0 rfl).elim
    · exact (hnadj (Or.inl (by decide))).elim
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
    · exact (hnadj (Or.inr (Or.inl (by decide)))).elim
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
    · exact (hnadj (Or.inr (Or.inr (by decide)))).elim
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le (t ∩ ({2, 3} : Finset (Fin 8))) (t ∩ ({5, 6} : Finset (Fin 8)))
  have h3 := c2_indep_inter_edge_le_one c2_G8 t htind 2 3 (Or.inl (by decide))
  have h4' := c2_indep_inter_edge_le_one c2_G8 t htind 5 6 (Or.inl (by decide))
  have hecard : (t.erase 0).card = s.card - 1 := by
    rw [Finset.card_erase_of_mem h0t, htcard]
  omega

def c2_C13 : SimpleGraph (Fin 13) where
  Adj a b := (b.val + 13 - a.val) % 13 = 1 ∨ (b.val + 13 - a.val) % 13 = 5 ∨
    (b.val + 13 - a.val) % 13 = 8 ∨ (b.val + 13 - a.val) % 13 = 12
  symm := ⟨by intro a b h; omega⟩
  loopless := ⟨by intro a h; omega⟩

lemma c2_C13_cliqueFree_three : c2_C13.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 : c2_C13.Adj a b := hs.1 (by simp only [Finset.mem_coe, Finset.mem_insert, true_or])
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) hab
  have h2 : c2_C13.Adj b c := hs.1
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true]) hbc
  have h3 : c2_C13.Adj a c := hs.1 (by simp only [Finset.mem_coe, Finset.mem_insert, true_or])
    (by simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, or_true]) hac
  dsimp only [c2_C13] at h1 h2 h3
  omega

lemma c2_H_thirteen_le : Erdos151.H 13 ≤ 4 := by
  classical
  obtain ⟨s, hs⟩ := c1_H_spec 13 c2_C13 c2_C13_cliqueFree_three
  by_contra hlt
  have h5 : 5 ≤ s.card := by rw [hs.2]; omega
  rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨a, ha⟩
  let shift : Fin 13 → Fin 13 := fun x => ⟨(x.val + 13 - a.val) % 13, Nat.mod_lt _ (by decide)⟩
  have hshift_inj : Function.Injective shift := by
    intro x y h
    have hv := congrArg Fin.val h
    dsimp only [shift] at hv
    exact Fin.ext (by omega)
  set t := s.image shift
  have htcard : t.card = s.card := Finset.card_image_of_injective s hshift_inj
  have htind : c2_C13.IsIndepSet (t : Set (Fin 13)) := by
    intro u hu v hv huv hadj
    simp only [Finset.mem_coe, t, Finset.mem_image] at hu hv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (by rw [h])
    have hadj' : c2_C13.Adj x y := by
      dsimp only [c2_C13, shift] at hadj ⊢
      omega
    exact hs.1 hx hy hxy hadj'
  have h0t : (0 : Fin 13) ∈ t := Finset.mem_image.mpr ⟨a, ha, Fin.ext (by dsimp only [shift]; omega)⟩
  have hecard : (t.erase 0).card = s.card - 1 := by
    rw [Finset.card_erase_of_mem h0t, htcard]
  by_cases h3t : (3 : Fin 13) ∈ t
  · have hcov : (t.erase 0).erase 3 ⊆
        (t ∩ ({6, 7} : Finset (Fin 13))) ∪ (t ∩ ({9, 10} : Finset (Fin 13))) := by
      intro x hx
      have hx3 : x ≠ 3 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxt : x ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      have hn0 : ¬ c2_C13.Adj 0 x := htind h0t hxt hx0.symm
      have hn3 : ¬ c2_C13.Adj 3 x := htind h3t hxt hx3.symm
      fin_cases x
      · exact (hx0 rfl).elim
      · exact (hn0 (Or.inl (by decide))).elim
      · exact (hn3 (Or.inr (Or.inr (Or.inr (by decide))))).elim
      · exact (hx3 rfl).elim
      · exact (hn3 (Or.inl (by decide))).elim
      · exact (hn0 (Or.inr (Or.inl (by decide)))).elim
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact (hn0 (Or.inr (Or.inr (Or.inl (by decide))))).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact (hn3 (Or.inr (Or.inr (Or.inl (by decide))))).elim
      · exact (hn0 (Or.inr (Or.inr (Or.inr (by decide))))).elim
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (t ∩ ({6, 7} : Finset (Fin 13))) (t ∩ ({9, 10} : Finset (Fin 13)))
    have h3 := c2_indep_inter_edge_le_one c2_C13 t htind 6 7 (Or.inl (by decide))
    have h4 := c2_indep_inter_edge_le_one c2_C13 t htind 9 10 (Or.inl (by decide))
    have h3mem : (3 : Fin 13) ∈ t.erase 0 := Finset.mem_erase.mpr ⟨by decide, h3t⟩
    have h5' := Finset.card_erase_of_mem h3mem
    omega
  · have hcov : t.erase 0 ⊆
        (t ∩ ({2, 7, 6, 11, 10} : Finset (Fin 13))) ∪ (t ∩ ({4, 9} : Finset (Fin 13))) := by
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hxt : x ∈ t := (Finset.mem_erase.mp hx).2
      have hn0 : ¬ c2_C13.Adj 0 x := htind h0t hxt hx0.symm
      fin_cases x
      · exact (hx0 rfl).elim
      · exact (hn0 (Or.inl (by decide))).elim
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact (h3t hxt).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact (hn0 (Or.inr (Or.inl (by decide)))).elim
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact (hn0 (Or.inr (Or.inr (Or.inl (by decide))))).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxt, by decide⟩)
      · exact (hn0 (Or.inr (Or.inr (Or.inr (by decide))))).elim
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (t ∩ ({2, 7, 6, 11, 10} : Finset (Fin 13)))
      (t ∩ ({4, 9} : Finset (Fin 13)))
    have h3 := c2_indep_inter_C5_le_two c2_C13 t htind 2 7 6 11 10
      (Or.inr (Or.inl (by decide))) (Or.inr (Or.inr (Or.inr (by decide))))
      (Or.inr (Or.inl (by decide))) (Or.inr (Or.inr (Or.inr (by decide))))
      (Or.inr (Or.inl (by decide)))
    have h4 := c2_indep_inter_edge_le_one c2_C13 t htind 4 9 (Or.inr (Or.inl (by decide)))
    omega

lemma c2_target_of_n_le_thirteen (n : ℕ) (hn : n ≤ 13) (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  by_cases h0 : n = 0
  · subst h0
    have hT := c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique G ∅
      (c1_noBigMaxClique_of_isIndepSet G ∅ (by
        intro x hx
        simp only [Finset.coe_empty, Set.mem_empty_iff_false] at hx))
    omega
  · by_cases h2 : n ≤ 2
    · have hH : Erdos151.H n ≤ 1 := le_trans (c1_H_mono h2) c2_H_two_le
      have h1 := c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G {⟨0, by omega⟩}
        (c1_noBigMaxClique_singleton G ⟨0, by omega⟩) (by simp only [Finset.card_singleton]; omega)
      omega
    · by_cases h5 : n ≤ 5
      · have hH : Erdos151.H n ≤ 2 := le_trans (c1_H_mono h5) c2_H_five_le
        have h1 := c2_egt_parity_bound (n := n) (k := 2) (by omega) (by omega) G
        omega
      · by_cases h8 : n ≤ 8
        · have hH : Erdos151.H n ≤ 3 := le_trans (c1_H_mono h8) c2_H_eight_le
          have h1 := c2_egt_parity_bound (n := n) (k := 3) (by omega) (by omega) G
          omega
        · have hH : Erdos151.H n ≤ 4 := le_trans (c1_H_mono hn) c2_H_thirteen_le
          have h1 := c2_egt_parity_bound (n := n) (k := 4) (by omega) (by omega) G
          omega

lemma c3_H_bddAbove (n : ℕ) :
    BddAbove {k | ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
  refine ⟨n, ?_⟩
  intro k hk
  obtain ⟨s, hs⟩ := hk (⊥ : SimpleGraph (Fin n)) (by
    intro t ht
    have h2 : 1 < t.card := by rw [ht.card_eq]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    exact ht.isClique hu hv huv)
  calc k = s.card := hs.card_eq.symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ s
    _ = n := Fintype.card_fin n

lemma c3_zero_mem_H_set (n : ℕ) :
    0 ∈ {k | ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
  intro G _
  refine ⟨∅, ?_, rfl⟩
  intro x hx
  simp only [Finset.coe_empty, Set.mem_empty_iff_false] at hx

lemma c3_exists_triangleFree_indep_le_H (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ Erdos151.H n := by
  have hnot : Erdos151.H n + 1 ∉
      {k | ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
    intro hmem
    have hle : Erdos151.H n + 1 ≤ Erdos151.H n := le_csSup (c3_H_bddAbove n) hmem
    omega
  simp only [Set.mem_setOf_eq, not_forall, not_exists] at hnot
  obtain ⟨G, hGcf, hGno⟩ := hnot
  refine ⟨G, hGcf, ?_⟩
  intro s hs
  by_contra hlt
  push_neg at hlt
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hlt
  refine hGno t ⟨?_, hcard⟩
  intro x hx y hy hxy
  exact hs (hts hx) (hts hy) hxy

lemma c3_exists_triangleFree_indep_le_H_clean (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ Erdos151.H n := by
  have hnot : Erdos151.H n + 1 ∉
      {k | ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
    intro hmem
    have hle : Erdos151.H n + 1 ≤ Erdos151.H n := le_csSup (c3_H_bddAbove n) hmem
    omega
  simp only [Set.mem_ofPred_eq, not_forall, not_exists] at hnot
  obtain ⟨G, hGcf, hGno⟩ := hnot
  refine ⟨G, hGcf, ?_⟩
  intro s hs
  by_contra hlt
  have hlt' : Erdos151.H n + 1 ≤ s.card := by omega
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hlt'
  refine hGno t ⟨?_, hcard⟩
  intro x hx y hy hxy
  exact hs (hts hx) (hts hy) hxy

lemma c3_isNClique_three_of_adj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    G.IsNClique 3 ({x, y, z} : Finset V) := by
  have hxy' : x ≠ y := G.ne_of_adj hxy
  have hxz' : x ≠ z := G.ne_of_adj hxz
  have hyz' : y ≠ z := G.ne_of_adj hyz
  refine ⟨?_, ?_⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact (hpq rfl).elim
    · exact hxy
    · exact hxz
    · exact hxy.symm
    · exact (hpq rfl).elim
    · exact hyz
    · exact hxz.symm
    · exact hyz.symm
    · exact (hpq rfl).elim
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, hyz', not_false_eq_true]
    · simp only [Finset.mem_insert, Finset.mem_singleton, hxy', hxz', or_self, not_false_eq_true]

def c3_OpenCoreProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    16 ≤ n → n ≠ 18 → ¬ G.CliqueFree 3 →
    (∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card < Erdos151.H n) →
    n < (Erdos151.H n) ^ 2 / 2 + 1 + (Erdos151.H n) % 2 →
    ∃ S : Finset (Fin n), Erdos151.H n ≤ S.card ∧ c1_NoBigMaxClique G S

lemma c3_exists_triangle_of_not_cliqueFree {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (h : ¬ G.CliqueFree 3) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  unfold SimpleGraph.CliqueFree at h
  push Not at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have ha : a ∈ ({a, b, c} : Finset V) := Finset.mem_insert_self a {b, c}
  have hb : b ∈ ({a, b, c} : Finset V) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})
  have hc : c ∈ ({a, b, c} : Finset V) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  exact ⟨a, b, c, ht.isClique ha hb hab, ht.isClique ha hc hac, ht.isClique hb hc hbc⟩

lemma c4_probe_defs {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : c1_NoBigMaxClique G S) : True := by
  dsimp [c1_NoBigMaxClique] at h
  trivial

lemma c4_H_mono {m n : ℕ} (hmn : m ≤ n) : Erdos151.H m ≤ Erdos151.H n := by
  unfold Erdos151.H
  apply csSup_le_csSup (c3_H_bddAbove n) ⟨0, c3_zero_mem_H_set m⟩
  intro k hk
  intro G hG
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have hG' : (G.comap emb).CliqueFree 3 := by
    intro s hs
    apply hG (s.map emb)
    refine ⟨?_, by simp [hs.card_eq]⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg emb h)
    exact hs.1 ha hb hab
  rcases hk (G.comap emb) hG' with ⟨s, hs⟩
  refine ⟨s.map emb, ?_, by simp [hs.card_eq]⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h => hxy (congrArg emb h)
  exact hs.1 ha hb hab

lemma c4_probe_2 {n : ℕ} (G : SimpleGraph (Fin n)) (I R : Finset (Fin n)) :
    c2_IndepRest G I R ↔
      (G.IsIndepSet (I : Set (Fin n)) ∧ Disjoint I R ∧ ∀ u ∈ I, ∀ v ∈ R, ¬ G.Adj u v) := by
  rfl

def c5_SafeRest {n : ℕ} (G : SimpleGraph (Fin n)) (S R : Finset (Fin n)) : Prop :=
  c1_NoBigMaxClique G S ∧ Disjoint S R ∧ ∀ u ∈ S, ∀ v ∈ R, ¬ G.Adj u v

lemma c5_target_of_complement_set_ge_H {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∃ S : Finset (Fin n), c1_NoBigMaxClique G S ∧ Erdos151.H n ≤ S.card) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  rcases h with ⟨S, hS, hcard⟩
  exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G S hS hcard

lemma c5_erdos151_camp1_complete :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ S : Finset (Fin n),
      c1_NoBigMaxClique G S ∧ Erdos151.H n ≤ S.card) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  intro h n G
  exact c5_target_of_complement_set_ge_H G (h n G)

lemma c5_noBigMaxClique_subset_nhd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (A : Finset (Fin n)) (hA : ∀ u ∈ A, G.Adj v u) :
    c1_NoBigMaxClique G A := by
  have hN := c1_noBigMaxClique_neighborFinset G v
  intro K hK hKA
  apply hN K hK
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hA u (hKA hu)⟩

lemma c5_safeRest_finish_nhd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S R : Finset (Fin n)} (hSR : c5_SafeRest G S R)
    (u : Fin n) :
    c1_NoBigMaxClique G (S ∪ R.filter (G.Adj u)) ∧
      (S ∪ R.filter (G.Adj u)).card = S.card + (R.filter (G.Adj u)).card := by
  rcases hSR with ⟨hS, hdisj, hnoedge⟩
  have hsub : R.filter (G.Adj u) ⊆ R := Finset.filter_subset _ _
  have hdisj' : Disjoint S (R.filter (G.Adj u)) := hdisj.mono_right hsub
  have hnoedge' : ∀ a ∈ S, ∀ b ∈ R.filter (G.Adj u), ¬ G.Adj a b := fun a ha b hb =>
    hnoedge a ha b (hsub hb)
  have hN : c1_NoBigMaxClique G (R.filter (G.Adj u)) :=
    c5_noBigMaxClique_subset_nhd G u (R.filter (G.Adj u)) (fun w hw => (Finset.mem_filter.mp hw).2)
  refine ⟨c1_noBigMaxClique_union_of_nonadj G S _ hdisj' hnoedge' hS hN, ?_⟩
  exact Finset.card_union_of_disjoint hdisj'

lemma c5_safeRest_finish_indep {n : ℕ} (G : SimpleGraph (Fin n))
    {S R I : Finset (Fin n)} (hSR : c5_SafeRest G S R)
    (hIR : I ⊆ R) (hI : G.IsIndepSet (I : Set (Fin n))) :
    c1_NoBigMaxClique G (S ∪ I) ∧ (S ∪ I).card = S.card + I.card := by
  rcases hSR with ⟨hS, hdisj, hnoedge⟩
  have hdisj' : Disjoint S I := hdisj.mono_right hIR
  have hnoedge' : ∀ a ∈ S, ∀ b ∈ I, ¬ G.Adj a b := fun a ha b hb => hnoedge a ha b (hIR hb)
  refine ⟨c1_noBigMaxClique_union_of_nonadj G S I hdisj' hnoedge' hS
      (c1_noBigMaxClique_of_isIndepSet G I hI), ?_⟩
  exact Finset.card_union_of_disjoint hdisj'

lemma c5_safeRest_insert_vertex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S R : Finset (Fin n)} (hSR : c5_SafeRest G S R)
    {v : Fin n} (hv : v ∈ R) :
    let S' := insert v S
    let R' := R.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
    c5_SafeRest G S' R' ∧ S'.card = S.card + 1 ∧
      R'.card + 1 + (R.filter (G.Adj v)).card = R.card := by
  rcases hSR with ⟨hS, hdisj, hnoedge⟩
  have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hv
  have hS' : c1_NoBigMaxClique G (insert v S) := by
    have heq : insert v S = S ∪ {v} := by rw [Finset.union_comm, Finset.singleton_union]
    rw [heq]
    exact c1_noBigMaxClique_union_of_nonadj G S {v}
      (Finset.disjoint_singleton_right.mpr hvS)
      (fun a ha b hb => by rw [Finset.mem_singleton.mp hb]; exact hnoedge a ha v hv)
      hS (c1_noBigMaxClique_singleton G v)
  have hdisj' : Disjoint (insert v S) (R.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)) := by
    rw [Finset.disjoint_insert_left]
    refine ⟨?_, hdisj.mono_right (Finset.filter_subset _ _)⟩
    simp only [Finset.mem_filter, ne_eq, not_true_eq_false, false_and, and_false, not_false_eq_true]
  have hnoedge' : ∀ a ∈ insert v S, ∀ b ∈ R.filter (fun w => w ≠ v ∧ ¬ G.Adj v w), ¬ G.Adj a b := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haS
    · exact (Finset.mem_filter.mp hb).2.2
    · exact hnoedge a haS b (Finset.mem_filter.mp hb).1
  refine ⟨⟨hS', hdisj', hnoedge'⟩, Finset.card_insert_of_notMem hvS, ?_⟩
  let A := insert v (R.filter (G.Adj v))
  have hA_sub : A ⊆ R := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hv
    · exact (Finset.mem_filter.mp hw').1
  have hv_notN : v ∉ R.filter (G.Adj v) := by
    simp only [Finset.mem_filter, not_and]
    intro _ h; exact G.ne_of_adj h rfl
  have hA_card : A.card = 1 + (R.filter (G.Adj v)).card := by
    rw [Finset.card_insert_of_notMem hv_notN]; omega
  have hR'_eq : R.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) = R \ A := by
    ext w
    simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or, not_and]
    tauto
  have h1 := Finset.card_sdiff_add_card_eq_card hA_sub
  rw [← hR'_eq] at h1
  omega

lemma c5_triangle_extraction_dichotomy_step {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S R : Finset (Fin n)} (hSR : c5_SafeRest G S R)
    {v x y : Fin n} (_hv : v ∈ R) (hx : x ∈ R) (hy : y ∈ R)
    (hxy : G.Adj x y) (hxv : G.Adj x v) (hyv : G.Adj y v) :
    let S' := S ∪ {x, y}
    let R' := R.filter (fun w => w ≠ x ∧ w ≠ y ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w)
    c5_SafeRest G S' R' ∧ S'.card = S.card + 2 ∧
    R'.card + (R.filter (G.Adj x)).card + (R.filter (G.Adj y)).card =
      R.card + (R.filter (fun w => G.Adj x w ∧ G.Adj y w)).card := by
  rcases hSR with ⟨hS, hdisj, hnoedge⟩
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hpair_sub : ({x, y} : Finset (Fin n)) ⊆ R := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hx
    · rw [Finset.mem_singleton.mp hw']; exact hy
  have hpair_nb : c1_NoBigMaxClique G ({x, y} : Finset (Fin n)) := by
    refine c5_noBigMaxClique_subset_nhd G v {x, y} ?_
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hxv.symm
    · rw [Finset.mem_singleton.mp hw']; exact hyv.symm
  have hdisj_pair : Disjoint S {x, y} := hdisj.mono_right hpair_sub
  have hnoedge_pair : ∀ a ∈ S, ∀ b ∈ ({x, y} : Finset (Fin n)), ¬ G.Adj a b := fun a ha b hb =>
    hnoedge a ha b (hpair_sub hb)
  have hS' : c1_NoBigMaxClique G (S ∪ {x, y}) :=
    c1_noBigMaxClique_union_of_nonadj G S {x, y} hdisj_pair hnoedge_pair hS hpair_nb
  let R' := R.filter (fun w => w ≠ x ∧ w ≠ y ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w)
  have hdisj' : Disjoint (S ∪ {x, y}) R' := by
    rw [Finset.disjoint_union_left]
    refine ⟨hdisj.mono_right (Finset.filter_subset _ _), ?_⟩
    rw [Finset.disjoint_left]
    intro w hw hw'
    have hwf := (Finset.mem_filter.mp hw').2
    rcases Finset.mem_insert.mp hw with rfl | hw1
    · exact hwf.1 rfl
    · exact hwf.2.1 (Finset.mem_singleton.mp hw1)
  have hnoedge' : ∀ a ∈ S ∪ {x, y}, ∀ b ∈ R', ¬ G.Adj a b := by
    intro a ha b hb
    have hbf := Finset.mem_filter.mp hb
    rcases Finset.mem_union.mp ha with haS | haP
    · exact hnoedge a haS b hbf.1
    · rcases Finset.mem_insert.mp haP with rfl | ha1
      · exact hbf.2.2.2.1
      · rw [Finset.mem_singleton.mp ha1]; exact hbf.2.2.2.2
  have hScard : (S ∪ {x, y}).card = S.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_pair, Finset.card_pair hxy_ne]
  refine ⟨⟨hS', hdisj', hnoedge'⟩, hScard, ?_⟩
  let A := insert x (R.filter (G.Adj x))
  let B := insert y (R.filter (G.Adj y))
  have hA_sub : A ⊆ R := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hx
    · exact (Finset.mem_filter.mp hw').1
  have hB_sub : B ⊆ R := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hy
    · exact (Finset.mem_filter.mp hw').1
  have hAB_sub : A ∪ B ⊆ R := Finset.union_subset hA_sub hB_sub
  have hx_not : x ∉ R.filter (G.Adj x) := by
    simp only [Finset.mem_filter, not_and]; intro _ h; exact G.ne_of_adj h rfl
  have hy_not : y ∉ R.filter (G.Adj y) := by
    simp only [Finset.mem_filter, not_and]; intro _ h; exact G.ne_of_adj h rfl
  have hA_card : A.card = (R.filter (G.Adj x)).card + 1 := Finset.card_insert_of_notMem hx_not
  have hB_card : B.card = (R.filter (G.Adj y)).card + 1 := Finset.card_insert_of_notMem hy_not
  have hR'_eq : R' = R \ (A ∪ B) := by
    ext w
    simp only [R', A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_insert, not_or, not_and]
    tauto
  have hInter_eq : A ∩ B = {x, y} ∪ R.filter (fun w => G.Adj x w ∧ G.Adj y w) := by
    ext w
    simp only [A, B, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ⟨rfl | ⟨hwR, hxw⟩, rfl | ⟨_, hyw⟩⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hwR, hxw, hyw⟩
    · rintro ((rfl | rfl) | ⟨hwR, hxw, hyw⟩)
      · exact ⟨Or.inl rfl, Or.inr ⟨hx, hxy.symm⟩⟩
      · exact ⟨Or.inr ⟨hy, hxy⟩, Or.inl rfl⟩
      · exact ⟨Or.inr ⟨hwR, hxw⟩, Or.inr ⟨hwR, hyw⟩⟩
  have hInter_disj : Disjoint ({x, y} : Finset (Fin n)) (R.filter (fun w => G.Adj x w ∧ G.Adj y w)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    have hwf := (Finset.mem_filter.mp hw').2
    rcases Finset.mem_insert.mp hw with rfl | hw1
    · exact G.ne_of_adj hwf.1 rfl
    · rw [Finset.mem_singleton.mp hw1] at hwf; exact G.ne_of_adj hwf.2 rfl
  have hInter_card : (A ∩ B).card = 2 + (R.filter (fun w => G.Adj x w ∧ G.Adj y w)).card := by
    rw [hInter_eq, Finset.card_union_of_disjoint hInter_disj, Finset.card_pair hxy_ne]
  have h1 := Finset.card_sdiff_add_card_eq_card hAB_sub
  have h2 := Finset.card_union_add_card_inter A B
  rw [← hR'_eq] at h1
  rw [hA_card, hB_card, hInter_card] at h2
  dsimp only [R'] at h1
  omega

lemma c5_safeRest_greedy_extend {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (S R : Finset (Fin n)), c5_SafeRest G S R → k * (k + 1) / 2 ≤ R.card →
      ∃ S' : Finset (Fin n), c1_NoBigMaxClique G S' ∧ S.card + k ≤ S'.card := by
  intro k
  induction k with
  | zero =>
    intro S R hSR _
    exact ⟨S, hSR.1, by omega⟩
  | succ k ih =>
    intro S R hSR hR
    by_cases hbig : ∃ u ∈ R, k + 1 ≤ (R.filter (G.Adj u)).card
    · rcases hbig with ⟨u, _hu, hdeg⟩
      rcases c5_safeRest_finish_nhd G hSR u with ⟨hnb, hcard⟩
      exact ⟨S ∪ R.filter (G.Adj u), hnb, by omega⟩
    · push_neg at hbig
      have hpos : 0 < R.card := by
        have : 1 ≤ (k + 1) * (k + 1 + 1) / 2 := by
          rw [c1_tri_succ]
          omega
        omega
      rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
      have hv_deg : (R.filter (G.Adj v)).card ≤ k := Nat.lt_succ_iff.mp (hbig v hv)
      rcases c5_safeRest_insert_vertex G hSR hv with ⟨hSR', hScard', hRcard'⟩
      have hR' : k * (k + 1) / 2 ≤ (R.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)).card := by
        have htri := c1_tri_succ k
        omega
      rcases ih (insert v S) (R.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)) hSR' hR' with ⟨S', hS', hcard'⟩
      exact ⟨S', hS', by omega⟩

lemma c6_H_one_le : Erdos151.H 1 ≤ 1 := by
  change sSup {r | ∀ (G : SimpleGraph (Fin 1)), G.CliqueFree 3 → ∃ s, G.IsNIndepSet r s} ≤ 1
  apply csSup_le ⟨0, c3_zero_mem_H_set 1⟩
  intro r hr
  obtain ⟨s, hs⟩ := hr ⊥ (by
    intro t ht
    have hcard : t.card ≤ 1 := by
      have := Finset.card_le_univ t
      simpa using this
    have := ht.2
    omega)
  calc r = s.card := hs.2.symm
    _ ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ s
    _ = 1 := by simp

def c6_clearedGraph {V : Type*} (G : SimpleGraph V) (z : V → Option V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ∃ w, z u = some w ∧ z v = some w
  symm := ⟨fun _ _ h => ⟨by rw [G.adj_comm]; exact h.1, fun ⟨w, h1, h2⟩ => h.2 ⟨w, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

lemma c6_witnessPartition_noBigMaxClique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Z : Finset V) (z : V → Option V)
    (hz_mem : ∀ u w, z u = some w → w ∈ Z)
    (hz_adj : ∀ u w, z u = some w → G.Adj u w)
    (S : Finset V) (hdisj : Disjoint S Z)
    (hI : (c6_clearedGraph G z).IsIndepSet (S : Set V)) :
    c1_NoBigMaxClique G S := by
  intro K hK hKS
  obtain ⟨hK_max, hK_card⟩ := hK
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
  have hadj_uv : G.Adj u v := hK_max.1 hu hv huv
  have hnot_cleared : ¬ (c6_clearedGraph G z).Adj u v :=
    hI (hKS hu) (hKS hv) huv
  have hw_ex : ∃ w, z u = some w ∧ z v = some w := by
    by_contra hno
    exact hnot_cleared ⟨hadj_uv, hno⟩
  obtain ⟨w, hzu, hzv⟩ := hw_ex
  have hwZ : w ∈ Z := hz_mem u w hzu
  have hw_not_S : w ∉ S := Finset.disjoint_right.mp hdisj hwZ
  have hw_not_K : w ∉ K := fun h => hw_not_S (hKS h)
  have hK_ins : G.IsClique (insert w K : Finset V) := by
    rw [Finset.coe_insert]
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd rfl hab
      · by_cases hbu : b = u
        · subst hbu; rw [G.adj_comm]; exact hz_adj b a hzu
        · have hadj_ub : G.Adj u b := hK_max.1 hu hb (Ne.symm hbu)
          have hnc : ¬ (c6_clearedGraph G z).Adj u b := hI (hKS hu) (hKS hb) (Ne.symm hbu)
          have : ∃ w', z u = some w' ∧ z b = some w' := by
            by_contra hno; exact hnc ⟨hadj_ub, hno⟩
          obtain ⟨w', hzu', hzb'⟩ := this
          have hww' : a = w' := Option.some.inj (hzu.symm.trans hzu')
          subst hww'
          rw [G.adj_comm]; exact hz_adj b a hzb'
    · rcases hb with rfl | hb
      · by_cases hau : a = u
        · subst hau; exact hz_adj a b hzu
        · have hadj_ua : G.Adj u a := hK_max.1 hu ha (Ne.symm hau)
          have hnc : ¬ (c6_clearedGraph G z).Adj u a := hI (hKS hu) (hKS ha) (Ne.symm hau)
          have : ∃ w', z u = some w' ∧ z a = some w' := by
            by_contra hno; exact hnc ⟨hadj_ua, hno⟩
          obtain ⟨w', hzu', hza'⟩ := this
          have hww' : b = w' := Option.some.inj (hzu.symm.trans hzu')
          subst hww'
          exact hz_adj a b hza'
      · exact hK_max.1 ha hb hab
  have hsub : insert w K ⊆ K := hK_max.2 hK_ins (Finset.subset_insert w K)
  exact hw_not_K (hsub (Finset.mem_insert_self w K))

lemma c6_safeRest_extend_parity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S R : Finset (Fin n)} (hSR : c5_SafeRest G S R) (m : ℕ)
    (hR : (m + 2) * (m + 2) / 2 + 1 + (m + 2) % 2 ≤ R.card) :
    ∃ S' : Finset (Fin n), c1_NoBigMaxClique G S' ∧ S.card + (m + 2) ≤ S'.card := by
  classical
  let e : R ≃ Fin R.card := R.equivFin
  let f : Fin R.card ↪ Fin n := ⟨fun i => (e.symm i).1, fun i j hij => by
    apply e.symm.injective
    exact Subtype.ext hij⟩
  have hf_mem : ∀ i : Fin R.card, f i ∈ R := fun i => (e.symm i).2
  let GR : SimpleGraph (Fin R.card) := G.comap f
  have hIR : c2_IndepRest GR ∅ Finset.univ := by
    rw [c4_probe_2]
    refine ⟨by simp [SimpleGraph.IsIndepSet], Finset.disjoint_empty_left _, by simp⟩
  have hR' : (m + 2) * (m + 2) / 2 + 1 + (m + 2) % 2 ≤ (Finset.univ : Finset (Fin R.card)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hR
  obtain ⟨T, hT_nbmc, hT_card⟩ := c2_exists_noBigMaxClique_parity GR m ∅ Finset.univ hIR hR'
  simp only [Finset.card_empty, zero_add] at hT_card
  have hTf_sub : T.map f ⊆ R := by
    intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact hf_mem i
  have hTf_nbmc : c1_NoBigMaxClique G (T.map f) := c1_noBigMaxClique_map G f T hT_nbmc
  have hdisj : Disjoint S (T.map f) := Disjoint.mono_right hTf_sub hSR.2.1
  have hnoedge : ∀ a ∈ S, ∀ b ∈ T.map f, ¬ G.Adj a b := fun a ha b hb => hSR.2.2 a ha b (hTf_sub hb)
  refine ⟨S ∪ T.map f, c1_noBigMaxClique_union_of_nonadj G S (T.map f) hdisj hnoedge hSR.1 hTf_nbmc, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
  omega

noncomputable def c7_lam : ℕ → ℝ
  | 0 => 0
  | j + 1 => (1 / 2 : ℝ) ^ (6 - j)

noncomputable def c7_ratShearer (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7,
    (1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1))) / (1 + c7_lam (j + 1) * t)

noncomputable def c7_ratShearerDeriv (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7,
    (1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1))) *
      (-(c7_lam (j + 1)) / (1 + c7_lam (j + 1) * t) ^ 2)

lemma c7_lam_nonneg (j : ℕ) : 0 ≤ c7_lam j := by
  cases j with
  | zero => simp only [c7_lam, le_refl]
  | succ k => simp only [c7_lam]; positivity

lemma c7_lam_mono_lt7 {j : ℕ} (hj : j < 7) : c7_lam j ≤ c7_lam (j + 1) := by
  interval_cases j <;> simp only [c7_lam] <;> norm_num

lemma c7_weight_nonneg {j : ℕ} (hj : j < 7) :
    0 ≤ 1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1)) := by
  have ha : 0 ≤ c7_lam j := c7_lam_nonneg j
  have hL : c7_lam j ≤ c7_lam (j + 1) := c7_lam_mono_lt7 hj
  have h1 : (0 : ℝ) < 1 + c7_lam j := by linarith
  have h2 : 1 + c7_lam j ≤ 1 + c7_lam (j + 1) := by linarith
  have hdiv : 1 / (1 + c7_lam (j + 1)) ≤ 1 / (1 + c7_lam j) :=
    one_div_le_one_div_of_le h1 h2
  linarith

lemma c7_ratShearer_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ c7_ratShearer t := by
  unfold c7_ratShearer
  apply Finset.sum_nonneg
  intro j hj
  have hj7 : j < 7 := Finset.mem_range.mp hj
  have hw : 0 ≤ 1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1)) := c7_weight_nonneg hj7
  have hL : 0 ≤ c7_lam (j + 1) := c7_lam_nonneg (j + 1)
  have hd : 0 < 1 + c7_lam (j + 1) * t := by nlinarith
  exact div_nonneg hw hd.le

lemma c7_ratShearerDeriv_nonpos {t : ℝ} (ht : 0 ≤ t) : c7_ratShearerDeriv t ≤ 0 := by
  unfold c7_ratShearerDeriv
  apply Finset.sum_nonpos
  intro j hj
  have hj7 : j < 7 := Finset.mem_range.mp hj
  have hw : 0 ≤ 1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1)) := c7_weight_nonneg hj7
  have hL : 0 ≤ c7_lam (j + 1) := c7_lam_nonneg (j + 1)
  have hneg : -(c7_lam (j + 1)) / (1 + c7_lam (j + 1) * t) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos hw hneg

lemma c7_ratShearer_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    c7_ratShearer y ≤ c7_ratShearer x := by
  unfold c7_ratShearer
  apply Finset.sum_le_sum
  intro j hj
  have hj7 : j < 7 := Finset.mem_range.mp hj
  have hw : 0 ≤ 1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1)) := c7_weight_nonneg hj7
  have hL : 0 ≤ c7_lam (j + 1) := c7_lam_nonneg (j + 1)
  have hdx : 0 < 1 + c7_lam (j + 1) * x := by nlinarith
  have hdle : 1 + c7_lam (j + 1) * x ≤ 1 + c7_lam (j + 1) * y := by nlinarith
  exact div_le_div_of_nonneg_left hw hdx hdle

lemma c7_ratShearer_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c7_ratShearer x + c7_ratShearerDeriv x * (y - x) ≤ c7_ratShearer y := by
  unfold c7_ratShearer c7_ratShearerDeriv
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hj7 : j < 7 := Finset.mem_range.mp hj
  have hw : 0 ≤ 1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1)) := c7_weight_nonneg hj7
  have hL : 0 ≤ c7_lam (j + 1) := c7_lam_nonneg (j + 1)
  set L := c7_lam (j + 1)
  have hdx : 0 < 1 + L * x := by nlinarith
  have hdy : 0 < 1 + L * y := by nlinarith
  have hterm :
      1 / (1 + L * x) + (-L / (1 + L * x) ^ 2) * (y - x) ≤ 1 / (1 + L * y) := by
    have hdiff :
        1 / (1 + L * y) - (1 / (1 + L * x) + (-L / (1 + L * x) ^ 2) * (y - x)) =
          L ^ 2 * (y - x) ^ 2 / ((1 + L * y) * (1 + L * x) ^ 2) := by
      field_simp
      ring
    have hnn : 0 ≤ L ^ 2 * (y - x) ^ 2 / ((1 + L * y) * (1 + L * x) ^ 2) := by
      positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left hterm hw
  have h1 :
      (1 / (1 + c7_lam j) - 1 / (1 + L)) * (1 / (1 + L * x) + (-L / (1 + L * x) ^ 2) * (y - x)) =
        (1 / (1 + c7_lam j) - 1 / (1 + L)) / (1 + L * x) +
          (1 / (1 + c7_lam j) - 1 / (1 + L)) * (-L / (1 + L * x) ^ 2) * (y - x) := by
    ring
  have h2 :
      (1 / (1 + c7_lam j) - 1 / (1 + L)) * (1 / (1 + L * y)) =
        (1 / (1 + c7_lam j) - 1 / (1 + L)) / (1 + L * y) := by
    ring
  linarith

lemma c7_ratShearer_ode {t : ℝ} (ht : 0 ≤ t) :
    (t + 1) * c7_ratShearer t + t * (t - 1) * c7_ratShearerDeriv t ≤ 1 := by
  unfold c7_ratShearer c7_ratShearerDeriv
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hstep :
      ∑ j ∈ Finset.range 7,
        ((t + 1) * ((1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1))) / (1 + c7_lam (j + 1) * t)) +
          t * (t - 1) * ((1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1))) *
            (-(c7_lam (j + 1)) / (1 + c7_lam (j + 1) * t) ^ 2))) ≤
      ∑ j ∈ Finset.range 7,
        (1 / ((1 + c7_lam j) * (1 + c7_lam j * t)) -
          1 / ((1 + c7_lam (j + 1)) * (1 + c7_lam (j + 1) * t))) := by
    apply Finset.sum_le_sum
    intro j _
    set a := c7_lam j
    set L := c7_lam (j + 1)
    have ha : 0 ≤ a := c7_lam_nonneg j
    have hL : 0 ≤ L := c7_lam_nonneg (j + 1)
    have h1a : (0 : ℝ) < 1 + a := by linarith
    have h1L : (0 : ℝ) < 1 + L := by linarith
    have h1at : (0 : ℝ) < 1 + a * t := by nlinarith
    have h1Lt : (0 : ℝ) < 1 + L * t := by nlinarith
    have hdiff :
        (1 / ((1 + a) * (1 + a * t)) - 1 / ((1 + L) * (1 + L * t))) -
          ((t + 1) * ((1 / (1 + a) - 1 / (1 + L)) / (1 + L * t)) +
            t * (t - 1) * ((1 / (1 + a) - 1 / (1 + L)) * (-L / (1 + L * t) ^ 2))) =
          (L - a) ^ 2 * t ^ 2 / ((1 + a) * (1 + a * t) * (1 + L * t) ^ 2) := by
      field_simp
      ring
    have hnn : 0 ≤ (L - a) ^ 2 * t ^ 2 / ((1 + a) * (1 + a * t) * (1 + L * t) ^ 2) := by
      positivity
    linarith
  have htel :
      ∑ j ∈ Finset.range 7,
        (1 / ((1 + c7_lam j) * (1 + c7_lam j * t)) -
          1 / ((1 + c7_lam (j + 1)) * (1 + c7_lam (j + 1) * t))) =
        1 / ((1 + c7_lam 0) * (1 + c7_lam 0 * t)) -
          1 / ((1 + c7_lam 7) * (1 + c7_lam 7 * t)) := by
    exact Finset.sum_range_sub' (fun k => 1 / ((1 + c7_lam k) * (1 + c7_lam k * t))) 7
  rw [htel] at hstep
  have h0 : c7_lam 0 = 0 := rfl
  have h7 : c7_lam 7 = 1 := by simp only [c7_lam]; norm_num
  rw [h0, h7] at hstep
  have h1 : (1 : ℝ) / ((1 + 0) * (1 + 0 * t)) = 1 := by ring
  rw [h1] at hstep
  have hpos : (0 : ℝ) ≤ 1 / ((1 + 1) * (1 + 1 * t)) := by positivity
  linarith

lemma c7_ratShearer_at_128 : (5 / 2 : ℝ) ≤ 128 * c7_ratShearer 128 := by
  simp only [c7_ratShearer, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c7_lam]
  norm_num

def c7_twoE {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) : ℕ :=
  ∑ x ∈ B, (B.filter (G.Adj x)).card

lemma c7_twoE_delete_closed_nhd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) {v : Fin n} (hv : v ∈ A) :
    let N := A.filter (G.Adj v)
    let Av := A.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)
    c7_twoE G A + c7_twoE G N =
      c7_twoE G Av + 2 * ∑ u ∈ N, (A.filter (G.Adj u)).card := by
  intro N Av
  unfold c7_twoE
  have hA_eq : A = insert v (N ∪ Av) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, N, Av, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · by_cases hadj : G.Adj v x
        · exact Or.inr (Or.inl ⟨hx, hadj⟩)
        · exact Or.inr (Or.inr ⟨hx, hxv, hadj⟩)
    · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _, _⟩)
      · exact hv
      · exact hx
      · exact hx
  have hv_not_mem : v ∉ N ∪ Av := by
    simp only [Finset.mem_union, N, Av, Finset.mem_filter, not_or]
    exact ⟨fun h => G.loopless.irrefl v h.2, fun h => h.2.1 rfl⟩
  have hdisj_NAv : Disjoint N Av := by
    rw [Finset.disjoint_left]
    intro x hxN hxAv
    exact (Finset.mem_filter.mp hxAv).2.2 (Finset.mem_filter.mp hxN).2
  have hdeg_split : ∀ x : Fin n,
      (A.filter (G.Adj x)).card =
        (if G.Adj x v then 1 else 0) + (N.filter (G.Adj x)).card + (Av.filter (G.Adj x)).card := by
    intro x
    have hfilt : A.filter (G.Adj x) =
        (({v} : Finset (Fin n)).filter (G.Adj x)) ∪ (N.filter (G.Adj x) ∪ Av.filter (G.Adj x)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, N, Av]
      constructor
      · rintro ⟨hyA, hxy⟩
        by_cases hyv : y = v
        · exact Or.inl ⟨hyv, hxy⟩
        · by_cases hvy : G.Adj v y
          · exact Or.inr (Or.inl ⟨⟨hyA, hvy⟩, hxy⟩)
          · exact Or.inr (Or.inr ⟨⟨hyA, hyv, hvy⟩, hxy⟩)
      · rintro (⟨rfl, hxy⟩ | ⟨⟨hyA, _⟩, hxy⟩ | ⟨⟨hyA, _, _⟩, hxy⟩)
        · exact ⟨hv, hxy⟩
        · exact ⟨hyA, hxy⟩
        · exact ⟨hyA, hxy⟩
    have hd1 : Disjoint (({v} : Finset (Fin n)).filter (G.Adj x)) (N.filter (G.Adj x) ∪ Av.filter (G.Adj x)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyv : y = v := Finset.mem_singleton.mp (Finset.mem_filter.mp hy1).1
      subst hyv
      simp only [Finset.mem_union, Finset.mem_filter] at hy2
      rcases hy2 with ⟨hyN, _⟩ | ⟨hyAv, _⟩
      · exact hv_not_mem (Finset.mem_union_left _ hyN)
      · exact hv_not_mem (Finset.mem_union_right _ hyAv)
    have hd2 : Disjoint (N.filter (G.Adj x)) (Av.filter (G.Adj x)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_NAv
    rw [hfilt, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    have hsing : (({v} : Finset (Fin n)).filter (G.Adj x)).card = if G.Adj x v then 1 else 0 := by
      by_cases h : G.Adj x v
      · simp only [Finset.filter_singleton, h, ↓reduceIte, Finset.card_singleton]
      · simp only [Finset.filter_singleton, h, ↓reduceIte, Finset.card_empty]
    rw [hsing, Nat.add_assoc]
  have hsumA : ∑ x ∈ A, (A.filter (G.Adj x)).card =
      N.card + ∑ u ∈ N, (A.filter (G.Adj u)).card + ∑ x ∈ Av, (A.filter (G.Adj x)).card := by
    have hstep : ∑ x ∈ A, (A.filter (G.Adj x)).card =
        ∑ x ∈ insert v (N ∪ Av), (A.filter (G.Adj x)).card :=
      Finset.sum_congr hA_eq (fun _ _ => rfl)
    rw [hstep, Finset.sum_insert hv_not_mem, Finset.sum_union hdisj_NAv]
    have hNcard : (A.filter (G.Adj v)).card = N.card := rfl
    omega
  have hsumAv : ∑ x ∈ Av, (A.filter (G.Adj x)).card =
      ∑ x ∈ Av, (N.filter (G.Adj x)).card + ∑ x ∈ Av, (Av.filter (G.Adj x)).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hxv : ¬ G.Adj x v := fun h => (Finset.mem_filter.mp hx).2.2 ((G.adj_comm x v).mp h)
    rw [hdeg_split x]
    simp only [hxv, ↓reduceIte, Nat.zero_add]
  have hsumN : ∑ u ∈ N, (A.filter (G.Adj u)).card =
      N.card + ∑ u ∈ N, (N.filter (G.Adj u)).card + ∑ u ∈ N, (Av.filter (G.Adj u)).card := by
    have h1 : ∑ u ∈ N, (A.filter (G.Adj u)).card =
        ∑ u ∈ N, (1 + (N.filter (G.Adj u)).card + (Av.filter (G.Adj u)).card) := by
      apply Finset.sum_congr rfl
      intro u hu
      have huv : G.Adj u v := (G.adj_comm v u).mp (Finset.mem_filter.mp hu).2
      rw [hdeg_split u]
      simp only [huv, ↓reduceIte]
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hcross : ∑ x ∈ Av, (N.filter (G.Adj x)).card = ∑ u ∈ N, (Av.filter (G.Adj u)).card := by
    have hL : ∑ x ∈ Av, (N.filter (G.Adj x)).card =
        ∑ x ∈ Av, ∑ u ∈ N, if G.Adj x u then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_filter]
    have hR : ∑ u ∈ N, (Av.filter (G.Adj u)).card =
        ∑ u ∈ N, ∑ x ∈ Av, if G.Adj u x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_filter]
    rw [hL, hR, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : G.Adj x u
    · have h' : G.Adj u x := (G.adj_comm x u).mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ G.Adj u x := fun h' => h ((G.adj_comm u x).mp h')
      simp only [h, h', ↓reduceIte]
  omega

lemma c7_sum_nhd_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) :
    ∑ v ∈ A, ∑ u ∈ A.filter (G.Adj v), (A.filter (G.Adj u)).card =
      ∑ u ∈ A, (A.filter (G.Adj u)).card * (A.filter (G.Adj u)).card := by
  have h1 : ∀ v ∈ A, ∑ u ∈ A.filter (G.Adj v), (A.filter (G.Adj u)).card =
      ∑ u ∈ A, if G.Adj v u then (A.filter (G.Adj u)).card else 0 := by
    intro v _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  have h2 : ∑ v ∈ A, (if G.Adj v u then (A.filter (G.Adj u)).card else 0) =
      ∑ v ∈ A, (if G.Adj u v then (A.filter (G.Adj u)).card else 0) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj v u
    · have h' : G.Adj u v := (G.adj_comm v u).mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ G.Adj u v := fun h' => h ((G.adj_comm u v).mp h')
      simp only [h, h', ↓reduceIte]
  rw [h2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

lemma c7_mul_ratShearer_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * c7_ratShearer x ≤ y * c7_ratShearer y := by
  unfold c7_ratShearer
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj7 : j < 7 := Finset.mem_range.mp hj
  have hw : 0 ≤ 1 / (1 + c7_lam j) - 1 / (1 + c7_lam (j + 1)) := c7_weight_nonneg hj7
  have hL : 0 ≤ c7_lam (j + 1) := c7_lam_nonneg (j + 1)
  set L := c7_lam (j + 1)
  have hdx : 0 < 1 + L * x := by nlinarith
  have hdy : 0 < 1 + L * y := by nlinarith
  have hstep : x / (1 + L * x) ≤ y / (1 + L * y) := by
    rw [div_le_div_iff₀ hdx hdy]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hstep hw
  have h1 : (1 / (1 + c7_lam j) - 1 / (1 + L)) * (x / (1 + L * x)) =
      x * ((1 / (1 + c7_lam j) - 1 / (1 + L)) / (1 + L * x)) := by ring
  have h2 : (1 / (1 + c7_lam j) - 1 / (1 + L)) * (y / (1 + L * y)) =
      y * ((1 / (1 + c7_lam j) - 1 / (1 + L)) / (1 + L * y)) := by ring
  linarith

lemma _u_twoE {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Finset (Fin n)) :
    c7_twoE G B = ∑ u ∈ B, (B.filter (G.Adj u)).card := rfl

lemma _u_safeRest {n : ℕ} (G : SimpleGraph (Fin n)) (S R : Finset (Fin n)) :
    c5_SafeRest G S R = (c1_NoBigMaxClique G S ∧ Disjoint S R ∧ ∀ s ∈ S, ∀ r ∈ R, ¬ G.Adj s r) := rfl

lemma c8_H_add_le (m k : ℕ) : Erdos151.H (m + k) ≤ Erdos151.H m + Erdos151.H k := by
  obtain ⟨G₁, hG₁_tf, hG₁_ind⟩ := c3_exists_triangleFree_indep_le_H_clean m
  obtain ⟨G₂, hG₂_tf, hG₂_ind⟩ := c3_exists_triangleFree_indep_le_H_clean k
  let e : Fin (m + k) ≃ Fin m ⊕ Fin k := finSumFinEquiv.symm
  let G : SimpleGraph (Fin (m + k)) :=
    { Adj := fun u v =>
        match e u, e v with
        | Sum.inl a, Sum.inl b => G₁.Adj a b
        | Sum.inr a, Sum.inr b => G₂.Adj a b
        | _, _ => False
      symm := ⟨fun u v h => by
        cases hu : e u <;> cases hv : e v <;> simp only [hu, hv] at h ⊢
        · exact G₁.symm.symm _ _ h
        · exact G₂.symm.symm _ _ h⟩
      loopless := ⟨fun u h => by
        cases hu : e u <;> simp only [hu] at h
        · exact G₁.loopless.irrefl _ h
        · exact G₂.loopless.irrefl _ h⟩ }
  have hG_tf : G.CliqueFree 3 := by
    intro t ht
    rcases ht with ⟨hclq, hcard⟩
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    cases heu : e u with
    | inl a =>
      let t₁ : Finset (Fin m) := Finset.univ.filter (fun x => e.symm (Sum.inl x) ∈ t)
      have hcard₁ : t₁.card = 3 := by
        rw [← hcard]
        refine Finset.card_bij (fun x _ => e.symm (Sum.inl x)) ?_ ?_ ?_
        · intro x hx
          exact (Finset.mem_filter.mp hx).2
        · intro x _ y _ hxy
          exact Sum.inl.inj (e.symm.injective hxy)
        · intro v hv
          by_cases hvu : v = u
          · subst hvu
            have heq : e.symm (Sum.inl a) = v := by rw [← heu, Equiv.symm_apply_apply]
            refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
            rw [heq]
            exact hu
          · have hadj : G.Adj u v := hclq hu hv (Ne.symm hvu)
            cases hev : e v with
            | inl b =>
              have heq : e.symm (Sum.inl b) = v := by rw [← hev, Equiv.symm_apply_apply]
              refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
              rw [heq]
              exact hv
            | inr b =>
              simp only [G, heu, hev] at hadj
      have hclq₁ : G₁.IsClique (t₁ : Set (Fin m)) := by
        intro x hx y hy hxy
        have hx' : e.symm (Sum.inl x) ∈ t := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' : e.symm (Sum.inl y) ∈ t := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        have hne' : e.symm (Sum.inl x) ≠ e.symm (Sum.inl y) := fun h => hxy (Sum.inl.inj (e.symm.injective h))
        have hadj := hclq hx' hy' hne'
        simpa [G, Equiv.apply_symm_apply] using hadj
      exact hG₁_tf t₁ ⟨hclq₁, hcard₁⟩
    | inr a =>
      let t₂ : Finset (Fin k) := Finset.univ.filter (fun x => e.symm (Sum.inr x) ∈ t)
      have hcard₂ : t₂.card = 3 := by
        rw [← hcard]
        refine Finset.card_bij (fun x _ => e.symm (Sum.inr x)) ?_ ?_ ?_
        · intro x hx
          exact (Finset.mem_filter.mp hx).2
        · intro x _ y _ hxy
          exact Sum.inr.inj (e.symm.injective hxy)
        · intro v hv
          by_cases hvu : v = u
          · subst hvu
            have heq : e.symm (Sum.inr a) = v := by rw [← heu, Equiv.symm_apply_apply]
            refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
            rw [heq]
            exact hu
          · have hadj : G.Adj u v := hclq hu hv (Ne.symm hvu)
            cases hev : e v with
            | inr b =>
              have heq : e.symm (Sum.inr b) = v := by rw [← hev, Equiv.symm_apply_apply]
              refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
              rw [heq]
              exact hv
            | inl b =>
              simp only [G, heu, hev] at hadj
      have hclq₂ : G₂.IsClique (t₂ : Set (Fin k)) := by
        intro x hx y hy hxy
        have hx' : e.symm (Sum.inr x) ∈ t := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' : e.symm (Sum.inr y) ∈ t := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        have hne' : e.symm (Sum.inr x) ≠ e.symm (Sum.inr y) := fun h => hxy (Sum.inr.inj (e.symm.injective h))
        have hadj := hclq hx' hy' hne'
        simpa [G, Equiv.apply_symm_apply] using hadj
      exact hG₂_tf t₂ ⟨hclq₂, hcard₂⟩
  change sSup {t | ∀ (H : SimpleGraph (Fin (m + k))), H.CliqueFree 3 → ∃ s, H.IsNIndepSet t s} ≤ _
  refine csSup_le ⟨0, c3_zero_mem_H_set (m + k)⟩ ?_
  intro t ht
  obtain ⟨s, hs_ind, hs_card⟩ := ht G hG_tf
  let s₁ : Finset (Fin m) := Finset.univ.filter (fun x => e.symm (Sum.inl x) ∈ s)
  let s₂ : Finset (Fin k) := Finset.univ.filter (fun x => e.symm (Sum.inr x) ∈ s)
  have hs₁_ind : G₁.IsIndepSet (s₁ : Set (Fin m)) := by
    intro x hx y hy hxy hadj
    have hx' : e.symm (Sum.inl x) ∈ s := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' : e.symm (Sum.inl y) ∈ s := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hne' : e.symm (Sum.inl x) ≠ e.symm (Sum.inl y) := fun h => hxy (Sum.inl.inj (e.symm.injective h))
    exact hs_ind hx' hy' hne' (by simpa [G, Equiv.apply_symm_apply] using hadj)
  have hs₂_ind : G₂.IsIndepSet (s₂ : Set (Fin k)) := by
    intro x hx y hy hxy hadj
    have hx' : e.symm (Sum.inr x) ∈ s := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' : e.symm (Sum.inr y) ∈ s := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hne' : e.symm (Sum.inr x) ≠ e.symm (Sum.inr y) := fun h => hxy (Sum.inr.inj (e.symm.injective h))
    exact hs_ind hx' hy' hne' (by simpa [G, Equiv.apply_symm_apply] using hadj)
  have hle₁ : s₁.card ≤ Erdos151.H m := hG₁_ind s₁ hs₁_ind
  have hle₂ : s₂.card ≤ Erdos151.H k := hG₂_ind s₂ hs₂_ind
  have hsum : s.card ≤ s₁.card + s₂.card := by
    have hsub : s ⊆ s₁.image (fun x => e.symm (Sum.inl x)) ∪ s₂.image (fun x => e.symm (Sum.inr x)) := by
      intro u hu
      cases heu : e u with
      | inl a =>
        have heq : e.symm (Sum.inl a) = u := by rw [← heu, Equiv.symm_apply_apply]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact hu⟩, heq⟩)
      | inr b =>
        have heq : e.symm (Sum.inr b) = u := by rw [← heu, Equiv.symm_apply_apply]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact hu⟩, heq⟩)
    calc s.card
        ≤ (s₁.image (fun x => e.symm (Sum.inl x)) ∪ s₂.image (fun x => e.symm (Sum.inr x))).card := Finset.card_le_card hsub
      _ ≤ (s₁.image (fun x => e.symm (Sum.inl x))).card + (s₂.image (fun x => e.symm (Sum.inr x))).card := Finset.card_union_le _ _
      _ ≤ s₁.card + s₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  omega

lemma c8_indep_ge_of_maxCodegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : ℕ) (A : Finset (Fin n))
    (hcodeg : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → ((A.filter (G.Adj u)).filter (G.Adj v)).card ≤ c) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set (Fin n)) ∧
      (A.card : ℝ) / ((c : ℝ) + 1) *
        c7_ratShearer ((c7_twoE G A : ℝ) / ((A.card : ℝ) * ((c : ℝ) + 1))) ≤ (I.card : ℝ) := by
  suffices hmain : ∀ (m : ℕ) (A : Finset (Fin n)), A.card = m →
      (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → ((A.filter (G.Adj u)).filter (G.Adj v)).card ≤ c) →
      ∃ I ⊆ A, G.IsIndepSet (I : Set (Fin n)) ∧
        (A.card : ℝ) / ((c : ℝ) + 1) *
          c7_ratShearer ((c7_twoE G A : ℝ) / ((A.card : ℝ) * ((c : ℝ) + 1))) ≤ (I.card : ℝ) by
    exact hmain A.card A rfl hcodeg
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hAcard hcodeg
    by_cases hm0 : m = 0
    · refine ⟨∅, Finset.empty_subset A, by simp, ?_⟩
      have hAc0 : A.card = 0 := hAcard.trans hm0
      simp only [hAc0, Nat.cast_zero, zero_div, zero_mul, Finset.card_empty, le_refl]
    · have hm_pos : 0 < A.card := by omega
      have hA_ne : A.Nonempty := Finset.card_pos.mp hm_pos
      set C : ℝ := (c : ℝ) + 1
      have hC_pos : (0 : ℝ) < C := by positivity
      have hC_ge1 : (1 : ℝ) ≤ C := by
        dsimp only [C]
        linarith [Nat.cast_nonneg (α := ℝ) c]
      set mR : ℝ := (A.card : ℝ)
      have hmR_pos : (0 : ℝ) < mR := Nat.cast_pos.mpr hm_pos
      set E2 : ℝ := (c7_twoE G A : ℝ)
      set x : ℝ := E2 / (mR * C)
      have hx_nn : 0 ≤ x := by positivity
      let Nv : Fin n → Finset (Fin n) := fun v => A.filter (G.Adj v)
      let Av : Fin n → Finset (Fin n) := fun v => A.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
      have hcard_Av : ∀ v ∈ A, (Av v).card + (Nv v).card + 1 = A.card := by
        intro v hv
        have hdisj : Disjoint (Nv v) (Av v) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          exact (Finset.mem_filter.mp hu2).2.2 (Finset.mem_filter.mp hu1).2
        have hunion : Nv v ∪ Av v = A.erase v := by
          ext u
          simp only [Nv, Av, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro (⟨huA, hadj⟩ | ⟨huA, hne, _⟩)
            · exact ⟨fun h => G.loopless.irrefl v (h ▸ hadj), huA⟩
            · exact ⟨hne, huA⟩
          · rintro ⟨hne, huA⟩
            by_cases hadj : G.Adj v u
            · exact Or.inl ⟨huA, hadj⟩
            · exact Or.inr ⟨huA, hne, hadj⟩
        have hcard_u : (Nv v).card + (Av v).card = (A.erase v).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have herase := Finset.card_erase_add_one hv
        omega
      have hstep : ∀ v ∈ A, ∃ J ⊆ A, G.IsIndepSet (J : Set (Fin n)) ∧
          1 + ((Av v).card : ℝ) / C *
            c7_ratShearer ((c7_twoE G (Av v) : ℝ) / (((Av v).card : ℝ) * C)) ≤ (J.card : ℝ) := by
        intro v hv
        have hlt : (Av v).card < m := by
          have := hcard_Av v hv
          omega
        have hAv_sub : Av v ⊆ A := Finset.filter_subset _ _
        have hcodeg_Av : ∀ u ∈ Av v, ∀ w ∈ Av v, G.Adj u w →
            (((Av v).filter (G.Adj u)).filter (G.Adj w)).card ≤ c := by
          intro u hu w hw huw
          have hsub : ((Av v).filter (G.Adj u)).filter (G.Adj w) ⊆
              (A.filter (G.Adj u)).filter (G.Adj w) := by
            intro z hz
            simp only [Finset.mem_filter] at hz ⊢
            exact ⟨⟨hAv_sub hz.1.1, hz.1.2⟩, hz.2⟩
          exact (Finset.card_le_card hsub).trans (hcodeg u (hAv_sub hu) w (hAv_sub hw) huw)
        obtain ⟨Iv, hIv_sub, hIv_ind, hIv_bd⟩ := ih (Av v).card hlt (Av v) rfl hcodeg_Av
        refine ⟨insert v Iv, Finset.insert_subset_iff.mpr ⟨hv, hIv_sub.trans hAv_sub⟩, ?_, ?_⟩
        · intro a ha b hb hab hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
          rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
          · exact hab rfl
          · exact (Finset.mem_filter.mp (hIv_sub hb')).2.2 hadj
          · exact (Finset.mem_filter.mp (hIv_sub ha')).2.2 (G.symm.symm _ _ hadj)
          · exact hIv_ind ha' hb' hab hadj
        · have hv_not : v ∉ Iv := fun h => (Finset.mem_filter.mp (hIv_sub h)).2.1 rfl
          rw [Finset.card_insert_of_notMem hv_not, Nat.cast_add, Nat.cast_one]
          linarith
      let J_of : Fin n → Finset (Fin n) := fun v =>
        if hv : v ∈ A then Classical.choose (hstep v hv) else ∅
      have hJ_eq : ∀ v (hv : v ∈ A), J_of v = Classical.choose (hstep v hv) := by
        intro v hv
        dsimp only [J_of]
        split_ifs
        rfl
      obtain ⟨v₀, hv₀, hv₀_max⟩ := Finset.exists_max_image A (fun v => (J_of v).card) hA_ne
      have hJ₀ := Classical.choose_spec (hstep v₀ hv₀)
      refine ⟨J_of v₀, ?_, ?_, ?_⟩
      · rw [hJ_eq v₀ hv₀]; exact hJ₀.1
      · rw [hJ_eq v₀ hv₀]; exact hJ₀.2.1
      · have hI_ge : ∀ v ∈ A,
            1 + ((Av v).card : ℝ) / C *
              c7_ratShearer ((c7_twoE G (Av v) : ℝ) / (((Av v).card : ℝ) * C)) ≤ ((J_of v₀).card : ℝ) := by
          intro v hv
          have hJv := Classical.choose_spec (hstep v hv)
          have hle_nat : (J_of v).card ≤ (J_of v₀).card := hv₀_max v hv
          have hle_real : ((J_of v).card : ℝ) ≤ ((J_of v₀).card : ℝ) := Nat.cast_le.mpr hle_nat
          have hJv_bd : 1 + ((Av v).card : ℝ) / C *
              c7_ratShearer ((c7_twoE G (Av v) : ℝ) / (((Av v).card : ℝ) * C)) ≤ ((J_of v).card : ℝ) := by
            rw [hJ_eq v hv]
            exact hJv.2.2
          exact hJv_bd.trans hle_real
        have hterm_lb : ∀ v ∈ A,
            ((Av v).card : ℝ) / C * c7_ratShearer x +
              ((c7_twoE G (Av v) : ℝ) / C - ((Av v).card : ℝ) * x) / C * c7_ratShearerDeriv x ≤
            ((Av v).card : ℝ) / C *
              c7_ratShearer ((c7_twoE G (Av v) : ℝ) / (((Av v).card : ℝ) * C)) := by
          intro v _
          by_cases hAv0 : (Av v).card = 0
          · have hAv_empty : Av v = ∅ := Finset.card_eq_zero.mp hAv0
            have he0 : c7_twoE G (Av v) = 0 := by
              rw [hAv_empty]
              rfl
            simp only [hAv0, he0, Nat.cast_zero, zero_div, zero_mul, sub_zero, add_zero, le_refl]
          · have hmv_pos : (0 : ℝ) < ((Av v).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAv0)
            have hyv_nn : 0 ≤ (c7_twoE G (Av v) : ℝ) / (((Av v).card : ℝ) * C) := by positivity
            have htan := c7_ratShearer_tangent hx_nn hyv_nn
            have hmul := mul_le_mul_of_nonneg_left htan (div_nonneg hmv_pos.le hC_pos.le)
            have halg : ((Av v).card : ℝ) / C *
                (c7_ratShearer x + c7_ratShearerDeriv x *
                  ((c7_twoE G (Av v) : ℝ) / (((Av v).card : ℝ) * C) - x)) =
                ((Av v).card : ℝ) / C * c7_ratShearer x +
                  ((c7_twoE G (Av v) : ℝ) / C - ((Av v).card : ℝ) * x) / C * c7_ratShearerDeriv x := by
              field_simp [hmv_pos.ne', hC_pos.ne']
            linarith
        have hsum_deg : ∑ v ∈ A, ((Nv v).card : ℝ) = E2 := by
          dsimp only [E2, Nv]
          rw [← Nat.cast_sum]
          rfl
        have hsum_mv : ∑ v ∈ A, ((Av v).card : ℝ) = mR * mR - mR - E2 := by
          have h1 : ∀ v ∈ A, ((Av v).card : ℝ) = mR - 1 - ((Nv v).card : ℝ) := by
            intro v hv
            have hnat := hcard_Av v hv
            have hcast : ((Av v).card : ℝ) + ((Nv v).card : ℝ) + 1 = (A.card : ℝ) := by
              exact_mod_cast hnat
            dsimp only [mR]
            linarith
          calc ∑ v ∈ A, ((Av v).card : ℝ)
              = ∑ v ∈ A, (mR - 1 - ((Nv v).card : ℝ)) := Finset.sum_congr rfl h1
            _ = ∑ v ∈ A, (mR - 1) - ∑ v ∈ A, ((Nv v).card : ℝ) := by rw [Finset.sum_sub_distrib]
            _ = mR * (mR - 1) - E2 := by
                rw [Finset.sum_const, nsmul_eq_mul, hsum_deg]
            _ = mR * mR - mR - E2 := by ring
        have htwoE_Nv : ∀ v ∈ A, (c7_twoE G (Nv v) : ℝ) ≤ (c : ℝ) * ((Nv v).card : ℝ) := by
          intro v hv
          have hnat : c7_twoE G (Nv v) ≤ c * (Nv v).card := by
            change ∑ u ∈ Nv v, ((Nv v).filter (G.Adj u)).card ≤ c * (Nv v).card
            calc ∑ u ∈ Nv v, ((Nv v).filter (G.Adj u)).card
                ≤ ∑ _u ∈ Nv v, c := by
                  refine Finset.sum_le_sum ?_
                  intro u hu
                  have hu' := Finset.mem_filter.mp hu
                  have hfilt : (Nv v).filter (G.Adj u) = (A.filter (G.Adj u)).filter (G.Adj v) := by
                    ext w
                    simp only [Nv, Finset.mem_filter]
                    tauto
                  rw [hfilt]
                  exact hcodeg u hu'.1 v hv (G.symm.symm _ _ hu'.2)
              _ = (Nv v).card * c := by rw [Finset.sum_const, smul_eq_mul]
              _ = c * (Nv v).card := Nat.mul_comm _ _
          exact_mod_cast hnat
        have hCS : E2 * E2 ≤ mR * ∑ u ∈ A, ((Nv u).card : ℝ) * ((Nv u).card : ℝ) := by
          have hnn : 0 ≤ ∑ u ∈ A, (mR * ((Nv u).card : ℝ) - E2) ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have hexp : ∑ u ∈ A, (mR * ((Nv u).card : ℝ) - E2) ^ 2 =
              mR * (mR * ∑ u ∈ A, ((Nv u).card : ℝ) * ((Nv u).card : ℝ) - E2 * E2) := by
            have hpt : ∀ u ∈ A, (mR * ((Nv u).card : ℝ) - E2) ^ 2 =
                mR * mR * (((Nv u).card : ℝ) * ((Nv u).card : ℝ)) -
                  (2 * mR * E2) * ((Nv u).card : ℝ) + E2 * E2 := fun _ _ => by ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum, hsum_deg, Finset.sum_const, nsmul_eq_mul]
            ring
          nlinarith
        have hsum_sq : E2 * E2 / mR ≤ ∑ u ∈ A, ((Nv u).card : ℝ) * ((Nv u).card : ℝ) := by
          rw [div_le_iff₀ hmR_pos]
          linarith
        have hsum_ev : ∑ v ∈ A, (c7_twoE G (Av v) : ℝ) ≤
            mR * E2 + (c : ℝ) * E2 - 2 * (E2 * E2 / mR) := by
          have hpt : ∀ v ∈ A, (c7_twoE G (Av v) : ℝ) ≤
              E2 + (c : ℝ) * ((Nv v).card : ℝ) -
                2 * ∑ u ∈ Nv v, ((A.filter (G.Adj u)).card : ℝ) := by
            intro v hv
            have hdel := c7_twoE_delete_closed_nhd G A hv
            have hcast : (c7_twoE G A : ℝ) + (c7_twoE G (Nv v) : ℝ) =
                (c7_twoE G (Av v) : ℝ) + 2 * ∑ u ∈ Nv v, ((A.filter (G.Adj u)).card : ℝ) := by
              dsimp only [Nv, Av]
              exact_mod_cast hdel
            have hnv_le := htwoE_Nv v hv
            dsimp only [E2]
            linarith
          have hnhd_sum : ∑ v ∈ A, ∑ u ∈ Nv v, ((A.filter (G.Adj u)).card : ℝ) =
              ∑ u ∈ A, ((Nv u).card : ℝ) * ((Nv u).card : ℝ) := by
            have hnat := c7_sum_nhd_deg G A
            dsimp only [Nv]
            exact_mod_cast hnat
          calc ∑ v ∈ A, (c7_twoE G (Av v) : ℝ)
              ≤ ∑ v ∈ A, (E2 + (c : ℝ) * ((Nv v).card : ℝ) -
                  2 * ∑ u ∈ Nv v, ((A.filter (G.Adj u)).card : ℝ)) := Finset.sum_le_sum hpt
            _ = ∑ v ∈ A, E2 + ∑ v ∈ A, (c : ℝ) * ((Nv v).card : ℝ) -
                  ∑ v ∈ A, 2 * ∑ u ∈ Nv v, ((A.filter (G.Adj u)).card : ℝ) := by
                rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            _ = mR * E2 + (c : ℝ) * E2 -
                  2 * ∑ u ∈ A, ((Nv u).card : ℝ) * ((Nv u).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum_deg,
                    ← Finset.mul_sum, hnhd_sum]
            _ ≤ mR * E2 + (c : ℝ) * E2 - 2 * (E2 * E2 / mR) := by linarith
        have hE2_eq : E2 = mR * C * x := by
          dsimp only [x]
          field_simp [hmR_pos.ne', hC_pos.ne']
        have hS_ub : (∑ v ∈ A, ((c7_twoE G (Av v) : ℝ) / C - ((Av v).card : ℝ) * x)) / C ≤
            - (mR * x * (x - 1)) := by
          have hrew : ∑ v ∈ A, ((c7_twoE G (Av v) : ℝ) / C - ((Av v).card : ℝ) * x) =
              (∑ v ∈ A, (c7_twoE G (Av v) : ℝ)) / C - (∑ v ∈ A, ((Av v).card : ℝ)) * x := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
          rw [hrew, hsum_mv]
          have hnum : (∑ v ∈ A, (c7_twoE G (Av v) : ℝ)) / C - (mR * mR - mR - E2) * x ≤
              - (mR * C * x * (x - 1)) := by
            have hdiv : (∑ v ∈ A, (c7_twoE G (Av v) : ℝ)) / C ≤
                (mR * E2 + (c : ℝ) * E2 - 2 * (E2 * E2 / mR)) / C :=
              div_le_div_of_nonneg_right hsum_ev hC_pos.le
            have halg : (mR * E2 + (c : ℝ) * E2 - 2 * (E2 * E2 / mR)) / C -
                (mR * mR - mR - E2) * x = - (mR * C * x * (x - 1)) := by
              rw [hE2_eq]
              have hcC : (c : ℝ) = C - 1 := by dsimp only [C]; ring
              rw [hcC]
              field_simp [hmR_pos.ne', hC_pos.ne']
              ring
            linarith
          rw [div_le_iff₀ hC_pos]
          linarith
        have hsum_all : mR * (mR / C * c7_ratShearer x) ≤ mR * ((J_of v₀).card : ℝ) := by
          have h1 : ∑ v ∈ A, (1 + ((Av v).card : ℝ) / C * c7_ratShearer x +
              ((c7_twoE G (Av v) : ℝ) / C - ((Av v).card : ℝ) * x) / C * c7_ratShearerDeriv x) ≤
              mR * ((J_of v₀).card : ℝ) := by
            calc ∑ v ∈ A, (1 + ((Av v).card : ℝ) / C * c7_ratShearer x +
                    ((c7_twoE G (Av v) : ℝ) / C - ((Av v).card : ℝ) * x) / C * c7_ratShearerDeriv x)
                ≤ ∑ v ∈ A, (1 + ((Av v).card : ℝ) / C *
                    c7_ratShearer ((c7_twoE G (Av v) : ℝ) / (((Av v).card : ℝ) * C))) := by
                  refine Finset.sum_le_sum ?_
                  intro v hv
                  linarith [hterm_lb v hv]
              _ ≤ ∑ _v ∈ A, ((J_of v₀).card : ℝ) := Finset.sum_le_sum hI_ge
              _ = mR * ((J_of v₀).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          have h2 : ∑ v ∈ A, (1 + ((Av v).card : ℝ) / C * c7_ratShearer x +
              ((c7_twoE G (Av v) : ℝ) / C - ((Av v).card : ℝ) * x) / C * c7_ratShearerDeriv x) =
              mR + (mR * mR - mR - mR * C * x) / C * c7_ratShearer x +
                (∑ v ∈ A, ((c7_twoE G (Av v) : ℝ) / C - ((Av v).card : ℝ) * x)) / C *
                  c7_ratShearerDeriv x := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                mul_one, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
                hsum_mv, hE2_eq]
          have hderiv_np := c7_ratShearerDeriv_nonpos hx_nn
          have hS_deriv : - (mR * x * (x - 1)) * c7_ratShearerDeriv x ≤
              (∑ v ∈ A, ((c7_twoE G (Av v) : ℝ) / C - ((Av v).card : ℝ) * x)) / C *
                c7_ratShearerDeriv x :=
            mul_le_mul_of_nonpos_right hS_ub hderiv_np
          have hode := c7_ratShearer_ode hx_nn
          have hf_nn := c7_ratShearer_nonneg hx_nn
          have h1C_le : 1 / C ≤ 1 := by
            rw [div_le_one hC_pos]
            exact hC_ge1
          have hmain_diff : mR * (mR / C * c7_ratShearer x) ≤
              mR + (mR * mR - mR - mR * C * x) / C * c7_ratShearer x -
                mR * x * (x - 1) * c7_ratShearerDeriv x := by
            have hident : mR + (mR * mR - mR - mR * C * x) / C * c7_ratShearer x -
                mR * x * (x - 1) * c7_ratShearerDeriv x - mR * (mR / C * c7_ratShearer x) =
                mR * (1 - (x + 1 / C) * c7_ratShearer x - x * (x - 1) * c7_ratShearerDeriv x) := by
              field_simp [hC_pos.ne']
              ring
            have hpos_rhs : 0 ≤ 1 - (x + 1 / C) * c7_ratShearer x -
                x * (x - 1) * c7_ratShearerDeriv x := by
              have hfx : (x + 1 / C) * c7_ratShearer x ≤ (x + 1) * c7_ratShearer x :=
                mul_le_mul_of_nonneg_right (by linarith) hf_nn
              linarith
            have hmul_pos := mul_nonneg hmR_pos.le hpos_rhs
            linarith
          linarith
        exact le_of_mul_le_mul_left hsum_all hmR_pos

lemma c9_safeRest_insert_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S R : Finset (Fin n)} (hSR : c5_SafeRest G S R)
    {u v w : Fin n} (hu : u ∈ R) (hv : v ∈ R) (_hw : w ∈ R)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    c5_SafeRest G (insert u (insert v S))
      (R \ (R.filter (G.Adj u) ∪ R.filter (G.Adj v))) := by
  rw [_u_safeRest] at hSR ⊢
  rcases hSR with ⟨hS, hdisj, hnoedge⟩
  have huv_nb : c1_NoBigMaxClique G ({u, v} : Finset (Fin n)) := by
    apply c5_noBigMaxClique_subset_nhd G w {u, v}
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact huw.symm
    · exact hvw.symm
  have hdisj_uvS : Disjoint ({u, v} : Finset (Fin n)) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxu | hxv
    · rw [hxu] at hxS; exact Finset.disjoint_left.mp hdisj hxS hu
    · rw [hxv] at hxS; exact Finset.disjoint_left.mp hdisj hxS hv
  have hnoedge_uvS : ∀ a ∈ ({u, v} : Finset (Fin n)), ∀ b ∈ S, ¬ G.Adj a b := by
    intro a ha b hb hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with hau | hav
    · rw [hau] at hadj; exact hnoedge b hb u hu hadj.symm
    · rw [hav] at hadj; exact hnoedge b hb v hv hadj.symm
  have hunion_eq : ({u, v} : Finset (Fin n)) ∪ S = insert u (insert v S) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨?_, ?_, ?_⟩
  · rw [← hunion_eq]
    exact c1_noBigMaxClique_union_of_nonadj G {u, v} S hdisj_uvS hnoedge_uvS huv_nb hS
  · rw [Finset.disjoint_left]
    intro x hx hxR'
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hxR'
    simp only [Finset.mem_insert] at hx
    rcases hx with hxu | hxv | hxS
    · rw [hxu] at hxR'; exact hxR'.2 (Or.inr ⟨hu, huv.symm⟩)
    · rw [hxv] at hxR'; exact hxR'.2 (Or.inl ⟨hv, huv⟩)
    · exact Finset.disjoint_left.mp hdisj hxS hxR'.1
  · intro s hs r hr hadj
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hr
    simp only [Finset.mem_insert] at hs
    rcases hs with hsu | hsv | hsS
    · rw [hsu] at hadj; exact hr.2 (Or.inl ⟨hr.1, hadj⟩)
    · rw [hsv] at hadj; exact hr.2 (Or.inr ⟨hr.1, hadj⟩)
    · exact hnoedge s hsS r hr.1 hadj

lemma c9_safeRest_beats_sqrt_nat {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) :
    ∀ (S R : Finset (Fin n)), c5_SafeRest G S R →
      399 * k ^ 2 + 161600 ≤ 800 * R.card →
      ∃ S' : Finset (Fin n), c1_NoBigMaxClique G S' ∧ S.card + k ≤ S'.card := by
  refine Nat.strongRecOn k ?_
  intro k ih S R hSR hR
  by_cases hk400 : k < 400
  · by_cases hk2 : k < 2
    · interval_cases k
      · exact ⟨S, ((_u_safeRest G S R).mp hSR).1, by omega⟩
      · have hRpos : 0 < R.card := by omega
        obtain ⟨r, hr⟩ := Finset.card_pos.mp hRpos
        have hI : G.IsIndepSet (({r} : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
          exact absurd (hx.trans hy.symm) hxy
        have hfin := c5_safeRest_finish_indep G hSR (Finset.singleton_subset_iff.mpr hr) hI
        exact ⟨S ∪ {r}, hfin.1, by rw [hfin.2, Finset.card_singleton]⟩
    · have hpar : (k - 2 + 2) * (k - 2 + 2) / 2 + 1 + (k - 2 + 2) % 2 ≤ R.card := by
        have hsq : k * k ≤ 399 * 399 := Nat.mul_le_mul (by omega) (by omega)
        have hpow : k ^ 2 = k * k := sq k
        rw [hpow] at hR
        have hk_eq : k - 2 + 2 = k := by omega
        rw [hk_eq]
        omega
      obtain ⟨S', hS', hcard⟩ := c6_safeRest_extend_parity G hSR (k - 2) hpar
      exact ⟨S', hS', by omega⟩
  · push Not at hk400
    by_cases hdeg : ∃ u ∈ R, k ≤ (R.filter (G.Adj u)).card
    · obtain ⟨u, _, hu⟩ := hdeg
      have hfin := c5_safeRest_finish_nhd G hSR u
      exact ⟨S ∪ R.filter (G.Adj u), hfin.1, by omega⟩
    · push Not at hdeg
      set c := k / 200 with hc_def
      by_cases hco : ∃ u ∈ R, ∃ v ∈ R, G.Adj u v ∧
          c < ((R.filter (G.Adj u)).filter (G.Adj v)).card
      · obtain ⟨u, hu, v, hv, huv, hco_uv⟩ := hco
        have hpos_co : 0 < ((R.filter (G.Adj u)).filter (G.Adj v)).card := by omega
        obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hpos_co
        rw [Finset.mem_filter, Finset.mem_filter] at hw_mem
        rcases hw_mem with ⟨⟨hwR, huw⟩, hvw⟩
        have hSR' := c9_safeRest_insert_edge G hSR hu hv hwR huv huw hvw
        set U := R.filter (G.Adj u) ∪ R.filter (G.Adj v) with hU_def
        have hU_sub : U ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hinter_eq : R.filter (G.Adj u) ∩ R.filter (G.Adj v) =
            (R.filter (G.Adj u)).filter (G.Adj v) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter]
          tauto
        have hU_card : U.card + ((R.filter (G.Adj u)).filter (G.Adj v)).card =
            (R.filter (G.Adj u)).card + (R.filter (G.Adj v)).card := by
          rw [← hinter_eq]
          exact Finset.card_union_add_card_inter _ _
        have hdu : (R.filter (G.Adj u)).card ≤ k - 1 := by
          have := hdeg u hu; omega
        have hdv : (R.filter (G.Adj v)).card ≤ k - 1 := by
          have := hdeg v hv; omega
        have hU_le : U.card + (c + 1) ≤ 2 * k - 2 := by omega
        have hinv' : 399 * (k - 2) ^ 2 + 161600 ≤ 800 * (R \ U).card := by
          have hdiff : (R \ U).card + U.card = R.card := Finset.card_sdiff_add_card_eq_card hU_sub
          have hc200 : k < 200 * (c + 1) := by omega
          have h399 : 399 * k ^ 2 + 399 * 4 = 399 * (k - 2) ^ 2 + 399 * (4 * k) := by
            have hk2 : 2 ≤ k := by omega
            zify [hk2]
            ring
          omega
        obtain ⟨S', hS', hcard⟩ := ih (k - 2) (by omega) (insert u (insert v S)) (R \ U) hSR' hinv'
        have hdisj := ((_u_safeRest G S R).mp hSR).2.1
        have huS : u ∉ S := fun h => Finset.disjoint_left.mp hdisj h hu
        have hvS : v ∉ S := fun h => Finset.disjoint_left.mp hdisj h hv
        have huv_ne : u ≠ v := G.ne_of_adj huv
        have hcard_ins : (insert u (insert v S)).card = S.card + 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hvS]
          simp only [Finset.mem_insert, not_or]
          exact ⟨huv_ne, huS⟩
        exact ⟨S', hS', by omega⟩
      · push Not at hco
        obtain ⟨I, hIR, hI, hI_bound⟩ := c8_indep_ge_of_maxCodegree G c R hco
        have hR_pos_nat : 0 < R.card := by omega
        have hR_pos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hR_pos_nat
        have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have htwoE_le : c7_twoE G R ≤ R.card * k := by
          rw [_u_twoE]
          have hle : ∀ u ∈ R, (R.filter (G.Adj u)).card ≤ k := fun u hu => le_of_lt (hdeg u hu)
          simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul R (fun u => (R.filter (G.Adj u)).card) k hle
        set t : ℝ := (c7_twoE G R : ℝ) / ((R.card : ℝ) * ((c : ℝ) + 1))
        set x : ℝ := (k : ℝ) / ((c : ℝ) + 1)
        have ht_nonneg : 0 ≤ t := by positivity
        have ht_le_x : t ≤ x := by
          have htwoE_r : (c7_twoE G R : ℝ) ≤ (R.card : ℝ) * (k : ℝ) := by exact_mod_cast htwoE_le
          dsimp only [t, x]
          rw [div_le_div_iff₀ (by positivity) hc1_pos]
          nlinarith
        have h128_le_x : (128 : ℝ) ≤ x := by
          have h128_nat : 128 * (c + 1) ≤ k := by omega
          have h128_r : (128 : ℝ) * ((c : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast h128_nat
          dsimp only [x]
          exact (le_div_iff₀ hc1_pos).mpr h128_r
        have hsh1 : c7_ratShearer x ≤ c7_ratShearer t := c7_ratShearer_antitone ht_nonneg ht_le_x
        have hsh2 : (5 / 2 : ℝ) ≤ x * c7_ratShearer x :=
          le_trans c7_ratShearer_at_128 (c7_mul_ratShearer_mono (by norm_num) h128_le_x)
        have hcoeff_eq : (R.card : ℝ) / ((c : ℝ) + 1) = (R.card : ℝ) / (k : ℝ) * x := by
          dsimp only [x]
          field_simp [ne_of_gt hk_pos, ne_of_gt hc1_pos]
        have hI_ge_r : (R.card : ℝ) / (k : ℝ) * (5 / 2 : ℝ) ≤ (I.card : ℝ) := by
          have h1 : (R.card : ℝ) / ((c : ℝ) + 1) * c7_ratShearer x ≤ (I.card : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left hsh1 (by positivity)) hI_bound
          rw [hcoeff_eq, mul_assoc] at h1
          exact le_trans (mul_le_mul_of_nonneg_left hsh2 (by positivity)) h1
        have hk_le_I_r : (k : ℝ) ≤ (I.card : ℝ) := by
          have h2k2 : 2 * k ^ 2 ≤ 5 * R.card := by omega
          have h2k2_r : 2 * (k : ℝ) ^ 2 ≤ 5 * (R.card : ℝ) := by exact_mod_cast h2k2
          have hkd : (k : ℝ) ≤ (R.card : ℝ) / (k : ℝ) * (5 / 2 : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
            nlinarith
          exact le_trans hkd hI_ge_r
        have hk_le_I : k ≤ I.card := by exact_mod_cast hk_le_I_r
        have hfin := c5_safeRest_finish_indep G hSR hIR hI
        exact ⟨S ∪ I, hfin.1, by omega⟩

lemma c9_complement_set_beats_sqrt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (hn : 399 * k ^ 2 + 161600 ≤ 800 * n) :
    Erdos151.cliqueTransversalNumber G ≤ n - k := by
  classical
  have hSR0 : c5_SafeRest G ∅ Finset.univ := by
    rw [_u_safeRest]
    refine ⟨?_, Finset.disjoint_empty_left _, fun s hs => absurd hs (Finset.notMem_empty s)⟩
    apply c1_noBigMaxClique_of_isIndepSet
    intro x hx
    simp only [Finset.coe_empty, Set.mem_empty_iff_false] at hx
  have hR0 : 399 * k ^ 2 + 161600 ≤ 800 * (Finset.univ : Finset (Fin n)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hn
  obtain ⟨S', hS', hcard⟩ := c9_safeRest_beats_sqrt_nat G k ∅ Finset.univ hSR0 hR0
  simp only [Finset.card_empty, zero_add] at hcard
  exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G S' hS' hcard

lemma c9_complement_set_beats_sqrt_real {n : ℕ} (hn : 1000000 ≤ n) (G : SimpleGraph (Fin n)) :
    (Erdos151.cliqueTransversalNumber G : ℝ) ≤
      (n : ℝ) - (Real.sqrt 2 + 1 / 10000) * Real.sqrt (n : ℝ) := by
  set α : ℝ := (Real.sqrt 2 + 1 / 10000) * Real.sqrt (n : ℝ)
  have hn_r : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsn : (1000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : (1000 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)] at h2
  have hs2_le : Real.sqrt 2 ≤ 1415 / 1000 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hα_pos : 0 ≤ α := by positivity
  set k : ℕ := Nat.ceil α
  have hα_le_k : α ≤ (k : ℝ) := Nat.le_ceil α
  have hk_lt : (k : ℝ) < α + 1 := Nat.ceil_lt_add_one hα_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 1000 := by
    nlinarith [hsqn, hsn]
  have hα_le_sn : α ≤ (1416 / 1000 : ℝ) * Real.sqrt (n : ℝ) := by
    dsimp only [α]
    nlinarith
  have hα_le_n : α ≤ (1416 / 1000000 : ℝ) * (n : ℝ) := by linarith
  have hk_le_n : k ≤ n := by
    have hkr : (k : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hkr
  have hα_sq_le : α ^ 2 ≤ (20003 / 10000 : ℝ) * (n : ℝ) := by
    have hα_sq : α ^ 2 = (2 + 2 / 10000 * Real.sqrt 2 + 1 / 100000000) * (n : ℝ) := by
      dsimp only [α]
      calc ((Real.sqrt 2 + 1 / 10000) * Real.sqrt (n : ℝ)) ^ 2
          = (Real.sqrt 2 ^ 2 + 2 / 10000 * Real.sqrt 2 + 1 / 100000000) * Real.sqrt (n : ℝ) ^ 2 := by ring
        _ = (2 + 2 / 10000 * Real.sqrt 2 + 1 / 100000000) * (n : ℝ) := by rw [hsq2, hsqn]
    rw [hα_sq]
    nlinarith
  have hksq : (k : ℝ) ^ 2 ≤ α ^ 2 + 2 * α + 1 := by nlinarith
  have hinv_r : 399 * (k : ℝ) ^ 2 + 161600 ≤ 800 * (n : ℝ) := by linarith
  have hinv : 399 * k ^ 2 + 161600 ≤ 800 * n := by exact_mod_cast hinv_r
  have htau := c9_complement_set_beats_sqrt G k hinv
  have htau_r : (Erdos151.cliqueTransversalNumber G : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast htau
  rw [Nat.cast_sub hk_le_n] at htau_r
  linarith

noncomputable def c9_logShearerDeriv (t : ℝ) : ℝ :=
  (-1 / 2 - Real.log (t + 1)) / (4 * (t + 1) ^ 2)

lemma c9_logShearerDeriv_nonpos {t : ℝ} (ht : 0 ≤ t) : c9_logShearerDeriv t ≤ 0 := by
  unfold c9_logShearerDeriv
  have hlog : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
  have hden : 0 < 4 * (t + 1) ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)

noncomputable def c9_logShearer (t : ℝ) : ℝ :=
  (Real.log (t + 1) + 3 / 2) / (4 * (t + 1))

def c9_clebschGen (k : ℕ) : Bool :=
  k == 1 || k == 2 || k == 4 || k == 8 || k == 15

def c9_clebschGraph : SimpleGraph (Fin 16) where
  Adj u v := c9_clebschGen (u.val ^^^ v.val) = true
  symm := ⟨fun u v h => by rw [Nat.xor_comm]; exact h⟩
  loopless := ⟨fun u h => by rw [Nat.xor_self] at h; exact absurd h (by decide)⟩

def c9_clebschP2 : Finset (Fin 16) := {3, 5, 6, 9, 10, 12}

def c9_clebschP3 : Finset (Fin 16) := {7, 11, 13, 14}

lemma c10_nat_xor_cancel (a b c : ℕ) : (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := by
  rw [Nat.xor_comm a b, Nat.xor_assoc, ← Nat.xor_assoc a a c, Nat.xor_self, Nat.zero_xor]

lemma c10_clebschGen_iff (k : ℕ) :
    c9_clebschGen k = true ↔ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 15 := by
  unfold c9_clebschGen
  simp only [Bool.or_eq_true, beq_iff_eq]
  tauto

def c10_clebschShift (u x : Fin 16) : Fin 16 :=
  ⟨u.val ^^^ x.val, Nat.xor_lt_two_pow (n := 4) u.isLt x.isLt⟩

lemma c10_clebschShift_invol (u x : Fin 16) : c10_clebschShift u (c10_clebschShift u x) = x := by
  apply Fin.ext
  change u.val ^^^ (u.val ^^^ x.val) = x.val
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma c10_clebschShift_adj (u x y : Fin 16) :
    c9_clebschGraph.Adj (c10_clebschShift u x) (c10_clebschShift u y) ↔
      c9_clebschGraph.Adj x y := by
  change c9_clebschGen ((u.val ^^^ x.val) ^^^ (u.val ^^^ y.val)) = true ↔
    c9_clebschGen (x.val ^^^ y.val) = true
  rw [c10_nat_xor_cancel]

lemma c10_H_eighteen_le : Erdos151.H 18 ≤ 6 := by
  have hadd : Erdos151.H 18 ≤ Erdos151.H 13 + Erdos151.H 5 := c8_H_add_le 13 5
  have h13 := c2_H_thirteen_le
  have h5 := c2_H_five_le
  omega

lemma c10_clebschGraph_triangleFree : c9_clebschGraph.CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv_ne, huw_ne, hvw_ne, hs_eq⟩ := Finset.card_eq_three.mp hs.2
  have hu : u ∈ s := by rw [hs_eq]; simp
  have hv : v ∈ s := by rw [hs_eq]; simp
  have hw : w ∈ s := by rw [hs_eq]; simp
  have huv : c9_clebschGraph.Adj u v := hs.1 hu hv huv_ne
  have huw : c9_clebschGraph.Adj u w := hs.1 hu hw huw_ne
  have hvw : c9_clebschGraph.Adj v w := hs.1 hv hw hvw_ne
  change c9_clebschGen (u.val ^^^ v.val) = true at huv
  change c9_clebschGen (u.val ^^^ w.val) = true at huw
  change c9_clebschGen (v.val ^^^ w.val) = true at hvw
  have hcancel : (u.val ^^^ v.val) ^^^ (u.val ^^^ w.val) = v.val ^^^ w.val :=
    c10_nat_xor_cancel u.val v.val w.val
  rw [← hcancel] at hvw
  rw [c10_clebschGen_iff] at huv huw
  rcases huv with h1 | h1 | h1 | h1 | h1 <;>
    rcases huw with h2 | h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at hvw <;>
    exact absurd hvw (by decide)

lemma c10_clebsch_nonadj_zero (x : Fin 16) (hx0 : x ≠ 0) (hnadj : ¬ c9_clebschGraph.Adj 0 x) :
    x ∈ c9_clebschP2 ∪ c9_clebschP3 := by
  have hfalse : c9_clebschGen (0 ^^^ x.val) = false := Bool.eq_false_iff.mpr hnadj
  have hall : ∀ y : Fin 16, y ≠ 0 → c9_clebschGen (0 ^^^ y.val) = false →
      y ∈ c9_clebschP2 ∪ c9_clebschP3 := by decide
  exact hall x hx0 hfalse

lemma c10_toy_n18_cliqueTransversal_le_sub_H (G : SimpleGraph (Fin 18)) :
    Erdos151.cliqueTransversalNumber G ≤ 18 - Erdos151.H 18 := by
  classical
  have hH : Erdos151.H 18 ≤ 6 := c10_H_eighteen_le
  by_cases hK3 : G.CliqueFree 3
  · exact c2_cliqueTransversal_triangleFree_le 18 G hK3
  · by_cases hdeg : ∃ v : Fin 18, 6 ≤ (Finset.univ.filter (G.Adj v)).card
    · rcases hdeg with ⟨v, hv⟩
      have hle := c1_cliqueTransversalNumber_le_sub_deg G v
      have h6 : 6 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card := hv
      omega
    · push Not at hdeg
      obtain ⟨x, y, z, hxy, hxz, hyz⟩ := c3_exists_triangle_of_not_cliqueFree G hK3
      have hSR0 : c5_SafeRest G ∅ Finset.univ := by
        rw [_u_safeRest]
        refine ⟨c1_noBigMaxClique_of_isIndepSet G ∅ (by simp), Finset.disjoint_empty_left _, ?_⟩
        intro s hs
        exact False.elim (Finset.notMem_empty s hs)
      have hSR1 := c9_safeRest_insert_edge G hSR0 (Finset.mem_univ x) (Finset.mem_univ y)
        (Finset.mem_univ z) hxy hxz hyz
      set Nx : Finset (Fin 18) := Finset.univ.filter (G.Adj x)
      set Ny : Finset (Fin 18) := Finset.univ.filter (G.Adj y)
      have hNx : Nx.card ≤ 5 := Nat.lt_succ_iff.mp (hdeg x)
      have hNy : Ny.card ≤ 5 := Nat.lt_succ_iff.mp (hdeg y)
      have hz_inter : z ∈ Nx ∩ Ny := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ z, hyz⟩⟩
      have hinter_pos : 1 ≤ (Nx ∩ Ny).card := Finset.one_le_card.mpr ⟨z, hz_inter⟩
      have hunion_le : (Nx ∪ Ny).card ≤ 9 := by
        have hcu := Finset.card_union_add_card_inter Nx Ny
        omega
      have hR1 : 9 ≤ (Finset.univ \ (Nx ∪ Ny)).card := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Nx ∪ Ny))
        rw [Finset.card_univ, Fintype.card_fin] at hadd
        omega
      obtain ⟨S', hS', hcard⟩ := c6_safeRest_extend_parity G hSR1 2 (by omega)
      have hxy_ne : x ≠ y := G.ne_of_adj hxy
      have hS1_card : (insert x (insert y (∅ : Finset (Fin 18)))).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy_ne]),
            Finset.card_insert_of_notMem (Finset.notMem_empty y), Finset.card_empty]
      have h6 : Erdos151.H 18 ≤ S'.card := by omega
      exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G S' hS' h6

def c10_indepSets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  A.powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ G.Adj x y)

def c10_Z {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) : ℕ :=
  (c10_indepSets G A).card

def c10_sumCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) : ℕ :=
  ∑ I ∈ c10_indepSets G A, I.card

lemma c10_mem_indepSets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A I : Finset (Fin n)} :
    I ∈ c10_indepSets G A ↔ I ⊆ A ∧ G.IsIndepSet (I : Set (Fin n)) := by
  unfold c10_indepSets
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hind⟩
    refine ⟨hsub, fun x hx y hy hne => hind x hx y hy hne⟩
  · rintro ⟨hsub, hind⟩
    refine ⟨hsub, fun x hx y hy hne => hind hx hy hne⟩

lemma c10_Z_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    1 ≤ c10_Z G A := by
  refine Finset.one_le_card.mpr ⟨∅, ?_⟩
  rw [c10_mem_indepSets]
  exact ⟨Finset.empty_subset A, by simp⟩

lemma c10_Z_le_two_pow {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    c10_Z G A ≤ 2 ^ A.card := by
  unfold c10_Z c10_indepSets
  calc (A.powerset.filter _).card ≤ A.powerset.card := Finset.card_filter_le _ _
  _ = 2 ^ A.card := Finset.card_powerset A

lemma c10_nat_pow_bound {K : ℕ} (hK : 1 ≤ K) (y : ℕ) :
    K * (1 + 2 ^ y) ≤ K * 2 ^ (K + 1) + y * 2 ^ y := by
  by_cases hy : y ≤ K
  · have h1 : 1 ≤ 2 ^ y := Nat.one_le_two_pow
    have h2 : 1 + 2 ^ y ≤ 2 ^ (y + 1) := by
      rw [pow_succ]
      omega
    have h3 : 2 ^ (y + 1) ≤ 2 ^ (K + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : K * (1 + 2 ^ y) ≤ K * 2 ^ (K + 1) := Nat.mul_le_mul_left K (h2.trans h3)
    omega
  · have hyK : K ≤ y := by omega
    have h1 : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
    have h2 : K * 1 ≤ K * 2 ^ (K + 1) := Nat.mul_le_mul_left K h1
    have h3 : K * 2 ^ y ≤ y * 2 ^ y := Nat.mul_le_mul_right (2 ^ y) hyK
    calc K * (1 + 2 ^ y) = K * 1 + K * 2 ^ y := Nat.mul_add K 1 (2 ^ y)
    _ ≤ K * 2 ^ (K + 1) + y * 2 ^ y := Nat.add_le_add h2 h3

lemma c9_logShearer_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ c9_logShearer t := by
  unfold c9_logShearer
  have hlog : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
  positivity

lemma c9_logShearer_ode {t : ℝ} (ht : 0 ≤ t) :
    (t + 1) * c9_logShearer t + t * (t - 1) * c9_logShearerDeriv t ≤ 1 := by
  unfold c9_logShearer c9_logShearerDeriv
  have h1 : 0 < t + 1 := by linarith
  have hden : 0 < 4 * (t + 1) ^ 2 := by positivity
  have hlog_le : Real.log (t + 1) ≤ t := by
    have := Real.log_le_sub_one_of_pos h1
    linarith
  have hrew : (t + 1) * ((Real.log (t + 1) + 3 / 2) / (4 * (t + 1))) +
      t * (t - 1) * ((-1 / 2 - Real.log (t + 1)) / (4 * (t + 1) ^ 2)) =
      ((3 * t + 1) * Real.log (t + 1) + (t ^ 2 + 7 / 2 * t + 3 / 2)) / (4 * (t + 1) ^ 2) := by
    field_simp [ne_of_gt h1]
    ring
  rw [hrew, div_le_one hden]
  have hmul : (3 * t + 1) * Real.log (t + 1) ≤ (3 * t + 1) * t :=
    mul_le_mul_of_nonneg_left hlog_le (by linarith)
  nlinarith [sq_nonneg t]
