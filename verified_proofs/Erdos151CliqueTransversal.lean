import Mathlib

/-!
# Erdős Problem #151 — Clique Transversal Bounds Beyond `√(2n)`, Pure-`ℕ` Shearer 1995 `H(n) = Ω(√(n log₂ n))`, `K₄`-Free `ω(√n)` & Exact Ramsey Closures (`n ≤ 22`, `26`, `27`, `H(35) ≤ 8`)

Standalone, Mathlib-only Lean 4 formalization of **420 kernel-verified declarations**
(`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
proved across `26` autonomous proving cycles on **Erdős Problem #151** (Erdős–Gallai–Tuza 1992).

## Headline Verified Theorems Included (100% Mathlib-Only, `0 sorry`)
- **Exact Triangle-Free Closure & EGT `√(2n)` + Parity:** `c2_cliqueTransversal_triangleFree_le`, `c2_egt_sqrt_bound`, `c2_egt_parity_bound`.
- **Universal Beyond-`√(2n)` & Witness-Partition Edge-Clearing:** `c6_witnessPartition_noBigMaxClique`, `c9_complement_set_beats_sqrt`, `c9_complement_set_beats_sqrt_real`, `c23_complement_set_beats_sqrt_eventually`.
- **Pure-`ℕ` Shearer (1995) & `ω(√n)` Capstone:** `c18_H_ge_sqrt_log` (`H(n) = Ω(√(n log₂ n))`), `c17_c4Free_cliqueTransversal_beats_sqrt_classical`, `c17_k4Free_exists_noBigMaxClique_triFree_beats_sqrt` (`K₄`-free `ω(√n)`), and `c18_omega_sqrt_capstone`.
- **Kernel-Verified Bitmask Ramsey Engine & Exact Small-`n` Closures:** `c20_target_of_n_le_twentytwo` (complete closure for all `n ≤ 22`), `c21_target_of_n_26_27` (via `R(3,8) > 27`), `c21_target_of_n_le_27`, `c26_H_thirtyseven_le_nine`, `c26_H_seventy_le_sixteen`, and `c26_target_of_open_gap_ecc2_clean`.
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

abbrev Target : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), cliqueTransversalNumber G ≤ n - H n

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

lemma c11_edgeless_identities {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Y : Finset (Fin n)) (hY : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) :
    c10_Z G Y = 2 ^ Y.card ∧ 2 * c10_sumCard G Y = Y.card * 2 ^ Y.card := by
  have hEq : c10_indepSets G Y = Y.powerset := by
    ext I
    rw [c10_mem_indepSets, Finset.mem_powerset]
    constructor
    · exact fun h => h.1
    · intro hsub
      refine ⟨hsub, fun x hx y hy _ => hY x (hsub hx) y (hsub hy)⟩
  have hZ : c10_Z G Y = 2 ^ Y.card := by
    change (c10_indepSets G Y).card = 2 ^ Y.card
    rw [hEq, Finset.card_powerset]
  have hbij : ∑ I ∈ Y.powerset, I.card = ∑ I ∈ Y.powerset, (Y \ I).card := by
    refine Finset.sum_bij (fun I _ => Y \ I) ?_ ?_ ?_ ?_
    · intro I _
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro I1 hI1 I2 hI2 h
      have h1 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI1)
      have h2 := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI2)
      rw [← h1, ← h2, h]
    · intro I hI
      refine ⟨Y \ I, Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)
    · intro I hI
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)]
  have hpair : ∑ I ∈ Y.powerset, I.card + ∑ I ∈ Y.powerset, (Y \ I).card = Y.card * 2 ^ Y.card := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ I ∈ Y.powerset, I.card + (Y \ I).card = Y.card := by
      intro I hI
      rw [Nat.add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hI)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_powerset, smul_eq_mul, Nat.mul_comm]
  have hsum : 2 * c10_sumCard G Y = Y.card * 2 ^ Y.card := by
    change 2 * ∑ I ∈ c10_indepSets G Y, I.card = Y.card * 2 ^ Y.card
    rw [hEq]
    omega
  exact ⟨hZ, hsum⟩

lemma c11_clebsch_adj_iff (x y : Fin 16) :
    c9_clebschGraph.Adj x y ↔ c9_clebschGen (x.val ^^^ y.val) = true := by
  rfl

lemma c11_clebsch_P3_nonadj_one (a : Fin 16) (ha : a ∈ c9_clebschP3) :
    (c9_clebschP2.filter (fun y => !(c9_clebschGen (a.val ^^^ y.val)))).card ≤ 3 := by
  revert a ha
  decide

lemma c11_clebsch_P3_nonadj_two (a b : Fin 16) (ha : a ∈ c9_clebschP3) (hb : b ∈ c9_clebschP3)
    (hab : a ≠ b) :
    (c9_clebschP2.filter (fun y => !(c9_clebschGen (a.val ^^^ y.val)) && !(c9_clebschGen (b.val ^^^ y.val)))).card ≤ 1 := by
  revert a b ha hb hab
  decide

lemma c11_clebsch_P3_nonadj_three (a b c : Fin 16)
    (ha : a ∈ c9_clebschP3) (hb : b ∈ c9_clebschP3) (hc : c ∈ c9_clebschP3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ y ∈ c9_clebschP2,
      c9_clebschGen (a.val ^^^ y.val) = true ∨
      c9_clebschGen (b.val ^^^ y.val) = true ∨
      c9_clebschGen (c.val ^^^ y.val) = true := by
  revert a b c ha hb hc hab hac hbc
  decide

lemma c11_clebsch_P2_indep_le_three (S : Finset (Fin 16)) (hsub : S ⊆ c9_clebschP2)
    (hind : c9_clebschGraph.IsIndepSet (S : Set (Fin 16))) : S.card ≤ 3 := by
  have hpair : ∀ (x y : Fin 16), c9_clebschGen (x.val ^^^ y.val) = true → x ∈ S → y ∈ S → False := by
    intro x y hxy hx hy
    have hadj : c9_clebschGraph.Adj x y := (c11_clebsch_adj_iff x y).mpr hxy
    exact hind hx hy (c9_clebschGraph.ne_of_adj hadj) hadj
  have hpair_card : ∀ (a b : Fin 16), c9_clebschGen (a.val ^^^ b.val) = true →
      (S ∩ ({a, b} : Finset (Fin 16))).card ≤ 1 := by
    intro a b hab
    by_contra h
    have hne : a ≠ b := c9_clebschGraph.ne_of_adj ((c11_clebsch_adj_iff a b).mpr hab)
    have h2 : (S ∩ ({a, b} : Finset (Fin 16))).card = 2 := by
      have hle : (S ∩ ({a, b} : Finset (Fin 16))).card ≤ ({a, b} : Finset (Fin 16)).card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_pair hne] at hle
      omega
    have heq : S ∩ ({a, b} : Finset (Fin 16)) = {a, b} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2, Finset.card_pair hne])
    have ha : a ∈ S := (Finset.mem_inter.mp (by rw [heq]; exact Finset.mem_insert_self a {b})).1
    have hb : b ∈ S := (Finset.mem_inter.mp (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    exact hpair a b hab ha hb
  have h1 : (S ∩ ({3, 12} : Finset (Fin 16))).card ≤ 1 := hpair_card 3 12 (by decide)
  have h2 : (S ∩ ({5, 10} : Finset (Fin 16))).card ≤ 1 := hpair_card 5 10 (by decide)
  have h3 : (S ∩ ({6, 9} : Finset (Fin 16))).card ≤ 1 := hpair_card 6 9 (by decide)
  have hcov : c9_clebschP2 ⊆ ({3, 12} : Finset (Fin 16)) ∪ ({5, 10} : Finset (Fin 16)) ∪ ({6, 9} : Finset (Fin 16)) := by
    decide
  have hSsub : S ⊆ (S ∩ {3, 12}) ∪ (S ∩ {5, 10}) ∪ (S ∩ {6, 9}) := by
    intro x hx
    have hx2 := hcov (hsub hx)
    simp only [Finset.mem_union, Finset.mem_inter] at hx2 ⊢
    rcases hx2 with (h | h) | h
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩
  calc S.card
      ≤ ((S ∩ {3, 12}) ∪ (S ∩ {5, 10}) ∪ (S ∩ {6, 9})).card := Finset.card_le_card hSsub
    _ ≤ ((S ∩ {3, 12}) ∪ (S ∩ {5, 10})).card + (S ∩ {6, 9}).card := Finset.card_union_le _ _
    _ ≤ (S ∩ {3, 12}).card + (S ∩ {5, 10}).card + (S ∩ {6, 9}).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 3 := by omega

lemma c11_clebschShift_self (u : Fin 16) : c10_clebschShift u u = 0 := by
  revert u
  decide

lemma c12_clebsch_indep_le_five_of_zero (I : Finset (Fin 16))
    (hI : c9_clebschGraph.IsIndepSet (I : Set (Fin 16)))
    (h0 : (0 : Fin 16) ∈ I) : I.card ≤ 5 := by
  let J : Finset (Fin 16) := I.erase 0
  have hJcard : J.card + 1 = I.card := Finset.card_erase_add_one h0
  let J2 : Finset (Fin 16) := J ∩ c9_clebschP2
  let J3 : Finset (Fin 16) := J ∩ c9_clebschP3
  have hJsub : J ⊆ J2 ∪ J3 := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hxI : x ∈ I := (Finset.mem_erase.mp hx).2
    have hnadj : ¬ c9_clebschGraph.Adj 0 x := hI h0 hxI hx0.symm
    have hmem : x ∈ c9_clebschP2 ∪ c9_clebschP3 := c10_clebsch_nonadj_zero x hx0 hnadj
    rcases Finset.mem_union.mp hmem with h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h3⟩)
  have hJ_le : J.card ≤ J2.card + J3.card :=
    (Finset.card_le_card hJsub).trans (Finset.card_union_le J2 J3)
  have hJ2_subI : J2 ⊆ I :=
    (Finset.inter_subset_left.trans (Finset.erase_subset 0 I))
  have hJ3_subI : J3 ⊆ I :=
    (Finset.inter_subset_left.trans (Finset.erase_subset 0 I))
  have hJ2_ind : c9_clebschGraph.IsIndepSet (J2 : Set (Fin 16)) := by
    intro x hx y hy hxy
    exact hI (hJ2_subI hx) (hJ2_subI hy) hxy
  have hJ2_le3 : J2.card ≤ 3 :=
    c11_clebsch_P2_indep_le_three J2 Finset.inter_subset_right hJ2_ind
  have hP3_card : c9_clebschP3.card ≤ 4 := by decide
  have hJ3_le4 : J3.card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hP3_card
  have hdisj : Disjoint c9_clebschP2 c9_clebschP3 := by decide
  by_cases h3_le1 : J3.card ≤ 1
  · omega
  · by_cases h3_eq2 : J3.card = 2
    · rcases Finset.card_eq_two.mp h3_eq2 with ⟨a, b, hab, hJ3eq⟩
      have ha3 : a ∈ J3 := by rw [hJ3eq]; simp
      have hb3 : b ∈ J3 := by rw [hJ3eq]; simp
      have haP3 : a ∈ c9_clebschP3 := (Finset.mem_inter.mp ha3).2
      have hbP3 : b ∈ c9_clebschP3 := (Finset.mem_inter.mp hb3).2
      have hJ2_subF : J2 ⊆ c9_clebschP2.filter
          (fun y => !(c9_clebschGen (a.val ^^^ y.val)) && !(c9_clebschGen (b.val ^^^ y.val))) := by
        intro y hy
        have hyP2 : y ∈ c9_clebschP2 := (Finset.mem_inter.mp hy).2
        have hay : a ≠ y := fun h => Finset.disjoint_left.mp hdisj hyP2 (h ▸ haP3)
        have hby : b ≠ y := fun h => Finset.disjoint_left.mp hdisj hyP2 (h ▸ hbP3)
        have hna : ¬ c9_clebschGraph.Adj a y := hI (hJ3_subI ha3) (hJ2_subI hy) hay
        have hnb : ¬ c9_clebschGraph.Adj b y := hI (hJ3_subI hb3) (hJ2_subI hy) hby
        have hga : c9_clebschGen (a.val ^^^ y.val) = false :=
          Bool.eq_false_iff.mpr (fun h => hna ((c11_clebsch_adj_iff a y).mpr h))
        have hgb : c9_clebschGen (b.val ^^^ y.val) = false :=
          Bool.eq_false_iff.mpr (fun h => hnb ((c11_clebsch_adj_iff b y).mpr h))
        exact Finset.mem_filter.mpr ⟨hyP2, by simp only [hga, hgb]; rfl⟩
      have hJ2_le2 : J2.card ≤ 2 :=
        (Finset.card_le_card hJ2_subF).trans (by
          have h := c11_clebsch_P3_nonadj_two a b haP3 hbP3 hab
          omega)
      omega
    · have h2lt : 2 < J3.card := by omega
      rcases Finset.two_lt_card.mp h2lt with ⟨a, ha3, b, hb3, c, hc3, hab, hac, hbc⟩
      have haP3 : a ∈ c9_clebschP3 := (Finset.mem_inter.mp ha3).2
      have hbP3 : b ∈ c9_clebschP3 := (Finset.mem_inter.mp hb3).2
      have hcP3 : c ∈ c9_clebschP3 := (Finset.mem_inter.mp hc3).2
      have hJ2_empty : J2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hyP2 : y ∈ c9_clebschP2 := (Finset.mem_inter.mp hy).2
        have hay : a ≠ y := fun h => Finset.disjoint_left.mp hdisj hyP2 (h ▸ haP3)
        have hby : b ≠ y := fun h => Finset.disjoint_left.mp hdisj hyP2 (h ▸ hbP3)
        have hcy : c ≠ y := fun h => Finset.disjoint_left.mp hdisj hyP2 (h ▸ hcP3)
        have hna : ¬ c9_clebschGraph.Adj a y := hI (hJ3_subI ha3) (hJ2_subI hy) hay
        have hnb : ¬ c9_clebschGraph.Adj b y := hI (hJ3_subI hb3) (hJ2_subI hy) hby
        have hnc : ¬ c9_clebschGraph.Adj c y := hI (hJ3_subI hc3) (hJ2_subI hy) hcy
        rcases c11_clebsch_P3_nonadj_three a b c haP3 hbP3 hcP3 hab hac hbc y hyP2 with h | h | h
        · exact hna ((c11_clebsch_adj_iff a y).mpr h)
        · exact hnb ((c11_clebsch_adj_iff b y).mpr h)
        · exact hnc ((c11_clebsch_adj_iff c y).mpr h)
      have hJ2_zero : J2.card = 0 := by rw [hJ2_empty]; rfl
      omega

lemma c12_clebschGraph_indep_le_five (I : Finset (Fin 16))
    (hI : c9_clebschGraph.IsIndepSet (I : Set (Fin 16))) : I.card ≤ 5 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  · let f : Fin 16 → Fin 16 := c10_clebschShift u
    have hfinj : Function.Injective f := by
      intro x y hxy
      have := congrArg f hxy
      simpa only [f, c10_clebschShift_invol] using this
    let I' : Finset (Fin 16) := I.image f
    have hcard : I'.card = I.card := Finset.card_image_of_injective I hfinj
    have h0 : (0 : Fin 16) ∈ I' := by
      rw [← c11_clebschShift_self u]
      exact Finset.mem_image_of_mem f hu
    have hI' : c9_clebschGraph.IsIndepSet (I' : Set (Fin 16)) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg f h)
      rw [c10_clebschShift_adj]
      exact hI ha hb hab
    rw [← hcard]
    exact c12_clebsch_indep_le_five_of_zero I' hI' h0

lemma c12_sum_choose_le_pow (m t : ℕ) :
    (∑ j ∈ Finset.range (t + 1), m.choose j) ≤ (m + 1) ^ t := by
  rw [add_pow]
  apply Finset.sum_le_sum
  intro j hj
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : m.choose j ≤ m ^ j := by
    have hfac : 1 ≤ j.factorial := Nat.factorial_pos j
    have hmul : m.choose j ≤ j.factorial * m.choose j := Nat.le_mul_of_pos_left _ hfac
    rw [← Nat.descFactorial_eq_factorial_mul_choose] at hmul
    exact hmul.trans (Nat.descFactorial_le_pow m j)
  have h2 : 1 ≤ t.choose j := Nat.choose_pos hjt
  calc m.choose j ≤ m ^ j := h1
    _ = m ^ j * 1 ^ (t - j) * 1 := by simp
    _ ≤ m ^ j * 1 ^ (t - j) * t.choose j := Nat.mul_le_mul_left _ h2

lemma c12_H_sixteen_le : Erdos151.H 16 ≤ 5 := by
  unfold Erdos151.H
  apply csSup_le'
  intro k hk
  rcases hk c9_clebschGraph c10_clebschGraph_triangleFree with ⟨s, hs⟩
  have hle : s.card ≤ 5 := c12_clebschGraph_indep_le_five s hs.isIndepSet
  have hcard : s.card = k := hs.card_eq
  omega

lemma c12_target_of_n_le_sixteen (n : ℕ) (hn : n ≤ 16) (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  by_cases h13 : n ≤ 13
  · exact c2_target_of_n_le_thirteen n h13 G
  · have hHn5 : Erdos151.H n ≤ 5 := (c4_H_mono hn).trans c12_H_sixteen_le
    have hEGT : Erdos151.cliqueTransversalNumber G ≤ n - 5 :=
      c2_egt_parity_bound (n := n) (k := 5) (by omega) (by omega) G
    omega

def c12_OpenCoreProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 17 ≤ n → n ≠ 18 → ¬ G.CliqueFree 3 →
    (∀ (v : Fin n) (S : Finset (Fin n)), (∀ u ∈ S, G.Adj v u) → S.card < Erdos151.H n) →
    ∃ S : Finset (Fin n), Erdos151.H n ≤ S.card ∧ c1_NoBigMaxClique G S

lemma c12_target_of_open_gap (h_gap : c12_OpenCoreProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  classical
  intro n G
  by_cases h16 : n ≤ 16
  · exact c12_target_of_n_le_sixteen n h16 G
  · by_cases h18 : n = 18
    · subst h18
      exact c10_toy_n18_cliqueTransversal_le_sub_H G
    · by_cases htf : G.CliqueFree 3
      · exact c2_cliqueTransversal_triangleFree_le n G htf
      · by_cases hdeg : ∃ (v : Fin n) (S : Finset (Fin n)),
            (∀ u ∈ S, G.Adj v u) ∧ Erdos151.H n ≤ S.card
        · rcases hdeg with ⟨v, S, hSadj, hScard⟩
          exact c5_target_of_complement_set_ge_H G
            ⟨S, c5_noBigMaxClique_subset_nhd G v S hSadj, hScard⟩
        · have hlow : ∀ (v : Fin n) (S : Finset (Fin n)),
              (∀ u ∈ S, G.Adj v u) → S.card < Erdos151.H n := by
            intro v S hSadj
            by_contra hge
            exact hdeg ⟨v, S, hSadj, Nat.le_of_not_lt hge⟩
          rcases h_gap n G (by omega) h18 htf hlow with ⟨S, hScard, hSno⟩
          exact c5_target_of_complement_set_ge_H G ⟨S, hSno, hScard⟩

lemma c12_bernoulli_step (M t : ℕ) (hM : 2 * (t * t) < M) :
    (M + t) ^ t < 2 * M ^ t := by
  have haux : ∀ k : ℕ, k * t ≤ M → (M + t) ^ k * (M - k * t) ≤ M ^ k * M := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk' : k * t ≤ M := by
        have : k * t ≤ (k + 1) * t := Nat.mul_le_mul_right t (Nat.le_succ k)
        omega
      have hsub : M - k * t = (M - (k + 1) * t) + t := by
        have : (k + 1) * t = k * t + t := Nat.succ_mul k t
        omega
      have ha : M - (k + 1) * t ≤ M := Nat.sub_le M _
      have hstep : (M + t) * (M - (k + 1) * t) ≤ M * (M - k * t) := by
        rw [hsub, Nat.add_mul, Nat.mul_add]
        have hta : t * (M - (k + 1) * t) ≤ M * t := by
          rw [Nat.mul_comm M t]
          exact Nat.mul_le_mul_left t ha
        omega
      calc (M + t) ^ (k + 1) * (M - (k + 1) * t)
          = (M + t) ^ k * ((M + t) * (M - (k + 1) * t)) := by rw [pow_succ, mul_assoc]
        _ ≤ (M + t) ^ k * (M * (M - k * t)) := Nat.mul_le_mul_left _ hstep
        _ = M * ((M + t) ^ k * (M - k * t)) := by rw [← mul_assoc, mul_comm ((M + t) ^ k) M, mul_assoc]
        _ ≤ M * (M ^ k * M) := Nat.mul_le_mul_left M (ih hk')
        _ = M ^ (k + 1) * M := by rw [pow_succ, ← mul_assoc, mul_comm M (M ^ k), mul_assoc]
  have htt : t * t ≤ M := by omega
  have hmain := haux t htt
  have hMpos : 0 < M := by omega
  have hMlt : M < 2 * (M - t * t) := by omega
  have hpow_pos : 0 < (M + t) ^ t := Nat.pos_of_ne_zero (by positivity)
  have hlt : (M + t) ^ t * M < 2 * M ^ t * M := by
    calc (M + t) ^ t * M
        < (M + t) ^ t * (2 * (M - t * t)) := Nat.mul_lt_mul_of_pos_left hMlt hpow_pos
      _ = 2 * ((M + t) ^ t * (M - t * t)) := by rw [← mul_assoc, mul_comm ((M + t) ^ t) 2, mul_assoc]
      _ ≤ 2 * (M ^ t * M) := Nat.mul_le_mul_left 2 hmain
      _ = 2 * M ^ t * M := by rw [mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right hlt

lemma c12_pow_two_gt_shearer (t r L : ℕ) (hr : 5 ≤ r) (ht1 : 1 ≤ t)
    (htr : t ≤ 2 ^ r) (hL : 4 * t * r ≤ L) :
    2 * ((2 + L) * t + 1) ^ t < 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base =>
    have h1 : (2 + 4 * t * r) * t + 1 ≤ 8 * r * t * t := by
      have hrt : 5 * t ≤ r * t := Nat.mul_le_mul_right t hr
      have hrtt : r * t ≤ r * t * t := Nat.le_mul_of_pos_right _ ht1
      have heq1 : (2 + 4 * t * r) * t + 1 = 2 * t + 1 + 4 * (r * t * t) := by ring
      have heq2 : 8 * r * t * t = 4 * (r * t * t) + 4 * (r * t * t) := by ring
      omega
    have hr2 : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
    have h2 : 8 * r * t * t ≤ 2 ^ (3 * r + 3) := by
      have h8 : (8 : ℕ) = 2 ^ 3 := by decide
      have hprod : 2 ^ 3 * r * t * t ≤ 2 ^ 3 * 2 ^ r * 2 ^ r * 2 ^ r := by
        have ha : 2 ^ 3 * r ≤ 2 ^ 3 * 2 ^ r := Nat.mul_le_mul_left _ hr2
        have hb : 2 ^ 3 * r * t ≤ 2 ^ 3 * 2 ^ r * 2 ^ r := Nat.mul_le_mul ha htr
        exact Nat.mul_le_mul hb htr
      have hexp : 2 ^ 3 * 2 ^ r * 2 ^ r * 2 ^ r = 2 ^ (3 * r + 3) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      rw [h8]
      exact hprod.trans_eq hexp
    have h3 : ((2 + 4 * t * r) * t + 1) ^ t ≤ (2 ^ (3 * r + 3)) ^ t :=
      Nat.pow_le_pow_left (h1.trans h2) t
    have h4 : 2 * ((2 + 4 * t * r) * t + 1) ^ t ≤ 2 ^ (1 + (3 * r + 3) * t) := by
      calc 2 * ((2 + 4 * t * r) * t + 1) ^ t
          ≤ 2 * (2 ^ (3 * r + 3)) ^ t := Nat.mul_le_mul_left 2 h3
        _ = 2 ^ 1 * 2 ^ ((3 * r + 3) * t) := by rw [pow_one, ← pow_mul]
        _ = 2 ^ (1 + (3 * r + 3) * t) := by rw [← pow_add]
    have hexp_lt : 1 + (3 * r + 3) * t < 4 * t * r := by
      have hrt : 5 * t ≤ r * t := Nat.mul_le_mul_right t hr
      have heq1 : (3 * r + 3) * t = 3 * (r * t) + 3 * t := by ring
      have heq2 : 4 * t * r = 4 * (r * t) := by ring
      omega
    exact h4.trans_lt (Nat.pow_lt_pow_right (by omega) hexp_lt)
  | succ k hk ih =>
    have h2tk : 2 * t ≤ k := by
      have h5 : 4 * t * 5 ≤ 4 * t * r := Nat.mul_le_mul_left (4 * t) hr
      omega
    have hM : 2 * (t * t) < (2 + k) * t + 1 := by
      have hkt : (2 * t) * t ≤ k * t := Nat.mul_le_mul_right t h2tk
      have heq : (2 + k) * t + 1 = 2 * t + k * t + 1 := by ring
      have hmul : 2 * (t * t) = (2 * t) * t := (Nat.mul_assoc 2 t t).symm
      omega
    have hstep : ((2 + k) * t + 1 + t) ^ t < 2 * ((2 + k) * t + 1) ^ t :=
      c12_bernoulli_step ((2 + k) * t + 1) t hM
    have heq : (2 + (k + 1)) * t + 1 = (2 + k) * t + 1 + t := by ring
    rw [heq, pow_succ']
    calc 2 * ((2 + k) * t + 1 + t) ^ t
        < 2 * (2 * ((2 + k) * t + 1) ^ t) := Nat.mul_lt_mul_of_pos_left hstep (by omega)
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)

def c12_nonNbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  A.filter (fun u => u ≠ x ∧ ¬ G.Adj x u)

def c12_availNbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (x : Fin n) (R : Finset (Fin n)) : Finset (Fin n) :=
  A.filter (fun y => G.Adj x y ∧ ∀ r ∈ R, ¬ G.Adj r y)

lemma c12_sumCard_double_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (Δ : ℕ)
    (hΔ : ∀ y ∈ A, (A.filter (G.Adj y)).card ≤ Δ) :
    (∑ x ∈ A, ((c10_indepSets G A).filter (fun I => x ∈ I)).card) = c10_sumCard G A ∧
    (∑ x ∈ A, ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card) ≤ Δ * c10_sumCard G A := by
  constructor
  · calc (∑ x ∈ A, ((c10_indepSets G A).filter (fun I => x ∈ I)).card)
        = ∑ x ∈ A, ∑ I ∈ c10_indepSets G A, if x ∈ I then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.card_filter]
      _ = ∑ I ∈ c10_indepSets G A, ∑ x ∈ A, if x ∈ I then 1 else 0 := Finset.sum_comm
      _ = c10_sumCard G A := by
          unfold c10_sumCard
          apply Finset.sum_congr rfl
          intro I hI
          have hIA : I ⊆ A := ((c10_mem_indepSets G).mp hI).1
          rw [← Finset.card_filter]
          have hfeq : A.filter (fun x => x ∈ I) = I := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hIA h, h⟩⟩
          rw [hfeq]
  · calc (∑ x ∈ A, ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card)
        = ∑ I ∈ c10_indepSets G A, ∑ x ∈ A, (I.filter (G.Adj x)).card := Finset.sum_comm
      _ = ∑ I ∈ c10_indepSets G A, ∑ y ∈ I, (A.filter (G.Adj y)).card := by
          apply Finset.sum_congr rfl
          intro I _
          calc (∑ x ∈ A, (I.filter (G.Adj x)).card)
              = ∑ x ∈ A, ∑ y ∈ I, if G.Adj x y then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro x _
                rw [Finset.card_filter]
            _ = ∑ y ∈ I, ∑ x ∈ A, if G.Adj x y then 1 else 0 := Finset.sum_comm
            _ = ∑ y ∈ I, (A.filter (G.Adj y)).card := by
                apply Finset.sum_congr rfl
                intro y _
                rw [Finset.card_filter]
                apply Finset.sum_congr rfl
                intro x _
                by_cases h : G.Adj x y
                · simp only [h, h.symm, ite_true]
                · have h' : ¬ G.Adj y x := fun h1 => h h1.symm
                  simp only [h, h', ite_false]
      _ ≤ ∑ I ∈ c10_indepSets G A, ∑ _y ∈ I, Δ := by
          apply Finset.sum_le_sum
          intro I hI
          have hIA : I ⊆ A := ((c10_mem_indepSets G).mp hI).1
          apply Finset.sum_le_sum
          intro y hy
          exact hΔ y (hIA hy)
      _ = Δ * c10_sumCard G A := by
          unfold c10_sumCard
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro I _
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

lemma c13_L_mul_one_add_pow_le (L k : ℕ) (hL : 1 ≤ L) :
    L * (1 + 2 ^ k) ≤ L * 2 ^ L + k * 2 ^ k := by
  by_cases hk : k < L
  · have h1 : 1 + 2 ^ k ≤ 2 ^ (k + 1) := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
    have h2 : 2 ^ (k + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hk
    have h3 : L * (1 + 2 ^ k) ≤ L * 2 ^ L := Nat.mul_le_mul_left L (le_trans h1 h2)
    omega
  · have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h2 : L * 1 ≤ L * 2 ^ L := Nat.mul_le_mul_left L h1
    have h3 : L * 2 ^ k ≤ k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
    rw [Nat.mul_add]
    omega

lemma c13_two_mul_one_add_pow_le (k : ℕ) : 2 * (1 + 2 ^ k) ≤ 4 + k * 2 ^ k := by
  by_cases hk : k < 2
  · interval_cases k <;> norm_num
  · have h : 2 * 2 ^ k ≤ k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
    omega

lemma c14_sixteen_mul_add_four_le_two_pow (r : ℕ) (hr : 7 ≤ r) : 16 * r + 4 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : 7 ≤ k
    · have h1 := ih hk
      have h2 : 16 ≤ 2 ^ k := by
        have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [pow_succ]
      omega
    · have hk6 : k = 6 := by omega
      subst hk6
      norm_num

lemma c14_step3B_params {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let m := Nat.log 2 n
    let r := Nat.log 2 m
    let L := (m - 4) / 4
    let t := L / (4 * r)
    let Δ := Nat.sqrt (t * n / 8)
    5 ≤ r ∧ 1 ≤ t ∧ t ≤ 2 ^ r ∧ 4 * t * r ≤ L ∧
    t * 2 ^ L ≤ Δ ∧ 8 * Δ ^ 2 ≤ t * n ∧ m * n ≤ 4096 * r * Δ ^ 2 := by
  intro m r L t Δ
  have hm128 : 128 ≤ m := Nat.le_log_of_pow_le (by omega) hn
  have hm_pow : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hr7 : 7 ≤ r := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 7 ≤ m)
  have hr_pow : 2 ^ r ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : m < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have h16r : 16 * r + 4 ≤ 2 ^ r := c14_sixteen_mul_add_four_le_two_pow r hr7
  have hL_ge : 4 * r ≤ L := by
    have : 16 * r ≤ m - 4 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have ht1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h4tr : 4 * t * r ≤ L := by
    have h : 4 * r * t ≤ L := Nat.mul_div_le L (4 * r)
    have hcomm : 4 * t * r = 4 * r * t := by ring
    omega
  have htr : t ≤ 2 ^ r := by
    have h1 : 4 * r * t ≤ m := by
      have hcomm : 4 * r * t = 4 * t * r := by ring
      omega
    have h2 : 2 * t ≤ 4 * r * t := Nat.mul_le_mul_right t (by omega : 2 ≤ 4 * r)
    rw [pow_succ] at hm_lt
    omega
  have ht_le_L : t ≤ L := Nat.div_le_self L (4 * r)
  have hL_le_pow : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
  have h3L : 3 * L + 3 ≤ m := by omega
  have hpow_le_n : 2 ^ (3 * L + 3) ≤ n := le_trans (Nat.pow_le_pow_right (by omega) h3L) hm_pow
  have h_sq_le : 8 * t * 2 ^ L * 2 ^ L ≤ n := by
    have htl : t ≤ 2 ^ L := le_trans ht_le_L hL_le_pow
    have h0 : 8 * t ≤ 2 ^ 3 * 2 ^ L := by
      have : 2 ^ 3 = 8 := by norm_num
      omega
    have h1 : 8 * t * 2 ^ L * 2 ^ L ≤ 2 ^ 3 * 2 ^ L * 2 ^ L * 2 ^ L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h0)
    have h2 : 2 ^ 3 * 2 ^ L * 2 ^ L * 2 ^ L = 2 ^ (3 * L + 3) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    exact le_trans h1 (h2 ▸ hpow_le_n)
  have ht2L_le_Δ : t * 2 ^ L ≤ Δ := by
    apply Nat.le_sqrt.2
    have hmul : 8 * ((t * 2 ^ L) * (t * 2 ^ L)) ≤ t * n := by
      have : 8 * ((t * 2 ^ L) * (t * 2 ^ L)) = t * (8 * t * 2 ^ L * 2 ^ L) := by ring
      rw [this]
      exact Nat.mul_le_mul_left t h_sq_le
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hΔ1 : 1 ≤ Δ :=
    le_trans (Nat.mul_le_mul ht1 (Nat.one_le_pow L 2 (by omega))) ht2L_le_Δ
  have h8Δ2 : 8 * Δ ^ 2 ≤ t * n := by
    have hsq : Δ * Δ ≤ t * n / 8 := Nat.sqrt_le (t * n / 8)
    have hdiv : 8 * (t * n / 8) ≤ t * n := Nat.mul_div_le (t * n) 8
    have : Δ ^ 2 = Δ * Δ := by ring
    omega
  have htn_le : t * n ≤ 64 * Δ ^ 2 := by
    have hlt : t * n / 8 < (Δ + 1) * (Δ + 1) := Nat.lt_succ_sqrt (t * n / 8)
    have h1 : t * n < 8 * ((Δ + 1) * (Δ + 1)) := by omega
    have h2 : (Δ + 1) * (Δ + 1) ≤ 4 * Δ ^ 2 := by nlinarith
    omega
  have hm_le : m ≤ 64 * r * t := by
    have hL_lt : L < 4 * r * (t + 1) := Nat.lt_mul_div_succ L (by omega : 0 < 4 * r)
    have hL_le : L ≤ 4 * r * (2 * t) :=
      le_trans (le_of_lt hL_lt) (Nat.mul_le_mul_left (4 * r) (by omega))
    have hm_L : m ≤ 5 * L := by omega
    calc m ≤ 5 * L := hm_L
      _ ≤ 5 * (4 * r * (2 * t)) := Nat.mul_le_mul_left 5 hL_le
      _ = 40 * (r * t) := by ring
      _ ≤ 64 * (r * t) := by omega
      _ = 64 * r * t := by ring
  have hmn : m * n ≤ 4096 * r * Δ ^ 2 := by
    have h1 : m * n ≤ (64 * r * t) * n := Nat.mul_le_mul_right n hm_le
    have h2 : (64 * r * t) * n = 64 * r * (t * n) := by ring
    have h3 : 64 * r * (t * n) ≤ 64 * r * (64 * Δ ^ 2) := Nat.mul_le_mul_left (64 * r) htn_le
    have h4 : 64 * r * (64 * Δ ^ 2) = 4096 * r * Δ ^ 2 := by ring
    omega
  exact ⟨by omega, ht1, htr, h4tr, ht2L_le_Δ, h8Δ2, hmn⟩

lemma c14_indepSets_fiber_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (x : Fin n) (hx : x ∈ A) :
    ((c10_indepSets G A).filter (fun I => x ∈ I)).card =
      c10_Z G (c12_nonNbrs G A x) := by
  have heq : (c10_indepSets G A).filter (fun I => x ∈ I) =
      (c10_indepSets G (c12_nonNbrs G A x)).image (fun R => insert x R) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_image, c10_mem_indepSets]
    constructor
    · rintro ⟨⟨hIA, hIind⟩, hxI⟩
      refine ⟨I.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxI⟩
      · intro y hy
        rw [Finset.mem_erase] at hy
        exact Finset.mem_filter.mpr ⟨hIA hy.2, hy.1, fun hadj => hIind hxI hy.2 hy.1.symm hadj⟩
      · intro u hu v hv huv hadj
        exact hIind (Finset.mem_of_mem_erase (Finset.mem_coe.mp hu))
          (Finset.mem_of_mem_erase (Finset.mem_coe.mp hv)) huv hadj
    · rintro ⟨R, ⟨hRsub, hRind⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self x R⟩
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hyR
        · exact hx
        · exact (Finset.mem_filter.mp (hRsub hyR)).1
      · intro u hu v hv huv hadj
        rw [Finset.mem_coe, Finset.mem_insert] at hu hv
        rcases hu with rfl | huR <;> rcases hv with rfl | hvR
        · exact huv rfl
        · exact (Finset.mem_filter.mp (hRsub hvR)).2.2 hadj
        · exact (Finset.mem_filter.mp (hRsub huR)).2.2 hadj.symm
        · exact hRind huR hvR huv hadj
  rw [heq, Finset.card_image_of_injOn]
  · rfl
  · intro R1 hR1 R2 hR2 hins
    have hx1 : x ∉ R1 := fun h =>
      (Finset.mem_filter.mp (((c10_mem_indepSets G).mp (Finset.mem_coe.mp hR1)).1 h)).2.1 rfl
    have hx2 : x ∉ R2 := fun h =>
      (Finset.mem_filter.mp (((c10_mem_indepSets G).mp (Finset.mem_coe.mp hR2)).1 h)).2.1 rfl
    have := congrArg (fun S => S.erase x) hins
    simpa only [Finset.erase_insert hx1, Finset.erase_insert hx2] using this

lemma c14_union_filter_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (x : Fin n) (R J : Finset (Fin n))
    (hR : R ⊆ c12_nonNbrs G A x) (hJ : J ⊆ c12_availNbrs G A x R) :
    (R ∪ J).filter (G.Adj x) = J := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hyR | hyJ, hadj⟩
    · exact False.elim ((Finset.mem_filter.mp (hR hyR)).2.2 hadj)
    · exact hyJ
  · intro hyJ
    exact ⟨Or.inr hyJ, (Finset.mem_filter.mp (hJ hyJ)).2.1⟩

lemma c14_sqrtLog_params {n : ℕ} (hn : 2 ^ 16 ≤ n) :
    let m := Nat.log 2 n
    let L := (m - 4) / 4
    let Δ := Nat.sqrt (L * n / 8)
    1 ≤ L ∧ L * 2 ^ L ≤ Δ ∧ 1 ≤ Δ ∧ 8 * Δ ^ 2 ≤ L * n ∧ m * n ≤ 256 * Δ ^ 2 := by
  intro m L Δ
  have hm16 : 16 ≤ m := Nat.le_log_of_pow_le (by omega) hn
  have hm_pow : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL3 : 3 ≤ L := by omega
  have hL_le_pow : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
  have h3L : 3 * L + 3 ≤ m := by omega
  have hpow_le_n : 2 ^ (3 * L + 3) ≤ n := le_trans (Nat.pow_le_pow_right (by omega) h3L) hm_pow
  have h_sq_le : 8 * L * 2 ^ L * 2 ^ L ≤ n := by
    have h1 : 8 * L ≤ 2 ^ 3 * 2 ^ L := by
      have : 2 ^ 3 = 8 := by norm_num
      omega
    have h2 : 8 * L * 2 ^ L * 2 ^ L ≤ 2 ^ 3 * 2 ^ L * 2 ^ L * 2 ^ L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    have h3 : 2 ^ 3 * 2 ^ L * 2 ^ L * 2 ^ L = 2 ^ (3 * L + 3) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    exact le_trans h2 (h3 ▸ hpow_le_n)
  have hL2L_le_Δ : L * 2 ^ L ≤ Δ := by
    apply Nat.le_sqrt.2
    have hmul : 8 * ((L * 2 ^ L) * (L * 2 ^ L)) ≤ L * n := by
      have : 8 * ((L * 2 ^ L) * (L * 2 ^ L)) = L * (8 * L * 2 ^ L * 2 ^ L) := by ring
      rw [this]
      exact Nat.mul_le_mul_left L h_sq_le
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hΔ1 : 1 ≤ Δ :=
    le_trans (Nat.mul_le_mul (by omega : 1 ≤ L) (Nat.one_le_pow L 2 (by omega))) hL2L_le_Δ
  have h8Δ2 : 8 * Δ ^ 2 ≤ L * n := by
    have hsq : Δ * Δ ≤ L * n / 8 := Nat.sqrt_le (L * n / 8)
    have hdiv : 8 * (L * n / 8) ≤ L * n := Nat.mul_div_le (L * n) 8
    have : Δ ^ 2 = Δ * Δ := by ring
    omega
  have hLn_le : L * n ≤ 32 * Δ ^ 2 := by
    have hlt : L * n / 8 < (Δ + 1) * (Δ + 1) := Nat.lt_succ_sqrt (L * n / 8)
    have h1 : L * n < 8 * ((Δ + 1) * (Δ + 1)) := by omega
    have h2 : (Δ + 1) * (Δ + 1) ≤ 4 * Δ ^ 2 := by nlinarith
    omega
  have hm_le : m ≤ 7 * L := by omega
  have hmn : m * n ≤ 256 * Δ ^ 2 := by
    calc m * n ≤ (7 * L) * n := Nat.mul_le_mul_right n hm_le
      _ = 7 * (L * n) := by ring
      _ ≤ 7 * (32 * Δ ^ 2) := Nat.mul_le_mul_left 7 hLn_le
      _ ≤ 256 * Δ ^ 2 := by omega
  exact ⟨by omega, hL2L_le_Δ, hΔ1, h8Δ2, hmn⟩

lemma c14_exists_indep_ge_of_avg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (Δ : ℕ) (havg : Δ * c10_Z G A ≤ c10_sumCard G A) :
    ∃ I ∈ c10_indepSets G A, Δ ≤ I.card := by
  by_contra hall
  push Not at hall
  have hlt_sum : c10_sumCard G A + c10_Z G A ≤ Δ * c10_Z G A := by
    have h1 : c10_sumCard G A + c10_Z G A = ∑ I ∈ c10_indepSets G A, (I.card + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]; rfl
    have h2 : Δ * c10_Z G A = ∑ _I ∈ c10_indepSets G A, Δ := by
      simp only [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    rw [h1, h2]
    exact Finset.sum_le_sum fun I hI => hall I hI
  have hZ_pos : 1 ≤ c10_Z G A := c10_Z_pos G A
  omega

lemma c15_maxDeg_Z_vs_sumCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (c : ℕ) (hdeg : ∀ y ∈ A, (A.filter (G.Adj y)).card ≤ c) :
    A.card * c10_Z G A ≤ (2 + c) * c10_sumCard G A := by
  have hpoint : ∀ x ∈ A,
      c10_Z G A ≤
        2 * ((c10_indepSets G A).filter (fun I => x ∈ I)).card +
        ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card := by
    intro x hx
    set S_in := (c10_indepSets G A).filter (fun I => x ∈ I)
    set S_out := (c10_indepSets G A).filter (fun I => x ∉ I)
    set S_zero := S_out.filter (fun I => (I.filter (G.Adj x)).card = 0)
    set S_pos := S_out.filter (fun I => ¬ ((I.filter (G.Adj x)).card = 0))
    have h1 : c10_Z G A = S_in.card + S_out.card := by
      rw [c10_Z, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
      exact (Finset.sum_filter_add_sum_filter_not (c10_indepSets G A) (fun I => x ∈ I) (fun _ => 1)).symm
    have h2 : S_out.card = S_zero.card + S_pos.card := by
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
      exact (Finset.sum_filter_add_sum_filter_not S_out (fun I => (I.filter (G.Adj x)).card = 0) (fun _ => 1)).symm
    have hzero_le : S_zero.card ≤ S_in.card := by
      refine Finset.card_le_card_of_injOn (fun I => insert x I) ?_ ?_
      · intro I hI
        simp only [Finset.mem_coe, S_zero, S_out, S_in, Finset.mem_filter] at hI ⊢
        rcases hI with ⟨⟨hI_ind, _hxI⟩, hcard0⟩
        have hI_prop := (c10_mem_indepSets G).mp hI_ind
        have hno_adj : ∀ y ∈ I, ¬ G.Adj x y := by
          intro y hy hxy
          have hmem : y ∈ I.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hy, hxy⟩
          exact Finset.card_ne_zero.mpr ⟨y, hmem⟩ hcard0
        refine ⟨?_, Finset.mem_insert_self x I⟩
        rw [c10_mem_indepSets]
        refine ⟨Finset.insert_subset hx hI_prop.1, ?_⟩
        intro y hy z hz hyz
        simp only [Finset.mem_coe, Finset.mem_insert] at hy hz
        rcases hy with rfl | hyI <;> rcases hz with rfl | hzI
        · exact (hyz rfl).elim
        · exact hno_adj z hzI
        · intro hadj
          exact hno_adj y hyI hadj.symm
        · exact hI_prop.2 hyI hzI hyz
      · intro I₁ hI₁ I₂ hI₂ hEq
        simp only [Finset.mem_coe, S_zero, S_out, Finset.mem_filter] at hI₁ hI₂
        dsimp only at hEq
        have h1' : (insert x I₁).erase x = I₁ := Finset.erase_insert hI₁.1.2
        have h2' : (insert x I₂).erase x = I₂ := Finset.erase_insert hI₂.1.2
        rw [← h1', ← h2', hEq]
    have hpos_le : S_pos.card ≤ ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card := by
      calc S_pos.card
          = ∑ _I ∈ S_pos, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ I ∈ S_pos, (I.filter (G.Adj x)).card := by
            refine Finset.sum_le_sum fun I hI => ?_
            simp only [S_pos, Finset.mem_filter] at hI
            omega
        _ ≤ ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card := by
            refine Finset.sum_le_sum_of_subset ?_
            intro I hI
            simp only [S_pos, S_out, Finset.mem_filter] at hI
            exact hI.1.1
    omega
  have hsum := Finset.sum_le_sum hpoint
  have hdc := c12_sumCard_double_count G A c hdeg
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hdc.1] at hsum
  have h2 := hdc.2
  have hmul : (2 + c) * c10_sumCard G A = 2 * c10_sumCard G A + c * c10_sumCard G A := by ring
  omega

lemma c15_fiber_out_eq_image {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (x : Fin n)
    (R : Finset (Fin n)) (hR : R ∈ c10_indepSets G (c12_nonNbrs G A x)) :
    ((c10_indepSets G A).filter (fun I => x ∉ I)).filter
      (fun I => I \ A.filter (G.Adj x) = R) =
    (c10_indepSets G (c12_availNbrs G A x R)).image (fun J => R ∪ J) := by
  have hR_prop := (c10_mem_indepSets G).mp hR
  apply Finset.Subset.antisymm
  · intro I hI
    simp only [Finset.mem_filter] at hI
    rcases hI with ⟨⟨hI_ind, _hxI⟩, hI_sdiff⟩
    have hI_prop := (c10_mem_indepSets G).mp hI_ind
    refine Finset.mem_image.mpr ⟨I.filter (G.Adj x), ?_, ?_⟩
    · rw [c10_mem_indepSets]
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_filter] at hy
        simp only [c12_availNbrs, Finset.mem_filter]
        refine ⟨hI_prop.1 hy.1, hy.2, fun r hr => ?_⟩
        have hrI : r ∈ I := by
          rw [← hI_sdiff] at hr
          exact (Finset.mem_sdiff.mp hr).1
        intro hradj
        exact hI_prop.2 hrI hy.1 (G.ne_of_adj hradj) hradj
      · intro y hy z hz hyz
        simp only [Finset.mem_coe, Finset.mem_filter] at hy hz
        exact hI_prop.2 hy.1 hz.1 hyz
    · ext y
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (hyR | ⟨hyI, _⟩)
        · rw [← hI_sdiff] at hyR
          exact (Finset.mem_sdiff.mp hyR).1
        · exact hyI
      · intro hyI
        by_cases hxy : G.Adj x y
        · exact Or.inr ⟨hyI, hxy⟩
        · left
          rw [← hI_sdiff, Finset.mem_sdiff]
          refine ⟨hyI, ?_⟩
          simp only [Finset.mem_filter, not_and]
          intro _
          exact hxy
  · intro I hI
    rcases Finset.mem_image.mp hI with ⟨J, hJ, rfl⟩
    have hJ_prop := (c10_mem_indepSets G).mp hJ
    simp only [Finset.mem_filter]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [c10_mem_indepSets]
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Finset.mem_union.mp hy with hyR | hyJ
        · exact (Finset.mem_filter.mp (hR_prop.1 hyR)).1
        · exact (Finset.mem_filter.mp (hJ_prop.1 hyJ)).1
      · intro y hy z hz hyz
        simp only [Finset.mem_coe, Finset.mem_union] at hy hz
        rcases hy with hyR | hyJ <;> rcases hz with hzR | hzJ
        · exact hR_prop.2 hyR hzR hyz
        · exact (Finset.mem_filter.mp (hJ_prop.1 hzJ)).2.2 y hyR
        · intro hadj
          exact (Finset.mem_filter.mp (hJ_prop.1 hyJ)).2.2 z hzR hadj.symm
        · exact hJ_prop.2 hyJ hzJ hyz
    · intro hxRJ
      rcases Finset.mem_union.mp hxRJ with hxR | hxJ
      · exact (Finset.mem_filter.mp (hR_prop.1 hxR)).2.1 rfl
      · exact G.ne_of_adj (Finset.mem_filter.mp (hJ_prop.1 hxJ)).2.1 rfl
    · ext y
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hyR | hyJ, hnot⟩
        · exact hyR
        · exfalso
          have hyA := Finset.mem_filter.mp (hJ_prop.1 hyJ)
          exact hnot ⟨hyA.1, hyA.2.1⟩
      · intro hyR
        have hyA := Finset.mem_filter.mp (hR_prop.1 hyR)
        exact ⟨Or.inl hyR, fun h => hyA.2.2 h.2⟩

lemma c15_indepSets_fiber_Z {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (x : Fin n) (hx : x ∈ A) :
    c10_Z G A =
      ∑ R ∈ c10_indepSets G (c12_nonNbrs G A x),
        (1 + c10_Z G (c12_availNbrs G A x R)) := by
  have hsplit :
      c10_Z G A =
        ((c10_indepSets G A).filter (fun I => x ∈ I)).card +
        ((c10_indepSets G A).filter (fun I => x ∉ I)).card := by
    rw [c10_Z, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact (Finset.sum_filter_add_sum_filter_not (c10_indepSets G A) (fun I => x ∈ I) (fun _ => 1)).symm
  have hmem :
      ((c10_indepSets G A).filter (fun I => x ∈ I)).card =
        ∑ _R ∈ c10_indepSets G (c12_nonNbrs G A x), 1 := by
    rw [c14_indepSets_fiber_mem G A x hx, c10_Z, Finset.sum_const, smul_eq_mul, mul_one]
  have hout :
      ((c10_indepSets G A).filter (fun I => x ∉ I)).card =
        ∑ R ∈ c10_indepSets G (c12_nonNbrs G A x), c10_Z G (c12_availNbrs G A x R) := by
    rw [Finset.card_eq_sum_ones]
    have hmaps : ∀ I ∈ (c10_indepSets G A).filter (fun I => x ∉ I),
        I \ A.filter (G.Adj x) ∈ c10_indepSets G (c12_nonNbrs G A x) := by
      intro I hI
      simp only [Finset.mem_filter] at hI
      have hI_prop := (c10_mem_indepSets G).mp hI.1
      rw [c10_mem_indepSets]
      refine ⟨?_, ?_⟩
      · intro y hy
        have hy' := Finset.mem_sdiff.mp hy
        simp only [c12_nonNbrs, Finset.mem_filter]
        refine ⟨hI_prop.1 hy'.1, fun h => hI.2 (h ▸ hy'.1), fun hxy => hy'.2 ?_⟩
        exact Finset.mem_filter.mpr ⟨hI_prop.1 hy'.1, hxy⟩
      · intro y hy z hz hyz
        simp only [Finset.mem_coe, Finset.mem_sdiff] at hy hz
        exact hI_prop.2 hy.1 hz.1 hyz
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [c15_fiber_out_eq_image G A x R hR, ← Finset.card_eq_sum_ones, Finset.card_image_of_injOn]
    · rfl
    · intro J₁ hJ₁ J₂ hJ₂ hEq
      simp only [Finset.mem_coe] at hJ₁ hJ₂
      dsimp only at hEq
      have hR_sub := ((c10_mem_indepSets G).mp hR).1
      have hJ₁_sub := ((c10_mem_indepSets G).mp hJ₁).1
      have hJ₂_sub := ((c10_mem_indepSets G).mp hJ₂).1
      have h1 := c14_union_filter_adj G A x R J₁ hR_sub hJ₁_sub
      have h2 := c14_union_filter_adj G A x R J₂ hR_sub hJ₂_sub
      rw [← h1, ← h2, hEq]
  rw [hsplit, hmem, hout, ← Finset.sum_add_distrib]

lemma c15_indepSets_fiber_adjSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (x : Fin n) :
    ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card =
      ∑ R ∈ c10_indepSets G (c12_nonNbrs G A x),
        c10_sumCard G (c12_availNbrs G A x R) := by
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not (c10_indepSets G A) (fun I => x ∈ I)
      (fun I => (I.filter (G.Adj x)).card)).symm
  have hmem_zero :
      ∑ I ∈ (c10_indepSets G A).filter (fun I => x ∈ I), (I.filter (G.Adj x)).card = 0 := by
    refine Finset.sum_eq_zero fun I hI => ?_
    simp only [Finset.mem_filter] at hI
    have hI_prop := (c10_mem_indepSets G).mp hI.1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hxy
    exact hI_prop.2 hI.2 hy (G.ne_of_adj hxy) hxy
  have hmaps : ∀ I ∈ (c10_indepSets G A).filter (fun I => x ∉ I),
      I \ A.filter (G.Adj x) ∈ c10_indepSets G (c12_nonNbrs G A x) := by
    intro I hI
    simp only [Finset.mem_filter] at hI
    have hI_prop := (c10_mem_indepSets G).mp hI.1
    rw [c10_mem_indepSets]
    refine ⟨?_, ?_⟩
    · intro y hy
      have hy' := Finset.mem_sdiff.mp hy
      simp only [c12_nonNbrs, Finset.mem_filter]
      refine ⟨hI_prop.1 hy'.1, fun h => hI.2 (h ▸ hy'.1), fun hxy => hy'.2 ?_⟩
      exact Finset.mem_filter.mpr ⟨hI_prop.1 hy'.1, hxy⟩
    · intro y hy z hz hyz
      simp only [Finset.mem_coe, Finset.mem_sdiff] at hy hz
      exact hI_prop.2 hy.1 hz.1 hyz
  rw [hsplit, hmem_zero, zero_add, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [c15_fiber_out_eq_image G A x R hR, Finset.sum_image]
  · refine Finset.sum_congr rfl fun J hJ => ?_
    have hR_sub := ((c10_mem_indepSets G).mp hR).1
    have hJ_sub := ((c10_mem_indepSets G).mp hJ).1
    rw [c14_union_filter_adj G A x R J hR_sub hJ_sub]
  · intro J₁ hJ₁ J₂ hJ₂ hEq
    simp only [Finset.mem_coe] at hJ₁ hJ₂
    dsimp only at hEq
    have hR_sub := ((c10_mem_indepSets G).mp hR).1
    have hJ₁_sub := ((c10_mem_indepSets G).mp hJ₁).1
    have hJ₂_sub := ((c10_mem_indepSets G).mp hJ₂).1
    have h1 := c14_union_filter_adj G A x R J₁ hR_sub hJ₁_sub
    have h2 := c14_union_filter_adj G A x R J₂ hR_sub hJ₂_sub
    rw [← h1, ← h2, hEq]

lemma c15_maxCodegree_L_Z_vs_sumCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (Δ c L : ℕ) (hL : 1 ≤ L)
    (hΔ : ∀ y ∈ A, (A.filter (G.Adj y)).card ≤ Δ)
    (hcodeg : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y →
      ((A.filter (G.Adj x)).filter (G.Adj y)).card ≤ c) :
    L * (A.card * c10_Z G A) ≤ (L * 2 ^ L + 2 * (2 + c) * Δ) * c10_sumCard G A := by
  have hpoint : ∀ x ∈ A,
      L * c10_Z G A ≤
        L * 2 ^ L * ((c10_indepSets G A).filter (fun I => x ∈ I)).card +
        2 * (2 + c) * ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card := by
    intro x hx
    rw [c15_indepSets_fiber_Z G A x hx, c14_indepSets_fiber_mem G A x hx,
      c15_indepSets_fiber_adjSum G A x, c10_Z, Finset.mul_sum, Finset.mul_sum]
    have hconst :
        L * 2 ^ L * (c10_indepSets G (c12_nonNbrs G A x)).card =
          ∑ _R ∈ c10_indepSets G (c12_nonNbrs G A x), L * 2 ^ L := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun R _hR => ?_
    set Y := c12_availNbrs G A x R
    by_cases hY : Y.card < L
    · have hZle : c10_Z G Y ≤ 2 ^ Y.card := c10_Z_le_two_pow G Y
      have hpow : 2 ^ Y.card ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2pow : 2 * 2 ^ (L - 1) = 2 ^ L := by
        have hsub : L - 1 + 1 = L := by omega
        calc 2 * 2 ^ (L - 1) = 2 ^ (L - 1 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = 2 ^ L := by rw [hsub]
      have h1 : 1 + c10_Z G Y ≤ 2 ^ L := by
        have hpos : 1 ≤ 2 ^ (L - 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have h2 : L * (1 + c10_Z G Y) ≤ L * 2 ^ L := Nat.mul_le_mul_left L h1
      omega
    · have hYge : L ≤ Y.card := by omega
      have hYdeg : ∀ y ∈ Y, (Y.filter (G.Adj y)).card ≤ c := by
        intro y hy
        have hy' := Finset.mem_filter.mp hy
        have hsub : Y.filter (G.Adj y) ⊆ (A.filter (G.Adj x)).filter (G.Adj y) := by
          intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          have hz' := Finset.mem_filter.mp hz.1
          exact ⟨⟨hz'.1, hz'.2.1⟩, hz.2⟩
        exact le_trans (Finset.card_le_card hsub) (hcodeg x hx y hy'.1 hy'.2.1)
      have hdeg_bound : Y.card * c10_Z G Y ≤ (2 + c) * c10_sumCard G Y :=
        c15_maxDeg_Z_vs_sumCard G Y c hYdeg
      have hLZ : L * c10_Z G Y ≤ Y.card * c10_Z G Y := Nat.mul_le_mul_right _ hYge
      have hZpos : 1 ≤ c10_Z G Y := c10_Z_pos G Y
      have h1 : L * (1 + c10_Z G Y) ≤ 2 * (L * c10_Z G Y) := by
        rw [Nat.mul_add, Nat.mul_one]
        have : L ≤ L * c10_Z G Y := Nat.le_mul_of_pos_right L hZpos
        omega
      have h2 : 2 * (L * c10_Z G Y) ≤ 2 * ((2 + c) * c10_sumCard G Y) :=
        Nat.mul_le_mul_left 2 (le_trans hLZ hdeg_bound)
      have hassoc : 2 * ((2 + c) * c10_sumCard G Y) = 2 * (2 + c) * c10_sumCard G Y := by ring
      omega
  have hsum := Finset.sum_le_sum hpoint
  have hdc := c12_sumCard_double_count G A Δ hΔ
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hdc.1] at hsum
  have hmul_dc :
      2 * (2 + c) * ∑ x ∈ A, ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card ≤
        2 * (2 + c) * (Δ * c10_sumCard G A) :=
    Nat.mul_le_mul_left _ hdc.2
  have hLHS : L * (A.card * c10_Z G A) = A.card * (L * c10_Z G A) := by ring
  have hRHS :
      L * 2 ^ L * c10_sumCard G A + 2 * (2 + c) * (Δ * c10_sumCard G A) =
        (L * 2 ^ L + 2 * (2 + c) * Δ) * c10_sumCard G A := by ring
  omega

lemma c15_triFree_L_Z_vs_sumCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (Δ L : ℕ) (hL : 1 ≤ L)
    (htri : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∀ z ∈ A, G.Adj x z → ¬ G.Adj y z)
    (hΔ : ∀ y ∈ A, (A.filter (G.Adj y)).card ≤ Δ) :
    L * (A.card * c10_Z G A) ≤ (L * 2 ^ L + 2 * Δ) * c10_sumCard G A := by
  have hpoint : ∀ x ∈ A,
      L * c10_Z G A ≤
        L * 2 ^ L * ((c10_indepSets G A).filter (fun I => x ∈ I)).card +
        2 * ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card := by
    intro x hx
    rw [c15_indepSets_fiber_Z G A x hx, c14_indepSets_fiber_mem G A x hx,
      c15_indepSets_fiber_adjSum G A x, c10_Z, Finset.mul_sum, Finset.mul_sum]
    have hconst :
        L * 2 ^ L * (c10_indepSets G (c12_nonNbrs G A x)).card =
          ∑ _R ∈ c10_indepSets G (c12_nonNbrs G A x), L * 2 ^ L := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun R _hR => ?_
    set Y := c12_availNbrs G A x R
    have hedgeless : ∀ y ∈ Y, ∀ z ∈ Y, ¬ G.Adj y z := by
      intro y hy z hz
      have hy' := Finset.mem_filter.mp hy
      have hz' := Finset.mem_filter.mp hz
      exact htri x hx y hy'.1 hy'.2.1 z hz'.1 hz'.2.1
    have hid := c11_edgeless_identities G Y hedgeless
    rw [hid.1, hid.2]
    exact c13_L_mul_one_add_pow_le L Y.card hL
  have hsum := Finset.sum_le_sum hpoint
  have hdc := c12_sumCard_double_count G A Δ hΔ
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hdc.1] at hsum
  have hmul_dc :
      2 * ∑ x ∈ A, ∑ I ∈ c10_indepSets G A, (I.filter (G.Adj x)).card ≤
        2 * (Δ * c10_sumCard G A) :=
    Nat.mul_le_mul_left 2 hdc.2
  have hLHS : L * (A.card * c10_Z G A) = A.card * (L * c10_Z G A) := by ring
  have hRHS :
      L * 2 ^ L * c10_sumCard G A + 2 * (Δ * c10_sumCard G A) =
        (L * 2 ^ L + 2 * Δ) * c10_sumCard G A := by ring
  omega

lemma c15_H_ge_sqrt_log {n : ℕ} (hn : 2 ^ 16 ≤ n) :
    n * Nat.log 2 n ≤ 256 * (Erdos151.H n) ^ 2 := by
  have hp := c14_sqrtLog_params hn
  dsimp only at hp
  set m := Nat.log 2 n
  set L := (m - 4) / 4
  set Δ := (L * n / 8).sqrt
  rcases hp with ⟨hL1, hLpow, hΔ1, h8Δ, hmn⟩
  have hΔ_le_H : Δ ≤ Erdos151.H n := by
    rw [Erdos151.H]
    refine le_csSup ?_ ?_
    · refine ⟨n, ?_⟩
      intro k hk
      have hbot : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := by
        intro s hs
        have hcard : s.card = 3 := hs.2
        have hpos : 1 < s.card := by omega
        rcases Finset.one_lt_card.mp hpos with ⟨a, ha, b, hb, hab⟩
        exact hs.1 ha hb hab
      rcases hk ⊥ hbot with ⟨s, hs⟩
      calc k = s.card := hs.2.symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ s
        _ = n := Finset.card_fin n
    · intro G hG
      letI : DecidableRel G.Adj := Classical.decRel G.Adj
      have htri : ∀ x ∈ (Finset.univ : Finset (Fin n)), ∀ y ∈ (Finset.univ : Finset (Fin n)),
          G.Adj x y → ∀ z ∈ (Finset.univ : Finset (Fin n)), G.Adj x z → ¬ G.Adj y z := by
        intro x _ y _ hxy z _ hxz hyz
        have hcl : G.IsNClique 3 {x, y, z} := by
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact (hab rfl).elim
            · exact hxy
            · exact hxz
            · exact hxy.symm
            · exact (hab rfl).elim
            · exact hyz
            · exact hxz.symm
            · exact hyz.symm
            · exact (hab rfl).elim
          · have hxy_ne : x ≠ y := G.ne_of_adj hxy
            have hxz_ne : x ≠ z := G.ne_of_adj hxz
            have hyz_ne : y ≠ z := G.ne_of_adj hyz
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]
              exact hyz_ne
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hxy_ne, hxz_ne⟩
        exact hG {x, y, z} hcl
      have hex_indep : ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ Δ ≤ I.card := by
        by_cases hdeg : ∃ v : Fin n, Δ ≤ ((Finset.univ : Finset (Fin n)).filter (G.Adj v)).card
        · rcases hdeg with ⟨v, hv⟩
          refine ⟨(Finset.univ : Finset (Fin n)).filter (G.Adj v), ?_, hv⟩
          intro y hy z hz _hyz
          simp only [Finset.mem_coe, Finset.mem_filter] at hy hz
          exact htri v (Finset.mem_univ v) y (Finset.mem_univ y) hy.2 z (Finset.mem_univ z) hz.2
        · push_neg at hdeg
          have hΔ' : ∀ y ∈ (Finset.univ : Finset (Fin n)),
              ((Finset.univ : Finset (Fin n)).filter (G.Adj y)).card ≤ Δ := fun y _ => le_of_lt (hdeg y)
          have hbound := c15_triFree_L_Z_vs_sumCard G Finset.univ Δ L hL1 htri hΔ'
          rw [Finset.card_univ, Fintype.card_fin] at hbound
          have hcoef : L * 2 ^ L + 2 * Δ ≤ 8 * Δ := by omega
          have h1 : (8 * Δ) * (Δ * c10_Z G Finset.univ) ≤ (8 * Δ) * c10_sumCard G Finset.univ := by
            calc (8 * Δ) * (Δ * c10_Z G Finset.univ)
                = (8 * Δ ^ 2) * c10_Z G Finset.univ := by ring
              _ ≤ (L * n) * c10_Z G Finset.univ := Nat.mul_le_mul_right _ h8Δ
              _ = L * (n * c10_Z G Finset.univ) := by ring
              _ ≤ (L * 2 ^ L + 2 * Δ) * c10_sumCard G Finset.univ := hbound
              _ ≤ (8 * Δ) * c10_sumCard G Finset.univ := Nat.mul_le_mul_right _ hcoef
          have havg : Δ * c10_Z G Finset.univ ≤ c10_sumCard G Finset.univ :=
            Nat.le_of_mul_le_mul_left h1 (by omega)
          rcases c14_exists_indep_ge_of_avg G Finset.univ Δ havg with ⟨I, hI_mem, hI_card⟩
          exact ⟨I, ((c10_mem_indepSets G).mp hI_mem).2, hI_card⟩
      rcases hex_indep with ⟨I, hI_ind, hI_card⟩
      rcases Finset.exists_subset_card_eq hI_card with ⟨s, hs_sub, hs_card⟩
      refine ⟨s, ?_, hs_card⟩
      intro a ha b hb hab
      exact hI_ind (hs_sub ha) (hs_sub hb) hab
  have hsq : Δ ^ 2 ≤ (Erdos151.H n) ^ 2 := Nat.pow_le_pow_left hΔ_le_H 2
  have hmul : 256 * Δ ^ 2 ≤ 256 * (Erdos151.H n) ^ 2 := Nat.mul_le_mul_left 256 hsq
  have hcomm : n * m = m * n := Nat.mul_comm n m
  omega

lemma c17_noBigMaxClique_of_indep {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n))
    (hI : G.IsIndepSet (I : Set (Fin n))) : c1_NoBigMaxClique G I :=
  c1_noBigMaxClique_of_isIndepSet G I hI

lemma c17_card_powerset_le {n : ℕ} (Y : Finset (Fin n)) (t : ℕ) :
    (Y.powerset.filter (fun I => I.card ≤ t)).card ≤ (Y.card + 1) ^ t := by
  induction t with
  | zero =>
    have hsub : Y.powerset.filter (fun I => I.card ≤ 0) ⊆ {∅} := by
      intro I hI
      rw [Finset.mem_filter] at hI
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hI.2)
    calc (Y.powerset.filter (fun I => I.card ≤ 0)).card
        ≤ ({∅} : Finset (Finset (Fin n))).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton ∅
      _ = (Y.card + 1) ^ 0 := by simp only [pow_zero]
  | succ t ih =>
    let opts : Finset (Option (Fin n)) := insert none (Y.image some)
    let f : Option (Fin n) × Finset (Fin n) → Finset (Fin n) := fun p =>
      match p.1 with
      | none => p.2
      | some y => insert y p.2
    have hsub : Y.powerset.filter (fun I => I.card ≤ t + 1) ⊆
        (opts ×ˢ (Y.powerset.filter (fun I => I.card ≤ t))).image f := by
      intro I hI
      rw [Finset.mem_filter, Finset.mem_powerset] at hI
      rw [Finset.mem_image]
      by_cases hne : I.Nonempty
      · obtain ⟨y, hy⟩ := hne
        refine ⟨(some y, I.erase y), ?_, ?_⟩
        · rw [Finset.mem_product]
          refine ⟨?_, ?_⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hI.1 hy))
          · rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨(Finset.erase_subset y I).trans hI.1, ?_⟩
            dsimp only
            have hcard := Finset.card_erase_of_mem hy
            omega
        · exact Finset.insert_erase hy
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        refine ⟨(none, ∅), ?_, rfl⟩
        rw [Finset.mem_product]
        refine ⟨Finset.mem_insert_self none _, ?_⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.empty_subset Y, Nat.zero_le t⟩
    have hopts : opts.card ≤ Y.card + 1 := by
      calc opts.card ≤ (Y.image some).card + 1 := Finset.card_insert_le _ _
        _ ≤ Y.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    calc (Y.powerset.filter (fun I => I.card ≤ t + 1)).card
        ≤ ((opts ×ˢ (Y.powerset.filter (fun I => I.card ≤ t))).image f).card :=
          Finset.card_le_card hsub
      _ ≤ (opts ×ˢ (Y.powerset.filter (fun I => I.card ≤ t))).card := Finset.card_image_le
      _ = opts.card * (Y.powerset.filter (fun I => I.card ≤ t)).card := Finset.card_product _ _
      _ ≤ (Y.card + 1) * (Y.card + 1) ^ t := Nat.mul_le_mul hopts ih
      _ = (Y.card + 1) ^ (t + 1) := by rw [pow_succ']

lemma c17_triFree_Z_vs_sumCard_step3B {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Y : Finset (Fin n)) (L t : ℕ) (hL : 1 ≤ L) (_ht : 1 ≤ t)
    (htri : ∀ a ∈ Y, ∀ b ∈ Y, G.Adj a b → ∀ c ∈ Y, G.Adj a c → ¬ G.Adj b c)
    (hpow : ∀ D : ℕ, L ≤ D → 2 * ((2 + D) * t + 1) ^ t < 2 ^ D) :
    t * (1 + c10_Z G Y) ≤ t * (1 + 2 ^ L) + 2 * c10_sumCard G Y := by
  by_cases hsum : t * c10_Z G Y ≤ 2 * c10_sumCard G Y
  · have h1 : t * (1 + c10_Z G Y) = t + t * c10_Z G Y := by ring
    have h2 : t * (1 + 2 ^ L) = t + t * 2 ^ L := by ring
    omega
  · push Not at hsum
    suffices hZ : c10_Z G Y ≤ 2 ^ L by
      have h1 : t * (1 + c10_Z G Y) ≤ t * (1 + 2 ^ L) :=
        Nat.mul_le_mul_left t (Nat.add_le_add_left hZ 1)
      omega
    by_cases hY : Y.Nonempty
    · obtain ⟨v, hvY, hv_max⟩ := Finset.exists_max_image Y (fun u => (Y.filter (G.Adj u)).card) hY
      set D : ℕ := (Y.filter (G.Adj v)).card with hD_def
      have hY_card : Y.card ≤ (2 + D) * t := by
        have hdeg := c15_maxDeg_Z_vs_sumCard G Y D (fun u hu => hv_max u hu)
        have hZpos : 0 < c10_Z G Y := c10_Z_pos G Y
        have hmul : Y.card * c10_Z G Y ≤ ((2 + D) * t) * c10_Z G Y := by
          calc Y.card * c10_Z G Y
              ≤ (2 + D) * c10_sumCard G Y := hdeg
            _ ≤ (2 + D) * (t * c10_Z G Y) := by
                apply Nat.mul_le_mul_left
                omega
            _ = ((2 + D) * t) * c10_Z G Y := by ring
        exact Nat.le_of_mul_le_mul_right hmul hZpos
      have hZ_upper : c10_Z G Y ≤ 2 * ((2 + D) * t + 1) ^ t := by
        let small := (c10_indepSets G Y).filter (fun I => I.card ≤ t)
        let big := (c10_indepSets G Y).filter (fun I => ¬ I.card ≤ t)
        have hpart : small.card + big.card = c10_Z G Y :=
          Finset.card_filter_add_card_filter_not (s := c10_indepSets G Y) (p := fun I => I.card ≤ t)
        have hbig_sum : t * big.card ≤ c10_sumCard G Y := by
          have h1 : t * big.card = ∑ _I ∈ big, t := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          have h2 : ∑ _I ∈ big, t ≤ ∑ I ∈ big, I.card := by
            apply Finset.sum_le_sum
            intro I hI
            rw [Finset.mem_filter] at hI
            omega
          have h3 : ∑ I ∈ big, I.card ≤ ∑ I ∈ c10_indepSets G Y, I.card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          exact h1 ▸ h2.trans h3
        have hZ_le_2small : c10_Z G Y ≤ 2 * small.card := by
          have h2big : 2 * (t * big.card) < t * (small.card + big.card) := by
            calc 2 * (t * big.card) ≤ 2 * c10_sumCard G Y := Nat.mul_le_mul_left 2 hbig_sum
              _ < t * c10_Z G Y := hsum
              _ = t * (small.card + big.card) := by rw [hpart]
          have hlt : big.card < small.card := by nlinarith
          omega
        have hsmall_sub : small ⊆ Y.powerset.filter (fun I => I.card ≤ t) := by
          intro I hI
          rw [Finset.mem_filter] at hI ⊢
          rw [Finset.mem_powerset]
          exact ⟨(c10_mem_indepSets G).mp hI.1 |>.1, hI.2⟩
        have hsmall_le : small.card ≤ ((2 + D) * t + 1) ^ t := by
          calc small.card
              ≤ (Y.powerset.filter (fun I => I.card ≤ t)).card := Finset.card_le_card hsmall_sub
            _ ≤ (Y.card + 1) ^ t := c17_card_powerset_le Y t
            _ ≤ ((2 + D) * t + 1) ^ t := Nat.pow_le_pow_left (Nat.add_le_add_right hY_card 1) t
        omega
      have hZ_lower : 2 ^ D ≤ c10_Z G Y := by
        let S := Y.filter (G.Adj v)
        have hS_sub : S.powerset ⊆ c10_indepSets G Y := by
          intro J hJ
          rw [Finset.mem_powerset] at hJ
          rw [c10_mem_indepSets G]
          refine ⟨hJ.trans (Finset.filter_subset _ _), ?_⟩
          intro a ha b hb _hab
          have haS : a ∈ S := hJ ha
          have hbS : b ∈ S := hJ hb
          rw [Finset.mem_filter] at haS hbS
          exact htri v hvY a haS.1 haS.2 b hbS.1 hbS.2
        calc 2 ^ D = S.powerset.card := by rw [Finset.card_powerset, hD_def]
          _ ≤ (c10_indepSets G Y).card := Finset.card_le_card hS_sub
      have hD_lt : D < L := by
        by_contra hDL
        push Not at hDL
        have hlt := hpow D hDL
        omega
      have hZ_lt : c10_Z G Y < 2 ^ L := by
        have hmono : ((2 + D) * t + 1) ^ t ≤ ((2 + L) * t + 1) ^ t := by
          apply Nat.pow_le_pow_left
          have h1 : (2 + D) * t ≤ (2 + L) * t := Nat.mul_le_mul_right t (by omega)
          omega
        have hpowL := hpow L (le_refl L)
        omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hY
      subst hY
      have hsub : c10_indepSets G ∅ ⊆ {∅} := by
        intro I hI
        rw [Finset.mem_singleton]
        exact Finset.subset_empty.mp ((c10_mem_indepSets G).mp hI).1
      have hZ1 : c10_Z G ∅ ≤ 1 := by
        calc (c10_indepSets G ∅).card ≤ ({∅} : Finset (Finset (Fin n))).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton ∅
      have h2L : 1 ≤ 2 ^ L := le_trans hL (Nat.lt_two_pow_self (n := L)).le
      omega

lemma c17_c4Free_cliqueTransversal_beats_sqrt {n : ℕ} (hn : 2 ^ 16 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hC4 : ∀ u v : Fin n, u ≠ v →
      ((Finset.univ : Finset (Fin n)).filter (fun w => G.Adj u w ∧ G.Adj v w)).card ≤ 1) :
    ∃ k : ℕ, n * Nat.log 2 n ≤ 1024 * k ^ 2 ∧ Erdos151.cliqueTransversalNumber G ≤ n - k := by
  have hparams := c14_sqrtLog_params hn
  dsimp only at hparams
  obtain ⟨hL1, hLpow, hΔ1, hΔsq, hmn⟩ := hparams
  set m : ℕ := Nat.log 2 n
  set L : ℕ := (m - 4) / 4
  set Δ : ℕ := (L * n / 8).sqrt
  refine ⟨Δ, ?_, ?_⟩
  · have hcomm : n * m = m * n := mul_comm n m
    omega
  · by_cases hdeg : ∃ v : Fin n, Δ ≤ (Finset.univ.filter (fun u => G.Adj v u)).card
    · obtain ⟨v, hv⟩ := hdeg
      have htr := c1_cliqueTransversalNumber_le_sub_deg G v
      omega
    · push Not at hdeg
      have hΔ_deg : ∀ y ∈ (Finset.univ : Finset (Fin n)),
          ((Finset.univ : Finset (Fin n)).filter (G.Adj y)).card ≤ Δ := by
        intro y _hy
        exact Nat.le_of_lt (hdeg y)
      have hcodeg : ∀ x ∈ (Finset.univ : Finset (Fin n)), ∀ y ∈ (Finset.univ : Finset (Fin n)),
          G.Adj x y →
          (((Finset.univ : Finset (Fin n)).filter (G.Adj x)).filter (G.Adj y)).card ≤ 1 := by
        intro x _hx y _hy hxy
        rw [Finset.filter_filter]
        exact hC4 x y (G.ne_of_adj hxy)
      have hshear := c15_maxCodegree_L_Z_vs_sumCard G Finset.univ Δ 1 L hL1 hΔ_deg hcodeg
      rw [Finset.card_fin n] at hshear
      have havg : Δ * c10_Z G Finset.univ ≤ c10_sumCard G Finset.univ := by
        have h1 : 7 * Δ * (Δ * c10_Z G Finset.univ) ≤ L * (n * c10_Z G Finset.univ) := by
          have h7 : 7 * Δ ^ 2 ≤ L * n := by omega
          calc 7 * Δ * (Δ * c10_Z G Finset.univ)
              = (7 * Δ ^ 2) * c10_Z G Finset.univ := by ring
            _ ≤ (L * n) * c10_Z G Finset.univ := Nat.mul_le_mul_right _ h7
            _ = L * (n * c10_Z G Finset.univ) := by ring
        have h2 : (L * 2 ^ L + 2 * (2 + 1) * Δ) * c10_sumCard G Finset.univ ≤
            7 * Δ * c10_sumCard G Finset.univ :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : 7 * Δ * (Δ * c10_Z G Finset.univ) ≤ 7 * Δ * c10_sumCard G Finset.univ :=
          h1.trans (hshear.trans h2)
        exact Nat.le_of_mul_le_mul_left h3 (by omega)
      obtain ⟨I, hI_mem, hI_card⟩ := c14_exists_indep_ge_of_avg G Finset.univ Δ havg
      have hI_indep : G.IsIndepSet (I : Set (Fin n)) := ((c10_mem_indepSets G).mp hI_mem).2
      exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G I
        (c17_noBigMaxClique_of_indep G I hI_indep) hI_card

lemma c17_k4Free_exists_noBigMaxClique_triFree_beats_sqrt {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hK4 : ∀ s : Finset (Fin n), ¬ G.IsNClique 4 s) :
    ∃ S : Finset (Fin n),
      n * Nat.log 2 n ≤ 4096 * S.card ^ 2 * Nat.log 2 (Nat.log 2 n) ∧
      (∀ s : Finset (Fin n), s ⊆ S → ¬ G.IsNClique 3 s) ∧
      c1_NoBigMaxClique G S := by
  have hparams := c14_step3B_params hn
  dsimp only at hparams
  obtain ⟨hr5, ht1, htr, h4trL, ht2L, h8Δ2, hmn⟩ := hparams
  set m : ℕ := Nat.log 2 n
  set r : ℕ := Nat.log 2 m
  set L : ℕ := (m - 4) / 4
  set t : ℕ := L / (4 * r)
  set Δ : ℕ := (t * n / 8).sqrt
  have hL1 : 1 ≤ L := by nlinarith
  have hΔ1 : 1 ≤ Δ := by
    have h2L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
    nlinarith
  have hbound_of_ge : ∀ k : ℕ, Δ ≤ k → n * m ≤ 4096 * k ^ 2 * r := by
    intro k hk
    have hsq : Δ ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    have h1 : n * m ≤ 4096 * Δ ^ 2 * r := by
      have hcomm : n * m = m * n := mul_comm n m
      have hrw : 4096 * r * Δ ^ 2 = 4096 * Δ ^ 2 * r := by ring
      omega
    have h2 : 4096 * Δ ^ 2 * r ≤ 4096 * k ^ 2 * r :=
      Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4096 hsq)
    exact le_trans h1 h2
  by_cases hdeg : ∃ v : Fin n, Δ ≤ (Finset.univ.filter (fun u => G.Adj v u)).card
  · obtain ⟨v, hv⟩ := hdeg
    let S := Finset.univ.filter (fun u => G.Adj v u)
    refine ⟨S, hbound_of_ge S.card hv, ?_, c1_noBigMaxClique_neighborFinset G v⟩
    intro s hs htri
    have hv_not : v ∉ s := by
      intro hvs
      have hmem : v ∈ S := hs hvs
      rw [Finset.mem_filter] at hmem
      exact G.ne_of_adj hmem.2 rfl
    have hclique : G.IsClique ((insert v s : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · have hbS : b ∈ S := hs hb
        rw [Finset.mem_filter] at hbS
        exact hbS.2
      · have haS : a ∈ S := hs ha
        rw [Finset.mem_filter] at haS
        exact haS.2.symm
      · exact htri.1 ha hb hab
    have hcard : (insert v s).card = 4 := by
      rw [Finset.card_insert_of_notMem hv_not, htri.2]
    exact hK4 (insert v s) ⟨hclique, hcard⟩
  · push Not at hdeg
    have hΔ_deg : ∀ y ∈ (Finset.univ : Finset (Fin n)),
        ((Finset.univ : Finset (Fin n)).filter (G.Adj y)).card ≤ Δ := by
      intro y _hy
      exact Nat.le_of_lt (hdeg y)
    have hpow : ∀ D : ℕ, L ≤ D → 2 * ((2 + D) * t + 1) ^ t < 2 ^ D :=
      fun D hLD => c12_pow_two_gt_shearer t r D hr5 ht1 htr (le_trans h4trL hLD)
    have htri_avail : ∀ (x : Fin n) (R : Finset (Fin n)),
        ∀ a ∈ c12_availNbrs G Finset.univ x R,
        ∀ b ∈ c12_availNbrs G Finset.univ x R, G.Adj a b →
        ∀ c ∈ c12_availNbrs G Finset.univ x R, G.Adj a c → ¬ G.Adj b c := by
      intro x R a ha b hb hab c hc hac hbc
      dsimp only [c12_availNbrs] at ha hb hc
      rw [Finset.mem_filter] at ha hb hc
      have hxa : G.Adj x a := ha.2.1
      have hxb : G.Adj x b := hb.2.1
      have hxc : G.Adj x c := hc.2.1
      let s : Finset (Fin n) := {x, a, b, c}
      have hclique : G.IsClique (s : Set (Fin n)) := by
        intro u hu v hv huv
        simp only [s, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals first
          | exact (huv rfl).elim
          | exact hxa | exact hxa.symm
          | exact hxb | exact hxb.symm
          | exact hxc | exact hxc.symm
          | exact hab | exact hab.symm
          | exact hac | exact hac.symm
          | exact hbc | exact hbc.symm
      have hcard : s.card = 4 := by
        have hx_not : x ∉ ({a, b, c} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨G.ne_of_adj hxa, G.ne_of_adj hxb, G.ne_of_adj hxc⟩
        have ha_not : a ∉ ({b, c} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨G.ne_of_adj hab, G.ne_of_adj hac⟩
        have hb_not : b ∉ ({c} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          exact G.ne_of_adj hbc
        change ({x, a, b, c} : Finset (Fin n)).card = 4
        rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem ha_not,
            Finset.card_insert_of_notMem hb_not, Finset.card_singleton]
      exact hK4 s ⟨hclique, hcard⟩
    have hstep_x : ∀ x : Fin n,
        t * c10_Z G Finset.univ ≤
          t * (1 + 2 ^ L) * ((c10_indepSets G Finset.univ).filter (fun I => x ∈ I)).card +
          2 * ∑ I ∈ c10_indepSets G Finset.univ, (I.filter (G.Adj x)).card := by
      intro x
      have hsumR :
          ∑ R ∈ c10_indepSets G (c12_nonNbrs G Finset.univ x),
            t * (1 + c10_Z G (c12_availNbrs G Finset.univ x R)) ≤
          ∑ R ∈ c10_indepSets G (c12_nonNbrs G Finset.univ x),
            (t * (1 + 2 ^ L) + 2 * c10_sumCard G (c12_availNbrs G Finset.univ x R)) := by
        apply Finset.sum_le_sum
        intro R _hR
        exact c17_triFree_Z_vs_sumCard_step3B G (c12_availNbrs G Finset.univ x R) L t
          hL1 ht1 (htri_avail x R) hpow
      rw [← Finset.mul_sum,
          ← c15_indepSets_fiber_Z G Finset.univ x (Finset.mem_univ x)] at hsumR
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
          ← c15_indepSets_fiber_adjSum G Finset.univ x] at hsumR
      have hfib : (c10_indepSets G (c12_nonNbrs G Finset.univ x)).card =
          ((c10_indepSets G Finset.univ).filter (fun I => x ∈ I)).card :=
        (c14_indepSets_fiber_mem G Finset.univ x (Finset.mem_univ x)).symm
      rw [hfib, mul_comm _ (t * (1 + 2 ^ L))] at hsumR
      exact hsumR
    have hsum_all :
        (t * n) * c10_Z G Finset.univ ≤
          (t * (1 + 2 ^ L) + 2 * Δ) * c10_sumCard G Finset.univ := by
      have hsum :
          ∑ _x ∈ (Finset.univ : Finset (Fin n)), t * c10_Z G Finset.univ ≤
          ∑ x ∈ (Finset.univ : Finset (Fin n)),
            (t * (1 + 2 ^ L) * ((c10_indepSets G Finset.univ).filter (fun I => x ∈ I)).card +
             2 * ∑ I ∈ c10_indepSets G Finset.univ, (I.filter (G.Adj x)).card) :=
        Finset.sum_le_sum (fun x _ => hstep_x x)
      rw [Finset.sum_const, Finset.card_fin n, smul_eq_mul] at hsum
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      obtain ⟨hsum1, hsum2⟩ := c12_sumCard_double_count G Finset.univ Δ hΔ_deg
      rw [hsum1] at hsum
      have h2 : 2 * ∑ x ∈ (Finset.univ : Finset (Fin n)),
          ∑ I ∈ c10_indepSets G Finset.univ, (I.filter (G.Adj x)).card ≤
          2 * (Δ * c10_sumCard G Finset.univ) := Nat.mul_le_mul_left 2 hsum2
      have hlhs : (t * n) * c10_Z G Finset.univ = n * (t * c10_Z G Finset.univ) := by ring
      have hrhs : (t * (1 + 2 ^ L) + 2 * Δ) * c10_sumCard G Finset.univ =
          t * (1 + 2 ^ L) * c10_sumCard G Finset.univ +
          2 * (Δ * c10_sumCard G Finset.univ) := by ring
      omega
    have havg : Δ * c10_Z G Finset.univ ≤ c10_sumCard G Finset.univ := by
      have hcoef : t * (1 + 2 ^ L) + 2 * Δ ≤ 4 * Δ := by
        have ht_le : t ≤ t * 2 ^ L := Nat.le_mul_of_pos_right t (Nat.one_le_pow L 2 (by omega))
        have hexp : t * (1 + 2 ^ L) = t + t * 2 ^ L := by ring
        omega
      have h1 : 4 * Δ * (Δ * c10_Z G Finset.univ) ≤ (t * n) * c10_Z G Finset.univ := by
        have h4 : 4 * Δ ^ 2 ≤ t * n := by omega
        calc 4 * Δ * (Δ * c10_Z G Finset.univ)
            = (4 * Δ ^ 2) * c10_Z G Finset.univ := by ring
          _ ≤ (t * n) * c10_Z G Finset.univ := Nat.mul_le_mul_right _ h4
      have h2 : (t * (1 + 2 ^ L) + 2 * Δ) * c10_sumCard G Finset.univ ≤
          4 * Δ * c10_sumCard G Finset.univ := Nat.mul_le_mul_right _ hcoef
      have h3 : 4 * Δ * (Δ * c10_Z G Finset.univ) ≤ 4 * Δ * c10_sumCard G Finset.univ :=
        h1.trans (hsum_all.trans h2)
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    obtain ⟨I, hI_mem, hI_card⟩ := c14_exists_indep_ge_of_avg G Finset.univ Δ havg
    have hI_indep : G.IsIndepSet (I : Set (Fin n)) := ((c10_mem_indepSets G).mp hI_mem).2
    refine ⟨I, hbound_of_ge I.card hI_card, ?_, c17_noBigMaxClique_of_indep G I hI_indep⟩
    intro s hs htri
    have hlt : 1 < s.card := by
      have h3 := htri.2
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
    exact hI_indep (hs ha) (hs hb) hab (htri.1 ha hb hab)

lemma c17_c4Free_cliqueTransversal_beats_sqrt_classical {n : ℕ} (hn : 2 ^ 16 ≤ n)
    (G : SimpleGraph (Fin n))
    (hC4 : ∀ u v w₁ w₂ : Fin n, u ≠ v → w₁ ≠ w₂ →
      G.Adj u w₁ → G.Adj v w₁ → G.Adj u w₂ → ¬ G.Adj v w₂) :
    ∃ k : ℕ, n * Nat.log 2 n ≤ 1024 * k ^ 2 ∧ Erdos151.cliqueTransversalNumber G ≤ n - k := by
  classical
  apply c17_c4Free_cliqueTransversal_beats_sqrt hn G
  intro u v huv
  rw [Finset.card_le_one]
  intro w₁ hw₁ w₂ hw₂
  rw [Finset.mem_filter] at hw₁ hw₂
  by_contra hne
  exact hC4 u v w₁ w₂ huv hne hw₁.2.1 hw₁.2.2 hw₂.2.1 hw₂.2.2

lemma c17_k4Free_erdosRogers_beats_sqrt {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (G : SimpleGraph (Fin n))
    (hK4 : ∀ s : Finset (Fin n), ¬ G.IsNClique 4 s) :
    ∃ S : Finset (Fin n),
      n * Nat.log 2 n ≤ 4096 * S.card ^ 2 * Nat.log 2 (Nat.log 2 n) ∧
      (∀ s : Finset (Fin n), s ⊆ S → ¬ G.IsNClique 3 s) := by
  classical
  obtain ⟨S, hcard, htri, _hS⟩ := c17_k4Free_exists_noBigMaxClique_triFree_beats_sqrt hn G hK4
  exact ⟨S, hcard, htri⟩

lemma c18_k4Free_cliqueTransversal_beats_sqrt {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hK4 : ∀ s : Finset (Fin n), ¬ G.IsNClique 4 s) :
    ∃ k : ℕ, n * Nat.log 2 n ≤ 4096 * k ^ 2 * Nat.log 2 (Nat.log 2 n) ∧
      Erdos151.cliqueTransversalNumber G ≤ n - k := by
  classical
  obtain ⟨S, hbound, _htri, hno⟩ :=
    c17_k4Free_exists_noBigMaxClique_triFree_beats_sqrt hn G hK4
  exact ⟨S.card, hbound, c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique G S hno⟩

lemma c18_k4Free_cliqueTransversal_beats_sqrt_classical {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (G : SimpleGraph (Fin n))
    (hK4 : ∀ s : Finset (Fin n), ¬ G.IsNClique 4 s) :
    ∃ k : ℕ, n * Nat.log 2 n ≤ 4096 * k ^ 2 * Nat.log 2 (Nat.log 2 n) ∧
      Erdos151.cliqueTransversalNumber G ≤ n - k := by
  classical
  exact c18_k4Free_cliqueTransversal_beats_sqrt hn G hK4

lemma c18_bookFree_cliqueTransversal_beats_sqrt {n c : ℕ} (hn : 2 ^ 16 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hbook : ∀ x y : Fin n, G.Adj x y →
      (((Finset.univ : Finset (Fin n)).filter (G.Adj x)).filter (G.Adj y)).card ≤ c) :
    ∃ k : ℕ, n * Nat.log 2 n ≤ 256 * (2 + c) ^ 2 * k ^ 2 ∧
      Erdos151.cliqueTransversalNumber G ≤ n - k := by
  have hpar := c14_sqrtLog_params hn
  set m : ℕ := Nat.log 2 n
  set L : ℕ := (m - 4) / 4
  set Δ : ℕ := (L * n / 8).sqrt
  obtain ⟨hL, hLpow, hΔ1, hΔsq, hm⟩ := hpar
  change 1 ≤ L at hL
  change L * 2 ^ L ≤ Δ at hLpow
  change 1 ≤ Δ at hΔ1
  change 8 * Δ ^ 2 ≤ L * n at hΔsq
  change m * n ≤ 256 * Δ ^ 2 at hm
  set k : ℕ := max 1 ((2 * Δ) / (2 + c))
  have hΔ_le : Δ ≤ (2 + c) * k := by
    by_cases hlt : 2 * Δ < 2 + c
    · have hk1 : 1 ≤ k := le_max_left _ _
      nlinarith
    · have hge : 2 + c ≤ 2 * Δ := Nat.le_of_not_lt hlt
      have hq_pos : 1 ≤ (2 * Δ) / (2 + c) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have hk_eq : k = (2 * Δ) / (2 + c) := max_eq_right hq_pos
      have hdiv : 2 * Δ < (2 + c) * ((2 * Δ) / (2 + c) + 1) := by
        have := Nat.lt_mul_div_succ (2 * Δ) (show 0 < 2 + c by omega)
        linarith
      rw [← hk_eq] at hdiv
      nlinarith
  have hbound : n * m ≤ 256 * (2 + c) ^ 2 * k ^ 2 := by
    have h1 : Δ ^ 2 ≤ ((2 + c) * k) ^ 2 := Nat.pow_le_pow_left hΔ_le 2
    have h2 : n * m ≤ 256 * Δ ^ 2 := by
      rw [Nat.mul_comm n m]
      exact hm
    calc
      n * m ≤ 256 * Δ ^ 2 := h2
      _ ≤ 256 * ((2 + c) * k) ^ 2 := Nat.mul_le_mul_left 256 h1
      _ = 256 * (2 + c) ^ 2 * k ^ 2 := by ring
  refine ⟨k, hbound, ?_⟩
  by_cases hlt : 2 * Δ < 2 + c
  · have hq0 : (2 * Δ) / (2 + c) = 0 := Nat.div_eq_of_lt hlt
    have hk1 : k = 1 := by
      change max 1 ((2 * Δ) / (2 + c)) = 1
      rw [hq0]
      exact max_eq_left (Nat.zero_le 1)
    have hn_pos : 0 < n := by omega
    let v0 : Fin n := ⟨0, hn_pos⟩
    have hind : G.IsIndepSet (({v0} : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact False.elim (hab (ha.trans hb.symm))
    have hno : c1_NoBigMaxClique G {v0} := c17_noBigMaxClique_of_indep G {v0} hind
    have hτ := c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique G {v0} hno
    rw [Finset.card_singleton] at hτ
    rw [hk1]
    exact hτ
  · have hge : 2 + c ≤ 2 * Δ := Nat.le_of_not_lt hlt
    have hq_pos : 1 ≤ (2 * Δ) / (2 + c) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hk_eq : k = (2 * Δ) / (2 + c) := max_eq_right hq_pos
    by_cases hdeg : ∃ v : Fin n, Δ ≤ ((Finset.univ : Finset (Fin n)).filter (G.Adj v)).card
    · obtain ⟨v, hv⟩ := hdeg
      have hno : c1_NoBigMaxClique G ((Finset.univ : Finset (Fin n)).filter (G.Adj v)) :=
        c5_noBigMaxClique_subset_nhd G v _ (fun u hu => (Finset.mem_filter.mp hu).2)
      have hk_le_Δ : k ≤ Δ := by
        rw [hk_eq]
        have h1 : (2 * Δ) / (2 + c) ≤ (2 * Δ) / 2 := Nat.div_le_div_left (by omega) (by omega)
        omega
      exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G _ hno (hk_le_Δ.trans hv)
    · push Not at hdeg
      have hΔ_all : ∀ y ∈ (Finset.univ : Finset (Fin n)),
          ((Finset.univ : Finset (Fin n)).filter (G.Adj y)).card ≤ Δ :=
        fun y _ => Nat.le_of_lt (hdeg y)
      have hcodeg_all : ∀ x ∈ (Finset.univ : Finset (Fin n)),
          ∀ y ∈ (Finset.univ : Finset (Fin n)), G.Adj x y →
            (((Finset.univ : Finset (Fin n)).filter (G.Adj x)).filter (G.Adj y)).card ≤ c :=
        fun x _ y _ hxy => hbook x y hxy
      have hsh := c15_maxCodegree_L_Z_vs_sumCard G Finset.univ Δ c L hL hΔ_all hcodeg_all
      rw [Finset.card_univ, Fintype.card_fin] at hsh
      have hcoeff : L * 2 ^ L + 2 * (2 + c) * Δ ≤ 4 * (2 + c) * Δ := by
        have hΔ_le2 : Δ ≤ 2 * (2 + c) * Δ := by
          calc
            Δ = 1 * Δ := (Nat.one_mul Δ).symm
            _ ≤ (2 * (2 + c)) * Δ := Nat.mul_le_mul_right Δ (by omega)
        calc
          L * 2 ^ L + 2 * (2 + c) * Δ
              ≤ Δ + 2 * (2 + c) * Δ := Nat.add_le_add_right hLpow _
          _ ≤ 2 * (2 + c) * Δ + 2 * (2 + c) * Δ := Nat.add_le_add_right hΔ_le2 _
          _ = 4 * (2 + c) * Δ := by ring
      have h8 : 8 * Δ ^ 2 * c10_Z G Finset.univ ≤ 4 * (2 + c) * Δ * c10_sumCard G Finset.univ := by
        calc
          8 * Δ ^ 2 * c10_Z G Finset.univ
              ≤ (L * n) * c10_Z G Finset.univ := Nat.mul_le_mul_right _ hΔsq
          _ = L * (n * c10_Z G Finset.univ) := by ring
          _ ≤ (L * 2 ^ L + 2 * (2 + c) * Δ) * c10_sumCard G Finset.univ := hsh
          _ ≤ (4 * (2 + c) * Δ) * c10_sumCard G Finset.univ :=
                Nat.mul_le_mul_right _ hcoeff
      have h2Δ : 2 * Δ * c10_Z G Finset.univ ≤ (2 + c) * c10_sumCard G Finset.univ := by
        have hpos : 0 < 4 * Δ := by omega
        have hmul : (4 * Δ) * (2 * Δ * c10_Z G Finset.univ) ≤
            (4 * Δ) * ((2 + c) * c10_sumCard G Finset.univ) := by
          calc
            (4 * Δ) * (2 * Δ * c10_Z G Finset.univ)
                = 8 * Δ ^ 2 * c10_Z G Finset.univ := by ring
            _ ≤ 4 * (2 + c) * Δ * c10_sumCard G Finset.univ := h8
            _ = (4 * Δ) * ((2 + c) * c10_sumCard G Finset.univ) := by ring
        exact Nat.le_of_mul_le_mul_left hmul hpos
      have hk_mul : (2 + c) * k ≤ 2 * Δ := by
        rw [hk_eq]
        exact Nat.mul_div_le (2 * Δ) (2 + c)
      have havg : k * c10_Z G Finset.univ ≤ c10_sumCard G Finset.univ := by
        have hmul : (2 + c) * (k * c10_Z G Finset.univ) ≤
            (2 + c) * c10_sumCard G Finset.univ := by
          calc
            (2 + c) * (k * c10_Z G Finset.univ)
                = ((2 + c) * k) * c10_Z G Finset.univ := by ring
            _ ≤ (2 * Δ) * c10_Z G Finset.univ := Nat.mul_le_mul_right _ hk_mul
            _ ≤ (2 + c) * c10_sumCard G Finset.univ := h2Δ
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      obtain ⟨I, hI_mem, hk_le_I⟩ := c14_exists_indep_ge_of_avg G Finset.univ k havg
      have hI_indep : G.IsIndepSet (I : Set (Fin n)) := ((c10_mem_indepSets G).mp hI_mem).2
      have hno : c1_NoBigMaxClique G I := c17_noBigMaxClique_of_indep G I hI_indep
      exact c1_cliqueTransversalNumber_le_sub_of_noBigMaxClique_card G I hno hk_le_I

lemma c18_bookFree_cliqueTransversal_beats_sqrt_classical {n c : ℕ} (hn : 2 ^ 16 ≤ n)
    (G : SimpleGraph (Fin n))
    (hbook : ∀ x y : Fin n, G.Adj x y → ∀ s : Finset (Fin n),
      (∀ w ∈ s, G.Adj x w ∧ G.Adj y w) → s.card ≤ c) :
    ∃ k : ℕ, n * Nat.log 2 n ≤ 256 * (2 + c) ^ 2 * k ^ 2 ∧
      Erdos151.cliqueTransversalNumber G ≤ n - k := by
  classical
  refine c18_bookFree_cliqueTransversal_beats_sqrt hn G ?_
  intro x y hxy
  refine hbook x y hxy _ ?_
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  exact hw

lemma c18_k2sFree_cliqueTransversal_beats_sqrt {n c : ℕ} (hn : 2 ^ 16 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcodeg : ∀ u v : Fin n, u ≠ v →
      ((Finset.univ : Finset (Fin n)).filter (fun w => G.Adj u w ∧ G.Adj v w)).card ≤ c) :
    ∃ k : ℕ, n * Nat.log 2 n ≤ 256 * (2 + c) ^ 2 * k ^ 2 ∧
      Erdos151.cliqueTransversalNumber G ≤ n - k := by
  refine c18_bookFree_cliqueTransversal_beats_sqrt hn G ?_
  intro x y hxy
  rw [Finset.filter_filter]
  exact hcodeg x y (G.ne_of_adj hxy)

lemma c18_k2sFree_cliqueTransversal_beats_sqrt_classical {n c : ℕ} (hn : 2 ^ 16 ≤ n)
    (G : SimpleGraph (Fin n))
    (hcodeg : ∀ u v : Fin n, u ≠ v → ∀ s : Finset (Fin n),
      (∀ w ∈ s, G.Adj u w ∧ G.Adj v w) → s.card ≤ c) :
    ∃ k : ℕ, n * Nat.log 2 n ≤ 256 * (2 + c) ^ 2 * k ^ 2 ∧
      Erdos151.cliqueTransversalNumber G ≤ n - k := by
  classical
  refine c18_k2sFree_cliqueTransversal_beats_sqrt hn G ?_
  intro u v huv
  refine hcodeg u v huv _ ?_
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  exact hw

lemma c18_omega_sqrt_capstone :
    (∀ {n : ℕ}, 2 ^ 16 ≤ n → n * Nat.log 2 n ≤ 256 * (Erdos151.H n) ^ 2) ∧
    (∀ {n c : ℕ}, 2 ^ 16 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      (∀ u v : Fin n, u ≠ v → ∀ s : Finset (Fin n),
        (∀ w ∈ s, G.Adj u w ∧ G.Adj v w) → s.card ≤ c) →
      ∃ k : ℕ, n * Nat.log 2 n ≤ 256 * (2 + c) ^ 2 * k ^ 2 ∧
        Erdos151.cliqueTransversalNumber G ≤ n - k) ∧
    (∀ {n : ℕ}, 2 ^ 128 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      (∀ s : Finset (Fin n), ¬ G.IsNClique 4 s) →
      ∃ k : ℕ, n * Nat.log 2 n ≤ 4096 * k ^ 2 * Nat.log 2 (Nat.log 2 n) ∧
        Erdos151.cliqueTransversalNumber G ≤ n - k) := by
  refine ⟨fun hn => c15_H_ge_sqrt_log hn, ?_, ?_⟩
  · intro n c hn G hcodeg
    exact c18_k2sFree_cliqueTransversal_beats_sqrt_classical hn G hcodeg
  · intro n hn G hK4
    exact c18_k4Free_cliqueTransversal_beats_sqrt_classical hn G hK4

lemma c18_H_ge_sqrt_log {n : ℕ} (hn : 2 ^ 16 ≤ n) :
    n * Nat.log 2 n ≤ 256 * (Erdos151.H n) ^ 2 :=
  c15_H_ge_sqrt_log hn

def c19_hasIndep (nonNbr : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | m + 1, k + 1, avail =>
    if avail == 0 || m < k then false
    else
      (avail.testBit m && c19_hasIndep nonNbr m k (avail &&& nonNbr m))
      || c19_hasIndep nonNbr m (k + 1) avail

lemma c19_hasIndep_sound {n : ℕ} (G : SimpleGraph (Fin n)) (nonNbr : ℕ → ℕ)
    (hmask : ∀ u v : Fin n, ¬ G.Adj u v → (nonNbr u.1).testBit v.1 = true)
    (m : ℕ) :
    ∀ (k avail : ℕ) (S : Finset (Fin n)),
      S.card = k →
      G.IsIndepSet (S : Set (Fin n)) →
      (∀ x ∈ S, x.1 < m ∧ avail.testBit x.1 = true) →
      c19_hasIndep nonNbr m k avail = true := by
  induction m with
  | zero =>
    intro k avail S hcard _ hdom
    cases k with
    | zero => rfl
    | succ k' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      have := (hdom x hx).1
      omega
  | succ m ih =>
    intro k avail S hcard hInd hdom
    cases k with
    | zero => rfl
    | succ k' =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have havail_ne : avail ≠ 0 := by
        obtain ⟨x, hx⟩ := hne
        intro h0
        have hb := (hdom x hx).2
        rw [h0, Nat.zero_testBit] at hb
        exact Bool.false_ne_true hb
      have hmk : ¬ (m < k') := by
        have hsub : S.image Fin.val ⊆ Finset.range (m + 1) := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          exact Finset.mem_range.mpr (hdom x hx).1
        have hcard_img : (S.image Fin.val).card = S.card :=
          Finset.card_image_of_injective S Fin.val_injective
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hcard_img, hcard] at hle
        omega
      have hcond : (avail == 0 || m < k') = false := by
        have h1 : (avail == 0) = false := beq_false_of_ne havail_ne
        have h2 : decide (m < k') = false := decide_eq_false hmk
        simp only [h1, h2, Bool.or_false]
      unfold c19_hasIndep
      rw [if_neg (by rw [hcond]; exact Bool.false_ne_true)]
      by_cases hex : ∃ v ∈ S, v.1 = m
      · obtain ⟨v, hvS, hvm⟩ := hex
        have hbit : avail.testBit m = true := by
          rw [← hvm]
          exact (hdom v hvS).2
        have hcard' : (S.erase v).card = k' := by
          rw [Finset.card_erase_of_mem hvS, hcard]
          omega
        have hInd' : G.IsIndepSet ((S.erase v : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy
          exact hInd (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
        have hdom' : ∀ x ∈ S.erase v, x.1 < m ∧ (avail &&& nonNbr m).testBit x.1 = true := by
          intro x hx
          have hxS : x ∈ S := Finset.mem_of_mem_erase hx
          have hxv : x ≠ v := Finset.ne_of_mem_erase hx
          have hlt : x.1 < m := by
            have h1 := (hdom x hxS).1
            have hne_val : x.1 ≠ m := by
              intro heq
              apply hxv
              exact Fin.ext (heq.trans hvm.symm)
            omega
          refine ⟨hlt, ?_⟩
          rw [Nat.testBit_and, (hdom x hxS).2]
          have hna : ¬ G.Adj v x := hInd hvS hxS hxv.symm
          have hnb := hmask v x hna
          rw [hvm] at hnb
          simp only [hnb, Bool.and_true]
        have hrec := ih k' (avail &&& nonNbr m) (S.erase v) hcard' hInd' hdom'
        simp only [hbit, hrec, Bool.and_true, Bool.true_or]
      · have hdom' : ∀ x ∈ S, x.1 < m ∧ avail.testBit x.1 = true := by
          intro x hx
          have h1 := (hdom x hx).1
          have hne_val : x.1 ≠ m := fun heq => hex ⟨x, hx, heq⟩
          exact ⟨by omega, (hdom x hx).2⟩
        have hrec := ih (k' + 1) avail S hcard hInd hdom'
        simp only [hrec, Bool.or_true]

lemma c19_hasIndep_max_sound {n : ℕ} (G : SimpleGraph (Fin n)) (nonNbr : ℕ → ℕ)
    (hmask : ∀ u v : Fin n, ¬ G.Adj u v → (nonNbr u.1).testBit v.1 = true)
    (k : ℕ) (S : Finset (Fin n))
    (hcard : S.card = k + 1)
    (hInd : G.IsIndepSet (S : Set (Fin n))) :
    ∃ u : Fin n, c19_hasIndep nonNbr u.1 k (nonNbr u.1) = true := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let u : Fin n := S.max' hne
  have huS : u ∈ S := Finset.max'_mem S hne
  refine ⟨u, c19_hasIndep_sound G nonNbr hmask u.1 k (nonNbr u.1) (S.erase u) ?_ ?_ ?_⟩
  · rw [Finset.card_erase_of_mem huS, hcard]
    omega
  · intro x hx y hy hxy
    exact hInd (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
  · intro x hx
    have hxS : x ∈ S := Finset.mem_of_mem_erase hx
    have hxu : x ≠ u := Finset.ne_of_mem_erase hx
    have hle : x ≤ u := Finset.le_max' S x hxS
    have hlt : x.1 < u.1 := lt_of_le_of_ne hle (fun heq => hxu (Fin.ext heq))
    have hna : ¬ G.Adj u x := hInd huS hxS hxu.symm
    exact ⟨hlt, hmask u x hna⟩

def c19_g17_adj (u : ℕ) : ℕ :=
  match u with
  | 0 => 52240
  | 1 => 1364
  | 2 => 43042
  | 3 => 74512
  | 4 => 139
  | 5 => 17284
  | 6 => 23042
  | 7 => 71728
  | 8 => 6186
  | 9 => 33896
  | 10 => 74243
  | 11 => 453
  | 12 => 41408
  | 13 => 21516
  | 14 => 73825
  | 15 => 70149
  | 16 => 50312
  | _ => 0

def c19_g17_nonNbr (u : ℕ) : ℕ :=
  match u with
  | 0 => 78831
  | 1 => 129707
  | 2 => 88029
  | 3 => 56559
  | 4 => 130932
  | 5 => 113787
  | 6 => 108029
  | 7 => 59343
  | 8 => 124885
  | 9 => 97175
  | 10 => 56828
  | 11 => 130618
  | 12 => 89663
  | 13 => 109555
  | 14 => 57246
  | 15 => 60922
  | 16 => 80759
  | _ => 0

lemma c19_H_le_of_triFree_witness {n k : ℕ} (G : SimpleGraph (Fin n))
    (htri : G.CliqueFree 3)
    (hind : ∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) → S.card ≤ k) :
    Erdos151.H n ≤ k := by
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, c3_zero_mem_H_set n⟩
  · intro m hm
    obtain ⟨S, hS⟩ := hm G htri
    rw [SimpleGraph.isNIndepSet_iff] at hS
    rw [← hS.2]
    exact hind S hS.1

lemma c19_hasIndep_step_false (nonNbr : ℕ → ℕ) (m k avail : ℕ)
    (h1 : (avail.testBit m && c19_hasIndep nonNbr m k (avail &&& nonNbr m)) = false)
    (h2 : c19_hasIndep nonNbr m (k + 1) avail = false) :
    c19_hasIndep nonNbr (m + 1) (k + 1) avail = false := by
  unfold c19_hasIndep
  split
  · rfl
  · simp only [h1, h2, Bool.or_false]

def c19_g22_adj (u : ℕ) : ℕ :=
  match u with
  | 0 => 68874
  | 1 => 135701
  | 2 => 271402
  | 3 => 540757
  | 4 => 1081514
  | 5 => 2163028
  | 6 => 133800
  | 7 => 267600
  | 8 => 533153
  | 9 => 1066306
  | 10 => 2130565
  | 11 => 2396225
  | 12 => 600194
  | 13 => 1200388
  | 14 => 2400776
  | 15 => 609296
  | 16 => 1216545
  | 17 => 2433090
  | 18 => 673924
  | 19 => 1347848
  | 20 => 2695696
  | 21 => 1199136
  | _ => 0

def c19_g22_nonNbr (u : ℕ) : ℕ :=
  match u with
  | 0 => 4125429
  | 1 => 4058602
  | 2 => 3922901
  | 3 => 3653546
  | 4 => 3112789
  | 5 => 2031275
  | 6 => 4060503
  | 7 => 3926703
  | 8 => 3661150
  | 9 => 3127997
  | 10 => 2063738
  | 11 => 1798078
  | 12 => 3594109
  | 13 => 2993915
  | 14 => 1793527
  | 15 => 3585007
  | 16 => 2977758
  | 17 => 1761213
  | 18 => 3520379
  | 19 => 2846455
  | 20 => 1498607
  | 21 => 2995167
  | _ => 0

lemma c19_no_indep_of_chunks {n : ℕ} (G : SimpleGraph (Fin n)) (nonNbr : ℕ → ℕ)
    (hmask : ∀ u v : Fin n, ¬ G.Adj u v → (nonNbr u.1).testBit v.1 = true)
    (k : ℕ)
    (hchunks : ∀ u : Fin n, k ≤ u.1 → c19_hasIndep nonNbr u.1 k (nonNbr u.1) = false)
    (S : Finset (Fin n)) (hInd : G.IsIndepSet (S : Set (Fin n))) :
    S.card ≤ k := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ S.card by omega)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let u : Fin n := T.max' hTne
  have huT : u ∈ T := Finset.max'_mem T hTne
  let T' : Finset (Fin n) := T.erase u
  have hT'card : T'.card = k := by
    rw [Finset.card_erase_of_mem huT, hTcard]
    omega
  have hT'Ind : G.IsIndepSet (T' : Set (Fin n)) := by
    intro a ha b hb hab
    exact hInd (hTS (Finset.mem_of_mem_erase ha)) (hTS (Finset.mem_of_mem_erase hb)) hab
  have hT'dom : ∀ x ∈ T', x.1 < u.1 ∧ (nonNbr u.1).testBit x.1 = true := by
    intro x hx
    have hxT : x ∈ T := Finset.mem_of_mem_erase hx
    have hxu : x ≠ u := Finset.ne_of_mem_erase hx
    have hle : x ≤ u := Finset.le_max' T x hxT
    have hlt : x.1 < u.1 := lt_of_le_of_ne hle (fun h => hxu (Fin.ext h))
    refine ⟨hlt, hmask u x (hInd (hTS huT) (hTS hxT) hxu.symm)⟩
  have hku : k ≤ u.1 := by
    have hsub : T'.image Fin.val ⊆ Finset.range u.1 := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (hT'dom x hx).1
    have hcard_img : (T'.image Fin.val).card = T'.card :=
      Finset.card_image_of_injective T' Fin.val_injective
    calc k = T'.card := hT'card.symm
      _ = (T'.image Fin.val).card := hcard_img.symm
      _ ≤ (Finset.range u.1).card := Finset.card_le_card hsub
      _ = u.1 := Finset.card_range u.1
  have htrue := c19_hasIndep_sound G nonNbr hmask u.1 k (nonNbr u.1) T' hT'card hT'Ind hT'dom
  rw [hchunks u hku] at htrue
  exact Bool.false_ne_true htrue

lemma c20_H_two_le_one : Erdos151.H 2 ≤ 1 := by
  refine c19_H_le_of_triFree_witness (⊤ : SimpleGraph (Fin 2)) ?_ ?_
  · intro t ht
    have hle : t.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ t
    have h3 := ht.2
    simp only [Fintype.card_fin] at hle
    omega
  · intro S hS
    by_contra hgt
    have h1 : 1 < S.card := by omega
    rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
    exact hS (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab hab

lemma c20_of_indep_rest_parity {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) (hI : G.IsIndepSet (I : Set (Fin n)))
    (hH : Erdos151.H n ≤ I.card + m + 2)
    (hR : (m + 2) * (m + 2) / 2 + 1 + (m + 2) % 2 ≤
      ((Finset.univ : Finset (Fin n)).filter (fun w => w ∉ I ∧ ∀ u ∈ I, ¬ G.Adj u w)).card) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let R := (Finset.univ : Finset (Fin n)).filter (fun w => w ∉ I ∧ ∀ u ∈ I, ¬ G.Adj u w)
  have hIR : c2_IndepRest G I R := by
    rw [c4_probe_2]
    refine ⟨hI, Finset.disjoint_left.mpr (fun x hxI hxR => (Finset.mem_filter.mp hxR).2.1 hxI), ?_⟩
    intro x hxI y hyR
    exact (Finset.mem_filter.mp hyR).2.2 x hxI
  rcases c2_exists_noBigMaxClique_parity G m I R hIR hR with ⟨S, hS, hScard⟩
  exact c5_target_of_complement_set_ge_H G ⟨S, hS, le_trans hH hScard⟩

def c20_allRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && c20_allRange f n

lemma c20_allRange_sound (f : ℕ → Bool) :
    ∀ (n : ℕ), c20_allRange f n = true → ∀ i < n, f i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [c20_allRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact c20_allRange_sound f n h.2 i hlt
    · exact h.1

def c20_allRangeFrom (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => f (start + k) && c20_allRangeFrom f start k

lemma c20_allRangeFrom_sound (f : ℕ → Bool) (start : ℕ) :
    ∀ (k : ℕ), c20_allRangeFrom f start k = true → ∀ i, start ≤ i → i < start + k → f i = true
  | 0, _, _, h1, h2 => by omega
  | k + 1, h, i, h1, h2 => by
    simp only [c20_allRangeFrom, Bool.and_eq_true] at h
    by_cases heq : i = start + k
    · subst heq; exact h.1
    · exact c20_allRangeFrom_sound f start k h.2 i h1 (by omega)

lemma c20_allRange22_of_four (f : ℕ → Bool)
    (h0 : c20_allRangeFrom f 0 6 = true)
    (h1 : c20_allRangeFrom f 6 6 = true)
    (h2 : c20_allRangeFrom f 12 6 = true)
    (h3 : c20_allRangeFrom f 18 4 = true) :
    ∀ i < 22, f i = true := by
  intro i hi
  by_cases c0 : i < 6
  · exact c20_allRangeFrom_sound f 0 6 h0 i (by omega) (by omega)
  · by_cases c1 : i < 12
    · exact c20_allRangeFrom_sound f 6 6 h1 i (by omega) (by omega)
    · by_cases c2 : i < 18
      · exact c20_allRangeFrom_sound f 12 6 h2 i (by omega) (by omega)
      · exact c20_allRangeFrom_sound f 18 4 h3 i (by omega) (by omega)

lemma c20_cliqueFree_three_of_adj_and_zero {n : ℕ} (adj : ℕ → ℕ)
    (G : SimpleGraph (Fin n)) (hadj : ∀ u v : Fin n, G.Adj u v ↔ (adj u.1).testBit v.1 = true)
    (hdisj : ∀ u v : Fin n, (adj u.1).testBit v.1 = true → (adj u.1 &&& adj v.1) = 0) :
    G.CliqueFree 3 := by
  intro t ht
  rcases Finset.card_eq_three.mp ht.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hmemA : a ∈ (({a, b, c} : Finset (Fin n)) : Set (Fin n)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_self a {b, c})
  have hmemB : b ∈ (({a, b, c} : Finset (Fin n)) : Set (Fin n)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))
  have hmemC : c ∈ (({a, b, c} : Finset (Fin n)) : Set (Fin n)) :=
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
  have h1 : (adj a.1).testBit b.1 = true := (hadj a b).mp (ht.1 hmemA hmemB hab)
  have h2 : (adj a.1).testBit c.1 = true := (hadj a c).mp (ht.1 hmemA hmemC hac)
  have h3 : (adj b.1).testBit c.1 = true := (hadj b c).mp (ht.1 hmemB hmemC hbc)
  have hz := hdisj a b h1
  have hbit : (adj a.1 &&& adj b.1).testBit c.1 = true := by
    rw [Nat.testBit_and, h2, h3]; rfl
  rw [hz, Nat.zero_testBit] at hbit
  exact Bool.false_ne_true hbit

lemma c20_g17_symm_bool :
    c20_allRange (fun u => c20_allRange (fun v => !(c19_g17_adj u).testBit v || (c19_g17_adj v).testBit u) 17) 17 = true := rfl

lemma c20_g17_irrefl_bool :
    c20_allRange (fun u => !(c19_g17_adj u).testBit u) 17 = true := rfl

lemma c20_g17_nonNbr_bool :
    c20_allRange (fun u => c20_allRange (fun v => (c19_g17_adj u).testBit v || (c19_g17_nonNbr u).testBit v) 17) 17 = true := rfl

lemma c20_g17_triFree_bool :
    c20_allRange (fun u => c20_allRange (fun v => !(c19_g17_adj u).testBit v || ((c19_g17_adj u &&& c19_g17_adj v) == 0)) 17) 17 = true := rfl

lemma c20_g17_chunk_5 : c19_hasIndep c19_g17_nonNbr 5 5 (c19_g17_nonNbr 5) = false := rfl

lemma c20_g17_chunk_6 : c19_hasIndep c19_g17_nonNbr 6 5 (c19_g17_nonNbr 6) = false := rfl

lemma c20_g17_chunk_7 : c19_hasIndep c19_g17_nonNbr 7 5 (c19_g17_nonNbr 7) = false := rfl

lemma c20_g17_chunk_8 : c19_hasIndep c19_g17_nonNbr 8 5 (c19_g17_nonNbr 8) = false := rfl

lemma c20_g17_chunk_9 : c19_hasIndep c19_g17_nonNbr 9 5 (c19_g17_nonNbr 9) = false := rfl

lemma c20_g17_chunk_10 : c19_hasIndep c19_g17_nonNbr 10 5 (c19_g17_nonNbr 10) = false := rfl

lemma c20_g17_chunk_11 : c19_hasIndep c19_g17_nonNbr 11 5 (c19_g17_nonNbr 11) = false := rfl

lemma c20_g17_chunk_12 : c19_hasIndep c19_g17_nonNbr 12 5 (c19_g17_nonNbr 12) = false := rfl

lemma c20_g17_chunk_13 : c19_hasIndep c19_g17_nonNbr 13 5 (c19_g17_nonNbr 13) = false := rfl

lemma c20_g17_chunk_14 : c19_hasIndep c19_g17_nonNbr 14 5 (c19_g17_nonNbr 14) = false := rfl

lemma c20_g17_chunk_15 : c19_hasIndep c19_g17_nonNbr 15 5 (c19_g17_nonNbr 15) = false := rfl

lemma c20_g17_chunk_16 : c19_hasIndep c19_g17_nonNbr 16 5 (c19_g17_nonNbr 16) = false := rfl

def c20_g17 : SimpleGraph (Fin 17) where
  Adj u v := (c19_g17_adj u.1).testBit v.1 = true
  symm := ⟨fun u v h => by
    have h1 := c20_allRange_sound _ 17 c20_g17_symm_bool u.1 u.2
    have h2 := c20_allRange_sound _ 17 h1 v.1 v.2
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
    rcases h2 with hne | hok
    · exact absurd h (by rw [hne]; exact Bool.false_ne_true)
    · exact hok⟩
  loopless := ⟨fun u h => by
    have h1 := c20_allRange_sound _ 17 c20_g17_irrefl_bool u.1 u.2
    simp only [Bool.not_eq_true'] at h1
    exact Bool.false_ne_true (h1.symm.trans h)⟩

lemma c20_g17_nonNbr_mask (u v : Fin 17) (h : ¬ c20_g17.Adj u v) :
    (c19_g17_nonNbr u.1).testBit v.1 = true := by
  have h1 := c20_allRange_sound _ 17 c20_g17_nonNbr_bool u.1 u.2
  have h2 := c20_allRange_sound _ 17 h1 v.1 v.2
  simp only [Bool.or_eq_true] at h2
  rcases h2 with hadj | hnn
  · exact absurd hadj h
  · exact hnn

lemma c20_g17_cliqueFree_three : c20_g17.CliqueFree 3 := by
  refine c20_cliqueFree_three_of_adj_and_zero c19_g17_adj c20_g17 (fun _ _ => Iff.rfl) ?_
  intro u v huv
  have h1 := c20_allRange_sound _ 17 c20_g17_triFree_bool u.1 u.2
  have h2 := c20_allRange_sound _ 17 h1 v.1 v.2
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
  rcases h2 with hne | hzero
  · exact absurd huv (by rw [hne]; exact Bool.false_ne_true)
  · exact hzero

lemma c20_g17_indep_le_five (S : Finset (Fin 17)) (hInd : c20_g17.IsIndepSet (S : Set (Fin 17))) :
    S.card ≤ 5 := by
  refine c19_no_indep_of_chunks c20_g17 c19_g17_nonNbr c20_g17_nonNbr_mask 5 ?_ S hInd
  intro u hu
  rcases u with ⟨m, hlt⟩
  change 5 ≤ m at hu
  change c19_hasIndep c19_g17_nonNbr m 5 (c19_g17_nonNbr m) = false
  have hcases : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨
      m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c20_g17_chunk_5
  · exact c20_g17_chunk_6
  · exact c20_g17_chunk_7
  · exact c20_g17_chunk_8
  · exact c20_g17_chunk_9
  · exact c20_g17_chunk_10
  · exact c20_g17_chunk_11
  · exact c20_g17_chunk_12
  · exact c20_g17_chunk_13
  · exact c20_g17_chunk_14
  · exact c20_g17_chunk_15
  · exact c20_g17_chunk_16

lemma c20_H_seventeen_le_five : Erdos151.H 17 ≤ 5 :=
  c19_H_le_of_triFree_witness c20_g17 c20_g17_cliqueFree_three c20_g17_indep_le_five

lemma c20_target_of_n_le_eighteen {n : ℕ} (hn : n ≤ 18) (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  by_cases h16 : n ≤ 16
  · exact c12_target_of_n_le_sixteen n h16 G
  · by_cases h17 : n = 17
    · subst h17
      have hH : Erdos151.H 17 ≤ 5 := c20_H_seventeen_le_five
      have hE : Erdos151.cliqueTransversalNumber G ≤ 17 - 5 :=
        c2_egt_parity_bound (n := 17) (k := 5) (by omega) (by omega) G
      omega
    · have h18 : n = 18 := by omega
      subst h18
      exact c10_toy_n18_cliqueTransversal_le_sub_H G

lemma c20_g22_irrefl_bool :
    c20_allRange (fun u => !(c19_g22_adj u).testBit u) 22 = true := rfl

lemma c20_g22_symm_0 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => !(c19_g22_adj u).testBit v || (c19_g22_adj v).testBit u) 22) 0 6 = true := rfl

lemma c20_g22_symm_1 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => !(c19_g22_adj u).testBit v || (c19_g22_adj v).testBit u) 22) 6 6 = true := rfl

lemma c20_g22_symm_2 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => !(c19_g22_adj u).testBit v || (c19_g22_adj v).testBit u) 22) 12 6 = true := rfl

lemma c20_g22_symm_3 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => !(c19_g22_adj u).testBit v || (c19_g22_adj v).testBit u) 22) 18 4 = true := rfl

lemma c20_g22_nonNbr_0 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => (c19_g22_adj u).testBit v || (c19_g22_nonNbr u).testBit v) 22) 0 6 = true := rfl

lemma c20_g22_nonNbr_1 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => (c19_g22_adj u).testBit v || (c19_g22_nonNbr u).testBit v) 22) 6 6 = true := rfl

lemma c20_g22_nonNbr_2 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => (c19_g22_adj u).testBit v || (c19_g22_nonNbr u).testBit v) 22) 12 6 = true := rfl

lemma c20_g22_nonNbr_3 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => (c19_g22_adj u).testBit v || (c19_g22_nonNbr u).testBit v) 22) 18 4 = true := rfl

lemma c20_g22_triFree_0 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => !(c19_g22_adj u).testBit v || ((c19_g22_adj u &&& c19_g22_adj v) == 0)) 22) 0 6 = true := rfl

lemma c20_g22_triFree_1 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => !(c19_g22_adj u).testBit v || ((c19_g22_adj u &&& c19_g22_adj v) == 0)) 22) 6 6 = true := rfl

lemma c20_g22_triFree_2 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => !(c19_g22_adj u).testBit v || ((c19_g22_adj u &&& c19_g22_adj v) == 0)) 22) 12 6 = true := rfl

lemma c20_g22_triFree_3 :
    c20_allRangeFrom (fun u => c20_allRange (fun v => !(c19_g22_adj u).testBit v || ((c19_g22_adj u &&& c19_g22_adj v) == 0)) 22) 18 4 = true := rfl

lemma c20_g22_chunk_6 : c19_hasIndep c19_g22_nonNbr 6 6 (c19_g22_nonNbr 6) = false := rfl

lemma c20_g22_chunk_7 : c19_hasIndep c19_g22_nonNbr 7 6 (c19_g22_nonNbr 7) = false := rfl

lemma c20_g22_chunk_8 : c19_hasIndep c19_g22_nonNbr 8 6 (c19_g22_nonNbr 8) = false := rfl

lemma c20_g22_chunk_9 : c19_hasIndep c19_g22_nonNbr 9 6 (c19_g22_nonNbr 9) = false := rfl

lemma c20_g22_chunk_10 : c19_hasIndep c19_g22_nonNbr 10 6 (c19_g22_nonNbr 10) = false := rfl

lemma c20_g22_chunk_11 : c19_hasIndep c19_g22_nonNbr 11 6 (c19_g22_nonNbr 11) = false := rfl

lemma c20_g22_chunk_12 : c19_hasIndep c19_g22_nonNbr 12 6 (c19_g22_nonNbr 12) = false := rfl

lemma c20_g22_chunk_13 : c19_hasIndep c19_g22_nonNbr 13 6 (c19_g22_nonNbr 13) = false := rfl

lemma c20_g22_chunk_14 : c19_hasIndep c19_g22_nonNbr 14 6 (c19_g22_nonNbr 14) = false := rfl

lemma c20_g22_chunk_15 : c19_hasIndep c19_g22_nonNbr 15 6 (c19_g22_nonNbr 15) = false := rfl

lemma c20_g22_chunk_16 : c19_hasIndep c19_g22_nonNbr 16 6 (c19_g22_nonNbr 16) = false := rfl

lemma c20_g22_chunk_17 : c19_hasIndep c19_g22_nonNbr 17 6 (c19_g22_nonNbr 17) = false := rfl

lemma c20_g22_chunk_18 : c19_hasIndep c19_g22_nonNbr 18 6 (c19_g22_nonNbr 18) = false := rfl

lemma c20_g22_chunk_19 : c19_hasIndep c19_g22_nonNbr 19 6 (c19_g22_nonNbr 19) = false := rfl

lemma c20_g22_chunk_20 : c19_hasIndep c19_g22_nonNbr 20 6 (c19_g22_nonNbr 20) = false := rfl

lemma c20_g22_chunk_21 : c19_hasIndep c19_g22_nonNbr 21 6 (c19_g22_nonNbr 21) = false := rfl

def c20_g22 : SimpleGraph (Fin 22) where
  Adj u v := (c19_g22_adj u.1).testBit v.1 = true
  symm := ⟨fun u v h => by
    have h1 := c20_allRange22_of_four _ c20_g22_symm_0 c20_g22_symm_1 c20_g22_symm_2 c20_g22_symm_3 u.1 u.2
    have h2 := c20_allRange_sound _ 22 h1 v.1 v.2
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
    rcases h2 with hne | hok
    · exact absurd h (by rw [hne]; exact Bool.false_ne_true)
    · exact hok⟩
  loopless := ⟨fun u h => by
    have h1 := c20_allRange_sound _ 22 c20_g22_irrefl_bool u.1 u.2
    simp only [Bool.not_eq_true'] at h1
    exact Bool.false_ne_true (h1.symm.trans h)⟩

lemma c20_g22_nonNbr_mask (u v : Fin 22) (h : ¬ c20_g22.Adj u v) :
    (c19_g22_nonNbr u.1).testBit v.1 = true := by
  have h1 := c20_allRange22_of_four _ c20_g22_nonNbr_0 c20_g22_nonNbr_1 c20_g22_nonNbr_2 c20_g22_nonNbr_3 u.1 u.2
  have h2 := c20_allRange_sound _ 22 h1 v.1 v.2
  simp only [Bool.or_eq_true] at h2
  rcases h2 with hadj | hnn
  · exact absurd hadj h
  · exact hnn

lemma c20_g22_cliqueFree_three : c20_g22.CliqueFree 3 := by
  refine c20_cliqueFree_three_of_adj_and_zero c19_g22_adj c20_g22 (fun _ _ => Iff.rfl) ?_
  intro u v huv
  have h1 := c20_allRange22_of_four _ c20_g22_triFree_0 c20_g22_triFree_1 c20_g22_triFree_2 c20_g22_triFree_3 u.1 u.2
  have h2 := c20_allRange_sound _ 22 h1 v.1 v.2
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
  rcases h2 with hne | hzero
  · exact absurd huv (by rw [hne]; exact Bool.false_ne_true)
  · exact hzero

lemma c20_g22_indep_le_six (S : Finset (Fin 22)) (hInd : c20_g22.IsIndepSet (S : Set (Fin 22))) :
    S.card ≤ 6 := by
  refine c19_no_indep_of_chunks c20_g22 c19_g22_nonNbr c20_g22_nonNbr_mask 6 ?_ S hInd
  intro u hu
  rcases u with ⟨m, hlt⟩
  change 6 ≤ m at hu
  change c19_hasIndep c19_g22_nonNbr m 6 (c19_g22_nonNbr m) = false
  have hcases : m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨
      m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c20_g22_chunk_6
  · exact c20_g22_chunk_7
  · exact c20_g22_chunk_8
  · exact c20_g22_chunk_9
  · exact c20_g22_chunk_10
  · exact c20_g22_chunk_11
  · exact c20_g22_chunk_12
  · exact c20_g22_chunk_13
  · exact c20_g22_chunk_14
  · exact c20_g22_chunk_15
  · exact c20_g22_chunk_16
  · exact c20_g22_chunk_17
  · exact c20_g22_chunk_18
  · exact c20_g22_chunk_19
  · exact c20_g22_chunk_20
  · exact c20_g22_chunk_21

lemma c20_H_twentytwo_le_six : Erdos151.H 22 ≤ 6 :=
  c19_H_le_of_triFree_witness c20_g22 c20_g22_cliqueFree_three c20_g22_indep_le_six

lemma c20_target_of_n_le_twentytwo {n : ℕ} (hn : n ≤ 22) (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  by_cases h18 : n ≤ 18
  · exact c20_target_of_n_le_eighteen h18 G
  · have hH : Erdos151.H n ≤ 6 := le_trans (c4_H_mono hn) c20_H_twentytwo_le_six
    have hE : Erdos151.cliqueTransversalNumber G ≤ n - 6 :=
      c2_egt_parity_bound (n := n) (k := 6) (by omega) (by omega) G
    omega

lemma c20_target_of_open_gap_ge23
    (h_gap : ∀ {n : ℕ}, 23 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  intro n G
  by_cases h22 : n ≤ 22
  · exact c20_target_of_n_le_twentytwo h22 G
  · exact h_gap (by omega) G

lemma c20_H_one_le_one : Erdos151.H 1 ≤ 1 := by
  refine c19_H_le_of_triFree_witness (⊥ : SimpleGraph (Fin 1)) ?_ ?_
  · intro t ht
    have hle : t.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ t
    have h3 := ht.2
    simp only [Fintype.card_fin] at hle
    omega
  · intro S _
    have hle : S.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hle
    exact hle

lemma c20_H_twentythree_le_seven : Erdos151.H 23 ≤ 7 := by
  have h1 : Erdos151.H 23 ≤ Erdos151.H 22 + Erdos151.H 1 := c8_H_add_le 22 1
  have h22 : Erdos151.H 22 ≤ 6 := c20_H_twentytwo_le_six
  have h1' : Erdos151.H 1 ≤ 1 := c20_H_one_le_one
  omega

lemma c20_toy_n23_min_counterexample_profile (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23) :
    (∀ v : Fin 23, ∀ s : Finset (Fin 23), (∀ w ∈ s, G.Adj v w) → s.card ≤ 6) ∧
    (∀ S : Finset (Fin 23), G.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 6) ∧
    ¬ G.CliqueFree 3 := by
  have hH23 : Erdos151.H 23 ≤ 7 := c20_H_twentythree_le_seven
  refine ⟨?_, ?_, ?_⟩
  · intro v s hs
    by_contra hlt
    classical
    exact hfail (c5_target_of_complement_set_ge_H G
      ⟨s, c5_noBigMaxClique_subset_nhd G v s hs, by omega⟩)
  · intro S hS
    by_contra hlt
    exact hfail (c5_target_of_complement_set_ge_H G
      ⟨S, c17_noBigMaxClique_of_indep G S hS, by omega⟩)
  · intro htri
    exact hfail (c2_cliqueTransversal_triangleFree_le 23 G htri)

lemma c20_toy_n23_counterexample_exact_values (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23) :
    Erdos151.H 23 = 7 ∧ Erdos151.cliqueTransversalNumber G = 17 := by
  have hH23 : Erdos151.H 23 ≤ 7 := c20_H_twentythree_le_seven
  have hE : Erdos151.cliqueTransversalNumber G ≤ 23 - 6 :=
    c2_egt_parity_bound (n := 23) (k := 6) (by omega) (by omega) G
  omega

lemma c20_n23_of_allEdgesInTriangle (G : SimpleGraph (Fin 23))
    (htri : ∀ u w : Fin 23, G.Adj u w → ∃ z : Fin 23, G.Adj u z ∧ G.Adj w z) :
    Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23 := by
  classical
  have hIR : c2_IndepRest G ∅ Finset.univ := by
    rw [c4_probe_2]
    refine ⟨?_, Finset.disjoint_empty_left Finset.univ, ?_⟩
    · intro x hx
      exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
    · intro x hx
      exact False.elim (Finset.notMem_empty x hx)
  have hcard : (5 + 2) * (5 + 1) / 2 + 2 ≤ (Finset.univ : Finset (Fin 23)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  rcases c2_exists_noBigMaxClique_allEdgesInTriangle G htri 5 ∅ Finset.univ hIR hcard with
    ⟨S, hS, hScard⟩
  have hH23 : Erdos151.H 23 ≤ 7 := c20_H_twentythree_le_seven
  simp only [Finset.card_empty, zero_add] at hScard
  exact c5_target_of_complement_set_ge_H G ⟨S, hS, by omega⟩

lemma c20_toy_n23_has_maximal_edge (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23) :
    ∃ u w : Fin 23, G.Adj u w ∧ ∀ z : Fin 23, ¬ (G.Adj u z ∧ G.Adj w z) := by
  by_contra h
  apply hfail
  apply c20_n23_of_allEdgesInTriangle G
  intro u w huv
  by_contra hno
  exact h ⟨u, w, huv, fun z hz => hno ⟨z, hz⟩⟩

lemma c20_n23_of_exists_deg_le_three (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (v : Fin 23) (hdeg : ((Finset.univ : Finset (Fin 23)).filter (fun u => G.Adj v u)).card ≤ 3) :
    Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23 := by
  have hIR0 : c2_IndepRest G ∅ Finset.univ := by
    rw [c4_probe_2]
    refine ⟨?_, Finset.disjoint_empty_left Finset.univ, ?_⟩
    · intro x hx
      exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
    · intro x hx
      exact False.elim (Finset.notMem_empty x hx)
  rcases c2_cliqueTransversal_delete_step G ∅ Finset.univ hIR0 v (Finset.mem_univ v) with
    ⟨hIR1, hIcard, hRcard⟩
  have huniv : (Finset.univ : Finset (Fin 23)).card = 23 := by
    simp only [Finset.card_univ, Fintype.card_fin]
  have h19 : (4 + 2) * (4 + 2) / 2 + 1 + (4 + 2) % 2 ≤
      ((Finset.univ : Finset (Fin 23)).filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card := by
    omega
  rcases c2_exists_noBigMaxClique_parity G 4 (insert v ∅)
    ((Finset.univ : Finset (Fin 23)).filter (fun u => u ≠ v ∧ ¬ G.Adj v u)) hIR1 h19 with
    ⟨S, hS, hScard⟩
  have hH23 : Erdos151.H 23 ≤ 7 := c20_H_twentythree_le_seven
  simp only [Finset.card_empty, zero_add] at hIcard
  exact c5_target_of_complement_set_ge_H G ⟨S, hS, by omega⟩

lemma c20_toy_n23_min_deg_ge_four (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23) (v : Fin 23) :
    ∃ s : Finset (Fin 23), (∀ w ∈ s, G.Adj v w) ∧ 4 ≤ s.card := by
  classical
  by_contra h
  apply hfail
  refine c20_n23_of_exists_deg_le_three G v ?_
  by_contra hgt
  exact h ⟨(Finset.univ : Finset (Fin 23)).filter (fun u => G.Adj v u),
    fun w hw => (Finset.mem_filter.mp hw).2, by omega⟩

lemma c20_n23_of_nonadj_pair_rest_ge_14 (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (u v : Fin 23) (hne : v ≠ u) (hnadj : ¬ G.Adj u v)
    (h14 : 14 ≤ ((Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)).card) :
    Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23 := by
  have hIR0 : c2_IndepRest G ∅ Finset.univ := by
    rw [c4_probe_2]
    refine ⟨?_, Finset.disjoint_empty_left Finset.univ, ?_⟩
    · intro x hx
      exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
    · intro x hx
      exact False.elim (Finset.notMem_empty x hx)
  rcases c2_cliqueTransversal_delete_step G ∅ Finset.univ hIR0 u (Finset.mem_univ u) with
    ⟨hIR1, hI1, _⟩
  have hvR1 : v ∈ (Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne, hnadj⟩
  rcases c2_cliqueTransversal_delete_step G (insert u ∅)
    ((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)) hIR1 v hvR1 with
    ⟨hIR2, hI2, _⟩
  have hsub : (Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w) ⊆
      ((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
        (fun w => w ≠ v ∧ ¬ G.Adj v w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwu, hwv, hnu, hnv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hnu⟩, hwv, hnv⟩
  have hcard_le := Finset.card_le_card hsub
  have h14' : (3 + 2) * (3 + 2) / 2 + 1 + (3 + 2) % 2 ≤
      (((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
        (fun w => w ≠ v ∧ ¬ G.Adj v w)).card := by
    omega
  rcases c2_exists_noBigMaxClique_parity G 3 (insert v (insert u ∅))
    (((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)) hIR2 h14' with
    ⟨S, hS, hScard⟩
  have hH23 : Erdos151.H 23 ≤ 7 := c20_H_twentythree_le_seven
  simp only [Finset.card_empty, zero_add] at hI1
  exact c5_target_of_complement_set_ge_H G ⟨S, hS, by omega⟩

lemma c20_toy_n23_nonadj_pair_rest_le_13 (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23)
    (u v : Fin 23) (hne : v ≠ u) (hnadj : ¬ G.Adj u v) :
    ∀ s : Finset (Fin 23),
      (∀ w ∈ s, w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w) → s.card ≤ 13 := by
  intro s hs
  classical
  by_contra hgt
  apply hfail
  refine c20_n23_of_nonadj_pair_rest_ge_14 G u v hne hnadj ?_
  have hsub : s ⊆ (Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hs w hw⟩
  have hle := Finset.card_le_card hsub
  omega

lemma c20_n23_of_indep_triple_rest_ge_9 (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (u v x : Fin 23) (hvu : v ≠ u) (hxu : x ≠ u) (hxv : x ≠ v)
    (huv : ¬ G.Adj u v) (hux : ¬ G.Adj u x) (hvx : ¬ G.Adj v x)
    (h9 : 9 ≤ ((Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w)).card) :
    Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23 := by
  have hIR0 : c2_IndepRest G ∅ Finset.univ := by
    rw [c4_probe_2]
    refine ⟨?_, Finset.disjoint_empty_left Finset.univ, ?_⟩
    · intro y hy
      exact False.elim (Finset.notMem_empty y (Finset.mem_coe.mp hy))
    · intro y hy
      exact False.elim (Finset.notMem_empty y hy)
  rcases c2_cliqueTransversal_delete_step G ∅ Finset.univ hIR0 u (Finset.mem_univ u) with
    ⟨hIR1, hI1, _⟩
  have hvR1 : v ∈ (Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvu, huv⟩
  rcases c2_cliqueTransversal_delete_step G (insert u ∅)
    ((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)) hIR1 v hvR1 with
    ⟨hIR2, hI2, _⟩
  have hxR2 : x ∈ ((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, hux⟩, hxv, hvx⟩
  rcases c2_cliqueTransversal_delete_step G (insert v (insert u ∅))
    (((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)) hIR2 x hxR2 with
    ⟨hIR3, hI3, _⟩
  have hsub : (Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w) ⊆
      (((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
        (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
        (fun w => w ≠ x ∧ ¬ G.Adj x w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwu, hwv, hwx, hnu, hnv, hnx⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hnu⟩, hwv, hnv⟩, hwx, hnx⟩
  have hcard_le := Finset.card_le_card hsub
  have h9' : (2 + 2) * (2 + 2) / 2 + 1 + (2 + 2) % 2 ≤
      ((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
        (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
        (fun w => w ≠ x ∧ ¬ G.Adj x w)).card := by
    omega
  rcases c2_exists_noBigMaxClique_parity G 2 (insert x (insert v (insert u ∅)))
    ((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
      (fun w => w ≠ x ∧ ¬ G.Adj x w)) hIR3 h9' with
    ⟨S, hS, hScard⟩
  have hH23 : Erdos151.H 23 ≤ 7 := c20_H_twentythree_le_seven
  simp only [Finset.card_empty, zero_add] at hI1
  exact c5_target_of_complement_set_ge_H G ⟨S, hS, by omega⟩

lemma c20_toy_n23_indep_triple_rest_le_8 (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23)
    (u v x : Fin 23) (hvu : v ≠ u) (hxu : x ≠ u) (hxv : x ≠ v)
    (huv : ¬ G.Adj u v) (hux : ¬ G.Adj u x) (hvx : ¬ G.Adj v x) :
    ∀ s : Finset (Fin 23),
      (∀ w ∈ s, w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w) → s.card ≤ 8 := by
  intro s hs
  classical
  by_contra hgt
  apply hfail
  refine c20_n23_of_indep_triple_rest_ge_9 G u v x hvu hxu hxv huv hux hvx ?_
  have hsub : s ⊆ (Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hs w hw⟩
  have hle := Finset.card_le_card hsub
  omega

lemma c20_n23_counterexample_obstructions (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23) :
    (Erdos151.H 23 = 7 ∧ Erdos151.cliqueTransversalNumber G = 17) ∧
    (∀ v : Fin 23, ∀ s : Finset (Fin 23), (∀ w ∈ s, G.Adj v w) → s.card ≤ 6) ∧
    (∀ v : Fin 23, ∃ s : Finset (Fin 23), (∀ w ∈ s, G.Adj v w) ∧ 4 ≤ s.card) ∧
    (∀ S : Finset (Fin 23), G.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 6) ∧
    (¬ G.CliqueFree 3) ∧
    (∃ u w : Fin 23, G.Adj u w ∧ ∀ z : Fin 23, ¬ (G.Adj u z ∧ G.Adj w z)) ∧
    (∀ u v : Fin 23, v ≠ u → ¬ G.Adj u v → ∀ s : Finset (Fin 23),
      (∀ w ∈ s, w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w) → s.card ≤ 13) ∧
    (∀ u v x : Fin 23, v ≠ u → x ≠ u → x ≠ v → ¬ G.Adj u v → ¬ G.Adj u x → ¬ G.Adj v x →
      ∀ s : Finset (Fin 23),
        (∀ w ∈ s, w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w) →
        s.card ≤ 8) := by
  rcases c20_toy_n23_min_counterexample_profile G hfail with ⟨hdegMax, hindMax, hnotTri⟩
  exact ⟨c20_toy_n23_counterexample_exact_values G hfail,
    hdegMax,
    c20_toy_n23_min_deg_ge_four G hfail,
    hindMax,
    hnotTri,
    c20_toy_n23_has_maximal_edge G hfail,
    fun u v hne hnadj => c20_toy_n23_nonadj_pair_rest_le_13 G hfail u v hne hnadj,
    fun u v x hvu hxu hxv huv hux hvx =>
      c20_toy_n23_indep_triple_rest_le_8 G hfail u v x hvu hxu hxv huv hux hvx⟩

lemma c20_n23_of_indep_quad_rest_ge_6 (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (u v x y : Fin 23) (hvu : v ≠ u) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyx : y ≠ x)
    (huv : ¬ G.Adj u v) (hux : ¬ G.Adj u x) (huy : ¬ G.Adj u y)
    (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hxy : ¬ G.Adj x y)
    (h6 : 6 ≤ ((Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ w ≠ y ∧
        ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w)).card) :
    Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23 := by
  have hIR0 : c2_IndepRest G ∅ Finset.univ := by
    rw [c4_probe_2]
    refine ⟨?_, Finset.disjoint_empty_left Finset.univ, ?_⟩
    · intro a ha
      exact False.elim (Finset.notMem_empty a (Finset.mem_coe.mp ha))
    · intro a ha
      exact False.elim (Finset.notMem_empty a ha)
  rcases c2_cliqueTransversal_delete_step G ∅ Finset.univ hIR0 u (Finset.mem_univ u) with
    ⟨hIR1, hI1, _⟩
  have hvR1 : v ∈ (Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvu, huv⟩
  rcases c2_cliqueTransversal_delete_step G (insert u ∅)
    ((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)) hIR1 v hvR1 with
    ⟨hIR2, hI2, _⟩
  have hxR2 : x ∈ ((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, hux⟩, hxv, hvx⟩
  rcases c2_cliqueTransversal_delete_step G (insert v (insert u ∅))
    (((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)) hIR2 x hxR2 with
    ⟨hIR3, hI3, _⟩
  have hyR3 : y ∈ (((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
      (fun w => w ≠ x ∧ ¬ G.Adj x w) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyu, huy⟩, hyv, hvy⟩, hyx, hxy⟩
  rcases c2_cliqueTransversal_delete_step G (insert x (insert v (insert u ∅)))
    ((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
      (fun w => w ≠ x ∧ ¬ G.Adj x w)) hIR3 y hyR3 with
    ⟨hIR4, hI4, _⟩
  have hsub : (Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ w ≠ y ∧
        ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w) ⊆
      ((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
        (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
        (fun w => w ≠ x ∧ ¬ G.Adj x w)).filter
        (fun w => w ≠ y ∧ ¬ G.Adj y w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwu, hwv, hwx, hwy, hnu, hnv, hnx, hny⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hnu⟩, hwv, hnv⟩, hwx, hnx⟩, hwy, hny⟩
  have hcard_le := Finset.card_le_card hsub
  have h6' : (1 + 2) * (1 + 2) / 2 + 1 + (1 + 2) % 2 ≤
      (((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
        (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
        (fun w => w ≠ x ∧ ¬ G.Adj x w)).filter
        (fun w => w ≠ y ∧ ¬ G.Adj y w)).card := by
    omega
  rcases c2_exists_noBigMaxClique_parity G 1 (insert y (insert x (insert v (insert u ∅))))
    (((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
      (fun w => w ≠ x ∧ ¬ G.Adj x w)).filter
      (fun w => w ≠ y ∧ ¬ G.Adj y w)) hIR4 h6' with
    ⟨S, hS, hScard⟩
  have hH23 : Erdos151.H 23 ≤ 7 := c20_H_twentythree_le_seven
  simp only [Finset.card_empty, zero_add] at hI1
  exact c5_target_of_complement_set_ge_H G ⟨S, hS, by omega⟩

lemma c20_toy_n23_indep_quad_rest_le_5 (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23)
    (u v x y : Fin 23) (hvu : v ≠ u) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyx : y ≠ x)
    (huv : ¬ G.Adj u v) (hux : ¬ G.Adj u x) (huy : ¬ G.Adj u y)
    (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hxy : ¬ G.Adj x y) :
    ∀ s : Finset (Fin 23),
      (∀ w ∈ s, w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ w ≠ y ∧
        ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w) → s.card ≤ 5 := by
  intro s hs
  classical
  by_contra hgt
  apply hfail
  refine c20_n23_of_indep_quad_rest_ge_6 G u v x y hvu hxu hxv hyu hyv hyx
    huv hux huy hvx hvy hxy ?_
  have hsub : s ⊆ (Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ w ≠ y ∧
        ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hs w hw⟩
  have hle := Finset.card_le_card hsub
  omega

lemma c20_n23_of_indep_five_rest_ge_3 (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (u v x y z : Fin 23)
    (hvu : v ≠ u) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyx : y ≠ x)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzx : z ≠ x) (hzy : z ≠ y)
    (huv : ¬ G.Adj u v) (hux : ¬ G.Adj u x) (huy : ¬ G.Adj u y) (huz : ¬ G.Adj u z)
    (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hvz : ¬ G.Adj v z)
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z)
    (h3 : 3 ≤ ((Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
        ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w)).card) :
    Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23 := by
  have hIR0 : c2_IndepRest G ∅ Finset.univ := by
    rw [c4_probe_2]
    refine ⟨?_, Finset.disjoint_empty_left Finset.univ, ?_⟩
    · intro a ha
      exact False.elim (Finset.notMem_empty a (Finset.mem_coe.mp ha))
    · intro a ha
      exact False.elim (Finset.notMem_empty a ha)
  rcases c2_cliqueTransversal_delete_step G ∅ Finset.univ hIR0 u (Finset.mem_univ u) with
    ⟨hIR1, hI1, _⟩
  have hvR1 : v ∈ (Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvu, huv⟩
  rcases c2_cliqueTransversal_delete_step G (insert u ∅)
    ((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)) hIR1 v hvR1 with
    ⟨hIR2, hI2, _⟩
  have hxR2 : x ∈ ((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, hux⟩, hxv, hvx⟩
  rcases c2_cliqueTransversal_delete_step G (insert v (insert u ∅))
    (((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)) hIR2 x hxR2 with
    ⟨hIR3, hI3, _⟩
  have hyR3 : y ∈ (((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
      (fun w => w ≠ x ∧ ¬ G.Adj x w) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyu, huy⟩, hyv, hvy⟩, hyx, hxy⟩
  rcases c2_cliqueTransversal_delete_step G (insert x (insert v (insert u ∅)))
    ((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
      (fun w => w ≠ x ∧ ¬ G.Adj x w)) hIR3 y hyR3 with
    ⟨hIR4, hI4, _⟩
  have hzR4 : z ∈ ((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
      (fun w => w ≠ x ∧ ¬ G.Adj x w)).filter
      (fun w => w ≠ y ∧ ¬ G.Adj y w) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzu, huz⟩, hzv, hvz⟩, hzx, hxz⟩, hzy, hyz⟩
  rcases c2_cliqueTransversal_delete_step G (insert y (insert x (insert v (insert u ∅))))
    (((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
      (fun w => w ≠ x ∧ ¬ G.Adj x w)).filter
      (fun w => w ≠ y ∧ ¬ G.Adj y w)) hIR4 z hzR4 with
    ⟨hIR5, hI5, _⟩
  have hsub : (Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
        ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w) ⊆
      (((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
        (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
        (fun w => w ≠ x ∧ ¬ G.Adj x w)).filter
        (fun w => w ≠ y ∧ ¬ G.Adj y w)).filter
        (fun w => w ≠ z ∧ ¬ G.Adj z w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwu, hwv, hwx, hwy, hwz, hnu, hnv, hnx, hny, hnz⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwu, hnu⟩, hwv, hnv⟩, hwx, hnx⟩, hwy, hny⟩,
        hwz, hnz⟩
  have hcard_le := Finset.card_le_card hsub
  have h3' : (0 + 2) * (0 + 2) / 2 + 1 + (0 + 2) % 2 ≤
      ((((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
        (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
        (fun w => w ≠ x ∧ ¬ G.Adj x w)).filter
        (fun w => w ≠ y ∧ ¬ G.Adj y w)).filter
        (fun w => w ≠ z ∧ ¬ G.Adj z w)).card := by
    omega
  rcases c2_exists_noBigMaxClique_parity G 0 (insert z (insert y (insert x (insert v (insert u ∅)))))
    ((((((Finset.univ : Finset (Fin 23)).filter (fun w => w ≠ u ∧ ¬ G.Adj u w)).filter
      (fun w => w ≠ v ∧ ¬ G.Adj v w)).filter
      (fun w => w ≠ x ∧ ¬ G.Adj x w)).filter
      (fun w => w ≠ y ∧ ¬ G.Adj y w)).filter
      (fun w => w ≠ z ∧ ¬ G.Adj z w)) hIR5 h3' with
    ⟨S, hS, hScard⟩
  have hH23 : Erdos151.H 23 ≤ 7 := c20_H_twentythree_le_seven
  simp only [Finset.card_empty, zero_add] at hI1
  exact c5_target_of_complement_set_ge_H G ⟨S, hS, by omega⟩

lemma c20_toy_n23_indep_five_rest_le_2 (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23)
    (u v x y z : Fin 23)
    (hvu : v ≠ u) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyx : y ≠ x)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzx : z ≠ x) (hzy : z ≠ y)
    (huv : ¬ G.Adj u v) (hux : ¬ G.Adj u x) (huy : ¬ G.Adj u y) (huz : ¬ G.Adj u z)
    (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hvz : ¬ G.Adj v z)
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z) :
    ∀ s : Finset (Fin 23),
      (∀ w ∈ s, w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
        ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w) → s.card ≤ 2 := by
  intro s hs
  classical
  by_contra hgt
  apply hfail
  refine c20_n23_of_indep_five_rest_ge_3 G u v x y z hvu hxu hxv hyu hyv hyx hzu hzv hzx hzy
    huv hux huy huz hvx hvy hvz hxy hxz hyz ?_
  have hsub : s ⊆ (Finset.univ : Finset (Fin 23)).filter
      (fun w => w ≠ u ∧ w ≠ v ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧
        ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hs w hw⟩
  have hle := Finset.card_le_card hsub
  omega

lemma c21_noBigMaxClique_nhd_union_dist3 {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (N T : Finset (Fin n))
    (hN : ∀ u ∈ N, G.Adj v u)
    (hNT : ∀ u ∈ N, ∀ w ∈ T, ¬ G.Adj u w)
    (hT : c1_NoBigMaxClique G T) :
    c1_NoBigMaxClique G (N ∪ T) := by
  classical
  have hN_nbmc : c1_NoBigMaxClique G N := by
    intro K hK hKN
    exact c1_noBigMaxClique_neighborFinset G v K hK
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hN x (hKN hx)⟩)
  have hTs_nbmc : c1_NoBigMaxClique G (T \ N) := by
    intro K hK hKT
    exact hT K hK (Finset.Subset.trans hKT Finset.sdiff_subset)
  have hU := c1_noBigMaxClique_union_of_nonadj G N (T \ N) Finset.disjoint_sdiff
    (fun a ha b hb => hNT a ha b (Finset.mem_sdiff.mp hb).1) hN_nbmc hTs_nbmc
  have hEq : N ∪ (T \ N) = N ∪ T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rwa [hEq] at hU

lemma c21_noBigMaxClique_nhd_union_indep {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (N I : Finset (Fin n))
    (hN : ∀ u ∈ N, G.Adj v u)
    (hNI : ∀ u ∈ N, ∀ w ∈ I, ¬ G.Adj u w)
    (hI : G.IsIndepSet (I : Set (Fin n))) :
    c1_NoBigMaxClique G (N ∪ I) :=
  c21_noBigMaxClique_nhd_union_dist3 G v N I hN hNI
    (by apply c1_noBigMaxClique_of_isIndepSet; exact hI)

lemma c21_hasIndep_step_both (nonNbr : ℕ → ℕ) (m k avail : ℕ)
    (h1 : c19_hasIndep nonNbr m k (avail &&& nonNbr m) = false)
    (h2 : c19_hasIndep nonNbr m (k + 1) avail = false) :
    c19_hasIndep nonNbr (m + 1) (k + 1) avail = false :=
  c19_hasIndep_step_false nonNbr m k avail (by rw [h1, Bool.and_false]) h2

lemma c21_hasIndep_step_skip (nonNbr : ℕ → ℕ) (m k avail : ℕ)
    (h0 : avail.testBit m = false)
    (h2 : c19_hasIndep nonNbr m (k + 1) avail = false) :
    c19_hasIndep nonNbr (m + 1) (k + 1) avail = false :=
  c19_hasIndep_step_false nonNbr m k avail (by rw [h0, Bool.false_and]) h2

def c21_g27_adj : ℕ → ℕ
  | 0 => 35160086
  | 1 => 69227553
  | 2 => 4268865
  | 3 => 2492720
  | 4 => 8413385
  | 5 => 9470154
  | 6 => 17565748
  | 7 => 33818416
  | 8 => 67653772
  | 9 => 25315460
  | 10 => 5777538
  | 11 => 33654344
  | 12 => 25362690
  | 13 => 69370900
  | 14 => 4293394
  | 15 => 17066017
  | 16 => 3430404
  | 17 => 35140104
  | 18 => 71401672
  | 19 => 10618177
  | 20 => 84083745
  | 21 => 50929674
  | 22 => 58999812
  | 23 => 71832112
  | 24 => 7377472
  | 25 => 73533569
  | 26 => 43262210
  | _ => 0

def c21_g27_nonNbr : ℕ → ℕ
  | 0 => 99057641
  | 1 => 64990174
  | 2 => 129948862
  | 3 => 131725007
  | 4 => 125804342
  | 5 => 124747573
  | 6 => 116651979
  | 7 => 100399311
  | 8 => 66563955
  | 9 => 108902267
  | 10 => 128440189
  | 11 => 100563383
  | 12 => 108855037
  | 13 => 64846827
  | 14 => 129924333
  | 15 => 117151710
  | 16 => 130787323
  | 17 => 99077623
  | 18 => 62816055
  | 19 => 123599550
  | 20 => 50133982
  | 21 => 83288053
  | 22 => 75217915
  | 23 => 62385615
  | 24 => 126840255
  | 25 => 60684158
  | 26 => 90955517
  | _ => 0

lemma c21_g27_chunk_7 : c19_hasIndep c21_g27_nonNbr 7 7 (c21_g27_nonNbr 7) = false := rfl

lemma c21_g27_chunk_8 : c19_hasIndep c21_g27_nonNbr 8 7 (c21_g27_nonNbr 8) = false := rfl

lemma c21_g27_chunk_9 : c19_hasIndep c21_g27_nonNbr 9 7 (c21_g27_nonNbr 9) = false := rfl

lemma c21_g27_chunk_10 : c19_hasIndep c21_g27_nonNbr 10 7 (c21_g27_nonNbr 10) = false := rfl

lemma c21_g27_chunk_11 : c19_hasIndep c21_g27_nonNbr 11 7 (c21_g27_nonNbr 11) = false := rfl

lemma c21_g27_chunk_12 : c19_hasIndep c21_g27_nonNbr 12 7 (c21_g27_nonNbr 12) = false := rfl

lemma c21_g27_chunk_13 : c19_hasIndep c21_g27_nonNbr 13 7 (c21_g27_nonNbr 13) = false := rfl

lemma c21_g27_chunk_14 : c19_hasIndep c21_g27_nonNbr 14 7 (c21_g27_nonNbr 14) = false := rfl

lemma c21_g27_chunk_15 : c19_hasIndep c21_g27_nonNbr 15 7 (c21_g27_nonNbr 15) = false := rfl

lemma c21_g27_chunk_16 : c19_hasIndep c21_g27_nonNbr 16 7 (c21_g27_nonNbr 16) = false := rfl

lemma c21_g27_chunk_17 : c19_hasIndep c21_g27_nonNbr 17 7 (c21_g27_nonNbr 17) = false := rfl

lemma c21_g27_chunk_18 : c19_hasIndep c21_g27_nonNbr 18 7 (c21_g27_nonNbr 18) = false := rfl

lemma c21_g27_chunk_19 : c19_hasIndep c21_g27_nonNbr 19 7 (c21_g27_nonNbr 19) = false := rfl

lemma c21_g27_chunk_20 : c19_hasIndep c21_g27_nonNbr 20 7 (c21_g27_nonNbr 20) = false :=
  c19_hasIndep_step_false c21_g27_nonNbr 19 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 18 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 17 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 16 6 _ rfl rfl)))

lemma c21_g27_chunk_21 : c19_hasIndep c21_g27_nonNbr 21 7 (c21_g27_nonNbr 21) = false :=
  c19_hasIndep_step_false c21_g27_nonNbr 20 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 19 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 18 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 17 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 16 6 _ rfl rfl))))

lemma c21_g27_chunk_22 : c19_hasIndep c21_g27_nonNbr 22 7 (c21_g27_nonNbr 22) = false :=
  c19_hasIndep_step_false c21_g27_nonNbr 21 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 20 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 19 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 18 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 17 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 16 6 _ rfl rfl)))))

lemma c21_g27_chunk_23 : c19_hasIndep c21_g27_nonNbr 23 7 (c21_g27_nonNbr 23) = false :=
  c19_hasIndep_step_false c21_g27_nonNbr 22 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 21 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 20 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 19 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 18 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 17 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 16 6 _ rfl rfl))))))

lemma c21_g27_chunk_24 : c19_hasIndep c21_g27_nonNbr 24 7 (c21_g27_nonNbr 24) = false :=
  c19_hasIndep_step_false c21_g27_nonNbr 23 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 22 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 21 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 20 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 19 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 18 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 17 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 16 6 _ rfl rfl)))))))

lemma c21_g27_chunk_25 : c19_hasIndep c21_g27_nonNbr 25 7 (c21_g27_nonNbr 25) = false := c21_hasIndep_step_both c21_g27_nonNbr 24 6 60684158 (rfl) (c21_hasIndep_step_both c21_g27_nonNbr 23 6 60684158 (rfl) (c21_hasIndep_step_skip c21_g27_nonNbr 22 6 60684158 rfl (c21_hasIndep_step_skip c21_g27_nonNbr 21 6 60684158 rfl (c21_hasIndep_step_both c21_g27_nonNbr 20 6 60684158 (rfl) (c21_hasIndep_step_both c21_g27_nonNbr 19 6 60684158 (rfl) (c21_hasIndep_step_both c21_g27_nonNbr 18 6 60684158 (rfl) (c21_hasIndep_step_skip c21_g27_nonNbr 17 6 60684158 rfl (c21_hasIndep_step_both c21_g27_nonNbr 16 6 60684158 (rfl) (rfl)))))))))

lemma c21_toy_n23_deg6_dist3_empty (G : SimpleGraph (Fin 23))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23)
    (v : Fin 23) (N : Finset (Fin 23))
    (hN : ∀ u ∈ N, G.Adj v u) (hN6 : 6 ≤ N.card)
    (w : Fin 23) (hwN : w ∉ N) :
    ∃ u ∈ N, G.Adj u w := by
  by_contra h
  push Not at h
  have hT : c1_NoBigMaxClique G {w} := by
    apply c1_noBigMaxClique_of_isIndepSet
    intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact False.elim (hab (ha.trans hb.symm))
  have hU : c1_NoBigMaxClique G (N ∪ {w}) :=
    c21_noBigMaxClique_nhd_union_dist3 G v N {w} hN
      (fun u hu x hx => by
        rw [Finset.mem_singleton.mp hx]
        exact h u hu)
      hT
  have hcard : 7 ≤ (N ∪ {w}).card := by
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hwN]
    omega
  exact hfail (c5_target_of_complement_set_ge_H G
    ⟨N ∪ {w}, hU, le_trans c20_H_twentythree_le_seven hcard⟩)

lemma c21_allRange27_of_five (f : ℕ → Bool)
    (h0 : c20_allRangeFrom f 0 6 = true)
    (h1 : c20_allRangeFrom f 6 6 = true)
    (h2 : c20_allRangeFrom f 12 6 = true)
    (h3 : c20_allRangeFrom f 18 5 = true)
    (h4 : c20_allRangeFrom f 23 4 = true) :
    ∀ i < 27, f i = true := by
  intro i hi
  by_cases h6 : i < 6
  · exact c20_allRangeFrom_sound f 0 6 h0 i (by omega) h6
  · by_cases h12 : i < 12
    · exact c20_allRangeFrom_sound f 6 6 h1 i (by omega) h12
    · by_cases h18 : i < 18
      · exact c20_allRangeFrom_sound f 12 6 h2 i (by omega) h18
      · by_cases h23 : i < 23
        · exact c20_allRangeFrom_sound f 18 5 h3 i (by omega) h23
        · exact c20_allRangeFrom_sound f 23 4 h4 i (by omega) hi

lemma c21_g27_adj_symm_all :
    ∀ i < 27, c20_allRange (fun j => (c21_g27_adj i).testBit j == (c21_g27_adj j).testBit i) 27 = true :=
  c21_allRange27_of_five _ rfl rfl rfl rfl rfl

lemma c21_g27_adj_irrefl_all : ∀ i < 27, !(c21_g27_adj i).testBit i = true :=
  c21_allRange27_of_five _ rfl rfl rfl rfl rfl

def c21_g27 : SimpleGraph (Fin 27) where
  Adj u v := (c21_g27_adj u.1).testBit v.1 = true
  symm := ⟨fun u v h => by
    have hrow := c20_allRange_sound _ 27 (c21_g27_adj_symm_all u.1 u.2) v.1 v.2
    simp only [beq_iff_eq] at hrow
    exact hrow.symm.trans h⟩
  loopless := ⟨fun u h => by
    have hirr := c21_g27_adj_irrefl_all u.1 u.2
    simp only [Bool.not_eq_true'] at hirr
    exact Bool.false_ne_true (hirr.symm.trans h)⟩

lemma c21_g27_disj_all :
    ∀ i < 27, c20_allRange (fun j => !(c21_g27_adj i).testBit j || ((c21_g27_adj i &&& c21_g27_adj j) == 0)) 27 = true :=
  c21_allRange27_of_five _ rfl rfl rfl rfl rfl

lemma c21_g27_cliqueFree_three : c21_g27.CliqueFree 3 := by
  apply c20_cliqueFree_three_of_adj_and_zero c21_g27_adj c21_g27
  · intro u v; rfl
  · intro u v huv
    have hrow := c20_allRange_sound _ 27 (c21_g27_disj_all u.1 u.2) v.1 v.2
    simp only [huv, Bool.not_true, Bool.false_or, beq_iff_eq] at hrow
    exact hrow

lemma c21_g27_nonNbr_all :
    ∀ i < 27, c20_allRange (fun j => (c21_g27_adj i).testBit j || (c21_g27_nonNbr i).testBit j) 27 = true :=
  c21_allRange27_of_five _ rfl rfl rfl rfl rfl

lemma c21_g27_nonNbr_mask (u v : Fin 27) (h : ¬ c21_g27.Adj u v) :
    (c21_g27_nonNbr u.1).testBit v.1 = true := by
  have hrow := c20_allRange_sound _ 27 (c21_g27_nonNbr_all u.1 u.2) v.1 v.2
  have hf : (c21_g27_adj u.1).testBit v.1 = false := Bool.eq_false_iff.mpr h
  simp only [hf, Bool.false_or] at hrow
  exact hrow

lemma c21_g27_chunk_26 : c19_hasIndep c21_g27_nonNbr 26 7 (c21_g27_nonNbr 26) = false :=
  c19_hasIndep_step_false c21_g27_nonNbr 25 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 24 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 23 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 22 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 21 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 20 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 19 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 18 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 17 6 _ rfl (
  c19_hasIndep_step_false c21_g27_nonNbr 16 6 _ rfl rfl)))))))))

lemma c21_g27_indep_le_seven (S : Finset (Fin 27))
    (hInd : c21_g27.IsIndepSet (S : Set (Fin 27))) : S.card ≤ 7 := by
  refine c19_no_indep_of_chunks c21_g27 c21_g27_nonNbr c21_g27_nonNbr_mask 7 ?_ S hInd
  rintro ⟨u, hu⟩ hge
  dsimp only at hge ⊢
  interval_cases u
  · exact c21_g27_chunk_7
  · exact c21_g27_chunk_8
  · exact c21_g27_chunk_9
  · exact c21_g27_chunk_10
  · exact c21_g27_chunk_11
  · exact c21_g27_chunk_12
  · exact c21_g27_chunk_13
  · exact c21_g27_chunk_14
  · exact c21_g27_chunk_15
  · exact c21_g27_chunk_16
  · exact c21_g27_chunk_17
  · exact c21_g27_chunk_18
  · exact c21_g27_chunk_19
  · exact c21_g27_chunk_20
  · exact c21_g27_chunk_21
  · exact c21_g27_chunk_22
  · exact c21_g27_chunk_23
  · exact c21_g27_chunk_24
  · exact c21_g27_chunk_25
  · exact c21_g27_chunk_26

lemma c21_H_twentyseven_le_seven : Erdos151.H 27 ≤ 7 :=
  c19_H_le_of_triFree_witness c21_g27 c21_g27_cliqueFree_three c21_g27_indep_le_seven

lemma c21_H_twentyeight_le_eight : Erdos151.H 28 ≤ 8 := by
  have h1 : Erdos151.H 28 ≤ Erdos151.H 27 + Erdos151.H 1 := c8_H_add_le 27 1
  have h2 := c21_H_twentyseven_le_seven
  have h3 := c20_H_one_le_one
  omega

lemma c21_target_of_n_26_27 (n : ℕ) (hn : n = 26 ∨ n = 27) (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  classical
  have hH : Erdos151.H n ≤ 7 :=
    le_trans (c4_H_mono (by omega : n ≤ 27)) c21_H_twentyseven_le_seven
  have hIR : c2_IndepRest G ∅ Finset.univ := by
    rw [c4_probe_2]
    refine ⟨?_, Finset.disjoint_empty_left _, fun u hu => False.elim (Finset.notMem_empty u hu)⟩
    intro a ha
    exact False.elim (Finset.notMem_empty a ha)
  have hcard : (5 + 2) * (5 + 2) / 2 + 1 + (5 + 2) % 2 ≤ (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hS, hScard⟩ := c2_exists_noBigMaxClique_parity G 5 ∅ Finset.univ hIR hcard
  simp only [Finset.card_empty, zero_add] at hScard
  exact c5_target_of_complement_set_ge_H G ⟨S, hS, le_trans hH hScard⟩

lemma c21_target_of_open_gap_ge23_ne26_27
    (h_gap : ∀ {n : ℕ}, 23 ≤ n → n ≠ 26 → n ≠ 27 →
      ∀ (G : SimpleGraph (Fin n)), Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  intro n G
  by_cases h22 : n ≤ 22
  · exact c20_target_of_n_le_twentytwo h22 G
  · by_cases h26 : n = 26
    · exact c21_target_of_n_26_27 n (Or.inl h26) G
    · by_cases h27 : n = 27
      · exact c21_target_of_n_26_27 n (Or.inr h27) G
      · exact h_gap (by omega) h26 h27 G

lemma c21_H_le_seven_of_le_27 {n : ℕ} (hn : n ≤ 27) : Erdos151.H n ≤ 7 :=
  le_trans (c4_H_mono hn) c21_H_twentyseven_le_seven

lemma c21_open_le27_nhd_indep_card_le_six {n : ℕ} (hn : n ≤ 27) (G : SimpleGraph (Fin n))
    (hfail : ¬ Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n)
    (v : Fin n) (N I : Finset (Fin n))
    (hN : ∀ u ∈ N, G.Adj v u)
    (hNI : ∀ u ∈ N, ∀ w ∈ I, ¬ G.Adj u w)
    (hdisj : Disjoint N I)
    (hI : G.IsIndepSet (I : Set (Fin n))) :
    N.card + I.card ≤ 6 := by
  by_contra hlt
  have hU : c1_NoBigMaxClique G (N ∪ I) :=
    c21_noBigMaxClique_nhd_union_indep G v N I hN hNI hI
  have hcard : 7 ≤ (N ∪ I).card := by
    rw [Finset.card_union_of_disjoint hdisj]
    omega
  exact hfail (c5_target_of_complement_set_ge_H G
    ⟨N ∪ I, hU, le_trans (c21_H_le_seven_of_le_27 hn) hcard⟩)

lemma c21_target_of_n_le_27
    (h23 : ∀ (G : SimpleGraph (Fin 23)), Erdos151.cliqueTransversalNumber G ≤ 23 - Erdos151.H 23)
    (h24 : ∀ (G : SimpleGraph (Fin 24)), Erdos151.cliqueTransversalNumber G ≤ 24 - Erdos151.H 24)
    (h25 : ∀ (G : SimpleGraph (Fin 25)), Erdos151.cliqueTransversalNumber G ≤ 25 - Erdos151.H 25)
    {n : ℕ} (hn : n ≤ 27) (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  by_cases h22 : n ≤ 22
  · exact c20_target_of_n_le_twentytwo h22 G
  · by_cases h26 : n = 26
    · exact c21_target_of_n_26_27 n (Or.inl h26) G
    · by_cases h27 : n = 27
      · exact c21_target_of_n_26_27 n (Or.inr h27) G
      · have hcase : n = 23 ∨ n = 24 ∨ n = 25 := by omega
        rcases hcase with rfl | rfl | rfl
        · exact h23 G
        · exact h24 G
        · exact h25 G

lemma c23_sqrt_two_le : Real.sqrt 2 ≤ (1414214 : ℝ) / 1000000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

lemma c23_complement_set_beats_sqrt_of_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (eps c : ℝ) (heps : 0 ≤ eps) (hc : Real.sqrt 2 + eps ≤ c)
    (hquad : 399 * (c * Real.sqrt (n : ℝ) + 1) ^ 2 + 161600 ≤ 800 * (n : ℝ)) :
    (Erdos151.cliqueTransversalNumber G : ℝ) ≤
      (n : ℝ) - (Real.sqrt 2 + eps) * Real.sqrt (n : ℝ) := by
  set x : ℝ := (Real.sqrt 2 + eps) * Real.sqrt (n : ℝ)
  set k : ℕ := Nat.ceil x
  have hsn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hx0 : 0 ≤ x := mul_nonneg (add_nonneg hs2 heps) hsn
  have hxk : x ≤ (k : ℝ) := Nat.le_ceil x
  have hk_lt : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hx_le : x ≤ c * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hc hsn
  have hk_le : (k : ℝ) ≤ c * Real.sqrt (n : ℝ) + 1 := by linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_sq : (k : ℝ) ^ 2 ≤ (c * Real.sqrt (n : ℝ) + 1) ^ 2 := by nlinarith
  have hreal : ((399 * k ^ 2 + 161600 : ℕ) : ℝ) ≤ ((800 * n : ℕ) : ℝ) := by
    push_cast
    linarith
  have hnat : 399 * k ^ 2 + 161600 ≤ 800 * n := Nat.cast_le.mp hreal
  have hkn : k ≤ n := by nlinarith
  have htau : Erdos151.cliqueTransversalNumber G ≤ n - k :=
    c9_complement_set_beats_sqrt G k hnat
  have htau_r : (Erdos151.cliqueTransversalNumber G : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    exact_mod_cast htau
  rw [Nat.cast_sub hkn] at htau_r
  linarith

lemma c23_complement_set_beats_sqrt_1000 {n : ℕ} (hn : 2500000 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (Erdos151.cliqueTransversalNumber G : ℝ) ≤
      (n : ℝ) - (Real.sqrt 2 + 1 / 1000) * Real.sqrt (n : ℝ) := by
  have hc : Real.sqrt 2 + 1 / 1000 ≤ (1414214 : ℝ) / 1000000 + 1 / 1000 := by
    linarith [c23_sqrt_two_le]
  have hnr : (2500000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : (1581 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  apply c23_complement_set_beats_sqrt_of_bound G (1 / 1000)
    ((1414214 : ℝ) / 1000000 + 1 / 1000) (by norm_num) hc
  nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 1581)]

lemma c23_complement_set_beats_sqrt_700 {n : ℕ} (hn : 12000000 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (Erdos151.cliqueTransversalNumber G : ℝ) ≤
      (n : ℝ) - (Real.sqrt 2 + 1 / 700) * Real.sqrt (n : ℝ) := by
  have hc : Real.sqrt 2 + 1 / 700 ≤ (1414214 : ℝ) / 1000000 + 1 / 700 := by
    linarith [c23_sqrt_two_le]
  have hnr : (12000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : (3464 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  apply c23_complement_set_beats_sqrt_of_bound G (1 / 700)
    ((1414214 : ℝ) / 1000000 + 1 / 700) (by norm_num) hc
  nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 3464)]

lemma c23_complement_set_beats_sqrt_600 {n : ℕ} (hn : 100000000 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (Erdos151.cliqueTransversalNumber G : ℝ) ≤
      (n : ℝ) - (Real.sqrt 2 + 1 / 600) * Real.sqrt (n : ℝ) := by
  have hc : Real.sqrt 2 + 1 / 600 ≤ (1414214 : ℝ) / 1000000 + 1 / 600 := by
    linarith [c23_sqrt_two_le]
  have hnr : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : (10000 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  apply c23_complement_set_beats_sqrt_of_bound G (1 / 600)
    ((1414214 : ℝ) / 1000000 + 1 / 600) (by norm_num) hc
  nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 10000)]

lemma c23_complement_set_beats_sqrt_570 {n : ℕ} (hn : 5000000000 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (Erdos151.cliqueTransversalNumber G : ℝ) ≤
      (n : ℝ) - (Real.sqrt 2 + 1 / 570) * Real.sqrt (n : ℝ) := by
  have hc : Real.sqrt 2 + 1 / 570 ≤ (1414214 : ℝ) / 1000000 + 1 / 570 := by
    linarith [c23_sqrt_two_le]
  have hnr : (5000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : (70710 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  apply c23_complement_set_beats_sqrt_of_bound G (1 / 570)
    ((1414214 : ℝ) / 1000000 + 1 / 570) (by norm_num) hc
  nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 70710)]

lemma c23_complement_set_beats_sqrt_eventually (eps : ℝ) (heps : 0 ≤ eps)
    (hlt : 399 * (Real.sqrt 2 + eps) ^ 2 < 800) :
    ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n → ∀ (G : SimpleGraph (Fin n)),
      (Erdos151.cliqueTransversalNumber G : ℝ) ≤
        (n : ℝ) - (Real.sqrt 2 + eps) * Real.sqrt (n : ℝ) := by
  set c : ℝ := Real.sqrt 2 + eps
  set δ : ℝ := 800 - 399 * c ^ 2
  have hδ : 0 < δ := by
    dsimp only [δ, c]
    linarith
  set M : ℝ := max 1 ((798 * c + 161999) / δ)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : (798 * c + 161999) / δ ≤ M := le_max_right _ _
  refine ⟨Nat.ceil (M ^ 2), fun {n} hn G => ?_⟩
  apply c23_complement_set_beats_sqrt_of_bound G eps c heps le_rfl
  have hnM : M ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil (M ^ 2)) (by exact_mod_cast hn)
  have hsM : M ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le hnM
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := le_trans hM1 hsM
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hδM : 798 * c + 161999 ≤ M * δ := (div_le_iff₀ hδ).mp hM2
  have hδs : 798 * c + 161999 ≤ Real.sqrt (n : ℝ) * δ := by nlinarith
  have h1 : (798 * c + 161999) * Real.sqrt (n : ℝ) ≤ (n : ℝ) * δ := by
    have hmul := mul_le_mul_of_nonneg_right hδs (Real.sqrt_nonneg (n : ℝ))
    have hrhs : Real.sqrt (n : ℝ) * δ * Real.sqrt (n : ℝ) = (n : ℝ) * δ := by
      calc Real.sqrt (n : ℝ) * δ * Real.sqrt (n : ℝ)
          = Real.sqrt (n : ℝ) ^ 2 * δ := by ring
        _ = (n : ℝ) * δ := by rw [hsq]
    linarith
  rw [add_mul] at h1
  have h2 : (n : ℝ) * δ = 800 * (n : ℝ) - 399 * c ^ 2 * (n : ℝ) := by
    dsimp only [δ]
    ring
  have h3 : 161999 ≤ 161999 * Real.sqrt (n : ℝ) := by linarith
  have hexp : 399 * (c * Real.sqrt (n : ℝ) + 1) ^ 2 + 161600 =
      399 * c ^ 2 * (Real.sqrt (n : ℝ) ^ 2) + 798 * c * Real.sqrt (n : ℝ) + 161999 := by
    ring
  rw [hexp, hsq]
  linarith

lemma c23_hasIndep_sound {n : ℕ} (G : SimpleGraph (Fin n)) (nonNbr : ℕ → ℕ)
       (hmask : ∀ u v : Fin n, v.1 < u.1 → ¬ G.Adj u v → (nonNbr u.1).testBit v.1 = true)
       (m : ℕ) : ∀ (k avail : ℕ) (S : Finset (Fin n)),
       S.card = k → G.IsIndepSet (S : Set (Fin n)) →
       (∀ x ∈ S, x.1 < m ∧ avail.testBit x.1 = true) →
       c19_hasIndep nonNbr m k avail = true := by
     induction m with
     | zero =>
       intro k avail S hcard _ hS
       cases k with
       | zero => rfl
       | succ k' =>
         have hne : S.Nonempty := Finset.card_pos.mp (by omega)
         rcases hne with ⟨x, hx⟩
         have := (hS x hx).1
         omega
     | succ m ih =>
       intro k avail S hcard hInd hS
       cases k with
       | zero => rfl
       | succ k' =>
         have hne : S.Nonempty := Finset.card_pos.mp (by omega)
         have havail0 : avail ≠ 0 := by
           rcases hne with ⟨x, hx⟩
           intro h0
           have htb := (hS x hx).2
           rw [h0] at htb
           simp at htb
         have hmk : ¬ m < k' := by
           have hsub : S.image Fin.val ⊆ Finset.range (m + 1) := by
             intro a ha
             rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
             exact Finset.mem_range.mpr (hS x hx).1
           have hle := Finset.card_le_card hsub
           rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range, hcard] at hle
           omega
         have hcond : (avail == 0 || m < k') = false := by
           simp [havail0, hmk]
         change (if avail == 0 || m < k' then false else
           (avail.testBit m && c19_hasIndep nonNbr m k' (avail &&& nonNbr m)) ||
           c19_hasIndep nonNbr m (k' + 1) avail) = true
         rw [hcond]
         simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
         by_cases hm : ∃ u ∈ S, u.1 = m
         · left
           rcases hm with ⟨u, huS, hum⟩
           refine ⟨?_, ?_⟩
           · rw [← hum]; exact (hS u huS).2
           · apply ih k' (avail &&& nonNbr m) (S.erase u)
             · rw [Finset.card_erase_of_mem huS, hcard]; omega
             · intro x hx y hy hxy
               exact hInd (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
             · intro x hx
               have hxS := Finset.mem_of_mem_erase hx
               have hxu : x ≠ u := Finset.ne_of_mem_erase hx
               have hxm : x.1 < m := by
                 have h1 := (hS x hxS).1
                 have h2 : x.1 ≠ u.1 := fun h => hxu (Fin.ext h)
                 omega
               refine ⟨hxm, ?_⟩
               rw [Nat.testBit_and, (hS x hxS).2, Bool.true_and, ← hum]
               exact hmask u x (by omega) (hInd huS hxS hxu.symm)
         · right
           apply ih (k' + 1) avail S hcard hInd
           intro x hx
           have hxm : x.1 ≠ m := fun h => hm ⟨x, hx, h⟩
           have h1 := (hS x hx).1
           exact ⟨by omega, (hS x hx).2⟩

def c23_g35_isStep (d : ℕ) : Bool :=
  d == 1 || d == 7 || d == 11 || d == 16 || d == 19 || d == 24 || d == 28 || d == 34

lemma c23_g35_isStep_symm (d : ℕ) (h : c23_g35_isStep d = true) :
       c23_g35_isStep (35 - d) = true := by
     unfold c23_g35_isStep at h ⊢
     simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
     omega

lemma c23_g35_isStep_triFree (d1 d2 : ℕ)
       (h1 : c23_g35_isStep d1 = true) (h2 : c23_g35_isStep d2 = true) :
       c23_g35_isStep ((d1 + d2) % 35) = false := by
     unfold c23_g35_isStep at h1 h2 ⊢
     simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2
     rcases h1 with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
     rcases h2 with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
     rfl

def c23_g35 : SimpleGraph (Fin 35) where
  Adj u v := c23_g35_isStep ((v.1 + 35 - u.1) % 35) = true
  symm := ⟨fun u v h => by
    have hu := u.2; have hv := v.2
    have hsum : (u.1 + 35 - v.1) % 35 = 35 - (v.1 + 35 - u.1) % 35 := by
      have hne : u.1 ≠ v.1 := by
        intro heq
        rw [heq] at h
        have h0 : (v.1 + 35 - v.1) % 35 = 0 := by omega
        rw [h0] at h
        exact Bool.false_ne_true h
      omega
    rw [hsum]
    exact c23_g35_isStep_symm _ h⟩
  loopless := ⟨fun u h => by
    have h0 : (u.1 + 35 - u.1) % 35 = 0 := by omega
    rw [h0] at h
    exact Bool.false_ne_true h⟩

lemma c23_g35_cliqueFree_three : c23_g35.CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff] at hs
  rcases Finset.card_eq_three.mp hs.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have ha_mem : a ∈ (({a, b, c} : Finset (Fin 35)) : Set (Fin 35)) := by simp
  have hb_mem : b ∈ (({a, b, c} : Finset (Fin 35)) : Set (Fin 35)) := by simp
  have hc_mem : c ∈ (({a, b, c} : Finset (Fin 35)) : Set (Fin 35)) := by simp
  have h1 : c23_g35.Adj a b := hs.1 ha_mem hb_mem hab
  have h2 : c23_g35.Adj b c := hs.1 hb_mem hc_mem hbc
  have h3 : c23_g35.Adj a c := hs.1 ha_mem hc_mem hac
  have hmod : (((b.1 + 35 - a.1) % 35) + ((c.1 + 35 - b.1) % 35)) % 35 =
      (c.1 + 35 - a.1) % 35 := by
    have ha := a.2; have hb := b.2; have hc := c.2
    omega
  have hfalse := c23_g35_isStep_triFree ((b.1 + 35 - a.1) % 35) ((c.1 + 35 - b.1) % 35) h1 h2
  rw [hmod] at hfalse
  exact Bool.false_ne_true (hfalse.symm.trans h3)

lemma c24_fin35_exists_small_gap {S : Finset (Fin 35)} (hS : S.card = 9) :
    ∃ x ∈ S, ∃ y ∈ S, 1 ≤ (y.1 + 35 - x.1) % 35 ∧ (y.1 + 35 - x.1) % 35 ≤ 3 := by
  by_contra hno
  push Not at hno
  let B : Fin 35 → Finset (Fin 35) := fun x =>
    ({0, 1, 2, 3} : Finset ℕ).image (fun d => ⟨(x.1 + d) % 35, Nat.mod_lt _ (by omega)⟩)
  have hB_card : ∀ x : Fin 35, (B x).card = 4 := by
    intro x
    rw [Finset.card_image_of_injOn]
    · decide
    · intro d1 hd1 d2 hd2 heq
      have hval : (x.1 + d1) % 35 = (x.1 + d2) % 35 := congrArg Fin.val heq
      have hxlt := x.2
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
      omega
  have hB_disj : Set.PairwiseDisjoint (S : Set (Fin 35)) B := by
    intro x hx y hy hxy
    change Disjoint (B x) (B y)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    simp only [B, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hzx hzy
    rcases hzx with ⟨d1, hd1, hz1⟩
    rcases hzy with ⟨d2, hd2, hz2⟩
    have hval : (x.1 + d1) % 35 = (y.1 + d2) % 35 := by
      have h1 : (x.1 + d1) % 35 = z.1 := congrArg Fin.val hz1
      have h2 : (y.1 + d2) % 35 = z.1 := congrArg Fin.val hz2
      omega
    have hxy_val : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
    have hxlt := x.2
    have hylt := y.2
    have h1 := hno x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
    have h2 := hno y (Finset.mem_coe.mp hy) x (Finset.mem_coe.mp hx)
    omega
  have hcard : (S.biUnion B).card = 36 := by
    rw [Finset.card_biUnion hB_disj]
    have hsum : ∑ x ∈ S, (B x).card = ∑ _x ∈ S, 4 := Finset.sum_congr rfl (fun x _ => hB_card x)
    rw [hsum, Finset.sum_const, smul_eq_mul, hS]
  have hle : (S.biUnion B).card ≤ 35 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (S.biUnion B)
  omega

lemma c24_g35_indep_shift_gap {S : Finset (Fin 35)} (hS : S.card = 9)
    (hind : c23_g35.IsIndepSet (S : Set (Fin 35))) :
    ∃ a : Fin 35, (a = (2 : Fin 35) ∨ a = (3 : Fin 35)) ∧
      ∃ S' : Finset (Fin 35), S'.card = 9 ∧
        (0 : Fin 35) ∈ S' ∧ a ∈ S' ∧
        c23_g35.IsIndepSet (S' : Set (Fin 35)) := by
  rcases c24_fin35_exists_small_gap hS with ⟨x, hx, y, hy, ha1, ha3⟩
  let shift : Fin 35 → Fin 35 := fun v => ⟨(v.1 + 35 - x.1) % 35, Nat.mod_lt _ (by omega)⟩
  let a : Fin 35 := shift y
  let S' : Finset (Fin 35) := S.image shift
  have hshift_inj : Function.Injective shift := by
    intro u v huv
    have hval : (u.1 + 35 - x.1) % 35 = (v.1 + 35 - x.1) % 35 := congrArg Fin.val huv
    have hu := u.2; have hv := v.2; have hxlt := x.2
    exact Fin.ext (by omega)
  have hcard : S'.card = 9 := by
    rw [Finset.card_image_of_injective S hshift_inj, hS]
  have h0 : (0 : Fin 35) ∈ S' := by
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    apply Fin.ext
    have hxlt := x.2
    change (x.1 + 35 - x.1) % 35 = 0
    omega
  have ha_mem : a ∈ S' := Finset.mem_image.mpr ⟨y, hy, rfl⟩
  have hind' : c23_g35.IsIndepSet (S' : Set (Fin 35)) := by
    intro u hu v hv huv hadj
    rw [Finset.mem_coe, Finset.mem_image] at hu hv
    rcases hu with ⟨u0, hu0, rfl⟩
    rcases hv with ⟨v0, hv0, rfl⟩
    have huv0 : u0 ≠ v0 := fun h => huv (congrArg shift h)
    have hdiff : ((shift v0).1 + 35 - (shift u0).1) % 35 = (v0.1 + 35 - u0.1) % 35 := by
      have hu0lt := u0.2; have hv0lt := v0.2; have hxlt := x.2
      change ((v0.1 + 35 - x.1) % 35 + 35 - (u0.1 + 35 - x.1) % 35) % 35 = (v0.1 + 35 - u0.1) % 35
      omega
    have hadj0 : c23_g35.Adj u0 v0 := by
      change c23_g35_isStep ((v0.1 + 35 - u0.1) % 35) = true
      rw [← hdiff]
      exact hadj
    exact hind (Finset.mem_coe.mpr hu0) (Finset.mem_coe.mpr hv0) huv0 hadj0
  have ha_ne1 : a.1 ≠ 1 := by
    intro h1
    have hne : (0 : Fin 35) ≠ a := by
      intro h
      have hv : (0 : Fin 35).1 = a.1 := congrArg Fin.val h
      omega
    have hadj : c23_g35.Adj (0 : Fin 35) a := by
      change c23_g35_isStep ((a.1 + 35 - 0) % 35) = true
      rw [h1]
      rfl
    exact hind' (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr ha_mem) hne hadj
  have ha_cases : a = (2 : Fin 35) ∨ a = (3 : Fin 35) := by
    have hlo : 1 ≤ a.1 := ha1
    have hhi : a.1 ≤ 3 := ha3
    rcases (by omega : a.1 = 2 ∨ a.1 = 3) with h2 | h3
    · left; exact Fin.ext h2
    · right; exact Fin.ext h3
  exact ⟨a, ha_cases, S', hcard, h0, ha_mem, hind'⟩

lemma c25_probe_adj (u v : Fin 35) :
    c23_g35.Adj u v ↔ c23_g35_isStep ((v.1 + 35 - u.1) % 35) = true := by
  rfl

def c25_g35_nonNbr : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 7
  | 5 => 15
  | 6 => 31
  | 7 => 62
  | 8 => 125
  | 9 => 251
  | 10 => 503
  | 11 => 1006
  | 12 => 2013
  | 13 => 4027
  | 14 => 8055
  | 15 => 16111
  | 16 => 32222
  | 17 => 64445
  | 18 => 128891
  | 19 => 257782
  | 20 => 515565
  | 21 => 1031131
  | 22 => 2062263
  | 23 => 4124527
  | 24 => 8249054
  | 25 => 16498109
  | 26 => 32996219
  | 27 => 65992439
  | 28 => 131984878
  | 29 => 263969757
  | 30 => 527939515
  | 31 => 1055879031
  | 32 => 2111758063
  | 33 => 4223516127
  | 34 => 8447032254
  | _ => 0

def c25_avail2 : ℕ := 15750845808

def c25_avail3 : ℕ := 14608151392

def c25_g35_nonNbr_check (u : ℕ) : Bool :=
  c20_allRange (fun v =>
    c23_g35_isStep ((v + 35 - u) % 35) || Nat.testBit (c25_g35_nonNbr u) v) u

lemma c25_g35_nonNbr_check_0 : c20_allRangeFrom c25_g35_nonNbr_check 0 18 = true := rfl

lemma c25_g35_nonNbr_check_1 : c20_allRangeFrom c25_g35_nonNbr_check 18 17 = true := rfl

lemma c25_g35_nonNbr_sound (u v : Fin 35) (hvu : v.1 < u.1)
    (h : ¬ c23_g35.Adj u v) : (c25_g35_nonNbr u.1).testBit v.1 = true := by
  have hchk : c25_g35_nonNbr_check u.1 = true := by
    by_cases hlt : u.1 < 18
    · exact c20_allRangeFrom_sound c25_g35_nonNbr_check 0 18 c25_g35_nonNbr_check_0 u.1 (by omega) (by omega)
    · exact c20_allRangeFrom_sound c25_g35_nonNbr_check 18 17 c25_g35_nonNbr_check_1 u.1 (by omega) (by omega)
  have hv := c20_allRange_sound
    (fun w => c23_g35_isStep ((w + 35 - u.1) % 35) || Nat.testBit (c25_g35_nonNbr u.1) w)
    u.1 hchk v.1 hvu
  rw [Bool.or_eq_true] at hv
  rcases hv with hstep | hbit
  · exact absurd hstep h
  · exact hbit

def c25_avail2_check (x : ℕ) : Bool :=
  (x == 0) || (x == 2) || c23_g35_isStep x || c23_g35_isStep ((x + 33) % 35) || Nat.testBit c25_avail2 x

def c25_avail3_check (x : ℕ) : Bool :=
  (x == 0) || (x == 3) || c23_g35_isStep x || c23_g35_isStep ((x + 32) % 35) || Nat.testBit c25_avail3 x

lemma c25_avail2_check_all : c20_allRange c25_avail2_check 35 = true := rfl

lemma c25_avail3_check_all : c20_allRange c25_avail3_check 35 = true := rfl

lemma c25_avail2_sound (x : Fin 35) (h0 : x ≠ (0 : Fin 35)) (h2 : x ≠ (2 : Fin 35))
    (hn0 : ¬ c23_g35.Adj (0 : Fin 35) x) (hn2 : ¬ c23_g35.Adj (2 : Fin 35) x) :
    c25_avail2.testBit x.1 = true := by
  have hx := c20_allRange_sound c25_avail2_check 35 c25_avail2_check_all x.1 x.2
  simp only [c25_avail2_check, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with (((hx0 | hx2) | hs0) | hs2) | hbit
  · exact absurd (Fin.ext hx0) h0
  · exact absurd (Fin.ext hx2) h2
  · have hmod : (x.1 + 35 - (0 : Fin 35).1) % 35 = x.1 := by
      have : x.1 < 35 := x.2
      omega
    exact absurd (by show c23_g35_isStep ((x.1 + 35 - (0 : Fin 35).1) % 35) = true; rw [hmod]; exact hs0) hn0
  · have hmod : (x.1 + 35 - (2 : Fin 35).1) % 35 = (x.1 + 33) % 35 := by
      have : (2 : Fin 35).1 = 2 := rfl
      omega
    exact absurd (by show c23_g35_isStep ((x.1 + 35 - (2 : Fin 35).1) % 35) = true; rw [hmod]; exact hs2) hn2
  · exact hbit

lemma c25_avail3_sound (x : Fin 35) (h0 : x ≠ (0 : Fin 35)) (h3 : x ≠ (3 : Fin 35))
    (hn0 : ¬ c23_g35.Adj (0 : Fin 35) x) (hn3 : ¬ c23_g35.Adj (3 : Fin 35) x) :
    c25_avail3.testBit x.1 = true := by
  have hx := c20_allRange_sound c25_avail3_check 35 c25_avail3_check_all x.1 x.2
  simp only [c25_avail3_check, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with (((hx0 | hx3) | hs0) | hs3) | hbit
  · exact absurd (Fin.ext hx0) h0
  · exact absurd (Fin.ext hx3) h3
  · have hmod : (x.1 + 35 - (0 : Fin 35).1) % 35 = x.1 := by
      have : x.1 < 35 := x.2
      omega
    exact absurd (by show c23_g35_isStep ((x.1 + 35 - (0 : Fin 35).1) % 35) = true; rw [hmod]; exact hs0) hn0
  · have hmod : (x.1 + 35 - (3 : Fin 35).1) % 35 = (x.1 + 32) % 35 := by
      have : (3 : Fin 35).1 = 3 := rfl
      omega
    exact absurd (by show c23_g35_isStep ((x.1 + 35 - (3 : Fin 35).1) % 35) = true; rw [hmod]; exact hs3) hn3
  · exact hbit

lemma c25_hasIndep_skip (nonNbr : ℕ → ℕ) (m k avail : ℕ)
    (hbit : Nat.testBit avail m = false)
    (h2 : c19_hasIndep nonNbr m (k + 1) avail = false) :
    c19_hasIndep nonNbr (m + 1) (k + 1) avail = false :=
  c19_hasIndep_step_false nonNbr m k avail (by simp only [hbit, Bool.false_and]) h2

lemma c25_hasIndep_take (nonNbr : ℕ → ℕ) (m k avail : ℕ)
    (h1 : c19_hasIndep nonNbr m k (avail &&& nonNbr m) = false)
    (h2 : c19_hasIndep nonNbr m (k + 1) avail = false) :
    c19_hasIndep nonNbr (m + 1) (k + 1) avail = false :=
  c19_hasIndep_step_false nonNbr m k avail (by simp only [h1, Bool.and_false]) h2

lemma c25_chk_a2_0 : c19_hasIndep c25_g35_nonNbr 31 5 713033040 = false := rfl

lemma c25_chk_a2_1 : c19_hasIndep c25_g35_nonNbr 29 5 177246544 = false := rfl

lemma c25_chk_a2_2 : c19_hasIndep c25_g35_nonNbr 27 5 41981008 = false := rfl

lemma c25_chk_a2_3 : c19_hasIndep c25_g35_nonNbr 27 6 2861602128 = false := rfl

lemma c25_chk_a2_4 : c19_hasIndep c25_g35_nonNbr 29 5 143839296 = false := rfl

lemma c25_chk_a2_5 : c19_hasIndep c25_g35_nonNbr 27 5 12768352 = false := rfl

lemma c25_chk_a2_6 : c19_hasIndep c25_g35_nonNbr 23 5 1229920 = false := rfl

lemma c25_chk_a2_7 : c19_hasIndep c25_g35_nonNbr 23 6 684905568 = false := rfl

lemma c25_chk_a2_8 : c19_hasIndep c25_g35_nonNbr 29 5 176308560 = false := rfl

lemma c25_chk_a2_9 : c19_hasIndep c25_g35_nonNbr 27 5 46285936 = false := rfl

lemma c25_chk_a2_10 : c19_hasIndep c25_g35_nonNbr 27 6 717374832 = false := rfl

lemma c25_chk_a2_11 : c19_hasIndep c25_g35_nonNbr 27 5 42127440 = false := rfl

lemma c25_chk_a2_12 : c19_hasIndep c25_g35_nonNbr 25 5 9605392 = false := rfl

lemma c25_chk_a2_13 : c19_hasIndep c25_g35_nonNbr 25 6 177394000 = false := rfl

lemma c25_chk_a2_14 : c19_hasIndep c25_g35_nonNbr 25 5 12751920 = false := rfl

lemma c25_chk_a2_15 : c19_hasIndep c25_g35_nonNbr 25 6 46322800 = false := rfl

lemma c25_chk_a2_16 : c19_hasIndep c25_g35_nonNbr 23 5 1213728 = false := rfl

lemma c25_chk_a2_17 : c19_hasIndep c25_g35_nonNbr 23 6 13800752 = false := rfl

lemma c25_chk_a2_18 : c19_hasIndep c25_g35_nonNbr 23 6 1230176 = false := rfl

lemma c25_chk_a2_19 : c19_hasIndep c25_g35_nonNbr 22 6 1201456 = false := rfl

lemma c25_chk_a2_20 : c19_hasIndep c25_g35_nonNbr 22 7 15750845808 = false := rfl

lemma c25_chk_a3_21 : c19_hasIndep c25_g35_nonNbr 30 5 37007616 = false := rfl

lemma c25_chk_a3_22 : c19_hasIndep c25_g35_nonNbr 29 5 45125952 = false := rfl

lemma c25_chk_a3_23 : c19_hasIndep c25_g35_nonNbr 25 5 11579648 = false := rfl

lemma c25_chk_a3_24 : c19_hasIndep c25_g35_nonNbr 23 5 3449152 = false := rfl

lemma c25_chk_a3_25 : c19_hasIndep c25_g35_nonNbr 23 6 1656009024 = false := rfl

lemma c25_chk_a3_26 : c19_hasIndep c25_g35_nonNbr 30 5 68588064 = false := rfl

lemma c25_chk_a3_27 : c19_hasIndep c25_g35_nonNbr 29 5 76714560 = false := rfl

lemma c25_chk_a3_28 : c19_hasIndep c25_g35_nonNbr 26 5 9835104 = false := rfl

lemma c25_chk_a3_29 : c19_hasIndep c25_g35_nonNbr 26 6 1687589472 = false := rfl

lemma c25_chk_a3_30 : c19_hasIndep c25_g35_nonNbr 26 5 3552032 = false := rfl

lemma c25_chk_a3_31 : c19_hasIndep c25_g35_nonNbr 25 5 3322144 = false := rfl

lemma c25_chk_a3_32 : c19_hasIndep c25_g35_nonNbr 21 5 439040 = false := rfl

lemma c25_chk_a3_33 : c19_hasIndep c25_g35_nonNbr 21 6 104248096 = false := rfl

lemma c25_chk_a3_34 : c19_hasIndep c25_g35_nonNbr 26 5 11670336 = false := rfl

lemma c25_chk_a3_35 : c19_hasIndep c25_g35_nonNbr 25 5 11702528 = false := rfl

lemma c25_chk_a3_36 : c19_hasIndep c25_g35_nonNbr 25 6 112366400 = false := rfl

lemma c25_chk_a3_37 : c19_hasIndep c25_g35_nonNbr 23 5 3548000 = false := rfl

lemma c25_chk_a3_38 : c19_hasIndep c25_g35_nonNbr 23 6 11940704 = false := rfl

lemma c25_chk_a3_39 : c19_hasIndep c25_g35_nonNbr 25 6 11710752 = false := rfl

lemma c25_chk_a3_40 : c19_hasIndep c25_g35_nonNbr 23 6 3580768 = false := rfl

lemma c25_chk_a3_41 : c19_hasIndep c25_g35_nonNbr 21 6 439104 = false := rfl

lemma c25_chk_a3_42 : c19_hasIndep c25_g35_nonNbr 21 7 14608151392 = false := rfl

lemma c25_g35_a2_false : c19_hasIndep c25_g35_nonNbr 35 7 c25_avail2 = false :=
  (c25_hasIndep_skip c25_g35_nonNbr 34 6 15750845808 rfl (c25_hasIndep_take c25_g35_nonNbr 33 6 15750845808 (c25_hasIndep_skip c25_g35_nonNbr 32 5 2861602128 rfl (c25_hasIndep_take c25_g35_nonNbr 31 5 2861602128 c25_chk_a2_0 (c25_hasIndep_skip c25_g35_nonNbr 30 5 2861602128 rfl (c25_hasIndep_take c25_g35_nonNbr 29 5 2861602128 c25_chk_a2_1 (c25_hasIndep_skip c25_g35_nonNbr 28 5 2861602128 rfl (c25_hasIndep_take c25_g35_nonNbr 27 5 2861602128 c25_chk_a2_2 c25_chk_a2_3)))))) (c25_hasIndep_take c25_g35_nonNbr 32 6 15750845808 (c25_hasIndep_skip c25_g35_nonNbr 31 5 684905568 rfl (c25_hasIndep_skip c25_g35_nonNbr 30 5 684905568 rfl (c25_hasIndep_take c25_g35_nonNbr 29 5 684905568 c25_chk_a2_4 (c25_hasIndep_skip c25_g35_nonNbr 28 5 684905568 rfl (c25_hasIndep_take c25_g35_nonNbr 27 5 684905568 c25_chk_a2_5 (c25_hasIndep_skip c25_g35_nonNbr 26 5 684905568 rfl (c25_hasIndep_skip c25_g35_nonNbr 25 5 684905568 rfl (c25_hasIndep_skip c25_g35_nonNbr 24 5 684905568 rfl (c25_hasIndep_take c25_g35_nonNbr 23 5 684905568 c25_chk_a2_6 c25_chk_a2_7))))))))) (c25_hasIndep_take c25_g35_nonNbr 31 6 15750845808 (c25_hasIndep_skip c25_g35_nonNbr 30 5 717374832 rfl (c25_hasIndep_take c25_g35_nonNbr 29 5 717374832 c25_chk_a2_8 (c25_hasIndep_skip c25_g35_nonNbr 28 5 717374832 rfl (c25_hasIndep_take c25_g35_nonNbr 27 5 717374832 c25_chk_a2_9 c25_chk_a2_10)))) (c25_hasIndep_skip c25_g35_nonNbr 30 6 15750845808 rfl (c25_hasIndep_take c25_g35_nonNbr 29 6 15750845808 (c25_hasIndep_skip c25_g35_nonNbr 28 5 177394000 rfl (c25_hasIndep_take c25_g35_nonNbr 27 5 177394000 c25_chk_a2_11 (c25_hasIndep_skip c25_g35_nonNbr 26 5 177394000 rfl (c25_hasIndep_take c25_g35_nonNbr 25 5 177394000 c25_chk_a2_12 c25_chk_a2_13)))) (c25_hasIndep_skip c25_g35_nonNbr 28 6 15750845808 rfl (c25_hasIndep_take c25_g35_nonNbr 27 6 15750845808 (c25_hasIndep_skip c25_g35_nonNbr 26 5 46322800 rfl (c25_hasIndep_take c25_g35_nonNbr 25 5 46322800 c25_chk_a2_14 c25_chk_a2_15)) (c25_hasIndep_skip c25_g35_nonNbr 26 6 15750845808 rfl (c25_hasIndep_take c25_g35_nonNbr 25 6 15750845808 (c25_hasIndep_skip c25_g35_nonNbr 24 5 13800752 rfl (c25_hasIndep_take c25_g35_nonNbr 23 5 13800752 c25_chk_a2_16 c25_chk_a2_17)) (c25_hasIndep_skip c25_g35_nonNbr 24 6 15750845808 rfl (c25_hasIndep_take c25_g35_nonNbr 23 6 15750845808 c25_chk_a2_18 (c25_hasIndep_take c25_g35_nonNbr 22 6 15750845808 c25_chk_a2_19 c25_chk_a2_20)))))))))))))

lemma c25_g35_a3_false : c19_hasIndep c25_g35_nonNbr 35 7 c25_avail3 = false :=
  (c25_hasIndep_skip c25_g35_nonNbr 34 6 14608151392 rfl (c25_hasIndep_take c25_g35_nonNbr 33 6 14608151392 (c25_hasIndep_skip c25_g35_nonNbr 32 5 1656009024 rfl (c25_hasIndep_skip c25_g35_nonNbr 31 5 1656009024 rfl (c25_hasIndep_take c25_g35_nonNbr 30 5 1656009024 c25_chk_a3_21 (c25_hasIndep_take c25_g35_nonNbr 29 5 1656009024 c25_chk_a3_22 (c25_hasIndep_skip c25_g35_nonNbr 28 5 1656009024 rfl (c25_hasIndep_skip c25_g35_nonNbr 27 5 1656009024 rfl (c25_hasIndep_skip c25_g35_nonNbr 26 5 1656009024 rfl (c25_hasIndep_take c25_g35_nonNbr 25 5 1656009024 c25_chk_a3_23 (c25_hasIndep_skip c25_g35_nonNbr 24 5 1656009024 rfl (c25_hasIndep_take c25_g35_nonNbr 23 5 1656009024 c25_chk_a3_24 c25_chk_a3_25)))))))))) (c25_hasIndep_take c25_g35_nonNbr 32 6 14608151392 (c25_hasIndep_skip c25_g35_nonNbr 31 5 1687589472 rfl (c25_hasIndep_take c25_g35_nonNbr 30 5 1687589472 c25_chk_a3_26 (c25_hasIndep_take c25_g35_nonNbr 29 5 1687589472 c25_chk_a3_27 (c25_hasIndep_skip c25_g35_nonNbr 28 5 1687589472 rfl (c25_hasIndep_skip c25_g35_nonNbr 27 5 1687589472 rfl (c25_hasIndep_take c25_g35_nonNbr 26 5 1687589472 c25_chk_a3_28 c25_chk_a3_29)))))) (c25_hasIndep_skip c25_g35_nonNbr 31 6 14608151392 rfl (c25_hasIndep_take c25_g35_nonNbr 30 6 14608151392 (c25_hasIndep_skip c25_g35_nonNbr 29 5 104248096 rfl (c25_hasIndep_skip c25_g35_nonNbr 28 5 104248096 rfl (c25_hasIndep_skip c25_g35_nonNbr 27 5 104248096 rfl (c25_hasIndep_take c25_g35_nonNbr 26 5 104248096 c25_chk_a3_30 (c25_hasIndep_take c25_g35_nonNbr 25 5 104248096 c25_chk_a3_31 (c25_hasIndep_skip c25_g35_nonNbr 24 5 104248096 rfl (c25_hasIndep_skip c25_g35_nonNbr 23 5 104248096 rfl (c25_hasIndep_skip c25_g35_nonNbr 22 5 104248096 rfl (c25_hasIndep_take c25_g35_nonNbr 21 5 104248096 c25_chk_a3_32 c25_chk_a3_33))))))))) (c25_hasIndep_take c25_g35_nonNbr 29 6 14608151392 (c25_hasIndep_skip c25_g35_nonNbr 28 5 112366400 rfl (c25_hasIndep_skip c25_g35_nonNbr 27 5 112366400 rfl (c25_hasIndep_take c25_g35_nonNbr 26 5 112366400 c25_chk_a3_34 (c25_hasIndep_take c25_g35_nonNbr 25 5 112366400 c25_chk_a3_35 c25_chk_a3_36)))) (c25_hasIndep_skip c25_g35_nonNbr 28 6 14608151392 rfl (c25_hasIndep_skip c25_g35_nonNbr 27 6 14608151392 rfl (c25_hasIndep_take c25_g35_nonNbr 26 6 14608151392 (c25_hasIndep_skip c25_g35_nonNbr 25 5 11940704 rfl (c25_hasIndep_skip c25_g35_nonNbr 24 5 11940704 rfl (c25_hasIndep_take c25_g35_nonNbr 23 5 11940704 c25_chk_a3_37 c25_chk_a3_38))) (c25_hasIndep_take c25_g35_nonNbr 25 6 14608151392 c25_chk_a3_39 (c25_hasIndep_skip c25_g35_nonNbr 24 6 14608151392 rfl (c25_hasIndep_take c25_g35_nonNbr 23 6 14608151392 c25_chk_a3_40 (c25_hasIndep_skip c25_g35_nonNbr 22 6 14608151392 rfl (c25_hasIndep_take c25_g35_nonNbr 21 6 14608151392 c25_chk_a3_41 c25_chk_a3_42))))))))))))))

lemma c25_g35_no_indep_nine (S : Finset (Fin 35)) (hS : S.card = 9) :
    ¬ c23_g35.IsIndepSet (S : Set (Fin 35)) := by
  intro hind
  rcases c24_g35_indep_shift_gap hS hind with ⟨a, ha, S', hS'card, h0mem, hamem, hind'⟩
  set T : Finset (Fin 35) := (S'.erase (0 : Fin 35)).erase a with hTdef
  have ha0 : a ≠ (0 : Fin 35) := by
    rcases ha with rfl | rfl <;> decide
  have ha_in : a ∈ S'.erase (0 : Fin 35) := Finset.mem_erase.mpr ⟨ha0, hamem⟩
  have hTcard : T.card = 7 := by
    rw [hTdef, Finset.card_erase_of_mem ha_in, Finset.card_erase_of_mem h0mem, hS'card]
  have hTsub : T ⊆ S' := by
    intro x hx
    rw [hTdef] at hx
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have hTind : c23_g35.IsIndepSet (T : Set (Fin 35)) := by
    intro x hx y hy hxy
    exact hind' (hTsub hx) (hTsub hy) hxy
  rcases ha with rfl | rfl
  · have htrue : c19_hasIndep c25_g35_nonNbr 35 7 c25_avail2 = true := by
      refine c23_hasIndep_sound c23_g35 c25_g35_nonNbr c25_g35_nonNbr_sound 35 7 c25_avail2 T hTcard hTind ?_
      intro x hx
      refine ⟨x.2, ?_⟩
      rw [hTdef] at hx
      have hx2 : x ≠ (2 : Fin 35) := (Finset.mem_erase.mp hx).1
      have hx_e0 : x ∈ S'.erase (0 : Fin 35) := (Finset.mem_erase.mp hx).2
      have hx0 : x ≠ (0 : Fin 35) := (Finset.mem_erase.mp hx_e0).1
      have hxS' : x ∈ S' := (Finset.mem_erase.mp hx_e0).2
      exact c25_avail2_sound x hx0 hx2 (hind' h0mem hxS' hx0.symm) (hind' hamem hxS' hx2.symm)
    rw [c25_g35_a2_false] at htrue
    exact Bool.false_ne_true htrue
  · have htrue : c19_hasIndep c25_g35_nonNbr 35 7 c25_avail3 = true := by
      refine c23_hasIndep_sound c23_g35 c25_g35_nonNbr c25_g35_nonNbr_sound 35 7 c25_avail3 T hTcard hTind ?_
      intro x hx
      refine ⟨x.2, ?_⟩
      rw [hTdef] at hx
      have hx3 : x ≠ (3 : Fin 35) := (Finset.mem_erase.mp hx).1
      have hx_e0 : x ∈ S'.erase (0 : Fin 35) := (Finset.mem_erase.mp hx).2
      have hx0 : x ≠ (0 : Fin 35) := (Finset.mem_erase.mp hx_e0).1
      have hxS' : x ∈ S' := (Finset.mem_erase.mp hx_e0).2
      exact c25_avail3_sound x hx0 hx3 (hind' h0mem hxS' hx0.symm) (hind' hamem hxS' hx3.symm)
    rw [c25_g35_a3_false] at htrue
    exact Bool.false_ne_true htrue

lemma c25_g35_indep_le_eight (S : Finset (Fin 35))
    (hind : c23_g35.IsIndepSet (S : Set (Fin 35))) : S.card ≤ 8 := by
  by_contra hgt
  have hge : 9 ≤ S.card := by omega
  rcases Finset.exists_subset_card_eq hge with ⟨T, hTS, hTcard⟩
  have hTind : c23_g35.IsIndepSet (T : Set (Fin 35)) := by
    intro x hx y hy hxy
    exact hind (hTS hx) (hTS hy) hxy
  exact c25_g35_no_indep_nine T hTcard hTind

lemma c25_H_thirtyfive_le_eight : Erdos151.H 35 ≤ 8 :=
  c19_H_le_of_triFree_witness c23_g35 c23_g35_cliqueFree_three c25_g35_indep_le_eight

lemma c25_H_le_eight_of_le_35 {n : ℕ} (hn : n ≤ 35) : Erdos151.H n ≤ 8 :=
  le_trans (c4_H_mono hn) c25_H_thirtyfive_le_eight

lemma c25_target_of_n_33_to_35 {n : ℕ} (hlo : 33 ≤ n) (hhi : n ≤ 35)
    (G : SimpleGraph (Fin n)) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  have hH : Erdos151.H n ≤ 8 := c25_H_le_eight_of_le_35 hhi
  have hE : Erdos151.cliqueTransversalNumber G ≤ n - 8 :=
    c2_egt_parity_bound (k := 8) (by omega) (by omega) G
  omega

lemma c25_target_of_open_gap_ge23_ne26_27_33_to_35
    (h_gap : ∀ {n : ℕ}, 23 ≤ n → n ≠ 26 → n ≠ 27 → ¬ (33 ≤ n ∧ n ≤ 35) →
      ∀ (G : SimpleGraph (Fin n)), Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  intro n G
  by_cases h22 : n ≤ 22
  · exact c20_target_of_n_le_twentytwo h22 G
  · by_cases h2627 : n = 26 ∨ n = 27
    · exact c21_target_of_n_26_27 n h2627 G
    · by_cases h3335 : 33 ≤ n ∧ n ≤ 35
      · exact c25_target_of_n_33_to_35 h3335.1 h3335.2 G
      · exact h_gap (by omega) (by omega) (by omega) h3335 G

lemma c26_H_zero_le_zero : Erdos151.H 0 ≤ 0 := by
  refine c19_H_le_of_triFree_witness (⊥ : SimpleGraph (Fin 0)) ?_ ?_
  · intro s hs
    have hle : s.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ s
    have h3 : s.card = 3 := hs.2
    simp only [Fintype.card_fin] at hle
    omega
  · intro S _
    have hle : S.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hle
    omega

lemma c26_H_mul_thirtyfive_le (m : ℕ) : Erdos151.H (35 * m) ≤ 8 * m := by
  induction m with
  | zero =>
    simpa only [Nat.mul_zero] using c26_H_zero_le_zero
  | succ m ih =>
    have h1 : 35 * (m + 1) = 35 * m + 35 := by omega
    rw [h1]
    have hadd := c8_H_add_le (35 * m) 35
    have h35 := c25_H_thirtyfive_le_eight
    omega

lemma c26_H_le_quot_rem_thirtyfive (n : ℕ) :
    Erdos151.H n ≤ 8 * (n / 35) + Erdos151.H (n % 35) := by
  have hdiv : n = 35 * (n / 35) + n % 35 := (Nat.div_add_mod n 35).symm
  calc
    Erdos151.H n = Erdos151.H (35 * (n / 35) + n % 35) := by rw [← hdiv]
    _ ≤ Erdos151.H (35 * (n / 35)) + Erdos151.H (n % 35) := c8_H_add_le _ _
    _ ≤ 8 * (n / 35) + Erdos151.H (n % 35) := Nat.add_le_add_right (c26_H_mul_thirtyfive_le _) _

lemma c26_H_le_div_thirtyfive (n : ℕ) : Erdos151.H n ≤ 8 * (n / 35 + 1) := by
  have hle : n ≤ 35 * (n / 35 + 1) := by omega
  exact le_trans (c4_H_mono hle) (c26_H_mul_thirtyfive_le (n / 35 + 1))

lemma c26_H_two_le_one : Erdos151.H 2 ≤ 1 := by
  refine c19_H_le_of_triFree_witness (⊤ : SimpleGraph (Fin 2)) ?_ ?_
  · intro s hs
    have hle : s.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ s
    have h3 : s.card = 3 := hs.2
    simp only [Fintype.card_fin] at hle
    omega
  · intro S hS
    by_contra hlt
    have h1 : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    exact hS ha hb hab hab

lemma c26_H_thirtyseven_le_nine : Erdos151.H 37 ≤ 9 := by
  have h : Erdos151.H 37 ≤ Erdos151.H 35 + Erdos151.H 2 := c8_H_add_le 35 2
  have h35 := c25_H_thirtyfive_le_eight
  have h2 := c26_H_two_le_one
  omega

lemma c26_H_le_nine_of_le_37 {n : ℕ} (hn : n ≤ 37) : Erdos151.H n ≤ 9 :=
  le_trans (c4_H_mono hn) c26_H_thirtyseven_le_nine

lemma c26_H_seventy_le_sixteen : Erdos151.H 70 ≤ 16 := by
  have h : Erdos151.H 70 ≤ Erdos151.H 35 + Erdos151.H 35 := c8_H_add_le 35 35
  have h35 := c25_H_thirtyfive_le_eight
  omega

lemma c26_H_le_sixteen_of_le_70 {n : ℕ} (hn : n ≤ 70) : Erdos151.H n ≤ 16 :=
  le_trans (c4_H_mono hn) c26_H_seventy_le_sixteen

lemma c26_target_of_exists_deg_ge_H {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (hv : Erdos151.H n ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n :=
  c5_target_of_complement_set_ge_H G
    ⟨Finset.univ.filter (fun u => G.Adj v u), c1_noBigMaxClique_neighborFinset G v, hv⟩

lemma c26_target_of_exists_indep_ge_H {n : ℕ} (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : Erdos151.H n ≤ I.card) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n :=
  c5_target_of_complement_set_ge_H G ⟨I, c1_noBigMaxClique_of_isIndepSet G I hI, hcard⟩

lemma c26_target_of_exists_nhd_union_indep_ge_H {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (I : Finset (Fin n))
    (hI : G.IsIndepSet (I : Set (Fin n)))
    (hdisj : Disjoint (Finset.univ.filter (fun u => G.Adj v u)) I)
    (hnoedge : ∀ a ∈ Finset.univ.filter (fun u => G.Adj v u), ∀ b ∈ I, ¬ G.Adj a b)
    (hcard : Erdos151.H n ≤ (Finset.univ.filter (fun u => G.Adj v u)).card + I.card) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  refine c5_target_of_complement_set_ge_H G ⟨Finset.univ.filter (fun u => G.Adj v u) ∪ I, ?_, ?_⟩
  · exact c1_noBigMaxClique_union_of_nonadj G _ I hdisj hnoedge
      (c1_noBigMaxClique_neighborFinset G v) (c1_noBigMaxClique_of_isIndepSet G I hI)
  · rw [Finset.card_union_of_disjoint hdisj]
    exact hcard

lemma c26_target_of_exists_deg_pred_dist_ge_three {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v w : Fin n)
    (hvw : ¬ G.Adj v w)
    (hdist : ∀ u : Fin n, G.Adj v u → ¬ G.Adj u w)
    (hdeg : Erdos151.H n ≤ (Finset.univ.filter (fun u => G.Adj v u)).card + 1) :
    Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  refine c26_target_of_exists_nhd_union_indep_ge_H G v {w} ?_ ?_ ?_ ?_
  · intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact False.elim (hab (ha.trans hb.symm))
  · rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hvw
  · intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_singleton] at hb
    subst hb
    exact hdist a ha
  · simp only [Finset.card_singleton]
    exact hdeg

lemma c26_target_of_open_gap_structured
    (h_gap : ∀ {n : ℕ}, 23 ≤ n → n ≠ 26 → n ≠ 27 → ¬ (33 ≤ n ∧ n ≤ 35) →
      ∀ (G : SimpleGraph (Fin n)), [DecidableRel G.Adj] →
      ¬ G.CliqueFree 3 →
      (∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card < Erdos151.H n) →
      (∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card < Erdos151.H n) →
      (∀ v : Fin n, ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
        Disjoint (Finset.univ.filter (fun u => G.Adj v u)) I →
        (∀ a ∈ Finset.univ.filter (fun u => G.Adj v u), ∀ b ∈ I, ¬ G.Adj a b) →
        (Finset.univ.filter (fun u => G.Adj v u)).card + I.card < Erdos151.H n) →
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  refine c25_target_of_open_gap_ge23_ne26_27_33_to_35 ?_
  intro n h23 h26 h27 h33 G
  classical
  by_cases htri : G.CliqueFree 3
  · exact c1_target_of_cliqueFree_three n G htri
  by_cases hdeg : ∃ v : Fin n, Erdos151.H n ≤ (Finset.univ.filter (fun u => G.Adj v u)).card
  · obtain ⟨v, hv⟩ := hdeg
    exact c26_target_of_exists_deg_ge_H G v hv
  by_cases hind : ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ Erdos151.H n ≤ I.card
  · obtain ⟨I, hI, hcard⟩ := hind
    exact c26_target_of_exists_indep_ge_H G I hI hcard
  by_cases hnhd : ∃ v : Fin n, ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧
      Disjoint (Finset.univ.filter (fun u => G.Adj v u)) I ∧
      (∀ a ∈ Finset.univ.filter (fun u => G.Adj v u), ∀ b ∈ I, ¬ G.Adj a b) ∧
      Erdos151.H n ≤ (Finset.univ.filter (fun u => G.Adj v u)).card + I.card
  · obtain ⟨v, I, hI, hdisj, hnoedge, hcard⟩ := hnhd
    exact c26_target_of_exists_nhd_union_indep_ge_H G v I hI hdisj hnoedge hcard
  refine h_gap h23 h26 h27 h33 G htri ?_ ?_ ?_
  · intro v
    by_contra hge
    exact hdeg ⟨v, by omega⟩
  · intro I hI
    by_contra hge
    exact hind ⟨I, hI, by omega⟩
  · intro v I hI hdisj hnoedge
    by_contra hge
    exact hnhd ⟨v, I, hI, hdisj, hnoedge, by omega⟩

lemma c26_target_of_open_gap_ecc2_clean
    (h_gap : ∀ {n : ℕ}, 23 ≤ n → n ≠ 26 → n ≠ 27 → ¬ (33 ≤ n ∧ n ≤ 35) →
      ∀ (G : SimpleGraph (Fin n)), [DecidableRel G.Adj] →
      ¬ G.CliqueFree 3 →
      (∀ v : Fin n, (Finset.univ.filter (fun u => G.Adj v u)).card < Erdos151.H n) →
      (∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card < Erdos151.H n) →
      (∀ v : Fin n, ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
        Disjoint (Finset.univ.filter (fun u => G.Adj v u)) I →
        (∀ a ∈ Finset.univ.filter (fun u => G.Adj v u), ∀ b ∈ I, ¬ G.Adj a b) →
        (Finset.univ.filter (fun u => G.Adj v u)).card + I.card < Erdos151.H n) →
      (∀ v w : Fin n, Erdos151.H n ≤ (Finset.univ.filter (fun u => G.Adj v u)).card + 1 →
        G.Adj v w ∨ ∃ u : Fin n, G.Adj v u ∧ G.Adj u w) →
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      Erdos151.cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  refine c26_target_of_open_gap_structured ?_
  intro n h23 h26 h27 h33 G _ htri hdeg hind hnhd
  by_cases hecc : ∃ v w : Fin n,
      Erdos151.H n ≤ (Finset.univ.filter (fun u => G.Adj v u)).card + 1 ∧
      ¬ G.Adj v w ∧
      (∀ u : Fin n, G.Adj v u → ¬ G.Adj u w)
  · obtain ⟨v, w, hv, hvw, hdist⟩ := hecc
    exact c26_target_of_exists_deg_pred_dist_ge_three G v w hvw hdist hv
  · refine h_gap h23 h26 h27 h33 G htri hdeg hind hnhd ?_
    intro v w hv
    by_contra hnot
    refine hecc ⟨v, w, hv, ?_, ?_⟩
    · intro hvw
      exact hnot (Or.inl hvw)
    · intro u hvu huw
      exact hnot (Or.inr ⟨u, hvu, huw⟩)
