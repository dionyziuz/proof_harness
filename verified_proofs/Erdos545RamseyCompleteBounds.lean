import Mathlib

/-!
# Erdős Problem #545 — Diagonal Ramsey Monotonicity, Erdős (1947) Exponential Lower Bound & Split-Graph Bounds

Standalone Mathlib-only formalization of **60 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #545 (Erdős–Graham 1975)**:

> Let $m = \binom{n}{2} + t$ ($0 \le t < n$) be sufficiently large, and let $G$ be a graph with
> $m$ edges and no isolated vertices. Is $R(G) \le R(H_{n,t})$, where $H_{n,t}$ is $K_n$ plus
> a new vertex adjacent to $t$ vertices of $K_n$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Ramsey Monotonicity & Small-Vertex Closures** (`c2_erdos_szekeres_complete`,
   `c2_graphRamsey_mono`, `c2_diagonalGraphRamsey_mono`,
   `c2_ramsey_le_knPlusTEdges_of_card_le`, `c2_ramsey_le_knPlusTEdges_of_card_eq_succ_and_deg_le`).
2. **Erdős (1947) Exponential Ramsey Lower Bound & Split-Graph Upper Bounds**
   (full probabilistic counting lower bound on $R(K_n)$ and structural upper bounds on $R(G)$).
-/

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def diagonalGraphRamsey {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  graphRamsey G G

end SimpleGraph

namespace Erdos545

def knPlusTEdges (n t : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj u v := match u, v with
    | some x, some y => x ≠ y
    | none, some y => y.val < t
    | some x, none => x.val < t
    | none, none => False
  symm.symm u v := by
    cases u <;> cases v <;> simp [ne_comm]
  loopless.irrefl u := by
    cases u <;> simp

end Erdos545

set_option linter.unusedVariables false


lemma c1_card_le_two_mul_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    Fintype.card V ≤ 2 * G.edgeSet.ncard := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hle : Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _ => hdeg v)
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

def c1_knToKnPlusT (n t : ℕ) :
    (⊤ : SimpleGraph (Fin n)) ↪g Erdos545.knPlusTEdges n t where
  toFun := Option.some
  inj' := Option.some_injective _
  map_rel_iff' := by
    intro a b
    simp [Erdos545.knPlusTEdges]

lemma c1_two_le_n_of_pos (n t m : ℕ) (ht : t < n) (hm : m = n.choose 2 + t)
    (hm_pos : 1 ≤ m) : 2 ≤ n := by
  rcases n with _ | _ | n
  · omega
  · simp at hm; omega
  · omega

lemma c1_m_bounds (n t m : ℕ) (ht : t < n) (hm : m = n.choose 2 + t) :
    n * (n - 1) ≤ 2 * m ∧ 2 * m < (n + 1) * n := by
  have hc : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    omega
  rcases n with _ | k
  · omega
  · simp only [Nat.add_sub_cancel] at hc ⊢
    constructor <;> nlinarith

def c2_splitGraph (k s : ℕ) : SimpleGraph (Fin k ⊕ Fin s) where
  Adj u v := u ≠ v ∧ ¬ (u.isRight ∧ v.isRight)
  symm := ⟨fun _ _ ⟨hne, hnr⟩ => ⟨hne.symm, fun ⟨hv, hu⟩ => hnr ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma c2_graphRamsey_le_of_forall {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {N : ℕ}
    (hN : ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ) :
    G.graphRamsey H ≤ N :=
  Nat.sInf_le hN

lemma c2_isContained_splitGraph_full {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsContained (c2_splitGraph (Fintype.card V) 0) := by
  let e := Fintype.equivFin V
  refine ⟨⟨⟨fun v => Sum.inl (e v), ?_⟩, ?_⟩⟩
  · intro u v huv
    exact ⟨fun h => G.ne_of_adj huv (e.injective (Sum.inl.inj h)), by simp⟩
  · intro u v huv
    exact e.injective (Sum.inl.inj huv)

lemma c2_isContained_splitGraph_zero (s N : ℕ) (h : s ≤ N) (C : SimpleGraph (Fin N)) :
    (c2_splitGraph 0 s).IsContained C := by
  let f : Fin 0 ⊕ Fin s → Fin N := Sum.elim Fin.elim0 (Fin.castLE h)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro u v ⟨_, hnr⟩
    rcases u with u | u <;> rcases v with v | v
    · exact Fin.elim0 u
    · exact Fin.elim0 u
    · exact Fin.elim0 v
    · exact False.elim (hnr ⟨rfl, rfl⟩)
  · intro u v huv
    rcases u with u | u <;> rcases v with v | v
    · exact Fin.elim0 u
    · exact Fin.elim0 u
    · exact Fin.elim0 v
    · change Fin.castLE h u = Fin.castLE h v at huv
      exact congrArg Sum.inr (Fin.castLE_injective h huv)

lemma c2_isContained_top_fin {α : Type*} [Fintype α] (G : SimpleGraph α) :
    G.IsContained (⊤ : SimpleGraph (Fin (Fintype.card α))) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  exact ⟨⟨⟨e, fun {u v} huv => e.injective.ne (G.ne_of_adj huv)⟩, e.injective⟩⟩

lemma c2_erdos_szekeres_complete :
    ∀ s a b : ℕ, a + b = s →
      ∃ N : ℕ, ∀ C : SimpleGraph (Fin N),
        (⊤ : SimpleGraph (Fin a)).IsContained C ∨
        (⊤ : SimpleGraph (Fin b)).IsContained Cᶜ := by
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    subst ha
    refine ⟨0, fun C => Or.inl ⟨⟨⟨fun x => Fin.elim0 x, fun {x} => Fin.elim0 x⟩, fun x => Fin.elim0 x⟩⟩⟩
  | succ s ih =>
    intro a b hab
    cases a with
    | zero =>
      refine ⟨0, fun C => Or.inl ⟨⟨⟨fun x => Fin.elim0 x, fun {x} => Fin.elim0 x⟩, fun x => Fin.elim0 x⟩⟩⟩
    | succ a =>
      cases b with
      | zero =>
        refine ⟨0, fun C => Or.inr ⟨⟨⟨fun x => Fin.elim0 x, fun {x} => Fin.elim0 x⟩, fun x => Fin.elim0 x⟩⟩⟩
      | succ b =>
        obtain ⟨N₁, hN₁⟩ := ih a (b + 1) (by omega)
        obtain ⟨N₂, hN₂⟩ := ih (a + 1) b (by omega)
        refine ⟨N₁ + N₂ + 1, fun C => ?_⟩
        classical
        let v₀ : Fin (N₁ + N₂ + 1) := ⟨N₁ + N₂, by omega⟩
        let S : Finset (Fin (N₁ + N₂ + 1)) := (Finset.univ.erase v₀).filter (fun u => C.Adj v₀ u)
        let T : Finset (Fin (N₁ + N₂ + 1)) := (Finset.univ.erase v₀).filter (fun u => ¬ C.Adj v₀ u)
        have hST : S.card + T.card = N₁ + N₂ := by
          have hdisj : Disjoint S T := by
            rw [Finset.disjoint_left]
            intro x hxS hxT
            exact (Finset.mem_filter.mp hxT).2 (Finset.mem_filter.mp hxS).2
          have hunion : S ∪ T = Finset.univ.erase v₀ := by
            ext x
            simp only [S, T, Finset.mem_union, Finset.mem_filter]
            tauto
          have h1 : (S ∪ T).card = (Finset.univ.erase v₀).card := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin] at h1
          omega
        by_cases hS : N₁ ≤ S.card
        · let eS : Fin S.card ≃ {x // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
          let e : Fin N₁ → Fin (N₁ + N₂ + 1) := fun i => (eS ⟨i.val, lt_of_lt_of_le i.isLt hS⟩).val
          have he_inj : Function.Injective e :=
            fun i j hij => Fin.ext (Fin.mk.inj (eS.injective (Subtype.ext hij)))
          have he_mem : ∀ i, e i ∈ S := fun i => (eS ⟨i.val, lt_of_lt_of_le i.isLt hS⟩).property
          have he_adj : ∀ i, C.Adj v₀ (e i) := fun i => (Finset.mem_filter.mp (he_mem i)).2
          have he_ne : ∀ i, e i ≠ v₀ := fun i => (Finset.mem_erase.mp (Finset.mem_filter.mp (he_mem i)).1).1
          rcases hN₁ (C.comap e) with h1 | h2
          · rcases h1 with ⟨f⟩
            let g : Fin (a + 1) → Fin (N₁ + N₂ + 1) :=
              fun x => if hx : x.val < a then e (f ⟨x.val, hx⟩) else v₀
            have hg_rel : ∀ {x y : Fin (a + 1)}, x ≠ y → C.Adj (g x) (g y) := by
              intro x y hxy
              by_cases hx : x.val < a <;> by_cases hy : y.val < a
              · simp only [g, hx, hy, ↓reduceDIte]
                have hne : (⟨x.val, hx⟩ : Fin a) ≠ ⟨y.val, hy⟩ :=
                  fun h => hxy (Fin.ext (Fin.mk.inj h))
                exact f.toHom.map_rel hne
              · simp only [g, hx, hy, ↓reduceDIte]
                exact (he_adj _).symm
              · simp only [g, hx, hy, ↓reduceDIte]
                exact he_adj _
              · exfalso
                exact hxy (Fin.ext (by omega))
            have hg_inj : Function.Injective g := by
              intro x y hxy
              by_cases hx : x.val < a <;> by_cases hy : y.val < a
              · simp only [g, hx, hy, ↓reduceDIte] at hxy
                exact Fin.ext (Fin.mk.inj (f.injective' (he_inj hxy)))
              · simp only [g, hx, hy, ↓reduceDIte] at hxy
                exact absurd hxy (he_ne _)
              · simp only [g, hx, hy, ↓reduceDIte] at hxy
                exact absurd hxy.symm (he_ne _)
              · exact Fin.ext (by omega)
            exact Or.inl ⟨⟨⟨g, hg_rel⟩, hg_inj⟩⟩
          · rcases h2 with ⟨f⟩
            exact Or.inr ⟨⟨⟨fun x => e (f x), fun {x y} hxy =>
              ⟨he_inj.ne (f.injective'.ne hxy), (f.toHom.map_rel hxy).2⟩⟩, he_inj.comp f.injective'⟩⟩
        · have hT : N₂ ≤ T.card := by omega
          let eT : Fin T.card ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
          let e : Fin N₂ → Fin (N₁ + N₂ + 1) := fun i => (eT ⟨i.val, lt_of_lt_of_le i.isLt hT⟩).val
          have he_inj : Function.Injective e :=
            fun i j hij => Fin.ext (Fin.mk.inj (eT.injective (Subtype.ext hij)))
          have he_mem : ∀ i, e i ∈ T := fun i => (eT ⟨i.val, lt_of_lt_of_le i.isLt hT⟩).property
          have he_nadj : ∀ i, ¬ C.Adj v₀ (e i) := fun i => (Finset.mem_filter.mp (he_mem i)).2
          have he_ne : ∀ i, e i ≠ v₀ := fun i => (Finset.mem_erase.mp (Finset.mem_filter.mp (he_mem i)).1).1
          rcases hN₂ (C.comap e) with h1 | h2
          · rcases h1 with ⟨f⟩
            exact Or.inl ⟨⟨⟨fun x => e (f x), fun {x y} hxy => f.toHom.map_rel hxy⟩, he_inj.comp f.injective'⟩⟩
          · rcases h2 with ⟨f⟩
            let g : Fin (b + 1) → Fin (N₁ + N₂ + 1) :=
              fun x => if hx : x.val < b then e (f ⟨x.val, hx⟩) else v₀
            have hg_rel : ∀ {x y : Fin (b + 1)}, x ≠ y → Cᶜ.Adj (g x) (g y) := by
              intro x y hxy
              by_cases hx : x.val < b <;> by_cases hy : y.val < b
              · simp only [g, hx, hy, ↓reduceDIte]
                have hne : (⟨x.val, hx⟩ : Fin b) ≠ ⟨y.val, hy⟩ :=
                  fun h => hxy (Fin.ext (Fin.mk.inj h))
                have hrel := f.toHom.map_rel hne
                exact ⟨he_inj.ne (f.injective'.ne hne), hrel.2⟩
              · simp only [g, hx, hy, ↓reduceDIte]
                exact ⟨he_ne _, fun h => he_nadj _ h.symm⟩
              · simp only [g, hx, hy, ↓reduceDIte]
                exact ⟨(he_ne _).symm, he_nadj _⟩
              · exfalso
                exact hxy (Fin.ext (by omega))
            have hg_inj : Function.Injective g := by
              intro x y hxy
              by_cases hx : x.val < b <;> by_cases hy : y.val < b
              · simp only [g, hx, hy, ↓reduceDIte] at hxy
                exact Fin.ext (Fin.mk.inj (f.injective' (he_inj hxy)))
              · simp only [g, hx, hy, ↓reduceDIte] at hxy
                exact absurd hxy (he_ne _)
              · simp only [g, hx, hy, ↓reduceDIte] at hxy
                exact absurd hxy.symm (he_ne _)
              · exact Fin.ext (by omega)
            exact Or.inr ⟨⟨⟨g, hg_rel⟩, hg_inj⟩⟩

lemma c2_ramsey_nonempty {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    {N : ℕ | ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ}.Nonempty := by
  obtain ⟨N, hN⟩ := c2_erdos_szekeres_complete (Fintype.card α + Fintype.card β)
    (Fintype.card α) (Fintype.card β) rfl
  refine ⟨N, fun C => ?_⟩
  rcases hN C with hG | hH
  · exact Or.inl ((c2_isContained_top_fin G).trans hG)
  · exact Or.inr ((c2_isContained_top_fin H).trans hH)

lemma c2_graphRamsey_mono {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {G₁ : SimpleGraph α₁} {G₂ : SimpleGraph α₂}
    {H₁ : SimpleGraph β₁} {H₂ : SimpleGraph β₂}
    (hG : G₁.IsContained G₂) (hH : H₁.IsContained H₂) :
    G₁.graphRamsey H₁ ≤ G₂.graphRamsey H₂ := by
  have hmem := Nat.sInf_mem (c2_ramsey_nonempty G₂ H₂)
  apply c2_graphRamsey_le_of_forall
  intro C
  rcases hmem C with hC | hCc
  · exact Or.inl (hG.trans hC)
  · exact Or.inr (hH.trans hCc)

lemma c2_diagonalGraphRamsey_mono {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (h : G.IsContained H) :
    G.diagonalGraphRamsey ≤ H.diagonalGraphRamsey :=
  c2_graphRamsey_mono h h

lemma c2_ramsey_le_knPlusTEdges_of_isContained {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n t : ℕ)
    (h : G.IsContained (Erdos545.knPlusTEdges n t)) :
    G.diagonalGraphRamsey ≤ (Erdos545.knPlusTEdges n t).diagonalGraphRamsey :=
  c2_diagonalGraphRamsey_mono h

lemma c2_ramsey_le_knPlusTEdges_of_card_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n t : ℕ) (hcard : Fintype.card V ≤ n) :
    G.diagonalGraphRamsey ≤ (Erdos545.knPlusTEdges n t).diagonalGraphRamsey := by
  apply c2_ramsey_le_knPlusTEdges_of_isContained
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let emb := c1_knToKnPlusT n t
  refine ⟨⟨⟨fun v => emb ⟨(e v).val, lt_of_lt_of_le (e v).isLt hcard⟩, ?_⟩, ?_⟩⟩
  · intro u v huv
    have hne : (⟨(e u).val, lt_of_lt_of_le (e u).isLt hcard⟩ : Fin n) ≠
        ⟨(e v).val, lt_of_lt_of_le (e v).isLt hcard⟩ :=
      fun h => G.ne_of_adj huv (e.injective (Fin.ext (Fin.mk.inj h)))
    exact emb.map_rel_iff.mpr hne
  · intro u v huv
    exact e.injective (Fin.ext (Fin.mk.inj (emb.injective huv)))

lemma c2_ramsey_le_knPlusTEdges_of_card_eq_succ_and_deg_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n t : ℕ)
    (hcard : Fintype.card V = n + 1) (v₀ : V) (hdeg : G.degree v₀ ≤ t) :
    G.diagonalGraphRamsey ≤ (Erdos545.knPlusTEdges n t).diagonalGraphRamsey := by
  apply c2_ramsey_le_knPlusTEdges_of_isContained
  classical
  let N : Finset V := G.neighborFinset v₀
  let R : Finset V := (Finset.univ.erase v₀) \ N
  have hN_card : N.card = G.degree v₀ := by
    simp only [N, SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint N R := disjoint_sdiff_self_right
  have hv₀_not_N : v₀ ∉ N := by
    simp only [N, SimpleGraph.mem_neighborFinset]
    exact fun h => G.ne_of_adj h rfl
  have hN_sub : N ⊆ Finset.univ.erase v₀ := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hv₀_not_N (h ▸ hx), Finset.mem_univ x⟩
  have hNR_card : N.card + R.card = n := by
    have h1 : (N ∪ R).card = (Finset.univ.erase v₀).card := by
      rw [Finset.union_sdiff_of_subset hN_sub]
    rw [Finset.card_union_of_disjoint hdisj] at h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard] at h1
    omega
  let eN : {x // x ∈ N} ≃ Fin N.card := Fintype.equivFinOfCardEq (Fintype.card_coe N)
  let eR : {x // x ∈ R} ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let f : V → Option (Fin n) := fun v =>
    if h1 : v = v₀ then none
    else if h2 : v ∈ N then some ⟨(eN ⟨v, h2⟩).val, by omega⟩
    else some ⟨N.card + (eR ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ v⟩, h2⟩⟩).val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_cases hu1 : u = v₀ <;> by_cases hv1 : v = v₀
    · exact hu1.trans hv1.symm
    · simp only [f, hu1, hv1, ↓reduceDIte] at huv
      split_ifs at huv
    · simp only [f, hu1, hv1, ↓reduceDIte] at huv
      split_ifs at huv
    · simp only [f, hu1, hv1, ↓reduceDIte] at huv
      by_cases hu2 : u ∈ N <;> by_cases hv2 : v ∈ N
      · simp only [hu2, hv2, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at huv
        exact congrArg Subtype.val (eN.injective (Fin.ext huv))
      · simp only [hu2, hv2, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at huv
        have hlt := (eN ⟨u, hu2⟩).isLt
        omega
      · simp only [hu2, hv2, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at huv
        have hlt := (eN ⟨v, hv2⟩).isLt
        omega
      · simp only [hu2, hv2, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at huv
        have hval : (eR ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hu1, Finset.mem_univ u⟩, hu2⟩⟩).val =
            (eR ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv1, Finset.mem_univ v⟩, hv2⟩⟩).val := by omega
        exact congrArg Subtype.val (eR.injective (Fin.ext hval))
  have hf_rel : ∀ {u v : V}, G.Adj u v → (Erdos545.knPlusTEdges n t).Adj (f u) (f v) := by
    intro u v huv
    have hne : u ≠ v := G.ne_of_adj huv
    by_cases hu1 : u = v₀
    · have hv1 : v ≠ v₀ := fun h => hne (hu1.trans h.symm)
      have hv2 : v ∈ N := by
        simp only [N, SimpleGraph.mem_neighborFinset]
        exact hu1 ▸ huv
      simp only [f, hu1, hv1, hv2, ↓reduceDIte, Erdos545.knPlusTEdges]
      have hlt := (eN ⟨v, hv2⟩).isLt
      omega
    · by_cases hv1 : v = v₀
      · have hu2 : u ∈ N := by
          simp only [N, SimpleGraph.mem_neighborFinset]
          exact (hv1 ▸ huv).symm
        simp only [f, hu1, hv1, hu2, ↓reduceDIte, Erdos545.knPlusTEdges]
        have hlt := (eN ⟨u, hu2⟩).isLt
        omega
      · have hfu : ∃ x : Fin n, f u = some x := by
          simp only [f, hu1, ↓reduceDIte]
          by_cases hu2 : u ∈ N <;> simp only [hu2, ↓reduceDIte]
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        have hfv : ∃ y : Fin n, f v = some y := by
          simp only [f, hv1, ↓reduceDIte]
          by_cases hv2 : v ∈ N <;> simp only [hv2, ↓reduceDIte]
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        rcases hfu with ⟨x, hfx⟩
        rcases hfv with ⟨y, hfy⟩
        rw [hfx, hfy]
        change x ≠ y
        intro hxy
        exact hne (hf_inj (hfx.trans ((congrArg some hxy).trans hfy.symm)))
  exact ⟨⟨⟨f, hf_rel⟩, hf_inj⟩⟩

def c2_C4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val + v.val) % 2 = 1
  symm := ⟨fun u v h => by omega⟩
  loopless := ⟨fun u h => by omega⟩

def c3_matching_partner (k : ℕ) (u : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if u.val % 2 = 0 then u.val + 1 else u.val - 1, by
    have hu := u.isLt
    split_ifs <;> omega⟩

lemma c3_C4_of_K22 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (had : G.Adj a d) (hcb : G.Adj c b) (hcd : G.Adj c d) :
    c2_C4.IsContained G := by
  let f : Fin 4 → V := fun i =>
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have hab' := G.ne_of_adj hab
  have had' := G.ne_of_adj had
  have hcb' := G.ne_of_adj hcb
  have hcd' := G.ne_of_adj hcd
  have hmap : ∀ {i j : Fin 4}, c2_C4.Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [c2_C4, f] at hij ⊢ <;>
      first | exact absurd hij (by decide)
            | exact hab | exact hab.symm
            | exact had | exact had.symm
            | exact hcb | exact hcb.symm
            | exact hcd | exact hcd.symm
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢ <;>
      first | rfl | exact absurd hij hab' | exact absurd hij.symm hab'
            | exact absurd hij hac | exact absurd hij.symm hac
            | exact absurd hij had' | exact absurd hij.symm had'
            | exact absurd hij hcb' | exact absurd hij.symm hcb'
            | exact absurd hij hbd | exact absurd hij.symm hbd
            | exact absurd hij hcd' | exact absurd hij.symm hcd'
  exact ⟨⟨⟨f, hmap⟩, hinj⟩⟩

def c3_matching (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u ≠ v ∧ u.val / 2 = v.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma c3_matching_adj_iff (k : ℕ) (u v : Fin (2 * k)) :
    (c3_matching k).Adj u v ↔ v = c3_matching_partner k u := by
  constructor
  · rintro ⟨hne, hdiv⟩
    ext
    simp only [c3_matching_partner]
    have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
    split_ifs <;> omega
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro h
      have hval := congrArg Fin.val h
      simp only [c3_matching_partner] at hval
      split_ifs at hval <;> omega
    · simp only [c3_matching_partner]
      split_ifs <;> omega

lemma c3_matching_degree (k : ℕ) [DecidableRel (c3_matching k).Adj] (u : Fin (2 * k)) :
    (c3_matching k).degree u = 1 := by
  have h : (c3_matching k).neighborFinset u = {c3_matching_partner k u} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, c3_matching_adj_iff]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_singleton]

lemma c3_matching_edges (k : ℕ) [DecidableRel (c3_matching k).Adj] :
    (c3_matching k).edgeSet.ncard = k := by
  have hsum := (c3_matching k).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (2 * k), (c3_matching k).degree v = 2 * k := by
    simp only [c3_matching_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hcard : (c3_matching k).edgeFinset.card = k := by omega
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hcard]

lemma c3_exists_three_of_card_ge {α : Type*} [DecidableEq α] {s : Finset α} (hs : 3 ≤ s.card) :
    ∃ x y z : α, x ∈ s ∧ y ∈ s ∧ z ∈ s ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : 2 ≤ (s.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase x).card)
  have h2 : 1 ≤ ((s.erase x).erase y).card := by rw [Finset.card_erase_of_mem hy]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase x).erase y).card)
  rw [Finset.mem_erase] at hy hz
  rcases hz with ⟨hzy, hz⟩
  rw [Finset.mem_erase] at hz
  exact ⟨x, y, z, hx, hy.2, hz.2, hy.1.symm, hz.1.symm, hzy.symm⟩

lemma c3_isContained_H30_of_triangle {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    (Erdos545.knPlusTEdges 3 0).IsContained G := by
  let f : Option (Fin 3) → V
    | some ⟨0, _⟩ => a
    | some ⟨1, _⟩ => b
    | some ⟨2, _⟩ => c
    | none => d
  have hab' := G.ne_of_adj hab
  have hac' := G.ne_of_adj hac
  have hbc' := G.ne_of_adj hbc
  have hmap : ∀ {u v : Option (Fin 3)}, (Erdos545.knPlusTEdges 3 0).Adj u v → G.Adj (f u) (f v) := by
    intro u v huv
    rcases u with _ | u <;> rcases v with _ | v
    · exact False.elim huv
    · simp only [Erdos545.knPlusTEdges] at huv; omega
    · simp only [Erdos545.knPlusTEdges] at huv; omega
    · fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl huv
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl huv
  have hinj : Function.Injective f := by
    intro u v huv
    rcases u with _ | u <;> rcases v with _ | v
    · rfl
    · fin_cases v
      · exact absurd huv hda
      · exact absurd huv hdb
      · exact absurd huv hdc
    · fin_cases u
      · exact absurd huv.symm hda
      · exact absurd huv.symm hdb
      · exact absurd huv.symm hdc
    · fin_cases u <;> fin_cases v
      · rfl
      · exact absurd huv hab'
      · exact absurd huv hac'
      · exact absurd huv.symm hab'
      · rfl
      · exact absurd huv hbc'
      · exact absurd huv.symm hac'
      · exact absurd huv.symm hbc'
      · rfl
  exact ⟨⟨⟨f, hmap⟩, hinj⟩⟩

lemma c4_card_le_twice_edges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    Fintype.card V ≤ 2 * G.edgeSet.ncard := by
  have hsum : Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc
      Fintype.card V = ∑ _v : V, (1 : ℕ) := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _ => hdeg v)
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

lemma c4_card_le_diagonalGraphRamsey {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.diagonalGraphRamsey := by
  have hne := c2_ramsey_nonempty G G
  have hmem : ∀ C : SimpleGraph (Fin G.diagonalGraphRamsey),
      G.IsContained C ∨ G.IsContained Cᶜ := by
    change ∀ C : SimpleGraph (Fin (sInf {N : ℕ | ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ G.IsContained Cᶜ})), _
    exact Nat.sInf_mem hne
  rcases hmem ⊥ with ⟨⟨f, hinj⟩⟩ | ⟨⟨f, hinj⟩⟩
  · simpa using Fintype.card_le_of_injective f hinj
  · simpa using Fintype.card_le_of_injective f hinj

lemma c4_ramsey_kn_le_knPlusT (n t : ℕ) :
    (⊤ : SimpleGraph (Fin n)).diagonalGraphRamsey ≤
      (Erdos545.knPlusTEdges n t).diagonalGraphRamsey := by
  apply c2_diagonalGraphRamsey_mono
  exact ⟨(c1_knToKnPlusT n t).toCopy⟩

lemma c4_lt_diagonalGraphRamsey_of_exists {V : Type*} [Fintype V] (G : SimpleGraph V) (N : ℕ)
    (hC : ∃ C : SimpleGraph (Fin N), ¬ G.IsContained C ∧ ¬ G.IsContained Cᶜ) :
    N < G.diagonalGraphRamsey := by
  by_contra hle
  push Not at hle
  have hne := c2_ramsey_nonempty G G
  have hmem : ∀ C : SimpleGraph (Fin G.diagonalGraphRamsey),
      G.IsContained C ∨ G.IsContained Cᶜ := by
    change ∀ C : SimpleGraph (Fin (sInf {M : ℕ | ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ G.IsContained Cᶜ})), _
    exact Nat.sInf_mem hne
  rcases hC with ⟨C, h1, h2⟩
  let emb : Fin G.diagonalGraphRamsey ↪ Fin N :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hle⟩, fun _ _ hij => Fin.ext (Fin.mk.inj hij)⟩
  let C' : SimpleGraph (Fin G.diagonalGraphRamsey) := C.comap emb
  rcases hmem C' with ⟨⟨f, hinj⟩⟩ | ⟨⟨f, hinj⟩⟩
  · apply h1
    refine ⟨⟨⟨fun x => emb (f x), fun {u v} huv => f.map_rel huv⟩,
      emb.injective.comp hinj⟩⟩
  · apply h2
    refine ⟨⟨⟨fun x => emb (f x), fun {u v} huv => ?_⟩,
      emb.injective.comp hinj⟩⟩
    have h' := f.map_rel huv
    exact ⟨fun hEq => h'.1 (emb.injective hEq), h'.2⟩

lemma c4_card_powerset_filter_subset {α : Type*} [DecidableEq α] (P Q : Finset α) (hQ : Q ⊆ P) :
    (P.powerset.filter (fun S => Q ⊆ S)).card = 2 ^ (P.card - Q.card) := by
  have hbij : (P \ Q).powerset.card = (P.powerset.filter (fun S => Q ⊆ S)).card := by
    refine Finset.card_bij (fun T _ => T ∪ Q) ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powerset] at hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hT.trans Finset.sdiff_subset) hQ, Finset.subset_union_right⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      rw [Finset.mem_powerset] at hT₁ hT₂
      have hd₁ : Disjoint T₁ Q := Finset.disjoint_of_subset_left hT₁ Finset.sdiff_disjoint
      have hd₂ : Disjoint T₂ Q := Finset.disjoint_of_subset_left hT₂ Finset.sdiff_disjoint
      calc
        T₁ = (T₁ ∪ Q) \ Q := (Finset.union_sdiff_cancel_right hd₁).symm
        _ = (T₂ ∪ Q) \ Q := by rw [hEq]
        _ = T₂ := Finset.union_sdiff_cancel_right hd₂
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨S \ Q, ?_, Finset.sdiff_union_of_subset hS.2⟩
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl Q)
  rw [← hbij, Finset.card_powerset, Finset.card_sdiff, Finset.inter_eq_left.mpr hQ]

lemma c4_card_powerset_filter_disjoint {α : Type*} [DecidableEq α] (P Q : Finset α) (hQ : Q ⊆ P) :
    (P.powerset.filter (fun S => Disjoint Q S)).card = 2 ^ (P.card - Q.card) := by
  have heq : P.powerset.filter (fun S => Disjoint Q S) = (P \ Q).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  rw [heq, Finset.card_powerset, Finset.card_sdiff, Finset.inter_eq_left.mpr hQ]

lemma c4_two_mul_pow_half_lt_factorial (n : ℕ) (hn : 4 ≤ n) :
    2 * 2 ^ (n / 2) < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hhalf : (k + 1) / 2 ≤ k / 2 + 1 := by omega
    have hpow : 2 ^ ((k + 1) / 2) ≤ 2 ^ (k / 2 + 1) := Nat.pow_le_pow_right (by omega) hhalf
    rw [Nat.factorial_succ, pow_succ] at *
    have h2 : 2 * 2 ^ ((k + 1) / 2) ≤ 2 * (2 * 2 ^ (k / 2)) := by omega
    have h3 : 2 * k.factorial ≤ (k + 1) * k.factorial := Nat.mul_le_mul_right _ (by omega)
    omega

def c4_graphOfPairs (N : ℕ) (S : Finset (Finset (Fin N))) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin N)) ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma c4_erdos_1947_ramsey_lb (N n : ℕ) (hbound : 2 * N.choose n < 2 ^ (n.choose 2)) :
    N < (⊤ : SimpleGraph (Fin n)).diagonalGraphRamsey := by
  by_cases hNn : N < n
  · have hcard := c4_card_le_diagonalGraphRamsey (⊤ : SimpleGraph (Fin n))
    rw [Fintype.card_fin] at hcard
    omega
  · have hnN : n ≤ N := by omega
    let P : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 2
    have hP_card : P.card = N.choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hchoose_le : n.choose 2 ≤ P.card := by
      rw [hP_card]
      exact Nat.choose_le_choose 2 hnN
    let badA : Finset (Fin N) → Finset (Finset (Finset (Fin N))) := fun A =>
      P.powerset.filter (fun S => A.powersetCard 2 ⊆ S) ∪
      P.powerset.filter (fun S => Disjoint (A.powersetCard 2) S)
    let bad : Finset (Finset (Finset (Fin N))) :=
      ((Finset.univ : Finset (Fin N)).powersetCard n).biUnion badA
    have hbadA_le : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        (badA A).card ≤ 2 * 2 ^ (P.card - n.choose 2) := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      have hQ_sub : A.powersetCard 2 ⊆ P := by
        intro e he
        rw [Finset.mem_powersetCard] at he ⊢
        exact ⟨Finset.subset_univ _, he.2⟩
      have hQ_card : (A.powersetCard 2).card = n.choose 2 := by
        rw [Finset.card_powersetCard, hA.2]
      have h1 := c4_card_powerset_filter_subset P (A.powersetCard 2) hQ_sub
      have h2 := c4_card_powerset_filter_disjoint P (A.powersetCard 2) hQ_sub
      rw [hQ_card] at h1 h2
      have hu := Finset.card_union_le
        (P.powerset.filter (fun S => A.powersetCard 2 ⊆ S))
        (P.powerset.filter (fun S => Disjoint (A.powersetCard 2) S))
      dsimp only [badA]
      omega
    have hbad_le : bad.card ≤ N.choose n * (2 * 2 ^ (P.card - n.choose 2)) := by
      calc
        bad.card ≤ ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard n, (badA A).card :=
          Finset.card_biUnion_le
        _ ≤ ((Finset.univ : Finset (Fin N)).powersetCard n).card • (2 * 2 ^ (P.card - n.choose 2)) :=
          Finset.sum_le_card_nsmul _ _ _ hbadA_le
        _ = N.choose n * (2 * 2 ^ (P.card - n.choose 2)) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hbad_lt : bad.card < P.powerset.card := by
      rw [Finset.card_powerset]
      have hpow : 2 ^ (n.choose 2) * 2 ^ (P.card - n.choose 2) = 2 ^ P.card := by
        rw [← pow_add, Nat.add_sub_of_le hchoose_le]
      have hpos : 0 < 2 ^ (P.card - n.choose 2) := Nat.pos_of_ne_zero (by positivity)
      calc
        bad.card ≤ N.choose n * (2 * 2 ^ (P.card - n.choose 2)) := hbad_le
        _ = (2 * N.choose n) * 2 ^ (P.card - n.choose 2) := by ring
        _ < 2 ^ (n.choose 2) * 2 ^ (P.card - n.choose 2) :=
          Nat.mul_lt_mul_of_pos_right hbound hpos
        _ = 2 ^ P.card := hpow
    have hex : ∃ S ∈ P.powerset, S ∉ bad := by
      by_contra hall
      push Not at hall
      have hle : P.powerset.card ≤ bad.card := Finset.card_le_card (fun S hS => hall S hS)
      omega
    rcases hex with ⟨S, hS_pow, hS_not_bad⟩
    apply c4_lt_diagonalGraphRamsey_of_exists _ N
    refine ⟨c4_graphOfPairs N S, ?_, ?_⟩
    · intro hcopy
      rcases hcopy with ⟨⟨f, hinj⟩⟩
      let A : Finset (Fin N) := Finset.univ.image f
      have hA_mem : A ∈ (Finset.univ : Finset (Fin N)).powersetCard n := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hQ_sub_S : A.powersetCard 2 ⊆ S := by
        intro e he
        rw [Finset.mem_powersetCard] at he
        rcases Finset.card_eq_two.mp he.2 with ⟨u, v, huv, rfl⟩
        have hu : u ∈ A := he.1 (Finset.mem_insert_self u {v})
        have hv : v ∈ A := he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rw [Finset.mem_image] at hu hv
        rcases hu with ⟨i, _, rfl⟩
        rcases hv with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => huv (congrArg f h)
        have hadj := f.map_rel (show (⊤ : SimpleGraph (Fin n)).Adj i j from hij)
        exact hadj.2
      apply hS_not_bad
      rw [Finset.mem_biUnion]
      refine ⟨A, hA_mem, Finset.mem_union_left _ ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hS_pow, hQ_sub_S⟩
    · intro hcopy
      rcases hcopy with ⟨⟨f, hinj⟩⟩
      let A : Finset (Fin N) := Finset.univ.image f
      have hA_mem : A ∈ (Finset.univ : Finset (Fin N)).powersetCard n := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hQ_disj_S : Disjoint (A.powersetCard 2) S := by
        rw [Finset.disjoint_left]
        intro e he heS
        rw [Finset.mem_powersetCard] at he
        rcases Finset.card_eq_two.mp he.2 with ⟨u, v, huv, rfl⟩
        have hu : u ∈ A := he.1 (Finset.mem_insert_self u {v})
        have hv : v ∈ A := he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rw [Finset.mem_image] at hu hv
        rcases hu with ⟨i, _, rfl⟩
        rcases hv with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => huv (congrArg f h)
        have hadj := f.map_rel (show (⊤ : SimpleGraph (Fin n)).Adj i j from hij)
        exact hadj.2 ⟨huv, heS⟩
      apply hS_not_bad
      rw [Finset.mem_biUnion]
      refine ⟨A, hA_mem, Finset.mem_union_right _ ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hS_pow, hQ_disj_S⟩

lemma c4_erdos_1947_exp_lb (n : ℕ) (hn : 3 ≤ n) :
    2 ^ (n / 2) < (⊤ : SimpleGraph (Fin n)).diagonalGraphRamsey := by
  apply c4_erdos_1947_ramsey_lb
  by_cases h3 : n = 3
  · subst h3; decide
  · have h4 : 4 ≤ n := by omega
    have hfact := c4_two_mul_pow_half_lt_factorial n h4
    have hchoose_mul : n.factorial * (2 ^ (n / 2)).choose n ≤ (2 ^ (n / 2)) ^ n := by
      calc
        n.factorial * (2 ^ (n / 2)).choose n = (2 ^ (n / 2)).descFactorial n := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ (2 ^ (n / 2)) ^ n := Nat.descFactorial_le_pow _ _
    have hexp_le : (n / 2) * n ≤ n / 2 + n.choose 2 := by
      have h2c : 2 * n.choose 2 = n * (n - 1) := by
        have hct := Nat.choose_two_right n
        have hdvd : 2 ∣ n * (n - 1) := by
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (k + k - 1), by ring⟩
          · have hsub : 2 * k + 1 - 1 = 2 * k := by omega
            exact ⟨(2 * k + 1) * k, by rw [hsub]; ring⟩
        rw [hct, Nat.mul_div_cancel' hdvd]
      have hmul : 2 * ((n / 2) * n) ≤ 2 * (n / 2) + n * (n - 1) := by
        have hq : 2 * (n / 2) ≤ n := by omega
        have h1 : 2 * ((n / 2) * n) = (2 * (n / 2)) * n := by ring
        have h2 : (2 * (n / 2)) * n = (2 * (n / 2)) * (n - 1) + 2 * (n / 2) := by
          cases n with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel]
            ring
        have h3 : (2 * (n / 2)) * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right _ hq
        omega
      omega
    have hpow_le : (2 ^ (n / 2)) ^ n ≤ 2 ^ (n / 2) * 2 ^ (n.choose 2) := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) hexp_le
    have hpos : 0 < 2 ^ (n.choose 2) := Nat.pos_of_ne_zero (by positivity)
    have hstrict : n.factorial * (2 * (2 ^ (n / 2)).choose n) < n.factorial * 2 ^ (n.choose 2) := by
      calc
        n.factorial * (2 * (2 ^ (n / 2)).choose n)
            = 2 * (n.factorial * (2 ^ (n / 2)).choose n) := by ring
        _ ≤ 2 * (2 ^ (n / 2)) ^ n := Nat.mul_le_mul_left 2 hchoose_mul
        _ ≤ 2 * (2 ^ (n / 2) * 2 ^ (n.choose 2)) := Nat.mul_le_mul_left 2 hpow_le
        _ = (2 * 2 ^ (n / 2)) * 2 ^ (n.choose 2) := by ring
        _ < n.factorial * 2 ^ (n.choose 2) := Nat.mul_lt_mul_of_pos_right hfact hpos
    exact Nat.lt_of_mul_lt_mul_left hstrict

lemma c4_ramsey_knPlusT_exp_lb (n t : ℕ) (hn : 3 ≤ n) :
    2 ^ (n / 2) < (Erdos545.knPlusTEdges n t).diagonalGraphRamsey :=
  lt_of_lt_of_le (c4_erdos_1947_exp_lb n hn) (c4_ramsey_kn_le_knPlusT n t)

lemma c4_card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> tauto
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact hx2.2 hx1.2

lemma c4_graphRamsey_comm {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.graphRamsey H = H.graphRamsey G := by
  change sInf {N : ℕ | ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ} =
    sInf {N : ℕ | ∀ C : SimpleGraph (Fin N), H.IsContained C ∨ G.IsContained Cᶜ}
  congr 1
  ext N
  constructor <;> intro hN C
  · rcases hN Cᶜ with hG | hH
    · exact Or.inr hG
    · rw [compl_compl] at hH
      exact Or.inl hH
  · rcases hN Cᶜ with hH | hG
    · exact Or.inr hH
    · rw [compl_compl] at hG
      exact Or.inl hG

lemma c4_isContained_splitGraph_succ {V : Type*} {G : SimpleGraph V} {a s : ℕ}
    (v₀ : V) (f : c2_splitGraph a s →g G) (hinj : Function.Injective f)
    (hv : ∀ x, G.Adj v₀ (f x)) :
    (c2_splitGraph (a + 1) s).IsContained G := by
  let g : Fin (a + 1) ⊕ Fin s → V
    | Sum.inl i => if h : i.val < a then f (Sum.inl ⟨i.val, h⟩) else v₀
    | Sum.inr j => f (Sum.inr j)
  have hginj : Function.Injective g := by
    intro u v hEq
    rcases u with i | j <;> rcases v with i' | j'
    · by_cases hi : i.val < a <;> by_cases hi' : i'.val < a
      · dsimp only [g] at hEq
        simp only [hi, hi', dite_true] at hEq
        have hsum : (Sum.inl ⟨i.val, hi⟩ : Fin a ⊕ Fin s) = Sum.inl ⟨i'.val, hi'⟩ := hinj hEq
        have hfin : (⟨i.val, hi⟩ : Fin a) = ⟨i'.val, hi'⟩ := by injection hsum
        exact congrArg Sum.inl (Fin.ext (Fin.mk.inj hfin))
      · dsimp only [g] at hEq
        simp only [hi, hi', dite_true, dite_false] at hEq
        exact absurd hEq.symm (hv (Sum.inl ⟨i.val, hi⟩)).ne
      · dsimp only [g] at hEq
        simp only [hi, hi', dite_true, dite_false] at hEq
        exact absurd hEq (hv (Sum.inl ⟨i'.val, hi'⟩)).ne
      · exact congrArg Sum.inl (Fin.ext (by have := i.isLt; have := i'.isLt; omega))
    · by_cases hi : i.val < a
      · dsimp only [g] at hEq
        simp only [hi, dite_true] at hEq
        have hsum : (Sum.inl ⟨i.val, hi⟩ : Fin a ⊕ Fin s) = Sum.inr j' := hinj hEq
        cases hsum
      · dsimp only [g] at hEq
        simp only [hi, dite_false] at hEq
        exact absurd hEq (hv (Sum.inr j')).ne
    · by_cases hi' : i'.val < a
      · dsimp only [g] at hEq
        simp only [hi', dite_true] at hEq
        have hsum : (Sum.inr j : Fin a ⊕ Fin s) = Sum.inl ⟨i'.val, hi'⟩ := hinj hEq
        cases hsum
      · dsimp only [g] at hEq
        simp only [hi', dite_false] at hEq
        exact absurd hEq.symm (hv (Sum.inr j)).ne
    · dsimp only [g] at hEq
      have hsum : (Sum.inr j : Fin a ⊕ Fin s) = Sum.inr j' := hinj hEq
      have hfin : j = j' := by injection hsum
      exact congrArg Sum.inr hfin
  refine ⟨⟨⟨g, ?_⟩, hginj⟩⟩
  intro u v huv
  rcases u with i | j <;> rcases v with i' | j'
  · by_cases hi : i.val < a <;> by_cases hi' : i'.val < a
    · dsimp only [g]
      simp only [hi, hi', dite_true]
      apply f.map_rel
      refine ⟨?_, by simp only [Sum.isRight_inl, Bool.false_eq_true, and_self, not_false_eq_true]⟩
      intro hEq
      apply huv.1
      have hfin : (⟨i.val, hi⟩ : Fin a) = ⟨i'.val, hi'⟩ := by injection hEq
      exact congrArg Sum.inl (Fin.ext (Fin.mk.inj hfin))
    · dsimp only [g]
      simp only [hi, hi', dite_true, dite_false]
      exact (hv (Sum.inl ⟨i.val, hi⟩)).symm
    · dsimp only [g]
      simp only [hi, hi', dite_true, dite_false]
      exact hv (Sum.inl ⟨i'.val, hi'⟩)
    · exfalso
      apply huv.1
      exact congrArg Sum.inl (Fin.ext (by have := i.isLt; have := i'.isLt; omega))
  · by_cases hi : i.val < a
    · dsimp only [g]
      simp only [hi, dite_true]
      apply f.map_rel
      exact ⟨Sum.inl_ne_inr, by simp only [Sum.isRight_inl, Bool.false_eq_true, false_and, not_false_eq_true]⟩
    · dsimp only [g]
      simp only [hi, dite_false]
      exact hv (Sum.inr j')
  · by_cases hi' : i'.val < a
    · dsimp only [g]
      simp only [hi', dite_true]
      apply f.map_rel
      exact ⟨Sum.inr_ne_inl, by simp only [Sum.isRight_inl, Bool.false_eq_true, and_false, not_false_eq_true]⟩
    · dsimp only [g]
      simp only [hi', dite_false]
      exact (hv (Sum.inr j)).symm
  · exfalso
    exact huv.2 ⟨rfl, rfl⟩

lemma c4_graphRamsey_splitGraph_le (s : ℕ) :
    ∀ n a b : ℕ, a + b = n →
      (c2_splitGraph a s).graphRamsey (c2_splitGraph b s) ≤ (s + 1) * 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    subst ha
    apply c2_graphRamsey_le_of_forall
    intro C
    exact Or.inl (c2_isContained_splitGraph_zero s _ (by omega) C)
  | succ n ih =>
    intro a b hab
    cases a with
    | zero =>
      apply c2_graphRamsey_le_of_forall
      intro C
      have hle : s ≤ (s + 1) * 2 ^ (n + 1) := by
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      exact Or.inl (c2_isContained_splitGraph_zero s _ hle C)
    | succ a =>
      cases b with
      | zero =>
        apply c2_graphRamsey_le_of_forall
        intro C
        have hle : s ≤ (s + 1) * 2 ^ (n + 1) := by
          have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
          nlinarith
        exact Or.inr (c2_isContained_splitGraph_zero s _ hle Cᶜ)
      | succ b =>
        apply c2_graphRamsey_le_of_forall
        intro C
        classical
        let N := (s + 1) * 2 ^ (n + 1)
        let M := (s + 1) * 2 ^ n
        have hN : N = M + M := by
          dsimp only [N, M]
          rw [pow_succ]
          ring
        have hM_pos : 0 < M := by
          dsimp only [M]
          have : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
          nlinarith
        have hN_pos : 0 < N := by omega
        let v₀ : Fin N := ⟨0, hN_pos⟩
        let rest : Finset (Fin N) := Finset.univ.erase v₀
        let red : Finset (Fin N) := rest.filter (fun w => C.Adj v₀ w)
        let blue : Finset (Fin N) := rest.filter (fun w => ¬ C.Adj v₀ w)
        have hrest_card : rest.card = N - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
        have hsum : red.card + blue.card = rest.card :=
          c4_card_filter_add_not rest (fun w => C.Adj v₀ w)
        by_cases hred : M ≤ red.card
        · have hsub : ∃ e : Fin M ↪ Fin N, ∀ i, e i ∈ red := by
            let equiv := red.equivFin
            refine ⟨⟨fun i => (equiv.symm ⟨i.val, lt_of_lt_of_le i.isLt hred⟩).val, ?_⟩, ?_⟩
            · intro i j hij
              have hsubeq : equiv.symm ⟨i.val, lt_of_lt_of_le i.isLt hred⟩ =
                  equiv.symm ⟨j.val, lt_of_lt_of_le j.isLt hred⟩ := Subtype.ext hij
              have hfin := equiv.symm.injective hsubeq
              exact Fin.ext (Fin.mk.inj hfin)
            · intro i
              exact (equiv.symm ⟨i.val, lt_of_lt_of_le i.isLt hred⟩).property
          rcases hsub with ⟨e, he⟩
          have hih := ih a (b + 1) (by omega)
          have hne := c2_ramsey_nonempty (c2_splitGraph a s) (c2_splitGraph (b + 1) s)
          have hmem : ∀ D : SimpleGraph (Fin ((c2_splitGraph a s).graphRamsey (c2_splitGraph (b + 1) s))),
              (c2_splitGraph a s).IsContained D ∨ (c2_splitGraph (b + 1) s).IsContained Dᶜ := by
            change ∀ D : SimpleGraph (Fin (sInf _)), _
            exact Nat.sInf_mem hne
          let emb : Fin ((c2_splitGraph a s).graphRamsey (c2_splitGraph (b + 1) s)) ↪ Fin N :=
            ⟨fun i => e ⟨i.val, lt_of_lt_of_le i.isLt hih⟩,
             fun _ _ hij => Fin.ext (Fin.mk.inj (e.injective hij))⟩
          rcases hmem (C.comap emb) with ⟨⟨f, hinj⟩⟩ | ⟨⟨f, hinj⟩⟩
          · left
            let f' : c2_splitGraph a s →g C :=
              ⟨fun x => emb (f x), fun {u v} huv => f.map_rel huv⟩
            exact c4_isContained_splitGraph_succ v₀ f' (emb.injective.comp hinj) (fun x =>
              (Finset.mem_filter.mp (he ⟨(f x).val, lt_of_lt_of_le (f x).isLt hih⟩)).2)
          · right
            refine ⟨⟨⟨fun x => emb (f x), fun {u v} huv => ?_⟩, emb.injective.comp hinj⟩⟩
            have h' := f.map_rel huv
            exact ⟨fun hEq => h'.1 (emb.injective hEq), h'.2⟩
        · have hblue : M ≤ blue.card := by omega
          have hsub : ∃ e : Fin M ↪ Fin N, ∀ i, e i ∈ blue := by
            let equiv := blue.equivFin
            refine ⟨⟨fun i => (equiv.symm ⟨i.val, lt_of_lt_of_le i.isLt hblue⟩).val, ?_⟩, ?_⟩
            · intro i j hij
              have hsubeq : equiv.symm ⟨i.val, lt_of_lt_of_le i.isLt hblue⟩ =
                  equiv.symm ⟨j.val, lt_of_lt_of_le j.isLt hblue⟩ := Subtype.ext hij
              have hfin := equiv.symm.injective hsubeq
              exact Fin.ext (Fin.mk.inj hfin)
            · intro i
              exact (equiv.symm ⟨i.val, lt_of_lt_of_le i.isLt hblue⟩).property
          rcases hsub with ⟨e, he⟩
          have hih := ih (a + 1) b (by omega)
          have hne := c2_ramsey_nonempty (c2_splitGraph (a + 1) s) (c2_splitGraph b s)
          have hmem : ∀ D : SimpleGraph (Fin ((c2_splitGraph (a + 1) s).graphRamsey (c2_splitGraph b s))),
              (c2_splitGraph (a + 1) s).IsContained D ∨ (c2_splitGraph b s).IsContained Dᶜ := by
            change ∀ D : SimpleGraph (Fin (sInf _)), _
            exact Nat.sInf_mem hne
          let emb : Fin ((c2_splitGraph (a + 1) s).graphRamsey (c2_splitGraph b s)) ↪ Fin N :=
            ⟨fun i => e ⟨i.val, lt_of_lt_of_le i.isLt hih⟩,
             fun _ _ hij => Fin.ext (Fin.mk.inj (e.injective hij))⟩
          rcases hmem (C.comap emb) with ⟨⟨f, hinj⟩⟩ | ⟨⟨f, hinj⟩⟩
          · left
            exact ⟨⟨⟨fun x => emb (f x), fun {u v} huv => f.map_rel huv⟩, emb.injective.comp hinj⟩⟩
          · right
            let f' : c2_splitGraph b s →g Cᶜ :=
              ⟨fun x => emb (f x), fun {u v} huv => by
                have h' := f.map_rel huv
                exact ⟨fun hEq => h'.1 (emb.injective hEq), h'.2⟩⟩
            exact c4_isContained_splitGraph_succ v₀ f' (emb.injective.comp hinj) (fun x => by
              have hmem_b := Finset.mem_filter.mp (he ⟨(f x).val, lt_of_lt_of_le (f x).isLt hih⟩)
              have hne_v : v₀ ≠ emb (f x) := (Finset.mem_erase.mp hmem_b.1).1.symm
              exact ⟨hne_v, hmem_b.2⟩)

lemma c4_diagonalGraphRamsey_splitGraph_le (k s : ℕ) :
    (c2_splitGraph k s).diagonalGraphRamsey ≤ (s + 1) * 4 ^ k := by
  have h := c4_graphRamsey_splitGraph_le s (k + k) k k rfl
  have hpow : 2 ^ (k + k) = 4 ^ k := by
    rw [← two_mul, pow_mul]
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4]
  simpa only [SimpleGraph.diagonalGraphRamsey, hpow] using h

lemma c4_isContained_splitGraph_of_vertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hcov : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    G.IsContained (c2_splitGraph S.card (Fintype.card V - S.card)) := by
  let T : Finset V := Finset.univ \ S
  have hTcard : T.card = Fintype.card V - S.card := by
    dsimp only [T]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
  let eS := S.equivFin
  let eT := T.equivFin
  let f : V → Fin S.card ⊕ Fin (Fintype.card V - S.card) := fun v =>
    if h : v ∈ S then
      Sum.inl (eS ⟨v, h⟩)
    else
      Sum.inr ((eT ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩⟩).cast hTcard)
  have hinj : Function.Injective f := by
    intro u v hEq
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · dsimp only [f] at hEq
      simp only [hu, hv, dite_true] at hEq
      have hfin : eS ⟨u, hu⟩ = eS ⟨v, hv⟩ := by injection hEq
      exact congrArg Subtype.val (eS.injective hfin)
    · dsimp only [f] at hEq
      simp only [hu, hv, dite_true, dite_false] at hEq
      cases hEq
    · dsimp only [f] at hEq
      simp only [hu, hv, dite_true, dite_false] at hEq
      cases hEq
    · dsimp only [f] at hEq
      simp only [hu, hv, dite_false] at hEq
      have hcast : (eT ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).cast hTcard =
          (eT ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).cast hTcard := by
        injection hEq
      have hval : ((eT ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).cast hTcard).val =
          ((eT ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).cast hTcard).val :=
        congrArg Fin.val hcast
      have heqT : eT ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩ =
          eT ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩ :=
        Fin.ext hval
      exact congrArg Subtype.val (eT.injective heqT)
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro u v huv
  refine ⟨fun hEq => huv.ne (hinj hEq), ?_⟩
  intro hboth
  rcases hcov u v huv with hu | hv
  · dsimp only [f] at hboth
    simp only [hu, dite_true, Sum.isRight_inl] at hboth
    exact Bool.false_ne_true hboth.1
  · dsimp only [f] at hboth
    simp only [hv, dite_true, Sum.isRight_inl] at hboth
    exact Bool.false_ne_true hboth.2

lemma c4_ramsey_le_of_vertexCover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hcov : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    G.diagonalGraphRamsey ≤ (Fintype.card V - S.card + 1) * 4 ^ S.card :=
  (c2_diagonalGraphRamsey_mono (c4_isContained_splitGraph_of_vertexCover G S hcov)).trans
    (c4_diagonalGraphRamsey_splitGraph_le S.card (Fintype.card V - S.card))

lemma c4_ramsey_le_four_pow_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.diagonalGraphRamsey ≤ 4 ^ Fintype.card V := by
  have h := (c2_diagonalGraphRamsey_mono (c2_isContained_splitGraph_full G)).trans
    (c4_diagonalGraphRamsey_splitGraph_le (Fintype.card V) 0)
  simpa only [zero_add, one_mul] using h

lemma c4_exists_min_degree_subset {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) :
    ∀ k : ℕ, ∀ s : Finset V, s.card = k →
      2 * d * s.card < ∑ v ∈ s, (s.filter (H.Adj v)).card →
      ∃ U : Finset V, U ⊆ s ∧ U.Nonempty ∧ ∀ u ∈ U, d < (U.filter (H.Adj u)).card := by
  intro k
  induction k with
  | zero =>
    intro s hs hsum
    rw [Finset.card_eq_zero.mp hs] at hsum
    simp only [Finset.card_empty, mul_zero, Finset.sum_empty, lt_self_iff_false] at hsum
  | succ k ih =>
    intro s hs hsum
    by_cases hall : ∀ u ∈ s, d < (s.filter (H.Adj u)).card
    · refine ⟨s, Finset.Subset.refl s, ?_, hall⟩
      exact Finset.card_pos.mp (by omega)
    · push Not at hall
      rcases hall with ⟨u, hu, hdu⟩
      let s' : Finset V := s.erase u
      have hs'_card : s'.card = k := by
        dsimp only [s']
        rw [Finset.card_erase_of_mem hu, hs]
        omega
      have hloss : ∑ v ∈ s', (s'.filter (H.Adj v)).card + 2 * (s.filter (H.Adj u)).card =
          ∑ v ∈ s, (s.filter (H.Adj v)).card := by
        have hsplit : (s.filter (H.Adj u)).card + ∑ v ∈ s', (s.filter (H.Adj v)).card =
            ∑ v ∈ s, (s.filter (H.Adj v)).card :=
          Finset.add_sum_erase s (fun v => (s.filter (H.Adj v)).card) hu
        have hdiff : ∑ v ∈ s', (s.filter (H.Adj v)).card =
            ∑ v ∈ s', (s'.filter (H.Adj v)).card + (s.filter (H.Adj u)).card := by
          have hterm : ∀ v ∈ s', (s.filter (H.Adj v)).card =
              (s'.filter (H.Adj v)).card + if H.Adj u v then 1 else 0 := by
            intro v _
            have herase : s'.filter (H.Adj v) = (s.filter (H.Adj v)).erase u := by
              ext w
              simp only [s', Finset.mem_filter, Finset.mem_erase]
              tauto
            rw [herase]
            by_cases hadj : H.Adj u v
            · have hmem : u ∈ s.filter (H.Adj v) := Finset.mem_filter.mpr ⟨hu, hadj.symm⟩
              have hpos : 0 < (s.filter (H.Adj v)).card := Finset.card_pos.mpr ⟨u, hmem⟩
              rw [Finset.card_erase_of_mem hmem]
              simp only [hadj, ite_true]
              omega
            · have hnmem : u ∉ s.filter (H.Adj v) := fun h => hadj (Finset.mem_filter.mp h).2.symm
              rw [Finset.erase_eq_of_notMem hnmem]
              simp only [hadj, ite_false, add_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
          have hfeq : s'.filter (H.Adj u) = s.filter (H.Adj u) := by
            ext w
            simp only [s', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hw⟩, h⟩; exact ⟨hw, h⟩
            · rintro ⟨hw, h⟩; exact ⟨⟨fun hEq => (hEq ▸ h).ne rfl, hw⟩, h⟩
          rw [hfeq]
        omega
      have hmul_eq : 2 * d * s.card = 2 * d * s'.card + 2 * d := by
        rw [hs, hs'_card]
        ring
      have hsum' : 2 * d * s'.card < ∑ v ∈ s', (s'.filter (H.Adj v)).card := by omega
      rcases ih s' hs'_card hsum' with ⟨U, hUsub, hUne, hUdeg⟩
      exact ⟨U, hUsub.trans (Finset.erase_subset u s), hUne, hUdeg⟩

def c4_isOneDegenerate {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ e : Fin (Fintype.card V) ≃ V,
    ∀ i j₁ j₂ : Fin (Fintype.card V),
      j₁ < i → j₂ < i → G.Adj (e j₁) (e i) → G.Adj (e j₂) (e i) → j₁ = j₂

lemma c4_four_mul_quad_le_pow_half : ∀ n : ℕ, 26 ≤ n → 4 * (n * (n + 1)) ≤ 2 ^ (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h26 : n = 26
    · subst h26; decide
    · by_cases h27 : n = 27
      · subst h27; decide
      · have hge28 : 28 ≤ n := by omega
        have hk : 26 ≤ n - 2 := by omega
        have hih := ih (n - 2) (by omega) hk
        have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        have hstep : 4 * (n * (n + 1)) ≤ 4 * ((n - 2) * (n - 2 + 1)) * 2 := by
          have hn_eq : n = (n - 2) + 2 := by omega
          set k := n - 2
          rw [hn_eq]
          nlinarith
        omega

lemma c4_quad_le_pow_quarter : ∀ n : ℕ, 48 ≤ n → n * (n + 1) ≤ 2 ^ (n / 4) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < 52
    · interval_cases n <;> decide
    · have hk : 48 ≤ n - 4 := by omega
      have hih := ih (n - 4) (by omega) hk
      have hdiv : n / 4 = (n - 4) / 4 + 1 := by omega
      rw [hdiv, pow_succ]
      have hstep : n * (n + 1) ≤ (n - 4) * (n - 4 + 1) * 2 := by
        have hn_eq : n = (n - 4) + 4 := by omega
        set k := n - 4
        rw [hn_eq]
        nlinarith
      omega

lemma c4_erdos545_of_small_vertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (n t m : ℕ) (hn : 48 ≤ n) (ht : t < n) (hm : m = n.choose 2 + t)
    (hdeg : ∀ v, 0 < G.degree v) (hedge : G.edgeSet.ncard = m)
    (S : Finset V) (hS : S.card ≤ n / 8) (hcov : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    G.diagonalGraphRamsey ≤ (Erdos545.knPlusTEdges n t).diagonalGraphRamsey := by
  have h1 := c4_ramsey_le_of_vertexCover G S hcov
  have h2 := c1_card_le_two_mul_edges G hdeg
  have h3 := (c1_m_bounds n t m ht hm).2
  have h4 := c4_quad_le_pow_quarter n hn
  have h5 := c4_ramsey_knPlusT_exp_lb n t (by omega)
  have hcard : Fintype.card V - S.card + 1 ≤ n * (n + 1) := by
    have hmul : 2 * m < n * (n + 1) := by nlinarith
    omega
  have hpow4 : 4 ^ S.card ≤ 2 ^ (n / 4) := by
    have heq : 4 ^ S.card = 2 ^ (2 * S.card) := by
      rw [pow_mul]
      have h4' : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h4']
    rw [heq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : (Fintype.card V - S.card + 1) * 4 ^ S.card ≤ 2 ^ (n / 2) := by
    calc
      (Fintype.card V - S.card + 1) * 4 ^ S.card
          ≤ 2 ^ (n / 4) * 2 ^ (n / 4) := Nat.mul_le_mul (hcard.trans h4) hpow4
      _ = 2 ^ (n / 4 + n / 4) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma c4_target_of_reduced_gap
    (h_gap : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (n t : ℕ), t < n → m = n.choose 2 + t →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, 0 < G.degree v) →
        G.edgeSet.ncard = m →
        n + 1 ≤ Fintype.card V →
        (Fintype.card V = n + 1 → ∀ v, t < G.degree v) →
        SimpleGraph.diagonalGraphRamsey G ≤
          SimpleGraph.diagonalGraphRamsey (Erdos545.knPlusTEdges n t)) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ (n t : ℕ), t < n → m = n.choose 2 + t →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, 0 < G.degree v) →
        G.edgeSet.ncard = m →
        SimpleGraph.diagonalGraphRamsey G ≤
          SimpleGraph.diagonalGraphRamsey (Erdos545.knPlusTEdges n t) := by
  rw [Filter.eventually_atTop]
  rcases h_gap with ⟨M, hM⟩
  refine ⟨M, fun m hm n t ht hm_eq V _ G _ hdeg hedge => ?_⟩
  by_cases hle : Fintype.card V ≤ n
  · exact c2_ramsey_le_knPlusTEdges_of_card_le G n t hle
  · have hge : n + 1 ≤ Fintype.card V := by omega
    by_cases heq : Fintype.card V = n + 1
    · by_cases hall : ∀ v : V, t < G.degree v
      · exact hM m hm n t ht hm_eq V G hdeg hedge hge (fun _ => hall)
      · push_neg at hall
        rcases hall with ⟨v₀, hv₀⟩
        exact c2_ramsey_le_knPlusTEdges_of_card_eq_succ_and_deg_le G n t heq v₀ hv₀
    · exact hM m hm n t ht hm_eq V G hdeg hedge hge (fun h => absurd h heq)

def c4_joinTop (k : ℕ) {W : Type*} (F : SimpleGraph W) : SimpleGraph (Fin k ⊕ W) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr x, Sum.inr y => F.Adj x y
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h.symm
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u
    · exact h rfl
    · exact h.ne rfl⟩

lemma c4_isContained_joinTop_zero {W : Type*} (F : SimpleGraph W) :
    (c4_joinTop 0 F).IsContained F := by
  let g : Fin 0 ⊕ W → W
    | Sum.inl i => Fin.elim0 i
    | Sum.inr x => x
  have hg_inj : Function.Injective g := by
    intro u v hEq
    rcases u with i | x <;> rcases v with j | y
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    · exact congrArg Sum.inr hEq
  refine ⟨⟨⟨g, ?_⟩, hg_inj⟩⟩
  intro u v huv
  rcases u with i | x <;> rcases v with j | y
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · exact Fin.elim0 j
  · exact huv

lemma c4_isContained_joinTop_succ {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W} {a : ℕ}
    (v₀ : V) (f : c4_joinTop a F →g G) (hinj : Function.Injective f)
    (hv : ∀ x, G.Adj v₀ (f x)) :
    (c4_joinTop (a + 1) F).IsContained G := by
  let g : Fin (a + 1) ⊕ W → V
    | Sum.inl i => if h : i.val < a then f (Sum.inl ⟨i.val, h⟩) else v₀
    | Sum.inr w => f (Sum.inr w)
  have hg_inj : Function.Injective g := by
    intro u v hEq
    rcases u with i | x <;> rcases v with i' | y
    · by_cases hi : i.val < a <;> by_cases hi' : i'.val < a
      · dsimp only [g] at hEq
        simp only [hi, hi', dite_true] at hEq
        have hsum : (Sum.inl ⟨i.val, hi⟩ : Fin a ⊕ W) = Sum.inl ⟨i'.val, hi'⟩ := hinj hEq
        have hfin : (⟨i.val, hi⟩ : Fin a) = ⟨i'.val, hi'⟩ := by injection hsum
        exact congrArg Sum.inl (Fin.ext (congrArg (fun z : Fin a => z.val) hfin))
      · dsimp only [g] at hEq
        simp only [hi, hi', dite_true, dite_false] at hEq
        exact absurd hEq.symm (hv (Sum.inl ⟨i.val, hi⟩)).ne
      · dsimp only [g] at hEq
        simp only [hi, hi', dite_true, dite_false] at hEq
        exact absurd hEq (hv (Sum.inl ⟨i'.val, hi'⟩)).ne
      · have := i.isLt
        have := i'.isLt
        exact congrArg Sum.inl (Fin.ext (by omega))
    · by_cases hi : i.val < a
      · dsimp only [g] at hEq
        simp only [hi, dite_true] at hEq
        have hsum : (Sum.inl ⟨i.val, hi⟩ : Fin a ⊕ W) = Sum.inr y := hinj hEq
        cases hsum
      · dsimp only [g] at hEq
        simp only [hi, dite_false] at hEq
        exact absurd hEq (hv (Sum.inr y)).ne
    · by_cases hi' : i'.val < a
      · dsimp only [g] at hEq
        simp only [hi', dite_true] at hEq
        have hsum : (Sum.inr x : Fin a ⊕ W) = Sum.inl ⟨i'.val, hi'⟩ := hinj hEq
        cases hsum
      · dsimp only [g] at hEq
        simp only [hi', dite_false] at hEq
        exact absurd hEq.symm (hv (Sum.inr x)).ne
    · dsimp only [g] at hEq
      have hsum : (Sum.inr x : Fin a ⊕ W) = Sum.inr y := hinj hEq
      have hw : x = y := by injection hsum
      exact congrArg Sum.inr hw
  refine ⟨⟨⟨g, ?_⟩, hg_inj⟩⟩
  intro u v huv
  rcases u with i | x <;> rcases v with i' | y
  · by_cases hi : i.val < a <;> by_cases hi' : i'.val < a
    · dsimp only [g]
      simp only [hi, hi', dite_true]
      apply f.map_rel
      intro hEq
      exact huv (Fin.ext (congrArg (fun z : Fin a => z.val) hEq))
    · dsimp only [g]
      simp only [hi, hi', dite_true, dite_false]
      exact (hv (Sum.inl ⟨i.val, hi⟩)).symm
    · dsimp only [g]
      simp only [hi, hi', dite_true, dite_false]
      exact hv (Sum.inl ⟨i'.val, hi'⟩)
    · exfalso
      have := i.isLt
      have := i'.isLt
      exact huv (Fin.ext (by omega))
  · by_cases hi : i.val < a
    · dsimp only [g]
      simp only [hi, dite_true]
      exact f.map_rel (show (c4_joinTop a F).Adj (Sum.inl ⟨i.val, hi⟩) (Sum.inr y) from trivial)
    · dsimp only [g]
      simp only [hi, dite_false]
      exact hv (Sum.inr y)
  · by_cases hi' : i'.val < a
    · dsimp only [g]
      simp only [hi', dite_true]
      exact f.map_rel (show (c4_joinTop a F).Adj (Sum.inr x) (Sum.inl ⟨i'.val, hi'⟩) from trivial)
    · dsimp only [g]
      simp only [hi', dite_false]
      exact (hv (Sum.inr x)).symm
  · dsimp only [g]
    exact f.map_rel (show (c4_joinTop a F).Adj (Sum.inr x) (Sum.inr y) from huv)

lemma c4_isContained_H21_of_cherry {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    (Erdos545.knPlusTEdges 2 1).IsContained G := by
  have hab' : a ≠ b := hab.ne
  have hac' : a ≠ c := hac.ne
  let f : Option (Fin 2) → V
    | some ⟨0, _⟩ => a
    | some ⟨1, _⟩ => b
    | none => c
  have hfinj : Function.Injective f := by
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some j =>
        fin_cases j
        · exact absurd huv hac'.symm
        · exact absurd huv hbc.symm
    | some i =>
      cases v with
      | none =>
        fin_cases i
        · exact absurd huv hac'
        · exact absurd huv hbc
      | some j =>
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd huv hab'
        · exact absurd huv hab'.symm
        · rfl
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro u v huv
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv.ne
    | some j =>
      fin_cases j
      · exact hac.symm
      · exfalso
        dsimp only [Erdos545.knPlusTEdges] at huv
        omega
  | some i =>
    cases v with
    | none =>
      fin_cases i
      · exact hac
      · exfalso
        dsimp only [Erdos545.knPlusTEdges] at huv
        omega
    | some j =>
      fin_cases i <;> fin_cases j
      · exact absurd rfl huv.ne
      · exact hab
      · exact hab.symm
      · exact absurd rfl huv.ne

lemma c4_ramsey_H21_le_three :
    (Erdos545.knPlusTEdges 2 1).diagonalGraphRamsey ≤ 3 := by
  apply c2_graphRamsey_le_of_forall
  intro C
  by_cases h01 : C.Adj 0 1 <;> by_cases h02 : C.Adj 0 2 <;> by_cases h12 : C.Adj 1 2
  · exact Or.inl (c4_isContained_H21_of_cherry h01 h02 (by decide))
  · exact Or.inl (c4_isContained_H21_of_cherry h01 h02 (by decide))
  · exact Or.inl (c4_isContained_H21_of_cherry h01.symm h12 (by decide))
  · exact Or.inr (c4_isContained_H21_of_cherry ⟨by decide, fun h => h02 h.symm⟩ ⟨by decide, fun h => h12 h.symm⟩ (by decide))
  · exact Or.inl (c4_isContained_H21_of_cherry h02.symm h12.symm (by decide))
  · exact Or.inr (c4_isContained_H21_of_cherry ⟨by decide, fun h => h01 h.symm⟩ ⟨by decide, h12⟩ (by decide))
  · exact Or.inr (c4_isContained_H21_of_cherry ⟨by decide, h01⟩ ⟨by decide, h02⟩ (by decide))
  · exact Or.inr (c4_isContained_H21_of_cherry ⟨by decide, h01⟩ ⟨by decide, h02⟩ (by decide))

lemma c4_counterexample_m2 :
    (Erdos545.knPlusTEdges 2 1).diagonalGraphRamsey < (c3_matching 2).diagonalGraphRamsey := by
  have h1 := c4_ramsey_H21_le_three
  have h2 := c4_card_le_diagonalGraphRamsey (c3_matching 2)
  rw [Fintype.card_fin] at h2
  omega

def c4_joinGraph {W : Type*} (k : ℕ) (F : SimpleGraph W) : SimpleGraph (Fin k ⊕ W) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr x, Sum.inr y => F.Adj x y
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h.symm
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl i => exact h rfl
    | inr x => exact h.ne rfl⟩

lemma c4_isContained_joinGraph_zero {W V : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (h : F.IsContained G) :
    (c4_joinGraph 0 F).IsContained G := by
  rcases h with ⟨⟨f, hinj⟩⟩
  let g : Fin 0 ⊕ W → V
    | Sum.inl i => Fin.elim0 i
    | Sum.inr x => f x
  have hginj : Function.Injective g := by
    intro u v hEq
    cases u with
    | inl i => exact Fin.elim0 i
    | inr x =>
      cases v with
      | inl j => exact Fin.elim0 j
      | inr y => exact congrArg Sum.inr (hinj hEq)
  refine ⟨⟨⟨g, ?_⟩, hginj⟩⟩
  intro u v huv
  cases u with
  | inl i => exact Fin.elim0 i
  | inr x =>
    cases v with
    | inl j => exact Fin.elim0 j
    | inr y => exact f.map_rel huv

lemma c4_isContained_joinGraph_succ {W V : Type*} {F : SimpleGraph W} {G : SimpleGraph V} {a : ℕ}
    (v₀ : V) (f : c4_joinGraph a F →g G) (hinj : Function.Injective f)
    (hv : ∀ x, G.Adj v₀ (f x)) :
    (c4_joinGraph (a + 1) F).IsContained G := by
  let g : Fin (a + 1) ⊕ W → V
    | Sum.inl i => if h : i.val < a then f (Sum.inl ⟨i.val, h⟩) else v₀
    | Sum.inr j => f (Sum.inr j)
  have hginj : Function.Injective g := by
    intro u v hEq
    rcases u with i | j <;> rcases v with i' | j'
    · by_cases hi : i.val < a <;> by_cases hi' : i'.val < a
      · dsimp only [g] at hEq
        simp only [hi, hi', dite_true] at hEq
        have hsum : (Sum.inl ⟨i.val, hi⟩ : Fin a ⊕ W) = Sum.inl ⟨i'.val, hi'⟩ := hinj hEq
        have hfin : (⟨i.val, hi⟩ : Fin a) = ⟨i'.val, hi'⟩ := by injection hsum
        exact congrArg Sum.inl (Fin.ext (Fin.mk.inj hfin))
      · dsimp only [g] at hEq
        simp only [hi, hi', dite_true, dite_false] at hEq
        exact absurd hEq.symm (hv (Sum.inl ⟨i.val, hi⟩)).ne
      · dsimp only [g] at hEq
        simp only [hi, hi', dite_true, dite_false] at hEq
        exact absurd hEq (hv (Sum.inl ⟨i'.val, hi'⟩)).ne
      · exact congrArg Sum.inl (Fin.ext (by have := i.isLt; have := i'.isLt; omega))
    · by_cases hi : i.val < a
      · dsimp only [g] at hEq
        simp only [hi, dite_true] at hEq
        have hsum : (Sum.inl ⟨i.val, hi⟩ : Fin a ⊕ W) = Sum.inr j' := hinj hEq
        cases hsum
      · dsimp only [g] at hEq
        simp only [hi, dite_false] at hEq
        exact absurd hEq (hv (Sum.inr j')).ne
    · by_cases hi' : i'.val < a
      · dsimp only [g] at hEq
        simp only [hi', dite_true] at hEq
        have hsum : (Sum.inr j : Fin a ⊕ W) = Sum.inl ⟨i'.val, hi'⟩ := hinj hEq
        cases hsum
      · dsimp only [g] at hEq
        simp only [hi', dite_false] at hEq
        exact absurd hEq.symm (hv (Sum.inr j)).ne
    · dsimp only [g] at hEq
      have hsum : (Sum.inr j : Fin a ⊕ W) = Sum.inr j' := hinj hEq
      have hfin : j = j' := by injection hsum
      exact congrArg Sum.inr hfin
  refine ⟨⟨⟨g, ?_⟩, hginj⟩⟩
  intro u v huv
  rcases u with i | j <;> rcases v with i' | j'
  · by_cases hi : i.val < a <;> by_cases hi' : i'.val < a
    · dsimp only [g]
      simp only [hi, hi', dite_true]
      apply f.map_rel
      intro hEq
      apply huv
      exact Fin.ext (Fin.mk.inj hEq)
    · dsimp only [g]
      simp only [hi, hi', dite_true, dite_false]
      exact (hv (Sum.inl ⟨i.val, hi⟩)).symm
    · dsimp only [g]
      simp only [hi, hi', dite_true, dite_false]
      exact hv (Sum.inl ⟨i'.val, hi'⟩)
    · exfalso
      apply huv
      exact Fin.ext (by have := i.isLt; have := i'.isLt; omega)
  · by_cases hi : i.val < a
    · dsimp only [g]
      simp only [hi, dite_true]
      exact f.map_rel (show (c4_joinGraph a F).Adj (Sum.inl ⟨i.val, hi⟩) (Sum.inr j') from trivial)
    · dsimp only [g]
      simp only [hi, dite_false]
      exact hv (Sum.inr j')
  · by_cases hi' : i'.val < a
    · dsimp only [g]
      simp only [hi', dite_true]
      exact f.map_rel (show (c4_joinGraph a F).Adj (Sum.inr j) (Sum.inl ⟨i'.val, hi'⟩) from trivial)
    · dsimp only [g]
      simp only [hi', dite_false]
      exact (hv (Sum.inr j)).symm
  · dsimp only [g]
    exact f.map_rel huv

lemma c4_isContained_joinGraph_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    G.IsContained (c4_joinGraph S.card (G.induce {v : V | v ∉ S})) := by
  let eS := S.equivFin
  let f : V → Fin S.card ⊕ {v : V // v ∉ S} := fun v =>
    if h : v ∈ S then
      Sum.inl (eS ⟨v, h⟩)
    else
      Sum.inr ⟨v, h⟩
  have hfinj : Function.Injective f := by
    intro u v hEq
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · dsimp only [f] at hEq
      simp only [hu, hv, dite_true] at hEq
      have hfin : eS ⟨u, hu⟩ = eS ⟨v, hv⟩ := by injection hEq
      exact congrArg Subtype.val (eS.injective hfin)
    · dsimp only [f] at hEq
      simp only [hu, hv, dite_true, dite_false] at hEq
      cases hEq
    · dsimp only [f] at hEq
      simp only [hu, hv, dite_true, dite_false] at hEq
      cases hEq
    · dsimp only [f] at hEq
      simp only [hu, hv, dite_false] at hEq
      have hsub : (⟨u, hu⟩ : {v : V // v ∉ S}) = ⟨v, hv⟩ := by injection hEq
      exact congrArg Subtype.val hsub
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro u v huv
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · dsimp only [f]
    simp only [hu, hv, dite_true]
    intro hEq
    exact huv.ne (congrArg Subtype.val (eS.injective hEq))
  · dsimp only [f]
    simp only [hu, hv, dite_true, dite_false]
    trivial
  · dsimp only [f]
    simp only [hu, hv, dite_true, dite_false]
    trivial
  · dsimp only [f]
    simp only [hu, hv, dite_false]
    exact huv
