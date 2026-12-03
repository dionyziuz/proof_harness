import Mathlib

/-!
# Erdős Problem #65 (Part II) — Cycle-Length Reciprocal Sum Bounds & Structural Reductions

Standalone Mathlib-only formalization of **93 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) proving
structural bounds, extremal Moore/C4-free reductions, bipartite subgraph peeling,
BFS-LCA two-branch cycle builders, and Abel-summation reciprocal lower bounds toward
**Erdős Problem #65 (Part II)**:

> Among all graphs $G$ on $n$ vertices with $kn$ edges, is the sum of reciprocals of
> distinct cycle lengths $\sum_{a \in \mathrm{cycleLengths}(G)} 1/a$ minimized by the
> complete bipartite graph $K_{a,b}$ with $a + b = n$ and $ab = kn$?

## Key Verified Results
- **Exact $K_{a,b}$ evaluation** (`c3_completeBipartite_cycleLengths`, `c3_finsum_cycleLengths_eq_sum`):
  exact characterization of $\mathrm{cycleLengths}(K_{a,b}) = \{2j : 2 \le j \le \min(a,b)\}$.
- **Extremal $C_4$-free & Girth-5 Moore bounds** (`c6_c4_free_edge_sq_bound`, `c6_girth5_moore_bound`,
  `c6_erdos65_camp1_complete`, `c7_erdos65_dense_small_a_closure`): exact small-parameter closures
  and Reiman/Moore bounds ruling out sparse short-cycle-free counterexamples.
- **Bipartite subgraph extraction & BFS-LCA cycle engine** (`c7_exists_bipartite_subgraph_half_edges`,
  `c8_bfs_growth_threshold_dense_layer`, `c8_bfs_layer_peeled_core`, `c8_bfs_lca_partition`,
  `c8_lca_two_branch_cycle_of_path`, `c9_connected_bipartite_exists_flip_triple`): constructive
  bipartition + BFS tree peeling + LCA two-branch cycle synthesis.
- **Abel-summation reciprocal lower bounds** (`c8_abel_summation_Icc`,
  `c8_abel_recip_lower_of_prefix_density`, `c8_bipartition_flip_recip_lower`,
  `c8_harmonic_Icc_log_lower`): discrete Abel summation translating prefix cycle-length
  density into harmonic/logarithmic reciprocal lower bounds.

## Status
Partial-proof library (54% Headwall across 2 tranches / 10 cycles + `gemini-4-neon-xhigh` audit).
The full exact zero-slack extremal inequality remains open (exceeding Liu–Montgomery 2023 JAMS
asymptotic $(1/2 - o(1))\log k$).
-/

set_option linter.unusedVariables false

/-- The set of lengths of all simple cycles in a `SimpleGraph`.
Matches `FormalConjectures.ErdosProblems.«65»` (`SimpleGraph.cycleLengths`). -/
def SimpleGraph.cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

lemma c1_finsum_cycleLengths_nonneg {V : Type*} (G : SimpleGraph V) :
    (0 : ℝ) ≤ ∑ᶠ (a : ℕ) (_ : a ∈ G.cycleLengths), (1 : ℝ) / (a : ℝ) := by
  apply finsum_nonneg
  intro a
  apply finsum_nonneg
  intro _
  positivity

lemma c1_completeBipartiteGraph_adj_iff {A B : Type*} (u v : A ⊕ B) :
    (completeBipartiteGraph A B).Adj u v ↔
      (u.isLeft = true ∧ v.isRight = true) ∨ (u.isRight = true ∧ v.isLeft = true) := by
  rfl

lemma c1_completeBipartiteGraph_cycleLengths_subset_even {A B : Type*} {m : ℕ}
    (hm : m ∈ (completeBipartiteGraph A B).cycleLengths) :
    Even m := by
  rcases hm with ⟨a, w, hw, rfl⟩
  have hwalk : ∀ {u v : A ⊕ B} (p : (completeBipartiteGraph A B).Walk u v),
      (p.length % 2 = 0 ↔ u.isLeft = v.isLeft) := by
    intro u v p
    induction p with
    | nil => simp
    | @cons x y z hxy p ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have hne : x.isLeft ≠ y.isLeft := by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · cases x <;> cases y <;> simp_all
        · cases x <;> cases y <;> simp_all
      cases hx : x.isLeft <;> cases hy : y.isLeft <;> cases hz : z.isLeft <;> simp_all <;> omega
  have h0 : w.length % 2 = 0 := (hwalk w).mpr rfl
  exact Nat.even_iff.mpr h0

lemma c1_completeBipartiteGraph_walk_parity {A B : Type*} {u v : A ⊕ B}
    (q : (completeBipartiteGraph A B).Walk u v) :
    q.length % 2 = 0 ↔ u.isLeft = v.isLeft := by
  induction q with
  | nil => simp
  | @cons a b c hab q' ihq =>
    simp only [SimpleGraph.Walk.length_cons]
    have hne : a.isLeft ≠ b.isLeft := by
      cases a <;> cases b <;> simp_all [completeBipartiteGraph_adj]
    cases ha : a.isLeft <;> cases hb : b.isLeft <;> cases hc : c.isLeft <;> simp_all <;> omega

lemma c1_isCycle_three_le_length {V : Type*} {G : SimpleGraph V} {u : V} {w : G.Walk u u}
    (hw : w.IsCycle) : 3 ≤ w.length := by
  cases w with
  | nil => exact absurd rfl hw.ne_nil
  | cons h1 w1 =>
    cases w1 with
    | nil => exact absurd h1 (G.loopless.irrefl _)
    | cons h2 w2 =>
      cases w2 with
      | nil =>
        have hnd := hw.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
          List.mem_singleton] at hnd
        exact absurd Sym2.eq_swap hnd.1
      | cons h3 w3 =>
        simp only [SimpleGraph.Walk.length_cons]
        omega

lemma c1_completeBipartiteGraph_cycleLengths_ge_four {A B : Type*} {m : ℕ}
    (hm : m ∈ (completeBipartiteGraph A B).cycleLengths) : 4 ≤ m := by
  have heven := c1_completeBipartiteGraph_cycleLengths_subset_even hm
  rcases hm with ⟨a, w, hw, rfl⟩
  have h3 := c1_isCycle_three_le_length hw
  rcases heven with ⟨k, hk⟩
  omega

lemma c2_completeBipartiteGraph_edgeSet_ncard {A B : Type*} [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).edgeSet.ncard = Fintype.card A * Fintype.card B := by
  let f : A × B → Sym2 (A ⊕ B) := fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [f, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
    exact Prod.ext h.1 h.2
  have h_eq : (completeBipartiteGraph A B).edgeSet = f '' Set.univ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, c1_completeBipartiteGraph_adj_iff, Set.mem_image,
        Set.mem_univ, true_and, f, Prod.exists, Sym2.eq_iff]
      cases u with
      | inl a =>
        cases v with
        | inl a' =>
          simp only [Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true, and_false, false_and,
            or_self, reduceCtorEq, exists_false]
        | inr b =>
          simp only [Sum.isLeft_inl, Sum.isRight_inr, and_self, Sum.isRight_inl, Sum.isLeft_inr,
            Bool.false_eq_true, or_false, true_iff]
          exact ⟨a, b, Or.inl ⟨rfl, rfl⟩⟩
      | inr b =>
        cases v with
        | inl a =>
          simp only [Sum.isLeft_inr, Sum.isRight_inl, Bool.false_eq_true, and_self, Sum.isRight_inr,
            Sum.isLeft_inl, false_or, true_iff]
          exact ⟨a, b, Or.inr ⟨rfl, rfl⟩⟩
        | inr b' =>
          simp only [Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, false_and, and_false,
            or_self, reduceCtorEq, exists_false]
  rw [h_eq, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod]

lemma c2_completeBipartiteGraph_walk_countP {A B : Type*} {u v : A ⊕ B}
    (p : (completeBipartiteGraph A B).Walk u v) :
    p.support.tail.countP Sum.isLeft + (if u.isLeft && v.isRight then 1 else 0) =
      p.support.tail.countP Sum.isRight + (if u.isRight && v.isLeft then 1 else 0) := by
  induction p with
  | @nil u =>
    cases u <;> simp only [SimpleGraph.Walk.support_nil, List.tail_cons, List.countP_nil,
      Sum.isLeft_inl, Sum.isRight_inl, Sum.isLeft_inr, Sum.isRight_inr, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | @cons u w v h q ih =>
    have hadj := (c1_completeBipartiteGraph_adj_iff u w).mp h
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← SimpleGraph.Walk.cons_tail_support,
      List.countP_cons, List.countP_cons]
    cases u <;> cases w <;> cases v <;> simp_all

lemma c2_sum_countP_left_add_right {A B : Type*} (l : List (A ⊕ B)) :
    l.countP Sum.isLeft + l.countP Sum.isRight = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.countP_cons, List.length_cons, Sum.isLeft_inl, Sum.isRight_inl,
      Sum.isLeft_inr, Sum.isRight_inr, ↓reduceIte, Bool.false_eq_true] <;> omega

lemma c2_nodup_countP_isLeft_le {A B : Type*} [Fintype A] {l : List (A ⊕ B)} (hl : l.Nodup) :
    l.countP Sum.isLeft ≤ Fintype.card A := by
  let f : A ⊕ B → Option A := Sum.elim some (fun _ => none)
  have hlen : ∀ xs : List (A ⊕ B), (xs.filterMap f).length = xs.countP Sum.isLeft := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x ys ih =>
      cases x with
      | inl a =>
        change (a :: ys.filterMap f).length = (Sum.inl a :: ys).countP Sum.isLeft
        simp only [List.length_cons, List.countP_cons, Sum.isLeft_inl, ↓reduceIte, ih]
      | inr b =>
        change (ys.filterMap f).length = (Sum.inr b :: ys).countP Sum.isLeft
        simp only [List.countP_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
  have hnd : ∀ xs : List (A ⊕ B), xs.Nodup → (xs.filterMap f).Nodup := by
    intro xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons x ys ih =>
      intro hxy
      rw [List.nodup_cons] at hxy
      cases x with
      | inl a =>
        change (a :: ys.filterMap f).Nodup
        rw [List.nodup_cons]
        refine ⟨?_, ih hxy.2⟩
        intro ha
        rw [List.mem_filterMap] at ha
        rcases ha with ⟨y, hy, hyf⟩
        cases y with
        | inl a' =>
          simp only [f, Sum.elim_inl, Option.some.injEq] at hyf
          subst hyf
          exact hxy.1 hy
        | inr b' =>
          simp only [f, Sum.elim_inr, reduceCtorEq] at hyf
      | inr b =>
        change (ys.filterMap f).Nodup
        exact ih hxy.2
  rw [← hlen l]
  exact (hnd l hl).length_le_card

lemma c2_nodup_countP_isRight_le {A B : Type*} [Fintype B] {l : List (A ⊕ B)} (hl : l.Nodup) :
    l.countP Sum.isRight ≤ Fintype.card B := by
  let f : A ⊕ B → Option B := Sum.elim (fun _ => none) some
  have hlen : ∀ xs : List (A ⊕ B), (xs.filterMap f).length = xs.countP Sum.isRight := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x ys ih =>
      cases x with
      | inl a =>
        change (ys.filterMap f).length = (Sum.inl a :: ys).countP Sum.isRight
        simp only [List.countP_cons, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      | inr b =>
        change (b :: ys.filterMap f).length = (Sum.inr b :: ys).countP Sum.isRight
        simp only [List.length_cons, List.countP_cons, Sum.isRight_inr, ↓reduceIte, ih]
  have hnd : ∀ xs : List (A ⊕ B), xs.Nodup → (xs.filterMap f).Nodup := by
    intro xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons x ys ih =>
      intro hxy
      rw [List.nodup_cons] at hxy
      cases x with
      | inl a =>
        change (ys.filterMap f).Nodup
        exact ih hxy.2
      | inr b =>
        change (b :: ys.filterMap f).Nodup
        rw [List.nodup_cons]
        refine ⟨?_, ih hxy.2⟩
        intro hb
        rw [List.mem_filterMap] at hb
        rcases hb with ⟨y, hy, hyf⟩
        cases y with
        | inl a' =>
          simp only [f, Sum.elim_inl, reduceCtorEq] at hyf
        | inr b' =>
          simp only [f, Sum.elim_inr, Option.some.injEq] at hyf
          subst hyf
          exact hxy.1 hy
  rw [← hlen l]
  exact (hnd l hl).length_le_card

def c2_bipartiteDownWalk {A B : Type*} {j : ℕ} (h0 : 0 < j)
    (fA : Fin j ↪ A) (fB : Fin j ↪ B) :
    ∀ (m : ℕ) (hm : m < j),
      (completeBipartiteGraph A B).Walk (Sum.inl (fA ⟨m, hm⟩)) (Sum.inl (fA ⟨0, h0⟩))
  | 0, _ => SimpleGraph.Walk.nil
  | k + 1, hk =>
    have h1 : (completeBipartiteGraph A B).Adj (Sum.inl (fA ⟨k + 1, hk⟩)) (Sum.inr (fB ⟨k + 1, hk⟩)) :=
      (c1_completeBipartiteGraph_adj_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    have h2 : (completeBipartiteGraph A B).Adj (Sum.inr (fB ⟨k + 1, hk⟩)) (Sum.inl (fA ⟨k, by omega⟩)) :=
      (c1_completeBipartiteGraph_adj_iff _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (c2_bipartiteDownWalk h0 fA fB k (by omega)))

lemma c2_bipartiteDownWalk_length {A B : Type*} {j : ℕ} (h0 : 0 < j)
    (fA : Fin j ↪ A) (fB : Fin j ↪ B) (m : ℕ) (hm : m < j) :
    (c2_bipartiteDownWalk h0 fA fB m hm).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hk : k < j := by omega
    simp only [c2_bipartiteDownWalk, SimpleGraph.Walk.length_cons, ih hk]
    omega

lemma c2_bipartiteDownWalk_mem_support {A B : Type*} {j : ℕ} (h0 : 0 < j)
    (fA : Fin j ↪ A) (fB : Fin j ↪ B) (m : ℕ) (hm : m < j) {x : A ⊕ B}
    (hx : x ∈ (c2_bipartiteDownWalk h0 fA fB m hm).support) :
    (∃ i : Fin j, i.1 ≤ m ∧ x = Sum.inl (fA i)) ∨
      (∃ i : Fin j, 1 ≤ i.1 ∧ i.1 ≤ m ∧ x = Sum.inr (fB i)) := by
  induction m with
  | zero =>
    simp only [c2_bipartiteDownWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact Or.inl ⟨⟨0, h0⟩, Nat.le_refl 0, hx⟩
  | succ k ih =>
    simp only [c2_bipartiteDownWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · exact Or.inl ⟨⟨k + 1, hm⟩, Nat.le_refl _, rfl⟩
    · exact Or.inr ⟨⟨k + 1, hm⟩, Nat.succ_pos k, Nat.le_refl _, rfl⟩
    · rcases ih (by omega) hx' with ⟨i, hi, rfl⟩ | ⟨i, hi1, hi2, rfl⟩
      · exact Or.inl ⟨i, by omega, rfl⟩
      · exact Or.inr ⟨i, hi1, by omega, rfl⟩

lemma c2_bipartiteDownWalk_support_nodup {A B : Type*} {j : ℕ} (h0 : 0 < j)
    (fA : Fin j ↪ A) (fB : Fin j ↪ B) (m : ℕ) (hm : m < j) :
    (c2_bipartiteDownWalk h0 fA fB m hm).support.Nodup := by
  induction m with
  | zero =>
    simp only [c2_bipartiteDownWalk, SimpleGraph.Walk.support_nil, List.nodup_singleton]
  | succ k ih =>
    simp only [c2_bipartiteDownWalk, SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
      not_or]
    refine ⟨⟨?_, ?_⟩, ?_, ih (by omega)⟩
    · intro h; cases h
    · intro hmem
      rcases c2_bipartiteDownWalk_mem_support h0 fA fB k (by omega) hmem with ⟨i, hi, heq⟩ | ⟨i, _, _, heq⟩
      · have hfin : (⟨k + 1, hm⟩ : Fin j) = i := fA.injective (Sum.inl.inj heq)
        have : k + 1 = i.1 := congrArg Fin.val hfin
        omega
      · cases heq
    · intro hmem
      rcases c2_bipartiteDownWalk_mem_support h0 fA fB k (by omega) hmem with ⟨i, _, heq⟩ | ⟨i, _, hi, heq⟩
      · cases heq
      · have hfin : (⟨k + 1, hm⟩ : Fin j) = i := fB.injective (Sum.inr.inj heq)
        have : k + 1 = i.1 := congrArg Fin.val hfin
        omega

lemma c2_walk_mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v x : V}
    {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) (hx : x ∈ e) : x ∈ p.support := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.edges_nil, List.not_mem_nil] at he
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | he'
    · rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr q.start_mem_support
    · exact Or.inr (ih he')

lemma c2_cycleLengths_finite {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.cycleLengths.Finite := by
  refine (Set.finite_Iic (Fintype.card V)).subset ?_
  rintro L ⟨_u, w, hw, rfl⟩
  have hlen : w.support.tail.length = w.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]
    omega
  rw [Set.mem_Iic, ← hlen]
  exact hw.support_nodup.length_le_card

lemma c3_finsum_cycleLengths_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ᶠ (a : ℕ) (_ : a ∈ G.cycleLengths), (1 : ℝ) / (a : ℝ)) =
      ∑ a ∈ (c2_cycleLengths_finite G).toFinset, (1 : ℝ) / (a : ℝ) := by
  have h := finsum_mem_coe_finset (fun a : ℕ => (1 : ℝ) / (a : ℝ)) (c2_cycleLengths_finite G).toFinset
  rw [Set.Finite.coe_toFinset] at h
  exact h

lemma c3_sum_subset_le_finsum_cycleLengths {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s : Finset ℕ} (hs : (s : Set ℕ) ⊆ G.cycleLengths) :
    (∑ a ∈ s, (1 : ℝ) / (a : ℝ)) ≤
      ∑ᶠ (a : ℕ) (_ : a ∈ G.cycleLengths), (1 : ℝ) / (a : ℝ) := by
  rw [c3_finsum_cycleLengths_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    exact (c2_cycleLengths_finite G).mem_toFinset.mpr (hs hx)
  · intro x _ _
    positivity

lemma c3_recip_le_finsum_cycleLengths {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L : ℕ} (hL : L ∈ G.cycleLengths) :
    (1 : ℝ) / (L : ℝ) ≤
      ∑ᶠ (a : ℕ) (_ : a ∈ G.cycleLengths), (1 : ℝ) / (a : ℝ) := by
  have h := c3_sum_subset_le_finsum_cycleLengths G (s := {L}) (by
    intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    rwa [hx])
  simpa only [Finset.sum_singleton] using h

lemma c3_cycleLengths_mono {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    H.cycleLengths ⊆ G.cycleLengths := by
  intro m hm
  rcases hm with ⟨u, p, hp, rfl⟩
  exact ⟨f u, p.map f.toHom, hp.map f.injective, p.length_map f.toHom⟩

lemma c3_finsum_cycleLengths_mono {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    (∑ᶠ (a : ℕ) (_ : a ∈ H.cycleLengths), (1 : ℝ) / (a : ℝ)) ≤
      ∑ᶠ (a : ℕ) (_ : a ∈ G.cycleLengths), (1 : ℝ) / (a : ℝ) := by
  rw [c3_finsum_cycleLengths_eq_sum H]
  refine c3_sum_subset_le_finsum_cycleLengths G ?_
  rw [Set.Finite.coe_toFinset]
  exact c3_cycleLengths_mono f

lemma c3_bipartiteCycle_isCycle {A B : Type*} {j : ℕ} (hj : 2 ≤ j)
    (fA : Fin j ↪ A) (fB : Fin j ↪ B) :
    let h0 : 0 < j := by omega
    let hj1 : j - 1 < j := by omega
    let h1 : (completeBipartiteGraph A B).Adj (Sum.inl (fA ⟨0, h0⟩)) (Sum.inr (fB ⟨0, h0⟩)) :=
      (c1_completeBipartiteGraph_adj_iff _ _).2 (Or.inl ⟨rfl, rfl⟩)
    let h2 : (completeBipartiteGraph A B).Adj (Sum.inr (fB ⟨0, h0⟩)) (Sum.inl (fA ⟨j - 1, hj1⟩)) :=
      (c1_completeBipartiteGraph_adj_iff _ _).2 (Or.inr ⟨rfl, rfl⟩)
    (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
      (c2_bipartiteDownWalk h0 fA fB (j - 1) hj1))).IsCycle := by
  intro h0 hj1 h1 h2
  set p := c2_bipartiteDownWalk h0 fA fB (j - 1) hj1
  have hnotmem : Sum.inr (fB ⟨0, h0⟩) ∉ p.support := by
    intro hmem
    rcases c2_bipartiteDownWalk_mem_support h0 fA fB (j - 1) hj1 hmem with ⟨i, _, hi⟩ | ⟨i, hi1, _, hi⟩
    · cases hi
    · have hfeq : fB ⟨0, h0⟩ = fB i := Sum.inr.inj hi
      have hieq : (⟨0, h0⟩ : Fin j) = i := fB.injective hfeq
      have h0eq : 0 = i.1 := congrArg Fin.val hieq
      omega
  have hp_nodup : p.support.Nodup := c2_bipartiteDownWalk_support_nodup h0 fA fB (j - 1) hj1
  have hp_trail : p.IsTrail := (SimpleGraph.Walk.IsPath.mk' hp_nodup).isTrail
  have he1_not : s(Sum.inl (fA ⟨0, h0⟩), Sum.inr (fB ⟨0, h0⟩)) ∉ p.edges := fun he =>
    hnotmem (c2_walk_mem_support_of_mem_edges he (by simp only [Sym2.mem_iff, or_true]))
  have he2_not : s(Sum.inr (fB ⟨0, h0⟩), Sum.inl (fA ⟨j - 1, hj1⟩)) ∉ p.edges := fun he =>
    hnotmem (c2_walk_mem_support_of_mem_edges he (by simp only [Sym2.mem_iff, true_or]))
  have he12_ne : s(Sum.inl (fA ⟨0, h0⟩), Sum.inr (fB ⟨0, h0⟩)) ≠
      s(Sum.inr (fB ⟨0, h0⟩), Sum.inl (fA ⟨j - 1, hj1⟩)) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hL, _⟩ | ⟨hL, _⟩
    · cases hL
    · have hfeq : fA ⟨0, h0⟩ = fA ⟨j - 1, hj1⟩ := Sum.inl.inj hL
      have hieq : (⟨0, h0⟩ : Fin j) = ⟨j - 1, hj1⟩ := fA.injective hfeq
      have h0eq : 0 = j - 1 := congrArg Fin.val hieq
      omega
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_⟩
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨he12_ne, he1_not⟩, he2_not, hp_trail.edges_nodup⟩
  · intro hnil
    cases hnil
  · simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons]
    exact ⟨hnotmem, hp_nodup⟩

lemma c3_completeBipartiteGraph_mem_cycleLengths_of_le {A B : Type*} [Fintype A] [Fintype B]
    {j : ℕ} (hj : 2 ≤ j) (hA : j ≤ Fintype.card A) (hB : j ≤ Fintype.card B) :
    2 * j ∈ (completeBipartiteGraph A B).cycleLengths := by
  have h0 : 0 < j := by omega
  have hj1 : j - 1 < j := by omega
  have hcardA : Fintype.card (Fin j) ≤ Fintype.card A := by simpa only [Fintype.card_fin] using hA
  have hcardB : Fintype.card (Fin j) ≤ Fintype.card B := by simpa only [Fintype.card_fin] using hB
  obtain ⟨fA⟩ := Function.Embedding.nonempty_of_card_le hcardA
  obtain ⟨fB⟩ := Function.Embedding.nonempty_of_card_le hcardB
  let h1 : (completeBipartiteGraph A B).Adj (Sum.inl (fA ⟨0, h0⟩)) (Sum.inr (fB ⟨0, h0⟩)) :=
    (c1_completeBipartiteGraph_adj_iff _ _).2 (Or.inl ⟨rfl, rfl⟩)
  let h2 : (completeBipartiteGraph A B).Adj (Sum.inr (fB ⟨0, h0⟩)) (Sum.inl (fA ⟨j - 1, hj1⟩)) :=
    (c1_completeBipartiteGraph_adj_iff _ _).2 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨Sum.inl (fA ⟨0, h0⟩),
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (c2_bipartiteDownWalk h0 fA fB (j - 1) hj1)),
    c3_bipartiteCycle_isCycle hj fA fB, ?_⟩
  simp only [SimpleGraph.Walk.length_cons, c2_bipartiteDownWalk_length]
  omega

lemma c3_completeBipartite_cycleLengths {A B : Type*} [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).cycleLengths =
      {m : ℕ | ∃ j ∈ Finset.Icc 2 (min (Fintype.card A) (Fintype.card B)), m = 2 * j} := by
  ext m
  constructor
  · intro hm
    have hge4 : 4 ≤ m := c1_completeBipartiteGraph_cycleLengths_ge_four hm
    have heven : Even m := c1_completeBipartiteGraph_cycleLengths_subset_even hm
    rcases heven with ⟨j, rfl⟩
    have hj2 : 2 ≤ j := by omega
    rcases hm with ⟨u, p, hp, hlen⟩
    have hcount := c2_completeBipartiteGraph_walk_countP p
    have hlr : (u.isLeft && u.isRight) = false := by cases u <;> rfl
    have hrl : (u.isRight && u.isLeft) = false := by cases u <;> rfl
    simp only [hlr, hrl, Bool.false_eq_true, ↓reduceIte, add_zero] at hcount
    have hsum := c2_sum_countP_left_add_right p.support.tail
    have htail_len : p.support.tail.length = p.length := by
      have hs := p.length_support
      have hne : p.support ≠ [] := p.support_ne_nil
      cases hsup : p.support with
      | nil => exact False.elim (hne hsup)
      | cons hd tl =>
        rw [hsup] at hs
        simp only [List.length_cons, List.tail_cons] at hs ⊢
        omega
    have hnodup : p.support.tail.Nodup := (SimpleGraph.Walk.isCycle_def p).1 hp |>.2.2
    have hleA : p.support.tail.countP Sum.isLeft ≤ Fintype.card A := c2_nodup_countP_isLeft_le hnodup
    have hleB : p.support.tail.countP Sum.isRight ≤ Fintype.card B := c2_nodup_countP_isRight_le hnodup
    have hjA : j ≤ Fintype.card A := by omega
    have hjB : j ≤ Fintype.card B := by omega
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj2, le_min hjA hjB⟩, ?_⟩
    omega
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact c3_completeBipartiteGraph_mem_cycleLengths_of_le hj.1 (le_trans hj.2 (min_le_left _ _))
      (le_trans hj.2 (min_le_right _ _))

lemma c3_completeBipartite_recip_sum {A B : Type*} [Fintype A] [Fintype B] :
    (∑ᶠ (a : ℕ) (_ : a ∈ (completeBipartiteGraph A B).cycleLengths), (1 : ℝ) / (a : ℝ)) =
      ∑ j ∈ Finset.Icc 2 (min (Fintype.card A) (Fintype.card B)), (1 : ℝ) / (2 * (j : ℝ)) := by
  have hset : (completeBipartiteGraph A B).cycleLengths =
      (((Finset.Icc 2 (min (Fintype.card A) (Fintype.card B))).image (fun j : ℕ => 2 * j) : Finset ℕ) : Set ℕ) := by
    rw [c3_completeBipartite_cycleLengths]
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  rw [hset, finsum_mem_coe_finset]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl ?_
    intro j _
    push_cast
    rfl
  · intro x _ y _ hxy
    dsimp only at hxy
    omega

lemma c3_erdos65_case_a_le_one {V A B : Type*} [Fintype V] [Fintype A] [Fintype B]
    (G : SimpleGraph V) (hmin : min (Fintype.card A) (Fintype.card B) ≤ 1) :
    (∑ᶠ (a : ℕ) (_ : a ∈ (completeBipartiteGraph A B).cycleLengths), (1 : ℝ) / (a : ℝ)) ≤
      ∑ᶠ (a : ℕ) (_ : a ∈ G.cycleLengths), (1 : ℝ) / (a : ℝ) := by
  rw [c3_completeBipartite_recip_sum]
  have hempty : Finset.Icc 2 (min (Fintype.card A) (Fintype.card B)) = ∅ :=
    Finset.Icc_eq_empty (by omega)
  rw [hempty, Finset.sum_empty]
  exact c1_finsum_cycleLengths_nonneg G

lemma c3_target_of_bipartite_min_comparison
    (h_gap : ∀ (a b : ℕ), 2 ≤ a → a ≤ b →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        Fintype.card V = a + b → G.edgeSet.ncard = a * b →
        (∑ j ∈ Finset.Icc 2 a, (1 : ℝ) / (2 * (j : ℝ))) ≤
          ∑ᶠ (L : ℕ) (_ : L ∈ G.cycleLengths), (1 : ℝ) / (L : ℝ)) :
    ∀ (k : ℝ), 0 < k → ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      0 < n → Fintype.card V = n → (G.edgeSet.ncard : ℝ) = k * (n : ℝ) →
      ∀ (A B : Type) [Fintype A] [Fintype B],
        Fintype.card (A ⊕ B) = n →
        ((completeBipartiteGraph A B).edgeSet.ncard : ℝ) = k * (n : ℝ) →
        (∑ᶠ (a : ℕ) (_ : a ∈ (completeBipartiteGraph A B).cycleLengths), (1 : ℝ) / (a : ℝ)) ≤
          ∑ᶠ (a : ℕ) (_ : a ∈ G.cycleLengths), (1 : ℝ) / (a : ℝ) := by
  intro k _ n V _ G _ hcardV hedgeG A B _ _ hcardAB hedgeAB
  have hcast : (G.edgeSet.ncard : ℝ) = ((completeBipartiteGraph A B).edgeSet.ncard : ℝ) := by
    rw [hedgeG, hedgeAB]
  have hedge_eq : G.edgeSet.ncard = Fintype.card A * Fintype.card B := by
    have hnat : G.edgeSet.ncard = (completeBipartiteGraph A B).edgeSet.ncard :=
      Nat.cast_injective hcast
    rw [hnat, c2_completeBipartiteGraph_edgeSet_ncard]
  have hsum_card : Fintype.card V = Fintype.card A + Fintype.card B := by
    rw [hcardV, ← hcardAB, Fintype.card_sum]
  by_cases hmin : min (Fintype.card A) (Fintype.card B) ≤ 1
  · exact c3_erdos65_case_a_le_one G hmin
  · rw [c3_completeBipartite_recip_sum]
    set a := min (Fintype.card A) (Fintype.card B)
    set b := max (Fintype.card A) (Fintype.card B)
    have ha2 : 2 ≤ a := by omega
    have hab : a ≤ b := min_le_max
    have hadd : Fintype.card V = a + b := by
      rw [hsum_card, min_add_max]
    have hmul : G.edgeSet.ncard = a * b := by
      rw [hedge_eq]
      rcases le_total (Fintype.card A) (Fintype.card B) with hle | hle
      · simp only [a, b, min_eq_left hle, max_eq_right hle]
      · simp only [a, b, min_eq_right hle, max_eq_left hle, mul_comm]
    exact h_gap a b ha2 hab V G hadd hmul

lemma c3_induce_twice_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard =
      ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  have hncard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
  rw [hncard, ← SimpleGraph.sum_degrees_eq_twice_card_edges H]
  rw [← Finset.sum_coe_sort S (fun v => (S.filter (G.Adj v)).card)]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [← SimpleGraph.card_neighborFinset_eq_degree H u]
  refine Finset.card_bij (fun (w : (S : Set V)) _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw⟩
  · intro w1 _ w2 _ h
    exact Subtype.ext h
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact ⟨⟨v, hv.1⟩, (SimpleGraph.mem_neighborFinset H u ⟨v, hv.1⟩).mpr hv.2, rfl⟩

lemma c3_induce_univ_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  have h1 := c3_induce_twice_edgeSet_ncard G Finset.univ
  have h2 : 2 * G.edgeSet.ncard = ∑ v ∈ (Finset.univ : Finset V), (Finset.univ.filter (G.Adj v)).card := by
    have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
    rw [hncard, ← SimpleGraph.sum_degrees_eq_twice_card_edges G]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree G v]
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma c3_induce_twice_edgeSet_ncard_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard ≤ S.card * (S.card - 1) := by
  rw [c3_induce_twice_edgeSet_ncard]
  have hle : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ S.card - 1 := by
    intro v hv
    have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
      intro w hw
      rw [Finset.mem_filter] at hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
    calc (S.filter (G.Adj v)).card ≤ (S.erase v).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hv
  calc ∑ v ∈ S, (S.filter (G.Adj v)).card
      ≤ ∑ _v ∈ S, (S.card - 1) := Finset.sum_le_sum hle
    _ = S.card * (S.card - 1) := by simp only [Finset.sum_const, smul_eq_mul]

lemma c4_induce_edgeSet_ncard_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.induce ((S.erase v : Finset V) : Set V)).edgeSet.ncard + (S.filter (G.Adj v)).card =
      (G.induce (S : Set V)).edgeSet.ncard := by
  have h1 := c3_induce_twice_edgeSet_ncard G S
  have h2 := c3_induce_twice_edgeSet_ncard G (S.erase v)
  have hsplit : ∑ u ∈ S, (S.filter (G.Adj u)).card =
      (S.filter (G.Adj v)).card + ∑ u ∈ S.erase v, (S.filter (G.Adj u)).card :=
    (Finset.add_sum_erase S (fun u => (S.filter (G.Adj u)).card) hv).symm
  have hterm : ∀ u ∈ S.erase v,
      (S.filter (G.Adj u)).card =
        ((S.erase v).filter (G.Adj u)).card + if G.Adj v u then 1 else 0 := by
    intro u _
    have hfilt : (S.erase v).filter (G.Adj u) = (S.filter (G.Adj u)).erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hfilt]
    by_cases hvu : G.Adj v u
    · have huv : G.Adj u v := (G.adj_comm v u).mp hvu
      have hmem : v ∈ S.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hv, huv⟩
      simp only [hvu, ↓reduceIte]
      rw [Finset.card_erase_of_mem hmem]
      have hpos : 0 < (S.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    · have huv : ¬ G.Adj u v := fun h => hvu ((G.adj_comm u v).mp h)
      have hnotmem : v ∉ S.filter (G.Adj u) := fun h => huv (Finset.mem_filter.mp h).2
      simp only [hvu, ↓reduceIte]
      rw [Finset.erase_eq_of_notMem hnotmem]
      omega
  have hsum_er : ∑ u ∈ S.erase v, (S.filter (G.Adj u)).card =
      (∑ u ∈ S.erase v, ((S.erase v).filter (G.Adj u)).card) +
        ∑ u ∈ S.erase v, (if G.Adj v u then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have hsum_ind : ∑ u ∈ S.erase v, (if G.Adj v u then 1 else 0) = (S.filter (G.Adj v)).card := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxS⟩, hvx⟩; exact ⟨hxS, hvx⟩
    · rintro ⟨hxS, hvx⟩
      exact ⟨⟨(G.ne_of_adj hvx).symm, hxS⟩, hvx⟩
  omega

lemma c4_exists_subgraph_min_deg_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 0 < Fintype.card V)
    {d : ℕ} (hd : 1 ≤ d) (he : d * Fintype.card V ≤ G.edgeSet.ncard) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, d + 1 ≤ (S.filter (G.Adj v)).card := by
  let P : ℕ → Prop := fun k => ∃ S : Finset V, S.card = k ∧ S.Nonempty ∧
    d * S.card ≤ (G.induce (S : Set V)).edgeSet.ncard
  have hPex : ∃ k, P k := by
    refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, ?_, ?_⟩
    · exact Finset.card_pos.mp (by rw [Finset.card_univ]; exact hV)
    · rw [Finset.card_univ, c3_induce_univ_edgeSet_ncard]
      exact he
  classical
  obtain ⟨S, hScard, hSne, hSedge⟩ := Nat.find_spec hPex
  refine ⟨S, hSne, ?_⟩
  intro v hv
  by_contra hlt
  have hdeg : (S.filter (G.Adj v)).card ≤ d := by omega
  have hScard_ge2 : 2 ≤ S.card := by
    have hle := c3_induce_twice_edgeSet_ncard_le G S
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
    by_contra hlt2
    have h1eq : S.card = 1 := by omega
    rw [h1eq] at hle hSedge
    omega
  have herase_ne : (S.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
    omega
  have herase_edge := c4_induce_edgeSet_ncard_erase G S hv
  have herase_card : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hPsmaller : P (S.card - 1) := by
    refine ⟨S.erase v, herase_card, herase_ne, ?_⟩
    rw [herase_card]
    have hmul : d * (S.card - 1) + d = d * S.card := by
      have : S.card - 1 + 1 = S.card := by omega
      calc d * (S.card - 1) + d = d * (S.card - 1 + 1) := by ring
        _ = d * S.card := by rw [this]
    omega
  have hmin := Nat.find_min hPex (m := S.card - 1) (by omega)
  exact hmin hPsmaller

lemma c4_getVert_length_takeUntil {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v w : V} (p : G.Walk u v) (hw : w ∈ p.support) :
    p.getVert (p.takeUntil w hw).length = w := by
  induction p with
  | nil =>
    have hwu : w = _ := List.mem_singleton.mp hw
    subst hwu
    rfl
  | @cons a b c hab q ih =>
    by_cases haw : a = w
    · subst haw
      simp [SimpleGraph.Walk.takeUntil]
    · have hwq : w ∈ q.support := by
        rcases List.mem_cons.mp hw with rfl | hq
        · exact absurd rfl haw
        · exact hq
      have htu : (SimpleGraph.Walk.cons hab q).takeUntil w hw =
          SimpleGraph.Walk.cons hab (q.takeUntil w hwq) := by
        simp [SimpleGraph.Walk.takeUntil, haw]
      rw [htu, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.getVert_cons_succ]
      exact ih hwq

lemma c4_cons_isCycle_of_isPath_length_ge_two {V : Type*} {G : SimpleGraph V}
    {u w : V} {q : G.Walk u w} (hq : q.IsPath) (hlen : 2 ≤ q.length) (hadj : G.Adj w u) :
    (SimpleGraph.Walk.cons hadj q).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨hq, ?_⟩
  cases q with
  | nil => simp at hlen
  | @cons _ u1 _ h1 q1 =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
    have hnodup : (u :: q1.support).Nodup := hq.support_nodup
    have hu_not : u ∉ q1.support := (List.nodup_cons.mp hnodup).1
    have hq1_pos : 1 ≤ q1.length := by
      simp only [SimpleGraph.Walk.length_cons] at hlen
      omega
    have hu1_ne_w : u1 ≠ w := by
      intro heq
      subst heq
      have hq1_nodup : q1.support.Nodup := (List.nodup_cons.mp hnodup).2
      cases q1 with
      | nil => simp at hq1_pos
      | @cons _ u2 _ h2 q2 =>
        have hmem : u1 ∈ q2.support := SimpleGraph.Walk.end_mem_support q2
        exact (List.nodup_cons.mp hq1_nodup).1 hmem
    constructor
    · intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact G.ne_of_adj hadj rfl
      · exact hu1_ne_w rfl
    · intro hmem
      exact hu_not (c2_walk_mem_support_of_mem_edges hmem (Sym2.mem_mk_right w u))

lemma c5_longestPath_distinct_cycleLengths {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty V] {d : ℕ} (hd : 2 ≤ d)
    (hmin : ∀ v : V, d ≤ H.degree v) :
    ∃ C : Finset ℕ, d - 1 ≤ C.card ∧
      ∀ c ∈ C, c ∈ H.cycleLengths ∧ 3 ≤ c ∧ c ≤ Fintype.card V := by
  classical
  have hpath_le : ∀ {a b : V} (q : H.Walk a b), q.IsPath → q.length + 1 ≤ Fintype.card V := by
    intro a b q hq
    have h1 : q.support.length = q.length + 1 := q.length_support
    have h2 : q.support.toFinset.card = q.support.length := List.toFinset_card_of_nodup hq.support_nodup
    have h3 : q.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  let P : ℕ → Prop := fun k => ∃ u v : V, ∃ p : H.Walk u v, p.IsPath ∧ p.length = k
  let M : ℕ := Nat.findGreatest P (Fintype.card V)
  have hP0 : P 0 := by
    let v₀ : V := Classical.arbitrary V
    exact ⟨v₀, v₀, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  have hPM : P M := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) hP0
  rcases hPM with ⟨u, v, p, hp, hlen⟩
  have hnbr_mem : ∀ w ∈ H.neighborFinset u, w ∈ p.support := by
    intro w hw
    by_contra hnot
    have hadj : H.Adj w u := ((H.mem_neighborFinset u w).mp hw).symm
    let q : H.Walk w v := SimpleGraph.Walk.cons hadj p
    have hq : q.IsPath := SimpleGraph.Walk.IsPath.cons hp hnot
    have hq_le_card : q.length ≤ Fintype.card V := by
      have := hpath_le q hq
      omega
    have hq_le_M : q.length ≤ M := Nat.le_findGreatest hq_le_card ⟨w, v, q, hq, rfl⟩
    have hq_len : q.length = M + 1 := by simp only [q, SimpleGraph.Walk.length_cons, hlen]
    omega
  let f : V → ℕ := fun w => if hw : w ∈ p.support then (p.takeUntil w hw).length + 1 else 0
  have hinj : Set.InjOn f (H.neighborFinset u : Set V) := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    have h1 : w₁ ∈ p.support := hnbr_mem w₁ hw₁
    have h2 : w₂ ∈ p.support := hnbr_mem w₂ hw₂
    dsimp only [f] at hfeq
    rw [dite_eq_left h1, dite_eq_left h2] at hfeq
    have hlen_eq : (p.takeUntil w₁ h1).length = (p.takeUntil w₂ h2).length := by omega
    have hg1 := c4_getVert_length_takeUntil p h1
    have hg2 := c4_getVert_length_takeUntil p h2
    rw [← hg1, hlen_eq, hg2]
  have hcard_img : (Finset.image f (H.neighborFinset u)).card = H.degree u := by
    rw [Finset.card_image_of_injOn hinj, SimpleGraph.card_neighborFinset_eq_degree]
  refine ⟨(Finset.image f (H.neighborFinset u)).erase 2, ?_, ?_⟩
  · have hC : (Finset.image f (H.neighborFinset u)).card - 1 ≤
        ((Finset.image f (H.neighborFinset u)).erase 2).card := Finset.pred_card_le_card_erase
    have hdu : d ≤ H.degree u := hmin u
    omega
  · intro c hc
    rw [Finset.mem_erase, Finset.mem_image] at hc
    rcases hc with ⟨hcne2, w, hw, rfl⟩
    have hws : w ∈ p.support := hnbr_mem w hw
    have hadj : H.Adj w u := ((H.mem_neighborFinset u w).mp hw).symm
    let q : H.Walk u w := p.takeUntil w hws
    have hq : q.IsPath := hp.takeUntil hws
    have hq_ne0 : q.length ≠ 0 := by
      intro h0
      have huw : u = w := by
        have hg := c4_getVert_length_takeUntil p hws
        rw [show (p.takeUntil w hws).length = 0 from h0, SimpleGraph.Walk.getVert_zero] at hg
        exact hg
      exact hadj.ne huw.symm
    have hfval : f w = q.length + 1 := by
      dsimp only [f, q]
      exact dite_eq_left hws
    have hq_ge2 : 2 ≤ q.length := by omega
    have hcyc : (SimpleGraph.Walk.cons hadj q).IsCycle :=
      c4_cons_isCycle_of_isPath_length_ge_two hq hq_ge2 hadj
    have hq_le : q.length + 1 ≤ Fintype.card V := hpath_le q hq
    refine ⟨?_, by omega, by omega⟩
    rw [hfval]
    exact ⟨w, SimpleGraph.Walk.cons hadj q, hcyc, rfl⟩

lemma c6_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        2 * (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    have hsub : ∀ x y : α,
        ((f x : ℤ) - (f y : ℤ)) ^ 2 =
          (f x : ℤ) ^ 2 + (f y : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) := fun x y => by ring
    simp only [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hle : (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤ (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) := by
    linarith
  exact_mod_cast hle

lemma c6_nonbipartite_odd_cycle_surplus {V : Type*} [Fintype V]
    (G : SimpleGraph V) {m : ℕ} (hm : m ∈ G.cycleLengths) (hodd : Odd m)
    (E : Finset ℕ) (hE : ∀ c ∈ E, c ∈ G.cycleLengths ∧ Even c) :
    (1 : ℝ) / (m : ℝ) + ∑ c ∈ E, (1 : ℝ) / (c : ℝ) ≤
      ∑ᶠ (c : ℕ) (_ : c ∈ G.cycleLengths), (1 : ℝ) / (c : ℝ) := by
  have hm_not : m ∉ E := by
    intro hmem
    have hev : Even m := (hE m hmem).2
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  have hsub : ((insert m E : Finset ℕ) : Set ℕ) ⊆ G.cycleLengths := by
    intro c hc
    simp only [Finset.mem_coe, Finset.mem_insert] at hc
    rcases hc with rfl | hcE
    · exact hm
    · exact (hE c hcE).1
  have hsum := c3_sum_subset_le_finsum_cycleLengths G hsub
  rwa [Finset.sum_insert hm_not] at hsum

def c6_bfsBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) : ℕ → Finset V
  | 0 => {v₀}
  | k + 1 => c6_bfsBall G v₀ k ∪ (c6_bfsBall G v₀ k).biUnion (fun v => G.neighborFinset v)

lemma c6_bfsBall_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℕ) :
    c6_bfsBall G v₀ k ⊆ c6_bfsBall G v₀ (k + 1) := by
  simp only [c6_bfsBall]
  exact Finset.subset_union_left

lemma c6_bfsBall_mem_succ_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (k : ℕ) {u w : V}
    (hu : u ∈ c6_bfsBall G v₀ k) (hadj : G.Adj u w) :
    w ∈ c6_bfsBall G v₀ (k + 1) := by
  simp only [c6_bfsBall, Finset.mem_union, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
  exact Or.inr ⟨u, hu, hadj⟩

lemma c6_erdos65_small_a_closure_girth4 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h4 : 3 ∈ G.cycleLengths ∨ 4 ∈ G.cycleLengths) :
    (∑ j ∈ Finset.Icc (2 : ℕ) 2, (1 : ℝ) / (2 * (j : ℝ))) ≤
      ∑ᶠ (c : ℕ) (_ : c ∈ G.cycleLengths), (1 : ℝ) / (c : ℝ) := by
  have hlhs : (∑ j ∈ Finset.Icc (2 : ℕ) 2, (1 : ℝ) / (2 * (j : ℝ))) = (1 : ℝ) / 4 := by
    norm_num
  rw [hlhs]
  rcases h4 with h3 | h4
  · have h := c3_recip_le_finsum_cycleLengths G h3
    norm_num at h ⊢
    linarith
  · have h := c3_recip_le_finsum_cycleLengths G h4
    norm_num at h ⊢
    linarith

lemma c6_four_mem_cycleLengths_of_two_common_neighbors {V : Type*}
    {G : SimpleGraph V} {u w v₁ v₂ : V}
    (huw : u ≠ w) (hv12 : v₁ ≠ v₂)
    (hu1 : G.Adj u v₁) (hw1 : G.Adj w v₁)
    (hu2 : G.Adj u v₂) (hw2 : G.Adj w v₂) :
    4 ∈ G.cycleLengths := by
  have hu_v1 : u ≠ v₁ := hu1.ne
  have hu_v2 : u ≠ v₂ := hu2.ne
  have hw_v1 : w ≠ v₁ := hw1.ne
  have hw_v2 : w ≠ v₂ := hw2.ne
  let q : G.Walk u v₂ :=
    SimpleGraph.Walk.cons hu1
      (SimpleGraph.Walk.cons hw1.symm
        (SimpleGraph.Walk.cons hw2 SimpleGraph.Walk.nil))
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    exact ⟨⟨hu_v1, huw, hu_v2⟩, ⟨hw_v1.symm, hv12⟩, hw_v2, not_false⟩
  have hlen : 2 ≤ q.length := by
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
    omega
  have hcyc : (SimpleGraph.Walk.cons hu2.symm q).IsCycle :=
    c4_cons_isCycle_of_isPath_length_ge_two hq hlen hu2.symm
  refine ⟨v₂, SimpleGraph.Walk.cons hu2.symm q, hcyc, ?_⟩
  simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]

lemma c6_three_mem_cycleLengths_of_triangle {V : Type*}
    {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    3 ∈ G.cycleLengths := by
  let q : G.Walk u w :=
    SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvw SimpleGraph.Walk.nil)
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    exact ⟨⟨huv.ne, hwu.ne.symm⟩, hvw.ne, not_false⟩
  have hlen : 2 ≤ q.length := by
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
    omega
  have hcyc : (SimpleGraph.Walk.cons hwu q).IsCycle :=
    c4_cons_isCycle_of_isPath_length_ge_two hq hlen hwu
  refine ⟨w, SimpleGraph.Walk.cons hwu q, hcyc, ?_⟩
  simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]

lemma c6_sum_degree_eq_twice_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v = 2 * G.edgeSet.ncard := by
  have h1 := c3_induce_twice_edgeSet_ncard G (Finset.univ : Finset V)
  rw [c3_induce_univ_edgeSet_ncard G] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]

lemma c6_induce_degree_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v.1)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : (S : Set V)) _ => w.1) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
    simp only [Finset.mem_filter]
    exact ⟨w.2, hw⟩
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro w hw
    simp only [Finset.mem_filter] at hw
    refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
    exact hw.2

lemma c6_sum_deg_mul_pred_eq_sum_common_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v * (G.degree v - 1) =
      ∑ u : V, ∑ w ∈ (Finset.univ : Finset V).erase u,
        ((Finset.univ : Finset V).filter fun v => G.Adj u v ∧ G.Adj w v).card := by
  have hstep1 : ∀ v : V, G.degree v * (G.degree v - 1) =
      ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).erase u).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hconst : ∀ u ∈ G.neighborFinset v,
        ((G.neighborFinset v).erase u).card = (G.neighborFinset v).card - 1 := fun u hu =>
      Finset.card_erase_of_mem hu
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  simp_rw [hstep1]
  have hstep2 : ∀ v : V,
      ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).erase u).card =
        ∑ u : V, ∑ w ∈ (Finset.univ : Finset V).erase u,
          if G.Adj u v ∧ G.Adj w v then 1 else 0 := by
    intro v
    have hsplit :
        ∑ u : V, ∑ w ∈ (Finset.univ : Finset V).erase u,
            (if G.Adj u v ∧ G.Adj w v then 1 else 0) =
          ∑ u ∈ (Finset.univ : Finset V).filter (fun u => G.Adj u v),
            ∑ w ∈ (Finset.univ : Finset V).erase u,
              if G.Adj u v ∧ G.Adj w v then 1 else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceIte]
      · simp only [huv, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hsplit]
    have hfil : (Finset.univ : Finset V).filter (fun u => G.Adj u v) = G.neighborFinset v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hfil]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huv : G.Adj u v := ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext w
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      Finset.mem_univ, and_true, huv, true_and]
    exact ⟨fun ⟨hne, hvw⟩ => ⟨hne, hvw.symm⟩, fun ⟨hne, hwv⟩ => ⟨hne, hwv.symm⟩⟩
  simp_rw [hstep2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]

lemma c6_c4_free_sum_deg_mul_pred_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h4 : 4 ∉ G.cycleLengths) :
    ∑ v : V, G.degree v * (G.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [c6_sum_deg_mul_pred_eq_sum_common_neighbors]
  have hpair : ∀ u w : V, u ≠ w →
      ((Finset.univ : Finset V).filter fun v => G.Adj u v ∧ G.Adj w v).card ≤ 1 := by
    intro u w huw
    refine Finset.card_le_one.mpr ?_
    intro v₁ hv₁ v₂ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    by_contra hne
    exact h4 (c6_four_mem_cycleLengths_of_two_common_neighbors huw hne hv₁.1 hv₁.2 hv₂.1 hv₂.2)
  calc
    ∑ u : V, ∑ w ∈ (Finset.univ : Finset V).erase u,
        ((Finset.univ : Finset V).filter fun v => G.Adj u v ∧ G.Adj w v).card
      ≤ ∑ u : V, ∑ _w ∈ (Finset.univ : Finset V).erase u, 1 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w hw => ?_
        exact hpair u w (Finset.ne_of_mem_erase hw).symm
    _ = ∑ u : V, ((Finset.univ : Finset V).erase u).card := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ _u : V, (Fintype.card V - 1) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    _ = Fintype.card V * (Fintype.card V - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

lemma c6_c4_free_edge_sq_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h4 : 4 ∉ G.cycleLengths) :
    4 * G.edgeSet.ncard ^ 2 ≤
      Fintype.card V ^ 2 * (Fintype.card V - 1) + 2 * Fintype.card V * G.edgeSet.ncard := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeSet.ncard :=
    c6_sum_degree_eq_twice_edgeSet_ncard G
  have hcs : (∑ v : V, G.degree v) ^ 2 ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := by
    simpa only [Finset.card_univ] using
      c6_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset V) (fun v => G.degree v)
  have hsq : ∑ v : V, G.degree v ^ 2 =
      ∑ v : V, G.degree v * (G.degree v - 1) + ∑ v : V, G.degree v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases h : G.degree v with
    | zero => simp
    | succ k => simp; ring
  have hreim := c6_c4_free_sum_deg_mul_pred_le G h4
  have h4e : 4 * G.edgeSet.ncard ^ 2 = (∑ v : V, G.degree v) ^ 2 := by
    rw [hsum]; ring
  rw [h4e]
  calc
    (∑ v : V, G.degree v) ^ 2
      ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := hcs
    _ = Fintype.card V * (∑ v : V, G.degree v * (G.degree v - 1) + 2 * G.edgeSet.ncard) := by
        rw [hsq, hsum]
    _ ≤ Fintype.card V * (Fintype.card V * (Fintype.card V - 1) + 2 * G.edgeSet.ncard) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hreim _)
    _ = Fintype.card V ^ 2 * (Fintype.card V - 1) + 2 * Fintype.card V * G.edgeSet.ncard := by
        ring

lemma c6_girth5_sum_deg_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 3 ∉ G.cycleLengths) (h4 : 4 ∉ G.cycleLengths) :
    ∑ v : V, G.degree v ^ 2 ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hsq : ∑ v : V, G.degree v ^ 2 =
      ∑ v : V, G.degree v * (G.degree v - 1) + ∑ v : V, G.degree v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases h : G.degree v with
    | zero => simp
    | succ k => simp; ring
  rw [hsq, c6_sum_deg_mul_pred_eq_sum_common_neighbors]
  have hdeg_sum : ∀ u : V, G.degree u =
      ∑ w ∈ (Finset.univ : Finset V).erase u, if G.Adj u w then 1 else 0 := by
    intro u
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun h => ⟨h.ne.symm, h⟩, fun h => h.2⟩
  have hcombine :
      (∑ u : V, ∑ w ∈ (Finset.univ : Finset V).erase u,
        ((Finset.univ : Finset V).filter fun v => G.Adj u v ∧ G.Adj w v).card) +
      ∑ u : V, G.degree u =
      ∑ u : V, ∑ w ∈ (Finset.univ : Finset V).erase u,
        (((Finset.univ : Finset V).filter fun v => G.Adj u v ∧ G.Adj w v).card +
          if G.Adj u w then 1 else 0) := by
    simp_rw [hdeg_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
  rw [hcombine]
  calc
    ∑ u : V, ∑ w ∈ (Finset.univ : Finset V).erase u,
        (((Finset.univ : Finset V).filter fun v => G.Adj u v ∧ G.Adj w v).card +
          if G.Adj u w then 1 else 0)
      ≤ ∑ u : V, ∑ _w ∈ (Finset.univ : Finset V).erase u, 1 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w hw => ?_
        have huw : u ≠ w := (Finset.ne_of_mem_erase hw).symm
        by_cases hadj : G.Adj u w
        · simp only [hadj, ↓reduceIte]
          have hzero : ((Finset.univ : Finset V).filter fun v => G.Adj u v ∧ G.Adj w v).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v _ ⟨huv, hwv⟩
            exact h3 (c6_three_mem_cycleLengths_of_triangle hadj hwv huv.symm)
          omega
        · simp only [hadj, ↓reduceIte, add_zero]
          refine Finset.card_le_one.mpr ?_
          intro v₁ hv₁ v₂ hv₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          by_contra hne
          exact h4 (c6_four_mem_cycleLengths_of_two_common_neighbors huw hne hv₁.1 hv₁.2 hv₂.1 hv₂.2)
    _ = ∑ u : V, ((Finset.univ : Finset V).erase u).card := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ _u : V, (Fintype.card V - 1) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    _ = Fintype.card V * (Fintype.card V - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

lemma c6_girth5_moore_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 3 ∉ G.cycleLengths) (h4 : 4 ∉ G.cycleLengths) :
    4 * G.edgeSet.ncard ^ 2 ≤ Fintype.card V ^ 2 * (Fintype.card V - 1) := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeSet.ncard :=
    c6_sum_degree_eq_twice_edgeSet_ncard G
  have hcs : (∑ v : V, G.degree v) ^ 2 ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := by
    simpa only [Finset.card_univ] using
      c6_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset V) (fun v => G.degree v)
  have hmoore := c6_girth5_sum_deg_sq_le G h3 h4
  have h4e : 4 * G.edgeSet.ncard ^ 2 = (∑ v : V, G.degree v) ^ 2 := by
    rw [hsum]; ring
  rw [h4e]
  calc
    (∑ v : V, G.degree v) ^ 2
      ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := hcs
    _ ≤ Fintype.card V * (Fintype.card V * (Fintype.card V - 1)) :=
        Nat.mul_le_mul_left _ hmoore
    _ = Fintype.card V ^ 2 * (Fintype.card V - 1) := by ring

lemma c6_erdos65_camp1_complete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hV : 0 < Fintype.card V) (he : d * Fintype.card V ≤ G.edgeSet.ncard) :
    ((d - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ≤
      ∑ᶠ (c : ℕ) (_ : c ∈ G.cycleLengths), (1 : ℝ) / (c : ℝ) := by
  obtain ⟨S, hSne, hdeg⟩ := c4_exists_subgraph_min_deg_ge G hV (by omega) he
  have : Nonempty (S : Set V) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  have hmin : ∀ v : (S : Set V), d ≤ (G.induce (S : Set V)).degree v := by
    intro v
    have h1 := c6_induce_degree_eq_card_filter G S v
    have h2 := hdeg v.1 v.2
    omega
  obtain ⟨C, hCcard, hCmem⟩ :=
    c5_longestPath_distinct_cycleLengths (G.induce (S : Set V)) hd hmin
  have hS_le : Fintype.card (S : Set V) ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  have hsum_ge : ((d - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ≤
      ∑ c ∈ C, (1 : ℝ) / (c : ℝ) := by
    have h1 : ((d - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) ≤
        (C.card : ℝ) * ((1 : ℝ) / (Fintype.card V : ℝ)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hCcard) hVpos.le
    have h2 : (C.card : ℝ) * ((1 : ℝ) / (Fintype.card V : ℝ)) ≤
        ∑ c ∈ C, (1 : ℝ) / (c : ℝ) := by
      have hterm : ∀ c ∈ C, (1 : ℝ) / (Fintype.card V : ℝ) ≤ (1 : ℝ) / (c : ℝ) := by
        intro c hc
        have h3c : 3 ≤ c := (hCmem c hc).2.1
        have hc_le : c ≤ Fintype.card V := le_trans (hCmem c hc).2.2 hS_le
        have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
        exact one_div_le_one_div_of_le hc_pos (Nat.cast_le.mpr hc_le)
      calc
        (C.card : ℝ) * ((1 : ℝ) / (Fintype.card V : ℝ))
          = ∑ _c ∈ C, (1 : ℝ) / (Fintype.card V : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ C, (1 : ℝ) / (c : ℝ) := Finset.sum_le_sum hterm
    exact le_trans h1 h2
  have hsub : (C : Set ℕ) ⊆ (G.induce (S : Set V)).cycleLengths := fun c hc => (hCmem c hc).1
  have hH := c3_sum_subset_le_finsum_cycleLengths (G.induce (S : Set V)) hsub
  have hmono := c3_finsum_cycleLengths_mono (SimpleGraph.Embedding.induce (S : Set V) (G := G))
  exact le_trans hsum_ge (le_trans hH hmono)

def c7_cutGraph {V : Type*} (G : SimpleGraph V) (col : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ col u ≠ col v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma c7_cycleLengths_mono_of_le {V : Type*} {H G : SimpleGraph V} (h : H ≤ G) :
    H.cycleLengths ⊆ G.cycleLengths := by
  rintro n ⟨v, p, hp, rfl⟩
  refine ⟨v, p.map (SimpleGraph.Hom.ofLE h), ?_, by simp only [SimpleGraph.Walk.length_map]⟩
  exact SimpleGraph.Walk.IsCycle.map (f := SimpleGraph.Hom.ofLE h) Function.injective_id hp

lemma c7_erdos65_dense_small_a_closure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : ℕ} (ha : 2 ≤ a) (ha4 : a ≤ 4)
    (hcase : (a = 2 ∧ 4 ≤ Fintype.card V ∧ Fintype.card V ≤ 12 ∧
              2 * (Fintype.card V - 2) ≤ G.edgeSet.ncard) ∨
             (3 ∈ G.cycleLengths ∧
              Fintype.card V ^ 2 * (Fintype.card V - 1) +
              2 * Fintype.card V * G.edgeSet.ncard < 4 * G.edgeSet.ncard ^ 2)) :
    (∑ j ∈ Finset.Icc (2 : ℕ) a, (1 : ℝ) / (2 * (j : ℝ))) ≤
      ∑ᶠ (c : ℕ) (_ : c ∈ G.cycleLengths), (1 : ℝ) / (c : ℝ) := by
  rcases hcase with ⟨rfl, hn4, hn12, he⟩ | ⟨h3, hreiman⟩
  · have h34 : 3 ∈ G.cycleLengths ∨ 4 ∈ G.cycleLengths := by
      by_contra hnot
      have hnot3 : 3 ∉ G.cycleLengths := fun h => hnot (Or.inl h)
      have hnot4 : 4 ∉ G.cycleLengths := fun h => hnot (Or.inr h)
      have hmoore := c6_girth5_moore_bound G hnot3 hnot4
      have hsq : 4 * (2 * (Fintype.card V - 2)) ^ 2 ≤ 4 * G.edgeSet.ncard ^ 2 := by
        nlinarith
      have hcontra : 4 * (2 * (Fintype.card V - 2)) ^ 2 ≤
          Fintype.card V ^ 2 * (Fintype.card V - 1) := le_trans hsq hmoore
      set n := Fintype.card V with hn
      interval_cases n <;> omega
    exact c6_erdos65_small_a_closure_girth4 G h34
  · have h4 : 4 ∈ G.cycleLengths := by
      by_contra hnot4
      have hbd := c6_c4_free_edge_sq_bound G hnot4
      omega
    have hsub : (∑ c ∈ ({3, 4} : Finset ℕ), (1 : ℝ) / (c : ℝ)) ≤
        ∑ᶠ (c : ℕ) (_ : c ∈ G.cycleLengths), (1 : ℝ) / (c : ℝ) := by
      apply c3_sum_subset_le_finsum_cycleLengths G (s := ({3, 4} : Finset ℕ))
      intro c hc
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl
      · exact h3
      · exact h4
    have hlhs : (∑ j ∈ Finset.Icc (2 : ℕ) a, (1 : ℝ) / (2 * (j : ℝ))) ≤
        ∑ c ∈ ({3, 4} : Finset ℕ), (1 : ℝ) / (c : ℝ) := by
      interval_cases a
      · rw [show Finset.Icc (2 : ℕ) 2 = {2} by decide]; norm_num
      · rw [show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide]; norm_num
      · rw [show Finset.Icc (2 : ℕ) 4 = {2, 3, 4} by decide]; norm_num
    exact le_trans hlhs hsub

def c7_bfsLayer {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v₀ : W) : ℕ → Finset W
  | 0 => {v₀}
  | k + 1 => c6_bfsBall H v₀ (k + 1) \ c6_bfsBall H v₀ k

lemma c7_bfsBall_mono_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v₀ : W) {m n : ℕ} (h : m ≤ n) :
    c6_bfsBall H v₀ m ⊆ c6_bfsBall H v₀ n := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih (c6_bfsBall_mono H v₀ _)

lemma c7_bfsLayer_subset_ball {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v₀ : W) (k : ℕ) :
    c7_bfsLayer H v₀ k ⊆ c6_bfsBall H v₀ k := by
  cases k with
  | zero => exact Finset.Subset.rfl
  | succ k => exact Finset.sdiff_subset

lemma c7_bfsLayer_disjoint {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v₀ : W) {m n : ℕ} (h : m < n) :
    Disjoint (c7_bfsLayer H v₀ m) (c7_bfsLayer H v₀ n) := by
  cases n with
  | zero => omega
  | succ k =>
    have hmk : m ≤ k := Nat.lt_succ_iff.mp h
    refine Finset.disjoint_left.mpr ?_
    intro x hxm hxn
    have hxb : x ∈ c6_bfsBall H v₀ k :=
      c7_bfsBall_mono_le H v₀ hmk (c7_bfsLayer_subset_ball H v₀ m hxm)
    exact (Finset.mem_sdiff.mp hxn).2 hxb

lemma c7_bfsLayer_color {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) :
    ∀ (k : ℕ) {x : W}, x ∈ c7_bfsLayer H v₀ k →
      col x = if k % 2 = 0 then col v₀ else !col v₀ := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [c7_bfsLayer, Finset.mem_singleton] at hx
    subst hx
    simp only [Nat.zero_mod, ↓reduceIte]
  | succ k ih =>
    intro x hx
    have hmem := Finset.mem_sdiff.mp hx
    have hx_in : x ∈ c6_bfsBall H v₀ (k + 1) := hmem.1
    have hx_out : x ∉ c6_bfsBall H v₀ k := hmem.2
    simp only [c6_bfsBall, Finset.mem_union, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset] at hx_in
    rcases hx_in with h_in_k | ⟨u, hu_ball, hadj⟩
    · exact (hx_out h_in_k).elim
    · have hu_layer : u ∈ c7_bfsLayer H v₀ k := by
        cases k with
        | zero => exact hu_ball
        | succ m =>
          refine Finset.mem_sdiff.mpr ⟨hu_ball, ?_⟩
          intro hu_m
          exact hx_out (c6_bfsBall_mem_succ_of_adj H v₀ m hu_m hadj)
      have hcu := ih hu_layer
      have hne := hcol u x hadj
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hk, ↓reduceIte] at hcu
        simp only [hk1, ↓reduceIte]
        rw [hcu] at hne
        cases h0 : col v₀ <;> cases hx0 : col x <;> simp_all
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, ↓reduceIte] at hcu
        simp only [hk1, ↓reduceIte]
        rw [hcu] at hne
        cases h0 : col v₀ <;> cases hx0 : col x <;> simp_all

lemma c7_bfsLayer_no_intra_edge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) (k : ℕ) {u w : W} (hu : u ∈ c7_bfsLayer H v₀ k) (hw : w ∈ c7_bfsLayer H v₀ k) :
    ¬H.Adj u w := by
  intro hadj
  have h1 := c7_bfsLayer_color H col hcol v₀ k hu
  have h2 := c7_bfsLayer_color H col hcol v₀ k hw
  exact hcol u w hadj (h1.trans h2.symm)

lemma c7_bfsLayer_adj_mem {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) {k : ℕ} (hk : 1 ≤ k) {u w : W}
    (hu : u ∈ c7_bfsLayer H v₀ k) (hadj : H.Adj u w) :
    w ∈ c7_bfsLayer H v₀ (k - 1) ∪ c7_bfsLayer H v₀ (k + 1) := by
  have hw_succ : w ∈ c6_bfsBall H v₀ (k + 1) :=
    c6_bfsBall_mem_succ_of_adj H v₀ k (c7_bfsLayer_subset_ball H v₀ k hu) hadj
  by_cases hwk : w ∈ c6_bfsBall H v₀ k
  · cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Finset.mem_union]
      left
      by_cases hwm : w ∈ c6_bfsBall H v₀ m
      · cases m with
        | zero => exact hwm
        | succ r =>
          refine Finset.mem_sdiff.mpr ⟨hwm, ?_⟩
          intro hwr
          have hu_in : u ∈ c6_bfsBall H v₀ (r + 1) :=
            c6_bfsBall_mem_succ_of_adj H v₀ r hwr hadj.symm
          exact (Finset.mem_sdiff.mp hu).2 hu_in
      · have hw_layer : w ∈ c7_bfsLayer H v₀ (m + 1) := Finset.mem_sdiff.mpr ⟨hwk, hwm⟩
        exact (c7_bfsLayer_no_intra_edge H col hcol v₀ (m + 1) hu hw_layer hadj).elim
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw_succ, hwk⟩)

lemma c7_bipartite_induce_edgeSet_ncard {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (A B : Finset W) (hdisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬H.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬H.Adj u v) :
    (H.induce ((A ∪ B : Finset W) : Set W)).edgeSet.ncard =
      ∑ u ∈ A, (B.filter (H.Adj u)).card := by
  have htwice := c6_sum_degree_eq_twice_edgeSet_ncard (H.induce ((A ∪ B : Finset W) : Set W))
  have hsum_deg :
      ∑ v : ((A ∪ B : Finset W) : Set W), (H.induce ((A ∪ B : Finset W) : Set W)).degree v =
      ∑ v ∈ A ∪ B, ((A ∪ B).filter (H.Adj v)).card := by
    rw [← Finset.sum_coe_sort (A ∪ B) (fun v => ((A ∪ B).filter (H.Adj v)).card)]
    refine Finset.sum_congr rfl ?_
    intro v _
    exact c6_induce_degree_eq_card_filter H (A ∪ B) v
  rw [hsum_deg, Finset.sum_union hdisj] at htwice
  have hsumA : ∑ v ∈ A, ((A ∪ B).filter (H.Adj v)).card = ∑ v ∈ A, (B.filter (H.Adj v)).card := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hwA | hwB, hadj⟩
      · exact (hA v hv w hwA hadj).elim
      · exact ⟨hwB, hadj⟩
    · rintro ⟨hwB, hadj⟩
      exact ⟨Or.inr hwB, hadj⟩
  have hsumB : ∑ v ∈ B, ((A ∪ B).filter (H.Adj v)).card = ∑ v ∈ B, (A.filter (H.Adj v)).card := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hwA | hwB, hadj⟩
      · exact ⟨hwA, hadj⟩
      · exact (hB v hv w hwB hadj).elim
    · rintro ⟨hwA, hadj⟩
      exact ⟨Or.inl hwA, hadj⟩
  have hsymm : ∑ v ∈ B, (A.filter (H.Adj v)).card = ∑ u ∈ A, (B.filter (H.Adj u)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro u _
    refine Finset.sum_congr rfl ?_
    intro v _
    simp only [H.adj_comm]
  rw [hsumA, hsumB, hsymm] at htwice
  omega

lemma c7_exists_bipartite_subgraph_half_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ col : V → Bool, G.edgeSet.ncard ≤ 2 * (c7_cutGraph G col).edgeSet.ncard := by
  classical
  let ind : (V → Bool) → V → V → ℕ :=
    fun col u w => if G.Adj u w ∧ col u ≠ col w then 1 else 0
  let score : (V → Bool) → ℕ := fun col => ∑ u : V, ∑ w : V, ind col u w
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨col, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool)) score hne
  refine ⟨col, ?_⟩
  have hdeg_le : ∀ v : V, G.degree v ≤ 2 * (c7_cutGraph G col).degree v := by
    intro v
    let col' : V → Bool := Function.update col v (!col v)
    have hscore_le : score col' ≤ score col := hmax col' (Finset.mem_univ col')
    have hind_diag : ∀ c : V → Bool, ind c v v = 0 := by
      intro c
      simp only [ind, G.loopless.irrefl v, false_and, ↓reduceIte]
    have hsplit : ∀ c : V → Bool,
        score c = 2 * (∑ w : V, ind c v w) +
          ∑ u ∈ Finset.univ.erase v, ∑ w ∈ Finset.univ.erase v, ind c u w := by
      intro c
      have h1 : score c = (∑ w : V, ind c v w) +
          ∑ u ∈ Finset.univ.erase v, ∑ w : V, ind c u w := by
        dsimp only [score]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
      have h2 : ∑ u ∈ Finset.univ.erase v, ∑ w : V, ind c u w =
          (∑ u ∈ Finset.univ.erase v, ind c u v) +
          ∑ u ∈ Finset.univ.erase v, ∑ w ∈ Finset.univ.erase v, ind c u w := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro u _
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
      have h3 : ∑ u ∈ Finset.univ.erase v, ind c u v = ∑ w : V, ind c v w := by
        have h3a : ∑ u ∈ Finset.univ.erase v, ind c u v = ∑ u : V, ind c u v := by
          have := Finset.add_sum_erase Finset.univ (fun u => ind c u v) (Finset.mem_univ v)
          rw [hind_diag c, zero_add] at this
          exact this
        rw [h3a]
        refine Finset.sum_congr rfl ?_
        intro u _
        simp only [ind, G.adj_comm, ne_comm]
      omega
    have hrest :
        ∑ u ∈ Finset.univ.erase v, ∑ w ∈ Finset.univ.erase v, ind col' u w =
        ∑ u ∈ Finset.univ.erase v, ∑ w ∈ Finset.univ.erase v, ind col u w := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      refine Finset.sum_congr rfl ?_
      intro w hw
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      simp only [ind, col', Function.update_of_ne huv, Function.update_of_ne hwv]
    have hflip : ∑ w : V, ind col' v w =
        ∑ w : V, if G.Adj v w ∧ col v = col w then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro w _
      by_cases hwv : w = v
      · subst hwv
        simp only [ind, G.loopless.irrefl w, false_and, ↓reduceIte]
      · have hbool : ((!col v) ≠ col w) ↔ (col v = col w) := by
          cases col v <;> cases col w <;> decide
        simp only [ind, col', Function.update_self, Function.update_of_ne hwv, hbool]
    have hsum_deg :
        (∑ w : V, ind col v w) + (∑ w : V, if G.Adj v w ∧ col v = col w then 1 else 0) =
        G.degree v := by
      rw [← Finset.sum_add_distrib, ← G.card_neighborFinset_eq_degree (v := v)]
      rw [Finset.card_eq_sum_ones]
      have hnf : ∑ w ∈ G.neighborFinset v, (1 : ℕ) =
          ∑ w : V, if G.Adj v w then 1 else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hnf]
      refine Finset.sum_congr rfl ?_
      intro w _
      by_cases hadj : G.Adj v w
      · by_cases heq : col v = col w
        · simp only [ind, hadj, heq, ne_eq, not_true_eq_false, and_false, ↓reduceIte, and_self, zero_add]
        · simp only [ind, hadj, heq, ne_eq, not_false_eq_true, and_self, ↓reduceIte, and_false, add_zero]
      · simp only [ind, hadj, false_and, ↓reduceIte, add_zero]
    have hcut_deg : ∑ w : V, ind col v w = (c7_cutGraph G col).degree v := by
      rw [← (c7_cutGraph G col).card_neighborFinset_eq_degree (v := v), Finset.card_eq_sum_ones]
      have hnf : ∑ w ∈ (c7_cutGraph G col).neighborFinset v, (1 : ℕ) =
          ∑ w : V, ind col v w := by
        dsimp only [ind]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Iff.rfl
      exact hnf.symm
    have hsc1 := hsplit col
    have hsc2 := hsplit col'
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hdeg_le v)
  rw [← Finset.mul_sum] at hsum
  rw [c6_sum_degree_eq_twice_edgeSet_ncard G,
      c6_sum_degree_eq_twice_edgeSet_ncard (c7_cutGraph G col)] at hsum
  omega

lemma c7_bfsLayer_one {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v₀ : W) :
    c7_bfsLayer H v₀ 1 = H.neighborFinset v₀ := by
  ext x
  simp only [c7_bfsLayer, c6_bfsBall, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hx | ⟨u, rfl, hadj⟩, hne⟩
    · exact (hne hx).elim
    · exact hadj
  · intro hadj
    exact ⟨Or.inr ⟨v₀, rfl, hadj⟩, (H.ne_of_adj hadj).symm⟩

lemma c7_bfsLayer_degree_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) {k : ℕ} (hk : 1 ≤ k) {u : W} (hu : u ∈ c7_bfsLayer H v₀ k) :
    H.degree u =
      ((c7_bfsLayer H v₀ (k - 1)).filter (H.Adj u)).card +
      ((c7_bfsLayer H v₀ (k + 1)).filter (H.Adj u)).card := by
  rw [← H.card_neighborFinset_eq_degree (v := u)]
  have hdisj : Disjoint ((c7_bfsLayer H v₀ (k - 1)).filter (H.Adj u))
      ((c7_bfsLayer H v₀ (k + 1)).filter (H.Adj u)) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw1 hw2
    exact Finset.disjoint_left.mp (c7_bfsLayer_disjoint H v₀ (by omega : k - 1 < k + 1))
      (Finset.mem_filter.mp hw1).1 (Finset.mem_filter.mp hw2).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext w
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hadj
    have hw := c7_bfsLayer_adj_mem H col hcol v₀ hk hu hadj
    simp only [Finset.mem_union] at hw
    rcases hw with hw1 | hw2
    · exact Or.inl ⟨hw1, hadj⟩
    · exact Or.inr ⟨hw2, hadj⟩
  · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj

lemma c8_bfs_growth_threshold_dense_layer {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) {D : ℕ} (hD : 5 ≤ D) (hdeg : ∀ u : W, D ≤ H.degree u) :
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ (j = i - 1 ∨ j = i) ∧
      2 ^ (i - 1) * D ≤ (c7_bfsLayer H v₀ i).card ∧
      2 * D * ((c7_bfsLayer H v₀ j).card + (c7_bfsLayer H v₀ (j + 1)).card) ≤
        9 * (H.induce (↑(c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1)) : Set W)).edgeSet.ncard := by
  classical
  set L : ℕ → Finset W := c7_bfsLayer H v₀ with hL
  have hL1_card : D ≤ (L 1).card := by
    rw [hL, c7_bfsLayer_one, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v₀
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (L (k + 1)).card < 2 * (L k).card := by
    by_contra hall
    have hall' : ∀ k : ℕ, 1 ≤ k → 2 * (L k).card ≤ (L (k + 1)).card :=
      fun k hk => le_of_not_gt (fun hlt => hall ⟨k, hk, hlt⟩)
    have hgrow : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) * D ≤ (L k).card := by
      intro k
      induction k with
      | zero => intro h0; omega
      | succ m ih =>
        intro hm
        cases m with
        | zero =>
          simp only [Nat.sub_self, pow_zero, one_mul]
          exact hL1_card
        | succ r =>
          have hstep := hall' (r + 1) (by omega)
          have hr := ih (by omega)
          have hpow : 2 ^ (r + 1 + 1 - 1) = 2 * 2 ^ (r + 1 - 1) := by
            have h1 : r + 1 + 1 - 1 = (r + 1 - 1) + 1 := by omega
            rw [h1, pow_succ']
          rw [hpow]
          nlinarith
    have hbig := hgrow (Fintype.card W + 1) (by omega)
    have hsub : (L (Fintype.card W + 1)).card ≤ Fintype.card W := Finset.card_le_univ _
    have hlt : Fintype.card W < 2 ^ (Fintype.card W) := Nat.lt_two_pow_self
    have hsub1 : Fintype.card W + 1 - 1 = Fintype.card W := by omega
    rw [hsub1] at hbig
    nlinarith
  let i : ℕ := Nat.find hex
  have hi : 1 ≤ i ∧ (L (i + 1)).card < 2 * (L i).card := Nat.find_spec hex
  have hmin : ∀ m : ℕ, 1 ≤ m → m < i → 2 * (L m).card ≤ (L (m + 1)).card :=
    fun m hm hmi => le_of_not_gt (fun hlt => Nat.find_min hex hmi ⟨hm, hlt⟩)
  have hgrow_le : ∀ m : ℕ, 1 ≤ m → m ≤ i → 2 ^ (m - 1) * D ≤ (L m).card := by
    intro m
    induction m with
    | zero => intro h0 _; omega
    | succ r ih =>
      intro hr1 hri
      cases r with
      | zero =>
        simp only [Nat.sub_self, pow_zero, one_mul]
        exact hL1_card
      | succ s =>
        have hstep := hmin (s + 1) (by omega) (by omega)
        have hs := ih (by omega) (by omega)
        have hpow : 2 ^ (s + 1 + 1 - 1) = 2 * 2 ^ (s + 1 - 1) := by
          have h1 : s + 1 + 1 - 1 = (s + 1 - 1) + 1 := by omega
          rw [h1, pow_succ']
        rw [hpow]
        nlinarith
  have hgrowth : 2 ^ (i - 1) * D ≤ (L i).card := hgrow_le i hi.1 le_rfl
  set E1 := (H.induce (↑(L (i - 1) ∪ L i) : Set W)).edgeSet.ncard with hE1_def
  set E2 := (H.induce (↑(L i ∪ L (i + 1)) : Set W)).edgeSet.ncard with hE2_def
  have hE1 : E1 = ∑ u ∈ L i, ((L (i - 1)).filter (H.Adj u)).card := by
    rw [hE1_def, Finset.union_comm]
    exact c7_bipartite_induce_edgeSet_ncard H (L i) (L (i - 1))
      (c7_bfsLayer_disjoint H v₀ (by omega : i - 1 < i)).symm
      (fun u hu v hv => c7_bfsLayer_no_intra_edge H col hcol v₀ i hu hv)
      (fun u hu v hv => c7_bfsLayer_no_intra_edge H col hcol v₀ (i - 1) hu hv)
  have hE2 : E2 = ∑ u ∈ L i, ((L (i + 1)).filter (H.Adj u)).card := by
    rw [hE2_def]
    exact c7_bipartite_induce_edgeSet_ncard H (L i) (L (i + 1))
      (c7_bfsLayer_disjoint H v₀ (by omega : i < i + 1))
      (fun u hu v hv => c7_bfsLayer_no_intra_edge H col hcol v₀ i hu hv)
      (fun u hu v hv => c7_bfsLayer_no_intra_edge H col hcol v₀ (i + 1) hu hv)
  have hsum : D * (L i).card ≤ E1 + E2 := by
    calc
      D * (L i).card = ∑ _u ∈ L i, D := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ L i, H.degree u := Finset.sum_le_sum (fun u _ => hdeg u)
      _ = ∑ u ∈ L i, (((L (i - 1)).filter (H.Adj u)).card + ((L (i + 1)).filter (H.Adj u)).card) := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        exact c7_bfsLayer_degree_eq H col hcol v₀ hi.1 hu
      _ = E1 + E2 := by
        rw [Finset.sum_add_distrib, ← hE1, ← hE2]
  by_cases hcase : D * (L i).card ≤ 3 * E1
  · have hi2 : 2 ≤ i := by
      by_contra hlt
      have hi1 : i = 1 := by omega
      have hE1_le : E1 ≤ (L 1).card := by
        rw [hE1, hi1]
        have hL0 : L 0 = {v₀} := rfl
        calc
          ∑ u ∈ L 1, ((L (1 - 1)).filter (H.Adj u)).card
            ≤ ∑ _u ∈ L 1, 1 := by
              refine Finset.sum_le_sum (fun u _ => ?_)
              have hcard_le : ((L 0).filter (H.Adj u)).card ≤ (L 0).card :=
                Finset.card_filter_le _ _
              rw [hL0, Finset.card_singleton] at hcard_le
              exact hcard_le
          _ = (L 1).card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [hi1] at hcase
      nlinarith
    have hsucc : i - 1 + 1 = i := by omega
    have hprev : 2 * (L (i - 1)).card ≤ (L i).card := by
      have htmp := hmin (i - 1) (by omega) (by omega)
      rw [hsucc] at htmp
      exact htmp
    refine ⟨i, i - 1, hi.1, by omega, Or.inl rfl, hgrowth, ?_⟩
    rw [hsucc]
    change 2 * D * ((L (i - 1)).card + (L i).card) ≤ 9 * E1
    nlinarith
  · refine ⟨i, i, hi.1, hi.1, Or.inr rfl, hgrowth, ?_⟩
    change 2 * D * ((L i).card + (L (i + 1)).card) ≤ 9 * E2
    nlinarith

lemma c8_bfs_layer_peeled_core {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) {D : ℕ} (hD : 5 ≤ D) (hdeg : ∀ u : W, D ≤ H.degree u) :
    ∃ (i j : ℕ) (S : Finset W), 1 ≤ i ∧ 1 ≤ j ∧ (j = i - 1 ∨ j = i) ∧
      2 ^ (i - 1) * D ≤ (c7_bfsLayer H v₀ i).card ∧
      S.Nonempty ∧ S ⊆ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1) ∧
      (∀ u ∈ S, 2 * D / 9 + 1 ≤ (S.filter (H.Adj u)).card) ∧
      (S ∩ c7_bfsLayer H v₀ j).Nonempty ∧ (S ∩ c7_bfsLayer H v₀ (j + 1)).Nonempty := by
  classical
  rcases c8_bfs_growth_threshold_dense_layer H col hcol v₀ hD hdeg with
    ⟨i, j, hi, hj, hji, hgrowth, hdense⟩
  set L : ℕ → Finset W := c7_bfsLayer H v₀ with hL
  set U : Finset W := L j ∪ L (j + 1) with hU
  have hdisj : Disjoint (L j) (L (j + 1)) := c7_bfsLayer_disjoint H v₀ (by omega : j < j + 1)
  have hU_card : U.card = (L j).card + (L (j + 1)).card := Finset.card_union_of_disjoint hdisj
  have hcard_coe : Fintype.card (U : Set W) = U.card := Fintype.card_coe U
  have hLi_sub : L i ⊆ U := by
    rcases hji with rfl | rfl
    · have hsucc : i - 1 + 1 = i := by omega
      rw [hU, hsucc]
      exact Finset.subset_union_right
    · rw [hU]
      exact Finset.subset_union_left
  have hLi_pos : 0 < (L i).card := by
    have hpow : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
    nlinarith
  have hU_pos : 0 < Fintype.card (U : Set W) := by
    rw [hcard_coe]
    exact lt_of_lt_of_le hLi_pos (Finset.card_le_card hLi_sub)
  set d : ℕ := 2 * D / 9 with hd_def
  have hd : 1 ≤ d := by omega
  have he : d * Fintype.card (U : Set W) ≤ (H.induce (U : Set W)).edgeSet.ncard := by
    rw [hcard_coe, hU_card]
    have h9d : 9 * d ≤ 2 * D := by omega
    have hmul : 9 * (d * ((L j).card + (L (j + 1)).card)) ≤
        2 * D * ((L j).card + (L (j + 1)).card) := by
      calc
        9 * (d * ((L j).card + (L (j + 1)).card))
          = (9 * d) * ((L j).card + (L (j + 1)).card) := by ring
        _ ≤ (2 * D) * ((L j).card + (L (j + 1)).card) := Nat.mul_le_mul_right _ h9d
    omega
  rcases c4_exists_subgraph_min_deg_ge (H.induce (U : Set W)) hU_pos hd he with
    ⟨T, hTne, hTdeg⟩
  set S : Finset W := T.image Subtype.val with hS_def
  have hSne : S.Nonempty := hTne.image Subtype.val
  have hSsub : S ⊆ U := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, _hvT, rfl⟩
    exact v.2
  have hSdeg : ∀ u ∈ S, d + 1 ≤ (S.filter (H.Adj u)).card := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, hvT, rfl⟩
    have himg : (T.filter ((H.induce (U : Set W)).Adj v)).image Subtype.val =
        S.filter (H.Adj v.1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.induce_adj, hS_def]
      constructor
      · rintro ⟨w, ⟨hwT, hadj⟩, rfl⟩
        exact ⟨⟨w, hwT, rfl⟩, hadj⟩
      · rintro ⟨⟨w, hwT, rfl⟩, hadj⟩
        exact ⟨w, ⟨hwT, hadj⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    exact hTdeg v hvT
  have hSinter : (S ∩ L j).Nonempty ∧ (S ∩ L (j + 1)).Nonempty := by
    rcases hSne with ⟨u, huS⟩
    have hdeg_u : 1 ≤ (S.filter (H.Adj u)).card := by
      have := hSdeg u huS
      omega
    rcases Finset.card_pos.mp (by omega : 0 < (S.filter (H.Adj u)).card) with ⟨w, hw⟩
    simp only [Finset.mem_filter] at hw
    rcases hw with ⟨hwS, hadj⟩
    have huU : u ∈ L j ∪ L (j + 1) := hSsub huS
    have hwU : w ∈ L j ∪ L (j + 1) := hSsub hwS
    rcases Finset.mem_union.mp huU with huL | huR
    · refine ⟨⟨u, Finset.mem_inter.mpr ⟨huS, huL⟩⟩, ?_⟩
      rcases Finset.mem_union.mp hwU with hwL | hwR
      · exact absurd hadj (c7_bfsLayer_no_intra_edge H col hcol v₀ j huL hwL)
      · exact ⟨w, Finset.mem_inter.mpr ⟨hwS, hwR⟩⟩
    · refine ⟨?_, ⟨u, Finset.mem_inter.mpr ⟨huS, huR⟩⟩⟩
      rcases Finset.mem_union.mp hwU with hwL | hwR
      · exact ⟨w, Finset.mem_inter.mpr ⟨hwS, hwL⟩⟩
      · exact absurd hadj (c7_bfsLayer_no_intra_edge H col hcol v₀ (j + 1) huR hwR)
  exact ⟨i, j, S, hi, hj, hji, hgrowth, hSne, hSsub, hSdeg, hSinter.1, hSinter.2⟩

open Classical in
lemma c8_toy_bipartition_diff_prefix_card_aux (g : ℕ → Bool) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (h01 : g 0 ≠ g 1) :
    ℓ ≤ 2 * ((Finset.Icc 1 ℓ).filter (fun d =>
      ∃ a ∈ Finset.range (ℓ + 1), a + d ≤ ℓ ∧ g a ≠ g (a + d))).card := by
  set S := (Finset.Icc 1 ℓ).filter (fun d =>
    ∃ a ∈ Finset.range (ℓ + 1), a + d ≤ ℓ ∧ g a ≠ g (a + d)) with hS
  by_cases h0ℓ : g 0 ≠ g ℓ
  · have hmem : ℓ ∈ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨hℓ, le_rfl⟩, 0, by omega, by omega, by simpa using h0ℓ⟩
    set S' := S.erase ℓ with hS'
    have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one hmem
    have hsub : Finset.Icc 1 (ℓ - 1) ⊆ S' ∪ S'.image (fun d => ℓ - d) := by
      intro x hx
      simp only [Finset.mem_Icc] at hx
      simp only [Finset.mem_union, Finset.mem_image]
      by_cases h0x : g 0 ≠ g x
      · left
        simp only [hS', Finset.mem_erase, hS, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        exact ⟨by omega, ⟨⟨hx.1, by omega⟩, 0, by omega, by omega, by simpa using h0x⟩⟩
      · right
        have hxℓ : g x ≠ g ℓ := by
          intro heq
          exact h0ℓ ((not_ne_iff.mp h0x).trans heq)
        refine ⟨ℓ - x, ?_, by omega⟩
        simp only [hS', Finset.mem_erase, hS, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        refine ⟨by omega, ⟨⟨by omega, by omega⟩, x, by omega, by omega, ?_⟩⟩
        have heq : x + (ℓ - x) = ℓ := by omega
        rw [heq]
        exact hxℓ
    have hle := Finset.card_le_card hsub
    have hunion := Finset.card_union_le S' (S'.image (fun d => ℓ - d))
    have himg := Finset.card_image_le (s := S') (f := fun d => ℓ - d)
    have hIcc : (Finset.Icc 1 (ℓ - 1)).card = ℓ - 1 := by
      rw [Nat.card_Icc]
      omega
    omega
  · have h0ℓ_eq : g 0 = g ℓ := not_ne_iff.mp h0ℓ
    have hℓ2 : 2 ≤ ℓ := by
      by_contra hlt
      have h1 : ℓ = 1 := by omega
      subst h1
      exact h01 h0ℓ_eq
    have h1ℓ : g 1 ≠ g ℓ := by
      rw [← h0ℓ_eq]
      exact h01.symm
    have hmem : ℓ - 1 ∈ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, 1, by omega, by omega, ?_⟩
      have heq : 1 + (ℓ - 1) = ℓ := by omega
      rw [heq]
      exact h1ℓ
    set S' := S.erase (ℓ - 1) with hS'
    have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one hmem
    have hsub : Finset.Icc 2 (ℓ - 1) ⊆ S'.image (fun d => d + 1) ∪ S'.image (fun d => ℓ - d) := by
      intro x hx
      simp only [Finset.mem_Icc] at hx
      simp only [Finset.mem_union, Finset.mem_image]
      by_cases h1x : g 1 ≠ g x
      · left
        refine ⟨x - 1, ?_, by omega⟩
        simp only [hS', Finset.mem_erase, hS, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        refine ⟨by omega, ⟨⟨by omega, by omega⟩, 1, by omega, by omega, ?_⟩⟩
        have heq : 1 + (x - 1) = x := by omega
        rw [heq]
        exact h1x
      · right
        have hxℓ : g x ≠ g ℓ := by
          intro heq
          exact h1ℓ ((not_ne_iff.mp h1x).trans heq)
        refine ⟨ℓ - x, ?_, by omega⟩
        simp only [hS', Finset.mem_erase, hS, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        refine ⟨by omega, ⟨⟨by omega, by omega⟩, x, by omega, by omega, ?_⟩⟩
        have heq : x + (ℓ - x) = ℓ := by omega
        rw [heq]
        exact hxℓ
    have hle := Finset.card_le_card hsub
    have hunion := Finset.card_union_le (S'.image (fun d => d + 1)) (S'.image (fun d => ℓ - d))
    have himg1 := Finset.card_image_le (s := S') (f := fun d => d + 1)
    have himg2 := Finset.card_image_le (s := S') (f := fun d => ℓ - d)
    have hIcc : (Finset.Icc 2 (ℓ - 1)).card = ℓ - 2 := by
      rw [Nat.card_Icc]
      omega
    omega

open Classical in
lemma c8_toy_bipartition_diff_prefix_card (f : ℕ → Bool) {m : ℕ}
    (hflip : ∃ t < m, f t ≠ f (t + 1)) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * ℓ ≤ m + 2 →
      ℓ ≤ 2 * ((Finset.Icc 1 ℓ).filter (fun d =>
        ∃ a ∈ Finset.range (m + 1), a + d ≤ m ∧ f a ≠ f (a + d))).card := by
  rcases hflip with ⟨t, htm, hft⟩
  intro ℓ hℓ h2ℓ
  by_cases hright : t + ℓ ≤ m
  · have haux := c8_toy_bipartition_diff_prefix_card_aux (fun k => f (t + k)) hℓ (by simpa using hft)
    have hsub : (Finset.Icc 1 ℓ).filter (fun d =>
        ∃ a ∈ Finset.range (ℓ + 1), a + d ≤ ℓ ∧ f (t + a) ≠ f (t + (a + d))) ⊆
        (Finset.Icc 1 ℓ).filter (fun d =>
        ∃ a ∈ Finset.range (m + 1), a + d ≤ m ∧ f a ≠ f (a + d)) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
      rcases hd with ⟨hdI, a, ha, had, hne⟩
      refine ⟨hdI, t + a, by omega, by omega, ?_⟩
      have heq : t + a + d = t + (a + d) := by omega
      rw [heq]
      exact hne
    have hle := Finset.card_le_card hsub
    omega
  · have hleft : ℓ ≤ t + 1 := by omega
    have h01 : f (t + 1 - 0) ≠ f (t + 1 - 1) := by
      simpa using hft.symm
    have haux := c8_toy_bipartition_diff_prefix_card_aux (fun k => f (t + 1 - k)) hℓ h01
    have hsub : (Finset.Icc 1 ℓ).filter (fun d =>
        ∃ a ∈ Finset.range (ℓ + 1), a + d ≤ ℓ ∧ f (t + 1 - a) ≠ f (t + 1 - (a + d))) ⊆
        (Finset.Icc 1 ℓ).filter (fun d =>
        ∃ a ∈ Finset.range (m + 1), a + d ≤ m ∧ f a ≠ f (a + d)) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
      rcases hd with ⟨hdI, a, ha, had, hne⟩
      refine ⟨hdI, t + 1 - (a + d), by omega, by omega, ?_⟩
      have heq : t + 1 - (a + d) + d = t + 1 - a := by omega
      rw [heq]
      exact hne.symm
    have hle := Finset.card_le_card hsub
    omega

lemma c8_abel_summation_Icc (F w : ℕ → ℝ) (hF0 : F 0 = 0) :
    ∀ M : ℕ,
      ∑ ℓ ∈ Finset.Icc 1 M, (F ℓ - F (ℓ - 1)) * w ℓ =
        F M * w M + ∑ ℓ ∈ Finset.Icc 1 (M - 1), F ℓ * (w ℓ - w (ℓ + 1)) := by
  intro M
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
      hF0, zero_mul, Nat.zero_sub, add_zero]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
        hF0, sub_zero, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero]
    | succ m =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih]
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub2 : m + 1 - 1 = m := by omega
      rw [hsub1, hsub2]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      ring

lemma c8_abel_recip_lower_of_prefix_density (D : Finset ℕ) (h M : ℕ)
    (hdens : ∀ ℓ ∈ Finset.Icc 1 M, ℓ ≤ 2 * (D ∩ Finset.Icc 1 ℓ).card) :
    (1 / 4 : ℝ) * ∑ ℓ ∈ Finset.Icc 1 M, (1 : ℝ) / ((h : ℝ) + (ℓ : ℝ)) ≤
      ∑ d ∈ D ∩ Finset.Icc 1 M, (1 : ℝ) / (2 * (h : ℝ) + 2 * (d : ℝ)) := by
  set F : ℕ → ℝ := fun ℓ => ((D ∩ Finset.Icc 1 ℓ).card : ℝ) with hF
  set G : ℕ → ℝ := fun ℓ => (ℓ : ℝ) / 2 with hG
  set w : ℕ → ℝ := fun ℓ => (1 : ℝ) / (2 * (h : ℝ) + 2 * (ℓ : ℝ)) with hw
  have hF0 : F 0 = 0 := by
    simp only [hF, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.inter_empty,
      Finset.card_empty, Nat.cast_zero]
  have hG0 : G 0 = 0 := by
    simp only [hG, Nat.cast_zero, zero_div]
  have hF_step : ∀ ℓ : ℕ, 1 ≤ ℓ →
      (F ℓ - F (ℓ - 1)) * w ℓ = if ℓ ∈ D then w ℓ else 0 := by
    intro ℓ hℓ
    have hIcc : Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : ℓ ∉ D ∩ Finset.Icc 1 (ℓ - 1) := by
      simp only [Finset.mem_inter, Finset.mem_Icc]
      omega
    by_cases hD : ℓ ∈ D
    · have hinter : D ∩ Finset.Icc 1 ℓ = insert ℓ (D ∩ Finset.Icc 1 (ℓ - 1)) := by
        rw [hIcc]
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxD, rfl | hxI⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxD, hxI⟩
        · rintro (rfl | ⟨hxD, hxI⟩)
          · exact ⟨hD, Or.inl rfl⟩
          · exact ⟨hxD, Or.inr hxI⟩
      have hcard : (D ∩ Finset.Icc 1 ℓ).card = (D ∩ Finset.Icc 1 (ℓ - 1)).card + 1 := by
        rw [hinter, Finset.card_insert_of_notMem hnotmem]
      simp only [hF, hcard, Nat.cast_add, Nat.cast_one, hD, ite_true]
      ring
    · have hinter : D ∩ Finset.Icc 1 ℓ = D ∩ Finset.Icc 1 (ℓ - 1) := by
        rw [hIcc]
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxD, rfl | hxI⟩
          · exact absurd hxD hD
          · exact ⟨hxD, hxI⟩
        · rintro ⟨hxD, hxI⟩
          exact ⟨hxD, Or.inr hxI⟩
      simp only [hF, hinter, hD, ite_false]
      ring
  have hRHS : ∑ d ∈ D ∩ Finset.Icc 1 M, w d = ∑ ℓ ∈ Finset.Icc 1 M, (F ℓ - F (ℓ - 1)) * w ℓ := by
    have h1 : ∑ ℓ ∈ Finset.Icc 1 M, (F ℓ - F (ℓ - 1)) * w ℓ =
        ∑ ℓ ∈ Finset.Icc 1 M, if ℓ ∈ D then w ℓ else 0 := by
      refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
      exact hF_step ℓ (Finset.mem_Icc.mp hℓ).1
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
  have hLHS : (1 / 4 : ℝ) * ∑ ℓ ∈ Finset.Icc 1 M, (1 : ℝ) / ((h : ℝ) + (ℓ : ℝ)) =
      ∑ ℓ ∈ Finset.Icc 1 M, (G ℓ - G (ℓ - 1)) * w ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub hℓ1, Nat.cast_one]
    have hpos : (0 : ℝ) < (h : ℝ) + (ℓ : ℝ) := by positivity
    simp only [hG, hw, hcast]
    field_simp
    ring
  rw [hLHS, show (∑ d ∈ D ∩ Finset.Icc 1 M, (1 : ℝ) / (2 * (h : ℝ) + 2 * (d : ℝ))) =
      ∑ d ∈ D ∩ Finset.Icc 1 M, w d from rfl, hRHS]
  rw [c8_abel_summation_Icc G w hG0 M, c8_abel_summation_Icc F w hF0 M]
  have hGF : ∀ ℓ ∈ Finset.Icc 1 M, G ℓ ≤ F ℓ := by
    intro ℓ hℓ
    have hle : (ℓ : ℝ) ≤ 2 * ((D ∩ Finset.Icc 1 ℓ).card : ℝ) := by
      exact_mod_cast hdens ℓ hℓ
    simp only [hG, hF]
    linarith
  have hw_nonneg : ∀ ℓ : ℕ, 0 ≤ w ℓ := by
    intro ℓ
    simp only [hw]
    positivity
  have hw_anti : ∀ ℓ : ℕ, 1 ≤ ℓ → 0 ≤ w ℓ - w (ℓ + 1) := by
    intro ℓ hℓ
    simp only [hw, Nat.cast_add, Nat.cast_one]
    have h1 : (0 : ℝ) < 2 * (h : ℝ) + 2 * (ℓ : ℝ) := by positivity
    have h2 : 2 * (h : ℝ) + 2 * (ℓ : ℝ) ≤ 2 * (h : ℝ) + 2 * ((ℓ : ℝ) + 1) := by linarith
    have hdiv := one_div_le_one_div_of_le h1 h2
    linarith
  have hsum_le : ∑ ℓ ∈ Finset.Icc 1 (M - 1), G ℓ * (w ℓ - w (ℓ + 1)) ≤
      ∑ ℓ ∈ Finset.Icc 1 (M - 1), F ℓ * (w ℓ - w (ℓ + 1)) := by
    refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
    have hℓI : ℓ ∈ Finset.Icc 1 M := by
      simp only [Finset.mem_Icc] at hℓ ⊢
      omega
    exact mul_le_mul_of_nonneg_right (hGF ℓ hℓI) (hw_anti ℓ (Finset.mem_Icc.mp hℓ).1)
  have htop_le : G M * w M ≤ F M * w M := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · simp only [hG0, hF0, zero_mul, le_rfl]
    · exact mul_le_mul_of_nonneg_right (hGF M (Finset.mem_Icc.mpr ⟨hMpos, le_rfl⟩)) (hw_nonneg M)
  linarith

open Classical in
lemma c8_bipartition_flip_recip_lower (f : ℕ → Bool) {m : ℕ}
    (hflip : ∃ t < m, f t ≠ f (t + 1)) (h : ℕ) :
    (1 / 4 : ℝ) * ∑ ℓ ∈ Finset.Icc 1 ((m + 2) / 2), (1 : ℝ) / ((h : ℝ) + (ℓ : ℝ)) ≤
      ∑ d ∈ (Finset.Icc 1 ((m + 2) / 2)).filter (fun d =>
          ∃ a ∈ Finset.range (m + 1), a + d ≤ m ∧ f a ≠ f (a + d)),
        (1 : ℝ) / (2 * (h : ℝ) + 2 * (d : ℝ)) := by
  set M : ℕ := (m + 2) / 2 with hM
  set D : Finset ℕ := (Finset.Icc 1 M).filter (fun d =>
    ∃ a ∈ Finset.range (m + 1), a + d ≤ m ∧ f a ≠ f (a + d)) with hD
  have hdens : ∀ ℓ ∈ Finset.Icc 1 M, ℓ ≤ 2 * (D ∩ Finset.Icc 1 ℓ).card := by
    intro ℓ hℓ
    have hℓI := Finset.mem_Icc.mp hℓ
    have h2ℓ : 2 * ℓ ≤ m + 2 := by omega
    have hcard_eq : D ∩ Finset.Icc 1 ℓ = (Finset.Icc 1 ℓ).filter (fun d =>
        ∃ a ∈ Finset.range (m + 1), a + d ≤ m ∧ f a ≠ f (a + d)) := by
      ext d
      simp only [hD, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hex⟩, h1, h2⟩
        exact ⟨⟨h1, h2⟩, hex⟩
      · rintro ⟨⟨h1, h2⟩, hex⟩
        exact ⟨⟨⟨h1, le_trans h2 hℓI.2⟩, hex⟩, h1, h2⟩
    rw [hcard_eq]
    exact c8_toy_bipartition_diff_prefix_card f hflip ℓ hℓI.1 h2ℓ
  have habel := c8_abel_recip_lower_of_prefix_density D h M hdens
  have hinter : D ∩ Finset.Icc 1 M = D := by
    ext d
    simp only [hD, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
    tauto
  rw [hinter] at habel
  exact habel

lemma c8_harmonic_Icc_log_lower (h M : ℕ) :
    Real.log (((h : ℝ) + (M : ℝ) + 1) / ((h : ℝ) + 1)) ≤
      ∑ ℓ ∈ Finset.Icc 1 M, (1 : ℝ) / ((h : ℝ) + (ℓ : ℝ)) := by
  induction M with
  | zero =>
    have hpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    simp only [Nat.cast_zero, add_zero, div_self (ne_of_gt hpos), Real.log_one,
      Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, le_rfl]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have ha : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (h : ℝ) + (m : ℝ) + 1 := by positivity
    have hc : (0 : ℝ) < (h : ℝ) + ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hstep : Real.log (((h : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / ((h : ℝ) + (m : ℝ) + 1)) ≤
        (1 : ℝ) / ((h : ℝ) + ((m + 1 : ℕ) : ℝ)) := by
      have hpos_ratio : (0 : ℝ) < ((h : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / ((h : ℝ) + (m : ℝ) + 1) := by
        positivity
      have hlog := Real.log_le_sub_one_of_pos hpos_ratio
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have heq : ((h : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / ((h : ℝ) + (m : ℝ) + 1) - 1 =
          (1 : ℝ) / ((h : ℝ) + ((m + 1 : ℕ) : ℝ)) := by
        rw [hcast]
        field_simp
        ring
      linarith
    have hmul : (((h : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / ((h : ℝ) + 1)) =
        (((h : ℝ) + (m : ℝ) + 1) / ((h : ℝ) + 1)) *
        (((h : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) / ((h : ℝ) + (m : ℝ) + 1)) := by
      field_simp
    rw [hmul, Real.log_mul (by positivity) (by positivity)]
    linarith

lemma c8_bfsLayer_exists_parent {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v₀ : W) (k : ℕ) {u : W}
    (hu : u ∈ c7_bfsLayer H v₀ (k + 1)) :
    ∃ p ∈ c7_bfsLayer H v₀ k, H.Adj p u := by
  simp only [c7_bfsLayer, Finset.mem_sdiff] at hu
  rcases hu with ⟨hu_succ, hu_notk⟩
  simp only [c6_bfsBall, Finset.mem_union, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset] at hu_succ
  rcases hu_succ with hu_k | ⟨w, hw_ball, hadj⟩
  · exact absurd hu_k hu_notk
  · refine ⟨w, ?_, hadj⟩
    cases k with
    | zero => exact hw_ball
    | succ m =>
      simp only [c7_bfsLayer, Finset.mem_sdiff]
      exact ⟨hw_ball, fun hwm => hu_notk (c6_bfsBall_mem_succ_of_adj H v₀ m hwm hadj)⟩

lemma c8_bfs_lca_partition {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v₀ : W) {j : ℕ}
    {A : Finset W} (hAsub : A ⊆ c7_bfsLayer H v₀ j) (hA2 : 2 ≤ A.card) :
    ∃ (h : ℕ) (w : W) (colA : W → Bool),
      1 ≤ h ∧ h ≤ j ∧ w ∈ c7_bfsLayer H v₀ (j - h) ∧
      (∃ u₁ ∈ A, colA u₁ = true) ∧ (∃ u₂ ∈ A, colA u₂ = false) ∧
      ∀ u₁ ∈ A, ∀ u₂ ∈ A, colA u₁ ≠ colA u₂ →
        ∃ (p₁ : H.Walk w u₁) (p₂ : H.Walk w u₂),
          p₁.IsPath ∧ p₂.IsPath ∧ p₁.length = h ∧ p₂.length = h ∧
          (∀ t ≤ h, p₁.getVert t ∈ c7_bfsLayer H v₀ (j - h + t)) ∧
          (∀ t ≤ h, p₂.getVert t ∈ c7_bfsLayer H v₀ (j - h + t)) ∧
          (∀ x ∈ p₁.support, x ∈ p₂.support → x = w) := by
  classical
  let parent : W → W := fun u =>
    if hex : ∃ k : ℕ, u ∈ c7_bfsLayer H v₀ (k + 1) then
      Classical.choose (c8_bfsLayer_exists_parent H v₀ (Classical.choose hex) (Classical.choose_spec hex))
    else v₀
  have hparent : ∀ (k : ℕ) {u : W}, u ∈ c7_bfsLayer H v₀ (k + 1) →
      parent u ∈ c7_bfsLayer H v₀ k ∧ H.Adj (parent u) u := by
    intro k u hu
    have hex : ∃ m : ℕ, u ∈ c7_bfsLayer H v₀ (m + 1) := ⟨k, hu⟩
    have hm_eq : Classical.choose hex = k := by
      have hm := Classical.choose_spec hex
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.disjoint_left.mp (c7_bfsLayer_disjoint H v₀ (by omega : Classical.choose hex + 1 < k + 1)) hm hu
      · exact Finset.disjoint_left.mp (c7_bfsLayer_disjoint H v₀ (by omega : k + 1 < Classical.choose hex + 1)) hu hm
    have hspec := Classical.choose_spec (c8_bfsLayer_exists_parent H v₀ (Classical.choose hex) (Classical.choose_spec hex))
    have hdef : parent u = Classical.choose (c8_bfsLayer_exists_parent H v₀ (Classical.choose hex) (Classical.choose_spec hex)) := by
      simp only [parent, hex, ↓reduceDIte]
    have hspec1 : parent u ∈ c7_bfsLayer H v₀ (Classical.choose hex) := by
      rw [hdef]
      exact hspec.1
    have hspec2 : H.Adj (parent u) u := by
      rw [hdef]
      exact hspec.2
    rw [hm_eq] at hspec1
    exact ⟨hspec1, hspec2⟩
  have hwalk : ∀ (r : ℕ), r ≤ j → ∀ {u : W}, u ∈ c7_bfsLayer H v₀ j →
      parent^[r] u ∈ c7_bfsLayer H v₀ (j - r) ∧
      ∃ p : H.Walk (parent^[r] u) u, p.IsPath ∧ p.length = r ∧
        ∀ t ≤ r, p.getVert t = parent^[r - t] u ∧ p.getVert t ∈ c7_bfsLayer H v₀ (j - r + t) := by
    intro r
    induction r with
    | zero =>
      intro _ u hu
      refine ⟨by simpa using hu, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, ?_⟩
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact ⟨rfl, by simpa using hu⟩
    | succ s ih =>
      intro hs u hu
      rcases ih (by omega) hu with ⟨hmem_s, q, hq_path, hq_len, hq_vert⟩
      have hsucc_eq : j - s = (j - (s + 1)) + 1 := by omega
      have hmem_s' : parent^[s] u ∈ c7_bfsLayer H v₀ ((j - (s + 1)) + 1) := by
        rwa [← hsucc_eq]
      have hp_step := hparent (j - (s + 1)) hmem_s'
      have hiter : parent^[s + 1] u = parent (parent^[s] u) := Function.iterate_succ_apply' parent s u
      rw [← hiter] at hp_step
      have hnot_supp : parent^[s + 1] u ∉ q.support := by
        intro hmem
        rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem with ⟨t, ht_eq, ht_le⟩
        have ht_s : t ≤ s := by omega
        have hvt := (hq_vert t ht_s).2
        rw [ht_eq] at hvt
        exact Finset.disjoint_left.mp
          (c7_bfsLayer_disjoint H v₀ (by omega : j - (s + 1) < j - s + t)) hp_step.1 hvt
      refine ⟨hp_step.1, SimpleGraph.Walk.cons hp_step.2 q,
        SimpleGraph.Walk.IsPath.cons hq_path hnot_supp,
        by rw [SimpleGraph.Walk.length_cons, hq_len], ?_⟩
      intro t ht
      cases t with
      | zero =>
        refine ⟨rfl, by simpa using hp_step.1⟩
      | succ t' =>
        have ht'_s : t' ≤ s := by omega
        have hget : (SimpleGraph.Walk.cons hp_step.2 q).getVert (t' + 1) = q.getVert t' := rfl
        rw [hget]
        have hsub1 : s + 1 - (t' + 1) = s - t' := by omega
        have hsub2 : j - (s + 1) + (t' + 1) = j - s + t' := by omega
        rw [hsub1, hsub2]
        exact hq_vert t' ht'_s
  have hex_const : ∃ r : ℕ, ∃ w : W, ∀ u ∈ A, parent^[r] u = w := by
    refine ⟨j, v₀, fun u hu => ?_⟩
    have hmem0 := (hwalk j le_rfl (hAsub hu)).1
    rw [Nat.sub_self] at hmem0
    exact Finset.mem_singleton.mp hmem0
  let h : ℕ := Nat.find hex_const
  have hh_spec : ∃ w : W, ∀ u ∈ A, parent^[h] u = w := Nat.find_spec hex_const
  have hh_le : h ≤ j := Nat.find_min' hex_const (by
    refine ⟨v₀, fun u hu => ?_⟩
    have hmem0 := (hwalk j le_rfl (hAsub hu)).1
    rw [Nat.sub_self] at hmem0
    exact Finset.mem_singleton.mp hmem0)
  have hh_pos : 1 ≤ h := by
    by_contra hlt
    have hh0 : h = 0 := by omega
    rcases hh_spec with ⟨w, hw⟩
    have hsub_sing : A ⊆ {w} := by
      intro u hu
      have := hw u hu
      rw [hh0] at this
      exact Finset.mem_singleton.mpr this
    have hle1 : A.card ≤ 1 := by
      have := Finset.card_le_card hsub_sing
      simpa using this
    omega
  rcases hh_spec with ⟨w, hw⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases hAne with ⟨u₀, hu₀A⟩
  have hw_mem : w ∈ c7_bfsLayer H v₀ (j - h) := by
    rw [← hw u₀ hu₀A]
    exact (hwalk h hh_le (hAsub hu₀A)).1
  let c₀ : W := parent^[h - 1] u₀
  let colA : W → Bool := fun u => decide (parent^[h - 1] u = c₀)
  have htrue : ∃ u₁ ∈ A, colA u₁ = true := ⟨u₀, hu₀A, by simp [colA, c₀]⟩
  have hfalse : ∃ u₂ ∈ A, colA u₂ = false := by
    by_contra hall
    have hall' : ∀ u ∈ A, parent^[h - 1] u = c₀ := by
      intro u hu
      by_contra hne
      apply hall
      refine ⟨u, hu, ?_⟩
      simp [colA, hne]
    exact Nat.find_min hex_const (by omega : h - 1 < h) ⟨c₀, hall'⟩
  refine ⟨h, w, colA, hh_pos, hh_le, hw_mem, htrue, hfalse, ?_⟩
  intro u₁ hu₁ u₂ hu₂ hcolne
  have hne_prev : parent^[h - 1] u₁ ≠ parent^[h - 1] u₂ := by
    intro heq
    apply hcolne
    simp [colA, heq]
  rcases (hwalk h hh_le (hAsub hu₁)).2 with ⟨p₁', hp₁'_path, hp₁'_len, hp₁'_vert⟩
  rcases (hwalk h hh_le (hAsub hu₂)).2 with ⟨p₂', hp₂'_path, hp₂'_len, hp₂'_vert⟩
  have heq₁ : parent^[h] u₁ = w := hw u₁ hu₁
  have heq₂ : parent^[h] u₂ = w := hw u₂ hu₂
  let p₁ : H.Walk w u₁ := p₁'.copy heq₁ rfl
  let p₂ : H.Walk w u₂ := p₂'.copy heq₂ rfl
  have hp₁_path : p₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
    exact hp₁'_path.support_nodup
  have hp₂_path : p₂.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
    exact hp₂'_path.support_nodup
  refine ⟨p₁, p₂, hp₁_path, hp₂_path,
    by simp [p₁, hp₁'_len], by simp [p₂, hp₂'_len], ?_, ?_, ?_⟩
  · intro t ht
    simpa [p₁] using (hp₁'_vert t ht).2
  · intro t ht
    simpa [p₂] using (hp₂'_vert t ht).2
  · intro x hx₁ hx₂
    rw [show p₁.support = p₁'.support from SimpleGraph.Walk.support_copy p₁' heq₁ rfl] at hx₁
    rw [show p₂.support = p₂'.support from SimpleGraph.Walk.support_copy p₂' heq₂ rfl] at hx₂
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx₁ with ⟨t₁, ht₁_eq, ht₁_le⟩
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx₂ with ⟨t₂, ht₂_eq, ht₂_le⟩
    have ht₁_h : t₁ ≤ h := by omega
    have ht₂_h : t₂ ≤ h := by omega
    have hx_l1 : x ∈ c7_bfsLayer H v₀ (j - h + t₁) := by
      rw [← ht₁_eq]; exact (hp₁'_vert t₁ ht₁_h).2
    have hx_l2 : x ∈ c7_bfsLayer H v₀ (j - h + t₂) := by
      rw [← ht₂_eq]; exact (hp₂'_vert t₂ ht₂_h).2
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.disjoint_left.mp (c7_bfsLayer_disjoint H v₀ (by omega : j - h + t₁ < j - h + t₂)) hx_l1 hx_l2
      · exact Finset.disjoint_left.mp (c7_bfsLayer_disjoint H v₀ (by omega : j - h + t₂ < j - h + t₁)) hx_l2 hx_l1
    subst ht_eq
    by_cases ht0 : t₁ = 0
    · subst ht0
      rw [← ht₁_eq, (hp₁'_vert 0 (by omega)).1]
      simpa using heq₁
    · exfalso
      have heq_iter : parent^[h - t₁] u₁ = parent^[h - t₁] u₂ := by
        rw [← (hp₁'_vert t₁ ht₁_h).1, ← (hp₂'_vert t₁ ht₁_h).1, ht₁_eq, ht₂_eq]
      have happly := congrArg (parent^[t₁ - 1]) heq_iter
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at happly
      have hsum : t₁ - 1 + (h - t₁) = h - 1 := by omega
      rw [hsum] at happly
      exact hne_prev happly

lemma c8_nonconst_exists_flip (f : ℕ → Bool) {m a b : ℕ}
    (ha : a ≤ m) (hb : b ≤ m) (hne : f a ≠ f b) :
    ∃ t < m, f t ≠ f (t + 1) := by
  by_contra hno
  have hstep : ∀ t < m, f t = f (t + 1) := by
    intro t ht
    by_contra hne'
    exact hno ⟨t, ht, hne'⟩
  have hconst : ∀ k ≤ m, f k = f 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [← hstep r (by omega), ih (by omega)]
  exact hne ((hconst a ha).trans (hconst b hb).symm)

lemma c8_lca_two_branch_cycle_of_path {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v₀ : W) {j h : ℕ}
    (hh1 : 1 ≤ h) (hhj : h ≤ j) {w u₁ u₂ : W}
    (p₁ : H.Walk w u₁) (p₂ : H.Walk w u₂) (q : H.Walk u₁ u₂)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hq : q.IsPath)
    (hlen₁ : p₁.length = h) (hlen₂ : p₂.length = h) (hqpos : 1 ≤ q.length)
    (hl₁ : ∀ t ≤ h, p₁.getVert t ∈ c7_bfsLayer H v₀ (j - h + t))
    (hl₂ : ∀ t ≤ h, p₂.getVert t ∈ c7_bfsLayer H v₀ (j - h + t))
    (hdisj12 : ∀ x ∈ p₁.support, x ∈ p₂.support → x = w)
    (hq_layers : ∀ x ∈ q.support, x ∈ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1)) :
    2 * h + q.length ∈ H.cycleLengths := by
  cases p₂ with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil] at hlen₂
    omega
  | @cons _ z _ hadj p₂' =>
    have hp₂'_path : p₂'.IsPath := hp₂.of_cons
    have hw_not_p₂' : w ∉ p₂'.support := by
      have hnd := hp₂.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hp₂'_len : p₂'.length = h - 1 := by
      simp only [SimpleGraph.Walk.length_cons] at hlen₂
      omega
    have hp₂'_layer : ∀ x ∈ p₂'.support, x ≠ u₂ → ∃ m < j, x ∈ c7_bfsLayer H v₀ m := by
      intro x hx hne
      rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx with ⟨t, ht_eq, ht_le⟩
      have hget : (SimpleGraph.Walk.cons hadj p₂').getVert (t + 1) = p₂'.getVert t := rfl
      have ht_lt : t < p₂'.length := by
        by_contra hge
        have hteq : t = p₂'.length := by omega
        subst hteq
        rw [SimpleGraph.Walk.getVert_length] at ht_eq
        exact hne ht_eq.symm
      refine ⟨j - h + (t + 1), by omega, ?_⟩
      rw [← ht_eq, ← hget]
      exact hl₂ (t + 1) (by omega)
    have hp₁_layer : ∀ x ∈ p₁.support, x ≠ u₁ → ∃ m < j, x ∈ c7_bfsLayer H v₀ m := by
      intro x hx hne
      rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx with ⟨t, ht_eq, ht_le⟩
      have ht_lt : t < p₁.length := by
        by_contra hge
        have hteq : t = p₁.length := by omega
        subst hteq
        rw [SimpleGraph.Walk.getVert_length] at ht_eq
        exact hne ht_eq.symm
      refine ⟨j - h + t, by omega, ?_⟩
      rw [← ht_eq]
      exact hl₁ t (by omega)
    have hnot_layer_lt : ∀ {x : W} {m : ℕ}, m < j → x ∈ c7_bfsLayer H v₀ m →
        x ∉ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1) := by
      intro x m hmj hxm hxU
      rcases Finset.mem_union.mp hxU with hxj | hxj1
      · exact Finset.disjoint_left.mp (c7_bfsLayer_disjoint H v₀ hmj) hxm hxj
      · exact Finset.disjoint_left.mp (c7_bfsLayer_disjoint H v₀ (by omega : m < j + 1)) hxm hxj1
    have hq_tail_nd : q.support.tail.Nodup := hq.support_nodup.tail
    have hu₁_not_qtail : u₁ ∉ q.support.tail := by
      have hnd := hq.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support, List.nodup_cons] at hnd
      exact hnd.1
    have hqtail_sub : ∀ x ∈ q.support.tail, x ∈ q.support := fun x hx =>
      List.mem_of_mem_tail hx
    let r₁ : H.Walk w u₂ := p₁.append q
    have hr₁_path : r₁.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨hp₁.support_nodup, hq_tail_nd, ?_⟩
      intro x hx₁ y hy₂ hxy
      subst hxy
      by_cases hxu₁ : x = u₁
      · subst hxu₁
        exact hu₁_not_qtail hy₂
      · rcases hp₁_layer x hx₁ hxu₁ with ⟨m, hmj, hxm⟩
        exact hnot_layer_lt hmj hxm (hq_layers x (hqtail_sub x hy₂))
    let p₂r : H.Walk u₂ z := p₂'.reverse
    have hp₂r_path : p₂r.IsPath := hp₂'_path.reverse
    have hp₂r_tail_nd : p₂r.support.tail.Nodup := hp₂r_path.support_nodup.tail
    have hu₂_not_p₂rtail : u₂ ∉ p₂r.support.tail := by
      have hnd := hp₂r_path.support_nodup
      rw [← SimpleGraph.Walk.cons_tail_support, List.nodup_cons] at hnd
      exact hnd.1
    let r : H.Walk w z := r₁.append p₂r
    have hr_path : r.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨hr₁_path.support_nodup, hp₂r_tail_nd, ?_⟩
      intro x hxr₁ y hyp₂r hxy
      subst hxy
      have hxp₂' : x ∈ p₂'.support := by
        have hxrev : x ∈ p₂r.support := List.mem_of_mem_tail hyp₂r
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxrev
        exact hxrev
      have hne_u₂ : x ≠ u₂ := fun h => hu₂_not_p₂rtail (h ▸ hyp₂r)
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hxr₁
      rcases hxr₁ with hxp₁ | hxqtail
      · have hxp₂ : x ∈ (SimpleGraph.Walk.cons hadj p₂').support :=
          List.mem_cons_of_mem w hxp₂'
        have hxw : x = w := hdisj12 x hxp₁ hxp₂
        exact hw_not_p₂' (hxw ▸ hxp₂')
      · rcases hp₂'_layer x hxp₂' hne_u₂ with ⟨m, hmj, hxm⟩
        exact hnot_layer_lt hmj hxm (hq_layers x (hqtail_sub x hxqtail))
    have hr_len : r.length = 2 * h + q.length - 1 := by
      simp only [r, r₁, p₂r, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        hlen₁, hp₂'_len]
      omega
    have hcyc : (SimpleGraph.Walk.cons hadj.symm r).IsCycle :=
      c4_cons_isCycle_of_isPath_length_ge_two hr_path (by omega) hadj.symm
    refine ⟨z, SimpleGraph.Walk.cons hadj.symm r, hcyc, ?_⟩
    rw [SimpleGraph.Walk.length_cons, hr_len]
    omega

lemma c8_walk_take {W : Type*} {H : SimpleGraph W} {a b : W} (p : H.Walk a b) :
    ∀ k ≤ p.length,
      ∃ q : H.Walk a (p.getVert k),
        q.length = k ∧
        (∀ x ∈ q.support, x ∈ p.support) ∧
        (∀ t ≤ k, q.getVert t = p.getVert t) ∧
        (p.IsPath → q.IsPath) := by
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by
      simp only [SimpleGraph.Walk.length_nil] at hk
      omega
    subst hk0
    dsimp only [SimpleGraph.Walk.getVert]
    refine ⟨SimpleGraph.Walk.nil, rfl, fun _ hx => hx, ?_, fun _ => SimpleGraph.Walk.IsPath.nil⟩
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    rfl
  | @cons u v w hadj p' ih =>
    intro k hk
    cases k with
    | zero =>
      dsimp only [SimpleGraph.Walk.getVert]
      refine ⟨SimpleGraph.Walk.nil, rfl, ?_, ?_, fun _ => SimpleGraph.Walk.IsPath.nil⟩
      · intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx
        exact List.mem_cons_self
      · intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        rfl
    | succ r =>
      dsimp only [SimpleGraph.Walk.getVert]
      have hr : r ≤ p'.length := by
        simp only [SimpleGraph.Walk.length_cons] at hk
        omega
      rcases ih r hr with ⟨q, hq_len, hq_supp, hq_vert, hq_path⟩
      refine ⟨SimpleGraph.Walk.cons hadj q, by rw [SimpleGraph.Walk.length_cons, hq_len], ?_, ?_, ?_⟩
      · intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (hq_supp x hx')
      · intro t ht
        cases t with
        | zero => rfl
        | succ t' => exact hq_vert t' (by omega)
      · intro hp
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact SimpleGraph.Walk.IsPath.cons (hq_path hp.of_cons) (fun hmem => hnd.1 (hq_supp u hmem))

lemma c8_walk_drop {W : Type*} {H : SimpleGraph W} {a b : W} (p : H.Walk a b) :
    ∀ k ≤ p.length,
      ∃ q : H.Walk (p.getVert k) b,
        q.length = p.length - k ∧
        (∀ x ∈ q.support, x ∈ p.support) ∧
        (∀ t ≤ p.length - k, q.getVert t = p.getVert (k + t)) ∧
        (p.IsPath → q.IsPath) := by
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by
      simp only [SimpleGraph.Walk.length_nil] at hk
      omega
    subst hk0
    dsimp only [SimpleGraph.Walk.getVert]
    refine ⟨SimpleGraph.Walk.nil, rfl, fun _ hx => hx, ?_, fun h => h⟩
    intro t ht
    have ht0 : t = 0 := by
      simp only [SimpleGraph.Walk.length_nil] at ht
      omega
    subst ht0
    rfl
  | @cons u v w hadj p' ih =>
    intro k hk
    cases k with
    | zero =>
      dsimp only [SimpleGraph.Walk.getVert]
      refine ⟨SimpleGraph.Walk.cons hadj p', by simp only [Nat.sub_zero], fun _ hx => hx, ?_, fun h => h⟩
      intro t _
      simp only [Nat.zero_add]
    | succ r =>
      dsimp only [SimpleGraph.Walk.getVert]
      have hr : r ≤ p'.length := by
        simp only [SimpleGraph.Walk.length_cons] at hk
        omega
      rcases ih r hr with ⟨q, hq_len, hq_supp, hq_vert, hq_path⟩
      refine ⟨q, by rw [SimpleGraph.Walk.length_cons, hq_len]; omega, ?_, ?_, ?_⟩
      · intro x hx
        exact List.mem_cons_of_mem u (hq_supp x hx)
      · intro t ht
        have ht' : t ≤ p'.length - r := by
          simp only [SimpleGraph.Walk.length_cons] at ht
          omega
        have heq : r + 1 + t = (r + t) + 1 := by omega
        rw [heq]
        exact hq_vert t ht'
      · intro hp
        exact hq_path hp.of_cons

lemma c8_walk_subpath {W : Type*} {H : SimpleGraph W} {a b : W} (p : H.Walk a b)
    {i k : ℕ} (hik : i ≤ k) (hk : k ≤ p.length) :
    ∃ q : H.Walk (p.getVert i) (p.getVert k),
      q.length = k - i ∧
      (∀ x ∈ q.support, x ∈ p.support) ∧
      (p.IsPath → q.IsPath) := by
  rcases c8_walk_drop p i (le_trans hik hk) with ⟨p₁, hp₁_len, hp₁_supp, hp₁_vert, hp₁_path⟩
  rcases c8_walk_take p₁ (k - i) (by omega) with ⟨q, hq_len, hq_supp, _, hq_path⟩
  have hend : p₁.getVert (k - i) = p.getVert k := by
    rw [hp₁_vert (k - i) (by omega)]
    have heq : i + (k - i) = k := by omega
    rw [heq]
  let q' : H.Walk (p.getVert i) (p.getVert k) := q.copy rfl hend
  refine ⟨q', by simp [q', hq_len], ?_, ?_⟩
  · intro x hx
    rw [show q'.support = q.support from SimpleGraph.Walk.support_copy q rfl hend] at hx
    exact hp₁_supp x (hq_supp x hx)
  · intro hp
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
    exact (hq_path (hp₁_path hp)).support_nodup

lemma c8_path_layers_alternating {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) (j : ℕ) {a b : W} (p : H.Walk a b)
    (ha : a ∈ c7_bfsLayer H v₀ j)
    (hp_layers : ∀ x ∈ p.support, x ∈ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1)) :
    ∀ t ≤ p.length,
      (t % 2 = 0 → p.getVert t ∈ c7_bfsLayer H v₀ j) ∧
      (t % 2 = 1 → p.getVert t ∈ c7_bfsLayer H v₀ (j + 1)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun _ => by simpa using ha, fun h => by omega⟩
  | succ r ih =>
    intro hr
    have ih_r := ih (by omega)
    have hadj : H.Adj (p.getVert r) (p.getVert (r + 1)) :=
      SimpleGraph.Walk.adj_getVert_succ p (by omega : r < p.length)
    have hmem : p.getVert (r + 1) ∈ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1) :=
      hp_layers _ (SimpleGraph.Walk.getVert_mem_support p (r + 1))
    constructor
    · intro heven
      have hodd : r % 2 = 1 := by omega
      have hr_mem : p.getVert r ∈ c7_bfsLayer H v₀ (j + 1) := ih_r.2 hodd
      rcases Finset.mem_union.mp hmem with hL | hR
      · exact hL
      · exact absurd hadj (c7_bfsLayer_no_intra_edge H col hcol v₀ (j + 1) hr_mem hR)
    · intro hodd
      have heven : r % 2 = 0 := by omega
      have hr_mem : p.getVert r ∈ c7_bfsLayer H v₀ j := ih_r.1 heven
      rcases Finset.mem_union.mp hmem with hL | hR
      · exact absurd hadj (c7_bfsLayer_no_intra_edge H col hcol v₀ j hr_mem hL)
      · exact hR

open Classical in
lemma c8_connected_component_min_deg {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) (hSne : S.Nonempty)
    {d : ℕ} (hdeg : ∀ u ∈ S, d ≤ (S.filter (H.Adj u)).card) :
    ∃ S' : Finset W, S'.Nonempty ∧ S' ⊆ S ∧
      (∀ u ∈ S', d ≤ (S'.filter (H.Adj u)).card) ∧
      (∀ u ∈ S', ∀ v ∈ S', ∃ p : H.Walk u v, ∀ x ∈ p.support, x ∈ S') := by
  rcases hSne with ⟨u₀, hu₀S⟩
  set S' : Finset W := S.filter (fun v => ∃ p : H.Walk u₀ v, ∀ x ∈ p.support, x ∈ S) with hS'
  have hS'sub : S' ⊆ S := Finset.filter_subset _ S
  have hu₀S' : u₀ ∈ S' := by
    simp only [hS', Finset.mem_filter]
    refine ⟨hu₀S, SimpleGraph.Walk.nil, ?_⟩
    intro x hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    rwa [hx]
  have hstep : ∀ {u v : W}, u ∈ S' → v ∈ S → H.Adj u v → v ∈ S' := by
    intro u v huS' hvS hadj
    simp only [hS', Finset.mem_filter] at huS' ⊢
    rcases huS' with ⟨_, p, hpS⟩
    refine ⟨hvS, p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
    intro x hx
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with hxp | hxtail
    · exact hpS x hxp
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.tail_cons, List.mem_singleton] at hxtail
      rwa [hxtail]
  have hwalk_S' : ∀ {u v : W} (p : H.Walk u v), u ∈ S' → (∀ x ∈ p.support, x ∈ S) →
      ∀ x ∈ p.support, x ∈ S' := by
    intro u v p
    induction p with
    | nil =>
      intro hu _ x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      rwa [hx]
    | @cons a b c hadj p' ih =>
      intro ha hpS x hx
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · have hbS : b ∈ S := hpS b (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support p'))
        have hbS' : b ∈ S' := hstep ha hbS hadj
        exact ih hbS' (fun y hy => hpS y (List.mem_cons_of_mem a hy)) x hx'
  refine ⟨S', ⟨u₀, hu₀S'⟩, hS'sub, ?_, ?_⟩
  · intro u huS'
    have heq : S'.filter (H.Adj u) = S.filter (H.Adj u) := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hvS', hadj⟩ => ⟨hS'sub hvS', hadj⟩,
        fun ⟨hvS, hadj⟩ => ⟨hstep huS' hvS hadj, hadj⟩⟩
    rw [heq]
    exact hdeg u (hS'sub huS')
  · intro u huS' v hvS'
    have hu' := huS'
    have hv' := hvS'
    simp only [hS', Finset.mem_filter] at hu' hv'
    rcases hu' with ⟨_, p₁, hp₁S⟩
    rcases hv' with ⟨_, p₂, hp₂S⟩
    refine ⟨p₁.reverse.append p₂, ?_⟩
    refine hwalk_S' (p₁.reverse.append p₂) huS' ?_
    intro x hx
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with hxp₁ | hxp₂
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxp₁
      exact hp₁S x hxp₁
    · exact hp₂S x (List.mem_of_mem_tail hxp₂)

lemma c8_layer_pair_side_card_ge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) {j d : ℕ} (hd : 1 ≤ d)
    {S : Finset W} (hSne : S.Nonempty)
    (hSsub : S ⊆ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1))
    (hdeg : ∀ u ∈ S, d ≤ (S.filter (H.Adj u)).card) :
    d ≤ (S ∩ c7_bfsLayer H v₀ j).card ∧ d ≤ (S ∩ c7_bfsLayer H v₀ (j + 1)).card := by
  have hL_to_R : ∀ u ∈ S, u ∈ c7_bfsLayer H v₀ j → d ≤ (S ∩ c7_bfsLayer H v₀ (j + 1)).card := by
    intro u huS huL
    have hsub : S.filter (H.Adj u) ⊆ S ∩ c7_bfsLayer H v₀ (j + 1) := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      rcases Finset.mem_union.mp (hSsub hw.1) with hwL | hwR
      · exact absurd hw.2 (c7_bfsLayer_no_intra_edge H col hcol v₀ j huL hwL)
      · exact Finset.mem_inter.mpr ⟨hw.1, hwR⟩
    exact le_trans (hdeg u huS) (Finset.card_le_card hsub)
  have hR_to_L : ∀ u ∈ S, u ∈ c7_bfsLayer H v₀ (j + 1) → d ≤ (S ∩ c7_bfsLayer H v₀ j).card := by
    intro u huS huR
    have hsub : S.filter (H.Adj u) ⊆ S ∩ c7_bfsLayer H v₀ j := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      rcases Finset.mem_union.mp (hSsub hw.1) with hwL | hwR
      · exact Finset.mem_inter.mpr ⟨hw.1, hwL⟩
      · exact absurd hw.2 (c7_bfsLayer_no_intra_edge H col hcol v₀ (j + 1) huR hwR)
    exact le_trans (hdeg u huS) (Finset.card_le_card hsub)
  rcases hSne with ⟨u, huS⟩
  rcases Finset.mem_union.mp (hSsub huS) with huL | huR
  · have hR : d ≤ (S ∩ c7_bfsLayer H v₀ (j + 1)).card := hL_to_R u huS huL
    rcases Finset.card_pos.mp (by omega : 0 < (S ∩ c7_bfsLayer H v₀ (j + 1)).card) with ⟨w, hw⟩
    rcases Finset.mem_inter.mp hw with ⟨hwS, hwR⟩
    exact ⟨hR_to_L w hwS hwR, hR⟩
  · have hL : d ≤ (S ∩ c7_bfsLayer H v₀ j).card := hR_to_L u huS huR
    rcases Finset.card_pos.mp (by omega : 0 < (S ∩ c7_bfsLayer H v₀ j).card) with ⟨w, hw⟩
    rcases Finset.mem_inter.mp hw with ⟨hwS, hwL⟩
    exact ⟨hL, hL_to_R w hwS hwL⟩

lemma c8_bfs_layer_connected_core {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) {D : ℕ} (hD : 5 ≤ D) (hdeg : ∀ u : W, D ≤ H.degree u) :
    ∃ (i j : ℕ) (S : Finset W), 1 ≤ i ∧ 1 ≤ j ∧ (j = i - 1 ∨ j = i) ∧
      2 ^ (i - 1) * D ≤ (c7_bfsLayer H v₀ i).card ∧
      S.Nonempty ∧ S ⊆ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1) ∧
      (∀ u ∈ S, 2 * D / 9 + 1 ≤ (S.filter (H.Adj u)).card) ∧
      (∀ u ∈ S, ∀ v ∈ S, ∃ p : H.Walk u v, ∀ x ∈ p.support, x ∈ S) ∧
      2 * D / 9 + 1 ≤ (S ∩ c7_bfsLayer H v₀ j).card ∧
      2 * D / 9 + 1 ≤ (S ∩ c7_bfsLayer H v₀ (j + 1)).card := by
  rcases c8_bfs_layer_peeled_core H col hcol v₀ hD hdeg with
    ⟨i, j, S₀, hi, hj, hji, hgrowth, hS₀ne, hS₀sub, hS₀deg, _, _⟩
  rcases c8_connected_component_min_deg H S₀ hS₀ne hS₀deg with
    ⟨S, hSne, hSS₀, hSdeg, hSconn⟩
  have hSsub : S ⊆ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1) :=
    Finset.Subset.trans hSS₀ hS₀sub
  have hcards := c8_layer_pair_side_card_ge H col hcol v₀ (by omega : 1 ≤ 2 * D / 9 + 1)
    hSne hSsub hSdeg
  exact ⟨i, j, S, hi, hj, hji, hgrowth, hSne, hSsub, hSdeg, hSconn, hcards.1, hcards.2⟩

lemma c9_spaced_finset_span_ge (I : Finset ℕ) (hIne : I.Nonempty) (Δ : ℕ)
    (hgap : ∀ x ∈ I, ∀ y ∈ I, x < y → Δ ≤ y - x) :
    (I.card - 1) * Δ ≤ I.max' hIne - I.min' hIne := by
  induction hn : I.card generalizing I with
  | zero =>
    exfalso
    exact (Finset.card_pos.mpr hIne).ne' hn
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.add_sub_cancel, Nat.zero_mul, Nat.zero_le]
    · set m := I.min' hIne
      have hm_mem : m ∈ I := Finset.min'_mem I hIne
      set J := I.erase m
      have hJcard : J.card = k := by
        rw [Finset.card_erase_of_mem hm_mem, hn, Nat.add_sub_cancel]
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      have hJsub : J ⊆ I := Finset.erase_subset m I
      have hJgap : ∀ x ∈ J, ∀ y ∈ J, x < y → Δ ≤ y - x := fun x hx y hy hxy =>
        hgap x (hJsub hx) y (hJsub hy) hxy
      have hih := ih J hJne hJgap hJcard
      set mJ := J.min' hJne
      have hmJ_mem_J : mJ ∈ J := Finset.min'_mem J hJne
      have hmJ_mem_I : mJ ∈ I := hJsub hmJ_mem_J
      have hm_lt_mJ : m < mJ := by
        have hle : m ≤ mJ := Finset.min'_le I mJ hmJ_mem_I
        have hne : mJ ≠ m := (Finset.mem_erase.mp hmJ_mem_J).1
        omega
      have hstep : Δ ≤ mJ - m := hgap m hm_mem mJ hmJ_mem_I hm_lt_mJ
      have hmax_le : J.max' hJne ≤ I.max' hIne :=
        Finset.le_max' I (J.max' hJne) (hJsub (Finset.max'_mem J hJne))
      have hmJ_le_maxJ : mJ ≤ J.max' hJne :=
        Finset.min'_le J (J.max' hJne) (Finset.max'_mem J hJne)
      have h1 : (k - 1) * Δ + Δ = k * Δ := by
        cases k with
        | zero => exact absurd rfl hk
        | succ k' => simp only [Nat.add_sub_cancel, Nat.succ_mul]
      rw [Nat.add_sub_cancel]
      omega

lemma c9_connected_bipartite_exists_flip_triple {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (v₀ : W) {j : ℕ} {S : Finset W}
    (hSsub : S ⊆ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1))
    (hconn : ∀ u ∈ S, ∀ v ∈ S, ∃ p : H.Walk u v, ∀ x ∈ p.support, x ∈ S)
    (branch : W → Bool)
    {u₀ u₁ : W} (hu₀S : u₀ ∈ S) (hu₁S : u₁ ∈ S)
    (hu₀L : u₀ ∈ c7_bfsLayer H v₀ j) (hu₁L : u₁ ∈ c7_bfsLayer H v₀ j)
    (hbr : branch u₀ ≠ branch u₁) :
    ∃ a₀ b a₁ : W,
      a₀ ∈ S ∧ b ∈ S ∧ a₁ ∈ S ∧
      a₀ ∈ c7_bfsLayer H v₀ j ∧
      b ∈ c7_bfsLayer H v₀ (j + 1) ∧
      a₁ ∈ c7_bfsLayer H v₀ j ∧
      H.Adj a₀ b ∧ H.Adj b a₁ ∧
      branch a₀ ≠ branch a₁ := by
  rcases hconn u₀ hu₀S u₁ hu₁S with ⟨w, hwS⟩
  let p : H.Walk u₀ u₁ := w.toPath
  have hpS : ∀ x ∈ p.support, x ∈ S := fun x hx => hwS x (SimpleGraph.Walk.support_toPath_subset w hx)
  have hpL : ∀ x ∈ p.support, x ∈ c7_bfsLayer H v₀ j ∪ c7_bfsLayer H v₀ (j + 1) :=
    fun x hx => hSsub (hpS x hx)
  have halt := c8_path_layers_alternating H col hcol v₀ j p hu₀L hpL
  have hlen_even : p.length % 2 = 0 := by
    by_contra hodd
    have hmod1 : p.length % 2 = 1 := by omega
    have hu₁_j1 : p.getVert p.length ∈ c7_bfsLayer H v₀ (j + 1) :=
      (halt p.length le_rfl).2 hmod1
    rw [SimpleGraph.Walk.getVert_length] at hu₁_j1
    exact Finset.disjoint_left.mp (c7_bfsLayer_disjoint H v₀ (Nat.lt_succ_self j)) hu₁L hu₁_j1
  set m := p.length / 2
  have hm2 : 2 * m = p.length := by omega
  let f : ℕ → Bool := fun t => branch (p.getVert (2 * t))
  have hf0 : f 0 = branch u₀ := by
    change branch (p.getVert 0) = branch u₀
    rw [SimpleGraph.Walk.getVert_zero]
  have hfm : f m = branch u₁ := by
    change branch (p.getVert (2 * m)) = branch u₁
    rw [hm2, SimpleGraph.Walk.getVert_length]
  have hne : f 0 ≠ f m := by rw [hf0, hfm]; exact hbr
  rcases c8_nonconst_exists_flip f (Nat.zero_le m) le_rfl hne with ⟨t, htm, hflip⟩
  refine ⟨p.getVert (2 * t), p.getVert (2 * t + 1), p.getVert (2 * t + 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hpS _ (SimpleGraph.Walk.getVert_mem_support p (2 * t))
  · exact hpS _ (SimpleGraph.Walk.getVert_mem_support p (2 * t + 1))
  · exact hpS _ (SimpleGraph.Walk.getVert_mem_support p (2 * t + 2))
  · exact (halt (2 * t) (by omega)).1 (by omega)
  · exact (halt (2 * t + 1) (by omega)).2 (by omega)
  · exact (halt (2 * t + 2) (by omega)).1 (by omega)
  · exact SimpleGraph.Walk.adj_getVert_succ p (by omega)
  · exact SimpleGraph.Walk.adj_getVert_succ p (by omega)
  · exact hflip

lemma c9_walk_getVert_concat_le {W : Type*} {H : SimpleGraph W} {a v w : W}
    (p : H.Walk a v) (hvw : H.Adj v w) :
    ∀ t ≤ p.length, (p.concat hvw).getVert t = p.getVert t := by
  induction p with
  | nil =>
    intro t ht
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0
    rfl
  | @cons x y z hxy p' ih =>
    intro t ht
    cases t with
    | zero => rfl
    | succ t' =>
      change (p'.concat hvw).getVert t' = p'.getVert t'
      exact ih hvw t' (Nat.le_of_succ_le_succ ht)

lemma c9_extend_path_to_maximal {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (S : Finset W) {a₀ b a₁ : W} :
    ∀ (k : ℕ) {v : W} (p : H.Walk a₀ v),
      S.card - p.length = k →
      p.IsPath →
      (∀ x ∈ p.support, x ∈ S) →
      2 ≤ p.length →
      p.getVert 0 = a₀ →
      p.getVert 1 = b →
      p.getVert 2 = a₁ →
      ∃ (v' : W) (q : H.Walk a₀ v'),
        q.IsPath ∧
        (∀ x ∈ q.support, x ∈ S) ∧
        2 ≤ q.length ∧
        q.getVert 0 = a₀ ∧
        q.getVert 1 = b ∧
        q.getVert 2 = a₁ ∧
        ∀ w ∈ S, H.Adj v' w → w ∈ q.support := by
  intro k
  induction k with
  | zero =>
    intro v p hk hp hS _ _ _ _
    have hcard : p.length + 1 ≤ S.card := by
      have hsub : p.support.toFinset ⊆ S := by
        intro x hx
        exact hS x (List.mem_toFinset.mp hx)
      have hlen_eq : p.support.toFinset.card = p.length + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
      calc p.length + 1 = p.support.toFinset.card := hlen_eq.symm
        _ ≤ S.card := Finset.card_le_card hsub
    omega
  | succ k ih =>
    intro v p hk hp hS hlen h0 h1 h2
    by_cases hext : ∃ w ∈ S, H.Adj v w ∧ w ∉ p.support
    · rcases hext with ⟨w, hwS, hvw, hwnot⟩
      let p' : H.Walk a₀ w := p.concat hvw
      have hp' : p'.IsPath := hp.concat hwnot hvw
      have hp'len : p'.length = p.length + 1 := SimpleGraph.Walk.length_concat p hvw
      have hp'S : ∀ x ∈ p'.support, x ∈ S := by
        intro x hx
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hS x hx
        · exact hwS
      have hget : ∀ t ≤ p.length, p'.getVert t = p.getVert t :=
        c9_walk_getVert_concat_le p hvw
      exact ih p' (by omega) hp' hp'S (by omega)
        ((hget 0 (by omega)).trans h0)
        ((hget 1 (by omega)).trans h1)
        ((hget 2 (by omega)).trans h2)
    · refine ⟨v, p, hp, hS, hlen, h0, h1, h2, fun w hwS hvw => ?_⟩
      by_contra hwnot
      exact hext ⟨w, hwS, hvw, hwnot⟩

lemma c9_walk_mem_support_exists_getVert {W : Type*} {H : SimpleGraph W} {a b : W}
    (p : H.Walk a b) {x : W} (hx : x ∈ p.support) :
    ∃ t ≤ p.length, p.getVert t = x := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, le_rfl, hx.symm⟩
  | @cons u v w huv p' ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · rcases ih hx' with ⟨t, ht, hget⟩
      exact ⟨t + 1, Nat.succ_le_succ ht, hget⟩

lemma c9_path_getVert_inj {W : Type*} {H : SimpleGraph W} {a b : W}
    {p : H.Walk a b} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  have hgi : p.support[i]'hi' = p.getVert i := SimpleGraph.Walk.getVert_eq_support_getElem p hi |>.symm
  have hgj : p.support[j]'hj' = p.getVert j := SimpleGraph.Walk.getVert_eq_support_getElem p hj |>.symm
  have hget : p.support[i]'hi' = p.support[j]'hj' := by rw [hgi, hgj, heq]
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp hget

lemma c10_bipartite_walk_parity {W : Type*} {H : SimpleGraph W}
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    {u v : W} (w : H.Walk u v) :
    (w.length % 2 = 0 ∧ col u = col v) ∨ (w.length % 2 = 1 ∧ col u ≠ col v) := by
  induction w with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons a b c hab p ih =>
    have hne := hcol a b hab
    rcases ih with ⟨h0, hbc⟩ | ⟨h1, hbc⟩
    · right
      refine ⟨by simp only [SimpleGraph.Walk.length_cons]; omega, ?_⟩
      rw [← hbc]
      exact hne
    · left
      refine ⟨by simp only [SimpleGraph.Walk.length_cons]; omega, ?_⟩
      have hbool : ∀ x y z : Bool, x ≠ y → y ≠ z → x = z := by decide
      exact hbool (col a) (col b) (col c) hne hbc

lemma c10_bipartite_cycleLengths_ge_four {W : Type*} {H : SimpleGraph W}
    (col : W → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    {c : ℕ} (hc : c ∈ H.cycleLengths) : 4 ≤ c := by
  rcases hc with ⟨u, w, hw, rfl⟩
  have h3 := c1_isCycle_three_le_length hw
  rcases c10_bipartite_walk_parity col hcol w with ⟨heven, _⟩ | ⟨_, hne⟩
  · omega
  · exact absurd rfl hne
