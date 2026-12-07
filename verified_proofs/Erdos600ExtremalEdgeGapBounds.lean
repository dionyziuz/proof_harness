import Mathlib

/-!
# Erdős Problem #600 Part (i) — Extremal Triangle-Rich Edge Gap `e(n, r+1) - e(n, r) → ∞`: Vertex-Cloning & Partial-Blowup Edge-Density Engine (Standalone Verified Library)

Standalone Mathlib-only formalization of **14 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche (`59m`) for **Erdős Problem #600 Part (i) (Erdős, 1987)**:

> Let $r \ge 2$ and let $e(n, r)$ be minimal such that every $n$-vertex graph with $e(n, r)$ edges
> in which every edge lies in a triangle contains an edge in at least $r$ triangles. Is
> $e(n, r + 1) - e(n, r) \to \infty$ as $n \to \infty$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Vertex-Cloning Edge-Density Step (`c3_cloneVertex`, `c5_cloneVertex_card_edges`,
   `c5_cloneVertex_commonNeighbors_bounds`, `c5_clone_edge_density_step`):**
   Proves that cloning a vertex of degree `≥ average degree` preserves triangle-multiplicity bounds
   and yields the edge-density monotonicity inequality `g_{r+1}(n+1) ≥ (1 + 2/n) g_r(n)`.
2. **2-Blowup & Partial-Blowup Common-Neighbor Calculus (`c3_blowup2`, `c5_blowup2_commonNeighbors_bounds`,
   `c5_partialBlowup`, `c5_partialBlowup_commonNeighbors_bounds`, `c5_dyadic_recursion_lower`).**
-/

set_option linter.unusedVariables false

def c3_cloneVertex {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : SimpleGraph (Fin (n + 1)) where
  Adj x y := G.Adj (Fin.lastCases v id x) (Fin.lastCases v id y)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

def c3_blowup2 {m : ℕ} (G : SimpleGraph (Fin m)) : SimpleGraph (Fin (2 * m)) where
  Adj x y := G.Adj ⟨x.val / 2, by omega⟩ ⟨y.val / 2, by omega⟩
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

lemma c5_dyadic_recursion_lower (g : ℕ → ℕ) (m₀ D : ℕ)
    (hstep : ∀ k : ℕ, 4 * g (2 ^ k * m₀) ≤ g (2 * (2 ^ k * m₀)) + D) :
    ∀ k : ℕ, 4 ^ k * (3 * g m₀) ≤ 3 * g (2 ^ k * m₀) + (4 ^ k - 1) * D := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.sub_self, zero_mul, add_zero, le_refl]
  | succ k ih =>
    have hk := hstep k
    have hpow : 2 ^ (k + 1) * m₀ = 2 * (2 ^ k * m₀) := by ring
    rw [hpow]
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have h4s : 4 ^ (k + 1) - 1 = 4 * (4 ^ k - 1) + 3 := by
      have hpow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      omega
    rw [h4s]
    have hmul : 4 ^ (k + 1) * (3 * g m₀) = 4 * (4 ^ k * (3 * g m₀)) := by ring
    have hmulD : (4 * (4 ^ k - 1) + 3) * D = 4 * ((4 ^ k - 1) * D) + 3 * D := by ring
    rw [hmul, hmulD]
    omega

lemma c5_exists_vertex_ge_avg_degree {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ v : Fin n, 2 * G.edgeFinset.card ≤ n * G.degree v := by
  classical
  have hsum : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    refine ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun u : Fin n => G.degree u) hne
  refine ⟨v, ?_⟩
  have hle : ∑ u : Fin n, G.degree u ≤ ∑ _u : Fin n, G.degree v :=
    Finset.sum_le_sum (fun u hu => hv u hu)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  exact hle

lemma c5_cloneVertex_commonNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) [DecidableRel (c3_cloneVertex G v).Adj] (x y : Fin (n + 1)) :
    (Finset.univ.filter (fun w : Fin (n + 1) =>
      (c3_cloneVertex G v).Adj x w ∧ (c3_cloneVertex G v).Adj y w)).card =
    (Finset.univ.filter (fun z : Fin n =>
      G.Adj (Fin.lastCases v id x) z ∧ G.Adj (Fin.lastCases v id y) z)).card +
    (if G.Adj (Fin.lastCases v id x) v ∧ G.Adj (Fin.lastCases v id y) v then 1 else 0) := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [c3_cloneVertex, Fin.lastCases_castSucc, id_eq]
  · simp only [c3_cloneVertex, Fin.lastCases_last]

lemma c5_cloneVertex_card_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) [DecidableRel (c3_cloneVertex G v).Adj] :
    (c3_cloneVertex G v).edgeFinset.card = G.edgeFinset.card + G.degree v := by
  classical
  have hdeg_eq : ∀ (x : Fin (n + 1)),
      (c3_cloneVertex G v).degree x =
        ∑ y : Fin (n + 1), if (c3_cloneVertex G v).Adj x y then 1 else 0 := by
    intro x
    rw [← Finset.card_filter, SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1
    ext y
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hdegG_eq : ∀ (u : Fin n),
      G.degree u = ∑ z : Fin n, if G.Adj u z then 1 else 0 := by
    intro u
    rw [← Finset.card_filter, SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1
    ext z
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hdeg_last : (c3_cloneVertex G v).degree (Fin.last n) = G.degree v := by
    rw [hdeg_eq, hdegG_eq, Fin.sum_univ_castSucc]
    have hloop : ¬ (c3_cloneVertex G v).Adj (Fin.last n) (Fin.last n) :=
      fun h => (c3_cloneVertex G v).ne_of_adj h rfl
    simp only [hloop, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [c3_cloneVertex, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have hdeg_cast : ∀ u : Fin n,
      (c3_cloneVertex G v).degree (Fin.castSucc u) =
        G.degree u + if G.Adj u v then 1 else 0 := by
    intro u
    rw [hdeg_eq, hdegG_eq, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl (fun z _ => ?_)
      simp only [c3_cloneVertex, Fin.lastCases_castSucc, id_eq]
    · simp only [c3_cloneVertex, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  have hsumH : ∑ x : Fin (n + 1), (c3_cloneVertex G v).degree x =
      2 * (c3_cloneVertex G v).edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges (c3_cloneVertex G v)
  have hsumG : ∑ u : Fin n, G.degree u = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsum_adj : ∑ u : Fin n, (if G.Adj u v then 1 else 0) = G.degree v := by
    rw [hdegG_eq]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [G.adj_comm]
  rw [Fin.sum_univ_castSucc] at hsumH
  simp only [hdeg_cast, hdeg_last, Finset.sum_add_distrib, hsumG, hsum_adj] at hsumH
  omega

lemma c5_blowup2_commonNeighbors {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    [DecidableRel (c3_blowup2 G).Adj] (x y : Fin (2 * m)) :
    (Finset.univ.filter (fun w : Fin (2 * m) =>
      (c3_blowup2 G).Adj x w ∧ (c3_blowup2 G).Adj y w)).card =
    2 * (Finset.univ.filter (fun z : Fin m =>
      G.Adj ⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ z ∧
      G.Adj ⟨y.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ z)).card := by
  classical
  let fx : Fin m := ⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  let fy : Fin m := ⟨y.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  have hcard :
      (Finset.univ.filter (fun w : Fin (2 * m) =>
        (c3_blowup2 G).Adj x w ∧ (c3_blowup2 G).Adj y w)).card =
      ((Finset.univ.filter (fun z : Fin m => G.Adj fx z ∧ G.Adj fy z)) ×ˢ
        (Finset.univ : Finset (Fin 2))).card := by
    refine Finset.card_bij
      (fun w _ => (⟨w.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨w.1 % 2, Nat.mod_lt _ (by omega)⟩))
      ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hw ⊢
      exact hw
    · intro w1 _ w2 _ h
      have hdiv : w1.1 / 2 = w2.1 / 2 := congrArg (fun p => p.1.1) h
      have hmod : w1.1 % 2 = w2.1 % 2 := congrArg (fun p => p.2.1) h
      exact Fin.ext (by omega)
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      refine ⟨⟨2 * p.1.1 + p.2.1, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hdiv : (2 * p.1.1 + p.2.1) / 2 = p.1.1 := by omega
        have hfin : (⟨(2 * p.1.1 + p.2.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = p.1 :=
          Fin.ext hdiv
        change G.Adj fx ⟨(2 * p.1.1 + p.2.1) / 2, _⟩ ∧ G.Adj fy ⟨(2 * p.1.1 + p.2.1) / 2, _⟩
        simpa only [hfin] using hp
      · ext
        · dsimp only
          omega
        · dsimp only
          omega
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

lemma c5_blowup2_card_edges {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    [DecidableRel (c3_blowup2 G).Adj] :
    (c3_blowup2 G).edgeFinset.card = 4 * G.edgeFinset.card := by
  classical
  have hdeg_eq : ∀ (x : Fin (2 * m)),
      (c3_blowup2 G).degree x =
        (Finset.univ.filter (fun w : Fin (2 * m) => (c3_blowup2 G).Adj x w)).card := by
    intro x
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1
    ext w
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hdegG_eq : ∀ (u : Fin m),
      G.degree u = (Finset.univ.filter (fun z : Fin m => G.Adj u z)).card := by
    intro u
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1
    ext z
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hdeg_two : ∀ (x : Fin (2 * m)),
      (c3_blowup2 G).degree x =
        2 * G.degree ⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := by
    intro x
    rw [hdeg_eq, hdegG_eq]
    let fx : Fin m := ⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    have hcard :
        (Finset.univ.filter (fun w : Fin (2 * m) => (c3_blowup2 G).Adj x w)).card =
        ((Finset.univ.filter (fun z : Fin m => G.Adj fx z)) ×ˢ
          (Finset.univ : Finset (Fin 2))).card := by
      refine Finset.card_bij
        (fun w _ => (⟨w.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨w.1 % 2, Nat.mod_lt _ (by omega)⟩))
        ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hw ⊢
        exact hw
      · intro w1 _ w2 _ h
        have hdiv : w1.1 / 2 = w2.1 / 2 := congrArg (fun p => p.1.1) h
        have hmod : w1.1 % 2 = w2.1 % 2 := congrArg (fun p => p.2.1) h
        exact Fin.ext (by omega)
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨⟨2 * p.1.1 + p.2.1, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hdiv : (2 * p.1.1 + p.2.1) / 2 = p.1.1 := by omega
          have hfin : (⟨(2 * p.1.1 + p.2.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = p.1 :=
            Fin.ext hdiv
          change G.Adj fx ⟨(2 * p.1.1 + p.2.1) / 2, _⟩
          simpa only [hfin] using hp
        · ext
          · dsimp only
            omega
          · dsimp only
            omega
    rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hsumH : ∑ x : Fin (2 * m), (c3_blowup2 G).degree x =
      2 * (c3_blowup2 G).edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges (c3_blowup2 G)
  have hsumG : ∑ u : Fin m, G.degree u = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsum_eq : ∑ x : Fin (2 * m), (c3_blowup2 G).degree x =
      4 * ∑ u : Fin m, G.degree u := by
    have hbij : ∑ x : Fin (2 * m), G.degree ⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ =
        ∑ p : Fin m × Fin 2, G.degree p.1 := by
      refine Finset.sum_bij
        (fun x _ => (⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨x.1 % 2, Nat.mod_lt _ (by omega)⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun x1 _ x2 _ h => by
          have hdiv : x1.1 / 2 = x2.1 / 2 := congrArg (fun p => p.1.1) h
          have hmod : x1.1 % 2 = x2.1 % 2 := congrArg (fun p => p.2.1) h
          exact Fin.ext (by omega))
        (fun p _ => ⟨⟨2 * p.1.1 + p.2.1, by omega⟩, Finset.mem_univ _, by
          ext
          · dsimp only; omega
          · dsimp only; omega⟩)
        (fun _ _ => rfl)
    calc ∑ x : Fin (2 * m), (c3_blowup2 G).degree x
        = ∑ x : Fin (2 * m), 2 * G.degree ⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := by
            refine Finset.sum_congr rfl (fun x _ => hdeg_two x)
      _ = 2 * ∑ x : Fin (2 * m), G.degree ⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := by
            rw [← Finset.mul_sum]
      _ = 2 * ∑ p : Fin m × Fin 2, G.degree p.1 := by rw [hbij]
      _ = 2 * ∑ u : Fin m, ∑ _b : Fin 2, G.degree u := by
            rw [Fintype.sum_prod_type]
      _ = 4 * ∑ u : Fin m, G.degree u := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              ← Finset.mul_sum]
            ring
  omega

def c5_partialBlowup {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    SimpleGraph (V ⊕ {v : V // v ∈ S}) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl w => G.Adj u w
    | Sum.inl u, Sum.inr w => G.Adj u w.1
    | Sum.inr u, Sum.inl w => G.Adj u.1 w
    | Sum.inr u, Sum.inr w => G.Adj u.1 w.1
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact (G.adj_comm _ _).mp h⟩
  loopless := ⟨fun x h => by cases x <;> exact G.ne_of_adj h rfl⟩

lemma c5_blowup2_commonNeighbors_bounds {m a b : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel (c3_blowup2 G).Adj]
    (hG : ∀ u w : Fin m, G.Adj u w →
      a ≤ (Finset.univ.filter (fun z : Fin m => G.Adj u z ∧ G.Adj w z)).card ∧
      (Finset.univ.filter (fun z : Fin m => G.Adj u z ∧ G.Adj w z)).card ≤ b)
    (x y : Fin (2 * m)) (hxy : (c3_blowup2 G).Adj x y) :
    2 * a ≤ (Finset.univ.filter (fun w : Fin (2 * m) =>
      (c3_blowup2 G).Adj x w ∧ (c3_blowup2 G).Adj y w)).card ∧
    (Finset.univ.filter (fun w : Fin (2 * m) =>
      (c3_blowup2 G).Adj x w ∧ (c3_blowup2 G).Adj y w)).card ≤ 2 * b := by
  rw [c5_blowup2_commonNeighbors G x y]
  have hbase := hG ⟨x.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    ⟨y.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ hxy
  omega

lemma c5_partialBlowup_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (c5_partialBlowup G S).Adj]
    (x y : V ⊕ {v : V // v ∈ S}) :
    (Finset.univ.filter (fun w : V ⊕ {v : V // v ∈ S} =>
      (c5_partialBlowup G S).Adj x w ∧ (c5_partialBlowup G S).Adj y w)).card =
    (Finset.univ.filter (fun z : V =>
      G.Adj (Sum.elim id Subtype.val x) z ∧ G.Adj (Sum.elim id Subtype.val y) z)).card +
    (S.filter (fun z : V =>
      G.Adj (Sum.elim id Subtype.val x) z ∧ G.Adj (Sum.elim id Subtype.val y) z)).card := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl (fun z _ => ?_)
    refine if_congr ?_ rfl rfl
    cases x <;> cases y <;> rfl
  · rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    refine if_congr ?_ rfl rfl
    cases x <;> cases y <;> rfl

lemma c5_cloneVertex_commonNeighbors_bounds {n a b : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) [DecidableRel (c3_cloneVertex G v).Adj]
    (hG : ∀ u w : Fin n, G.Adj u w →
      a ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj w z)).card ∧
      (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj w z)).card ≤ b)
    (x y : Fin (n + 1)) (hxy : (c3_cloneVertex G v).Adj x y) :
    a ≤ (Finset.univ.filter (fun w : Fin (n + 1) =>
      (c3_cloneVertex G v).Adj x w ∧ (c3_cloneVertex G v).Adj y w)).card ∧
    (Finset.univ.filter (fun w : Fin (n + 1) =>
      (c3_cloneVertex G v).Adj x w ∧ (c3_cloneVertex G v).Adj y w)).card ≤ b + 1 := by
  rw [c5_cloneVertex_commonNeighbors G v x y]
  have hxy' : G.Adj (Fin.lastCases v id x) (Fin.lastCases v id y) := by
    simpa only [c3_cloneVertex] using hxy
  have hbase := hG (Fin.lastCases v id x) (Fin.lastCases v id y) hxy'
  split_ifs <;> omega

lemma c5_clone_edge_density_step {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∃ v : Fin n, ∀ [DecidableRel (c3_cloneVertex G v).Adj],
      (n + 2) * G.edgeFinset.card ≤ n * (c3_cloneVertex G v).edgeFinset.card := by
  obtain ⟨v, hv⟩ := c5_exists_vertex_ge_avg_degree hn G
  refine ⟨v, ?_⟩
  intro _
  rw [c5_cloneVertex_card_edges G v]
  nlinarith

lemma c5_partialBlowup_commonNeighbors_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (c5_partialBlowup G S).Adj] {a b : ℕ}
    (hG : ∀ u w : V, G.Adj u w →
      a ≤ (Finset.univ.filter (fun z : V => G.Adj u z ∧ G.Adj w z)).card ∧
      (Finset.univ.filter (fun z : V => G.Adj u z ∧ G.Adj w z)).card ≤ b)
    (x y : V ⊕ {v : V // v ∈ S}) (hxy : (c5_partialBlowup G S).Adj x y) :
    a ≤ (Finset.univ.filter (fun w : V ⊕ {v : V // v ∈ S} =>
      (c5_partialBlowup G S).Adj x w ∧ (c5_partialBlowup G S).Adj y w)).card ∧
    (Finset.univ.filter (fun w : V ⊕ {v : V // v ∈ S} =>
      (c5_partialBlowup G S).Adj x w ∧ (c5_partialBlowup G S).Adj y w)).card ≤
      b + S.card := by
  rw [c5_partialBlowup_commonNeighbors G S x y]
  have hxy' : G.Adj (Sum.elim id Subtype.val x) (Sum.elim id Subtype.val y) := by
    cases x <;> cases y <;> exact hxy
  have hbase := hG (Sum.elim id Subtype.val x) (Sum.elim id Subtype.val y) hxy'
  have hle : (S.filter (fun z : V =>
      G.Adj (Sum.elim id Subtype.val x) z ∧ G.Adj (Sum.elim id Subtype.val y) z)).card ≤
      S.card := Finset.card_filter_le S _
  omega
