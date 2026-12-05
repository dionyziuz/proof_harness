import Mathlib

/-!
# Erdős Problem #85 — Minimum Degree Forcing `C_4` (`f(n)`): Reiman Upper Bounds, Symplectic Polarity & Ring-Graph Constructions

Standalone Mathlib-only formalization of **68 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #85 (Erdős, 1975)**:

> Let $f(n)$ be the smallest integer such that every $n$-vertex graph with minimum degree
> $\ge f(n)$ contains a $4$-cycle $C_4$. Is it true that $f(n+1) \ge f(n)$ for all large $n$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Reiman Degree-Sum & Sharp Upper Bounds (`c2_reiman_degree_sum`, `c2_f_reiman_upper`,
   `c5_f_le_of_le_sq_sub`, `c5_f_le_of_odd_le_sq_sub_add_one`):**
   Unconditional `C_4`-free degree-sum bounds and tight quadratic upper bounds on `Erdos85.f n`.
2. **Exact Small-`n` Values & Non-Monotonicity at `n = 3` (`c3_f_zero` .. `c3_f_four`,
   `c3_not_monotone_at_three`, `c5_f_sixteen_eq_five`):**
   Proves `f 0 = 1`, `f 1 = 1`, `f 2 = 2`, `f 3 = 3`, `f 4 = 2` (so `¬ (f 3 ≤ f 4)`), and `f 16 = 5`.
3. **Algebraic & Explicit `C_4`-Free Constructions (`c3_sympChar2Graph_c4_free_and_regular`,
   `c5_polarityGraph`, `c4_ringGraph_not_c4`, `c4_toy_even_d4_ring`, `c4_toy_even_d4_all`):**
   Characteristic-2 symplectic polarity `C_4`-free regular graphs on `|F|^2 - 1` vertices, plus
   explicit `4`-regular `C_4`-free ring-graph families covering all even `n ≥ 16`.
4. **Extension & Disjoint-Union Framework (`c1_f_le_f_succ_iff_exists`,
   `c2_extend_by_two_packing`, `c3_f_add_ge_min`, `c3_f_le_f_mul`).**
-/

namespace Erdos85

open SimpleGraph Finset Filter

noncomputable def f (n : ℕ) : ℕ :=
  open scoped Classical in
  sInf {k : ℕ | ∀ (G : SimpleGraph (Fin n)), G.minDegree ≥ k → (cycleGraph 4) ⊑ G}

def Target : Prop :=
  ∀ᶠ n in atTop, f n ≤ f (n + 1)

end Erdos85

set_option linter.unusedVariables false

lemma test_f_type (n : ℕ) :
    Erdos85.f n = sInf {k | ∀ (G : SimpleGraph (Fin n)), @SimpleGraph.minDegree _ G _ (Classical.decRel G.Adj) ≥ k → (SimpleGraph.cycleGraph 4).IsContained G} := by
  rfl

noncomputable def c1_minDeg {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  @SimpleGraph.minDegree _ G _ (Classical.decRel G.Adj)

lemma c1_f_eq_sInf (n : ℕ) :
    Erdos85.f n =
      sInf {k | ∀ (G : SimpleGraph (Fin n)), c1_minDeg G ≥ k → (SimpleGraph.cycleGraph 4).IsContained G} := by
  rfl

lemma c1_f_set_nonempty (n : ℕ) :
    {k | ∀ (G : SimpleGraph (Fin n)), c1_minDeg G ≥ k → (SimpleGraph.cycleGraph 4).IsContained G}.Nonempty := by
  refine ⟨n + 1, fun G hG => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmin : c1_minDeg G = 0 := by
      unfold c1_minDeg
      simp [SimpleGraph.minDegree]
    omega
  · let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    have hle : c1_minDeg G ≤ G.degree ⟨0, hn⟩ := SimpleGraph.minDegree_le_degree G ⟨0, hn⟩
    have hlt : G.degree ⟨0, hn⟩ < Fintype.card (Fin n) := G.degree_lt_card_verts ⟨0, hn⟩
    simp only [Fintype.card_fin] at hlt
    omega

lemma c1_f_spec (n : ℕ) (G : SimpleGraph (Fin n)) (hG : Erdos85.f n ≤ c1_minDeg G) :
    (SimpleGraph.cycleGraph 4).IsContained G := by
  rw [c1_f_eq_sInf] at hG
  exact Nat.sInf_mem (c1_f_set_nonempty n) G hG

lemma c1_f_le_iff (n k : ℕ) :
    Erdos85.f n ≤ k ↔
      ∀ (G : SimpleGraph (Fin n)), c1_minDeg G ≥ k → (SimpleGraph.cycleGraph 4).IsContained G := by
  constructor
  · intro h G hG
    exact c1_f_spec n G (le_trans h hG)
  · intro h
    rw [c1_f_eq_sInf]
    exact Nat.sInf_le h

lemma c1_lt_f_iff (n k : ℕ) :
    k < Erdos85.f n ↔
      ∃ (G : SimpleGraph (Fin n)), k ≤ c1_minDeg G ∧ ¬ (SimpleGraph.cycleGraph 4).IsContained G := by
  rw [← not_le, c1_f_le_iff]
  push Not
  rfl

lemma c1_f_pos (n : ℕ) : 1 ≤ Erdos85.f n := by
  by_contra h
  have h0 : Erdos85.f n = 0 := by omega
  have hbot : (SimpleGraph.cycleGraph 4).IsContained (⊥ : SimpleGraph (Fin n)) :=
    c1_f_spec n ⊥ (by omega)
  rcases hbot with ⟨f⟩
  have hadj : (SimpleGraph.cycleGraph 4).Adj 0 1 := by
    rw [SimpleGraph.cycleGraph_adj]
    decide
  exact f.toHom.map_rel hadj

lemma c1_f_le_f_succ_iff (n : ℕ) :
    Erdos85.f n ≤ Erdos85.f (n + 1) ↔
      ∀ (G : SimpleGraph (Fin n)), ¬ (SimpleGraph.cycleGraph 4).IsContained G →
        ∃ (G' : SimpleGraph (Fin (n + 1))),
          ¬ (SimpleGraph.cycleGraph 4).IsContained G' ∧ c1_minDeg G ≤ c1_minDeg G' := by
  constructor
  · intro h G hG
    have hlt : c1_minDeg G < Erdos85.f n := (c1_lt_f_iff n (c1_minDeg G)).2 ⟨G, le_rfl, hG⟩
    rcases (c1_lt_f_iff (n + 1) (c1_minDeg G)).1 (lt_of_lt_of_le hlt h) with ⟨G', hdeg, hno⟩
    exact ⟨G', hno, hdeg⟩
  · intro h
    rw [c1_f_le_iff]
    intro G hG
    by_contra hno
    obtain ⟨G', hG'no, hdeg⟩ := h G hno
    exact hG'no (c1_f_spec (n + 1) G' (le_trans hG hdeg))

lemma c1_f_le_f_succ_iff_exists (n : ℕ) :
    Erdos85.f n ≤ Erdos85.f (n + 1) ↔
      ∃ (G' : SimpleGraph (Fin (n + 1))),
        Erdos85.f n - 1 ≤ c1_minDeg G' ∧ ¬ (SimpleGraph.cycleGraph 4).IsContained G' := by
  have hpos : 1 ≤ Erdos85.f n := c1_f_pos n
  rw [← c1_lt_f_iff]
  omega

lemma c1_target_of_eventually_extend
    (h : ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)),
      ¬ (SimpleGraph.cycleGraph 4).IsContained G →
      ∃ (G' : SimpleGraph (Fin (n + 1))),
        ¬ (SimpleGraph.cycleGraph 4).IsContained G' ∧ c1_minDeg G ≤ c1_minDeg G') :
    True ↔ ∀ᶠ n in Filter.atTop, Erdos85.f n ≤ Erdos85.f (n + 1) := by
  refine iff_of_true trivial ?_
  rw [Filter.eventually_atTop]
  rcases h with ⟨N, hN⟩
  exact ⟨N, fun n hn => (c1_f_le_f_succ_iff n).2 (hN n hn)⟩

lemma c1_c4_contained_iff {V : Type*} (G : SimpleGraph V) :
    (SimpleGraph.cycleGraph 4).IsContained G ↔
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toHom 0, f.toHom 1, f.toHom 2, f.toHom 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact f.injective'.ne (by decide)
    · exact f.injective'.ne (by decide)
    · exact f.toHom.map_rel (by rw [SimpleGraph.cycleGraph_adj]; decide)
    · exact f.toHom.map_rel (by rw [SimpleGraph.cycleGraph_adj]; decide)
    · exact f.toHom.map_rel (by rw [SimpleGraph.cycleGraph_adj]; decide)
    · exact f.toHom.map_rel (by rw [SimpleGraph.cycleGraph_adj]; decide)
  · rintro ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
    have hne_ab : a ≠ b := hab.ne
    have hne_bc : b ≠ c := hbc.ne
    have hne_cd : c ≠ d := hcd.ne
    have hne_da : d ≠ a := hda.ne
    let fn : Fin 4 → V := fun i =>
      match i with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c
      | ⟨3, _⟩ => d
    have hinj : Function.Injective fn := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [fn] at hij ⊢ <;>
        first | rfl
              | exact absurd hij hne_ab | exact absurd hij hac | exact absurd hij hne_da.symm
              | exact absurd hij hne_ab.symm | exact absurd hij hne_bc | exact absurd hij hbd
              | exact absurd hij hac.symm | exact absurd hij hne_bc.symm | exact absurd hij hne_cd
              | exact absurd hij hne_da | exact absurd hij hbd.symm | exact absurd hij hne_cd.symm
    have hmap : ∀ {i j : Fin 4}, (SimpleGraph.cycleGraph 4).Adj i j → G.Adj (fn i) (fn j) := by
      intro i j hij
      rw [SimpleGraph.cycleGraph_adj] at hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact hab
        | exact hab.symm
        | exact hbc
        | exact hbc.symm
        | exact hcd
        | exact hcd.symm
        | exact hda
        | exact hda.symm
    exact ⟨⟨⟨fn, hmap⟩, hinj⟩⟩

lemma c1_not_c4_iff_common_subsingleton {V : Type*} (G : SimpleGraph V) :
    ¬ (SimpleGraph.cycleGraph 4).IsContained G ↔
      ∀ a c : V, a ≠ c → ∀ b d : V, G.Adj a b → G.Adj c b → G.Adj a d → G.Adj c d → b = d := by
  rw [c1_c4_contained_iff]
  constructor
  · intro h a c hac b d hab hcb had hcd
    by_contra hbd
    exact h ⟨a, b, c, d, hac, hbd, hab, hcb.symm, hcd, had.symm⟩
  · rintro h ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
    exact hbd (h a c hac b d hab hbc.symm hda.symm hcd)

lemma c2_neighbor_erase_pairwiseDisjoint {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hG : ¬ (SimpleGraph.cycleGraph 4).IsContained G) (v : Fin n) :
    ((G.neighborFinset v : Set (Fin n))).PairwiseDisjoint
      (fun u => (G.neighborFinset u).erase v) := by
  intro u1 hu1 u2 hu2 hne
  change Disjoint ((G.neighborFinset u1).erase v) ((G.neighborFinset u2).erase v)
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu1 hu2
  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1 hw2
  have hsub := (c1_not_c4_iff_common_subsingleton G).1 hG u1 u2 hne v w hu1.symm hu2.symm hw1.2 hw2.2
  exact hw1.1 hsub.symm

lemma c2_reiman_degree_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hG : ¬ (SimpleGraph.cycleGraph 4).IsContained G) (v : Fin n) :
    ∑ u ∈ G.neighborFinset v, (G.degree u - 1) ≤ n - 1 := by
  have hpd := c2_neighbor_erase_pairwiseDisjoint G hG v
  have hcard :
      ((G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)).card =
        ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card :=
    Finset.card_biUnion hpd
  have hsub :
      (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v) ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨u, _, hwu⟩
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hwu).1, Finset.mem_univ w⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
  have hsum :
      ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card =
        ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hv_mem : v ∈ G.neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset]
      exact ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
    rw [Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree]
  rw [← hsum]
  exact hle

lemma c2_reiman_minDeg_bound {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hG : ¬ (SimpleGraph.cycleGraph 4).IsContained G) :
    c1_minDeg G * (c1_minDeg G - 1) + 1 ≤ n := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let v : Fin n := ⟨0, hn⟩
  have hsum := c2_reiman_degree_sum G hG v
  have h1 : (G.neighborFinset v).card * (c1_minDeg G - 1) ≤
      ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    calc (G.neighborFinset v).card * (c1_minDeg G - 1)
        = ∑ _u ∈ G.neighborFinset v, (c1_minDeg G - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hle : c1_minDeg G ≤ G.degree u := SimpleGraph.minDegree_le_degree G u
            omega
  have h2 : c1_minDeg G ≤ (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact SimpleGraph.minDegree_le_degree G v
  have h3 : c1_minDeg G * (c1_minDeg G - 1) ≤ (G.neighborFinset v).card * (c1_minDeg G - 1) :=
    Nat.mul_le_mul_right _ h2
  omega

lemma c2_f_reiman_upper {n : ℕ} (hn : 1 ≤ n) :
    (Erdos85.f n - 1) * (Erdos85.f n - 2) + 1 ≤ n := by
  have hpos : 1 ≤ Erdos85.f n := c1_f_pos n
  have hlt : Erdos85.f n - 1 < Erdos85.f n := by omega
  rcases (c1_lt_f_iff n (Erdos85.f n - 1)).1 hlt with ⟨G, hdeg, hG⟩
  have hreim := c2_reiman_minDeg_bound hn G hG
  have hmul : (Erdos85.f n - 1) * (Erdos85.f n - 2) ≤ c1_minDeg G * (c1_minDeg G - 1) := by
    apply Nat.mul_le_mul
    · exact hdeg
    · omega
  omega

lemma c2_extend_by_two_packing {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ¬ (SimpleGraph.cycleGraph 4).IsContained G)
    (S : Finset (Fin n)) (hcard : c1_minDeg G ≤ S.card)
    (hpack : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ∀ z : Fin n, ¬ (G.Adj u z ∧ G.Adj w z)) :
    ∃ G' : SimpleGraph (Fin (n + 1)),
      ¬ (SimpleGraph.cycleGraph 4).IsContained G' ∧ c1_minDeg G ≤ c1_minDeg G' := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let adj' : Fin (n + 1) → Fin (n + 1) → Prop := fun x y =>
    if hx : x.val < n then
      if hy : y.val < n then G.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else ⟨x.val, hx⟩ ∈ S
    else
      if hy : y.val < n then ⟨y.val, hy⟩ ∈ S
      else False
  let G' : SimpleGraph (Fin (n + 1)) :=
    { Adj := adj'
      symm := ⟨by
        intro x y hxy
        dsimp only [adj'] at hxy ⊢
        by_cases hx : x.val < n
        · by_cases hy : y.val < n
          · simp only [hx, hy, ↓reduceDIte] at hxy ⊢
            exact hxy.symm
          · simp only [hx, hy, ↓reduceDIte] at hxy ⊢
            exact hxy
        · by_cases hy : y.val < n
          · simp only [hx, hy, ↓reduceDIte] at hxy ⊢
            exact hxy
          · simp only [hx, hy, ↓reduceDIte] at hxy ⊢⟩
      loopless := ⟨by
        intro x hx
        dsimp only [adj'] at hx
        by_cases hxn : x.val < n
        · simp only [hxn, ↓reduceDIte] at hx
          exact hx.ne rfl
        · simp only [hxn, ↓reduceDIte] at hx⟩ }
  refine ⟨G', ?_, ?_⟩
  · rw [c1_not_c4_iff_common_subsingleton]
    intro a c hac b d hab hcb had hcd
    by_cases ha : a.val < n
    · by_cases hc : c.val < n
      · have hac' : (⟨a.val, ha⟩ : Fin n) ≠ ⟨c.val, hc⟩ := by
          intro heq
          have hval : a.val = c.val := congrArg (fun z : Fin n => z.val) heq
          exact hac (Fin.ext hval)
        by_cases hb : b.val < n
        · by_cases hd : d.val < n
          · have hab' : G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by simpa [G', adj', ha, hb] using hab
            have hcb' : G.Adj ⟨c.val, hc⟩ ⟨b.val, hb⟩ := by simpa [G', adj', hc, hb] using hcb
            have had' : G.Adj ⟨a.val, ha⟩ ⟨d.val, hd⟩ := by simpa [G', adj', ha, hd] using had
            have hcd' : G.Adj ⟨c.val, hc⟩ ⟨d.val, hd⟩ := by simpa [G', adj', hc, hd] using hcd
            have hbd' := (c1_not_c4_iff_common_subsingleton G).1 hG _ _ hac' _ _ hab' hcb' had' hcd'
            exact Fin.ext (congrArg (fun z : Fin n => z.val) hbd')
          · have hab' : G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by simpa [G', adj', ha, hb] using hab
            have hcb' : G.Adj ⟨c.val, hc⟩ ⟨b.val, hb⟩ := by simpa [G', adj', hc, hb] using hcb
            have haS : ⟨a.val, ha⟩ ∈ S := by simpa [G', adj', ha, hd] using had
            have hcS : ⟨c.val, hc⟩ ∈ S := by simpa [G', adj', hc, hd] using hcd
            exact False.elim (hpack _ haS _ hcS hac' ⟨b.val, hb⟩ ⟨hab', hcb'⟩)
        · by_cases hd : d.val < n
          · have had' : G.Adj ⟨a.val, ha⟩ ⟨d.val, hd⟩ := by simpa [G', adj', ha, hd] using had
            have hcd' : G.Adj ⟨c.val, hc⟩ ⟨d.val, hd⟩ := by simpa [G', adj', hc, hd] using hcd
            have haS : ⟨a.val, ha⟩ ∈ S := by simpa [G', adj', ha, hb] using hab
            have hcS : ⟨c.val, hc⟩ ∈ S := by simpa [G', adj', hc, hb] using hcb
            exact False.elim (hpack _ haS _ hcS hac' ⟨d.val, hd⟩ ⟨had', hcd'⟩)
          · exact Fin.ext (by omega)
      · have hb : b.val < n := by
          by_contra hb'
          simp [G', adj', hc, hb'] at hcb
        have hd : d.val < n := by
          by_contra hd'
          simp [G', adj', hc, hd'] at hcd
        have hab' : G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by simpa [G', adj', ha, hb] using hab
        have had' : G.Adj ⟨a.val, ha⟩ ⟨d.val, hd⟩ := by simpa [G', adj', ha, hd] using had
        have hbS : ⟨b.val, hb⟩ ∈ S := by simpa [G', adj', hc, hb] using hcb
        have hdS : ⟨d.val, hd⟩ ∈ S := by simpa [G', adj', hc, hd] using hcd
        by_contra hbd
        have hbd' : (⟨b.val, hb⟩ : Fin n) ≠ ⟨d.val, hd⟩ := by
          intro heq
          have hval : b.val = d.val := congrArg (fun z : Fin n => z.val) heq
          exact hbd (Fin.ext hval)
        exact hpack _ hbS _ hdS hbd' ⟨a.val, ha⟩ ⟨hab'.symm, had'.symm⟩
    · have hc : c.val < n := by
        by_contra hc'
        exact hac (Fin.ext (by omega))
      have hb : b.val < n := by
        by_contra hb'
        simp [G', adj', ha, hb'] at hab
      have hd : d.val < n := by
        by_contra hd'
        simp [G', adj', ha, hd'] at had
      have hcb' : G.Adj ⟨c.val, hc⟩ ⟨b.val, hb⟩ := by simpa [G', adj', hc, hb] using hcb
      have hcd' : G.Adj ⟨c.val, hc⟩ ⟨d.val, hd⟩ := by simpa [G', adj', hc, hd] using hcd
      have hbS : ⟨b.val, hb⟩ ∈ S := by simpa [G', adj', ha, hb] using hab
      have hdS : ⟨d.val, hd⟩ ∈ S := by simpa [G', adj', ha, hd] using had
      by_contra hbd
      have hbd' : (⟨b.val, hb⟩ : Fin n) ≠ ⟨d.val, hd⟩ := by
        intro heq
        have hval : b.val = d.val := congrArg (fun z : Fin n => z.val) heq
        exact hbd (Fin.ext hval)
      exact hpack _ hbS _ hdS hbd' ⟨c.val, hc⟩ ⟨hcb'.symm, hcd'.symm⟩
  · let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
    have hdeg_all : ∀ x : Fin (n + 1), c1_minDeg G ≤ G'.degree x := by
      intro x
      by_cases hx : x.val < n
      · let x0 : Fin n := ⟨x.val, hx⟩
        have h1 : c1_minDeg G ≤ G.degree x0 := SimpleGraph.minDegree_le_degree G x0
        have h2 : G.degree x0 ≤ G'.degree x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hinj : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) := Fin.castSucc_injective n
          calc (G.neighborFinset x0).card
              = ((G.neighborFinset x0).image Fin.castSucc).card := (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (G'.neighborFinset x).card := by
                apply Finset.card_le_card
                intro y hy
                rw [Finset.mem_image] at hy
                rcases hy with ⟨u, hu, rfl⟩
                rw [SimpleGraph.mem_neighborFinset] at hu ⊢
                simpa [G', adj', hx, u.isLt, x0] using hu
        exact le_trans h1 h2
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hinj : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) := Fin.castSucc_injective n
        calc c1_minDeg G ≤ S.card := hcard
          _ = (S.image Fin.castSucc).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (G'.neighborFinset x).card := by
              apply Finset.card_le_card
              intro y hy
              rw [Finset.mem_image] at hy
              rcases hy with ⟨u, hu, rfl⟩
              rw [SimpleGraph.mem_neighborFinset]
              simpa [G', adj', hx, u.isLt] using hu
    rcases SimpleGraph.exists_minimal_degree_vertex G' with ⟨v, hv⟩
    rw [show c1_minDeg G' = G'.minDegree from rfl, hv]
    exact hdeg_all v

lemma c3_disjoint_union_c4_free {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (h₁ : ¬ (SimpleGraph.cycleGraph 4).IsContained G₁)
    (h₂ : ¬ (SimpleGraph.cycleGraph 4).IsContained G₂) :
    ∃ G : SimpleGraph (Fin (n₁ + n₂)),
      ¬ (SimpleGraph.cycleGraph 4).IsContained G ∧
        min (c1_minDeg G₁) (c1_minDeg G₂) ≤ c1_minDeg G := by
  let _ : DecidableRel G₁.Adj := Classical.decRel G₁.Adj
  let _ : DecidableRel G₂.Adj := Classical.decRel G₂.Adj
  let adj : Fin (n₁ + n₂) → Fin (n₁ + n₂) → Prop := fun x y =>
    if hx : x.val < n₁ then
      if hy : y.val < n₁ then G₁.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ else False
    else
      if hy : y.val < n₁ then False else G₂.Adj ⟨x.val - n₁, by omega⟩ ⟨y.val - n₁, by omega⟩
  let G : SimpleGraph (Fin (n₁ + n₂)) :=
    { Adj := adj
      symm := ⟨by
        intro x y hxy
        dsimp only [adj] at hxy ⊢
        by_cases hx : x.val < n₁
        · by_cases hy : y.val < n₁
          · simp only [hx, hy, ↓reduceDIte] at hxy ⊢
            exact hxy.symm
          · simp only [hx, hy, ↓reduceDIte] at hxy ⊢
        · by_cases hy : y.val < n₁
          · simp only [hx, hy, ↓reduceDIte] at hxy ⊢
          · simp only [hx, hy, ↓reduceDIte] at hxy ⊢
            exact hxy.symm⟩
      loopless := ⟨by
        intro x hx
        dsimp only [adj] at hx
        by_cases hx1 : x.val < n₁
        · simp only [hx1, ↓reduceDIte] at hx
          exact hx.ne rfl
        · simp only [hx1, ↓reduceDIte] at hx
          exact hx.ne rfl⟩ }
  refine ⟨G, ?_, ?_⟩
  · rw [c1_not_c4_iff_common_subsingleton]
    intro a c hac b d hab hcb had hcd
    by_cases ha : a.val < n₁
    · have hb : b.val < n₁ := by
        by_contra hb'
        dsimp only [G, adj] at hab
        rw [dif_pos ha, dif_neg hb'] at hab
        exact hab
      have hd : d.val < n₁ := by
        by_contra hd'
        dsimp only [G, adj] at had
        rw [dif_pos ha, dif_neg hd'] at had
        exact had
      have hc : c.val < n₁ := by
        by_contra hc'
        dsimp only [G, adj] at hcb
        rw [dif_neg hc', dif_pos hb] at hcb
        exact hcb
      have hac' : (⟨a.val, ha⟩ : Fin n₁) ≠ ⟨c.val, hc⟩ := by
        intro heq
        exact hac (Fin.ext (congrArg (fun z : Fin n₁ => z.val) heq))
      have hab' : G₁.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
        dsimp only [G, adj] at hab; rwa [dif_pos ha, dif_pos hb] at hab
      have hcb' : G₁.Adj ⟨c.val, hc⟩ ⟨b.val, hb⟩ := by
        dsimp only [G, adj] at hcb; rwa [dif_pos hc, dif_pos hb] at hcb
      have had' : G₁.Adj ⟨a.val, ha⟩ ⟨d.val, hd⟩ := by
        dsimp only [G, adj] at had; rwa [dif_pos ha, dif_pos hd] at had
      have hcd' : G₁.Adj ⟨c.val, hc⟩ ⟨d.val, hd⟩ := by
        dsimp only [G, adj] at hcd; rwa [dif_pos hc, dif_pos hd] at hcd
      have hbd' := (c1_not_c4_iff_common_subsingleton G₁).1 h₁ _ _ hac' _ _ hab' hcb' had' hcd'
      exact Fin.ext (congrArg (fun z : Fin n₁ => z.val) hbd')
    · have hb : ¬ b.val < n₁ := by
        intro hb'
        dsimp only [G, adj] at hab
        rw [dif_neg ha, dif_pos hb'] at hab
        exact hab
      have hd : ¬ d.val < n₁ := by
        intro hd'
        dsimp only [G, adj] at had
        rw [dif_neg ha, dif_pos hd'] at had
        exact had
      have hc : ¬ c.val < n₁ := by
        intro hc'
        dsimp only [G, adj] at hcb
        rw [dif_pos hc', dif_neg hb] at hcb
        exact hcb
      have hac' : (⟨a.val - n₁, by omega⟩ : Fin n₂) ≠ ⟨c.val - n₁, by omega⟩ := by
        intro heq
        have hval : a.val - n₁ = c.val - n₁ := congrArg (fun z : Fin n₂ => z.val) heq
        exact hac (Fin.ext (by omega))
      have hab' : G₂.Adj ⟨a.val - n₁, by omega⟩ ⟨b.val - n₁, by omega⟩ := by
        dsimp only [G, adj] at hab; rwa [dif_neg ha, dif_neg hb] at hab
      have hcb' : G₂.Adj ⟨c.val - n₁, by omega⟩ ⟨b.val - n₁, by omega⟩ := by
        dsimp only [G, adj] at hcb; rwa [dif_neg hc, dif_neg hb] at hcb
      have had' : G₂.Adj ⟨a.val - n₁, by omega⟩ ⟨d.val - n₁, by omega⟩ := by
        dsimp only [G, adj] at had; rwa [dif_neg ha, dif_neg hd] at had
      have hcd' : G₂.Adj ⟨c.val - n₁, by omega⟩ ⟨d.val - n₁, by omega⟩ := by
        dsimp only [G, adj] at hcd; rwa [dif_neg hc, dif_neg hd] at hcd
      have hbd' := (c1_not_c4_iff_common_subsingleton G₂).1 h₂ _ _ hac' _ _ hab' hcb' had' hcd'
      have hval : b.val - n₁ = d.val - n₁ := congrArg (fun z : Fin n₂ => z.val) hbd'
      exact Fin.ext (by omega)
  · let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    have : Nonempty (Fin (n₁ + n₂)) := ⟨⟨0, by omega⟩⟩
    rcases SimpleGraph.exists_minimal_degree_vertex G with ⟨v, hv⟩
    rw [show c1_minDeg G = G.minDegree from rfl, hv]
    by_cases hv1 : v.val < n₁
    · let v1 : Fin n₁ := ⟨v.val, hv1⟩
      have h1 : min (c1_minDeg G₁) (c1_minDeg G₂) ≤ G₁.degree v1 :=
        le_trans (min_le_left _ _) (SimpleGraph.minDegree_le_degree G₁ v1)
      have h2 : G₁.degree v1 ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        let emb : Fin n₁ → Fin (n₁ + n₂) := fun u => ⟨u.val, by omega⟩
        have hinj : Function.Injective emb := fun u w h =>
          Fin.ext (congrArg (fun z : Fin (n₁ + n₂) => z.val) h)
        calc (G₁.neighborFinset v1).card
            = ((G₁.neighborFinset v1).image emb).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (G.neighborFinset v).card := by
              apply Finset.card_le_card
              intro y hy
              rw [Finset.mem_image] at hy
              rcases hy with ⟨u, hu, rfl⟩
              rw [SimpleGraph.mem_neighborFinset] at hu ⊢
              dsimp only [G, adj, emb]
              rw [dif_pos hv1, dif_pos u.isLt]
              exact hu
      exact le_trans h1 h2
    · let v2 : Fin n₂ := ⟨v.val - n₁, by omega⟩
      have h1 : min (c1_minDeg G₁) (c1_minDeg G₂) ≤ G₂.degree v2 :=
        le_trans (min_le_right _ _) (SimpleGraph.minDegree_le_degree G₂ v2)
      have h2 : G₂.degree v2 ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        let emb : Fin n₂ → Fin (n₁ + n₂) := fun u => ⟨u.val + n₁, by omega⟩
        have hinj : Function.Injective emb := fun u w h => by
          have : u.val + n₁ = w.val + n₁ := congrArg (fun z : Fin (n₁ + n₂) => z.val) h
          exact Fin.ext (by omega)
        calc (G₂.neighborFinset v2).card
            = ((G₂.neighborFinset v2).image emb).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (G.neighborFinset v).card := by
              apply Finset.card_le_card
              intro y hy
              rw [Finset.mem_image] at hy
              rcases hy with ⟨u, hu, rfl⟩
              rw [SimpleGraph.mem_neighborFinset] at hu ⊢
              dsimp only [G, adj, emb]
              have hu_not : ¬ (u.val + n₁ < n₁) := by omega
              rw [dif_neg hv1, dif_neg hu_not]
              have hsub : (⟨u.val + n₁ - n₁, by omega⟩ : Fin n₂) = u :=
                Fin.ext (Nat.add_sub_cancel u.val n₁)
              rw [hsub]
              exact hu
      exact le_trans h1 h2

lemma c3_f_add_ge_min {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    min (Erdos85.f n₁) (Erdos85.f n₂) ≤ Erdos85.f (n₁ + n₂) := by
  have hp1 : 1 ≤ Erdos85.f n₁ := c1_f_pos n₁
  have hp2 : 1 ≤ Erdos85.f n₂ := c1_f_pos n₂
  rcases (c1_lt_f_iff n₁ (Erdos85.f n₁ - 1)).1 (by omega) with ⟨G₁, hd1, hG1⟩
  rcases (c1_lt_f_iff n₂ (Erdos85.f n₂ - 1)).1 (by omega) with ⟨G₂, hd2, hG2⟩
  rcases c3_disjoint_union_c4_free hn₁ hn₂ G₁ G₂ hG1 hG2 with ⟨G, hG, hdeg⟩
  have hlt : min (Erdos85.f n₁) (Erdos85.f n₂) - 1 < Erdos85.f (n₁ + n₂) := by
    rw [c1_lt_f_iff]
    refine ⟨G, ?_, hG⟩
    exact le_trans (by omega : min (Erdos85.f n₁) (Erdos85.f n₂) - 1 ≤ min (c1_minDeg G₁) (c1_minDeg G₂)) hdeg
  omega

lemma c3_f_le_f_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Erdos85.f n ≤ Erdos85.f (k * n) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hih := ih hm
      have hmul : (m + 1) * n = m * n + n := by ring
      rw [hmul]
      have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
      have hadd := c3_f_add_ge_min hmn hn
      exact le_trans (le_min hih le_rfl) hadd

lemma c3_minDeg_top {n : ℕ} (hn : 1 ≤ n) :
    c1_minDeg (⊤ : SimpleGraph (Fin n)) = n - 1 := by
  let _ : DecidableRel (⊤ : SimpleGraph (Fin n)).Adj := Classical.decRel _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases SimpleGraph.exists_minimal_degree_vertex (⊤ : SimpleGraph (Fin n)) with ⟨v, hv⟩
  rw [show c1_minDeg (⊤ : SimpleGraph (Fin n)) = (⊤ : SimpleGraph (Fin n)).minDegree from rfl, hv]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext x
    simp [SimpleGraph.mem_neighborFinset, ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

lemma c3_f_zero : Erdos85.f 0 = 1 := by
  have hpos := c1_f_pos 0
  have hle : Erdos85.f 0 ≤ 1 := by
    rw [c1_f_le_iff]
    intro G hG
    have h0 : c1_minDeg G = 0 := by
      unfold c1_minDeg
      simp [SimpleGraph.minDegree]
    omega
  omega

lemma c3_f_one : Erdos85.f 1 = 1 := by
  have hpos := c1_f_pos 1
  have hle : Erdos85.f 1 ≤ 1 := by
    rw [c1_f_le_iff]
    intro G hG
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    have h1 : c1_minDeg G ≤ G.degree 0 := SimpleGraph.minDegree_le_degree G 0
    have h2 : G.degree 0 < 1 := G.degree_lt_card_verts 0
    omega
  omega

lemma c3_f_two : Erdos85.f 2 = 2 := by
  have hle : Erdos85.f 2 ≤ 2 := by
    rw [c1_f_le_iff]
    intro G hG
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    have h1 : c1_minDeg G ≤ G.degree 0 := SimpleGraph.minDegree_le_degree G 0
    have h2 : G.degree 0 < 2 := G.degree_lt_card_verts 0
    omega
  have hgt : 1 < Erdos85.f 2 := by
    rw [c1_lt_f_iff]
    refine ⟨⊤, ?_, ?_⟩
    · rw [c3_minDeg_top (by omega)]
    · rw [c1_c4_contained_iff]
      rintro ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp at hac hbd hab hbc hcd hda
  omega

lemma c3_f_three : Erdos85.f 3 = 3 := by
  have hle : Erdos85.f 3 ≤ 3 := by
    rw [c1_f_le_iff]
    intro G hG
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    have h1 : c1_minDeg G ≤ G.degree 0 := SimpleGraph.minDegree_le_degree G 0
    have h2 : G.degree 0 < 3 := G.degree_lt_card_verts 0
    omega
  have hgt : 2 < Erdos85.f 3 := by
    rw [c1_lt_f_iff]
    refine ⟨⊤, ?_, ?_⟩
    · rw [c3_minDeg_top (by omega)]
    · rw [c1_c4_contained_iff]
      rintro ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp at hac hbd hab hbc hcd hda
  omega

lemma c3_f_four : Erdos85.f 4 = 2 := by
  have hgt : 1 < Erdos85.f 4 := by
    have hmul := c3_f_le_f_mul (n := 2) (k := 2) (by omega) (by omega)
    rw [c3_f_two] at hmul
    change 2 ≤ Erdos85.f 4 at hmul
    omega
  have hle : Erdos85.f 4 ≤ 2 := by
    rw [c1_f_le_iff]
    intro G hG
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    by_contra hno
    have hsub := (c1_not_c4_iff_common_subsingleton G).1 hno
    have hd : ∀ v : Fin 4, 2 ≤ (G.neighborFinset v).card := by
      intro v
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact le_trans hG (SimpleGraph.minDegree_le_degree G v)
    have hpair : ∀ a c : Fin 4, a ≠ c → ((G.neighborFinset a) ∩ (G.neighborFinset c)).card ≤ 1 := by
      intro a c hac
      rw [Finset.card_le_one]
      intro b hb d hd'
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb hd'
      exact hsub a c hac b d hb.1 hb.2 hd'.1 hd'.2
    have hall : ∀ a c : Fin 4, a ≠ c → G.Adj a c := by
      intro a c hac
      by_contra hnac
      have hsub_a : G.neighborFinset a ⊆ (Finset.univ.erase a).erase c := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        refine Finset.mem_erase.2 ⟨fun hxc => hnac (hxc ▸ hx), Finset.mem_erase.2 ⟨hx.ne.symm, Finset.mem_univ x⟩⟩
      have hsub_c : G.neighborFinset c ⊆ (Finset.univ.erase a).erase c := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        refine Finset.mem_erase.2 ⟨hx.ne.symm, Finset.mem_erase.2 ⟨fun hxa => hnac (hxa ▸ hx).symm, Finset.mem_univ x⟩⟩
      have hcard_target : ((Finset.univ.erase a).erase c).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hac.symm, Finset.mem_univ c⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      have ha_eq : G.neighborFinset a = (Finset.univ.erase a).erase c :=
        Finset.eq_of_subset_of_card_le hsub_a (by rw [hcard_target]; exact hd a)
      have hc_eq : G.neighborFinset c = (Finset.univ.erase a).erase c :=
        Finset.eq_of_subset_of_card_le hsub_c (by rw [hcard_target]; exact hd c)
      have hinter := hpair a c hac
      rw [ha_eq, hc_eq, Finset.inter_self, hcard_target] at hinter
      omega
    exact hno ((c1_c4_contained_iff G).2 ⟨0, 1, 2, 3, by decide, by decide,
      hall 0 1 (by decide), hall 1 2 (by decide), hall 2 3 (by decide), hall 3 0 (by decide)⟩)
  omega

lemma c3_not_monotone_at_three : ¬ (Erdos85.f 3 ≤ Erdos85.f 4) := by
  rw [c3_f_three, c3_f_four]
  omega

lemma c4_lt_f_of_fintype_graph {V : Type*} [Fintype V] [Nonempty V] {n k : ℕ}
    (hcard : Fintype.card V = n) (G : SimpleGraph V)
    (hno : ¬ (SimpleGraph.cycleGraph 4).IsContained G)
    (hdeg : ∀ [DecidableRel G.Adj] (v : V), k ≤ G.degree v) :
    k < Erdos85.f n := by
  rw [c1_lt_f_iff]
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
  refine ⟨G', ?_, ?_⟩
  · let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
    have : Nonempty (Fin n) := ⟨e (Classical.arbitrary V)⟩
    rcases SimpleGraph.exists_minimal_degree_vertex G' with ⟨v, hv⟩
    rw [show c1_minDeg G' = G'.minDegree from rfl, hv, ← SimpleGraph.card_neighborFinset_eq_degree]
    have h1 : k ≤ (G.neighborFinset (e.symm v)).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg (e.symm v)
    calc k ≤ (G.neighborFinset (e.symm v)).card := h1
      _ = ((G.neighborFinset (e.symm v)).image e).card := (Finset.card_image_of_injective _ e.injective).symm
      _ ≤ (G'.neighborFinset v).card := by
          apply Finset.card_le_card
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨u, hu, rfl⟩
          rw [SimpleGraph.mem_neighborFinset] at hu ⊢
          simpa [G', SimpleGraph.comap_adj] using hu
  · intro hc4
    rw [c1_c4_contained_iff] at hc4
    rcases hc4 with ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
    exact hno ((c1_c4_contained_iff G).2 ⟨e.symm a, e.symm b, e.symm c, e.symm d,
      e.symm.injective.ne hac, e.symm.injective.ne hbd, hab, hbc, hcd, hda⟩)

def c5_affineBip (q : ℕ) : SimpleGraph ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) where
  Adj u v :=
    match u, v with
    | Sum.inl (x, y), Sum.inr (m, b) => y = m * x + b
    | Sum.inr (m, b), Sum.inl (x, y) => y = m * x + b
    | _, _ => False
  symm := ⟨by
    intro u v h
    rcases u with ⟨x, y⟩ | ⟨m, b⟩ <;> rcases v with ⟨x', y'⟩ | ⟨m', b'⟩ <;> exact h⟩
  loopless := ⟨by
    intro u h
    rcases u with ⟨x, y⟩ | ⟨m, b⟩ <;> exact h⟩

def c5_pgVec {q : ℕ} (v : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) : ZMod q × ZMod q × ZMod q :=
  match v with
  | Sum.inl (x, y) => (x, y, 1)
  | Sum.inr (Sum.inl x) => (x, 1, 0)
  | Sum.inr (Sum.inr ()) => (1, 0, 0)

def c5_dot {q : ℕ} (u v : ZMod q × ZMod q × ZMod q) : ZMod q :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def c5_polarityGraph (q : ℕ) : SimpleGraph ((ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)) where
  Adj u v := u ≠ v ∧ c5_dot (c5_pgVec u) (c5_pgVec v) = 0
  symm := ⟨by
    intro u v ⟨hne, hdot⟩
    refine ⟨hne.symm, ?_⟩
    unfold c5_dot at hdot ⊢
    linear_combination hdot⟩
  loopless := ⟨by
    intro u ⟨hne, _⟩
    exact hne rfl⟩

lemma c5_pgVec_eq_of_smul {q : ℕ} [Fact q.Prime]
    {u v : (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)} {t : ZMod q}
    (ht : t ≠ 0)
    (h1 : (c5_pgVec u).1 = t * (c5_pgVec v).1)
    (h2 : (c5_pgVec u).2.1 = t * (c5_pgVec v).2.1)
    (h3 : (c5_pgVec u).2.2 = t * (c5_pgVec v).2.2) : u = v := by
  rcases u with ⟨x1, y1⟩ | (x1 | ⟨⟩) <;> rcases v with ⟨x2, y2⟩ | (x2 | ⟨⟩) <;>
    simp only [c5_pgVec] at h1 h2 h3
  · have ht1 : t = 1 := by linear_combination -h3
    subst ht1
    simp at h1 h2
    simp [h1, h2]
  · simp at h3
  · simp at h3
  · exfalso; exact ht (by linear_combination -h3)
  · have ht1 : t = 1 := by linear_combination -h2
    subst ht1
    simp at h1
    simp [h1]
  · simp at h2
  · exfalso; exact ht (by linear_combination -h3)
  · exfalso; exact ht (by linear_combination -h2)
  · rfl

lemma c6_coprime_two_sq_polarity (q : ℕ) : Nat.Coprime (2 * q ^ 2) (q ^ 2 + q + 1) := by
  have h2 : Nat.Coprime 2 (q ^ 2 + q + 1) := by
    rw [Nat.coprime_two_left]
    have hodd : Odd (q * (q + 1) + 1) := by
      rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    simpa [show q ^ 2 + q + 1 = q * (q + 1) + 1 by ring] using hodd
  have hq : Nat.Coprime q (q ^ 2 + q + 1) := by
    have : q ^ 2 + q + 1 = q * (q + 1) + 1 := by ring
    rw [this]
    simpa [Nat.coprime_add_mul_left_right] using (Nat.coprime_one_right q)
  exact h2.mul_left (hq.pow_left 2)

lemma c2_matching_partition {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hdeg : ∀ u ∈ S, ∀ x ∈ S, ∀ y ∈ S, G.Adj u x → G.Adj u y → x = y) :
    ∃ A B : Finset V,
      A ∪ B = S ∧ Disjoint A B ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      S.card ≤ 2 * A.card + 2 ∧ S.card ≤ 2 * B.card + 2 := by
  suffices ∀ m : ℕ, ∀ T : Finset V, T.card = m →
      (∀ u ∈ T, ∀ x ∈ T, ∀ y ∈ T, G.Adj u x → G.Adj u y → x = y) →
      ∃ A B : Finset V,
        A ∪ B = T ∧ Disjoint A B ∧
        (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
        T.card ≤ 2 * A.card + 2 ∧ T.card ≤ 2 * B.card + 2 by
    exact this S.card S rfl hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T hcard hT
    by_cases hne : T.Nonempty
    · obtain ⟨u, hu⟩ := hne
      by_cases hpair : ∃ w ∈ T, G.Adj u w
      · obtain ⟨w, hw, huw⟩ := hpair
        have hne_uw : u ≠ w := G.ne_of_adj huw
        let T' := (T.erase u).erase w
        have hw' : w ∈ T.erase u := Finset.mem_erase.mpr ⟨hne_uw.symm, hw⟩
        have hcard' : T'.card + 2 = T.card := by
          have h1 : T'.card + 1 = (T.erase u).card := Finset.card_erase_add_one hw'
          have h2 : (T.erase u).card + 1 = T.card := Finset.card_erase_add_one hu
          omega
        have hsub : T' ⊆ T := fun z hz =>
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        have hT' : ∀ a ∈ T', ∀ x ∈ T', ∀ y ∈ T', G.Adj a x → G.Adj a y → x = y :=
          fun a ha x hx y hy => hT a (hsub ha) x (hsub hx) y (hsub hy)
        obtain ⟨A', B', hAB, hdisj, hno, hA', hB'⟩ := ih T'.card (by omega) T' rfl hT'
        have hu_not : u ∉ T' := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
        have hw_not : w ∉ T' := fun h => (Finset.mem_erase.mp h).1 rfl
        have hu_no : ∀ z ∈ T', ¬ G.Adj u z := by
          intro z hz huz
          have hzw : z = w := hT u hu z (hsub hz) w hw huz huw
          exact hw_not (hzw ▸ hz)
        have hw_no : ∀ z ∈ T', ¬ G.Adj w z := by
          intro z hz hwz
          have hzu : z = u := hT w hw z (hsub hz) u hu hwz huw.symm
          exact hu_not (hzu ▸ hz)
        have hsum' : A'.card + B'.card = T'.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hAB]
        have huA' : u ∉ A' := fun h => hu_not (hAB ▸ Finset.mem_union_left B' h)
        have huB' : u ∉ B' := fun h => hu_not (hAB ▸ Finset.mem_union_right A' h)
        have hwA' : w ∉ A' := fun h => hw_not (hAB ▸ Finset.mem_union_left B' h)
        have hwB' : w ∉ B' := fun h => hw_not (hAB ▸ Finset.mem_union_right A' h)
        by_cases hle : A'.card ≤ B'.card
        · refine ⟨insert u (insert w A'), B', ?_, ?_, ?_, ?_, ?_⟩
          · ext z
            simp only [Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro ((rfl | rfl | hz) | hz)
              · exact hu
              · exact hw
              · exact hsub (hAB ▸ Finset.mem_union_left B' hz)
              · exact hsub (hAB ▸ Finset.mem_union_right A' hz)
            · intro hz
              by_cases hzu : z = u
              · exact Or.inl (Or.inl hzu)
              · by_cases hzw : z = w
                · exact Or.inl (Or.inr (Or.inl hzw))
                · have hz' : z ∈ T' := Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩
                  rcases Finset.mem_union.mp (hAB ▸ hz') with h | h
                  · exact Or.inl (Or.inr (Or.inr h))
                  · exact Or.inr h
          · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]
            exact ⟨huB', hwB', hdisj⟩
          · intro a ha b hb
            have hbT' : b ∈ T' := hAB ▸ Finset.mem_union_right A' hb
            simp only [Finset.mem_insert] at ha
            rcases ha with rfl | rfl | ha
            · exact hu_no b hbT'
            · exact hw_no b hbT'
            · exact hno a ha b hb
          · have hca : (insert u (insert w A')).card = A'.card + 2 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hwA']
              simp only [Finset.mem_insert, not_or]
              exact ⟨hne_uw, huA'⟩
            omega
          · omega
        · refine ⟨A', insert u (insert w B'), ?_, ?_, ?_, ?_, ?_⟩
          · ext z
            simp only [Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro (hz | (rfl | rfl | hz))
              · exact hsub (hAB ▸ Finset.mem_union_left B' hz)
              · exact hu
              · exact hw
              · exact hsub (hAB ▸ Finset.mem_union_right A' hz)
            · intro hz
              by_cases hzu : z = u
              · exact Or.inr (Or.inl hzu)
              · by_cases hzw : z = w
                · exact Or.inr (Or.inr (Or.inl hzw))
                · have hz' : z ∈ T' := Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩
                  rcases Finset.mem_union.mp (hAB ▸ hz') with h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inr (Or.inr h))
          · rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right]
            exact ⟨huA', hwA', hdisj⟩
          · intro a ha b hb
            have haT' : a ∈ T' := hAB ▸ Finset.mem_union_left B' ha
            simp only [Finset.mem_insert] at hb
            rcases hb with rfl | rfl | hb
            · exact fun h => hu_no a haT' h.symm
            · exact fun h => hw_no a haT' h.symm
            · exact hno a ha b hb
          · omega
          · have hcb : (insert u (insert w B')).card = B'.card + 2 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hwB']
              simp only [Finset.mem_insert, not_or]
              exact ⟨hne_uw, huB'⟩
            omega
      · push Not at hpair
        let T' := T.erase u
        have hcard' : T'.card + 1 = T.card := Finset.card_erase_add_one hu
        have hsub : T' ⊆ T := Finset.erase_subset u T
        have hT' : ∀ a ∈ T', ∀ x ∈ T', ∀ y ∈ T', G.Adj a x → G.Adj a y → x = y :=
          fun a ha x hx y hy => hT a (hsub ha) x (hsub hx) y (hsub hy)
        obtain ⟨A', B', hAB, hdisj, hno, hA', hB'⟩ := ih T'.card (by omega) T' rfl hT'
        have hu_not : u ∉ T' := Finset.notMem_erase u T
        have hsum' : A'.card + B'.card = T'.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hAB]
        have huA' : u ∉ A' := fun h => hu_not (hAB ▸ Finset.mem_union_left B' h)
        have huB' : u ∉ B' := fun h => hu_not (hAB ▸ Finset.mem_union_right A' h)
        by_cases hle : A'.card ≤ B'.card
        · refine ⟨insert u A', B', ?_, ?_, ?_, ?_, ?_⟩
          · ext z
            simp only [Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro ((rfl | hz) | hz)
              · exact hu
              · exact hsub (hAB ▸ Finset.mem_union_left B' hz)
              · exact hsub (hAB ▸ Finset.mem_union_right A' hz)
            · intro hz
              by_cases hzu : z = u
              · exact Or.inl (Or.inl hzu)
              · have hz' : z ∈ T' := Finset.mem_erase.mpr ⟨hzu, hz⟩
                rcases Finset.mem_union.mp (hAB ▸ hz') with h | h
                · exact Or.inl (Or.inr h)
                · exact Or.inr h
          · rw [Finset.disjoint_insert_left]
            exact ⟨huB', hdisj⟩
          · intro a ha b hb
            simp only [Finset.mem_insert] at ha
            rcases ha with rfl | ha
            · exact hpair b (hsub (hAB ▸ Finset.mem_union_right A' hb))
            · exact hno a ha b hb
          · have hca : (insert u A').card = A'.card + 1 := Finset.card_insert_of_notMem huA'
            omega
          · omega
        · refine ⟨A', insert u B', ?_, ?_, ?_, ?_, ?_⟩
          · ext z
            simp only [Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro (hz | (rfl | hz))
              · exact hsub (hAB ▸ Finset.mem_union_left B' hz)
              · exact hu
              · exact hsub (hAB ▸ Finset.mem_union_right A' hz)
            · intro hz
              by_cases hzu : z = u
              · exact Or.inr (Or.inl hzu)
              · have hz' : z ∈ T' := Finset.mem_erase.mpr ⟨hzu, hz⟩
                rcases Finset.mem_union.mp (hAB ▸ hz') with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
          · rw [Finset.disjoint_insert_right]
            exact ⟨huA', hdisj⟩
          · intro a ha b hb
            simp only [Finset.mem_insert] at hb
            rcases hb with rfl | hb
            · exact fun h => hpair a (hsub (hAB ▸ Finset.mem_union_left B' ha)) h.symm
            · exact hno a ha b hb
          · omega
          · have hcb : (insert u B').card = B'.card + 1 := Finset.card_insert_of_notMem huB'
            omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨∅, ∅, Finset.union_empty ∅, Finset.disjoint_empty_left ∅, ?_, ?_, ?_⟩
      · intro a ha; exact absurd ha (Finset.notMem_empty a)
      · simp only [Finset.card_empty]; omega
      · simp only [Finset.card_empty]; omega

lemma c2_minDeg_le_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    c1_minDeg G ≤ G.degree v := by
  unfold c1_minDeg
  convert SimpleGraph.minDegree_le_degree (G := G) v

lemma c2_even_of_matching_all {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (hdeg : ∀ u ∈ S, ∀ x ∈ S, ∀ y ∈ S, G.Adj u x → G.Adj u y → x = y)
    (hall : ∀ u ∈ S, ∃ w ∈ S, G.Adj u w) :
    Even S.card := by
  suffices ∀ m : ℕ, ∀ T : Finset V, T.card = m →
      (∀ u ∈ T, ∀ x ∈ T, ∀ y ∈ T, G.Adj u x → G.Adj u y → x = y) →
      (∀ u ∈ T, ∃ w ∈ T, G.Adj u w) → Even T.card by
    exact this S.card S rfl hdeg hall
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T hcard hT hTall
    by_cases hne : T.Nonempty
    · obtain ⟨u, hu⟩ := hne
      obtain ⟨w, hw, huw⟩ := hTall u hu
      have hne_uw : u ≠ w := G.ne_of_adj huw
      let T' := (T.erase u).erase w
      have hw' : w ∈ T.erase u := Finset.mem_erase.mpr ⟨hne_uw.symm, hw⟩
      have hcard' : T'.card + 2 = T.card := by
        have h1 : T'.card + 1 = (T.erase u).card := Finset.card_erase_add_one hw'
        have h2 : (T.erase u).card + 1 = T.card := Finset.card_erase_add_one hu
        omega
      have hsub : T' ⊆ T := fun z hz =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have hT' : ∀ a ∈ T', ∀ x ∈ T', ∀ y ∈ T', G.Adj a x → G.Adj a y → x = y :=
        fun a ha x hx y hy => hT a (hsub ha) x (hsub hx) y (hsub hy)
      have hTall' : ∀ a ∈ T', ∃ b ∈ T', G.Adj a b := by
        intro a ha
        obtain ⟨b, hb, hab⟩ := hTall a (hsub ha)
        have hbu : b ≠ u := by
          intro hbu_eq
          have hau : G.Adj u a := hbu_eq ▸ hab.symm
          have haw : a = w := hT u hu a (hsub ha) w hw hau huw
          exact (Finset.mem_erase.mp ha).1 haw
        have hbw : b ≠ w := by
          intro hbw_eq
          have haw : G.Adj w a := hbw_eq ▸ hab.symm
          have hau : a = u := hT w hw a (hsub ha) u hu haw huw.symm
          exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1 hau
        exact ⟨b, Finset.mem_erase.mpr ⟨hbw, Finset.mem_erase.mpr ⟨hbu, hb⟩⟩, hab⟩
      obtain ⟨k, hk⟩ := ih T'.card (by omega) T' rfl hT' hTall'
      exact ⟨k + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨0, rfl⟩

def c2_splitGraph {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (A B : Finset (Fin n))
    (hA : ∀ a ∈ A, G.Adj v a) : SimpleGraph (Option (Fin n)) where
  Adj p q := match p, q with
    | some x, some y =>
        (x ≠ v ∧ y ≠ v ∧ G.Adj x y) ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A)
    | some x, none => x = v ∨ x ∈ B
    | none, some y => y = v ∨ y ∈ B
    | none, none => False
  symm := ⟨fun p q h => by
    cases p <;> cases q
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨hx, hy, hxy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩
      · exact Or.inl ⟨hy, hx, hxy.symm⟩
      · exact Or.inr (Or.inr ⟨rfl, hy⟩)
      · exact Or.inr (Or.inl ⟨rfl, hx⟩)⟩
  loopless := ⟨fun p h => by
    cases p with
    | none => exact h
    | some x =>
      rcases h with ⟨_, _, hxx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · exact G.loopless.irrefl _ hxx
      · exact G.loopless.irrefl _ (hA _ hx)
      · exact G.loopless.irrefl _ (hA _ hx)⟩

lemma c2_toy_even_sq_regular_and_triangle_aux {q : ℕ} (hq : 2 ≤ q) (heven : Even q)
    (G : SimpleGraph (Fin (q ^ 2))) [DecidableRel G.Adj]
    (hno : ¬ (SimpleGraph.cycleGraph 4).IsContained G)
    (hdeg : ∀ v : Fin (q ^ 2), q ≤ G.degree v) :
    (∀ v, G.degree v = q) ∧ (∀ v, ∃ u w, G.Adj v u ∧ G.Adj v w ∧ G.Adj u w) := by
  have hsubG := (c1_not_c4_iff_common_subsingleton G).mp hno
  have hcount : ∀ v : Fin (q ^ 2),
      G.degree v + 1 + ∑ u ∈ G.neighborFinset v, (G.neighborFinset u \ insert v (G.neighborFinset v)).card ≤ q ^ 2 ∧
      (∀ u ∈ G.neighborFinset v, q ≤ (G.neighborFinset u \ insert v (G.neighborFinset v)).card + 2) ∧
      (∀ u ∈ G.neighborFinset v, (∀ w ∈ G.neighborFinset v, ¬ G.Adj u w) →
        q ≤ (G.neighborFinset u \ insert v (G.neighborFinset v)).card + 1) := by
    intro v
    set N := G.neighborFinset v
    let M : Fin (q ^ 2) → Finset (Fin (q ^ 2)) := fun u => G.neighborFinset u \ insert v N
    have hpair_disj : Set.PairwiseDisjoint (↑N : Set (Fin (q ^ 2))) M := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint (M u₁) (M u₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := Finset.mem_sdiff.mp hx₁
      have h2 := Finset.mem_sdiff.mp hx₂
      have hxv : x ≠ v := fun h => h1.2 (h ▸ Finset.mem_insert_self v N)
      have hu₁v : G.Adj u₁ v := ((G.mem_neighborFinset v u₁).mp hu₁).symm
      have hu₂v : G.Adj u₂ v := ((G.mem_neighborFinset v u₂).mp hu₂).symm
      have hu₁x : G.Adj u₁ x := (G.mem_neighborFinset u₁ x).mp h1.1
      have hu₂x : G.Adj u₂ x := (G.mem_neighborFinset u₂ x).mp h2.1
      exact hxv (hsubG u₁ u₂ hne v x hu₁v hu₂v hu₁x hu₂x).symm
    have hdisj_top : Disjoint (insert v N) (N.biUnion M) := by
      rw [Finset.disjoint_left]
      intro x hx hxM
      obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hxM
      exact (Finset.mem_sdiff.mp hxu).2 hx
    have hcard_union : (insert v N ∪ N.biUnion M).card ≤ q ^ 2 := by
      calc (insert v N ∪ N.biUnion M).card
          ≤ (Finset.univ : Finset (Fin (q ^ 2))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = q ^ 2 := by rw [Finset.card_univ, Fintype.card_fin]
    have hmain : G.degree v + 1 + ∑ u ∈ N, (M u).card ≤ q ^ 2 := by
      rw [Finset.card_union_of_disjoint hdisj_top,
          Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
          G.card_neighborFinset_eq_degree,
          Finset.card_biUnion hpair_disj] at hcard_union
      exact hcard_union
    refine ⟨hmain, ?_, ?_⟩
    · intro u hu
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
      have hsub_inter : G.neighborFinset u ∩ insert v N ⊆ insert v (G.neighborFinset u ∩ N) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxu, hxi⟩
        rcases Finset.mem_insert.mp hxi with rfl | hxN
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxu, hxN⟩)
      have hle1 : (G.neighborFinset u ∩ N).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        have hau : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
        have hav : G.Adj v a := (G.mem_neighborFinset v a).mp (Finset.mem_inter.mp ha).2
        have hbu : G.Adj u b := (G.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb).1
        have hbv : G.Adj v b := (G.mem_neighborFinset v b).mp (Finset.mem_inter.mp hb).2
        exact hsubG v u (G.ne_of_adj hvu) a b hav hau hbv hbu
      have hle2 : (G.neighborFinset u ∩ insert v N).card ≤ 2 := by
        have h1 := Finset.card_le_card hsub_inter
        have h2 := Finset.card_insert_le v (G.neighborFinset u ∩ N)
        omega
      have hsplit : (G.neighborFinset u \ insert v N).card + (G.neighborFinset u ∩ insert v N).card = G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_sdiff_add_card_inter (G.neighborFinset u) (insert v N)
      have hdu := hdeg u
      omega
    · intro u _ hno_adj
      have hsub_inter : G.neighborFinset u ∩ insert v N ⊆ {v} := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxu, hxi⟩
        rcases Finset.mem_insert.mp hxi with rfl | hxN
        · exact Finset.mem_singleton_self _
        · exact absurd ((G.mem_neighborFinset u x).mp hxu) (hno_adj x hxN)
      have hle1 : (G.neighborFinset u ∩ insert v N).card ≤ 1 := by
        have h1 := Finset.card_le_card hsub_inter
        rw [Finset.card_singleton] at h1
        exact h1
      have hsplit : (G.neighborFinset u \ insert v N).card + (G.neighborFinset u ∩ insert v N).card = G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_sdiff_add_card_inter (G.neighborFinset u) (insert v N)
      have hdu := hdeg u
      omega
  have hreg : ∀ v : Fin (q ^ 2), G.degree v = q := by
    intro v
    obtain ⟨hmain, hge2, hge1⟩ := hcount v
    set N := G.neighborFinset v
    have hdv_ge : q ≤ G.degree v := hdeg v
    have hdv_le : G.degree v ≤ q := by
      by_contra hgt
      push Not at hgt
      by_cases hge_two : q + 2 ≤ G.degree v
      · have hsum_lb : G.degree v * (q - 2) ≤ ∑ u ∈ N, (G.neighborFinset u \ insert v N).card := by
          calc G.degree v * (q - 2)
              = ∑ _u ∈ N, (q - 2) := by
                  rw [Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
            _ ≤ ∑ u ∈ N, (G.neighborFinset u \ insert v N).card :=
                Finset.sum_le_sum (fun u hu => by have := hge2 u hu; omega)
        set k := q - 2
        have hq_eq : q = k + 2 := by omega
        nlinarith
      · have hdv_eq : G.degree v = q + 1 := by omega
        have hNcard : N.card = q + 1 := by rw [G.card_neighborFinset_eq_degree, hdv_eq]
        have hNdeg : ∀ u ∈ N, ∀ x ∈ N, ∀ y ∈ N, G.Adj u x → G.Adj u y → x = y := by
          intro u hu x hx y hy hux huy
          have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
          have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
          have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
          exact hsubG v u (G.ne_of_adj hvu) x y hvx hux hvy huy
        have hiso : ∃ u₀ ∈ N, ∀ w ∈ N, ¬ G.Adj u₀ w := by
          by_contra hall
          push Not at hall
          have hevN : Even N.card := c2_even_of_matching_all G N hNdeg hall
          rw [hNcard] at hevN
          obtain ⟨r, hr⟩ := heven
          obtain ⟨s, hs⟩ := hevN
          omega
        obtain ⟨u₀, hu₀, hno_u₀⟩ := hiso
        have hsum_split : (G.neighborFinset u₀ \ insert v N).card +
            ∑ u ∈ N.erase u₀, (G.neighborFinset u \ insert v N).card =
            ∑ u ∈ N, (G.neighborFinset u \ insert v N).card :=
          Finset.add_sum_erase N (fun u => (G.neighborFinset u \ insert v N).card) hu₀
        have herase_card : (N.erase u₀).card = q := by
          have := Finset.card_erase_add_one hu₀
          omega
        have hrest_lb : q * (q - 2) ≤ ∑ u ∈ N.erase u₀, (G.neighborFinset u \ insert v N).card := by
          calc q * (q - 2)
              = ∑ _u ∈ N.erase u₀, (q - 2) := by rw [Finset.sum_const, smul_eq_mul, herase_card]
            _ ≤ ∑ u ∈ N.erase u₀, (G.neighborFinset u \ insert v N).card :=
                Finset.sum_le_sum (fun u hu => by
                  have := hge2 u (Finset.mem_of_mem_erase hu)
                  omega)
        have hu₀_lb : q - 1 ≤ (G.neighborFinset u₀ \ insert v N).card := by
          have := hge1 u₀ hu₀ hno_u₀; omega
        set k := q - 2
        have hq_eq : q = k + 2 := by omega
        have hq1_eq : q - 1 = k + 1 := by omega
        nlinarith
    omega
  refine ⟨hreg, ?_⟩
  intro v
  by_contra hnotri
  push Not at hnotri
  obtain ⟨hmain, _, hge1⟩ := hcount v
  set N := G.neighborFinset v
  have hdv : G.degree v = q := hreg v
  have hsum_lb : q * (q - 1) ≤ ∑ u ∈ N, (G.neighborFinset u \ insert v N).card := by
    calc q * (q - 1)
        = ∑ _u ∈ N, (q - 1) := by rw [Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, hdv]
      _ ≤ ∑ u ∈ N, (G.neighborFinset u \ insert v N).card := Finset.sum_le_sum (fun u hu => by
          have hno_u : ∀ w ∈ N, ¬ G.Adj u w := fun w hw =>
            hnotri u w ((G.mem_neighborFinset v u).mp hu) ((G.mem_neighborFinset v w).mp hw)
          have := hge1 u hu hno_u
          omega)
  set k := q - 2
  have hq_eq : q = k + 2 := by omega
  have hq1_eq : q - 1 = k + 1 := by omega
  nlinarith

def c2_DenseBoundedExtend : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let d := Erdos85.f n - 1
    ¬ (SimpleGraph.cycleGraph 4).IsContained G → d ≤ c1_minDeg G →
    (∀ v, G.degree v ≤ 2 * d - 2) →
    n ≤ (d - 1) * ((2 * d - 2) * (2 * d - 3) + 1) →
    d < Erdos85.f (n + 1)

lemma c2_toy_even_sq_regular_and_triangle {q : ℕ} (hq : 2 ≤ q) (heven : Even q)
    (G : SimpleGraph (Fin (q ^ 2))) [DecidableRel G.Adj]
    (hno : ¬ (SimpleGraph.cycleGraph 4).IsContained G) (hmin : q ≤ c1_minDeg G) :
    (∀ v, G.degree v = q) ∧ (∀ v, ∃ u w, G.Adj v u ∧ G.Adj v w ∧ G.Adj u w) :=
  c2_toy_even_sq_regular_and_triangle_aux hq heven G hno
    (fun v => le_trans hmin (c2_minDeg_le_degree G v))

def c3_sympChar2Graph (F : Type*) [Field F] (h2 : (2 : F) = 0) :
    SimpleGraph { p : F × F // p ≠ (0, 0) } where
  Adj u v := u.1.1 * v.1.2 + u.1.2 * v.1.1 = 1
  symm := ⟨fun u v huv => by linear_combination huv⟩
  loopless := ⟨fun u hu => by
    have h0 : (0 : F) = 1 := by
      linear_combination hu - (u.1.1 * u.1.2) * h2
    exact zero_ne_one h0⟩

lemma c3_sympChar2Graph_not_c4 (F : Type*) [Field F] (h2 : (2 : F) = 0) :
    ¬ (SimpleGraph.cycleGraph 4).IsContained (c3_sympChar2Graph F h2) := by
  rw [c1_not_c4_iff_common_subsingleton]
  intro u v huv w₁ w₂ hu₁ hv₁ hu₂ hv₂
  change u.1.1 * w₁.1.2 + u.1.2 * w₁.1.1 = 1 at hu₁
  change v.1.1 * w₁.1.2 + v.1.2 * w₁.1.1 = 1 at hv₁
  change u.1.1 * w₂.1.2 + u.1.2 * w₂.1.1 = 1 at hu₂
  change v.1.1 * w₂.1.2 + v.1.2 * w₂.1.1 = 1 at hv₂
  set D : F := u.1.1 * v.1.2 - u.1.2 * v.1.1
  have hD : D ≠ 0 := by
    intro hD0
    have ha : v.1.1 - u.1.1 = 0 := by
      linear_combination -w₁.1.1 * hD0 - v.1.1 * hu₁ + u.1.1 * hv₁
    have hb : v.1.2 - u.1.2 = 0 := by
      linear_combination w₁.1.2 * hD0 - v.1.2 * hu₁ + u.1.2 * hv₁
    exact huv (Subtype.ext (Prod.ext (sub_eq_zero.mp ha).symm (sub_eq_zero.mp hb).symm))
  have hc : D * (w₁.1.1 - w₂.1.1) = 0 := by
    linear_combination -v.1.1 * hu₁ + u.1.1 * hv₁ + v.1.1 * hu₂ - u.1.1 * hv₂
  have hd : D * (w₁.1.2 - w₂.1.2) = 0 := by
    linear_combination v.1.2 * hu₁ - u.1.2 * hv₁ - v.1.2 * hu₂ + u.1.2 * hv₂
  exact Subtype.ext (Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hD))
    (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hD)))

lemma c3_sympChar2Graph_degree (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) = 0) [DecidableRel (c3_sympChar2Graph F h2).Adj]
    (u : { p : F × F // p ≠ (0, 0) }) :
    (c3_sympChar2Graph F h2).degree u = Fintype.card F := by
  rw [SimpleGraph.degree]
  symm
  rw [← Finset.card_univ (α := F)]
  have hne : u.1.1 ≠ 0 ∨ u.1.2 ≠ 0 := by
    by_cases ha : u.1.1 = 0
    · right
      intro hb
      exact u.2 (Prod.ext ha hb)
    · exact Or.inl ha
  rcases hne with ha | hb
  · refine Finset.card_bij
      (fun c _ => ⟨(c, u.1.1⁻¹ * (1 - u.1.2 * c)), fun hp => by
        have h1 : u.1.1 * (u.1.1⁻¹ * (1 - u.1.2 * c)) + u.1.2 * c = 1 := by
          rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; ring
        have hc0 : c = 0 := congrArg Prod.fst hp
        have hd0 : u.1.1⁻¹ * (1 - u.1.2 * c) = 0 := congrArg Prod.snd hp
        rw [hd0, hc0, mul_zero, mul_zero, add_zero] at h1
        exact zero_ne_one h1⟩) ?_ ?_ ?_
    · intro c _
      rw [SimpleGraph.mem_neighborFinset]
      change u.1.1 * (u.1.1⁻¹ * (1 - u.1.2 * c)) + u.1.2 * c = 1
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; ring
    · intro c₁ _ c₂ _ h
      exact congrArg (fun x => x.1.1) h
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      change u.1.1 * v.1.2 + u.1.2 * v.1.1 = 1 at hv
      refine ⟨v.1.1, Finset.mem_univ _, Subtype.ext (Prod.ext rfl ?_)⟩
      apply mul_left_cancel₀ ha
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      linear_combination -hv
  · refine Finset.card_bij
      (fun d _ => ⟨(u.1.2⁻¹ * (1 - u.1.1 * d), d), fun hp => by
        have h1 : u.1.1 * d + u.1.2 * (u.1.2⁻¹ * (1 - u.1.1 * d)) = 1 := by
          rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]; ring
        have hc0 : u.1.2⁻¹ * (1 - u.1.1 * d) = 0 := congrArg Prod.fst hp
        have hd0 : d = 0 := congrArg Prod.snd hp
        rw [hc0, hd0, mul_zero, mul_zero, add_zero] at h1
        exact zero_ne_one h1⟩) ?_ ?_ ?_
    · intro d _
      rw [SimpleGraph.mem_neighborFinset]
      change u.1.1 * d + u.1.2 * (u.1.2⁻¹ * (1 - u.1.1 * d)) = 1
      rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]; ring
    · intro d₁ _ d₂ _ h
      exact congrArg (fun x => x.1.2) h
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      change u.1.1 * v.1.2 + u.1.2 * v.1.1 = 1 at hv
      refine ⟨v.1.2, Finset.mem_univ _, Subtype.ext (Prod.ext ?_ rfl)⟩
      apply mul_left_cancel₀ hb
      rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
      linear_combination -hv

lemma c3_sympChar2Graph_c4_free_and_regular (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) = 0) [DecidableRel (c3_sympChar2Graph F h2).Adj] :
    (¬ (SimpleGraph.cycleGraph 4).IsContained (c3_sympChar2Graph F h2)) ∧
    (∀ u, (c3_sympChar2Graph F h2).degree u = Fintype.card F) :=
  ⟨c3_sympChar2Graph_not_c4 F h2, c3_sympChar2Graph_degree F h2⟩

lemma c4_zmod_natCast_ne_zero {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) : (k : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ k := (ZMod.natCast_eq_zero_iff k m).mp h
  have hle : m ≤ k := Nat.le_of_dvd hk0 hdvd
  omega

def c4_ringAdj (m : ℕ) : (ZMod m ⊕ ZMod m) → (ZMod m ⊕ ZMod m) → Prop
  | Sum.inl i, Sum.inl j => j = i + 1 ∨ j = i - 1
  | Sum.inr i, Sum.inr j => j = i + 3 ∨ j = i - 3
  | Sum.inl i, Sum.inr j => j = i ∨ j = i - 1
  | Sum.inr i, Sum.inl j => j = i ∨ j = i + 1

lemma c4_zmod_twelve_ne_zero {m : ℕ} (hm : 8 ≤ m) (hm12 : m ≠ 12) : (12 : ZMod m) ≠ 0 := by
  intro h
  have hdvd : m ∣ 12 := (ZMod.natCast_eq_zero_iff 12 m).mp h
  rcases hdvd with ⟨q, hq⟩
  rcases q with _ | q
  · simp at hq
  · rcases q with _ | q
    · simp at hq; omega
    · nlinarith

def c4_ringGraph (m : ℕ) (hm : 8 ≤ m) : SimpleGraph (ZMod m ⊕ ZMod m) where
  Adj := c4_ringAdj m
  symm := ⟨by
    intro u v h
    rcases u with i | i <;> rcases v with j | j <;> simp only [c4_ringAdj] at h ⊢
    · rcases h with rfl | rfl
      · right; ring
      · left; ring
    · rcases h with rfl | rfl
      · left; rfl
      · right; ring
    · rcases h with rfl | rfl
      · left; rfl
      · right; ring
    · rcases h with rfl | rfl
      · right; ring
      · left; ring⟩
  loopless := ⟨by
    intro u h
    rcases u with i | i <;> simp only [c4_ringAdj] at h
    · have h1 : (1 : ZMod m) ≠ 0 := by
        simpa using c4_zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
      rcases h with h | h
      · apply h1; linear_combination -h
      · apply h1; linear_combination h
    · have h3 : (3 : ZMod m) ≠ 0 := by
        simpa using c4_zmod_natCast_ne_zero (m := m) (k := 3) (by omega) (by omega)
      rcases h with h | h
      · apply h3; linear_combination -h
      · apply h3; linear_combination h⟩

lemma c4_ringGraph_degree (m : ℕ) (hm : 8 ≤ m) [NeZero m]
    [DecidableRel (c4_ringGraph m hm).Adj] (u : ZMod m ⊕ ZMod m) :
    (c4_ringGraph m hm).degree u = 4 := by
  have h1 : (1 : ZMod m) ≠ 0 := by
    simpa using c4_zmod_natCast_ne_zero (m := m) (k := 1) (by omega) (by omega)
  have h2 : (2 : ZMod m) ≠ 0 := by
    simpa using c4_zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
  have h6 : (6 : ZMod m) ≠ 0 := by
    simpa using c4_zmod_natCast_ne_zero (m := m) (k := 6) (by omega) (by omega)
  rw [SimpleGraph.degree]
  rcases u with i | i
  · have hset : (c4_ringGraph m hm).neighborFinset (Sum.inl i) =
        {Sum.inl (i + 1), Sum.inl (i - 1), Sum.inr i, Sum.inr (i - 1)} := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases v with j | j <;> simp [c4_ringGraph, c4_ringAdj]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Sum.inr.injEq]
      intro h; apply h1; linear_combination h
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
      intro h; apply h2; linear_combination h
  · have hset : (c4_ringGraph m hm).neighborFinset (Sum.inr i) =
        {Sum.inr (i + 3), Sum.inr (i - 3), Sum.inl i, Sum.inl (i + 1)} := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases v with j | j <;> simp [c4_ringGraph, c4_ringAdj]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Sum.inl.injEq]
      intro h; apply h1; linear_combination -h
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false]
      intro h; apply h6; linear_combination h

lemma c4_zmod_cast_inj {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : ((b - a : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_sub (le_of_lt hlt), h, sub_self]
    exact c4_zmod_natCast_ne_zero (m := m) (k := b - a) (by omega) (by omega) hsub
  · have hsub : ((a - b : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_sub (le_of_lt hgt), h, sub_self]
    exact c4_zmod_natCast_ne_zero (m := m) (k := a - b) (by omega) (by omega) hsub

lemma c4_ring_common_inl_inl {m : ℕ} {i j : ZMod m} (hij : i ≠ j)
    {b : ZMod m ⊕ ZMod m} (hb1 : c4_ringAdj m (Sum.inl i) b) (hb2 : c4_ringAdj m (Sum.inl j) b) :
    ∃ k : Fin 5, j - i = (k.val : ZMod m) - 2 ∧
      b = match k.val with
          | 0 => Sum.inl (i - 1)
          | 1 => Sum.inr (i - 1)
          | 3 => Sum.inr i
          | _ => Sum.inl (i + 1) := by
  rcases b with x | x <;> simp only [c4_ringAdj] at hb1 hb2
  · rcases hb1 with rfl | rfl <;> rcases hb2 with h | h
    · exfalso; apply hij; linear_combination h
    · exact ⟨⟨4, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exact ⟨⟨0, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exfalso; apply hij; linear_combination h
  · rcases hb1 with rfl | rfl <;> rcases hb2 with h | h
    · exfalso; apply hij; linear_combination h
    · exact ⟨⟨3, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exact ⟨⟨1, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exfalso; apply hij; linear_combination h

lemma c4_ring_common_inl_inr {m : ℕ} {i j : ZMod m}
    {b : ZMod m ⊕ ZMod m} (hb1 : c4_ringAdj m (Sum.inl i) b) (hb2 : c4_ringAdj m (Sum.inr j) b) :
    ∃ k : Fin 8, j - i = (k.val : ZMod m) - 4 ∧
      b = match k.val with
          | 0 => Sum.inr (i - 1)
          | 1 => Sum.inr i
          | 2 => Sum.inl (i - 1)
          | 3 => Sum.inl (i - 1)
          | 4 => Sum.inl (i + 1)
          | 5 => Sum.inl (i + 1)
          | 6 => Sum.inr (i - 1)
          | _ => Sum.inr i := by
  rcases b with x | x <;> simp only [c4_ringAdj] at hb1 hb2
  · rcases hb1 with rfl | rfl <;> rcases hb2 with h | h
    · exact ⟨⟨5, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exact ⟨⟨4, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exact ⟨⟨3, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exact ⟨⟨2, by omega⟩, by norm_num; linear_combination -h, rfl⟩
  · rcases hb1 with rfl | rfl <;> rcases hb2 with h | h
    · exact ⟨⟨1, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exact ⟨⟨7, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exact ⟨⟨0, by omega⟩, by norm_num; linear_combination -h, rfl⟩
    · exact ⟨⟨6, by omega⟩, by norm_num; linear_combination -h, rfl⟩

lemma c4_ring_common_inr_inr {m : ℕ} (hm : 8 ≤ m) (hm12 : m ≠ 12) {i j : ZMod m} (hij : i ≠ j)
    {b d : ZMod m ⊕ ZMod m}
    (hb1 : c4_ringAdj m (Sum.inr i) b) (hb2 : c4_ringAdj m (Sum.inr j) b)
    (hd1 : c4_ringAdj m (Sum.inr i) d) (hd2 : c4_ringAdj m (Sum.inr j) d) :
    b = d := by
  have h2 : (2 : ZMod m) ≠ 0 := by simpa using c4_zmod_natCast_ne_zero (m := m) (k := 2) (by omega) (by omega)
  have h5 : (5 : ZMod m) ≠ 0 := by simpa using c4_zmod_natCast_ne_zero (m := m) (k := 5) (by omega) (by omega)
  have h7 : (7 : ZMod m) ≠ 0 := by simpa using c4_zmod_natCast_ne_zero (m := m) (k := 7) (by omega) (by omega)
  have h12 : (12 : ZMod m) ≠ 0 := c4_zmod_twelve_ne_zero hm hm12
  have hchar : ∀ {x : ZMod m ⊕ ZMod m}, c4_ringAdj m (Sum.inr i) x → c4_ringAdj m (Sum.inr j) x →
      (j - i = 6 ∧ x = Sum.inr (i + 3)) ∨ (j - i = -6 ∧ x = Sum.inr (i - 3)) ∨
      (j - i = 1 ∧ x = Sum.inl (i + 1)) ∨ (j - i = -1 ∧ x = Sum.inl i) := by
    intro x hx1 hx2
    rcases x with y | y <;> simp only [c4_ringAdj] at hx1 hx2
    · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exfalso; apply hij; linear_combination h
      · right; right; right; exact ⟨by linear_combination -h, rfl⟩
      · right; right; left; exact ⟨by linear_combination -h, rfl⟩
      · exfalso; apply hij; linear_combination h
    · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exfalso; apply hij; linear_combination h
      · left; exact ⟨by linear_combination -h, rfl⟩
      · right; left; exact ⟨by linear_combination -h, rfl⟩
      · exfalso; apply hij; linear_combination h
  rcases hchar hb1 hb2 with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
    rcases hchar hd1 hd2 with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩
  all_goals first
    | rfl
    | (exfalso; apply h12; linear_combination hb - hd)
    | (exfalso; apply h12; linear_combination hd - hb)
    | (exfalso; apply h5; linear_combination hb - hd)
    | (exfalso; apply h5; linear_combination hd - hb)
    | (exfalso; apply h7; linear_combination hb - hd)
    | (exfalso; apply h7; linear_combination hd - hb)
    | (exfalso; apply h2; linear_combination hb - hd)
    | (exfalso; apply h2; linear_combination hd - hb)

lemma c4_ringGraph_not_c4 (m : ℕ) (hm : 8 ≤ m) (hm12 : m ≠ 12) :
    ¬ (SimpleGraph.cycleGraph 4).IsContained (c4_ringGraph m hm) := by
  rw [c1_not_c4_iff_common_subsingleton]
  intro a c hac b d hab hcb had hcd
  rcases a with i | i <;> rcases c with j | j
  · have hij : i ≠ j := fun h => hac (by rw [h])
    obtain ⟨k1, hk1, rfl⟩ := c4_ring_common_inl_inl hij hab hcb
    obtain ⟨k2, hk2, rfl⟩ := c4_ring_common_inl_inl hij had hcd
    have hkeq : (k1.val : ZMod m) = (k2.val : ZMod m) := by linear_combination -hk1 + hk2
    have hval : k1.val = k2.val := c4_zmod_cast_inj (by omega) (by omega) hkeq
    rw [hval]
  · obtain ⟨k1, hk1, rfl⟩ := c4_ring_common_inl_inr hab hcb
    obtain ⟨k2, hk2, rfl⟩ := c4_ring_common_inl_inr had hcd
    have hkeq : (k1.val : ZMod m) = (k2.val : ZMod m) := by linear_combination -hk1 + hk2
    have hval : k1.val = k2.val := c4_zmod_cast_inj (by omega) (by omega) hkeq
    rw [hval]
  · obtain ⟨k1, hk1, rfl⟩ := c4_ring_common_inl_inr hcb hab
    obtain ⟨k2, hk2, rfl⟩ := c4_ring_common_inl_inr hcd had
    have hkeq : (k1.val : ZMod m) = (k2.val : ZMod m) := by linear_combination -hk1 + hk2
    have hval : k1.val = k2.val := c4_zmod_cast_inj (by omega) (by omega) hkeq
    rw [hval]
  · have hij : i ≠ j := fun h => hac (by rw [h])
    exact c4_ring_common_inr_inr hm hm12 hij hab hcb had hcd

lemma c4_toy_even_d4_ring (m : ℕ) (hm : 8 ≤ m) (hm12 : m ≠ 12) :
    5 ≤ Erdos85.f (2 * m) := by
  have : NeZero m := ⟨by omega⟩
  have hcard : Fintype.card (ZMod m ⊕ ZMod m) = 2 * m := by
    rw [Fintype.card_sum, ZMod.card, two_mul]
  have : Nonempty (ZMod m ⊕ ZMod m) := ⟨Sum.inl 0⟩
  have hlt : 4 < Erdos85.f (2 * m) := by
    apply c4_lt_f_of_fintype_graph hcard (c4_ringGraph m hm) (c4_ringGraph_not_c4 m hm hm12)
    intro _ u
    rw [c4_ringGraph_degree m hm u]
  omega

def c4_splitNoEdgeAdj {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (A : Finset (Fin n)) :
    Option (Fin n) → Option (Fin n) → Prop
  | none, none => False
  | none, some u => u ∈ A
  | some u, none => u ∈ A
  | some u, some w => G.Adj u w ∧ ¬ (u = v ∧ w ∈ A) ∧ ¬ (w = v ∧ u ∈ A)

def c4_ring12Adj : (ZMod 12 ⊕ ZMod 12) → (ZMod 12 ⊕ ZMod 12) → Prop
  | Sum.inl i, Sum.inl j => j = i + 1 ∨ j = i - 1
  | Sum.inr i, Sum.inr j => j = i + 5 ∨ j = i - 5
  | Sum.inl i, Sum.inr j => j = i ∨ j = i - 1
  | Sum.inr i, Sum.inl j => j = i ∨ j = i + 1

def c4_ring12Graph : SimpleGraph (ZMod 12 ⊕ ZMod 12) where
  Adj := c4_ring12Adj
  symm := ⟨by
    intro u v h
    rcases u with i | i <;> rcases v with j | j <;> simp only [c4_ring12Adj] at h ⊢
    · rcases h with rfl | rfl
      · right; ring
      · left; ring
    · rcases h with rfl | rfl
      · left; rfl
      · right; ring
    · rcases h with rfl | rfl
      · left; rfl
      · right; ring
    · rcases h with rfl | rfl
      · right; ring
      · left; ring⟩
  loopless := ⟨by
    intro u h
    rcases u with i | i <;> simp only [c4_ring12Adj] at h
    · have h1 : (1 : ZMod 12) ≠ 0 := by decide
      rcases h with h | h
      · apply h1; linear_combination -h
      · apply h1; linear_combination h
    · have h5 : (5 : ZMod 12) ≠ 0 := by decide
      rcases h with h | h
      · apply h5; linear_combination -h
      · apply h5; linear_combination h⟩

lemma c4_ring12Graph_degree [DecidableRel c4_ring12Graph.Adj] (u : ZMod 12 ⊕ ZMod 12) :
    c4_ring12Graph.degree u = 4 := by
  have h1 : (1 : ZMod 12) ≠ 0 := by decide
  have h2 : (2 : ZMod 12) ≠ 0 := by decide
  have h10 : (10 : ZMod 12) ≠ 0 := by decide
  rw [SimpleGraph.degree]
  rcases u with i | i
  · have hset : c4_ring12Graph.neighborFinset (Sum.inl i) =
        {Sum.inl (i + 1), Sum.inl (i - 1), Sum.inr i, Sum.inr (i - 1)} := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases v with j | j <;> simp [c4_ring12Graph, c4_ring12Adj]
    rw [hset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Sum.inr.injEq]
      intro h; apply h1; linear_combination h
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
      intro h; apply h2; linear_combination h
  · have hset : c4_ring12Graph.neighborFinset (Sum.inr i) =
        {Sum.inr (i + 5), Sum.inr (i - 5), Sum.inl i, Sum.inl (i + 1)} := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases v with j | j <;> simp [c4_ring12Graph, c4_ring12Adj]
    rw [hset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Sum.inl.injEq]
      intro h; apply h1; linear_combination -h
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false]
      intro h; apply h10; linear_combination h

lemma c4_ring12Graph_not_c4 : ¬ (SimpleGraph.cycleGraph 4).IsContained c4_ring12Graph := by
  rw [c1_not_c4_iff_common_subsingleton]
  have hdec : ∀ a c b d : ZMod 12 ⊕ ZMod 12,
      a ≠ c → c4_ring12Adj a b → c4_ring12Adj c b → c4_ring12Adj a d → c4_ring12Adj c d →
      b = d := by
    intro a c b d hac hab hcb had hcd
    rcases a with i | i <;> rcases c with j | j
    · have hij : i ≠ j := fun h => hac (by rw [h])
      have hchar : ∀ {x : ZMod 12 ⊕ ZMod 12}, c4_ring12Adj (Sum.inl i) x →
          c4_ring12Adj (Sum.inl j) x →
          (j - i = 2 ∧ x = Sum.inl (i + 1)) ∨ (j - i = -2 ∧ x = Sum.inl (i - 1)) ∨
          (j - i = 1 ∧ x = Sum.inr i) ∨ (j - i = -1 ∧ x = Sum.inr (i - 1)) := by
        intro x hx1 hx2
        rcases x with y | y <;> simp only [c4_ring12Adj] at hx1 hx2
        · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exfalso; apply hij; linear_combination h
          · left; exact ⟨by linear_combination -h, rfl⟩
          · right; left; exact ⟨by linear_combination -h, rfl⟩
          · exfalso; apply hij; linear_combination h
        · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exfalso; apply hij; linear_combination h
          · right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; right; exact ⟨by linear_combination -h, rfl⟩
          · exfalso; apply hij; linear_combination h
      rcases hchar hab hcb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
        rcases hchar had hcd with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩
      all_goals first
        | rfl
        | (exfalso; have : j - i = j - i := rfl; rw [hb] at hd; revert hd; decide)
    · have hchar : ∀ {x : ZMod 12 ⊕ ZMod 12}, c4_ring12Adj (Sum.inl i) x →
          c4_ring12Adj (Sum.inr j) x →
          (j - i = 1 ∧ x = Sum.inl (i + 1)) ∨ (j - i = 0 ∧ x = Sum.inl (i + 1)) ∨
          (j - i = -1 ∧ x = Sum.inl (i - 1)) ∨ (j - i = -2 ∧ x = Sum.inl (i - 1)) ∨
          (j - i = -5 ∧ x = Sum.inr i) ∨ (j - i = 5 ∧ x = Sum.inr i) ∨
          (j - i = -6 ∧ x = Sum.inr (i - 1)) ∨ (j - i = 4 ∧ x = Sum.inr (i - 1)) := by
        intro x hx1 hx2
        rcases x with y | y <;> simp only [c4_ring12Adj] at hx1 hx2
        · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · left; exact ⟨by linear_combination -h, rfl⟩
          · right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; right; left; exact ⟨by linear_combination -h, rfl⟩
        · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · right; right; right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; right; right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; right; right; right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; right; right; right; right; right; exact ⟨by linear_combination -h, rfl⟩
      rcases hchar hab hcb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
          ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
        rcases hchar had hcd with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ |
          ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩
      all_goals first | rfl | (exfalso; rw [hb] at hd; revert hd; decide)
    · have hchar : ∀ {x : ZMod 12 ⊕ ZMod 12}, c4_ring12Adj (Sum.inl j) x →
          c4_ring12Adj (Sum.inr i) x →
          (i - j = 1 ∧ x = Sum.inl (j + 1)) ∨ (i - j = 0 ∧ x = Sum.inl (j + 1)) ∨
          (i - j = -1 ∧ x = Sum.inl (j - 1)) ∨ (i - j = -2 ∧ x = Sum.inl (j - 1)) ∨
          (i - j = -5 ∧ x = Sum.inr j) ∨ (i - j = 5 ∧ x = Sum.inr j) ∨
          (i - j = -6 ∧ x = Sum.inr (j - 1)) ∨ (i - j = 4 ∧ x = Sum.inr (j - 1)) := by
        intro x hx1 hx2
        rcases x with y | y <;> simp only [c4_ring12Adj] at hx1 hx2
        · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · left; exact ⟨by linear_combination -h, rfl⟩
          · right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; right; left; exact ⟨by linear_combination -h, rfl⟩
        · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · right; right; right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; right; right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; right; right; right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · right; right; right; right; right; right; right; exact ⟨by linear_combination -h, rfl⟩
      rcases hchar hcb hab with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ |
          ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
        rcases hchar hcd had with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ |
          ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩
      all_goals first | rfl | (exfalso; rw [hb] at hd; revert hd; decide)
    · have hij : i ≠ j := fun h => hac (by rw [h])
      have hchar : ∀ {x : ZMod 12 ⊕ ZMod 12}, c4_ring12Adj (Sum.inr i) x →
          c4_ring12Adj (Sum.inr j) x →
          (j - i = 10 ∧ x = Sum.inr (i + 5)) ∨ (j - i = -10 ∧ x = Sum.inr (i - 5)) ∨
          (j - i = 1 ∧ x = Sum.inl (i + 1)) ∨ (j - i = -1 ∧ x = Sum.inl i) := by
        intro x hx1 hx2
        rcases x with y | y <;> simp only [c4_ring12Adj] at hx1 hx2
        · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exfalso; apply hij; linear_combination h
          · right; right; right; exact ⟨by linear_combination -h, rfl⟩
          · right; right; left; exact ⟨by linear_combination -h, rfl⟩
          · exfalso; apply hij; linear_combination h
        · rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exfalso; apply hij; linear_combination h
          · left; exact ⟨by linear_combination -h, rfl⟩
          · right; left; exact ⟨by linear_combination -h, rfl⟩
          · exfalso; apply hij; linear_combination h
      rcases hchar hab hcb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;>
        rcases hchar had hcd with ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd, rfl⟩
      all_goals first | rfl | (exfalso; rw [hb] at hd; revert hd; decide)
  exact fun a c hac b d hab hcb had hcd => hdec a c b d hac hab hcb had hcd

lemma c4_toy_even_d4_all (m : ℕ) (hm : 8 ≤ m) :
    5 ≤ Erdos85.f (2 * m) := by
  by_cases hm12 : m = 12
  · subst hm12
    have hcard : Fintype.card (ZMod 12 ⊕ ZMod 12) = 2 * 12 := by
      rw [Fintype.card_sum, ZMod.card]
    have : Nonempty (ZMod 12 ⊕ ZMod 12) := ⟨Sum.inl 0⟩
    have hlt : 4 < Erdos85.f (2 * 12) := by
      apply c4_lt_f_of_fintype_graph hcard c4_ring12Graph c4_ring12Graph_not_c4
      intro _ u
      rw [c4_ring12Graph_degree u]
    omega
  · exact c4_toy_even_d4_ring m hm hm12

lemma c4_f_sq_le (q : ℕ) (hq : 1 ≤ q) : Erdos85.f (q ^ 2) ≤ q + 1 := by
  have hpos : 1 ≤ q ^ 2 := by nlinarith
  have hreim := c2_f_reiman_upper hpos
  set k := Erdos85.f (q ^ 2)
  by_contra hgt
  have hk : q + 2 ≤ k := by omega
  have h1 : q + 1 ≤ k - 1 := by omega
  have h2 : q ≤ k - 2 := by omega
  have hmul : (q + 1) * q ≤ (k - 1) * (k - 2) := Nat.mul_le_mul h1 h2
  nlinarith

lemma c5_f_sixteen_eq_five : Erdos85.f 16 = 5 := by
  have h1 : 5 ≤ Erdos85.f 16 := c4_toy_even_d4_all 8 (by omega)
  have h2 : Erdos85.f 16 ≤ 5 := c4_f_sq_le 4 (by omega)
  omega

lemma c5_f_le_of_le_sq_sub {n d : ℕ} (hn : 1 ≤ n) (_hd : 1 ≤ d) (hle : n ≤ d ^ 2 - d) :
    Erdos85.f n ≤ d := by
  by_contra h
  have hlt : d < Erdos85.f n := by omega
  obtain ⟨G, hmin, hno⟩ := (c1_lt_f_iff n d).mp hlt
  have hreim := c2_reiman_minDeg_bound hn G hno
  have hsq : d * (d - 1) = d ^ 2 - d := by
    have : d ^ 2 = d * d := sq d
    rw [this, Nat.mul_sub_left_distrib, Nat.mul_one]
  have h1 : d * (d - 1) ≤ c1_minDeg G * (c1_minDeg G - 1) :=
    Nat.mul_le_mul hmin (Nat.sub_le_sub_right hmin 1)
  omega

lemma c5_f_le_of_odd_le_sq_sub_add_one {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    (hodd : Odd d) (hle : n ≤ d ^ 2 - d + 1) :
    Erdos85.f n ≤ d := by
  by_contra h
  have hlt : d < Erdos85.f n := by omega
  obtain ⟨G, hmin, hno⟩ := (c1_lt_f_iff n d).mp hlt
  classical
  have hsub := (c1_not_c4_iff_common_subsingleton G).mp hno
  let v : Fin n := ⟨0, by omega⟩
  let N : Finset (Fin n) := G.neighborFinset v
  let B : Finset (Fin n) := insert v N
  let E : Fin n → Finset (Fin n) := fun u => G.neighborFinset u \ B
  have hvN : v ∉ N := by
    intro hv
    exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp hv)
  have hBcard : B.card = N.card + 1 := Finset.card_insert_of_notMem hvN
  have hdegv : d ≤ N.card := by
    have h1 := c2_minDeg_le_degree G v
    have h2 : G.degree v = N.card := rfl
    omega
  have hinter_le : ∀ u ∈ N, (G.neighborFinset u ∩ N).card ≤ 1 := by
    intro u hu
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, N] at hx hy hu
    have huv : u ≠ v := fun heq => G.loopless.irrefl v (heq ▸ hu)
    exact hsub u v huv x y hx.1 hx.2 hy.1 hy.2
  have hEu_ge : ∀ u ∈ N, d - 2 ≤ (E u).card := by
    intro u hu
    have hdu : d ≤ (G.neighborFinset u).card := by
      have h1 := c2_minDeg_le_degree G u
      have h2 : G.degree u = (G.neighborFinset u).card := rfl
      omega
    have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u) B
    have hsub_inter : G.neighborFinset u ∩ B ⊆ insert v (G.neighborFinset u ∩ N) := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, B] at hx ⊢
      rcases hx.2 with rfl | hxN
      · exact Or.inl rfl
      · exact Or.inr ⟨hx.1, hxN⟩
    have hcard_inter : (G.neighborFinset u ∩ B).card ≤ 2 := by
      have h1 := Finset.card_le_card hsub_inter
      have h2 := Finset.card_insert_le v (G.neighborFinset u ∩ N)
      have h3 := hinter_le u hu
      omega
    change d - 2 ≤ (G.neighborFinset u \ B).card
    omega
  have hdisj_pair : Set.PairwiseDisjoint (N : Set (Fin n)) E := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr ?_
    intro w hw₁ hw₂
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      not_or, E, B] at hw₁ hw₂
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, N] at hu₁ hu₂
    have hvw : v ≠ w := Ne.symm hw₁.2.1
    exact hne (hsub v w hvw u₁ u₂ hu₁ ((G.adj_comm u₁ w).mp hw₁.1) hu₂ ((G.adj_comm u₂ w).mp hw₂.1))
  have hdisj_B : Disjoint B (N.biUnion E) := by
    refine Finset.disjoint_right.mpr ?_
    intro w hw
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, E] at hw
    rcases hw with ⟨_, _, _, hnotB⟩
    exact hnotB
  have htot : B.card + ∑ u ∈ N, (E u).card ≤ n := by
    have h1 : (B ∪ N.biUnion E).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj_B, Finset.card_biUnion hdisj_pair,
      Fintype.card_fin] at h1
    exact h1
  by_cases hgt : d + 1 ≤ N.card
  · have hsum : N.card * (d - 2) ≤ ∑ u ∈ N, (E u).card := by
      calc N.card * (d - 2) = ∑ _u ∈ N, (d - 2) := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ N, (E u).card := Finset.sum_le_sum hEu_ge
    have hmul : (d + 1) * (d - 2) ≤ N.card * (d - 2) := Nat.mul_le_mul_right (d - 2) hgt
    have hlin : (d + 1) + 1 + (d + 1) * (d - 2) = d ^ 2 := by
      have h2le : 2 ≤ d := by omega
      zify [h2le]
      ring
    omega
  · have hNeq : N.card = d := by omega
    have hnot_even : ¬ Even N.card := by
      rw [hNeq]
      exact Nat.not_even_iff_odd.mpr hodd
    have hnot_all : ¬ (∀ u ∈ N, ∃ w ∈ N, G.Adj u w) := by
      intro hall
      apply hnot_even
      refine c2_even_of_matching_all G N ?_ hall
      intro u hu x hx y hy hux huy
      simp only [SimpleGraph.mem_neighborFinset, N] at hu hx hy
      have huv : u ≠ v := fun heq => G.loopless.irrefl v (heq ▸ hu)
      exact hsub u v huv x y hux hx huy hy
    push Not at hnot_all
    obtain ⟨u₀, hu₀, hno_nbr⟩ := hnot_all
    have hEu₀ : d - 1 ≤ (E u₀).card := by
      have hdu : d ≤ (G.neighborFinset u₀).card := by
        have h1 := c2_minDeg_le_degree G u₀
        have h2 : G.degree u₀ = (G.neighborFinset u₀).card := rfl
        omega
      have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u₀) B
      have hsub_v : G.neighborFinset u₀ ∩ B ⊆ {v} := by
        intro x hx
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, B] at hx ⊢
        rcases hx.2 with rfl | hxN
        · rfl
        · exact False.elim (hno_nbr x hxN hx.1)
      have hcard_inter : (G.neighborFinset u₀ ∩ B).card ≤ 1 := by
        have h1 := Finset.card_le_card hsub_v
        simp only [Finset.card_singleton] at h1
        exact h1
      change d - 1 ≤ (G.neighborFinset u₀ \ B).card
      omega
    have hsum_split : (E u₀).card + ∑ u ∈ N.erase u₀, (E u).card = ∑ u ∈ N, (E u).card :=
      Finset.add_sum_erase N (fun u => (E u).card) hu₀
    have hsum_rest : (N.erase u₀).card * (d - 2) ≤ ∑ u ∈ N.erase u₀, (E u).card := by
      calc (N.erase u₀).card * (d - 2) = ∑ _u ∈ N.erase u₀, (d - 2) := by
            simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ N.erase u₀, (E u).card :=
            Finset.sum_le_sum (fun u hu => hEu_ge u (Finset.mem_of_mem_erase hu))
    have herase_card : (N.erase u₀).card = d - 1 := by
      rw [Finset.card_erase_of_mem hu₀, hNeq]
    rw [herase_card] at hsum_rest
    have hlin : (d + 1) + ((d - 1) + (d - 1) * (d - 2)) = d ^ 2 - d + 2 := by
      have h1le : 1 ≤ d := by omega
      have h2le : 2 ≤ d := by omega
      have hge : d ≤ d ^ 2 := by nlinarith
      zify [h1le, h2le, hge]
      ring
    omega

lemma c4_f_sixteen_eq_five : Erdos85.f 16 = 5 := by
  have hge : 5 ≤ Erdos85.f 16 := by
    simpa using c4_toy_even_d4_ring 8 (by omega) (by omega)
  have hle : Erdos85.f 16 ≤ 5 := by
    simpa using c4_f_sq_le 4 (by omega)
  omega
