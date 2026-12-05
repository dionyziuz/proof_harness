import Mathlib

/-!
# Erdős Problem #82 — Regular Induced Subgraphs `F(n) ≥ Ω(log n)`, Irregular-Absorption Balancers & Deficit-Potential Framework

Standalone Mathlib-only formalization of **77 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #82 (Erdős–Fajtlowicz–Staton)**:

> Let $F(n)$ be the largest integer such that every $n$-vertex graph contains a regular induced
> subgraph on at least $F(n)$ vertices. Does $F(n) / \log n \to \infty$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Erdős–Szekeres Ramsey Baseline (`c2_erdos_szekeres`, `c2_log_four_le_F`):**
   Proves unconditionally that `Nat.log 4 n + 1 ≤ Erdos82.F n` for all `n ≥ 1`.
2. **Irregular-Absorption Balancers & Obstruction Calculus** (`c3_isRegFinset_union_of_balancer`,
   `c3_isRegFinset_union_of_indep_balancer`, `c3_isRegFinset_union_of_clique_balancer`,
   `c3_toy_irregular_absorption`, `c3_balancer_mod_obstruction`,
   `c3_exists_large_deg_fiber_of_codeg_bound`).
3. **Ramsey-Bounded Reduction & Deficit-Potential Framework** (`c4_IsRamseyBounded`,
   `c4_deficitPot`, `c4_isRegFinset_of_deficitPot_zero`, `c4_target_of_ramsey_zero_deficitPot`,
   `c5_exists_deg_profile_fiber`).
-/

namespace Erdos82

open SimpleGraph Filter

def IsRegularInduced {V : Type*} [Fintype V] {G : SimpleGraph V} (S : Subgraph G) : Prop :=
  open scoped Classical in
  S.IsInduced ∧ ∃ k, (S.coe).IsRegularOfDegree k

noncomputable def F (n : ℕ) : ℕ :=
  sSup {k | ∀ (G : SimpleGraph (Fin n)), ∃ S : Subgraph G,
    IsRegularInduced S ∧ k ≤ S.verts.ncard}

def Target : Prop :=
  Tendsto (fun n => (F n : ℝ) / Real.log n) atTop atTop

end Erdos82

set_option linter.unusedVariables false


lemma c2_erdos_szekeres {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k r s : ℕ, r + s = k → 1 ≤ r → 1 ≤ s →
      ∀ A : Finset V, Nat.choose (r + s - 2) (r - 1) ≤ A.card →
        (∃ S ⊆ A, S.card = r ∧ G.IsClique (S : Set V)) ∨
        (∃ S ⊆ A, S.card = s ∧ G.IsIndepSet (S : Set V)) := by
  intro k
  induction k with
  | zero =>
    intro r s hrs hr _
    omega
  | succ k ih =>
    intro r s hrs hr hs A hA
    rcases eq_or_lt_of_le hr with rfl | hr2
    · simp only [Nat.sub_self, Nat.choose_zero_right] at hA
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
      simp [SimpleGraph.isClique_iff]
    · rcases eq_or_lt_of_le hs with rfl | hs2
      · have hch : Nat.choose (r + 1 - 2) (r - 1) = 1 := by
          rw [show r + 1 - 2 = r - 1 by omega, Nat.choose_self]
        rw [hch] at hA
        have hne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hne
        right
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
        simp [SimpleGraph.isIndepSet_iff]
      · have hch_eq : Nat.choose (r + s - 2) (r - 1) =
            Nat.choose (r - 1 + s - 2) (r - 1 - 1) + Nat.choose (r + (s - 1) - 2) (r - 1) := by
          have h1 : r + s - 2 = (r + s - 3) + 1 := by omega
          have h2 : r - 1 = (r - 2) + 1 := by omega
          rw [show r - 1 + s - 2 = r + s - 3 by omega,
              show r - 1 - 1 = r - 2 by omega,
              show r + (s - 1) - 2 = r + s - 3 by omega]
          conv_lhs => rw [h1, h2, Nat.choose_succ_succ]
          rw [show (r - 2).succ = r - 1 by omega]
        have hpos_ch : 1 ≤ Nat.choose (r + s - 2) (r - 1) :=
          Nat.choose_pos (by omega)
        have hne : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hne
        let B := A.erase v
        let N1 := B.filter (fun u => G.Adj v u)
        let N0 := B.filter (fun u => ¬ G.Adj v u)
        have hpart : N1.card + N0.card = B.card :=
          Finset.card_filter_add_card_filter_not (s := B) (fun u => G.Adj v u)
        have hBcard : B.card + 1 = A.card := Finset.card_erase_add_one hv
        by_cases hN1 : Nat.choose (r - 1 + s - 2) (r - 1 - 1) ≤ N1.card
        · have hrec := ih (r - 1) s (by omega) (by omega) hs N1 hN1
          rcases hrec with ⟨S, hSN1, hScard, hSclq⟩ | ⟨S, hSN1, hScard, hSind⟩
          · left
            have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSN1 h)).1).1 rfl
            refine ⟨insert v S, ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hSN1 hxS)).1
            · rw [Finset.card_insert_of_notMem hvS, hScard]; omega
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hSN1 hyS)).2
              · exact (Finset.mem_filter.mp (hSN1 hxS)).2.symm
              · exact hSclq hxS hyS hxy
          · right
            refine ⟨S, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hSN1 hx)).1, hScard, hSind⟩
        · have hN0 : Nat.choose (r + (s - 1) - 2) (r - 1) ≤ N0.card := by omega
          have hrec := ih r (s - 1) (by omega) hr (by omega) N0 hN0
          rcases hrec with ⟨S, hSN0, hScard, hSclq⟩ | ⟨S, hSN0, hScard, hSind⟩
          · left
            refine ⟨S, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hSN0 hx)).1, hScard, hSclq⟩
          · right
            have hvS : v ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSN0 h)).1).1 rfl
            refine ⟨insert v S, ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · exact hv
              · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hSN0 hxS)).1
            · rw [Finset.card_insert_of_notMem hvS, hScard]; omega
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hSN0 hyS)).2
              · exact fun hadj => (Finset.mem_filter.mp (hSN0 hxS)).2 hadj.symm
              · exact hSind hxS hyS hxy

lemma c1_target_of_nat_log_bound
    (h : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (Nat.log 2 n + 1) ≤ Erdos82.F n) :
    Filter.Tendsto (fun n => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨C, hC⟩ := exists_nat_gt (max b 0)
  obtain ⟨N, hN⟩ := h C
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hFn : C * (Nat.log 2 n + 1) ≤ Erdos82.F n := hN n hnN
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < n)
  rw [le_div_iff₀ hlog_pos]
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlog_le : Real.log (n : ℝ) ≤ (Nat.log 2 n + 1 : ℕ) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast le_of_lt hlt
    have h2 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) h1
    rw [Real.log_pow] at h2
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hnn : (0 : ℝ) ≤ (Nat.log 2 n + 1 : ℕ) := Nat.cast_nonneg _
    nlinarith
  have hC_ge : b ≤ (C : ℝ) := le_trans (le_max_left b 0) (le_of_lt hC)
  have hFn_real : ((C : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) ≤ (Erdos82.F n : ℝ) := by
    exact_mod_cast hFn
  have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  nlinarith

lemma c2_F_set_bddAbove (n : ℕ) :
    BddAbove {k | ∀ (G : SimpleGraph (Fin n)), ∃ (S : G.Subgraph), Erdos82.IsRegularInduced S ∧ k ≤ S.verts.ncard} := by
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨S, _, hle⟩ := hk (⊥ : SimpleGraph (Fin n))
  have hcard : S.verts.ncard ≤ n := by
    calc S.verts.ncard
      _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = n := by simp
  exact le_trans hle hcard

lemma c2_le_F_of_forall_exists (n k : ℕ)
    (h : ∀ G : SimpleGraph (Fin n), ∃ S : G.Subgraph, Erdos82.IsRegularInduced S ∧ k ≤ S.verts.ncard) :
    k ≤ Erdos82.F n := by
  exact le_csSup (c2_F_set_bddAbove n) h

lemma c2_F_le (n : ℕ) : Erdos82.F n ≤ n := by
  unfold Erdos82.F
  by_cases hne : {k | ∀ (G : SimpleGraph (Fin n)), ∃ (S : G.Subgraph), Erdos82.IsRegularInduced S ∧ k ≤ S.verts.ncard}.Nonempty
  · exact csSup_le hne (fun k hk => by
      obtain ⟨S, _, hle⟩ := hk (⊥ : SimpleGraph (Fin n))
      have hcard : S.verts.ncard ≤ n := by
        calc S.verts.ncard
          _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          _ = n := by simp
      exact le_trans hle hcard)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

def c2_IsRegFinset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (d : ℕ) : Prop :=
  ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card = d

lemma c2_isRegFinset_of_isClique {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : G.IsClique (S : Set V)) :
    c2_IsRegFinset G S (S.card - 1) := by
  intro v hv
  have heq : S.filter (fun u => G.Adj v u) = S.erase v := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨huS, hadj⟩
      exact ⟨(G.ne_of_adj hadj).symm, huS⟩
    · rintro ⟨huv, huS⟩
      exact ⟨huS, hS hv huS huv.symm⟩
  rw [heq, Finset.card_erase_of_mem hv]

lemma c2_isRegFinset_of_isIndepSet {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : G.IsIndepSet (S : Set V)) :
    c2_IsRegFinset G S 0 := by
  intro v hv
  have heq : S.filter (fun u => G.Adj v u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro u hu hadj
    exact hS hv hu (G.ne_of_adj hadj) hadj
  rw [heq, Finset.card_empty]

lemma c2_isRegFinset_compl {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (S : Finset V) (d : ℕ) (hreg : c2_IsRegFinset G S d) :
    c2_IsRegFinset Gᶜ S (S.card - 1 - d) := by
  intro v hv
  have h1 : S.filter (fun u => G.Adj v u) = (S.erase v).filter (fun u => G.Adj v u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hu, hadj⟩; exact ⟨⟨(G.ne_of_adj hadj).symm, hu⟩, hadj⟩
    · rintro ⟨⟨_, hu⟩, hadj⟩; exact ⟨hu, hadj⟩
  have h2 : S.filter (fun u => Gᶜ.Adj v u) = (S.erase v).filter (fun u => ¬ G.Adj v u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
    constructor
    · rintro ⟨hu, hne, hna⟩; exact ⟨⟨hne.symm, hu⟩, hna⟩
    · rintro ⟨⟨hne, hu⟩, hna⟩; exact ⟨hu, hne.symm, hna⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := S.erase v) (fun u => G.Adj v u)
  have herase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hd : (S.filter (fun u => G.Adj v u)).card = d := hreg v hv
  rw [h2]
  rw [h1] at hd
  omega

lemma c2_isRegFinset_disjoint_union {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S1 S2 : Finset V) (d : ℕ) (_hdisj : Disjoint S1 S2)
    (h1 : c2_IsRegFinset G S1 d) (h2 : c2_IsRegFinset G S2 d)
    (hno : ∀ u ∈ S1, ∀ v ∈ S2, ¬ G.Adj u v) :
    c2_IsRegFinset G (S1 ∪ S2) d := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · have heq : (S1 ∪ S2).filter (fun u => G.Adj v u) = S1.filter (fun u => G.Adj v u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu1 | hu2, hadj⟩
        · exact ⟨hu1, hadj⟩
        · exact absurd hadj (hno v hv1 u hu2)
      · rintro ⟨hu1, hadj⟩
        exact ⟨Or.inl hu1, hadj⟩
    rw [heq, h1 v hv1]
  · have heq : (S1 ∪ S2).filter (fun u => G.Adj v u) = S2.filter (fun u => G.Adj v u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu1 | hu2, hadj⟩
        · exact absurd hadj.symm (hno u hu1 v hv2)
        · exact ⟨hu2, hadj⟩
      · rintro ⟨hu2, hadj⟩
        exact ⟨Or.inr hu2, hadj⟩
    rw [heq, h2 v hv2]

lemma c2_greedy_indep_of_max_deg {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) :
    ∀ n : ℕ, ∀ A : Finset V, A.card = n →
      (∀ v ∈ A, (A.filter (fun u => G.Adj v u)).card ≤ Δ) →
      ∃ S ⊆ A, G.IsIndepSet (S : Set V) ∧ A.card ≤ (Δ + 1) * S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hAcard hΔ
    rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp [SimpleGraph.isIndepSet_iff], by simp⟩
    · let B := (A.erase v).filter (fun u => ¬ G.Adj v u)
      have hBsub : B ⊆ A := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
      have hpart : ((A.erase v).filter (fun u => G.Adj v u)).card + B.card = (A.erase v).card :=
        Finset.card_filter_add_card_filter_not (s := A.erase v) (fun u => G.Adj v u)
      have herase : (A.erase v).card + 1 = A.card := Finset.card_erase_add_one hv
      have hdeg_le : ((A.erase v).filter (fun u => G.Adj v u)).card ≤ Δ := by
        calc ((A.erase v).filter (fun u => G.Adj v u)).card
          _ ≤ (A.filter (fun u => G.Adj v u)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v A))
          _ ≤ Δ := hΔ v hv
      have hBlt : B.card < n := by omega
      have hBdeg : ∀ w ∈ B, (B.filter (fun u => G.Adj w u)).card ≤ Δ := by
        intro w hw
        calc (B.filter (fun u => G.Adj w u)).card
          _ ≤ (A.filter (fun u => G.Adj w u)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hBsub)
          _ ≤ Δ := hΔ w (hBsub hw)
      obtain ⟨S', hS'B, hS'ind, hS'card⟩ := ih B.card hBlt B rfl hBdeg
      have hvS' : v ∉ S' := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hS'B h)).1).1 rfl
      refine ⟨insert v S', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS'
        · exact hv
        · exact hBsub (hS'B hxS')
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hxS' <;> rcases hy with rfl | hyS'
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp (hS'B hyS')).2
        · exact fun hadj => (Finset.mem_filter.mp (hS'B hxS')).2 hadj.symm
        · exact hS'ind hxS' hyS' hxy
      · rw [Finset.card_insert_of_notMem hvS', mul_add, mul_one]
        omega

lemma c4_choose_le_two_pow : ∀ n k : ℕ, Nat.choose n k ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by
    have h := c4_choose_le_two_pow n 0
    rw [Nat.choose_zero_right] at h ⊢
    rw [pow_succ]
    omega
  | n + 1, k + 1 => by
    have h1 := c4_choose_le_two_pow n k
    have h2 := c4_choose_le_two_pow n (k + 1)
    have hsucc : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
      Nat.choose_succ_succ n k
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [pow_succ]
    omega

lemma c4_choose_two_mul_le_four_pow (k : ℕ) : Nat.choose (2 * k) k ≤ 4 ^ k := by
  have h := c4_choose_le_two_pow (2 * k) k
  have hpow : (2 : ℕ) ^ (2 * k) = 4 ^ k := by
    rw [pow_mul]
    norm_num
  omega

lemma c4_erdos_szekeres_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ s r t : ℕ, r + t = s →
      ∀ A : Finset V, Nat.choose (r + t) r ≤ A.card →
        (∃ K ⊆ A, G.IsClique (K : Set V) ∧ r + 1 ≤ K.card) ∨
        (∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ t + 1 ≤ I.card) := by
  intro s
  induction s with
  | zero =>
    intro r t hrt A hcard
    have hr : r = 0 := by omega
    subst hr
    have hpos : 0 < A.card := by
      have hc : Nat.choose (0 + t) 0 = 1 := Nat.choose_zero_right (0 + t)
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    left
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, by simp⟩
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    subst hx
    subst hy
    exact absurd rfl hxy
  | succ s ih =>
    intro r t hrt A hcard
    rcases r with _ | r'
    · have hpos : 0 < A.card := by
        have hc : Nat.choose (0 + t) 0 = 1 := Nat.choose_zero_right (0 + t)
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, by simp⟩
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      subst hx
      subst hy
      exact absurd rfl hxy
    · rcases t with _ | t'
      · have hpos : 0 < A.card := by
          have hc : Nat.choose (r' + 1 + 0) (r' + 1) = 1 := by
            simp
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        right
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, by simp⟩
        intro x hx y hy hxy
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        subst hx
        subst hy
        exact absurd rfl hxy
      · have hchoose : Nat.choose ((r' + 1) + (t' + 1)) (r' + 1) =
            Nat.choose (r' + (t' + 1)) r' + Nat.choose ((r' + 1) + t') (r' + 1) := by
          have h1 : (r' + 1) + (t' + 1) = (r' + t' + 1) + 1 := by omega
          have h2 : r' + (t' + 1) = r' + t' + 1 := by omega
          have h3 : (r' + 1) + t' = r' + t' + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        have hc1_pos : 0 < Nat.choose (r' + (t' + 1)) r' :=
          Nat.choose_pos (by omega)
        have hpos : 0 < A.card := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        let N := (A.erase v).filter (fun u => G.Adj v u)
        let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
        have hNsub : N ⊆ A := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
        have hMsub : M ⊆ A := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
        have hpart : N.card + M.card = (A.erase v).card :=
          Finset.card_filter_add_card_filter_not (s := A.erase v) (fun u => G.Adj v u)
        have herase : (A.erase v).card + 1 = A.card := Finset.card_erase_add_one hv
        have hsplit : Nat.choose (r' + (t' + 1)) r' ≤ N.card ∨
            Nat.choose ((r' + 1) + t') (r' + 1) ≤ M.card := by omega
        rcases hsplit with hNcard | hMcard
        · rcases ih r' (t' + 1) (by omega) N hNcard with ⟨K, hKN, hKcl, hKcard⟩ | ⟨I, hIN, hIind, hIcard⟩
          · left
            have hvK : v ∉ K := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hKN h)).1).1 rfl
            refine ⟨insert v K, ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxK
              · exact hv
              · exact hNsub (hKN hxK)
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hxK <;> rcases hy with rfl | hyK
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hKN hyK)).2
              · exact ((Finset.mem_filter.mp (hKN hxK)).2).symm
              · exact hKcl hxK hyK hxy
            · rw [Finset.card_insert_of_notMem hvK]
              omega
          · right
            exact ⟨I, Finset.Subset.trans hIN hNsub, hIind, hIcard⟩
        · rcases ih (r' + 1) t' (by omega) M hMcard with ⟨K, hKM, hKcl, hKcard⟩ | ⟨I, hIM, hIind, hIcard⟩
          · left
            exact ⟨K, Finset.Subset.trans hKM hMsub, hKcl, hKcard⟩
          · right
            have hvI : v ∉ I := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIM h)).1).1 rfl
            refine ⟨insert v I, ?_, ?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxI
              · exact hv
              · exact hMsub (hIM hxI)
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
              · exact absurd rfl hxy
              · exact (Finset.mem_filter.mp (hIM hyI)).2
              · exact fun hadj => (Finset.mem_filter.mp (hIM hxI)).2 hadj.symm
              · exact hIind hxI hyI hxy
            · rw [Finset.card_insert_of_notMem hvI]
              omega

lemma c4_exists_regFinset_of_four_pow {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (A : Finset V) (hcard : 4 ^ k ≤ A.card) :
    ∃ S ⊆ A, ∃ d : ℕ, c2_IsRegFinset G S d ∧ k + 1 ≤ S.card := by
  have hchoose : Nat.choose (k + k) k ≤ A.card := by
    have h1 : k + k = 2 * k := by omega
    rw [h1]
    exact le_trans (c4_choose_two_mul_le_four_pow k) hcard
  rcases c4_erdos_szekeres_aux G (k + k) k k rfl A hchoose with ⟨K, hKA, hKcl, hKcard⟩ | ⟨I, hIA, hIind, hIcard⟩
  · exact ⟨K, hKA, K.card - 1, c2_isRegFinset_of_isClique G K hKcl, hKcard⟩
  · exact ⟨I, hIA, 0, c2_isRegFinset_of_isIndepSet G I hIind, hIcard⟩

lemma c4_exists_regFinset_log_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hA : A.Nonempty) :
    ∃ S ⊆ A, ∃ d : ℕ, c2_IsRegFinset G S d ∧ Nat.log 4 A.card + 1 ≤ S.card := by
  have hne : A.card ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr hA)
  have hpow : 4 ^ Nat.log 4 A.card ≤ A.card := Nat.pow_log_le_self 4 hne
  exact c4_exists_regFinset_of_four_pow G (Nat.log 4 A.card) A hpow

lemma c4_exists_regFinset_of_max_deg {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (A : Finset V) (hΔ : ∀ v ∈ A, (A.filter (fun u => G.Adj v u)).card ≤ Δ) :
    ∃ S ⊆ A, c2_IsRegFinset G S 0 ∧ A.card ≤ (Δ + 1) * S.card := by
  obtain ⟨S, hSA, hSind, hcard⟩ := c2_greedy_indep_of_max_deg G Δ A.card A rfl hΔ
  exact ⟨S, hSA, c2_isRegFinset_of_isIndepSet G S hSind, hcard⟩

lemma c4_exists_regFinset_of_min_deg {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (Δ : ℕ) (A : Finset V)
    (hΔ : ∀ v ∈ A, (A.filter (fun u => Gᶜ.Adj v u)).card ≤ Δ) :
    ∃ S ⊆ A, c2_IsRegFinset G S (S.card - 1) ∧ A.card ≤ (Δ + 1) * S.card := by
  obtain ⟨S, hSA, hSind, hcard⟩ := c2_greedy_indep_of_max_deg Gᶜ Δ A.card A rfl hΔ
  have hcl : G.IsClique (S : Set V) := by
    intro x hx y hy hxy
    by_contra hna
    exact hSind hx hy hxy (by rw [SimpleGraph.compl_adj]; exact ⟨hxy, hna⟩)
  exact ⟨S, hSA, c2_isRegFinset_of_isClique G S hcl, hcard⟩

lemma c2_isRegFinset_union_of_biregular {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S1 S2 : Finset V) (d1 d2 a1 a2 : ℕ)
    (hdisj : Disjoint S1 S2)
    (h1 : c2_IsRegFinset G S1 d1) (h2 : c2_IsRegFinset G S2 d2)
    (h12 : ∀ v ∈ S1, (S2.filter (fun u => G.Adj v u)).card = a1)
    (h21 : ∀ v ∈ S2, (S1.filter (fun u => G.Adj v u)).card = a2)
    (hbal : d1 + a1 = d2 + a2) :
    c2_IsRegFinset G (S1 ∪ S2) (d1 + a1) := by
  intro v hv
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · rw [h1 v hv1, h12 v hv1]
  · rw [h21 v hv2, h2 v hv2]
    omega

def c2_crownGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => i ≠ j
    | Sum.inr i, Sum.inl j => i ≠ j
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

lemma c2_exists_subgraph_of_isRegFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (d : ℕ) (_hS : S.Nonempty) (hreg : c2_IsRegFinset G S d) :
    ∃ H : G.Subgraph, Erdos82.IsRegularInduced H ∧ S.card ≤ H.verts.ncard := by
  let H : G.Subgraph := {
    verts := (S : Set (Fin n))
    Adj := fun u v => u ∈ S ∧ v ∈ S ∧ G.Adj u v
    adj_sub := fun h => h.2.2
    edge_vert := fun h => h.1
    symm := ⟨fun _ _ h => ⟨h.2.1, h.1, @Std.Symm.symm _ G.Adj G.symm _ _ h.2.2⟩⟩
  }
  refine ⟨H, ⟨fun _ hv _ hw hadj => ⟨hv, hw, hadj⟩, d, ?_⟩, ?_⟩
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_).trans (hreg v.1 v.2)
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_filter.mpr ⟨u.2, hu.2.2⟩
    · intro u1 _ u2 _ heq
      exact Subtype.ext heq
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
      refine ⟨⟨w, hwS⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨v.2, hwS, hadj⟩
  · change S.card ≤ (S : Set (Fin n)).ncard
    rw [Set.ncard_coe_finset]

lemma c2_le_F_of_forall_isRegFinset (n k : ℕ) (hk : 1 ≤ k)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ S : Finset (Fin n), ∃ d : ℕ, c2_IsRegFinset G S d ∧ k ≤ S.card) :
    k ≤ Erdos82.F n := by
  apply c2_le_F_of_forall_exists
  intro G
  let dec : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨S, d, hreg, hcard⟩ := @h G dec
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨H, hHreg, hHcard⟩ := @c2_exists_subgraph_of_isRegFinset n G dec S d hS hreg
  exact ⟨H, hHreg, le_trans hcard hHcard⟩

lemma c2_log_four_le_F (n : ℕ) (hn : 1 ≤ n) : Nat.log 4 n + 1 ≤ Erdos82.F n := by
  apply c2_le_F_of_forall_isRegFinset n (Nat.log 4 n + 1) (by omega)
  intro G dec
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨S, _, d, hreg, hcard⟩ := @c4_exists_regFinset_log_bound (Fin n) _ G dec Finset.univ hne
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact ⟨S, d, hreg, hcard⟩

lemma c2_ramsey_core_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) :
    ∀ s a b : ℕ, a + b = s → ∀ A : Finset V,
      (∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ a ≤ I.card) ∨
      (∃ K ⊆ A, G.IsClique (K : Set V) ∧ b ≤ K.card) ∨
      (∃ B ⊆ A, A.card ≤ B.card + (a + b) * (Δ + 1) ∧
        (∀ v ∈ B, Δ < (B.filter (fun u => G.Adj v u)).card) ∧
        (∀ v ∈ B, Δ < (B.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card)) := by
  intro s
  induction s with
  | zero =>
    intro a b hab A
    have ha : a = 0 := by omega
    subst ha
    exact Or.inl ⟨∅, Finset.empty_subset A, by simp [SimpleGraph.IsIndepSet], by omega⟩
  | succ s ih =>
    intro a b hab A
    cases a with
    | zero =>
      exact Or.inl ⟨∅, Finset.empty_subset A, by simp [SimpleGraph.IsIndepSet], by omega⟩
    | succ a' =>
      cases b with
      | zero =>
        exact Or.inr (Or.inl ⟨∅, Finset.empty_subset A, by simp [SimpleGraph.IsClique], by omega⟩)
      | succ b' =>
        by_cases hlow : ∃ v ∈ A, (A.filter (fun u => G.Adj v u)).card ≤ Δ
        · rcases hlow with ⟨v, hvA, hvdeg⟩
          let A' : Finset V := (A.erase v).filter (fun u => ¬ G.Adj v u)
          have hA'sub : A' ⊆ A := fun u hu => Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1
          have hAcard : A.card ≤ A'.card + (Δ + 1) := by
            have hcov : A ⊆ insert v (A' ∪ A.filter (fun u => G.Adj v u)) := by
              intro u hu
              by_cases huv : u = v
              · subst huv; exact Finset.mem_insert_self _ _
              · apply Finset.mem_insert_of_mem
                by_cases hadj : G.Adj v u
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hadj⟩)
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, hu⟩, hadj⟩)
            have h1 := Finset.card_le_card hcov
            have h2 := Finset.card_insert_le v (A' ∪ A.filter (fun u => G.Adj v u))
            have h3 := Finset.card_union_le A' (A.filter (fun u => G.Adj v u))
            omega
          rcases ih a' (b' + 1) (by omega) A' with ⟨I, hIsub, hIind, hIcard⟩ | ⟨K, hKsub, hKclq, hKcard⟩ | ⟨B, hBsub, hBcard, hBdeg, hBcodeg⟩
          · refine Or.inl ⟨insert v I, ?_, ?_, ?_⟩
            · exact Finset.insert_subset hvA (hIsub.trans hA'sub)
            · intro x hx y hy hxy hadj
              simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
              rcases hx with rfl | hxI
              · rcases hy with rfl | hyI
                · exact hxy rfl
                · exact (Finset.mem_filter.mp (hIsub (Finset.mem_coe.mp hyI))).2 hadj
              · rcases hy with rfl | hyI
                · exact (Finset.mem_filter.mp (hIsub (Finset.mem_coe.mp hxI))).2
                    (@Std.Symm.symm _ G.Adj G.symm _ _ hadj)
                · exact hIind hxI hyI hxy hadj
            · have hvI : v ∉ I := fun hvI => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIsub hvI)).1).1 rfl
              rw [Finset.card_insert_of_notMem hvI]
              omega
          · exact Or.inr (Or.inl ⟨K, hKsub.trans hA'sub, hKclq, hKcard⟩)
          · refine Or.inr (Or.inr ⟨B, hBsub.trans hA'sub, ?_, hBdeg, hBcodeg⟩)
            have hmul : (a' + 1 + (b' + 1)) * (Δ + 1) = (a' + (b' + 1)) * (Δ + 1) + (Δ + 1) := by ring
            omega
        · by_cases hco : ∃ v ∈ A, (A.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card ≤ Δ
          · rcases hco with ⟨v, hvA, hvcodeg⟩
            let A' : Finset V := (A.erase v).filter (fun u => G.Adj v u)
            have hA'sub : A' ⊆ A := fun u hu => Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1
            have hAcard : A.card ≤ A'.card + (Δ + 1) := by
              have hcov : A ⊆ insert v (A' ∪ A.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)) := by
                intro u hu
                by_cases huv : u = v
                · subst huv; exact Finset.mem_insert_self _ _
                · apply Finset.mem_insert_of_mem
                  by_cases hadj : G.Adj v u
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, hu⟩, hadj⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, huv, hadj⟩)
              have h1 := Finset.card_le_card hcov
              have h2 := Finset.card_insert_le v (A' ∪ A.filter (fun u => u ≠ v ∧ ¬ G.Adj v u))
              have h3 := Finset.card_union_le A' (A.filter (fun u => u ≠ v ∧ ¬ G.Adj v u))
              omega
            rcases ih (a' + 1) b' (by omega) A' with ⟨I, hIsub, hIind, hIcard⟩ | ⟨K, hKsub, hKclq, hKcard⟩ | ⟨B, hBsub, hBcard, hBdeg, hBcodeg⟩
            · exact Or.inl ⟨I, hIsub.trans hA'sub, hIind, hIcard⟩
            · refine Or.inr (Or.inl ⟨insert v K, ?_, ?_, ?_⟩)
              · exact Finset.insert_subset hvA (hKsub.trans hA'sub)
              · intro x hx y hy hxy
                simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
                rcases hx with rfl | hxK
                · rcases hy with rfl | hyK
                  · exact absurd rfl hxy
                  · exact (Finset.mem_filter.mp (hKsub (Finset.mem_coe.mp hyK))).2
                · rcases hy with rfl | hyK
                  · exact @Std.Symm.symm _ G.Adj G.symm _ _
                      (Finset.mem_filter.mp (hKsub (Finset.mem_coe.mp hxK))).2
                  · exact hKclq hxK hyK hxy
              · have hvK : v ∉ K := fun hvK => (Finset.mem_erase.mp (Finset.mem_filter.mp (hKsub hvK)).1).1 rfl
                rw [Finset.card_insert_of_notMem hvK]
                omega
            · refine Or.inr (Or.inr ⟨B, hBsub.trans hA'sub, ?_, hBdeg, hBcodeg⟩)
              have hmul : (a' + 1 + (b' + 1)) * (Δ + 1) = (a' + 1 + b') * (Δ + 1) + (Δ + 1) := by ring
              omega
          · refine Or.inr (Or.inr ⟨A, Finset.Subset.refl A, by omega, ?_, ?_⟩)
            · intro v hv; by_contra hle; exact hlow ⟨v, hv, by omega⟩
            · intro v hv; by_contra hle; exact hco ⟨v, hv, by omega⟩

lemma c2_ramsey_core_or_regFinset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m Δ : ℕ) (A : Finset V) :
    (∃ S ⊆ A, ∃ d : ℕ, c2_IsRegFinset G S d ∧ m ≤ S.card) ∨
    (∃ B ⊆ A, A.card ≤ B.card + 2 * m * (Δ + 1) ∧
      (∀ v ∈ B, Δ < (B.filter (fun u => G.Adj v u)).card) ∧
      (∀ v ∈ B, Δ < (B.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card)) := by
  rcases c2_ramsey_core_aux G Δ (m + m) m m rfl A with
    ⟨I, hIsub, hIind, hIcard⟩ | ⟨K, hKsub, hKclq, hKcard⟩ | ⟨B, hBsub, hBcard, hBdeg, hBcodeg⟩
  · exact Or.inl ⟨I, hIsub, 0, c2_isRegFinset_of_isIndepSet G I hIind, hIcard⟩
  · exact Or.inl ⟨K, hKsub, K.card - 1, c2_isRegFinset_of_isClique G K hKclq, hKcard⟩
  · refine Or.inr ⟨B, hBsub, ?_, hBdeg, hBcodeg⟩
    have h2 : m + m = 2 * m := by omega
    rw [h2] at hBcard
    exact hBcard

lemma c2_toy_crown_beats_ramsey (k : ℕ) (hk : 3 ≤ k)
    [DecidableRel (c2_crownGraph k).Adj] :
    c2_IsRegFinset (c2_crownGraph k) Finset.univ (k - 1) ∧
    (Finset.univ : Finset (Fin k ⊕ Fin k)).card = 2 * k ∧
    (∀ S : Finset (Fin k ⊕ Fin k),
      ((c2_crownGraph k).IsClique (S : Set _) ∨ (c2_crownGraph k).IsIndepSet (S : Set _)) →
      S.card ≤ k) := by
  let S1 : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inl
  let S2 : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inr
  have hS1S2_union : S1 ∪ S2 = Finset.univ := by
    ext x
    cases x <;> simp [S1, S2]
  have hS1S2_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, h⟩
    cases h
  have hS1_card : S1.card = k := by
    simp [S1, Finset.card_image_of_injective _ Sum.inl_injective]
  have hS2_card : S2.card = k := by
    simp [S2, Finset.card_image_of_injective _ Sum.inr_injective]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : c2_IsRegFinset (c2_crownGraph k) S1 0 := by
      apply c2_isRegFinset_of_isIndepSet
      intro x hx y hy _ hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
      exact hadj
    have h2 : c2_IsRegFinset (c2_crownGraph k) S2 0 := by
      apply c2_isRegFinset_of_isIndepSet
      intro x hx y hy _ hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
      exact hadj
    have h12 : ∀ v ∈ S1, (S2.filter (fun u => (c2_crownGraph k).Adj v u)).card = k - 1 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have heq : S2.filter (fun u => (c2_crownGraph k).Adj (Sum.inl i) u) =
          (Finset.univ.erase i).image Sum.inr := by
        ext u
        cases u with
        | inl j =>
          constructor
          · intro h
            exact False.elim (Finset.mem_filter.mp h).2
          · intro h
            rcases Finset.mem_image.mp h with ⟨_, _, he⟩
            cases he
        | inr j =>
          constructor
          · intro h
            have hadj : i ≠ j := (Finset.mem_filter.mp h).2
            exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hadj.symm, Finset.mem_univ j⟩, rfl⟩
          · intro h
            rcases Finset.mem_image.mp h with ⟨j', hj', hjj⟩
            cases hjj
            have hne : j ≠ i := (Finset.mem_erase.mp hj').1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, hne.symm⟩
      rw [heq, Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h21 : ∀ v ∈ S2, (S1.filter (fun u => (c2_crownGraph k).Adj v u)).card = k - 1 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have heq : S1.filter (fun u => (c2_crownGraph k).Adj (Sum.inr i) u) =
          (Finset.univ.erase i).image Sum.inl := by
        ext u
        cases u with
        | inl j =>
          constructor
          · intro h
            have hadj : i ≠ j := (Finset.mem_filter.mp h).2
            exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hadj.symm, Finset.mem_univ j⟩, rfl⟩
          · intro h
            rcases Finset.mem_image.mp h with ⟨j', hj', hjj⟩
            cases hjj
            have hne : j ≠ i := (Finset.mem_erase.mp hj').1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, hne.symm⟩
        | inr j =>
          constructor
          · intro h
            exact False.elim (Finset.mem_filter.mp h).2
          · intro h
            rcases Finset.mem_image.mp h with ⟨_, _, he⟩
            cases he
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hreg := c2_isRegFinset_union_of_biregular (c2_crownGraph k) S1 S2 0 0 (k - 1) (k - 1)
      hS1S2_disj h1 h2 h12 h21 rfl
    rw [hS1S2_union, zero_add] at hreg
    exact hreg
  · simp [Fintype.card_sum, Fintype.card_fin, two_mul]
  · intro S hS
    have hsplit : S = (S ∩ S1) ∪ (S ∩ S2) := by
      rw [← Finset.inter_union_distrib_left, hS1S2_union, Finset.inter_univ]
    have hcard_eq : S.card = (S ∩ S1).card + (S ∩ S2).card := by
      conv_lhs => rw [hsplit]
      exact Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hS1S2_disj)
    rcases hS with hclq | hind
    · have h1le : (S ∩ S1).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro x hx y hy
        by_contra hxy
        have hadj := hclq (Finset.mem_coe.mpr (Finset.mem_inter.mp hx).1)
          (Finset.mem_coe.mpr (Finset.mem_inter.mp hy).1) hxy
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).2 with ⟨j, _, rfl⟩
        exact hadj
      have h2le : (S ∩ S2).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro x hx y hy
        by_contra hxy
        have hadj := hclq (Finset.mem_coe.mpr (Finset.mem_inter.mp hx).1)
          (Finset.mem_coe.mpr (Finset.mem_inter.mp hy).1) hxy
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).2 with ⟨j, _, rfl⟩
        exact hadj
      omega
    · by_cases h1e : (S ∩ S1).Nonempty
      · by_cases h2e : (S ∩ S2).Nonempty
        · rcases h1e with ⟨x0, hx0⟩
          rcases h2e with ⟨y0, hy0⟩
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hx0).2 with ⟨i0, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hy0).2 with ⟨j0, _, rfl⟩
          have h1le : (S ∩ S1).card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro x hx y hy
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).2 with ⟨i', _, rfl⟩
            have hi : i = j0 := by
              by_contra hne
              exact hind (Finset.mem_coe.mpr (Finset.mem_inter.mp hx).1)
                (Finset.mem_coe.mpr (Finset.mem_inter.mp hy0).1) (by simp) hne
            have hi' : i' = j0 := by
              by_contra hne
              exact hind (Finset.mem_coe.mpr (Finset.mem_inter.mp hy).1)
                (Finset.mem_coe.mpr (Finset.mem_inter.mp hy0).1) (by simp) hne
            rw [hi, hi']
          have h2le : (S ∩ S2).card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro x hx y hy
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨j, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).2 with ⟨j', _, rfl⟩
            have hj : i0 = j := by
              by_contra hne
              exact hind (Finset.mem_coe.mpr (Finset.mem_inter.mp hx0).1)
                (Finset.mem_coe.mpr (Finset.mem_inter.mp hx).1) (by simp) hne
            have hj' : i0 = j' := by
              by_contra hne
              exact hind (Finset.mem_coe.mpr (Finset.mem_inter.mp hx0).1)
                (Finset.mem_coe.mpr (Finset.mem_inter.mp hy).1) (by simp) hne
            rw [← hj, ← hj']
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp h2e, Finset.card_empty, add_zero] at hcard_eq
          have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := S1))
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp h1e, Finset.card_empty, zero_add] at hcard_eq
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := S2))
        omega

lemma c2_biregular_cut_card_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S1 S2 : Finset V) (a1 a2 : ℕ)
    (h12 : ∀ v ∈ S1, (S2.filter (fun u => G.Adj v u)).card = a1)
    (h21 : ∀ v ∈ S2, (S1.filter (fun u => G.Adj v u)).card = a2) :
    S1.card * a1 = S2.card * a2 := by
  have hL : ∑ v ∈ S1, (S2.filter (fun u => G.Adj v u)).card = S1.card * a1 := by
    rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul]
  have hR : ∑ u ∈ S2, (S1.filter (fun v => G.Adj u v)).card = S2.card * a2 := by
    rw [Finset.sum_congr rfl h21, Finset.sum_const, smul_eq_mul]
  rw [← hL, ← hR]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  by_cases h : G.Adj v u
  · have h' : G.Adj u v := @Std.Symm.symm _ G.Adj G.symm _ _ h
    simp [h, h']
  · have h' : ¬ G.Adj u v := fun hu => h (@Std.Symm.symm _ G.Adj G.symm _ _ hu)
    simp [h, h']

lemma c3_ramsey_reg_of_four_pow {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k : ℕ) (hk : 1 ≤ k) (hA : 4 ^ (k - 1) ≤ A.card) :
    ∃ S ⊆ A, ∃ d : ℕ, c2_IsRegFinset G S d ∧ S.card = k := by
  have hch : Nat.choose (k + k - 2) (k - 1) ≤ A.card := by
    have h1 : k + k - 2 = 2 * (k - 1) := by omega
    rw [h1]
    exact le_trans (Nat.centralBinom_le_four_pow (k - 1)) hA
  rcases c2_erdos_szekeres G (k + k) k k rfl hk hk A hch with
    ⟨S, hSA, hScard, hSclq⟩ | ⟨S, hSA, hScard, hSind⟩
  · exact ⟨S, hSA, S.card - 1, c2_isRegFinset_of_isClique G S hSclq, hScard⟩
  · exact ⟨S, hSA, 0, c2_isRegFinset_of_isIndepSet G S hSind, hScard⟩

lemma c3_isRegFinset_union_of_balancer {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (dT r : ℕ)
    (hdisj : Disjoint S T)
    (hT : c2_IsRegFinset G T dT)
    (hTS : ∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + dT) :
    c2_IsRegFinset G (S ∪ T) (r + dT) := by
  intro v hv
  have hfilter :
      ((S ∪ T).filter (fun u => G.Adj v u)).card =
        (S.filter (fun u => G.Adj v u)).card + (T.filter (fun u => G.Adj v u)).card := by
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [hfilter]
  rcases Finset.mem_union.mp hv with hvS | hvT
  · exact hbal v hvS
  · rw [hTS v hvT, hT v hvT]

lemma c3_balancer_degree_sum_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (dT r : ℕ)
    (hTS : ∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + dT) :
    (∑ v ∈ S, (S.filter (fun u => G.Adj v u)).card) + T.card * r = S.card * (r + dT) := by
  have hsum :
      ∑ v ∈ S, ((S.filter (fun u => G.Adj v u)).card +
        (T.filter (fun u => G.Adj v u)).card) = ∑ _v ∈ S, (r + dT) := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    exact hbal v hv
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  have hcut :
      ∑ v ∈ S, (T.filter (fun u => G.Adj v u)).card =
        ∑ w ∈ T, (S.filter (fun u => G.Adj w u)).card := by
    trans (∑ v ∈ S, ∑ w ∈ T, if G.Adj v w then 1 else 0)
    · refine Finset.sum_congr rfl ?_
      intro v _
      rw [Finset.card_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro w _
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl ?_
      intro v _
      simp only [G.adj_comm]
  have hTsum : ∑ w ∈ T, (S.filter (fun u => G.Adj w u)).card = T.card * r := by
    calc
      ∑ w ∈ T, (S.filter (fun u => G.Adj w u)).card = ∑ _w ∈ T, r := by
        refine Finset.sum_congr rfl ?_
        intro w hw
        exact hTS w hw
      _ = T.card * r := by rw [Finset.sum_const, smul_eq_mul]
  rw [hcut, hTsum] at hsum
  exact hsum

lemma c3_balancer_deg_bounds {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (dT r : ℕ)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + dT) :
    ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ r + dT ∧
      r + dT ≤ (S.filter (fun u => G.Adj v u)).card + T.card := by
  intro v hv
  have hb := hbal v hv
  have hle : (T.filter (fun u => G.Adj v u)).card ≤ T.card :=
    Finset.card_filter_le T (fun u => G.Adj v u)
  omega

lemma c3_exists_large_const_deg_fiber {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S U : Finset V) (a b : ℕ) (hab : a ≤ b)
    (hwin : ∀ w ∈ U, a ≤ (S.filter (fun u => G.Adj w u)).card ∧
      (S.filter (fun u => G.Adj w u)).card ≤ b) :
    ∃ r ∈ Finset.Icc a b,
      U.card ≤ (b - a + 1) * (U.filter (fun w => (S.filter (fun u => G.Adj w u)).card = r)).card := by
  let f : V → ℕ := fun w => (S.filter (fun u => G.Adj w u)).card
  have hmaps : ∀ w ∈ U, f w ∈ Finset.Icc a b := by
    intro w hw
    exact Finset.mem_Icc.mpr (hwin w hw)
  have hsum : ∑ r ∈ Finset.Icc a b, (U.filter (fun w => f w = r)).card = U.card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr hab
  obtain ⟨r, hr, hrmax⟩ :=
    Finset.exists_max_image (Finset.Icc a b) (fun r => (U.filter (fun w => f w = r)).card) hne
  refine ⟨r, hr, ?_⟩
  have hle : ∑ k ∈ Finset.Icc a b, (U.filter (fun w => f w = k)).card ≤
      ∑ _k ∈ Finset.Icc a b, (U.filter (fun w => f w = r)).card := by
    refine Finset.sum_le_sum ?_
    intro k hk
    exact hrmax k hk
  rw [hsum, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hle
  have hcard : b + 1 - a = b - a + 1 := by omega
  rw [hcard] at hle
  exact hle

lemma c3_exists_large_const_deg_fiber_full {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S U : Finset V) :
    ∃ r ≤ S.card,
      U.card ≤ (S.card + 1) * (U.filter (fun w => (S.filter (fun u => G.Adj w u)).card = r)).card := by
  have hwin : ∀ w ∈ U, 0 ≤ (S.filter (fun u => G.Adj w u)).card ∧
      (S.filter (fun u => G.Adj w u)).card ≤ S.card := by
    intro w _
    exact ⟨Nat.zero_le _, Finset.card_filter_le S _⟩
  obtain ⟨r, hr, hcard⟩ := c3_exists_large_const_deg_fiber G S U 0 S.card (Nat.zero_le _) hwin
  refine ⟨r, (Finset.mem_Icc.mp hr).2, ?_⟩
  rw [Nat.sub_zero] at hcard
  exact hcard

def c3_prismAdj (u v : Fin 6) : Bool :=
  let a := u.val
  let b := v.val
  (a == 0 && b == 1) || (a == 1 && b == 0) ||
  (a == 1 && b == 2) || (a == 2 && b == 1) ||
  (a == 2 && b == 3) || (a == 3 && b == 2) ||
  (a == 4 && (b == 0 || b == 1 || b == 3)) ||
  ((a == 0 || a == 1 || a == 3) && b == 4) ||
  (a == 5 && (b == 0 || b == 2 || b == 3)) ||
  ((a == 0 || a == 2 || a == 3) && b == 5)

def c3_prismGraph : SimpleGraph (Fin 6) where
  Adj u v := c3_prismAdj u v = true
  symm := by
    refine ⟨?_⟩
    intro u v h
    have hdec : ∀ a b : Fin 6, c3_prismAdj a b = true → c3_prismAdj b a = true := by decide
    exact hdec u v h
  loopless := by
    refine ⟨?_⟩
    intro u
    have hdec : ∀ a : Fin 6, ¬ c3_prismAdj a a = true := by decide
    exact hdec u

lemma c3_toy_irregular_absorption [DecidableRel c3_prismGraph.Adj] :
    (¬ ∃ d : ℕ, c2_IsRegFinset c3_prismGraph ({0, 1, 2, 3} : Finset (Fin 6)) d) ∧
    c2_IsRegFinset c3_prismGraph Finset.univ 3 ∧
    (∀ I : Finset (Fin 6), c3_prismGraph.IsIndepSet (I : Set (Fin 6)) → I.card ≤ 2) ∧
    (∀ K : Finset (Fin 6), c3_prismGraph.IsClique (K : Set (Fin 6)) → K.card ≤ 3) := by
  let S : Finset (Fin 6) := {0, 1, 2, 3}
  let T : Finset (Fin 6) := {4, 5}
  have hcard_eq : ∀ (A : Finset (Fin 6)) (v : Fin 6),
      (A.filter (fun u => c3_prismGraph.Adj v u)).card =
        (A.filter (fun u => c3_prismAdj v u = true)).card := by
    intro A v
    congr 1
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    have h0mem : (0 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by decide
    have h1mem : (1 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by decide
    have hd0 := hd 0 h0mem
    have hd1 := hd 1 h1mem
    rw [hcard_eq] at hd0 hd1
    have hc0 :
        (({0, 1, 2, 3} : Finset (Fin 6)).filter (fun u => c3_prismAdj 0 u = true)).card = 1 := by
      decide
    have hc1 :
        (({0, 1, 2, 3} : Finset (Fin 6)).filter (fun u => c3_prismAdj 1 u = true)).card = 2 := by
      decide
    rw [hc0] at hd0
    rw [hc1] at hd1
    omega
  · have hunion : S ∪ T = Finset.univ := by decide
    have hdisj : Disjoint S T := by decide
    have hT_indep : c3_prismGraph.IsIndepSet (T : Set (Fin 6)) := by
      intro u hu v hv huv
      have hdec : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → c3_prismAdj a b ≠ true := by decide
      exact hdec u hu v hv huv
    have hT : c2_IsRegFinset c3_prismGraph T 0 :=
      c2_isRegFinset_of_isIndepSet c3_prismGraph T hT_indep
    have hTS : ∀ w ∈ T, (S.filter (fun u => c3_prismGraph.Adj w u)).card = 3 := by
      intro w hw
      rw [hcard_eq]
      have hdec : ∀ a ∈ T, (S.filter (fun u => c3_prismAdj a u = true)).card = 3 := by decide
      exact hdec w hw
    have hbal : ∀ v ∈ S,
        (S.filter (fun u => c3_prismGraph.Adj v u)).card +
        (T.filter (fun u => c3_prismGraph.Adj v u)).card = 3 + 0 := by
      intro v hv
      rw [hcard_eq, hcard_eq]
      have hdec : ∀ a ∈ S,
          (S.filter (fun u => c3_prismAdj a u = true)).card +
          (T.filter (fun u => c3_prismAdj a u = true)).card = 3 + 0 := by decide
      exact hdec v hv
    have hreg := c3_isRegFinset_union_of_balancer c3_prismGraph S T 0 3 hdisj hT hTS hbal
    rw [hunion] at hreg
    exact hreg
  · intro I hI
    let A1 : Finset (Fin 6) := {0, 1, 4}
    let A2 : Finset (Fin 6) := {2, 3, 5}
    have hcover : ∀ x : Fin 6, x ∈ A1 ∨ x ∈ A2 := by decide
    have hsub : I ⊆ (I ∩ A1) ∪ (I ∩ A2) := by
      intro x hx
      rcases hcover x with hx1 | hx2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx2⟩)
    have htri1 : ∀ u ∈ A1, ∀ v ∈ A1, u ≠ v → c3_prismAdj u v = true := by decide
    have htri2 : ∀ u ∈ A2, ∀ v ∈ A2, u ≠ v → c3_prismAdj u v = true := by decide
    have hc1 : (I ∩ A1).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      by_contra huv
      exact hI (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv
        (htri1 u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv)
    have hc2 : (I ∩ A2).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      by_contra huv
      exact hI (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv
        (htri2 u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv)
    have hle1 : I.card ≤ ((I ∩ A1) ∪ (I ∩ A2)).card := Finset.card_le_card hsub
    have hle2 : ((I ∩ A1) ∪ (I ∩ A2)).card ≤ (I ∩ A1).card + (I ∩ A2).card :=
      Finset.card_union_le _ _
    omega
  · intro K hK
    let B1 : Finset (Fin 6) := {0, 2}
    let B2 : Finset (Fin 6) := {1, 3}
    let B3 : Finset (Fin 6) := {4, 5}
    have hcover : ∀ x : Fin 6, x ∈ B1 ∨ x ∈ B2 ∨ x ∈ B3 := by decide
    have hsub : K ⊆ ((K ∩ B1) ∪ (K ∩ B2)) ∪ (K ∩ B3) := by
      intro x hx
      rcases hcover x with hx1 | hx2 | hx3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hx1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hx3⟩)
    have hne1 : ∀ u ∈ B1, ∀ v ∈ B1, u ≠ v → c3_prismAdj u v ≠ true := by decide
    have hne2 : ∀ u ∈ B2, ∀ v ∈ B2, u ≠ v → c3_prismAdj u v ≠ true := by decide
    have hne3 : ∀ u ∈ B3, ∀ v ∈ B3, u ≠ v → c3_prismAdj u v ≠ true := by decide
    have hc1 : (K ∩ B1).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      by_contra huv
      exact hne1 u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv
        (hK (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv)
    have hc2 : (K ∩ B2).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      by_contra huv
      exact hne2 u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv
        (hK (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv)
    have hc3 : (K ∩ B3).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      by_contra huv
      exact hne3 u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv
        (hK (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1 huv)
    have hle1 : K.card ≤ (((K ∩ B1) ∪ (K ∩ B2)) ∪ (K ∩ B3)).card := Finset.card_le_card hsub
    have hle2 : (((K ∩ B1) ∪ (K ∩ B2)) ∪ (K ∩ B3)).card ≤
        ((K ∩ B1) ∪ (K ∩ B2)).card + (K ∩ B3).card := Finset.card_union_le _ _
    have hle3 : ((K ∩ B1) ∪ (K ∩ B2)).card ≤ (K ∩ B1).card + (K ∩ B2).card :=
      Finset.card_union_le _ _
    omega

lemma c3_isRegFinset_union_of_indep_balancer {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (r : ℕ)
    (hdisj : Disjoint S T)
    (hT : G.IsIndepSet (T : Set V))
    (hTS : ∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r) :
    c2_IsRegFinset G (S ∪ T) r ∧ (S ∪ T).card = S.card + T.card := by
  have hTreg : c2_IsRegFinset G T 0 := c2_isRegFinset_of_isIndepSet G T hT
  have hbal0 : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + 0 := by
    intro v hv
    simpa only [Nat.add_zero] using hbal v hv
  have hreg := c3_isRegFinset_union_of_balancer G S T 0 r hdisj hTreg hTS hbal0
  rw [Nat.add_zero] at hreg
  exact ⟨hreg, Finset.card_union_of_disjoint hdisj⟩

lemma c3_isRegFinset_union_of_clique_balancer {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (r : ℕ)
    (hdisj : Disjoint S T)
    (hT : G.IsClique (T : Set V))
    (hTS : ∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + (T.card - 1)) :
    c2_IsRegFinset G (S ∪ T) (r + (T.card - 1)) ∧ (S ∪ T).card = S.card + T.card := by
  have hTreg : c2_IsRegFinset G T (T.card - 1) := c2_isRegFinset_of_isClique G T hT
  exact ⟨c3_isRegFinset_union_of_balancer G S T (T.card - 1) r hdisj hTreg hTS hbal,
    Finset.card_union_of_disjoint hdisj⟩

lemma c3_balancer_indep_divisibility {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (r : ℕ)
    (hTS : ∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r)
    (hcard : T.card ≤ S.card) :
    (∑ v ∈ S, (S.filter (fun u => G.Adj v u)).card) = (S.card - T.card) * r := by
  have hbal0 : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + 0 := by
    intro v hv
    simpa only [Nat.add_zero] using hbal v hv
  have hsum := c3_balancer_degree_sum_eq G S T 0 r hTS hbal0
  rw [Nat.add_zero] at hsum
  have hmul : (S.card - T.card) * r + T.card * r = S.card * r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hcard]
  omega

lemma c3_balancer_subset_cut_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T A : Finset V) (dT r : ℕ)
    (hAS : A ⊆ S)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + dT) :
    ∑ v ∈ A, (r + dT - (S.filter (fun u => G.Adj v u)).card) =
      ∑ w ∈ T, (A.filter (fun u => G.Adj w u)).card := by
  have h1 :
      ∑ v ∈ A, (r + dT - (S.filter (fun u => G.Adj v u)).card) =
        ∑ v ∈ A, (T.filter (fun u => G.Adj v u)).card := by
    refine Finset.sum_congr rfl ?_
    intro v hv
    have hb := hbal v (hAS hv)
    omega
  rw [h1]
  trans (∑ v ∈ A, ∑ w ∈ T, if G.Adj v w then 1 else 0)
  · refine Finset.sum_congr rfl ?_
    intro v _
    rw [Finset.card_filter]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl ?_
    intro v _
    simp only [G.adj_comm]

lemma c3_balancer_twin_deg_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (dT r : ℕ) (u v : V)
    (hu : u ∈ S) (hv : v ∈ S)
    (hbal : ∀ x ∈ S, (S.filter (fun y => G.Adj x y)).card +
      (T.filter (fun y => G.Adj x y)).card = r + dT)
    (htwin : ∀ w ∈ T, G.Adj w u ↔ G.Adj w v) :
    (S.filter (fun y => G.Adj u y)).card = (S.filter (fun y => G.Adj v y)).card := by
  have hbu := hbal u hu
  have hbv := hbal v hv
  have hT_eq : (T.filter (fun y => G.Adj u y)).card = (T.filter (fun y => G.Adj v y)).card := by
    congr 1
    refine Finset.filter_congr ?_
    intro w hw
    rw [G.adj_comm, G.adj_comm v w]
    exact htwin w hw
  omega

lemma c3_balancer_mod_obstruction {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T A : Finset V) (dT r m : ℕ)
    (hAS : A ⊆ S)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + dT)
    (hmod : ∀ w ∈ T, m ∣ (A.filter (fun u => G.Adj w u)).card) :
    m ∣ ∑ v ∈ A, (r + dT - (S.filter (fun u => G.Adj v u)).card) := by
  rw [c3_balancer_subset_cut_eq G S T A dT r hAS hbal]
  exact Finset.dvd_sum hmod

lemma c3_sum_deg_cut_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S U : Finset V) :
    ∑ v ∈ S, (U.filter (fun u => G.Adj v u)).card =
      ∑ w ∈ U, (S.filter (fun u => G.Adj w u)).card := by
  trans (∑ v ∈ S, ∑ w ∈ U, if G.Adj v w then 1 else 0)
  · refine Finset.sum_congr rfl ?_
    intro v _
    rw [Finset.card_filter]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl ?_
    intro v _
    simp only [G.adj_comm]

lemma c3_core_deg_spread_le_balancer_card {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (dT r : ℕ)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + dT) :
    ∀ u ∈ S, ∀ v ∈ S,
      (S.filter (fun x => G.Adj u x)).card ≤ (S.filter (fun x => G.Adj v x)).card + T.card := by
  intro u hu v hv
  have hbu := c3_balancer_deg_bounds G S T dT r hbal u hu
  have hbv := c3_balancer_deg_bounds G S T dT r hbal v hv
  omega

lemma c3_exists_regFinset_of_deficit_hit {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (dT r : ℕ)
    (hdisj : Disjoint S T)
    (hT : c2_IsRegFinset G T dT)
    (hTS : ∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r)
    (hle : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ r + dT)
    (hdef : ∀ v ∈ S,
      (T.filter (fun u => G.Adj v u)).card = r + dT - (S.filter (fun u => G.Adj v u)).card) :
    c2_IsRegFinset G (S ∪ T) (r + dT) ∧ (S ∪ T).card = S.card + T.card := by
  have hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + dT := by
    intro v hv
    have h1 := hle v hv
    have h2 := hdef v hv
    omega
  exact ⟨c3_isRegFinset_union_of_balancer G S T dT r hdisj hT hTS hbal,
    Finset.card_union_of_disjoint hdisj⟩

lemma c3_card_filter_add_not {V : Type*} [DecidableEq V] (A : Finset V) (p : V → Prop)
    [DecidablePred p] :
    (A.filter p).card + (A.filter (fun u => ¬ p u)).card = A.card := by
  have hdisj : Disjoint (A.filter p) (A.filter (fun u => ¬ p u)) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu1 hu2
    exact (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu1).2
  have hunion : A.filter p ∪ A.filter (fun u => ¬ p u) = A := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p u <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma c3_balancer_compl {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (S T : Finset V) (dT r : ℕ)
    (hdisj : Disjoint S T)
    (hTne : T.Nonempty)
    (hT : c2_IsRegFinset G T dT)
    (hTS : ∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r)
    (hbal : ∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
      (T.filter (fun u => G.Adj v u)).card = r + dT) :
    c2_IsRegFinset Gᶜ T (T.card - 1 - dT) ∧
    (∀ w ∈ T, (S.filter (fun u => Gᶜ.Adj w u)).card = S.card - r) ∧
    (∀ v ∈ S, (S.filter (fun u => Gᶜ.Adj v u)).card +
      (T.filter (fun u => Gᶜ.Adj v u)).card = (S.card - r) + (T.card - 1 - dT)) := by
  have hdisj_compl : ∀ (A B : Finset V) (x : V), Disjoint A B → x ∈ B →
      (A.filter (fun u => G.Adj x u)).card + (A.filter (fun u => Gᶜ.Adj x u)).card = A.card := by
    intro A B x hAB hxB
    have heq : A.filter (fun u => Gᶜ.Adj x u) = A.filter (fun u => ¬ G.Adj x u) := by
      refine Finset.filter_congr ?_
      intro u huA
      have hne : x ≠ u := by
        intro hxu
        subst hxu
        exact Finset.disjoint_left.mp hAB huA hxB
      simp only [SimpleGraph.compl_adj, hne, ne_eq, not_false_eq_true, true_and]
    rw [heq]
    exact c3_card_filter_add_not A (fun u => G.Adj x u)
  have hself_compl : ∀ (A : Finset V) (x : V), x ∈ A →
      (A.filter (fun u => G.Adj x u)).card + (A.filter (fun u => Gᶜ.Adj x u)).card = A.card - 1 := by
    intro A x hxA
    have h1 : A.filter (fun u => G.Adj x u) = (A.erase x).filter (fun u => G.Adj x u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨huA, hadj⟩
        exact ⟨⟨fun hux => G.loopless.irrefl x (hux ▸ hadj), huA⟩, hadj⟩
      · intro ⟨⟨_, huA⟩, hadj⟩
        exact ⟨huA, hadj⟩
    have h2 : A.filter (fun u => Gᶜ.Adj x u) = (A.erase x).filter (fun u => ¬ G.Adj x u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
      constructor
      · intro ⟨huA, hne, hnadj⟩
        exact ⟨⟨hne.symm, huA⟩, hnadj⟩
      · intro ⟨⟨hne, huA⟩, hnadj⟩
        exact ⟨huA, hne.symm, hnadj⟩
    rw [h1, h2, c3_card_filter_add_not (A.erase x) (fun u => G.Adj x u),
      Finset.card_erase_of_mem hxA]
  obtain ⟨w0, hw0⟩ := hTne
  have hr_le : r ≤ S.card := by
    rw [← hTS w0 hw0]
    exact Finset.card_filter_le S _
  have hTcard_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨w0, hw0⟩
  have hdT_le : dT ≤ T.card - 1 := by
    have hsub : T.filter (fun u => G.Adj w0 u) ⊆ T.erase w0 := by
      intro u hu
      have ⟨huT, hadj⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl w0 (h ▸ hadj), huT⟩
    have hle := Finset.card_le_card hsub
    rw [hT w0 hw0, Finset.card_erase_of_mem hw0] at hle
    exact hle
  refine ⟨c2_isRegFinset_compl G T dT hT, ?_, ?_⟩
  · intro w hw
    have hsum := hdisj_compl S T w hdisj hw
    have hdeg := hTS w hw
    omega
  · intro v hv
    have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
    have hSsum := hself_compl S v hv
    have hTsum := hdisj_compl T S v hdisj.symm hv
    have hbv := hbal v hv
    omega

lemma c3_variance_or_large_deg_fiber {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S U : Finset V) (c D : ℕ) :
    ((D + 1 : ℤ) ^ 2) * (U.card : ℤ) <
      2 * ∑ w ∈ U, (((S.filter (fun u => G.Adj w u)).card : ℤ) - (c : ℤ)) ^ 2 ∨
    ∃ r ∈ Finset.Icc (c - D) (c + D),
      U.card ≤ 2 * (2 * D + 1) *
        (U.filter (fun w => (S.filter (fun u => G.Adj w u)).card = r)).card := by
  let f : V → ℕ := fun w => (S.filter (fun u => G.Adj w u)).card
  by_cases hvar : ((D + 1 : ℤ) ^ 2) * (U.card : ℤ) <
      2 * ∑ w ∈ U, ((f w : ℤ) - (c : ℤ)) ^ 2
  · exact Or.inl hvar
  · right
    have hle_var : 2 * ∑ w ∈ U, ((f w : ℤ) - (c : ℤ)) ^ 2 ≤
        ((D + 1 : ℤ) ^ 2) * (U.card : ℤ) := not_lt.mp hvar
    let U_win : Finset V := U.filter (fun w => c - D ≤ f w ∧ f w ≤ c + D)
    let U_bad : Finset V := U.filter (fun w => ¬ (c - D ≤ f w ∧ f w ≤ c + D))
    have hstep : ∀ w ∈ U_bad, ((D + 1 : ℤ) ^ 2) ≤ ((f w : ℤ) - (c : ℤ)) ^ 2 := by
      intro w hw
      have hnot : ¬ (c - D ≤ f w ∧ f w ≤ c + D) := (Finset.mem_filter.mp hw).2
      have hgap : (D : ℤ) + 1 ≤ (c : ℤ) - (f w : ℤ) ∨ (D : ℤ) + 1 ≤ (f w : ℤ) - (c : ℤ) := by
        omega
      rcases hgap with h1 | h2 <;> nlinarith
    have hbad_sum : ((D + 1 : ℤ) ^ 2) * (U_bad.card : ℤ) ≤
        ∑ w ∈ U_bad, ((f w : ℤ) - (c : ℤ)) ^ 2 := by
      calc
        ((D + 1 : ℤ) ^ 2) * (U_bad.card : ℤ) = ∑ _w ∈ U_bad, ((D + 1 : ℤ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ U_bad, ((f w : ℤ) - (c : ℤ)) ^ 2 := Finset.sum_le_sum hstep
    have hsub_sum : ∑ w ∈ U_bad, ((f w : ℤ) - (c : ℤ)) ^ 2 ≤
        ∑ w ∈ U, ((f w : ℤ) - (c : ℤ)) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro w _ _
      exact sq_nonneg _
    have hpos : (0 : ℤ) < ((D + 1 : ℤ) ^ 2) := by positivity
    have hbad_le_int : (2 : ℤ) * (U_bad.card : ℤ) ≤ (U.card : ℤ) := by
      nlinarith
    have hpart : U_win.card + U_bad.card = U.card :=
      c3_card_filter_add_not U (fun w => c - D ≤ f w ∧ f w ≤ c + D)
    have hwin_half : U.card ≤ 2 * U_win.card := by omega
    have hwin_cond : ∀ w ∈ U_win, c - D ≤ f w ∧ f w ≤ c + D := by
      intro w hw
      exact (Finset.mem_filter.mp hw).2
    obtain ⟨r, hr, hfib⟩ :=
      c3_exists_large_const_deg_fiber G S U_win (c - D) (c + D) (by omega) hwin_cond
    refine ⟨r, hr, ?_⟩
    have hsub_fib : (U_win.filter (fun w => f w = r)).card ≤ (U.filter (fun w => f w = r)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hspan : c + D - (c - D) + 1 ≤ 2 * D + 1 := by omega
    have hmul1 : (c + D - (c - D) + 1) * (U_win.filter (fun w => f w = r)).card ≤
        (2 * D + 1) * (U.filter (fun w => f w = r)).card :=
      Nat.mul_le_mul hspan hsub_fib
    have hwin_le : U_win.card ≤ (2 * D + 1) * (U.filter (fun w => f w = r)).card :=
      le_trans hfib hmul1
    have hmul2 : 2 * U_win.card ≤ 2 * ((2 * D + 1) * (U.filter (fun w => f w = r)).card) :=
      Nat.mul_le_mul_left 2 hwin_le
    rw [← Nat.mul_assoc] at hmul2
    exact le_trans hwin_half hmul2

lemma c3_le_F_of_forall_balancer (n k : ℕ) (hk : 1 ≤ k)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ S T : Finset (Fin n), ∃ dT r : ℕ,
        Disjoint S T ∧
        c2_IsRegFinset G T dT ∧
        (∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r) ∧
        (∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
          (T.filter (fun u => G.Adj v u)).card = r + dT) ∧
        k ≤ S.card + T.card) :
    k ≤ Erdos82.F n := by
  refine c2_le_F_of_forall_isRegFinset n k hk ?_
  intro G _
  obtain ⟨S, T, dT, r, hdisj, hT, hTS, hbal, hcard⟩ := h G
  refine ⟨S ∪ T, r + dT, c3_isRegFinset_union_of_balancer G S T dT r hdisj hT hTS hbal, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj]
  exact hcard

lemma c3_sum_deg_sq_eq_sum_codeg {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S U : Finset V) :
    ∑ w ∈ U, (S.filter (fun u => G.Adj w u)).card ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, (U.filter (fun w => G.Adj w u ∧ G.Adj w v)).card := by
  have hsq : ∀ w ∈ U, (S.filter (fun u => G.Adj w u)).card ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj w u ∧ G.Adj w v then 1 else 0 := by
    intro w _
    rw [sq, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hu : G.Adj w u <;> by_cases hv : G.Adj w v <;> simp [hu, hv]
  calc
    ∑ w ∈ U, (S.filter (fun u => G.Adj w u)).card ^ 2
        = ∑ w ∈ U, ∑ u ∈ S, ∑ v ∈ S, if G.Adj w u ∧ G.Adj w v then 1 else 0 :=
      Finset.sum_congr rfl hsq
    _ = ∑ u ∈ S, ∑ w ∈ U, ∑ v ∈ S, if G.Adj w u ∧ G.Adj w v then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ U, if G.Adj w u ∧ G.Adj w v then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro u _
      exact Finset.sum_comm
    _ = ∑ u ∈ S, ∑ v ∈ S, (U.filter (fun w => G.Adj w u ∧ G.Adj w v)).card := by
      refine Finset.sum_congr rfl ?_
      intro u _
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [← Finset.card_filter]

lemma c3_sum_deg_sq_diag_offdiag {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S U : Finset V) :
    ∑ w ∈ U, (S.filter (fun u => G.Adj w u)).card ^ 2 =
      (∑ w ∈ U, (S.filter (fun u => G.Adj w u)).card) +
      ∑ u ∈ S, ∑ v ∈ S.erase u, (U.filter (fun w => G.Adj w u ∧ G.Adj w v)).card := by
  rw [c3_sum_deg_sq_eq_sum_codeg G S U]
  have hsplit : ∀ u ∈ S,
      ∑ v ∈ S, (U.filter (fun w => G.Adj w u ∧ G.Adj w v)).card =
        (U.filter (fun w => G.Adj u w)).card +
        ∑ v ∈ S.erase u, (U.filter (fun w => G.Adj w u ∧ G.Adj w v)).card := by
    intro u hu
    rw [← Finset.add_sum_erase S (fun v => (U.filter (fun w => G.Adj w u ∧ G.Adj w v)).card) hu]
    congr 1
    congr 1
    refine Finset.filter_congr ?_
    intro w _
    simp only [and_self, G.adj_comm]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, c3_sum_deg_cut_eq G S U]

lemma c3_sum_deg_sub_sq_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S U : Finset V) (c : ℕ) :
    ∑ w ∈ U, (((S.filter (fun u => G.Adj w u)).card : ℤ) - (c : ℤ)) ^ 2 =
      (∑ w ∈ U, ((S.filter (fun u => G.Adj w u)).card : ℤ) ^ 2) -
      2 * (c : ℤ) * (∑ w ∈ U, ((S.filter (fun u => G.Adj w u)).card : ℤ)) +
      (U.card : ℤ) * (c : ℤ) ^ 2 := by
  let f : V → ℤ := fun w => ((S.filter (fun u => G.Adj w u)).card : ℤ)
  have hexp : ∀ w ∈ U, (f w - (c : ℤ)) ^ 2 = f w ^ 2 - 2 * (c : ℤ) * f w + (c : ℤ) ^ 2 := by
    intro w _
    ring
  calc
    ∑ w ∈ U, (f w - (c : ℤ)) ^ 2
        = ∑ w ∈ U, (f w ^ 2 - 2 * (c : ℤ) * f w + (c : ℤ) ^ 2) := Finset.sum_congr rfl hexp
    _ = (∑ w ∈ U, f w ^ 2) - (∑ w ∈ U, 2 * (c : ℤ) * f w) + (∑ _w ∈ U, (c : ℤ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ w ∈ U, f w ^ 2) - 2 * (c : ℤ) * (∑ w ∈ U, f w) + (U.card : ℤ) * (c : ℤ) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

lemma c3_exists_large_deg_fiber_of_codeg_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S U : Finset V) (c D : ℕ)
    (hcodeg : 2 * ((∑ w ∈ U, ((S.filter (fun u => G.Adj w u)).card : ℤ)) +
      (∑ u ∈ S, ∑ v ∈ S.erase u, ((U.filter (fun w => G.Adj w u ∧ G.Adj w v)).card : ℤ)) -
      2 * (c : ℤ) * (∑ w ∈ U, ((S.filter (fun u => G.Adj w u)).card : ℤ)) +
      (U.card : ℤ) * (c : ℤ) ^ 2) ≤ ((D + 1 : ℤ) ^ 2) * (U.card : ℤ)) :
    ∃ r ∈ Finset.Icc (c - D) (c + D),
      U.card ≤ 2 * (2 * D + 1) *
        (U.filter (fun w => (S.filter (fun u => G.Adj w u)).card = r)).card := by
  have hdiag : (∑ w ∈ U, ((S.filter (fun u => G.Adj w u)).card : ℤ) ^ 2) =
      (∑ w ∈ U, ((S.filter (fun u => G.Adj w u)).card : ℤ)) +
      ∑ u ∈ S, ∑ v ∈ S.erase u, ((U.filter (fun w => G.Adj w u ∧ G.Adj w v)).card : ℤ) := by
    have hnat := congrArg (fun n : ℕ => (n : ℤ)) (c3_sum_deg_sq_diag_offdiag G S U)
    simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_pow] using hnat
  have hvar_eq : ∑ w ∈ U, (((S.filter (fun u => G.Adj w u)).card : ℤ) - (c : ℤ)) ^ 2 =
      (∑ w ∈ U, ((S.filter (fun u => G.Adj w u)).card : ℤ)) +
      (∑ u ∈ S, ∑ v ∈ S.erase u, ((U.filter (fun w => G.Adj w u ∧ G.Adj w v)).card : ℤ)) -
      2 * (c : ℤ) * (∑ w ∈ U, ((S.filter (fun u => G.Adj w u)).card : ℤ)) +
      (U.card : ℤ) * (c : ℤ) ^ 2 := by
    rw [c3_sum_deg_sub_sq_eq G S U c, hdiag]
  rcases c3_variance_or_large_deg_fiber G S U c D with hlt | hfib
  · rw [hvar_eq] at hlt
    omega
  · exact hfib

lemma c3_le_F_of_forall_indep_balancer (n k : ℕ) (hk : 1 ≤ k)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ S T : Finset (Fin n), ∃ r : ℕ,
        Disjoint S T ∧
        G.IsIndepSet (T : Set (Fin n)) ∧
        (∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r) ∧
        (∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
          (T.filter (fun u => G.Adj v u)).card = r) ∧
        k ≤ S.card + T.card) :
    k ≤ Erdos82.F n := by
  refine c2_le_F_of_forall_isRegFinset n k hk ?_
  intro G _
  obtain ⟨S, T, r, hdisj, hT, hTS, hbal, hcard⟩ := h G
  have hres := c3_isRegFinset_union_of_indep_balancer G S T r hdisj hT hTS hbal
  refine ⟨S ∪ T, r, hres.1, ?_⟩
  rw [hres.2]
  exact hcard

lemma c3_le_F_of_forall_clique_balancer (n k : ℕ) (hk : 1 ≤ k)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ S T : Finset (Fin n), ∃ r : ℕ,
        Disjoint S T ∧
        G.IsClique (T : Set (Fin n)) ∧
        (∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r) ∧
        (∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card +
          (T.filter (fun u => G.Adj v u)).card = r + (T.card - 1)) ∧
        k ≤ S.card + T.card) :
    k ≤ Erdos82.F n := by
  refine c2_le_F_of_forall_isRegFinset n k hk ?_
  intro G _
  obtain ⟨S, T, r, hdisj, hT, hTS, hbal, hcard⟩ := h G
  have hres := c3_isRegFinset_union_of_clique_balancer G S T r hdisj hT hTS hbal
  refine ⟨S ∪ T, r + (T.card - 1), hres.1, ?_⟩
  rw [hres.2]
  exact hcard

lemma c3_le_F_of_forall_deficit_hit (n k : ℕ) (hk : 1 ≤ k)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ S T : Finset (Fin n), ∃ dT r : ℕ,
        Disjoint S T ∧
        c2_IsRegFinset G T dT ∧
        (∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r) ∧
        (∀ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ r + dT) ∧
        (∀ v ∈ S,
          (T.filter (fun u => G.Adj v u)).card = r + dT - (S.filter (fun u => G.Adj v u)).card) ∧
        k ≤ S.card + T.card) :
    k ≤ Erdos82.F n := by
  refine c2_le_F_of_forall_isRegFinset n k hk ?_
  intro G _
  obtain ⟨S, T, dT, r, hdisj, hT, hTS, hle, hdef, hcard⟩ := h G
  have hres := c3_exists_regFinset_of_deficit_hit G S T dT r hdisj hT hTS hle hdef
  refine ⟨S ∪ T, r + dT, hres.1, ?_⟩
  rw [hres.2]
  exact hcard

lemma c4_probe_target_type
    (h : Filter.Tendsto (fun n => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop) :
    Erdos82.Target := h

def c4_IsRamseyBounded {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) : Prop :=
  (∀ S : Finset (Fin n), G.IsClique (S : Set (Fin n)) → S.card < L) ∧
  (∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) → S.card < L)

lemma c4_le_F_of_ramsey_bounded (n k : ℕ) (hk : 1 ≤ k)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], c4_IsRamseyBounded G k →
      ∃ S : Finset (Fin n), ∃ d : ℕ, c2_IsRegFinset G S d ∧ k ≤ S.card) :
    k ≤ Erdos82.F n := by
  apply c2_le_F_of_forall_isRegFinset n k hk
  intro G _
  by_cases hcl : ∃ S : Finset (Fin n), G.IsClique (S : Set (Fin n)) ∧ k ≤ S.card
  · rcases hcl with ⟨S, hScl, hScard⟩
    exact ⟨S, S.card - 1, c2_isRegFinset_of_isClique G S hScl, hScard⟩
  · by_cases hind : ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧ k ≤ S.card
    · rcases hind with ⟨S, hSind, hScard⟩
      exact ⟨S, 0, c2_isRegFinset_of_isIndepSet G S hSind, hScard⟩
    · apply h G
      refine ⟨?_, ?_⟩
      · intro S hScl
        by_contra hge
        exact hcl ⟨S, hScl, Nat.le_of_not_lt hge⟩
      · intro S hSind
        by_contra hge
        exact hind ⟨S, hSind, Nat.le_of_not_lt hge⟩

lemma c4_target_of_ramsey_nat_log
    (h_gap : ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        c4_IsRamseyBounded G (M * Nat.log 2 n) →
        ∃ S : Finset (Fin n), ∃ d : ℕ,
          c2_IsRegFinset G S d ∧ M * Nat.log 2 n ≤ S.card) :
    Filter.Tendsto (fun n => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let M : ℕ := 2 * (Nat.ceil (max B 0) + 1)
  have hM1 : 1 ≤ M := by omega
  obtain ⟨N₀, hN₀⟩ := h_gap M hM1
  refine ⟨max N₀ 4, fun n hn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hlog2_ge : 2 ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  have hk1 : 1 ≤ M * Nat.log 2 n := by nlinarith
  have hF : M * Nat.log 2 n ≤ Erdos82.F n :=
    c4_le_F_of_ramsey_bounded n (M * Nat.log 2 n) hk1 (hN₀ n hnN₀)
  have hF_real : (M : ℝ) * (Nat.log 2 n : ℝ) ≤ (Erdos82.F n : ℝ) := by
    exact_mod_cast hF
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hn_lt_pow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hlog_lt : Real.log (n : ℝ) < 2 * (Nat.log 2 n : ℝ) := by
    have h1 : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_lt_log hn_pos hn_lt_pow
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hnat_ge : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 n)
    push_cast at h1
    nlinarith
  have hB_le : B ≤ max B 0 := le_max_left B 0
  have hmax_nonneg : 0 ≤ max B 0 := le_max_right B 0
  have hceil : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
  have hM_ge : 2 * max B 0 ≤ (M : ℝ) := by
    dsimp only [M]
    push_cast
    linarith
  rw [le_div_iff₀ hlog_pos]
  have h1 : B * Real.log (n : ℝ) ≤ max B 0 * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hB_le hlog_pos.le
  have h2 : max B 0 * Real.log (n : ℝ) ≤ max B 0 * (2 * (Nat.log 2 n : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_lt.le hmax_nonneg
  have h3 : max B 0 * (2 * (Nat.log 2 n : ℝ)) ≤ (M : ℝ) * (Nat.log 2 n : ℝ) := by
    have hnat_nonneg : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

def c4_deficitPot {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (dT r : ℕ) : ℤ :=
  ∑ v ∈ S, (((S.filter (fun u => G.Adj v u)).card +
             (T.filter (fun u => G.Adj v u)).card : ℤ) - ((r + dT : ℕ) : ℤ)) ^ 2

lemma c4_deficitPot_nonneg {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (dT r : ℕ) :
    0 ≤ c4_deficitPot G S T dT r := by
  unfold c4_deficitPot
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma c4_isRegFinset_of_deficitPot_zero {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (dT r : ℕ)
    (hdisj : Disjoint S T) (hT : c2_IsRegFinset G T dT)
    (hTS : ∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r)
    (hzero : c4_deficitPot G S T dT r = 0) :
    c2_IsRegFinset G (S ∪ T) (r + dT) := by
  apply c3_isRegFinset_union_of_balancer G S T dT r hdisj hT hTS
  intro v hv
  have hall : ∀ x ∈ S,
      (((S.filter (fun u => G.Adj x u)).card +
        (T.filter (fun u => G.Adj x u)).card : ℤ) - ((r + dT : ℕ) : ℤ)) ^ 2 = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp hzero
  have hvsq := hall v hv
  have hveq := sq_eq_zero_iff.mp hvsq
  omega

lemma c4_twin_swap_preserves_and_diff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (dT r : ℕ) (w w' : V)
    (hdisj : Disjoint S T) (hT : c2_IsRegFinset G T dT)
    (hTS : ∀ u ∈ T, (S.filter (fun x => G.Adj u x)).card = r)
    (hw : w ∈ T) (hw'S : w' ∉ S) (hw'T : w' ∉ T)
    (hw'r : (S.filter (fun x => G.Adj w' x)).card = r)
    (htwin : ∀ u ∈ T.erase w, G.Adj w' u ↔ G.Adj w u) :
    let T' := insert w' (T.erase w)
    Disjoint S T' ∧ T'.card = T.card ∧ c2_IsRegFinset G T' dT ∧
    (∀ u ∈ T', (S.filter (fun x => G.Adj u x)).card = r) ∧
    c4_deficitPot G S T' dT r - c4_deficitPot G S T dT r =
      ∑ v ∈ S, (2 * (((S.filter (fun u => G.Adj v u)).card +
                      (T.filter (fun u => G.Adj v u)).card : ℤ) - ((r + dT : ℕ) : ℤ)) *
                ((if G.Adj v w' then (1 : ℤ) else 0) - (if G.Adj v w then 1 else 0)) +
                ((if G.Adj v w' then (1 : ℤ) else 0) - (if G.Adj v w then 1 else 0)) ^ 2) := by
  dsimp only
  have hw'not : w' ∉ T.erase w := fun h => hw'T (Finset.mem_of_mem_erase h)
  have hwnot : w ∉ T.erase w := Finset.notMem_erase w T
  have hTins : insert w (T.erase w) = T := Finset.insert_erase hw
  have hdisj' : Disjoint S (insert w' (T.erase w)) :=
    Finset.disjoint_insert_right.mpr ⟨hw'S, hdisj.mono_right (Finset.erase_subset w T)⟩
  have hcard' : (insert w' (T.erase w)).card = T.card := by
    rw [Finset.card_insert_of_notMem hw'not, Finset.card_erase_add_one hw]
  have hreg' : c2_IsRegFinset G (insert w' (T.erase w)) dT := by
    intro u hu
    rcases Finset.mem_insert.mp hu with huw | hu'
    · rw [huw]
      have hfil1 :
          (insert w' (T.erase w)).filter (fun x => G.Adj w' x) =
            (T.erase w).filter (fun x => G.Adj w' x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hadj⟩
          · exact absurd rfl (G.ne_of_adj hadj)
          · exact ⟨hx, hadj⟩
        · rintro ⟨hx, hadj⟩
          exact ⟨Or.inr hx, hadj⟩
      have hfil2 :
          (T.erase w).filter (fun x => G.Adj w' x) =
            (T.erase w).filter (fun x => G.Adj w x) :=
        Finset.filter_congr (fun x hx => htwin x hx)
      have hfil3 :
          T.filter (fun x => G.Adj w x) = (T.erase w).filter (fun x => G.Adj w x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxT, hadj⟩
          exact ⟨⟨(G.ne_of_adj hadj).symm, hxT⟩, hadj⟩
        · rintro ⟨⟨_, hxT⟩, hadj⟩
          exact ⟨hxT, hadj⟩
      rw [hfil1, hfil2, ← hfil3]
      exact hT w hw
    · have hadj_eq : G.Adj u w' ↔ G.Adj u w := by
        rw [G.adj_comm, htwin u hu', G.adj_comm]
      have hc1 :
          ((insert w' (T.erase w)).filter (fun x => G.Adj u x)).card =
            ((T.erase w).filter (fun x => G.Adj u x)).card + (if G.Adj u w' then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (fun hm => hw'not (Finset.mem_filter.mp hm).1)]
        · omega
      have hc2 :
          (T.filter (fun x => G.Adj u x)).card =
            ((T.erase w).filter (fun x => G.Adj u x)).card + (if G.Adj u w then 1 else 0) := by
        conv_lhs => rw [← hTins]
        rw [Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (fun hm => hwnot (Finset.mem_filter.mp hm).1)]
        · omega
      rw [hc1, ← hT u (Finset.mem_of_mem_erase hu'), hc2]
      by_cases huw : G.Adj u w
      · have huw' : G.Adj u w' := hadj_eq.mpr huw
        simp only [huw, huw', ↓reduceIte]
      · have huw' : ¬ G.Adj u w' := fun ha => huw (hadj_eq.mp ha)
        simp only [huw, huw', ↓reduceIte]
  have hTS' : ∀ u ∈ insert w' (T.erase w), (S.filter (fun x => G.Adj u x)).card = r := by
    intro u hu
    rcases Finset.mem_insert.mp hu with huw | hu'
    · rw [huw]
      exact hw'r
    · exact hTS u (Finset.mem_of_mem_erase hu')
  refine ⟨hdisj', hcard', hreg', hTS', ?_⟩
  unfold c4_deficitPot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hc1 :
      ((insert w' (T.erase w)).filter (fun x => G.Adj v x)).card =
        ((T.erase w).filter (fun x => G.Adj v x)).card + (if G.Adj v w' then 1 else 0) := by
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hw'not (Finset.mem_filter.mp hm).1)]
    · omega
  have hc2 :
      (T.filter (fun x => G.Adj v x)).card =
        ((T.erase w).filter (fun x => G.Adj v x)).card + (if G.Adj v w then 1 else 0) := by
    conv_lhs => rw [← hTins]
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hwnot (Finset.mem_filter.mp hm).1)]
    · omega
  have hdeg_z :
      (((insert w' (T.erase w)).filter (fun x => G.Adj v x)).card : ℤ) =
        ((T.filter (fun x => G.Adj v x)).card : ℤ) +
          ((if G.Adj v w' then (1 : ℤ) else 0) - (if G.Adj v w then 1 else 0)) := by
    split_ifs at hc1 hc2 ⊢ <;> omega
  rw [hdeg_z]
  ring

lemma c4_exists_twin_swap_strict_descent {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T W : Finset V) (dT r : ℕ) (w : V)
    (hdisj : Disjoint S T) (hT : c2_IsRegFinset G T dT)
    (hTS : ∀ u ∈ T, (S.filter (fun x => G.Adj u x)).card = r)
    (hw : w ∈ T) (_hWne : W.Nonempty) (hWdisjS : Disjoint S W) (hWdisjT : Disjoint T W)
    (hWr : ∀ w' ∈ W, (S.filter (fun x => G.Adj w' x)).card = r)
    (hWtwin : ∀ w' ∈ W, ∀ u ∈ T.erase w, G.Adj w' u ↔ G.Adj w u)
    (hneg : ∑ v ∈ S,
      (2 * (((S.filter (fun u => G.Adj v u)).card +
             (T.filter (fun u => G.Adj v u)).card : ℤ) - ((r + dT : ℕ) : ℤ)) *
         (((W.filter (fun w' => G.Adj v w')).card : ℤ) -
          (if G.Adj v w then (W.card : ℤ) else 0)) +
       (if G.Adj v w then ((W.card : ℤ) - (W.filter (fun w' => G.Adj v w')).card)
        else ((W.filter (fun w' => G.Adj v w')).card : ℤ))) < 0) :
    ∃ w' ∈ W, c4_deficitPot G S (insert w' (T.erase w)) dT r < c4_deficitPot G S T dT r := by
  have hsum_eq :
      ∑ w' ∈ W, (c4_deficitPot G S (insert w' (T.erase w)) dT r - c4_deficitPot G S T dT r) =
      ∑ v ∈ S,
        (2 * (((S.filter (fun u => G.Adj v u)).card +
               (T.filter (fun u => G.Adj v u)).card : ℤ) - ((r + dT : ℕ) : ℤ)) *
           (((W.filter (fun w' => G.Adj v w')).card : ℤ) -
            (if G.Adj v w then (W.card : ℤ) else 0)) +
         (if G.Adj v w then ((W.card : ℤ) - (W.filter (fun w' => G.Adj v w')).card)
          else ((W.filter (fun w' => G.Adj v w')).card : ℤ))) := by
    have hpt : ∀ w' ∈ W,
        c4_deficitPot G S (insert w' (T.erase w)) dT r - c4_deficitPot G S T dT r =
        ∑ v ∈ S, (2 * (((S.filter (fun u => G.Adj v u)).card +
                        (T.filter (fun u => G.Adj v u)).card : ℤ) - ((r + dT : ℕ) : ℤ)) *
                  ((if G.Adj v w' then (1 : ℤ) else 0) - (if G.Adj v w then 1 else 0)) +
                  ((if G.Adj v w' then (1 : ℤ) else 0) - (if G.Adj v w then 1 else 0)) ^ 2) := by
      intro w' hw'
      have hw'S : w' ∉ S := Finset.disjoint_right.mp hWdisjS hw'
      have hw'T : w' ∉ T := Finset.disjoint_right.mp hWdisjT hw'
      exact (c4_twin_swap_preserves_and_diff G S T dT r w w' hdisj hT hTS hw hw'S hw'T
        (hWr w' hw') (hWtwin w' hw')).2.2.2.2
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_add_distrib]
    have h1 :
        ∑ w' ∈ W,
          2 * (((S.filter (fun u => G.Adj v u)).card +
                (T.filter (fun u => G.Adj v u)).card : ℤ) - ((r + dT : ℕ) : ℤ)) *
            ((if G.Adj v w' then (1 : ℤ) else 0) - (if G.Adj v w then 1 else 0)) =
        2 * (((S.filter (fun u => G.Adj v u)).card +
              (T.filter (fun u => G.Adj v u)).card : ℤ) - ((r + dT : ℕ) : ℤ)) *
          (((W.filter (fun w' => G.Adj v w')).card : ℤ) -
           (if G.Adj v w then (W.card : ℤ) else 0)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
      split_ifs <;> ring
    have h2 :
        ∑ w' ∈ W, ((if G.Adj v w' then (1 : ℤ) else 0) - (if G.Adj v w then 1 else 0)) ^ 2 =
        if G.Adj v w then ((W.card : ℤ) - (W.filter (fun w' => G.Adj v w')).card)
        else ((W.filter (fun w' => G.Adj v w')).card : ℤ) := by
      by_cases hvw : G.Adj v w
      · simp only [hvw, ↓reduceIte]
        have hterm : ∀ w' ∈ W,
            ((if G.Adj v w' then (1 : ℤ) else 0) - 1) ^ 2 =
              1 - (if G.Adj v w' then (1 : ℤ) else 0) := by
          intro w' _
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.sum_boole, nsmul_eq_mul, mul_one]
      · simp only [hvw, ↓reduceIte]
        have hterm : ∀ w' ∈ W,
            ((if G.Adj v w' then (1 : ℤ) else 0) - 0) ^ 2 =
              (if G.Adj v w' then (1 : ℤ) else 0) := by
          intro w' _
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    rw [h1, h2]
  have hsum_lt :
      ∑ w' ∈ W, c4_deficitPot G S (insert w' (T.erase w)) dT r <
      ∑ _w' ∈ W, c4_deficitPot G S T dT r := by
    rw [Finset.sum_sub_distrib] at hsum_eq
    linarith
  exact Finset.exists_lt_of_sum_lt hsum_lt

lemma c4_exists_twin_swap_local_min {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T₀ : Finset V) (dT r : ℕ)
    (hdisj₀ : Disjoint S T₀) (hT₀ : c2_IsRegFinset G T₀ dT)
    (hTS₀ : ∀ u ∈ T₀, (S.filter (fun x => G.Adj u x)).card = r) :
    ∃ T : Finset V,
      Disjoint S T ∧ T.card = T₀.card ∧ c2_IsRegFinset G T dT ∧
      (∀ u ∈ T, (S.filter (fun x => G.Adj u x)).card = r) ∧
      c4_deficitPot G S T dT r ≤ c4_deficitPot G S T₀ dT r ∧
      (∀ w ∈ T, ∀ w' : V, w' ∉ S → w' ∉ T →
        (S.filter (fun x => G.Adj w' x)).card = r →
        (∀ u ∈ T.erase w, G.Adj w' u ↔ G.Adj w u) →
        c4_deficitPot G S T dT r ≤ c4_deficitPot G S (insert w' (T.erase w)) dT r) := by
  suffices h : ∀ k : ℕ, ∀ T : Finset V,
      (c4_deficitPot G S T dT r).toNat = k →
      Disjoint S T → c2_IsRegFinset G T dT →
      (∀ u ∈ T, (S.filter (fun x => G.Adj u x)).card = r) →
      ∃ T' : Finset V,
        Disjoint S T' ∧ T'.card = T.card ∧ c2_IsRegFinset G T' dT ∧
        (∀ u ∈ T', (S.filter (fun x => G.Adj u x)).card = r) ∧
        c4_deficitPot G S T' dT r ≤ c4_deficitPot G S T dT r ∧
        (∀ w ∈ T', ∀ w' : V, w' ∉ S → w' ∉ T' →
          (S.filter (fun x => G.Adj w' x)).card = r →
          (∀ u ∈ T'.erase w, G.Adj w' u ↔ G.Adj w u) →
          c4_deficitPot G S T' dT r ≤ c4_deficitPot G S (insert w' (T'.erase w)) dT r) by
    exact h (c4_deficitPot G S T₀ dT r).toNat T₀ rfl hdisj₀ hT₀ hTS₀
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T hk hdisj hT hTS
    by_cases hstep : ∃ w ∈ T, ∃ w' : V, w' ∉ S ∧ w' ∉ T ∧
        (S.filter (fun x => G.Adj w' x)).card = r ∧
        (∀ u ∈ T.erase w, G.Adj w' u ↔ G.Adj w u) ∧
        c4_deficitPot G S (insert w' (T.erase w)) dT r < c4_deficitPot G S T dT r
    · rcases hstep with ⟨w, hw, w', hw'S, hw'T, hw'r, htwin, hlt⟩
      have hswap := c4_twin_swap_preserves_and_diff G S T dT r w w'
        hdisj hT hTS hw hw'S hw'T hw'r htwin
      have hnn1 := c4_deficitPot_nonneg G S (insert w' (T.erase w)) dT r
      have hnn2 := c4_deficitPot_nonneg G S T dT r
      have hlt_nat : (c4_deficitPot G S (insert w' (T.erase w)) dT r).toNat < k := by
        omega
      obtain ⟨T', hdisj', hcard', hreg', hTS', hle', hmin'⟩ :=
        ih _ hlt_nat (insert w' (T.erase w)) rfl hswap.1 hswap.2.2.1 hswap.2.2.2.1
      exact ⟨T', hdisj', hcard'.trans hswap.2.1, hreg', hTS', le_trans hle' hlt.le, hmin'⟩
    · refine ⟨T, hdisj, rfl, hT, hTS, le_rfl, ?_⟩
      intro w hw w' hw'S hw'T hw'r htwin
      by_contra hnot
      exact hstep ⟨w, hw, w', hw'S, hw'T, hw'r, htwin, lt_of_not_ge hnot⟩

def c4_toyRel0 (m : ℕ) (u v : Fin (2 * m + 3)) : Prop :=
  (u.val < m ∧ m ≤ v.val ∧ v.val < 2 * m ∧ ¬ (u.val = 0 ∧ v.val = m)) ∨
  (u.val = 0 ∧ v.val = 1) ∨
  (u.val = 2 * m ∧ m ≤ v.val ∧ v.val < 2 * m) ∨
  (u.val = 2 * m + 1 ∧ v.val < m) ∨
  (u.val = 2 * m + 2 ∧ ((v.val < m ∧ v.val ≠ 1) ∨ v.val = m)) ∨
  (u.val = 2 * m ∧ (v.val = 2 * m + 1 ∨ v.val = 2 * m + 2))

def c4_toyGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 3)) where
  Adj u v := c4_toyRel0 m u v ∨ c4_toyRel0 m v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;>
    · dsimp only [c4_toyRel0] at h
      rcases h with h | h | h | h | h | h <;> omega⟩

lemma c4_toy_adj_vx (m : ℕ) (hm : 2 ≤ m) (u x : Fin (2 * m + 3)) (hu : u.val = 2 * m) :
    (c4_toyGraph m).Adj u x ↔
      (m ≤ x.val ∧ x.val < 2 * m) ∨ x.val = 2 * m + 1 ∨ x.val = 2 * m + 2 := by
  constructor
  · rintro (h | h) <;> dsimp only [c4_toyRel0] at h <;>
      rcases h with h | h | h | h | h | h <;> omega
  · rintro (⟨h1, h2⟩ | h | h)
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hu, h1, h2⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, Or.inl h⟩)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, Or.inr h⟩)))))

lemma c4_toy_adj_vw' (m : ℕ) (hm : 2 ≤ m) (u x : Fin (2 * m + 3)) (hu : u.val = 2 * m + 2) :
    (c4_toyGraph m).Adj u x ↔ (x.val < m ∧ x.val ≠ 1) ∨ x.val = m ∨ x.val = 2 * m := by
  constructor
  · rintro (h | h) <;> dsimp only [c4_toyRel0] at h <;>
      rcases h with h | h | h | h | h | h <;> omega
  · rintro (h | h | h)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, Or.inl h⟩)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, Or.inr h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, Or.inr hu⟩)))))

lemma c4_toy_adj_S (m : ℕ) (u v : Fin (2 * m + 3)) (hu : u.val < 2 * m) (hv : v.val < 2 * m) :
    (c4_toyGraph m).Adj u v ↔
      (u.val < m ∧ m ≤ v.val ∧ ¬ (u.val = 0 ∧ v.val = m)) ∨
      (v.val < m ∧ m ≤ u.val ∧ ¬ (v.val = 0 ∧ u.val = m)) ∨
      (u.val = 0 ∧ v.val = 1) ∨ (v.val = 0 ∧ u.val = 1) := by
  constructor
  · rintro (h | h) <;> dsimp only [c4_toyRel0] at h <;>
      rcases h with h | h | h | h | h | h <;> omega
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl ⟨h1, h2, hv, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, hu, h3⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))

lemma c4_target_of_ramsey_zero_deficitPot
    (h_gap : ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        c4_IsRamseyBounded G (M * Nat.log 2 n) →
        ∃ S T : Finset (Fin n), ∃ dT r : ℕ,
          Disjoint S T ∧ c2_IsRegFinset G T dT ∧
          (∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r) ∧
          c4_deficitPot G S T dT r = 0 ∧
          M * Nat.log 2 n ≤ S.card + T.card) :
    Filter.Tendsto (fun n => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop := by
  apply c4_target_of_ramsey_nat_log
  intro M hM
  obtain ⟨N, hN⟩ := h_gap M hM
  refine ⟨N, fun n hn G _ hR => ?_⟩
  obtain ⟨S, T, dT, r, hdisj, hT, hTS, hzero, hcard⟩ := hN n hn G hR
  refine ⟨S ∪ T, r + dT, c4_isRegFinset_of_deficitPot_zero G S T dT r hdisj hT hTS hzero, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj]
  exact hcard

lemma c4_target_of_ramsey_local_min_strict_descent
    (h_gap : ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n ≥ N,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        c4_IsRamseyBounded G (M * Nat.log 2 n) →
        ∃ S T₀ : Finset (Fin n), ∃ dT r : ℕ,
          Disjoint S T₀ ∧ c2_IsRegFinset G T₀ dT ∧
          (∀ w ∈ T₀, (S.filter (fun u => G.Adj w u)).card = r) ∧
          M * Nat.log 2 n ≤ S.card + T₀.card ∧
          (∀ T : Finset (Fin n),
            Disjoint S T → T.card = T₀.card → c2_IsRegFinset G T dT →
            (∀ w ∈ T, (S.filter (fun u => G.Adj w u)).card = r) →
            0 < c4_deficitPot G S T dT r →
            ∃ w ∈ T, ∃ W : Finset (Fin n),
              W.Nonempty ∧ Disjoint S W ∧ Disjoint T W ∧
              (∀ w' ∈ W, (S.filter (fun x => G.Adj w' x)).card = r) ∧
              (∀ w' ∈ W, ∀ u ∈ T.erase w, G.Adj w' u ↔ G.Adj w u) ∧
              ∑ v ∈ S,
                (2 * (((S.filter (fun u => G.Adj v u)).card +
                       (T.filter (fun u => G.Adj v u)).card : ℤ) - ((r + dT : ℕ) : ℤ)) *
                   (((W.filter (fun w' => G.Adj v w')).card : ℤ) -
                    (if G.Adj v w then (W.card : ℤ) else 0)) +
                 (if G.Adj v w then ((W.card : ℤ) - (W.filter (fun w' => G.Adj v w')).card)
                  else ((W.filter (fun w' => G.Adj v w')).card : ℤ))) < 0)) :
    Filter.Tendsto (fun n => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop := by
  apply c4_target_of_ramsey_zero_deficitPot
  intro M hM
  obtain ⟨N, hN⟩ := h_gap M hM
  refine ⟨N, fun n hn G _ hR => ?_⟩
  obtain ⟨S, T₀, dT, r, hdisj₀, hT₀, hTS₀, hcard₀, hdesc⟩ := hN n hn G hR
  obtain ⟨T, hdisj, hcard, hT, hTS, _, hmin⟩ :=
    c4_exists_twin_swap_local_min G S T₀ dT r hdisj₀ hT₀ hTS₀
  have hzero : c4_deficitPot G S T dT r = 0 := by
    have hnn := c4_deficitPot_nonneg G S T dT r
    by_contra hne
    have hpos : 0 < c4_deficitPot G S T dT r := lt_of_le_of_ne hnn (Ne.symm hne)
    obtain ⟨w, hw, W, hWne, hWdisjS, hWdisjT, hWr, hWtwin, hneg⟩ :=
      hdesc T hdisj hcard hT hTS hpos
    obtain ⟨w', hw'W, hlt⟩ := c4_exists_twin_swap_strict_descent G S T W dT r w
      hdisj hT hTS hw hWne hWdisjS hWdisjT hWr hWtwin hneg
    have hle := hmin w hw w' (Finset.disjoint_right.mp hWdisjS hw'W)
      (Finset.disjoint_right.mp hWdisjT hw'W) (hWr w' hw'W) (hWtwin w' hw'W)
    linarith
  exact ⟨S, T, dT, r, hdisj, hT, hTS, hzero, by omega⟩

lemma c5_exists_deg_profile_fiber {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (q : ℕ)
    (ℱ : Finset (Finset V)) (hcard : ∀ A ∈ ℱ, A.card = q) :
    ∃ ℱ' ⊆ ℱ,
      (∀ A₁ ∈ ℱ', ∀ A₂ ∈ ℱ', ∀ v ∈ S,
        (A₁.filter (fun u => G.Adj v u)).card = (A₂.filter (fun u => G.Adj v u)).card) ∧
      ℱ.card ≤ (q + 1) ^ S.card * ℱ'.card := by
  let f : Finset V → (S → Fin (q + 1)) :=
    fun A v => ⟨min q (A.filter (fun u => G.Adj v.1 u)).card,
      Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  let T : Finset (S → Fin (q + 1)) := Finset.univ
  have hTne : T.Nonempty := ⟨fun _ => ⟨0, Nat.succ_pos q⟩, Finset.mem_univ _⟩
  obtain ⟨y₀, _, hy₀⟩ :=
    Finset.exists_max_image T (fun y => (ℱ.filter (fun A => f A = y)).card) hTne
  refine ⟨ℱ.filter (fun A => f A = y₀), Finset.filter_subset _ _, ?_, ?_⟩
  · intro A₁ hA₁ A₂ hA₂ v hv
    have h1 : A₁ ∈ ℱ := (Finset.mem_filter.mp hA₁).1
    have h2 : A₂ ∈ ℱ := (Finset.mem_filter.mp hA₂).1
    have hf1 : f A₁ = y₀ := (Finset.mem_filter.mp hA₁).2
    have hf2 : f A₂ = y₀ := (Finset.mem_filter.mp hA₂).2
    have heq : (f A₁ ⟨v, hv⟩).val = (f A₂ ⟨v, hv⟩).val := by
      rw [hf1, hf2]
    have hle1 : (A₁.filter (fun u => G.Adj v u)).card ≤ q :=
      (Finset.card_filter_le _ _).trans (hcard A₁ h1).le
    have hle2 : (A₂.filter (fun u => G.Adj v u)).card ≤ q :=
      (Finset.card_filter_le _ _).trans (hcard A₂ h2).le
    simpa [f, Nat.min_eq_right hle1, Nat.min_eq_right hle2] using heq
  · have hTcard : T.card = (q + 1) ^ S.card := by
      simp [T, Fintype.card_fun]
    calc ℱ.card
        = ∑ y ∈ T, (ℱ.filter (fun A => f A = y)).card := by
          exact Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)
      _ ≤ ∑ _y ∈ T, (ℱ.filter (fun A => f A = y₀)).card :=
          Finset.sum_le_sum (fun y hy => hy₀ y hy)
      _ = T.card * (ℱ.filter (fun A => f A = y₀)).card := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ = (q + 1) ^ S.card * (ℱ.filter (fun A => f A = y₀)).card := by
          rw [hTcard]

lemma c5_card_fin_filter_Ico (N a b : ℕ) (hb : b ≤ N) :
    (Finset.univ.filter (fun x : Fin N => a ≤ x.val ∧ x.val < b)).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun (x : Fin N) _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
  · intro x _ y _ hxy
    exact Fin.ext hxy
  · intro m hm
    have h := Finset.mem_Ico.mp hm
    exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

def c5_toyRel0 (k : ℕ) (u v : Fin (4 * k + 6)) : Prop :=
  u.val < v.val ∧ (
    (v.val ≤ 2 * k) ∨
    (2 * k + 1 ≤ u.val ∧ v.val ≤ 4 * k + 1) ∨
    (v.val = 4 * k + 2 ∧ u.val ≤ 2 * k) ∨
    (v.val = 4 * k + 3 ∧ (u.val = 0 ∨ (2 * k + 2 ≤ u.val ∧ u.val ≤ 4 * k + 1))) ∨
    (v.val = 4 * k + 4 ∧ (u.val ≤ k ∨ (2 * k + 2 ≤ u.val ∧ u.val ≤ 3 * k + 1))) ∨
    (v.val = 4 * k + 5 ∧ ((k + 1 ≤ u.val ∧ u.val ≤ 2 * k + 1) ∨ (3 * k + 2 ≤ u.val ∧ u.val ≤ 4 * k + 1)))
  )

def c5_toyGraph (k : ℕ) : SimpleGraph (Fin (4 * k + 6)) where
  Adj u v := c5_toyRel0 k u v ∨ c5_toyRel0 k v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x hx => by rcases hx with h | h <;> exact Nat.lt_irrefl x.val h.1⟩
