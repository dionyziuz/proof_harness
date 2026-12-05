import Mathlib

/-!
# Erdős Problem #159 — `R(C_4, K_n)` Quadratic Ramsey Bound, Near-Extremal Reduction, Reiman Variance & Shearer `f(d)` Infrastructure

Standalone Mathlib-only formalization of **48 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #159**:

> Does there exist a constant $c > 0$ such that $R(C_4, K_n) \ll n^{2 - c}$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Reiman (1958) + Turán Quadratic Ramsey Bound & Near-Extremal Reduction**
   (`c1_reiman_double_count`, `c2_reiman_degree_sum_sq`, `c4_reiman_turan_quadratic_nat`,
   `c4_graphRamsey_le_of_c4Free_indep`, `c3_target_of_near_extremal_indep`):
   proves $R(C_4, K_n) \le O(n^2)$ and reduces the entire open conjecture to the dense
   near-extremal regime $\bar{d} \in [N^{1/2-\delta}, N^{1/2}+1]$.
2. **Reiman Degree-Variance Concentration & Supercritical Pair Coverage**
   (`c5_c4Free_indep_reiman_variance_nat`, `c3_c4Free_near_extremal_structure`).
3. **Shearer `f(d)` Derivative/Tangent Monotonicity & Rook-Grid / Row-Contraction Infrastructure**
   (`c5_shearerF'_nonpos`, `c5_shearerF_tangent`, `c6_shearerF_antitoneOn`,
   `c6_shearer_avg_step_algebra`, `c3_c4Free_two_vertex_grid_rook`,
   `c3_c4Free_grid_col_conflict_indep`).
-/

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos159

def Target : Prop :=
  ∃ (c : ℝ) (_ : 0 < c) (C : ℝ),
    ∀ (n : ℕ), 1 ≤ n →
      (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ) ^ (2 - c)

end Erdos159

set_option linter.unusedVariables false


lemma c1_eventually_subquadratic_imp (f : ℕ → ℝ)
    (h : ∃ (c : ℝ) (_ : 0 < c) (C₀ : ℝ) (N₀ : ℕ),
      ∀ (n : ℕ), N₀ ≤ n → f n ≤ C₀ * (n : ℝ) ^ (2 - c)) :
    ∃ (c : ℝ) (_ : 0 < c) (C : ℝ),
      ∀ (n : ℕ), 1 ≤ n → f n ≤ C * (n : ℝ) ^ (2 - c) := by
  rcases h with ⟨c, hc, C₀, N₀, hN₀⟩
  let c' : ℝ := min c 1
  have hc' : 0 < c' := lt_min hc zero_lt_one
  have hc'_le_c : c' ≤ c := min_le_left c 1
  have hc'_le_one : c' ≤ 1 := min_le_right c 1
  let C : ℝ := max (max C₀ 0) (∑ k ∈ Finset.range N₀, |f k|)
  have hC_nonneg : 0 ≤ C := le_trans (le_max_right C₀ 0) (le_max_left _ _)
  have hC₀_le : C₀ ≤ C := le_trans (le_max_left C₀ 0) (le_max_left _ _)
  have hsum_le : ∑ k ∈ Finset.range N₀, |f k| ≤ C := le_max_right _ _
  refine ⟨c', hc', C, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one hn1
  have hpow_le : (n : ℝ) ^ (2 - c) ≤ (n : ℝ) ^ (2 - c') :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hpow_one : (1 : ℝ) ≤ (n : ℝ) ^ (2 - c') :=
    Real.one_le_rpow hn1 (by linarith)
  by_cases hlt : N₀ ≤ n
  · calc f n
        ≤ C₀ * (n : ℝ) ^ (2 - c) := hN₀ n hlt
      _ ≤ C * (n : ℝ) ^ (2 - c) :=
          mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hn0 (2 - c))
      _ ≤ C * (n : ℝ) ^ (2 - c') :=
          mul_le_mul_of_nonneg_left hpow_le hC_nonneg
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)
    have hfn_le_sum : f n ≤ ∑ k ∈ Finset.range N₀, |f k| :=
      le_trans (le_abs_self (f n))
        (Finset.single_le_sum (fun k _ => abs_nonneg (f k)) hmem)
    calc f n
        ≤ C := le_trans hfn_le_sum hsum_le
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (n : ℝ) ^ (2 - c') := mul_le_mul_of_nonneg_left hpow_one hC_nonneg

lemma c1_target_of_eventually_subquadratic
    (h : ∃ (c : ℝ) (_ : 0 < c) (C₀ : ℝ) (N₀ : ℕ),
      ∀ (n : ℕ), N₀ ≤ n →
        (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ C₀ * (n : ℝ) ^ (2 - c)) :
    Erdos159.Target :=
  c1_eventually_subquadratic_imp
    (fun n => (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
      (SimpleGraph.completeGraph (Fin n)) : ℝ)) h

def c1_C4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

lemma c1_c4Free_common_neighbor_unique {V : Type*} {G : SimpleGraph V}
    (hG : c1_C4Free G) {u v x y : V}
    (huv : u ≠ v) (hux : G.Adj u x) (hvx : G.Adj v x)
    (huy : G.Adj u y) (hvy : G.Adj v y) : x = y := by
  by_contra hxy
  exact hG u x v y
    (G.ne_of_adj hux) huv (G.ne_of_adj huy)
    (G.ne_of_adj hvx.symm) hxy (G.ne_of_adj hvy)
    hux hvx.symm hvy huy.symm

lemma c1_c4Free_neighborhood_neighbor_unique {V : Type*} {G : SimpleGraph V}
    (hG : c1_C4Free G) {v w x y : V}
    (hvw : G.Adj v w) (hvx : G.Adj v x) (hwx : G.Adj w x)
    (hvy : G.Adj v y) (hwy : G.Adj w y) : x = y :=
  c1_c4Free_common_neighbor_unique hG (G.ne_of_adj hvw) hvx hwx hvy hwy

lemma c1_reiman_double_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) :
    ∑ v : V, G.degree v * (G.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  let S : Finset (Σ _ : V, V × V) :=
    Finset.univ.sigma (fun v => (G.neighborFinset v).offDiag)
  have hcardS : S.card = ∑ v : V, G.degree v * (G.degree v - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree,
      Nat.mul_sub_left_distrib, mul_one]
  have hcardU : (Finset.univ : Finset V).offDiag.card =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]
  rw [← hcardS, ← hcardU]
  refine Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe] at hp ⊢
    rw [Finset.mem_sigma] at hp
    rw [Finset.mem_offDiag] at hp ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, hp.2.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
    cases p₁ with
    | mk v₁ q₁ =>
      cases p₂ with
      | mk v₂ q₂ =>
        dsimp only at heq hp₁ hp₂
        subst heq
        rw [Finset.mem_offDiag, SimpleGraph.mem_neighborFinset,
          SimpleGraph.mem_neighborFinset] at hp₁ hp₂
        have hv : v₁ = v₂ :=
          c1_c4Free_common_neighbor_unique hG hp₁.2.2.2
            hp₁.2.1.symm hp₁.2.2.1.symm hp₂.2.1.symm hp₂.2.2.1.symm
        subst hv
        rfl

lemma c2_c4Free_neighborhood_codegree_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v w : V) (hvw : G.Adj v w) :
    (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx hy
  exact c1_c4Free_neighborhood_neighbor_unique hG hvw hx.1 hx.2 hy.1 hy.2

lemma c3_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, f x ^ 2 := by
  have hcast : ((∑ x ∈ s, f x) ^ 2 : ℤ) ≤ ((s.card * ∑ x ∈ s, f x ^ 2 : ℕ) : ℤ) := by
    push_cast
    have hnn : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    have h1 : ∀ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) +
          ∑ y ∈ s, (f y : ℤ) ^ 2 := by
      intro x _
      calc ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2
          = ∑ y ∈ s, ((f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2) := by
              refine Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ _y ∈ s, (f x : ℤ) ^ 2) - (∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ)) +
              (∑ y ∈ s, (f y : ℤ) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) +
              ∑ y ∈ s, (f y : ℤ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ x ∈ s, 2 * (f x : ℤ) * ∑ y ∈ s, (f y : ℤ) =
        2 * (∑ x ∈ s, (f x : ℤ)) * ∑ y ∈ s, (f y : ℤ) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hexp : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        2 * ((s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 - (∑ x ∈ s, (f x : ℤ)) ^ 2) := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h2]
      ring
    linarith
  exact_mod_cast hcast

lemma c2_reiman_degree_sum_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) :
    (∑ v : V, G.degree v) ^ 2 ≤
      Fintype.card V ^ 2 * (Fintype.card V - 1) + Fintype.card V * (∑ v : V, G.degree v) := by
  have hreim := c1_reiman_double_count G hG
  have hsq_split : ∑ v : V, G.degree v ^ 2 =
      (∑ v : V, G.degree v * (G.degree v - 1)) + ∑ v : V, G.degree v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases h : G.degree v with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  have hcs : (∑ v : V, G.degree v) ^ 2 ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := by
    simpa only [Finset.card_univ] using
      c3_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset V) (fun v => G.degree v)
  calc (∑ v : V, G.degree v) ^ 2
      ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := hcs
    _ = Fintype.card V * ((∑ v : V, G.degree v * (G.degree v - 1)) + ∑ v : V, G.degree v) := by
        rw [hsq_split]
    _ ≤ Fintype.card V * (Fintype.card V * (Fintype.card V - 1) + ∑ v : V, G.degree v) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hreim _)
    _ = Fintype.card V ^ 2 * (Fintype.card V - 1) + Fintype.card V * (∑ v : V, G.degree v) := by
        ring

lemma c3_turan_step_algebra {N a T T' k' : ℤ}
    (ha_pos : 0 < a) (ha_le_N : a ≤ N) (hNa_le_T : N * a ≤ T)
    (hT'_le : T' + a ^ 2 ≤ T) (hT'_nonneg : 0 ≤ T') (hk'_nonneg : 0 ≤ k')
    (hI' : (N - a) ^ 2 ≤ k' * T') :
    N ^ 2 ≤ (k' + 1) * T := by
  have hT_pos : 0 < T := by nlinarith
  have hTa2_nonneg : 0 ≤ T - a ^ 2 := by linarith
  have h1 : (N - a) ^ 2 ≤ k' * (T - a ^ 2) := by nlinarith
  have hstep1 : T * (N - a) ^ 2 ≤ k' * T * (T - a ^ 2) := by nlinarith
  by_cases hTa2_zero : T - a ^ 2 = 0
  · have hNa_eq : N = a := by nlinarith
    nlinarith
  · have hTa2_pos : 0 < T - a ^ 2 := lt_of_le_of_ne hTa2_nonneg (Ne.symm hTa2_zero)
    have hident : T * (N - a) ^ 2 + T * (T - a ^ 2) - N ^ 2 * (T - a ^ 2) =
        (T - N * a) ^ 2 := by ring
    have hsq : 0 ≤ (T - N * a) ^ 2 := sq_nonneg (T - N * a)
    have hprod : N ^ 2 * (T - a ^ 2) ≤ (k' + 1) * T * (T - a ^ 2) := by
      have hlin : (k' + 1) * T * (T - a ^ 2) = k' * T * (T - a ^ 2) + T * (T - a ^ 2) := by ring
      linarith
    exact le_of_mul_le_mul_right hprod hTa2_pos

lemma c4_turan_step_nat {N a d D D' N' k' : ℕ}
    (ha : a = d + 1) (hadd : a + N' = N)
    (hD_lb : N * d ≤ D) (hD_diff : D' + a * d ≤ D)
    (hI' : N' ^ 2 ≤ k' * (D' + N')) :
    N ^ 2 ≤ (k' + 1) * (D + N) := by
  have hstep := c3_turan_step_algebra
    (N := (N : ℤ)) (a := (a : ℤ))
    (T := (D : ℤ) + (N : ℤ)) (T' := (D' : ℤ) + (N' : ℤ)) (k' := (k' : ℤ))
    (by omega) (by omega)
    (by
      have h1 : (N : ℤ) * (d : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_lb
      have h2 : (a : ℤ) = (d : ℤ) + 1 := by exact_mod_cast ha
      nlinarith)
    (by
      have h1 : (D' : ℤ) + (a : ℤ) * (d : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_diff
      have h2 : (a : ℤ) + (N' : ℤ) = (N : ℤ) := by exact_mod_cast hadd
      have h3 : (a : ℤ) = (d : ℤ) + 1 := by exact_mod_cast ha
      nlinarith)
    (by positivity) (by positivity)
    (by
      have h1 : (N' : ℤ) = (N : ℤ) - (a : ℤ) := by omega
      rw [← h1]
      exact_mod_cast hI')
  exact_mod_cast hstep

lemma c4_reiman_turan_quadratic_nat {N D m n : ℕ}
    (hn : 1 ≤ n) (hN : n ^ 2 + n - 1 ≤ N)
    (hreim : D ^ 2 ≤ N ^ 2 * (N - 1) + N * D)
    (htur : N ^ 2 ≤ m * (D + N)) :
    n ≤ m := by
  by_contra hlt
  have hmlt : m < n := Nat.lt_of_not_ge hlt
  set k : ℕ := n - 1
  have hk_eq : n = k + 1 := by omega
  have hmk : m ≤ k := by omega
  have hN_lb : k ^ 2 + 3 * k + 1 ≤ N := by
    have hpoly : (k + 1) ^ 2 + (k + 1) = k ^ 2 + 3 * k + 2 := by ring
    rw [hk_eq] at hN
    omega
  have hN_pos : 1 ≤ N := by omega
  by_cases hk0 : k = 0
  · have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at htur
    have : 1 ≤ N ^ 2 := by nlinarith
    omega
  · have hk_pos : 1 ≤ k := by omega
    have htur' : N ^ 2 ≤ k * (D + N) := le_trans htur (Nat.mul_le_mul_right _ hmk)
    have hNz : (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast hN_lb
    have hturz : (N : ℤ) ^ 2 ≤ (k : ℤ) * ((D : ℤ) + (N : ℤ)) := by exact_mod_cast htur'
    have hreimz : (D : ℤ) ^ 2 ≤ (N : ℤ) ^ 2 * ((N : ℤ) - 1) + (N : ℤ) * (D : ℤ) := by
      have h1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      have h2 : (D : ℤ) ^ 2 ≤ (N : ℤ) ^ 2 * ((N - 1 : ℕ) : ℤ) + (N : ℤ) * (D : ℤ) := by
        exact_mod_cast hreim
      rw [h1] at h2
      exact h2
    have hkD_lb : (N : ℤ) ^ 2 - (k : ℤ) * (N : ℤ) ≤ (k : ℤ) * (D : ℤ) := by linarith
    have hreim_k : ((k : ℤ) * (D : ℤ)) * ((k : ℤ) * (D : ℤ) - (k : ℤ) * (N : ℤ)) ≤
        (k : ℤ) ^ 2 * (N : ℤ) ^ 2 * ((N : ℤ) - 1) := by
      have hk2 : (0 : ℤ) ≤ (k : ℤ) ^ 2 := sq_nonneg _
      nlinarith
    have hA_nonneg : (0 : ℤ) ≤ (N : ℤ) ^ 2 - (k : ℤ) * (N : ℤ) := by nlinarith
    have hB_nonneg : (0 : ℤ) ≤ (N : ℤ) ^ 2 - 2 * (k : ℤ) * (N : ℤ) := by nlinarith
    have hprod_le : ((N : ℤ) ^ 2 - (k : ℤ) * (N : ℤ)) * ((N : ℤ) ^ 2 - 2 * (k : ℤ) * (N : ℤ)) ≤
        (k : ℤ) ^ 2 * (N : ℤ) ^ 2 * ((N : ℤ) - 1) := by
      have h1 : ((N : ℤ) ^ 2 - (k : ℤ) * (N : ℤ)) * ((N : ℤ) ^ 2 - 2 * (k : ℤ) * (N : ℤ)) ≤
          ((k : ℤ) * (D : ℤ)) * ((k : ℤ) * (D : ℤ) - (k : ℤ) * (N : ℤ)) := by
        nlinarith
      linarith
    have hdiv : ((N : ℤ) - (k : ℤ)) * ((N : ℤ) - 2 * (k : ℤ)) ≤
        (k : ℤ) ^ 2 * ((N : ℤ) - 1) := by
      have hN2_pos : (0 : ℤ) < (N : ℤ) ^ 2 := by positivity
      have hmul : ((N : ℤ) - (k : ℤ)) * ((N : ℤ) - 2 * (k : ℤ)) * (N : ℤ) ^ 2 ≤
          (k : ℤ) ^ 2 * ((N : ℤ) - 1) * (N : ℤ) ^ 2 := by linarith
      exact le_of_mul_le_mul_right hmul hN2_pos
    set d : ℤ := (N : ℤ) - ((k : ℤ) ^ 2 + 3 * (k : ℤ) + 1)
    have hd : 0 ≤ d := by linarith
    have hN_eq : (N : ℤ) = (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1 + d := by linarith
    rw [hN_eq] at hdiv
    nlinarith

lemma c4_not_c4Contained_imp_c4Free {V : Type*} {G : SimpleGraph V}
    (h : ¬ (SimpleGraph.cycleGraph 4).IsContained G) : c1_C4Free G := by
  intro a b c d hab hac had hbc hbd hcd eab ebc ecd eda
  apply h
  let f : Fin 4 → V := fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij
    all_goals
      first
      | rfl
      | exact (hab hij).elim
      | exact (hac hij).elim
      | exact (had hij).elim
      | exact (hbc hij).elim
      | exact (hbd hij).elim
      | exact (hcd hij).elim
      | exact (hab hij.symm).elim
      | exact (hac hij.symm).elim
      | exact (had hij.symm).elim
      | exact (hbc hij.symm).elim
      | exact (hbd hij.symm).elim
      | exact (hcd hij.symm).elim
  have hrel : ∀ {i j : Fin 4}, (SimpleGraph.cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j hadj
    fin_cases i <;> fin_cases j <;> simp only [SimpleGraph.cycleGraph, f] at hadj ⊢
    all_goals
      first
      | exact eab
      | exact eab.symm
      | exact ebc
      | exact ebc.symm
      | exact ecd
      | exact ecd.symm
      | exact eda
      | exact eda.symm
      | (exfalso; revert hadj; decide)
  exact ⟨⟨⟨f, hrel⟩, hinj⟩⟩

lemma c4_indepSet_imp_complete_contained_compl {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {n : ℕ} (hn : n ≤ I.card) :
    (SimpleGraph.completeGraph (Fin n)).IsContained Gᶜ := by
  let e1 : Fin n ↪ Fin I.card := (Fin.castLEOrderEmb hn).toEmbedding
  let e2 : Fin I.card ≃ {x : V // x ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let f : Fin n → V := fun i => (e2 (e1 i)).1
  have hinj : Function.Injective f := by
    intro i j hij
    exact e1.injective (e2.injective (Subtype.ext hij))
  have hrel : ∀ {i j : Fin n}, (SimpleGraph.completeGraph (Fin n)).Adj i j → Gᶜ.Adj (f i) (f j) := by
    intro i j hij
    have hne : f i ≠ f j := fun h => hij (hinj h)
    rw [SimpleGraph.compl_adj]
    exact ⟨hne, hI (e2 (e1 i)).2 (e2 (e1 j)).2 hne⟩
  exact ⟨⟨⟨f, hrel⟩, hinj⟩⟩

lemma c4_graphRamsey_le_of_c4Free_indep (n N : ℕ)
    (h : ∀ (G : SimpleGraph (Fin N)), c1_C4Free G →
      ∃ I : Finset (Fin N), G.IsIndepSet (I : Set (Fin N)) ∧ n ≤ I.card) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (SimpleGraph.completeGraph (Fin n)) ≤ N := by
  apply Nat.sInf_le
  intro C
  by_cases hC4 : (SimpleGraph.cycleGraph 4).IsContained C
  · exact Or.inl hC4
  · obtain ⟨I, hIind, hIcard⟩ := h C (c4_not_c4Contained_imp_c4Free hC4)
    exact Or.inr (c4_indepSet_imp_complete_contained_compl hIind hIcard)

lemma c4_target_of_c4Free_subquadratic_indep
    (h : ∃ (c : ℝ) (_ : 0 < c) (C₀ : ℝ) (N₀ : ℕ),
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (N : ℕ), C₀ * (n : ℝ) ^ (2 - c) ≤ (N : ℝ) →
          ∀ (G : SimpleGraph (Fin N)), c1_C4Free G →
            ∃ I : Finset (Fin N), G.IsIndepSet (I : Set (Fin N)) ∧ n ≤ I.card) :
    Erdos159.Target := by
  rcases h with ⟨c, hc, C₀, N₀, hmain⟩
  apply c1_target_of_eventually_subquadratic
  let c' : ℝ := min c 1
  have hc' : 0 < c' := lt_min hc zero_lt_one
  refine ⟨c', hc', max C₀ 0 + 1, max N₀ 1, fun n hn => ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one hn1
  have hpow_le : (n : ℝ) ^ (2 - c) ≤ (n : ℝ) ^ (2 - c') :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [min_le_left c 1])
  have hpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (2 - c') :=
    Real.one_le_rpow hn1 (by linarith [min_le_right c 1])
  let x : ℝ := max C₀ 0 * (n : ℝ) ^ (2 - c')
  have hx0 : 0 ≤ x := mul_nonneg (le_max_right C₀ 0) (Real.rpow_nonneg hn0 (2 - c'))
  let N : ℕ := Nat.ceil x
  have hN_ge_x : x ≤ (N : ℝ) := Nat.le_ceil x
  have hN_ge_C0 : C₀ * (n : ℝ) ^ (2 - c) ≤ (N : ℝ) := by
    calc C₀ * (n : ℝ) ^ (2 - c)
        ≤ max C₀ 0 * (n : ℝ) ^ (2 - c) :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg hn0 (2 - c))
      _ ≤ max C₀ 0 * (n : ℝ) ^ (2 - c') :=
          mul_le_mul_of_nonneg_left hpow_le (le_max_right C₀ 0)
      _ ≤ (N : ℝ) := hN_ge_x
  have hram : SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
      (SimpleGraph.completeGraph (Fin n)) ≤ N :=
    c4_graphRamsey_le_of_c4Free_indep n N (hmain n hnN₀ N hN_ge_C0)
  have hramR : (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
      (SimpleGraph.completeGraph (Fin n)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hram
  have hN_lt : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  calc (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (SimpleGraph.completeGraph (Fin n)) : ℝ)
      ≤ (N : ℝ) := hramR
    _ ≤ x + 1 := le_of_lt hN_lt
    _ ≤ max C₀ 0 * (n : ℝ) ^ (2 - c') + (n : ℝ) ^ (2 - c') := by linarith
    _ = (max C₀ 0 + 1) * (n : ℝ) ^ (2 - c') := by ring

lemma c5_log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  rw [Real.log_le_iff_le_exp hx]
  have hy : 0 ≤ x / 2 := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hsum
  nlinarith [sq_nonneg (x - 2)]

lemma c5_three_halves_lt_log_five : (3 : ℝ) / 2 < Real.log 5 := by
  have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp (3 : ℝ) < 25 := by
    have heq : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    nlinarith [sq_nonneg (Real.exp 1)]
  have h25 : (3 : ℝ) < Real.log 25 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h3
  have hlog25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
    have : (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith

noncomputable def c5_shearerF' (x : ℝ) : ℝ := (1 - Real.log (x + 5)) / (5 * (x + 5) ^ 2)

lemma c5_shearerF'_nonpos {x : ℝ} (hx : 0 ≤ x) : c5_shearerF' x ≤ 0 := by
  unfold c5_shearerF'
  have hlog5 : (3 : ℝ) / 2 < Real.log 5 := c5_three_halves_lt_log_five
  have hlog_ge : Real.log 5 ≤ Real.log (x + 5) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hnum : 1 - Real.log (x + 5) ≤ 0 := by linarith
  have hden : 0 ≤ 5 * (x + 5) ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hden

lemma c6_sum_neighbor_deg_eq_sum_deg_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∑ v ∈ U, ∑ w ∈ U ∩ G.neighborFinset v, (U ∩ G.neighborFinset w).card =
      ∑ v ∈ U, (U ∩ G.neighborFinset v).card ^ 2 := by
  have hL : ∀ v ∈ U,
      ∑ w ∈ U ∩ G.neighborFinset v, (U ∩ G.neighborFinset w).card =
        ∑ w ∈ U, if G.Adj v w then (U ∩ G.neighborFinset w).card else 0 := by
    intro v _
    rw [← Finset.sum_filter]
    congr 1
    ext w
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hR : ∑ v ∈ U, (if G.Adj v w then (U ∩ G.neighborFinset w).card else 0) =
      ∑ _v ∈ U ∩ G.neighborFinset w, (U ∩ G.neighborFinset w).card := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hv, hvw⟩ => ⟨hv, hvw.symm⟩, fun ⟨hv, hwv⟩ => ⟨hv, hwv.symm⟩⟩
  rw [hR, Finset.sum_const, smul_eq_mul, sq]

lemma c4_c4Free_delete_closed_nbhd_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v : V) :
    let S : Finset V := Finset.univ \ insert v (G.neighborFinset v)
    (∑ u ∈ S, (S ∩ G.neighborFinset u).card) + 2 * (∑ w ∈ G.neighborFinset v, G.degree w) ≤
      (∑ u : V, G.degree u) + G.degree v := by
  intro S
  let Nv : Finset V := G.neighborFinset v
  let A : Finset V := insert v Nv
  have hv_notin : v ∉ Nv := by
    simp only [Nv, SimpleGraph.mem_neighborFinset]
    exact G.loopless.irrefl v
  have hdisj : Disjoint A S := Finset.disjoint_sdiff
  have hunion : A ∪ S = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hsum_all : ∑ u : V, G.degree u =
      G.degree v + (∑ w ∈ Nv, G.degree w) + ∑ u ∈ S, G.degree u := by
    have h1 : ∑ u ∈ (Finset.univ : Finset V), G.degree u =
        (∑ u ∈ A, G.degree u) + ∑ u ∈ S, G.degree u := by
      rw [← Finset.sum_union hdisj, hunion]
    have h2 : ∑ u ∈ A, G.degree u = G.degree v + ∑ w ∈ Nv, G.degree w :=
      Finset.sum_insert hv_notin
    rw [h1, h2]
  have hdeg_S : ∀ u ∈ S,
      G.degree u = (S ∩ G.neighborFinset u).card + (Nv ∩ G.neighborFinset u).card := by
    intro u hu
    have hu_notA : u ∉ A := (Finset.mem_sdiff.mp hu).2
    have huv : ¬ G.Adj v u := fun hadj =>
      hu_notA (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v u).mpr hadj))
    have hdisj_u : Disjoint (S ∩ G.neighborFinset u) (Nv ∩ G.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxS : x ∈ S := (Finset.mem_inter.mp hx1).1
      have hxNv : x ∈ Nv := (Finset.mem_inter.mp hx2).1
      exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_insert_of_mem hxNv)
    have hunion_u : (S ∩ G.neighborFinset u) ∪ (Nv ∩ G.neighborFinset u) = G.neighborFinset u := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, S, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (⟨_, hxu⟩ | ⟨_, hxu⟩) <;> exact hxu
      · intro hxu
        by_cases hxNv : x ∈ Nv
        · exact Or.inr ⟨hxNv, hxu⟩
        · refine Or.inl ⟨?_, hxu⟩
          rintro (rfl | hxNv')
          · exact huv hxu.symm
          · exact hxNv ((SimpleGraph.mem_neighborFinset G v x).mpr hxNv')
    have hcard_u := Finset.card_union_of_disjoint hdisj_u
    rw [hunion_u, SimpleGraph.card_neighborFinset_eq_degree] at hcard_u
    exact hcard_u
  have hsum_S : ∑ u ∈ S, G.degree u =
      (∑ u ∈ S, (S ∩ G.neighborFinset u).card) + ∑ u ∈ S, (Nv ∩ G.neighborFinset u).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hdeg_S
  have hdouble : ∑ u ∈ S, (Nv ∩ G.neighborFinset u).card =
      ∑ w ∈ Nv, (S ∩ G.neighborFinset w).card := by
    have hL : ∑ u ∈ S, (Nv ∩ G.neighborFinset u).card =
        ∑ u ∈ S, ∑ w ∈ Nv, if G.Adj u w then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext w
      simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    have hR : ∑ w ∈ Nv, (S ∩ G.neighborFinset w).card =
        ∑ w ∈ Nv, ∑ u ∈ S, if G.Adj u w then 1 else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨hu, hwu⟩ => ⟨hu, hwu.symm⟩, fun ⟨hu, huw⟩ => ⟨hu, huw.symm⟩⟩
    rw [hL, hR, Finset.sum_comm]
  have hdeg_Nv : ∀ w ∈ Nv, G.degree w ≤ 2 + (S ∩ G.neighborFinset w).card := by
    intro w hw
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
    have hcodeg : (Nv ∩ G.neighborFinset w).card ≤ 1 :=
      c2_c4Free_neighborhood_codegree_le_one G hG v w hvw
    have hsub : G.neighborFinset w ⊆
        insert v ((Nv ∩ G.neighborFinset w) ∪ (S ∩ G.neighborFinset w)) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        by_cases hxNv : x ∈ Nv
        · exact Or.inl ⟨hxNv, hx⟩
        · refine Or.inr ⟨?_, hx⟩
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ x, ?_⟩
          rw [Finset.mem_insert]
          rintro (rfl | hxNv')
          · exact hxv rfl
          · exact hxNv hxNv'
    have hcard_le : G.degree w ≤
        (insert v ((Nv ∩ G.neighborFinset w) ∪ (S ∩ G.neighborFinset w))).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    have hcard_ins : (insert v ((Nv ∩ G.neighborFinset w) ∪ (S ∩ G.neighborFinset w))).card ≤
        1 + ((Nv ∩ G.neighborFinset w).card + (S ∩ G.neighborFinset w).card) := by
      have h1 := Finset.card_insert_le v ((Nv ∩ G.neighborFinset w) ∪ (S ∩ G.neighborFinset w))
      have h2 := Finset.card_union_le (Nv ∩ G.neighborFinset w) (S ∩ G.neighborFinset w)
      omega
    omega
  have hsum_Nv : ∑ w ∈ Nv, G.degree w ≤
      2 * G.degree v + ∑ w ∈ Nv, (S ∩ G.neighborFinset w).card := by
    calc ∑ w ∈ Nv, G.degree w
        ≤ ∑ w ∈ Nv, (2 + (S ∩ G.neighborFinset w).card) := Finset.sum_le_sum hdeg_Nv
      _ = (∑ _w ∈ Nv, 2) + ∑ w ∈ Nv, (S ∩ G.neighborFinset w).card := Finset.sum_add_distrib
      _ = 2 * G.degree v + ∑ w ∈ Nv, (S ∩ G.neighborFinset w).card := by
          rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
  set D : ℕ := ∑ u : V, G.degree u
  set DS : ℕ := ∑ u ∈ S, (S ∩ G.neighborFinset u).card
  set SNv : ℕ := ∑ w ∈ Nv, G.degree w
  set Sout : ℕ := ∑ u ∈ S, G.degree u
  set ESN : ℕ := ∑ u ∈ S, (Nv ∩ G.neighborFinset u).card
  set ENS : ℕ := ∑ w ∈ Nv, (S ∩ G.neighborFinset w).card
  have h1 : D = G.degree v + SNv + Sout := hsum_all
  have h2 : Sout = DS + ESN := hsum_S
  have h3 : ESN = ENS := hdouble
  have h4 : SNv ≤ 2 * G.degree v + ENS := hsum_Nv
  omega

lemma c2_c4Free_second_nbhd_block_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v : V) :
    let B : V → Finset V := fun w => G.neighborFinset w \ insert v (G.neighborFinset v)
    (∀ w₁ ∈ G.neighborFinset v, ∀ w₂ ∈ G.neighborFinset v, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂)) ∧
    (∀ w ∈ G.neighborFinset v, G.degree w ≤ (B w).card + 2) ∧
    (∀ w₁ ∈ G.neighborFinset v, ∀ w₂ ∈ G.neighborFinset v, ∀ x ∈ B w₁,
      (B w₂ ∩ G.neighborFinset x).card ≤ 1) := by
  intro B
  refine ⟨?_, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hvx : v ≠ x := by
      intro h
      subst h
      exact (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_insert_self v _)
    have hvw₁ : G.Adj v w₁ := (SimpleGraph.mem_neighborFinset G v w₁).mp hw₁
    have hvw₂ : G.Adj v w₂ := (SimpleGraph.mem_neighborFinset G v w₂).mp hw₂
    have hxw₁ : G.Adj x w₁ := ((SimpleGraph.mem_neighborFinset G w₁ x).mp (Finset.mem_sdiff.mp hx₁).1).symm
    have hxw₂ : G.Adj x w₂ := ((SimpleGraph.mem_neighborFinset G w₂ x).mp (Finset.mem_sdiff.mp hx₂).1).symm
    exact hne (c1_c4Free_common_neighbor_unique hG hvx hvw₁ hxw₁ hvw₂ hxw₂)
  · intro w hw
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
    have hcodeg : (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 1 :=
      c2_c4Free_neighborhood_codegree_le_one G hG v w hvw
    have hcov : G.neighborFinset w ⊆ B w ∪ insert v (G.neighborFinset v ∩ G.neighborFinset w) := by
      intro x hx
      by_cases hxN : x ∈ insert v (G.neighborFinset v)
      · apply Finset.mem_union_right
        rcases Finset.mem_insert.mp hxN with rfl | hxNv
        · exact Finset.mem_insert_self x _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxNv, hx⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxN⟩)
    have hcard1 : (G.neighborFinset w).card ≤
        (B w).card + (insert v (G.neighborFinset v ∩ G.neighborFinset w)).card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    have hcard2 : (insert v (G.neighborFinset v ∩ G.neighborFinset w)).card ≤
        (G.neighborFinset v ∩ G.neighborFinset w).card + 1 := Finset.card_insert_le _ _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    omega
  · intro w₁ _ w₂ hw₂ x hx
    have hxw₂ : w₂ ≠ x := by
      intro h
      subst h
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem hw₂)
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    have hy₁w₂ : G.Adj w₂ y₁ :=
      (SimpleGraph.mem_neighborFinset G w₂ y₁).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy₁).1).1
    have hy₁x : G.Adj x y₁ :=
      (SimpleGraph.mem_neighborFinset G x y₁).mp (Finset.mem_inter.mp hy₁).2
    have hy₂w₂ : G.Adj w₂ y₂ :=
      (SimpleGraph.mem_neighborFinset G w₂ y₂).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy₂).1).1
    have hy₂x : G.Adj x y₂ :=
      (SimpleGraph.mem_neighborFinset G x y₂).mp (Finset.mem_inter.mp hy₂).2
    exact c1_c4Free_common_neighbor_unique hG hxw₂ hy₁w₂ hy₁x hy₂w₂ hy₂x

lemma c2_turan_deg_sum_delete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) (d : ℕ)
    (hSU : S ⊆ U) (hmin : ∀ u ∈ U, d ≤ (U ∩ G.neighborFinset u).card) :
    U.card * d ≤ ∑ u ∈ U, (U ∩ G.neighborFinset u).card ∧
    (∑ u ∈ U \ S, ((U \ S) ∩ G.neighborFinset u).card) + S.card * d ≤
      ∑ u ∈ U, (U ∩ G.neighborFinset u).card := by
  constructor
  · calc U.card * d = ∑ _u ∈ U, d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U, (U ∩ G.neighborFinset u).card := Finset.sum_le_sum (fun u hu => hmin u hu)
  · have h1 : ∑ u ∈ U \ S, ((U \ S) ∩ G.neighborFinset u).card ≤
        ∑ u ∈ U \ S, (U ∩ G.neighborFinset u).card :=
      Finset.sum_le_sum (fun u _ =>
        Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.Subset.rfl))
    have h2 : S.card * d ≤ ∑ u ∈ S, (U ∩ G.neighborFinset u).card := by
      calc S.card * d = ∑ _u ∈ S, d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ S, (U ∩ G.neighborFinset u).card :=
          Finset.sum_le_sum (fun u hu => hmin u (hSU hu))
    have h3 : (∑ u ∈ U \ S, (U ∩ G.neighborFinset u).card) +
        (∑ u ∈ S, (U ∩ G.neighborFinset u).card) =
        ∑ u ∈ U, (U ∩ G.neighborFinset u).card :=
      Finset.sum_sdiff hSU
    omega

lemma c2_c4Free_exists_indepSet_nbhd_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v : V) :
    ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n → S ⊆ G.neighborFinset v →
      ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧ S.card ≤ 2 * I.card := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨∅, Finset.empty_subset S, ?_, ?_⟩
    · intro x hx
      exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
    · rw [hS]
      simp only [Finset.card_empty, mul_zero, le_refl]
  | succ n ih =>
    intro S hcard hSv
    by_cases hne : S.Nonempty
    · obtain ⟨u, huS⟩ := hne
      have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (hSv huS)
      have hcodeg : (S ∩ G.neighborFinset u).card ≤ 1 :=
        le_trans (Finset.card_le_card (Finset.inter_subset_inter hSv Finset.Subset.rfl))
          (c2_c4Free_neighborhood_codegree_le_one G hG v u hvu)
      have hTcard : (insert u (S ∩ G.neighborFinset u)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hcodeg 1)
      have hS'_sub : S \ insert u (S ∩ G.neighborFinset u) ⊆ S := Finset.sdiff_subset
      have hu_not_S' : u ∉ S \ insert u (S ∩ G.neighborFinset u) := fun hu' =>
        (Finset.mem_sdiff.mp hu').2 (Finset.mem_insert_self u _)
      have hS'_lt : (S \ insert u (S ∩ G.neighborFinset u)).card < S.card :=
        Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun heq => hu_not_S' (by rw [heq]; exact huS)⟩)
      have hS'_le : (S \ insert u (S ∩ G.neighborFinset u)).card ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le hS'_lt hcard)
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ :=
        ih (S \ insert u (S ∩ G.neighborFinset u)) hS'_le (Finset.Subset.trans hS'_sub hSv)
      refine ⟨insert u I', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxu | hxI'
        · rw [hxu]; exact huS
        · exact hS'_sub (hI'sub hxI')
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hxu | hxI'
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hyu | hyI'
          · exact False.elim (hxy (hxu.trans hyu.symm))
          · intro hadj
            rw [hxu] at hadj
            have hyS' : y ∈ S \ insert u (S ∩ G.neighborFinset u) := hI'sub hyI'
            exact (Finset.mem_sdiff.mp hyS').2
              (Finset.mem_insert_of_mem
                (Finset.mem_inter.mpr ⟨hS'_sub hyS', (SimpleGraph.mem_neighborFinset G u y).mpr hadj⟩))
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hyu | hyI'
          · intro hadj
            rw [hyu] at hadj
            have hxS' : x ∈ S \ insert u (S ∩ G.neighborFinset u) := hI'sub hxI'
            exact (Finset.mem_sdiff.mp hxS').2
              (Finset.mem_insert_of_mem
                (Finset.mem_inter.mpr ⟨hS'_sub hxS', (SimpleGraph.mem_neighborFinset G u x).mpr hadj.symm⟩))
          · exact hI'ind (Finset.mem_coe.mpr hxI') (Finset.mem_coe.mpr hyI') hxy
      · have hu_not_I' : u ∉ I' := fun hu => hu_not_S' (hI'sub hu)
        have hIcard : (insert u I').card = I'.card + 1 := Finset.card_insert_of_notMem hu_not_I'
        have hScov : S ⊆ (S \ insert u (S ∩ G.neighborFinset u)) ∪ insert u (S ∩ G.neighborFinset u) := by
          intro x hx
          by_cases hxT : x ∈ insert u (S ∩ G.neighborFinset u)
          · exact Finset.mem_union_right _ hxT
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)
        have hSle : S.card ≤ (S \ insert u (S ∩ G.neighborFinset u)).card +
            (insert u (S ∩ G.neighborFinset u)).card :=
          le_trans (Finset.card_le_card hScov) (Finset.card_union_le _ _)
        omega
    · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨∅, Finset.empty_subset S, ?_, ?_⟩
      · intro x hx
        exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
      · rw [hS]
        simp only [Finset.card_empty, mul_zero, le_refl]

lemma c2_c4Free_exists_indepSet_neighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v : V) :
    ∃ I : Finset V, I ⊆ G.neighborFinset v ∧ G.IsIndepSet (I : Set V) ∧
      G.degree v ≤ 2 * I.card := by
  obtain ⟨I, hIsub, hIind, hIcard⟩ :=
    c2_c4Free_exists_indepSet_nbhd_subset G hG v (G.neighborFinset v).card
      (G.neighborFinset v) le_rfl Finset.Subset.rfl
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hIcard
  exact ⟨I, hIsub, hIind, hIcard⟩

lemma c2_exists_indepSet_turan_subset_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ U : Finset V, U.card ≤ n →
      ∃ I : Finset V, I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧
        U.card ^ 2 ≤ I.card * ((∑ u ∈ U, (U ∩ G.neighborFinset u).card) + U.card) := by
  intro n
  induction n with
  | zero =>
    intro U hcard
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨∅, Finset.empty_subset U, ?_, ?_⟩
    · intro x hx
      exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
    · rw [hU]
      simp only [Finset.card_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, le_refl]
  | succ n ih =>
    intro U hcard
    by_cases hne : U.Nonempty
    · obtain ⟨v, hvU, hmin⟩ := Finset.exists_min_image U (fun u => (U ∩ G.neighborFinset u).card) hne
      have hSU : insert v (U ∩ G.neighborFinset v) ⊆ U := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxv | hxI
        · rw [hxv]; exact hvU
        · exact (Finset.mem_inter.mp hxI).1
      have hv_not_N : v ∉ U ∩ G.neighborFinset v := fun hmem =>
        G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp (Finset.mem_inter.mp hmem).2)
      have hScard : (insert v (U ∩ G.neighborFinset v)).card = (U ∩ G.neighborFinset v).card + 1 :=
        Finset.card_insert_of_notMem hv_not_N
      have hadd : (insert v (U ∩ G.neighborFinset v)).card +
          (U \ insert v (U ∩ G.neighborFinset v)).card = U.card := by
        have h := Finset.card_sdiff_add_card_eq_card hSU
        omega
      have hU'le : (U \ insert v (U ∩ G.neighborFinset v)).card ≤ n := by omega
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih (U \ insert v (U ∩ G.neighborFinset v)) hU'le
      obtain ⟨hD_lb, hD_diff⟩ :=
        c2_turan_deg_sum_delete G U (insert v (U ∩ G.neighborFinset v))
          (U ∩ G.neighborFinset v).card hSU hmin
      have hstep := c4_turan_step_nat hScard hadd hD_lb hD_diff hI'card
      have hv_not_U' : v ∉ U \ insert v (U ∩ G.neighborFinset v) := fun hv' =>
        (Finset.mem_sdiff.mp hv').2 (Finset.mem_insert_self v _)
      have hv_not_I' : v ∉ I' := fun hv => hv_not_U' (hI'sub hv)
      refine ⟨insert v I', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxv | hxI'
        · rw [hxv]; exact hvU
        · exact Finset.sdiff_subset (hI'sub hxI')
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hxv | hxI'
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hyv | hyI'
          · exact False.elim (hxy (hxv.trans hyv.symm))
          · intro hadj
            rw [hxv] at hadj
            have hyU' : y ∈ U \ insert v (U ∩ G.neighborFinset v) := hI'sub hyI'
            exact (Finset.mem_sdiff.mp hyU').2
              (Finset.mem_insert_of_mem
                (Finset.mem_inter.mpr ⟨Finset.sdiff_subset hyU', (SimpleGraph.mem_neighborFinset G v y).mpr hadj⟩))
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hyv | hyI'
          · intro hadj
            rw [hyv] at hadj
            have hxU' : x ∈ U \ insert v (U ∩ G.neighborFinset v) := hI'sub hxI'
            exact (Finset.mem_sdiff.mp hxU').2
              (Finset.mem_insert_of_mem
                (Finset.mem_inter.mpr ⟨Finset.sdiff_subset hxU', (SimpleGraph.mem_neighborFinset G v x).mpr hadj.symm⟩))
          · exact hI'ind (Finset.mem_coe.mpr hxI') (Finset.mem_coe.mpr hyI') hxy
      · rw [Finset.card_insert_of_notMem hv_not_I']
        exact hstep
    · have hU : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨∅, Finset.empty_subset U, ?_, ?_⟩
      · intro x hx
        exact False.elim (Finset.notMem_empty x (Finset.mem_coe.mp hx))
      · rw [hU]
        simp only [Finset.card_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, le_refl]

lemma c2_exists_indepSet_turan_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∃ I : Finset V, I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧
      U.card ^ 2 ≤ I.card * ((∑ u ∈ U, (U ∩ G.neighborFinset u).card) + U.card) :=
  c2_exists_indepSet_turan_subset_aux G U.card U le_rfl

lemma c2_two_involutions_orbit {V : Type*} [DecidableEq V] (S : Finset V) (x₀ : V) (hx₀ : x₀ ∈ S)
    (f₁ f₂ : V → V)
    (hf₁_mem : ∀ x ∈ S, f₁ x ∈ S) (hf₁_inv : ∀ x ∈ S, f₁ (f₁ x) = x) (hf₁_ne : ∀ x ∈ S, f₁ x ≠ x)
    (hf₂_mem : ∀ x ∈ S, f₂ x ∈ S) (hf₂_inv : ∀ x ∈ S, f₂ (f₂ x) = x) (hf₂_ne : ∀ x ∈ S, f₂ x ≠ x)
    (_hdisj : ∀ x ∈ S, f₁ x ≠ f₂ x) :
    ∃ O O' : Finset V, O ⊆ S ∧ O' ⊆ S ∧ x₀ ∈ O ∧ Disjoint O O' ∧ O'.card = O.card ∧
      (∀ x ∈ O, f₁ x ∈ O' ∧ f₂ x ∈ O') ∧ (∀ y ∈ O', f₁ y ∈ O ∧ f₂ y ∈ O) := by
  let g : V → V := fun x => f₂ (f₁ x)
  let g_inv : V → V := fun x => f₁ (f₂ x)
  have hg_mem : ∀ x ∈ S, g x ∈ S := fun x hx => hf₂_mem _ (hf₁_mem x hx)
  have hg_left : ∀ x ∈ S, g_inv (g x) = x := fun x hx => by
    show f₁ (f₂ (f₂ (f₁ x))) = x
    rw [hf₂_inv _ (hf₁_mem x hx), hf₁_inv x hx]
  have hg_iter_mem : ∀ k x, x ∈ S → g^[k] x ∈ S := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      exact hg_mem _ (ih x hx)
  have hg_inj_iter : ∀ k x y, x ∈ S → y ∈ S → g^[k] x = g^[k] y → x = y := by
    intro k
    induction k with
    | zero => intro x y _ _ h; exact h
    | succ k ih =>
      intro x y hx hy h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have h1 : g_inv (g (g^[k] x)) = g_inv (g (g^[k] y)) := congrArg g_inv h
      rw [hg_left _ (hg_iter_mem k x hx), hg_left _ (hg_iter_mem k y hy)] at h1
      exact ih x y hx hy h1
  have hg_conj : ∀ k x, x ∈ S → g^[k] (f₁ (g^[k] x)) = f₁ x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      have hstep : ∀ y ∈ S, g (f₁ (g y)) = f₁ y := fun y hy => by
        show f₂ (f₁ (f₁ (f₂ (f₁ y)))) = f₁ y
        rw [hf₁_inv _ (hf₂_mem _ (hf₁_mem y hy)), hf₂_inv _ (hf₁_mem y hy)]
      rw [Function.iterate_succ_apply g k, Function.iterate_succ_apply' g k x,
        hstep _ (hg_iter_mem k x hx), ih x hx]
  have hg_not_f₁ : ∀ a b, g^[a] x₀ ≠ f₁ (g^[b] x₀) := by
    intro a b heq
    have h1 : g^[b + a] x₀ = f₁ x₀ := by
      rw [Function.iterate_add_apply, heq, hg_conj b x₀ hx₀]
    rcases Nat.even_or_odd (b + a) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, Function.iterate_add_apply] at h1
      have h2 : g^[k] (g^[k] x₀) = g^[k] (f₁ (g^[k] x₀)) := h1.trans (hg_conj k x₀ hx₀).symm
      have h3 : g^[k] x₀ = f₁ (g^[k] x₀) :=
        hg_inj_iter k _ _ (hg_iter_mem k x₀ hx₀) (hf₁_mem _ (hg_iter_mem k x₀ hx₀)) h2
      exact hf₁_ne _ (hg_iter_mem k x₀ hx₀) h3.symm
    · have hk' : b + a = k + (k + 1) := by omega
      rw [hk', Function.iterate_add_apply, Function.iterate_succ_apply'] at h1
      have h2 : g^[k] (g (g^[k] x₀)) = g^[k] (f₁ (g^[k] x₀)) := h1.trans (hg_conj k x₀ hx₀).symm
      have h3 : g (g^[k] x₀) = f₁ (g^[k] x₀) :=
        hg_inj_iter k _ _ (hg_mem _ (hg_iter_mem k x₀ hx₀)) (hf₁_mem _ (hg_iter_mem k x₀ hx₀)) h2
      exact hf₂_ne _ (hf₁_mem _ (hg_iter_mem k x₀ hx₀)) h3
  have hmaps : ∀ k ∈ Finset.range (S.card + 1), g^[k] x₀ ∈ S := fun k _ => hg_iter_mem k x₀ hx₀
  have hlt : S.card < (Finset.range (S.card + 1)).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨i, _, j, _, hij, heq_ij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hex_per : ∃ d : ℕ, 0 < d ∧ g^[d] x₀ = x₀ := by
    rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt_ij, ?_⟩
      have hsum : i + (j - i) = j := Nat.add_sub_cancel' (le_of_lt hlt_ij)
      have hEq : g^[i] (g^[j - i] x₀) = g^[i] x₀ := by
        rw [← Function.iterate_add_apply, hsum, ← heq_ij]
      exact hg_inj_iter i _ _ (hg_iter_mem (j - i) x₀ hx₀) hx₀ hEq
    · refine ⟨i - j, Nat.sub_pos_of_lt hgt_ij, ?_⟩
      have hsum : j + (i - j) = i := Nat.add_sub_cancel' (le_of_lt hgt_ij)
      have hEq : g^[j] (g^[i - j] x₀) = g^[j] x₀ := by
        rw [← Function.iterate_add_apply, hsum, heq_ij]
      exact hg_inj_iter j _ _ (hg_iter_mem (i - j) x₀ hx₀) hx₀ hEq
  obtain ⟨d, hd_pos, hd_per⟩ := hex_per
  have hg_mul : ∀ q : ℕ, g^[d * q] x₀ = x₀ := by
    intro q
    induction q with
    | zero => simp only [mul_zero, Function.iterate_zero, id_eq]
    | succ q ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hd_per, ih]
  have hg_mod : ∀ k : ℕ, g^[k] x₀ = g^[k % d] x₀ := by
    intro k
    have hdiv : k % d + d * (k / d) = k := Nat.mod_add_div k d
    conv_lhs => rw [← hdiv, Function.iterate_add_apply, hg_mul (k / d)]
  let O : Finset V := (Finset.range d).image (fun k => g^[k] x₀)
  let O' : Finset V := O.image f₁
  have hO_sub : O ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact hg_iter_mem k x₀ hx₀
  have hO'_sub : O' ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hf₁_mem x (hO_sub hx)
  have hx₀_O : x₀ ∈ O :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd_pos, rfl⟩
  have hdisj_OO' : Disjoint O O' := by
    rw [Finset.disjoint_left]
    intro y hyO hyO'
    rcases Finset.mem_image.mp hyO with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hyO' with ⟨x, hxO, hfx⟩
    rcases Finset.mem_image.mp hxO with ⟨b, _, rfl⟩
    exact hg_not_f₁ a b hfx.symm
  have hcard_O' : O'.card = O.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have h1 := congrArg f₁ hxy
    rw [hf₁_inv x (hO_sub hx), hf₁_inv y (hO_sub hy)] at h1
    exact h1
  refine ⟨O, O', hO_sub, hO'_sub, hx₀_O, hdisj_OO', hcard_O', ?_, ?_⟩
  · intro x hx
    refine ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    let k' : ℕ := (k + d - 1) % d
    have hk'_mem : g^[k'] x₀ ∈ O :=
      Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), rfl⟩
    have hsucc : g (g^[k'] x₀) = g^[k] x₀ := by
      rw [← Function.iterate_succ_apply' g k' x₀, hg_mod (k' + 1)]
      have hmod_eq : (k' + 1) % d = k % d := by
        have h1 : (k' + 1) % d = (k + d - 1 + 1) % d := by
          dsimp only [k']
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : k + d - 1 + 1 = k + d := by omega
        rw [h1, h2, Nat.add_mod_right]
      rw [hmod_eq, ← hg_mod k]
    have hf2_eq : f₂ (g^[k] x₀) = f₁ (g^[k'] x₀) := by
      rw [← hsucc]
      show f₂ (f₂ (f₁ (g^[k'] x₀))) = f₁ (g^[k'] x₀)
      exact hf₂_inv _ (hf₁_mem _ (hg_iter_mem k' x₀ hx₀))
    rw [hf2_eq]
    exact Finset.mem_image.mpr ⟨g^[k'] x₀, hk'_mem, rfl⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hf₁_inv x (hO_sub hx)]
      exact hx
    · rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have heq : f₂ (f₁ (g^[k] x₀)) = g^[(k + 1) % d] x₀ := by
        change g (g^[k] x₀) = _
        rw [← Function.iterate_succ_apply' g k x₀, hg_mod (k + 1)]
      rw [heq]
      exact Finset.mem_image.mpr ⟨(k + 1) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), rfl⟩

lemma c3_nat_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
          ∑ j ∈ s, (f j : ℤ) ^ 2 := by
      intro i _
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hint : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by linarith
  have hcast : (((∑ i ∈ s, f i) ^ 2 : ℕ) : ℤ) ≤ ((s.card * ∑ i ∈ s, f i ^ 2 : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_sum] using hint
  exact Int.ofNat_le.mp hcast

lemma c3_c4Free_near_extremal_structure {N n : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : c1_C4Free G)
    (hno : ∀ I : Finset (Fin N), G.IsIndepSet (I : Set (Fin N)) → I.card < n) :
    (∀ v : Fin N, (G.neighborFinset v).card < 2 * n) ∧
    (∀ U : Finset (Fin N), U.card ^ 2 ≤ n * (U.card + ∑ u ∈ U, (U ∩ G.neighborFinset u).card)) ∧
    let D := ∑ v : Fin N, (G.neighborFinset v).card
    let P₂ := ∑ v : Fin N, (G.neighborFinset v).card * ((G.neighborFinset v).card - 1)
    N ^ 2 ≤ n * (N + D) ∧ D ^ 2 ≤ N * (P₂ + D) := by
  have hdeg : ∀ v : Fin N, (G.neighborFinset v).card < 2 * n := by
    intro v
    rcases c2_c4Free_exists_indepSet_neighborhood G hG v with ⟨I, _hsub, hI, hcard⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hlt := hno I hI
    omega
  have hturan : ∀ U : Finset (Fin N),
      U.card ^ 2 ≤ n * (U.card + ∑ u ∈ U, (U ∩ G.neighborFinset u).card) := by
    intro U
    rcases c2_exists_indepSet_turan_subset G U with ⟨I, _hsub, hI, hcard⟩
    rw [Nat.add_comm] at hcard
    exact le_trans hcard (Nat.mul_le_mul_right _ (Nat.le_of_lt (hno I hI)))
  refine ⟨hdeg, hturan, ?_, ?_⟩
  · have hu := hturan Finset.univ
    simpa only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] using hu
  · have hcs := c3_nat_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin N))
      (fun v => (G.neighborFinset v).card)
    have hsq : ∀ k : ℕ, k ^ 2 = k * (k - 1) + k := by
      intro k
      cases k with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel, sq]; ring
    have hsum : ∑ v : Fin N, (G.neighborFinset v).card ^ 2 =
        (∑ v : Fin N, (G.neighborFinset v).card * ((G.neighborFinset v).card - 1)) +
        ∑ v : Fin N, (G.neighborFinset v).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => hsq _
    simpa only [Finset.card_univ, Fintype.card_fin, hsum] using hcs

lemma c3_target_of_near_extremal_indep
    (h : ∃ (c : ℝ) (_ : 0 < c) (C₀ : ℝ) (N₀ : ℕ),
      ∀ (n : ℕ), N₀ ≤ n → ∀ (N : ℕ), C₀ * (n : ℝ) ^ (2 - c) ≤ (N : ℝ) →
      ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], c1_C4Free G →
        (∀ v : Fin N, (G.neighborFinset v).card < 2 * n) →
        (∀ U : Finset (Fin N), U.card ^ 2 ≤ n * (U.card + ∑ u ∈ U, (U ∩ G.neighborFinset u).card)) →
        ∃ I : Finset (Fin N), G.IsIndepSet (I : Set (Fin N)) ∧ n ≤ I.card) :
    Erdos159.Target := by
  rcases h with ⟨c, hc, C₀, N₀, hmain⟩
  refine c4_target_of_c4Free_subquadratic_indep ⟨c, hc, C₀, N₀, ?_⟩
  intro n hn N hN G hG
  classical
  by_contra hno
  have hlt : ∀ I : Finset (Fin N), G.IsIndepSet (I : Set (Fin N)) → I.card < n := by
    intro I hI
    by_contra hge
    exact hno ⟨I, hI, Nat.le_of_not_lt hge⟩
  have hstruct := c3_c4Free_near_extremal_structure G hG hlt
  exact hno (hmain n hn N hN G hG hstruct.1 hstruct.2.1)

lemma c3_c4Free_two_vertex_grid_rook {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v₁ v₂ : V) :
    let B₁ : V → Finset V := fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁)
    let B₂ : V → Finset V := fun w => G.neighborFinset w \ insert v₂ (G.neighborFinset v₂)
    (∀ u ∈ G.neighborFinset v₁, ∀ w ∈ G.neighborFinset v₂, u ≠ w → (B₁ u ∩ B₂ w).card ≤ 1) ∧
    (∀ u₁ ∈ G.neighborFinset v₁, ∀ u₂ ∈ G.neighborFinset v₁,
     ∀ w₁ ∈ G.neighborFinset v₂, ∀ w₂ ∈ G.neighborFinset v₂,
      (u₁ ≠ u₂ ∨ w₁ ≠ w₂) → Disjoint (B₁ u₁ ∩ B₂ w₁) (B₁ u₂ ∩ B₂ w₂)) ∧
    (∀ y : V, y ∉ G.neighborFinset v₁ → ∀ u ∈ G.neighborFinset v₁, (B₁ u ∩ G.neighborFinset y).card ≤ 1) ∧
    (∀ y : V, y ∉ G.neighborFinset v₂ → ∀ w ∈ G.neighborFinset v₂, (B₂ w ∩ G.neighborFinset y).card ≤ 1) := by
  intro B₁ B₂
  have hdisj : ∀ (v : V) (u₁ u₂ : V), u₁ ∈ G.neighborFinset v → u₂ ∈ G.neighborFinset v →
      u₁ ≠ u₂ →
      Disjoint (G.neighborFinset u₁ \ insert v (G.neighborFinset v))
               (G.neighborFinset u₂ \ insert v (G.neighborFinset v)) := by
    intro v u₁ u₂ hu₁ hu₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx₁' := Finset.mem_sdiff.mp hx₁
    have hx₂' := Finset.mem_sdiff.mp hx₂
    have hxv : x = v := c1_c4Free_common_neighbor_unique hG hne
      ((SimpleGraph.mem_neighborFinset G u₁ x).mp hx₁'.1)
      ((SimpleGraph.mem_neighborFinset G u₂ x).mp hx₂'.1)
      ((SimpleGraph.mem_neighborFinset G v u₁).mp hu₁).symm
      ((SimpleGraph.mem_neighborFinset G v u₂).mp hu₂).symm
    exact hx₁'.2 (Finset.mem_insert.mpr (Or.inl hxv))
  have hrook : ∀ (v : V) (y : V), y ∉ G.neighborFinset v → ∀ u ∈ G.neighborFinset v,
      ((G.neighborFinset u \ insert v (G.neighborFinset v)) ∩ G.neighborFinset y).card ≤ 1 := by
    intro v y hy u hu
    have huy : u ≠ y := fun h => hy (h ▸ hu)
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    have h₁ := Finset.mem_inter.mp hx₁
    have h₂ := Finset.mem_inter.mp hx₂
    exact c1_c4Free_common_neighbor_unique hG huy
      ((SimpleGraph.mem_neighborFinset G u x₁).mp (Finset.mem_sdiff.mp h₁.1).1)
      ((SimpleGraph.mem_neighborFinset G y x₁).mp h₁.2)
      ((SimpleGraph.mem_neighborFinset G u x₂).mp (Finset.mem_sdiff.mp h₂.1).1)
      ((SimpleGraph.mem_neighborFinset G y x₂).mp h₂.2)
  refine ⟨?_, ?_, hrook v₁, hrook v₂⟩
  · intro u _hu w _hw huw
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    have h₁ := Finset.mem_inter.mp hx₁
    have h₂ := Finset.mem_inter.mp hx₂
    exact c1_c4Free_common_neighbor_unique hG huw
      ((SimpleGraph.mem_neighborFinset G u x₁).mp (Finset.mem_sdiff.mp h₁.1).1)
      ((SimpleGraph.mem_neighborFinset G w x₁).mp (Finset.mem_sdiff.mp h₁.2).1)
      ((SimpleGraph.mem_neighborFinset G u x₂).mp (Finset.mem_sdiff.mp h₂.1).1)
      ((SimpleGraph.mem_neighborFinset G w x₂).mp (Finset.mem_sdiff.mp h₂.2).1)
  · intro u₁ hu₁ u₂ hu₂ w₁ hw₁ w₂ hw₂ hne
    rcases hne with hu | hw
    · exact (hdisj v₁ u₁ u₂ hu₁ hu₂ hu).mono Finset.inter_subset_left Finset.inter_subset_left
    · exact (hdisj v₂ w₁ w₂ hw₁ hw₂ hw).mono Finset.inter_subset_right Finset.inter_subset_right

lemma c3_c4Free_grid_col_conflict_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v₁ v₂ : V)
    (R₀ C₀ : Finset V) (hC₀ : C₀ ⊆ G.neighborFinset v₂) :
    let B₁ : V → Finset V := fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁)
    let B₂ : V → Finset V := fun w => G.neighborFinset w \ insert v₂ (G.neighborFinset v₂)
    let W : Finset V := (R₀.biUnion B₁) ∩ (C₀.biUnion B₂)
    (∀ w₁ ∈ C₀, ∀ w₂ ∈ C₀, w₁ ≠ w₂ →
      ∀ x ∈ (R₀.biUnion B₁) ∩ B₂ w₁, ∀ y ∈ (R₀.biUnion B₁) ∩ B₂ w₂, ¬ G.Adj x y) →
    ∃ I : Finset V, I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧ W.card ≤ 2 * I.card := by
  intro B₁ B₂
  dsimp only
  have hdisj₂ : ∀ w₁ ∈ G.neighborFinset v₂, ∀ w₂ ∈ G.neighborFinset v₂,
      w₁ ≠ w₂ → Disjoint (B₂ w₁) (B₂ w₂) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hx₁' := Finset.mem_sdiff.mp hx₁
    have hx₂' := Finset.mem_sdiff.mp hx₂
    have hxv : x = v₂ := c1_c4Free_common_neighbor_unique hG hne
      ((SimpleGraph.mem_neighborFinset G w₁ x).mp hx₁'.1)
      ((SimpleGraph.mem_neighborFinset G w₂ x).mp hx₂'.1)
      ((SimpleGraph.mem_neighborFinset G v₂ w₁).mp hw₁).symm
      ((SimpleGraph.mem_neighborFinset G v₂ w₂).mp hw₂).symm
    exact hx₁'.2 (Finset.mem_insert.mpr (Or.inl hxv))
  revert hC₀
  induction C₀ using Finset.induction_on with
  | empty =>
    intro _hC₀ _hno
    refine ⟨∅, by simp, ?_, by simp⟩
    intro x hx
    simp at hx
  | insert w C hwC ih =>
    intro hC₀ hno
    have hw_mem : w ∈ G.neighborFinset v₂ := hC₀ (Finset.mem_insert_self w C)
    have hC_sub : C ⊆ G.neighborFinset v₂ := fun z hz => hC₀ (Finset.mem_insert_of_mem hz)
    have hnoC : ∀ w₁ ∈ C, ∀ w₂ ∈ C, w₁ ≠ w₂ →
        ∀ x ∈ (R₀.biUnion B₁) ∩ B₂ w₁, ∀ y ∈ (R₀.biUnion B₁) ∩ B₂ w₂, ¬ G.Adj x y := by
      intro w₁ hw₁ w₂ hw₂ hne x hx y hy
      exact hno w₁ (Finset.mem_insert_of_mem hw₁) w₂ (Finset.mem_insert_of_mem hw₂) hne x hx y hy
    rcases ih hC_sub hnoC with ⟨IC, hIC_sub, hIC_ind, hIC_card⟩
    let Sw : Finset V := (R₀.biUnion B₁) ∩ B₂ w
    have hSw_sub : Sw ⊆ G.neighborFinset w := by
      intro x hx
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1
    rcases c2_c4Free_exists_indepSet_nbhd_subset G hG w Sw.card Sw le_rfl hSw_sub with
      ⟨Iw, hIw_sub, hIw_ind, hIw_card⟩
    have hW_eq : (R₀.biUnion B₁) ∩ ((insert w C).biUnion B₂) =
        Sw ∪ ((R₀.biUnion B₁) ∩ (C.biUnion B₂)) := by
      rw [Finset.biUnion_insert, Finset.inter_union_distrib_left]
    have hdisj_SW : Disjoint Sw ((R₀.biUnion B₁) ∩ (C.biUnion B₂)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hx₁B : x ∈ B₂ w := (Finset.mem_inter.mp hx₁).2
      have hx₂U : x ∈ C.biUnion B₂ := (Finset.mem_inter.mp hx₂).2
      rcases Finset.mem_biUnion.mp hx₂U with ⟨w', hw'C, hx₂B⟩
      have hne : w ≠ w' := fun h => hwC (h ▸ hw'C)
      exact Finset.disjoint_left.mp (hdisj₂ w hw_mem w' (hC_sub hw'C) hne) hx₁B hx₂B
    have hdisj_I : Disjoint Iw IC := hdisj_SW.mono hIw_sub hIC_sub
    refine ⟨Iw ∪ IC, ?_, ?_, ?_⟩
    · rw [hW_eq]
      exact Finset.union_subset_union hIw_sub hIC_sub
    · intro x hx y hy hxy
      have hx' := Finset.mem_union.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_union.mp (Finset.mem_coe.mp hy)
      rcases hx' with hxw | hxC <;> rcases hy' with hyw | hyC
      · exact hIw_ind (Finset.mem_coe.mpr hxw) (Finset.mem_coe.mpr hyw) hxy
      · have hxSw : x ∈ Sw := hIw_sub hxw
        have hyWC : y ∈ (R₀.biUnion B₁) ∩ (C.biUnion B₂) := hIC_sub hyC
        have hyR : y ∈ R₀.biUnion B₁ := (Finset.mem_inter.mp hyWC).1
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hyWC).2 with ⟨w', hw'C, hyB⟩
        have hne : w ≠ w' := fun h => hwC (h ▸ hw'C)
        exact hno w (Finset.mem_insert_self w C) w' (Finset.mem_insert_of_mem hw'C) hne
          x hxSw y (Finset.mem_inter.mpr ⟨hyR, hyB⟩)
      · have hxWC : x ∈ (R₀.biUnion B₁) ∩ (C.biUnion B₂) := hIC_sub hxC
        have hxR : x ∈ R₀.biUnion B₁ := (Finset.mem_inter.mp hxWC).1
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hxWC).2 with ⟨w', hw'C, hxB⟩
        have hySw : y ∈ Sw := hIw_sub hyw
        have hne : w' ≠ w := fun h => hwC (h ▸ hw'C)
        exact hno w' (Finset.mem_insert_of_mem hw'C) w (Finset.mem_insert_self w C) hne
          x (Finset.mem_inter.mpr ⟨hxR, hxB⟩) y hySw
      · exact hIC_ind (Finset.mem_coe.mpr hxC) (Finset.mem_coe.mpr hyC) hxy
    · rw [hW_eq, Finset.card_union_of_disjoint hdisj_SW, Finset.card_union_of_disjoint hdisj_I]
      omega

lemma c3_c4Free_grid_vertex_deg_le_rows {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v₁ : V)
    (R₀ : Finset V) (hR₀ : R₀ ⊆ G.neighborFinset v₁) :
    let B₁ : V → Finset V := fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁)
    ∀ x ∈ R₀.biUnion B₁, ((R₀.biUnion B₁) ∩ G.neighborFinset x).card ≤ R₀.card := by
  intro B₁ x hx
  rcases Finset.mem_biUnion.mp hx with ⟨u₀, _hu₀, hxu₀⟩
  have hx_not_nbhd : x ∉ G.neighborFinset v₁ := by
    intro hmem
    exact (Finset.mem_sdiff.mp hxu₀).2 (Finset.mem_insert.mpr (Or.inr hmem))
  have hsub : (R₀.biUnion B₁) ∩ G.neighborFinset x ⊆
      R₀.biUnion (fun u => B₁ u ∩ G.neighborFinset x) := by
    intro y hy
    have hy' := Finset.mem_inter.mp hy
    rcases Finset.mem_biUnion.mp hy'.1 with ⟨u, huR, hyu⟩
    exact Finset.mem_biUnion.mpr ⟨u, huR, Finset.mem_inter.mpr ⟨hyu, hy'.2⟩⟩
  have hle₁ : ((R₀.biUnion B₁) ∩ G.neighborFinset x).card ≤
      ∑ u ∈ R₀, (B₁ u ∩ G.neighborFinset x).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hrook := (c3_c4Free_two_vertex_grid_rook G hG v₁ v₁).2.2.1 x hx_not_nbhd
  have hle₂ : ∑ u ∈ R₀, (B₁ u ∩ G.neighborFinset x).card ≤ ∑ _u ∈ R₀, 1 :=
    Finset.sum_le_sum fun u hu => hrook u (hR₀ hu)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using le_trans hle₁ hle₂

lemma c3_c4Free_grid_col_card_le_rows {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v₁ v₂ : V)
    (R₀ : Finset V) (hR₀ : R₀ ⊆ G.neighborFinset v₁)
    (w : V) (hw : w ∈ G.neighborFinset v₂) (hwR : w ∉ R₀) :
    let B₁ : V → Finset V := fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁)
    let B₂ : V → Finset V := fun w' => G.neighborFinset w' \ insert v₂ (G.neighborFinset v₂)
    ((R₀.biUnion B₁) ∩ B₂ w).card ≤ R₀.card := by
  intro B₁ B₂
  have hsub : (R₀.biUnion B₁) ∩ B₂ w ⊆ R₀.biUnion (fun u => B₁ u ∩ B₂ w) := by
    intro x hx
    have hx' := Finset.mem_inter.mp hx
    rcases Finset.mem_biUnion.mp hx'.1 with ⟨u, huR, hxu⟩
    exact Finset.mem_biUnion.mpr ⟨u, huR, Finset.mem_inter.mpr ⟨hxu, hx'.2⟩⟩
  have hle₁ : ((R₀.biUnion B₁) ∩ B₂ w).card ≤ ∑ u ∈ R₀, (B₁ u ∩ B₂ w).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcell := (c3_c4Free_two_vertex_grid_rook G hG v₁ v₂).1
  have hle₂ : ∑ u ∈ R₀, (B₁ u ∩ B₂ w).card ≤ ∑ _u ∈ R₀, 1 := by
    refine Finset.sum_le_sum fun u hu => ?_
    have huw : u ≠ w := fun h => hwR (h ▸ hu)
    exact hcell u (hR₀ hu) w hw huw
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using le_trans hle₁ hle₂

def c3_colConflictGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ v₂ : V) (R₀ : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun w₁ w₂ =>
    ∃ x ∈ (R₀.biUnion (fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁))) ∩
          (G.neighborFinset w₁ \ insert v₂ (G.neighborFinset v₂)),
    ∃ y ∈ (R₀.biUnion (fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁))) ∩
          (G.neighborFinset w₂ \ insert v₂ (G.neighborFinset v₂)),
      G.Adj x y)

lemma c3_colConflictGraph_adj_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ v₂ : V) (R₀ : Finset V) (w₁ w₂ : V) :
    (c3_colConflictGraph G v₁ v₂ R₀).Adj w₁ w₂ ↔
      w₁ ≠ w₂ ∧
      ∃ x ∈ (R₀.biUnion (fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁))) ∩
            (G.neighborFinset w₁ \ insert v₂ (G.neighborFinset v₂)),
      ∃ y ∈ (R₀.biUnion (fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁))) ∩
            (G.neighborFinset w₂ \ insert v₂ (G.neighborFinset v₂)),
        G.Adj x y := by
  dsimp only [c3_colConflictGraph]
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · rcases h with ⟨y, hy, x, hx, hadj⟩
      exact ⟨hne, x, hx, y, hy, hadj.symm⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

lemma c3_c4Free_grid_inter_col_matching_and_mult_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (v₁ v₂ : V)
    (R₀ : Finset V) (w₁ w₂ : V) (hw₂ : w₂ ∈ G.neighborFinset v₂) :
    let B₁ : V → Finset V := fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁)
    let B₂ : V → Finset V := fun w => G.neighborFinset w \ insert v₂ (G.neighborFinset v₂)
    let S : V → Finset V := fun w => (R₀.biUnion B₁) ∩ B₂ w
    (∀ x ∈ S w₁, (S w₂ ∩ G.neighborFinset x).card ≤ 1) ∧
    (∑ x ∈ S w₁, (S w₂ ∩ G.neighborFinset x).card) ≤ (S w₁).card := by
  intro B₁ B₂ S
  have hmatch : ∀ x ∈ S w₁, (S w₂ ∩ G.neighborFinset x).card ≤ 1 := by
    intro x hx
    have hxB : x ∈ B₂ w₁ := (Finset.mem_inter.mp hx).2
    have hx_not : x ∉ G.neighborFinset v₂ := by
      intro hmem
      exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_insert.mpr (Or.inr hmem))
    have hsub : S w₂ ∩ G.neighborFinset x ⊆ B₂ w₂ ∩ G.neighborFinset x := by
      intro y hy
      have hy' := Finset.mem_inter.mp hy
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy'.1).2, hy'.2⟩
    have hrook := (c3_c4Free_two_vertex_grid_rook G hG v₁ v₂).2.2.2 x hx_not w₂ hw₂
    exact le_trans (Finset.card_le_card hsub) hrook
  refine ⟨hmatch, ?_⟩
  calc
    ∑ x ∈ S w₁, (S w₂ ∩ G.neighborFinset x).card
      ≤ ∑ _x ∈ S w₁, 1 := Finset.sum_le_sum hmatch
    _ = (S w₁).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]

def c4_toy_parabolaGraph (p : ℕ) : SimpleGraph (Fin p × Fin p) where
  Adj x y := x ≠ y ∧ (x.1.val + y.1.val) % p = (x.2.val * y.2.val) % p
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Nat.add_comm, Nat.mul_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma c4_toy_parabolaGraph_c4Free (p : ℕ) (hp : Nat.Prime p) :
    c1_C4Free (c4_toy_parabolaGraph p) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro a b c d _ hac _ _ hbd _ hab hbc hcd hda
  have cast_eq : ∀ u v : Fin p × Fin p, (c4_toy_parabolaGraph p).Adj u v →
      (u.1.val : ZMod p) + (v.1.val : ZMod p) = (u.2.val : ZMod p) * (v.2.val : ZMod p) := by
    intro u v huv
    have hmod : (u.1.val + v.1.val) % p = (u.2.val * v.2.val) % p := huv.2
    have hz : ((u.1.val + v.1.val : ℕ) : ZMod p) = ((u.2.val * v.2.val : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hmod
    simpa only [Nat.cast_add, Nat.cast_mul] using hz
  have fin_eq_of_zmod : ∀ x y : Fin p, (x.val : ZMod p) = (y.val : ZMod p) → x = y := by
    intro x y hxy
    have hmod := (ZMod.natCast_eq_natCast_iff' x.val y.val p).mp hxy
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod
    exact Fin.ext hmod
  have eab := cast_eq a b hab
  have ecb := cast_eq c b hbc.symm
  have ead := cast_eq a d hda.symm
  have ecd := cast_eq c d hcd
  have hdiff_b : ((a.2.val : ZMod p) - (c.2.val : ZMod p)) * (b.2.val : ZMod p) =
      (a.1.val : ZMod p) - (c.1.val : ZMod p) := by
    linear_combination ecb - eab
  have hdiff_d : ((a.2.val : ZMod p) - (c.2.val : ZMod p)) * (d.2.val : ZMod p) =
      (a.1.val : ZMod p) - (c.1.val : ZMod p) := by
    linear_combination ecd - ead
  by_cases h2 : (a.2.val : ZMod p) = (c.2.val : ZMod p)
  · have h1 : (a.1.val : ZMod p) = (c.1.val : ZMod p) := by
      rw [h2, sub_self, zero_mul] at hdiff_b
      exact sub_eq_zero.mp hdiff_b.symm
    exact hac (Prod.ext (fin_eq_of_zmod a.1 c.1 h1) (fin_eq_of_zmod a.2 c.2 h2))
  · have hne0 : (a.2.val : ZMod p) - (c.2.val : ZMod p) ≠ 0 := sub_ne_zero.mpr h2
    have hmul : ((a.2.val : ZMod p) - (c.2.val : ZMod p)) * (b.2.val : ZMod p) =
        ((a.2.val : ZMod p) - (c.2.val : ZMod p)) * (d.2.val : ZMod p) := by
      rw [hdiff_b, hdiff_d]
    have hbd2z : (b.2.val : ZMod p) = (d.2.val : ZMod p) := mul_left_cancel₀ hne0 hmul
    have hbd1z : (b.1.val : ZMod p) = (d.1.val : ZMod p) := by
      have hsum : (a.1.val : ZMod p) + (b.1.val : ZMod p) =
          (a.1.val : ZMod p) + (d.1.val : ZMod p) := by
        rw [eab, ead, hbd2z]
      exact add_left_cancel hsum
    exact hbd (Prod.ext (fin_eq_of_zmod b.1 d.1 hbd1z) (fin_eq_of_zmod b.2 d.2 hbd2z))

lemma c4_toy_parabolaGraph_indep_three_halves (p : ℕ) (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    ∃ I : Finset (Fin p × Fin p),
      (c4_toy_parabolaGraph p).IsIndepSet (I : Set (Fin p × Fin p)) ∧
      (p / 4) * Nat.sqrt (p / 2) ≤ I.card := by
  have hodd : p % 2 = 1 := by
    by_contra h
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h2 | h2 <;> omega
  let A : Finset (Fin p) := Finset.univ.filter (fun a : Fin p => p / 4 < a.val ∧ 2 * a.val < p)
  let B : Finset (Fin p) := Finset.univ.filter (fun b : Fin p => 1 ≤ b.val ∧ b.val ≤ Nat.sqrt (p / 2))
  refine ⟨A ×ˢ B, ?_, ?_⟩
  · intro x hx y hy _ hadj
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hx hy
    have hsum_lt : x.1.val + y.1.val < p := by omega
    have hsum_gt : p / 2 < x.1.val + y.1.val := by omega
    have hprod_le : x.2.val * y.2.val ≤ p / 2 := by
      calc
        x.2.val * y.2.val ≤ Nat.sqrt (p / 2) * Nat.sqrt (p / 2) := Nat.mul_le_mul hx.2.2 hy.2.2
        _ ≤ p / 2 := Nat.sqrt_le (p / 2)
    have hprod_lt : x.2.val * y.2.val < p := by omega
    have hmod := hadj.2
    rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hprod_lt] at hmod
    omega
  · rw [Finset.card_product]
    have hA : p / 4 ≤ A.card := by
      let f : Fin (p / 4) → Fin p := fun i => ⟨p / 4 + 1 + i.val, by omega⟩
      have hf_inj : Function.Injective f := by
        intro i j hij
        have hval := congrArg Fin.val hij
        dsimp only [f] at hval
        exact Fin.ext (by omega)
      have hf_mem : Finset.univ.image f ⊆ A := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, f]
        omega
      calc
        p / 4 = (Finset.univ : Finset (Fin (p / 4))).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ A.card := Finset.card_le_card hf_mem
    have hB : Nat.sqrt (p / 2) ≤ B.card := by
      have hsq_le : Nat.sqrt (p / 2) ≤ p / 2 := Nat.sqrt_le_self (p / 2)
      let g : Fin (Nat.sqrt (p / 2)) → Fin p := fun j => ⟨j.val + 1, by omega⟩
      have hg_inj : Function.Injective g := by
        intro i j hij
        have hval := congrArg Fin.val hij
        dsimp only [g] at hval
        exact Fin.ext (by omega)
      have hg_mem : Finset.univ.image g ⊆ B := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, g]
        omega
      calc
        Nat.sqrt (p / 2) = (Finset.univ : Finset (Fin (Nat.sqrt (p / 2)))).card := by simp
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ B.card := Finset.card_le_card hg_mem
    exact Nat.mul_le_mul hA hB

lemma c4_c4Free_induced_codegree_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G) (U : Finset V) :
    let E := ∑ u ∈ U, (U ∩ G.neighborFinset u).card
    let P₂ := ∑ u ∈ U, (U ∩ G.neighborFinset u).card * ((U ∩ G.neighborFinset u).card - 1)
    P₂ ≤ U.card * (U.card - 1) ∧ E ^ 2 ≤ U.card * (P₂ + E) := by
  intro E P₂
  constructor
  · have hdisj : (U : Set V).PairwiseDisjoint (fun u => (U ∩ G.neighborFinset u).offDiag) := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_offDiag] at hp₁ hp₂
      rcases hp₁ with ⟨h1x, h1y, hxy⟩
      rcases hp₂ with ⟨h2x, h2y, _⟩
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at h1x h1y h2x h2y
      exact hne (c1_c4Free_common_neighbor_unique hG hxy h1x.2.symm h1y.2.symm
        h2x.2.symm h2y.2.symm)
    have hsub : U.biUnion (fun u => (U ∩ G.neighborFinset u).offDiag) ⊆ U.offDiag := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨u, _, hpu⟩
      rw [Finset.mem_offDiag] at hpu ⊢
      exact ⟨(Finset.mem_inter.mp hpu.1).1, (Finset.mem_inter.mp hpu.2.1).1, hpu.2.2⟩
    have hcard_eq : ∀ s : Finset V, s.card * (s.card - 1) = s.offDiag.card := by
      intro s
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hP2 : P₂ = (U.biUnion (fun u => (U ∩ G.neighborFinset u).offDiag)).card := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun u _ => hcard_eq _
    rw [hP2, hcard_eq U]
    exact Finset.card_le_card hsub
  · have hcs := c3_nat_sq_sum_le_card_mul_sum_sq U (fun u => (U ∩ G.neighborFinset u).card)
    have hsum : ∑ u ∈ U, (U ∩ G.neighborFinset u).card ^ 2 = P₂ + E := by
      dsimp only [P₂, E]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      set m := (U ∩ G.neighborFinset u).card
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, sq]
        ring
    rw [← hsum]
    exact hcs

lemma c4_near_extremal_supercritical_pair_coverage {N n : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : c1_C4Free G)
    (hno : ∀ I : Finset (Fin N), G.IsIndepSet (I : Set (Fin N)) → I.card < n)
    (U : Finset (Fin N)) (hU : 4 * n ≤ U.card) :
    let P₂ := ∑ u ∈ U, (U ∩ G.neighborFinset u).card * ((U ∩ G.neighborFinset u).card - 1)
    3 * U.card ^ 3 ≤ 8 * n ^ 2 * P₂ ∧ P₂ ≤ U.card * (U.card - 1) := by
  intro P₂
  have hstruct := c3_c4Free_near_extremal_structure G hG hno
  have hUturan : U.card ^ 2 ≤ n * (U.card + ∑ u ∈ U, (U ∩ G.neighborFinset u).card) := hstruct.2.1 U
  have hpair := c4_c4Free_induced_codegree_pairs G hG U
  set E := ∑ u ∈ U, (U ∩ G.neighborFinset u).card
  have hP2le : P₂ ≤ U.card * (U.card - 1) := hpair.1
  have hEsq : E ^ 2 ≤ U.card * (P₂ + E) := hpair.2
  refine ⟨?_, hP2le⟩
  rcases Nat.eq_zero_or_pos U.card with hU0 | hUpos
  · simp [hU0]
  · have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have := hno ∅ (by simp [SimpleGraph.IsIndepSet])
      simp [hn0] at this
    have h1 : 3 * U.card ^ 2 ≤ 4 * n * E := by
      have h4U : 4 * n * U.card ≤ U.card ^ 2 := by
        calc
          4 * n * U.card ≤ U.card * U.card := Nat.mul_le_mul_right U.card hU
          _ = U.card ^ 2 := (sq U.card).symm
      nlinarith
    have hE3U : 3 * U.card ≤ E := by
      have h12 : 12 * n * U.card ≤ 4 * n * E := by
        calc
          12 * n * U.card = 3 * (4 * n) * U.card := by ring
          _ ≤ 3 * U.card * U.card := Nat.mul_le_mul_right U.card (Nat.mul_le_mul_left 3 hU)
          _ = 3 * U.card ^ 2 := by ring
          _ ≤ 4 * n * E := h1
      have h4n : 0 < 4 * n := by omega
      have : 4 * n * (3 * U.card) ≤ 4 * n * E := by linarith
      exact Nat.le_of_mul_le_mul_left this h4n
    have h2E : 2 * E ^ 2 ≤ 3 * U.card * P₂ := by
      have h3UE : 3 * U.card * E ≤ E ^ 2 := by
        calc
          3 * U.card * E ≤ E * E := Nat.mul_le_mul_right E hE3U
          _ = E ^ 2 := (sq E).symm
      nlinarith
    have h18 : 18 * U.card ^ 4 ≤ 48 * n ^ 2 * U.card * P₂ := by
      have hsq : (3 * U.card ^ 2) * (3 * U.card ^ 2) ≤ (4 * n * E) * (4 * n * E) :=
        Nat.mul_le_mul h1 h1
      have hstep1 : 18 * U.card ^ 4 ≤ 16 * n ^ 2 * (2 * E ^ 2) := by linarith
      have hstep2 : 16 * n ^ 2 * (2 * E ^ 2) ≤ 16 * n ^ 2 * (3 * U.card * P₂) :=
        Nat.mul_le_mul_left (16 * n ^ 2) h2E
      linarith
    have h6U : 0 < 6 * U.card := by omega
    have hmul : (6 * U.card) * (3 * U.card ^ 3) ≤ (6 * U.card) * (8 * n ^ 2 * P₂) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hmul h6U

lemma c4_c4Free_subgrid_quad_form_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G)
    (v₁ v₂ : V) (R₀ C : Finset V) (hC : C ⊆ G.neighborFinset v₂) :
    let B₁ : V → Finset V := fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁)
    let B₂ : V → Finset V := fun w => G.neighborFinset w \ insert v₂ (G.neighborFinset v₂)
    let Γ := (R₀.biUnion B₁) ∩ (C.biUnion B₂)
    let S : V → Finset V := fun w => (R₀.biUnion B₁) ∩ B₂ w
    ∃ I : Finset V, I ⊆ Γ ∧ G.IsIndepSet (I : Set V) ∧
      Γ.card ^ 2 ≤ I.card * (Γ.card + ∑ w ∈ C, ∑ w' ∈ C, ∑ x ∈ S w, (S w' ∩ G.neighborFinset x).card) := by
  intro B₁ B₂ Γ S
  have hB₂disj := (c2_c4Free_second_nbhd_block_partition G hG v₂).1
  have hSdisj : (C : Set V).PairwiseDisjoint S := fun w₁ hw₁ w₂ hw₂ hne =>
    (hB₂disj w₁ (hC hw₁) w₂ (hC hw₂) hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hΓ : Γ = C.biUnion S := by
    ext x
    simp only [Γ, S, Finset.mem_inter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hx1, w, hw, hx2⟩
      exact ⟨w, hw, hx1, hx2⟩
    · rintro ⟨w, hw, hx1, hx2⟩
      exact ⟨hx1, w, hw, hx2⟩
  rcases c2_exists_indepSet_turan_subset G Γ with ⟨I, hIsub, hIind, hIturan⟩
  have hedge : ∑ x ∈ Γ, (Γ ∩ G.neighborFinset x).card =
      ∑ w ∈ C, ∑ w' ∈ C, ∑ x ∈ S w, (S w' ∩ G.neighborFinset x).card := by
    calc
      ∑ x ∈ Γ, (Γ ∩ G.neighborFinset x).card
          = ∑ x ∈ C.biUnion S, (Γ ∩ G.neighborFinset x).card := by rw [hΓ]
      _ = ∑ w ∈ C, ∑ x ∈ S w, (Γ ∩ G.neighborFinset x).card := Finset.sum_biUnion hSdisj
      _ = ∑ w ∈ C, ∑ x ∈ S w, ∑ w' ∈ C, (S w' ∩ G.neighborFinset x).card := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
        have hslice : Γ ∩ G.neighborFinset x = C.biUnion (fun w' => S w' ∩ G.neighborFinset x) := by
          ext y
          simp only [hΓ, Finset.mem_inter, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨w', hw', hy⟩, hxy⟩
            exact ⟨w', hw', hy, hxy⟩
          · rintro ⟨w', hw', hy, hxy⟩
            exact ⟨⟨w', hw', hy⟩, hxy⟩
        have hdisj_x : (C : Set V).PairwiseDisjoint (fun w' => S w' ∩ G.neighborFinset x) :=
          fun w₁ hw₁ w₂ hw₂ hne =>
            (hSdisj hw₁ hw₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
        rw [hslice, Finset.card_biUnion hdisj_x]
      _ = ∑ w ∈ C, ∑ w' ∈ C, ∑ x ∈ S w, (S w' ∩ G.neighborFinset x).card := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
  refine ⟨I, hIsub, hIind, ?_⟩
  rw [← hedge, add_comm]
  exact hIturan

lemma c4_c4Free_row_contraction_subgrid_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G)
    (v₁ : V) (R₀ Y : Finset V) (hR₀ : R₀ ⊆ G.neighborFinset v₁) :
    let B₁ : V → Finset V := fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁)
    let T : V → Finset V := fun u => B₁ u ∩ Y
    let Γ : Finset V := R₀.biUnion T
    Γ.card = ∑ u ∈ R₀, (T u).card ∧
    (∀ u ∈ R₀, ∀ u' ∈ R₀, ∑ x ∈ T u, (T u' ∩ G.neighborFinset x).card ≤ (T u).card) ∧
    ∃ I : Finset V, I ⊆ Γ ∧ G.IsIndepSet (I : Set V) ∧
      Γ.card ^ 2 ≤ I.card * (Γ.card + ∑ u ∈ R₀, ∑ u' ∈ R₀, ∑ x ∈ T u, (T u' ∩ G.neighborFinset x).card) := by
  intro B₁ T Γ
  have hpart := c2_c4Free_second_nbhd_block_partition G hG v₁
  have hdisj : (R₀ : Set V).PairwiseDisjoint T := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun, T]
    exact (hpart.1 u₁ (hR₀ hu₁) u₂ (hR₀ hu₂) hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard : Γ.card = ∑ u ∈ R₀, (T u).card := Finset.card_biUnion hdisj
  have hentry : ∀ u ∈ R₀, ∀ u' ∈ R₀, ∑ x ∈ T u, (T u' ∩ G.neighborFinset x).card ≤ (T u).card := by
    intro u hu u' hu'
    calc
      ∑ x ∈ T u, (T u' ∩ G.neighborFinset x).card ≤ ∑ _x ∈ T u, 1 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hsub : T u' ∩ G.neighborFinset x ⊆ B₁ u' ∩ G.neighborFinset x :=
          Finset.inter_subset_inter Finset.inter_subset_left (Finset.Subset.refl _)
        exact le_trans (Finset.card_le_card hsub)
          (hpart.2.2 u (hR₀ hu) u' (hR₀ hu') x (Finset.mem_inter.mp hx).1)
      _ = (T u).card := by simp
  refine ⟨hcard, hentry, ?_⟩
  rcases c2_exists_indepSet_turan_subset G Γ with ⟨I, hIsub, hIind, hIturan⟩
  have hedge : ∑ x ∈ Γ, (Γ ∩ G.neighborFinset x).card =
      ∑ u ∈ R₀, ∑ u' ∈ R₀, ∑ x ∈ T u, (T u' ∩ G.neighborFinset x).card := by
    calc
      ∑ x ∈ Γ, (Γ ∩ G.neighborFinset x).card
          = ∑ u ∈ R₀, ∑ x ∈ T u, (Γ ∩ G.neighborFinset x).card := Finset.sum_biUnion hdisj
      _ = ∑ u ∈ R₀, ∑ x ∈ T u, ∑ u' ∈ R₀, (T u' ∩ G.neighborFinset x).card := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
        have hslice : Γ ∩ G.neighborFinset x = R₀.biUnion (fun u' => T u' ∩ G.neighborFinset x) := by
          ext y
          simp only [Γ, Finset.mem_inter, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨u', hu', hy⟩, hyx⟩
            exact ⟨u', hu', hy, hyx⟩
          · rintro ⟨u', hu', hy, hyx⟩
            exact ⟨⟨u', hu', hy⟩, hyx⟩
        have hdisj_x : (R₀ : Set V).PairwiseDisjoint (fun u' => T u' ∩ G.neighborFinset x) := by
          intro a ha b hb hne
          dsimp only [Function.onFun]
          exact (hdisj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
        rw [hslice, Finset.card_biUnion hdisj_x]
      _ = ∑ u ∈ R₀, ∑ u' ∈ R₀, ∑ x ∈ T u, (T u' ∩ G.neighborFinset x).card := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  refine ⟨I, hIsub, hIind, ?_⟩
  rw [← hedge, add_comm]
  exact hIturan

lemma c4_c4Free_row_contraction_k_block_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G)
    (v₁ : V) (R₀ Y : Finset V) (hR₀ : R₀ ⊆ G.neighborFinset v₁) :
    let B₁ : V → Finset V := fun u => G.neighborFinset u \ insert v₁ (G.neighborFinset v₁)
    let T : V → Finset V := fun u => B₁ u ∩ Y
    let Γ : Finset V := R₀.biUnion T
    ∃ I : Finset V, I ⊆ Γ ∧ G.IsIndepSet (I : Set V) ∧
      Γ.card ≤ (R₀.card + 1) * I.card := by
  intro B₁ T Γ
  rcases c4_c4Free_row_contraction_subgrid_indep G hG v₁ R₀ Y hR₀ with
    ⟨hcard, hentry, I, hIsub, hIind, hIquad⟩
  refine ⟨I, hIsub, hIind, ?_⟩
  have hsum_le :
      ∑ u ∈ R₀, ∑ u' ∈ R₀, ∑ x ∈ T u, (T u' ∩ G.neighborFinset x).card ≤ R₀.card * Γ.card := by
    calc
      ∑ u ∈ R₀, ∑ u' ∈ R₀, ∑ x ∈ T u, (T u' ∩ G.neighborFinset x).card
          ≤ ∑ u ∈ R₀, ∑ _u' ∈ R₀, (T u).card := by
        refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun u' hu' => hentry u hu u' hu'
      _ = ∑ u ∈ R₀, R₀.card * (T u).card := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Finset.sum_const, smul_eq_mul]
      _ = R₀.card * ∑ u ∈ R₀, (T u).card := by rw [← Finset.mul_sum]
      _ = R₀.card * Γ.card := by rw [← hcard]
  have hle : Γ.card ^ 2 ≤ I.card * (Γ.card + R₀.card * Γ.card) :=
    le_trans hIquad (Nat.mul_le_mul_left I.card (Nat.add_le_add_left hsum_le Γ.card))
  rcases Nat.eq_zero_or_pos Γ.card with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have hmul : Γ.card * Γ.card ≤ ((R₀.card + 1) * I.card) * Γ.card := by
      have h1 : Γ.card ^ 2 = Γ.card * Γ.card := sq Γ.card
      have h2 : I.card * (Γ.card + R₀.card * Γ.card) = ((R₀.card + 1) * I.card) * Γ.card := by ring
      rw [h1, h2] at hle
      exact hle
    exact Nat.le_of_mul_le_mul_right hmul hpos

lemma c5_c4Free_indep_reiman_variance_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : c1_C4Free G)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    let S₁ : ℕ := ∑ v ∈ I, (G.neighborFinset v).card
    S₁ ^ 2 ≤ (Fintype.card V - I.card) * (S₁ + I.card * (I.card - 1)) := by
  intro S₁
  set R : Finset V := Finset.univ \ I
  let dI : V → ℕ := fun x => (I ∩ G.neighborFinset x).card
  have hRcard : R.card = Fintype.card V - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hsum_dI : ∑ x ∈ R, dI x = S₁ := by
    have hsub : ∀ v ∈ I, G.neighborFinset v ⊆ R := by
      intro v hv x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxI => ?_⟩
      have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
      exact hI hv hxI (G.ne_of_adj hadj) hadj
    have hstep1 : S₁ = ∑ v ∈ I, ∑ x ∈ R, if G.Adj v x then 1 else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => ⟨hsub v hv ((G.mem_neighborFinset v x).mpr h), h⟩, fun h => h.2⟩
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [dI]
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, G.adj_comm]
  have hoff : ∀ m : ℕ, m * m - m = m * (m - 1) := by
    intro m
    cases m with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  have hsum_pairs : ∑ x ∈ R, dI x * (dI x - 1) ≤ I.card * (I.card - 1) := by
    let T : V → Finset (V × V) := fun x => (I ∩ G.neighborFinset x).offDiag
    have hTcard : ∀ x, (T x).card = dI x * (dI x - 1) := by
      intro x
      simp only [T, dI, Finset.offDiag_card]
      exact hoff _
    have hdisj : (R : Set V).PairwiseDisjoint T := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_offDiag.mp hp₁ with ⟨hp₁a, hp₁b, hne⟩
      rcases Finset.mem_offDiag.mp hp₂ with ⟨hp₂a, hp₂b, _⟩
      have hux : G.Adj p.1 x := ((G.mem_neighborFinset x p.1).mp (Finset.mem_inter.mp hp₁a).2).symm
      have hvx : G.Adj p.2 x := ((G.mem_neighborFinset x p.2).mp (Finset.mem_inter.mp hp₁b).2).symm
      have huy : G.Adj p.1 y := ((G.mem_neighborFinset y p.1).mp (Finset.mem_inter.mp hp₂a).2).symm
      have hvy : G.Adj p.2 y := ((G.mem_neighborFinset y p.2).mp (Finset.mem_inter.mp hp₂b).2).symm
      exact hxy (c1_c4Free_common_neighbor_unique hG hne hux hvx huy hvy)
    have hsub : R.biUnion T ⊆ I.offDiag := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨x, _, hpx⟩
      rcases Finset.mem_offDiag.mp hpx with ⟨ha, hb, hne⟩
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1, hne⟩
    calc ∑ x ∈ R, dI x * (dI x - 1)
        = ∑ x ∈ R, (T x).card := Finset.sum_congr rfl fun x _ => (hTcard x).symm
      _ = (R.biUnion T).card := (Finset.card_biUnion hdisj).symm
      _ ≤ I.offDiag.card := Finset.card_le_card hsub
      _ = I.card * (I.card - 1) := by
          rw [Finset.offDiag_card]
          exact hoff _
  have hsum_sq : ∑ x ∈ R, (dI x) ^ 2 ≤ S₁ + I.card * (I.card - 1) := by
    have hsq_eq : ∀ m : ℕ, m ^ 2 = m + m * (m - 1) := by
      intro m
      cases m with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel]
        ring
    calc ∑ x ∈ R, (dI x) ^ 2
        = ∑ x ∈ R, (dI x + dI x * (dI x - 1)) := Finset.sum_congr rfl fun x _ => hsq_eq (dI x)
      _ = ∑ x ∈ R, dI x + ∑ x ∈ R, dI x * (dI x - 1) := Finset.sum_add_distrib
      _ ≤ S₁ + I.card * (I.card - 1) := by omega
  calc S₁ ^ 2
      = (∑ x ∈ R, dI x) ^ 2 := by rw [hsum_dI]
    _ ≤ R.card * ∑ x ∈ R, (dI x) ^ 2 := c3_nat_sq_sum_le_card_mul_sum_sq R dI
    _ ≤ (Fintype.card V - I.card) * (S₁ + I.card * (I.card - 1)) := by
        rw [hRcard]
        exact Nat.mul_le_mul_left _ hsum_sq
