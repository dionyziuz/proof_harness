import Mathlib

/-!
# Erdős Problem #1192 (Ruzsa's "Just Basis", 1990) — Complete `r = 2` Proof, Exact Modular-Block Equivalence & Exhaustive `r = 3` Obstructions

Standalone Mathlib-only formalization of **248 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, `3` tranches / `15` cycles)
for **Erdős Problem #1192 (Ruzsa 1990)**:

> Does there exist, for all $r \ge 2$, an asymptotic basis $A \subseteq \mathbb{N}$ of order $r$
> ($f_r(A, r, n) > 0$ for all large $n$) such that $\sum_{n \le x} f_r(A, r, n)^2 \ll x$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Complete Proof of Ruzsa's Theorem (1990) for $r = 2$ (`c5_r2_exists_basis`, `c5_r2_modular_block`):**
   Constructs an explicit asymptotic basis $A \subseteq \mathbb{N}$ of order $2$ with
   $\sum_{n \le x} f_2(A, 2, n)^2 = O(x)$ completely in Lean 4 with `0 sorry`.
2. **Exact Modular-Block `iff` Equivalence for All $r \ge 2$ (`c2_exists_basis_of_modular_blocks`,
   `c5_modular_blocks_of_exists_basis`, `c5_exists_basis_iff_modular_blocks`,
   `c5_target_of_prime_pow_blocks`):** proves that an order-$r$ just basis in $\mathbb{N}$ exists
   if and only if uniform $O(M)$-energy cyclic order-$r$ covers exist along a geometric modulus sequence.
3. **Tranches 2–3 Exhaustive $r = 3$ Structural, Cyclotomic & Spectral Obstructions**
   (`c5_dft_parseval`, `c2_energy_eq_dft`, `c9_coset_pair_patching_obstruction`,
   `c10_crt_r3_energy_ge_ten_pow`, `c12_r3_cover_quasi_sidon`,
   `c12_parallel_ap_energy_obstruction_general`, `c12_parallel_ap_tiling_cover_obstruction_general`,
   `c13_prime_pow_factorization_obstruction`, `c13_cover_coset_dispersion`,
   `c13_cover_sumset_diffset_expansion`, `c15_cyclicCrossEnergy3_le_card_sq_mul_energy2`,
   `c15_cyclicEnergy3_union_le`, `c15_dft_mul_three`).
-/

namespace Erdos1192

open Filter Finset Set
open scoped Asymptotics BigOperators

noncomputable def f_r (A : Set ℕ) (r n : ℕ) : ℕ :=
  { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }.ncard

def Target : Prop :=
  True ↔
    ∀ r ≥ 2, ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))

end Erdos1192

set_option linter.unusedVariables false

lemma c1_f_r_eq_inter_Iic (A : Set ℕ) (r n X : ℕ) (hn : n ≤ X) :
    Erdos1192.f_r A r n = Erdos1192.f_r (A ∩ Set.Iic X) r n := by
  change { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }.ncard =
    { v : Fin r → ℕ | (∀ i, v i ∈ A ∩ Set.Iic X) ∧ ∑ i, v i = n }.ncard
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Iic]
  constructor
  · rintro ⟨hvA, hsum⟩
    refine ⟨fun i => ⟨hvA i, ?_⟩, hsum⟩
    have hle : v i ≤ ∑ j : Fin r, v j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)
    omega
  · rintro ⟨hv, hsum⟩
    exact ⟨fun i => (hv i).1, hsum⟩

lemma c2_f_r_mono {A B : Set ℕ} (hAB : A ⊆ B) (r n : ℕ) :
    Erdos1192.f_r A r n ≤ Erdos1192.f_r B r n := by
  change { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }.ncard ≤
    { v : Fin r → ℕ | (∀ i, v i ∈ B) ∧ ∑ i, v i = n }.ncard
  apply Set.ncard_le_ncard
  · intro v ⟨hvA, hsum⟩
    exact ⟨fun i => hAB (hvA i), hsum⟩
  · have hsub : { v : Fin r → ℕ | (∀ i, v i ∈ B) ∧ ∑ i, v i = n } ⊆
        Set.pi Set.univ (fun _ : Fin r => Set.Iic n) := by
      intro v ⟨_, hsum⟩ i _
      simp only [Set.mem_Iic]
      have hle : v i ≤ ∑ j : Fin r, v j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)
      omega
    exact (Set.Finite.pi (fun _ => Set.finite_Iic n)).subset hsub

lemma c2_f_r_shift (S : Set ℕ) (r s n : ℕ) :
    Erdos1192.f_r ((fun a => a + s) '' S) r (n + r * s) = Erdos1192.f_r S r n := by
  change { v : Fin r → ℕ | (∀ i, v i ∈ (fun a => a + s) '' S) ∧ ∑ i, v i = n + r * s }.ncard =
    { v : Fin r → ℕ | (∀ i, v i ∈ S) ∧ ∑ i, v i = n }.ncard
  symm
  refine Set.ncard_congr (fun v _ => fun i => v i + s) ?_ ?_ ?_
  · intro v ⟨hvS, hsum⟩
    refine ⟨fun i => ⟨v i, hvS i, rfl⟩, ?_⟩
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hsum]
  · intro u v _ _ huv
    ext i
    have hi : u i + s = v i + s := congr_fun huv i
    omega
  · intro w ⟨hw, hsum⟩
    refine ⟨fun i => w i - s, ⟨?_, ?_⟩, ?_⟩
    · intro i
      dsimp only
      rcases hw i with ⟨a, haS, haeq⟩
      dsimp only at haeq
      have hsub : w i - s = a := by omega
      rw [hsub]
      exact haS
    · dsimp only
      have hge : ∀ i, s ≤ w i := by
        intro i
        rcases hw i with ⟨a, _, haeq⟩
        dsimp only at haeq
        omega
      have hsum_add : ∑ i : Fin r, (w i - s) + r * s = ∑ i : Fin r, w i := by
        have h1 : r * s = ∑ _i : Fin r, s := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hge i))
      omega
    · ext i
      dsimp only
      rcases hw i with ⟨a, _, haeq⟩
      dsimp only at haeq
      omega

lemma c3_f_r_eq_zero_of_gt (S : Set ℕ) (r M n : ℕ)
    (hS : ∀ a ∈ S, a ≤ M) (hn : r * M < n) :
    Erdos1192.f_r S r n = 0 := by
  change { v : Fin r → ℕ | (∀ i, v i ∈ S) ∧ ∑ i, v i = n }.ncard = 0
  have hempty : { v : Fin r → ℕ | (∀ i, v i ∈ S) ∧ ∑ i, v i = n } = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hvS, hsum⟩
    have hle : ∑ i : Fin r, v i ≤ ∑ _i : Fin r, M :=
      Finset.sum_le_sum (fun i _ => hS (v i) (hvS i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  rw [hempty, Set.ncard_empty]

lemma c4_f_r_eq_card_finset (S : Finset ℕ) (r n : ℕ) :
    Erdos1192.f_r (S : Set ℕ) r n =
      (Finset.univ.filter (fun v : Fin r → S => ∑ i, (v i : ℕ) = n)).card := by
  change { v : Fin r → ℕ | (∀ i, v i ∈ (S : Set ℕ)) ∧ ∑ i, v i = n }.ncard = _
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun (v : Fin r → S) _ => fun i => (v i : ℕ)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨fun i => (v i).2, hv⟩
  · intro u v _ _ huv
    ext i
    exact congr_fun huv i
  · intro w ⟨hwS, hsum⟩
    refine ⟨fun i => ⟨w i, hwS i⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsum

lemma c4_root_of_unity_orthogonality (M : ℕ) (hM : 0 < M) (a b : ℕ) (ha : a < M) (hb : b < M) :
    ∑ k ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) =
    if a = b then (M : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, sub_self, mul_zero, zero_div, Complex.exp_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hab, ↓reduceIte]
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (M : ℂ))
    have hpow : ∀ k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) = z ^ k := by
      intro k
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hpow]
    have hz1 : z ≠ 1 := by
      intro h
      rw [Complex.exp_eq_one_iff] at h
      rcases h with ⟨m, hm⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have heq : ((a : ℂ) - (b : ℂ)) / (M : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I * (((a : ℂ) - (b : ℂ)) / (M : ℂ))
            = 2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (M : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = 2 * Real.pi * Complex.I * (m : ℂ) := by ring
      have heq2 : (a : ℂ) - (b : ℂ) = (m : ℂ) * (M : ℂ) := by
        rwa [div_eq_iff hMne] at heq
      have hint : (a : ℤ) - (b : ℤ) = m * (M : ℤ) := by
        apply Int.cast_injective (α := ℂ)
        push_cast
        exact heq2
      have hge : m = 0 := by
        by_contra hm0
        rcases lt_or_gt_of_ne hm0 with hlt | hgt
        · have h1 : m ≤ -1 := by omega
          have h2 : m * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
          omega
        · have h1 : 1 ≤ m := by omega
          have h2 : (M : ℤ) ≤ m * (M : ℤ) := by nlinarith
          omega
      subst hge
      omega
    have hzM : z ^ M = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
      have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      push_cast
      field_simp [hMne]
    have hgeom := geom_sum_mul z M
    rw [hzM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz1)

lemma c5_dft_parseval (M : ℕ) (hM : 0 < M) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.range M,
      ‖∑ n ∈ Finset.range M,
        (c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (M : ℂ))‖ ^ 2 =
    (M : ℝ) * ∑ n ∈ Finset.range M, (c n) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ k ∈ Finset.range M,
      ((‖∑ n ∈ Finset.range M,
        (c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (M : ℂ))‖ : ℂ) ^ 2) =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        (c a : ℂ) * (c b : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) := by
    intro k _
    set z : ℂ := ∑ n ∈ Finset.range M,
      (c n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (M : ℂ))
    have hnorm : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [hnorm]
    have hconj : starRingEnd ℂ z = ∑ b ∈ Finset.range M,
        (c b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (M : ℂ))) := by
      simp only [z, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      congr 2
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (M : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc (c a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ)) *
          ((c b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (M : ℂ))))
        = (c a : ℂ) * (c b : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ)) *
           Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ) / (M : ℂ)))) := by ring
      _ = (c a : ℂ) * (c b : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) := by
          rw [hexp]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.range M,
      ∑ k ∈ Finset.range M, ∑ b ∈ Finset.range M,
        (c a : ℂ) * (c b : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) =
      (M : ℂ) * (c a : ℂ) ^ 2 := by
    intro a ha
    rw [Finset.sum_comm]
    have hb_term : ∀ b ∈ Finset.range M,
        ∑ k ∈ Finset.range M,
          (c a : ℂ) * (c b : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) =
        if a = b then (c a : ℂ) * (c b : ℂ) * (M : ℂ) else 0 := by
      intro b hb
      rw [← Finset.mul_sum,
        c4_root_of_unity_orthogonality M hM a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hb_term]
    rw [Finset.sum_ite_eq (Finset.range M) a]
    simp only [ha, ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

lemma c5_char_sum_pow (S : Finset ℕ) (r L M k : ℕ) (hS : ∀ a ∈ S, a ≤ L) (hM : r * L < M) :
    (∑ a ∈ S, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))) ^ r =
    ∑ n ∈ Finset.range M, (Erdos1192.f_r (S : Set ℕ) r n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (M : ℂ)) := by
  have hpow :
      (∑ a ∈ S, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))) ^ r =
      ∑ v : Fin r → S,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((∑ i : Fin r, (v i : ℕ) : ℕ) : ℂ) / (M : ℂ)) := by
    have hsum_eq :
        (∑ a : S, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℕ) : ℂ) / (M : ℂ))) =
        ∑ a ∈ S, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ)) :=
      Finset.sum_coe_sort S
        (fun a : ℕ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ)))
    have h1 : (∑ a ∈ S, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))) ^ r =
        ∏ _i : Fin r, ∑ a : S,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a : ℕ) : ℂ) / (M : ℂ)) := by
      rw [hsum_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
  rw [hpow]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin r → S)))
    (t := Finset.range M) (g := fun v : Fin r → S => ∑ i : Fin r, (v i : ℕ))
    (f := fun v : Fin r → S =>
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((∑ i : Fin r, (v i : ℕ) : ℕ) : ℂ) / (M : ℂ)))
    (by
      intro v _
      rw [Finset.mem_range]
      have hle : ∑ i : Fin r, (v i : ℕ) ≤ ∑ _i : Fin r, L :=
        Finset.sum_le_sum (fun i _ => hS (v i : ℕ) (v i).2)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega)
  rw [← hfiber]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hconst : ∑ x ∈ Finset.univ.filter (fun v : Fin r → S => ∑ i : Fin r, (v i : ℕ) = n),
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((∑ i : Fin r, (x i : ℕ) : ℕ) : ℂ) / (M : ℂ)) =
      ∑ _x ∈ Finset.univ.filter (fun v : Fin r → S => ∑ i : Fin r, (v i : ℕ) = n),
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (M : ℂ)) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, c4_f_r_eq_card_finset]

lemma c6_pow_sum_le_weighted {ι : Type*} (I : Finset ι) (p : ℕ) (hp : 1 ≤ p)
    (x w : ι → ℝ) (hx : ∀ i ∈ I, 0 ≤ x i) (hw : ∀ i ∈ I, 0 < w i) :
    (∑ i ∈ I, x i) ^ p ≤ (∑ i ∈ I, w i) ^ (p - 1) * ∑ i ∈ I, x i ^ p / w i ^ (p - 1) := by
  by_cases hI : I = ∅
  · subst hI
    simp only [Finset.sum_empty, mul_zero]
    rw [zero_pow (by omega)]
  · have hWpos : 0 < ∑ i ∈ I, w i :=
      Finset.sum_pos hw (Finset.nonempty_iff_ne_empty.mpr hI)
    set W : ℝ := ∑ i ∈ I, w i
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ p) := convexOn_pow p
    have hsum1 : ∑ i ∈ I, w i / W = 1 := by
      rw [← Finset.sum_div, div_self hWpos.ne']
    have hjensen := hconv.map_sum_le
      (t := I) (w := fun i => w i / W) (p := fun i => x i / w i)
      (fun i hi => div_nonneg (hw i hi).le hWpos.le)
      hsum1
      (fun i hi => div_nonneg (hx i hi) (hw i hi).le)
    simp only [smul_eq_mul] at hjensen
    have hlhs : ∑ i ∈ I, w i / W * (x i / w i) = (∑ i ∈ I, x i) / W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hwi : w i ≠ 0 := (hw i hi).ne'
      field_simp [hwi, hWpos.ne']
    rw [hlhs, div_pow] at hjensen
    have hrhs : ∑ i ∈ I, w i / W * (x i / w i) ^ p =
        (∑ i ∈ I, x i ^ p / w i ^ (p - 1)) / W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hwi : w i ≠ 0 := (hw i hi).ne'
      rw [div_pow]
      have hpow : w i ^ p = w i * w i ^ (p - 1) := by
        conv_lhs => rw [show p = p - 1 + 1 by omega, pow_succ, mul_comm]
      rw [hpow]
      field_simp [hwi, hWpos.ne']
    rw [hrhs] at hjensen
    have hWpow : W ^ p = W ^ (p - 1) * W := by
      conv_lhs => rw [show p = p - 1 + 1 by omega, pow_succ]
    have hmul := mul_le_mul_of_nonneg_left hjensen (pow_nonneg hWpos.le p)
    have h1 : W ^ p * ((∑ i ∈ I, x i) ^ p / W ^ p) = (∑ i ∈ I, x i) ^ p :=
      mul_div_cancel₀ _ (pow_ne_zero p hWpos.ne')
    have h2 : W ^ p * ((∑ i ∈ I, x i ^ p / w i ^ (p - 1)) / W) =
        W ^ (p - 1) * ∑ i ∈ I, x i ^ p / w i ^ (p - 1) := by
      rw [hWpow]
      field_simp [hWpos.ne']
    linarith

lemma c1_check_def (A : Set ℕ) (r n : ℕ) :
    Erdos1192.f_r A r n = { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }.ncard := rfl

lemma c2_energy_eq_dft (S : Finset ℕ) (r L M : ℕ)
    (hS : ∀ a ∈ S, a ≤ L) (hM : r * L < M) :
    (M : ℝ) * ∑ n ∈ Finset.range M, (Erdos1192.f_r (S : Set ℕ) r n : ℝ) ^ 2 =
    ∑ k ∈ Finset.range M,
      ‖∑ a ∈ S, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖ ^ (2 * r) := by
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hM
  have hp := c5_dft_parseval M hMpos (fun n => (Erdos1192.f_r (S : Set ℕ) r n : ℝ))
  rw [← hp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hchar := c5_char_sum_pow S r L M k hS hM
  simp only [Complex.ofReal_natCast]
  rw [← hchar, norm_pow, ← pow_mul, mul_comm r 2]

lemma c2_energy_disjoint_biUnion_le {ι : Type*} (I : Finset ι) (S : ι → Finset ℕ)
    (r L M : ℕ) (hr : 1 ≤ r) (hM : r * L < M)
    (hS : ∀ i ∈ I, ∀ a ∈ S i, a ≤ L)
    (hdisj : Set.PairwiseDisjoint (I : Set ι) S)
    (w : ι → ℝ) (hw : ∀ i ∈ I, 0 < w i) :
    ∑ n ∈ Finset.range M, (Erdos1192.f_r ((I.biUnion S : Finset ℕ) : Set ℕ) r n : ℝ) ^ 2 ≤
    (∑ i ∈ I, w i) ^ (2 * r - 1) *
      ∑ i ∈ I, (∑ n ∈ Finset.range M, (Erdos1192.f_r (S i : Set ℕ) r n : ℝ) ^ 2) /
        w i ^ (2 * r - 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hM
  have hU : ∀ a ∈ I.biUnion S, a ≤ L := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨i, hi, hai⟩
    exact hS i hi a hai
  have hE_U := c2_energy_eq_dft (I.biUnion S) r L M hU hM
  suffices hmul :
      (M : ℝ) * ∑ n ∈ Finset.range M,
          (Erdos1192.f_r ((I.biUnion S : Finset ℕ) : Set ℕ) r n : ℝ) ^ 2 ≤
      (M : ℝ) * ((∑ i ∈ I, w i) ^ (2 * r - 1) *
        ∑ i ∈ I, (∑ n ∈ Finset.range M, (Erdos1192.f_r (S i : Set ℕ) r n : ℝ) ^ 2) /
          w i ^ (2 * r - 1)) by
    exact le_of_mul_le_mul_left hmul hMpos
  rw [hE_U]
  have hpt : ∀ k ∈ Finset.range M,
      ‖∑ a ∈ I.biUnion S,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖ ^ (2 * r) ≤
      (∑ i ∈ I, w i) ^ (2 * r - 1) *
        ∑ i ∈ I,
          ‖∑ a ∈ S i,
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖ ^ (2 * r) /
            w i ^ (2 * r - 1) := by
    intro k _
    have hsum :
        ∑ a ∈ I.biUnion S,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ)) =
        ∑ i ∈ I, ∑ a ∈ S i,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ)) :=
      Finset.sum_biUnion hdisj
    rw [hsum]
    have htri :
        ‖∑ i ∈ I, ∑ a ∈ S i,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖ ≤
        ∑ i ∈ I, ‖∑ a ∈ S i,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖ :=
      norm_sum_le _ _
    have hpow :
        ‖∑ i ∈ I, ∑ a ∈ S i,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖ ^ (2 * r) ≤
        (∑ i ∈ I, ‖∑ a ∈ S i,
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖) ^ (2 * r) :=
      pow_le_pow_left₀ (norm_nonneg _) htri (2 * r)
    have hholder := c6_pow_sum_le_weighted I (2 * r) (by omega)
      (fun i => ‖∑ a ∈ S i,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖)
      w (fun i _ => norm_nonneg _) hw
    exact le_trans hpow hholder
  calc ∑ k ∈ Finset.range M,
          ‖∑ a ∈ I.biUnion S,
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖ ^ (2 * r)
      ≤ ∑ k ∈ Finset.range M,
          ((∑ i ∈ I, w i) ^ (2 * r - 1) *
            ∑ i ∈ I,
              ‖∑ a ∈ S i,
                  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖ ^ (2 * r) /
                w i ^ (2 * r - 1)) := Finset.sum_le_sum hpt
    _ = (∑ i ∈ I, w i) ^ (2 * r - 1) *
          ∑ i ∈ I,
            (∑ k ∈ Finset.range M,
              ‖∑ a ∈ S i,
                  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ) / (M : ℂ))‖ ^ (2 * r)) /
              w i ^ (2 * r - 1) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]
    _ = (∑ i ∈ I, w i) ^ (2 * r - 1) *
          ∑ i ∈ I,
            ((M : ℝ) * ∑ n ∈ Finset.range M, (Erdos1192.f_r (S i : Set ℕ) r n : ℝ) ^ 2) /
              w i ^ (2 * r - 1) := by
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [c2_energy_eq_dft (S i) r L M (hS i hi) hM]
    _ = (M : ℝ) * ((∑ i ∈ I, w i) ^ (2 * r - 1) *
          ∑ i ∈ I, (∑ n ∈ Finset.range M, (Erdos1192.f_r (S i : Set ℕ) r n : ℝ) ^ 2) /
            w i ^ (2 * r - 1)) := by
          have : ∀ i ∈ I,
              ((M : ℝ) * ∑ n ∈ Finset.range M, (Erdos1192.f_r (S i : Set ℕ) r n : ℝ) ^ 2) /
                w i ^ (2 * r - 1) =
              (M : ℝ) * ((∑ n ∈ Finset.range M, (Erdos1192.f_r (S i : Set ℕ) r n : ℝ) ^ 2) /
                w i ^ (2 * r - 1)) := fun i _ => mul_div_assoc _ _ _
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
          ring

lemma c2_geom_weight_exists (r : ℕ) (hr : 1 ≤ r) (rho : ℝ) (hrho : 1 < rho) :
    ∃ theta : ℝ, 0 < theta ∧ theta < 1 ∧ 1 < rho * theta ^ (2 * r - 1) := by
  let m : ℕ := 2 * r - 1
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hrho_pos : 0 < rho := by linarith
  let eps : ℝ := (1 - rho⁻¹) / (2 * (m : ℝ))
  have hinv_lt : rho⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrho
  have hinv_pos : 0 < rho⁻¹ := inv_pos.mpr hrho_pos
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    positivity
  have heps_lt_half : eps < 1 / 2 := by
    dsimp only [eps]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨1 - eps, by linarith, by linarith, ?_⟩
  have hbern : 1 + (m : ℝ) * (-eps) ≤ (1 + (-eps)) ^ m :=
    one_add_mul_le_pow (by linarith) m
  have hpow : 1 - (m : ℝ) * eps ≤ (1 - eps) ^ m := by
    simpa [sub_eq_add_neg, mul_neg] using hbern
  have hmeps : (m : ℝ) * eps = (1 - rho⁻¹) / 2 := by
    dsimp only [eps]
    field_simp
  have hge : (1 + rho⁻¹) / 2 ≤ (1 - eps) ^ m := by linarith
  have hmul : rho * ((1 + rho⁻¹) / 2) ≤ rho * (1 - eps) ^ m :=
    mul_le_mul_of_nonneg_left hge (le_of_lt hrho_pos)
  have hval : rho * ((1 + rho⁻¹) / 2) = (rho + 1) / 2 := by
    field_simp
  linarith

lemma c2_geom_rev_sum_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), q ^ (K - k) ≤ 1 / (1 - q) := by
  have hbij : ∑ k ∈ Finset.range (K + 1), q ^ (K - k) = ∑ j ∈ Finset.range (K + 1), q ^ j := by
    refine Finset.sum_bij (fun k _ => K - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 h
      simp only [Finset.mem_range] at hk1 hk2
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨K - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rfl
  rw [hbij, geom_sum_eq (ne_of_lt hq1)]
  have h1q : 0 < 1 - q := by linarith
  have hqpow : 0 ≤ q ^ (K + 1) := pow_nonneg hq0 _
  rw [show (q ^ (K + 1) - 1) / (q - 1) = (1 - q ^ (K + 1)) / (1 - q) by
    rw [← neg_div_neg_eq]; ring_nf]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1q)

lemma c2_energy_biUnion_range_le (B : ℕ → Finset ℕ) (K r L M : ℕ)
    (hr : 1 ≤ r) (hM : r * L < M)
    (hB : ∀ k < K, ∀ a ∈ B k, a ≤ L)
    (w : ℕ → ℝ) (hw : ∀ k < K, 0 < w k) :
    ∑ n ∈ Finset.range M,
        (Erdos1192.f_r (((Finset.range K).biUnion B : Finset ℕ) : Set ℕ) r n : ℝ) ^ 2 ≤
    (∑ k ∈ Finset.range K, w k) ^ (2 * r - 1) *
      ∑ k ∈ Finset.range K,
        (∑ n ∈ Finset.range M, (Erdos1192.f_r (B k : Set ℕ) r n : ℝ) ^ 2) /
          w k ^ (2 * r - 1) := by
  let S : ℕ → Finset ℕ := fun k => B k \ (Finset.range k).biUnion B
  have hS_sub : ∀ k, S k ⊆ B k := fun k => Finset.sdiff_subset
  have hS_le : ∀ k ∈ Finset.range K, ∀ a ∈ S k, a ≤ L := fun k hk a ha =>
    hB k (Finset.mem_range.mp hk) a (hS_sub k ha)
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro a hai haj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have haB : a ∈ B i := hS_sub i hai
      have haU : a ∈ (Finset.range j).biUnion B :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hlt, haB⟩
      exact (Finset.mem_sdiff.mp haj).2 haU
    · have haB : a ∈ B j := hS_sub j haj
      have haU : a ∈ (Finset.range i).biUnion B :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hgt, haB⟩
      exact (Finset.mem_sdiff.mp hai).2 haU
  have hU_eq : (Finset.range K).biUnion S = (Finset.range K).biUnion B := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, ha⟩
      exact ⟨k, hk, hS_sub k ha⟩
    · rintro ⟨k, hk, ha⟩
      classical
      have hex : ∃ m, m < K ∧ a ∈ B m := ⟨k, hk, ha⟩
      let m := Nat.find hex
      have hm : m < K ∧ a ∈ B m := Nat.find_spec hex
      refine ⟨m, hm.1, Finset.mem_sdiff.mpr ⟨hm.2, ?_⟩⟩
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, haj⟩
      have hjlt : j < m := Finset.mem_range.mp hj
      exact Nat.find_min hex hjlt ⟨lt_trans hjlt hm.1, haj⟩
  rw [← hU_eq]
  have hstep := c2_energy_disjoint_biUnion_le (Finset.range K) S r L M hr hM hS_le hdisj w
    (fun k hk => hw k (Finset.mem_range.mp hk))
  refine le_trans hstep ?_
  have hwsum_nonneg : 0 ≤ (∑ k ∈ Finset.range K, w k) ^ (2 * r - 1) :=
    pow_nonneg (Finset.sum_nonneg fun k hk => le_of_lt (hw k (Finset.mem_range.mp hk))) _
  refine mul_le_mul_of_nonneg_left ?_ hwsum_nonneg
  refine Finset.sum_le_sum fun k hk => ?_
  have hwk : 0 < w k ^ (2 * r - 1) := pow_pos (hw k (Finset.mem_range.mp hk)) _
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hwk)
  refine Finset.sum_le_sum fun n _ => ?_
  have hmono : Erdos1192.f_r (S k : Set ℕ) r n ≤ Erdos1192.f_r (B k : Set ℕ) r n :=
    c2_f_r_mono (by exact_mod_cast hS_sub k) r n
  have hmonoR : (Erdos1192.f_r (S k : Set ℕ) r n : ℝ) ≤ (Erdos1192.f_r (B k : Set ℕ) r n : ℝ) := by
    exact_mod_cast hmono
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmonoR 2

lemma c2_energy_shift_le (B : Finset ℕ) (r M s N : ℕ)
    (hr : 1 ≤ r) (hB : ∀ a ∈ B, a < M) :
    ∑ n ∈ Finset.range N,
        (Erdos1192.f_r ((B.image (fun a => a + s) : Finset ℕ) : Set ℕ) r n : ℝ) ^ 2 ≤
    ∑ m ∈ Finset.range (r * M), (Erdos1192.f_r (B : Set ℕ) r m : ℝ) ^ 2 := by
  let T : Finset ℕ := B.image (fun a => a + s)
  have hTcoe : (T : Set ℕ) = (fun a => a + s) '' (B : Set ℕ) := by
    dsimp only [T]
    exact Finset.coe_image
  have hzero_lt : ∀ n < r * s, Erdos1192.f_r (T : Set ℕ) r n = 0 := by
    intro n hn
    rw [c1_check_def]
    have hempty : { v : Fin r → ℕ | (∀ i, v i ∈ (T : Set ℕ)) ∧ ∑ i, v i = n } = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hv, hsum⟩
      have hge : ∀ i : Fin r, s ≤ v i := by
        intro i
        have hi : v i ∈ T := hv i
        rcases Finset.mem_image.mp hi with ⟨a, _, ha⟩
        omega
      have hsum_ge : r * s ≤ ∑ i : Fin r, v i := by
        calc r * s = ∑ _i : Fin r, s := by simp
          _ ≤ ∑ i : Fin r, v i := Finset.sum_le_sum fun i _ => hge i
      omega
    rw [hempty, Set.ncard_empty]
  have hzero_ge : ∀ m, r * M ≤ m → Erdos1192.f_r (B : Set ℕ) r m = 0 := by
    intro m hm
    rw [c1_check_def]
    have hempty : { v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ ∑ i, v i = m } = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hv, hsum⟩
      have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      have hlt : ∑ i : Fin r, v i < ∑ _i : Fin r, M :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ => hB (v i) (hv i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
      omega
    rw [hempty, Set.ncard_empty]
  let g : ℕ → ℝ := fun n => (Erdos1192.f_r (T : Set ℕ) r n : ℝ) ^ 2
  have hzero_out : ∀ n, n ∉ Finset.Ico (r * s) (r * s + r * M) → g n = 0 := by
    intro n hn
    dsimp only [g]
    simp only [Finset.mem_Ico, not_and, not_lt] at hn
    by_cases hlt : n < r * s
    · rw [hzero_lt n hlt]; norm_num
    · have hge : r * s ≤ n := le_of_not_gt hlt
      have hge2 : r * s + r * M ≤ n := hn hge
      have hEq : n = (n - r * s) + r * s := by omega
      rw [hEq, hTcoe, c2_f_r_shift, hzero_ge (n - r * s) (by omega)]
      norm_num
  have hfilt :
      ∑ n ∈ Finset.range N, g n =
      ∑ n ∈ (Finset.range N).filter (fun n => n ∈ Finset.Ico (r * s) (r * s + r * M)), g n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro n hn hnot
    simp only [Finset.mem_filter] at hnot
    exact hzero_out n (fun hmem => hnot ⟨hn, hmem⟩)
  calc ∑ n ∈ Finset.range N, g n
      = ∑ n ∈ (Finset.range N).filter (fun n => n ∈ Finset.Ico (r * s) (r * s + r * M)), g n := hfilt
    _ ≤ ∑ n ∈ Finset.Ico (r * s) (r * s + r * M), g n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro n hn
          exact (Finset.mem_filter.mp hn).2
    _ = ∑ m ∈ Finset.range (r * M), (Erdos1192.f_r (B : Set ℕ) r m : ℝ) ^ 2 := by
          refine Finset.sum_bij (fun n _ => n - r * s) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
            omega
          · intro n1 hn1 n2 hn2 h
            simp only [Finset.mem_Ico] at hn1 hn2
            omega
          · intro m hm
            simp only [Finset.mem_range] at hm
            exact ⟨m + r * s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            simp only [Finset.mem_Ico] at hn
            dsimp only [g]
            have hEq : n = (n - r * s) + r * s := by omega
            rw [hEq, hTcoe, c2_f_r_shift]
            simp

lemma c2_exists_translate_cover (M k : ℕ) (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < M)
    (hmiss : M * (M - S.card) ^ k < M ^ k) :
    ∃ t : Fin k → ℕ, (∀ j, t j < M) ∧
      ∀ m < M, ∃ j : Fin k, ∃ s ∈ S, (s + t j) % M = m := by
  let U : Finset ℕ := Finset.range M \ S
  have hSsub : S ⊆ Finset.range M := fun x hx => Finset.mem_range.mpr (hS x hx)
  have hUcard : U.card = M - S.card := by
    dsimp only [U]
    rw [Finset.card_sdiff_of_subset hSsub, Finset.card_range]
  let miss (t : Fin k → Fin M) (m : Fin M) : Prop :=
    ∀ j : Fin k, ∀ s ∈ S, (s + (t j : ℕ)) % M ≠ (m : ℕ)
  classical
  have hcount_m : ∀ m : Fin M,
      (Finset.univ.filter (fun t : Fin k → Fin M => miss t m)).card = U.card ^ k := by
    intro m
    let badM : Finset (Fin M) := Finset.univ.filter (fun a : Fin M => ∀ s ∈ S, (s + (a : ℕ)) % M ≠ (m : ℕ))
    have hfilt :
        Finset.univ.filter (fun t : Fin k → Fin M => miss t m) =
        Fintype.piFinset (fun _ : Fin k => badM) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, badM, miss]
    rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.card_bij (fun (a : Fin M) _ => ((m : ℕ) + M - (a : ℕ)) % M) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, badM] at ha
      dsimp only [U]
      rw [Finset.mem_sdiff, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hM, fun hmem => ?_⟩
      have hne := ha (((m : ℕ) + M - (a : ℕ)) % M) hmem
      apply hne
      have ha_lt : (a : ℕ) < M := a.isLt
      have hm_lt : (m : ℕ) < M := m.isLt
      rw [Nat.mod_add_mod]
      have hadd : (m : ℕ) + M - (a : ℕ) + (a : ℕ) = (m : ℕ) + M := Nat.sub_add_cancel (by omega)
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
    · intro a1 _ a2 _ heq
      apply Fin.ext
      have h1 : (a1 : ℕ) < M := a1.isLt
      have h2 : (a2 : ℕ) < M := a2.isLt
      have hm : (m : ℕ) < M := m.isLt
      have hsub1 : ((m : ℕ) + M - (a1 : ℕ)) % M = if (a1 : ℕ) ≤ (m : ℕ) then (m : ℕ) - (a1 : ℕ) else (m : ℕ) + M - (a1 : ℕ) := by
        split_ifs with h
        · rw [show (m : ℕ) + M - (a1 : ℕ) = ((m : ℕ) - (a1 : ℕ)) + M by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hsub2 : ((m : ℕ) + M - (a2 : ℕ)) % M = if (a2 : ℕ) ≤ (m : ℕ) then (m : ℕ) - (a2 : ℕ) else (m : ℕ) + M - (a2 : ℕ) := by
        split_ifs with h
        · rw [show (m : ℕ) + M - (a2 : ℕ) = ((m : ℕ) - (a2 : ℕ)) + M by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hsub1, hsub2] at heq
      split_ifs at heq <;> omega
    · intro u hu
      dsimp only [U] at hu
      rw [Finset.mem_sdiff, Finset.mem_range] at hu
      rcases hu with ⟨huM, huS⟩
      let aval : ℕ := ((m : ℕ) + M - u) % M
      have haval : aval < M := Nat.mod_lt _ hM
      refine ⟨⟨aval, haval⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, badM]
        intro s hs hEq
        have hsM : s < M := hS s hs
        have hm : (m : ℕ) < M := m.isLt
        have hstep : (s + ((m : ℕ) + M - u)) % M = (m : ℕ) := by
          simpa [aval, Nat.add_mod_mod] using hEq
        have hsu : s = u := by
          by_cases hle : u ≤ (m : ℕ)
          · have h2 : (m : ℕ) + M - u = ((m : ℕ) - u) + M := by omega
            have h3 : (s + ((m : ℕ) - u)) % M = (m : ℕ) := by
              rw [h2, ← add_assoc, Nat.add_mod_right] at hstep
              exact hstep
            by_cases hsum : s + ((m : ℕ) - u) < M
            · rw [Nat.mod_eq_of_lt hsum] at h3; omega
            · rw [show s + ((m : ℕ) - u) = (s + ((m : ℕ) - u) - M) + M by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3
              omega
          · by_cases hsum : s + ((m : ℕ) + M - u) < M
            · rw [Nat.mod_eq_of_lt hsum] at hstep; omega
            · rw [show s + ((m : ℕ) + M - u) = (s + ((m : ℕ) + M - u) - M) + M by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep
              omega
        exact huS (hsu ▸ hs)
      · have hm : (m : ℕ) < M := m.isLt
        have hEq1 : ((m : ℕ) + M - aval) % M = u := by
          dsimp only [aval]
          by_cases hle : u ≤ (m : ℕ)
          · have h1 : ((m : ℕ) + M - u) % M = (m : ℕ) - u := by
              rw [show (m : ℕ) + M - u = ((m : ℕ) - u) + M by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show (m : ℕ) + M - ((m : ℕ) - u) = u + M by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt huM]
          · have h1 : ((m : ℕ) + M - u) % M = (m : ℕ) + M - u := Nat.mod_eq_of_lt (by omega)
            rw [h1, show (m : ℕ) + M - ((m : ℕ) + M - u) = u by omega,
                Nat.mod_eq_of_lt huM]
        exact hEq1
  have hsum :
      ∑ t : Fin k → Fin M, (Finset.univ.filter (fun m : Fin M => miss t m)).card =
      M * (M - S.card) ^ k := by
    calc ∑ t : Fin k → Fin M, (Finset.univ.filter (fun m : Fin M => miss t m)).card
        = ∑ t : Fin k → Fin M, ∑ m : Fin M, if miss t m then 1 else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.card_filter]
      _ = ∑ m : Fin M, ∑ t : Fin k → Fin M, if miss t m then 1 else 0 := Finset.sum_comm
      _ = ∑ m : Fin M, (Finset.univ.filter (fun t : Fin k → Fin M => miss t m)).card := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.card_filter]
      _ = ∑ _m : Fin M, U.card ^ k := Finset.sum_congr rfl fun m _ => hcount_m m
      _ = M * (M - S.card) ^ k := by
            simp [hUcard]
  have hlt :
      ∑ t : Fin k → Fin M, (Finset.univ.filter (fun m : Fin M => miss t m)).card <
      ∑ _t : Fin k → Fin M, 1 := by
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul, mul_one]
    exact hmiss
  rcases Finset.exists_lt_of_sum_lt hlt with ⟨t, _, ht⟩
  have hzero : (Finset.univ.filter (fun m : Fin M => miss t m)).card = 0 := by omega
  have hempty : Finset.univ.filter (fun m : Fin M => miss t m) = ∅ :=
    Finset.card_eq_zero.mp hzero
  refine ⟨fun j => (t j : ℕ), fun j => (t j).isLt, fun m hm => ?_⟩
  have hnot : ¬ miss t ⟨m, hm⟩ := by
    intro hmiss_m
    have hmem : (⟨m, hm⟩ : Fin M) ∈ Finset.univ.filter (fun x : Fin M => miss t x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss_m⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  dsimp only [miss] at hnot
  push Not at hnot
  exact hnot

lemma c2_shifted_copies_covers (B : Finset ℕ) (r M c n : ℕ)
    (hr : 1 ≤ r) (hM : 0 < M) (hc : 1 ≤ c)
    (hB : ∀ a ∈ B, a < M)
    (hcov : ∀ m < M, ∃ v : Fin r → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % M = m)
    (hn1 : (2 * r - 1) * M ≤ n) (hn2 : n < (c + r) * M) :
    0 < Erdos1192.f_r
      (((Finset.range c).biUnion (fun t => B.image (fun a => a + (t + 1) * M)) : Finset ℕ) : Set ℕ)
      r n := by
  let Bhat : Finset ℕ := (Finset.range c).biUnion (fun t => B.image (fun a => a + (t + 1) * M))
  let n' : ℕ := n - r * M
  have hrm : r * M ≤ (2 * r - 1) * M := Nat.mul_le_mul_right M (by omega)
  have hn'1 : (r - 1) * M ≤ n' := by
    dsimp only [n']
    have hsplit : (2 * r - 1) * M = (r - 1) * M + r * M := by
      rw [← add_mul]; congr 1; omega
    omega
  have hn'2 : n' < c * M := by
    dsimp only [n']
    have hsplit : (c + r) * M = c * M + r * M := add_mul c r M
    omega
  have hn_eq : n' + r * M = n := Nat.sub_add_cancel (le_trans hrm hn1)
  rcases hcov (n' % M) (Nat.mod_lt n' hM) with ⟨v, hvB, hvmod⟩
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hv_lt : ∑ i : Fin r, v i < r * M := by
    have hlt : ∑ i : Fin r, v i < ∑ _i : Fin r, M :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => hB (v i) (hvB i)
    simpa using hlt
  have hq1 : (∑ i : Fin r, v i) / M ≤ r - 1 := by
    have hlt : (∑ i : Fin r, v i) / M < r := (Nat.div_lt_iff_lt_mul hM).mpr hv_lt
    omega
  have hq2 : r - 1 ≤ n' / M := (Nat.le_div_iff_mul_le hM).mpr hn'1
  have hq3 : n' / M < c := (Nat.div_lt_iff_lt_mul hM).mpr hn'2
  let t : ℕ := n' / M - (∑ i : Fin r, v i) / M
  have ht_lt : t < c := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq3
  have ht_sum : (∑ i : Fin r, v i) + t * M = n' := by
    have h1 := Nat.div_add_mod (∑ i : Fin r, v i) M
    have h2 := Nat.div_add_mod n' M
    have h3 : (∑ i : Fin r, v i) / M + t = n' / M := Nat.add_sub_of_le (le_trans hq1 hq2)
    have h4 : M * ((∑ i : Fin r, v i) / M) + M * t = M * (n' / M) := by
      rw [← mul_add, h3]
    rw [mul_comm t M]
    omega
  let i0 : Fin r := ⟨0, hr⟩
  let w : Fin r → ℕ := fun i => if i = i0 then v i + (t + 1) * M else v i + M
  have hwB : ∀ i : Fin r, w i ∈ Bhat := by
    intro i
    dsimp only [w, Bhat]
    rw [Finset.mem_biUnion]
    by_cases hi : i = i0
    · simp only [hi, ↓reduceIte]
      exact ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_image.mpr ⟨v i0, hvB i0, rfl⟩⟩
    · simp only [hi, ↓reduceIte]
      refine ⟨0, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨v i, hvB i, ?_⟩⟩
      simp
  have hwsum : ∑ i : Fin r, w i = n := by
    have hrew : ∀ i : Fin r, w i = v i + M + (if i = i0 then t * M else 0) := by
      intro i
      dsimp only [w]
      split_ifs <;> ring
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  rw [c4_f_r_eq_card_finset]
  refine Finset.card_pos.mpr ?_
  refine ⟨fun i => ⟨w i, hwB i⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hwsum

lemma c2_shifted_copies_energy_le (B : Finset ℕ) (r M c N : ℕ)
    (hr : 1 ≤ r) (_hc : 1 ≤ c) (hB : ∀ a ∈ B, a < M) :
    ∑ n ∈ Finset.range N,
        (Erdos1192.f_r
          (((Finset.range c).biUnion (fun t => B.image (fun a => a + (t + 1) * M)) : Finset ℕ) : Set ℕ)
          r n : ℝ) ^ 2 ≤
    (c : ℝ) ^ (2 * r) *
      ∑ m ∈ Finset.range (r * M), (Erdos1192.f_r (B : Set ℕ) r m : ℝ) ^ 2 := by
  let S : ℕ → Finset ℕ := fun t => B.image (fun a => a + (t + 1) * M)
  let L : ℕ := (c + 1) * M
  let Mbig : ℕ := max N (r * L + 1)
  have hNM : N ≤ Mbig := le_max_left _ _
  have hMbig : r * L < Mbig := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hSle : ∀ t < c, ∀ a ∈ S t, a ≤ L := by
    intro t ht a ha
    rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
    have hbM : b < M := hB b hb
    have hmul : (t + 1) * M ≤ c * M := Nat.mul_le_mul_right M (by omega)
    dsimp only [L]
    have hL : (c + 1) * M = c * M + M := by ring
    omega
  have hsub :
      ∑ n ∈ Finset.range N,
          (Erdos1192.f_r (((Finset.range c).biUnion S : Finset ℕ) : Set ℕ) r n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.range Mbig,
          (Erdos1192.f_r (((Finset.range c).biUnion S : Finset ℕ) : Set ℕ) r n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) (fun _ _ _ => sq_nonneg _)
  have hbi := c2_energy_biUnion_range_le S c r L Mbig hr hMbig hSle (fun _ => (1 : ℝ)) (fun _ _ => zero_lt_one)
  refine le_trans hsub (le_trans hbi ?_)
  have hsum1 : ∑ _k ∈ Finset.range c, (1 : ℝ) = (c : ℝ) := by simp
  rw [hsum1]
  have hinner :
      ∑ t ∈ Finset.range c,
          (∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (S t : Set ℕ) r n : ℝ) ^ 2) /
            (1 : ℝ) ^ (2 * r - 1) ≤
      (c : ℝ) * ∑ m ∈ Finset.range (r * M), (Erdos1192.f_r (B : Set ℕ) r m : ℝ) ^ 2 := by
    calc ∑ t ∈ Finset.range c,
            (∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (S t : Set ℕ) r n : ℝ) ^ 2) /
              (1 : ℝ) ^ (2 * r - 1)
        = ∑ t ∈ Finset.range c,
            ∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (S t : Set ℕ) r n : ℝ) ^ 2 := by
            simp only [one_pow, div_one]
      _ ≤ ∑ _t ∈ Finset.range c,
            ∑ m ∈ Finset.range (r * M), (Erdos1192.f_r (B : Set ℕ) r m : ℝ) ^ 2 :=
            Finset.sum_le_sum fun t _ => c2_energy_shift_le B r M ((t + 1) * M) Mbig hr hB
      _ = (c : ℝ) * ∑ m ∈ Finset.range (r * M), (Erdos1192.f_r (B : Set ℕ) r m : ℝ) ^ 2 := by
            simp
  have hc0 : (0 : ℝ) ≤ (c : ℝ) ^ (2 * r - 1) := pow_nonneg (Nat.cast_nonneg c) _
  have hmul := mul_le_mul_of_nonneg_left hinner hc0
  refine le_trans hmul ?_
  have hpow : (c : ℝ) ^ (2 * r - 1) * (c : ℝ) = (c : ℝ) ^ (2 * r) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [← mul_assoc, hpow]

def c2_HasModularBlockFamily (r : ℕ) : Prop :=
  ∃ (R : ℕ) (C : ℝ) (M : ℕ → ℕ) (B : ℕ → Finset ℕ),
    2 ≤ R ∧ 0 ≤ C ∧ 0 < M 0 ∧
    (∀ k, 2 * M k ≤ M (k + 1)) ∧
    (∀ k, M (k + 1) ≤ R * M k) ∧
    (∀ k, ∀ a ∈ B k, a < M k) ∧
    (∀ k, ∀ m < M k, ∃ v : Fin r → ℕ, (∀ i, v i ∈ B k) ∧ (∑ i, v i) % M k = m) ∧
    (∀ k, ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r (B k : Set ℕ) r m : ℝ) ^ 2 ≤ C * (M k : ℝ))

lemma c2_exists_basis_of_modular_blocks (r : ℕ) (hr : 2 ≤ r)
    (hfam : c2_HasModularBlockFamily r) :
    ∃ A : Set ℕ,
      (∀ᶠ n in Filter.atTop, Erdos1192.f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2) =O[Filter.atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  rcases hfam with ⟨R, C, M, B, hR, hC, hM0, hM2, hMR, hBlt, hBcov, hBener⟩
  have hr1 : 1 ≤ r := by omega
  have hMpow : ∀ d k, 2 ^ d * M k ≤ M (k + d) := by
    intro d
    induction d with
    | zero => intro k; simp
    | succ d ih =>
      intro k
      have h1 := ih k
      have h2 := hM2 (k + d)
      calc 2 ^ (d + 1) * M k = 2 * (2 ^ d * M k) := by ring
        _ ≤ 2 * M (k + d) := Nat.mul_le_mul_left 2 h1
        _ ≤ M (k + d + 1) := h2
  have hMpos : ∀ k, 0 < M k := by
    intro k
    have h := hMpow k 0
    rw [zero_add] at h
    have h2 : 0 < 2 ^ k * M 0 := Nat.mul_pos (pow_pos (by omega) k) hM0
    exact lt_of_lt_of_le h2 h
  have hMmono : ∀ i j, i ≤ j → M i ≤ M j := by
    intro i j hij
    have h := hMpow (j - i) i
    rw [Nat.add_sub_of_le hij] at h
    have h1 : 1 ≤ 2 ^ (j - i) := Nat.one_le_pow _ _ (by omega)
    exact le_trans (by simpa using Nat.mul_le_mul_right (M i) h1) h
  have hMunb : ∀ n, ∃ k, n < M k := by
    intro n
    refine ⟨n, ?_⟩
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ n * M 0 := Nat.le_mul_of_pos_right _ hM0
    have h3 : 2 ^ n * M 0 ≤ M n := by simpa using hMpow n 0
    omega
  let c : ℕ := (2 * r - 1) * R
  have hc1 : 1 ≤ c := Nat.mul_pos (by omega) (by omega)
  let Bhat : ℕ → Finset ℕ := fun k =>
    (Finset.range c).biUnion (fun t => (B k).image (fun a => a + (t + 1) * M k))
  let A : Set ℕ := ⋃ k : ℕ, (Bhat k : Set ℕ)
  refine ⟨A, ?_, ?_⟩
  · rw [Filter.eventually_atTop]
    refine ⟨(2 * r - 1) * M 0, fun n hn => ?_⟩
    classical
    have hex : ∃ k, n < (2 * r - 1) * M k := by
      rcases hMunb n with ⟨k, hk⟩
      exact ⟨k, lt_of_lt_of_le hk (Nat.le_mul_of_pos_left _ (by omega))⟩
    let k1 : ℕ := Nat.find hex
    have hk1_lt : n < (2 * r - 1) * M k1 := Nat.find_spec hex
    have hk1_pos : 0 < k1 := by
      by_contra h0
      have hk0 : k1 = 0 := by omega
      rw [hk0] at hk1_lt
      omega
    let k : ℕ := k1 - 1
    have hk_eq : k + 1 = k1 := by omega
    have hk_le : (2 * r - 1) * M k ≤ n := by
      have hmin := Nat.find_min hex (show k < k1 by omega)
      omega
    have hk_lt : n < (c + r) * M k := by
      have h1 : (2 * r - 1) * M (k + 1) ≤ (2 * r - 1) * (R * M k) :=
        Nat.mul_le_mul_left _ (hMR k)
      have h2 : (2 * r - 1) * (R * M k) = c * M k := by
        dsimp only [c]; ring
      have h3 : c * M k < (c + r) * M k := by
        rw [add_mul]
        have : 0 < r * M k := Nat.mul_pos (by omega) (hMpos k)
        omega
      rw [← hk_eq] at hk1_lt
      omega
    have hpos := c2_shifted_copies_covers (B k) r (M k) c n hr1 (hMpos k) hc1
      (hBlt k) (hBcov k) hk_le hk_lt
    have hsub : (Bhat k : Set ℕ) ⊆ A := Set.subset_iUnion (fun j => (Bhat j : Set ℕ)) k
    exact lt_of_lt_of_le hpos (c2_f_r_mono hsub r n)
  · rcases c2_geom_weight_exists r hr1 2 one_lt_two with ⟨theta, hth0, hth1, hth_prod⟩
    let q : ℝ := (2 * theta ^ (2 * r - 1))⁻¹
    have hq0 : 0 ≤ q := by
      dsimp only [q]
      positivity
    have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hth_prod
    let Kconst : ℝ := (1 / (1 - theta)) ^ (2 * r - 1) * ((c : ℝ) ^ (2 * r) * C) * (1 / (1 - q))
    rw [Asymptotics.isBigO_iff]
    refine ⟨Kconst, Filter.eventually_atTop.mpr ⟨M 0, fun x hx => ?_⟩⟩
    classical
    have hex : ∃ k, x < M k := hMunb x
    let k1 : ℕ := Nat.find hex
    have hk1_lt : x < M k1 := Nat.find_spec hex
    have hk1_pos : 0 < k1 := by
      by_contra h0
      have hk0 : k1 = 0 := by omega
      rw [hk0] at hk1_lt
      omega
    let K : ℕ := k1 - 1
    have hK_eq : K + 1 = k1 := by omega
    have hMK_le : M K ≤ x := by
      have hmin := Nat.find_min hex (show K < k1 by omega)
      omega
    let U : Finset ℕ := (Finset.range (K + 1)).biUnion Bhat
    have hA_sub : A ∩ Set.Iic x ⊆ (U : Set ℕ) := by
      intro a ⟨haA, hax⟩
      rcases Set.mem_iUnion.mp haA with ⟨k, hak⟩
      have haBhat : a ∈ Bhat k := hak
      rcases Finset.mem_biUnion.mp haBhat with ⟨t, _, hat⟩
      rcases Finset.mem_image.mp hat with ⟨b, _, rfl⟩
      have hMk_le : M k ≤ b + (t + 1) * M k := by
        have : M k ≤ (t + 1) * M k := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hax' : b + (t + 1) * M k ≤ x := hax
      have hk_lt : k < K + 1 := by
        by_contra hge
        have h1 : M (K + 1) ≤ M k := hMmono (K + 1) k (by omega)
        rw [hK_eq] at h1
        omega
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, haBhat⟩)
    have hsum_le_U :
        ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r (U : Set ℕ) r n : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnx : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [c1_f_r_eq_inter_Iic A r n x hnx]
      have hm : Erdos1192.f_r (A ∩ Set.Iic x) r n ≤ Erdos1192.f_r (U : Set ℕ) r n :=
        c2_f_r_mono hA_sub r n
      have hmR : (Erdos1192.f_r (A ∩ Set.Iic x) r n : ℝ) ≤ (Erdos1192.f_r (U : Set ℕ) r n : ℝ) := by
        exact_mod_cast hm
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmR 2
    let L : ℕ := (c + 1) * M K
    let Mbig : ℕ := max (x + 1) (r * L + 1)
    have hxMbig : x + 1 ≤ Mbig := le_max_left _ _
    have hrLMbig : r * L < Mbig := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have hBhat_le : ∀ k < K + 1, ∀ a ∈ Bhat k, a ≤ L := by
      intro k hk a ha
      rcases Finset.mem_biUnion.mp ha with ⟨t, ht, hat⟩
      rcases Finset.mem_image.mp hat with ⟨b, hb, rfl⟩
      have ht' : t < c := Finset.mem_range.mp ht
      have hb' : b < M k := hBlt k b hb
      have hMkK : M k ≤ M K := hMmono k K (by omega)
      have h1 : (t + 1) * M k ≤ c * M k := Nat.mul_le_mul_right _ (by omega)
      have h2 : (c + 1) * M k = c * M k + M k := by ring
      have h3 : (c + 1) * M k ≤ (c + 1) * M K := Nat.mul_le_mul_left _ hMkK
      dsimp only [L]
      omega
    let w : ℕ → ℝ := fun k => theta ^ (K - k)
    have hw_pos : ∀ k < K + 1, 0 < w k := fun k _ => pow_pos hth0 _
    have hU_sub :
        ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r (U : Set ℕ) r n : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (U : Set ℕ) r n : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hxMbig) (fun _ _ _ => sq_nonneg _)
    have hbi := c2_energy_biUnion_range_le Bhat (K + 1) r L Mbig hr1 hrLMbig hBhat_le w hw_pos
    have hw_sum : (∑ k ∈ Finset.range (K + 1), w k) ^ (2 * r - 1) ≤
        (1 / (1 - theta)) ^ (2 * r - 1) := by
      have h1 := c2_geom_rev_sum_le theta (le_of_lt hth0) hth1 K
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => le_of_lt (pow_pos hth0 _)) h1 _
    have hinner :
        ∑ k ∈ Finset.range (K + 1),
          (∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (Bhat k : Set ℕ) r n : ℝ) ^ 2) /
            w k ^ (2 * r - 1) ≤
        ((c : ℝ) ^ (2 * r) * C) * (1 / (1 - q)) * (M K : ℝ) := by
      have hterm : ∀ k ∈ Finset.range (K + 1),
          (∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (Bhat k : Set ℕ) r n : ℝ) ^ 2) /
            w k ^ (2 * r - 1) ≤
          ((c : ℝ) ^ (2 * r) * C) * (M K : ℝ) * q ^ (K - k) := by
        intro k hk
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hE1 := c2_shifted_copies_energy_le (B k) r (M k) c Mbig hr1 hc1 (hBlt k)
        have hE2 := mul_le_mul_of_nonneg_left (hBener k) (pow_nonneg (Nat.cast_nonneg c) (2 * r))
        have hE : ∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (Bhat k : Set ℕ) r n : ℝ) ^ 2 ≤
            (c : ℝ) ^ (2 * r) * (C * (M k : ℝ)) := le_trans hE1 hE2
        have hMstepN : 2 ^ (K - k) * M k ≤ M K := by
          have h := hMpow (K - k) k
          rwa [Nat.add_sub_of_le hkK] at h
        have hMstepR : (2 : ℝ) ^ (K - k) * (M k : ℝ) ≤ (M K : ℝ) := by
          exact_mod_cast hMstepN
        have hMk_le : (M k : ℝ) ≤ (M K : ℝ) / (2 : ℝ) ^ (K - k) := by
          rw [le_div_iff₀ (pow_pos (by norm_num) _), mul_comm]
          exact hMstepR
        have hC0 : 0 ≤ (c : ℝ) ^ (2 * r) * C := mul_nonneg (pow_nonneg (Nat.cast_nonneg c) _) hC
        have hE' : ∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (Bhat k : Set ℕ) r n : ℝ) ^ 2 ≤
            ((c : ℝ) ^ (2 * r) * C) * ((M K : ℝ) / (2 : ℝ) ^ (K - k)) := by
          calc ∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (Bhat k : Set ℕ) r n : ℝ) ^ 2
              ≤ (c : ℝ) ^ (2 * r) * (C * (M k : ℝ)) := hE
            _ = ((c : ℝ) ^ (2 * r) * C) * (M k : ℝ) := by ring
            _ ≤ ((c : ℝ) ^ (2 * r) * C) * ((M K : ℝ) / (2 : ℝ) ^ (K - k)) :=
                mul_le_mul_of_nonneg_left hMk_le hC0
        have hwk_pos : 0 < w k ^ (2 * r - 1) := pow_pos (pow_pos hth0 _) _
        have hdiv := div_le_div_of_nonneg_right hE' (le_of_lt hwk_pos)
        refine le_trans hdiv ?_
        have hEq :
            (((c : ℝ) ^ (2 * r) * C) * ((M K : ℝ) / (2 : ℝ) ^ (K - k))) / w k ^ (2 * r - 1) =
            ((c : ℝ) ^ (2 * r) * C) * (M K : ℝ) * q ^ (K - k) := by
          dsimp only [w, q]
          have hD2 : (theta ^ (2 * r - 1)) ^ (K - k) ≠ 0 :=
            pow_ne_zero _ (pow_ne_zero _ (ne_of_gt hth0))
          rw [← pow_mul, mul_comm (K - k) (2 * r - 1), pow_mul, inv_pow, mul_pow]
          field_simp
          ring
        exact le_of_eq hEq
      calc ∑ k ∈ Finset.range (K + 1),
              (∑ n ∈ Finset.range Mbig, (Erdos1192.f_r (Bhat k : Set ℕ) r n : ℝ) ^ 2) /
                w k ^ (2 * r - 1)
          ≤ ∑ k ∈ Finset.range (K + 1),
              ((c : ℝ) ^ (2 * r) * C) * (M K : ℝ) * q ^ (K - k) := Finset.sum_le_sum hterm
        _ = ((c : ℝ) ^ (2 * r) * C) * (M K : ℝ) * ∑ k ∈ Finset.range (K + 1), q ^ (K - k) := by
              rw [← Finset.mul_sum]
        _ ≤ ((c : ℝ) ^ (2 * r) * C) * (M K : ℝ) * (1 / (1 - q)) := by
              refine mul_le_mul_of_nonneg_left (c2_geom_rev_sum_le q hq0 hq1 K) ?_
              exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg c) _) hC) (Nat.cast_nonneg _)
        _ = ((c : ℝ) ^ (2 * r) * C) * (1 / (1 - q)) * (M K : ℝ) := by ring
    have htot :
        ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2 ≤ Kconst * (x : ℝ) := by
      have h1 : ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2 ≤
          (1 / (1 - theta)) ^ (2 * r - 1) * (((c : ℝ) ^ (2 * r) * C) * (1 / (1 - q)) * (M K : ℝ)) := by
        refine le_trans hsum_le_U (le_trans hU_sub (le_trans hbi ?_))
        refine mul_le_mul hw_sum hinner ?_ ?_
        · exact Finset.sum_nonneg fun k _ =>
            div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt (pow_pos (pow_pos hth0 _) _))
        · exact pow_nonneg (div_nonneg zero_le_one (by linarith)) _
      have h2 : (M K : ℝ) ≤ (x : ℝ) := by exact_mod_cast hMK_le
      have hK0 : 0 ≤ Kconst := by
        dsimp only [Kconst]
        have h1t : 0 < 1 - theta := by linarith
        have h1q : 0 < 1 - q := by linarith
        positivity
      calc ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2
          ≤ (1 / (1 - theta)) ^ (2 * r - 1) * (((c : ℝ) ^ (2 * r) * C) * (1 / (1 - q)) * (M K : ℝ)) := h1
        _ = Kconst * (M K : ℝ) := by dsimp only [Kconst]; ring
        _ ≤ Kconst * (x : ℝ) := mul_le_mul_of_nonneg_left h2 hK0
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg hsum_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg x)]
    exact htot

lemma c3_probe_bertrand (n : ℕ) (hn : n ≠ 0) : ∃ p, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n :=
  Nat.exists_prime_lt_and_le_two_mul n hn

lemma c3_probe_zmod (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  omega

lemma c3_geom_prime_seq :
    ∃ p : ℕ → ℕ, (∀ k, Nat.Prime (p k)) ∧ (∀ k, 5 ≤ p k) ∧
      (∀ k, 2 * (p k) ^ 2 ≤ (p (k + 1)) ^ 2) ∧ (∀ k, (p (k + 1)) ^ 2 ≤ 16 * (p k) ^ 2) := by
  let step : ∀ n : ℕ, 5 ≤ n → { q : ℕ // Nat.Prime q ∧ 2 * n < q ∧ q ≤ 4 * n } := fun n hn =>
    have hne : 2 * n ≠ 0 := by omega
    let q := Classical.choose (Nat.exists_prime_lt_and_le_two_mul (2 * n) hne)
    have hq := Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (2 * n) hne)
    ⟨q, hq.1, hq.2.1, by omega⟩
  let seq : ℕ → { q : ℕ // Nat.Prime q ∧ 5 ≤ q } :=
    Nat.rec ⟨5, by norm_num, le_rfl⟩ (fun _ prev =>
      let nxt := step prev.1 prev.2.2
      ⟨nxt.1, nxt.2.1, by have := prev.2.2; have := nxt.2.2.1; omega⟩)
  refine ⟨fun k => (seq k).1, fun k => (seq k).2.1, fun k => (seq k).2.2, ?_, ?_⟩
  · intro k
    have hlt : 2 * (seq k).1 < (seq (k + 1)).1 := (step (seq k).1 (seq k).2.2).2.2.1
    nlinarith
  · intro k
    have hle : (seq (k + 1)).1 ≤ 4 * (seq k).1 := (step (seq k).1 (seq k).2.2).2.2.2
    nlinarith

def c3_quadElem (p : ℕ) (a b c : ZMod p) (x : ZMod p) : ℕ :=
  x.val + p * (a * x ^ 2 + b * x + c).val

def c3_quadBranch (p : ℕ) [NeZero p] (a b c : ZMod p) : Finset ℕ :=
  Finset.univ.image (c3_quadElem p a b c)

lemma c3_quadElem_lt (p : ℕ) [NeZero p] (a b c x : ZMod p) :
    c3_quadElem p a b c x < p ^ 2 := by
  unfold c3_quadElem
  have hx : x.val < p := ZMod.val_lt x
  have hq : (a * x ^ 2 + b * x + c).val < p := ZMod.val_lt _
  nlinarith

lemma c3_zmod_quad_roots_le_two (p : ℕ) [Fact p.Prime] (a b c : ZMod p)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter (fun x : ZMod p => a * x ^ 2 + b * x + c = 0)).card ≤ 2 := by
  set S := Finset.univ.filter (fun x : ZMod p => a * x ^ 2 + b * x + c = 0)
  by_cases h0 : S = ∅
  · rw [h0]; simp only [Finset.card_empty]; omega
  · obtain ⟨x1, hx1⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have h1 : a * x1 ^ 2 + b * x1 + c = 0 := (Finset.mem_filter.mp hx1).2
    by_cases h1only : ∀ x ∈ S, x = x1
    · have hsub : S ⊆ {x1} := fun x hx => Finset.mem_singleton.mpr (h1only x hx)
      exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton]; omega)
    · push_neg at h1only
      obtain ⟨x2, hx2, hx2ne⟩ := h1only
      have h2 : a * x2 ^ 2 + b * x2 + c = 0 := (Finset.mem_filter.mp hx2).2
      have hdiff12 : (x2 - x1) * (a * (x2 + x1) + b) = 0 := by linear_combination h2 - h1
      have hlin12 : a * (x2 + x1) + b = 0 :=
        (mul_eq_zero.mp hdiff12).resolve_left (sub_ne_zero.mpr hx2ne)
      have ha : a ≠ 0 := by
        rcases hab with ha | hb
        · exact ha
        · intro ha0; rw [ha0, zero_mul, zero_add] at hlin12; exact hb hlin12
      have hsub : S ⊆ {x1, x2} := by
        intro x hx
        by_cases hxx1 : x = x1
        · exact Finset.mem_insert.mpr (Or.inl hxx1)
        · have hx0 : a * x ^ 2 + b * x + c = 0 := (Finset.mem_filter.mp hx).2
          have hdiff : (x - x1) * (a * (x + x1) + b) = 0 := by linear_combination hx0 - h1
          have hlin : a * (x + x1) + b = 0 :=
            (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hxx1)
          have hmul : a * (x - x2) = 0 := by linear_combination hlin - hlin12
          have hxx2 : x = x2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hxx2))
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

lemma c3_nat_mod_eq_of_zmod_eq (p t w : ℕ) [NeZero p] (hw : w < p)
    (h : (t : ZMod p) = (w : ZMod p)) : t % p = w := by
  have h1 : ((t : ZMod p)).val = ((w : ZMod p)).val := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hw] at h1
  exact h1

lemma c3_pair_count_le_p (p : ℕ) [NeZero p] (a1 b1 c1 a2 b2 c2 : ZMod p) (n : ℕ) :
    (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      c3_quadElem p a1 b1 c1 xy.1 + c3_quadElem p a2 b2 c2 xy.2 = n)).card ≤ p := by
  set S := Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    c3_quadElem p a1 b1 c1 xy.1 + c3_quadElem p a2 b2 c2 xy.2 = n)
  have hinj : Set.InjOn Prod.fst (S : Set (ZMod p × ZMod p)) := by
    intro u hu v hv huv
    have hu' : c3_quadElem p a1 b1 c1 u.1 + c3_quadElem p a2 b2 c2 u.2 = n :=
      (Finset.mem_filter.mp hu).2
    have hv' : c3_quadElem p a1 b1 c1 v.1 + c3_quadElem p a2 b2 c2 v.2 = n :=
      (Finset.mem_filter.mp hv).2
    have hsum : ∀ xy : ZMod p × ZMod p,
        c3_quadElem p a1 b1 c1 xy.1 + c3_quadElem p a2 b2 c2 xy.2 = n →
        xy.1 + xy.2 = (n : ZMod p) := by
      intro xy hxy
      have hcast : ((c3_quadElem p a1 b1 c1 xy.1 + c3_quadElem p a2 b2 c2 xy.2 : ℕ) : ZMod p) =
          (n : ZMod p) := congrArg Nat.cast hxy
      unfold c3_quadElem at hcast
      push_cast at hcast
      simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at hcast
      exact hcast
    have h1 := hsum u hu'
    have h2 := hsum v hv'
    have h2eq : u.2 = v.2 := by
      rw [huv] at h1
      exact add_left_cancel (h1.trans h2.symm)
    exact Prod.ext huv h2eq
  calc
    S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = p := ZMod.card p

lemma c3_add_mul_mod_sq (p z t : ℕ) (hz : z < p) :
    (z + p * t) % p ^ 2 = z + p * (t % p) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by omega)
  have hlt : z + p * (t % p) < p ^ 2 := by
    have hmod : t % p < p := Nat.mod_lt t hp
    nlinarith
  have heq : z + p * t = z + p * (t % p) + p ^ 2 * (t / p) := by
    have hdiv := Nat.mod_add_div t p
    calc
      z + p * t = z + p * (t % p + p * (t / p)) := by rw [hdiv]
      _ = z + p * (t % p) + p ^ 2 * (t / p) := by ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma c3_pair_quad_eq (p : ℕ) [NeZero p] (a1 b1 c1 a2 b2 c2 : ZMod p) (n : ℕ)
    (x y : ZMod p) (h : c3_quadElem p a1 b1 c1 x + c3_quadElem p a2 b2 c2 y = n) :
    y = (n : ZMod p) - x ∧
    ∃ eps : Fin 2,
      (a1 + a2) * x ^ 2 + (b1 - b2 - 2 * a2 * (n : ZMod p)) * x +
        (a2 * (n : ZMod p) ^ 2 + b2 * (n : ZMod p) + c1 + c2 +
          (eps.1 : ZMod p) - ((n / p : ℕ) : ZMod p)) = 0 := by
  have hcast : ((c3_quadElem p a1 b1 c1 x + c3_quadElem p a2 b2 c2 y : ℕ) : ZMod p) =
      (n : ZMod p) := congrArg Nat.cast h
  have hy : y = (n : ZMod p) - x := by
    unfold c3_quadElem at hcast
    push_cast at hcast
    simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination hcast
  refine ⟨hy, ?_⟩
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hxy_lt : x.val + y.val < 2 * p := by
    have hx := ZMod.val_lt x
    have hy' := ZMod.val_lt y
    omega
  have heps_lt : (x.val + y.val) / p < 2 := Nat.div_lt_of_lt_mul (by omega)
  refine ⟨⟨(x.val + y.val) / p, heps_lt⟩, ?_⟩
  set q1 : ZMod p := a1 * x ^ 2 + b1 * x + c1
  set q2 : ZMod p := a2 * y ^ 2 + b2 * y + c2
  have hn_eq : n = (x.val + y.val) + p * (q1.val + q2.val) := by
    rw [← h]
    unfold c3_quadElem
    change x.val + p * q1.val + (y.val + p * q2.val) = x.val + y.val + p * (q1.val + q2.val)
    ring
  have hdiv : n / p = (x.val + y.val) / p + (q1.val + q2.val) := by
    rw [hn_eq, Nat.add_mul_div_left _ _ hp]
  have hdiv_cast : ((n / p : ℕ) : ZMod p) =
      (((x.val + y.val) / p : ℕ) : ZMod p) + q1 + q2 := by
    have h' := congrArg (Nat.cast : ℕ → ZMod p) hdiv
    push_cast at h'
    simp only [ZMod.natCast_zmod_val] at h'
    linear_combination h'
  have hq : q1 + q2 =
      (a1 + a2) * x ^ 2 + (b1 - b2 - 2 * a2 * (n : ZMod p)) * x +
        (a2 * (n : ZMod p) ^ 2 + b2 * (n : ZMod p) + c1 + c2) := by
    change (a1 * x ^ 2 + b1 * x + c1) + (a2 * y ^ 2 + b2 * y + c2) = _
    rw [hy]
    ring
  change (a1 + a2) * x ^ 2 + (b1 - b2 - 2 * a2 * (n : ZMod p)) * x +
    (a2 * (n : ZMod p) ^ 2 + b2 * (n : ZMod p) + c1 + c2 +
      (((x.val + y.val) / p : ℕ) : ZMod p) - ((n / p : ℕ) : ZMod p)) = 0
  linear_combination -hq - hdiv_cast

lemma c3_pair_count_le_four (p : ℕ) [Fact p.Prime] (a1 b1 c1 a2 b2 c2 : ZMod p) (n : ℕ)
    (hne : a1 + a2 ≠ 0 ∨ b1 - b2 - 2 * a2 * (n : ZMod p) ≠ 0) :
    (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      c3_quadElem p a1 b1 c1 xy.1 + c3_quadElem p a2 b2 c2 xy.2 = n)).card ≤ 4 := by
  set S := Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    c3_quadElem p a1 b1 c1 xy.1 + c3_quadElem p a2 b2 c2 xy.2 = n)
  set A : ZMod p := a1 + a2
  set B : ZMod p := b1 - b2 - 2 * a2 * (n : ZMod p)
  set C0 : ZMod p := a2 * (n : ZMod p) ^ 2 + b2 * (n : ZMod p) + c1 + c2 - ((n / p : ℕ) : ZMod p)
  set R0 := Finset.univ.filter (fun x : ZMod p => A * x ^ 2 + B * x + C0 = 0)
  set R1 := Finset.univ.filter (fun x : ZMod p => A * x ^ 2 + B * x + (C0 + 1) = 0)
  have hinj : Set.InjOn Prod.fst (S : Set (ZMod p × ZMod p)) := by
    intro u hu v hv huv
    have hu' := (c3_pair_quad_eq p a1 b1 c1 a2 b2 c2 n u.1 u.2 (Finset.mem_filter.mp hu).2).1
    have hv' := (c3_pair_quad_eq p a1 b1 c1 a2 b2 c2 n v.1 v.2 (Finset.mem_filter.mp hv).2).1
    exact Prod.ext huv (by rw [hu', hv', huv])
  have hsub : S.image Prod.fst ⊆ R0 ∪ R1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨xy, hxy, rfl⟩
    obtain ⟨_, eps, heps⟩ := c3_pair_quad_eq p a1 b1 c1 a2 b2 c2 n xy.1 xy.2 (Finset.mem_filter.mp hxy).2
    fin_cases eps
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change A * xy.1 ^ 2 + B * xy.1 + C0 = 0
      dsimp only [A, B, C0]
      simp only [Fin.zero_eta, Fin.val_zero, Nat.cast_zero] at heps
      linear_combination heps
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change A * xy.1 ^ 2 + B * xy.1 + (C0 + 1) = 0
      dsimp only [A, B, C0]
      simp only [Fin.mk_one, Fin.val_one, Nat.cast_one] at heps
      linear_combination heps
  have hR0 : R0.card ≤ 2 := c3_zmod_quad_roots_le_two p A B C0 hne
  have hR1 : R1.card ≤ 2 := c3_zmod_quad_roots_le_two p A B (C0 + 1) hne
  calc
    S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (R0 ∪ R1).card := Finset.card_le_card hsub
    _ ≤ R0.card + R1.card := Finset.card_union_le R0 R1
    _ ≤ 4 := by omega

def c3_branchParam (p : ℕ) : Fin 5 → ZMod p × ZMod p × ZMod p
  | ⟨0, _⟩ => (1, 0, 0)
  | ⟨1, _⟩ => (-1, 0, 0)
  | ⟨2, _⟩ => (-1, 0, -1)
  | ⟨3, _⟩ => (-1, 2, -1)
  | ⟨4, _⟩ => (-1, 2, -2)

lemma c3_f_r_two_le_sum_pairs (p : ℕ) [NeZero p] (n : ℕ) :
    let B : Finset ℕ := Finset.univ.biUnion (fun i : Fin 5 =>
      let abc := c3_branchParam p i
      c3_quadBranch p abc.1 abc.2.1 abc.2.2)
    Erdos1192.f_r (B : Set ℕ) 2 n ≤
      ∑ ij : Fin 5 × Fin 5,
        (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
          let abc1 := c3_branchParam p ij.1
          let abc2 := c3_branchParam p ij.2
          c3_quadElem p abc1.1 abc1.2.1 abc1.2.2 xy.1 +
          c3_quadElem p abc2.1 abc2.2.1 abc2.2.2 xy.2 = n)).card := by
  intro B
  rw [c4_f_r_eq_card_finset]
  set T := Finset.univ.filter (fun v : Fin 2 → B => ∑ i, (v i : ℕ) = n)
  set P := (B ×ˢ B).filter (fun ab => ab.1 + ab.2 = n)
  have hT_le_P : T.card ≤ P.card := by
    let f : (Fin 2 → B) → ℕ × ℕ := fun v => ((v 0 : ℕ), (v 1 : ℕ))
    have hinj : Set.InjOn f (T : Set (Fin 2 → B)) := by
      intro u _ v _ huv
      have h0 : (u 0 : ℕ) = (v 0 : ℕ) := congrArg Prod.fst huv
      have h1 : (u 1 : ℕ) = (v 1 : ℕ) := congrArg Prod.snd huv
      funext i
      fin_cases i
      · exact Subtype.ext h0
      · exact Subtype.ext h1
    have hsub : T.image f ⊆ P := by
      intro ab hab
      rcases Finset.mem_image.mp hab with ⟨v, hv, rfl⟩
      have hvsum : ∑ i : Fin 2, (v i : ℕ) = n := (Finset.mem_filter.mp hv).2
      rw [Fin.sum_univ_two] at hvsum
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(v 0).2, (v 1).2⟩, hvsum⟩
    calc
      T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.card := Finset.card_le_card hsub
  have hP_le : P.card ≤
      ∑ ij : Fin 5 × Fin 5,
        (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
          let abc1 := c3_branchParam p ij.1
          let abc2 := c3_branchParam p ij.2
          c3_quadElem p abc1.1 abc1.2.1 abc1.2.2 xy.1 +
          c3_quadElem p abc2.1 abc2.2.1 abc2.2.2 xy.2 = n)).card := by
    let g : Fin 5 × Fin 5 → Finset (ℕ × ℕ) := fun ij =>
      let abc1 := c3_branchParam p ij.1
      let abc2 := c3_branchParam p ij.2
      (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        c3_quadElem p abc1.1 abc1.2.1 abc1.2.2 xy.1 +
        c3_quadElem p abc2.1 abc2.2.1 abc2.2.2 xy.2 = n)).image (fun xy =>
        (c3_quadElem p abc1.1 abc1.2.1 abc1.2.2 xy.1,
         c3_quadElem p abc2.1 abc2.2.1 abc2.2.2 xy.2))
    have hcov : P ⊆ Finset.univ.biUnion g := by
      intro ab hab
      have hab_mem := Finset.mem_filter.mp hab
      have haB : ab.1 ∈ B := (Finset.mem_product.mp hab_mem.1).1
      have hbB : ab.2 ∈ B := (Finset.mem_product.mp hab_mem.1).2
      rcases Finset.mem_biUnion.mp haB with ⟨i, _, hai⟩
      rcases Finset.mem_biUnion.mp hbB with ⟨j, _, hbj⟩
      unfold c3_quadBranch at hai hbj
      rcases Finset.mem_image.mp hai with ⟨x, _, hx⟩
      rcases Finset.mem_image.mp hbj with ⟨y, _, hy⟩
      refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨(x, y), ?_, Prod.ext hx hy⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hx, hy]
      exact hab_mem.2
    calc
      P.card ≤ (Finset.univ.biUnion g).card := Finset.card_le_card hcov
      _ ≤ ∑ ij : Fin 5 × Fin 5, (g ij).card := Finset.card_biUnion_le
      _ ≤ ∑ ij : Fin 5 × Fin 5,
            (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
              let abc1 := c3_branchParam p ij.1
              let abc2 := c3_branchParam p ij.2
              c3_quadElem p abc1.1 abc1.2.1 abc1.2.2 xy.1 +
              c3_quadElem p abc2.1 abc2.2.1 abc2.2.2 xy.2 = n)).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
  exact hT_le_P.trans hP_le

lemma c4_pair_energy_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (a1 b1 c1 a2 b2 c2 : ZMod p) (ha2 : a2 ≠ 0) :
    ∑ n ∈ Finset.range (2 * p ^ 2),
      ((Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        c3_quadElem p a1 b1 c1 xy.1 + c3_quadElem p a2 b2 c2 xy.2 = n)).card) ^ 2
    ≤ 5 * p ^ 2 := by
  classical
  let f : ZMod p × ZMod p → ℕ := fun xy =>
    c3_quadElem p a1 b1 c1 xy.1 + c3_quadElem p a2 b2 c2 xy.2
  let N : ℕ → ℕ := fun n => (Finset.univ.filter (fun xy => f xy = n)).card
  let P : ℕ → Prop := fun n => a1 + a2 ≠ 0 ∨ b1 - b2 - 2 * a2 * (n : ZMod p) ≠ 0
  have hf_lt : ∀ xy : ZMod p × ZMod p, f xy ∈ Finset.range (2 * p ^ 2) := by
    intro xy
    rw [Finset.mem_range]
    dsimp only [f]
    have h1 := c3_quadElem_lt p a1 b1 c1 xy.1
    have h2 := c3_quadElem_lt p a2 b2 c2 xy.2
    omega
  have hsum_all : ∑ n ∈ Finset.range (2 * p ^ 2), N n = p ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (t := Finset.range (2 * p ^ 2)) (f := f) (fun xy _ => hf_lt xy)
    rw [← hfib, Finset.card_univ, Fintype.card_prod, ZMod.card p, sq]
  change ∑ n ∈ Finset.range (2 * p ^ 2), (N n) ^ 2 ≤ 5 * p ^ 2
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * p ^ 2)) P]
  have hgood : ∑ n ∈ (Finset.range (2 * p ^ 2)).filter P, (N n) ^ 2 ≤ 4 * p ^ 2 := by
    calc ∑ n ∈ (Finset.range (2 * p ^ 2)).filter P, (N n) ^ 2
        ≤ ∑ n ∈ (Finset.range (2 * p ^ 2)).filter P, 4 * N n := by
          apply Finset.sum_le_sum
          intro n hn
          have h4 : N n ≤ 4 := c3_pair_count_le_four p a1 b1 c1 a2 b2 c2 n
            (Finset.mem_filter.mp hn).2
          rw [sq]
          exact Nat.mul_le_mul_right (N n) h4
      _ = 4 * ∑ n ∈ (Finset.range (2 * p ^ 2)).filter P, N n := by
          rw [Finset.mul_sum]
      _ ≤ 4 * ∑ n ∈ Finset.range (2 * p ^ 2), N n := by
          apply Nat.mul_le_mul_left
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 4 * p ^ 2 := by rw [hsum_all]
  have hbad : ∑ n ∈ (Finset.range (2 * p ^ 2)).filter (fun n => ¬ P n), (N n) ^ 2 ≤ p ^ 2 := by
    let n0 : ZMod p := (b1 - b2) * (2 * a2)⁻¹
    let T : Finset (ZMod p × ZMod p) := Finset.univ.image (fun x : ZMod p => (x, n0 - x))
    have hT_card : T.card ≤ p := by
      calc T.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
        _ = p := by rw [Finset.card_univ, ZMod.card p]
    have h2a2 : (2 : ZMod p) * a2 ≠ 0 := mul_ne_zero (c3_probe_zmod p hp5) ha2
    have hbad_sum : ∑ n ∈ (Finset.range (2 * p ^ 2)).filter (fun n => ¬ P n), N n ≤ p := by
      calc ∑ n ∈ (Finset.range (2 * p ^ 2)).filter (fun n => ¬ P n), N n
          ≤ ∑ n ∈ (Finset.range (2 * p ^ 2)).filter (fun n => ¬ P n),
              (T.filter (fun xy => f xy = n)).card := by
            apply Finset.sum_le_sum
            intro n hn
            have hnotP : ¬ P n := (Finset.mem_filter.mp hn).2
            have heq0 : b1 - b2 - 2 * a2 * (n : ZMod p) = 0 := by
              by_contra hne
              exact hnotP (Or.inr hne)
            have hn_eq : (n : ZMod p) = n0 := by
              have hmul : 2 * a2 * (n : ZMod p) = b1 - b2 := by
                have := sub_eq_zero.mp heq0
                exact this.symm
              dsimp [n0]
              rw [← hmul, mul_assoc, mul_comm (n : ZMod p), ← mul_assoc,
                mul_inv_cancel₀ h2a2, one_mul]
            apply Finset.card_le_card
            intro xy hxy
            have hfxy : f xy = n := (Finset.mem_filter.mp hxy).2
            have hpair := (c3_pair_quad_eq p a1 b1 c1 a2 b2 c2 n xy.1 xy.2 hfxy).1
            rw [Finset.mem_filter]
            refine ⟨?_, hfxy⟩
            rw [Finset.mem_image]
            refine ⟨xy.1, Finset.mem_univ _, ?_⟩
            ext
            · rfl
            · dsimp
              rw [← hn_eq, ← hpair]
        _ ≤ ∑ n ∈ Finset.range (2 * p ^ 2), (T.filter (fun xy => f xy = n)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = T.card := by
            exact (Finset.card_eq_sum_card_fiberwise
              (s := T) (t := Finset.range (2 * p ^ 2)) (f := f) (fun xy _ => hf_lt xy)).symm
        _ ≤ p := hT_card
    calc ∑ n ∈ (Finset.range (2 * p ^ 2)).filter (fun n => ¬ P n), (N n) ^ 2
        ≤ ∑ n ∈ (Finset.range (2 * p ^ 2)).filter (fun n => ¬ P n), p * N n := by
          apply Finset.sum_le_sum
          intro n _
          have hp_le : N n ≤ p := c3_pair_count_le_p p a1 b1 c1 a2 b2 c2 n
          rw [sq]
          exact Nat.mul_le_mul_right (N n) hp_le
      _ = p * ∑ n ∈ (Finset.range (2 * p ^ 2)).filter (fun n => ¬ P n), N n := by
          rw [Finset.mul_sum]
      _ ≤ p * p := Nat.mul_le_mul_left p hbad_sum
      _ = p ^ 2 := by rw [sq]
  calc ∑ x ∈ (Finset.range (2 * p ^ 2)).filter P, (N x) ^ 2 +
        ∑ x ∈ (Finset.range (2 * p ^ 2)).filter (fun n => ¬ P n), (N x) ^ 2
      ≤ 4 * p ^ 2 + p ^ 2 := Nat.add_le_add hgood hbad
    _ = 5 * p ^ 2 := by ring

lemma c5_probe_quadElem (p : ℕ) (a b c x : ZMod p) :
    c3_quadElem p a b c x = x.val + p * (a * x ^ 2 + b * x + c).val := rfl

lemma c5_probe_quadBranch (p : ℕ) [NeZero p] (a b c : ZMod p) :
    c3_quadBranch p a b c = Finset.univ.image (c3_quadElem p a b c) := rfl

lemma _chk_cs (s : Finset (Fin 5 × Fin 5)) (f : Fin 5 × Fin 5 → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 :=
  sq_sum_le_card_mul_sum_sq

lemma _diag_field_alg {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (t : K) :
    let x : K := -(t + 1) * (2 : K)⁻¹
    let y : K := -x
    x + y = 0 ∧
    (1 : K) * x ^ 2 + 0 * x + 0 + ((-1 : K) * y ^ 2 + 2 * y + -1) = t ∧
    (1 : K) * x ^ 2 + 0 * x + 0 + ((-1 : K) * y ^ 2 + 2 * y + -2) + 1 = t := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · field_simp [h2]
    ring
  · field_simp [h2]
    ring

lemma _diag_apply_zmod (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (t : ZMod p) :
    let x : ZMod p := -(t + 1) * (2 : ZMod p)⁻¹
    let y : ZMod p := -x
    x + y = 0 ∧
    (1 : ZMod p) * x ^ 2 + 0 * x + 0 + ((-1 : ZMod p) * y ^ 2 + 2 * y + -1) = t ∧
    (1 : ZMod p) * x ^ 2 + 0 * x + 0 + ((-1 : ZMod p) * y ^ 2 + 2 * y + -2) + 1 = t :=
  _diag_field_alg (c3_probe_zmod p hp5) t

lemma _diag_inst_eq (p : ℕ) [Fact p.Prime] :
    (inferInstance : CommRing (ZMod p)) = (inferInstance : Field (ZMod p)).toCommRing := rfl

lemma _diag_neg_eq (p : ℕ) [Fact p.Prime] :
    (inferInstance : Neg (ZMod p)) = (inferInstance : CommRing (ZMod p)).toNeg := rfl

lemma c5_r2_sum_mod_sq (p : ℕ) [NeZero p] (a1 b1 c1 a2 b2 c2 x y s t : ZMod p)
    (hxy : x + y = s)
    (hP : (a1 * x ^ 2 + b1 * x + c1) + (a2 * y ^ 2 + b2 * y + c2) +
      (if x.val + y.val < p then 0 else 1) = t) :
    (c3_quadElem p a1 b1 c1 x + c3_quadElem p a2 b2 c2 y) % p ^ 2 = s.val + p * t.val := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmod_xy : (x.val + y.val) % p = s.val := by
    apply c3_nat_mod_eq_of_zmod_eq p (x.val + y.val) s.val (ZMod.val_lt s)
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hxy, ZMod.natCast_zmod_val]
  set P1 : ZMod p := a1 * x ^ 2 + b1 * x + c1
  set P2 : ZMod p := a2 * y ^ 2 + b2 * y + c2
  change (x.val + p * P1.val + (y.val + p * P2.val)) % p ^ 2 = s.val + p * t.val
  by_cases hlt : x.val + y.val < p
  · have hxy_val : x.val + y.val = s.val := by
      rw [← hmod_xy, Nat.mod_eq_of_lt hlt]
    have hsum : x.val + p * P1.val + (y.val + p * P2.val) = s.val + p * (P1.val + P2.val) := by
      linarith
    rw [hsum, c3_add_mul_mod_sq p s.val (P1.val + P2.val) (ZMod.val_lt s)]
    have hP' : P1 + P2 = t := by
      simpa [hlt] using hP
    have hmod_P : (P1.val + P2.val) % p = t.val := by
      apply c3_nat_mod_eq_of_zmod_eq p (P1.val + P2.val) t.val (ZMod.val_lt t)
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hP', ZMod.natCast_zmod_val]
    rw [hmod_P]
  · have hx_lt : x.val < p := ZMod.val_lt x
    have hy_lt : y.val < p := ZMod.val_lt y
    have hge : p ≤ x.val + y.val := le_of_not_gt hlt
    have hdiv : (x.val + y.val) / p = 1 := by
      have h1 : 1 * p ≤ x.val + y.val := by omega
      have h2 : x.val + y.val < 2 * p := by omega
      exact Nat.div_eq_of_lt_le h1 h2
    have hxy_val : x.val + y.val = s.val + p := by
      have hdm := Nat.div_add_mod (x.val + y.val) p
      rw [hdiv, hmod_xy] at hdm
      omega
    have hsum : x.val + p * P1.val + (y.val + p * P2.val) = s.val + p * (P1.val + P2.val + 1) := by
      linarith
    rw [hsum, c3_add_mul_mod_sq p s.val (P1.val + P2.val + 1) (ZMod.val_lt s)]
    have hP' : P1 + P2 + 1 = t := by
      simpa [hlt] using hP
    have hmod_P : (P1.val + P2.val + 1) % p = t.val := by
      apply c3_nat_mod_eq_of_zmod_eq p (P1.val + P2.val + 1) t.val (ZMod.val_lt t)
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hP', ZMod.natCast_zmod_val]
    rw [hmod_P]

lemma c5_field_alg_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (t : K) :
    let x : K := -(t + 1) * (2 : K)⁻¹
    let y : K := -x
    x + y = 0 ∧
    (1 : K) * x ^ 2 + 0 * x + 0 + ((-1 : K) * y ^ 2 + 2 * y + -1) = t ∧
    (1 : K) * x ^ 2 + 0 * x + 0 + ((-1 : K) * y ^ 2 + 2 * y + -2) + 1 = t := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · field_simp [h2]
    ring
  · field_simp [h2]
    ring

lemma c5_field_alg_nonzero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {s : K} (hs : s ≠ 0) (t : K) :
    let x : K := (t + s ^ 2) * ((2 : K) * s)⁻¹
    let y : K := s - x
    x + y = s ∧
    (1 : K) * x ^ 2 + 0 * x + 0 + ((-1 : K) * y ^ 2 + 0 * y + 0) = t ∧
    (1 : K) * x ^ 2 + 0 * x + 0 + ((-1 : K) * y ^ 2 + 0 * y + -1) + 1 = t := by
  dsimp only
  have h2s : (2 : K) * s ≠ 0 := mul_ne_zero h2 hs
  refine ⟨by ring, ?_, ?_⟩
  · field_simp [h2s]
    ring
  · field_simp [h2s]
    ring

lemma c5_r2_branch_cover (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : m < p ^ 2) :
    ∃ i j : Fin 5,
      ∃ u ∈ c3_quadBranch p (c3_branchParam p i).1 (c3_branchParam p i).2.1 (c3_branchParam p i).2.2,
      ∃ v ∈ c3_quadBranch p (c3_branchParam p j).1 (c3_branchParam p j).2.1 (c3_branchParam p j).2.2,
      (u + v) % p ^ 2 = m := by
  have hp_pos : 0 < p := by omega
  have hmod_lt : m % p < p := Nat.mod_lt m hp_pos
  have hdiv_lt : m / p < p := by
    rw [Nat.div_lt_iff_lt_mul hp_pos]
    simpa [sq] using hm
  set s : ZMod p := ((m % p : ℕ) : ZMod p)
  set t : ZMod p := ((m / p : ℕ) : ZMod p)
  have hs_val : s.val = m % p := ZMod.val_natCast_of_lt hmod_lt
  have ht_val : t.val = m / p := ZMod.val_natCast_of_lt hdiv_lt
  have hst : s.val + p * t.val = m := by
    rw [hs_val, ht_val]
    exact Nat.mod_add_div m p
  have h2 : (2 : ZMod p) ≠ 0 := c3_probe_zmod p hp5
  by_cases hs : s = 0
  · let x : ZMod p := -(t + 1) * (2 : ZMod p)⁻¹
    let y : ZMod p := -x
    rcases c5_field_alg_zero h2 t with ⟨hxy0, hP0, hP1⟩
    have hxy : x + y = s := hxy0.trans hs.symm
    by_cases hlt : x.val + y.val < p
    · refine ⟨0, 3, c3_quadElem p 1 0 0 x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
        c3_quadElem p (-1) 2 (-1) y, Finset.mem_image_of_mem _ (Finset.mem_univ y), ?_⟩
      rw [← hst]
      apply c5_r2_sum_mod_sq p 1 0 0 (-1) 2 (-1) x y s t hxy
      simp only [hlt, ↓reduceIte]
      exact (add_zero _).trans hP0
    · refine ⟨0, 4, c3_quadElem p 1 0 0 x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
        c3_quadElem p (-1) 2 (-2) y, Finset.mem_image_of_mem _ (Finset.mem_univ y), ?_⟩
      rw [← hst]
      apply c5_r2_sum_mod_sq p 1 0 0 (-1) 2 (-2) x y s t hxy
      simp only [hlt, ↓reduceIte]
      exact hP1
  · let x : ZMod p := (t + s ^ 2) * ((2 : ZMod p) * s)⁻¹
    let y : ZMod p := s - x
    rcases c5_field_alg_nonzero h2 hs t with ⟨hxy, hP0, hP1⟩
    by_cases hlt : x.val + y.val < p
    · refine ⟨0, 1, c3_quadElem p 1 0 0 x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
        c3_quadElem p (-1) 0 0 y, Finset.mem_image_of_mem _ (Finset.mem_univ y), ?_⟩
      rw [← hst]
      apply c5_r2_sum_mod_sq p 1 0 0 (-1) 0 0 x y s t hxy
      simp only [hlt, ↓reduceIte]
      exact (add_zero _).trans hP0
    · refine ⟨0, 2, c3_quadElem p 1 0 0 x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
        c3_quadElem p (-1) 0 (-1) y, Finset.mem_image_of_mem _ (Finset.mem_univ y), ?_⟩
      rw [← hst]
      apply c5_r2_sum_mod_sq p 1 0 0 (-1) 0 (-1) x y s t hxy
      simp only [hlt, ↓reduceIte]
      exact hP1

lemma c5_r2_modular_block (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ B : Finset ℕ,
      (∀ b ∈ B, b < p ^ 2) ∧
      (∀ m < p ^ 2, ∃ v : Fin 2 → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % p ^ 2 = m) ∧
      ∑ n ∈ Finset.range (2 * p ^ 2), (Erdos1192.f_r (B : Set ℕ) 2 n : ℝ) ^ 2 ≤
        (3125 : ℝ) * ((p ^ 2 : ℕ) : ℝ) := by
  let B : Finset ℕ := Finset.univ.biUnion (fun i : Fin 5 =>
    c3_quadBranch p (c3_branchParam p i).1 (c3_branchParam p i).2.1 (c3_branchParam p i).2.2)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨i, -, hbi⟩
    rcases Finset.mem_image.mp hbi with ⟨x, -, rfl⟩
    exact c3_quadElem_lt p _ _ _ x
  · intro m hm
    rcases c5_r2_branch_cover p hp5 m hm with ⟨i, j, u, hu, v, hv, huv⟩
    refine ⟨![u, v], ?_, ?_⟩
    · intro k
      fin_cases k
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩
    · simpa [Fin.sum_univ_two] using huv
  · let g : Fin 5 × Fin 5 → ℕ → ℕ := fun ij n =>
      (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        c3_quadElem p (c3_branchParam p ij.1).1 (c3_branchParam p ij.1).2.1
          (c3_branchParam p ij.1).2.2 xy.1 +
        c3_quadElem p (c3_branchParam p ij.2).1 (c3_branchParam p ij.2).2.1
          (c3_branchParam p ij.2).2.2 xy.2 = n)).card
    have hstep1 : ∀ n ∈ Finset.range (2 * p ^ 2),
        (Erdos1192.f_r (B : Set ℕ) 2 n : ℝ) ^ 2 ≤
          (25 : ℝ) * ∑ ij : Fin 5 × Fin 5, (g ij n : ℝ) ^ 2 := by
      intro n _
      have hle_nat : Erdos1192.f_r (B : Set ℕ) 2 n ≤ ∑ ij : Fin 5 × Fin 5, g ij n :=
        c3_f_r_two_le_sum_pairs p n
      have hle_real : (Erdos1192.f_r (B : Set ℕ) 2 n : ℝ) ≤ ∑ ij : Fin 5 × Fin 5, (g ij n : ℝ) := by
        exact_mod_cast hle_nat
      have hsq : (Erdos1192.f_r (B : Set ℕ) 2 n : ℝ) ^ 2 ≤
          (∑ ij : Fin 5 × Fin 5, (g ij n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle_real 2
      have hcs : (∑ ij ∈ (Finset.univ : Finset (Fin 5 × Fin 5)), (g ij n : ℝ)) ^ 2 ≤
          ((Finset.univ : Finset (Fin 5 × Fin 5)).card : ℝ) *
            ∑ ij ∈ (Finset.univ : Finset (Fin 5 × Fin 5)), (g ij n : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcs
      norm_num at hcs
      exact le_trans hsq hcs
    have hsum1 : ∑ n ∈ Finset.range (2 * p ^ 2), (Erdos1192.f_r (B : Set ℕ) 2 n : ℝ) ^ 2 ≤
        (25 : ℝ) * ∑ ij : Fin 5 × Fin 5, ∑ n ∈ Finset.range (2 * p ^ 2), (g ij n : ℝ) ^ 2 := by
      calc ∑ n ∈ Finset.range (2 * p ^ 2), (Erdos1192.f_r (B : Set ℕ) 2 n : ℝ) ^ 2
          ≤ ∑ n ∈ Finset.range (2 * p ^ 2), ((25 : ℝ) * ∑ ij : Fin 5 × Fin 5, (g ij n : ℝ) ^ 2) :=
            Finset.sum_le_sum hstep1
        _ = (25 : ℝ) * ∑ n ∈ Finset.range (2 * p ^ 2), ∑ ij : Fin 5 × Fin 5, (g ij n : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (25 : ℝ) * ∑ ij : Fin 5 × Fin 5, ∑ n ∈ Finset.range (2 * p ^ 2), (g ij n : ℝ) ^ 2 := by
            rw [Finset.sum_comm]
    have hpair : ∀ ij : Fin 5 × Fin 5,
        ∑ n ∈ Finset.range (2 * p ^ 2), (g ij n : ℝ) ^ 2 ≤ (5 : ℝ) * ((p ^ 2 : ℕ) : ℝ) := by
      intro ij
      have ha2 : (c3_branchParam p ij.2).1 ≠ 0 := by
        rcases ij with ⟨_, j⟩
        fin_cases j
        · exact one_ne_zero
        · exact neg_ne_zero.mpr one_ne_zero
        · exact neg_ne_zero.mpr one_ne_zero
        · exact neg_ne_zero.mpr one_ne_zero
        · exact neg_ne_zero.mpr one_ne_zero
      have hnat := c4_pair_energy_le p hp5
        (c3_branchParam p ij.1).1 (c3_branchParam p ij.1).2.1 (c3_branchParam p ij.1).2.2
        (c3_branchParam p ij.2).1 (c3_branchParam p ij.2).2.1 (c3_branchParam p ij.2).2.2 ha2
      have hreal : ((∑ n ∈ Finset.range (2 * p ^ 2), (g ij n) ^ 2 : ℕ) : ℝ) ≤
          ((5 * p ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal ⊢
      exact hreal
    have hsum2 : ∑ ij : Fin 5 × Fin 5, ∑ n ∈ Finset.range (2 * p ^ 2), (g ij n : ℝ) ^ 2 ≤
        (25 : ℝ) * ((5 : ℝ) * ((p ^ 2 : ℕ) : ℝ)) := by
      calc ∑ ij ∈ (Finset.univ : Finset (Fin 5 × Fin 5)),
              ∑ n ∈ Finset.range (2 * p ^ 2), (g ij n : ℝ) ^ 2
          ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin 5 × Fin 5)), ((5 : ℝ) * ((p ^ 2 : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun ij _ => hpair ij)
        _ = ((Finset.univ : Finset (Fin 5 × Fin 5)).card : ℝ) * ((5 : ℝ) * ((p ^ 2 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (25 : ℝ) * ((5 : ℝ) * ((p ^ 2 : ℕ) : ℝ)) := by
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
            norm_num
    nlinarith

lemma c5_r2_hasModularBlockFamily : c2_HasModularBlockFamily 2 := by
  rcases c3_geom_prime_seq with ⟨p, hp_prime, hp5, h2, h16⟩
  have hblk : ∀ k : ℕ, ∃ B : Finset ℕ,
      (∀ b ∈ B, b < (p k) ^ 2) ∧
      (∀ m < (p k) ^ 2, ∃ v : Fin 2 → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % (p k) ^ 2 = m) ∧
      ∑ n ∈ Finset.range (2 * (p k) ^ 2), (Erdos1192.f_r (B : Set ℕ) 2 n : ℝ) ^ 2 ≤
        (3125 : ℝ) * (((p k) ^ 2 : ℕ) : ℝ) := by
    intro k
    have : Fact (p k).Prime := ⟨hp_prime k⟩
    exact c5_r2_modular_block (p k) (hp5 k)
  choose B hB_lt hB_cov hB_en using hblk
  refine ⟨16, (3125 : ℝ), (fun k => (p k) ^ 2), B, by decide, by norm_num, ?_, h2, h16, hB_lt, hB_cov, hB_en⟩
  have h0 : 5 ≤ p 0 := hp5 0
  nlinarith

lemma c5_r2_exists_basis :
    ∃ A : Set ℕ,
      (∀ᶠ n in Filter.atTop, Erdos1192.f_r A 2 n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A 2 n : ℝ) ^ 2) =O[Filter.atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) :=
  c2_exists_basis_of_modular_blocks 2 (by decide) c5_r2_hasModularBlockFamily

lemma c5_target_of_ge_three
    (h_ge3 : ∀ r ≥ 3, c2_HasModularBlockFamily r) :
    True ↔ ∀ r ≥ 2, ∃ A : Set ℕ,
      (∀ᶠ n in Filter.atTop, Erdos1192.f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2) =O[Filter.atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  constructor
  · intro _ r hr
    by_cases hr2 : r = 2
    · subst hr2
      exact c5_r2_exists_basis
    · have hr3 : 3 ≤ r := by omega
      exact c2_exists_basis_of_modular_blocks r hr (h_ge3 r hr3)
  · intro _
    trivial

lemma c5_f_r_set_finite (A : Set ℕ) (r n : ℕ) :
    { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }.Finite := by
  let φ : (Fin r → Fin (n + 1)) → (Fin r → ℕ) := fun f i => (f i).val
  apply (Set.finite_range φ).subset
  intro v hv
  refine ⟨fun i => ⟨v i, Nat.lt_succ_of_le ?_⟩, rfl⟩
  calc v i ≤ ∑ j : Fin r, v j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = n := hv.2

lemma c5_ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β)
    (hf : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.ncard_empty,
      Finset.sum_empty, le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hEq : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by
      ext y
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨x, rfl | hx, hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨x, hx, hy⟩
      · rintro (hy | ⟨x, hx, hy⟩)
        · exact ⟨a, Or.inl rfl, hy⟩
        · exact ⟨x, Or.inr hx, hy⟩
    rw [hEq]
    have hle1 : (f a ∪ ⋃ x ∈ s, f x).ncard ≤ (f a).ncard + (⋃ x ∈ s, f x).ncard :=
      Set.ncard_union_le (f a) (⋃ x ∈ s, f x)
    have hle2 : (⋃ x ∈ s, f x).ncard ≤ ∑ x ∈ s, (f x).ncard :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    omega

lemma c5_sum_mod_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) (M : ℕ) :
    (∑ i ∈ s, (f i % M)) % M = (∑ i ∈ s, f i) % M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]

lemma c5_f_r_mod_le_sum_shifts (A : Set ℕ) (r M : ℕ) (B : Finset ℕ)
    (hB : ∀ b ∈ B, b ∈ A ∨ b + M ∈ A) (n : ℕ) :
    Erdos1192.f_r (B : Set ℕ) r n ≤
      ∑ S : Finset (Fin r), Erdos1192.f_r A r (n + S.card * M) := by
  classical
  unfold Erdos1192.f_r
  let T : Set (Fin r → ℕ) := { v | (∀ i, v i ∈ (B : Set ℕ)) ∧ ∑ i, v i = n }
  let TS : Finset (Fin r) → Set (Fin r → ℕ) := fun S =>
    { v ∈ T | ∀ i, (if i ∈ S then v i + M else v i) ∈ A }
  have hT_fin : T.Finite := c5_f_r_set_finite (B : Set ℕ) r n
  have hT_sub : T ⊆ ⋃ S ∈ (Finset.univ : Finset (Finset (Fin r))), TS S := by
    intro v hv
    let S : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => v i ∉ A)
    refine Set.mem_biUnion (Finset.mem_univ S) ⟨hv, ?_⟩
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      have hnot : v i ∉ A := (Finset.mem_filter.mp hi).2
      have hbi : v i ∈ B := Finset.mem_coe.mp (hv.1 i)
      rcases hB (v i) hbi with h1 | h2
      · exact False.elim (hnot h1)
      · exact h2
    · rw [if_neg hi]
      have hnot : ¬ (v i ∉ A) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact not_not.mp hnot
  have hTS_fin : ∀ S ∈ (Finset.univ : Finset (Finset (Fin r))), (TS S).Finite :=
    fun S _ => hT_fin.subset (fun _ hv => hv.1)
  have hU_fin : (⋃ S ∈ (Finset.univ : Finset (Finset (Fin r))), TS S).Finite :=
    Set.Finite.biUnion (Finset.univ : Finset (Finset (Fin r))).finite_toSet hTS_fin
  have hstep1 : T.ncard ≤ ∑ S : Finset (Fin r), (TS S).ncard :=
    le_trans (Set.ncard_le_ncard hT_sub hU_fin)
      (c5_ncard_biUnion_finset_le Finset.univ TS hTS_fin)
  have hstep2 : ∀ S : Finset (Fin r),
      (TS S).ncard ≤ { w : Fin r → ℕ | (∀ i, w i ∈ A) ∧ ∑ i, w i = n + S.card * M }.ncard := by
    intro S
    let Φ : (Fin r → ℕ) → (Fin r → ℕ) := fun v i => if i ∈ S then v i + M else v i
    have hΦ_inj : Function.Injective Φ := by
      intro v1 v2 h
      funext i
      have hi := congr_fun h i
      dsimp only [Φ] at hi
      by_cases hS : i ∈ S
      · rw [if_pos hS, if_pos hS] at hi
        omega
      · rw [if_neg hS, if_neg hS] at hi
        exact hi
    have hΦ_sub : Φ '' TS S ⊆ { w : Fin r → ℕ | (∀ i, w i ∈ A) ∧ ∑ i, w i = n + S.card * M } := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨hv.2, ?_⟩
      have hpt : ∀ i : Fin r, Φ v i = v i + if i ∈ S then M else 0 := by
        intro i
        dsimp only [Φ]
        by_cases hS : i ∈ S
        · rw [if_pos hS, if_pos hS]
        · rw [if_neg hS, if_neg hS, add_zero]
      calc ∑ i : Fin r, Φ v i
          = ∑ i : Fin r, (v i + if i ∈ S then M else 0) :=
            Finset.sum_congr rfl (fun i _ => hpt i)
        _ = (∑ i : Fin r, v i) + ∑ i : Fin r, (if i ∈ S then M else 0) :=
            Finset.sum_add_distrib
        _ = n + ∑ i ∈ S, M := by
            rw [hv.1.2, Finset.sum_ite_mem, Finset.univ_inter]
        _ = n + S.card * M := by
            rw [Finset.sum_const, smul_eq_mul]
    rw [← Set.ncard_image_of_injective (TS S) hΦ_inj]
    exact Set.ncard_le_ncard hΦ_sub (c5_f_r_set_finite A r (n + S.card * M))
  exact le_trans hstep1 (Finset.sum_le_sum (fun S _ => hstep2 S))

lemma c5_modular_blocks_of_exists_basis (r : ℕ) (hr : 2 ≤ r) (A : Set ℕ)
    (hcov : ∀ᶠ n in Filter.atTop, Erdos1192.f_r A r n > 0)
    (hO : (fun (x : ℕ) ↦ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2)
      =O[Filter.atTop] (fun (x : ℕ) ↦ (x : ℝ))) :
    c2_HasModularBlockFamily r := by
  classical
  rw [Filter.eventually_atTop] at hcov
  rcases hcov with ⟨N0, hN0⟩
  rcases hO.bound with ⟨C, hC_ev⟩
  rw [Filter.eventually_atTop] at hC_ev
  rcases hC_ev with ⟨X0, hX0⟩
  let C0 : ℝ := max C 0
  have hC0_nonneg : 0 ≤ C0 := le_max_right C 0
  have hX0_bound : ∀ x : ℕ, X0 ≤ x →
      ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2 ≤ C0 * (x : ℝ) := by
    intro x hx
    have hnorm := hX0 x hx
    have h_lhs_nonneg : 0 ≤ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h_rhs_nonneg : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    rw [Real.norm_of_nonneg h_lhs_nonneg, Real.norm_of_nonneg h_rhs_nonneg] at hnorm
    exact le_trans hnorm (mul_le_mul_of_nonneg_right (le_max_left C 0) h_rhs_nonneg)
  let M0 : ℕ := max N0 (max X0 1)
  have hM0_pos : 0 < M0 := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right X0 1) (le_max_right N0 _))
  have hN0_le : N0 ≤ M0 := le_max_left N0 _
  have hX0_le : X0 ≤ M0 := le_trans (le_max_left X0 1) (le_max_right N0 _)
  let M : ℕ → ℕ := fun k => 2 ^ k * M0
  have hM_ge_M0 : ∀ k, M0 ≤ M k := by
    intro k
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    calc M0 = 1 * M0 := (one_mul M0).symm
      _ ≤ 2 ^ k * M0 := Nat.mul_le_mul_right M0 h2k
  have hM_pos : ∀ k, 0 < M k := fun k => lt_of_lt_of_le hM0_pos (hM_ge_M0 k)
  let B : ℕ → Finset ℕ := fun k =>
    ((Finset.range (2 * M k)).filter (fun a => a ∈ A)).image (fun a => a % M k)
  have hB_lt : ∀ k a, a ∈ B k → a < M k := by
    intro k b hb
    rcases Finset.mem_image.mp hb with ⟨a, -, rfl⟩
    exact Nat.mod_lt a (hM_pos k)
  have hB_mem : ∀ k b, b ∈ B k → b ∈ A ∨ b + M k ∈ A := by
    intro k b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    rcases Finset.mem_filter.mp ha with ⟨ha_rng, ha_A⟩
    have ha_lt : a < 2 * M k := Finset.mem_range.mp ha_rng
    by_cases hlt : a < M k
    · left
      rwa [Nat.mod_eq_of_lt hlt]
    · right
      have hge : M k ≤ a := le_of_not_gt hlt
      have hsub_lt : a - M k < M k := by omega
      have hmod : a % M k = a - M k := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
      have hadd : a % M k + M k = a := by omega
      rwa [hadd]
  have hB_cov : ∀ k m, m < M k → ∃ v : Fin r → ℕ, (∀ i, v i ∈ B k) ∧ (∑ i, v i) % M k = m := by
    intro k m hm
    have hn_ge : N0 ≤ M k + m := le_trans hN0_le (le_trans (hM_ge_M0 k) (Nat.le_add_right _ _))
    have hpos : 0 < Erdos1192.f_r A r (M k + m) := hN0 (M k + m) hn_ge
    unfold Erdos1192.f_r at hpos
    have hne : { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = M k + m }.Nonempty :=
      (Set.ncard_pos (c5_f_r_set_finite A r (M k + m))).mp hpos
    rcases hne with ⟨v, hvA, hvsum⟩
    refine ⟨fun i => v i % M k, ?_, ?_⟩
    · intro i
      have hvi_lt : v i < 2 * M k := by
        have hle : v i ≤ ∑ j : Fin r, v j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact Finset.mem_image.mpr ⟨v i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvi_lt, hvA i⟩, rfl⟩
    · rw [c5_sum_mod_eq, hvsum, Nat.add_mod_left, Nat.mod_eq_of_lt hm]
  let C_final : ℝ := ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * (C0 * ((2 * r : ℕ) : ℝ))
  have hC_final_nonneg : 0 ≤ C_final := by
    dsimp only [C_final]
    positivity
  have hB_en : ∀ k, ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r (B k : Set ℕ) r m : ℝ) ^ 2 ≤
      C_final * (M k : ℝ) := by
    intro k
    have hstep1 : ∀ m ∈ Finset.range (r * M k),
        (Erdos1192.f_r (B k : Set ℕ) r m : ℝ) ^ 2 ≤
          ((2 ^ r : ℕ) : ℝ) * ∑ S : Finset (Fin r), (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2 := by
      intro m _
      have hle_nat := c5_f_r_mod_le_sum_shifts A r (M k) (B k) (hB_mem k) m
      have hle_real : (Erdos1192.f_r (B k : Set ℕ) r m : ℝ) ≤
          ∑ S : Finset (Fin r), (Erdos1192.f_r A r (m + S.card * M k) : ℝ) := by
        exact_mod_cast hle_nat
      have hsq : (Erdos1192.f_r (B k : Set ℕ) r m : ℝ) ^ 2 ≤
          (∑ S : Finset (Fin r), (Erdos1192.f_r A r (m + S.card * M k) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle_real 2
      have hcs : (∑ S ∈ (Finset.univ : Finset (Finset (Fin r))),
            (Erdos1192.f_r A r (m + S.card * M k) : ℝ)) ^ 2 ≤
          ((Finset.univ : Finset (Finset (Fin r))).card : ℝ) *
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin r))),
              (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hcard : (Finset.univ : Finset (Finset (Fin r))).card = 2 ^ r := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      rw [hcard] at hcs
      exact le_trans hsq hcs
    have hsum1 : ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r (B k : Set ℕ) r m : ℝ) ^ 2 ≤
        ((2 ^ r : ℕ) : ℝ) * ∑ S : Finset (Fin r),
          ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2 := by
      calc ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r (B k : Set ℕ) r m : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.range (r * M k),
              (((2 ^ r : ℕ) : ℝ) * ∑ S : Finset (Fin r),
                (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2) :=
            Finset.sum_le_sum hstep1
        _ = ((2 ^ r : ℕ) : ℝ) * ∑ m ∈ Finset.range (r * M k),
              ∑ S : Finset (Fin r), (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
        _ = ((2 ^ r : ℕ) : ℝ) * ∑ S : Finset (Fin r),
              ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2 := by
            rw [Finset.sum_comm]
    have hshift : ∀ S : Finset (Fin r),
        ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2 ≤
          C0 * ((2 * r * M k : ℕ) : ℝ) := by
      intro S
      have hScard : S.card ≤ r := by
        calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ S
          _ = r := by rw [Finset.card_univ, Fintype.card_fin]
      have hinj : Set.InjOn (fun m => m + S.card * M k) (Finset.range (r * M k) : Set ℕ) := by
        intro a _ b _ hab
        dsimp only at hab
        omega
      have hsub : (Finset.range (r * M k)).image (fun m => m + S.card * M k) ⊆
          Finset.range (2 * r * M k + 1) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
        have hm_lt : m < r * M k := Finset.mem_range.mp hm
        have hmul : S.card * M k ≤ r * M k := Nat.mul_le_mul_right (M k) hScard
        have h2rm : 2 * r * M k = r * M k + r * M k := by ring
        exact Finset.mem_range.mpr (by omega)
      have hle_big : ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2 ≤
          ∑ y ∈ Finset.range (2 * r * M k + 1), (Erdos1192.f_r A r y : ℝ) ^ 2 := by
        rw [← Finset.sum_image (f := fun y => (Erdos1192.f_r A r y : ℝ) ^ 2) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      have h2r_ge : X0 ≤ 2 * r * M k := by
        have h1 : 1 ≤ 2 * r := by omega
        calc X0 ≤ M0 := hX0_le
          _ ≤ M k := hM_ge_M0 k
          _ = 1 * M k := (one_mul _).symm
          _ ≤ (2 * r) * M k := Nat.mul_le_mul_right (M k) h1
      exact le_trans hle_big (hX0_bound (2 * r * M k) h2r_ge)
    have hsum2 : ∑ S : Finset (Fin r),
        ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2 ≤
          ((2 ^ r : ℕ) : ℝ) * (C0 * ((2 * r * M k : ℕ) : ℝ)) := by
      calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin r))),
              ∑ m ∈ Finset.range (r * M k), (Erdos1192.f_r A r (m + S.card * M k) : ℝ) ^ 2
          ≤ ∑ _S ∈ (Finset.univ : Finset (Finset (Fin r))), (C0 * ((2 * r * M k : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun S _ => hshift S)
        _ = ((Finset.univ : Finset (Finset (Fin r))).card : ℝ) * (C0 * ((2 * r * M k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 ^ r : ℕ) : ℝ) * (C0 * ((2 * r * M k : ℕ) : ℝ)) := by
            rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hmul := mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg (2 ^ r))
    have hfinal : ((2 ^ r : ℕ) : ℝ) * (((2 ^ r : ℕ) : ℝ) * (C0 * ((2 * r * M k : ℕ) : ℝ))) =
        C_final * (M k : ℝ) := by
      dsimp only [C_final]
      push_cast
      ring
    exact le_trans hsum1 (le_trans hmul (le_of_eq hfinal))
  refine ⟨2, C_final, M, B, by decide, hC_final_nonneg, hM_pos 0, ?_, ?_, hB_lt, hB_cov, hB_en⟩
  · intro k
    dsimp only [M]
    rw [pow_succ', mul_assoc]
  · intro k
    dsimp only [M]
    rw [pow_succ', mul_assoc]

lemma c5_exists_basis_iff_modular_blocks (r : ℕ) (hr : 2 ≤ r) :
    (∃ A : Set ℕ,
      (∀ᶠ n in Filter.atTop, Erdos1192.f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2) =O[Filter.atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) ↔ c2_HasModularBlockFamily r :=
  ⟨fun ⟨A, hcov, hO⟩ => c5_modular_blocks_of_exists_basis r hr A hcov hO,
   c2_exists_basis_of_modular_blocks r hr⟩

lemma c5_target_iff_ge_three_modular_blocks :
    (True ↔ ∀ r ≥ 2, ∃ A : Set ℕ,
      (∀ᶠ n in Filter.atTop, Erdos1192.f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2) =O[Filter.atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) ↔
    (∀ r ≥ 3, c2_HasModularBlockFamily r) := by
  constructor
  · intro h r hr
    have h2 : 2 ≤ r := by omega
    exact (c5_exists_basis_iff_modular_blocks r h2).mp (h.mp trivial r h2)
  · exact c5_target_of_ge_three

lemma c5_noncyclic_energy_le_cyclic_energy (B : Finset ℕ) (r M : ℕ) (hM : 0 < M)
    (_hB : ∀ a ∈ B, a < M) :
    ∑ n ∈ Finset.range (r * M), (Erdos1192.f_r (B : Set ℕ) r n : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.range M,
        (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) ^ 2 := by
  classical
  have hsplit : ∑ n ∈ Finset.range (r * M), (Erdos1192.f_r (B : Set ℕ) r n : ℝ) ^ 2 =
      ∑ m ∈ Finset.range M, ∑ q ∈ Finset.range r,
        (Erdos1192.f_r (B : Set ℕ) r (m + q * M) : ℝ) ^ 2 := by
    let e : ℕ → ℕ × ℕ := fun n => (n % M, n / M)
    have hsum_prod : ∑ p ∈ Finset.range M ×ˢ Finset.range r,
        (Erdos1192.f_r (B : Set ℕ) r (p.1 + p.2 * M) : ℝ) ^ 2 =
        ∑ m ∈ Finset.range M, ∑ q ∈ Finset.range r,
          (Erdos1192.f_r (B : Set ℕ) r (m + q * M) : ℝ) ^ 2 :=
      Finset.sum_product _ _ _
    rw [← hsum_prod]
    refine Finset.sum_nbij e ?_ ?_ ?_ ?_
    · intro n hn
      have hn_lt : n < r * M := Finset.mem_range.mp hn
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hM), ?_⟩
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr hn_lt)
    · intro n1 _ n2 _ h
      have h1 : n1 % M = n2 % M := congrArg Prod.fst h
      have h2 : n1 / M = n2 / M := congrArg Prod.snd h
      have hd1 := Nat.mod_add_div n1 M
      have hd2 := Nat.mod_add_div n2 M
      rw [h1, h2] at hd1
      omega
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hm, hq⟩
      have hm_lt : p.1 < M := Finset.mem_range.mp hm
      have hq_lt : p.2 < r := Finset.mem_range.mp hq
      refine ⟨p.1 + p.2 * M, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : (p.2 + 1) * M ≤ r * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hq_lt)
        have hexp : (p.2 + 1) * M = p.2 * M + M := by ring
        omega
      · ext
        · dsimp only [e]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm_lt]
        · dsimp only [e]
          rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hm_lt, zero_add]
    · intro n _
      dsimp only [e]
      have hdm : n % M + n / M * M = n := by
        have h := Nat.mod_add_div n M
        linarith [mul_comm M (n / M)]
      rw [hdm]
  rw [hsplit]
  refine Finset.sum_le_sum (fun m hm => ?_)
  have hm_lt : m < M := Finset.mem_range.mp hm
  let Cm : Set (Fin r → ℕ) := { v | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }
  have hCm_fin : Cm.Finite := by
    let S : Set (Fin r → ℕ) := Set.pi Set.univ (fun _ => (B : Set ℕ))
    have hS_fin : S.Finite := Set.Finite.pi (fun _ => B.finite_toSet)
    exact hS_fin.subset (fun v hv i _ => hv.1 i)
  have hsum_le : ∑ q ∈ Finset.range r, Erdos1192.f_r (B : Set ℕ) r (m + q * M) ≤ Cm.ncard := by
    let f : ℕ → Set (Fin r → ℕ) := fun q =>
      { v | (∀ i, v i ∈ (B : Set ℕ)) ∧ ∑ i, v i = m + q * M }
    have hdisj : ∀ q1 q2 : ℕ, q1 ≠ q2 → Disjoint (f q1) (f q2) := by
      intro q1 q2 hne
      rw [Set.disjoint_left]
      intro v hv1 hv2
      have heq : m + q1 * M = m + q2 * M := hv1.2.symm.trans hv2.2
      have hqeq : q1 * M = q2 * M := Nat.add_left_cancel heq
      exact hne (Nat.eq_of_mul_eq_mul_right hM hqeq)
    have hsub : (⋃ q ∈ Finset.range r, f q) ⊆ Cm := by
      intro v hv
      rcases Set.mem_iUnion₂.mp hv with ⟨q, -, hvq⟩
      refine ⟨hvq.1, ?_⟩
      rw [hvq.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm_lt]
    have hcard_eq : (⋃ q ∈ Finset.range r, f q).ncard =
        ∑ q ∈ Finset.range r, (f q).ncard := by
      induction (Finset.range r) using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.ncard_empty,
          Finset.sum_empty]
      | @insert a s ha ih =>
        have hEq : (⋃ q ∈ insert a s, f q) = f a ∪ ⋃ q ∈ s, f q := by
          ext v
          simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
          constructor
          · rintro ⟨q, rfl | hq, hv⟩
            · exact Or.inl hv
            · exact Or.inr ⟨q, hq, hv⟩
          · rintro (hv | ⟨q, hq, hv⟩)
            · exact ⟨a, Or.inl rfl, hv⟩
            · exact ⟨q, Or.inr hq, hv⟩
        rw [hEq, Finset.sum_insert ha]
        have hdisj_au : Disjoint (f a) (⋃ q ∈ s, f q) := by
          rw [Set.disjoint_iUnion₂_right]
          intro q hq
          exact hdisj a q (by rintro rfl; exact ha hq)
        have hfa_fin : (f a).Finite := c5_f_r_set_finite (B : Set ℕ) r (m + a * M)
        have hsu_fin : (⋃ q ∈ s, f q).Finite :=
          Set.Finite.biUnion s.finite_toSet (fun q _ => c5_f_r_set_finite (B : Set ℕ) r (m + q * M))
        rw [Set.ncard_union_eq hdisj_au hfa_fin hsu_fin, ih]
    have hle := Set.ncard_le_ncard hsub hCm_fin
    rw [hcard_eq] at hle
    exact hle
  have hsq_le : ∑ q ∈ Finset.range r, (Erdos1192.f_r (B : Set ℕ) r (m + q * M) : ℝ) ^ 2 ≤
      (∑ q ∈ Finset.range r, (Erdos1192.f_r (B : Set ℕ) r (m + q * M) : ℝ)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hsum_real : ∑ q ∈ Finset.range r, (Erdos1192.f_r (B : Set ℕ) r (m + q * M) : ℝ) ≤
      (Cm.ncard : ℝ) := by
    exact_mod_cast hsum_le
  have hpow_le : (∑ q ∈ Finset.range r, (Erdos1192.f_r (B : Set ℕ) r (m + q * M) : ℝ)) ^ 2 ≤
      (Cm.ncard : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hsum_real 2
  exact le_trans hsq_le hpow_le

lemma c5_hasModularBlockFamily_of_cyclic (r : ℕ)
    (h : ∃ (R : ℕ) (C : ℝ) (M : ℕ → ℕ) (B : ℕ → Finset ℕ),
      2 ≤ R ∧ 0 ≤ C ∧ 0 < M 0 ∧
      (∀ k, 2 * M k ≤ M (k + 1)) ∧
      (∀ k, M (k + 1) ≤ R * M k) ∧
      (∀ k a, a ∈ B k → a < M k) ∧
      (∀ k m, m < M k → ∃ v : Fin r → ℕ, (∀ i, v i ∈ B k) ∧ (∑ i, v i) % M k = m) ∧
      (∀ k, ∑ m ∈ Finset.range (M k),
        (({ v : Fin r → ℕ | (∀ i, v i ∈ (B k : Set ℕ)) ∧ (∑ i, v i) % M k = m }).ncard : ℝ) ^ 2 ≤
          C * (M k : ℝ))) :
    c2_HasModularBlockFamily r := by
  rcases h with ⟨R, C, M, B, hR, hC, hM0, h2, hRle, hBlt, hBcov, hBen⟩
  have hMpos : ∀ k, 0 < M k := by
    intro k
    induction k with
    | zero => exact hM0
    | succ k ih =>
      have hk := h2 k
      omega
  refine ⟨R, C, M, B, hR, hC, hM0, h2, hRle, hBlt, hBcov, ?_⟩
  intro k
  exact le_trans (c5_noncyclic_energy_le_cyclic_energy (B k) r (M k) (hMpos k) (hBlt k)) (hBen k)

lemma c5_geom_prime_pow_seq (r P0 : ℕ) (hr : 1 ≤ r) :
    ∃ p : ℕ → ℕ,
      (∀ k, Nat.Prime (p k)) ∧
      (∀ k, P0 ≤ p k) ∧
      (∀ k, 2 * (p k) ^ r ≤ (p (k + 1)) ^ r) ∧
      (∀ k, (p (k + 1)) ^ r ≤ 4 ^ r * (p k) ^ r) := by
  have h0 : ∃ q, Nat.Prime q ∧ max P0 2 < q ∧ q ≤ 2 * max P0 2 :=
    c3_probe_bertrand (max P0 2) (by omega)
  rcases h0 with ⟨p0, hp0_prime, hp0_gt, -⟩
  have hstep : ∀ n : ℕ, ∃ q, Nat.Prime q ∧ 2 * max n 1 < q ∧ q ≤ 4 * max n 1 := by
    intro n
    rcases c3_probe_bertrand (2 * max n 1) (by omega) with ⟨q, hqp, hlt, hle⟩
    exact ⟨q, hqp, hlt, by omega⟩
  choose nxt hnxt_prime hnxt_gt hnxt_le using hstep
  let p : ℕ → ℕ := Nat.rec p0 (fun _ prev => nxt prev)
  have hp_prime : ∀ k, Nat.Prime (p k) := by
    intro k
    induction k with
    | zero => exact hp0_prime
    | succ k _ => exact hnxt_prime (p k)
  have hp_ge2 : ∀ k, 2 ≤ p k := fun k => (hp_prime k).two_le
  have hp_step_gt : ∀ k, 2 * p k < p (k + 1) := by
    intro k
    have hmax : max (p k) 1 = p k := max_eq_left (by have := hp_ge2 k; omega)
    have h := hnxt_gt (p k)
    rw [hmax] at h
    exact h
  have hp_step_le : ∀ k, p (k + 1) ≤ 4 * p k := by
    intro k
    have hmax : max (p k) 1 = p k := max_eq_left (by have := hp_ge2 k; omega)
    have h := hnxt_le (p k)
    rw [hmax] at h
    exact h
  have hp_P0 : ∀ k, P0 ≤ p k := by
    intro k
    induction k with
    | zero =>
      have : P0 ≤ max P0 2 := le_max_left P0 2
      change P0 ≤ p0
      omega
    | succ k ih =>
      have h := hp_step_gt k
      omega
  refine ⟨p, hp_prime, hp_P0, ?_, ?_⟩
  · intro k
    have h2r : 2 ≤ 2 ^ r := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have hpow : (2 * p k) ^ r ≤ (p (k + 1)) ^ r :=
      Nat.pow_le_pow_left (le_of_lt (hp_step_gt k)) r
    calc 2 * (p k) ^ r ≤ 2 ^ r * (p k) ^ r := Nat.mul_le_mul_right ((p k) ^ r) h2r
      _ = (2 * p k) ^ r := (Nat.mul_pow 2 (p k) r).symm
      _ ≤ (p (k + 1)) ^ r := hpow
  · intro k
    calc (p (k + 1)) ^ r ≤ (4 * p k) ^ r := Nat.pow_le_pow_left (hp_step_le k) r
      _ = 4 ^ r * (p k) ^ r := Nat.mul_pow 4 (p k) r

lemma c5_hasModularBlockFamily_of_prime_pow_blocks (r : ℕ) (hr : 2 ≤ r)
    (C : ℝ) (hC : 0 ≤ C) (P0 : ℕ)
    (hblock : ∀ p : ℕ, Nat.Prime p → P0 ≤ p →
      ∃ B : Finset ℕ,
        (∀ a ∈ B, a < p ^ r) ∧
        (∀ m < p ^ r, ∃ v : Fin r → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % p ^ r = m) ∧
        ∑ m ∈ Finset.range (p ^ r),
          (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % p ^ r = m }).ncard : ℝ) ^ 2 ≤
            C * ((p ^ r : ℕ) : ℝ)) :
    c2_HasModularBlockFamily r := by
  rcases c5_geom_prime_pow_seq r P0 (by omega) with ⟨p, hp_prime, hp_P0, h2, h4⟩
  have hblk : ∀ k : ℕ, ∃ B : Finset ℕ,
      (∀ a ∈ B, a < (p k) ^ r) ∧
      (∀ m < (p k) ^ r, ∃ v : Fin r → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % (p k) ^ r = m) ∧
      ∑ m ∈ Finset.range ((p k) ^ r),
        (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % (p k) ^ r = m }).ncard : ℝ) ^ 2 ≤
          C * (((p k) ^ r : ℕ) : ℝ) :=
    fun k => hblock (p k) (hp_prime k) (hp_P0 k)
  choose B hB_lt hB_cov hB_en using hblk
  apply c5_hasModularBlockFamily_of_cyclic r
  refine ⟨4 ^ r, C, (fun k => (p k) ^ r), B, ?_, hC, ?_, h2, h4, hB_lt, hB_cov, hB_en⟩
  · have h41 : 4 ^ 1 ≤ 4 ^ r := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
    omega
  · exact pow_pos (hp_prime 0).pos r

lemma c5_exists_basis_of_prime_pow_blocks (r : ℕ) (hr : 2 ≤ r)
    (C : ℝ) (hC : 0 ≤ C) (P0 : ℕ)
    (hblock : ∀ p : ℕ, Nat.Prime p → P0 ≤ p →
      ∃ B : Finset ℕ,
        (∀ a ∈ B, a < p ^ r) ∧
        (∀ m < p ^ r, ∃ v : Fin r → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % p ^ r = m) ∧
        ∑ m ∈ Finset.range (p ^ r),
          (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % p ^ r = m }).ncard : ℝ) ^ 2 ≤
            C * ((p ^ r : ℕ) : ℝ)) :
    ∃ A : Set ℕ,
      (∀ᶠ n in Filter.atTop, Erdos1192.f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2) =O[Filter.atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) :=
  c2_exists_basis_of_modular_blocks r hr
    (c5_hasModularBlockFamily_of_prime_pow_blocks r hr C hC P0 hblock)

lemma c5_target_of_prime_pow_blocks
    (h : ∀ r ≥ 3, ∃ (C : ℝ) (P0 : ℕ), 0 ≤ C ∧
      ∀ p : ℕ, Nat.Prime p → P0 ≤ p →
        ∃ B : Finset ℕ,
          (∀ a ∈ B, a < p ^ r) ∧
          (∀ m < p ^ r, ∃ v : Fin r → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % p ^ r = m) ∧
          ∑ m ∈ Finset.range (p ^ r),
            (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % p ^ r = m }).ncard : ℝ) ^ 2 ≤
              C * ((p ^ r : ℕ) : ℝ)) :
    True ↔ ∀ r ≥ 2, ∃ A : Set ℕ,
      (∀ᶠ n in Filter.atTop, Erdos1192.f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2) =O[Filter.atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  apply c5_target_of_ge_three
  intro r hr
  rcases h r hr with ⟨C, P0, hC, hblock⟩
  exact c5_hasModularBlockFamily_of_prime_pow_blocks r (by omega) C hC P0 hblock

lemma c5_ncard_coe_finset {α : Type*} (s : Finset α) : (s : Set α).ncard = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Set.ncard_empty, Finset.card_empty]
  | @insert a s ha ih =>
    have hEq : ((insert a s : Finset α) : Set α) = {a} ∪ (s : Set α) := by
      ext x
      simp only [Finset.coe_insert, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    have hdisj : Disjoint ({a} : Set α) (s : Set α) :=
      Set.disjoint_singleton_left.mpr ha
    have hcard : (insert a s).card = 1 + s.card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_insert ha, ← Finset.card_eq_sum_ones]
    rw [hEq, Set.ncard_union_eq hdisj (Set.finite_singleton a) s.finite_toSet,
      Set.ncard_singleton, ih, hcard]

lemma c5_card_eq_sum_card_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (φ : α → β) (hφ : ∀ a ∈ s, φ a ∈ t) :
    s.card = ∑ b ∈ t, (s.filter (fun a => φ a = b)).card := by
  have h1 : ∀ b ∈ t, (s.filter (fun a => φ a = b)).card =
      ∑ a ∈ s, if φ a = b then 1 else 0 := by
    intro b _
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ a ∈ s, (∑ b ∈ t, if φ a = b then 1 else 0) = 1 := by
    intro a ha
    rw [Finset.sum_ite_eq t (φ a) (fun _ => 1)]
    simp only [hφ a ha, ↓reduceIte]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]

lemma c5_subgroup_branch_energy_ge (B H S : Finset ℕ) (r M : ℕ)
    (hHB : H ⊆ B) (hSM : S ⊆ Finset.range M)
    (hmap : ∀ v : Fin r → ℕ, (∀ i, v i ∈ H) → (∑ i, v i) % M ∈ S) :
    ((H.card ^ r : ℕ) : ℝ) ^ 2 ≤
      (S.card : ℝ) * ∑ m ∈ Finset.range M,
        (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) ^ 2 := by
  classical
  let FH : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ : Fin r => H)
  have hFH_card : FH.card = H.card ^ r := by
    dsimp only [FH]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hFH_map : ∀ v ∈ FH, (∑ i : Fin r, v i) % M ∈ S := by
    intro v hv
    exact hmap v (Fintype.mem_piFinset.mp hv)
  have hfib : H.card ^ r = ∑ m ∈ S, (FH.filter (fun v => (∑ i : Fin r, v i) % M = m)).card := by
    rw [← hFH_card]
    exact c5_card_eq_sum_card_fiber FH S (fun v => (∑ i : Fin r, v i) % M) hFH_map
  have hle_m : ∀ m ∈ S,
      (FH.filter (fun v => (∑ i : Fin r, v i) % M = m)).card ≤
        ({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard := by
    intro m _
    rw [← c5_ncard_coe_finset]
    have hCm_fin : ({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).Finite := by
      let U : Set (Fin r → ℕ) := Set.pi Set.univ (fun _ => (B : Set ℕ))
      exact (Set.Finite.pi (fun _ => B.finite_toSet)).subset (fun v hv i _ => hv.1 i)
    refine Set.ncard_le_ncard ?_ hCm_fin
    intro v hv
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv) with ⟨hvFH, hvmod⟩
    exact ⟨fun i => Finset.mem_coe.mpr (hHB (Fintype.mem_piFinset.mp hvFH i)), hvmod⟩
  have hsum_nat : H.card ^ r ≤ ∑ m ∈ S,
      ({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard := by
    rw [hfib]
    exact Finset.sum_le_sum hle_m
  have hsum_real : ((H.card ^ r : ℕ) : ℝ) ≤ ∑ m ∈ S,
      (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) := by
    exact_mod_cast hsum_nat
  have hsq : ((H.card ^ r : ℕ) : ℝ) ^ 2 ≤
      (∑ m ∈ S, (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_real 2
  have hcs : (∑ m ∈ S, (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ)) ^ 2 ≤
      (S.card : ℝ) * ∑ m ∈ S,
        (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsub : ∑ m ∈ S,
        (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.range M,
        (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hSM (fun _ _ _ => sq_nonneg _)
  exact le_trans hsq (le_trans hcs (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg S.card)))

lemma c5_cyclic_energy_cauchy_schwarz (B : Finset ℕ) (r M : ℕ) (hM : 0 < M) :
    ((B.card ^ r : ℕ) : ℝ) ^ 2 ≤
      (M : ℝ) * ∑ m ∈ Finset.range M,
        (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) ^ 2 := by
  have h := c5_subgroup_branch_energy_ge B B (Finset.range M) r M
    (Finset.Subset.refl B) (Finset.Subset.refl (Finset.range M))
    (fun v _ => Finset.mem_range.mpr (Nat.mod_lt _ hM))
  rwa [Finset.card_range] at h

lemma c5_cyclic_cover_card_ge (B : Finset ℕ) (r M : ℕ) (hM : 0 < M)
    (hcov : ∀ m < M, ∃ v : Fin r → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % M = m) :
    M ≤ B.card ^ r := by
  classical
  let FB : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ : Fin r => B)
  have hFB_card : FB.card = B.card ^ r := by
    dsimp only [FB]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfib : B.card ^ r = ∑ m ∈ Finset.range M, (FB.filter (fun v => (∑ i : Fin r, v i) % M = m)).card := by
    rw [← hFB_card]
    exact c5_card_eq_sum_card_fiber FB (Finset.range M) (fun v => (∑ i : Fin r, v i) % M)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hM))
  rw [hfib]
  have h1 : ∀ m ∈ Finset.range M, 1 ≤ (FB.filter (fun v => (∑ i : Fin r, v i) % M = m)).card := by
    intro m hm
    rcases hcov m (Finset.mem_range.mp hm) with ⟨v, hvB, hvmod⟩
    have hvmem : v ∈ FB.filter (fun v => (∑ i : Fin r, v i) % M = m) :=
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hvB, hvmod⟩
    exact Finset.card_pos.mpr ⟨v, hvmem⟩
  calc M = (Finset.range M).card := (Finset.card_range M).symm
    _ = ∑ _m ∈ Finset.range M, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ m ∈ Finset.range M, (FB.filter (fun v => (∑ i : Fin r, v i) % M = m)).card :=
      Finset.sum_le_sum h1

lemma c5_cyclic_cover_energy_ge (B : Finset ℕ) (r M : ℕ) (hM : 0 < M)
    (hcov : ∀ m < M, ∃ v : Fin r → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % M = m) :
    (M : ℝ) ≤ ∑ m ∈ Finset.range M,
      (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) ^ 2 := by
  have hcard : (M : ℝ) ≤ ((B.card ^ r : ℕ) : ℝ) :=
    Nat.cast_le.mpr (c5_cyclic_cover_card_ge B r M hM hcov)
  have hsq : (M : ℝ) ^ 2 ≤ ((B.card ^ r : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg M) hcard 2
  have hcs := c5_cyclic_energy_cauchy_schwarz B r M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmul : (M : ℝ) * (M : ℝ) ≤ (M : ℝ) * ∑ m ∈ Finset.range M,
      (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) ^ 2 := by
    rw [← sq]
    exact le_trans hsq hcs
  exact le_of_mul_le_mul_left hmul hMpos

def c6_cyclicRep (B : Finset ℕ) (r M m : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin r => B)).filter (fun v => (∑ i, v i) % M = m)).card

def c6_cyclicEnergy (B : Finset ℕ) (r M : ℕ) : ℕ :=
  ∑ m ∈ Finset.range M, (c6_cyclicRep B r M m) ^ 2

lemma c6_ncard_eq_cyclicRep (B : Finset ℕ) (r M m : ℕ) :
    ({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard =
      c6_cyclicRep B r M m := by
  have hset :
      ({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m } : Set (Fin r → ℕ)) =
      (((Fintype.piFinset (fun _ : Fin r => B)).filter (fun v => (∑ i, v i) % M = m) :
        Finset (Fin r → ℕ)) : Set (Fin r → ℕ)) := by
    ext v
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
  rw [hset, c5_ncard_coe_finset]
  rfl

lemma c6_cyclicEnergy_cast (B : Finset ℕ) (r M : ℕ) :
    (c6_cyclicEnergy B r M : ℝ) =
      ∑ m ∈ Finset.range M,
        (({ v : Fin r → ℕ | (∀ i, v i ∈ (B : Set ℕ)) ∧ (∑ i, v i) % M = m }).ncard : ℝ) ^ 2 := by
  unfold c6_cyclicEnergy
  push_cast
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [c6_ncard_eq_cyclicRep]

lemma c6_exists_rep_iff_pos_cyclicRep (B : Finset ℕ) (r M m : ℕ) :
    (∃ v : Fin r → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % M = m) ↔ 0 < c6_cyclicRep B r M m := by
  unfold c6_cyclicRep
  rw [Finset.card_pos]
  constructor
  · rintro ⟨v, hv, hsum⟩
    refine ⟨v, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hv, hsum⟩⟩
  · rintro ⟨v, hv⟩
    rcases Finset.mem_filter.mp hv with ⟨hpi, hsum⟩
    exact ⟨v, Fintype.mem_piFinset.mp hpi, hsum⟩

def c6_OpenCyclicJustBasisGap : Prop :=
  ∀ r ≥ 3, ∃ (R C : ℕ) (M : ℕ → ℕ) (B : ℕ → Finset ℕ),
    2 ≤ R ∧ 0 < M 0 ∧
    (∀ k, 2 * M k ≤ M (k + 1)) ∧
    (∀ k, M (k + 1) ≤ R * M k) ∧
    (∀ k a, a ∈ B k → a < M k) ∧
    (∀ k m, m < M k → 0 < c6_cyclicRep (B k) r (M k) m) ∧
    (∀ k, c6_cyclicEnergy (B k) r (M k) ≤ C * M k)

lemma c6_target_of_open_gap (h_gap : c6_OpenCyclicJustBasisGap) :
    True ↔ ∀ r ≥ 2, ∃ A : Set ℕ,
      (∀ᶠ n in Filter.atTop, Erdos1192.f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ Finset.range (x + 1), (Erdos1192.f_r A r n : ℝ) ^ 2) =O[Filter.atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  apply c5_target_of_ge_three
  intro r hr
  rcases h_gap r hr with ⟨R, C, M, B, hR, hM0, hgrow, hbd, hlt, hcov, henergy⟩
  apply c5_hasModularBlockFamily_of_cyclic
  refine ⟨R, (C : ℝ), M, B, hR, Nat.cast_nonneg C, hM0, hgrow, hbd, hlt, ?_, ?_⟩
  · intro k m hm
    exact (c6_exists_rep_iff_pos_cyclicRep (B k) r (M k) m).mpr (hcov k m hm)
  · intro k
    rw [← c6_cyclicEnergy_cast]
    exact_mod_cast henergy k

lemma c6_cyclicRep_mono {H B : Finset ℕ} (hHB : H ⊆ B) (r M m : ℕ) :
    c6_cyclicRep H r M m ≤ c6_cyclicRep B r M m := by
  unfold c6_cyclicRep
  apply Finset.card_le_card
  intro v hv
  rcases Finset.mem_filter.mp hv with ⟨hpi, hsum⟩
  exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hHB (Fintype.mem_piFinset.mp hpi i)), hsum⟩

lemma c6_cyclicEnergy_mono {H B : Finset ℕ} (hHB : H ⊆ B) (r M : ℕ) :
    c6_cyclicEnergy H r M ≤ c6_cyclicEnergy B r M := by
  unfold c6_cyclicEnergy
  refine Finset.sum_le_sum ?_
  intro m _
  exact Nat.pow_le_pow_left (c6_cyclicRep_mono hHB r M m) 2

lemma c6_subset_sumset_energy_ge (B H S : Finset ℕ) (r M : ℕ)
    (hHB : H ⊆ B) (hSM : S ⊆ Finset.range M)
    (hmap : ∀ v : Fin r → ℕ, (∀ i, v i ∈ H) → (∑ i, v i) % M ∈ S) :
    H.card ^ (2 * r) ≤ S.card * c6_cyclicEnergy B r M := by
  have hreal := c5_subgroup_branch_energy_ge B H S r M hHB hSM hmap
  rw [← c6_cyclicEnergy_cast] at hreal
  have hpow : (((H.card ^ r : ℕ) : ℝ) ^ 2) = ((H.card ^ (2 * r) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hpow] at hreal
  exact_mod_cast hreal

lemma c6_planar_branch_energy_ge (B H S : Finset ℕ) (p : ℕ)
    (hp : 0 < p) (hHB : H ⊆ B) (hcard : p ≤ H.card)
    (hSM : S ⊆ Finset.range (p ^ 3)) (hScard : S.card ≤ p ^ 2)
    (hmap : ∀ v : Fin 3 → ℕ, (∀ i, v i ∈ H) → (∑ i, v i) % p ^ 3 ∈ S) :
    p ^ 4 ≤ c6_cyclicEnergy B 3 (p ^ 3) := by
  have h1 := c6_subset_sumset_energy_ge B H S 3 (p ^ 3) hHB hSM hmap
  have h2 : p ^ 6 ≤ H.card ^ (2 * 3) := Nat.pow_le_pow_left hcard 6
  have h3 : S.card * c6_cyclicEnergy B 3 (p ^ 3) ≤ p ^ 2 * c6_cyclicEnergy B 3 (p ^ 3) :=
    Nat.mul_le_mul_right _ hScard
  have h4 : p ^ 2 * p ^ 4 ≤ p ^ 2 * c6_cyclicEnergy B 3 (p ^ 3) := by
    calc p ^ 2 * p ^ 4 = p ^ 6 := by ring
      _ ≤ H.card ^ (2 * 3) := h2
      _ ≤ S.card * c6_cyclicEnergy B 3 (p ^ 3) := h1
      _ ≤ p ^ 2 * c6_cyclicEnergy B 3 (p ^ 3) := h3
  exact Nat.le_of_mul_le_mul_left h4 (pow_pos hp 2)

lemma c6_cyclic_energy_ge_card_pow (B : Finset ℕ) (r M : ℕ) (hM : 0 < M) :
    B.card ^ (2 * r) ≤ M * c6_cyclicEnergy B r M := by
  have hreal := c5_cyclic_energy_cauchy_schwarz B r M hM
  rw [← c6_cyclicEnergy_cast] at hreal
  have hpow : (((B.card ^ r : ℕ) : ℝ) ^ 2) = ((B.card ^ (2 * r) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hpow] at hreal
  exact_mod_cast hreal

lemma c6_card_injective_piFinset (B : Finset ℕ) (r : ℕ) :
    ((Fintype.piFinset (fun _ : Fin r => B)).filter Function.Injective).card =
      Nat.descFactorial B.card r := by
  have h1 : Fintype.card (Fin r ↪ { x : ℕ // x ∈ B }) = Nat.descFactorial B.card r := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  rw [← h1, ← Finset.card_univ]
  refine Finset.card_bij (fun (v : Fin r → ℕ) (hv : v ∈ (Fintype.piFinset (fun _ : Fin r => B)).filter Function.Injective) =>
    ⟨fun i => ⟨v i, Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 i⟩,
      fun i j h => (Finset.mem_filter.mp hv).2 (congrArg Subtype.val h)⟩) ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro v₁ _ v₂ _ hEq
    funext i
    exact congrArg Subtype.val (DFunLike.congr_fun hEq i)
  · intro f _
    refine ⟨fun i => (f i).1, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (f i).2), ?_⟩
      intro i j h
      exact f.injective (Subtype.ext h)
    · ext i
      rfl

lemma c6_cyclicEnergy_eq_sum_tuples (B : Finset ℕ) (r M : ℕ) (hM : 0 < M) :
    c6_cyclicEnergy B r M =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin r => B), c6_cyclicRep B r M ((∑ i, v i) % M) := by
  unfold c6_cyclicEnergy
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin r → ℕ => (∑ i, v i) % M)
    (t := Finset.range M) (fun v _ => Finset.mem_range.mpr (Nat.mod_lt _ hM))]
  refine Finset.sum_congr rfl ?_
  intro m _
  have hconst :
      ∑ x ∈ (Fintype.piFinset (fun _ : Fin r => B)).filter (fun v => (∑ i, v i) % M = m),
        c6_cyclicRep B r M ((∑ i, x i) % M) =
      ∑ _x ∈ (Fintype.piFinset (fun _ : Fin r => B)).filter (fun v => (∑ i, v i) % M = m),
        c6_cyclicRep B r M m := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]
  unfold c6_cyclicRep
  ring

lemma c6_factorial_le_cyclicRep_of_injective (B : Finset ℕ) (r M : ℕ)
    (v : Fin r → ℕ) (hv : ∀ i, v i ∈ B) (hinj : Function.Injective v) :
    Nat.factorial r ≤ c6_cyclicRep B r M ((∑ i, v i) % M) := by
  unfold c6_cyclicRep
  have hcard : Fintype.card (Equiv.Perm (Fin r)) = Nat.factorial r := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  have hfin : (Finset.univ : Finset (Equiv.Perm (Fin r))).card ≤
      ((Fintype.piFinset (fun _ : Fin r => B)).filter
        (fun w => (∑ i, w i) % M = (∑ i, v i) % M)).card := by
    refine Finset.card_le_card_of_injOn (fun σ => v ∘ σ) ?_ ?_
    · intro σ _
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hv (σ i)), ?_⟩
      congr 1
      exact Equiv.sum_comp σ v
    · intro σ₁ _ σ₂ _ hEq
      exact Equiv.ext (fun i => hinj (congrFun hEq i))
  simpa only [Finset.card_univ] using hfin

lemma c6_cyclic_energy_ge_perm (B : Finset ℕ) (r M : ℕ) (hM : 0 < M) :
    Nat.factorial r * Nat.descFactorial B.card r ≤ c6_cyclicEnergy B r M := by
  rw [c6_cyclicEnergy_eq_sum_tuples B r M hM]
  calc Nat.factorial r * Nat.descFactorial B.card r
      = ((Fintype.piFinset (fun _ : Fin r => B)).filter Function.Injective).card *
          Nat.factorial r := by rw [c6_card_injective_piFinset, mul_comm]
    _ = ∑ _v ∈ (Fintype.piFinset (fun _ : Fin r => B)).filter Function.Injective,
          Nat.factorial r := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ (Fintype.piFinset (fun _ : Fin r => B)).filter Function.Injective,
          c6_cyclicRep B r M ((∑ i, v i) % M) := by
        refine Finset.sum_le_sum ?_
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hpi, hinj⟩
        exact c6_factorial_le_cyclicRep_of_injective B r M v (Fintype.mem_piFinset.mp hpi) hinj
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin r => B),
          c6_cyclicRep B r M ((∑ i, v i) % M) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma c6_crt_mod_inj {M₁ M₂ x y : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (hx : x < M₁ * M₂) (hy : y < M₁ * M₂)
    (h1 : x % M₁ = y % M₁) (h2 : x % M₂ = y % M₂) : x = y := by
  have hmod : x ≡ y [MOD M₁ * M₂] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
  exact hmod

lemma c6_crt_exists_unique {M₁ M₂ a b : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (ha : a < M₁) (hb : b < M₂) :
    ∃ x < M₁ * M₂, x % M₁ = a ∧ x % M₂ = b := by
  have hpos : 0 < M₁ * M₂ := Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) (Nat.pos_of_ne_zero (by omega))
  let crt := Nat.chineseRemainder hcop a b
  refine ⟨crt.val % (M₁ * M₂), Nat.mod_lt _ hpos, ?_, ?_⟩
  · have h1 : crt.val % (M₁ * M₂) % M₁ = crt.val % M₁ :=
      Nat.mod_mod_of_dvd crt.val (dvd_mul_right M₁ M₂)
    rw [h1, crt.property.1, Nat.mod_eq_of_lt ha]
  · have h2 : crt.val % (M₁ * M₂) % M₂ = crt.val % M₂ :=
      Nat.mod_mod_of_dvd crt.val (dvd_mul_left M₂ M₁)
    rw [h2, crt.property.2, Nat.mod_eq_of_lt hb]

lemma c6_crt_cyclicRep_mul {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (B₁ B₂ : Finset ℕ) (hB₁ : ∀ a ∈ B₁, a < M₁) (hB₂ : ∀ b ∈ B₂, b < M₂)
    (r m : ℕ) (hm : m < M₁ * M₂) :
    c6_cyclicRep ((Finset.range (M₁ * M₂)).filter (fun x => x % M₁ ∈ B₁ ∧ x % M₂ ∈ B₂)) r (M₁ * M₂) m =
      c6_cyclicRep B₁ r M₁ (m % M₁) * c6_cyclicRep B₂ r M₂ (m % M₂) := by
  unfold c6_cyclicRep
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun (v : Fin r → ℕ) _ => (fun i => v i % M₁, fun i => v i % M₂)) ?_ ?_ ?_
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hpi, hsum⟩
    have hmem : ∀ i, v i < M₁ * M₂ ∧ v i % M₁ ∈ B₁ ∧ v i % M₂ ∈ B₂ := by
      intro i
      have hi := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hpi i)
      exact ⟨Finset.mem_range.mp hi.1, hi.2.1, hi.2.2⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (hmem i).2.1), ?_⟩
      rw [c5_sum_mod_eq, ← hsum, Nat.mod_mod_of_dvd _ (dvd_mul_right M₁ M₂)]
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (hmem i).2.2), ?_⟩
      rw [c5_sum_mod_eq, ← hsum, Nat.mod_mod_of_dvd _ (dvd_mul_left M₂ M₁)]
  · intro v₁ hv₁ v₂ hv₂ hEq
    have h1 : (fun i => v₁ i % M₁) = (fun i => v₂ i % M₁) := congrArg Prod.fst hEq
    have h2 : (fun i => v₁ i % M₂) = (fun i => v₂ i % M₂) := congrArg Prod.snd hEq
    funext i
    have hlt₁ : v₁ i < M₁ * M₂ :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv₁).1 i)).1
    have hlt₂ : v₂ i < M₁ * M₂ :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv₂).1 i)).1
    exact c6_crt_mod_inj hcop hlt₁ hlt₂ (congrFun h1 i) (congrFun h2 i)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hpi1, hsum1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hpi2, hsum2⟩
    have hex : ∀ i, ∃ x < M₁ * M₂, x % M₁ = p.1 i ∧ x % M₂ = p.2 i := fun i =>
      c6_crt_exists_unique hcop (hB₁ _ (Fintype.mem_piFinset.mp hpi1 i))
        (hB₂ _ (Fintype.mem_piFinset.mp hpi2 i))
    choose v hvlt hv1 hv2 using hex
    refine ⟨v, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hvlt i),
          by rw [hv1 i]; exact Fintype.mem_piFinset.mp hpi1 i,
          by rw [hv2 i]; exact Fintype.mem_piFinset.mp hpi2 i⟩
      · have hpos : 0 < M₁ * M₂ := by omega
        apply c6_crt_mod_inj hcop (Nat.mod_lt _ hpos) hm
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right M₁ M₂), ← c5_sum_mod_eq]
          simp only [hv1]
          exact hsum1
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M₂ M₁), ← c5_sum_mod_eq]
          simp only [hv2]
          exact hsum2
    · exact Prod.ext (funext hv1) (funext hv2)

lemma c6_cyclic_r3_energy_ge_perm (B : Finset ℕ) (M : ℕ) (hM : 0 < M) :
    6 * (B.card * (B.card - 1) * (B.card - 2)) ≤ c6_cyclicEnergy B 3 M := by
  have h := c6_cyclic_energy_ge_perm B 3 M hM
  have hfac : Nat.factorial 3 = 6 := by decide
  have hdesc : Nat.descFactorial B.card 3 = B.card * (B.card - 1) * (B.card - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
    ac_rfl
  rw [hfac, hdesc] at h
  exact h

lemma c6_crt_cyclicEnergy_mul {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (B₁ B₂ : Finset ℕ) (hB₁ : ∀ a ∈ B₁, a < M₁) (hB₂ : ∀ b ∈ B₂, b < M₂) (r : ℕ) :
    c6_cyclicEnergy ((Finset.range (M₁ * M₂)).filter (fun x => x % M₁ ∈ B₁ ∧ x % M₂ ∈ B₂)) r (M₁ * M₂) =
      c6_cyclicEnergy B₁ r M₁ * c6_cyclicEnergy B₂ r M₂ := by
  unfold c6_cyclicEnergy
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun m _ => (m % M₁, m % M₂)) ?_ ?_ ?_ ?_
  · intro m hm
    have hlt := Finset.mem_range.mp hm
    have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hlt; omega)
    have hM₂ : 0 < M₂ := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hlt; omega)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM₁),
      Finset.mem_range.mpr (Nat.mod_lt _ hM₂)⟩
  · intro m₁ hm₁ m₂ hm₂ hEq
    exact c6_crt_mod_inj hcop (Finset.mem_range.mp hm₁) (Finset.mem_range.mp hm₂)
      (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases c6_crt_exists_unique hcop (Finset.mem_range.mp hp1) (Finset.mem_range.mp hp2) with
      ⟨m, hm, h1, h2⟩
    exact ⟨m, Finset.mem_range.mpr hm, Prod.ext h1 h2⟩
  · intro m hm
    rw [c6_crt_cyclicRep_mul hcop B₁ B₂ hB₁ hB₂ r m (Finset.mem_range.mp hm)]
    ring

lemma c6_crt_energy_ratio_mul {M₁ M₂ c₁ c₂ r : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (B₁ B₂ : Finset ℕ) (hB₁ : ∀ a ∈ B₁, a < M₁) (hB₂ : ∀ b ∈ B₂, b < M₂)
    (hE₁ : c₁ * M₁ ≤ c6_cyclicEnergy B₁ r M₁)
    (hE₂ : c₂ * M₂ ≤ c6_cyclicEnergy B₂ r M₂) :
    (c₁ * c₂) * (M₁ * M₂) ≤
      c6_cyclicEnergy ((Finset.range (M₁ * M₂)).filter (fun x => x % M₁ ∈ B₁ ∧ x % M₂ ∈ B₂)) r (M₁ * M₂) := by
  rw [c6_crt_cyclicEnergy_mul hcop B₁ B₂ hB₁ hB₂ r]
  calc (c₁ * c₂) * (M₁ * M₂) = (c₁ * M₁) * (c₂ * M₂) := by ring
    _ ≤ c6_cyclicEnergy B₁ r M₁ * c6_cyclicEnergy B₂ r M₂ := Nat.mul_le_mul hE₁ hE₂

def c6_listTripleRep (L : List ℕ) (M m : ℕ) : ℕ :=
  (L.map (fun a => (L.map (fun b => (L.map (fun c => if (a + b + c) % M = m then 1 else 0)).sum)).sum)).sum

lemma c6_cyclicRep_three_eq_sum (B : Finset ℕ) (M m : ℕ) :
    c6_cyclicRep B 3 M m =
      ∑ a ∈ B, ∑ b ∈ B, ∑ c ∈ B, if (a + b + c) % M = m then 1 else 0 := by
  unfold c6_cyclicRep
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hpi :
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => B), (if (∑ i, v i) % M = m then 1 else 0) =
      ∑ p ∈ (B ×ˢ B) ×ˢ B, (if (p.1.1 + p.1.2 + p.2) % M = m then 1 else 0) := by
    refine Finset.sum_bij (fun (v : Fin 3 → ℕ) _ => ((v 0, v 1), v 2)) ?_ ?_ ?_ ?_
    · intro v hv
      have h := Fintype.mem_piFinset.mp hv
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h 0, h 1⟩, h 2⟩
    · intro v₁ _ v₂ _ hEq
      funext i
      fin_cases i
      · exact congrArg (fun p => p.1.1) hEq
      · exact congrArg (fun p => p.1.2) hEq
      · exact congrArg Prod.snd hEq
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hp1 with ⟨h0, h1⟩
      refine ⟨![p.1.1, p.1.2, p.2], Fintype.mem_piFinset.mpr (fun i => ?_), rfl⟩
      fin_cases i
      · exact h0
      · exact h1
      · exact hp2
    · intro v _
      simp only [Fin.sum_univ_three]
  rw [hpi, Finset.sum_product, Finset.sum_product]

def c6_listTripleEnergy (L : List ℕ) (M : ℕ) : ℕ :=
  ((List.range M).map (fun m => (c6_listTripleRep L M m) ^ 2)).sum

lemma c7_r3_cover_energy_ge_two_mul (B : Finset ℕ) (M : ℕ)
    (hM : 28 ≤ M) (_hB : ∀ x ∈ B, x < M)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B 3 M m) :
    2 * M ≤ c6_cyclicEnergy B 3 M := by
  have hMpos : 0 < M := by omega
  have hcov' : ∀ m < M, ∃ v : Fin 3 → ℕ, (∀ i, v i ∈ B) ∧ (∑ i, v i) % M = m := by
    intro m hm
    exact (c6_exists_rep_iff_pos_cyclicRep B 3 M m).mpr (hcov m hm)
  have hcard_pow : M ≤ B.card ^ 3 := c5_cyclic_cover_card_ge B 3 M hMpos hcov'
  have hcard4 : 4 ≤ B.card := by
    by_contra hlt
    have hle3 : B.card ≤ 3 := by omega
    have hpow : B.card ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left hle3 3
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hcard4
  have hpoly : 2 * B.card ^ 3 ≤ 6 * (B.card * (B.card - 1) * (B.card - 2)) := by
    have h1 : B.card - 1 = 3 + k := by omega
    have h2 : B.card - 2 = 2 + k := by omega
    rw [h1, h2, hk]
    have heq : 6 * ((4 + k) * (3 + k) * (2 + k)) =
        2 * (4 + k) ^ 3 + (4 * k ^ 3 + 30 * k ^ 2 + 60 * k + 16) := by ring
    omega
  have hperm := c6_cyclic_r3_energy_ge_perm B M hMpos
  omega

lemma c7_crt_r3_energy_ratio_ge_two_pow :
    ∀ (k : ℕ) (Ms : Fin k → ℕ) (Bs : Fin k → Finset ℕ),
      (∀ i, 28 ≤ Ms i) → (∀ i j, i ≠ j → Nat.Coprime (Ms i) (Ms j)) →
      (∀ i, ∀ x ∈ Bs i, x < Ms i) →
      (∀ i, ∀ m < Ms i, 0 < c6_cyclicRep (Bs i) 3 (Ms i) m) →
      ∃ B : Finset ℕ, (∀ x ∈ B, x < ∏ i, Ms i) ∧
        (∀ m < ∏ i, Ms i, 0 < c6_cyclicRep B 3 (∏ i, Ms i) m) ∧
        2 ^ k * (∏ i, Ms i) ≤ c6_cyclicEnergy B 3 (∏ i, Ms i) := by
  intro k
  induction k with
  | zero =>
    intro Ms Bs _ _ _ _
    refine ⟨{0}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      simp [hx]
    · intro m hm
      simp only [Finset.univ_eq_empty, Finset.prod_empty] at hm
      have hm0 : m = 0 := by omega
      subst hm0
      rw [Finset.univ_eq_empty, Finset.prod_empty]
      rw [← c6_exists_rep_iff_pos_cyclicRep]
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro _; simp
      · simp
    · rw [Finset.univ_eq_empty, Finset.prod_empty]
      have hpos : 0 < c6_cyclicRep ({0} : Finset ℕ) 3 1 0 := by
        rw [← c6_exists_rep_iff_pos_cyclicRep]
        exact ⟨fun _ => 0, fun _ => by simp, by simp⟩
      have hge : 1 ≤ c6_cyclicRep ({0} : Finset ℕ) 3 1 0 := hpos
      have hsq : 1 ≤ (c6_cyclicRep ({0} : Finset ℕ) 3 1 0) ^ 2 := by nlinarith
      have hE : c6_cyclicEnergy ({0} : Finset ℕ) 3 1 = (c6_cyclicRep ({0} : Finset ℕ) 3 1 0) ^ 2 := by
        dsimp only [c6_cyclicEnergy]
        simp
      rw [hE]
      simpa using hsq
  | succ k ih =>
    intro Ms Bs hM hcop hB hcov
    let Ms' : Fin k → ℕ := fun i => Ms i.succ
    let Bs' : Fin k → Finset ℕ := fun i => Bs i.succ
    have hM' : ∀ i, 28 ≤ Ms' i := fun i => hM i.succ
    have hcop' : ∀ i j, i ≠ j → Nat.Coprime (Ms' i) (Ms' j) := by
      intro i j hij
      exact hcop i.succ j.succ (fun h => hij (Fin.succ_injective k h))
    have hB' : ∀ i, ∀ x ∈ Bs' i, x < Ms' i := fun i => hB i.succ
    have hcov' : ∀ i, ∀ m < Ms' i, 0 < c6_cyclicRep (Bs' i) 3 (Ms' i) m := fun i => hcov i.succ
    obtain ⟨B_tail, hB_tail, hcov_tail, hE_tail⟩ := ih Ms' Bs' hM' hcop' hB' hcov'
    let M0 : ℕ := Ms 0
    let M_tail : ℕ := ∏ i : Fin k, Ms' i
    have hprod_eq : (∏ i : Fin (k + 1), Ms i) = M0 * M_tail := Fin.prod_univ_succ Ms
    have hcop0 : Nat.Coprime M0 M_tail := by
      dsimp only [M0, M_tail]
      exact Nat.Coprime.prod_right fun i _ => hcop 0 i.succ (Fin.succ_ne_zero i).symm
    let B : Finset ℕ := (Finset.range (M0 * M_tail)).filter (fun x => x % M0 ∈ Bs 0 ∧ x % M_tail ∈ B_tail)
    have hM0_pos : 0 < M0 := by have := hM 0; omega
    have hM_tail_pos : 0 < M_tail := by
      dsimp only [M_tail]
      exact Finset.prod_pos fun i _ => by have := hM' i; omega
    have hE0 : 2 * M0 ≤ c6_cyclicEnergy (Bs 0) 3 M0 :=
      c7_r3_cover_energy_ge_two_mul (Bs 0) M0 (hM 0) (hB 0) (hcov 0)
    have hE_prod := c6_crt_energy_ratio_mul hcop0 (Bs 0) B_tail (hB 0) hB_tail hE0 hE_tail
    rw [hprod_eq]
    refine ⟨B, ?_, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    · intro m hm
      rw [c6_crt_cyclicRep_mul hcop0 (Bs 0) B_tail (hB 0) hB_tail 3 m hm]
      exact Nat.mul_pos (hcov 0 (m % M0) (Nat.mod_lt m hM0_pos))
        (hcov_tail (m % M_tail) (Nat.mod_lt m hM_tail_pos))
    · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hpow]
      exact hE_prod

lemma _probe_list (L : List ℕ) (M m : ℕ) :
    c6_listTripleRep L M m = (L.map fun a => (L.map fun b => (L.map fun c => if (a + b + c) % M = m then 1 else 0).sum).sum).sum := by
  rfl

lemma c7_sum_toFinset_eq_list_map_sum {α : Type*} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (f : α → ℕ) :
    ∑ x ∈ L.toFinset, f x = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons, Finset.sum_insert ha, List.map_cons, List.sum_cons, ih hnd.2]

lemma c7_cyclicRep_three_eq_list {L : List ℕ} (hnd : L.Nodup) (M m : ℕ) :
    c6_cyclicRep L.toFinset 3 M m = c6_listTripleRep L M m := by
  rw [c6_cyclicRep_three_eq_sum]
  dsimp only [c6_listTripleRep]
  rw [c7_sum_toFinset_eq_list_map_sum L hnd]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [c7_sum_toFinset_eq_list_map_sum L hnd]
  congr 1
  apply List.map_congr_left
  intro b _
  exact c7_sum_toFinset_eq_list_map_sum L hnd _

lemma c7_cyclicEnergy_three_eq_list {L : List ℕ} (hnd : L.Nodup) (M : ℕ) :
    c6_cyclicEnergy L.toFinset 3 M = c6_listTripleEnergy L M := by
  dsimp only [c6_cyclicEnergy, c6_listTripleEnergy]
  have hrange : Finset.range M = (List.range M).toFinset := by
    ext m
    simp only [Finset.mem_range, List.mem_toFinset, List.mem_range]
  rw [hrange, c7_sum_toFinset_eq_list_map_sum (List.range M) (List.nodup_range)]
  congr 1
  apply List.map_congr_left
  intro m _
  rw [c7_cyclicRep_three_eq_list hnd M m]

def c7_addEnergy3 {G : Type*} [AddCommMonoid G] [DecidableEq G] (B : Finset G) : ℕ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => B),
    ((Fintype.piFinset (fun _ : Fin 3 => B)).filter (fun w => ∑ i, w i = ∑ i, v i)).card

lemma c8_card_le_pairs (n : ℕ) :
    2 * ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≤ p.2).card = n * (n + 1) := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≤ p.2
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 ≤ p.1
  have hUL_card : L.card = U.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
  have hunion : U ∪ L = Finset.univ := by
    ext p
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total p.1 p.2
  have hinter : U ∩ L = Finset.univ.image (fun i : Fin n => (i, i)) := by
    ext p
    simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨p.1, Prod.ext rfl (le_antisymm h1 h2)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨le_rfl, le_rfl⟩
  have hcard_inter : (U ∩ L).card = n := by
    rw [hinter, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp only [Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter U L
  rw [hunion, hcard_inter, hUL_card] at hsum
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  nlinarith

lemma c8_twisted_cubic_signed_disc_isSquare {R : Type*} [CommRing R] (x y z : R) :
    let s₁ := x + y - z
    let s₂ := x ^ 2 + y ^ 2 - z ^ 2
    let s₃ := x ^ 3 + y ^ 3 - z ^ 3
    let D := 3 * (s₂ - s₁ ^ 2)
    let U := 2 * (s₃ - s₁ ^ 3)
    IsSquare (U ^ 2 - 4 * s₁ * D * U + 2 * D ^ 2 * (s₁ ^ 2 + s₂)) := by
  refine ⟨3 * ((x ^ 2 + y ^ 2 - z ^ 2) - (x + y - z) ^ 2) * (x - y), ?_⟩
  ring

lemma c8_twisted_cubic_miss_of_not_isSquare {F : Type*} [Field F] {t : F}
    (h3 : (3 : F) ≠ 0) (ht : t ≠ 0) (hnsq : ¬IsSquare (2 * t)) :
    ¬∃ x y z : F, x + y - z = 0 ∧ x ^ 2 + y ^ 2 - z ^ 2 = t ∧ x ^ 3 + y ^ 3 - z ^ 3 = 0 := by
  rintro ⟨x, y, z, h1, h2, h3eq⟩
  have hsq := c8_twisted_cubic_signed_disc_isSquare x y z
  dsimp only at hsq
  rw [h1, h2, h3eq] at hsq
  rcases hsq with ⟨r, hr⟩
  have h3t : (3 : F) * t ≠ 0 := mul_ne_zero h3 ht
  apply hnsq
  refine ⟨r / (3 * t), ?_⟩
  have hsq_eq : (r / (3 * t)) * (r / (3 * t)) = r * r / ((3 * t) * (3 * t)) := by
    rw [div_mul_div_comm]
  rw [hsq_eq]
  have hdenom : (3 * t) * (3 * t) ≠ 0 := mul_ne_zero h3t h3t
  rw [eq_div_iff hdenom]
  linear_combination hr

lemma c8_signed_triple_card_le {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    2 * ((A ×ˢ A ×ˢ A).image fun t => t.1 + t.2.1 - t.2.2).card ≤ A.card ^ 2 * (A.card + 1) := by
  let e : A ≃ Fin A.card := A.equivFin
  let U : Finset (Fin A.card × Fin A.card) := Finset.univ.filter fun p => p.1 ≤ p.2
  let S := U ×ˢ (Finset.univ : Finset (Fin A.card))
  let f : (Fin A.card × Fin A.card) × Fin A.card → G :=
    fun q => (e.symm q.1.1 : G) + (e.symm q.1.2 : G) - (e.symm q.2 : G)
  have hsub : ((A ×ˢ A ×ˢ A).image fun t => t.1 + t.2.1 - t.2.2) ⊆ S.image f := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨⟨a, b, c⟩, hmem, rfl⟩
    simp only [Finset.mem_product] at hmem
    rcases hmem with ⟨ha, hb, hc⟩
    let i := e ⟨a, ha⟩
    let j := e ⟨b, hb⟩
    let k := e ⟨c, hc⟩
    rcases le_total i j with hij | hji
    · refine Finset.mem_image.mpr ⟨((i, j), k), ?_, ?_⟩
      · simp only [S, U, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact hij
      · simp only [f, i, j, k, Equiv.symm_apply_apply]
    · refine Finset.mem_image.mpr ⟨((j, i), k), ?_, ?_⟩
      · simp only [S, U, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact hji
      · simp only [f, i, j, k, Equiv.symm_apply_apply]
        rw [add_comm]
  have hcard_le : ((A ×ˢ A ×ˢ A).image fun t => t.1 + t.2.1 - t.2.2).card ≤ U.card * A.card := by
    calc ((A ×ˢ A ×ˢ A).image fun t => t.1 + t.2.1 - t.2.2).card
        ≤ (S.image f).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ = U.card * A.card := by
          simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hU := c8_card_le_pairs A.card
  have hmul : 2 * (U.card * A.card) = A.card ^ 2 * (A.card + 1) := by
    calc 2 * (U.card * A.card) = (2 * U.card) * A.card := by ring
      _ = (A.card * (A.card + 1)) * A.card := by rw [hU]
      _ = A.card ^ 2 * (A.card + 1) := by ring
  omega

lemma c8_signed_triple_miss_card_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    2 * Fintype.card G ≤
      2 * (Finset.univ \ ((A ×ˢ A ×ˢ A).image fun t => t.1 + t.2.1 - t.2.2)).card +
        A.card ^ 2 * (A.card + 1) := by
  let S := (A ×ˢ A ×ˢ A).image fun t => t.1 + t.2.1 - t.2.2
  have hle : 2 * S.card ≤ A.card ^ 2 * (A.card + 1) := c8_signed_triple_card_le A
  have hadd : (Finset.univ \ S).card + S.card = Fintype.card G := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  change 2 * Fintype.card G ≤ 2 * (Finset.univ \ S).card + A.card ^ 2 * (A.card + 1)
  omega

def c8_cayleyA {p : ℕ} [Fact (Nat.Prime p)] (t : ZMod p) : ZMod p :=
  (1 - t ^ 2) / (1 + 3 * t ^ 2)

def c8_cayleyB {p : ℕ} [Fact (Nat.Prime p)] (t : ZMod p) : ZMod p :=
  (2 * t ^ 2 - 2 * t) / (1 + 3 * t ^ 2)

def c8_cayleyC {p : ℕ} [Fact (Nat.Prime p)] (t : ZMod p) : ZMod p :=
  (2 * t + 2 * t ^ 2) / (1 + 3 * t ^ 2)

def c8_cayleyRot {p : ℕ} [Fact (Nat.Prime p)] (t x y z : ZMod p) : ZMod p × ZMod p × ZMod p :=
  (c8_cayleyA t * x + c8_cayleyB t * y + c8_cayleyC t * z,
   c8_cayleyC t * x + c8_cayleyA t * y + c8_cayleyB t * z,
   c8_cayleyB t * x + c8_cayleyC t * y + c8_cayleyA t * z)

lemma c8_cayley_linear_eq {p : ℕ} [Fact (Nat.Prime p)] (t x y z : ZMod p)
    (ht : 1 + 3 * t ^ 2 ≠ 0) :
    let r := c8_cayleyRot t x y z
    r.1 + t * (r.2.1 - r.2.2) = x + t * (z - y) ∧
    r.2.1 + t * (r.2.2 - r.1) = y + t * (x - z) ∧
    r.2.2 + t * (r.1 - r.2.1) = z + t * (y - x) := by
  have hA : (1 + 3 * t ^ 2) * c8_cayleyA t = 1 - t ^ 2 := mul_div_cancel₀ _ ht
  have hB : (1 + 3 * t ^ 2) * c8_cayleyB t = 2 * t ^ 2 - 2 * t := mul_div_cancel₀ _ ht
  have hC : (1 + 3 * t ^ 2) * c8_cayleyC t = 2 * t + 2 * t ^ 2 := mul_div_cancel₀ _ ht
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ ht
    dsimp only [c8_cayleyRot]
    linear_combination (x + t * (y - z)) * hA + (y + t * (z - x)) * hB + (z + t * (x - y)) * hC
  · apply mul_left_cancel₀ ht
    dsimp only [c8_cayleyRot]
    linear_combination (y + t * (z - x)) * hA + (z + t * (x - y)) * hB + (x + t * (y - z)) * hC
  · apply mul_left_cancel₀ ht
    dsimp only [c8_cayleyRot]
    linear_combination (z + t * (x - y)) * hA + (x + t * (y - z)) * hB + (y + t * (z - x)) * hC

lemma c8_zmod_two_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := by
    have h' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
    exact (ZMod.natCast_eq_zero_iff 2 p).mp h'
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma c8_o2_cayley_orbit_inj {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (x y z t₁ t₂ : ZMod p) (ht₁ : 1 + 3 * t₁ ^ 2 ≠ 0) (ht₂ : 1 + 3 * t₂ ^ 2 ≠ 0)
    (hnd : ¬(x = y ∧ y = z)) (heq : c8_cayleyRot t₁ x y z = c8_cayleyRot t₂ x y z) :
    t₁ = t₂ := by
  by_contra hne
  have htdiff : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
  have h1 := c8_cayley_linear_eq t₁ x y z ht₁
  have h2 := c8_cayley_linear_eq t₂ x y z ht₂
  rw [← heq] at h2
  set X := (c8_cayleyRot t₁ x y z).1
  set Y := (c8_cayleyRot t₁ x y z).2.1
  set Z := (c8_cayleyRot t₁ x y z).2.2
  have hYZ : Y - Z = z - y := by
    have hsub : (t₁ - t₂) * ((Y - Z) - (z - y)) = 0 := by
      linear_combination h1.1 - h2.1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left htdiff)
  have hZX : Z - X = x - z := by
    have hsub : (t₁ - t₂) * ((Z - X) - (x - z)) = 0 := by
      linear_combination h1.2.1 - h2.2.1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left htdiff)
  have hXY : X - Y = y - x := by
    have hsub : (t₁ - t₂) * ((X - Y) - (y - x)) = 0 := by
      linear_combination h1.2.2 - h2.2.2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left htdiff)
  have hX : X = x := by linear_combination h1.1 - t₁ * hYZ
  have hY : Y = y := by linear_combination h1.2.1 - t₁ * hZX
  have hZ : Z = z := by linear_combination h1.2.2 - t₁ * hXY
  have h2ne : (2 : ZMod p) ≠ 0 := c8_zmod_two_ne_zero hp
  have hxy : x = y := by
    have hmul : (2 : ZMod p) * (x - y) = 0 := by linear_combination hXY - hX + hY
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2ne)
  have hyz : y = z := by
    have hmul : (2 : ZMod p) * (y - z) = 0 := by linear_combination hYZ - hY + hZ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2ne)
  exact hnd ⟨hxy, hyz⟩

lemma c8_cayley_sum_quad {p : ℕ} [Fact (Nat.Prime p)] (t x₁ y₁ z₁ x₂ y₂ z₂ : ZMod p)
    (ht : 1 + 3 * t ^ 2 ≠ 0) :
    let r₁ := c8_cayleyRot t x₁ y₁ z₁
    let r₂ := c8_cayleyRot t x₂ y₂ z₂
    (r₁.1 + r₁.2.1 + r₁.2.2 = x₁ + y₁ + z₁) ∧
    (r₁.1 * r₂.1 + r₁.2.1 * r₂.2.1 + r₁.2.2 * r₂.2.2 = x₁ * x₂ + y₁ * y₂ + z₁ * z₂) := by
  have hA : (1 + 3 * t ^ 2) * c8_cayleyA t = 1 - t ^ 2 := mul_div_cancel₀ _ ht
  have hB : (1 + 3 * t ^ 2) * c8_cayleyB t = 2 * t ^ 2 - 2 * t := mul_div_cancel₀ _ ht
  have hC : (1 + 3 * t ^ 2) * c8_cayleyC t = 2 * t + 2 * t ^ 2 := mul_div_cancel₀ _ ht
  have hsum : c8_cayleyA t + c8_cayleyB t + c8_cayleyC t = 1 := by
    apply mul_left_cancel₀ ht
    linear_combination hA + hB + hC
  have hsq : c8_cayleyA t ^ 2 + c8_cayleyB t ^ 2 + c8_cayleyC t ^ 2 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    have hfac : (1 + 3 * t ^ 2) ^ 2 *
          (c8_cayleyA t ^ 2 + c8_cayleyB t ^ 2 + c8_cayleyC t ^ 2) =
        ((1 + 3 * t ^ 2) * c8_cayleyA t) ^ 2 + ((1 + 3 * t ^ 2) * c8_cayleyB t) ^ 2 +
        ((1 + 3 * t ^ 2) * c8_cayleyC t) ^ 2 := by ring
    rw [hfac, hA, hB, hC]
    ring
  have hcross : c8_cayleyA t * c8_cayleyB t + c8_cayleyB t * c8_cayleyC t +
      c8_cayleyC t * c8_cayleyA t = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    have hfac : (1 + 3 * t ^ 2) ^ 2 *
          (c8_cayleyA t * c8_cayleyB t + c8_cayleyB t * c8_cayleyC t +
           c8_cayleyC t * c8_cayleyA t) =
        ((1 + 3 * t ^ 2) * c8_cayleyA t) * ((1 + 3 * t ^ 2) * c8_cayleyB t) +
        ((1 + 3 * t ^ 2) * c8_cayleyB t) * ((1 + 3 * t ^ 2) * c8_cayleyC t) +
        ((1 + 3 * t ^ 2) * c8_cayleyC t) * ((1 + 3 * t ^ 2) * c8_cayleyA t) := by ring
    rw [hfac, hA, hB, hC]
    ring
  refine ⟨?_, ?_⟩
  · dsimp only [c8_cayleyRot]
    linear_combination (x₁ + y₁ + z₁) * hsum
  · dsimp only [c8_cayleyRot]
    linear_combination
      (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) * hsq +
      (x₁ * y₂ + y₁ * z₂ + z₁ * x₂ + y₁ * x₂ + z₁ * y₂ + x₁ * z₂) * hcross

lemma c8_zmod_three_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := by
    have h' : ((3 : ℕ) : ZMod p) = 0 := by simpa using h
    exact (ZMod.natCast_eq_zero_iff 3 p).mp h'
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma c8_card_good_cayley_params {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) :
    p - 2 ≤ (Finset.univ.filter fun t : ZMod p => 1 + 3 * t ^ 2 ≠ 0).card := by
  let good := Finset.univ.filter fun t : ZMod p => 1 + 3 * t ^ 2 ≠ 0
  let bad := Finset.univ.filter fun t : ZMod p => 1 + 3 * t ^ 2 = 0
  have hbad_le : bad.card ≤ 2 := by
    by_cases hne : bad.Nonempty
    · rcases hne with ⟨t₀, ht₀⟩
      have ht₀' : 1 + 3 * t₀ ^ 2 = 0 := (Finset.mem_filter.mp ht₀).2
      have hsub : bad ⊆ ({t₀, -t₀} : Finset (ZMod p)) := by
        intro t ht
        have ht' : 1 + 3 * t ^ 2 = 0 := (Finset.mem_filter.mp ht).2
        have hmul : (3 : ZMod p) * ((t - t₀) * (t + t₀)) = 0 := by
          linear_combination ht' - ht₀'
        have h3 := c8_zmod_three_ne_zero hp
        have hfac : (t - t₀) * (t + t₀) = 0 := (mul_eq_zero.mp hmul).resolve_left h3
        rcases mul_eq_zero.mp hfac with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl (sub_eq_zero.mp h1)
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
      calc bad.card ≤ ({t₀, -t₀} : Finset (ZMod p)).card := Finset.card_le_card hsub
        _ ≤ ({-t₀} : Finset (ZMod p)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by rw [Finset.card_singleton]
    · have hemp : bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        exact hne ⟨t, ht⟩
      rw [hemp, Finset.card_empty]
      omega
  have htot : good.card + bad.card = p := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_filter]
      intro t _ h1 h2
      exact h1 h2
    have hunion : good ∪ bad = Finset.univ := by
      ext t
      simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact ne_or_eq (1 + 3 * t ^ 2) 0
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ZMod.card] at hcard
    exact hcard.symm
  change p - 2 ≤ good.card
  omega

lemma c8_o2_veronese_energy_ge {p d : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (Φ : (Fin d → ZMod p) → G) (hinj : Function.Injective Φ)
    (hquad : ∀ x y z x' y' z' : Fin d → ZMod p,
      x + y + z = x' + y' + z' →
      (∀ i j, x i * x j + y i * y j + z i * z j = x' i * x' j + y' i * y' j + z' i * z' j) →
      Φ x + Φ y + Φ z = Φ x' + Φ y' + Φ z') :
    (p - 2) * (p ^ (3 * d) - p ^ d) ≤ c7_addEnergy3 (Finset.univ.image Φ) := by
  let B : Finset G := Finset.univ.image Φ
  let P3 := Fintype.piFinset (fun _ : Fin 3 => B)
  let T : Finset (ZMod p) := Finset.univ.filter fun t : ZMod p => 1 + 3 * t ^ 2 ≠ 0
  let ND : Finset (Fin 3 → (Fin d → ZMod p)) :=
    Finset.univ.filter fun v => ¬(v 0 = v 1 ∧ v 1 = v 2)
  let D : Finset (Fin 3 → (Fin d → ZMod p)) :=
    Finset.univ.filter fun v => v 0 = v 1 ∧ v 1 = v 2
  have hD_eq : D = Finset.univ.image (fun x : Fin d → ZMod p => fun _ : Fin 3 => x) := by
    ext v
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h01, h12⟩
      refine ⟨v 0, ?_⟩
      funext k
      fin_cases k
      · rfl
      · exact h01
      · exact h01.trans h12
    · rintro ⟨x, rfl⟩
      exact ⟨rfl, rfl⟩
  have hD_card : D.card = p ^ d := by
    rw [hD_eq, Finset.card_image_of_injective _ (fun _ _ h => congrFun h 0)]
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hND_card : ND.card = p ^ (3 * d) - p ^ d := by
    have hdisj : Disjoint ND D := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2
      exact h1 h2
    have hunion : ND ∪ D = Finset.univ := by
      ext v
      simp only [ND, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      tauto
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm d 3, hD_card] at hcard
    omega
  let lift : (Fin 3 → (Fin d → ZMod p)) → (Fin 3 → G) := fun v k => Φ (v k)
  have hlift_inj : Function.Injective lift := by
    intro v₁ v₂ h
    funext k
    exact hinj (congrFun h k)
  have hlift_mem : ∀ v, lift v ∈ P3 := by
    intro v
    rw [Fintype.mem_piFinset]
    intro k
    exact Finset.mem_image_of_mem Φ (Finset.mem_univ (v k))
  let rotVec : ZMod p → (Fin 3 → (Fin d → ZMod p)) → (Fin 3 → (Fin d → ZMod p)) :=
    fun t v => ![fun i => (c8_cayleyRot t (v 0 i) (v 1 i) (v 2 i)).1,
                 fun i => (c8_cayleyRot t (v 0 i) (v 1 i) (v 2 i)).2.1,
                 fun i => (c8_cayleyRot t (v 0 i) (v 1 i) (v 2 i)).2.2]
  have hfiber : ∀ v ∈ ND, T.card ≤ {w ∈ P3 | ∑ k, w k = ∑ k, lift v k}.card := by
    intro v hv
    have hv_nd : ¬(v 0 = v 1 ∧ v 1 = v 2) := (Finset.mem_filter.mp hv).2
    have hex_i : ∃ i : Fin d, ¬(v 0 i = v 1 i ∧ v 1 i = v 2 i) := by
      by_contra hall
      push Not at hall
      apply hv_nd
      exact ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex_i with ⟨i₀, hi₀⟩
    have hsub : T.image (fun t => lift (rotVec t v)) ⊆ {w ∈ P3 | ∑ k, w k = ∑ k, lift v k} := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
      have ht' : 1 + 3 * t ^ 2 ≠ 0 := (Finset.mem_filter.mp ht).2
      simp only [Finset.mem_filter]
      refine ⟨hlift_mem (rotVec t v), ?_⟩
      simp only [Fin.sum_univ_three, lift, rotVec]
      change Φ (fun i => (c8_cayleyRot t (v 0 i) (v 1 i) (v 2 i)).1) +
             Φ (fun i => (c8_cayleyRot t (v 0 i) (v 1 i) (v 2 i)).2.1) +
             Φ (fun i => (c8_cayleyRot t (v 0 i) (v 1 i) (v 2 i)).2.2) =
             Φ (v 0) + Φ (v 1) + Φ (v 2)
      symm
      refine hquad (v 0) (v 1) (v 2)
        (fun i => (c8_cayleyRot t (v 0 i) (v 1 i) (v 2 i)).1)
        (fun i => (c8_cayleyRot t (v 0 i) (v 1 i) (v 2 i)).2.1)
        (fun i => (c8_cayleyRot t (v 0 i) (v 1 i) (v 2 i)).2.2) ?_ ?_
      · funext i
        simp only [Pi.add_apply]
        exact (c8_cayley_sum_quad t (v 0 i) (v 1 i) (v 2 i) (v 0 i) (v 1 i) (v 2 i) ht').1.symm
      · intro i j
        exact (c8_cayley_sum_quad t (v 0 i) (v 1 i) (v 2 i) (v 0 j) (v 1 j) (v 2 j) ht').2.symm
    have hinjOn : Set.InjOn (fun t => lift (rotVec t v)) (T : Set (ZMod p)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : 1 + 3 * t₁ ^ 2 ≠ 0 := (Finset.mem_filter.mp ht₁).2
      have ht₂' : 1 + 3 * t₂ ^ 2 ≠ 0 := (Finset.mem_filter.mp ht₂).2
      have hrot : rotVec t₁ v = rotVec t₂ v := hlift_inj heq
      have h0 : (c8_cayleyRot t₁ (v 0 i₀) (v 1 i₀) (v 2 i₀)).1 =
                (c8_cayleyRot t₂ (v 0 i₀) (v 1 i₀) (v 2 i₀)).1 :=
        congrFun (congrFun hrot 0) i₀
      have h1 : (c8_cayleyRot t₁ (v 0 i₀) (v 1 i₀) (v 2 i₀)).2.1 =
                (c8_cayleyRot t₂ (v 0 i₀) (v 1 i₀) (v 2 i₀)).2.1 :=
        congrFun (congrFun hrot 1) i₀
      have h2 : (c8_cayleyRot t₁ (v 0 i₀) (v 1 i₀) (v 2 i₀)).2.2 =
                (c8_cayleyRot t₂ (v 0 i₀) (v 1 i₀) (v 2 i₀)).2.2 :=
        congrFun (congrFun hrot 2) i₀
      have hpair : c8_cayleyRot t₁ (v 0 i₀) (v 1 i₀) (v 2 i₀) =
                   c8_cayleyRot t₂ (v 0 i₀) (v 1 i₀) (v 2 i₀) :=
        Prod.ext h0 (Prod.ext h1 h2)
      exact c8_o2_cayley_orbit_inj hp (v 0 i₀) (v 1 i₀) (v 2 i₀) t₁ t₂ ht₁' ht₂' hi₀ hpair
    calc T.card = (T.image (fun t => lift (rotVec t v))).card :=
          (Finset.card_image_of_injOn hinjOn).symm
      _ ≤ {w ∈ P3 | ∑ k, w k = ∑ k, lift v k}.card := Finset.card_le_card hsub
  have hsub_P3 : ND.image lift ⊆ P3 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
    exact hlift_mem v
  have hT_ge : p - 2 ≤ T.card := c8_card_good_cayley_params hp
  unfold c7_addEnergy3
  calc (p - 2) * (p ^ (3 * d) - p ^ d)
      = (p - 2) * ND.card := by rw [hND_card]
    _ ≤ T.card * ND.card := Nat.mul_le_mul_right ND.card hT_ge
    _ = ∑ _v ∈ ND, T.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ ND, {w ∈ P3 | ∑ k, w k = ∑ k, lift v k}.card :=
        Finset.sum_le_sum hfiber
    _ = ∑ u ∈ ND.image lift, {w ∈ P3 | ∑ k, w k = ∑ k, u k}.card := by
        rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
    _ ≤ ∑ u ∈ P3, {w ∈ P3 | ∑ k, w k = ∑ k, u k}.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_P3 (fun _ _ _ => Nat.zero_le _)

lemma c8_o2_veronese_d3_cor {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) :
    ∃ Φ : (Fin 3 → ZMod p) → (Fin 3 → ZMod p) × (Fin 6 → ZMod p),
      Function.Injective Φ ∧ (Finset.univ.image Φ).card = p ^ 3 ∧
      (p - 2) * (p ^ 9 - p ^ 3) ≤ c7_addEnergy3 (Finset.univ.image Φ) := by
  let Φ : (Fin 3 → ZMod p) → (Fin 3 → ZMod p) × (Fin 6 → ZMod p) :=
    fun x => (x, ![x 0 * x 0, x 0 * x 1, x 0 * x 2, x 1 * x 1, x 1 * x 2, x 2 * x 2])
  have hinj : Function.Injective Φ := fun _ _ h => congrArg Prod.fst h
  refine ⟨Φ, hinj, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · have hE := c8_o2_veronese_energy_ge (d := 3) hp Φ hinj ?_
    · exact hE
    · intro x y z x' y' z' hlin hquad
      apply Prod.ext
      · exact hlin
      · funext k
        fin_cases k
        · exact hquad 0 0
        · exact hquad 0 1
        · exact hquad 0 2
        · exact hquad 1 1
        · exact hquad 1 2
        · exact hquad 2 2

def c8_listPairRep (L : List ℕ) (M s : ℕ) : ℕ :=
  (L.map fun a => (L.map fun b => if (a + b) % M = s then 1 else 0).sum).sum

lemma c8_add_mod_iff {M m a b c : ℕ} (hM : 0 < M) (hm : m < M) :
    (a + b + c) % M = m ↔ (a + b) % M = (m + M - c % M) % M := by
  have hc : c % M < M := Nat.mod_lt c hM
  have hab : (a + b) % M < M := Nat.mod_lt (a + b) hM
  rw [Nat.add_mod (a + b) c M]
  have h1 : ((a + b) % M + c % M) % M =
      if (a + b) % M + c % M < M then (a + b) % M + c % M else (a + b) % M + c % M - M := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (m + M - c % M) % M =
      if m < c % M then m + M - c % M else m - c % M := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [h1, h2]
  split_ifs <;> omega

lemma c8_listTripleRep_eq_conv {L P : List ℕ} (hnd : L.Nodup) {M m : ℕ}
    (hM : 0 < M) (hm : m < M) (hP : ∀ s < M, P.getD s 0 = c8_listPairRep L M s) :
    c6_listTripleRep L M m = (L.map fun c => P.getD ((m + M - c % M) % M) 0).sum := by
  rw [← c7_cyclicRep_three_eq_list hnd M m, c6_cyclicRep_three_eq_sum]
  calc ∑ a ∈ L.toFinset, ∑ b ∈ L.toFinset, ∑ c ∈ L.toFinset,
        (if (a + b + c) % M = m then 1 else 0)
      = ∑ a ∈ L.toFinset, ∑ c ∈ L.toFinset, ∑ b ∈ L.toFinset,
          (if (a + b + c) % M = m then 1 else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ L.toFinset, ∑ a ∈ L.toFinset, ∑ b ∈ L.toFinset,
          (if (a + b + c) % M = m then 1 else 0) := Finset.sum_comm
    _ = ∑ c ∈ L.toFinset, P.getD ((m + M - c % M) % M) 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have hs : (m + M - c % M) % M < M := Nat.mod_lt _ hM
          rw [hP _ hs]
          simp only [c8_listPairRep]
          rw [← c7_sum_toFinset_eq_list_map_sum L hnd]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← c7_sum_toFinset_eq_list_map_sum L hnd]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [c8_add_mod_iff hM hm]
    _ = (L.map fun c => P.getD ((m + M - c % M) % M) 0).sum :=
          c7_sum_toFinset_eq_list_map_sum L hnd _

def c8_L27 : List ℕ := [0, 1, 2, 5, 13, 22]

def c8_P27 : List ℕ :=
  [3, 2, 3, 2, 1, 2, 2, 2, 2, 0, 1, 0, 0, 2, 2, 2, 0, 1, 2, 0, 0, 0, 2, 2, 2, 0, 1]

def c8_conv27 (m : ℕ) : ℕ :=
  (c8_L27.map fun c => c8_P27.getD ((m + 27 - c % 27) % 27) 0).sum

lemma c9_sum_pow_cs {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    (∑ i ∈ s, f i ^ (k + 1)) ^ 2 ≤ (∑ i ∈ s, f i ^ k) * (∑ i ∈ s, f i ^ (k + 2)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by omega)
  have h1 : 2 * (∑ i ∈ s, f i ^ (k + 1)) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, 2 * (f i ^ (k + 1) * f j ^ (k + 1)) := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hA : (∑ i ∈ s, f i ^ k) * (∑ i ∈ s, f i ^ (k + 2)) =
      ∑ i ∈ s, ∑ j ∈ s, f i ^ k * f j ^ (k + 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
  have hB : (∑ i ∈ s, f i ^ k) * (∑ i ∈ s, f i ^ (k + 2)) =
      ∑ i ∈ s, ∑ j ∈ s, f i ^ (k + 2) * f j ^ k := by
    rw [hA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : 2 * ((∑ i ∈ s, f i ^ k) * (∑ i ∈ s, f i ^ (k + 2))) =
      ∑ i ∈ s, ∑ j ∈ s, (f i ^ k * f j ^ (k + 2) + f i ^ (k + 2) * f j ^ k) := by
    calc 2 * ((∑ i ∈ s, f i ^ k) * (∑ i ∈ s, f i ^ (k + 2)))
        = ((∑ i ∈ s, f i ^ k) * (∑ i ∈ s, f i ^ (k + 2))) +
          ((∑ i ∈ s, f i ^ k) * (∑ i ∈ s, f i ^ (k + 2))) := two_mul _
      _ = (∑ i ∈ s, ∑ j ∈ s, f i ^ k * f j ^ (k + 2)) +
          (∑ i ∈ s, ∑ j ∈ s, f i ^ (k + 2) * f j ^ k) := congrArg₂ (· + ·) hA hB
      _ = ∑ i ∈ s, ∑ j ∈ s, (f i ^ k * f j ^ (k + 2) + f i ^ (k + 2) * f j ^ k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
  rw [h1, h2]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hsq : 2 * (f i * f j) ≤ f j ^ 2 + f i ^ 2 := by
    rcases le_total (f i) (f j) with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]; nlinarith
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd]; nlinarith
  have hmul := Nat.mul_le_mul_left (f i ^ k * f j ^ k) hsq
  have hL : f i ^ k * f j ^ k * (2 * (f i * f j)) = 2 * (f i ^ (k + 1) * f j ^ (k + 1)) := by
    ring
  have hR : f i ^ k * f j ^ k * (f j ^ 2 + f i ^ 2) =
      f i ^ k * f j ^ (k + 2) + f i ^ (k + 2) * f j ^ k := by
    ring
  rw [hL, hR] at hmul
  exact hmul

lemma c9_sum_pow_log_convex {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i ^ 2) ^ 5 ≤ (∑ i ∈ s, f i) ^ 4 * (∑ i ∈ s, f i ^ 6) := by
  set S1 := ∑ i ∈ s, f i
  set S2 := ∑ i ∈ s, f i ^ 2
  set S3 := ∑ i ∈ s, f i ^ 3
  set S4 := ∑ i ∈ s, f i ^ 4
  set S5 := ∑ i ∈ s, f i ^ 5
  set S6 := ∑ i ∈ s, f i ^ 6
  by_cases hS2 : S2 = 0
  · rw [hS2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_le]
  · have hpos2 : 0 < S2 := Nat.pos_of_ne_zero hS2
    have hex : ∃ i ∈ s, 0 < f i := by
      by_contra h
      push Not at h
      have hz : S2 = 0 := Finset.sum_eq_zero fun i hi => by
        have h0 : f i = 0 := Nat.eq_zero_of_le_zero (h i hi)
        rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact hS2 hz
    rcases hex with ⟨i0, hi0, hfi0⟩
    have hpos_pow : ∀ m : ℕ, 0 < ∑ i ∈ s, f i ^ m := fun m =>
      lt_of_lt_of_le (Nat.pow_pos (n := m) hfi0)
        (Finset.single_le_sum (f := fun i => f i ^ m) (fun _ _ => Nat.zero_le _) hi0)
    have hpos3 : 0 < S3 := hpos_pow 3
    have hpos4 : 0 < S4 := hpos_pow 4
    have hpos5 : 0 < S5 := hpos_pow 5
    have h2 : S2 ^ 2 ≤ S1 * S3 := by
      simpa only [pow_one] using c9_sum_pow_cs s f 1
    have h3 : S3 ^ 2 ≤ S2 * S4 := c9_sum_pow_cs s f 2
    have h4 : S4 ^ 2 ≤ S3 * S5 := c9_sum_pow_cs s f 3
    have h5 : S5 ^ 2 ≤ S4 * S6 := c9_sum_pow_cs s f 4
    have hprod :
        (S2 ^ 2) ^ 4 * (S3 ^ 2) ^ 3 * (S4 ^ 2) ^ 2 * (S5 ^ 2) ≤
        (S1 * S3) ^ 4 * (S2 * S4) ^ 3 * (S3 * S5) ^ 2 * (S4 * S6) := by
      gcongr
    have hL : (S2 ^ 2) ^ 4 * (S3 ^ 2) ^ 3 * (S4 ^ 2) ^ 2 * (S5 ^ 2) =
        S2 ^ 5 * (S2 ^ 3 * S3 ^ 6 * S4 ^ 4 * S5 ^ 2) := by ring
    have hR : (S1 * S3) ^ 4 * (S2 * S4) ^ 3 * (S3 * S5) ^ 2 * (S4 * S6) =
        (S1 ^ 4 * S6) * (S2 ^ 3 * S3 ^ 6 * S4 ^ 4 * S5 ^ 2) := by ring
    rw [hL, hR] at hprod
    exact Nat.le_of_mul_le_mul_right hprod (by positivity)

lemma c9_subset_sumset_energy_ge (B S : Finset ℕ) (M : ℕ) (hM : 0 < M) (hSB : S ⊆ B) :
    S.card ^ 6 ≤ ((S ×ˢ S ×ˢ S).image fun x => (x.1 + x.2.1 + x.2.2) % M).card *
      c6_cyclicEnergy B 3 M := by
  set T := (S ×ˢ S ×ˢ S).image fun x => (x.1 + x.2.1 + x.2.2) % M
  have hT_sub : T ⊆ Finset.range M := by
    intro m hm
    rw [Finset.mem_range]
    rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
    exact Nat.mod_lt _ hM
  have hsum : ∑ m ∈ T, c6_cyclicRep S 3 M m = S.card ^ 3 := by
    have h1 : ∑ m ∈ T, c6_cyclicRep S 3 M m =
        ∑ m ∈ T, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if (a + b + c) % M = m then 1 else 0 := by
      refine Finset.sum_congr rfl fun m _ => c6_cyclicRep_three_eq_sum S M m
    rw [h1, Finset.sum_comm]
    have h2 : ∀ a ∈ S,
        (∑ m ∈ T, ∑ b ∈ S, ∑ c ∈ S, if (a + b + c) % M = m then 1 else 0) = S.card ^ 2 := by
      intro a ha
      rw [Finset.sum_comm]
      have h3 : ∀ b ∈ S,
          (∑ m ∈ T, ∑ c ∈ S, if (a + b + c) % M = m then 1 else 0) = S.card := by
        intro b hb
        rw [Finset.sum_comm]
        have h4 : ∀ c ∈ S, (∑ m ∈ T, if (a + b + c) % M = m then 1 else 0) = 1 := by
          intro c hc
          have hmem : (a + b + c) % M ∈ T :=
            Finset.mem_image.mpr ⟨(a, b, c),
              Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, rfl⟩
          rw [Finset.sum_ite_eq]
          simp only [hmem, ite_true]
        rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, sq]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
    ring
  have hcs : (∑ m ∈ T, c6_cyclicRep S 3 M m) ^ 2 ≤
      T.card * ∑ m ∈ T, c6_cyclicRep S 3 M m ^ 2 := by
    have h := c9_sum_pow_cs T (fun m => c6_cyclicRep S 3 M m) 0
    simpa only [zero_add, pow_zero, pow_one, Finset.sum_const, smul_eq_mul, mul_one] using h
  have hE_le : ∑ m ∈ T, c6_cyclicRep S 3 M m ^ 2 ≤ c6_cyclicEnergy B 3 M := by
    calc ∑ m ∈ T, c6_cyclicRep S 3 M m ^ 2
        ≤ ∑ m ∈ Finset.range M, c6_cyclicRep S 3 M m ^ 2 :=
          Finset.sum_le_sum_of_subset hT_sub
      _ ≤ ∑ m ∈ Finset.range M, c6_cyclicRep B 3 M m ^ 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          exact Nat.pow_le_pow_left (c6_cyclicRep_mono hSB 3 M m) 2
      _ = c6_cyclicEnergy B 3 M := rfl
  have hpow : S.card ^ 6 = (S.card ^ 3) ^ 2 := by ring
  rw [hpow, ← hsum]
  exact le_trans hcs (Nat.mul_le_mul_left _ hE_le)

lemma c9_cyclic_energy_ge_card_pow_six (B : Finset ℕ) (M : ℕ) (hM : 0 < M) :
    B.card ^ 6 ≤ M * c6_cyclicEnergy B 3 M := by
  have h1 := c9_subset_sumset_energy_ge B B M hM (Finset.Subset.refl B)
  have hsub : ((B ×ˢ B ×ˢ B).image fun x => (x.1 + x.2.1 + x.2.2) % M) ⊆ Finset.range M := by
    intro m hm
    rw [Finset.mem_range]
    rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
    exact Nat.mod_lt _ hM
  have hcard : ((B ×ˢ B ×ˢ B).image fun x => (x.1 + x.2.1 + x.2.2) % M).card ≤ M := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  exact le_trans h1 (Nat.mul_le_mul_right _ hcard)

lemma c9_sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    ∑ i ∈ s, g i ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
  calc ∑ i ∈ s, g i ^ 2
      = ∑ i ∈ s, g i * g i := Finset.sum_congr rfl fun i _ => sq _
    _ ≤ ∑ i ∈ s, g i * (∑ j ∈ s, g j) :=
        Finset.sum_le_sum fun i hi =>
          Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    _ = (∑ i ∈ s, g i) ^ 2 := by rw [← Finset.sum_mul, sq]

lemma c9_fiber_energy_sum_le (B : Finset ℕ) {M d : ℕ} (hd : 0 < d) :
    ∑ t ∈ Finset.range d, c6_cyclicEnergy (B.filter fun x => x % d = t) 3 M ≤
      c6_cyclicEnergy B 3 M := by
  change ∑ t ∈ Finset.range d, ∑ m ∈ Finset.range M,
      c6_cyclicRep (B.filter fun x => x % d = t) 3 M m ^ 2 ≤
    ∑ m ∈ Finset.range M, c6_cyclicRep B 3 M m ^ 2
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  have hrep : ∑ t ∈ Finset.range d, c6_cyclicRep (B.filter fun x => x % d = t) 3 M m ≤
      c6_cyclicRep B 3 M m := by
    calc ∑ t ∈ Finset.range d, c6_cyclicRep (B.filter fun x => x % d = t) 3 M m
        = ∑ t ∈ Finset.range d, ∑ a ∈ B.filter (fun x => x % d = t),
            ∑ b ∈ B.filter (fun x => x % d = t),
            ∑ c ∈ B.filter (fun x => x % d = t), if (a + b + c) % M = m then 1 else 0 := by
            refine Finset.sum_congr rfl fun t _ => c6_cyclicRep_three_eq_sum _ M m
      _ ≤ ∑ t ∈ Finset.range d, ∑ a ∈ B.filter (fun x => x % d = t),
            ∑ b ∈ B, ∑ c ∈ B, if (a + b + c) % M = m then 1 else 0 := by
            refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun a _ => ?_
            have hsub : B.filter (fun x => x % d = t) ⊆ B := Finset.filter_subset _ _
            exact le_trans
              (Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset hsub)
              (Finset.sum_le_sum_of_subset hsub)
      _ = ∑ a ∈ B, ∑ b ∈ B, ∑ c ∈ B, if (a + b + c) % M = m then 1 else 0 :=
            Finset.sum_fiberwise_of_maps_to
              (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a hd)) _
      _ = c6_cyclicRep B 3 M m := (c6_cyclicRep_three_eq_sum B M m).symm
  exact le_trans (c9_sum_sq_le_sq_sum _ _) (Nat.pow_le_pow_left hrep 2)

lemma c9_fiber_triple_image_card_le (B : Finset ℕ) {M d t : ℕ}
    (hM : 0 < M) (hd : 0 < d) (hdM : d ∣ M) :
    ((B.filter (fun x => x % d = t) ×ˢ B.filter (fun x => x % d = t) ×ˢ
        B.filter (fun x => x % d = t)).image fun x => (x.1 + x.2.1 + x.2.2) % M).card ≤
      M / d := by
  set F := B.filter fun x => x % d = t
  set r := (3 * t) % d
  have hsub : ((F ×ˢ F ×ˢ F).image fun x => (x.1 + x.2.1 + x.2.2) % M) ⊆
      (Finset.range (M / d)).image (fun k => r + d * k) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b, c⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨ha, hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
    have ha' : a % d = t := (Finset.mem_filter.mp ha).2
    have hb' : b % d = t := (Finset.mem_filter.mp hb).2
    have hc' : c % d = t := (Finset.mem_filter.mp hc).2
    have hlt : (a + b + c) % M < M := Nat.mod_lt _ hM
    have hmd : ((a + b + c) % M) % d = r := by
      rw [Nat.mod_mod_of_dvd _ hdM]
      have h1 : (a + b + c) % d = (a % d + b % d + c % d) % d := by
        rw [Nat.add_mod, Nat.add_mod a b d, Nat.mod_add_mod]
      rw [h1, ha', hb', hc']
      have h3 : t + t + t = 3 * t := by ring
      rw [h3]
    refine Finset.mem_image.mpr ⟨((a + b + c) % M) / d, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hmul : d * (M / d) = M := Nat.mul_div_cancel' hdM
      have hdm : d * (((a + b + c) % M) / d) ≤ (a + b + c) % M := Nat.mul_div_le _ _
      exact (Nat.mul_lt_mul_left hd).mp (lt_of_le_of_lt hdm (hmul.symm ▸ hlt))
    · rw [← hmd, Nat.mod_add_div]
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (by rw [Finset.card_range]))

lemma c9_mod_add_eq_iff {d u t r : ℕ} (hu : u < d) (ht : t < d) (hr : r < d) :
    (t + r) % d = u ↔ r = (u + d - t) % d := by
  by_cases htu : t ≤ u
  · have hsub_lt : u - t < d := by omega
    have hmod_rhs : (u + d - t) % d = u - t := by
      have heq : u + d - t = (u - t) + d := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod_rhs]
    constructor
    · intro h
      by_cases hlt : t + r < d
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have hge : d ≤ t + r := by omega
        have hlt2 : t + r - d < d := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at h
        omega
    · intro h
      have hlt : t + r < d := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsub_lt : u + d - t < d := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    constructor
    · intro h
      by_cases hlt : t + r < d
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have hge : d ≤ t + r := by omega
        have hlt2 : t + r - d < d := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at h
        omega
    · intro h
      have heq : t + r = u + d := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

lemma c9_pair_coset_card_le_sum_sq (B : Finset ℕ) {d u : ℕ} (hd : 0 < d) (hu : u < d) :
    ((B ×ˢ B).filter fun p => (p.1 + p.2) % d = u).card ≤
      ∑ t ∈ Finset.range d, (B.filter fun x => x % d = t).card ^ 2 := by
  set P := (B ×ˢ B).filter fun p => (p.1 + p.2) % d = u
  let F : ℕ → Finset ℕ := fun t => B.filter fun x => x % d = t
  let inv : ℕ → ℕ := fun t => (u + d - t) % d
  have hP_card : P.card = ∑ t ∈ Finset.range d, (F t).card * (F (inv t)).card := by
    rw [c5_card_eq_sum_card_fiber P (Finset.range d) (fun p => p.1 % d)
      (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ hd))]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < d := Finset.mem_range.mp ht
    have hfilt : P.filter (fun p => p.1 % d = t) = F t ×ˢ F (inv t) := by
      ext ⟨a, b⟩
      simp only [P, F, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hat⟩
        have h1 : (t + b % d) % d = u := by
          rw [← hat, ← Nat.add_mod]; exact hab
        exact ⟨⟨ha, hat⟩, ⟨hb, (c9_mod_add_eq_iff hu ht' (Nat.mod_lt b hd)).mp h1⟩⟩
      · rintro ⟨⟨ha, hat⟩, ⟨hb, hbt⟩⟩
        have h1 : (t + b % d) % d = u :=
          (c9_mod_add_eq_iff hu ht' (Nat.mod_lt b hd)).mpr hbt
        refine ⟨⟨⟨ha, hb⟩, ?_⟩, hat⟩
        rw [Nat.add_mod, hat]; exact h1
    rw [hfilt, Finset.card_product]
  have hinv_sum : ∑ t ∈ Finset.range d, (F (inv t)).card ^ 2 =
      ∑ t ∈ Finset.range d, (F t).card ^ 2 := by
    refine Finset.sum_nbij inv ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ < d := Finset.mem_range.mp ht₁
      have ht₂' : t₂ < d := Finset.mem_range.mp ht₂
      have h1 : (t₁ + inv t₁) % d = u :=
        (c9_mod_add_eq_iff hu ht₁' (Nat.mod_lt _ hd)).mpr rfl
      have h2 : (t₂ + inv t₂) % d = u :=
        (c9_mod_add_eq_iff hu ht₂' (Nat.mod_lt _ hd)).mpr rfl
      rw [heq] at h1
      have h1' : (inv t₂ + t₁) % d = u := by rw [add_comm]; exact h1
      have h2' : (inv t₂ + t₂) % d = u := by rw [add_comm]; exact h2
      have hk1 := (c9_mod_add_eq_iff hu (Nat.mod_lt _ hd) ht₁').mp h1'
      have hk2 := (c9_mod_add_eq_iff hu (Nat.mod_lt _ hd) ht₂').mp h2'
      exact hk1.trans hk2.symm
    · intro s hs
      have hs' : s < d := Finset.mem_range.mp hs
      refine ⟨inv s, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
      have h1 : (s + inv s) % d = u :=
        (c9_mod_add_eq_iff hu hs' (Nat.mod_lt _ hd)).mpr rfl
      have h1' : (inv s + s) % d = u := by rw [add_comm]; exact h1
      exact ((c9_mod_add_eq_iff hu (Nat.mod_lt _ hd) hs').mp h1').symm
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by omega)
  rw [hP_card, Finset.mul_sum]
  calc ∑ t ∈ Finset.range d, 2 * ((F t).card * (F (inv t)).card)
      ≤ ∑ t ∈ Finset.range d, ((F t).card ^ 2 + (F (inv t)).card ^ 2) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rcases le_total (F t).card (F (inv t)).card with hle | hle
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle; rw [hk]; nlinarith
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle; rw [hk]; nlinarith
    _ = (∑ t ∈ Finset.range d, (F t).card ^ 2) +
        (∑ t ∈ Finset.range d, (F (inv t)).card ^ 2) := Finset.sum_add_distrib
    _ = 2 * ∑ t ∈ Finset.range d, (F t).card ^ 2 := by rw [hinv_sum, two_mul]

lemma c9_coset_pair_patching_obstruction (B : Finset ℕ) {M d u : ℕ}
    (hM : 0 < M) (hd : 0 < d) (hdM : d ∣ M) (hu : u < d) :
    d * ((B ×ˢ B).filter fun p => (p.1 + p.2) % d = u).card ^ 5 ≤
      B.card ^ 4 * M * c6_cyclicEnergy B 3 M := by
  let F : ℕ → Finset ℕ := fun t => B.filter fun x => x % d = t
  have hS1 : ∑ t ∈ Finset.range d, (F t).card = B.card :=
    (c5_card_eq_sum_card_fiber B (Finset.range d) (fun x => x % d)
      (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a hd))).symm
  have hP : ((B ×ˢ B).filter fun p => (p.1 + p.2) % d = u).card ≤
      ∑ t ∈ Finset.range d, (F t).card ^ 2 :=
    c9_pair_coset_card_le_sum_sq B hd hu
  have hS6 : ∑ t ∈ Finset.range d, (F t).card ^ 6 ≤ (M / d) * c6_cyclicEnergy B 3 M := by
    calc ∑ t ∈ Finset.range d, (F t).card ^ 6
        ≤ ∑ t ∈ Finset.range d, (M / d) * c6_cyclicEnergy (F t) 3 M := by
          refine Finset.sum_le_sum fun t _ => ?_
          have h1 := c9_subset_sumset_energy_ge (F t) (F t) M hM (Finset.Subset.refl _)
          have h2 := c9_fiber_triple_image_card_le B hM hd hdM (t := t)
          exact le_trans h1 (Nat.mul_le_mul_right _ h2)
      _ = (M / d) * ∑ t ∈ Finset.range d, c6_cyclicEnergy (F t) 3 M :=
          (Finset.mul_sum ..).symm
      _ ≤ (M / d) * c6_cyclicEnergy B 3 M :=
          Nat.mul_le_mul_left _ (c9_fiber_energy_sum_le B hd)
  have hlog := c9_sum_pow_log_convex (Finset.range d) (fun t => (F t).card)
  rw [hS1] at hlog
  have hstep1 : d * ((B ×ˢ B).filter fun p => (p.1 + p.2) % d = u).card ^ 5 ≤
      B.card ^ 4 * (d * ∑ t ∈ Finset.range d, (F t).card ^ 6) := by
    calc d * ((B ×ˢ B).filter fun p => (p.1 + p.2) % d = u).card ^ 5
        ≤ d * (∑ t ∈ Finset.range d, (F t).card ^ 2) ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 5)
      _ ≤ d * (B.card ^ 4 * ∑ t ∈ Finset.range d, (F t).card ^ 6) :=
          Nat.mul_le_mul_left _ hlog
      _ = B.card ^ 4 * (d * ∑ t ∈ Finset.range d, (F t).card ^ 6) := by ring
  have hstep2 : d * ∑ t ∈ Finset.range d, (F t).card ^ 6 ≤ M * c6_cyclicEnergy B 3 M := by
    calc d * ∑ t ∈ Finset.range d, (F t).card ^ 6
        ≤ d * ((M / d) * c6_cyclicEnergy B 3 M) := Nat.mul_le_mul_left _ hS6
      _ = (d * (M / d)) * c6_cyclicEnergy B 3 M := by ring
      _ = M * c6_cyclicEnergy B 3 M := by rw [Nat.mul_div_cancel' hdM]
  calc d * ((B ×ˢ B).filter fun p => (p.1 + p.2) % d = u).card ^ 5
      ≤ B.card ^ 4 * (d * ∑ t ∈ Finset.range d, (F t).card ^ 6) := hstep1
    _ ≤ B.card ^ 4 * (M * c6_cyclicEnergy B 3 M) := Nat.mul_le_mul_left _ hstep2
    _ = B.card ^ 4 * M * c6_cyclicEnergy B 3 M := by ring

lemma c9_coset_pair_patching_energy_cor (B : Finset ℕ) {M d u : ℕ}
    (hM : 0 < M) (hd : 0 < d) (hdM : d ∣ M) (hu : u < d) :
    d ^ 3 * ((B ×ˢ B).filter fun p => (p.1 + p.2) % d = u).card ^ 15 ≤
      M ^ 5 * c6_cyclicEnergy B 3 M ^ 5 := by
  have h1 := c9_coset_pair_patching_obstruction B hM hd hdM hu
  have h1_cubed := Nat.pow_le_pow_left h1 3
  have h2 := Nat.pow_le_pow_left (c9_cyclic_energy_ge_card_pow_six B M hM) 2
  have hL : (d * ((B ×ˢ B).filter fun p => (p.1 + p.2) % d = u).card ^ 5) ^ 3 =
      d ^ 3 * ((B ×ˢ B).filter fun p => (p.1 + p.2) % d = u).card ^ 15 := by ring
  have hR1 : (B.card ^ 4 * M * c6_cyclicEnergy B 3 M) ^ 3 =
      (B.card ^ 6) ^ 2 * (M ^ 3 * c6_cyclicEnergy B 3 M ^ 3) := by ring
  have hR2 : (M * c6_cyclicEnergy B 3 M) ^ 2 * (M ^ 3 * c6_cyclicEnergy B 3 M ^ 3) =
      M ^ 5 * c6_cyclicEnergy B 3 M ^ 5 := by ring
  rw [hL, hR1] at h1_cubed
  exact le_trans h1_cubed (by rw [← hR2]; exact Nat.mul_le_mul_right _ h2)

lemma c9_card_le_pairs_finset (B : Finset ℕ) :
    2 * ((B ×ˢ B).filter fun p => p.1 ≤ p.2).card = B.card * (B.card + 1) := by
  induction B using Finset.induction_on_max with
  | empty => simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, mul_zero,
      zero_mul]
  | insert m s hmax ih =>
    have hm_not : m ∉ s := fun hm => lt_irrefl m (hmax m hm)
    have hsplit : ((insert m s ×ˢ insert m s).filter fun p => p.1 ≤ p.2) =
        ((s ×ˢ s).filter fun p => p.1 ≤ p.2) ∪
          ((insert m s).image fun a => (a, m)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        rcases hb with rfl | hbs
        · exact Or.inr ⟨a, ha, rfl, rfl⟩
        · rcases ha with rfl | has
          · exfalso; exact not_lt_of_ge hab (hmax b hbs)
          · exact Or.inl ⟨⟨has, hbs⟩, hab⟩
      · rintro (⟨⟨has, hbs⟩, hab⟩ | ⟨x, hx, rfl, rfl⟩)
        · exact ⟨⟨Or.inr has, Or.inr hbs⟩, hab⟩
        · refine ⟨⟨hx, Or.inl rfl⟩, ?_⟩
          rcases hx with rfl | hxs
          · exact le_rfl
          · exact le_of_lt (hmax x hxs)
    have hdisj : Disjoint ((s ×ˢ s).filter fun p => p.1 ≤ p.2)
        ((insert m s).image fun a => (a, m)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      have hbs : b ∈ s := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      rcases Finset.mem_image.mp h2 with ⟨x, _, hpair⟩
      have hbm : b = m := (Prod.mk.inj hpair).2.symm
      exact hm_not (hbm ▸ hbs)
    have hinj : Function.Injective (fun a : ℕ => (a, m)) := fun a₁ a₂ h => (Prod.mk.inj h).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_insert_of_notMem hm_not, mul_add, ih]
    ring

lemma c9_card_le_triples_finset (B : Finset ℕ) :
    6 * ((B ×ˢ B ×ˢ B).filter fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2).card =
      B.card * (B.card + 1) * (B.card + 2) := by
  induction B using Finset.induction_on_max with
  | empty => simp only [Finset.product_empty, Finset.filter_empty,
      Finset.card_empty, mul_zero, zero_mul]
  | insert m s hmax ih =>
    have hm_not : m ∉ s := fun hm => lt_irrefl m (hmax m hm)
    set B' := insert m s
    have hsplit : ((B' ×ˢ B' ×ˢ B').filter fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2) =
        ((s ×ˢ s ×ˢ s).filter fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2) ∪
          (((B' ×ˢ B').filter fun p => p.1 ≤ p.2).image fun p => (p.1, p.2, m)) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, hab, hbc⟩
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · exact Or.inr ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl, rfl, rfl⟩
        · have hbs : b ∈ s := by
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · exfalso; exact not_lt_of_ge hbc (hmax c hcs)
            · exact hbs
          have has : a ∈ s := by
            rcases Finset.mem_insert.mp ha with rfl | has
            · exfalso; exact not_lt_of_ge (le_trans hab hbc) (hmax c hcs)
            · exact has
          exact Or.inl ⟨⟨has, hbs, hcs⟩, hab, hbc⟩
      · rintro (⟨⟨has, hbs, hcs⟩, hab, hbc⟩ | ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, rfl, rfl, rfl⟩)
        · exact ⟨⟨Finset.mem_insert_of_mem has, Finset.mem_insert_of_mem hbs,
            Finset.mem_insert_of_mem hcs⟩, hab, hbc⟩
        · refine ⟨⟨hx, hy, Finset.mem_insert_self m s⟩, hxy, ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hys
          · exact le_rfl
          · exact le_of_lt (hmax y hys)
    have hdisj : Disjoint ((s ×ˢ s ×ˢ s).filter fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2)
        (((B' ×ˢ B').filter fun p => p.1 ≤ p.2).image fun p => (p.1, p.2, m)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b, c⟩ h1 h2
      have hcs : c ∈ s := (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp h1).1).2).2
      rcases Finset.mem_image.mp h2 with ⟨⟨x, y⟩, _, htr⟩
      have hcm : c = m := (Prod.mk.inj (Prod.mk.inj htr).2).2.symm
      exact hm_not (hcm ▸ hcs)
    have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, p.2, m)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 := Prod.mk.inj h
      have h2 := Prod.mk.inj h1.2
      exact Prod.ext h1.1 h2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj, mul_add, ih]
    have hp := c9_card_le_pairs_finset B'
    have hcard : B'.card = s.card + 1 := Finset.card_insert_of_notMem hm_not
    rw [hcard] at hp ⊢
    nlinarith

lemma c9_r3_cover_card_cube_ge (B : Finset ℕ) {M : ℕ} (hM : 11 ≤ M)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B 3 M m) : 16 * M ≤ 5 * B.card ^ 3 := by
  set T := (B ×ˢ B ×ˢ B).filter fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2
  have hsub : Finset.range M ⊆ T.image fun x => (x.1 + x.2.1 + x.2.2) % M := by
    intro m hm
    have hm' : m < M := Finset.mem_range.mp hm
    have hpos : 0 < c6_cyclicRep B 3 M m := hcov m hm'
    rw [c6_cyclicRep_three_eq_sum] at hpos
    have hex : ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, (a + b + c) % M = m := by
      by_contra h
      push Not at h
      have hz : ∑ a ∈ B, ∑ b ∈ B, ∑ c ∈ B, (if (a + b + c) % M = m then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
          Finset.sum_eq_zero fun c hc => by simp only [h a ha b hb c hc, ite_false]
      omega
    rcases hex with ⟨a, ha, b, hb, c, hc, hsum⟩
    have hsort : ∃ u v w : ℕ, u ∈ B ∧ v ∈ B ∧ w ∈ B ∧ u ≤ v ∧ v ≤ w ∧ u + v + w = a + b + c := by
      rcases le_total a b with hab | hba <;>
        rcases le_total b c with hbc | hcb <;>
        rcases le_total a c with hac | hca
      · exact ⟨a, b, c, ha, hb, hc, hab, hbc, by omega⟩
      · exact ⟨a, b, c, ha, hb, hc, hab, hbc, by omega⟩
      · exact ⟨a, c, b, ha, hc, hb, hac, hcb, by omega⟩
      · exact ⟨c, a, b, hc, ha, hb, hca, hab, by omega⟩
      · exact ⟨b, a, c, hb, ha, hc, hba, hac, by omega⟩
      · exact ⟨b, c, a, hb, hc, ha, hbc, hca, by omega⟩
      · exact ⟨b, a, c, hb, ha, hc, hba, hac, by omega⟩
      · exact ⟨c, b, a, hc, hb, ha, hcb, hba, by omega⟩
    rcases hsort with ⟨u, v, w, hu, hv, hw, huv, hvw, heq⟩
    refine Finset.mem_image.mpr ⟨(u, v, w), ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hw⟩⟩, huv, hvw⟩
    · rw [heq]; exact hsum
  have hMT : M ≤ T.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    exact le_trans h1 Finset.card_image_le
  have h6M : 6 * M ≤ B.card * (B.card + 1) * (B.card + 2) := by
    rw [← c9_card_le_triples_finset B]
    exact Nat.mul_le_mul_left 6 hMT
  have hge4 : 4 ≤ B.card := by
    by_contra hlt
    have h1 : B.card ≤ 3 := by omega
    have h2 : B.card + 1 ≤ 4 := by omega
    have h3 : B.card + 2 ≤ 5 := by omega
    have hbound : B.card * (B.card + 1) * (B.card + 2) ≤ 3 * 4 * 5 := by gcongr
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge4
  have hquad : 8 * ((B.card + 1) * (B.card + 2)) ≤ 15 * B.card ^ 2 := by
    rw [hk]; nlinarith
  have hpoly : 8 * (B.card * (B.card + 1) * (B.card + 2)) ≤ 15 * B.card ^ 3 := by
    have hmul := Nat.mul_le_mul_left B.card hquad
    have hL : B.card * (8 * ((B.card + 1) * (B.card + 2))) =
        8 * (B.card * (B.card + 1) * (B.card + 2)) := by ring
    have hR : B.card * (15 * B.card ^ 2) = 15 * B.card ^ 3 := by ring
    rw [hL, hR] at hmul
    exact hmul
  have h48 : 48 * M ≤ 15 * B.card ^ 3 := by omega
  omega

lemma c9_r3_cover_energy_ge_ten_mul (B : Finset ℕ) {M : ℕ} (hM : 11 ≤ M)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B 3 M m) : 10 * M ≤ c6_cyclicEnergy B 3 M := by
  have hMpos : 0 < M := by omega
  have hcard := c9_r3_cover_card_cube_ge B hM hcov
  have hsq : (16 * M) ^ 2 ≤ (5 * B.card ^ 3) ^ 2 := Nat.pow_le_pow_left hcard 2
  have hcs := c9_cyclic_energy_ge_card_pow_six B M hMpos
  have hmul : 256 * M * M ≤ 25 * c6_cyclicEnergy B 3 M * M := by
    have h1 : 256 * M * M = (16 * M) ^ 2 := by ring
    have h2 : (5 * B.card ^ 3) ^ 2 = 25 * B.card ^ 6 := by ring
    have h3 : 25 * (M * c6_cyclicEnergy B 3 M) = 25 * c6_cyclicEnergy B 3 M * M := by ring
    rw [h1]
    exact le_trans hsq (by rw [h2, ← h3]; exact Nat.mul_le_mul_left 25 hcs)
  have h256 : 256 * M ≤ 25 * c6_cyclicEnergy B 3 M := Nat.le_of_mul_le_mul_right hmul hMpos
  omega

lemma c9_P27_chunk0 {k : ℕ} (hk : k < 9) :
    c8_P27.getD k 0 = c8_listPairRep c8_L27 27 k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | n + 9 => omega

lemma c9_P27_chunk1 {k : ℕ} (hk : k < 9) :
    c8_P27.getD (k + 9) 0 = c8_listPairRep c8_L27 27 (k + 9) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | n + 9 => omega

lemma c9_P27_chunk2 {k : ℕ} (hk : k < 9) :
    c8_P27.getD (k + 18) 0 = c8_listPairRep c8_L27 27 (k + 18) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | n + 9 => omega

lemma c9_P27_spec (s : ℕ) (hs : s < 27) :
    c8_P27.getD s 0 = c8_listPairRep c8_L27 27 s := by
  by_cases h1 : s < 9
  · exact c9_P27_chunk0 h1
  · by_cases h2 : s < 18
    · have heq : s = (s - 9) + 9 := by omega
      rw [heq]; exact c9_P27_chunk1 (by omega)
    · have heq : s = (s - 18) + 18 := by omega
      rw [heq]; exact c9_P27_chunk2 (by omega)

lemma c9_conv27_pos_chunk0 {k : ℕ} (hk : k < 9) : 0 < c8_conv27 k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact Nat.succ_pos _
  | n + 9 => omega

lemma c9_conv27_pos_chunk1 {k : ℕ} (hk : k < 9) : 0 < c8_conv27 (k + 9) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact Nat.succ_pos _
  | n + 9 => omega

lemma c9_conv27_pos_chunk2 {k : ℕ} (hk : k < 9) : 0 < c8_conv27 (k + 18) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact Nat.succ_pos _
  | n + 9 => omega

lemma c9_conv27_pos (m : ℕ) (hm : m < 27) : 0 < c8_conv27 m := by
  by_cases h1 : m < 9
  · exact c9_conv27_pos_chunk0 h1
  · by_cases h2 : m < 18
    · have heq : m = (m - 9) + 9 := by omega
      rw [heq]; exact c9_conv27_pos_chunk1 (by omega)
    · have heq : m = (m - 18) + 18 := by omega
      rw [heq]; exact c9_conv27_pos_chunk2 (by omega)

lemma c9_conv27_energy_chunk0 :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8].map fun m => c8_conv27 m ^ 2).sum = 924 := rfl

lemma c9_conv27_energy_chunk1 :
    ([9, 10, 11, 12, 13, 14, 15, 16, 17].map fun m => c8_conv27 m ^ 2).sum = 485 := rfl

lemma c9_conv27_energy_chunk2 :
    ([18, 19, 20, 21, 22, 23, 24, 25, 26].map fun m => c8_conv27 m ^ 2).sum = 477 := rfl

lemma c9_range27_eq :
    List.range 27 = [0, 1, 2, 3, 4, 5, 6, 7, 8] ++ [9, 10, 11, 12, 13, 14, 15, 16, 17] ++
      [18, 19, 20, 21, 22, 23, 24, 25, 26] := rfl

lemma c9_conv27_energy :
    ((List.range 27).map fun m => c8_conv27 m ^ 2).sum = 1886 := by
  rw [c9_range27_eq, List.map_append, List.map_append, List.sum_append, List.sum_append,
    c9_conv27_energy_chunk0, c9_conv27_energy_chunk1, c9_conv27_energy_chunk2]

lemma c9_toy_r3_concrete_block_27 :
    ∃ B : Finset ℕ, (∀ x ∈ B, x < 27) ∧ B.card = 6 ∧
      (∀ m < 27, 0 < c6_cyclicRep B 3 27 m) ∧ c6_cyclicEnergy B 3 27 = 1886 := by
  have hnd : c8_L27.Nodup := by decide
  refine ⟨c8_L27.toFinset, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hmem : x ∈ c8_L27 := List.mem_toFinset.mp hx
    change x ∈ ([0, 1, 2, 5, 13, 22] : List ℕ) at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  · rw [List.toFinset_card_of_nodup hnd]; rfl
  · intro m hm
    rw [c7_cyclicRep_three_eq_list hnd 27 m,
      c8_listTripleRep_eq_conv hnd (show 0 < 27 by omega) hm c9_P27_spec]
    exact c9_conv27_pos m hm
  · rw [c7_cyclicEnergy_three_eq_list hnd 27]
    change ((List.range 27).map fun m => c6_listTripleRep c8_L27 27 m ^ 2).sum = 1886
    have hmap : ((List.range 27).map fun m => c6_listTripleRep c8_L27 27 m ^ 2) =
        ((List.range 27).map fun m => c8_conv27 m ^ 2) := by
      refine List.map_congr_left fun m hm => ?_
      have hm' : m < 27 := List.mem_range.mp hm
      rw [c8_listTripleRep_eq_conv hnd (show 0 < 27 by omega) hm' c9_P27_spec]
      rfl
    rw [hmap, c9_conv27_energy]

lemma c10_twisted_cubic_asym_discriminant {R : Type*} [CommRing R]
    (β₁ β₂ β₃ x y z a b c : R)
    (h1 : x + y - z = a) (h2 : x ^ 2 + y ^ 2 - z ^ 2 = b)
    (h3 : (x ^ 3 + β₁ * x) + (y ^ 3 + β₂ * y) - (z ^ 3 + β₃ * z) = c) :
    let A := a ^ 2 - b
    let P₁ := 3 * A - 2 * (β₁ - β₃)
    let P₂ := 3 * A - 2 * (β₂ - β₃)
    let D := 2 * (a ^ 3 - c) - 6 * a * A + 2 * (β₁ + β₂ - β₃) * a
    (P₁ * (x - a) - P₂ * (y - a)) ^ 2 = D ^ 2 - 2 * A * P₁ * P₂ := by
  subst h1 h2 h3
  dsimp only
  ring

def c10_crtProd (B₁ B₂ : Finset ℕ) (M₁ M₂ : ℕ) : Finset ℕ :=
  (Finset.range (M₁ * M₂)).filter fun x => x % M₁ ∈ B₁ ∧ x % M₂ ∈ B₂

lemma c10_crtProd_lt {B₁ B₂ : Finset ℕ} {M₁ M₂ x : ℕ}
    (hx : x ∈ c10_crtProd B₁ B₂ M₁ M₂) : x < M₁ * M₂ := by
  rw [c10_crtProd, Finset.mem_filter, Finset.mem_range] at hx
  exact hx.1

lemma c10_sum_crtProd {B₁ B₂ : Finset ℕ} {M₁ M₂ : ℕ}
    (hcop : Nat.Coprime M₁ M₂) (h1 : 0 < M₁) (h2 : 0 < M₂)
    (hB₁ : ∀ x ∈ B₁, x < M₁) (hB₂ : ∀ x ∈ B₂, x < M₂)
    (g : ℕ → ℕ → ℕ) :
    ∑ x ∈ c10_crtProd B₁ B₂ M₁ M₂, g (x % M₁) (x % M₂) =
      ∑ a ∈ B₁, ∑ b ∈ B₂, g a b := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ => (x % M₁, x % M₂)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [c10_crtProd, Finset.mem_filter] at hx
    exact Finset.mem_product.mpr hx.2
  · intro x hx y hy hxy
    rw [c10_crtProd, Finset.mem_filter, Finset.mem_range] at hx hy
    have h1eq : x % M₁ = y % M₁ := congrArg Prod.fst hxy
    have h2eq : x % M₂ = y % M₂ := congrArg Prod.snd hxy
    have hmod : x % (M₁ * M₂) = y % (M₁ * M₂) :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1eq, h2eq⟩
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
  · intro p hp
    rcases p with ⟨a, b⟩
    rw [Finset.mem_product] at hp
    let cr := Nat.chineseRemainder hcop a b
    let x := cr.1 % (M₁ * M₂)
    have hM : 0 < M₁ * M₂ := Nat.mul_pos h1 h2
    have hxlt : x < M₁ * M₂ := Nat.mod_lt _ hM
    have hx1 : x % M₁ = a := by
      dsimp only [x]
      rw [Nat.mod_mul_right_mod]
      have hcr1 : cr.1 % M₁ = a % M₁ := cr.2.1
      rw [hcr1, Nat.mod_eq_of_lt (hB₁ a hp.1)]
    have hx2 : x % M₂ = b := by
      dsimp only [x]
      rw [Nat.mod_mul_left_mod]
      have hcr2 : cr.1 % M₂ = b % M₂ := cr.2.2
      rw [hcr2, Nat.mod_eq_of_lt (hB₂ b hp.2)]
    refine ⟨x, ?_, Prod.ext hx1 hx2⟩
    rw [c10_crtProd, Finset.mem_filter, Finset.mem_range]
    exact ⟨hxlt, hx1 ▸ hp.1, hx2 ▸ hp.2⟩
  · intro x _
    rfl

lemma c10_crt_cyclicRep_mul {B₁ B₂ : Finset ℕ} {M₁ M₂ m : ℕ}
    (hcop : Nat.Coprime M₁ M₂) (h1 : 0 < M₁) (h2 : 0 < M₂)
    (hB₁ : ∀ x ∈ B₁, x < M₁) (hB₂ : ∀ x ∈ B₂, x < M₂) (hm : m < M₁ * M₂) :
    c6_cyclicRep (c10_crtProd B₁ B₂ M₁ M₂) 3 (M₁ * M₂) m =
      c6_cyclicRep B₁ 3 M₁ (m % M₁) * c6_cyclicRep B₂ 3 M₂ (m % M₂) := by
  rw [c6_cyclicRep_three_eq_sum, c6_cyclicRep_three_eq_sum, c6_cyclicRep_three_eq_sum]
  have hcond : ∀ x y z : ℕ,
      (if (x + y + z) % (M₁ * M₂) = m then (1 : ℕ) else 0) =
      (if (x % M₁ + y % M₁ + z % M₁) % M₁ = m % M₁ then 1 else 0) *
      (if (x % M₂ + y % M₂ + z % M₂) % M₂ = m % M₂ then 1 else 0) := by
    intro x y z
    have hiff : (x + y + z) % (M₁ * M₂) = m ↔
        (x % M₁ + y % M₁ + z % M₁) % M₁ = m % M₁ ∧
        (x % M₂ + y % M₂ + z % M₂) % M₂ = m % M₂ := by
      have hmodm : m % (M₁ * M₂) = m := Nat.mod_eq_of_lt hm
      have h1r : (x + y + z) % M₁ = (x % M₁ + y % M₁ + z % M₁) % M₁ := by
        simp only [Nat.add_mod, Nat.mod_mod]
      have h2r : (x + y + z) % M₂ = (x % M₂ + y % M₂ + z % M₂) % M₂ := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [← h1r, ← h2r]
      have hcr := Nat.modEq_and_modEq_iff_modEq_mul (a := x + y + z) (b := m) hcop
      change (x + y + z) % (M₁ * M₂) = m ↔
        (x + y + z) ≡ m [MOD M₁] ∧ (x + y + z) ≡ m [MOD M₂]
      rw [hcr]
      change (x + y + z) % (M₁ * M₂) = m ↔ (x + y + z) % (M₁ * M₂) = m % (M₁ * M₂)
      rw [hmodm]
    by_cases h : (x + y + z) % (M₁ * M₂) = m
    · have ⟨ha, hb⟩ := hiff.mp h
      rw [if_pos h, if_pos ha, if_pos hb]
    · rw [if_neg h]
      by_cases ha : (x % M₁ + y % M₁ + z % M₁) % M₁ = m % M₁
      · have hb : (x % M₂ + y % M₂ + z % M₂) % M₂ ≠ m % M₂ := fun hb => h (hiff.mpr ⟨ha, hb⟩)
        rw [if_pos ha, if_neg hb]
      · rw [if_neg ha, zero_mul]
  simp_rw [hcond]
  have step1 : ∀ x y : ℕ,
      ∑ z ∈ c10_crtProd B₁ B₂ M₁ M₂,
        (if (x % M₁ + y % M₁ + z % M₁) % M₁ = m % M₁ then 1 else 0) *
        (if (x % M₂ + y % M₂ + z % M₂) % M₂ = m % M₂ then 1 else 0) =
      (∑ c₁ ∈ B₁, if (x % M₁ + y % M₁ + c₁) % M₁ = m % M₁ then 1 else 0) *
      (∑ c₂ ∈ B₂, if (x % M₂ + y % M₂ + c₂) % M₂ = m % M₂ then 1 else 0) := by
    intro x y
    rw [c10_sum_crtProd hcop h1 h2 hB₁ hB₂
      (fun c₁ c₂ => (if (x % M₁ + y % M₁ + c₁) % M₁ = m % M₁ then 1 else 0) *
                    (if (x % M₂ + y % M₂ + c₂) % M₂ = m % M₂ then 1 else 0))]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [step1]
  have step2 : ∀ x : ℕ,
      ∑ y ∈ c10_crtProd B₁ B₂ M₁ M₂,
        (∑ c₁ ∈ B₁, if (x % M₁ + y % M₁ + c₁) % M₁ = m % M₁ then 1 else 0) *
        (∑ c₂ ∈ B₂, if (x % M₂ + y % M₂ + c₂) % M₂ = m % M₂ then 1 else 0) =
      (∑ b₁ ∈ B₁, ∑ c₁ ∈ B₁, if (x % M₁ + b₁ + c₁) % M₁ = m % M₁ then 1 else 0) *
      (∑ b₂ ∈ B₂, ∑ c₂ ∈ B₂, if (x % M₂ + b₂ + c₂) % M₂ = m % M₂ then 1 else 0) := by
    intro x
    rw [c10_sum_crtProd hcop h1 h2 hB₁ hB₂
      (fun b₁ b₂ => (∑ c₁ ∈ B₁, if (x % M₁ + b₁ + c₁) % M₁ = m % M₁ then 1 else 0) *
                    (∑ c₂ ∈ B₂, if (x % M₂ + b₂ + c₂) % M₂ = m % M₂ then 1 else 0))]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [step2]
  rw [c10_sum_crtProd hcop h1 h2 hB₁ hB₂
    (fun a₁ a₂ => (∑ b₁ ∈ B₁, ∑ c₁ ∈ B₁, if (a₁ + b₁ + c₁) % M₁ = m % M₁ then 1 else 0) *
                  (∑ b₂ ∈ B₂, ∑ c₂ ∈ B₂, if (a₂ + b₂ + c₂) % M₂ = m % M₂ then 1 else 0))]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma c10_crt_cyclicEnergy_mul {B₁ B₂ : Finset ℕ} {M₁ M₂ : ℕ}
    (hcop : Nat.Coprime M₁ M₂) (h1 : 0 < M₁) (h2 : 0 < M₂)
    (hB₁ : ∀ x ∈ B₁, x < M₁) (hB₂ : ∀ x ∈ B₂, x < M₂) :
    c6_cyclicEnergy (c10_crtProd B₁ B₂ M₁ M₂) 3 (M₁ * M₂) =
      c6_cyclicEnergy B₁ 3 M₁ * c6_cyclicEnergy B₂ 3 M₂ := by
  have hrange : Finset.range (M₁ * M₂) = c10_crtProd (Finset.range M₁) (Finset.range M₂) M₁ M₂ := by
    ext x
    rw [c10_crtProd, Finset.mem_filter, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    exact ⟨fun hx => ⟨hx, Nat.mod_lt x h1, Nat.mod_lt x h2⟩, fun hx => hx.1⟩
  change ∑ m ∈ Finset.range (M₁ * M₂), c6_cyclicRep (c10_crtProd B₁ B₂ M₁ M₂) 3 (M₁ * M₂) m ^ 2 =
    (∑ m₁ ∈ Finset.range M₁, c6_cyclicRep B₁ 3 M₁ m₁ ^ 2) *
    (∑ m₂ ∈ Finset.range M₂, c6_cyclicRep B₂ 3 M₂ m₂ ^ 2)
  have hsum : ∑ m ∈ Finset.range (M₁ * M₂), c6_cyclicRep (c10_crtProd B₁ B₂ M₁ M₂) 3 (M₁ * M₂) m ^ 2 =
      ∑ m ∈ Finset.range (M₁ * M₂),
        c6_cyclicRep B₁ 3 M₁ (m % M₁) ^ 2 * c6_cyclicRep B₂ 3 M₂ (m % M₂) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [c10_crt_cyclicRep_mul hcop h1 h2 hB₁ hB₂ (Finset.mem_range.mp hm), mul_pow]
  rw [hsum, hrange,
    c10_sum_crtProd hcop h1 h2 (fun _ hx => Finset.mem_range.mp hx)
      (fun _ hx => Finset.mem_range.mp hx)
      (fun m₁ m₂ => c6_cyclicRep B₁ 3 M₁ m₁ ^ 2 * c6_cyclicRep B₂ 3 M₂ m₂ ^ 2)]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

def c10_crtListMod : List (ℕ × Finset ℕ) → ℕ
  | [] => 1
  | p :: rest => p.1 * c10_crtListMod rest

def c10_crtListBlock : List (ℕ × Finset ℕ) → Finset ℕ
  | [] => {0}
  | p :: rest => c10_crtProd p.2 (c10_crtListBlock rest) p.1 (c10_crtListMod rest)

lemma c10_crtListMod_pos (L : List (ℕ × Finset ℕ)) (hM : ∀ p ∈ L, 0 < p.1) :
    0 < c10_crtListMod L := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons p rest ih =>
    simp only [c10_crtListMod]
    exact Nat.mul_pos (hM p (List.mem_cons_self ..)) (ih fun q hq => hM q (List.mem_cons_of_mem _ hq))

lemma c10_crtListBlock_lt (L : List (ℕ × Finset ℕ)) :
    ∀ x ∈ c10_crtListBlock L, x < c10_crtListMod L := by
  induction L with
  | nil =>
    intro x hx
    simp only [c10_crtListBlock, Finset.mem_singleton] at hx
    subst hx
    exact Nat.zero_lt_one
  | cons p rest _ =>
    intro x hx
    exact c10_crtProd_lt hx

lemma c10_coprime_crtListMod (M : ℕ) (L : List (ℕ × Finset ℕ))
    (hcop : ∀ q ∈ L, Nat.Coprime M q.1) :
    Nat.Coprime M (c10_crtListMod L) := by
  induction L with
  | nil => exact Nat.coprime_one_right M
  | cons q rest ih =>
    simp only [c10_crtListMod]
    exact (hcop q (List.mem_cons_self ..)).mul_right
      (ih fun r hr => hcop r (List.mem_cons_of_mem _ hr))

lemma c10_crt_r3_energy_ge_ten_pow (L : List (ℕ × Finset ℕ))
    (hM : ∀ p ∈ L, 11 ≤ p.1)
    (hcop : L.Pairwise fun p q => Nat.Coprime p.1 q.1)
    (hsub : ∀ p ∈ L, ∀ x ∈ p.2, x < p.1)
    (hcov : ∀ p ∈ L, ∀ m < p.1, 0 < c6_cyclicRep p.2 3 p.1 m) :
    10 ^ L.length * c10_crtListMod L ≤
      c6_cyclicEnergy (c10_crtListBlock L) 3 (c10_crtListMod L) := by
  induction L with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, c10_crtListMod, c10_crtListBlock]
    change 1 ≤ ∑ m ∈ Finset.range 1, c6_cyclicRep {0} 3 1 m ^ 2
    simp only [Finset.range_one, Finset.sum_singleton, c6_cyclicRep_three_eq_sum,
      Finset.sum_singleton, Nat.zero_add, Nat.zero_mod, ↓reduceIte, one_pow, le_refl]
  | cons p rest ih =>
    rw [List.pairwise_cons] at hcop
    have hp11 : 11 ≤ p.1 := hM p (List.mem_cons_self ..)
    have hp_pos : 0 < p.1 := by omega
    have hrest_pos : 0 < c10_crtListMod rest :=
      c10_crtListMod_pos rest (fun q hq => by have := hM q (List.mem_cons_of_mem _ hq); omega)
    have hcop_rest : Nat.Coprime p.1 (c10_crtListMod rest) :=
      c10_coprime_crtListMod p.1 rest hcop.1
    have hstep_p : 10 * p.1 ≤ c6_cyclicEnergy p.2 3 p.1 :=
      c9_r3_cover_energy_ge_ten_mul p.2 hp11 (hcov p (List.mem_cons_self ..))
    have hstep_rest : 10 ^ rest.length * c10_crtListMod rest ≤
        c6_cyclicEnergy (c10_crtListBlock rest) 3 (c10_crtListMod rest) :=
      ih (fun q hq => hM q (List.mem_cons_of_mem _ hq)) hcop.2
        (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        (fun q hq => hcov q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons, pow_succ', c10_crtListMod, c10_crtListBlock]
    rw [c10_crt_cyclicEnergy_mul hcop_rest hp_pos hrest_pos
      (hsub p (List.mem_cons_self ..)) (c10_crtListBlock_lt rest)]
    calc
      10 * 10 ^ rest.length * (p.1 * c10_crtListMod rest)
          = (10 * p.1) * (10 ^ rest.length * c10_crtListMod rest) := by ring
      _ ≤ c6_cyclicEnergy p.2 3 p.1 *
            c6_cyclicEnergy (c10_crtListBlock rest) 3 (c10_crtListMod rest) :=
          Nat.mul_le_mul hstep_p hstep_rest

lemma c11_zmod_card_sq_eq_le_two {p : ℕ} [Fact (Nat.Prime p)] (d : ZMod p) :
    (Finset.univ.filter fun u : ZMod p => u ^ 2 = d).card ≤ 2 := by
  by_cases hne : (Finset.univ.filter fun u : ZMod p => u ^ 2 = d).Nonempty
  · rcases hne with ⟨u₀, hu₀⟩
    have hu₀' : u₀ ^ 2 = d := (Finset.mem_filter.mp hu₀).2
    have hsub : (Finset.univ.filter fun u : ZMod p => u ^ 2 = d) ⊆ ({u₀, -u₀} : Finset (ZMod p)) := by
      intro u hu
      have hu' : u ^ 2 = d := (Finset.mem_filter.mp hu).2
      have hmul : (u - u₀) * (u + u₀) = 0 := by
        calc (u - u₀) * (u + u₀) = u ^ 2 - u₀ ^ 2 := by ring
        _ = d - d := by rw [hu', hu₀']
        _ = 0 := sub_self d
      rcases mul_eq_zero.mp hmul with h1 | h2
      · rw [sub_eq_zero.mp h1]
        exact Finset.mem_insert_self u₀ {-u₀}
      · rw [eq_neg_of_add_eq_zero_left h2]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (-u₀))
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_insert_le u₀ {-u₀}) (by rw [Finset.card_singleton]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

lemma c11_zmod_card_not_isSquare_sub_ge {p : ℕ} [Fact (Nat.Prime p)] (hp2 : 2 < p)
    {d : ZMod p} (hd : d ≠ 0) :
    p - 1 ≤ 2 * (Finset.univ.filter fun u : ZMod p => ¬ IsSquare (u ^ 2 - d)).card := by
  have hp : Nat.Prime p := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_ofNat]
      exact h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hcast
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  let S : Finset (ZMod p) := Finset.univ.erase 0
  let φ : ZMod p → ZMod p := fun s => (s + d * s⁻¹) * (2 : ZMod p)⁻¹
  let Sq : Finset (ZMod p) := Finset.univ.filter fun u : ZMod p => IsSquare (u ^ 2 - d)
  let NonSq : Finset (ZMod p) := Finset.univ.filter fun u : ZMod p => ¬ IsSquare (u ^ 2 - d)
  let EqD : Finset (ZMod p) := Finset.univ.filter fun u : ZMod p => u ^ 2 = d
  have hScard : S.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
  have hdisj : Disjoint Sq NonSq := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu1).2
  have hunion : Sq ∪ NonSq = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Sq, NonSq, Finset.mem_filter, true_and]
    exact em (IsSquare (u ^ 2 - d))
  have hpart : Sq.card + NonSq.card = p := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  have hmaps : ∀ s ∈ S, φ s ∈ Sq := by
    intro s hs
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨(s - d * s⁻¹) * (2 : ZMod p)⁻¹, ?_⟩
    dsimp only [φ]
    field_simp [hs0, h2ne]
    ring
  have hEqD_sub : EqD ⊆ Sq := by
    intro u hu
    have hu2 : u ^ 2 = d := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, ?_⟩⟩
    rw [hu2, sub_self, mul_zero]
  have hfib_eqd : ∀ u ∈ EqD, 1 ≤ (S.filter fun s => φ s = u).card := by
    intro u hu
    have hu2 : u ^ 2 = d := (Finset.mem_filter.mp hu).2
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hu2
      exact hd hu2.symm
    have hmem : u ∈ S.filter (fun s => φ s = u) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩, ?_⟩
      dsimp only [φ]
      rw [← hu2]
      field_simp [hu0, h2ne]
      ring
    exact Finset.card_pos.mpr ⟨u, hmem⟩
  have hfib_sdiff : ∀ u ∈ Sq \ EqD, 2 ≤ (S.filter fun s => φ s = u).card := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huSq, huNotEqD⟩
    have hsq : IsSquare (u ^ 2 - d) := (Finset.mem_filter.mp huSq).2
    have hne : u ^ 2 ≠ d := fun h => huNotEqD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases hsq with ⟨v, hv⟩
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hv
      exact hne (sub_eq_zero.mp hv)
    let s₁ : ZMod p := u + v
    let s₂ : ZMod p := u - v
    have hprod : s₁ * s₂ = d := by
      dsimp only [s₁, s₂]
      calc (u + v) * (u - v) = u ^ 2 - v * v := by ring
      _ = u ^ 2 - (u ^ 2 - d) := by rw [← hv]
      _ = d := by ring
    have hs₁0 : s₁ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact hd hprod.symm
    have hs₂0 : s₂ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hprod
      exact hd hprod.symm
    have hneq : s₁ ≠ s₂ := by
      intro heq
      have h2v : (2 : ZMod p) * v = 0 := by
        calc (2 : ZMod p) * v = (u + v) - (u - v) := by ring
        _ = s₁ - s₂ := rfl
        _ = 0 := sub_eq_zero.mpr heq
      rcases mul_eq_zero.mp h2v with h | h
      · exact h2ne h
      · exact hv0 h
    have hs₁_mem : s₁ ∈ S.filter (fun s => φ s = u) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs₁0, Finset.mem_univ _⟩, ?_⟩
      dsimp only [φ]
      rw [← hprod]
      field_simp [hs₁0, h2ne]
      dsimp only [s₁, s₂]
      ring
    have hs₂_mem : s₂ ∈ S.filter (fun s => φ s = u) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs₂0, Finset.mem_univ _⟩, ?_⟩
      dsimp only [φ]
      rw [← hprod]
      field_simp [hs₂0, h2ne]
      dsimp only [s₁, s₂]
      ring
    have hsub : ({s₁, s₂} : Finset (ZMod p)) ⊆ S.filter (fun s => φ s = u) := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hs₁_mem
      · rw [Finset.mem_singleton.mp hs']
        exact hs₂_mem
    have hcard2 : ({s₁, s₂} : Finset (ZMod p)).card = 2 := Finset.card_pair hneq
    rw [← hcard2]
    exact Finset.card_le_card hsub
  have hSsum : S.card = ∑ u ∈ Sq, (S.filter fun s => φ s = u).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hsplit : ∑ u ∈ Sq, (S.filter fun s => φ s = u).card =
      ∑ u ∈ Sq \ EqD, (S.filter fun s => φ s = u).card +
      ∑ u ∈ EqD, (S.filter fun s => φ s = u).card := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hEqD_sub]
  have hlb1 : 2 * (Sq \ EqD).card ≤ ∑ u ∈ Sq \ EqD, (S.filter fun s => φ s = u).card := by
    calc 2 * (Sq \ EqD).card = ∑ _u ∈ Sq \ EqD, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ Sq \ EqD, (S.filter fun s => φ s = u).card := Finset.sum_le_sum hfib_sdiff
  have hlb2 : EqD.card ≤ ∑ u ∈ EqD, (S.filter fun s => φ s = u).card := by
    calc EqD.card = ∑ _u ∈ EqD, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ u ∈ EqD, (S.filter fun s => φ s = u).card := Finset.sum_le_sum hfib_eqd
  have hcard_split : (Sq \ EqD).card + EqD.card = Sq.card :=
    Finset.card_sdiff_add_card_eq_card hEqD_sub
  have hEqD_le : EqD.card ≤ 2 := c11_zmod_card_sq_eq_le_two d
  change p - 1 ≤ 2 * NonSq.card
  omega

lemma c11_twisted_cubic_asym_missed_card_ge {p : ℕ} [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (β₁ β₂ β₃ : ZMod p) :
    p * (p - 3) * (p - 1) ≤
      2 * (Finset.univ.filter fun t : ZMod p × ZMod p × ZMod p =>
        ∀ x y z : ZMod p, ¬ (x + y - z = t.1 ∧ x ^ 2 + y ^ 2 - z ^ 2 = t.2.1 ∧
          (x ^ 3 + β₁ * x) + (y ^ 3 + β₂ * y) - (z ^ 3 + β₃ * z) = t.2.2)).card := by
  have h2ne : (2 : ZMod p) ≠ 0 := c8_zmod_two_ne_zero hp5
  have h3ne : (3 : ZMod p) ≠ 0 := c8_zmod_three_ne_zero hp5
  let Missed : Finset (ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter fun t : ZMod p × ZMod p × ZMod p =>
      ∀ x y z : ZMod p, ¬ (x + y - z = t.1 ∧ x ^ 2 + y ^ 2 - z ^ 2 = t.2.1 ∧
        (x ^ 3 + β₁ * x) + (y ^ 3 + β₂ * y) - (z ^ 3 + β₃ * z) = t.2.2)
  let Aof : ZMod p → ZMod p → ZMod p := fun a b => a ^ 2 - b
  let P1of : ZMod p → ZMod p → ZMod p := fun a b => 3 * Aof a b - 2 * (β₁ - β₃)
  let P2of : ZMod p → ZMod p → ZMod p := fun a b => 3 * Aof a b - 2 * (β₂ - β₃)
  let dOf : ZMod p → ZMod p → ZMod p := fun a b => 2 * Aof a b * P1of a b * P2of a b
  let Dof : ZMod p → ZMod p → ZMod p → ZMod p :=
    fun a b c => 2 * (a ^ 3 - c) - 6 * a * Aof a b + 2 * (β₁ + β₂ - β₃) * a
  let GoodB : ZMod p → Finset (ZMod p) := fun a => Finset.univ.filter fun b => dOf a b ≠ 0
  let BadB : ZMod p → Finset (ZMod p) := fun a => Finset.univ.filter fun b => dOf a b = 0
  have hGoodB_ge : ∀ a : ZMod p, p - 3 ≤ (GoodB a).card := by
    intro a
    let b0 : ZMod p := a ^ 2
    let b1 : ZMod p := a ^ 2 - 2 * (β₁ - β₃) * (3 : ZMod p)⁻¹
    let b2 : ZMod p := a ^ 2 - 2 * (β₂ - β₃) * (3 : ZMod p)⁻¹
    have hBad_sub : BadB a ⊆ ({b0, b1, b2} : Finset (ZMod p)) := by
      intro b hb
      have hd0 : dOf a b = 0 := (Finset.mem_filter.mp hb).2
      dsimp only [dOf] at hd0
      rcases mul_eq_zero.mp hd0 with h12 | hP2
      · rcases mul_eq_zero.mp h12 with h2A | hP1
        · rcases mul_eq_zero.mp h2A with h2 | hA
          · exact False.elim (h2ne h2)
          · have hb0 : b = b0 := by
              dsimp only [Aof] at hA
              dsimp only [b0]
              exact (sub_eq_zero.mp hA).symm
            rw [hb0]
            exact Finset.mem_insert_self b0 {b1, b2}
        · have hb1 : b = b1 := by
            dsimp only [P1of, Aof] at hP1
            dsimp only [b1]
            have hA3 : 3 * (a ^ 2 - b) = 2 * (β₁ - β₃) := sub_eq_zero.mp hP1
            have hAeq : a ^ 2 - b = 2 * (β₁ - β₃) * (3 : ZMod p)⁻¹ := by
              calc a ^ 2 - b = 3 * (a ^ 2 - b) * (3 : ZMod p)⁻¹ := by field_simp [h3ne]
              _ = 2 * (β₁ - β₃) * (3 : ZMod p)⁻¹ := by rw [hA3]
            exact eq_sub_of_add_eq (by rw [← hAeq]; ring)
          rw [hb1]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self b1 {b2})
      · have hb2 : b = b2 := by
          dsimp only [P2of, Aof] at hP2
          dsimp only [b2]
          have hA3 : 3 * (a ^ 2 - b) = 2 * (β₂ - β₃) := sub_eq_zero.mp hP2
          have hAeq : a ^ 2 - b = 2 * (β₂ - β₃) * (3 : ZMod p)⁻¹ := by
            calc a ^ 2 - b = 3 * (a ^ 2 - b) * (3 : ZMod p)⁻¹ := by field_simp [h3ne]
            _ = 2 * (β₂ - β₃) * (3 : ZMod p)⁻¹ := by rw [hA3]
          exact eq_sub_of_add_eq (by rw [← hAeq]; ring)
        rw [hb2]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))
    have hBad_le : (BadB a).card ≤ 3 :=
      le_trans (Finset.card_le_card hBad_sub)
        (le_trans (Finset.card_insert_le b0 {b1, b2})
          (Nat.add_le_add_right
            (le_trans (Finset.card_insert_le b1 {b2}) (by rw [Finset.card_singleton])) 1))
    have hdisj : Disjoint (GoodB a) (BadB a) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      exact (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2
    have hunion : GoodB a ∪ BadB a = Finset.univ := by
      ext b
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, GoodB, BadB, Finset.mem_filter, true_and]
      exact (em (dOf a b = 0)).symm
    have hsum : (GoodB a).card + (BadB a).card = p := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
    omega
  have hFiber_ge : ∀ a b : ZMod p, dOf a b ≠ 0 →
      p - 1 ≤ 2 * (Finset.univ.filter fun c : ZMod p => (a, b, c) ∈ Missed).card := by
    intro a b hd
    let NonSq : Finset (ZMod p) :=
      Finset.univ.filter fun u : ZMod p => ¬ IsSquare (u ^ 2 - dOf a b)
    let invD : ZMod p → ZMod p :=
      fun u => (2 * a ^ 3 - 6 * a * Aof a b + 2 * (β₁ + β₂ - β₃) * a - u) * (2 : ZMod p)⁻¹
    have hD_inv : ∀ u : ZMod p, Dof a b (invD u) = u := by
      intro u
      dsimp only [Dof, invD]
      field_simp [h2ne]
      ring
    have hinv_inj : Set.InjOn invD (NonSq : Set (ZMod p)) := by
      intro u₁ _ u₂ _ heq
      have h := congrArg (Dof a b) heq
      rw [hD_inv u₁, hD_inv u₂] at h
      exact h
    have himg_sub : NonSq.image invD ⊆ Finset.univ.filter fun c : ZMod p => (a, b, c) ∈ Missed := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
      have hnsq : ¬ IsSquare (u ^ 2 - dOf a b) := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro x y z ⟨h1, h2, h3⟩
      have hdisc := c10_twisted_cubic_asym_discriminant β₁ β₂ β₃ x y z a b (invD u) h1 h2 h3
      dsimp only at hdisc
      have hDeq : 2 * (a ^ 3 - invD u) - 6 * a * (a ^ 2 - b) + 2 * (β₁ + β₂ - β₃) * a = u :=
        hD_inv u
      rw [hDeq] at hdisc
      refine hnsq ⟨P1of a b * (x - a) - P2of a b * (y - a), ?_⟩
      dsimp only [dOf, P1of, P2of, Aof]
      rw [← sq]
      exact hdisc.symm
    have hcard_le : NonSq.card ≤ (Finset.univ.filter fun c : ZMod p => (a, b, c) ∈ Missed).card := by
      rw [← Finset.card_image_of_injOn hinv_inj]
      exact Finset.card_le_card himg_sub
    have hnsq_ge : p - 1 ≤ 2 * NonSq.card :=
      c11_zmod_card_not_isSquare_sub_ge (by omega : 2 < p) hd
    omega
  have hMissed_eq : Missed.card =
      ∑ a : ZMod p, ∑ b : ZMod p,
        (Finset.univ.filter fun c : ZMod p => (a, b, c) ∈ Missed).card := by
    have hL : Missed.card = ∑ t : ZMod p × ZMod p × ZMod p, if t ∈ Missed then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hL, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter]
  change p * (p - 3) * (p - 1) ≤ 2 * Missed.card
  rw [hMissed_eq, Finset.mul_sum]
  calc p * (p - 3) * (p - 1)
      = ∑ _a : ZMod p, (p - 3) * (p - 1) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_assoc]
    _ ≤ ∑ a : ZMod p, 2 * ∑ b : ZMod p,
          (Finset.univ.filter fun c : ZMod p => (a, b, c) ∈ Missed).card := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.mul_sum]
          calc (p - 3) * (p - 1)
              ≤ (GoodB a).card * (p - 1) := Nat.mul_le_mul_right (p - 1) (hGoodB_ge a)
            _ = ∑ _b ∈ GoodB a, (p - 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ b ∈ GoodB a,
                  2 * (Finset.univ.filter fun c : ZMod p => (a, b, c) ∈ Missed).card := by
                  refine Finset.sum_le_sum fun b hb => hFiber_ge a b (Finset.mem_filter.mp hb).2
            _ ≤ ∑ b : ZMod p,
                  2 * (Finset.univ.filter fun c : ZMod p => (a, b, c) ∈ Missed).card := by
                  refine Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

lemma probe_check_defs (B : Finset ℕ) (r M m : ℕ) :
    c6_cyclicRep B r M m = ((Fintype.piFinset fun _ : Fin r => B).filter fun v => (∑ i, v i) % M = m).card ∧
    c6_cyclicEnergy B r M = ∑ k ∈ Finset.range M, c6_cyclicRep B r M k ^ 2 := by
  exact ⟨rfl, rfl⟩

lemma c12_cyclicEnergy_eq_card_pairs (B : Finset ℕ) (r M : ℕ) (hM : 0 < M) :
    c6_cyclicEnergy B r M =
      (((Fintype.piFinset fun _ : Fin r => B) ×ˢ (Fintype.piFinset fun _ : Fin r => B)).filter
        fun uv => (∑ i, uv.1 i) % M = (∑ i, uv.2 i) % M).card := by
  rw [c6_cyclicEnergy_eq_sum_tuples B r M hM]
  set F := Fintype.piFinset fun _ : Fin r => B
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold c6_cyclicRep
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : (∑ i, u i) % M = (∑ i, v i) % M
  · simp only [h, ite_true]
  · have h' : (∑ i, v i) % M ≠ (∑ i, u i) % M := fun heq => h heq.symm
    simp only [h, h', ite_false]

lemma c12_cyclic_cover_card_pow_ge (B : Finset ℕ) (r M : ℕ) (hM : 0 < M)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B r M m) :
    M ≤ B.card ^ r := by
  refine c5_cyclic_cover_card_ge B r M hM ?_
  intro m hm
  rcases Finset.card_pos.mp (hcov m hm) with ⟨v, hv⟩
  simp only [Finset.mem_filter, Fintype.mem_piFinset] at hv
  exact ⟨v, hv.1, hv.2⟩

lemma c12_cyclicRep_succ (B : Finset ℕ) (r M m : ℕ) (hM : 0 < M) (hm : m < M)
    (hB : ∀ x ∈ B, x < M) :
    c6_cyclicRep B (r + 1) M m = ∑ b ∈ B, c6_cyclicRep B r M ((m + M - b) % M) := by
  unfold c6_cyclicRep
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun v _ => ⟨v 0, fun i => v i.succ⟩) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sigma] at hv ⊢
    refine ⟨hv.1 0, fun i => hv.1 i.succ, ?_⟩
    have hb : v 0 < M := hB (v 0) (hv.1 0)
    have hsum : (v 0 + ∑ i : Fin r, v i.succ) % M = m := by
      rw [← Fin.sum_univ_succ]; exact hv.2
    have hmod : (v 0 + (∑ i : Fin r, v i.succ) % M) % M = m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum
    exact (c9_mod_add_eq_iff hm hb (Nat.mod_lt _ hM)).mp hmod
  · intro v₁ _ v₂ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    funext i
    refine Fin.cases h.1 (fun j => congrFun h.2 j) i
  · intro bw hbw
    rcases bw with ⟨b, w⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hbw
    refine ⟨Fin.cons b w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => Fin.cases hbw.1 (fun j => hbw.2.1 j) i, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hb : b < M := hB b hbw.1
      have hmod : (b + (∑ i : Fin r, w i) % M) % M = (b + ∑ i : Fin r, w i) % M := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← hmod]
      exact (c9_mod_add_eq_iff hm hb (Nat.mod_lt _ hM)).mpr hbw.2.2
    · simp only [Fin.cons_zero, Fin.cons_succ]

lemma c12_cyclicEnergy_ge_card_mul_pred (B : Finset ℕ) (r M : ℕ) (hM : 0 < M)
    (hB : ∀ x ∈ B, x < M) :
    B.card * c6_cyclicEnergy B r M ≤ c6_cyclicEnergy B (r + 1) M := by
  have hle : ∑ m ∈ Finset.range M, ∑ b ∈ B, c6_cyclicRep B r M ((m + M - b) % M) ^ 2 ≤
      c6_cyclicEnergy B (r + 1) M := by
    unfold c6_cyclicEnergy
    refine Finset.sum_le_sum fun m hm => ?_
    rw [c12_cyclicRep_succ B r M m hM (Finset.mem_range.mp hm) hB]
    exact c9_sum_sq_le_sq_sum B (fun b => c6_cyclicRep B r M ((m + M - b) % M))
  rw [Finset.sum_comm] at hle
  have hshift : ∀ b ∈ B,
      ∑ m ∈ Finset.range M, c6_cyclicRep B r M ((m + M - b) % M) ^ 2 = c6_cyclicEnergy B r M := by
    intro b hb
    have hbM : b < M := hB b hb
    unfold c6_cyclicEnergy
    refine Finset.sum_nbij (fun m => (m + M - b) % M) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro m _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
    · intro m₁ hm₁ m₂ hm₂ h
      dsimp only at h
      have h1 : m₁ < M := Finset.mem_range.mp hm₁
      have h2 : m₂ < M := Finset.mem_range.mp hm₂
      have hm1 : (b + (m₁ + M - b) % M) % M = m₁ :=
        (c9_mod_add_eq_iff h1 hbM (Nat.mod_lt _ hM)).mpr rfl
      have hm2 : (b + (m₂ + M - b) % M) % M = m₂ :=
        (c9_mod_add_eq_iff h2 hbM (Nat.mod_lt _ hM)).mpr rfl
      rw [← hm1, ← hm2, h]
    · intro k hk
      have hkM : k < M := Finset.mem_range.mp hk
      refine ⟨(k + b) % M, Finset.mem_range.mpr (Nat.mod_lt _ hM), ?_⟩
      exact ((c9_mod_add_eq_iff (Nat.mod_lt _ hM) hbM hkM).mp (by rw [Nat.add_comm])).symm
  have hsum : ∑ b ∈ B, ∑ m ∈ Finset.range M, c6_cyclicRep B r M ((m + M - b) % M) ^ 2 =
      B.card * c6_cyclicEnergy B r M := by
    rw [Finset.sum_congr rfl hshift, Finset.sum_const, smul_eq_mul]
  rw [hsum] at hle
  exact hle

lemma c12_cyclicEnergy_ge_card_pow_mul (B : Finset ℕ) (r k M : ℕ) (hM : 0 < M)
    (hB : ∀ x ∈ B, x < M) :
    B.card ^ k * c6_cyclicEnergy B r M ≤ c6_cyclicEnergy B (r + k) M := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_zero, le_refl]
  | succ k ih =>
    calc B.card ^ (k + 1) * c6_cyclicEnergy B r M
        = B.card * (B.card ^ k * c6_cyclicEnergy B r M) := by ring
      _ ≤ B.card * c6_cyclicEnergy B (r + k) M := Nat.mul_le_mul_left _ ih
      _ ≤ c6_cyclicEnergy B (r + k + 1) M := c12_cyclicEnergy_ge_card_mul_pred B (r + k) M hM hB
      _ = c6_cyclicEnergy B (r + (k + 1)) M := by rw [Nat.add_assoc]

lemma c12_r3_cover_quasi_sidon (B : Finset ℕ) {M C : ℕ} (hM : 0 < M)
    (hB : ∀ x ∈ B, x < M)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B 3 M m)
    (hE : c6_cyclicEnergy B 3 M ≤ C * M) :
    c6_cyclicEnergy B 2 M ≤ C * B.card ^ 2 ∧
    B.card ^ 2 ≤ C * ((B ×ˢ B).image fun x => (x.1 + x.2) % M).card := by
  have hM_le_cube : M ≤ B.card ^ 3 := c12_cyclic_cover_card_pow_ge B 3 M hM hcov
  have hBpos : 0 < B.card := by
    by_contra h0
    have hB0 : B.card = 0 := by omega
    rw [hB0] at hM_le_cube
    omega
  have hE2_mul : B.card * c6_cyclicEnergy B 2 M ≤ B.card * (C * B.card ^ 2) := by
    calc B.card * c6_cyclicEnergy B 2 M
        ≤ c6_cyclicEnergy B 3 M := c12_cyclicEnergy_ge_card_mul_pred B 2 M hM hB
      _ ≤ C * M := hE
      _ ≤ C * B.card ^ 3 := Nat.mul_le_mul_left C hM_le_cube
      _ = B.card * (C * B.card ^ 2) := by ring
  have hE2 : c6_cyclicEnergy B 2 M ≤ C * B.card ^ 2 := Nat.le_of_mul_le_mul_left hE2_mul hBpos
  refine ⟨hE2, ?_⟩
  let S₂ := (B ×ˢ B).image fun x => (x.1 + x.2) % M
  have hS₂_sub : S₂ ⊆ Finset.range M := by
    intro y hy
    simp only [S₂, Finset.mem_image] at hy
    rcases hy with ⟨x, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  have hmap : ∀ v : Fin 2 → ℕ, (∀ i, v i ∈ B) → (∑ i, v i) % M ∈ S₂ := by
    intro v hv
    simp only [S₂, Finset.mem_image, Finset.mem_product]
    refine ⟨(v 0, v 1), ⟨hv 0, hv 1⟩, ?_⟩
    rw [Fin.sum_univ_two]
  have hcs : B.card ^ 4 ≤ S₂.card * c6_cyclicEnergy B 2 M := by
    simpa only [show 2 * 2 = 4 from rfl] using
      c6_subset_sumset_energy_ge B B S₂ 2 M (Finset.Subset.refl B) hS₂_sub hmap
  have hB2_mul : B.card ^ 2 * B.card ^ 2 ≤ B.card ^ 2 * (C * S₂.card) := by
    calc B.card ^ 2 * B.card ^ 2 = B.card ^ 4 := by ring
      _ ≤ S₂.card * c6_cyclicEnergy B 2 M := hcs
      _ ≤ S₂.card * (C * B.card ^ 2) := Nat.mul_le_mul_left S₂.card hE2
      _ = B.card ^ 2 * (C * S₂.card) := by ring
  exact Nat.le_of_mul_le_mul_left hB2_mul (Nat.pow_pos hBpos)

lemma c12_cover_suborder_quasi_sidon (B : Finset ℕ) {r s M C : ℕ} (hM : 0 < M)
    (hr : 0 < r) (hsr : s ≤ r) (hB : ∀ x ∈ B, x < M)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B r M m)
    (hE : c6_cyclicEnergy B r M ≤ C * M) :
    c6_cyclicEnergy B s M ≤ C * B.card ^ s ∧
    B.card ^ s ≤ C * ((Fintype.piFinset fun _ : Fin s => B).image fun v => (∑ i, v i) % M).card := by
  have hM_le_pow : M ≤ B.card ^ r := c12_cyclic_cover_card_pow_ge B r M hM hcov
  have hBpos : 0 < B.card := by
    by_contra h0
    have hB0 : B.card = 0 := by omega
    rw [hB0, zero_pow (Nat.ne_of_gt hr)] at hM_le_pow
    omega
  have hEs_mul : B.card ^ (r - s) * c6_cyclicEnergy B s M ≤ B.card ^ (r - s) * (C * B.card ^ s) := by
    have hmono : B.card ^ (r - s) * c6_cyclicEnergy B s M ≤ c6_cyclicEnergy B r M := by
      have h := c12_cyclicEnergy_ge_card_pow_mul B s (r - s) M hM hB
      rwa [Nat.add_sub_of_le hsr] at h
    calc B.card ^ (r - s) * c6_cyclicEnergy B s M
        ≤ c6_cyclicEnergy B r M := hmono
      _ ≤ C * M := hE
      _ ≤ C * B.card ^ r := Nat.mul_le_mul_left C hM_le_pow
      _ = C * (B.card ^ (r - s) * B.card ^ s) := by
            rw [← pow_add, Nat.sub_add_cancel hsr]
      _ = B.card ^ (r - s) * (C * B.card ^ s) := by ring
  have hEs : c6_cyclicEnergy B s M ≤ C * B.card ^ s :=
    Nat.le_of_mul_le_mul_left hEs_mul (Nat.pow_pos hBpos)
  refine ⟨hEs, ?_⟩
  let Ss := (Fintype.piFinset fun _ : Fin s => B).image fun v => (∑ i, v i) % M
  have hSs_sub : Ss ⊆ Finset.range M := by
    intro y hy
    simp only [Ss, Finset.mem_image] at hy
    rcases hy with ⟨v, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  have hmap : ∀ v : Fin s → ℕ, (∀ i, v i ∈ B) → (∑ i, v i) % M ∈ Ss := by
    intro v hv
    simp only [Ss, Finset.mem_image, Fintype.mem_piFinset]
    exact ⟨v, hv, rfl⟩
  have hcs : B.card ^ (2 * s) ≤ Ss.card * c6_cyclicEnergy B s M :=
    c6_subset_sumset_energy_ge B B Ss s M (Finset.Subset.refl B) hSs_sub hmap
  have hBs_mul : B.card ^ s * B.card ^ s ≤ B.card ^ s * (C * Ss.card) := by
    calc B.card ^ s * B.card ^ s = B.card ^ (2 * s) := by
            rw [← pow_add, two_mul]
      _ ≤ Ss.card * c6_cyclicEnergy B s M := hcs
      _ ≤ Ss.card * (C * B.card ^ s) := Nat.mul_le_mul_left Ss.card hEs
      _ = B.card ^ s * (C * Ss.card) := by ring
  exact Nat.le_of_mul_le_mul_left hBs_mul (Nat.pow_pos hBpos)

lemma c12_cyclicEnergy_sumset_factor_ge (A P B : Finset ℕ) (r M : ℕ) (hM : 0 < M)
    (_hA : ∀ a ∈ A, a < M) (_hP : ∀ p ∈ P, p < M) (_hB : ∀ b ∈ B, b < M)
    (hmem : ∀ a ∈ A, ∀ p ∈ P, (a + p) % M ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ p₁ ∈ P, ∀ a₂ ∈ A, ∀ p₂ ∈ P,
      (a₁ + p₁) % M = (a₂ + p₂) % M → a₁ = a₂ ∧ p₁ = p₂) :
    A.card ^ r * c6_cyclicEnergy P r M ≤ c6_cyclicEnergy B r M := by
  rw [c12_cyclicEnergy_eq_card_pairs P r M hM, c12_cyclicEnergy_eq_card_pairs B r M hM]
  set FA := Fintype.piFinset fun _ : Fin r => A
  set FP := Fintype.piFinset fun _ : Fin r => P
  set FB := Fintype.piFinset fun _ : Fin r => B
  set EP := (FP ×ˢ FP).filter fun pq => (∑ i, pq.1 i) % M = (∑ i, pq.2 i) % M
  set EB := (FB ×ˢ FB).filter fun uv => (∑ i, uv.1 i) % M = (∑ i, uv.2 i) % M
  have hcard : A.card ^ r * EP.card = (FA ×ˢ EP).card := by
    rw [Finset.card_product, Fintype.card_piFinset_const]
  rw [hcard]
  refine Finset.card_le_card_of_injOn
    (fun x : (Fin r → ℕ) × ((Fin r → ℕ) × (Fin r → ℕ)) =>
      (fun i => (x.1 i + x.2.1 i) % M, fun i => (x.1 i + x.2.2 i) % M)) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, EP, EB, Finset.mem_filter,
      FA, FP, FB, Fintype.mem_piFinset] at hx ⊢
    refine ⟨⟨fun i => hmem _ (hx.1 i) _ (hx.2.1.1 i), fun i => hmem _ (hx.1 i) _ (hx.2.1.2 i)⟩, ?_⟩
    calc (∑ i, (x.1 i + x.2.1 i) % M) % M
        = (∑ i, (x.1 i + x.2.1 i)) % M := (Finset.sum_nat_mod _ _ _).symm
      _ = (∑ i, x.1 i + ∑ i, x.2.1 i) % M := by rw [Finset.sum_add_distrib]
      _ = ((∑ i, x.1 i) % M + (∑ i, x.2.1 i) % M) % M := Nat.add_mod _ _ _
      _ = ((∑ i, x.1 i) % M + (∑ i, x.2.2 i) % M) % M := by rw [hx.2.2]
      _ = (∑ i, x.1 i + ∑ i, x.2.2 i) % M := (Nat.add_mod _ _ _).symm
      _ = (∑ i, (x.1 i + x.2.2 i)) % M := by rw [Finset.sum_add_distrib]
      _ = (∑ i, (x.1 i + x.2.2 i) % M) % M := Finset.sum_nat_mod _ _ _
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, EP, Finset.mem_filter,
      FA, FP, Fintype.mem_piFinset] at hx₁ hx₂
    simp only [Prod.mk.injEq] at heq
    have ha : x₁.1 = x₂.1 := by
      funext i
      exact (hinj _ (hx₁.1 i) _ (hx₁.2.1.1 i) _ (hx₂.1 i) _ (hx₂.2.1.1 i) (congrFun heq.1 i)).1
    have hp : x₁.2.1 = x₂.2.1 := by
      funext i
      exact (hinj _ (hx₁.1 i) _ (hx₁.2.1.1 i) _ (hx₂.1 i) _ (hx₂.2.1.1 i) (congrFun heq.1 i)).2
    have hq : x₁.2.2 = x₂.2.2 := by
      funext i
      exact (hinj _ (hx₁.1 i) _ (hx₁.2.1.2 i) _ (hx₂.1 i) _ (hx₂.2.1.2 i) (congrFun heq.2 i)).2
    exact Prod.ext ha (Prod.ext hp hq)

lemma c12_parallel_ap_energy_obstruction (A B : Finset ℕ) {M L d : ℕ} (hM : 0 < M)
    (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M)
    (hmem : ∀ a ∈ A, ∀ j < L, (a + j * d) % M ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ j₁ < L, ∀ a₂ ∈ A, ∀ j₂ < L,
      (a₁ + j₁ * d) % M = (a₂ + j₂ * d) % M → a₁ = a₂ ∧ j₁ = j₂) :
    A.card ^ 3 * L ^ 5 ≤ 3 * c6_cyclicEnergy B 3 M := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp only [Finset.card_empty, zero_pow (by decide : 3 ≠ 0), zero_mul, Nat.zero_le]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [zero_pow (by decide : 5 ≠ 0), mul_zero, Nat.zero_le]
  let P : Finset ℕ := (Finset.range L).image (fun j => (j * d) % M)
  have hP_lt : ∀ p ∈ P, p < M := by
    intro p hp
    simp only [P, Finset.mem_image] at hp
    rcases hp with ⟨j, _, rfl⟩
    exact Nat.mod_lt _ hM
  have hj_inj : Set.InjOn (fun j => (j * d) % M) (Finset.range L : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    dsimp only at h
    have h1 : j₁ < L := Finset.mem_range.mp hj₁
    have h2 : j₂ < L := Finset.mem_range.mp hj₂
    have heq : (a₀ + j₁ * d) % M = (a₀ + j₂ * d) % M := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    exact (hinj a₀ ha₀ j₁ h1 a₀ ha₀ j₂ h2 heq).2
  have hP_card : P.card = L := by
    rw [Finset.card_image_of_injOn hj_inj, Finset.card_range]
  have hP_mem : ∀ a ∈ A, ∀ p ∈ P, (a + p) % M ∈ B := by
    intro a ha p hp
    simp only [P, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hmod : (a + j * d % M) % M = (a + j * d) % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    exact hmem a ha j hj
  have hP_inj : ∀ a₁ ∈ A, ∀ p₁ ∈ P, ∀ a₂ ∈ A, ∀ p₂ ∈ P,
      (a₁ + p₁) % M = (a₂ + p₂) % M → a₁ = a₂ ∧ p₁ = p₂ := by
    intro a₁ ha₁ p₁ hp₁ a₂ ha₂ p₂ hp₂ heq
    simp only [P, Finset.mem_image, Finset.mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, hj₁, rfl⟩
    rcases hp₂ with ⟨j₂, hj₂, rfl⟩
    have heq' : (a₁ + j₁ * d) % M = (a₂ + j₂ * d) % M := by
      simpa only [Nat.add_mod, Nat.mod_mod] using heq
    have h := hinj a₁ ha₁ j₁ hj₁ a₂ ha₂ j₂ hj₂ heq'
    exact ⟨h.1, by rw [h.2]⟩
  have hfac : A.card ^ 3 * c6_cyclicEnergy P 3 M ≤ c6_cyclicEnergy B 3 M :=
    c12_cyclicEnergy_sumset_factor_ge A P B 3 M hM hA hP_lt hB hP_mem hP_inj
  let S : Finset ℕ := (Finset.range (3 * L)).image (fun k => (k * d) % M)
  have hS_sub : S ⊆ Finset.range M := by
    intro y hy
    simp only [S, Finset.mem_image] at hy
    rcases hy with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  have hS_card : S.card ≤ 3 * L :=
    le_trans Finset.card_image_le (by rw [Finset.card_range])
  have hmap : ∀ v : Fin 3 → ℕ, (∀ i, v i ∈ P) → (∑ i, v i) % M ∈ S := by
    intro v hv
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
    simp only [P, Finset.mem_image, Finset.mem_range] at h0 h1 h2
    rcases h0 with ⟨j₀, hj₀, h0eq⟩
    rcases h1 with ⟨j₁, hj₁, h1eq⟩
    rcases h2 with ⟨j₂, hj₂, h2eq⟩
    simp only [S, Finset.mem_image, Finset.mem_range]
    refine ⟨j₀ + j₁ + j₂, by omega, ?_⟩
    rw [Fin.sum_univ_three, ← h0eq, ← h1eq, ← h2eq]
    calc ((j₀ + j₁ + j₂) * d) % M
        = (j₀ * d + j₁ * d + j₂ * d) % M := by congr 1; ring
      _ = ((j₀ * d + j₁ * d) % M + j₂ * d % M) % M := Nat.add_mod _ _ _
      _ = ((j₀ * d % M + j₁ * d % M) % M + j₂ * d % M % M) % M := by
            rw [Nat.add_mod (j₀ * d), Nat.mod_mod]
      _ = (j₀ * d % M + j₁ * d % M + j₂ * d % M) % M := (Nat.add_mod _ _ _).symm
  have hcs : L ^ 6 ≤ 3 * L * c6_cyclicEnergy P 3 M := by
    have h := c6_subset_sumset_energy_ge P P S 3 M (Finset.Subset.refl P) hS_sub hmap
    rw [hP_card] at h
    calc L ^ 6 = L ^ (2 * 3) := rfl
      _ ≤ S.card * c6_cyclicEnergy P 3 M := h
      _ ≤ 3 * L * c6_cyclicEnergy P 3 M := Nat.mul_le_mul_right _ hS_card
  have hL5 : L ^ 5 ≤ 3 * c6_cyclicEnergy P 3 M := by
    have hmul : L * L ^ 5 ≤ L * (3 * c6_cyclicEnergy P 3 M) := by
      calc L * L ^ 5 = L ^ 6 := by ring
        _ ≤ 3 * L * c6_cyclicEnergy P 3 M := hcs
        _ = L * (3 * c6_cyclicEnergy P 3 M) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hL
  calc A.card ^ 3 * L ^ 5
      ≤ A.card ^ 3 * (3 * c6_cyclicEnergy P 3 M) := Nat.mul_le_mul_left _ hL5
    _ = 3 * (A.card ^ 3 * c6_cyclicEnergy P 3 M) := by ring
    _ ≤ 3 * c6_cyclicEnergy B 3 M := Nat.mul_le_mul_left 3 hfac

lemma c12_parallel_ap_energy_obstruction_general (A B : Finset ℕ) {r M L d : ℕ} (hM : 0 < M)
    (hr : 0 < r) (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M)
    (hmem : ∀ a ∈ A, ∀ j < L, (a + j * d) % M ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ j₁ < L, ∀ a₂ ∈ A, ∀ j₂ < L,
      (a₁ + j₁ * d) % M = (a₂ + j₂ * d) % M → a₁ = a₂ ∧ j₁ = j₂) :
    A.card ^ r * L ^ (2 * r - 1) ≤ r * c6_cyclicEnergy B r M := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp only [Finset.card_empty, zero_pow (Nat.ne_of_gt hr), zero_mul, Nat.zero_le]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h2r : 2 * r - 1 ≠ 0 := by omega
    simp only [zero_pow h2r, mul_zero, Nat.zero_le]
  let P : Finset ℕ := (Finset.range L).image (fun j => (j * d) % M)
  have hP_lt : ∀ p ∈ P, p < M := by
    intro p hp
    simp only [P, Finset.mem_image] at hp
    rcases hp with ⟨j, _, rfl⟩
    exact Nat.mod_lt _ hM
  have hj_inj : Set.InjOn (fun j => (j * d) % M) (Finset.range L : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    dsimp only at h
    have h1 : j₁ < L := Finset.mem_range.mp hj₁
    have h2 : j₂ < L := Finset.mem_range.mp hj₂
    have heq : (a₀ + j₁ * d) % M = (a₀ + j₂ * d) % M := by
      rw [Nat.add_mod, h, ← Nat.add_mod]
    exact (hinj a₀ ha₀ j₁ h1 a₀ ha₀ j₂ h2 heq).2
  have hP_card : P.card = L := by
    rw [Finset.card_image_of_injOn hj_inj, Finset.card_range]
  have hP_mem : ∀ a ∈ A, ∀ p ∈ P, (a + p) % M ∈ B := by
    intro a ha p hp
    simp only [P, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hmod : (a + j * d % M) % M = (a + j * d) % M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    exact hmem a ha j hj
  have hP_inj : ∀ a₁ ∈ A, ∀ p₁ ∈ P, ∀ a₂ ∈ A, ∀ p₂ ∈ P,
      (a₁ + p₁) % M = (a₂ + p₂) % M → a₁ = a₂ ∧ p₁ = p₂ := by
    intro a₁ ha₁ p₁ hp₁ a₂ ha₂ p₂ hp₂ heq
    simp only [P, Finset.mem_image, Finset.mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, hj₁, rfl⟩
    rcases hp₂ with ⟨j₂, hj₂, rfl⟩
    have heq' : (a₁ + j₁ * d) % M = (a₂ + j₂ * d) % M := by
      simpa only [Nat.add_mod, Nat.mod_mod] using heq
    have h := hinj a₁ ha₁ j₁ hj₁ a₂ ha₂ j₂ hj₂ heq'
    exact ⟨h.1, by rw [h.2]⟩
  have hfac : A.card ^ r * c6_cyclicEnergy P r M ≤ c6_cyclicEnergy B r M :=
    c12_cyclicEnergy_sumset_factor_ge A P B r M hM hA hP_lt hB hP_mem hP_inj
  let S : Finset ℕ := (Finset.range (r * L)).image (fun k => (k * d) % M)
  have hS_sub : S ⊆ Finset.range M := by
    intro y hy
    simp only [S, Finset.mem_image] at hy
    rcases hy with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  have hS_card : S.card ≤ r * L :=
    le_trans Finset.card_image_le (by rw [Finset.card_range])
  have hmap : ∀ v : Fin r → ℕ, (∀ i, v i ∈ P) → (∑ i, v i) % M ∈ S := by
    intro v hv
    have hex : ∀ i : Fin r, ∃ j < L, (j * d) % M = v i := by
      intro i
      have hi := hv i
      simp only [P, Finset.mem_image, Finset.mem_range] at hi
      exact hi
    choose j hj_lt hj_eq using hex
    simp only [S, Finset.mem_image, Finset.mem_range]
    refine ⟨∑ i, j i, ?_, ?_⟩
    · calc ∑ i : Fin r, j i
          < ∑ _i : Fin r, L := by
            refine Finset.sum_lt_sum_of_nonempty ?_ (fun i _ => hj_lt i)
            exact ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        _ = r * L := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · rw [Finset.sum_mul, Finset.sum_nat_mod]
      have hcongr : ∑ i : Fin r, j i * d % M = ∑ i : Fin r, v i :=
        Finset.sum_congr rfl fun i _ => hj_eq i
      rw [hcongr]
  have hcs : L ^ (2 * r) ≤ r * L * c6_cyclicEnergy P r M := by
    have h := c6_subset_sumset_energy_ge P P S r M (Finset.Subset.refl P) hS_sub hmap
    rw [hP_card] at h
    exact le_trans h (Nat.mul_le_mul_right _ hS_card)
  have hLr : L ^ (2 * r - 1) ≤ r * c6_cyclicEnergy P r M := by
    have hmul : L * L ^ (2 * r - 1) ≤ L * (r * c6_cyclicEnergy P r M) := by
      calc L * L ^ (2 * r - 1)
          = L ^ (2 * r) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * r)]
        _ ≤ r * L * c6_cyclicEnergy P r M := hcs
        _ = L * (r * c6_cyclicEnergy P r M) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hL
  calc A.card ^ r * L ^ (2 * r - 1)
      ≤ A.card ^ r * (r * c6_cyclicEnergy P r M) := Nat.mul_le_mul_left _ hLr
    _ = r * (A.card ^ r * c6_cyclicEnergy P r M) := by ring
    _ ≤ r * c6_cyclicEnergy B r M := Nat.mul_le_mul_left r hfac

lemma c12_parallel_ap_tiling_cover_obstruction (A B : Finset ℕ) {M L d : ℕ} (hM : 0 < M)
    (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M)
    (hmem : ∀ a ∈ A, ∀ j < L, (a + j * d) % M ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ j₁ < L, ∀ a₂ ∈ A, ∀ j₂ < L,
      (a₁ + j₁ * d) % M = (a₂ + j₂ * d) % M → a₁ = a₂ ∧ j₁ = j₂)
    (htile : ∀ b ∈ B, ∃ a ∈ A, ∃ j < L, (a + j * d) % M = b)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B 3 M m) :
    M * L ^ 2 ≤ 3 * c6_cyclicEnergy B 3 M := by
  have hB_le : B.card ≤ A.card * L := by
    have hsub : B ⊆ (A ×ˢ Finset.range L).image (fun p => (p.1 + p.2 * d) % M) := by
      intro b hb
      rcases htile b hb with ⟨a, ha, j, hj, rfl⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨(a, j), ⟨ha, hj⟩, rfl⟩
    calc B.card ≤ ((A ×ˢ Finset.range L).image (fun p => (p.1 + p.2 * d) % M)).card :=
          Finset.card_le_card hsub
      _ ≤ (A ×ˢ Finset.range L).card := Finset.card_image_le
      _ = A.card * L := by rw [Finset.card_product, Finset.card_range]
  have hM_le : M ≤ B.card ^ 3 := c12_cyclic_cover_card_pow_ge B 3 M hM hcov
  have hobs : A.card ^ 3 * L ^ 5 ≤ 3 * c6_cyclicEnergy B 3 M :=
    c12_parallel_ap_energy_obstruction A B hM hA hB hmem hinj
  calc M * L ^ 2
      ≤ B.card ^ 3 * L ^ 2 := Nat.mul_le_mul_right _ hM_le
    _ ≤ (A.card * L) ^ 3 * L ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB_le 3)
    _ = A.card ^ 3 * L ^ 5 := by ring
    _ ≤ 3 * c6_cyclicEnergy B 3 M := hobs

lemma c12_parallel_ap_tiling_cover_obstruction_general (A B : Finset ℕ) {r M L d : ℕ}
    (hM : 0 < M) (hr : 0 < r) (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M)
    (hmem : ∀ a ∈ A, ∀ j < L, (a + j * d) % M ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ j₁ < L, ∀ a₂ ∈ A, ∀ j₂ < L,
      (a₁ + j₁ * d) % M = (a₂ + j₂ * d) % M → a₁ = a₂ ∧ j₁ = j₂)
    (htile : ∀ b ∈ B, ∃ a ∈ A, ∃ j < L, (a + j * d) % M = b)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B r M m) :
    M * L ^ (r - 1) ≤ r * c6_cyclicEnergy B r M := by
  have hB_le : B.card ≤ A.card * L := by
    have hsub : B ⊆ (A ×ˢ Finset.range L).image (fun p => (p.1 + p.2 * d) % M) := by
      intro b hb
      rcases htile b hb with ⟨a, ha, j, hj, rfl⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨(a, j), ⟨ha, hj⟩, rfl⟩
    calc B.card ≤ ((A ×ˢ Finset.range L).image (fun p => (p.1 + p.2 * d) % M)).card :=
          Finset.card_le_card hsub
      _ ≤ (A ×ˢ Finset.range L).card := Finset.card_image_le
      _ = A.card * L := by rw [Finset.card_product, Finset.card_range]
  have hM_le : M ≤ B.card ^ r := c12_cyclic_cover_card_pow_ge B r M hM hcov
  have hobs : A.card ^ r * L ^ (2 * r - 1) ≤ r * c6_cyclicEnergy B r M :=
    c12_parallel_ap_energy_obstruction_general A B hM hr hA hB hmem hinj
  calc M * L ^ (r - 1)
      ≤ B.card ^ r * L ^ (r - 1) := Nat.mul_le_mul_right _ hM_le
    _ ≤ (A.card * L) ^ r * L ^ (r - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB_le r)
    _ = A.card ^ r * (L ^ r * L ^ (r - 1)) := by rw [mul_pow, mul_assoc]
    _ = A.card ^ r * L ^ (2 * r - 1) := by
          rw [← pow_add, show r + (r - 1) = 2 * r - 1 by omega]
    _ ≤ r * c6_cyclicEnergy B r M := hobs

lemma c13_probe_poly_prime {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) :
    Prime (Polynomial.cyclotomic (p ^ r) ℤ) := by
  exact (Polynomial.cyclotomic.irreducible (pow_pos hp.pos r)).prime

lemma c13_nat_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have h : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact_mod_cast h

def c13_cyclicDiffRep (B : Finset ℕ) (M g : ℕ) : ℕ :=
  ((B ×ˢ B).filter fun p => (p.1 + M - p.2) % M = g).card

def c13_cyclicDiffEnergy (B : Finset ℕ) (M : ℕ) : ℕ :=
  ∑ g ∈ Finset.range M, (c13_cyclicDiffRep B M g) ^ 2

lemma c13_mod_sub_eq_iff_add_eq {M a b c d : ℕ}
    (ha : a < M) (hb : b < M) (hc : c < M) (hd : d < M) :
    (a + M - b) % M = (c + M - d) % M ↔ (a + d) % M = (c + b) % M := by
  have h1 : (a + M - b) % M = if b ≤ a then a - b else a + M - b := by
    split_ifs with h
    · have hsub : a + M - b = (a - b) + M := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have h2 : (c + M - d) % M = if d ≤ c then c - d else c + M - d := by
    split_ifs with h
    · have hsub : c + M - d = (c - d) + M := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have h3 : (a + d) % M = if a + d < M then a + d else a + d - M := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h4 : (c + b) % M = if c + b < M then c + b else c + b - M := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]
  split_ifs <;> omega

lemma c13_cyclicRep2_eq_prod_card (B : Finset ℕ) (M m : ℕ) :
    c6_cyclicRep B 2 M m = ((B ×ˢ B).filter fun p => (p.1 + p.2) % M = m).card := by
  unfold c6_cyclicRep
  refine Finset.card_bij (fun v _ => (v 0, v 1)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product] at hv ⊢
    refine ⟨⟨hv.1 0, hv.1 1⟩, ?_⟩
    simpa only [Fin.sum_univ_two] using hv.2
  · intro v₁ _ v₂ _ h
    have h0 : v₁ 0 = v₂ 0 := congrArg Prod.fst h
    have h1 : v₁ 1 = v₂ 1 := congrArg Prod.snd h
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨fun i => if i = 0 then p.1 else p.2, ?_, by simp⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hp.1.1
      · exact hp.1.2
    · simpa [Fin.sum_univ_two] using hp.2

lemma c13_cyclicEnergy2_eq_card_pairs (B : Finset ℕ) {M : ℕ} (hM : 0 < M) :
    c6_cyclicEnergy B 2 M =
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun pq =>
        (pq.1.1 + pq.1.2) % M = (pq.2.1 + pq.2.2) % M).card := by
  unfold c6_cyclicEnergy
  have hsum : ∀ m ∈ Finset.range M,
      (c6_cyclicRep B 2 M m) ^ 2 =
        (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun pq =>
          (pq.1.1 + pq.1.2) % M = m ∧ (pq.2.1 + pq.2.2) % M = m).card := by
    intro m _
    rw [c13_cyclicRep2_eq_prod_card, sq, ← Finset.card_product]
    congr 1
    ext pq
    simp only [Finset.mem_product, Finset.mem_filter]
    tauto
  rw [Finset.sum_congr rfl hsum, ← Finset.card_biUnion]
  · congr 1
    ext pq
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨m, _, hmem, h1, h2⟩
      exact ⟨hmem, h1.trans h2.symm⟩
    · rintro ⟨hmem, heq⟩
      exact ⟨(pq.1.1 + pq.1.2) % M, Nat.mod_lt _ hM, hmem, rfl, heq.symm⟩
  · intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)

lemma c13_cyclicDiffEnergy_eq_card_pairs (B : Finset ℕ) {M : ℕ} (hM : 0 < M) :
    c13_cyclicDiffEnergy B M =
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun pq =>
        (pq.1.1 + M - pq.1.2) % M = (pq.2.1 + M - pq.2.2) % M).card := by
  unfold c13_cyclicDiffEnergy c13_cyclicDiffRep
  have hsum : ∀ g ∈ Finset.range M,
      (((B ×ˢ B).filter fun p => (p.1 + M - p.2) % M = g).card) ^ 2 =
        (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun pq =>
          (pq.1.1 + M - pq.1.2) % M = g ∧ (pq.2.1 + M - pq.2.2) % M = g).card := by
    intro g _
    rw [sq, ← Finset.card_product]
    congr 1
    ext pq
    simp only [Finset.mem_product, Finset.mem_filter]
    tauto
  rw [Finset.sum_congr rfl hsum, ← Finset.card_biUnion]
  · congr 1
    ext pq
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨g, _, hmem, h1, h2⟩
      exact ⟨hmem, h1.trans h2.symm⟩
    · rintro ⟨hmem, heq⟩
      exact ⟨(pq.1.1 + M - pq.1.2) % M, Nat.mod_lt _ hM, hmem, rfl, heq.symm⟩
  · intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)

lemma c13_cyclicEnergy2_eq_diffEnergy (B : Finset ℕ) {M : ℕ} (hM : 0 < M)
    (hB : ∀ x ∈ B, x < M) :
    c13_cyclicDiffEnergy B M = c6_cyclicEnergy B 2 M := by
  rw [c13_cyclicDiffEnergy_eq_card_pairs B hM, c13_cyclicEnergy2_eq_card_pairs B hM]
  refine Finset.card_bij (fun pq _ => ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2))) ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
    rcases hpq with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hmod⟩
    refine ⟨⟨⟨ha, hd⟩, ⟨hc, hb⟩⟩, ?_⟩
    exact (c13_mod_sub_eq_iff_add_eq (hB _ ha) (hB _ hb) (hB _ hc) (hB _ hd)).mp hmod
  · intro pq₁ _ pq₂ _ h
    rcases pq₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases pq₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hpq
    rcases hpq with ⟨⟨⟨ha, hd⟩, ⟨hc, hb⟩⟩, hmod⟩
    refine ⟨((pq.1.1, pq.2.2), (pq.2.1, pq.1.2)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩
    exact (c13_mod_sub_eq_iff_add_eq (hB _ ha) (hB _ hb) (hB _ hc) (hB _ hd)).mpr hmod

lemma c13_mod_sub_dvd_iff {M d a b : ℕ} (hd : 0 < d) (hdvd : d ∣ M) (hb : b ≤ M) :
    ((a + M - b) % M) % d = 0 ↔ a % d = b % d := by
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have hM0 : M % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hsum : ((a + M - b) % d + b % d) % d = a % d := by
    rw [← Nat.add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod, hM0, add_zero, Nat.mod_mod]
  have hr1 : (a + M - b) % d < d := Nat.mod_lt _ hd
  have hr2 : b % d < d := Nat.mod_lt _ hd
  constructor
  · intro h0
    rw [h0, zero_add, Nat.mod_eq_of_lt hr2] at hsum
    exact hsum.symm
  · intro heq
    rw [heq] at hsum
    by_contra hne
    have hpos : 0 < (a + M - b) % d := Nat.pos_of_ne_zero hne
    by_cases hlt : (a + M - b) % d + b % d < d
    · rw [Nat.mod_eq_of_lt hlt] at hsum
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum
      omega

lemma c13_coset_fiber_sq_sum_le_energy2 (B : Finset ℕ) {M d : ℕ}
    (hd : 0 < d) (hdvd : d ∣ M) (hB : ∀ x ∈ B, x < M) :
    (∑ u ∈ Finset.range d, (B.filter fun b => b % d = u).card ^ 2) ^ 2 ≤
      (M / d) * c6_cyclicEnergy B 2 M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hBe : B = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero x (hB x hx)
    simp [hBe]
  · let H : Finset ℕ := (Finset.range (M / d)).image (· * d)
    have hHcard : H.card = M / d := by
      dsimp only [H]
      rw [Finset.card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_right hd hxy),
        Finset.card_range]
    have hHsub : H ⊆ Finset.range M := by
      intro g hg
      simp only [H, Finset.mem_image, Finset.mem_range] at hg ⊢
      rcases hg with ⟨k, hk, rfl⟩
      calc k * d < (M / d) * d := Nat.mul_lt_mul_of_pos_right hk hd
        _ = M := Nat.div_mul_cancel hdvd
    have hHmem : ∀ g < M, g ∈ H ↔ g % d = 0 := by
      intro g hg
      simp only [H, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, _, rfl⟩
        exact Nat.mul_mod_left k d
      · intro h0
        refine ⟨g / d, ?_, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)⟩
        have hmul : (g / d) * d < (M / d) * d := by
          rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0), Nat.div_mul_cancel hdvd]
          exact hg
        exact Nat.lt_of_mul_lt_mul_right hmul
    have hsum_eq : ∑ u ∈ Finset.range d, (B.filter fun b => b % d = u).card ^ 2 =
        ∑ g ∈ H, c13_cyclicDiffRep B M g := by
      have hL : ∑ u ∈ Finset.range d, (B.filter fun b => b % d = u).card ^ 2 =
          ((B ×ˢ B).filter fun p => p.1 % d = p.2 % d).card := by
        have hterm : ∀ u ∈ Finset.range d,
            (B.filter fun b => b % d = u).card ^ 2 =
              ((B ×ˢ B).filter fun p => p.1 % d = u ∧ p.2 % d = u).card := by
          intro u _
          rw [sq, ← Finset.card_product]
          congr 1
          ext p
          simp only [Finset.mem_product, Finset.mem_filter]
          tauto
        rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨u, _, hmem, h1, h2⟩
            exact ⟨hmem, h1.trans h2.symm⟩
          · rintro ⟨hmem, heq⟩
            exact ⟨p.1 % d, Nat.mod_lt _ hd, hmem, rfl, heq.symm⟩
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.1.symm.trans h2.2.1)
      have hR : ∑ g ∈ H, c13_cyclicDiffRep B M g =
          ((B ×ˢ B).filter fun p => (p.1 + M - p.2) % M ∈ H).card := by
        unfold c13_cyclicDiffRep
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨g, hgH, hmem, hEq⟩
            exact ⟨hmem, hEq ▸ hgH⟩
          · rintro ⟨hmem, hIn⟩
            exact ⟨(p.1 + M - p.2) % M, hIn, hmem, rfl⟩
        · intro g₁ _ g₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      rw [hL, hR]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨ha, hb⟩, hmod⟩
        refine ⟨⟨ha, hb⟩, ?_⟩
        rw [hHmem _ (Nat.mod_lt _ hM)]
        exact (c13_mod_sub_dvd_iff hd hdvd (le_of_lt (hB _ hb))).mpr hmod
      · rintro ⟨⟨ha, hb⟩, hIn⟩
        refine ⟨⟨ha, hb⟩, ?_⟩
        rw [hHmem _ (Nat.mod_lt _ hM)] at hIn
        exact (c13_mod_sub_dvd_iff hd hdvd (le_of_lt (hB _ hb))).mp hIn
    rw [hsum_eq]
    calc
      (∑ g ∈ H, c13_cyclicDiffRep B M g) ^ 2
          ≤ H.card * ∑ g ∈ H, (c13_cyclicDiffRep B M g) ^ 2 :=
            c13_nat_sq_sum_le_card_mul_sum_sq H (c13_cyclicDiffRep B M)
      _ = (M / d) * ∑ g ∈ H, (c13_cyclicDiffRep B M g) ^ 2 := by rw [hHcard]
      _ ≤ (M / d) * c13_cyclicDiffEnergy B M := by
            apply Nat.mul_le_mul_left
            exact Finset.sum_le_sum_of_subset hHsub
      _ = (M / d) * c6_cyclicEnergy B 2 M := by
            rw [c13_cyclicEnergy2_eq_diffEnergy B hM hB]

lemma c13_cover_coset_dispersion (B : Finset ℕ) {r M d C : ℕ}
    (hM : 0 < M) (hr : 2 ≤ r) (hd : 0 < d) (hdvd : d ∣ M)
    (hB : ∀ x ∈ B, x < M) (hcov : ∀ m < M, 0 < c6_cyclicRep B r M m)
    (hE : c6_cyclicEnergy B r M ≤ C * M) :
    d * B.card ^ 2 ≤ C * M * (B.image (· % d)).card ^ 2 := by
  have hBpos : 0 < B.card := by
    have hpow := c12_cyclic_cover_card_pow_ge B r M hM hcov
    by_contra h0
    have hcz : B.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hcz, zero_pow (by omega)] at hpow
    omega
  have hE2 : c6_cyclicEnergy B 2 M ≤ C * B.card ^ 2 :=
    (c12_cover_suborder_quasi_sidon B hM (by omega) hr hB hcov hE).1
  let I : Finset ℕ := B.image (· % d)
  let S : ℕ := ∑ u ∈ Finset.range d, (B.filter fun b => b % d = u).card ^ 2
  have hIsub : I ⊆ Finset.range d := by
    intro u hu
    simp only [I, Finset.mem_image, Finset.mem_range] at hu ⊢
    rcases hu with ⟨b, _, rfl⟩
    exact Nat.mod_lt b hd
  have hSeq : S = ∑ u ∈ I, (B.filter fun b => b % d = u).card ^ 2 := by
    dsimp only [S]
    symm
    refine Finset.sum_subset hIsub ?_
    intro u _ huI
    have hemp : B.filter (fun b => b % d = u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro b hb hmod
      exact huI (Finset.mem_image.mpr ⟨b, hb, hmod⟩)
    simp [hemp]
  have hBsum : ∑ u ∈ I, (B.filter fun b => b % d = u).card = B.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext b
      simp only [I, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hb, _⟩
        exact hb
      · intro hb
        exact ⟨b % d, ⟨b, hb, rfl⟩, hb, rfl⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hCS : B.card ^ 2 ≤ I.card * S := by
    rw [hSeq, ← hBsum]
    exact c13_nat_sq_sum_le_card_mul_sum_sq I (fun u => (B.filter fun b => b % d = u).card)
  have hS2 : S ^ 2 ≤ (M / d) * c6_cyclicEnergy B 2 M :=
    c13_coset_fiber_sq_sum_le_energy2 B hd hdvd hB
  have hdS2 : d * S ^ 2 ≤ C * M * B.card ^ 2 := by
    calc
      d * S ^ 2 ≤ d * ((M / d) * c6_cyclicEnergy B 2 M) := Nat.mul_le_mul_left d hS2
      _ = (d * (M / d)) * c6_cyclicEnergy B 2 M := by ring
      _ = M * c6_cyclicEnergy B 2 M := by rw [Nat.mul_div_cancel' hdvd]
      _ ≤ M * (C * B.card ^ 2) := Nat.mul_le_mul_left M hE2
      _ = C * M * B.card ^ 2 := by ring
  have hmul : (d * B.card ^ 2) * B.card ^ 2 ≤ (C * M * I.card ^ 2) * B.card ^ 2 := by
    calc
      (d * B.card ^ 2) * B.card ^ 2 = d * (B.card ^ 2) ^ 2 := by ring
      _ ≤ d * (I.card * S) ^ 2 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hCS 2)
      _ = I.card ^ 2 * (d * S ^ 2) := by ring
      _ ≤ I.card ^ 2 * (C * M * B.card ^ 2) := Nat.mul_le_mul_left _ hdS2
      _ = (C * M * I.card ^ 2) * B.card ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hBpos 2)

lemma c13_pair_image_card_mul_energy_ge (B : Finset ℕ) {M : ℕ} (f : ℕ × ℕ → ℕ)
    (hf : ∀ p ∈ B ×ˢ B, f p < M) :
    (B.card ^ 2) ^ 2 ≤
      ((B ×ˢ B).image f).card *
        ∑ m ∈ Finset.range M, ((B ×ˢ B).filter fun p => f p = m).card ^ 2 := by
  let S := (B ×ˢ B).image f
  have hSsub : S ⊆ Finset.range M := by
    intro m hm
    simp only [S, Finset.mem_image, Finset.mem_range] at hm ⊢
    rcases hm with ⟨p, hp, rfl⟩
    exact hf p hp
  have hsum : ∑ m ∈ S, ((B ×ˢ B).filter fun p => f p = m).card = B.card ^ 2 := by
    rw [← Finset.card_biUnion]
    · have hEq : S.biUnion (fun m => (B ×ˢ B).filter fun p => f p = m) = B ×ˢ B := by
        ext p
        simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hp, _⟩
          exact hp
        · intro hp
          exact ⟨f p, ⟨p, hp, rfl⟩, hp, rfl⟩
      rw [hEq, Finset.card_product, sq]
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  calc
    (B.card ^ 2) ^ 2 = (∑ m ∈ S, ((B ×ˢ B).filter fun p => f p = m).card) ^ 2 := by rw [hsum]
    _ ≤ S.card * ∑ m ∈ S, ((B ×ˢ B).filter fun p => f p = m).card ^ 2 :=
          c13_nat_sq_sum_le_card_mul_sum_sq S _
    _ ≤ S.card * ∑ m ∈ Finset.range M, ((B ×ˢ B).filter fun p => f p = m).card ^ 2 :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hSsub)

lemma c13_cover_sumset_diffset_expansion (B : Finset ℕ) {r M C : ℕ}
    (hM : 0 < M) (hr : 2 ≤ r) (hB : ∀ x ∈ B, x < M)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B r M m)
    (hE : c6_cyclicEnergy B r M ≤ C * M) :
    B.card ^ 2 ≤ C * ((B ×ˢ B).image fun p => (p.1 + p.2) % M).card ∧
    B.card ^ 2 ≤ C * ((B ×ˢ B).image fun p => (p.1 + M - p.2) % M).card := by
  have hBpos : 0 < B.card := by
    have hpow := c12_cyclic_cover_card_pow_ge B r M hM hcov
    by_contra h0
    have hcz : B.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hcz, zero_pow (by omega)] at hpow
    omega
  have hE2 : c6_cyclicEnergy B 2 M ≤ C * B.card ^ 2 :=
    (c12_cover_suborder_quasi_sidon B hM (by omega) hr hB hcov hE).1
  constructor
  · have h1 := c13_pair_image_card_mul_energy_ge B (fun p => (p.1 + p.2) % M)
      (fun p _ => Nat.mod_lt _ hM)
    have hEq : (∑ m ∈ Finset.range M, ((B ×ˢ B).filter fun p => (p.1 + p.2) % M = m).card ^ 2) =
        c6_cyclicEnergy B 2 M := by
      unfold c6_cyclicEnergy
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [c13_cyclicRep2_eq_prod_card]
    rw [hEq] at h1
    have hmul : B.card ^ 2 * B.card ^ 2 ≤
        (C * ((B ×ˢ B).image fun p => (p.1 + p.2) % M).card) * B.card ^ 2 := by
      calc
        B.card ^ 2 * B.card ^ 2 = (B.card ^ 2) ^ 2 := by ring
        _ ≤ ((B ×ˢ B).image fun p => (p.1 + p.2) % M).card * c6_cyclicEnergy B 2 M := h1
        _ ≤ ((B ×ˢ B).image fun p => (p.1 + p.2) % M).card * (C * B.card ^ 2) :=
              Nat.mul_le_mul_left _ hE2
        _ = (C * ((B ×ˢ B).image fun p => (p.1 + p.2) % M).card) * B.card ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos hBpos 2)
  · have h2 := c13_pair_image_card_mul_energy_ge B (fun p => (p.1 + M - p.2) % M)
      (fun p _ => Nat.mod_lt _ hM)
    have hEq : (∑ m ∈ Finset.range M, ((B ×ˢ B).filter fun p => (p.1 + M - p.2) % M = m).card ^ 2) =
        c6_cyclicEnergy B 2 M := by
      rw [← c13_cyclicEnergy2_eq_diffEnergy B hM hB]
      rfl
    rw [hEq] at h2
    have hmul : B.card ^ 2 * B.card ^ 2 ≤
        (C * ((B ×ˢ B).image fun p => (p.1 + M - p.2) % M).card) * B.card ^ 2 := by
      calc
        B.card ^ 2 * B.card ^ 2 = (B.card ^ 2) ^ 2 := by ring
        _ ≤ ((B ×ˢ B).image fun p => (p.1 + M - p.2) % M).card * c6_cyclicEnergy B 2 M := h2
        _ ≤ ((B ×ˢ B).image fun p => (p.1 + M - p.2) % M).card * (C * B.card ^ 2) :=
              Nat.mul_le_mul_left _ hE2
        _ = (C * ((B ×ˢ B).image fun p => (p.1 + M - p.2) % M).card) * B.card ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos hBpos 2)

lemma c13_cyclotomic_prime_pow_eq_sum {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) :
    Polynomial.cyclotomic (p ^ r) ℤ =
      ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (j * p ^ (r - 1)) := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) hp (n := r - 1)
  have hpow : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rw [hpow] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm]

lemma c13_cyclotomic_dvd_X_pow_sub_one {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) :
    Polynomial.cyclotomic (p ^ r) ℤ ∣ (Polynomial.X : Polynomial ℤ) ^ (p ^ r) - 1 := by
  rw [c13_cyclotomic_prime_pow_eq_sum hp hr]
  refine ⟨(Polynomial.X : Polynomial ℤ) ^ (p ^ (r - 1)) - 1, ?_⟩
  have hgeom := geom_sum_mul ((Polynomial.X : Polynomial ℤ) ^ (p ^ (r - 1))) p
  have hsum : ∑ j ∈ Finset.range p, ((Polynomial.X : Polynomial ℤ) ^ (p ^ (r - 1))) ^ j =
      ∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (j * p ^ (r - 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hsum] at hgeom
  have hpow : ((Polynomial.X : Polynomial ℤ) ^ (p ^ (r - 1))) ^ p =
      (Polynomial.X : Polynomial ℤ) ^ (p ^ r) := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr]
  rw [hpow] at hgeom
  exact hgeom.symm

lemma c13_X_pow_sub_one_dvd_X_pow_sub_mod (M n : ℕ) :
    ((Polynomial.X : Polynomial ℤ) ^ M - 1) ∣
      ((Polynomial.X : Polynomial ℤ) ^ n - (Polynomial.X : Polynomial ℤ) ^ (n % M)) := by
  have h1 : (Polynomial.X : Polynomial ℤ) ^ n =
      (Polynomial.X : Polynomial ℤ) ^ (n % M) * ((Polynomial.X : Polynomial ℤ) ^ M) ^ (n / M) := by
    have hdiv : n = n % M + M * (n / M) := by
      have := Nat.div_add_mod n M
      omega
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul]
  rw [h1]
  have hfac : (Polynomial.X : Polynomial ℤ) ^ (n % M) * ((Polynomial.X : Polynomial ℤ) ^ M) ^ (n / M) -
      (Polynomial.X : Polynomial ℤ) ^ (n % M) =
      (Polynomial.X : Polynomial ℤ) ^ (n % M) *
        (((Polynomial.X : Polynomial ℤ) ^ M) ^ (n / M) - 1) := by ring
  rw [hfac]
  have hdvd : (Polynomial.X : Polynomial ℤ) ^ M - 1 ∣
      ((Polynomial.X : Polynomial ℤ) ^ M) ^ (n / M) - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial ℤ) ^ M) 1 (n / M)
  exact dvd_mul_of_dvd_right hdvd _

lemma c13_cyclotomic_dvd_geom_sum {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) :
    Polynomial.cyclotomic (p ^ r) ℤ ∣
      ∑ m ∈ Finset.range (p ^ r), (Polynomial.X : Polynomial ℤ) ^ m := by
  rw [c13_cyclotomic_prime_pow_eq_sum hp hr]
  set q := p ^ (r - 1)
  have hq : 0 < q := pow_pos hp.pos (r - 1)
  have hM : p ^ r = q * p := by
    dsimp only [q]
    rw [← pow_succ, Nat.sub_add_cancel hr]
  refine ⟨∑ u ∈ Finset.range q, (Polynomial.X : Polynomial ℤ) ^ u, ?_⟩
  rw [mul_comm, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun x : ℕ × ℕ => x.1 + x.2 * q) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    rw [hM]
    calc x.1 + x.2 * q < q + x.2 * q := Nat.add_lt_add_right hx.1 _
      _ = (x.2 + 1) * q := by ring
      _ ≤ p * q := Nat.mul_le_mul_right q hx.2
      _ = q * p := by ring
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
    dsimp only at hxy
    have h1 : x.1 = y.1 := by
      have hmod := congrArg (· % q) hxy
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
      exact hmod
    have h2 : x.2 = y.2 := by
      have hmul : x.2 * q = y.2 * q := by omega
      exact Nat.eq_of_mul_eq_mul_right hq hmul
    exact Prod.ext h1 h2
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range] at hm
    refine ⟨(m % q, m / q), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      refine ⟨Nat.mod_lt m hq, ?_⟩
      have : (m / q) * q < p * q := by
        calc (m / q) * q ≤ m := Nat.div_mul_le_self m q
          _ < q * p := hM ▸ hm
          _ = p * q := by ring
      exact Nat.lt_of_mul_lt_mul_right this
    · dsimp only
      have hdiv := Nat.div_add_mod m q
      linarith
  · intro x _
    rfl

lemma c13_cyclotomic_prime_pow_natDegree {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) :
    (Polynomial.cyclotomic (p ^ r) ℤ).natDegree = (p - 1) * p ^ (r - 1) := by
  have htot := Polynomial.natDegree_cyclotomic (p ^ r) ℤ
  rw [htot, Nat.totient_prime_pow hp hr]
  ring

lemma c13_coeff_mul_cyclotomic_prime_pow {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r)
    (Q : Polynomial ℤ) (hQ : Q.natDegree < p ^ (r - 1))
    {u j : ℕ} (hu : u < p ^ (r - 1)) (hj : j < p) :
    (Q * Polynomial.cyclotomic (p ^ r) ℤ).coeff (u + j * p ^ (r - 1)) = Q.coeff u := by
  rw [c13_cyclotomic_prime_pow_eq_sum hp hr, Finset.mul_sum, Polynomial.finsetSum_coeff]
  set q := p ^ (r - 1)
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_mul_X_pow]
  · intro t ht htj
    rw [Finset.mem_range] at ht
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hle
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have htlt : t < j := by
        by_contra hge
        have hjlt : j + 1 ≤ t := by omega
        have : u + j * q < t * q := by
          calc u + j * q < q + j * q := Nat.add_lt_add_right hu _
            _ = (j + 1) * q := by ring
            _ ≤ t * q := Nat.mul_le_mul_right q hjlt
        omega
      have hge_q : q ≤ u + j * q - t * q := by
        have : (t + 1) * q ≤ j * q := Nat.mul_le_mul_right q htlt
        have : t * q + q ≤ j * q := by linarith
        omega
      exact lt_of_lt_of_le hQ hge_q
    · rfl
  · intro hj'
    exact absurd (Finset.mem_range.mpr hj) hj'

lemma c13_prime_pow_factorization_obstruction {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r)
    (Bs : Fin r → Finset ℕ) (hBs : ∀ i, ∀ b ∈ Bs i, b < p ^ r)
    (hfact : ∀ m < p ^ r,
      ((Fintype.piFinset Bs).filter fun v => (∑ i, v i) % p ^ r = m).card = 1) :
    p ^ (2 * r - 1) ≤ r * c6_cyclicEnergy (Finset.univ.biUnion Bs) r (p ^ r) := by
  let M := p ^ r
  let q := p ^ (r - 1)
  have hM : 0 < M := pow_pos hp.pos r
  have hq : 0 < q := pow_pos hp.pos (r - 1)
  have hMq : M = q * p := by
    dsimp only [M, q]
    rw [← pow_succ, Nat.sub_add_cancel hr]
  let P : Fin r → Polynomial ℤ := fun i => ∑ b ∈ Bs i, (Polynomial.X : Polynomial ℤ) ^ b
  let Φ : Polynomial ℤ := Polynomial.cyclotomic M ℤ
  have hΦ_dvd_prod : Φ ∣ ∏ i : Fin r, P i := by
    have hprod_eq : ∏ i : Fin r, P i =
        ∑ v ∈ Fintype.piFinset Bs, (Polynomial.X : Polynomial ℤ) ^ (∑ i : Fin r, v i) := by
      dsimp only [P]
      rw [Finset.prod_sum]
      refine Finset.sum_nbij (fun f => fun i => f i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_pi, Fintype.mem_piFinset] at hf ⊢
        intro i
        exact hf i (Finset.mem_univ i)
      · intro f _ g _ hfg
        funext i hi
        exact congrFun hfg i
      · intro v hv
        refine ⟨fun i _ => v i, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_pi, Fintype.mem_piFinset] at hv ⊢
        intro i _
        exact hv i
      · intro f _
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        exact Finset.sum_attach Finset.univ (fun i => f i (Finset.mem_univ i))
    have hgeom_eq : ∑ m ∈ Finset.range M, (Polynomial.X : Polynomial ℤ) ^ m =
        ∑ v ∈ Fintype.piFinset Bs, (Polynomial.X : Polynomial ℤ) ^ ((∑ i : Fin r, v i) % M) := by
      have hpart : ∑ v ∈ Fintype.piFinset Bs,
            (Polynomial.X : Polynomial ℤ) ^ ((∑ i : Fin r, v i) % M) =
          ∑ m ∈ Finset.range M,
            ∑ v ∈ (Fintype.piFinset Bs).filter (fun v => (∑ i : Fin r, v i) % M = m),
              (Polynomial.X : Polynomial ℤ) ^ ((∑ i : Fin r, v i) % M) := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hv
            exact ⟨(∑ i : Fin r, v i) % M, Nat.mod_lt _ hM, hv, rfl⟩
          · rintro ⟨_, _, hv, _⟩
            exact hv
        · intro m₁ _ m₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro v h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      rw [hpart]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmM : m < M := Finset.mem_range.mp hm
      have hcongr : ∑ v ∈ (Fintype.piFinset Bs).filter (fun v => (∑ i : Fin r, v i) % M = m),
            (Polynomial.X : Polynomial ℤ) ^ ((∑ i : Fin r, v i) % M) =
          ∑ _v ∈ (Fintype.piFinset Bs).filter (fun v => (∑ i : Fin r, v i) % M = m),
            (Polynomial.X : Polynomial ℤ) ^ m := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [(Finset.mem_filter.mp hv).2]
      rw [hcongr, Finset.sum_const, hfact m hmM, one_smul]
    have hdiff_dvd : Φ ∣ ((∏ i : Fin r, P i) - ∑ m ∈ Finset.range M, (Polynomial.X : Polynomial ℤ) ^ m) := by
      rw [hprod_eq, hgeom_eq, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun v _ => ?_
      exact dvd_trans (c13_cyclotomic_dvd_X_pow_sub_one hp hr)
        (c13_X_pow_sub_one_dvd_X_pow_sub_mod M (∑ i : Fin r, v i))
    have hgeom_dvd : Φ ∣ ∑ m ∈ Finset.range M, (Polynomial.X : Polynomial ℤ) ^ m :=
      c13_cyclotomic_dvd_geom_sum hp hr
    have hadd := dvd_add hdiff_dvd hgeom_dvd
    simpa only [sub_add_cancel] using hadd
  have hΦ_prime : Prime Φ := (Polynomial.cyclotomic.irreducible hM).prime
  obtain ⟨i₀, _, hΦ_dvd_Pi⟩ := (hΦ_prime.dvd_finsetProd_iff P).mp hΦ_dvd_prod
  rcases hΦ_dvd_Pi with ⟨Q, hPi_eq⟩
  rw [mul_comm] at hPi_eq
  have hpi_ne : (Fintype.piFinset Bs).Nonempty := by
    have hc1 : ((Fintype.piFinset Bs).filter fun v => (∑ i, v i) % M = 0).card = 1 := hfact 0 hM
    have hne : ((Fintype.piFinset Bs).filter fun v => (∑ i, v i) % M = 0).Nonempty :=
      Finset.card_pos.mp (by rw [hc1]; exact Nat.zero_lt_one)
    exact hne.mono (Finset.filter_subset _ _)
  obtain ⟨v₀, hv₀⟩ := hpi_ne
  have hb₀_mem : v₀ i₀ ∈ Bs i₀ := Fintype.mem_piFinset.mp hv₀ i₀
  have hcoeff_Pi : ∀ k : ℕ, (P i₀).coeff k = if k ∈ Bs i₀ then 1 else 0 := by
    intro k
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    by_cases hk : k ∈ Bs i₀
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
      · intro b _ hbk
        simp only [Ne.symm hbk, ↓reduceIte]
      · intro hk'
        exact absurd hk hk'
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ k := fun h => hk (h ▸ hb)
      simp only [Ne.symm hne, ↓reduceIte]
  have hPi_ne : P i₀ ≠ 0 := by
    intro h0
    have := congrArg (fun f : Polynomial ℤ => f.coeff (v₀ i₀)) h0
    simp only [hcoeff_Pi, hb₀_mem, ↓reduceIte, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hPi_eq
    exact hPi_ne hPi_eq
  have hΦ_ne : Φ ≠ 0 := hΦ_prime.ne_zero
  have hPi_deg : (P i₀).natDegree < M := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hM, fun b hb => ?_⟩
    dsimp only [Function.comp_apply]
    rw [Polynomial.natDegree_X_pow]
    exact hBs i₀ b hb
  have hQ_deg : Q.natDegree < q := by
    have hdeg_mul : (P i₀).natDegree = Q.natDegree + Φ.natDegree := by
      rw [hPi_eq, Polynomial.natDegree_mul hQ_ne hΦ_ne]
    have hΦ_deg : Φ.natDegree = (p - 1) * q := c13_cyclotomic_prime_pow_natDegree hp hr
    have hMq_add : M = q + (p - 1) * q := by
      have hp1 : 1 ≤ p := hp.one_le
      calc M = q * p := hMq
        _ = q * (1 + (p - 1)) := by congr 1; omega
        _ = q + (p - 1) * q := by ring
    omega
  let b₀ := v₀ i₀
  let u₀ := b₀ % q
  let j₀ := b₀ / q
  have hu₀ : u₀ < q := Nat.mod_lt b₀ hq
  have hj₀ : j₀ < p := by
    have hb₀lt : b₀ < q * p := hMq ▸ hBs i₀ b₀ hb₀_mem
    have : j₀ * q < p * q := by
      calc j₀ * q ≤ b₀ := Nat.div_mul_le_self b₀ q
        _ < q * p := hb₀lt
        _ = p * q := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  have hb₀_eq : u₀ + j₀ * q = b₀ := by
    have hdiv := Nat.div_add_mod b₀ q
    dsimp only [u₀, j₀]
    linarith
  have hQu₀ : Q.coeff u₀ = 1 := by
    have hc : (Q * Φ).coeff (u₀ + j₀ * q) = Q.coeff u₀ :=
      c13_coeff_mul_cyclotomic_prime_pow hp hr Q hQ_deg hu₀ hj₀
    rw [← hPi_eq, hb₀_eq, hcoeff_Pi] at hc
    split_ifs at hc with hmem
    · exact hc.symm
    · exact absurd hb₀_mem hmem
  have hcoset : ∀ j < p, u₀ + j * q ∈ Bs i₀ := by
    intro j hj
    have hc : (Q * Φ).coeff (u₀ + j * q) = Q.coeff u₀ :=
      c13_coeff_mul_cyclotomic_prime_pow hp hr Q hQ_deg hu₀ hj
    rw [← hPi_eq, hcoeff_Pi, hQu₀] at hc
    split_ifs at hc with hmem
    · exact hmem
    · exact absurd hc zero_ne_one
  let B : Finset ℕ := Finset.univ.biUnion Bs
  have hA : ∀ a ∈ ({u₀} : Finset ℕ), a < M := by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    have hp1 : 1 ≤ p := hp.one_le
    calc u₀ < q := hu₀
      _ = q * 1 := by ring
      _ ≤ q * p := Nat.mul_le_mul_left q hp1
      _ = M := hMq.symm
  have hB : ∀ b ∈ B, b < M := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨i, _, hbi⟩
    exact hBs i b hbi
  have hltM : ∀ j < p, u₀ + j * q < M := by
    intro j hj
    rw [hMq]
    calc u₀ + j * q < q + j * q := Nat.add_lt_add_right hu₀ _
      _ = (j + 1) * q := by ring
      _ ≤ p * q := Nat.mul_le_mul_right q hj
      _ = q * p := by ring
  have hmem : ∀ a ∈ ({u₀} : Finset ℕ), ∀ j < p, (a + j * q) % M ∈ B := by
    intro a ha j hj
    rw [Finset.mem_singleton.mp ha, Nat.mod_eq_of_lt (hltM j hj)]
    exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hcoset j hj⟩
  have hinj : ∀ a₁ ∈ ({u₀} : Finset ℕ), ∀ j₁ < p, ∀ a₂ ∈ ({u₀} : Finset ℕ), ∀ j₂ < p,
      (a₁ + j₁ * q) % M = (a₂ + j₂ * q) % M → a₁ = a₂ ∧ j₁ = j₂ := by
    intro a₁ ha₁ j₁ hj₁ a₂ ha₂ j₂ hj₂ hEq
    rw [Finset.mem_singleton.mp ha₁, Finset.mem_singleton.mp ha₂] at hEq ⊢
    rw [Nat.mod_eq_of_lt (hltM j₁ hj₁), Nat.mod_eq_of_lt (hltM j₂ hj₂)] at hEq
    refine ⟨rfl, ?_⟩
    have hmul : j₁ * q = j₂ * q := by omega
    exact Nat.eq_of_mul_eq_mul_right hq hmul
  have hob := c12_parallel_ap_energy_obstruction_general ({u₀} : Finset ℕ) B hM hr hA hB hmem hinj
  simpa only [Finset.card_singleton, one_pow, one_mul] using hob

lemma c13_prime_pow_factorization_energy_ratio {p r C : ℕ} (hp : Nat.Prime p) (hr : 0 < r)
    (Bs : Fin r → Finset ℕ) (hBs : ∀ i, ∀ b ∈ Bs i, b < p ^ r)
    (hfact : ∀ m < p ^ r,
      ((Fintype.piFinset Bs).filter fun v => (∑ i, v i) % p ^ r = m).card = 1)
    (hE : c6_cyclicEnergy (Finset.univ.biUnion Bs) r (p ^ r) ≤ C * p ^ r) :
    p ^ (r - 1) ≤ r * C := by
  have hob := c13_prime_pow_factorization_obstruction hp hr Bs hBs hfact
  have hmul : p ^ (r - 1) * p ^ r ≤ (r * C) * p ^ r := by
    calc
      p ^ (r - 1) * p ^ r = p ^ ((r - 1) + r) := (pow_add p (r - 1) r).symm
      _ = p ^ (2 * r - 1) := by congr 1; omega
      _ ≤ r * c6_cyclicEnergy (Finset.univ.biUnion Bs) r (p ^ r) := hob
      _ ≤ r * (C * p ^ r) := Nat.mul_le_mul_left r hE
      _ = (r * C) * p ^ r := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos r)

lemma c13_cover_coset_spread_general (B : Finset ℕ) {r M d C : ℕ}
    (hM : 0 < M) (hr : 2 ≤ r) (hd : 0 < d) (hdvd : d ∣ M)
    (hB : ∀ x ∈ B, x < M) (hcov : ∀ m < M, 0 < c6_cyclicRep B r M m)
    (hE : c6_cyclicEnergy B r M ≤ C * M) :
    d ^ r ≤ C ^ r * M ^ (r - 2) * (B.image (· % d)).card ^ (2 * r) := by
  have hdisp := c13_cover_coset_dispersion B hM hr hd hdvd hB hcov hE
  have hpow := c12_cyclic_cover_card_pow_ge B r M hM hcov
  have hM2 : M ^ 2 ≤ (B.card ^ 2) ^ r := by
    calc M ^ 2 ≤ (B.card ^ r) ^ 2 := Nat.pow_le_pow_left hpow 2
      _ = B.card ^ (r * 2) := (pow_mul B.card r 2).symm
      _ = B.card ^ (2 * r) := by rw [mul_comm]
      _ = (B.card ^ 2) ^ r := pow_mul B.card 2 r
  have hmul : d ^ r * M ^ 2 ≤ (C ^ r * M ^ (r - 2) * (B.image (· % d)).card ^ (2 * r)) * M ^ 2 := by
    calc
      d ^ r * M ^ 2 ≤ d ^ r * (B.card ^ 2) ^ r := Nat.mul_le_mul_left _ hM2
      _ = (d * B.card ^ 2) ^ r := (mul_pow d (B.card ^ 2) r).symm
      _ ≤ (C * M * (B.image (· % d)).card ^ 2) ^ r := Nat.pow_le_pow_left hdisp r
      _ = C ^ r * M ^ r * ((B.image (· % d)).card ^ 2) ^ r := by rw [mul_pow, mul_pow]
      _ = C ^ r * (M ^ (r - 2) * M ^ 2) * (B.image (· % d)).card ^ (2 * r) := by
            rw [← pow_add, Nat.sub_add_cancel hr, ← pow_mul]
      _ = (C ^ r * M ^ (r - 2) * (B.image (· % d)).card ^ (2 * r)) * M ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hM 2)

lemma c13_prime_pow_cover_coset_spread {p r C : ℕ} (hp : 0 < p) (hr : 2 ≤ r)
    (B : Finset ℕ) (hB : ∀ x ∈ B, x < p ^ r)
    (hcov : ∀ m < p ^ r, 0 < c6_cyclicRep B r (p ^ r) m)
    (hE : c6_cyclicEnergy B r (p ^ r) ≤ C * p ^ r) :
    p ^ r ≤ C ^ r * (B.image (· % p ^ (r - 1))).card ^ (2 * r) := by
  have hM : 0 < p ^ r := pow_pos hp r
  have hd : 0 < p ^ (r - 1) := pow_pos hp (r - 1)
  have hdvd : p ^ (r - 1) ∣ p ^ r := pow_dvd_pow p (Nat.sub_le r 1)
  have hgen := c13_cover_coset_spread_general B hM hr hd hdvd hB hcov hE
  have hpow1 : (p ^ (r - 1)) ^ r = p ^ r * (p ^ r) ^ (r - 2) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    rcases Nat.exists_eq_add_of_le hr with ⟨k, rfl⟩
    have h1 : 2 + k - 1 = k + 1 := by omega
    have h2 : 2 + k - 2 = k := by omega
    rw [h1, h2]
    ring
  rw [hpow1] at hgen
  have hmul : p ^ r * (p ^ r) ^ (r - 2) ≤
      (C ^ r * (B.image (· % p ^ (r - 1))).card ^ (2 * r)) * (p ^ r) ^ (r - 2) := by
    calc p ^ r * (p ^ r) ^ (r - 2)
        ≤ C ^ r * (p ^ r) ^ (r - 2) * (B.image (· % p ^ (r - 1))).card ^ (2 * r) := hgen
      _ = (C ^ r * (B.image (· % p ^ (r - 1))).card ^ (2 * r)) * (p ^ r) ^ (r - 2) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hM (r - 2))

lemma c13_cover_sumset_diffset_size_ge (B : Finset ℕ) {r M C : ℕ}
    (hM : 0 < M) (hr : 2 ≤ r) (hB : ∀ x ∈ B, x < M)
    (hcov : ∀ m < M, 0 < c6_cyclicRep B r M m)
    (hE : c6_cyclicEnergy B r M ≤ C * M) :
    M ^ 2 ≤ C ^ r * ((B ×ˢ B).image fun p => (p.1 + p.2) % M).card ^ r ∧
    M ^ 2 ≤ C ^ r * ((B ×ˢ B).image fun p => (p.1 + M - p.2) % M).card ^ r := by
  have hexp := c13_cover_sumset_diffset_expansion B hM hr hB hcov hE
  have hpow := c12_cyclic_cover_card_pow_ge B r M hM hcov
  have hM2 : M ^ 2 ≤ (B.card ^ 2) ^ r := by
    calc M ^ 2 ≤ (B.card ^ r) ^ 2 := Nat.pow_le_pow_left hpow 2
      _ = B.card ^ (r * 2) := (pow_mul B.card r 2).symm
      _ = B.card ^ (2 * r) := by rw [mul_comm]
      _ = (B.card ^ 2) ^ r := pow_mul B.card 2 r
  constructor
  · calc M ^ 2 ≤ (B.card ^ 2) ^ r := hM2
      _ ≤ (C * ((B ×ˢ B).image fun p => (p.1 + p.2) % M).card) ^ r := Nat.pow_le_pow_left hexp.1 r
      _ = C ^ r * ((B ×ˢ B).image fun p => (p.1 + p.2) % M).card ^ r := mul_pow _ _ _
  · calc M ^ 2 ≤ (B.card ^ 2) ^ r := hM2
      _ ≤ (C * ((B ×ˢ B).image fun p => (p.1 + M - p.2) % M).card) ^ r := Nat.pow_le_pow_left hexp.2 r
      _ = C ^ r * ((B ×ˢ B).image fun p => (p.1 + M - p.2) % M).card ^ r := mul_pow _ _ _

lemma c13_sq_sum_le_card_mul_sum_sq_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have h : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact_mod_cast h

noncomputable def c14_dftPhase (M : ℕ) (k : ℤ) : ℂ :=
  Complex.exp ((k : ℂ) / (M : ℂ) * (2 * Real.pi * Complex.I))

lemma c14_dftPhase_add (M : ℕ) (a b : ℤ) :
    c14_dftPhase M (a + b) = c14_dftPhase M a * c14_dftPhase M b := by
  unfold c14_dftPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma c14_dftPhase_neg (M : ℕ) (a : ℤ) :
    c14_dftPhase M (-a) = starRingEnd ℂ (c14_dftPhase M a) := by
  unfold c14_dftPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

lemma c14_dftPhase_pow (M : ℕ) (a : ℤ) (n : ℕ) :
    (c14_dftPhase M a) ^ n = c14_dftPhase M ((n : ℤ) * a) := by
  unfold c14_dftPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma c14_dftPhase_eq_one_iff {M : ℕ} (hM : 0 < M) (k : ℤ) :
    c14_dftPhase M k = 1 ↔ (M : ℤ) ∣ k := by
  unfold c14_dftPhase
  rw [Complex.exp_eq_one_iff]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, or_self, not_false_eq_true]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (k : ℂ) / (M : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi hn
    have h2 : (k : ℂ) = (M : ℂ) * (n : ℂ) := by
      rw [div_eq_iff hM0] at h1
      rw [h1, mul_comm]
    have h3 : k = (M : ℤ) * n := by
      exact_mod_cast h2
    exact ⟨n, h3⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp [hM0]

lemma c14_dftPhase_sum_range {M : ℕ} (hM : 0 < M) (k : ℤ) :
    ∑ ξ ∈ Finset.range M, c14_dftPhase M (k * (ξ : ℤ)) =
      if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  split_ifs with hdvd
  · have hterm : ∀ ξ ∈ Finset.range M, c14_dftPhase M (k * (ξ : ℤ)) = 1 := fun ξ _ =>
      (c14_dftPhase_eq_one_iff hM _).mpr (dvd_mul_of_dvd_left hdvd _)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : c14_dftPhase M k ≠ 1 := by
      rwa [ne_eq, c14_dftPhase_eq_one_iff hM]
    have hterm : ∀ ξ ∈ Finset.range M, c14_dftPhase M (k * (ξ : ℤ)) = (c14_dftPhase M k) ^ ξ := by
      intro ξ _
      rw [c14_dftPhase_pow, mul_comm]
    rw [Finset.sum_congr rfl hterm, geom_sum_eq hne, c14_dftPhase_pow]
    have h1 : c14_dftPhase M ((M : ℤ) * k) = 1 :=
      (c14_dftPhase_eq_one_iff hM _).mpr (dvd_mul_right _ _)
    rw [h1, sub_self, zero_div]

noncomputable def c14_dft (B : Finset ℕ) (M ξ : ℕ) : ℂ :=
  ∑ b ∈ B, c14_dftPhase M ((b : ℤ) * (ξ : ℤ))

lemma c14_dftPhase_prod {ι : Type*} (s : Finset ι) (M : ℕ) (f : ι → ℤ) :
    ∏ i ∈ s, c14_dftPhase M (f i) = c14_dftPhase M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, c14_dftPhase, Int.cast_zero, zero_div, zero_mul,
      Complex.exp_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, c14_dftPhase_add, ih]

lemma c14_dftPhase_mul_cancel {p d : ℕ} (hp : 0 < p) (k : ℤ) :
    c14_dftPhase (p * d) ((p : ℤ) * k) = c14_dftPhase d k := by
  unfold c14_dftPhase
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  push_cast
  rw [mul_div_mul_left _ _ hp0]

lemma c14_dftPhase_mod {d : ℕ} (hd : 0 < d) (a : ℕ) (η : ℤ) :
    c14_dftPhase d ((a : ℤ) * η) = c14_dftPhase d (((a % d : ℕ) : ℤ) * η) := by
  have h : ((a % d : ℕ) : ℤ) + (d : ℤ) * ((a / d : ℕ) : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.mod_add_div a d
  have hdiv : (a : ℤ) * η = ((a % d : ℕ) : ℤ) * η + (d : ℤ) * (((a / d : ℕ) : ℤ) * η) := by
    rw [← h]
    ring
  rw [hdiv, c14_dftPhase_add]
  have h1 : c14_dftPhase d ((d : ℤ) * (((a / d : ℕ) : ℤ) * η)) = 1 :=
    (c14_dftPhase_eq_one_iff hd _).mpr (dvd_mul_right _ _)
  rw [h1, mul_one]

lemma c14_int_dvd_sub_iff_mod_eq {M a b : ℕ} :
    (M : ℤ) ∣ ((a : ℤ) - (b : ℤ)) ↔ a % M = b % M := by
  constructor
  · intro hd
    have h1 : (a : ℤ) % (M : ℤ) = (b : ℤ) % (M : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
    exact_mod_cast h1
  · intro hmod
    have h1 : (a : ℤ) % (M : ℤ) = (b : ℤ) % (M : ℤ) := by exact_mod_cast hmod
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)

lemma c14_dft_pow (B : Finset ℕ) (r M ξ : ℕ) :
    (c14_dft B M ξ) ^ r =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin r => B),
        c14_dftPhase M (((∑ i, v i : ℕ) : ℤ) * (ξ : ℤ)) := by
  unfold c14_dft
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [c14_dftPhase_prod]
  congr 1
  rw [← Finset.sum_mul, Nat.cast_sum]

lemma c14_dft_conj_pow (B : Finset ℕ) (r M ξ : ℕ) :
    (starRingEnd ℂ (c14_dft B M ξ)) ^ r =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin r => B),
        c14_dftPhase M (-(((∑ i, w i : ℕ) : ℤ) * (ξ : ℤ))) := by
  have hconj : starRingEnd ℂ (c14_dft B M ξ) =
      ∑ b ∈ B, c14_dftPhase M (-((b : ℤ) * (ξ : ℤ))) := by
    unfold c14_dft
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (c14_dftPhase_neg M _).symm
  rw [hconj, Finset.sum_pow']
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [c14_dftPhase_prod]
  congr 1
  simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, Nat.cast_sum]

lemma c14_sum_pow_le_card_pow_mul_sum_pow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) {r : ℕ} (hr : 1 ≤ r) :
    (∑ x ∈ s, f x) ^ r ≤ (s.card : ℝ) ^ (r - 1) * ∑ x ∈ s, (f x) ^ r := by
  by_cases hs : s.Nonempty
  · have hcpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hconv := (convexOn_pow (𝕜 := ℝ) r).map_sum_le
      (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := f)
      (fun _ _ => inv_nonneg.mpr (le_of_lt hcpos))
      (by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcpos)])
      (fun x hx => hf x hx)
    simp only [smul_eq_mul] at hconv
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg (le_of_lt hcpos) r)
    have hlhs : (s.card : ℝ) ^ r * (((s.card : ℝ)⁻¹) ^ r * (∑ x ∈ s, f x) ^ r) =
        (∑ x ∈ s, f x) ^ r := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hcpos), one_pow, one_mul]
    have hrhs : (s.card : ℝ) ^ r * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, (f x) ^ r) =
        (s.card : ℝ) ^ (r - 1) * ∑ x ∈ s, (f x) ^ r := by
      rw [← mul_assoc]
      congr 1
      cases r with
      | zero => omega
      | succ k =>
        rw [Nat.succ_sub_one, pow_succ, mul_assoc, mul_inv_cancel₀ (ne_of_gt hcpos), mul_one]
    rw [hlhs, hrhs] at hmul
    exact hmul
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [zero_pow (by omega)]

lemma c14_range_mul_filter_dvd {p d : ℕ} (hp : 0 < p) :
    (Finset.range (p * d)).filter (fun ξ => p ∣ ξ) = (Finset.range d).image (fun η => p * η) := by
  ext ξ
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hξ, ⟨η, rfl⟩⟩
    exact ⟨η, Nat.lt_of_mul_lt_mul_left hξ, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left hη hp, dvd_mul_right p η⟩

lemma c14_dft_mul_inj {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (B : Finset ℕ)
    (hinj : ∀ x ∈ B, ∀ y ∈ B, x % d = y % d → x = y) (η : ℕ) :
    c14_dft B (p * d) (p * η) = c14_dft (B.image (· % d)) d η := by
  unfold c14_dft
  rw [Finset.sum_image (fun x hx y hy hxy => hinj x hx y hy hxy)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (b : ℤ) * ((p * η : ℕ) : ℤ) = (p : ℤ) * ((b : ℤ) * (η : ℤ)) := by
    push_cast
    ring
  rw [h1, c14_dftPhase_mul_cancel hp, c14_dftPhase_mod hd]

lemma c14_periodic_dft_eq {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (B B0 : Finset ℕ)
    (hB0 : ∀ u ∈ B0, u < d)
    (hper : B = B0.biUnion fun u => (Finset.range p).image fun j => u + j * d) (ξ : ℕ) :
    c14_dft B (p * d) ξ =
      if p ∣ ξ then (p : ℂ) * c14_dft B0 d (ξ / p) else 0 := by
  have hdisj : Set.PairwiseDisjoint (B0 : Set ℕ)
      (fun u => (Finset.range p).image fun j => u + j * d) := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, hEq⟩
    have hm1 : (u₁ + j₁ * d) % d = u₁ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hB0 u₁ (Finset.mem_coe.mp hu₁))]
    have hm2 : (u₂ + j₂ * d) % d = u₂ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hB0 u₂ (Finset.mem_coe.mp hu₂))]
    have : u₁ = u₂ := by rw [← hm1, ← hEq, hm2]
    exact hne this
  have hinj_j : ∀ u, Function.Injective (fun j => u + j * d) := by
    intro u j₁ j₂ hEq
    have h1 : j₁ * d = j₂ * d := Nat.add_left_cancel hEq
    exact Nat.eq_of_mul_eq_mul_right hd h1
  unfold c14_dft
  rw [hper, Finset.sum_biUnion hdisj]
  have hinner : ∀ u ∈ B0,
      ∑ b ∈ (Finset.range p).image (fun j => u + j * d),
        c14_dftPhase (p * d) ((b : ℤ) * (ξ : ℤ)) =
      c14_dftPhase (p * d) ((u : ℤ) * (ξ : ℤ)) *
        ∑ j ∈ Finset.range p, c14_dftPhase p ((ξ : ℤ) * (j : ℤ)) := by
    intro u _
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => hinj_j u h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hadd : ((u + j * d : ℕ) : ℤ) * (ξ : ℤ) =
        (u : ℤ) * (ξ : ℤ) + (d : ℤ) * ((ξ : ℤ) * (j : ℤ)) := by
      push_cast
      ring
    rw [hadd, c14_dftPhase_add]
    congr 1
    have hswap : c14_dftPhase (p * d) ((d : ℤ) * ((ξ : ℤ) * (j : ℤ))) =
        c14_dftPhase (d * p) ((d : ℤ) * ((ξ : ℤ) * (j : ℤ))) := by
      rw [mul_comm p d]
    rw [hswap, c14_dftPhase_mul_cancel hd]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, c14_dftPhase_sum_range hp (ξ : ℤ)]
  by_cases hdvd : p ∣ ξ
  · have hdvd_int : (p : ℤ) ∣ (ξ : ℤ) := Int.ofNat_dvd.mpr hdvd
    simp only [hdvd, hdvd_int, ite_true]
    rcases hdvd with ⟨η, rfl⟩
    rw [Nat.mul_div_cancel_left _ hp, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : (u : ℤ) * ((p * η : ℕ) : ℤ) = (p : ℤ) * ((u : ℤ) * (η : ℤ)) := by
      push_cast
      ring
    rw [h1, c14_dftPhase_mul_cancel hp]
  · have hndvd_int : ¬ (p : ℤ) ∣ (ξ : ℤ) := fun h => hdvd (Int.ofNat_dvd.mp h)
    simp only [hdvd, hndvd_int, ite_false, mul_zero]

def c15_cyclicRep3 (A B C : Finset ℕ) (M m : ℕ) : ℕ :=
  (((A ×ˢ B) ×ˢ C).filter fun t => (t.1.1 + t.1.2 + t.2) % M = m).card

def c15_cyclicCrossEnergy3 (A B C : Finset ℕ) (M : ℕ) : ℕ :=
  ∑ m ∈ Finset.range M, (c15_cyclicRep3 A B C M m) ^ 2

lemma c15_cyclicRep3_eq_sum (A B C : Finset ℕ) (M m : ℕ) :
    c15_cyclicRep3 A B C M m =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, if (a + b + c) % M = m then 1 else 0 := by
  unfold c15_cyclicRep3
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]

lemma c15_cyclicRep3_self (B : Finset ℕ) (M m : ℕ) :
    c15_cyclicRep3 B B B M m = c6_cyclicRep B 3 M m := by
  rw [c15_cyclicRep3_eq_sum, c6_cyclicRep_three_eq_sum]

lemma c15_cyclicCrossEnergy3_self (B : Finset ℕ) (M : ℕ) :
    c15_cyclicCrossEnergy3 B B B M = c6_cyclicEnergy B 3 M := by
  unfold c15_cyclicCrossEnergy3 c6_cyclicEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [c15_cyclicRep3_self]

lemma c15_cyclicRep3_comm_12 (A B C : Finset ℕ) (M m : ℕ) :
    c15_cyclicRep3 A B C M m = c15_cyclicRep3 B A C M m := by
  rw [c15_cyclicRep3_eq_sum, c15_cyclicRep3_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [Nat.add_comm a b]

lemma c15_cyclicRep3_comm_23 (A B C : Finset ℕ) (M m : ℕ) :
    c15_cyclicRep3 A B C M m = c15_cyclicRep3 A C B M m := by
  rw [c15_cyclicRep3_eq_sum, c15_cyclicRep3_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.add_right_comm]

lemma c15_cyclicRep3_union_left (A1 A2 B C : Finset ℕ) (M m : ℕ) :
    c15_cyclicRep3 (A1 ∪ A2) B C M m ≤
      c15_cyclicRep3 A1 B C M m + c15_cyclicRep3 A2 B C M m := by
  rw [c15_cyclicRep3_eq_sum, c15_cyclicRep3_eq_sum, c15_cyclicRep3_eq_sum]
  have h := Finset.sum_union_inter (s₁ := A1) (s₂ := A2)
    (f := fun a => ∑ b ∈ B, ∑ c ∈ C, if (a + b + c) % M = m then 1 else 0)
  omega

lemma c15_cyclicRep3_union_mid (A B1 B2 C : Finset ℕ) (M m : ℕ) :
    c15_cyclicRep3 A (B1 ∪ B2) C M m ≤
      c15_cyclicRep3 A B1 C M m + c15_cyclicRep3 A B2 C M m := by
  rw [c15_cyclicRep3_comm_12 A (B1 ∪ B2) C, c15_cyclicRep3_comm_12 A B1 C,
      c15_cyclicRep3_comm_12 A B2 C]
  exact c15_cyclicRep3_union_left B1 B2 A C M m

lemma c15_cyclicRep3_union_right (A B C1 C2 : Finset ℕ) (M m : ℕ) :
    c15_cyclicRep3 A B (C1 ∪ C2) M m ≤
      c15_cyclicRep3 A B C1 M m + c15_cyclicRep3 A B C2 M m := by
  rw [c15_cyclicRep3_comm_23 A B (C1 ∪ C2), c15_cyclicRep3_comm_23 A B C1,
      c15_cyclicRep3_comm_23 A B C2]
  exact c15_cyclicRep3_union_mid A C1 C2 B M m

lemma c15_cyclicRep3_union_le (B0 P : Finset ℕ) (M m : ℕ) :
    c6_cyclicRep (B0 ∪ P) 3 M m ≤
      c6_cyclicRep B0 3 M m
      + 3 * c15_cyclicRep3 B0 B0 P M m
      + 3 * c15_cyclicRep3 B0 P P M m
      + c6_cyclicRep P 3 M m := by
  rw [← c15_cyclicRep3_self, ← c15_cyclicRep3_self B0, ← c15_cyclicRep3_self P]
  have h1 := c15_cyclicRep3_union_left B0 P (B0 ∪ P) (B0 ∪ P) M m
  have h2 := c15_cyclicRep3_union_mid B0 B0 P (B0 ∪ P) M m
  have h3 := c15_cyclicRep3_union_mid P B0 P (B0 ∪ P) M m
  have h4 := c15_cyclicRep3_union_right B0 B0 B0 P M m
  have h5 := c15_cyclicRep3_union_right B0 P B0 P M m
  have h6 := c15_cyclicRep3_union_right P B0 B0 P M m
  have h7 := c15_cyclicRep3_union_right P P B0 P M m
  have s1 : c15_cyclicRep3 B0 P B0 M m = c15_cyclicRep3 B0 B0 P M m :=
    c15_cyclicRep3_comm_23 B0 P B0 M m
  have s2 : c15_cyclicRep3 P B0 B0 M m = c15_cyclicRep3 B0 B0 P M m := by
    rw [c15_cyclicRep3_comm_12, c15_cyclicRep3_comm_23]
  have s3 : c15_cyclicRep3 P B0 P M m = c15_cyclicRep3 B0 P P M m :=
    c15_cyclicRep3_comm_12 P B0 P M m
  have s4 : c15_cyclicRep3 P P B0 M m = c15_cyclicRep3 B0 P P M m := by
    rw [c15_cyclicRep3_comm_23, c15_cyclicRep3_comm_12]
  omega

lemma c15_cyclicEnergy3_union_le (B0 P : Finset ℕ) (M : ℕ) :
    c6_cyclicEnergy (B0 ∪ P) 3 M ≤
      8 * c6_cyclicEnergy B0 3 M
      + 24 * c15_cyclicCrossEnergy3 B0 B0 P M
      + 24 * c15_cyclicCrossEnergy3 B0 P P M
      + 8 * c6_cyclicEnergy P 3 M := by
  unfold c6_cyclicEnergy c15_cyclicCrossEnergy3
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have h := c15_cyclicRep3_union_le B0 P M m
  set a := c6_cyclicRep B0 3 M m
  set b := c15_cyclicRep3 B0 B0 P M m
  set c := c15_cyclicRep3 B0 P P M m
  set d := c6_cyclicRep P 3 M m
  have hsq : (a + 3 * b + 3 * c + d) ^ 2 ≤ 8 * a ^ 2 + 24 * b ^ 2 + 24 * c ^ 2 + 8 * d ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((a : ℤ) - c), sq_nonneg ((a : ℤ) - d),
      sq_nonneg ((b : ℤ) - c), sq_nonneg ((b : ℤ) - d), sq_nonneg ((c : ℤ) - d)]
  exact le_trans (Nat.pow_le_pow_left h 2) hsq

lemma c15_add_mod_eq_iff {M x c m : ℕ} (hM : 0 < M) (hm : m < M) :
    (x + c) % M = m ↔ x % M = (m + M - c % M) % M := by
  have hx : x % M < M := Nat.mod_lt x hM
  have hc : c % M < M := Nat.mod_lt c hM
  rw [Nat.add_mod]
  by_cases hlt : x % M + c % M < M
  · rw [Nat.mod_eq_of_lt hlt]
    by_cases hcm : c % M ≤ m
    · have hsub : (m + M - c % M) % M = m - c % M := by
        rw [Nat.mod_eq_sub_mod (by omega : M ≤ m + M - c % M), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hsub]; omega
    · have hsub : (m + M - c % M) % M = m + M - c % M := Nat.mod_eq_of_lt (by omega)
      rw [hsub]; omega
  · have hmod : (x % M + c % M) % M = x % M + c % M - M := by
      rw [Nat.mod_eq_sub_mod (by omega : M ≤ x % M + c % M), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hcm : c % M ≤ m
    · have hsub : (m + M - c % M) % M = m - c % M := by
        rw [Nat.mod_eq_sub_mod (by omega : M ≤ m + M - c % M), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hsub]; omega
    · have hsub : (m + M - c % M) % M = m + M - c % M := Nat.mod_eq_of_lt (by omega)
      rw [hsub]; omega

lemma c15_sum_range_shift_sub {M : ℕ} (hM : 0 < M) (c : ℕ) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.range M, f ((m + M - c % M) % M) = ∑ s ∈ Finset.range M, f s := by
  refine Finset.sum_bij (fun m _ => (m + M - c % M) % M) ?_ ?_ ?_ ?_
  · intro m _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hM)
  · intro m1 hm1 m2 hm2 heq
    have hm1' : m1 < M := Finset.mem_range.mp hm1
    have hm2' : m2 < M := Finset.mem_range.mp hm2
    have h1 := (c15_add_mod_eq_iff hM hm1' (x := (m1 + M - c % M) % M) (c := c)).mpr
      (Nat.mod_eq_of_lt (Nat.mod_lt _ hM))
    have h2 := (c15_add_mod_eq_iff hM hm2' (x := (m2 + M - c % M) % M) (c := c)).mpr
      (Nat.mod_eq_of_lt (Nat.mod_lt _ hM))
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro s hs
    have hs' : s < M := Finset.mem_range.mp hs
    refine ⟨(s + c) % M, Finset.mem_range.mpr (Nat.mod_lt _ hM), ?_⟩
    have h := (c15_add_mod_eq_iff hM (Nat.mod_lt (s + c) hM) (x := s) (c := c)).mp rfl
    rw [Nat.mod_eq_of_lt hs'] at h
    exact h.symm
  · intro _ _
    rfl

lemma c15_cyclicRep3_eq_sum_pair (A B C : Finset ℕ) {M m : ℕ} (hM : 0 < M) (hm : m < M) :
    c15_cyclicRep3 A B C M m =
      ∑ c ∈ C, ((A ×ˢ B).filter fun p => (p.1 + p.2) % M = (m + M - c % M) % M).card := by
  rw [c15_cyclicRep3_eq_sum]
  have h1 : (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, if (a + b + c) % M = m then 1 else 0) =
      ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, if (a + b + c) % M = m then 1 else 0 :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [c15_add_mod_eq_iff hM hm]

lemma c15_dft_mul_three (A B C : Finset ℕ) (M ξ : ℕ) :
    c14_dft A M ξ * c14_dft B M ξ * c14_dft C M ξ =
      ∑ t ∈ (A ×ˢ B) ×ˢ C,
        c14_dftPhase M (((t.1.1 + t.1.2 + t.2 : ℕ) : ℤ) * (ξ : ℤ)) := by
  unfold c14_dft
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  rw [add_mul, add_mul, c14_dftPhase_add, c14_dftPhase_add, mul_assoc]

lemma c15_dft_conj_mul_three (A B C : Finset ℕ) (M ξ : ℕ) :
    starRingEnd ℂ (c14_dft A M ξ * c14_dft B M ξ * c14_dft C M ξ) =
      ∑ u ∈ (A ×ˢ B) ×ˢ C,
        c14_dftPhase M (-(((u.1.1 + u.1.2 + u.2 : ℕ) : ℤ) * (ξ : ℤ))) := by
  rw [c15_dft_mul_three, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (c14_dftPhase_neg M _).symm

lemma c15_cyclicCrossEnergy3_eq_sum_pairs (A B C : Finset ℕ) {M : ℕ} (hM : 0 < M) :
    c15_cyclicCrossEnergy3 A B C M =
      ∑ t ∈ (A ×ˢ B) ×ˢ C, ∑ u ∈ (A ×ˢ B) ×ˢ C,
        if (t.1.1 + t.1.2 + t.2) % M = (u.1.1 + u.1.2 + u.2) % M then 1 else 0 := by
  unfold c15_cyclicCrossEnergy3 c15_cyclicRep3
  have hsq : ∀ m : ℕ,
      ((((A ×ˢ B) ×ˢ C).filter fun t => (t.1.1 + t.1.2 + t.2) % M = m).card) ^ 2 =
        ∑ t ∈ (A ×ˢ B) ×ˢ C, ∑ u ∈ (A ×ˢ B) ×ˢ C,
          if (t.1.1 + t.1.2 + t.2) % M = m ∧ (u.1.1 + u.1.2 + u.2) % M = m then 1 else 0 := by
    intro m
    rw [sq, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases ht : (t.1.1 + t.1.2 + t.2) % M = m <;>
    by_cases hu : (u.1.1 + u.1.2 + u.2) % M = m <;>
    simp only [ht, hu, and_self, and_true, and_false, ite_true, ite_false, mul_one, mul_zero,
      zero_mul]
  simp only [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases heq : (t.1.1 + t.1.2 + t.2) % M = (u.1.1 + u.1.2 + u.2) % M
  · simp only [heq, and_self, ite_true]
    rw [Finset.sum_ite_eq (Finset.range M) ((u.1.1 + u.1.2 + u.2) % M)]
    simp only [Finset.mem_range, Nat.mod_lt _ hM, ite_true]
  · simp only [heq, ite_false]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hnot : ¬((t.1.1 + t.1.2 + t.2) % M = m ∧ (u.1.1 + u.1.2 + u.2) % M = m) := by
      rintro ⟨h1, h2⟩
      exact heq (h1.trans h2.symm)
    simp only [hnot, ite_false]

lemma c15_cyclicCrossEnergy3_le_card_sq_mul_energy2 (A B C : Finset ℕ) {M : ℕ} (hM : 0 < M) :
    c15_cyclicCrossEnergy3 A B C M ≤
      C.card ^ 2 * ∑ s ∈ Finset.range M,
        ((A ×ˢ B).filter fun p => (p.1 + p.2) % M = s).card ^ 2 := by
  unfold c15_cyclicCrossEnergy3
  let g : ℕ → ℕ := fun s => ((A ×ˢ B).filter fun p => (p.1 + p.2) % M = s).card
  change ∑ m ∈ Finset.range M, (c15_cyclicRep3 A B C M m) ^ 2 ≤
    C.card ^ 2 * ∑ s ∈ Finset.range M, (g s) ^ 2
  have h1 : ∑ m ∈ Finset.range M, (c15_cyclicRep3 A B C M m) ^ 2 ≤
      ∑ m ∈ Finset.range M, C.card * ∑ c ∈ C, (g ((m + M - c % M) % M)) ^ 2 := by
    refine Finset.sum_le_sum fun m hm => ?_
    rw [c15_cyclicRep3_eq_sum_pair A B C hM (Finset.mem_range.mp hm)]
    exact c13_sq_sum_le_card_mul_sum_sq_nat C (fun c => g ((m + M - c % M) % M))
  have h2 : ∑ m ∈ Finset.range M, C.card * ∑ c ∈ C, (g ((m + M - c % M) % M)) ^ 2 =
      C.card * ∑ c ∈ C, ∑ m ∈ Finset.range M, (g ((m + M - c % M) % M)) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : (∑ c ∈ C, ∑ m ∈ Finset.range M, (g ((m + M - c % M) % M)) ^ 2) =
      ∑ _c ∈ C, ∑ s ∈ Finset.range M, (g s) ^ 2 :=
    Finset.sum_congr rfl fun c _ => c15_sum_range_shift_sub hM c (fun s => (g s) ^ 2)
  rw [h2, h3, Finset.sum_const, smul_eq_mul] at h1
  calc
    ∑ m ∈ Finset.range M, (c15_cyclicRep3 A B C M m) ^ 2
        ≤ C.card * (C.card * ∑ s ∈ Finset.range M, (g s) ^ 2) := h1
    _ = C.card ^ 2 * ∑ s ∈ Finset.range M, (g s) ^ 2 := by ring

lemma c15_sum_cyclicRep3 (A B C : Finset ℕ) {M : ℕ} (hM : 0 < M) :
    ∑ m ∈ Finset.range M, c15_cyclicRep3 A B C M m = A.card * B.card * C.card := by
  simp only [c15_cyclicRep3_eq_sum]
  rw [Finset.sum_comm]
  trans ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ m ∈ Finset.range M, if (a + b + c) % M = m then 1 else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  · have hinner : ∀ a b c : ℕ,
        (∑ m ∈ Finset.range M, if (a + b + c) % M = m then 1 else 0) = 1 := fun a b c => by
      rw [Finset.sum_ite_eq (Finset.range M) ((a + b + c) % M)]
      simp only [Finset.mem_range, Nat.mod_lt _ hM, ite_true]
    simp only [hinner, Finset.sum_const, smul_eq_mul, mul_one]
    ring

lemma c15_cyclicRep3_mono {A1 A2 B1 B2 C1 C2 : Finset ℕ} (hA : A1 ⊆ A2) (hB : B1 ⊆ B2)
    (hC : C1 ⊆ C2) (M m : ℕ) :
    c15_cyclicRep3 A1 B1 C1 M m ≤ c15_cyclicRep3 A2 B2 C2 M m := by
  unfold c15_cyclicRep3
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.product_subset_product (Finset.product_subset_product hA hB) hC

lemma c15_dft_at_zero (A : Finset ℕ) {M : ℕ} (hM : 0 < M) :
    c14_dft A M 0 = (A.card : ℂ) := by
  unfold c14_dft
  have h0 : c14_dftPhase M 0 = 1 := (c14_dftPhase_eq_one_iff hM 0).mpr (dvd_zero _)
  simp only [Nat.cast_zero, mul_zero, h0, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma c15_dft_singleton_zero {M : ℕ} (hM : 0 < M) (ξ : ℕ) :
    c14_dft {0} M ξ = 1 := by
  unfold c14_dft
  have h0 : c14_dftPhase M 0 = 1 := (c14_dftPhase_eq_one_iff hM 0).mpr (dvd_zero _)
  simp only [Finset.sum_singleton, Nat.cast_zero, zero_mul, h0]
