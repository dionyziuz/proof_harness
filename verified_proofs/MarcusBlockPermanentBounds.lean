import Mathlib

/-!
# Marcus's Block-Permanent Conjecture (1965) — Lieb Strata, Compound Matrices, Chollet–Kronecker & Padding Closures

Standalone Mathlib-only formalization of **198 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) establishing
a comprehensive complex positive-semidefinite (PSD) permanent-dominance and equality-rigidity
library for **Marcus's Block-Permanent Conjecture**:

> Let $A \in M_{mk}(\mathbb{C})$ be Hermitian positive semidefinite, partitioned into $m \times m$
> blocks $A_{ij} \in M_k(\mathbb{C})$, and let $P(A) = (\operatorname{per}(A_{ij}))_{i,j=1}^m$.
> Then $\operatorname{per}(P(A)) \le \operatorname{per}(A)$, with equality (for $k \ge 2$ and
> positive-definite diagonal blocks $A_{ii} \succ 0$) iff $A$ is block-diagonal.

## Headline Verified Theorems (Mathlib-Only)
1. **Base & Structural Closures** (`c1_m_eq_one`, `c1_k_eq_one`, `c2_block_diag_eq`,
   `c2_rank_one_block_perm_le`): exact closures for $m = 1$, $k = 1$, block-diagonal, and rank-1 matrices.
2. **Lieb's Theorem (1966) & Full $m = 2$ Complex PSD Rigidity**
   (`c8_lieb_two_block_m_eq_two`, `c11_m2_full_closure`, `c16_m2_closure`):
   full $m = 2, k \ge 1$ complex PSD block-permanent dominance and positive-definite equality rigidity
   via compound-matrix cross-strata (`c2_m2_perm_eq_sum_strata`, `c6_compound_posSemidef`,
   `c8_crossStratum_eq_trace`, `c9_Q0_lower_bound`).
3. **Unequal-Block Lieb & Multi-Block Marcus (1964)**
   (`c12_unequal_block_lieb`, `c13_unequal_block_rigidity`,
   `c13_multiblock_lieb_prod_block_perm_le`, `c14_multiblock_diag_equality_iff`):
   arbitrary $(p, q)$ two-block Lieb dominance & rigidity, plus multi-block diagonal dominance.
4. **All-$(m, k)$ Nonnegative & Gauge-Nonnegative Closures**
   (`c15_nonneg_all_mk_closure`, `c15_gauge_nonneg_all_mk_closure`):
   complete inequality + PD rigidity for all entrywise-nonnegative and diagonal-unitary gauge-nonnegative PSD matrices.
5. **Invariance, Direct Sums & $3 \times 3$ Complex PSD Chollet–Kronecker**
   (`c17_block_perm_equiv_invariance`, `c18_block_direct_sum_closure`,
   `c18_paired_blocks_all_mk_closure`, `c23_diag_congruence_invariance`,
   `c25_m3_kronecker_all_k_closure`, `c25_m3_kronecker_diag_pos_closure`):
   block-permutation, block-direct-sum, paired-block, invertible diagonal congruence, and full
   $m = 3$ complex PSD Chollet–Kronecker ($A = B \otimes I_k$, all $k \ge 1$) closures.
6. **Equal-Block Tridiagonal Padding Engine** (`c27_padTridiag`, `c29_padTridiag_perm`,
   `c32_padTridiag_posSemidef`, `c33_padTridiag_blocks_posDef`, `c33_padTridiag_stratum_one_rigidity`,
   `c35_padTridiag_eval_Q_Z`).
-/

namespace FullOldProblems

open scoped ComplexOrder

def matrixBlock {m k : ℕ}
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) (i j : Fin m) :
    Matrix (Fin k) (Fin k) ℂ := fun a b => A (i, a) (j, b)

def blockPermanentMatrix {m k : ℕ}
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => (matrixBlock A i j).permanent

def MarcusBlockPermanent : Prop :=
  ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
    ∀ A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ, A.PosSemidef →
      (blockPermanentMatrix A).permanent ≤ A.permanent ∧
      (2 ≤ k → (∀ i, (matrixBlock A i i).PosDef) →
        (A.permanent = (blockPermanentMatrix A).permanent ↔
          ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0))

end FullOldProblems

set_option linter.unusedVariables false


lemma c1_m_eq_one (k : ℕ) (A : Matrix (Fin 1 × Fin k) (Fin 1 × Fin k) ℂ) :
    (FullOldProblems.blockPermanentMatrix A).permanent = A.permanent := by
  unfold FullOldProblems.blockPermanentMatrix FullOldProblems.matrixBlock Matrix.permanent
  have h1 : (∑ σ : Equiv.Perm (Fin 1), ∏ i : Fin 1,
      ∑ τ : Equiv.Perm (Fin k), ∏ a : Fin k, A (σ i, τ a) (i, a)) =
      ∑ τ : Equiv.Perm (Fin k), ∏ a : Fin k, A ((0 : Fin 1), τ a) ((0 : Fin 1), a) := by
    simp
  rw [h1]
  let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin 1 × Fin k) :=
    Equiv.permCongr (Equiv.uniqueProd (Fin k) (Fin 1)).symm
  refine Fintype.sum_equiv e _ _ (fun τ => ?_)
  refine Fintype.prod_equiv (Equiv.uniqueProd (Fin k) (Fin 1)).symm _ _ (fun a => ?_)
  rfl

lemma c1_k_eq_one (m : ℕ) (A : Matrix (Fin m × Fin 1) (Fin m × Fin 1) ℂ) :
    (FullOldProblems.blockPermanentMatrix A).permanent = A.permanent := by
  unfold FullOldProblems.blockPermanentMatrix FullOldProblems.matrixBlock Matrix.permanent
  have h1 : (∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m,
      ∑ τ : Equiv.Perm (Fin 1), ∏ a : Fin 1, A (σ i, τ a) (i, a)) =
      ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, A (σ i, (0 : Fin 1)) (i, (0 : Fin 1)) := by
    simp
  rw [h1]
  let e : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m × Fin 1) :=
    Equiv.permCongr (Equiv.prodUnique (Fin m) (Fin 1)).symm
  refine Fintype.sum_equiv e _ _ (fun σ => ?_)
  refine Fintype.prod_equiv (Equiv.prodUnique (Fin m) (Fin 1)).symm _ _ (fun i => ?_)
  rfl

lemma c2_sym_tensor_gram_perm {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (U V : Matrix n ι ℂ) :
    ((Fintype.card (Equiv.Perm n) : ℕ) : ℂ) * (U * V.conjTranspose).permanent =
      ∑ f : n → ι,
        (∑ σ : Equiv.Perm n, ∏ a : n, U (σ a) (f a)) *
        starRingEnd ℂ (∑ ρ : Equiv.Perm n, ∏ a : n, V (ρ a) (f a)) := by
  symm
  have h1 :
      ∑ f : n → ι,
        (∑ σ : Equiv.Perm n, ∏ a : n, U (σ a) (f a)) *
        starRingEnd ℂ (∑ ρ : Equiv.Perm n, ∏ a : n, V (ρ a) (f a)) =
      ∑ f : n → ι, ∑ σ : Equiv.Perm n, ∑ ρ : Equiv.Perm n,
        ∏ a : n, U (σ a) (f a) * starRingEnd ℂ (V (ρ a) (f a)) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_sum]
    simp_rw [map_prod]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ σ : Equiv.Perm n, ∑ f : n → ι, ∑ ρ : Equiv.Perm n,
        ∏ a : n, U (σ a) (f a) * starRingEnd ℂ (V (ρ a) (f a)) =
      ∑ ρ : Equiv.Perm n, ∑ σ : Equiv.Perm n,
        ∏ a : n, (U * V.conjTranspose) (σ a) (ρ a) := by
    trans (∑ σ : Equiv.Perm n, ∑ ρ : Equiv.Perm n, ∑ f : n → ι,
        ∏ a : n, U (σ a) (f a) * starRingEnd ℂ (V (ρ a) (f a)))
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [← Fintype.prod_sum (fun a r => U (σ a) r * starRingEnd ℂ (V (ρ a) r))]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
  rw [h2]
  have h3 :
      ∀ ρ : Equiv.Perm n,
        ∑ σ : Equiv.Perm n, ∏ a : n, (U * V.conjTranspose) (σ a) (ρ a) =
        (U * V.conjTranspose).permanent := by
    intro ρ
    calc
      ∑ σ : Equiv.Perm n, ∏ a : n, (U * V.conjTranspose) (σ a) (ρ a)
        = ∑ σ : Equiv.Perm n, ∏ b : n, (U * V.conjTranspose) ((σ * ρ⁻¹) b) b := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            refine Fintype.prod_equiv ρ _ _ fun a => ?_
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def,
              Equiv.symm_apply_apply]
      _ = ∑ τ : Equiv.Perm n, ∏ b : n, (U * V.conjTranspose) (τ b) b :=
            Fintype.sum_equiv (Equiv.mulRight ρ⁻¹) _ _ fun _ => rfl
      _ = (U * V.conjTranspose).permanent := by
            simp only [Matrix.permanent]
  simp_rw [h3]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped ComplexOrder in
lemma c2_posSemidef_exists_gram {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ X : Matrix n n ℂ, A = X * X.conjTranspose := by
  let hH := hA.isHermitian
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let d : n → ℂ := fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
  refine ⟨U * Matrix.diagonal d, ?_⟩
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * U.conjTranspose := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hd : Matrix.diagonal d * (Matrix.diagonal d).conjTranspose =
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [d, Function.comp_apply, Pi.star_apply, RCLike.star_def,
      RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  rw [hspec, ← hd, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

open scoped ComplexOrder in
lemma c2_psd_perm_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A.permanent.im = 0 ∧ 0 ≤ A.permanent.re := by
  rcases c2_posSemidef_exists_gram hA with ⟨X, rfl⟩
  have hgram := c2_sym_tensor_gram_perm X X
  have hrhs :
      (∑ f : n → n,
        (∑ σ : Equiv.Perm n, ∏ a : n, X (σ a) (f a)) *
        starRingEnd ℂ (∑ ρ : Equiv.Perm n, ∏ a : n, X (ρ a) (f a))) =
      ((∑ f : n → n, Complex.normSq (∑ σ : Equiv.Perm n, ∏ a : n, X (σ a) (f a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact Complex.mul_conj _
  rw [hrhs] at hgram
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card (Equiv.Perm n) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have him : ((Fintype.card (Equiv.Perm n) : ℝ) * (X * X.conjTranspose).permanent.im) = 0 := by
    have h := congr_arg Complex.im hgram
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      Complex.ofReal_im] at h
    exact h
  have hre :
      (Fintype.card (Equiv.Perm n) : ℝ) * (X * X.conjTranspose).permanent.re =
        ∑ f : n → n, Complex.normSq (∑ σ : Equiv.Perm n, ∏ a : n, X (σ a) (f a)) := by
    have h := congr_arg Complex.re hgram
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.ofReal_re] at h
    exact h
  refine ⟨?_, ?_⟩
  · exact (mul_eq_zero.mp him).resolve_left hcard_ne
  · have hsum_nonneg :
        0 ≤ ∑ f : n → n, Complex.normSq (∑ σ : Equiv.Perm n, ∏ a : n, X (σ a) (f a)) :=
      Finset.sum_nonneg fun f _ => Complex.normSq_nonneg _
    rw [← hre] at hsum_nonneg
    exact nonneg_of_mul_nonneg_right hsum_nonneg hcard_pos

lemma c2_block_diag_eq (m k : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (h0 : ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0) :
    A.permanent = (FullOldProblems.blockPermanentMatrix A).permanent := by
  have hRHS :
      (FullOldProblems.blockPermanentMatrix A).permanent =
        ∑ f : Fin m → Equiv.Perm (Fin k), ∏ i : Fin m, ∏ a : Fin k, A (i, f i a) (i, a) := by
    change ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m,
        (FullOldProblems.blockPermanentMatrix A) (σ i) i = _
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp only [Equiv.Perm.one_apply, FullOldProblems.blockPermanentMatrix,
        Matrix.permanent, FullOldProblems.matrixBlock]
      rw [Fintype.prod_sum]
    · intro σ _ hσ
      have hex : ∃ i : Fin m, σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [FullOldProblems.blockPermanentMatrix, Matrix.permanent,
        FullOldProblems.matrixBlock]
      refine Finset.sum_eq_zero fun τ _ => ?_
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k))
        (h0 (σ i) i hi (τ ⟨0, hk⟩) ⟨0, hk⟩)
    · intro h
      exact False.elim (h (Finset.mem_univ 1))
  rw [hRHS]
  change ∑ π : Equiv.Perm (Fin m × Fin k), ∏ p : Fin m × Fin k, A (π p) p = _
  let φ : (Fin m → Equiv.Perm (Fin k)) → Equiv.Perm (Fin m × Fin k) := fun f =>
    { toFun := fun p => (p.1, f p.1 p.2)
      invFun := fun p => (p.1, (f p.1).symm p.2)
      left_inv := fun ⟨i, a⟩ => by simp only [Equiv.symm_apply_apply]
      right_inv := fun ⟨i, a⟩ => by simp only [Equiv.apply_symm_apply] }
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    funext i
    refine Equiv.ext fun a => ?_
    exact congr_arg (fun e : Equiv.Perm (Fin m × Fin k) => (e (i, a)).2) hfg
  have hsub :
      ∑ π : Equiv.Perm (Fin m × Fin k), ∏ p : Fin m × Fin k, A (π p) p =
        ∑ π ∈ Finset.univ.image φ, ∏ p : Fin m × Fin k, A (π p) p := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun π _ hπ => ?_
    by_cases hpres : ∀ p : Fin m × Fin k, (π p).1 = p.1
    · exfalso
      apply hπ
      rw [Finset.mem_image]
      have hpres_symm : ∀ p : Fin m × Fin k, (π.symm p).1 = p.1 := fun p => by
        have h1 := hpres (π.symm p)
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm
      refine ⟨fun i =>
        { toFun := fun a => (π (i, a)).2
          invFun := fun a => (π.symm (i, a)).2
          left_inv := fun a => by
            dsimp only
            have h1 : (i, (π (i, a)).2) = π (i, a) := Prod.ext (hpres (i, a)).symm rfl
            rw [h1, Equiv.symm_apply_apply]
          right_inv := fun a => by
            dsimp only
            have h1 : (i, (π.symm (i, a)).2) = π.symm (i, a) := Prod.ext (hpres_symm (i, a)).symm rfl
            rw [h1, Equiv.apply_symm_apply] }, Finset.mem_univ _, ?_⟩
      exact Equiv.ext fun ⟨i, a⟩ => Prod.ext (hpres (i, a)).symm rfl
    · push Not at hpres
      rcases hpres with ⟨⟨i, a⟩, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (i, a)) ?_
      have h := h0 (π (i, a)).1 i hne (π (i, a)).2 a
      rw [Prod.mk.eta] at h
      exact h
  rw [hsub, Finset.sum_image (fun f _ g _ h => hφ_inj h)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

open scoped ComplexOrder in
lemma c2_block_perm_posSemidef (m k : ℕ)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) (hA : A.PosSemidef) :
    (FullOldProblems.blockPermanentMatrix A).PosSemidef := by
  rcases c2_posSemidef_exists_gram hA with ⟨X, rfl⟩
  let Y : Matrix (Fin m) (Fin k → Fin m × Fin k) ℂ :=
    fun i f => ∑ τ : Equiv.Perm (Fin k), ∏ a : Fin k, X (i, τ a) (f a)
  let c : ℝ := (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr Fintype.card_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hYY : (Y * Y.conjTranspose).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Y.conjTranspose
    simpa only [Matrix.conjTranspose_conjTranspose] using h
  have hmat : c • FullOldProblems.blockPermanentMatrix (X * X.conjTranspose) = Y * Y.conjTranspose := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, FullOldProblems.blockPermanentMatrix]
    have hblk :
        FullOldProblems.matrixBlock (X * X.conjTranspose) i j =
          Matrix.of (fun (a : Fin k) (r : Fin m × Fin k) => X (i, a) r) *
          (Matrix.of (fun (b : Fin k) (r : Fin m × Fin k) => X (j, b) r)).conjTranspose := by
      ext a b
      simp only [FullOldProblems.matrixBlock, Matrix.of_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Complex.star_def]
    rw [hblk]
    have hgram := c2_sym_tensor_gram_perm
      (Matrix.of (fun (a : Fin k) (r : Fin m × Fin k) => X (i, a) r))
      (Matrix.of (fun (b : Fin k) (r : Fin m × Fin k) => X (j, b) r))
    have hc_eq : (c : ℂ) = ((Fintype.card (Equiv.Perm (Fin k)) : ℕ) : ℂ) := by
      simp only [c, Complex.ofReal_natCast]
    rw [hc_eq, hgram, Matrix.mul_apply]
    simp only [Matrix.of_apply, Y]
    rfl
  have hscaled : (c⁻¹ • (Y * Y.conjTranspose)).PosSemidef :=
    hYY.smul (inv_nonneg.mpr (le_of_lt hc_pos))
  rw [← hmat, inv_smul_smul₀ hc_ne] at hscaled
  exact hscaled

lemma c2_factorial_block_le (m k : ℕ) (hk : 1 ≤ k) :
    m.factorial * (k.factorial) ^ m ≤ (m * k).factorial := by
  cases k with
  | zero => omega
  | succ k' =>
    induction m with
    | zero => simp only [Nat.factorial_zero, pow_zero, mul_one, zero_mul, le_refl]
    | succ m ih =>
      have hN : (m + 1) * (k' + 1) = m * (k' + 1) + k' + 1 := by ring
      have hbin1 :
          Nat.choose ((m + 1) * (k' + 1)) (k' + 1) * (k' + 1).factorial * (m * (k' + 1)).factorial =
            ((m + 1) * (k' + 1)).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial
          (show k' + 1 ≤ (m + 1) * (k' + 1) by nlinarith)
        have hsub : (m + 1) * (k' + 1) - (k' + 1) = m * (k' + 1) := by
          have : (m + 1) * (k' + 1) = m * (k' + 1) + (k' + 1) := by ring
          omega
        rwa [hsub] at h
      have hbin2 :
          Nat.choose (m * (k' + 1) + k') k' * k'.factorial * (m * (k' + 1)).factorial =
            (m * (k' + 1) + k').factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial
          (show k' ≤ m * (k' + 1) + k' by omega)
        have hsub : m * (k' + 1) + k' - k' = m * (k' + 1) := by omega
        rwa [hsub] at h
      have hchoose :
          (m + 1) * Nat.choose (m * (k' + 1) + k') k' =
            Nat.choose ((m + 1) * (k' + 1)) (k' + 1) := by
        have hprod :
            (m + 1) * Nat.choose (m * (k' + 1) + k') k' *
                ((k' + 1) * k'.factorial * (m * (k' + 1)).factorial) =
              Nat.choose ((m + 1) * (k' + 1)) (k' + 1) *
                ((k' + 1) * k'.factorial * (m * (k' + 1)).factorial) := by
          calc
            (m + 1) * Nat.choose (m * (k' + 1) + k') k' *
                ((k' + 1) * k'.factorial * (m * (k' + 1)).factorial)
              = (m + 1) * (k' + 1) *
                  (Nat.choose (m * (k' + 1) + k') k' * k'.factorial * (m * (k' + 1)).factorial) := by ring
            _ = (m * (k' + 1) + k' + 1) * (m * (k' + 1) + k').factorial := by rw [hbin2, hN]
            _ = (m * (k' + 1) + k' + 1).factorial := (Nat.factorial_succ _).symm
            _ = ((m + 1) * (k' + 1)).factorial := by rw [← hN]
            _ = Nat.choose ((m + 1) * (k' + 1)) (k' + 1) * (k' + 1).factorial * (m * (k' + 1)).factorial := hbin1.symm
            _ = Nat.choose ((m + 1) * (k' + 1)) (k' + 1) *
                  ((k' + 1) * k'.factorial * (m * (k' + 1)).factorial) := by
                rw [Nat.factorial_succ]; ring
        have hpos_fac : 0 < (k' + 1) * k'.factorial * (m * (k' + 1)).factorial :=
          Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k') (Nat.factorial_pos k')) (Nat.factorial_pos _)
        exact Nat.eq_of_mul_eq_mul_right hpos_fac hprod
      have hpos : 1 ≤ Nat.choose (m * (k' + 1) + k') k' :=
        Nat.choose_pos (Nat.le_add_left k' (m * (k' + 1)))
      have hm1 : m + 1 ≤ Nat.choose ((m + 1) * (k' + 1)) (k' + 1) := by
        calc
          m + 1 = (m + 1) * 1 := (mul_one _).symm
          _ ≤ (m + 1) * Nat.choose (m * (k' + 1) + k') k' := Nat.mul_le_mul_left _ hpos
          _ = Nat.choose ((m + 1) * (k' + 1)) (k' + 1) := hchoose
      calc
        (m + 1).factorial * ((k' + 1).factorial) ^ (m + 1)
          = (m + 1) * (k' + 1).factorial * (m.factorial * ((k' + 1).factorial) ^ m) := by
              rw [Nat.factorial_succ, pow_succ]
              ring
        _ ≤ (m + 1) * (k' + 1).factorial * (m * (k' + 1)).factorial :=
              Nat.mul_le_mul_left _ ih
        _ ≤ Nat.choose ((m + 1) * (k' + 1)) (k' + 1) * (k' + 1).factorial * (m * (k' + 1)).factorial :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm1)
        _ = ((m + 1) * (k' + 1)).factorial := hbin1

lemma c2_perm_smul {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (M : Matrix n n ℂ) :
    (c • M).permanent = c ^ Fintype.card n * M.permanent := by
  change ∑ σ : Equiv.Perm n, ∏ i : n, (c * M (σ i) i) =
    c ^ Fintype.card n * ∑ σ : Equiv.Perm n, ∏ i : n, M (σ i) i
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

lemma c2_rank_one_perm {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    (Matrix.of (fun i j : n => v i * starRingEnd ℂ (v j))).permanent =
      ((Fintype.card n).factorial : ℂ) * ∏ i : n, ((Complex.normSq (v i) : ℝ) : ℂ) := by
  change ∑ σ : Equiv.Perm n, ∏ i : n, (v (σ i) * starRingEnd ℂ (v i)) = _
  have hterm :
      ∀ σ : Equiv.Perm n,
        ∏ i : n, (v (σ i) * starRingEnd ℂ (v i)) =
          ∏ i : n, ((Complex.normSq (v i) : ℝ) : ℂ) := by
    intro σ
    rw [Finset.prod_mul_distrib, Fintype.prod_equiv σ _ _ (fun _ => rfl), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Complex.mul_conj (v i)
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

open scoped ComplexOrder in
lemma c2_rank_one_block_perm_le (m k : ℕ) (hk : 1 ≤ k) (v : Fin m × Fin k → ℂ) :
    (FullOldProblems.blockPermanentMatrix
      (Matrix.of (fun p q : Fin m × Fin k => v p * starRingEnd ℂ (v q)))).permanent ≤
    (Matrix.of (fun p q : Fin m × Fin k => v p * starRingEnd ℂ (v q))).permanent := by
  let A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ :=
    Matrix.of (fun p q => v p * starRingEnd ℂ (v q))
  have hA : A.permanent =
      ((m * k).factorial : ℂ) * ∏ p : Fin m × Fin k, ((Complex.normSq (v p) : ℝ) : ℂ) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using c2_rank_one_perm v
  have hBmat :
      FullOldProblems.blockPermanentMatrix A =
        (k.factorial : ℂ) •
          Matrix.of (fun i j : Fin m => (∏ a : Fin k, v (i, a)) * starRingEnd ℂ (∏ a : Fin k, v (j, a))) := by
    ext i j
    simp only [FullOldProblems.blockPermanentMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    change ∑ τ : Equiv.Perm (Fin k), ∏ a : Fin k, (v (i, τ a) * starRingEnd ℂ (v (j, a))) = _
    have hterm :
        ∀ τ : Equiv.Perm (Fin k),
          ∏ a : Fin k, (v (i, τ a) * starRingEnd ℂ (v (j, a))) =
            (∏ a : Fin k, v (i, a)) * starRingEnd ℂ (∏ a : Fin k, v (j, a)) := by
      intro τ
      have hτ : ∏ a : Fin k, v (i, τ a) = ∏ a : Fin k, v (i, a) :=
        Fintype.prod_equiv τ (fun a => v (i, τ a)) (fun a => v (i, a)) (fun _ => rfl)
      rw [Finset.prod_mul_distrib, hτ, map_prod]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hBperm :
      (FullOldProblems.blockPermanentMatrix A).permanent =
        ((m.factorial * k.factorial ^ m : ℕ) : ℂ) *
          ∏ p : Fin m × Fin k, ((Complex.normSq (v p) : ℝ) : ℂ) := by
    rw [hBmat, c2_perm_smul, c2_rank_one_perm (fun i : Fin m => ∏ a : Fin k, v (i, a))]
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    have hprod :
        ∏ i : Fin m, ((Complex.normSq (∏ a : Fin k, v (i, a)) : ℝ) : ℂ) =
          ∏ p : Fin m × Fin k, ((Complex.normSq (v p) : ℝ) : ℂ) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_prod, Complex.ofReal_prod]
    rw [hprod]
    ring
  rw [hA, hBperm]
  have hP_eq :
      ∏ p : Fin m × Fin k, ((Complex.normSq (v p) : ℝ) : ℂ) =
        ((∏ p : Fin m × Fin k, Complex.normSq (v p) : ℝ) : ℂ) :=
    (Complex.ofReal_prod _ _).symm
  rw [hP_eq]
  have hcastL :
      ((m.factorial * k.factorial ^ m : ℕ) : ℂ) * ((∏ p : Fin m × Fin k, Complex.normSq (v p) : ℝ) : ℂ) =
        (((m.factorial * k.factorial ^ m : ℕ) : ℝ) * (∏ p : Fin m × Fin k, Complex.normSq (v p)) : ℝ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  have hcastR :
      ((m * k).factorial : ℂ) * ((∏ p : Fin m × Fin k, Complex.normSq (v p) : ℝ) : ℂ) =
        (((m * k).factorial : ℝ) * (∏ p : Fin m × Fin k, Complex.normSq (v p)) : ℝ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [hcastL, hcastR, Complex.le_def]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  have hP_nonneg : 0 ≤ ∏ p : Fin m × Fin k, Complex.normSq (v p) :=
    Finset.prod_nonneg fun p _ => Complex.normSq_nonneg (v p)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c2_factorial_block_le m k hk)) hP_nonneg

lemma c2_perm_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    M.conjTranspose.permanent = starRingEnd ℂ M.permanent := by
  change ∑ σ : Equiv.Perm n, ∏ i : n, starRingEnd ℂ (M i (σ i)) =
    starRingEnd ℂ (∑ σ : Equiv.Perm n, ∏ i : n, M (σ i) i)
  rw [map_sum]
  simp_rw [map_prod]
  let invE : Equiv.Perm n ≃ Equiv.Perm n :=
    { toFun := fun σ => σ⁻¹
      invFun := fun σ => σ⁻¹
      left_inv := inv_inv
      right_inv := inv_inv }
  refine Fintype.sum_equiv invE _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp only [invE, Equiv.coe_fn_mk, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

lemma c2_perm_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  change ∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, M (σ i) i = _
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro ⟨v, hv⟩
    match v, hv with
    | 0, _ => left; rfl
    | 1, _ => right; rfl
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hfin2 (σ 0) with h0 | h0
    · left
      refine Equiv.ext fun i => ?_
      rcases hfin2 i with rfl | rfl
      · exact h0
      · rcases hfin2 (σ 1) with h1 | h1
        · exact False.elim (Fin.zero_ne_one (σ.injective (h0.trans h1.symm)))
        · exact h1
    · right
      refine Equiv.ext fun i => ?_
      rcases hfin2 i with rfl | rfl
      · exact h0
      · rcases hfin2 (σ 1) with h1 | h1
        · exact h1
        · exact False.elim (Fin.zero_ne_one (σ.injective (h0.trans h1.symm)))
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := congr_arg (fun e : Equiv.Perm (Fin 2) => e 0) h
    simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left] at h0
    exact Fin.zero_ne_one h0
  rw [huniv, Finset.sum_pair hne]
  simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma c2_matrixBlock_conjTranspose (m k : ℕ)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) (hA : A.IsHermitian) (i j : Fin m) :
    FullOldProblems.matrixBlock A j i = (FullOldProblems.matrixBlock A i j).conjTranspose := by
  ext a b
  simp only [FullOldProblems.matrixBlock, Matrix.conjTranspose_apply]
  have h := congr_fun (congr_fun hA.eq (j, a)) (i, b)
  simp only [Matrix.conjTranspose_apply] at h
  exact h.symm

open scoped ComplexOrder in
lemma c2_matrixBlock_posSemidef (m k : ℕ)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) (hA : A.PosSemidef) (i : Fin m) :
    (FullOldProblems.matrixBlock A i i).PosSemidef := by
  rcases c2_posSemidef_exists_gram hA with ⟨X, rfl⟩
  let Xi : Matrix (Fin k) (Fin m × Fin k) ℂ := fun a r => X (i, a) r
  have hblk : FullOldProblems.matrixBlock (X * X.conjTranspose) i i = Xi * Xi.conjTranspose := by
    ext a b
    simp only [FullOldProblems.matrixBlock, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  rw [hblk]
  have h := Matrix.posSemidef_conjTranspose_mul_self Xi.conjTranspose
  simpa only [Matrix.conjTranspose_conjTranspose] using h

lemma c2_block_perm_m2_formula (k : ℕ)
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (hA : A.IsHermitian) :
    (FullOldProblems.blockPermanentMatrix A).permanent =
      (FullOldProblems.matrixBlock A 0 0).permanent *
        (FullOldProblems.matrixBlock A 1 1).permanent +
      ((Complex.normSq (FullOldProblems.matrixBlock A 0 1).permanent : ℝ) : ℂ) := by
  rw [c2_perm_fin2]
  simp only [FullOldProblems.blockPermanentMatrix]
  rw [c2_matrixBlock_conjTranspose 2 k A hA 0 1, c2_perm_conjTranspose,
    mul_comm (starRingEnd ℂ _), Complex.mul_conj]

def c2_crossCount (k : ℕ) (π : Equiv.Perm (Fin 2 × Fin k)) : ℕ :=
  (Finset.univ.filter fun a : Fin k => (π (0, a)).1 = 1).card

def c2_crossStratum (k : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (r : ℕ) : ℂ :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 2 × Fin k) => c2_crossCount k π = r),
    ∏ p : Fin 2 × Fin k, A (π p) p

lemma c2_m2_perm_eq_sum_strata (k : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    A.permanent = ∑ r ∈ Finset.range (k + 1), c2_crossStratum k A r := by
  change ∑ π : Equiv.Perm (Fin 2 × Fin k), ∏ p : Fin 2 × Fin k, A (π p) p = _
  symm
  refine Finset.sum_fiberwise_of_maps_to (fun π _ => ?_) _
  rw [Finset.mem_range, Nat.lt_succ_iff]
  calc
    c2_crossCount k π ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := Fintype.card_fin k

open scoped ComplexOrder in
lemma c2_target_of_open_gap
    (h_ineq : ∀ (m k : ℕ), 2 ≤ m → 2 ≤ k →
      ∀ (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ), A.PosSemidef →
        (FullOldProblems.blockPermanentMatrix A).permanent.re ≤ A.permanent.re)
    (h_eq : ∀ (m k : ℕ), 2 ≤ m → 2 ≤ k →
      ∀ (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ), A.PosSemidef →
        (∀ i : Fin m, (FullOldProblems.matrixBlock A i i).PosDef) →
        A.permanent = (FullOldProblems.blockPermanentMatrix A).permanent →
        ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0) :
    FullOldProblems.MarcusBlockPermanent := by
  intro m k hm hk A hA
  by_cases hm1 : m = 1
  · subst hm1
    have heq := c1_m_eq_one k A
    refine ⟨le_of_eq heq, fun _ _ => ⟨fun _ i j hij => False.elim (hij (Subsingleton.elim i j)), fun _ => heq.symm⟩⟩
  · by_cases hk1 : k = 1
    · subst hk1
      have heq := c1_k_eq_one m A
      refine ⟨le_of_eq heq, fun hk2 => False.elim (by omega)⟩
    · have hm2 : 2 ≤ m := by omega
      have hk2 : 2 ≤ k := by omega
      have hA_real := c2_psd_perm_nonneg hA
      have hB_real := c2_psd_perm_nonneg (c2_block_perm_posSemidef m k A hA)
      refine ⟨?_, fun _ hPD => ⟨h_eq m k hm2 hk2 A hA hPD, fun h0 => c2_block_diag_eq m k hk A h0⟩⟩
      rw [Complex.le_def]
      exact ⟨h_ineq m k hm2 hk2 A hA, hB_real.1.trans hA_real.1.symm⟩

lemma c3_probe_defs (k : ℕ) (π : Equiv.Perm (Fin 2 × Fin k))
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (r : ℕ) :
    (c2_crossCount k π = (Finset.univ.filter (fun a : Fin k => (π (0, a)).1 = 1)).card) ∧
    (c2_crossStratum k A r =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 2 × Fin k) => c2_crossCount k π = r),
        ∏ x : Fin 2 × Fin k, A (π x) x) := by
  exact ⟨rfl, rfl⟩

open scoped ComplexOrder in
lemma c3_trace_quad_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (Q₀ Q₁ Z : Matrix n n ℂ) (hQ₀ : Q₀.PosSemidef) (hQ₁ : Q₁.PosSemidef) :
    (Matrix.trace (Q₀ * Z * Q₁ * Z.conjTranspose)).im = 0 ∧
      0 ≤ (Matrix.trace (Q₀ * Z * Q₁ * Z.conjTranspose)).re := by
  obtain ⟨U, hU⟩ := c2_posSemidef_exists_gram hQ₀
  obtain ⟨V, hV⟩ := c2_posSemidef_exists_gram hQ₁
  have htr : Matrix.trace (Q₀ * Z * Q₁ * Z.conjTranspose) =
      Matrix.trace ((U.conjTranspose * Z * V) * (U.conjTranspose * Z * V).conjTranspose) := by
    rw [hU, hV]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [htr]
  have hsum : Matrix.trace ((U.conjTranspose * Z * V) * (U.conjTranspose * Z * V).conjTranspose) =
      ∑ i : n, ∑ j : n, ((Complex.normSq ((U.conjTranspose * Z * V) i j) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  rw [hsum]
  constructor
  · simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
  · simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

noncomputable def c3_subPerm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (U V : Finset (Fin k)) : ℂ :=
  ∑ e : {b // b ∈ V} ≃ {a // a ∈ U}, ∏ b : {b // b ∈ V}, M (e b).1 b.1

noncomputable def c3_finEquiv {k s : ℕ} (S : {S : Finset (Fin k) // S.card = s}) :
    Fin s ≃ {a // a ∈ S.1} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, S.2])).symm

noncomputable def c3_symVec {k s : ℕ} {ι : Type*} (X : Matrix (Fin k) ι ℂ)
    (U : {S : Finset (Fin k) // S.card = s}) (f : Fin s → ι) : ℂ :=
  starRingEnd ℂ (∑ σ : Equiv.Perm (Fin s), ∏ a : Fin s, X (c3_finEquiv U (σ a)).1 (f a))

lemma c3_subPerm_empty {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    c3_subPerm M ∅ ∅ = 1 := by
  unfold c3_subPerm
  have huniq : ∀ e : {b // b ∈ (∅ : Finset (Fin k))} ≃ {a // a ∈ (∅ : Finset (Fin k))},
      e = Equiv.refl _ := fun e => Equiv.ext fun x => (Finset.notMem_empty x.1 x.2).elim
  rw [Finset.sum_eq_single (Equiv.refl _)]
  · exact Finset.prod_empty
  · intro e _ he; exact (he (huniq e)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma c3_subPerm_singleton {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (a b : Fin k) :
    c3_subPerm M {a} {b} = M a b := by
  unfold c3_subPerm
  let e₀ : {x // x ∈ ({b} : Finset (Fin k))} ≃ {y // y ∈ ({a} : Finset (Fin k))} :=
    { toFun := fun _ => ⟨a, Finset.mem_singleton_self a⟩
      invFun := fun _ => ⟨b, Finset.mem_singleton_self b⟩
      left_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.2).symm
      right_inv := fun y => Subtype.ext (Finset.mem_singleton.mp y.2).symm }
  have huniq : ∀ e : {x // x ∈ ({b} : Finset (Fin k))} ≃ {y // y ∈ ({a} : Finset (Fin k))}, e = e₀ :=
    fun e => Equiv.ext fun x => Subtype.ext (Finset.mem_singleton.mp (e x).2)
  rw [Finset.sum_eq_single e₀]
  · rw [Finset.prod_eq_single ⟨b, Finset.mem_singleton_self b⟩]
    · rfl
    · intro x _ hx; exact (hx (Subtype.ext (Finset.mem_singleton.mp x.2))).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro e _ he; exact (he (huniq e)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

def c3_complSub {k r : ℕ} (S : {S : Finset (Fin k) // S.card = r}) :
    {U : Finset (Fin k) // U.card = k - r} :=
  ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]⟩

noncomputable def c3_Q0 (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    Matrix {S : Finset (Fin k) // S.card = r} {S : Finset (Fin k) // S.card = r} ℂ :=
  Matrix.of fun S S' => c3_subPerm (FullOldProblems.matrixBlock A 0 0) S'.1ᶜ S.1ᶜ

noncomputable def c3_Q1 (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    Matrix {S : Finset (Fin k) // S.card = r} {S : Finset (Fin k) // S.card = r} ℂ :=
  Matrix.of fun T T' => c3_subPerm (FullOldProblems.matrixBlock A 1 1) T'.1ᶜ T.1ᶜ

noncomputable def c3_Z (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    Matrix {S : Finset (Fin k) // S.card = r} {S : Finset (Fin k) // S.card = r} ℂ :=
  Matrix.of fun S' T => c3_subPerm (FullOldProblems.matrixBlock A 0 1) S'.1 T.1

def c3_mkPerm {k : ℕ} {S S' T T' : Finset (Fin k)}
    (e₀₀ : {a // a ∈ Sᶜ} ≃ {a // a ∈ S'ᶜ})
    (e₀₁ : {b // b ∈ T} ≃ {a // a ∈ S'})
    (e₁₁ : {b // b ∈ Tᶜ} ≃ {b // b ∈ T'ᶜ})
    (e₁₀ : {a // a ∈ S} ≃ {b // b ∈ T'}) : Equiv.Perm (Fin 2 × Fin k) where
  toFun p :=
    if p.1 = 0 then
      if ha : p.2 ∈ S then (1, (e₁₀ ⟨p.2, ha⟩).1)
      else (0, (e₀₀ ⟨p.2, Finset.mem_compl.mpr ha⟩).1)
    else
      if hb : p.2 ∈ T then (0, (e₀₁ ⟨p.2, hb⟩).1)
      else (1, (e₁₁ ⟨p.2, Finset.mem_compl.mpr hb⟩).1)
  invFun p :=
    if p.1 = 0 then
      if ha' : p.2 ∈ S' then (1, (e₀₁.symm ⟨p.2, ha'⟩).1)
      else (0, (e₀₀.symm ⟨p.2, Finset.mem_compl.mpr ha'⟩).1)
    else
      if hb' : p.2 ∈ T' then (0, (e₁₀.symm ⟨p.2, hb'⟩).1)
      else (1, (e₁₁.symm ⟨p.2, Finset.mem_compl.mpr hb'⟩).1)
  left_inv := by
    rintro ⟨i, a⟩
    fin_cases i
    · by_cases ha : a ∈ S
      · have hm : (e₁₀ ⟨a, ha⟩).1 ∈ T' := (e₁₀ ⟨a, ha⟩).2
        simp [ha, hm]
      · have hm : (e₀₀ ⟨a, Finset.mem_compl.mpr ha⟩).1 ∉ S' :=
          Finset.mem_compl.mp (e₀₀ ⟨a, Finset.mem_compl.mpr ha⟩).2
        simp [ha, hm]
    · by_cases hb : a ∈ T
      · have hm : (e₀₁ ⟨a, hb⟩).1 ∈ S' := (e₀₁ ⟨a, hb⟩).2
        simp [hb, hm]
      · have hm : (e₁₁ ⟨a, Finset.mem_compl.mpr hb⟩).1 ∉ T' :=
          Finset.mem_compl.mp (e₁₁ ⟨a, Finset.mem_compl.mpr hb⟩).2
        simp [hb, hm]
  right_inv := by
    rintro ⟨i, a⟩
    fin_cases i
    · by_cases ha' : a ∈ S'
      · have hm : (e₀₁.symm ⟨a, ha'⟩).1 ∈ T := (e₀₁.symm ⟨a, ha'⟩).2
        simp [ha', hm]
      · have hm : (e₀₀.symm ⟨a, Finset.mem_compl.mpr ha'⟩).1 ∉ S :=
          Finset.mem_compl.mp (e₀₀.symm ⟨a, Finset.mem_compl.mpr ha'⟩).2
        simp [ha', hm]
    · by_cases hb' : a ∈ T'
      · have hm : (e₁₀.symm ⟨a, hb'⟩).1 ∈ S := (e₁₀.symm ⟨a, hb'⟩).2
        simp [hb', hm]
      · have hm : (e₁₁.symm ⟨a, Finset.mem_compl.mpr hb'⟩).1 ∉ T :=
          Finset.mem_compl.mp (e₁₁.symm ⟨a, Finset.mem_compl.mpr hb'⟩).2
        simp [hb', hm]

lemma c3_mkPerm_crossCount {k : ℕ} {S S' T T' : Finset (Fin k)}
    (e₀₀ : {a // a ∈ Sᶜ} ≃ {a // a ∈ S'ᶜ})
    (e₀₁ : {b // b ∈ T} ≃ {a // a ∈ S'})
    (e₁₁ : {b // b ∈ Tᶜ} ≃ {b // b ∈ T'ᶜ})
    (e₁₀ : {a // a ∈ S} ≃ {b // b ∈ T'}) :
    c2_crossCount k (c3_mkPerm e₀₀ e₀₁ e₁₁ e₁₀) = S.card := by
  have hfilt : Finset.univ.filter (fun a : Fin k => (c3_mkPerm e₀₀ e₀₁ e₁₁ e₁₀ (0, a)).1 = 1) = S := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c3_mkPerm, Equiv.coe_fn_mk, ↓reduceIte]
    by_cases ha : a ∈ S <;> simp [ha]
  exact congrArg Finset.card hfilt

lemma c3_mkPerm_prod {k : ℕ} {S S' T T' : Finset (Fin k)}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (e₀₀ : {a // a ∈ Sᶜ} ≃ {a // a ∈ S'ᶜ})
    (e₀₁ : {b // b ∈ T} ≃ {a // a ∈ S'})
    (e₁₁ : {b // b ∈ Tᶜ} ≃ {b // b ∈ T'ᶜ})
    (e₁₀ : {a // a ∈ S} ≃ {b // b ∈ T'}) :
    (∏ x : Fin 2 × Fin k, A (c3_mkPerm e₀₀ e₀₁ e₁₁ e₁₀ x) x) =
      (∏ a : {a // a ∈ Sᶜ}, FullOldProblems.matrixBlock A 0 0 (e₀₀ a).1 a.1) *
      (∏ b : {b // b ∈ T}, FullOldProblems.matrixBlock A 0 1 (e₀₁ b).1 b.1) *
      (∏ b : {b // b ∈ Tᶜ}, FullOldProblems.matrixBlock A 1 1 (e₁₁ b).1 b.1) *
      (∏ a : {a // a ∈ S}, FullOldProblems.matrixBlock A 1 0 (e₁₀ a).1 a.1) := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_two]
  have h0 : (∏ a : Fin k, A (c3_mkPerm e₀₀ e₀₁ e₁₁ e₁₀ (0, a)) (0, a)) =
      (∏ a : {a // a ∈ S}, FullOldProblems.matrixBlock A 1 0 (e₁₀ a).1 a.1) *
      (∏ a : {a // a ∈ Sᶜ}, FullOldProblems.matrixBlock A 0 0 (e₀₀ a).1 a.1) := by
    rw [← Finset.prod_mul_prod_compl S (fun a : Fin k => A (c3_mkPerm e₀₀ e₀₁ e₁₁ e₁₀ (0, a)) (0, a))]
    congr 1
    · rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [c3_mkPerm, Equiv.coe_fn_mk, ↓reduceIte, a.2, ↓reduceDIte, FullOldProblems.matrixBlock]
    · rw [← Finset.prod_coe_sort Sᶜ]
      refine Finset.prod_congr rfl fun a _ => ?_
      have ha : a.1 ∉ S := Finset.mem_compl.mp a.2
      simp only [c3_mkPerm, Equiv.coe_fn_mk, ↓reduceIte, ha, ↓reduceDIte, FullOldProblems.matrixBlock]
  have h1 : (∏ b : Fin k, A (c3_mkPerm e₀₀ e₀₁ e₁₁ e₁₀ (1, b)) (1, b)) =
      (∏ b : {b // b ∈ T}, FullOldProblems.matrixBlock A 0 1 (e₀₁ b).1 b.1) *
      (∏ b : {b // b ∈ Tᶜ}, FullOldProblems.matrixBlock A 1 1 (e₁₁ b).1 b.1) := by
    rw [← Finset.prod_mul_prod_compl T (fun b : Fin k => A (c3_mkPerm e₀₀ e₀₁ e₁₁ e₁₀ (1, b)) (1, b))]
    congr 1
    · rw [← Finset.prod_coe_sort T]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp only [c3_mkPerm, Equiv.coe_fn_mk, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
        b.2, ↓reduceDIte, FullOldProblems.matrixBlock]
    · rw [← Finset.prod_coe_sort Tᶜ]
      refine Finset.prod_congr rfl fun b _ => ?_
      have hb : b.1 ∉ T := Finset.mem_compl.mp b.2
      simp only [c3_mkPerm, Equiv.coe_fn_mk, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
        hb, ↓reduceDIte, FullOldProblems.matrixBlock]
  rw [h0, h1]
  ring

def c3_buildPerm (k r : ℕ)
    (x : Σ (S S' T T' : {X : Finset (Fin k) // X.card = r}),
      ({a // a ∈ S.1ᶜ} ≃ {a // a ∈ S'.1ᶜ}) ×
      ({b // b ∈ T.1} ≃ {a // a ∈ S'.1}) ×
      ({b // b ∈ T.1ᶜ} ≃ {b // b ∈ T'.1ᶜ}) ×
      ({a // a ∈ S.1} ≃ {b // b ∈ T'.1})) :
    {π : Equiv.Perm (Fin 2 × Fin k) // c2_crossCount k π = r} :=
  ⟨c3_mkPerm x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2,
    by rw [c3_mkPerm_crossCount, x.1.2]⟩

lemma c4_check_subPerm_type {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (U V : Finset (Fin k)) :
    c3_subPerm M U V = ∑ e : {b // b ∈ V} ≃ {a // a ∈ U}, ∏ b, M (e b).1 b.1 := by
  rfl

lemma c4_check_Q0_type (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (S S' : {X : Finset (Fin k) // X.card = r}) :
    c3_Q0 k r A S S' = c3_subPerm (FullOldProblems.matrixBlock A 0 0) S'.1ᶜ S.1ᶜ := by
  rfl

lemma c4_check_Q1_type (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (T T' : {X : Finset (Fin k) // X.card = r}) :
    c3_Q1 k r A T T' = c3_subPerm (FullOldProblems.matrixBlock A 1 1) T'.1ᶜ T.1ᶜ := by
  rfl

lemma c4_check_Z_type (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (S' T : {X : Finset (Fin k) // X.card = r}) :
    c3_Z k r A S' T = c3_subPerm (FullOldProblems.matrixBlock A 0 1) S'.1 T.1 := by
  rfl

lemma c4_subPerm_conjTranspose {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (U V : Finset (Fin k)) :
    c3_subPerm M.conjTranspose U V = starRingEnd ℂ (c3_subPerm M V U) := by
  simp only [c3_subPerm, map_sum, map_prod]
  refine Fintype.sum_equiv
    { toFun := Equiv.symm
      invFun := Equiv.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ ?_
  intro e
  refine Fintype.prod_equiv e _ _ ?_
  intro b
  simp only [Matrix.conjTranspose_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply, RCLike.star_def]

lemma c5_subPerm_univ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    c3_subPerm M Finset.univ Finset.univ = M.permanent := by
  rw [c4_check_subPerm_type, Matrix.permanent]
  let eU : {a : Fin k // a ∈ (Finset.univ : Finset (Fin k))} ≃ Fin k :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  let Φ : ({b // b ∈ (Finset.univ : Finset (Fin k))} ≃ {a // a ∈ (Finset.univ : Finset (Fin k))}) ≃
      Equiv.Perm (Fin k) :=
    Equiv.equivCongr eU eU
  refine Fintype.sum_equiv Φ _ _ (fun e => ?_)
  refine Fintype.prod_equiv eU _ _ (fun b => ?_)
  simp [Φ, eU]

lemma c5_trace_self_mul_conjTranspose_re {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) :
    (Z * Z.conjTranspose).trace.re = ∑ i : n, ∑ j : n, Complex.normSq (Z i j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show star (Z i j) = starRingEnd ℂ (Z i j) from rfl]
  rw [Complex.mul_conj]
  simp

lemma c5_eq_zero_by_trace_mul_conjTranspose_re {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (h : (Z * Z.conjTranspose).trace.re = 0) :
    ∀ i j : n, Z i j = 0 := by
  rw [c5_trace_self_mul_conjTranspose_re] at h
  have h1 : ∀ i ∈ (Finset.univ : Finset n), ∑ j : n, Complex.normSq (Z i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))).mp h
  intro i j
  have h2 : ∀ j ∈ (Finset.univ : Finset n), Complex.normSq (Z i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp
      (h1 i (Finset.mem_univ i))
  exact Complex.normSq_eq_zero.mp (h2 j (Finset.mem_univ j))

open scoped ComplexOrder in
lemma c5_gram_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (G : Matrix ι κ ℂ) : (G * G.conjTranspose).PosSemidef := by
  simpa [Matrix.conjTranspose_conjTranspose] using
    Matrix.posSemidef_conjTranspose_mul_self G.conjTranspose

lemma c5_probe_complSub {k r : ℕ} (S : {X : Finset (Fin k) // X.card = r}) :
    (c3_complSub S).1 = S.1ᶜ := by
  rfl

lemma c5_eq_zero_of_trace_self_mul_conjTranspose_re {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (h : (Z * Z.conjTranspose).trace.re = 0) :
    ∀ i j : n, Z i j = 0 := by
  rw [c5_trace_self_mul_conjTranspose_re] at h
  have h1 : ∀ i ∈ (Finset.univ : Finset n), ∑ j : n, Complex.normSq (Z i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))).mp h
  intro i j
  have h2 : ∀ j ∈ (Finset.univ : Finset n), Complex.normSq (Z i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp
      (h1 i (Finset.mem_univ i))
  exact Complex.normSq_eq_zero.mp (h2 j (Finset.mem_univ j))

lemma c6_subPerm_eq_submatrix_perm {k d : ℕ} (M : Matrix (Fin k) (Fin k) ℂ)
    (U V : {X : Finset (Fin k) // X.card = d}) :
    c3_subPerm M U.1 V.1 =
      (M.submatrix (fun i : Fin d => (U.1.orderIsoOfFin U.2 i).1)
                   (fun j : Fin d => (V.1.orderIsoOfFin V.2 j).1)).permanent := by
  rw [c4_check_subPerm_type, Matrix.permanent]
  let eU : Fin d ≃ {a // a ∈ U.1} := (U.1.orderIsoOfFin U.2).toEquiv
  let eV : Fin d ≃ {b // b ∈ V.1} := (V.1.orderIsoOfFin V.2).toEquiv
  let Φ : ({b // b ∈ V.1} ≃ {a // a ∈ U.1}) ≃ Equiv.Perm (Fin d) :=
    { toFun := fun e => (eV.trans e).trans eU.symm
      invFun := fun σ => (eV.symm.trans σ).trans eU
      left_inv := fun e => by ext b; simp
      right_inv := fun σ => by ext i; simp }
  refine Fintype.sum_equiv Φ _ _ (fun e => ?_)
  rw [← eV.prod_comp]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h1 : (U.1.orderIsoOfFin U.2 ((Φ e) i)).1 = (e (eV i)).1 := by
    change (eU (eU.symm (e (eV i)))).1 = (e (eV i)).1
    rw [eU.apply_symm_apply]
  simp only [Matrix.submatrix_apply, h1]
  rfl

lemma c6_subPerm_gram {k d : ℕ} {ι : Type*} [Fintype ι]
    (X : Matrix (Fin k) ι ℂ)
    (U V : {W : Finset (Fin k) // W.card = d}) :
    ((d.factorial : ℕ) : ℂ) * c3_subPerm (X * X.conjTranspose) U.1 V.1 =
      ∑ f : Fin d → ι,
        (∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, X (U.1.orderIsoOfFin U.2 (σ i)).1 (f i)) *
        starRingEnd ℂ (∑ ρ : Equiv.Perm (Fin d), ∏ i : Fin d, X (V.1.orderIsoOfFin V.2 (ρ i)).1 (f i)) := by
  rw [c6_subPerm_eq_submatrix_perm]
  let αU : Fin d → Fin k := fun i => (U.1.orderIsoOfFin U.2 i).1
  let αV : Fin d → Fin k := fun i => (V.1.orderIsoOfFin V.2 i).1
  have hsub : (X * X.conjTranspose).submatrix αU αV =
      (X.submatrix αU id) * (X.submatrix αV id).conjTranspose := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]
  rw [hsub]
  have hcard : Fintype.card (Equiv.Perm (Fin d)) = d.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  simpa only [Matrix.submatrix_apply, id_eq, αU, αV] using
    c2_sym_tensor_gram_perm (X.submatrix αU id) (X.submatrix αV id)

open scoped ComplexOrder in
lemma c6_compound_posSemidef {k d : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.PosSemidef) :
    (Matrix.of fun U V : {X : Finset (Fin k) // X.card = d} => c3_subPerm M U.1 V.1).PosSemidef := by
  obtain ⟨X, rfl⟩ := c2_posSemidef_exists_gram hM
  let c : ℝ := (Real.sqrt (d.factorial : ℝ))⁻¹
  let G : Matrix {X : Finset (Fin k) // X.card = d} (Fin d → Fin k) ℂ :=
    Matrix.of fun U f =>
      (c : ℂ) * ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, X (U.1.orderIsoOfFin U.2 (σ i)).1 (f i)
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hc_sq : (c : ℂ) * starRingEnd ℂ (c : ℂ) * ((d.factorial : ℕ) : ℂ) = 1 := by
    rw [Complex.conj_ofReal]
    have h1 : c * c * (d.factorial : ℝ) = 1 := by
      dsimp only [c]
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hfac_pos), inv_mul_cancel₀ (ne_of_gt hfac_pos)]
    exact_mod_cast h1
  have hG : (Matrix.of fun U V : {X : Finset (Fin k) // X.card = d} =>
      c3_subPerm (X * X.conjTranspose) U.1 V.1) = G * G.conjTranspose := by
    ext U V
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, G]
    have hterm : ∀ f : Fin d → Fin k,
        (c : ℂ) * (∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, X (U.1.orderIsoOfFin U.2 (σ i)).1 (f i)) *
          star ((c : ℂ) * ∑ ρ : Equiv.Perm (Fin d), ∏ i : Fin d, X (V.1.orderIsoOfFin V.2 (ρ i)).1 (f i)) =
        ((c : ℂ) * starRingEnd ℂ (c : ℂ)) *
          ((∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, X (U.1.orderIsoOfFin U.2 (σ i)).1 (f i)) *
          starRingEnd ℂ (∑ ρ : Equiv.Perm (Fin d), ∏ i : Fin d, X (V.1.orderIsoOfFin V.2 (ρ i)).1 (f i))) := by
      intro f
      change (c : ℂ) * _ * starRingEnd ℂ ((c : ℂ) * _) = _
      rw [map_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← c6_subPerm_gram]
    rw [← mul_assoc, hc_sq, one_mul]
  rw [hG]
  exact c5_gram_posSemidef G

open scoped ComplexOrder in
lemma c6_compound_transpose_posSemidef {k d : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.PosSemidef) :
    (Matrix.of fun U V : {X : Finset (Fin k) // X.card = d} => c3_subPerm M V.1 U.1).PosSemidef := by
  obtain ⟨X, rfl⟩ := c2_posSemidef_exists_gram hM
  let c : ℝ := (Real.sqrt (d.factorial : ℝ))⁻¹
  let G : Matrix {X : Finset (Fin k) // X.card = d} (Fin d → Fin k) ℂ :=
    Matrix.of fun U f =>
      (c : ℂ) * starRingEnd ℂ (∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, X (U.1.orderIsoOfFin U.2 (σ i)).1 (f i))
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hc_sq : (c : ℂ) * starRingEnd ℂ (c : ℂ) * ((d.factorial : ℕ) : ℂ) = 1 := by
    rw [Complex.conj_ofReal]
    have h1 : c * c * (d.factorial : ℝ) = 1 := by
      dsimp only [c]
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hfac_pos), inv_mul_cancel₀ (ne_of_gt hfac_pos)]
    exact_mod_cast h1
  have hG : (Matrix.of fun U V : {X : Finset (Fin k) // X.card = d} =>
      c3_subPerm (X * X.conjTranspose) V.1 U.1) = G * G.conjTranspose := by
    ext U V
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, G]
    have hterm : ∀ f : Fin d → Fin k,
        (c : ℂ) * starRingEnd ℂ (∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, X (U.1.orderIsoOfFin U.2 (σ i)).1 (f i)) *
          star ((c : ℂ) * starRingEnd ℂ (∑ ρ : Equiv.Perm (Fin d), ∏ i : Fin d, X (V.1.orderIsoOfFin V.2 (ρ i)).1 (f i))) =
        ((c : ℂ) * starRingEnd ℂ (c : ℂ)) *
          ((∑ ρ : Equiv.Perm (Fin d), ∏ i : Fin d, X (V.1.orderIsoOfFin V.2 (ρ i)).1 (f i)) *
          starRingEnd ℂ (∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, X (U.1.orderIsoOfFin U.2 (σ i)).1 (f i))) := by
      intro f
      change (c : ℂ) * _ * starRingEnd ℂ ((c : ℂ) * _) = _
      rw [map_mul, Complex.conj_conj]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← c6_subPerm_gram]
    rw [← mul_assoc, hc_sq, one_mul]
  rw [hG]
  exact c5_gram_posSemidef G

open scoped ComplexOrder in
lemma c6_Q0_posSemidef (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : A.PosSemidef) : (c3_Q0 k r A).PosSemidef := by
  have hM : (FullOldProblems.matrixBlock A 0 0).PosSemidef :=
    c2_matrixBlock_posSemidef 2 k A hA 0
  have hC := c6_compound_transpose_posSemidef (d := k - r) (FullOldProblems.matrixBlock A 0 0) hM
  have heq : c3_Q0 k r A =
      (Matrix.of fun U V : {X : Finset (Fin k) // X.card = k - r} =>
        c3_subPerm (FullOldProblems.matrixBlock A 0 0) V.1 U.1).submatrix c3_complSub c3_complSub := by
    ext S S'
    rw [c4_check_Q0_type, Matrix.submatrix_apply, Matrix.of_apply, c5_probe_complSub, c5_probe_complSub]
  rw [heq]
  exact hC.submatrix c3_complSub

open scoped ComplexOrder in
lemma c6_Q1_posSemidef (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : A.PosSemidef) : (c3_Q1 k r A).PosSemidef := by
  have hM : (FullOldProblems.matrixBlock A 1 1).PosSemidef :=
    c2_matrixBlock_posSemidef 2 k A hA 1
  have hC := c6_compound_transpose_posSemidef (d := k - r) (FullOldProblems.matrixBlock A 1 1) hM
  have heq : c3_Q1 k r A =
      (Matrix.of fun U V : {X : Finset (Fin k) // X.card = k - r} =>
        c3_subPerm (FullOldProblems.matrixBlock A 1 1) V.1 U.1).submatrix c3_complSub c3_complSub := by
    ext T T'
    rw [c4_check_Q1_type, Matrix.submatrix_apply, Matrix.of_apply, c5_probe_complSub, c5_probe_complSub]
  rw [heq]
  exact hC.submatrix c3_complSub

lemma c7_buildPerm_bijective (k r : ℕ) :
    Function.Bijective (c3_buildPerm k r) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hnot1 : ∀ x : Fin 2, x ≠ 1 → x = 0 := fun x hx => (hfin2 x).resolve_right hx
  have hnot0 : ∀ x : Fin 2, x ≠ 0 → x = 1 := fun x hx => (hfin2 x).resolve_left hx
  constructor
  · intro x y hxy
    rcases x with ⟨S₁, S'₁, T₁, T'₁, e₀₀₁, e₀₁₁, e₁₁₁, e₁₀₁⟩
    rcases y with ⟨S₂, S'₂, T₂, T'₂, e₀₀₂, e₀₁₂, e₁₁₂, e₁₀₂⟩
    have hperm : c3_mkPerm e₀₀₁ e₀₁₁ e₁₁₁ e₁₀₁ = c3_mkPerm e₀₀₂ e₀₁₂ e₁₁₂ e₁₀₂ :=
      congrArg Subtype.val hxy
    have hS : S₁ = S₂ := by
      apply Subtype.ext; ext a
      have h1 := congrArg (fun f : Equiv.Perm (Fin 2 × Fin k) => (f (0, a)).1) hperm
      simp only [c3_mkPerm, Equiv.coe_fn_mk, ite_true] at h1
      by_cases ha1 : a ∈ S₁.1 <;> by_cases ha2 : a ∈ S₂.1 <;> simp_all
    have hT : T₁ = T₂ := by
      apply Subtype.ext; ext b
      have h1 := congrArg (fun f : Equiv.Perm (Fin 2 × Fin k) => (f (1, b)).1) hperm
      simp only [c3_mkPerm, Equiv.coe_fn_mk, h10, ite_false] at h1
      by_cases hb1 : b ∈ T₁.1 <;> by_cases hb2 : b ∈ T₂.1 <;> simp_all
    have hS' : S'₁ = S'₂ := by
      apply Subtype.ext; ext a'
      have h1 := congrArg (fun f : Equiv.Perm (Fin 2 × Fin k) => (f.symm (0, a')).1) hperm
      simp only [c3_mkPerm, Equiv.coe_fn_symm_mk, ite_true] at h1
      by_cases ha1 : a' ∈ S'₁.1 <;> by_cases ha2 : a' ∈ S'₂.1 <;> simp_all
    have hT' : T'₁ = T'₂ := by
      apply Subtype.ext; ext b'
      have h1 := congrArg (fun f : Equiv.Perm (Fin 2 × Fin k) => (f.symm (1, b')).1) hperm
      simp only [c3_mkPerm, Equiv.coe_fn_symm_mk, h10, ite_false] at h1
      by_cases hb1 : b' ∈ T'₁.1 <;> by_cases hb2 : b' ∈ T'₂.1 <;> simp_all
    subst hS; subst hS'; subst hT; subst hT'
    have he₀₀ : e₀₀₁ = e₀₀₂ := Equiv.ext fun ⟨a, ha⟩ => Subtype.ext <| by
      have ha' : a ∉ S₁.1 := Finset.mem_compl.mp ha
      have h2 := congrArg (fun f : Equiv.Perm (Fin 2 × Fin k) => (f (0, a)).2) hperm
      simp only [c3_mkPerm, Equiv.coe_fn_mk, ite_true, ha', dite_false] at h2
      exact h2
    have he₀₁ : e₀₁₁ = e₀₁₂ := Equiv.ext fun ⟨b, hb⟩ => Subtype.ext <| by
      have h2 := congrArg (fun f : Equiv.Perm (Fin 2 × Fin k) => (f (1, b)).2) hperm
      simp only [c3_mkPerm, Equiv.coe_fn_mk, h10, ite_false, hb, dite_true] at h2
      exact h2
    have he₁₁ : e₁₁₁ = e₁₁₂ := Equiv.ext fun ⟨b, hb⟩ => Subtype.ext <| by
      have hb' : b ∉ T₁.1 := Finset.mem_compl.mp hb
      have h2 := congrArg (fun f : Equiv.Perm (Fin 2 × Fin k) => (f (1, b)).2) hperm
      simp only [c3_mkPerm, Equiv.coe_fn_mk, h10, ite_false, hb', dite_false] at h2
      exact h2
    have he₁₀ : e₁₀₁ = e₁₀₂ := Equiv.ext fun ⟨a, ha⟩ => Subtype.ext <| by
      have h2 := congrArg (fun f : Equiv.Perm (Fin 2 × Fin k) => (f (0, a)).2) hperm
      simp only [c3_mkPerm, Equiv.coe_fn_mk, ite_true, ha, dite_true] at h2
      exact h2
    subst he₀₀; subst he₀₁; subst he₁₁; subst he₁₀
    rfl
  · rintro ⟨π, hπ⟩
    let S : Finset (Fin k) := Finset.univ.filter (fun a => (π (0, a)).1 = 1)
    let S' : Finset (Fin k) := Finset.univ.filter (fun a' => (π.symm (0, a')).1 = 1)
    let T : Finset (Fin k) := Finset.univ.filter (fun b => (π (1, b)).1 = 0)
    let T' : Finset (Fin k) := Finset.univ.filter (fun b' => (π.symm (1, b')).1 = 0)
    let e₁₀ : ↥S ≃ ↥T' :=
      { toFun := fun ⟨a, ha⟩ =>
          ⟨(π (0, a)).2, by
            have h1 : (π (0, a)).1 = 1 := (Finset.mem_filter.mp ha).2
            have heq : (1, (π (0, a)).2) = π (0, a) := Prod.ext h1.symm rfl
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [heq, Equiv.symm_apply_apply]⟩
        invFun := fun ⟨b', hb'⟩ =>
          ⟨(π.symm (1, b')).2, by
            have h0 : (π.symm (1, b')).1 = 0 := (Finset.mem_filter.mp hb').2
            have heq : (0, (π.symm (1, b')).2) = π.symm (1, b') := Prod.ext h0.symm rfl
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [heq, Equiv.apply_symm_apply]⟩
        left_inv := fun ⟨a, ha⟩ => by
          apply Subtype.ext
          have h1 : (π (0, a)).1 = 1 := (Finset.mem_filter.mp ha).2
          have heq : (1, (π (0, a)).2) = π (0, a) := Prod.ext h1.symm rfl
          dsimp only; rw [heq, Equiv.symm_apply_apply]
        right_inv := fun ⟨b', hb'⟩ => by
          apply Subtype.ext
          have h0 : (π.symm (1, b')).1 = 0 := (Finset.mem_filter.mp hb').2
          have heq : (0, (π.symm (1, b')).2) = π.symm (1, b') := Prod.ext h0.symm rfl
          dsimp only; rw [heq, Equiv.apply_symm_apply] }
    let e₀₀ : ↥Sᶜ ≃ ↥S'ᶜ :=
      { toFun := fun ⟨a, ha⟩ =>
          ⟨(π (0, a)).2, by
            have h1 : (π (0, a)).1 ≠ 1 := fun h =>
              (Finset.mem_compl.mp ha) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have heq : (0, (π (0, a)).2) = π (0, a) := Prod.ext (hnot1 _ h1).symm rfl
            rw [Finset.mem_compl, Finset.mem_filter]
            intro h; rw [heq, Equiv.symm_apply_apply] at h; exact h01 h.2⟩
        invFun := fun ⟨a', ha'⟩ =>
          ⟨(π.symm (0, a')).2, by
            have h1 : (π.symm (0, a')).1 ≠ 1 := fun h =>
              (Finset.mem_compl.mp ha') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have heq : (0, (π.symm (0, a')).2) = π.symm (0, a') := Prod.ext (hnot1 _ h1).symm rfl
            rw [Finset.mem_compl, Finset.mem_filter]
            intro h; rw [heq, Equiv.apply_symm_apply] at h; exact h01 h.2⟩
        left_inv := fun ⟨a, ha⟩ => by
          apply Subtype.ext
          have h1 : (π (0, a)).1 ≠ 1 := fun h =>
            (Finset.mem_compl.mp ha) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have heq : (0, (π (0, a)).2) = π (0, a) := Prod.ext (hnot1 _ h1).symm rfl
          dsimp only; rw [heq, Equiv.symm_apply_apply]
        right_inv := fun ⟨a', ha'⟩ => by
          apply Subtype.ext
          have h1 : (π.symm (0, a')).1 ≠ 1 := fun h =>
            (Finset.mem_compl.mp ha') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have heq : (0, (π.symm (0, a')).2) = π.symm (0, a') := Prod.ext (hnot1 _ h1).symm rfl
          dsimp only; rw [heq, Equiv.apply_symm_apply] }
    let e₀₁ : ↥T ≃ ↥S' :=
      { toFun := fun ⟨b, hb⟩ =>
          ⟨(π (1, b)).2, by
            have h0 : (π (1, b)).1 = 0 := (Finset.mem_filter.mp hb).2
            have heq : (0, (π (1, b)).2) = π (1, b) := Prod.ext h0.symm rfl
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [heq, Equiv.symm_apply_apply]⟩
        invFun := fun ⟨a', ha'⟩ =>
          ⟨(π.symm (0, a')).2, by
            have h1 : (π.symm (0, a')).1 = 1 := (Finset.mem_filter.mp ha').2
            have heq : (1, (π.symm (0, a')).2) = π.symm (0, a') := Prod.ext h1.symm rfl
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [heq, Equiv.apply_symm_apply]⟩
        left_inv := fun ⟨b, hb⟩ => by
          apply Subtype.ext
          have h0 : (π (1, b)).1 = 0 := (Finset.mem_filter.mp hb).2
          have heq : (0, (π (1, b)).2) = π (1, b) := Prod.ext h0.symm rfl
          dsimp only; rw [heq, Equiv.symm_apply_apply]
        right_inv := fun ⟨a', ha'⟩ => by
          apply Subtype.ext
          have h1 : (π.symm (0, a')).1 = 1 := (Finset.mem_filter.mp ha').2
          have heq : (1, (π.symm (0, a')).2) = π.symm (0, a') := Prod.ext h1.symm rfl
          dsimp only; rw [heq, Equiv.apply_symm_apply] }
    let e₁₁ : ↥Tᶜ ≃ ↥T'ᶜ :=
      { toFun := fun ⟨b, hb⟩ =>
          ⟨(π (1, b)).2, by
            have h0 : (π (1, b)).1 ≠ 0 := fun h =>
              (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have heq : (1, (π (1, b)).2) = π (1, b) := Prod.ext (hnot0 _ h0).symm rfl
            rw [Finset.mem_compl, Finset.mem_filter]
            intro h; rw [heq, Equiv.symm_apply_apply] at h; exact h10 h.2⟩
        invFun := fun ⟨b', hb'⟩ =>
          ⟨(π.symm (1, b')).2, by
            have h0 : (π.symm (1, b')).1 ≠ 0 := fun h =>
              (Finset.mem_compl.mp hb') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have heq : (1, (π.symm (1, b')).2) = π.symm (1, b') := Prod.ext (hnot0 _ h0).symm rfl
            rw [Finset.mem_compl, Finset.mem_filter]
            intro h; rw [heq, Equiv.apply_symm_apply] at h; exact h10 h.2⟩
        left_inv := fun ⟨b, hb⟩ => by
          apply Subtype.ext
          have h0 : (π (1, b)).1 ≠ 0 := fun h =>
            (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have heq : (1, (π (1, b)).2) = π (1, b) := Prod.ext (hnot0 _ h0).symm rfl
          dsimp only; rw [heq, Equiv.symm_apply_apply]
        right_inv := fun ⟨b', hb'⟩ => by
          apply Subtype.ext
          have h0 : (π.symm (1, b')).1 ≠ 0 := fun h =>
            (Finset.mem_compl.mp hb') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have heq : (1, (π.symm (1, b')).2) = π.symm (1, b') := Prod.ext (hnot0 _ h0).symm rfl
          dsimp only; rw [heq, Equiv.apply_symm_apply] }
    have hScard : S.card = r := hπ
    have hT'card : T'.card = r := by
      have hc := Fintype.card_congr e₁₀
      simp only [Fintype.card_coe] at hc
      omega
    have hS'card : S'.card = r := by
      have hc := Fintype.card_congr e₀₀
      simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at hc
      have hle1 : S.card ≤ k := by simpa [Fintype.card_fin] using S.card_le_univ
      have hle2 : S'.card ≤ k := by simpa [Fintype.card_fin] using S'.card_le_univ
      omega
    have hTcard : T.card = r := by
      have hc := Fintype.card_congr e₀₁
      simp only [Fintype.card_coe] at hc
      omega
    refine ⟨⟨⟨S, hScard⟩, ⟨S', hS'card⟩, ⟨T, hTcard⟩, ⟨T', hT'card⟩, e₀₀, e₀₁, e₁₁, e₁₀⟩, ?_⟩
    apply Subtype.ext
    ext ⟨i, x⟩ : 1
    simp only [c3_buildPerm, c3_mkPerm, Equiv.coe_fn_mk]
    rcases hfin2 i with rfl | rfl
    · simp only [ite_true]
      split_ifs with hx
      · exact Prod.ext ((Finset.mem_filter.mp hx).2.symm) rfl
      · have h1 : (π (0, x)).1 ≠ 1 := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Prod.ext (hnot1 _ h1).symm rfl
    · simp only [h10, ite_false]
      split_ifs with hx
      · exact Prod.ext ((Finset.mem_filter.mp hx).2.symm) rfl
      · have h0 : (π (1, x)).1 ≠ 0 := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Prod.ext (hnot0 _ h0).symm rfl

lemma c8_trace_mul4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q0 Q1 Z : Matrix ι ι ℂ) :
    (Q0 * Z * Q1 * Z.conjTranspose).trace =
      ∑ i : ι, ∑ j : ι, ∑ p : ι, ∑ q : ι,
        Q0 i j * Z j p * Q1 p q * starRingEnd ℂ (Z i q) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  trans (∑ q : ι, ∑ j : ι, ∑ p : ι, Q0 i j * Z j p * Q1 p q * starRingEnd ℂ (Z i q))
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm

lemma c8_inner_equiv_sum {k r : ℕ} (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : A.IsHermitian) (S S' T T' : {X : Finset (Fin k) // X.card = r}) :
    (∑ p : ({a // a ∈ S.1ᶜ} ≃ {a // a ∈ S'.1ᶜ}) × ({b // b ∈ T.1} ≃ {a // a ∈ S'.1}) ×
           ({b // b ∈ T.1ᶜ} ≃ {b // b ∈ T'.1ᶜ}) × ({a // a ∈ S.1} ≃ {b // b ∈ T'.1}),
      ∏ x : Fin 2 × Fin k, A (c3_mkPerm p.1 p.2.1 p.2.2.1 p.2.2.2 x) x) =
    c3_Q0 k r A S S' * c3_Z k r A S' T * c3_Q1 k r A T T' * starRingEnd ℂ (c3_Z k r A S T') := by
  simp_rw [c3_mkPerm_prod, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [c4_check_Q0_type, c4_check_Z_type, c4_check_Q1_type, c4_check_Z_type]
  rw [← c4_subPerm_conjTranspose, ← c2_matrixBlock_conjTranspose 2 k A hA 0 1]
  simp only [c4_check_subPerm_type]

lemma c8_crossStratum_eq_trace (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : A.IsHermitian) :
    c2_crossStratum k A r =
      (c3_Q0 k r A * c3_Z k r A * c3_Q1 k r A * (c3_Z k r A).conjTranspose).trace := by
  rw [(c3_probe_defs k (Equiv.refl _) A r).2]
  have hsub :
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 2 × Fin k) => c2_crossCount k π = r),
        ∏ x : Fin 2 × Fin k, A (π x) x) =
      ∑ π : {π : Equiv.Perm (Fin 2 × Fin k) // c2_crossCount k π = r},
        ∏ x : Fin 2 × Fin k, A (π.1 x) x := by
    refine Finset.sum_subtype
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 2 × Fin k) => c2_crossCount k π = r))
      (fun π => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun π => ∏ x : Fin 2 × Fin k, A (π x) x)
  rw [hsub]
  rw [← Fintype.sum_equiv (Equiv.ofBijective (c3_buildPerm k r) (c7_buildPerm_bijective k r))
      (fun x => ∏ y : Fin 2 × Fin k, A ((c3_buildPerm k r x).1 y) y)
      (fun π => ∏ y : Fin 2 × Fin k, A (π.1 y) y)
      (fun _ => rfl)]
  simp only [Fintype.sum_sigma, c3_buildPerm]
  simp_rw [c8_inner_equiv_sum A hA]
  rw [c8_trace_mul4]

lemma c8_crossStratum_zero (k : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : A.IsHermitian) :
    c2_crossStratum k A 0 =
      (FullOldProblems.matrixBlock A 0 0).permanent *
        (FullOldProblems.matrixBlock A 1 1).permanent := by
  rw [c8_crossStratum_eq_trace k 0 A hA, c8_trace_mul4]
  let e0 : {X : Finset (Fin k) // X.card = 0} := ⟨∅, Finset.card_empty⟩
  have huniq : ∀ S : {X : Finset (Fin k) // X.card = 0}, S = e0 := fun S =>
    Subtype.ext (Finset.card_eq_zero.mp S.2)
  have hsum : ∀ (f : {X : Finset (Fin k) // X.card = 0} → ℂ), (∑ S, f S) = f e0 := fun f =>
    Finset.sum_eq_single e0 (fun S _ hne => absurd (huniq S) hne) (fun h => absurd (Finset.mem_univ _) h)
  simp_rw [hsum]
  rw [c4_check_Q0_type, c4_check_Q1_type, c4_check_Z_type]
  change c3_subPerm (FullOldProblems.matrixBlock A 0 0) (∅ : Finset (Fin k))ᶜ (∅ : Finset (Fin k))ᶜ *
      c3_subPerm (FullOldProblems.matrixBlock A 0 1) ∅ ∅ *
      c3_subPerm (FullOldProblems.matrixBlock A 1 1) (∅ : Finset (Fin k))ᶜ (∅ : Finset (Fin k))ᶜ *
      starRingEnd ℂ (c3_subPerm (FullOldProblems.matrixBlock A 0 1) ∅ ∅) = _
  rw [Finset.compl_empty, c5_subPerm_univ, c5_subPerm_univ, c3_subPerm_empty, map_one, mul_one, mul_one]

lemma c8_crossStratum_k (k : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : A.IsHermitian) :
    c2_crossStratum k A k =
      ((Complex.normSq (FullOldProblems.matrixBlock A 0 1).permanent : ℝ) : ℂ) := by
  rw [c8_crossStratum_eq_trace k k A hA, c8_trace_mul4]
  let ek : {X : Finset (Fin k) // X.card = k} := ⟨Finset.univ, by simp⟩
  have huniq : ∀ S : {X : Finset (Fin k) // X.card = k}, S = ek := fun S =>
    Subtype.ext (Finset.eq_univ_of_card S.1 (by simpa using S.2))
  have hsum : ∀ (f : {X : Finset (Fin k) // X.card = k} → ℂ), (∑ S, f S) = f ek := fun f =>
    Finset.sum_eq_single ek (fun S _ hne => absurd (huniq S) hne) (fun h => absurd (Finset.mem_univ _) h)
  simp_rw [hsum]
  rw [c4_check_Q0_type, c4_check_Q1_type, c4_check_Z_type]
  change c3_subPerm (FullOldProblems.matrixBlock A 0 0) (Finset.univ : Finset (Fin k))ᶜ (Finset.univ : Finset (Fin k))ᶜ *
      c3_subPerm (FullOldProblems.matrixBlock A 0 1) Finset.univ Finset.univ *
      c3_subPerm (FullOldProblems.matrixBlock A 1 1) (Finset.univ : Finset (Fin k))ᶜ (Finset.univ : Finset (Fin k))ᶜ *
      starRingEnd ℂ (c3_subPerm (FullOldProblems.matrixBlock A 0 1) Finset.univ Finset.univ) = _
  rw [Finset.compl_univ, c3_subPerm_empty, c3_subPerm_empty, c5_subPerm_univ, one_mul, mul_one,
    Complex.mul_conj]

lemma c8_m2_gap_eq_sum_strata (k : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (hA : A.IsHermitian) :
    A.permanent - (FullOldProblems.blockPermanentMatrix A).permanent =
      ∑ r ∈ Finset.Ico 1 k, c2_crossStratum k A r := by
  rw [c2_m2_perm_eq_sum_strata, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hk, c8_crossStratum_zero k A hA,
    c8_crossStratum_k k A hA, c2_block_perm_m2_formula k A hA]
  ring

lemma c8_m2_k2_gap_eq_trace (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : A.IsHermitian) :
    A.permanent - (FullOldProblems.blockPermanentMatrix A).permanent =
      (c3_Q0 2 1 A * c3_Z 2 1 A * c3_Q1 2 1 A * (c3_Z 2 1 A).conjTranspose).trace := by
  rw [c8_m2_gap_eq_sum_strata 2 (by omega) A hA]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton, c8_crossStratum_eq_trace 2 1 A hA]

open scoped ComplexOrder in
lemma c8_crossStratum_nonneg (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : A.PosSemidef) :
    (c2_crossStratum k A r).im = 0 ∧ 0 ≤ (c2_crossStratum k A r).re := by
  rw [c8_crossStratum_eq_trace k r A hA.isHermitian]
  exact c3_trace_quad_nonneg _ _ _ (c6_Q0_posSemidef k r A hA) (c6_Q1_posSemidef k r A hA)

open scoped ComplexOrder in
lemma c8_lieb_two_block_m_eq_two (k : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (hA : A.PosSemidef) :
    (FullOldProblems.blockPermanentMatrix A).permanent ≤ A.permanent := by
  have hgap := c8_m2_gap_eq_sum_strata k hk A hA.isHermitian
  have hre : A.permanent.re - (FullOldProblems.blockPermanentMatrix A).permanent.re =
      ∑ r ∈ Finset.Ico 1 k, (c2_crossStratum k A r).re := by
    have := congrArg Complex.re hgap
    simpa only [Complex.sub_re, Complex.re_sum] using this
  have him : A.permanent.im - (FullOldProblems.blockPermanentMatrix A).permanent.im =
      ∑ r ∈ Finset.Ico 1 k, (c2_crossStratum k A r).im := by
    have := congrArg Complex.im hgap
    simpa only [Complex.sub_im, Complex.im_sum] using this
  have hre_nn : 0 ≤ ∑ r ∈ Finset.Ico 1 k, (c2_crossStratum k A r).re :=
    Finset.sum_nonneg fun r _ => (c8_crossStratum_nonneg k r A hA).2
  have him_zero : ∑ r ∈ Finset.Ico 1 k, (c2_crossStratum k A r).im = 0 :=
    Finset.sum_eq_zero fun r _ => (c8_crossStratum_nonneg k r A hA).1
  rw [Complex.le_def]
  constructor <;> linarith

open scoped ComplexOrder in
lemma c8_m2_k2_ineq (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : A.PosSemidef) :
    (FullOldProblems.blockPermanentMatrix A).permanent ≤ A.permanent :=
  c8_lieb_two_block_m_eq_two 2 (by omega) A hA

open scoped ComplexOrder in
lemma c8_posSemidef_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    M.transpose.PosSemidef := by
  obtain ⟨X, rfl⟩ := c2_posSemidef_exists_gram hM
  have h : (X * X.conjTranspose).transpose =
      (X.map (starRingEnd ℂ)) * (X.map (starRingEnd ℂ)).conjTranspose := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
      starRingEnd_self_apply]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h]
  exact c5_gram_posSemidef _

open scoped ComplexOrder in
lemma c9_posDef_exists_spectral_split {k : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.PosDef) :
    ∃ (lam : ℝ) (X : Matrix (Fin k) (Fin k) ℂ),
      0 < lam ∧ M = (lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) + X * X.conjTranspose := by
  have hH : M.IsHermitian := hM.isHermitian
  let e : Fin k → ℝ := hH.eigenvalues
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let lam : ℝ := Finset.univ.inf' hne e
  have hlam_pos : 0 < lam := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hM.eigenvalues_pos i
  have hlam_le : ∀ i : Fin k, lam ≤ e i := fun i => Finset.inf'_le e (Finset.mem_univ i)
  let U : Matrix (Fin k) (Fin k) ℂ := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  let d : Fin k → ℂ := fun i => (Real.sqrt (e i - lam) : ℂ)
  let X : Matrix (Fin k) (Fin k) ℂ := U * Matrix.diagonal d
  refine ⟨lam, X, hlam_pos, ?_⟩
  have hU_mul : U * U.conjTranspose = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hXX : X * X.conjTranspose =
      U * Matrix.diagonal (fun i => ((e i - lam : ℝ) : ℂ)) * U.conjTranspose := by
    change (U * Matrix.diagonal d) * (U * Matrix.diagonal d).conjTranspose = _
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
        ← Matrix.mul_assoc, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
    have hdiag_sq : Matrix.diagonal (fun i => d i * star d i) =
        Matrix.diagonal (fun i => ((e i - lam : ℝ) : ℂ)) := by
      congr 1
      funext i
      simp only [d, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr (hlam_le i))]
    rw [hdiag_sq]
  have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ e) * U.conjTranspose := by
    simpa only [U, e, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
      hH.spectral_theorem
  have hof : ∀ r : ℝ, (RCLike.ofReal r : ℂ) = (r : ℂ) := fun r => by simp
  rw [hXX]
  calc
    M = U * Matrix.diagonal (RCLike.ofReal ∘ e) * U.conjTranspose := hspec
    _ = U * (Matrix.diagonal (fun _ : Fin k => (lam : ℂ)) +
          Matrix.diagonal (fun i => ((e i - lam : ℝ) : ℂ))) * U.conjTranspose := by
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
          hof, Complex.ofReal_sub]
        ring
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]
    _ = U * Matrix.diagonal (fun _ : Fin k => (lam : ℂ)) * U.conjTranspose +
        U * Matrix.diagonal (fun i => ((e i - lam : ℝ) : ℂ)) * U.conjTranspose := by
      rw [Matrix.mul_add, Matrix.add_mul]
    _ = (lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) +
        U * Matrix.diagonal (fun i => ((e i - lam : ℝ) : ℂ)) * U.conjTranspose := by
      congr 1
      have hdiag : Matrix.diagonal (fun _ : Fin k => (lam : ℂ)) =
          (lam : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]

open scoped ComplexOrder in
lemma c9_padded_gram_compound_posDef_lower {k d : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧
      ((Matrix.of fun U V : {S : Finset (Fin k) // S.card = d} => c3_subPerm M U.1 V.1) -
        (c : ℂ) • (1 : Matrix {S : Finset (Fin k) // S.card = d}
          {S : Finset (Fin k) // S.card = d} ℂ)).PosSemidef := by
  obtain ⟨lam, X, hlam, hsplit⟩ := c9_posDef_exists_spectral_split hk M hM
  let Y : Matrix (Fin k) (Fin k ⊕ Fin k) ℂ :=
    Matrix.of fun a j => match j with
      | Sum.inl b => if a = b then (Real.sqrt lam : ℂ) else 0
      | Sum.inr b => X a b
  have hMY : M = Y * Y.conjTranspose := by
    rw [hsplit]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, Y, Matrix.of_apply]
    congr 1
    have hdiag : ∑ x : Fin k,
        (if a = x then (Real.sqrt lam : ℂ) else 0) *
          star (if b = x then (Real.sqrt lam : ℂ) else 0) =
        (lam : ℂ) * (1 : Matrix (Fin k) (Fin k) ℂ) a b := by
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, Matrix.one_apply_eq, mul_one, Complex.star_def,
            Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hlam)]
        · have hba : b ≠ a := Ne.symm hab
          simp [hab, hba]
      · intro x _ hxa
        have hax : a ≠ x := Ne.symm hxa
        simp [hax]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    exact hdiag.symm
  let emb : {S : Finset (Fin k) // S.card = d} → Fin d → Fin k :=
    fun U i => (U.1.orderIsoOfFin U.2 i).1
  let G : Matrix {S : Finset (Fin k) // S.card = d} (Fin d → Fin k ⊕ Fin k) ℂ :=
    Matrix.of fun U f => ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, Y (emb U (σ i)) (f i)
  let fS : {S : Finset (Fin k) // S.card = d} → (Fin d → Fin k ⊕ Fin k) :=
    fun S i => Sum.inl (emb S i)
  have hfS_inj : Function.Injective fS := by
    intro S₁ S₂ h
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le _ (by rw [S₁.2, S₂.2])
    intro x hx
    let i : Fin d := (S₁.1.orderIsoOfFin S₁.2).symm ⟨x, hx⟩
    have hi : emb S₁ i = x := by
      dsimp only [emb, i]
      simp
    have hfi : fS S₁ i = fS S₂ i := congrFun h i
    have heq : emb S₁ i = emb S₂ i := Sum.inl.inj hfi
    rw [← hi, heq]
    exact (S₂.1.orderIsoOfFin S₂.2 i).2
  have hG_fS : ∀ U S : {W : Finset (Fin k) // W.card = d},
      G U (fS S) = if U = S then (Real.sqrt lam : ℂ) ^ d else 0 := by
    intro U S
    simp only [G, Matrix.of_apply, fS, Y]
    by_cases hUS : U = S
    · subst hUS
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
      · simp [Finset.prod_const]
      · intro σ _ hσ
        have hex : ∃ i : Fin d, σ i ≠ i := by
          by_contra hall
          push Not at hall
          exact hσ (Equiv.ext hall)
        obtain ⟨i, hi⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        have hne : emb U (σ i) ≠ emb U i := by
          intro heq
          apply hi
          have hsub : U.1.orderIsoOfFin U.2 (σ i) = U.1.orderIsoOfFin U.2 i := Subtype.ext heq
          exact (U.1.orderIsoOfFin U.2).injective hsub
        simp [hne]
      · intro h; exact (h (Finset.mem_univ 1)).elim
    · simp only [hUS, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro σ _
      have hex : ∃ i : Fin d, emb U (σ i) ≠ emb S i := by
        by_contra hall
        push Not at hall
        apply hUS
        apply Subtype.ext
        symm
        apply Finset.eq_of_subset_of_card_le _ (by rw [S.2, U.2])
        intro x hx
        let i : Fin d := (S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩
        have hi : emb S i = x := by dsimp only [emb, i]; simp
        rw [← hi, ← hall i]
        exact (U.1.orderIsoOfFin U.2 (σ i)).2
      obtain ⟨i, hi⟩ := hex
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
  let img : Finset (Fin d → Fin k ⊕ Fin k) := Finset.univ.image fS
  let G_rem : Matrix {S : Finset (Fin k) // S.card = d} (Fin d → Fin k ⊕ Fin k) ℂ :=
    Matrix.of fun U f => if f ∈ img then 0 else G U f
  let c : ℝ := lam ^ d / (d.factorial : ℝ)
  have hc_pos : 0 < c := div_pos (pow_pos hlam d) (Nat.cast_pos.mpr (Nat.factorial_pos d))
  let s : ℂ := ((Real.sqrt ((d.factorial : ℝ)⁻¹) : ℝ) : ℂ)
  let H : Matrix {S : Finset (Fin k) // S.card = d} (Fin d → Fin k ⊕ Fin k) ℂ := s • G_rem
  refine ⟨c, hc_pos, ?_⟩
  have heq_gram :
      (Matrix.of fun U V : {S : Finset (Fin k) // S.card = d} => c3_subPerm M U.1 V.1) -
        (c : ℂ) • (1 : Matrix {S : Finset (Fin k) // S.card = d}
          {S : Finset (Fin k) // S.card = d} ℂ) = H * H.conjTranspose := by
    ext U V
    have hgram := c6_subPerm_gram Y U V
    rw [← hMY] at hgram
    have hsplit_sum :
        ((d.factorial : ℕ) : ℂ) * c3_subPerm M U.1 V.1 =
          (∑ f ∈ img, G U f * starRingEnd ℂ (G V f)) +
          (∑ f ∈ imgᶜ, G U f * starRingEnd ℂ (G V f)) := by
      rw [Finset.sum_add_sum_compl]
      simpa only [G, Matrix.of_apply, emb] using hgram
    have himg_sum :
        ∑ f ∈ img, G U f * starRingEnd ℂ (G V f) =
          ((lam : ℂ) ^ d) * (1 : Matrix _ _ ℂ) U V := by
      rw [Finset.sum_image (fun a _ b _ hab => hfS_inj hab)]
      simp only [hG_fS]
      rw [Finset.sum_eq_single U]
      · by_cases hUV : U = V
        · subst hUV
          simp only [↓reduceIte, Matrix.one_apply_eq, mul_one, map_pow, Complex.conj_ofReal]
          rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hlam)]
        · have hVU : V ≠ U := Ne.symm hUV
          simp [hUV, hVU]
      · intro S _ hSU
        have hUS : U ≠ S := Ne.symm hSU
        simp [hUS]
      · intro h; exact (h (Finset.mem_univ U)).elim
    have hrem_sum :
        (G_rem * G_rem.conjTranspose) U V = ∑ f ∈ imgᶜ, G U f * starRingEnd ℂ (G V f) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        G_rem, Matrix.of_apply]
      rw [← Finset.sum_add_sum_compl img]
      have hzero : ∑ f ∈ img, (if f ∈ img then (0 : ℂ) else G U f) *
          (starRingEnd ℂ) (if f ∈ img then 0 else G V f) = 0 := by
        apply Finset.sum_eq_zero
        intro f hf
        simp [hf]
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl
      intro f hf
      have hf' : f ∉ img := Finset.mem_compl.mp hf
      simp [hf']
    have hHH : (H * H.conjTranspose) U V =
        (((d.factorial : ℕ) : ℂ))⁻¹ * (G_rem * G_rem.conjTranspose) U V := by
      simp only [H, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
      congr 1
      simp only [s, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    have hfact_ne : ((d.factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [himg_sum, ← hrem_sum] at hsplit_sum
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hHH]
    have hc_cast : (c : ℂ) = (((d.factorial : ℕ) : ℂ))⁻¹ * ((lam : ℂ) ^ d) := by
      simp only [c, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      ring
    rw [hc_cast]
    apply mul_left_cancel₀ hfact_ne
    calc
      ((d.factorial : ℕ) : ℂ) *
          (c3_subPerm M U.1 V.1 - (((d.factorial : ℕ) : ℂ))⁻¹ * (lam : ℂ) ^ d * (1 : Matrix _ _ ℂ) U V)
        = ((d.factorial : ℕ) : ℂ) * c3_subPerm M U.1 V.1 -
            ((lam : ℂ) ^ d) * (1 : Matrix _ _ ℂ) U V := by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hfact_ne, one_mul]
      _ = (G_rem * G_rem.conjTranspose) U V := by
          rw [hsplit_sum]; ring
      _ = ((d.factorial : ℕ) : ℂ) * ((((d.factorial : ℕ) : ℂ))⁻¹ * (G_rem * G_rem.conjTranspose) U V) := by
          rw [← mul_assoc, mul_inv_cancel₀ hfact_ne, one_mul]
  rw [heq_gram]
  exact c5_gram_posSemidef H

open scoped ComplexOrder in
lemma c9_Q0_lower_bound (k r : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA00 : (FullOldProblems.matrixBlock A 0 0).PosDef) :
    ∃ c : ℝ, 0 < c ∧
      (c3_Q0 k r A - (c : ℂ) • (1 : Matrix {S : Finset (Fin k) // S.card = r}
        {S : Finset (Fin k) // S.card = r} ℂ)).PosSemidef := by
  obtain ⟨c, hc, hpsd⟩ :=
    c9_padded_gram_compound_posDef_lower (d := k - r) hk (FullOldProblems.matrixBlock A 0 0) hA00
  refine ⟨c, hc, ?_⟩
  have hsub : (((Matrix.of fun U V : {S : Finset (Fin k) // S.card = k - r} =>
      c3_subPerm (FullOldProblems.matrixBlock A 0 0) U.1 V.1) -
      (c : ℂ) • (1 : Matrix {S : Finset (Fin k) // S.card = k - r}
        {S : Finset (Fin k) // S.card = k - r} ℂ)).transpose.submatrix
      c3_complSub c3_complSub).PosSemidef :=
    (c8_posSemidef_transpose hpsd).submatrix c3_complSub
  convert hsub using 1
  ext S S'
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    Matrix.transpose_apply, Matrix.of_apply, c4_check_Q0_type, c5_probe_complSub]
  congr 2
  by_cases hSS' : S = S'
  · subst hSS'
    simp
  · have hne : c3_complSub S' ≠ c3_complSub S := by
      intro h
      apply hSS'
      apply Subtype.ext
      have h1 : (c3_complSub S').1 = (c3_complSub S).1 := congrArg Subtype.val h
      rw [c5_probe_complSub, c5_probe_complSub] at h1
      exact (compl_injective h1).symm
    simp [hSS', hne]

open scoped ComplexOrder in
lemma c9_Q1_lower_bound (k r : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA11 : (FullOldProblems.matrixBlock A 1 1).PosDef) :
    ∃ c : ℝ, 0 < c ∧
      (c3_Q1 k r A - (c : ℂ) • (1 : Matrix {S : Finset (Fin k) // S.card = r}
        {S : Finset (Fin k) // S.card = r} ℂ)).PosSemidef := by
  obtain ⟨c, hc, hpsd⟩ :=
    c9_padded_gram_compound_posDef_lower (d := k - r) hk (FullOldProblems.matrixBlock A 1 1) hA11
  refine ⟨c, hc, ?_⟩
  have hsub : (((Matrix.of fun U V : {S : Finset (Fin k) // S.card = k - r} =>
      c3_subPerm (FullOldProblems.matrixBlock A 1 1) U.1 V.1) -
      (c : ℂ) • (1 : Matrix {S : Finset (Fin k) // S.card = k - r}
        {S : Finset (Fin k) // S.card = k - r} ℂ)).transpose.submatrix
      c3_complSub c3_complSub).PosSemidef :=
    (c8_posSemidef_transpose hpsd).submatrix c3_complSub
  convert hsub using 1
  ext T T'
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    Matrix.transpose_apply, Matrix.of_apply, c4_check_Q1_type, c5_probe_complSub]
  congr 2
  by_cases hTT' : T = T'
  · subst hTT'
    simp
  · have hne : c3_complSub T' ≠ c3_complSub T := by
      intro h
      apply hTT'
      apply Subtype.ext
      have h1 : (c3_complSub T').1 = (c3_complSub T).1 := congrArg Subtype.val h
      rw [c5_probe_complSub, c5_probe_complSub] at h1
      exact (compl_injective h1).symm
    simp [hTT', hne]

open scoped ComplexOrder in
lemma c9_trace_quad_eq_zero_imp_zero {α : Type*} [Fintype α] [DecidableEq α]
    (Q0 Q1 Z : Matrix α α ℂ) (c0 c1 : ℝ)
    (hc0 : 0 < c0) (hc1 : 0 < c1)
    (hQ1 : Q1.PosSemidef)
    (hP0 : (Q0 - (c0 : ℂ) • (1 : Matrix α α ℂ)).PosSemidef)
    (hP1 : (Q1 - (c1 : ℂ) • (1 : Matrix α α ℂ)).PosSemidef)
    (htr : (Q0 * Z * Q1 * Z.conjTranspose).trace.re = 0) :
    ∀ u v : α, Z u v = 0 := by
  let P0 : Matrix α α ℂ := Q0 - (c0 : ℂ) • (1 : Matrix α α ℂ)
  let P1 : Matrix α α ℂ := Q1 - (c1 : ℂ) • (1 : Matrix α α ℂ)
  have hQ0_eq : Q0 = (c0 : ℂ) • (1 : Matrix α α ℂ) + P0 := by
    dsimp only [P0]; abel
  have hQ1_eq : Q1 = (c1 : ℂ) • (1 : Matrix α α ℂ) + P1 := by
    dsimp only [P1]; abel
  have h1_psd : (1 : Matrix α α ℂ).PosSemidef := Matrix.PosSemidef.one
  have hsplit : Q0 * Z * Q1 * Z.conjTranspose =
      ((c0 * c1 : ℝ) : ℂ) • (Z * Z.conjTranspose) +
      (c0 : ℂ) • ((1 : Matrix α α ℂ) * Z * P1 * Z.conjTranspose) +
      (P0 * Z * Q1 * Z.conjTranspose) := by
    calc
      Q0 * Z * Q1 * Z.conjTranspose
          = ((c0 : ℂ) • (1 : Matrix α α ℂ) + P0) * Z * Q1 * Z.conjTranspose := by
              rw [hQ0_eq]
      _ = (c0 : ℂ) • (Z * Q1 * Z.conjTranspose) + P0 * Z * Q1 * Z.conjTranspose := by
            rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
                Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (c0 : ℂ) • (Z * ((c1 : ℂ) • (1 : Matrix α α ℂ) + P1) * Z.conjTranspose) +
            P0 * Z * Q1 * Z.conjTranspose := by
            congr 1; rw [hQ1_eq]
      _ = ((c0 * c1 : ℝ) : ℂ) • (Z * Z.conjTranspose) +
            (c0 : ℂ) • ((1 : Matrix α α ℂ) * Z * P1 * Z.conjTranspose) +
            (P0 * Z * Q1 * Z.conjTranspose) := by
            congr 1
            rw [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, smul_smul, ← Complex.ofReal_mul, Matrix.one_mul]
  have htr_re :
      (Q0 * Z * Q1 * Z.conjTranspose).trace.re =
        (c0 * c1) * (Z * Z.conjTranspose).trace.re +
        c0 * ((1 : Matrix α α ℂ) * Z * P1 * Z.conjTranspose).trace.re +
        (P0 * Z * Q1 * Z.conjTranspose).trace.re := by
    rw [hsplit, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have ht1 : 0 ≤ (P0 * Z * Q1 * Z.conjTranspose).trace.re :=
    (c3_trace_quad_nonneg P0 Q1 Z hP0 hQ1).2
  have ht2 : 0 ≤ ((1 : Matrix α α ℂ) * Z * P1 * Z.conjTranspose).trace.re :=
    (c3_trace_quad_nonneg 1 P1 Z h1_psd hP1).2
  have ht0 : 0 ≤ (Z * Z.conjTranspose).trace.re := by
    have h := (c3_trace_quad_nonneg 1 1 Z h1_psd h1_psd).2
    simpa only [Matrix.one_mul, Matrix.mul_one] using h
  have hZ_tr : (Z * Z.conjTranspose).trace.re = 0 := by
    have hprod_pos : 0 < c0 * c1 := mul_pos hc0 hc1
    have ht2' : 0 ≤ c0 * ((1 : Matrix α α ℂ) * Z * P1 * Z.conjTranspose).trace.re :=
      mul_nonneg (le_of_lt hc0) ht2
    have hprod_le : (c0 * c1) * (Z * Z.conjTranspose).trace.re ≤ 0 := by
      linarith [htr, htr_re, ht1, ht2']
    have hprod_ge : 0 ≤ (c0 * c1) * (Z * Z.conjTranspose).trace.re :=
      mul_nonneg (le_of_lt hprod_pos) ht0
    have hprod_eq : (c0 * c1) * (Z * Z.conjTranspose).trace.re = 0 :=
      le_antisymm hprod_le hprod_ge
    exact (mul_eq_zero.mp hprod_eq).resolve_left (ne_of_gt hprod_pos)
  exact c5_eq_zero_of_trace_self_mul_conjTranspose_re Z hZ_tr

lemma c10_perm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun a => ?_
  simp only [Matrix.submatrix_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]

lemma c10_fromBlocks_zero_perm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
    (Matrix.fromBlocks M (0 : Matrix α β ℂ) 0 N).permanent = M.permanent * N.permanent := by
  let f : Equiv.Perm α × Equiv.Perm β → Equiv.Perm (α ⊕ β) := fun p => Equiv.sumCongr p.1 p.2
  have hf : Function.Injective f := by
    rintro ⟨e1, e2⟩ ⟨f1, f2⟩ h
    ext a
    · have ha := Equiv.congr_fun h (Sum.inl a)
      simpa [f] using ha
    · have hb := Equiv.congr_fun h (Sum.inr a)
      simpa [f] using hb
  unfold Matrix.permanent
  have hsub :
      ∑ σ : Equiv.Perm (α ⊕ β), ∏ x : α ⊕ β, Matrix.fromBlocks M (0 : Matrix α β ℂ) 0 N (σ x) x =
      ∑ σ ∈ Finset.univ.image f, ∏ x : α ⊕ β, Matrix.fromBlocks M (0 : Matrix α β ℂ) 0 N (σ x) x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_
    by_cases h1 : ∀ a : α, (σ (Sum.inl a)).isLeft
    · by_cases h2 : ∀ b : β, (σ (Sum.inr b)).isRight
      · exfalso
        have h1' : ∀ a : α, ∃ a' : α, σ (Sum.inl a) = Sum.inl a' := fun a => by
          cases h : σ (Sum.inl a) with
          | inl a' => exact ⟨a', rfl⟩
          | inr b' => have := h1 a; simp [h] at this
        have h2' : ∀ b : β, ∃ b' : β, σ (Sum.inr b) = Sum.inr b' := fun b => by
          cases h : σ (Sum.inr b) with
          | inl a' => have := h2 b; simp [h] at this
          | inr b' => exact ⟨b', rfl⟩
        let g1 : α → α := fun a => Classical.choose (h1' a)
        let g2 : β → β := fun b => Classical.choose (h2' b)
        have hg1 : ∀ a, σ (Sum.inl a) = Sum.inl (g1 a) := fun a => Classical.choose_spec (h1' a)
        have hg2 : ∀ b, σ (Sum.inr b) = Sum.inr (g2 b) := fun b => Classical.choose_spec (h2' b)
        have hinj1 : Function.Injective g1 := fun a1 a2 heq => by
          have : σ (Sum.inl a1) = σ (Sum.inl a2) := by rw [hg1, hg1, heq]
          exact Sum.inl.inj (σ.injective this)
        have hinj2 : Function.Injective g2 := fun b1 b2 heq => by
          have : σ (Sum.inr b1) = σ (Sum.inr b2) := by rw [hg2, hg2, heq]
          exact Sum.inr.inj (σ.injective this)
        let e1 : Equiv.Perm α := Equiv.ofBijective g1 (Finite.injective_iff_bijective.mp hinj1)
        let e2 : Equiv.Perm β := Equiv.ofBijective g2 (Finite.injective_iff_bijective.mp hinj2)
        apply hσ
        refine Finset.mem_image.mpr ⟨(e1, e2), Finset.mem_univ _, ?_⟩
        ext x
        cases x with
        | inl a => simp [f, e1, hg1]
        | inr b => simp [f, e2, hg2]
      · push_neg at h2
        rcases h2 with ⟨b, hb⟩
        cases h : σ (Sum.inr b) with
        | inl a =>
          refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr b)) ?_
          simp [h]
        | inr b' => simp [h] at hb
    · push_neg at h1
      rcases h1 with ⟨a, ha⟩
      cases h : σ (Sum.inl a) with
      | inl a' => simp [h] at ha
      | inr b =>
        refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) ?_
        simp [h]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => hf h)]
  calc
    ∑ p : Equiv.Perm α × Equiv.Perm β,
        ∏ x : α ⊕ β, Matrix.fromBlocks M (0 : Matrix α β ℂ) 0 N (f p x) x
      = ∑ p : Equiv.Perm α × Equiv.Perm β,
          (∏ a : α, M (p.1 a) a) * (∏ b : β, N (p.2 b) b) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Fintype.prod_sum_type]
            simp [f]
    _ = (∑ e1 : Equiv.Perm α, ∏ a : α, M (e1 a) a) *
        (∑ e2 : Equiv.Perm β, ∏ b : β, N (e2 b) b) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma c10_perm_eq_zero_of_row_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (i₀ : n) (hrow : ∀ j : n, M i₀ j = 0) :
    M.permanent = 0 := by
  unfold Matrix.permanent
  refine Finset.sum_eq_zero fun σ _ => ?_
  refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) ?_
  simp only [Equiv.apply_symm_apply, hrow]

lemma c11_probe_explicit (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ M) :
    M.permanent.im = 0 ∧ 0 ≤ M.permanent.re := by
  letI : PartialOrder ℂ := Complex.partialOrder
  exact c2_psd_perm_nonneg hM

open scoped ComplexOrder in
lemma c11_probe_open_in (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.PosSemidef) :
    M.permanent.im = 0 ∧ 0 ≤ M.permanent.re :=
  c2_psd_perm_nonneg hM

lemma c11_tmp_check (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ M) :
    @LE.le ℂ Complex.partialOrder.toLE (0 : ℂ) M.permanent := by
  letI : PartialOrder ℂ := Complex.partialOrder
  rw [Complex.le_def]
  have h := c2_psd_perm_nonneg hM
  exact ⟨h.2, h.1.symm⟩

lemma c11_m2_equality_iff_offdiag_zero (k : ℕ) (hk : 2 ≤ k)
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (hPD : ∀ i : Fin 2, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i)) :
    A.permanent = (FullOldProblems.blockPermanentMatrix A).permanent ↔
      ∀ i j : Fin 2, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0 := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  constructor
  · intro heq
    have hgap : A.permanent - (FullOldProblems.blockPermanentMatrix A).permanent = 0 :=
      sub_eq_zero.mpr heq
    rw [c8_m2_gap_eq_sum_strata k (by omega) A hA.isHermitian] at hgap
    have hsum_re : (∑ r ∈ Finset.Ico 1 k, (c2_crossStratum k A r).re) = 0 := by
      have h := congr_arg Complex.re hgap
      simpa only [Complex.re_sum, Complex.zero_re] using h
    have hnonneg : ∀ r ∈ Finset.Ico 1 k, 0 ≤ (c2_crossStratum k A r).re :=
      fun r _ => (c8_crossStratum_nonneg k r A hA).2
    have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have h1_re : (c2_crossStratum k A 1).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_re 1 h1_mem
    rw [c8_crossStratum_eq_trace k 1 A hA.isHermitian] at h1_re
    obtain ⟨c0, hc0, hP0⟩ := c9_Q0_lower_bound k 1 (by omega) A (hPD 0)
    obtain ⟨c1, hc1, hP1⟩ := c9_Q1_lower_bound k 1 (by omega) A (hPD 1)
    have hQ1 : (c3_Q1 k 1 A).PosSemidef := c6_Q1_posSemidef k 1 A hA
    have hZ0 := c9_trace_quad_eq_zero_imp_zero (c3_Q0 k 1 A) (c3_Q1 k 1 A) (c3_Z k 1 A)
      c0 c1 hc0 hc1 hQ1 hP0 hP1 h1_re
    have h01 : ∀ a b : Fin k, A (0, a) (1, b) = 0 := by
      intro a b
      have hsub := hZ0 ⟨{a}, Finset.card_singleton a⟩ ⟨{b}, Finset.card_singleton b⟩
      rw [c4_check_Z_type k 1 A, c3_subPerm_singleton] at hsub
      exact hsub
    intro i j hij a b
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
    | ⟨0, _⟩, ⟨1, _⟩ => exact h01 a b
    | ⟨1, _⟩, ⟨0, _⟩ =>
      have hh : A (1, a) (0, b) = star (A (0, b) (1, a)) := by
        have hH := congr_fun (congr_fun hA.isHermitian (1, a)) (0, b)
        simpa only [Matrix.conjTranspose_apply] using hH.symm
      rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
          hh, h01 b a, star_zero]
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
  · intro h0
    exact c2_block_diag_eq 2 k (by omega) A h0

lemma c11_m2_k2_equality_iff
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (hPD : ∀ i : Fin 2, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i)) :
    A.permanent = (FullOldProblems.blockPermanentMatrix A).permanent ↔
      ∀ i j : Fin 2, i ≠ j → ∀ a b : Fin 2, A (i, a) (j, b) = 0 :=
  c11_m2_equality_iff_offdiag_zero 2 le_rfl A hA hPD

lemma c11_m2_full_closure (k : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    @LE.le ℂ Complex.partialOrder.toLE (FullOldProblems.blockPermanentMatrix A).permanent A.permanent ∧
      (2 ≤ k →
        (∀ i : Fin 2, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i)) →
          (A.permanent = (FullOldProblems.blockPermanentMatrix A).permanent ↔
            ∀ i j : Fin 2, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0)) :=
  ⟨c8_lieb_two_block_m_eq_two k hk A hA,
    fun hk2 hPD => c11_m2_equality_iff_offdiag_zero k hk2 A hA hPD⟩

lemma c11_perm_one {α : Type*} [Fintype α] [DecidableEq α] :
    (1 : Matrix α α ℂ).permanent = 1 :=
  Matrix.permanent_one

lemma c11_posSemidef_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℂ)
    (hM : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ M) :
    @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (M.submatrix e e) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  obtain ⟨X, rfl⟩ := c2_posSemidef_exists_gram hM
  have hEq : (X * X.conjTranspose).submatrix e e =
      (X.submatrix e id) * (X.submatrix e id).conjTranspose := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id_eq]
  rw [hEq]
  exact c5_gram_posSemidef (X.submatrix e id)

lemma c11_fromBlocks_zero_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α α ℂ) (N : Matrix β β ℂ)
    (hM : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ M)
    (hN : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ N) :
    @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (Matrix.fromBlocks M (0 : Matrix α β ℂ) 0 N) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  obtain ⟨X, rfl⟩ := c2_posSemidef_exists_gram hM
  obtain ⟨Y, rfl⟩ := c2_posSemidef_exists_gram hN
  have hEq : Matrix.fromBlocks (X * X.conjTranspose) (0 : Matrix α β ℂ) 0 (Y * Y.conjTranspose) =
      (Matrix.fromBlocks X (0 : Matrix α β ℂ) 0 Y) *
      (Matrix.fromBlocks X (0 : Matrix α β ℂ) 0 Y).conjTranspose := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hEq]
  exact c5_gram_posSemidef (Matrix.fromBlocks X (0 : Matrix α β ℂ) 0 Y)

lemma c12_posDef_one {α : Type*} [Fintype α] [DecidableEq α] :
    @Matrix.PosDef _ _ _ Complex.partialOrder _ (1 : Matrix α α ℂ) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx => ?_⟩
  rw [Matrix.one_mulVec, Complex.lt_def]
  have hne : ∃ i : α, x i ≠ 0 := Function.ne_iff.mp hx
  rcases hne with ⟨i₀, hi₀⟩
  have hdot : star x ⬝ᵥ x = ∑ i : α, ((Complex.normSq (x i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj]
  rw [hdot, Complex.zero_re, Complex.zero_im]
  simp only [Complex.re_sum, Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im,
    Finset.sum_const_zero, and_true]
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩

lemma c12_posDef_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ)
    (hM : @Matrix.PosDef _ _ _ Complex.partialOrder _ M) :
    @Matrix.PosDef _ _ _ Complex.partialOrder _ (M.submatrix e e) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hM.1 (e i)) (e j)
  · have hy : x ∘ e.symm ≠ 0 := by
      intro h
      apply hx
      ext i
      have := congrFun h (e i)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using this
    have heq : star x ⬝ᵥ (M.submatrix e e).mulVec x =
        star (x ∘ e.symm) ⬝ᵥ M.mulVec (x ∘ e.symm) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [heq]
    exact hM.2 hy

def c12_sumEquivFin2Prod (α : Type*) : α ⊕ α ≃ Fin 2 × α where
  toFun
    | Sum.inl x => (0, x)
    | Sum.inr x => (1, x)
  invFun := fun ⟨i, x⟩ => if i.val = 0 then Sum.inl x else Sum.inr x
  left_inv := by
    rintro (x | x) <;> rfl
  right_inv := by
    rintro ⟨i, x⟩
    fin_cases i <;> rfl

def c12_padEquiv (p q : ℕ) : (Fin p ⊕ Fin q) ⊕ (Fin q ⊕ Fin p) ≃ Fin 2 × Fin (p + q) :=
  ((Equiv.sumSumSumComm (Fin p) (Fin q) (Fin q) (Fin p)).trans
    (Equiv.sumCongr finSumFinEquiv (finSumFinEquiv.trans (finCongr (Nat.add_comm q p))))).trans
    (c12_sumEquivFin2Prod (Fin (p + q)))

lemma c12_fromBlocks_zero_posDef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix α α ℂ) (N : Matrix β β ℂ)
    (hM : @Matrix.PosDef _ _ _ Complex.partialOrder _ M)
    (hN : @Matrix.PosDef _ _ _ Complex.partialOrder _ N) :
    @Matrix.PosDef _ _ _ Complex.partialOrder _ (Matrix.fromBlocks M (0 : Matrix α β ℂ) 0 N) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM hN ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero,
      hM.1, hN.1]
  · set x1 : α → ℂ := x ∘ Sum.inl
    set x2 : β → ℂ := x ∘ Sum.inr
    have hsplit : star x ⬝ᵥ (Matrix.fromBlocks M (0 : Matrix α β ℂ) 0 N).mulVec x =
        star x1 ⬝ᵥ M.mulVec x1 + star x2 ⬝ᵥ N.mulVec x2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, x1, x2, Function.comp_apply]
    rw [hsplit]
    have hgeM : (0 : ℂ) ≤ star x1 ⬝ᵥ M.mulVec x1 := by
      by_cases h1 : x1 = 0
      · simp only [h1, star_zero, Matrix.mulVec_zero, dotProduct_zero, le_refl]
      · exact le_of_lt (hM.2 h1)
    have hgeN : (0 : ℂ) ≤ star x2 ⬝ᵥ N.mulVec x2 := by
      by_cases h2 : x2 = 0
      · simp only [h2, star_zero, Matrix.mulVec_zero, dotProduct_zero, le_refl]
      · exact le_of_lt (hN.2 h2)
    by_cases h1 : x1 = 0
    · have h2 : x2 ≠ 0 := by
        intro h2
        apply hx
        ext s
        cases s with
        | inl a => exact congrFun h1 a
        | inr b => exact congrFun h2 b
      have hlt := hN.2 h2
      rw [Complex.lt_def] at hlt ⊢
      rw [Complex.le_def] at hgeM
      simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at hgeM hlt ⊢
      exact ⟨by linarith, by linarith⟩
    · have hlt := hM.2 h1
      rw [Complex.lt_def] at hlt ⊢
      rw [Complex.le_def] at hgeN
      simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at hgeN hlt ⊢
      exact ⟨by linarith, by linarith⟩

lemma c12_padEquiv_symm_zero (p q : ℕ) (s : Fin p ⊕ Fin q) :
    (c12_padEquiv p q).symm (0, finSumFinEquiv s) =
      match s with
      | Sum.inl a => Sum.inl (Sum.inl a)
      | Sum.inr j => Sum.inr (Sum.inl j) := by
  rw [Equiv.symm_apply_eq]
  rcases s with a | j <;> rfl

lemma c12_padEquiv_symm_one (p q : ℕ) (s : Fin q ⊕ Fin p) :
    (c12_padEquiv p q).symm (1, (finSumFinEquiv.trans (finCongr (Nat.add_comm q p))) s) =
      match s with
      | Sum.inl b => Sum.inl (Sum.inr b)
      | Sum.inr a => Sum.inr (Sum.inr a) := by
  rw [Equiv.symm_apply_eq]
  rcases s with b | a <;> rfl

lemma c12_padMatrix_props (p q : ℕ) (hq : 1 ≤ q)
    (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    let e := c12_padEquiv p q
    let e0 : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
    let e1 : Fin q ⊕ Fin p ≃ Fin (p + q) := finSumFinEquiv.trans (finCongr (Nat.add_comm q p))
    let B : Matrix (Fin 2 × Fin (p + q)) (Fin 2 × Fin (p + q)) ℂ :=
      (Matrix.fromBlocks A (0 : Matrix (Fin p ⊕ Fin q) (Fin q ⊕ Fin p) ℂ) 0 1).submatrix e.symm e.symm
    B.permanent = A.permanent ∧
    (FullOldProblems.matrixBlock B 0 0).submatrix e0 e0 =
      Matrix.fromBlocks (A.submatrix Sum.inl Sum.inl) (0 : Matrix (Fin p) (Fin q) ℂ) 0 1 ∧
    (FullOldProblems.matrixBlock B 1 1).submatrix e1 e1 =
      Matrix.fromBlocks (A.submatrix Sum.inr Sum.inr) (0 : Matrix (Fin q) (Fin p) ℂ) 0 1 ∧
    (FullOldProblems.matrixBlock B 0 1).permanent = 0 := by
  intro e e0 e1 B
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [c10_perm_submatrix_equiv, c10_fromBlocks_zero_perm, c11_perm_one, mul_one]
  · ext s t
    simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, B]
    rw [c12_padEquiv_symm_zero, c12_padEquiv_symm_zero]
    rcases s with a | j <;> rcases t with a' | j' <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.submatrix_apply, Matrix.one_apply, Sum.inl.injEq]
  · ext s t
    simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, B]
    rw [c12_padEquiv_symm_one, c12_padEquiv_symm_one]
    rcases s with b | a <;> rcases t with b' | a' <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.submatrix_apply, Matrix.one_apply, Sum.inr.injEq]
  · apply c10_perm_eq_zero_of_row_zero _ (e0 (Sum.inr ⟨0, by omega⟩))
    intro y
    have hy : y = e1 (e1.symm y) := (Equiv.apply_symm_apply e1 y).symm
    rw [hy]
    simp only [FullOldProblems.matrixBlock, Matrix.submatrix_apply, B]
    rw [c12_padEquiv_symm_zero, c12_padEquiv_symm_one]
    rcases e1.symm y with b | a
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, reduceCtorEq, ↓reduceIte]

lemma c12_unequal_block_lieb (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    @LE.le ℂ Complex.partialOrder.toLE
      ((A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent)
      A.permanent := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let e := c12_padEquiv p q
  let e0 : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  let e1 : Fin q ⊕ Fin p ≃ Fin (p + q) := finSumFinEquiv.trans (finCongr (Nat.add_comm q p))
  let B : Matrix (Fin 2 × Fin (p + q)) (Fin 2 × Fin (p + q)) ℂ :=
    (Matrix.fromBlocks A (0 : Matrix (Fin p ⊕ Fin q) (Fin q ⊕ Fin p) ℂ) 0 1).submatrix e.symm e.symm
  have h1 : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (1 : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℂ) :=
    (c12_posDef_one (α := Fin q ⊕ Fin p)).posSemidef
  have hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B :=
    c11_posSemidef_submatrix_equiv e.symm _ (c11_fromBlocks_zero_posSemidef A 1 hA h1)
  obtain ⟨hBperm, hB00, hB11, hB01⟩ := c12_padMatrix_props p q hq A
  have hP00 : (FullOldProblems.matrixBlock B 0 0).permanent = (A.submatrix Sum.inl Sum.inl).permanent := by
    rw [← c10_perm_submatrix_equiv e0, hB00, c10_fromBlocks_zero_perm, c11_perm_one, mul_one]
  have hP11 : (FullOldProblems.matrixBlock B 1 1).permanent = (A.submatrix Sum.inr Sum.inr).permanent := by
    rw [← c10_perm_submatrix_equiv e1, hB11, c10_fromBlocks_zero_perm, c11_perm_one, mul_one]
  have hBP : (FullOldProblems.blockPermanentMatrix B).permanent =
      (A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent := by
    rw [c2_block_perm_m2_formula (p + q) B hB.isHermitian, hP00, hP11, hB01,
      map_zero, Complex.ofReal_zero, add_zero]
  have hLieb := c8_lieb_two_block_m_eq_two (p + q) (by omega) B hB
  rw [hBP, hBperm] at hLieb
  exact hLieb

lemma c13_complex_mul_le_mul_left {a b c : ℂ}
    (ha : @LE.le ℂ Complex.partialOrder.toLE 0 a)
    (hbc : @LE.le ℂ Complex.partialOrder.toLE b c) :
    @LE.le ℂ Complex.partialOrder.toLE (a * b) (a * c) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  rw [Complex.le_def] at ha hbc ⊢
  rcases ha with ⟨ha_re, ha_im⟩
  rcases hbc with ⟨hbc_re, hbc_im⟩
  simp only [Complex.zero_re, Complex.zero_im] at ha_re ha_im
  constructor
  · simp only [Complex.mul_re, ← ha_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hbc_re ha_re
  · simp only [Complex.mul_im, ← ha_im, zero_mul, add_zero, hbc_im]

def c13_headTailEquiv (m k : ℕ) : Fin k ⊕ (Fin m × Fin k) ≃ Fin (m + 1) × Fin k where
  toFun := fun s => match s with
    | Sum.inl a => (0, a)
    | Sum.inr (i, a) => (i.succ, a)
  invFun := fun p => Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
  left_inv := by
    intro s
    rcases s with a | ⟨i, a⟩
    · simp only [Fin.cases_zero]
    · simp only [Fin.cases_succ]
  right_inv := by
    intro ⟨i, a⟩
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cases_zero]
    · intro j
      simp only [Fin.cases_succ]

lemma c13_unequal_block_lieb_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (A : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    @LE.le ℂ Complex.partialOrder.toLE
      ((A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent)
      A.permanent := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let e : α ⊕ β ≃ Fin (Fintype.card α) ⊕ Fin (Fintype.card β) := Equiv.sumCongr eα eβ
  let A' := A.submatrix e.symm e.symm
  have hA' : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A' :=
    c11_posSemidef_submatrix_equiv e.symm A hA
  have h_lieb := c12_unequal_block_lieb (Fintype.card α) (Fintype.card β)
    Fintype.card_pos Fintype.card_pos A' hA'
  have h_perm : A'.permanent = A.permanent := c10_perm_submatrix_equiv e.symm A
  have h_inl : (A'.submatrix Sum.inl Sum.inl).permanent = (A.submatrix Sum.inl Sum.inl).permanent := by
    have heq : A'.submatrix Sum.inl Sum.inl = (A.submatrix Sum.inl Sum.inl).submatrix eα.symm eα.symm := by
      ext a b; rfl
    rw [heq]
    exact c10_perm_submatrix_equiv eα.symm (A.submatrix Sum.inl Sum.inl)
  have h_inr : (A'.submatrix Sum.inr Sum.inr).permanent = (A.submatrix Sum.inr Sum.inr).permanent := by
    have heq : A'.submatrix Sum.inr Sum.inr = (A.submatrix Sum.inr Sum.inr).submatrix eβ.symm eβ.symm := by
      ext a b; rfl
    rw [heq]
    exact c10_perm_submatrix_equiv eβ.symm (A.submatrix Sum.inr Sum.inr)
  rw [h_perm, h_inl, h_inr] at h_lieb
  exact h_lieb

lemma c13_posDef_diag_pos {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (hM : @Matrix.PosDef _ _ _ Complex.partialOrder _ M) (i : α) :
    0 < (M i i).re ∧ (M i i).im = 0 := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  have hne : (Finsupp.single i (1 : ℂ) : α →₀ ℂ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hpos := hM.2 hne
  rw [Finsupp.sum_single_index (by simp only [star_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero])] at hpos
  rw [Finsupp.sum_single_index (by simp only [mul_zero])] at hpos
  simp only [star_one, one_mul, mul_one] at hpos
  rw [Complex.lt_def] at hpos
  exact ⟨hpos.1, hpos.2.symm⟩

lemma c13_multiblock_lieb_prod_block_perm_le (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    @LE.le ℂ Complex.partialOrder.toLE
      (∏ i : Fin m, (FullOldProblems.matrixBlock A i i).permanent) A.permanent := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Fin.prod_univ_one]
    let e : Fin k ≃ Fin 1 × Fin k :=
      { toFun := fun a => (0, a)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun ⟨i, a⟩ => Prod.ext (Fin.eq_zero i).symm rfl }
    have hsub : FullOldProblems.matrixBlock A 0 0 = A.submatrix e e := by
      ext a b; rfl
    rw [hsub, c10_perm_submatrix_equiv e A]
  | succ n hn ih =>
    let e := c13_headTailEquiv n k
    let B := A.submatrix e e
    have hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B :=
      c11_posSemidef_submatrix_equiv e A hA
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin n × Fin k) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have h_lieb := c13_unequal_block_lieb_sum B hB
    have hB_perm : B.permanent = A.permanent := c10_perm_submatrix_equiv e A
    have hB00 : B.submatrix Sum.inl Sum.inl = FullOldProblems.matrixBlock A 0 0 := by
      ext a b; rfl
    let A_tail := B.submatrix Sum.inr Sum.inr
    have hA_tail : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A_tail :=
      hB.submatrix Sum.inr
    have h_ih := ih A_tail hA_tail
    have h_tail_blocks : (∏ i : Fin n, (FullOldProblems.matrixBlock A_tail i i).permanent) =
        ∏ i : Fin n, (FullOldProblems.matrixBlock A i.succ i.succ).permanent := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hblk : FullOldProblems.matrixBlock A_tail i i =
          FullOldProblems.matrixBlock A i.succ i.succ := by
        ext a b; rfl
      rw [hblk]
    rw [h_tail_blocks] at h_ih
    have h00_nonneg : @LE.le ℂ Complex.partialOrder.toLE 0
        (FullOldProblems.matrixBlock A 0 0).permanent := by
      have hnn := c2_psd_perm_nonneg (c2_matrixBlock_posSemidef (n + 1) k A hA 0)
      rw [Complex.le_def]
      exact ⟨hnn.2, hnn.1.symm⟩
    have h_step := c13_complex_mul_le_mul_left h00_nonneg h_ih
    rw [hB_perm, hB00] at h_lieb
    rw [Fin.prod_univ_succ]
    exact le_trans h_step h_lieb

lemma c13_unequal_block_rigidity (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (A : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (h0 : @Matrix.PosDef _ _ _ Complex.partialOrder _ (A.submatrix Sum.inl Sum.inl))
    (h1 : @Matrix.PosDef _ _ _ Complex.partialOrder _ (A.submatrix Sum.inr Sum.inr)) :
    A.permanent = (A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent ↔
      (∀ a b, A (Sum.inl a) (Sum.inr b) = 0) ∧ (∀ b a, A (Sum.inr b) (Sum.inl a) = 0) := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let e := c12_padEquiv p q
  let e0 : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  let e1 : Fin q ⊕ Fin p ≃ Fin (p + q) := finSumFinEquiv.trans (finCongr (Nat.add_comm q p))
  let B := (Matrix.fromBlocks A (0 : Matrix (Fin p ⊕ Fin q) (Fin q ⊕ Fin p) ℂ) 0 1).submatrix e.symm e.symm
  have hprops := c12_padMatrix_props p q hq A
  rcases hprops with ⟨hB_perm, hB00, hB11, hB01_perm⟩
  have hB_psd : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B :=
    c11_posSemidef_submatrix_equiv e.symm _
      (c11_fromBlocks_zero_posSemidef A 1 hA c12_posDef_one.posSemidef)
  have hPD0 : @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock B 0 0) := by
    have hre : FullOldProblems.matrixBlock B 0 0 =
        ((FullOldProblems.matrixBlock B 0 0).submatrix e0 e0).submatrix e0.symm e0.symm := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [hre, hB00]
    exact c12_posDef_submatrix_equiv e0.symm _
      (c12_fromBlocks_zero_posDef _ 1 h0 c12_posDef_one)
  have hPD1 : @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock B 1 1) := by
    have hre : FullOldProblems.matrixBlock B 1 1 =
        ((FullOldProblems.matrixBlock B 1 1).submatrix e1 e1).submatrix e1.symm e1.symm := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [hre, hB11]
    exact c12_posDef_submatrix_equiv e1.symm _
      (c12_fromBlocks_zero_posDef _ 1 h1 c12_posDef_one)
  have hPD : ∀ i : Fin 2, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock B i i) := by
    intro i
    rcases i with ⟨_ | _ | _, hi⟩
    · exact hPD0
    · exact hPD1
    · omega
  have hP0 : (FullOldProblems.matrixBlock B 0 0).permanent = (A.submatrix Sum.inl Sum.inl).permanent := by
    rw [← c10_perm_submatrix_equiv e0 (FullOldProblems.matrixBlock B 0 0), hB00,
      c10_fromBlocks_zero_perm, c11_perm_one, mul_one]
  have hP1 : (FullOldProblems.matrixBlock B 1 1).permanent = (A.submatrix Sum.inr Sum.inr).permanent := by
    rw [← c10_perm_submatrix_equiv e1 (FullOldProblems.matrixBlock B 1 1), hB11,
      c10_fromBlocks_zero_perm, c11_perm_one, mul_one]
  have hBPM : (FullOldProblems.blockPermanentMatrix B).permanent =
      (A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent := by
    rw [c2_block_perm_m2_formula (p + q) B hB_psd.isHermitian, hB01_perm,
      Complex.normSq_zero, Complex.ofReal_zero, add_zero, hP0, hP1]
  have hiff := c11_m2_equality_iff_offdiag_zero (p + q) (by omega) B hB_psd hPD
  rw [hB_perm, hBPM] at hiff
  rw [hiff]
  constructor
  · intro h
    constructor
    · intro a b
      have h01 := h 0 1 (by decide) (e0 (Sum.inl a)) (e1 (Sum.inl b))
      simp only [B, Matrix.submatrix_apply, e, e0, e1,
        c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₁₁] at h01
      exact h01
    · intro b a
      have h10 := h 1 0 (by decide) (e1 (Sum.inl b)) (e0 (Sum.inl a))
      simp only [B, Matrix.submatrix_apply, e, e0, e1,
        c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₁₁] at h10
      exact h10
  · rintro ⟨h01, h10⟩ i j hij x y
    rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩
    · exact absurd rfl hij
    · have hx : x = e0 (e0.symm x) := (e0.apply_symm_apply x).symm
      have hy : y = e1 (e1.symm y) := (e1.apply_symm_apply y).symm
      change B (0, x) (1, y) = 0
      rw [hx, hy]
      rcases e0.symm x with a | j0 <;> rcases e1.symm y with b | a1
      · simp only [B, Matrix.submatrix_apply, e, e0, e1,
          c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₁₁]
        exact h01 a b
      · simp only [B, Matrix.submatrix_apply, e, e0, e1,
          c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      · simp only [B, Matrix.submatrix_apply, e, e0, e1,
          c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · simp only [B, Matrix.submatrix_apply, e, e0, e1,
          c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₂₂]
        exact Matrix.one_apply_ne (by intro h; cases h)
    · omega
    · have hx : x = e1 (e1.symm x) := (e1.apply_symm_apply x).symm
      have hy : y = e0 (e0.symm y) := (e0.apply_symm_apply y).symm
      change B (1, x) (0, y) = 0
      rw [hx, hy]
      rcases e1.symm x with b | a1 <;> rcases e0.symm y with a | j0
      · simp only [B, Matrix.submatrix_apply, e, e0, e1,
          c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₁₁]
        exact h10 b a
      · simp only [B, Matrix.submatrix_apply, e, e0, e1,
          c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      · simp only [B, Matrix.submatrix_apply, e, e0, e1,
          c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · simp only [B, Matrix.submatrix_apply, e, e0, e1,
          c12_padEquiv_symm_zero, c12_padEquiv_symm_one, Matrix.fromBlocks_apply₂₂]
        exact Matrix.one_apply_ne (by intro h; cases h)
    · exact absurd rfl hij
    · omega
    · omega
    · omega
    · omega

lemma c13_unequal_block_rigidity_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (A : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (h0 : @Matrix.PosDef _ _ _ Complex.partialOrder _ (A.submatrix Sum.inl Sum.inl))
    (h1 : @Matrix.PosDef _ _ _ Complex.partialOrder _ (A.submatrix Sum.inr Sum.inr)) :
    A.permanent = (A.submatrix Sum.inl Sum.inl).permanent * (A.submatrix Sum.inr Sum.inr).permanent ↔
      (∀ a b, A (Sum.inl a) (Sum.inr b) = 0) ∧ (∀ b a, A (Sum.inr b) (Sum.inl a) = 0) := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let e : α ⊕ β ≃ Fin (Fintype.card α) ⊕ Fin (Fintype.card β) := Equiv.sumCongr eα eβ
  let A' := A.submatrix e.symm e.symm
  have hA' : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A' :=
    c11_posSemidef_submatrix_equiv e.symm A hA
  have h0_eq : A'.submatrix Sum.inl Sum.inl = (A.submatrix Sum.inl Sum.inl).submatrix eα.symm eα.symm := by
    ext a b; rfl
  have h1_eq : A'.submatrix Sum.inr Sum.inr = (A.submatrix Sum.inr Sum.inr).submatrix eβ.symm eβ.symm := by
    ext a b; rfl
  have h0' : @Matrix.PosDef _ _ _ Complex.partialOrder _ (A'.submatrix Sum.inl Sum.inl) := by
    rw [h0_eq]
    exact c12_posDef_submatrix_equiv eα.symm _ h0
  have h1' : @Matrix.PosDef _ _ _ Complex.partialOrder _ (A'.submatrix Sum.inr Sum.inr) := by
    rw [h1_eq]
    exact c12_posDef_submatrix_equiv eβ.symm _ h1
  have hiff := c13_unequal_block_rigidity (Fintype.card α) (Fintype.card β)
    Fintype.card_pos Fintype.card_pos A' hA' h0' h1'
  have h_perm : A'.permanent = A.permanent := c10_perm_submatrix_equiv e.symm A
  have h_inl : (A'.submatrix Sum.inl Sum.inl).permanent = (A.submatrix Sum.inl Sum.inl).permanent := by
    rw [h0_eq]; exact c10_perm_submatrix_equiv eα.symm _
  have h_inr : (A'.submatrix Sum.inr Sum.inr).permanent = (A.submatrix Sum.inr Sum.inr).permanent := by
    rw [h1_eq]; exact c10_perm_submatrix_equiv eβ.symm _
  rw [h_perm, h_inl, h_inr] at hiff
  rw [hiff]
  constructor
  · rintro ⟨h01, h10⟩
    refine ⟨fun a b => ?_, fun b a => ?_⟩
    · have := h01 (eα a) (eβ b)
      simp only [A', Matrix.submatrix_apply, e, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply] at this
      exact this
    · have := h10 (eβ b) (eα a)
      simp only [A', Matrix.submatrix_apply, e, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply] at this
      exact this
  · rintro ⟨h01, h10⟩
    refine ⟨fun a b => h01 (eα.symm a) (eβ.symm b), fun b a => h10 (eβ.symm b) (eα.symm a)⟩

lemma c13_blockDiag_posDef (m k : ℕ) (hm : 1 ≤ m)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hPD : ∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i))
    (hoff : ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0) :
    @Matrix.PosDef _ _ _ Complex.partialOrder _ A := by
  induction m, hm using Nat.le_induction with
  | base =>
    let e : Fin 1 × Fin k ≃ Fin k :=
      { toFun := Prod.snd
        invFun := fun a => (0, a)
        left_inv := fun ⟨i, a⟩ => Prod.ext (Fin.eq_zero i).symm rfl
        right_inv := fun _ => rfl }
    have hA_eq : A = (FullOldProblems.matrixBlock A 0 0).submatrix e e := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, e, Equiv.coe_fn_mk]
      rw [Fin.eq_zero i, Fin.eq_zero j]
    rw [hA_eq]
    exact c12_posDef_submatrix_equiv e _ (hPD 0)
  | succ n hn ih =>
    let e := c13_headTailEquiv n k
    let B := A.submatrix e e
    let A_tail := B.submatrix Sum.inr Sum.inr
    have hPD_tail : ∀ i : Fin n, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A_tail i i) := by
      intro i
      have hblk : FullOldProblems.matrixBlock A_tail i i = FullOldProblems.matrixBlock A i.succ i.succ := by
        ext a b; rfl
      rw [hblk]
      exact hPD i.succ
    have hoff_tail : ∀ i j : Fin n, i ≠ j → ∀ a b : Fin k, A_tail (i, a) (j, b) = 0 := by
      intro i j hij a b
      exact hoff i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) a b
    have h_tail_pd := ih A_tail hPD_tail hoff_tail
    have hB_eq : B = Matrix.fromBlocks (FullOldProblems.matrixBlock A 0 0) 0 0 A_tail := by
      ext x y
      rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
      · rfl
      · exact hoff 0 j.succ (Fin.succ_ne_zero j).symm a b
      · exact hoff i.succ 0 (Fin.succ_ne_zero i) a b
      · rfl
    have hB_pd : @Matrix.PosDef _ _ _ Complex.partialOrder _ B := by
      rw [hB_eq]
      exact c12_fromBlocks_zero_posDef _ _ (hPD 0) h_tail_pd
    have hA_eq : A = B.submatrix e.symm e.symm := by
      ext x y
      simp only [B, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [hA_eq]
    exact c12_posDef_submatrix_equiv e.symm B hB_pd

lemma c13_marcus_diag_perm (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    @LE.le ℂ Complex.partialOrder.toLE (∏ i : Fin n, A i i) A.permanent := by
  let e : Fin n × Fin 1 ≃ Fin n :=
    { toFun := Prod.fst
      invFun := fun i => (i, 0)
      left_inv := fun ⟨i, a⟩ => Prod.ext rfl (Fin.eq_zero a).symm
      right_inv := fun _ => rfl }
  let B := A.submatrix e e
  have hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B :=
    c11_posSemidef_submatrix_equiv e A hA
  have h := c13_multiblock_lieb_prod_block_perm_le n 1 hn le_rfl B hB
  have hB_perm : B.permanent = A.permanent := c10_perm_submatrix_equiv e A
  have h_prod : (∏ i : Fin n, (FullOldProblems.matrixBlock B i i).permanent) = ∏ i : Fin n, A i i := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have : Unique (Equiv.Perm (Fin 1)) :=
      { default := 1
        uniq := fun σ => Equiv.ext (fun x => Subsingleton.elim (σ x) ((1 : Equiv.Perm (Fin 1)) x)) }
    rw [Matrix.permanent, Fintype.sum_unique, Fin.prod_univ_one]
    rfl
  rw [hB_perm, h_prod] at h
  exact h

lemma c13_posDef_perm_pos {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (hM : @Matrix.PosDef _ _ _ Complex.partialOrder _ M) :
    0 < M.permanent.re ∧ M.permanent.im = 0 := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  rcases isEmpty_or_nonempty α with hE | hNE
  · have h1 : M.permanent = 1 := by
      have : Unique (Equiv.Perm α) :=
        { default := 1
          uniq := fun σ => Equiv.ext (fun x => hE.elim x) }
      rw [Matrix.permanent, Fintype.sum_unique]
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [h1]
    exact ⟨zero_lt_one, rfl⟩
  · let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    let M' := M.submatrix e e
    have hM' : @Matrix.PosDef _ _ _ Complex.partialOrder _ M' :=
      c12_posDef_submatrix_equiv e M hM
    have h_marcus := c13_marcus_diag_perm (Fintype.card α) Fintype.card_pos M' hM'.posSemidef
    have h_diag : ∀ i : Fin (Fintype.card α), 0 < (M' i i).re ∧ (M' i i).im = 0 :=
      fun i => c13_posDef_diag_pos M' hM' i
    have h_prod_eq : (∏ i : Fin (Fintype.card α), M' i i) =
        ((∏ i : Fin (Fintype.card α), (M' i i).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      exact Complex.ext rfl (h_diag i).2
    have h_prod_pos : 0 < ∏ i : Fin (Fintype.card α), (M' i i).re :=
      Finset.prod_pos (fun i _ => (h_diag i).1)
    rw [h_prod_eq, Complex.le_def] at h_marcus
    simp only [Complex.ofReal_re, Complex.ofReal_im] at h_marcus
    have h_perm : M'.permanent = M.permanent := c10_perm_submatrix_equiv e M
    rw [h_perm] at h_marcus
    exact ⟨lt_of_lt_of_le h_prod_pos h_marcus.1, h_marcus.2.symm⟩

lemma c14_tmp_probe_headTail (m k : ℕ) (a : Fin k) (i : Fin m) :
    c13_headTailEquiv m k (Sum.inl a) = (0, a) ∧
    c13_headTailEquiv m k (Sum.inr (i, a)) = (i.succ, a) := by
  constructor <;> rfl

lemma c14_blockDiag_perm_eq (m k : ℕ)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hdiag : ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0) :
    A.permanent = ∏ i : Fin m, (FullOldProblems.matrixBlock A i i).permanent := by
  induction m with
  | zero =>
    rw [Matrix.permanent, Finset.sum_eq_single (1 : Equiv.Perm (Fin 0 × Fin k))]
    · rw [Finset.prod_eq_one (fun x _ => Fin.elim0 x.1),
          Finset.prod_eq_one (fun i _ => Fin.elim0 i)]
    · intro σ _ hσ
      exact absurd (Equiv.ext fun x => Fin.elim0 x.1) hσ
    · intro h
      exact absurd (Finset.mem_univ 1) h
  | succ m ih =>
    let e := c13_headTailEquiv m k
    let A_tail : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ :=
      fun p q => A (p.1.succ, p.2) (q.1.succ, q.2)
    have hsub : A.submatrix e e =
        Matrix.fromBlocks (FullOldProblems.matrixBlock A 0 0) 0 0 A_tail := by
      ext x y
      cases x with
      | inl a =>
        cases y with
        | inl b => rfl
        | inr q =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          exact hdiag 0 q.1.succ (Fin.succ_ne_zero q.1).symm a q.2
      | inr p =>
        cases y with
        | inl b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          exact hdiag p.1.succ 0 (Fin.succ_ne_zero p.1) p.2 b
        | inr q => rfl
    have hperm : A.permanent = (A.submatrix e e).permanent :=
      (c10_perm_submatrix_equiv e A).symm
    rw [hperm, hsub, c10_fromBlocks_zero_perm]
    have htail_diag : ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A_tail (i, a) (j, b) = 0 := by
      intro i j hij a b
      exact hdiag i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) a b
    rw [ih A_tail htail_diag, Fin.prod_univ_succ]
    rfl

lemma c14_multiblock_diag_equality_iff (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (hPD : ∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i)) :
    A.permanent = ∏ i : Fin m, (FullOldProblems.matrixBlock A i i).permanent ↔
      ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0 := by
  constructor
  · intro heq
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        intro i j hij
        exact absurd (Fin.ext (by omega)) hij
      · have hm' : 1 ≤ m := by omega
        have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        have : Nonempty (Fin m × Fin k) := ⟨(⟨0, hm'⟩, ⟨0, hk⟩)⟩
        let _ : PartialOrder ℂ := Complex.partialOrder
        let e := c13_headTailEquiv m k
        let B := A.submatrix e e
        let A_tail : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := B.submatrix Sum.inr Sum.inr
        have hB : B.PosSemidef := c11_posSemidef_submatrix_equiv e A hA
        have hAtail_psd : A_tail.PosSemidef := hB.submatrix Sum.inr
        have h0_pd : (B.submatrix Sum.inl Sum.inl).PosDef := hPD 0
        have h0_pos := c13_posDef_perm_pos (FullOldProblems.matrixBlock A 0 0) (hPD 0)
        have h0_nonneg : (0 : ℂ) ≤ (FullOldProblems.matrixBlock A 0 0).permanent :=
          Complex.le_def.mpr ⟨le_of_lt h0_pos.1, h0_pos.2.symm⟩
        have h0_ne : (FullOldProblems.matrixBlock A 0 0).permanent ≠ 0 := by
          intro h0
          have hre := congr_arg Complex.re h0
          simp only [Complex.zero_re] at hre
          linarith [h0_pos.1]
        have h_tail_le :
            (∏ i : Fin m, (FullOldProblems.matrixBlock A_tail i i).permanent) ≤ A_tail.permanent :=
          c13_multiblock_lieb_prod_block_perm_le m k hm' hk A_tail hAtail_psd
        have h_mul_le :
            (FullOldProblems.matrixBlock A 0 0).permanent *
              (∏ i : Fin m, (FullOldProblems.matrixBlock A_tail i i).permanent) ≤
            (FullOldProblems.matrixBlock A 0 0).permanent * A_tail.permanent :=
          c13_complex_mul_le_mul_left h0_nonneg h_tail_le
        have h_unequal :
            (FullOldProblems.matrixBlock A 0 0).permanent * A_tail.permanent ≤ B.permanent :=
          c13_unequal_block_lieb_sum B hB
        have hB_eq_prod :
            B.permanent = (FullOldProblems.matrixBlock A 0 0).permanent *
              (∏ i : Fin m, (FullOldProblems.matrixBlock A_tail i i).permanent) := by
          rw [c10_perm_submatrix_equiv e A, heq, Fin.prod_univ_succ]
          rfl
        have h_eq_B : B.permanent = (FullOldProblems.matrixBlock A 0 0).permanent * A_tail.permanent :=
          le_antisymm (hB_eq_prod.symm ▸ h_mul_le) h_unequal
        have h_tail_eq :
            A_tail.permanent = ∏ i : Fin m, (FullOldProblems.matrixBlock A_tail i i).permanent :=
          mul_left_cancel₀ h0_ne (h_eq_B.symm.trans hB_eq_prod)
        have h_tail_diag : ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A_tail (i, a) (j, b) = 0 :=
          ih hm' A_tail hAtail_psd (fun i => hPD i.succ) h_tail_eq
        have h_tail_pd : A_tail.PosDef :=
          c13_blockDiag_posDef m k hm' A_tail (fun i => hPD i.succ) h_tail_diag
        have h_rig := (c13_unequal_block_rigidity_sum B hB h0_pd h_tail_pd).mp h_eq_B
        intro i j
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · intro hij
            exact absurd rfl hij
          · intro j' _ a b
            exact h_rig.1 a (j', b)
        · intro i'
          refine Fin.cases ?_ ?_ j
          · intro _ a b
            exact h_rig.2 (i', a) b
          · intro j' hij a b
            exact h_tail_diag i' j' (fun h => hij (congrArg Fin.succ h)) a b
  · intro hdiag
    exact c14_blockDiag_perm_eq m k A hdiag

lemma c14_marcus_diag_equality_iff (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (hdiag : ∀ i : Fin n, 0 < (A i i).re) :
    A.permanent = ∏ i : Fin n, A i i ↔ ∀ i j : Fin n, i ≠ j → A i j = 0 := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  let e : Fin n × Fin 1 ≃ Fin n :=
    { toFun := Prod.fst
      invFun := fun i => (i, 0)
      left_inv := fun ⟨_, a⟩ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  let B : Matrix (Fin n × Fin 1) (Fin n × Fin 1) ℂ := A.submatrix e e
  have hB_psd : B.PosSemidef := c11_posSemidef_submatrix_equiv e A hA
  have hB_pd : ∀ i : Fin n, (FullOldProblems.matrixBlock B i i).PosDef := by
    intro i
    have hstar : star (A i i) = A i i := by
      simpa only [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.isHermitian i) i
    have him : (A i i).im = 0 := by
      have h1 := congr_arg Complex.im hstar
      rw [Complex.star_def, Complex.conj_im] at h1
      linarith
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext a b
      rw [Fin.eq_zero a, Fin.eq_zero b]
      change star (A i i) = A i i
      exact hstar
    · intro x hx
      have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        funext a
        rw [Fin.eq_zero a]
        exact h0
      have hnorm : 0 < (x 0).re * (x 0).re + (x 0).im * (x 0).im := by
        by_contra hle
        push Not at hle
        apply hx0
        apply Complex.ext
        · simp only [Complex.zero_re]; nlinarith
        · simp only [Complex.zero_im]; nlinarith
      have hval : star x ⬝ᵥ (FullOldProblems.matrixBlock B i i).mulVec x =
          star (x 0) * (A i i * x 0) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply]
        rfl
      rw [hval, Complex.lt_def]
      constructor
      · have hre : (star (x 0) * (A i i * x 0)).re =
            ((x 0).re * (x 0).re + (x 0).im * (x 0).im) * (A i i).re := by
          simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
            Complex.conj_im, him]
          ring
        rw [Complex.zero_re, hre]
        exact mul_pos hnorm (hdiag i)
      · have him2 : (star (x 0) * (A i i * x 0)).im = 0 := by
          simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
            Complex.conj_im, him]
          ring
        rw [Complex.zero_im, him2]
  have hblock_perm : ∀ i : Fin n, (FullOldProblems.matrixBlock B i i).permanent = A i i := by
    intro i
    rw [Matrix.permanent, Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
    · rw [Fin.prod_univ_one]
      rfl
    · intro σ _ hσ
      exact absurd (Subsingleton.elim σ 1) hσ
    · intro h
      exact absurd (Finset.mem_univ 1) h
  have hiff := c14_multiblock_diag_equality_iff n 1 hn le_rfl B hB_psd hB_pd
  rw [c10_perm_submatrix_equiv e A] at hiff
  simp only [hblock_perm] at hiff
  rw [hiff]
  constructor
  · intro h i j hij
    exact h i j hij 0 0
  · intro h i j hij _ _
    exact h i j hij

def c14_wreathEmbed (m k : ℕ) (hk : 1 ≤ k) :
    Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin k)) ↪ Equiv.Perm (Fin m × Fin k) where
  toFun p :=
    { toFun := fun x => (p.1 x.1, p.2 x.1 x.2)
      invFun := fun y => (p.1.symm y.1, (p.2 (p.1.symm y.1)).symm y.2)
      left_inv := fun ⟨i, a⟩ => by
        simp only [Equiv.symm_apply_apply]
      right_inv := fun ⟨i, a⟩ => by
        simp only [Equiv.apply_symm_apply] }
  inj' := by
    intro ⟨π₁, τ₁⟩ ⟨π₂, τ₂⟩ h
    have hpt : ∀ i a, (π₁ i, τ₁ i a) = (π₂ i, τ₂ i a) := fun i a =>
      Equiv.congr_fun h (i, a)
    have hπ : π₁ = π₂ := Equiv.ext fun i => congr_arg Prod.fst (hpt i ⟨0, hk⟩)
    have hτ : τ₁ = τ₂ := funext fun i => Equiv.ext fun a => congr_arg Prod.snd (hpt i a)
    exact Prod.ext hπ hτ

lemma c14_prod_real_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ x ∈ s, 0 ≤ (f x).re ∧ (f x).im = 0) :
    0 ≤ (∏ x ∈ s, f x).re ∧ (∏ x ∈ s, f x).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Complex.one_re, Complex.one_im, zero_le_one, and_self]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_re, ha'.2, hs'.2, mul_zero, sub_zero]
      exact mul_nonneg ha'.1 hs'.1
    · rw [Complex.mul_im, ha'.2, hs'.2, mul_zero, zero_mul, add_zero]

lemma c14_prod_real_pos {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ x ∈ s, 0 < (f x).re ∧ (f x).im = 0) :
    0 < (∏ x ∈ s, f x).re ∧ (∏ x ∈ s, f x).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Complex.one_re, Complex.one_im, zero_lt_one, and_self]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_re, ha'.2, hs'.2, mul_zero, sub_zero]
      exact mul_pos ha'.1 hs'.1
    · rw [Complex.mul_im, ha'.2, hs'.2, mul_zero, zero_mul, add_zero]

lemma c15_wreathEmbed_apply (m k : ℕ) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin m)) (τ : Fin m → Equiv.Perm (Fin k)) (x : Fin m × Fin k) :
    c14_wreathEmbed m k hk (π, τ) x = (π x.1, τ x.1 x.2) := rfl

lemma c15_blockPerm_eq_sum_wreath (m k : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) :
    (FullOldProblems.blockPermanentMatrix A).permanent =
      ∑ σ ∈ Finset.univ.map (c14_wreathEmbed m k hk), ∏ x : Fin m × Fin k, A (σ x) x := by
  rw [Finset.sum_map, ← Finset.univ_product_univ, Finset.sum_product]
  rw [Matrix.permanent]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [FullOldProblems.blockPermanentMatrix, FullOldProblems.matrixBlock, Matrix.permanent]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

lemma c15_nonneg_swap_not_mem_wreath (m k : ℕ) (hk : 1 ≤ k) (hk2 : 2 ≤ k)
    (i j : Fin m) (hij : i ≠ j) (a b : Fin k) :
    Equiv.swap (i, a) (j, b) ∉ Finset.univ.map (c14_wreathEmbed m k hk) := by
  rw [Finset.mem_map]
  rintro ⟨⟨π, τ⟩, -, hσ⟩
  let a' : Fin k := if a = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have ha' : a' ≠ a := by
    dsimp only [a']
    split_ifs with h
    · rw [h]; intro heq; exact Nat.one_ne_zero (congr_arg Fin.val heq)
    · exact fun heq => h heq.symm
  have h1 : π i = j := by
    have := congr_arg Prod.fst (Equiv.congr_fun hσ (i, a))
    simpa only [c15_wreathEmbed_apply, Equiv.swap_apply_left] using this
  have h2 : π i = i := by
    have hne1 : (i, a') ≠ (i, a) := fun h => ha' (congr_arg Prod.snd h)
    have hne2 : (i, a') ≠ (j, b) := fun h => hij (congr_arg Prod.fst h)
    have := congr_arg Prod.fst (Equiv.congr_fun hσ (i, a'))
    simpa only [c15_wreathEmbed_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using this
  exact hij (h2.symm.trans h1)

lemma c15_nonneg_all_mk_closure (m k : ℕ) (_hm : 1 ≤ m) (hk : 1 ≤ k)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (hnn : ∀ x y : Fin m × Fin k, @LE.le ℂ Complex.partialOrder.toLE 0 (A x y)) :
    @LE.le ℂ Complex.partialOrder.toLE (FullOldProblems.blockPermanentMatrix A).permanent A.permanent ∧
    (2 ≤ k → (∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i)) →
      (A.permanent = (FullOldProblems.blockPermanentMatrix A).permanent ↔
        ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0)) := by
  let S : Finset (Equiv.Perm (Fin m × Fin k)) := Finset.univ.map (c14_wreathEmbed m k hk)
  have hterm : ∀ σ : Equiv.Perm (Fin m × Fin k),
      0 ≤ (∏ x : Fin m × Fin k, A (σ x) x).re ∧ (∏ x : Fin m × Fin k, A (σ x) x).im = 0 := by
    intro σ
    apply c14_prod_real_nonneg
    intro x _
    have hx := Complex.le_def.mp (hnn (σ x) x)
    exact ⟨by simpa only [Complex.zero_re] using hx.1, by simpa only [Complex.zero_im] using hx.2.symm⟩
  have hsplit : A.permanent =
      (FullOldProblems.blockPermanentMatrix A).permanent +
        ∑ σ ∈ Finset.univ \ S, ∏ x : Fin m × Fin k, A (σ x) x := by
    rw [c15_blockPerm_eq_sum_wreath m k hk A, Matrix.permanent]
    have hsd := Finset.sum_sdiff (Finset.subset_univ S)
      (f := fun σ : Equiv.Perm (Fin m × Fin k) => ∏ x : Fin m × Fin k, A (σ x) x)
    rw [add_comm] at hsd
    exact hsd.symm
  have hR_re : 0 ≤ (∑ σ ∈ Finset.univ \ S, ∏ x : Fin m × Fin k, A (σ x) x).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun σ _ => (hterm σ).1
  have hR_im : (∑ σ ∈ Finset.univ \ S, ∏ x : Fin m × Fin k, A (σ x) x).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun σ _ => (hterm σ).2
  constructor
  · rw [hsplit, Complex.le_def]
    simp only [Complex.add_re, Complex.add_im, hR_im, add_zero]
    exact ⟨by linarith, trivial⟩
  · intro hk2 hPD
    constructor
    · intro heq i j hij a b
      by_contra hneq
      have hR0 : (∑ σ ∈ Finset.univ \ S, ∏ x : Fin m × Fin k, A (σ x) x) = 0 := by
        have h1 : (FullOldProblems.blockPermanentMatrix A).permanent +
            ∑ σ ∈ Finset.univ \ S, ∏ x : Fin m × Fin k, A (σ x) x =
            (FullOldProblems.blockPermanentMatrix A).permanent + 0 := by
          rw [← hsplit, heq, add_zero]
        exact add_left_cancel h1
      let σ : Equiv.Perm (Fin m × Fin k) := Equiv.swap (i, a) (j, b)
      have hσ_mem : σ ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, c15_nonneg_swap_not_mem_wreath m k hk hk2 i j hij a b⟩
      have hpos : 0 < (∏ x : Fin m × Fin k, A (σ x) x).re := by
        refine (c14_prod_real_pos Finset.univ (fun x => A (σ x) x) ?_).1
        intro x _
        by_cases hx1 : x = (i, a)
        · subst hx1
          have hsw : σ (i, a) = (j, b) := Equiv.swap_apply_left (i, a) (j, b)
          rw [hsw]
          have hne_sym : A (j, b) (i, a) ≠ 0 := by
            intro h0
            apply hneq
            have hH := congr_fun (congr_fun hA.1 (i, a)) (j, b)
            simp only [Matrix.conjTranspose_apply, h0, star_zero] at hH
            exact hH.symm
          have hx := Complex.le_def.mp (hnn (j, b) (i, a))
          have hre : 0 ≤ (A (j, b) (i, a)).re := by simpa only [Complex.zero_re] using hx.1
          have him : (A (j, b) (i, a)).im = 0 := by simpa only [Complex.zero_im] using hx.2.symm
          refine ⟨lt_of_le_of_ne hre fun hre0 => hne_sym (Complex.ext hre0.symm him), him⟩
        · by_cases hx2 : x = (j, b)
          · subst hx2
            have hsw : σ (j, b) = (i, a) := Equiv.swap_apply_right (i, a) (j, b)
            rw [hsw]
            have hx := Complex.le_def.mp (hnn (i, a) (j, b))
            have hre : 0 ≤ (A (i, a) (j, b)).re := by simpa only [Complex.zero_re] using hx.1
            have him : (A (i, a) (j, b)).im = 0 := by simpa only [Complex.zero_im] using hx.2.symm
            refine ⟨lt_of_le_of_ne hre fun hre0 => hneq (Complex.ext hre0.symm him), him⟩
          · have hsw : σ x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
            rw [hsw]
            exact c13_posDef_diag_pos (FullOldProblems.matrixBlock A x.1 x.1) (hPD x.1) x.2
      have hle : (∏ x : Fin m × Fin k, A (σ x) x).re ≤
          ∑ τ ∈ Finset.univ \ S, (∏ x : Fin m × Fin k, A (τ x) x).re :=
        Finset.single_le_sum (fun τ _ => (hterm τ).1) hσ_mem
      have hsum0 : ∑ τ ∈ Finset.univ \ S, (∏ x : Fin m × Fin k, A (τ x) x).re = 0 := by
        rw [← Complex.re_sum, hR0, Complex.zero_re]
      linarith
    · intro h0
      exact c2_block_diag_eq m k hk A h0

lemma c15_perm_diag_unitary_conj {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (u : α → ℂ) (hu : ∀ x, u x * star (u x) = 1) :
    (Matrix.of fun x y => u x * M x y * star (u y)).permanent = M.permanent := by
  simp only [Matrix.permanent, Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : (∏ x : α, u (σ x) * M (σ x) x * star (u x)) =
      (∏ x : α, u (σ x)) * (∏ x : α, M (σ x) x) * (∏ x : α, star (u x)) := by
    simp only [Finset.prod_mul_distrib]
  rw [h1, Equiv.prod_comp σ u, mul_right_comm, ← Finset.prod_mul_distrib]
  have h2 : (∏ x : α, u x * star (u x)) = 1 := Finset.prod_eq_one fun x _ => hu x
  rw [h2, one_mul]

lemma c15_quad_diag_unitary_conj {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (u : α → ℂ) (v : α → ℂ) :
    dotProduct (star v) ((Matrix.of fun x y => u x * M x y * star (u y)).mulVec v) =
      dotProduct (star (fun x => star (u x) * v x)) (M.mulVec (fun x => star (u x) * v x)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_mul', star_star]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma c15_finsupp_quad_eq_dotProduct {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (v : α →₀ ℂ) :
    (v.sum fun i xi => v.sum fun j xj => star xi * M i j * xj) =
      dotProduct (star (fun i => v i)) (M.mulVec (fun i => v i)) := by
  rw [Finsupp.sum_fintype _ _ (fun i => by
    simp only [Finsupp.sum, star_zero, zero_mul, Finset.sum_const_zero])]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun j => by simp only [mul_zero]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma c15_blockPerm_diag_unitary_conj (m k : ℕ)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (u : Fin m × Fin k → ℂ) (hu : ∀ x, u x * star (u x) = 1) :
    (FullOldProblems.blockPermanentMatrix
      (Matrix.of fun x y => u x * A x y * star (u y))).permanent =
      (FullOldProblems.blockPermanentMatrix A).permanent := by
  let U : Fin m → ℂ := fun i => ∏ a : Fin k, u (i, a)
  have hU : ∀ i : Fin m, U i * star (U i) = 1 := by
    intro i
    dsimp only [U]
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => hu (i, a)
  have hblk : FullOldProblems.blockPermanentMatrix (Matrix.of fun x y => u x * A x y * star (u y)) =
      Matrix.of fun i j => U i * FullOldProblems.blockPermanentMatrix A i j * star (U j) := by
    ext i j
    simp only [FullOldProblems.blockPermanentMatrix, FullOldProblems.matrixBlock,
      Matrix.permanent, Matrix.of_apply]
    dsimp only [U]
    rw [star_prod, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h1 : (∏ a : Fin k, u (i, τ a) * A (i, τ a) (j, a) * star (u (j, a))) =
        (∏ a : Fin k, u (i, τ a)) * (∏ a : Fin k, A (i, τ a) (j, a)) *
          (∏ a : Fin k, star (u (j, a))) := by
      simp only [Finset.prod_mul_distrib]
    rw [h1, Equiv.prod_comp τ (fun a => u (i, a))]
  rw [hblk]
  exact c15_perm_diag_unitary_conj (FullOldProblems.blockPermanentMatrix A) U hU

lemma c15_posSemidef_diag_unitary_conj {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (hM : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ M) (u : α → ℂ) :
    @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (Matrix.of fun x y => u x * M x y * star (u y)) := by
  refine ⟨?_, fun v => ?_⟩
  · ext x y
    have hH := congr_fun (congr_fun hM.1 x) y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star] at hH ⊢
    rw [hH]
    ring
  · let w : α →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun x => star (u x) * v x)
    have hw : (fun x => w x) = (fun x => star (u x) * v x) :=
      Finsupp.equivFunOnFinite.apply_symm_apply (fun x => star (u x) * v x)
    have hq : (v.sum fun i xi => v.sum fun j xj =>
        star xi * (Matrix.of fun x y => u x * M x y * star (u y)) i j * xj) =
        (w.sum fun i xi => w.sum fun j xj => star xi * M i j * xj) := by
      rw [c15_finsupp_quad_eq_dotProduct, c15_finsupp_quad_eq_dotProduct, hw]
      exact c15_quad_diag_unitary_conj M u (fun x => v x)
    rw [hq]
    exact hM.2 w

lemma c15_posDef_diag_unitary_conj {α : Type*} [Fintype α]
    (M : Matrix α α ℂ) (hM : @Matrix.PosDef _ _ _ Complex.partialOrder _ M)
    (u : α → ℂ) (hu : ∀ x, u x * star (u x) = 1) :
    @Matrix.PosDef _ _ _ Complex.partialOrder _ (Matrix.of fun x y => u x * M x y * star (u y)) := by
  refine ⟨?_, fun v hv => ?_⟩
  · ext x y
    have hH := congr_fun (congr_fun hM.1 x) y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star] at hH ⊢
    rw [hH]
    ring
  · let w : α →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun x => star (u x) * v x)
    have hw : (fun x => w x) = (fun x => star (u x) * v x) :=
      Finsupp.equivFunOnFinite.apply_symm_apply (fun x => star (u x) * v x)
    have hq : (v.sum fun i xi => v.sum fun j xj =>
        star xi * (Matrix.of fun x y => u x * M x y * star (u y)) i j * xj) =
        (w.sum fun i xi => w.sum fun j xj => star xi * M i j * xj) := by
      rw [c15_finsupp_quad_eq_dotProduct, c15_finsupp_quad_eq_dotProduct, hw]
      exact c15_quad_diag_unitary_conj M u (fun x => v x)
    rw [hq]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv
      ext x
      have hwx : star (u x) * v x = 0 := by
        have h1 := congr_fun hw x
        rw [hw0] at h1
        simpa only [Finsupp.zero_apply] using h1.symm
      have hmul : u x * (star (u x) * v x) = 0 := by rw [hwx, mul_zero]
      rw [← mul_assoc, hu x, one_mul] at hmul
      simpa only [Finsupp.zero_apply] using hmul
    exact hM.2 hw_ne

lemma c15_gauge_nonneg_all_mk_closure (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (u : Fin m × Fin k → ℂ) (hu : ∀ x, u x * star (u x) = 1)
    (hnn : ∀ x y : Fin m × Fin k, @LE.le ℂ Complex.partialOrder.toLE 0 (u x * A x y * star (u y))) :
    @LE.le ℂ Complex.partialOrder.toLE (FullOldProblems.blockPermanentMatrix A).permanent A.permanent ∧
    (2 ≤ k → (∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i)) →
      (A.permanent = (FullOldProblems.blockPermanentMatrix A).permanent ↔
        ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0)) := by
  let B : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := Matrix.of fun x y => u x * A x y * star (u y)
  have hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B := c15_posSemidef_diag_unitary_conj A hA u
  have hperm : B.permanent = A.permanent := c15_perm_diag_unitary_conj A u hu
  have hbperm : (FullOldProblems.blockPermanentMatrix B).permanent =
      (FullOldProblems.blockPermanentMatrix A).permanent := c15_blockPerm_diag_unitary_conj m k A u hu
  have hmain := c15_nonneg_all_mk_closure m k hm hk B hB (fun x y => hnn x y)
  constructor
  · rw [← hperm, ← hbperm]
    exact hmain.1
  · intro hk2 hPD
    have hBPD : ∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock B i i) := by
      intro i
      have hblk_eq : FullOldProblems.matrixBlock B i i =
          Matrix.of fun a b => u (i, a) * FullOldProblems.matrixBlock A i i a b * star (u (i, b)) := rfl
      rw [hblk_eq]
      exact c15_posDef_diag_unitary_conj (FullOldProblems.matrixBlock A i i) (hPD i)
        (fun a => u (i, a)) (fun a => hu (i, a))
    rw [← hperm, ← hbperm, hmain.2 hk2 hBPD]
    constructor
    · intro hB0 i j hij a b
      have h0 : u (i, a) * A (i, a) (j, b) * star (u (j, b)) = 0 := hB0 i j hij a b
      have h1 : star (u (i, a)) * (u (i, a) * A (i, a) (j, b) * star (u (j, b))) * u (j, b) = 0 := by
        rw [h0, mul_zero, zero_mul]
      have hlu : star (u (i, a)) * u (i, a) = 1 := by rw [mul_comm]; exact hu (i, a)
      have hru : star (u (j, b)) * u (j, b) = 1 := by rw [mul_comm]; exact hu (j, b)
      have h2 : star (u (i, a)) * (u (i, a) * A (i, a) (j, b) * star (u (j, b))) * u (j, b) =
          (star (u (i, a)) * u (i, a)) * A (i, a) (j, b) * (star (u (j, b)) * u (j, b)) := by ring
      rw [h2, hlu, hru, one_mul, mul_one] at h1
      exact h1
    · intro hA0 i j hij a b
      show u (i, a) * A (i, a) (j, b) * star (u (j, b)) = 0
      rw [hA0 i j hij a b, mul_zero, zero_mul]

def c16_SatisfiesMarcus (m k : ℕ) (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) : Prop :=
  @LE.le ℂ Complex.partialOrder.toLE (FullOldProblems.blockPermanentMatrix A).permanent A.permanent ∧
  (2 ≤ k → (∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i)) →
    (A.permanent = (FullOldProblems.blockPermanentMatrix A).permanent ↔
      ∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0))

lemma c16_blockPerm_perm_nonneg (m k : ℕ) (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    (FullOldProblems.blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (FullOldProblems.blockPermanentMatrix A).permanent.re :=
  c2_psd_perm_nonneg (c2_block_perm_posSemidef m k A hA)

lemma c16_prod_blockPerm_le_blockPerm_perm (m k : ℕ) (hm : 1 ≤ m)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    @LE.le ℂ Complex.partialOrder.toLE
      (∏ i : Fin m, (FullOldProblems.matrixBlock A i i).permanent)
      (FullOldProblems.blockPermanentMatrix A).permanent := by
  exact c13_marcus_diag_perm m hm (FullOldProblems.blockPermanentMatrix A)
    (c2_block_perm_posSemidef m k A hA)

lemma c16_blockPerm_perm_pos_of_posDef_diag (m k : ℕ) (hm : 1 ≤ m)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (hPD : ∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i)) :
    0 < (FullOldProblems.blockPermanentMatrix A).permanent.re ∧
    (FullOldProblems.blockPermanentMatrix A).permanent.im = 0 := by
  have hbp := c16_blockPerm_perm_nonneg m k A hA
  have hle := c16_prod_blockPerm_le_blockPerm_perm m k hm A hA
  have hle_re : (∏ i : Fin m, (FullOldProblems.matrixBlock A i i).permanent).re ≤
      (FullOldProblems.blockPermanentMatrix A).permanent.re := by
    exact (Complex.le_def.mp hle).1
  have hprod : 0 < (∏ i : Fin m, (FullOldProblems.matrixBlock A i i).permanent).re ∧
      (∏ i : Fin m, (FullOldProblems.matrixBlock A i i).permanent).im = 0 :=
    c14_prod_real_pos Finset.univ
      (fun i : Fin m => (FullOldProblems.matrixBlock A i i).permanent)
      (fun i _ => c13_posDef_perm_pos _ (hPD i))
  exact ⟨lt_of_lt_of_le hprod.1 hle_re, hbp.1⟩

lemma c16_m1_closure (k : ℕ) (A : Matrix (Fin 1 × Fin k) (Fin 1 × Fin k) ℂ) :
    c16_SatisfiesMarcus 1 k A := by
  refine ⟨?_, ?_⟩
  · rw [c1_m_eq_one k A]
    exact @le_refl ℂ Complex.partialOrder.toPreorder _
  · intro _ _
    constructor
    · intro _ i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro _
      exact (c1_m_eq_one k A).symm

lemma c16_m2_closure (k : ℕ) (hk : 1 ≤ k) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    c16_SatisfiesMarcus 2 k A :=
  c11_m2_full_closure k hk A hA

lemma c16_blockPerm_submatrix_perm (m k : ℕ) (π : Equiv.Perm (Fin m))
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) :
    FullOldProblems.blockPermanentMatrix
      (A.submatrix (Equiv.prodCongr π (Equiv.refl (Fin k)))
        (Equiv.prodCongr π (Equiv.refl (Fin k)))) =
    (FullOldProblems.blockPermanentMatrix A).submatrix π π := by
  ext i j
  rfl

lemma c17_m3_chollet_real_core (k : ℕ) (hk : 2 ≤ k)
    (d₀ d₁ d₂ : ℝ) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hD : 0 < d₀ * d₁ * d₂) (x y z : ℂ)
    (hx : Complex.normSq x ≤ d₀ * d₁) (hy : Complex.normSq y ≤ d₁ * d₂)
    (hz : Complex.normSq z ≤ d₂ * d₀)
    (hdet : 0 ≤ d₀ * d₁ * d₂ - (d₂ * Complex.normSq x + d₀ * Complex.normSq y +
      d₁ * Complex.normSq z) + 2 * (x * y * z).re) :
    let D := d₀ * d₁ * d₂
    let a := d₂ * Complex.normSq x
    let b := d₀ * Complex.normSq y
    let c := d₁ * Complex.normSq z
    let S := a + b + c
    let w := x * y * z
    D ^ (k - 2) * ((1 / 3) * D * S + (2 / 9) * S ^ 2) ≤
      (D + S + 2 * w.re) ^ k - (D ^ k + a ^ k + b ^ k + c ^ k + 2 * (w ^ k).re) := by
  dsimp only
  set D := d₀ * d₁ * d₂
  set a := d₂ * Complex.normSq x
  set b := d₀ * Complex.normSq y
  set c := d₁ * Complex.normSq z
  set S := a + b + c
  set w := x * y * z
  have ha0 : 0 ≤ a := mul_nonneg hd₂ (Complex.normSq_nonneg x)
  have hb0 : 0 ≤ b := mul_nonneg hd₀ (Complex.normSq_nonneg y)
  have hc0 : 0 ≤ c := mul_nonneg hd₁ (Complex.normSq_nonneg z)
  have haD : a ≤ D := by have := mul_le_mul_of_nonneg_left hx hd₂; linarith
  have hbD : b ≤ D := by have := mul_le_mul_of_nonneg_left hy hd₀; linarith
  have hcD : c ≤ D := by have := mul_le_mul_of_nonneg_left hz hd₁; linarith
  have hS0 : 0 ≤ S := by linarith
  have hSD : S ≤ 3 * D := by linarith
  have hnw0 : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
  have hDnw : D * Complex.normSq w = a * b * c := by
    simp only [D, a, b, c, w, Complex.normSq_mul]; ring
  have hsos : 0 ≤ S ^ 3 - 27 * (a * b * c) := by
    have hid : S ^ 3 - 27 * (a * b * c) =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
        3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
      simp only [S]; ring
    rw [hid]
    have h1 : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
    have h2 : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
    have h3 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) :=
      mul_nonneg (by linarith) h1
    linarith
  have h27 : 27 * (D * Complex.normSq w) ≤ S ^ 3 := by rw [hDnw]; linarith
  have hS3 : S ^ 3 ≤ 3 * D * S ^ 2 := by
    have := mul_le_mul_of_nonneg_right hSD (sq_nonneg S); linarith
  have h9nw : 9 * Complex.normSq w ≤ S ^ 2 := by
    have : D * (9 * Complex.normSq w) ≤ D * S ^ 2 := by linarith
    exact le_of_mul_le_mul_left this hD
  have hnwD2 : Complex.normSq w ≤ D ^ 2 := by
    have hS2 : S ^ 2 ≤ (3 * D) ^ 2 := pow_le_pow_left₀ hS0 hSD 2
    linarith
  have hlb_base : D + (2 / 3 : ℝ) * S ≤ D + S + 2 * w.re := by
    by_cases h4 : 4 * S ≤ 3 * D
    · have hre2 : w.re ^ 2 ≤ Complex.normSq w := by
        rw [Complex.normSq_apply]; linarith [sq_nonneg w.im]
      have hS3' : 4 * S ^ 3 ≤ 3 * D * S ^ 2 := by
        have := mul_le_mul_of_nonneg_right h4 (sq_nonneg S); linarith
      have h36D : D * (36 * w.re ^ 2) ≤ D * S ^ 2 := by
        have := mul_le_mul_of_nonneg_left hre2 (le_of_lt hD); linarith
      have h36 : (6 * w.re) ^ 2 ≤ S ^ 2 := by
        have := le_of_mul_le_mul_left h36D hD; linarith
      have hneg : -S ≤ 6 * w.re := by
        by_contra hlt
        push Not at hlt
        have hsq := mul_self_lt_mul_self hS0 (by linarith : S < -(6 * w.re))
        have hsq' : S ^ 2 < (6 * w.re) ^ 2 := by linarith [sq S, sq (6 * w.re)]
        linarith
      linarith
    · push Not at h4; linarith
  set m := k - 2
  have hkm : k = m + 2 := by omega
  have hDm0 : 0 ≤ D ^ m := pow_nonneg (le_of_lt hD) m
  have hpow_lb : D ^ m * (D + (2 / 3 : ℝ) * S) ^ 2 ≤ (D + S + 2 * w.re) ^ k := by
    rw [hkm, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (le_of_lt hD) (by linarith) m)
      (pow_le_pow_left₀ (by linarith) hlb_base 2) (sq_nonneg _) (pow_nonneg (by linarith) m)
  have hpow_le : ∀ u : ℝ, 0 ≤ u → u ≤ D → u ^ k ≤ D ^ m * (D * u) := by
    intro u hu0 huD
    rw [hkm, pow_add, pow_two]
    exact mul_le_mul (pow_le_pow_left₀ hu0 huD m) (mul_le_mul_of_nonneg_right huD hu0)
      (mul_nonneg hu0 hu0) hDm0
  have ha_pow := hpow_le a ha0 haD
  have hb_pow := hpow_le b hb0 hbD
  have hc_pow := hpow_le c hc0 hcD
  have hwk_re2 : ((w ^ k).re) ^ 2 ≤ (Complex.normSq w) ^ k := by
    have h1 : ((w ^ k).re) ^ 2 ≤ Complex.normSq (w ^ k) := by
      rw [Complex.normSq_apply]; linarith [sq_nonneg (w ^ k).im]
    simpa only [map_pow] using h1
  set U := D ^ m * (S ^ 2 / 9)
  have hU0 : 0 ≤ U := by positivity
  have hnw_pow : (Complex.normSq w) ^ k ≤ U ^ 2 := by
    rw [hkm, pow_add]
    have h1 : (Complex.normSq w) ^ m ≤ (D ^ 2) ^ m := pow_le_pow_left₀ hnw0 hnwD2 m
    have h2 : (Complex.normSq w) ^ 2 ≤ (S ^ 2 / 9) ^ 2 := pow_le_pow_left₀ hnw0 (by linarith) 2
    have h3 : (D ^ 2) ^ m * (S ^ 2 / 9) ^ 2 = U ^ 2 := by
      simp only [U]
      rw [← pow_mul, mul_comm 2 m, pow_mul, ← mul_pow]
    rw [← h3]
    exact mul_le_mul h1 h2 (sq_nonneg _) (pow_nonneg (sq_nonneg D) m)
  have hwk_ub : (w ^ k).re ≤ U := by
    by_contra hlt
    push Not at hlt
    have hsq := mul_self_lt_mul_self hU0 hlt
    have hsq' : U ^ 2 < ((w ^ k).re) ^ 2 := by linarith [sq U, sq ((w ^ k).re)]
    linarith
  have hDk : D ^ k = D ^ m * D ^ 2 := by rw [hkm, pow_add]
  have hident : D ^ m * (D + (2 / 3 : ℝ) * S) ^ 2 -
      (D ^ m * D ^ 2 + D ^ m * (D * a) + D ^ m * (D * b) + D ^ m * (D * c) + 2 * U) =
      D ^ m * ((1 / 3 : ℝ) * D * S + (2 / 9 : ℝ) * S ^ 2) := by
    simp only [U, S]; ring
  linarith

lemma c17_block_perm_equiv_invariance (m k : ℕ) (π : Equiv.Perm (Fin m))
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) :
    c16_SatisfiesMarcus m k A ↔
    c16_SatisfiesMarcus m k
      (A.submatrix (Equiv.prodCongr π (Equiv.refl (Fin k)))
        (Equiv.prodCongr π (Equiv.refl (Fin k)))) := by
  let e : Fin m × Fin k ≃ Fin m × Fin k := Equiv.prodCongr π (Equiv.refl (Fin k))
  let A' : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := A.submatrix e e
  have hperm : A'.permanent = A.permanent := c10_perm_submatrix_equiv e A
  have hbp : (FullOldProblems.blockPermanentMatrix A').permanent =
      (FullOldProblems.blockPermanentMatrix A).permanent := by
    rw [c16_blockPerm_submatrix_perm m k π A,
      c10_perm_submatrix_equiv π (FullOldProblems.blockPermanentMatrix A)]
  have hblk : ∀ i j : Fin m,
      FullOldProblems.matrixBlock A' i j = FullOldProblems.matrixBlock A (π i) (π j) :=
    fun i j => by ext a b; rfl
  have hPD_iff : (∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i)) ↔
      (∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A' i i)) := by
    constructor
    · intro h i
      rw [hblk i i]
      exact h (π i)
    · intro h i
      have hi := h (π.symm i)
      rw [hblk (π.symm i) (π.symm i), Equiv.apply_symm_apply] at hi
      exact hi
  have hoff_iff : (∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A (i, a) (j, b) = 0) ↔
      (∀ i j : Fin m, i ≠ j → ∀ a b : Fin k, A' (i, a) (j, b) = 0) := by
    constructor
    · intro h i j hij a b
      exact h (π i) (π j) (fun heq => hij (π.injective heq)) a b
    · intro h i j hij a b
      have h0 := h (π.symm i) (π.symm j) (fun heq => hij (π.symm.injective heq)) a b
      simpa only [A', Matrix.submatrix_apply, e, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply, Equiv.apply_symm_apply] using h0
  show c16_SatisfiesMarcus m k A ↔ c16_SatisfiesMarcus m k A'
  simp only [c16_SatisfiesMarcus, hperm, hbp]
  constructor
  · rintro ⟨hle, hrig⟩
    exact ⟨hle, fun hk2 hPD' => (hrig hk2 (hPD_iff.mpr hPD')).trans hoff_iff⟩
  · rintro ⟨hle, hrig'⟩
    exact ⟨hle, fun hk2 hPD => (hrig' hk2 (hPD_iff.mp hPD)).trans hoff_iff.symm⟩

lemma c18_zero_matrix_perm (k : ℕ) (hk : 1 ≤ k) :
    (0 : Matrix (Fin k) (Fin k) ℂ).permanent = 0 := by
  unfold Matrix.permanent
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (by simp only [Matrix.zero_apply])

lemma c18_block_direct_sum_perm_factor (m₁ m₂ k : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin (m₁ + m₂) × Fin k) (Fin (m₁ + m₂) × Fin k) ℂ)
    (hcross : (∀ (i : Fin m₁) (j : Fin m₂) (a b : Fin k),
        A (finSumFinEquiv (Sum.inl i), a) (finSumFinEquiv (Sum.inr j), b) = 0) ∧
      (∀ (i : Fin m₂) (j : Fin m₁) (a b : Fin k),
        A (finSumFinEquiv (Sum.inr i), a) (finSumFinEquiv (Sum.inl j), b) = 0)) :
    let A₁ : Matrix (Fin m₁ × Fin k) (Fin m₁ × Fin k) ℂ :=
      A.submatrix (fun p => (finSumFinEquiv (Sum.inl p.1), p.2))
                  (fun p => (finSumFinEquiv (Sum.inl p.1), p.2))
    let A₂ : Matrix (Fin m₂ × Fin k) (Fin m₂ × Fin k) ℂ :=
      A.submatrix (fun p => (finSumFinEquiv (Sum.inr p.1), p.2))
                  (fun p => (finSumFinEquiv (Sum.inr p.1), p.2))
    A.permanent = A₁.permanent * A₂.permanent ∧
    (FullOldProblems.blockPermanentMatrix A).permanent =
      (FullOldProblems.blockPermanentMatrix A₁).permanent *
      (FullOldProblems.blockPermanentMatrix A₂).permanent := by
  intro A₁ A₂
  constructor
  · let e : (Fin m₁ × Fin k) ⊕ (Fin m₂ × Fin k) ≃ Fin (m₁ + m₂) × Fin k :=
      (Equiv.sumProdDistrib (Fin m₁) (Fin m₂) (Fin k)).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin k)))
    have hsub : A.submatrix e e = Matrix.fromBlocks A₁ 0 0 A₂ := by
      ext x y
      cases x with
      | inl p =>
        cases y with
        | inl q => rfl
        | inr q => exact hcross.1 p.1 q.1 p.2 q.2
      | inr p =>
        cases y with
        | inl q => exact hcross.2 p.1 q.1 p.2 q.2
        | inr q => rfl
    rw [← c10_perm_submatrix_equiv e A, hsub, c10_fromBlocks_zero_perm]
  · have hB : (FullOldProblems.blockPermanentMatrix A).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (FullOldProblems.blockPermanentMatrix A₁) 0 0
          (FullOldProblems.blockPermanentMatrix A₂) := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j => rfl
        | inr j =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            FullOldProblems.blockPermanentMatrix]
          have hblk : FullOldProblems.matrixBlock A (finSumFinEquiv (Sum.inl i))
              (finSumFinEquiv (Sum.inr j)) = 0 := by
            ext a b
            exact hcross.1 i j a b
          rw [hblk, c18_zero_matrix_perm k hk]
      | inr i =>
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            FullOldProblems.blockPermanentMatrix]
          have hblk : FullOldProblems.matrixBlock A (finSumFinEquiv (Sum.inr i))
              (finSumFinEquiv (Sum.inl j)) = 0 := by
            ext a b
            exact hcross.2 i j a b
          rw [hblk, c18_zero_matrix_perm k hk]
        | inr j => rfl
    rw [← c10_perm_submatrix_equiv finSumFinEquiv (FullOldProblems.blockPermanentMatrix A),
      hB, c10_fromBlocks_zero_perm]

lemma c18_block_direct_sum_closure (m₁ m₂ k : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hk : 1 ≤ k)
    (A : Matrix (Fin (m₁ + m₂) × Fin k) (Fin (m₁ + m₂) × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (hcross : (∀ (i : Fin m₁) (j : Fin m₂) (a b : Fin k),
        A (finSumFinEquiv (Sum.inl i), a) (finSumFinEquiv (Sum.inr j), b) = 0) ∧
      (∀ (i : Fin m₂) (j : Fin m₁) (a b : Fin k),
        A (finSumFinEquiv (Sum.inr i), a) (finSumFinEquiv (Sum.inl j), b) = 0))
    (h₁ : c16_SatisfiesMarcus m₁ k
      (A.submatrix (fun p => (finSumFinEquiv (Sum.inl p.1), p.2))
                   (fun p => (finSumFinEquiv (Sum.inl p.1), p.2))))
    (h₂ : c16_SatisfiesMarcus m₂ k
      (A.submatrix (fun p => (finSumFinEquiv (Sum.inr p.1), p.2))
                   (fun p => (finSumFinEquiv (Sum.inr p.1), p.2)))) :
    c16_SatisfiesMarcus (m₁ + m₂) k A := by
  let A₁ : Matrix (Fin m₁ × Fin k) (Fin m₁ × Fin k) ℂ :=
    A.submatrix (fun p => (finSumFinEquiv (Sum.inl p.1), p.2))
                (fun p => (finSumFinEquiv (Sum.inl p.1), p.2))
  let A₂ : Matrix (Fin m₂ × Fin k) (Fin m₂ × Fin k) ℂ :=
    A.submatrix (fun p => (finSumFinEquiv (Sum.inr p.1), p.2))
                (fun p => (finSumFinEquiv (Sum.inr p.1), p.2))
  have hA₁ : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A₁ :=
    @Matrix.PosSemidef.submatrix _ _ _ _ Complex.partialOrder _ _ hA _
  have hA₂ : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A₂ :=
    @Matrix.PosSemidef.submatrix _ _ _ _ Complex.partialOrder _ _ hA _
  obtain ⟨hpermA, hpermB⟩ := c18_block_direct_sum_perm_factor m₁ m₂ k hk A hcross
  have hbp1nn := c16_blockPerm_perm_nonneg m₁ k A₁ hA₁
  have hbp2nn := c16_blockPerm_perm_nonneg m₂ k A₂ hA₂
  have h1le : (FullOldProblems.blockPermanentMatrix A₁).permanent.re ≤ A₁.permanent.re ∧
      (FullOldProblems.blockPermanentMatrix A₁).permanent.im = A₁.permanent.im := h₁.1
  have h2le : (FullOldProblems.blockPermanentMatrix A₂).permanent.re ≤ A₂.permanent.re ∧
      (FullOldProblems.blockPermanentMatrix A₂).permanent.im = A₂.permanent.im := h₂.1
  refine ⟨?_, ?_⟩
  · change (FullOldProblems.blockPermanentMatrix A).permanent.re ≤ A.permanent.re ∧
      (FullOldProblems.blockPermanentMatrix A).permanent.im = A.permanent.im
    rw [hpermA, hpermB, Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.mul_im,
      ← h1le.2, ← h2le.2, hbp1nn.1, hbp2nn.1]
    exact ⟨by nlinarith [hbp1nn.2, hbp2nn.2, h1le.1, h2le.1], by ring⟩
  · intro hk2 hPD
    have hPD₁ : ∀ i : Fin m₁, @Matrix.PosDef _ _ _ Complex.partialOrder _
        (FullOldProblems.matrixBlock A₁ i i) := fun i => hPD (finSumFinEquiv (Sum.inl i))
    have hPD₂ : ∀ i : Fin m₂, @Matrix.PosDef _ _ _ Complex.partialOrder _
        (FullOldProblems.matrixBlock A₂ i i) := fun i => hPD (finSumFinEquiv (Sum.inr i))
    constructor
    · intro heq
      have hbp1 := c16_blockPerm_perm_pos_of_posDef_diag m₁ k hm₁ A₁ hA₁ hPD₁
      have hbp2 := c16_blockPerm_perm_pos_of_posDef_diag m₂ k hm₂ A₂ hA₂ hPD₂
      have hre : A₁.permanent.re * A₂.permanent.re =
          (FullOldProblems.blockPermanentMatrix A₁).permanent.re *
          (FullOldProblems.blockPermanentMatrix A₂).permanent.re := by
        have h := congrArg Complex.re heq
        rw [hpermA, hpermB, Complex.mul_re, Complex.mul_re, hbp1.2, hbp2.2,
          ← h1le.2, ← h2le.2, hbp1.2, hbp2.2] at h
        linarith
      have h1eq : A₁.permanent = (FullOldProblems.blockPermanentMatrix A₁).permanent :=
        Complex.ext (by nlinarith [h1le.1, h2le.1, hbp1.1, hbp2.1]) h1le.2.symm
      have h2eq : A₂.permanent = (FullOldProblems.blockPermanentMatrix A₂).permanent :=
        Complex.ext (by nlinarith [h1le.1, h2le.1, hbp1.1, hbp2.1]) h2le.2.symm
      have hoff1 := (h₁.2 hk2 hPD₁).mp h1eq
      have hoff2 := (h₂.2 hk2 hPD₂).mp h2eq
      intro i j hij a b
      have hi : i = finSumFinEquiv (finSumFinEquiv.symm i) := (finSumFinEquiv.apply_symm_apply i).symm
      have hj : j = finSumFinEquiv (finSumFinEquiv.symm j) := (finSumFinEquiv.apply_symm_apply j).symm
      rw [hi, hj]
      cases hsi : finSumFinEquiv.symm i with
      | inl i' =>
        cases hsj : finSumFinEquiv.symm j with
        | inl j' => exact hoff1 i' j' (fun h => hij (by rw [hi, hj, hsi, hsj, h])) a b
        | inr j' => exact hcross.1 i' j' a b
      | inr i' =>
        cases hsj : finSumFinEquiv.symm j with
        | inl j' => exact hcross.2 i' j' a b
        | inr j' => exact hoff2 i' j' (fun h => hij (by rw [hi, hj, hsi, hsj, h])) a b
    · intro hoff
      have h1eq : A₁.permanent = (FullOldProblems.blockPermanentMatrix A₁).permanent :=
        (h₁.2 hk2 hPD₁).mpr fun i j hij a b =>
          hoff _ _ (fun h => hij (Sum.inl.inj (finSumFinEquiv.injective h))) a b
      have h2eq : A₂.permanent = (FullOldProblems.blockPermanentMatrix A₂).permanent :=
        (h₂.2 hk2 hPD₂).mpr fun i j hij a b =>
          hoff _ _ (fun h => hij (Sum.inr.inj (finSumFinEquiv.injective h))) a b
      rw [hpermA, hpermB, h1eq, h2eq]

lemma c18_involution_restrict_right (p r : ℕ) (σ : Fin (p + r) → Fin (p + r))
    (hσ : ∀ x, σ (σ x) = x)
    (hleft : ∀ i : Fin p, ∃ i' : Fin p, σ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl i')) :
    ∃ σ₂ : Fin r → Fin r,
      (∀ j, σ₂ (σ₂ j) = j) ∧
      (∀ j, finSumFinEquiv (Sum.inr (σ₂ j)) = σ (finSumFinEquiv (Sum.inr j))) := by
  have hright : ∀ j : Fin r, ∃ j' : Fin r,
      σ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr j') := by
    intro j
    cases h : finSumFinEquiv.symm (σ (finSumFinEquiv (Sum.inr j))) with
    | inl i =>
      obtain ⟨i', hi'⟩ := hleft i
      have h1 : σ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inl i) := by
        simpa [Equiv.symm_apply_eq] using h
      have h2 : finSumFinEquiv (Sum.inr j) = finSumFinEquiv (Sum.inl i') := by
        rw [← hσ (finSumFinEquiv (Sum.inr j)), h1, hi']
      exact False.elim (Sum.inr_ne_inl (finSumFinEquiv.injective h2))
    | inr j' =>
      exact ⟨j', by simpa [Equiv.symm_apply_eq] using h⟩
  choose σ₂ hσ₂ using hright
  refine ⟨σ₂, ?_, fun j => (hσ₂ j).symm⟩
  intro j
  apply Sum.inr.inj
  apply finSumFinEquiv.injective
  rw [← hσ₂ (σ₂ j), ← hσ₂ j, hσ]

lemma c18_paired_blocks_all_mk_closure (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (σ : Fin m → Fin m) (hσ : ∀ i, σ (σ i) = i)
    (hzero : ∀ i j : Fin m, j ≠ i → j ≠ σ i → ∀ a b : Fin k, A (i, a) (j, b) = 0) :
    c16_SatisfiesMarcus m k A := by
  revert hm A hA σ hσ hzero
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm A hA σ hσ hzero
    by_cases hm1 : m = 1
    · subst hm1; exact c16_m1_closure k A
    by_cases hm2 : m = 2
    · subst hm2; exact c16_m2_closure k hk A hA
    have hm3 : 3 ≤ m := by omega
    let i₀ : Fin m := ⟨0, by omega⟩
    by_cases hfix : σ i₀ = i₀
    · obtain ⟨r, rfl⟩ : ∃ r, 1 + r = m := ⟨m - 1, by omega⟩
      have hleft : ∀ i : Fin 1, ∃ i' : Fin 1,
          σ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl i') := by
        intro i
        have hi : finSumFinEquiv (Sum.inl i) = i₀ := by
          ext; simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, i₀]; omega
        refine ⟨0, ?_⟩
        rw [hi, hfix]
        ext; simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_zero, i₀]
      obtain ⟨σ₂, hσ₂, hσ₂eq⟩ := c18_involution_restrict_right 1 r σ hσ hleft
      have hcross : (∀ (i : Fin 1) (j : Fin r) (a b : Fin k),
          A (finSumFinEquiv (Sum.inl i), a) (finSumFinEquiv (Sum.inr j), b) = 0) ∧
        (∀ (i : Fin r) (j : Fin 1) (a b : Fin k),
          A (finSumFinEquiv (Sum.inr i), a) (finSumFinEquiv (Sum.inl j), b) = 0) := by
        constructor
        · intro i j a b
          obtain ⟨i', hi'⟩ := hleft i
          exact hzero _ _ (fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h))
            (fun h => Sum.inr_ne_inl (finSumFinEquiv.injective (h.trans hi'))) a b
        · intro i j a b
          exact hzero _ _ (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h))
            (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective (h.trans (hσ₂eq i).symm))) a b
      refine c18_block_direct_sum_closure 1 r k (le_refl 1) (by omega) hk A hA hcross
        (c16_m1_closure k _) (ih r (by omega) (by omega) _
          (@Matrix.PosSemidef.submatrix _ _ _ _ Complex.partialOrder _ _ hA _) σ₂ hσ₂ ?_)
      intro i j hji hjσ a b
      exact hzero _ _ (fun h => hji (Sum.inr.inj (finSumFinEquiv.injective h)))
        (fun h => hjσ (Sum.inr.inj (finSumFinEquiv.injective (h.trans (hσ₂eq i).symm)))) a b
    · let i₁ : Fin m := ⟨1, by omega⟩
      let π : Equiv.Perm (Fin m) := Equiv.swap i₁ (σ i₀)
      rw [c17_block_perm_equiv_invariance m k π A]
      let A' := A.submatrix (Equiv.prodCongr π (Equiv.refl (Fin k)))
                            (Equiv.prodCongr π (Equiv.refl (Fin k)))
      have hA' : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A' :=
        c11_posSemidef_submatrix_equiv _ A hA
      let σ' : Fin m → Fin m := fun x => π (σ (π x))
      have hππ : ∀ x, π (π x) = x := fun x => Equiv.swap_apply_self _ _ x
      have hσ' : ∀ x, σ' (σ' x) = x := fun x => by
        simp only [σ', hππ, hσ]
      have hzero' : ∀ i j : Fin m, j ≠ i → j ≠ σ' i → ∀ a b : Fin k, A' (i, a) (j, b) = 0 := by
        intro i j hji hjσ a b
        apply hzero (π i) (π j) (fun h => hji (π.injective h))
        intro h; apply hjσ; simp only [σ', ← h, hππ]
      have hπ0 : π i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne
        (by intro h; have := congrArg Fin.val h; simp only [i₀, i₁] at this; omega) (Ne.symm hfix)
      have hσ'0 : σ' i₀ = i₁ := by simp only [σ', hπ0, π, Equiv.swap_apply_right]
      have hσ'1 : σ' i₁ = i₀ := by rw [← hσ'0, hσ']
      obtain ⟨r, rfl⟩ : ∃ r, 2 + r = m := ⟨m - 2, by omega⟩
      have hleft : ∀ i : Fin 2, ∃ i' : Fin 2,
          σ' (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl i') := by
        intro i
        by_cases hi0 : i.val = 0
        · refine ⟨1, ?_⟩
          have h0 : finSumFinEquiv (Sum.inl i) = i₀ := by
            ext; simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, i₀, hi0]
          have h1 : finSumFinEquiv (Sum.inl (1 : Fin 2)) = i₁ := by
            ext; simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_one, i₁]
          rw [h0, h1, hσ'0]
        · refine ⟨0, ?_⟩
          have hi1 : i.val = 1 := by omega
          have h0 : finSumFinEquiv (Sum.inl (0 : Fin 2)) = i₀ := by
            ext; simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_zero, i₀]
          have h1 : finSumFinEquiv (Sum.inl i) = i₁ := by
            ext; simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, i₁, hi1]
          rw [h1, h0, hσ'1]
      obtain ⟨σ₂, hσ₂, hσ₂eq⟩ := c18_involution_restrict_right 2 r σ' hσ' hleft
      have hcross : (∀ (i : Fin 2) (j : Fin r) (a b : Fin k),
          A' (finSumFinEquiv (Sum.inl i), a) (finSumFinEquiv (Sum.inr j), b) = 0) ∧
        (∀ (i : Fin r) (j : Fin 2) (a b : Fin k),
          A' (finSumFinEquiv (Sum.inr i), a) (finSumFinEquiv (Sum.inl j), b) = 0) := by
        constructor
        · intro i j a b
          obtain ⟨i', hi'⟩ := hleft i
          exact hzero' _ _ (fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h))
            (fun h => Sum.inr_ne_inl (finSumFinEquiv.injective (h.trans hi'))) a b
        · intro i j a b
          exact hzero' _ _ (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h))
            (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective (h.trans (hσ₂eq i).symm))) a b
      refine c18_block_direct_sum_closure 2 r k (by omega) (by omega) hk A' hA' hcross
        (c16_m2_closure k hk _ (@Matrix.PosSemidef.submatrix _ _ _ _ Complex.partialOrder _ _ hA' _))
        (ih r (by omega) (by omega) _
          (@Matrix.PosSemidef.submatrix _ _ _ _ Complex.partialOrder _ _ hA' _) σ₂ hσ₂ ?_)
      intro i j hji hjσ a b
      exact hzero' _ _ (fun h => hji (Sum.inr.inj (finSumFinEquiv.injective h)))
        (fun h => hjσ (Sum.inr.inj (finSumFinEquiv.injective (h.trans (hσ₂eq i).symm)))) a b

def c19_kroneckerId (m k : ℕ) (B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ :=
  fun p q => if p.2 = q.2 then B p.1 q.1 else 0

lemma c20_kroneckerId_perm_eq (m k : ℕ) (B : Matrix (Fin m) (Fin m) ℂ) :
    (c19_kroneckerId m k B).permanent = B.permanent ^ k := by
  let A' : Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
    (c19_kroneckerId m k B).submatrix (Equiv.prodComm (Fin k) (Fin m))
      (Equiv.prodComm (Fin k) (Fin m))
  have hsub : A'.permanent = (c19_kroneckerId m k B).permanent :=
    c10_perm_submatrix_equiv (Equiv.prodComm (Fin k) (Fin m)) (c19_kroneckerId m k B)
  rw [← hsub]
  have hdiag : ∀ a b : Fin k, a ≠ b → ∀ i j : Fin m, A' (a, i) (b, j) = 0 := by
    intro a b hab i j
    change (if a = b then B i j else 0) = 0
    simp only [hab, ite_false]
  rw [c14_blockDiag_perm_eq k m A' hdiag]
  have hblk : ∀ a : Fin k, FullOldProblems.matrixBlock A' a a = B := by
    intro a
    ext i j
    change (if a = a then B i j else 0) = B i j
    simp only [ite_true]
  simp only [hblk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma c20_kroneckerId_blockPerm_eq (m k : ℕ) (B : Matrix (Fin m) (Fin m) ℂ) :
    FullOldProblems.blockPermanentMatrix (c19_kroneckerId m k B) = fun i j => (B i j) ^ k := by
  ext i j
  change (FullOldProblems.matrixBlock (c19_kroneckerId m k B) i j).permanent = (B i j) ^ k
  unfold Matrix.permanent
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · have h1 : ∀ a : Fin k,
        FullOldProblems.matrixBlock (c19_kroneckerId m k B) i j ((1 : Equiv.Perm (Fin k)) a) a =
        B i j := by
      intro a
      change (if a = a then B i j else 0) = B i j
      simp only [ite_true]
    have h1' : ∀ a : Fin k,
        FullOldProblems.matrixBlock (c19_kroneckerId m k B) i j a ((1 : Equiv.Perm (Fin k)) a) =
        B i j := by
      intro a
      change (if a = a then B i j else 0) = B i j
      simp only [ite_true]
    simp only [h1, h1', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro σ _ hσ
    have hex : ∃ a : Fin k, σ a ≠ a := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    rcases hex with ⟨a, ha⟩
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    try (change (if σ a = a then B i j else 0) = 0; simp only [ha, ite_false])
    try (change (if a = σ a then B i j else 0) = 0; have hne : a ≠ σ a := Ne.symm ha; simp only [hne, ite_false])
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma c21_fin3_perm_expand (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M.permanent =
      M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 +
      M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 +
      M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0 := by
  let p0 : Equiv.Perm (Fin 3) := 1
  let p1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let f : Fin 6 → Equiv.Perm (Fin 3) := ![p0, p1, p2, p3, p4, p5]
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)
    · intro σ
      have hfin : ∃ i : Fin 6, f i = σ := by
        revert σ
        decide
      exact hfin
  dsimp only [Matrix.permanent]
  rw [← (Equiv.ofBijective f hf).sum_comp]
  rw [Fin.sum_univ_six]
  simp only [Equiv.ofBijective_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.prod_univ_three, p0, p1, p2, p3, p4, p5,
    Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  norm_num
  ring

lemma c21_fin3_hermitian_perm_eq (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M.IsHermitian) :
    M.permanent =
      (((M 0 0).re * (M 1 1).re * (M 2 2).re +
        (M 2 2).re * Complex.normSq (M 0 1) +
        (M 0 0).re * Complex.normSq (M 1 2) +
        (M 1 1).re * Complex.normSq (M 2 0) +
        2 * (M 0 1 * M 1 2 * M 2 0).re : ℝ) : ℂ) := by
  have hdiag : ∀ i : Fin 3, M i i = ((M i i).re : ℂ) := by
    intro i
    have hi : star (M i i) = M i i := by
      have := congr_fun (congr_fun hM i) i
      simpa [Matrix.conjTranspose_apply] using this
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · have him : -(M i i).im = (M i i).im := by
        have := congr_arg Complex.im hi
        simpa [Complex.star_def] using this
      simp only [Complex.ofReal_im]
      linarith
  have h10 : M 1 0 = (starRingEnd ℂ) (M 0 1) := by
    have := congr_fun (congr_fun hM 1) 0
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have h21 : M 2 1 = (starRingEnd ℂ) (M 1 2) := by
    have := congr_fun (congr_fun hM 2) 1
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have h02 : M 0 2 = (starRingEnd ℂ) (M 2 0) := by
    have := congr_fun (congr_fun hM 0) 2
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  rw [c21_fin3_perm_expand, h10, h21, h02, hdiag 0, hdiag 1, hdiag 2]
  have h01 : M 0 1 * (starRingEnd ℂ) (M 0 1) = (Complex.normSq (M 0 1) : ℂ) := Complex.mul_conj (M 0 1)
  have h12 : M 1 2 * (starRingEnd ℂ) (M 1 2) = (Complex.normSq (M 1 2) : ℂ) := Complex.mul_conj (M 1 2)
  have h20 : (starRingEnd ℂ) (M 2 0) * M 2 0 = (Complex.normSq (M 2 0) : ℂ) := (Complex.normSq_eq_conj_mul_self).symm
  have hcyc : M 0 1 * M 1 2 * M 2 0 + (starRingEnd ℂ) (M 2 0) * (starRingEnd ℂ) (M 0 1) * (starRingEnd ℂ) (M 1 2) =
      (2 : ℂ) * ((M 0 1 * M 1 2 * M 2 0).re : ℂ) := by
    have hs : (starRingEnd ℂ) (M 0 1 * M 1 2 * M 2 0) =
        (starRingEnd ℂ) (M 2 0) * (starRingEnd ℂ) (M 0 1) * (starRingEnd ℂ) (M 1 2) := by
      simp only [map_mul]
      ring
    rw [← hs, Complex.add_conj]
    push_cast
    ring
  push_cast
  linear_combination
    ((M 2 2).re : ℂ) * h01 + ((M 0 0).re : ℂ) * h12 + ((M 1 1).re : ℂ) * h20 + hcyc

lemma c21_psd_diag_and_offdiag_bound (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B) :
    (∀ i : Fin 3, 0 ≤ (B i i).re ∧ (B i i).im = 0) ∧
    (∀ i j : Fin 3, Complex.normSq (B i j) ≤ (B i i).re * (B j j).re) := by
  have hdiag : ∀ i : Fin 3, 0 ≤ (B i i).re ∧ (B i i).im = 0 := by
    intro i
    have hq := @Matrix.PosSemidef.dotProduct_mulVec_nonneg _ _ _ Complex.partialOrder _ _ _ hB (Pi.single i 1)
    have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ B.mulVec (Pi.single i 1) = B i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq] at hq
    have hle := Complex.le_def.mp hq
    exact ⟨hle.1, hle.2.symm⟩
  refine ⟨hdiag, ?_⟩
  intro i j
  have hsub : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (B.submatrix ![i, j] ![i, j]) :=
    @Matrix.PosSemidef.submatrix _ _ _ _ Complex.partialOrder _ _ hB ![i, j]
  have hdet := hsub.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hji : B j i = (starRingEnd ℂ) (B i j) := by
    have := congr_fun (congr_fun hB.1 j) i
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have hii : B i i = ((B i i).re : ℂ) := Complex.ext rfl (hdiag i).2
  have hjj : B j j = ((B j j).re : ℂ) := Complex.ext rfl (hdiag j).2
  rw [hji, hii, hjj, Complex.mul_conj] at hdet
  have hre := (Complex.le_def.mp hdet).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  linarith

lemma c21_psd_fin3_det_re_nonneg (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B) :
    0 ≤ (B 0 0).re * (B 1 1).re * (B 2 2).re -
      ((B 2 2).re * Complex.normSq (B 0 1) +
       (B 0 0).re * Complex.normSq (B 1 2) +
       (B 1 1).re * Complex.normSq (B 2 0)) +
      2 * (B 0 1 * B 1 2 * B 2 0).re := by
  have hdet := hB.det_nonneg
  have hdiag : ∀ i : Fin 3, B i i = ((B i i).re : ℂ) := by
    intro i
    exact Complex.ext rfl ((c21_psd_diag_and_offdiag_bound B hB).1 i).2
  have h10 : B 1 0 = (starRingEnd ℂ) (B 0 1) := by
    have := congr_fun (congr_fun hB.1 1) 0
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have h21 : B 2 1 = (starRingEnd ℂ) (B 1 2) := by
    have := congr_fun (congr_fun hB.1 2) 1
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have h02 : B 0 2 = (starRingEnd ℂ) (B 2 0) := by
    have := congr_fun (congr_fun hB.1 0) 2
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have hdet_eq : B.det =
      (((B 0 0).re * (B 1 1).re * (B 2 2).re -
        ((B 2 2).re * Complex.normSq (B 0 1) +
         (B 0 0).re * Complex.normSq (B 1 2) +
         (B 1 1).re * Complex.normSq (B 2 0)) +
        2 * (B 0 1 * B 1 2 * B 2 0).re : ℝ) : ℂ) := by
    rw [Matrix.det_fin_three, h10, h21, h02, hdiag 0, hdiag 1, hdiag 2]
    have h01 : B 0 1 * (starRingEnd ℂ) (B 0 1) = (Complex.normSq (B 0 1) : ℂ) := Complex.mul_conj (B 0 1)
    have h12 : B 1 2 * (starRingEnd ℂ) (B 1 2) = (Complex.normSq (B 1 2) : ℂ) := Complex.mul_conj (B 1 2)
    have h20 : (starRingEnd ℂ) (B 2 0) * B 2 0 = (Complex.normSq (B 2 0) : ℂ) := (Complex.normSq_eq_conj_mul_self).symm
    have hcyc : B 0 1 * B 1 2 * B 2 0 + (starRingEnd ℂ) (B 2 0) * (starRingEnd ℂ) (B 0 1) * (starRingEnd ℂ) (B 1 2) =
        (2 : ℂ) * ((B 0 1 * B 1 2 * B 2 0).re : ℂ) := by
      have hs : (starRingEnd ℂ) (B 0 1 * B 1 2 * B 2 0) =
          (starRingEnd ℂ) (B 2 0) * (starRingEnd ℂ) (B 0 1) * (starRingEnd ℂ) (B 1 2) := by
        simp only [map_mul]
        ring
      rw [← hs, Complex.add_conj]
      push_cast
      ring
    push_cast
    linear_combination
      -((B 2 2).re : ℂ) * h01 - ((B 0 0).re : ℂ) * h12 - ((B 1 1).re : ℂ) * h20 + hcyc
  rw [hdet_eq] at hdet
  have hre := (Complex.le_def.mp hdet).1
  simpa using hre

lemma c22_kroneckerId_posSemidef (m k : ℕ) (B : Matrix (Fin m) (Fin m) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B) :
    @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (c19_kroneckerId m k B) := by
  refine ⟨?_, ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.conjTranspose_apply, c19_kroneckerId]
    by_cases hab : b = a
    · subst hab
      simp only [↓reduceIte]
      have hH := congr_fun (congr_fun hB.1 i) j
      simpa [Matrix.conjTranspose_apply] using hH
    · have hba : a ≠ b := Ne.symm hab
      simp only [hab, hba, ↓reduceIte, star_zero]
  · intro x
    rw [c15_finsupp_quad_eq_dotProduct (c19_kroneckerId m k B) x]
    have hsplit : star ⇑x ⬝ᵥ (c19_kroneckerId m k B).mulVec ⇑x =
        ∑ a : Fin k, star (fun i : Fin m => x (i, a)) ⬝ᵥ B.mulVec (fun i : Fin m => x (i, a)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, c19_kroneckerId]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsplit, Complex.le_def]
    have hterm : ∀ a : Fin k,
        0 ≤ (star (fun i : Fin m => x (i, a)) ⬝ᵥ B.mulVec (fun i : Fin m => x (i, a))).re ∧
        0 = (star (fun i : Fin m => x (i, a)) ⬝ᵥ B.mulVec (fun i : Fin m => x (i, a))).im := by
      intro a
      let v : Fin m →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun i => x (i, a))
      have hv := hB.2 v
      rw [c15_finsupp_quad_eq_dotProduct B v] at hv
      have hveq : (⇑v : Fin m → ℂ) = fun i => x (i, a) := rfl
      rw [hveq, Complex.le_def] at hv
      simpa using hv
    refine ⟨?_, ?_⟩
    · simp only [Complex.zero_re, Complex.re_sum]
      exact Finset.sum_nonneg fun a _ => (hterm a).1
    · simp only [Complex.zero_im, Complex.im_sum]
      exact (Finset.sum_eq_zero fun a _ => (hterm a).2.symm).symm

lemma c22_perm_diag_congruence_scale {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℂ) (M : Matrix α α ℂ) :
    (Matrix.of fun p q => w p * M p q * star (w q)).permanent =
      ((∏ p, Complex.normSq (w p) : ℝ) : ℂ) * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h0 : (∏ i, (Matrix.of fun p q => w p * M p q * star (w q)) (σ i) i) =
      ∏ i, w (σ i) * M (σ i) i * star (w i) := rfl
  have h1 : (∏ i, w (σ i) * M (σ i) i * star (w i)) =
      (∏ i, w (σ i)) * (∏ i, M (σ i) i) * (∏ i, star (w i)) := by
    simp only [Finset.prod_mul_distrib]
  have h2 : (∏ i, w (σ i)) = ∏ i, w i :=
    Equiv.prod_comp σ w
  have h3 : (∏ i, w i) * (∏ i, star (w i)) = ((∏ i, Complex.normSq (w i) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.star_def]
    exact Complex.mul_conj (w i)
  rw [h0, h1, h2]
  calc (∏ i, w i) * (∏ i, M (σ i) i) * (∏ i, star (w i))
      = ((∏ i, w i) * (∏ i, star (w i))) * (∏ i, M (σ i) i) := by ring
    _ = ((∏ i, Complex.normSq (w i) : ℝ) : ℂ) * (∏ i, M (σ i) i) := by rw [h3]

lemma c22_perm_diag_mul_scale {α : Type*} [Fintype α] [DecidableEq α]
    (u v : α → ℂ) (M : Matrix α α ℂ) :
    (Matrix.of fun p q => u p * M p q * v q).permanent =
      (∏ p, u p) * M.permanent * (∏ q, v q) := by
  unfold Matrix.permanent
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h0 : (∏ i, (Matrix.of fun p q => u p * M p q * v q) (σ i) i) =
      ∏ i, u (σ i) * M (σ i) i * v i := rfl
  have h1 : (∏ i, u (σ i) * M (σ i) i * v i) =
      (∏ i, u (σ i)) * (∏ i, M (σ i) i) * (∏ i, v i) := by
    simp only [Finset.prod_mul_distrib]
  have h2 : (∏ i, u (σ i)) = ∏ i, u i := Equiv.prod_comp σ u
  rw [h0, h1, h2]

lemma c22_posDef_diag_congruence {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (w : α → ℂ) (hw : ∀ a, w a ≠ 0)
    (hM : @Matrix.PosDef _ _ _ Complex.partialOrder _ M) :
    @Matrix.PosDef _ _ _ Complex.partialOrder _ (Matrix.of fun a b => w a * M a b * star (w b)) := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star]
    have hH := congr_fun (congr_fun hM.1 a) b
    simp only [Matrix.conjTranspose_apply] at hH
    rw [hH]; ring
  · intro x hx
    let u : α →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun a => star (w a) * x a)
    have hu : u ≠ 0 := by
      intro hu0
      apply hx
      ext a
      have ha : u a = 0 := by rw [hu0]; rfl
      have ha' : star (w a) * x a = 0 := ha
      have hsw : star (w a) ≠ 0 := by simp only [ne_eq, star_eq_zero]; exact hw a
      exact (mul_eq_zero.mp ha').resolve_left hsw
    have hquad : star ⇑x ⬝ᵥ (Matrix.of fun a b => w a * M a b * star (w b)).mulVec ⇑x =
        star ⇑u ⬝ᵥ M.mulVec ⇑u := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hua : u a = star (w a) * x a := rfl
      have hub : u b = star (w b) * x b := rfl
      rw [hua, hub, star_mul, star_star]
      ring
    rw [c15_finsupp_quad_eq_dotProduct _ x, hquad, ← c15_finsupp_quad_eq_dotProduct M u]
    exact hM.2 hu

lemma c22_posSemidef_diag_congruence {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (w : α → ℂ)
    (hM : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ M) :
    @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (Matrix.of fun a b => w a * M a b * star (w b)) := by
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star]
    have hH := congr_fun (congr_fun hM.1 a) b
    simp only [Matrix.conjTranspose_apply] at hH
    rw [hH]; ring
  · intro x
    let u : α →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun a => star (w a) * x a)
    have hquad : star ⇑x ⬝ᵥ (Matrix.of fun a b => w a * M a b * star (w b)).mulVec ⇑x =
        star ⇑u ⬝ᵥ M.mulVec ⇑u := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hua : u a = star (w a) * x a := rfl
      have hub : u b = star (w b) * x b := rfl
      rw [hua, hub, star_mul, star_star]
      ring
    rw [c15_finsupp_quad_eq_dotProduct _ x, hquad, ← c15_finsupp_quad_eq_dotProduct M u]
    exact hM.2 u

lemma c23_blockPerm_diag_congruence (m k : ℕ) (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (w : Fin m × Fin k → ℂ) :
    (FullOldProblems.blockPermanentMatrix
      (Matrix.of fun p q => w p * A p q * star (w q))).permanent =
      ((∏ p : Fin m × Fin k, Complex.normSq (w p) : ℝ) : ℂ) *
        (FullOldProblems.blockPermanentMatrix A).permanent := by
  have hmat :
      FullOldProblems.blockPermanentMatrix (Matrix.of fun p q => w p * A p q * star (w q)) =
        Matrix.of fun i j =>
          (∏ a : Fin k, w (i, a)) * FullOldProblems.blockPermanentMatrix A i j *
            (∏ b : Fin k, star (w (j, b))) := by
    ext i j
    simp only [FullOldProblems.blockPermanentMatrix, FullOldProblems.matrixBlock, Matrix.of_apply]
    exact c22_perm_diag_mul_scale (fun a => w (i, a)) (fun b => star (w (j, b)))
      (FullOldProblems.matrixBlock A i j)
  rw [hmat, c22_perm_diag_mul_scale]
  have hprod :
      (∏ i : Fin m, ∏ a : Fin k, w (i, a)) * (∏ j : Fin m, ∏ b : Fin k, star (w (j, b))) =
        ((∏ p : Fin m × Fin k, Complex.normSq (w p) : ℝ) : ℂ) := by
    rw [← Fintype.prod_prod_type (fun p : Fin m × Fin k => w p),
        ← Fintype.prod_prod_type (fun p : Fin m × Fin k => star (w p)),
        ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact Complex.mul_conj (w p)
  rw [mul_assoc, mul_comm (FullOldProblems.blockPermanentMatrix A).permanent, ← mul_assoc, hprod]

lemma c23_diag_congruence_imp (m k : ℕ) (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (w : Fin m × Fin k → ℂ) (hw : ∀ p, w p ≠ 0)
    (hA : c16_SatisfiesMarcus m k A) :
    c16_SatisfiesMarcus m k (Matrix.of fun p q => w p * A p q * star (w q)) := by
  let A' : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := Matrix.of fun p q => w p * A p q * star (w q)
  have hc_pos : 0 < ∏ p : Fin m × Fin k, Complex.normSq (w p) :=
    Finset.prod_pos fun p _ => Complex.normSq_pos.mpr (hw p)
  have hc_ne : ((∏ p : Fin m × Fin k, Complex.normSq (w p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  have hpermA : A'.permanent = ((∏ p, Complex.normSq (w p) : ℝ) : ℂ) * A.permanent :=
    c22_perm_diag_congruence_scale w A
  have hpermB : (FullOldProblems.blockPermanentMatrix A').permanent =
      ((∏ p, Complex.normSq (w p) : ℝ) : ℂ) * (FullOldProblems.blockPermanentMatrix A).permanent :=
    c23_blockPerm_diag_congruence m k A w
  refine ⟨?_, ?_⟩
  · rw [hpermA, hpermB]
    have hle := hA.1
    rw [Complex.le_def] at hle ⊢
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, add_zero]
    exact ⟨mul_le_mul_of_nonneg_left hle.1 (le_of_lt hc_pos), by rw [hle.2]⟩
  · intro hk hpd'
    have hpd : ∀ i : Fin m, @Matrix.PosDef _ _ _ Complex.partialOrder _ (FullOldProblems.matrixBlock A i i) := by
      intro i
      have hinv := c22_posDef_diag_congruence (FullOldProblems.matrixBlock A' i i)
        (fun a => (w (i, a))⁻¹) (fun a => inv_ne_zero (hw (i, a))) (hpd' i)
      have heq : (Matrix.of fun a b => (w (i, a))⁻¹ * FullOldProblems.matrixBlock A' i i a b * star (w (i, b))⁻¹) =
          FullOldProblems.matrixBlock A i i := by
        ext a b
        simp only [Matrix.of_apply, FullOldProblems.matrixBlock, A', star_inv₀]
        have ha := hw (i, a)
        have hb : star (w (i, b)) ≠ 0 := by
          intro h0
          exact hw (i, b) (star_eq_zero.mp h0)
        field_simp [ha, hb]
      rw [heq] at hinv
      exact hinv
    have hiff := hA.2 hk hpd
    rw [hpermA, hpermB, mul_right_inj' hc_ne, hiff]
    constructor
    · intro h0 i j hij a b
      simp only [A', Matrix.of_apply, h0 i j hij a b, mul_zero, zero_mul]
    · intro h0 i j hij a b
      have h1 := h0 i j hij a b
      simp only [A', Matrix.of_apply] at h1
      have ha := hw (i, a)
      have hb : star (w (j, b)) ≠ 0 := fun h => hw (j, b) (star_eq_zero.mp h)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hb)).resolve_left ha

lemma c23_diag_congruence_invariance (m k : ℕ) (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (w : Fin m × Fin k → ℂ) (hw : ∀ p, w p ≠ 0) :
    c16_SatisfiesMarcus m k A ↔
      c16_SatisfiesMarcus m k (Matrix.of fun p q => w p * A p q * star (w q)) := by
  constructor
  · exact c23_diag_congruence_imp m k A w hw
  · intro hA'
    have hback := c23_diag_congruence_imp m k
      (Matrix.of fun p q => w p * A p q * star (w q))
      (fun p => (w p)⁻¹) (fun p => inv_ne_zero (hw p)) hA'
    have heq : (Matrix.of fun p q => (w p)⁻¹ *
        (Matrix.of fun p q => w p * A p q * star (w q)) p q * star (w q)⁻¹) = A := by
      ext p q
      simp only [Matrix.of_apply, star_inv₀]
      have hp := hw p
      have hq : star (w q) ≠ 0 := fun h => hw q (star_eq_zero.mp h)
      field_simp [hp, hq]
    rw [heq] at hback
    exact hback

lemma c23_toy_m3_tridiag_k2_interior_nonneg
    (A₀₀ A₂₂ A₀₁ A₂₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (h₀ : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A₀₀)
    (h₂ : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A₂₂) :
    let rev : Fin 2 → Fin 2 := Equiv.swap (0 : Fin 2) 1
    let z : Fin 2 × Fin 2 → ℂ := fun p => A₀₁ p.1 0 * A₂₁ p.2 1 + A₀₁ p.1 1 * A₂₁ p.2 0
    let S : ℂ := ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
      A₀₀ (rev p.1) (rev q.1) * A₂₂ (rev p.2) (rev q.2) * z p * star (z q)
    0 ≤ S.re ∧ S.im = 0 := by
  intro rev z S
  have hP₀ : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (A₀₀.submatrix rev rev) :=
    @Matrix.PosSemidef.submatrix _ _ _ _ Complex.partialOrder _ _ h₀ rev
  have hP₂ : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (A₂₂.submatrix rev rev) :=
    @Matrix.PosSemidef.submatrix _ _ _ _ Complex.partialOrder _ _ h₂ rev
  have hK : @Matrix.PosSemidef _ _ _ Complex.partialOrder _
      (Matrix.kroneckerMap (fun x y => x * y) (A₀₀.submatrix rev rev) (A₂₂.submatrix rev rev)) :=
    hP₀.kronecker hP₂
  let vf : Fin 2 × Fin 2 →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun p => star (z p))
  have hvf : ∀ p, vf p = star (z p) := fun p =>
    congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply (fun p => star (z p))) p
  have hq := hK.2 vf
  rw [c15_finsupp_quad_eq_dotProduct] at hq
  have hEq :
      (star fun p => vf p) ⬝ᵥ
        (Matrix.kroneckerMap (fun x y => x * y) (A₀₀.submatrix rev rev) (A₂₂.submatrix rev rev)).mulVec
          (fun p => vf p) = S := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hvf, star_star,
      Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Finset.mul_sum, S]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hEq, Complex.le_def] at hq
  exact ⟨hq.1, hq.2.symm⟩

lemma c24_m3_chollet_complex_re_core (k : ℕ) (hk : 2 ≤ k)
    (d₀ d₁ d₂ : ℝ) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (x y z : ℂ)
    (hx : Complex.normSq x ≤ d₀ * d₁)
    (hy : Complex.normSq y ≤ d₁ * d₂)
    (hz : Complex.normSq z ≤ d₂ * d₀)
    (hdet : 0 ≤ d₀ * d₁ * d₂ - (d₂ * Complex.normSq x + d₀ * Complex.normSq y + d₁ * Complex.normSq z)
      + 2 * (x * y * z).re) :
    d₀ ^ k * d₁ ^ k * d₂ ^ k
      + d₂ ^ k * Complex.normSq (x ^ k)
      + d₀ ^ k * Complex.normSq (y ^ k)
      + d₁ ^ k * Complex.normSq (z ^ k)
      + 2 * (x ^ k * y ^ k * z ^ k).re
      + (d₀ * d₁ * d₂) ^ (k - 2) *
          ((1 / 3 : ℝ) * (d₀ * d₁ * d₂) * (d₂ * Complex.normSq x + d₀ * Complex.normSq y + d₁ * Complex.normSq z)
            + (2 / 9 : ℝ) * (d₂ * Complex.normSq x + d₀ * Complex.normSq y + d₁ * Complex.normSq z) ^ 2)
      ≤ (d₀ * d₁ * d₂ + d₂ * Complex.normSq x + d₀ * Complex.normSq y + d₁ * Complex.normSq z
          + 2 * (x * y * z).re) ^ k := by
  have hD_nonneg : 0 ≤ d₀ * d₁ * d₂ := mul_nonneg (mul_nonneg hd₀ hd₁) hd₂
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · have hx0 : 0 ≤ Complex.normSq x := Complex.normSq_nonneg x
    have hy0 : 0 ≤ Complex.normSq y := Complex.normSq_nonneg y
    have hz0 : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
    have hD0' : d₀ * d₁ * d₂ = 0 := hD0.symm
    have hS0 : d₂ * Complex.normSq x + d₀ * Complex.normSq y + d₁ * Complex.normSq z = 0 := by
      rcases mul_eq_zero.mp hD0' with h01 | hd20
      · rcases mul_eq_zero.mp h01 with hd00 | hd10
        · have hx' : Complex.normSq x = 0 := by nlinarith
          have hz' : Complex.normSq z = 0 := by nlinarith
          rw [hd00, hx', hz']; ring
        · have hx' : Complex.normSq x = 0 := by nlinarith
          have hy' : Complex.normSq y = 0 := by nlinarith
          rw [hd10, hx', hy']; ring
      · have hy' : Complex.normSq y = 0 := by nlinarith
        have hz' : Complex.normSq z = 0 := by nlinarith
        rw [hd20, hy', hz']; ring
    have ha : d₂ * Complex.normSq x = 0 := by
      have : 0 ≤ d₂ * Complex.normSq x := mul_nonneg hd₂ hx0
      have : 0 ≤ d₀ * Complex.normSq y := mul_nonneg hd₀ hy0
      have : 0 ≤ d₁ * Complex.normSq z := mul_nonneg hd₁ hz0
      linarith
    have hb : d₀ * Complex.normSq y = 0 := by
      have : 0 ≤ d₂ * Complex.normSq x := mul_nonneg hd₂ hx0
      have : 0 ≤ d₀ * Complex.normSq y := mul_nonneg hd₀ hy0
      have : 0 ≤ d₁ * Complex.normSq z := mul_nonneg hd₁ hz0
      linarith
    have hc : d₁ * Complex.normSq z = 0 := by
      have : 0 ≤ d₂ * Complex.normSq x := mul_nonneg hd₂ hx0
      have : 0 ≤ d₀ * Complex.normSq y := mul_nonneg hd₀ hy0
      have : 0 ≤ d₁ * Complex.normSq z := mul_nonneg hd₁ hz0
      linarith
    have hxyz0 : x * y * z = 0 := by
      apply Complex.normSq_eq_zero.mp
      rw [map_mul, map_mul]
      rcases mul_eq_zero.mp hD0' with h01 | hd20
      · rcases mul_eq_zero.mp h01 with hd00 | hd10
        · have hx' : Complex.normSq x = 0 := by nlinarith
          rw [hx']; ring
        · have hx' : Complex.normSq x = 0 := by nlinarith
          rw [hx']; ring
      · have hy' : Complex.normSq y = 0 := by nlinarith
        rw [hy']; ring
    have hk0 : k ≠ 0 := by omega
    have hpow0 : d₀ ^ k * d₁ ^ k * d₂ ^ k = 0 := by
      rw [← mul_pow, ← mul_pow, hD0', zero_pow hk0]
    have ha_k : d₂ ^ k * Complex.normSq (x ^ k) = 0 := by
      rw [map_pow, ← mul_pow, ha, zero_pow hk0]
    have hb_k : d₀ ^ k * Complex.normSq (y ^ k) = 0 := by
      rw [map_pow, ← mul_pow, hb, zero_pow hk0]
    have hc_k : d₁ ^ k * Complex.normSq (z ^ k) = 0 := by
      rw [map_pow, ← mul_pow, hc, zero_pow hk0]
    have hxyz_k : x ^ k * y ^ k * z ^ k = 0 := by
      rw [← mul_pow, ← mul_pow, hxyz0, zero_pow hk0]
    have h0k : (0 : ℝ) ^ k = 0 := zero_pow hk0
    have hrhs_base : d₀ * d₁ * d₂ + d₂ * Complex.normSq x + d₀ * Complex.normSq y + d₁ * Complex.normSq z
        + 2 * (x * y * z).re = 0 := by
      rw [hxyz0, Complex.zero_re]; linarith
    rw [hrhs_base, h0k, hpow0, ha_k, hb_k, hc_k, hxyz_k, hD0', hS0, Complex.zero_re]
    simp only [mul_zero, zero_mul, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, le_refl]
  · have hcore := c17_m3_chollet_real_core k hk d₀ d₁ d₂ hd₀ hd₁ hd₂ hD_pos x y z hx hy hz hdet
    dsimp only at hcore
    have h1 : (d₀ * d₁ * d₂) ^ k = d₀ ^ k * d₁ ^ k * d₂ ^ k := by rw [mul_pow, mul_pow]
    have h2 : (d₂ * Complex.normSq x) ^ k = d₂ ^ k * Complex.normSq (x ^ k) := by rw [mul_pow, map_pow]
    have h3 : (d₀ * Complex.normSq y) ^ k = d₀ ^ k * Complex.normSq (y ^ k) := by rw [mul_pow, map_pow]
    have h4 : (d₁ * Complex.normSq z) ^ k = d₁ ^ k * Complex.normSq (z ^ k) := by rw [mul_pow, map_pow]
    have h5 : (x * y * z) ^ k = x ^ k * y ^ k * z ^ k := by rw [mul_pow, mul_pow]
    have hbase : d₀ * d₁ * d₂ + (d₂ * Complex.normSq x + d₀ * Complex.normSq y + d₁ * Complex.normSq z)
        + 2 * (x * y * z).re =
        d₀ * d₁ * d₂ + d₂ * Complex.normSq x + d₀ * Complex.normSq y + d₁ * Complex.normSq z
        + 2 * (x * y * z).re := by ring
    rw [h1, h2, h3, h4, h5, hbase] at hcore
    linarith

lemma c25_m3_hadamard_pow_perm_re (k : ℕ) (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B) :
    (Matrix.of fun i j : Fin 3 => (B i j) ^ k).permanent =
      (((B 0 0).re ^ k * (B 1 1).re ^ k * (B 2 2).re ^ k
        + (B 2 2).re ^ k * Complex.normSq ((B 0 1) ^ k)
        + (B 0 0).re ^ k * Complex.normSq ((B 1 2) ^ k)
        + (B 1 1).re ^ k * Complex.normSq ((B 2 0) ^ k)
        + 2 * ((B 0 1) ^ k * (B 1 2) ^ k * (B 2 0) ^ k).re : ℝ) : ℂ) := by
  have hBk_herm : (Matrix.of fun i j : Fin 3 => (B i j) ^ k).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_pow]
    have hij : star (B j i) = B i j := by
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hB.1 i) j
    rw [hij]
  have hdiag : ∀ i : Fin 3, ((B i i) ^ k).re = (B i i).re ^ k := by
    intro i
    have him : (B i i).im = 0 := ((c21_psd_diag_and_offdiag_bound B hB).1 i).2
    have hre : B i i = ((B i i).re : ℂ) :=
      Complex.ext rfl (by simp only [Complex.ofReal_im, him])
    calc
      ((B i i) ^ k).re = (((B i i).re : ℂ) ^ k).re := congrArg (fun z : ℂ => (z ^ k).re) hre
      _ = (((B i i).re ^ k : ℝ) : ℂ).re := by rw [← Complex.ofReal_pow]
      _ = (B i i).re ^ k := Complex.ofReal_re _
  rw [c21_fin3_hermitian_perm_eq _ hBk_herm]
  simp only [Matrix.of_apply, hdiag]

lemma c25_m3_kronecker_all_k_closure (k : ℕ) (hk : 1 ≤ k)
    (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B) :
    c16_SatisfiesMarcus 3 k (c19_kroneckerId 3 k B) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨?_, fun hk2 => by omega⟩
    rw [c1_k_eq_one 3 (c19_kroneckerId 3 1 B), Complex.le_def]
    exact ⟨le_rfl, rfl⟩
  · have hk2 : 2 ≤ k := by omega
    have hA_perm : (c19_kroneckerId 3 k B).permanent =
        ((((B 0 0).re * (B 1 1).re * (B 2 2).re
          + (B 2 2).re * Complex.normSq (B 0 1)
          + (B 0 0).re * Complex.normSq (B 1 2)
          + (B 1 1).re * Complex.normSq (B 2 0)
          + 2 * (B 0 1 * B 1 2 * B 2 0).re) ^ k : ℝ) : ℂ) := by
      rw [c20_kroneckerId_perm_eq, c21_fin3_hermitian_perm_eq B hB.1, ← Complex.ofReal_pow]
    have hBP_perm : (FullOldProblems.blockPermanentMatrix (c19_kroneckerId 3 k B)).permanent =
        (((B 0 0).re ^ k * (B 1 1).re ^ k * (B 2 2).re ^ k
          + (B 2 2).re ^ k * Complex.normSq ((B 0 1) ^ k)
          + (B 0 0).re ^ k * Complex.normSq ((B 1 2) ^ k)
          + (B 1 1).re ^ k * Complex.normSq ((B 2 0) ^ k)
          + 2 * ((B 0 1) ^ k * (B 1 2) ^ k * (B 2 0) ^ k).re : ℝ) : ℂ) := by
      rw [c20_kroneckerId_blockPerm_eq]
      exact c25_m3_hadamard_pow_perm_re k B hB
    have hbd := c21_psd_diag_and_offdiag_bound B hB
    have hcore := c24_m3_chollet_complex_re_core k hk2
      (B 0 0).re (B 1 1).re (B 2 2).re (hbd.1 0).1 (hbd.1 1).1 (hbd.1 2).1
      (B 0 1) (B 1 2) (B 2 0) (hbd.2 0 1) (hbd.2 1 2) (hbd.2 2 0)
      (c21_psd_fin3_det_re_nonneg B hB)
    have hd0 := (hbd.1 0).1; have hd1 := (hbd.1 1).1; have hd2 := (hbd.1 2).1
    have hnx := Complex.normSq_nonneg (B 0 1)
    have hny := Complex.normSq_nonneg (B 1 2)
    have hnz := Complex.normSq_nonneg (B 2 0)
    set D : ℝ := (B 0 0).re * (B 1 1).re * (B 2 2).re
    set S : ℝ := (B 2 2).re * Complex.normSq (B 0 1) +
      (B 0 0).re * Complex.normSq (B 1 2) + (B 1 1).re * Complex.normSq (B 2 0)
    refine ⟨?_, fun _ hPD => ⟨?_, fun hzero => c2_block_diag_eq 3 k hk _ hzero⟩⟩
    · rw [hBP_perm, hA_perm, Complex.le_def]
      refine ⟨?_, by simp only [Complex.ofReal_im]⟩
      simp only [Complex.ofReal_re]
      have hD_nonneg : 0 ≤ D := by positivity
      have hS_nonneg : 0 ≤ S := by positivity
      have hslack : 0 ≤ D ^ (k - 2) * ((1 / 3 : ℝ) * D * S + (2 / 9 : ℝ) * S ^ 2) := by
        positivity
      linarith
    · intro heq
      rw [hA_perm, hBP_perm] at heq
      have heq_re := Complex.ofReal_injective heq
      have hpos : ∀ i : Fin 3, 0 < (B i i).re := fun i => by
        have h0 := (c13_posDef_diag_pos
          (FullOldProblems.matrixBlock (c19_kroneckerId 3 k B) i i)
          (hPD i) ⟨0, by omega⟩).1
        simpa only [FullOldProblems.matrixBlock, c19_kroneckerId, ↓reduceIte] using h0
      have hp0 := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2
      have hD_pos : 0 < D := by positivity
      have hDk_pos : 0 < D ^ (k - 2) := by positivity
      have hS_nonneg : 0 ≤ S := by positivity
      have hslack_le : D ^ (k - 2) * ((1 / 3 : ℝ) * D * S + (2 / 9 : ℝ) * S ^ 2) ≤ 0 := by
        linarith
      have hinner : (1 / 3 : ℝ) * D * S + (2 / 9 : ℝ) * S ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hslack_le hDk_pos
      have hS0 : S = 0 := by nlinarith [sq_nonneg S]
      have h01 : B 0 1 = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
      have h12 : B 1 2 = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
      have h20 : B 2 0 = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
      have hsym : ∀ i j : Fin 3, B j i = star (B i j) := fun i j => by
        simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hB.1 j) i).symm
      have h10 : B 1 0 = 0 := by rw [hsym 0 1, h01, star_zero]
      have h21 : B 2 1 = 0 := by rw [hsym 1 2, h12, star_zero]
      have h02 : B 0 2 = 0 := by rw [hsym 2 0, h20, star_zero]
      intro i j hij a b
      simp only [c19_kroneckerId]
      split_ifs
      · fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact h01 | exact h02 | exact h10 | exact h12 | exact h20 | exact h21
      · rfl

lemma c25_m3_kronecker_diag_closure (k : ℕ) (hk : 1 ≤ k)
    (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B)
    (w : Fin 3 × Fin k → ℂ) (hw : ∀ p, w p ≠ 0) :
    c16_SatisfiesMarcus 3 k
      (Matrix.of fun p q => w p * c19_kroneckerId 3 k B p q * star (w q)) :=
  c23_diag_congruence_imp 3 k (c19_kroneckerId 3 k B) w hw
    (c25_m3_kronecker_all_k_closure k hk B hB)

lemma c25_m3_kronecker_diag_pos_closure (k : ℕ) (hk : 1 ≤ k)
    (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B)
    (lam : Fin k → ℝ) (hlam : ∀ a, 0 < lam a)
    (w : Fin 3 × Fin k → ℂ) (hw : ∀ p, w p ≠ 0) :
    c16_SatisfiesMarcus 3 k
      (Matrix.of fun p q =>
        w p * (if p.2 = q.2 then B p.1 q.1 * (lam p.2 : ℂ) else 0) * star (w q)) := by
  let u : Fin 3 × Fin k → ℂ := fun p => w p * (Real.sqrt (lam p.2) : ℂ)
  have hu : ∀ p, u p ≠ 0 := fun p =>
    mul_ne_zero (hw p) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam p.2)).ne')
  have hmat :
      (Matrix.of fun p q : Fin 3 × Fin k =>
        w p * (if p.2 = q.2 then B p.1 q.1 * (lam p.2 : ℂ) else 0) * star (w q)) =
      Matrix.of fun p q => u p * c19_kroneckerId 3 k B p q * star (u q) := by
    ext p q
    simp only [Matrix.of_apply, c19_kroneckerId, u, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    split_ifs with hpq
    · rw [← hpq]
      have hsq : ((Real.sqrt (lam p.2) : ℂ) * (Real.sqrt (lam p.2) : ℂ)) = (lam p.2 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam p.2).le]
      calc
        w p * (B p.1 q.1 * (lam p.2 : ℂ)) * (starRingEnd ℂ) (w q)
            = w p * (B p.1 q.1 * ((Real.sqrt (lam p.2) : ℂ) * (Real.sqrt (lam p.2) : ℂ))) *
                (starRingEnd ℂ) (w q) := by rw [hsq]
        _ = w p * (Real.sqrt (lam p.2) : ℂ) * B p.1 q.1 *
              ((Real.sqrt (lam p.2) : ℂ) * (starRingEnd ℂ) (w q)) := by ring
    · ring
  rw [hmat]
  exact c23_diag_congruence_imp 3 k (c19_kroneckerId 3 k B) u hu
    (c25_m3_kronecker_all_k_closure k hk B hB)

lemma c25_m3_kronecker_diag_pos_posSemidef (k : ℕ)
    (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B)
    (lam : Fin k → ℝ) (hlam : ∀ a, 0 ≤ lam a)
    (w : Fin 3 × Fin k → ℂ) :
    @Matrix.PosSemidef _ _ _ Complex.partialOrder _
      (Matrix.of fun p q : Fin 3 × Fin k =>
        w p * (if p.2 = q.2 then B p.1 q.1 * (lam p.2 : ℂ) else 0) * star (w q)) := by
  let u : Fin 3 × Fin k → ℂ := fun p => w p * (Real.sqrt (lam p.2) : ℂ)
  have hmat :
      (Matrix.of fun p q : Fin 3 × Fin k =>
        w p * (if p.2 = q.2 then B p.1 q.1 * (lam p.2 : ℂ) else 0) * star (w q)) =
      Matrix.of fun p q => u p * c19_kroneckerId 3 k B p q * star (u q) := by
    ext p q
    simp only [Matrix.of_apply, c19_kroneckerId, u, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    split_ifs with hpq
    · rw [← hpq]
      have hsq : ((Real.sqrt (lam p.2) : ℂ) * (Real.sqrt (lam p.2) : ℂ)) = (lam p.2 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam p.2)]
      calc
        w p * (B p.1 q.1 * (lam p.2 : ℂ)) * (starRingEnd ℂ) (w q)
            = w p * (B p.1 q.1 * ((Real.sqrt (lam p.2) : ℂ) * (Real.sqrt (lam p.2) : ℂ))) *
                (starRingEnd ℂ) (w q) := by rw [hsq]
        _ = w p * (Real.sqrt (lam p.2) : ℂ) * B p.1 q.1 *
              ((Real.sqrt (lam p.2) : ℂ) * (starRingEnd ℂ) (w q)) := by ring
    · ring
  rw [hmat]
  exact c22_posSemidef_diag_congruence (c19_kroneckerId 3 k B) u
    (c22_kroneckerId_posSemidef 3 k B hB)

lemma c25_diag_congruence_block_direct_sum_closure (m₁ m₂ k : ℕ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hk : 1 ≤ k)
    (A : Matrix (Fin (m₁ + m₂) × Fin k) (Fin (m₁ + m₂) × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (hcross :
      (∀ (i : Fin m₁) (j : Fin m₂) (a b : Fin k),
        A (finSumFinEquiv (Sum.inl i), a) (finSumFinEquiv (Sum.inr j), b) = 0) ∧
      (∀ (i : Fin m₂) (j : Fin m₁) (a b : Fin k),
        A (finSumFinEquiv (Sum.inr i), a) (finSumFinEquiv (Sum.inl j), b) = 0))
    (h₁ : c16_SatisfiesMarcus m₁ k
      (A.submatrix (fun p => (finSumFinEquiv (Sum.inl p.1), p.2))
        (fun p => (finSumFinEquiv (Sum.inl p.1), p.2))))
    (h₂ : c16_SatisfiesMarcus m₂ k
      (A.submatrix (fun p => (finSumFinEquiv (Sum.inr p.1), p.2))
        (fun p => (finSumFinEquiv (Sum.inr p.1), p.2))))
    (w : Fin (m₁ + m₂) × Fin k → ℂ) (hw : ∀ p, w p ≠ 0) :
    c16_SatisfiesMarcus (m₁ + m₂) k
      (Matrix.of fun p q => w p * A p q * star (w q)) :=
  c23_diag_congruence_imp (m₁ + m₂) k A w hw
    (c18_block_direct_sum_closure m₁ m₂ k hm₁ hm₂ hk A hA hcross h₁ h₂)

lemma c25_m3_chollet_hadamard_pow_closure (k : ℕ) (hk : 1 ≤ k)
    (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B) :
    @LE.le ℂ Complex.partialOrder.toLE
      (Matrix.of fun i j : Fin 3 => (B i j) ^ k).permanent (B.permanent ^ k) ∧
    (2 ≤ k → (∀ i : Fin 3, 0 < (B i i).re) →
      (B.permanent ^ k = (Matrix.of fun i j : Fin 3 => (B i j) ^ k).permanent ↔
        ∀ i j : Fin 3, i ≠ j → B i j = 0)) := by
  have hM := c25_m3_kronecker_all_k_closure k hk B hB
  dsimp only [c16_SatisfiesMarcus] at hM
  rw [c20_kroneckerId_perm_eq, c20_kroneckerId_blockPerm_eq] at hM
  refine ⟨hM.1, fun hk2 hpos => ⟨?_, ?_⟩⟩
  · intro heq
    have hA_perm : B.permanent ^ k =
        ((((B 0 0).re * (B 1 1).re * (B 2 2).re
          + (B 2 2).re * Complex.normSq (B 0 1)
          + (B 0 0).re * Complex.normSq (B 1 2)
          + (B 1 1).re * Complex.normSq (B 2 0)
          + 2 * (B 0 1 * B 1 2 * B 2 0).re) ^ k : ℝ) : ℂ) := by
      rw [c21_fin3_hermitian_perm_eq B hB.1, ← Complex.ofReal_pow]
    have hBP_perm := c25_m3_hadamard_pow_perm_re k B hB
    rw [hA_perm, hBP_perm] at heq
    have heq_re := Complex.ofReal_injective heq
    have hbd := c21_psd_diag_and_offdiag_bound B hB
    have hcore := c24_m3_chollet_complex_re_core k hk2
      (B 0 0).re (B 1 1).re (B 2 2).re (hbd.1 0).1 (hbd.1 1).1 (hbd.1 2).1
      (B 0 1) (B 1 2) (B 2 0) (hbd.2 0 1) (hbd.2 1 2) (hbd.2 2 0)
      (c21_psd_fin3_det_re_nonneg B hB)
    have hp0 := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2
    have hnx := Complex.normSq_nonneg (B 0 1)
    have hny := Complex.normSq_nonneg (B 1 2)
    have hnz := Complex.normSq_nonneg (B 2 0)
    set D : ℝ := (B 0 0).re * (B 1 1).re * (B 2 2).re
    set S : ℝ := (B 2 2).re * Complex.normSq (B 0 1) +
      (B 0 0).re * Complex.normSq (B 1 2) + (B 1 1).re * Complex.normSq (B 2 0)
    have hD_pos : 0 < D := by positivity
    have hDk_pos : 0 < D ^ (k - 2) := by positivity
    have hS_nonneg : 0 ≤ S := by positivity
    have hslack_le : D ^ (k - 2) * ((1 / 3 : ℝ) * D * S + (2 / 9 : ℝ) * S ^ 2) ≤ 0 := by
      linarith
    have hinner : (1 / 3 : ℝ) * D * S + (2 / 9 : ℝ) * S ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hslack_le hDk_pos
    have hS0 : S = 0 := by nlinarith [sq_nonneg S]
    have h01 : B 0 1 = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
    have h12 : B 1 2 = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
    have h20 : B 2 0 = 0 := Complex.normSq_eq_zero.mp (by nlinarith)
    have hsym : ∀ i j : Fin 3, B j i = star (B i j) := fun i j => by
      simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hB.1 j) i).symm
    have h10 : B 1 0 = 0 := by rw [hsym 0 1, h01, star_zero]
    have h21 : B 2 1 = 0 := by rw [hsym 1 2, h12, star_zero]
    have h02 : B 0 2 = 0 := by rw [hsym 2 0, h20, star_zero]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact h01 | exact h02 | exact h10 | exact h12 | exact h20 | exact h21
  · intro hzero
    have hblk := c2_block_diag_eq 3 k hk (c19_kroneckerId 3 k B) (fun i j hij a b => by
      simp only [c19_kroneckerId]
      split_ifs
      · exact hzero i j hij
      · rfl)
    rw [c20_kroneckerId_perm_eq, c20_kroneckerId_blockPerm_eq] at hblk
    exact hblk

lemma c25_m3_kronecker_diag_pos_perm_closure (k : ℕ) (hk : 1 ≤ k)
    (π : Equiv.Perm (Fin 3))
    (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ B)
    (lam : Fin k → ℝ) (hlam : ∀ a, 0 < lam a)
    (w : Fin 3 × Fin k → ℂ) (hw : ∀ p, w p ≠ 0) :
    c16_SatisfiesMarcus 3 k
      ((Matrix.of fun p q : Fin 3 × Fin k =>
        w p * (if p.2 = q.2 then B p.1 q.1 * (lam p.2 : ℂ) else 0) * star (w q)).submatrix
        ⇑(Equiv.prodCongr π (Equiv.refl (Fin k)))
        ⇑(Equiv.prodCongr π (Equiv.refl (Fin k)))) :=
  (c17_block_perm_equiv_invariance 3 k π _).mp
    (c25_m3_kronecker_diag_pos_closure k hk B hB lam hlam w hw)

lemma c25_diag_congruence_paired_blocks_closure (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (σ : Fin m → Fin m) (hσ : ∀ i, σ (σ i) = i)
    (hzero : ∀ i j : Fin m, j ≠ i → j ≠ σ i → ∀ a b : Fin k, A (i, a) (j, b) = 0)
    (w : Fin m × Fin k → ℂ) (hw : ∀ p, w p ≠ 0) :
    c16_SatisfiesMarcus m k
      (Matrix.of fun p q => w p * A p q * star (w q)) :=
  c23_diag_congruence_imp m k A w hw
    (c18_paired_blocks_all_mk_closure m k hm hk A hA σ hσ hzero)

lemma c25_m3_chollet_posDef_rigidity (k : ℕ) (hk : 2 ≤ k)
    (B : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : @Matrix.PosDef _ _ _ Complex.partialOrder _ B) :
    B.permanent ^ k = (Matrix.of fun i j : Fin 3 => (B i j) ^ k).permanent ↔
      ∀ i j : Fin 3, i ≠ j → B i j = 0 :=
  (c25_m3_chollet_hadamard_pow_closure k (by omega) B
    (@Matrix.PosDef.posSemidef _ _ _ Complex.partialOrder _ _ hB)).2 hk
    (fun i => (c13_posDef_diag_pos B hB i).1)

def c27_padEquiv (k : ℕ) : (Fin 3 × Fin k) ⊕ Fin k ≃ Fin 2 × Fin (2 * k) where
  toFun
    | Sum.inl (i, a) =>
      if i = 0 then (0, ⟨a.val, by omega⟩)
      else if i = 1 then (1, ⟨a.val, by omega⟩)
      else (0, ⟨k + a.val, by omega⟩)
    | Sum.inr a => (1, ⟨k + a.val, by omega⟩)
  invFun
    | (j, x) =>
      if j = 0 then
        if h : x.val < k then Sum.inl (0, ⟨x.val, h⟩)
        else Sum.inl (2, ⟨x.val - k, by omega⟩)
      else
        if h : x.val < k then Sum.inl (1, ⟨x.val, h⟩)
        else Sum.inr ⟨x.val - k, by omega⟩
  left_inv := by
    intro x
    rcases x with ⟨i, ⟨a, ha⟩⟩ | ⟨a, ha⟩
    · fin_cases i
      · simp [ha]
      · simp [ha]
      · simp [show ¬(k + a < k) by omega]
    · simp [show ¬(k + a < k) by omega]
  right_inv := by
    intro ⟨j, ⟨x, hx⟩⟩
    fin_cases j
    · by_cases h : x < k
      · simp [h]
      · simp [h]; omega
    · by_cases h : x < k
      · simp [h]
      · simp [h]; omega

def c27_padTridiag (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ) :
    Matrix (Fin 2 × Fin (2 * k)) (Fin 2 × Fin (2 * k)) ℂ :=
  (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix
    (c27_padEquiv k).symm (c27_padEquiv k).symm

def c27_fin2kEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr a => ⟨k + a.val, by omega⟩
  invFun x :=
    if h : x.val < k then Sum.inl ⟨x.val, h⟩
    else Sum.inr ⟨x.val - k, by omega⟩
  left_inv := by
    intro x
    rcases x with ⟨a, ha⟩ | ⟨a, ha⟩
    · simp [ha]
    · simp [show ¬(k + a < k) by omega]
  right_inv := by
    intro ⟨x, hx⟩
    by_cases h : x < k
    · simp [h]
    · simp [h]; omega

lemma c27_probe_perm {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    M.permanent = ∑ σ : Equiv.Perm α, ∏ i, M (σ i) i := by
  rfl

lemma c27_probe_defs (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (S T : {X : Finset (Fin k) // X.card = r}) :
    c3_Q0 k r A S T = c3_Q0 k r A S T := rfl

lemma c27_perm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℂ) :
    (M.submatrix e.symm e.symm).permanent = M.permanent := by
  change (∑ σ : Equiv.Perm β, ∏ b, M (e.symm (σ b)) (e.symm b)) =
    ∑ σ : Equiv.Perm α, ∏ a, M (σ a) a
  refine Fintype.sum_equiv (Equiv.permCongr e.symm) _ _ ?_
  intro σ
  refine Fintype.prod_equiv e.symm _ _ ?_
  intro b
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.trans_apply, Equiv.apply_symm_apply]

lemma c27_fromBlocks_diag_perm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Matrix α α ℂ) (Q : Matrix β β ℂ) :
    (Matrix.fromBlocks P 0 0 Q).permanent = P.permanent * Q.permanent := by
  change (∑ σ : Equiv.Perm (α ⊕ β), ∏ x, Matrix.fromBlocks P 0 0 Q (σ x) x) =
    (∑ σ : Equiv.Perm α, ∏ a, P (σ a) a) * (∑ τ : Equiv.Perm β, ∏ b, Q (τ b) b)
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => Equiv.sumCongr p.1 p.2) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro ⟨σ₁, τ₁⟩ _ _ ⟨σ₂, τ₂⟩ _ _ h
    ext a
    · have := congrArg (fun f => f (Sum.inl a)) h
      simpa using this
    · have := congrArg (fun f => f (Sum.inr a)) h
      simpa using this
  · intro σ _ hσ
    have hL : ∀ a : α, ∃ a' : α, σ (Sum.inl a) = Sum.inl a' := by
      intro a
      cases h : σ (Sum.inl a) with
      | inl a' => exact ⟨a', rfl⟩
      | inr b =>
        exfalso; apply hσ
        exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) (by simp [h])
    have hR : ∀ b : β, ∃ b' : β, σ (Sum.inr b) = Sum.inr b' := by
      intro b
      cases h : σ (Sum.inr b) with
      | inr b' => exact ⟨b', rfl⟩
      | inl a =>
        exfalso; apply hσ
        exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr b)) (by simp [h])
    have hLs : ∀ a' : α, ∃ a : α, σ.symm (Sum.inl a') = Sum.inl a := by
      intro a'
      cases h : σ.symm (Sum.inl a') with
      | inl a => exact ⟨a, rfl⟩
      | inr b =>
        obtain ⟨b', hb'⟩ := hR b
        have : Sum.inl a' = Sum.inr b' := by
          calc Sum.inl a' = σ (σ.symm (Sum.inl a')) := (σ.apply_symm_apply _).symm
            _ = σ (Sum.inr b) := by rw [h]
            _ = Sum.inr b' := hb'
        cases this
    have hRs : ∀ b' : β, ∃ b : β, σ.symm (Sum.inr b') = Sum.inr b := by
      intro b'
      cases h : σ.symm (Sum.inr b') with
      | inr b => exact ⟨b, rfl⟩
      | inl a =>
        obtain ⟨a', ha'⟩ := hL a
        have : Sum.inr b' = Sum.inl a' := by
          calc Sum.inr b' = σ (σ.symm (Sum.inr b')) := (σ.apply_symm_apply _).symm
            _ = σ (Sum.inl a) := by rw [h]
            _ = Sum.inl a' := ha'
        cases this
    let e₁ : Equiv.Perm α :=
      { toFun := fun a => (hL a).choose
        invFun := fun a' => (hLs a').choose
        left_inv := fun a => Sum.inl.inj (by
          rw [← (hLs (hL a).choose).choose_spec, ← (hL a).choose_spec, σ.symm_apply_apply])
        right_inv := fun a' => Sum.inl.inj (by
          rw [← (hL (hLs a').choose).choose_spec, ← (hLs a').choose_spec, σ.apply_symm_apply]) }
    let e₂ : Equiv.Perm β :=
      { toFun := fun b => (hR b).choose
        invFun := fun b' => (hRs b').choose
        left_inv := fun b => Sum.inr.inj (by
          rw [← (hRs (hR b).choose).choose_spec, ← (hR b).choose_spec, σ.symm_apply_apply])
        right_inv := fun b' => Sum.inr.inj (by
          rw [← (hR (hRs b').choose).choose_spec, ← (hRs b').choose_spec, σ.apply_symm_apply]) }
    refine ⟨(e₁, e₂), Finset.mem_univ _, ?_, ?_⟩
    · intro hz; apply hσ
      have heq : Equiv.sumCongr e₁ e₂ = σ := by
        ext x; cases x with
        | inl a => exact ((hL a).choose_spec).symm
        | inr b => exact ((hR b).choose_spec).symm
      rw [← heq, Fintype.prod_sum_type]; simpa using hz
    · ext x; cases x with
      | inl a => exact ((hL a).choose_spec).symm
      | inr b => exact ((hR b).choose_spec).symm
  · intro ⟨σ₁, σ₂⟩ _ _
    rw [Fintype.prod_sum_type]; simp

lemma c27_check_c3_alt (k r : ℕ) (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (S T : {X : Finset (Fin k) // X.card = r}) :
    (c3_Q0 k r A S T = c3_subPerm (FullOldProblems.matrixBlock A 0 0) T.1ᶜ S.1ᶜ) ∧
    (c3_Q1 k r A S T = c3_subPerm (FullOldProblems.matrixBlock A 1 1) T.1ᶜ S.1ᶜ) ∧
    (c3_Z k r A S T = c3_subPerm (FullOldProblems.matrixBlock A 0 1) S.1 T.1) := by
  exact ⟨rfl, rfl, rfl⟩

lemma c29_subPerm_zero_row {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (U V : Finset (Fin k))
    (h : ∃ a ∈ U, ∀ b ∈ V, M a b = 0) : c3_subPerm M U V = 0 := by
  rcases h with ⟨a, ha, hzero⟩
  unfold c3_subPerm
  refine Finset.sum_eq_zero fun e _ => ?_
  refine Finset.prod_eq_zero (Finset.mem_univ (e.symm ⟨a, ha⟩)) ?_
  simp only [Equiv.apply_symm_apply]
  exact hzero (e.symm ⟨a, ha⟩).1 (e.symm ⟨a, ha⟩).2

lemma c29_subPerm_zero_col {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (U V : Finset (Fin k))
    (h : ∃ b ∈ V, ∀ a ∈ U, M a b = 0) : c3_subPerm M U V = 0 := by
  rcases h with ⟨b, hb, hzero⟩
  unfold c3_subPerm
  refine Finset.sum_eq_zero fun e _ => ?_
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨b, hb⟩) ?_
  exact hzero (e ⟨b, hb⟩).1 (e ⟨b, hb⟩).2

lemma c29_subPerm_eq_perm_equiv {k r : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (U V : Finset (Fin k))
    (eU : Fin r ≃ U) (eV : Fin r ≃ V) :
    c3_subPerm M U V = (Matrix.of fun i j : Fin r => M (eU i).1 (eV j).1).permanent := by
  rw [c27_probe_perm]
  unfold c3_subPerm
  let Φ : Equiv.Perm (Fin r) ≃ (V ≃ U) :=
    { toFun := fun σ => eV.symm.trans (σ.trans eU)
      invFun := fun e => eV.trans (e.trans eU.symm)
      left_inv := fun σ => by ext i; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      right_inv := fun e => by ext b; simp only [Equiv.trans_apply, Equiv.apply_symm_apply] }
  symm
  refine Fintype.sum_equiv Φ _ _ fun σ => ?_
  refine Fintype.prod_equiv eV _ _ fun j => ?_
  change M (eU (σ j)).1 (eV j).1 = M (eU (σ (eV.symm (eV j)))).1 (eV j).1
  rw [Equiv.symm_apply_apply]

lemma c29_padEquiv_symm_fin2k (k : ℕ) (a : Fin k) :
    (c27_padEquiv k).symm (0, c27_fin2kEquiv k (Sum.inl a)) = Sum.inl (0, a) ∧
    (c27_padEquiv k).symm (0, c27_fin2kEquiv k (Sum.inr a)) = Sum.inl (2, a) ∧
    (c27_padEquiv k).symm (1, c27_fin2kEquiv k (Sum.inl a)) = Sum.inl (1, a) ∧
    (c27_padEquiv k).symm (1, c27_fin2kEquiv k (Sum.inr a)) = Sum.inr a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (c27_padEquiv k).symm_apply_eq.mpr
    rfl
  · apply (c27_padEquiv k).symm_apply_eq.mpr
    rfl
  · apply (c27_padEquiv k).symm_apply_eq.mpr
    rfl
  · apply (c27_padEquiv k).symm_apply_eq.mpr
    rfl

lemma c29_padTridiag_perm (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ) :
    (c27_padTridiag k A).permanent = A.permanent := by
  unfold c27_padTridiag
  rw [c27_perm_submatrix_equiv, c27_fromBlocks_diag_perm, c11_perm_one, mul_one]

lemma c29_padTridiag_block00 (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ)
    (h02 : ∀ a b : Fin k, A (0, a) (2, b) = 0) (h20 : ∀ a b : Fin k, A (2, a) (0, b) = 0) :
    (FullOldProblems.matrixBlock (c27_padTridiag k A) 0 0).submatrix
      (c27_fin2kEquiv k) (c27_fin2kEquiv k) =
    Matrix.fromBlocks (FullOldProblems.matrixBlock A 0 0) 0 0 (FullOldProblems.matrixBlock A 2 2) := by
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, c27_padTridiag,
        (c29_padEquiv_symm_fin2k k a).1, (c29_padEquiv_symm_fin2k k b).1,
        Matrix.fromBlocks_apply₁₁]
    | inr b =>
      simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, c27_padTridiag,
        (c29_padEquiv_symm_fin2k k a).1, (c29_padEquiv_symm_fin2k k b).2.1,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact h02 a b
  | inr a =>
    cases y with
    | inl b =>
      simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, c27_padTridiag,
        (c29_padEquiv_symm_fin2k k a).2.1, (c29_padEquiv_symm_fin2k k b).1,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact h20 a b
    | inr b =>
      simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, c27_padTridiag,
        (c29_padEquiv_symm_fin2k k a).2.1, (c29_padEquiv_symm_fin2k k b).2.1,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

lemma c29_padTridiag_block11 (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ) :
    (FullOldProblems.matrixBlock (c27_padTridiag k A) 1 1).submatrix
      (c27_fin2kEquiv k) (c27_fin2kEquiv k) =
    Matrix.fromBlocks (FullOldProblems.matrixBlock A 1 1) 0 0 (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, c27_padTridiag,
        (c29_padEquiv_symm_fin2k k a).2.2.1, (c29_padEquiv_symm_fin2k k b).2.2.1,
        Matrix.fromBlocks_apply₁₁]
    | inr b =>
      simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, c27_padTridiag,
        (c29_padEquiv_symm_fin2k k a).2.2.1, (c29_padEquiv_symm_fin2k k b).2.2.2,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  | inr a =>
    cases y with
    | inl b =>
      simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, c27_padTridiag,
        (c29_padEquiv_symm_fin2k k a).2.2.2, (c29_padEquiv_symm_fin2k k b).2.2.1,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    | inr b =>
      simp only [Matrix.submatrix_apply, FullOldProblems.matrixBlock, c27_padTridiag,
        (c29_padEquiv_symm_fin2k k a).2.2.2, (c29_padEquiv_symm_fin2k k b).2.2.2,
        Matrix.fromBlocks_apply₂₂]

lemma c29_padTridiag_block01_entries (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ) :
    (∀ a b : Fin k, FullOldProblems.matrixBlock (c27_padTridiag k A) 0 1
        (c27_fin2kEquiv k (Sum.inl a)) (c27_fin2kEquiv k (Sum.inl b)) = A (0, a) (1, b)) ∧
    (∀ a b : Fin k, FullOldProblems.matrixBlock (c27_padTridiag k A) 0 1
        (c27_fin2kEquiv k (Sum.inr a)) (c27_fin2kEquiv k (Sum.inl b)) = A (2, a) (1, b)) ∧
    (∀ x : Fin (2 * k), ∀ b : Fin k, FullOldProblems.matrixBlock (c27_padTridiag k A) 0 1
        x (c27_fin2kEquiv k (Sum.inr b)) = 0) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun x b => ?_⟩
  · simp only [FullOldProblems.matrixBlock, c27_padTridiag, Matrix.submatrix_apply,
      (c29_padEquiv_symm_fin2k k a).1, (c29_padEquiv_symm_fin2k k b).2.2.1,
      Matrix.fromBlocks_apply₁₁]
  · simp only [FullOldProblems.matrixBlock, c27_padTridiag, Matrix.submatrix_apply,
      (c29_padEquiv_symm_fin2k k a).2.1, (c29_padEquiv_symm_fin2k k b).2.2.1,
      Matrix.fromBlocks_apply₁₁]
  · obtain ⟨y, rfl⟩ := (c27_fin2kEquiv k).surjective x
    cases y with
    | inl a =>
      simp only [FullOldProblems.matrixBlock, c27_padTridiag, Matrix.submatrix_apply,
        (c29_padEquiv_symm_fin2k k a).1, (c29_padEquiv_symm_fin2k k b).2.2.2,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    | inr a =>
      simp only [FullOldProblems.matrixBlock, c27_padTridiag, Matrix.submatrix_apply,
        (c29_padEquiv_symm_fin2k k a).2.1, (c29_padEquiv_symm_fin2k k b).2.2.2,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

lemma c29_padTridiag_block00_perm (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ)
    (h02 : ∀ a b : Fin k, A (0, a) (2, b) = 0) (h20 : ∀ a b : Fin k, A (2, a) (0, b) = 0) :
    (FullOldProblems.matrixBlock (c27_padTridiag k A) 0 0).permanent =
    (FullOldProblems.matrixBlock A 0 0).permanent * (FullOldProblems.matrixBlock A 2 2).permanent := by
  rw [← c10_perm_submatrix_equiv (c27_fin2kEquiv k), c29_padTridiag_block00 k A h02 h20,
    c27_fromBlocks_diag_perm]

lemma c29_padTridiag_block11_perm (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ) :
    (FullOldProblems.matrixBlock (c27_padTridiag k A) 1 1).permanent =
    (FullOldProblems.matrixBlock A 1 1).permanent := by
  rw [← c10_perm_submatrix_equiv (c27_fin2kEquiv k), c29_padTridiag_block11 k A,
    c27_fromBlocks_diag_perm, c11_perm_one, mul_one]

lemma c32_fromBlocks_zero_quad {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix α α ℂ) (N : Matrix β β ℂ) (v : α ⊕ β → ℂ) :
    star v ⬝ᵥ (Matrix.fromBlocks M 0 0 N).mulVec v =
      star (v ∘ Sum.inl) ⬝ᵥ M.mulVec (v ∘ Sum.inl) +
      star (v ∘ Sum.inr) ⬝ᵥ N.mulVec (v ∘ Sum.inr) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
    Function.comp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]

lemma c32_one_posSemidef {α : Type*} [Fintype α] [DecidableEq α] :
    @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (1 : Matrix α α ℂ) := by
  rw [@Matrix.posSemidef_iff_dotProduct_mulVec α ℂ _ Complex.partialOrder _ _]
  refine ⟨Matrix.isHermitian_one, fun v => ?_⟩
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.le_def, Complex.zero_re, Complex.zero_im,
    Complex.re_sum, Complex.im_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_nonneg fun i _ => sq_nonneg _, (Finset.sum_const_zero).symm⟩

lemma c32_one_posDef {α : Type*} [Fintype α] [DecidableEq α] :
    @Matrix.PosDef _ _ _ Complex.partialOrder _ (1 : Matrix α α ℂ) := by
  rw [@Matrix.posDef_iff_dotProduct_mulVec α ℂ _ Complex.partialOrder _ _]
  refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
  rw [Matrix.one_mulVec]
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  simp only [dotProduct, Pi.star_apply, Complex.lt_def, Complex.zero_re, Complex.zero_im,
    Complex.re_sum, Complex.im_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩,
    (Finset.sum_const_zero).symm⟩

lemma c32_padTridiag_posSemidef (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (c27_padTridiag k A) := by
  have hfb := c11_fromBlocks_zero_posSemidef A (1 : Matrix (Fin k) (Fin k) ℂ) hA c32_one_posSemidef
  exact c11_posSemidef_submatrix_equiv (c27_padEquiv k).symm _ hfb

lemma c32_posDef_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ)
    (hM : @Matrix.PosDef _ _ _ Complex.partialOrder _ M) :
    @Matrix.PosDef _ _ _ Complex.partialOrder _ (M.submatrix e e) :=
  @Matrix.PosDef.submatrix α β ℂ _ Complex.partialOrder _ M hM e e.injective

lemma c33_fromBlocks_zero_posDef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α α ℂ) (N : Matrix β β ℂ)
    (hM : @Matrix.PosDef _ _ _ Complex.partialOrder _ M)
    (hN : @Matrix.PosDef _ _ _ Complex.partialOrder _ N) :
    @Matrix.PosDef _ _ _ Complex.partialOrder _ (Matrix.fromBlocks M 0 0 N) := by
  rw [@Matrix.posDef_iff_dotProduct_mulVec _ _ _ Complex.partialOrder _] at hM hN ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    cases i <;> cases j
    · simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁] using
        congrFun (congrFun hM.1 _) _
    · simp [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    · simp [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    · simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂] using
        congrFun (congrFun hN.1 _) _
  · intro v hv
    rw [c32_fromBlocks_zero_quad]
    have hM_ge : (0 : ℝ) ≤ (star (v ∘ Sum.inl) ⬝ᵥ M.mulVec (v ∘ Sum.inl)).re ∧
        (0 : ℝ) = (star (v ∘ Sum.inl) ⬝ᵥ M.mulVec (v ∘ Sum.inl)).im := by
      by_cases h1 : v ∘ Sum.inl = 0
      · simp [h1]
      · have h := hM.2 h1
        rw [Complex.lt_def] at h
        simp only [Complex.zero_re, Complex.zero_im] at h
        exact ⟨le_of_lt h.1, h.2⟩
    have hN_ge : (0 : ℝ) ≤ (star (v ∘ Sum.inr) ⬝ᵥ N.mulVec (v ∘ Sum.inr)).re ∧
        (0 : ℝ) = (star (v ∘ Sum.inr) ⬝ᵥ N.mulVec (v ∘ Sum.inr)).im := by
      by_cases h2 : v ∘ Sum.inr = 0
      · simp [h2]
      · have h := hN.2 h2
        rw [Complex.lt_def] at h
        simp only [Complex.zero_re, Complex.zero_im] at h
        exact ⟨le_of_lt h.1, h.2⟩
    rw [Complex.lt_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im]
    refine ⟨?_, ?_⟩
    · by_cases h1 : v ∘ Sum.inl = 0
      · have h2 : v ∘ Sum.inr ≠ 0 := by
          intro h2
          apply hv
          ext x
          cases x with
          | inl a => exact congrFun h1 a
          | inr b => exact congrFun h2 b
        have h := hN.2 h2
        rw [Complex.lt_def] at h
        simp only [Complex.zero_re] at h
        linarith [hM_ge.1, h.1]
      · have h := hM.2 h1
        rw [Complex.lt_def] at h
        simp only [Complex.zero_re] at h
        linarith [hN_ge.1, h.1]
    · linarith [hM_ge.2, hN_ge.2]

lemma c33_padTridiag_blocks_posDef (k : ℕ)
    (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (h02 : ∀ a b : Fin k, A (0, a) (2, b) = 0)
    (hdiag : ∀ i : Fin 3, @Matrix.PosDef _ _ _ Complex.partialOrder _
      (FullOldProblems.matrixBlock A i i)) :
    @Matrix.PosDef _ _ _ Complex.partialOrder _
      (FullOldProblems.matrixBlock (c27_padTridiag k A) 0 0) ∧
    @Matrix.PosDef _ _ _ Complex.partialOrder _
      (FullOldProblems.matrixBlock (c27_padTridiag k A) 1 1) := by
  have h20 : ∀ a b : Fin k, A (2, a) (0, b) = 0 := by
    intro a b
    have h := congrFun (congrFun hA.1 (2, a)) (0, b)
    simpa [Matrix.conjTranspose_apply, h02 b a] using h.symm
  refine ⟨?_, ?_⟩
  · have hsub : FullOldProblems.matrixBlock (c27_padTridiag k A) 0 0 =
        ((FullOldProblems.matrixBlock (c27_padTridiag k A) 0 0).submatrix
          (c27_fin2kEquiv k) (c27_fin2kEquiv k)).submatrix
          (c27_fin2kEquiv k).symm (c27_fin2kEquiv k).symm := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [hsub, c29_padTridiag_block00 k A h02 h20]
    exact c32_posDef_submatrix_equiv (c27_fin2kEquiv k).symm _
      (c33_fromBlocks_zero_posDef _ _ (hdiag 0) (hdiag 2))
  · have hsub : FullOldProblems.matrixBlock (c27_padTridiag k A) 1 1 =
        ((FullOldProblems.matrixBlock (c27_padTridiag k A) 1 1).submatrix
          (c27_fin2kEquiv k) (c27_fin2kEquiv k)).submatrix
          (c27_fin2kEquiv k).symm (c27_fin2kEquiv k).symm := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [hsub, c29_padTridiag_block11 k A]
    exact c32_posDef_submatrix_equiv (c27_fin2kEquiv k).symm _
      (c33_fromBlocks_zero_posDef _ _ (hdiag 1) c32_one_posDef)

lemma c33_subPerm_singleton {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    c3_subPerm M ({x} : Finset (Fin n)) ({y} : Finset (Fin n)) = M x y := by
  let eU : Fin 1 ≃ ({x} : Finset (Fin n)) :=
    { toFun := fun _ => ⟨x, Finset.mem_singleton_self x⟩
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun ⟨u, hu⟩ => Subtype.ext (Finset.mem_singleton.mp hu).symm }
  let eV : Fin 1 ≃ ({y} : Finset (Fin n)) :=
    { toFun := fun _ => ⟨y, Finset.mem_singleton_self y⟩
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun ⟨v, hv⟩ => Subtype.ext (Finset.mem_singleton.mp hv).symm }
  rw [c29_subPerm_eq_perm_equiv M {x} {y} eU eV, c27_probe_perm]
  rw [Fintype.sum_unique]
  simp [eU, eV]

lemma c33_padTridiag_stratum_one_rigidity (k : ℕ) (hk : 1 ≤ k)
    (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (h02 : ∀ a b : Fin k, A (0, a) (2, b) = 0)
    (hdiag : ∀ i : Fin 3, @Matrix.PosDef _ _ _ Complex.partialOrder _
      (FullOldProblems.matrixBlock A i i))
    (hS1 : (c2_crossStratum (2 * k) (c27_padTridiag k A) 1).re = 0) :
    (∀ a b : Fin k, A (0, a) (1, b) = 0) ∧ (∀ a b : Fin k, A (2, a) (1, b) = 0) := by
  have hP := c32_padTridiag_posSemidef k A hA
  have ⟨hP00, hP11⟩ := c33_padTridiag_blocks_posDef k A hA h02 hdiag
  have h2k : 1 ≤ 2 * k := by omega
  obtain ⟨c0, hc0, hB0⟩ := c9_Q0_lower_bound (2 * k) 1 h2k (c27_padTridiag k A) hP00
  obtain ⟨c1, hc1, hB1⟩ := c9_Q1_lower_bound (2 * k) 1 h2k (c27_padTridiag k A) hP11
  have hQ1 := c6_Q1_posSemidef (2 * k) 1 (c27_padTridiag k A) hP
  rw [c8_crossStratum_eq_trace (2 * k) 1 (c27_padTridiag k A) hP.1] at hS1
  have hZ0 := c9_trace_quad_eq_zero_imp_zero _ _ _ c0 c1 hc0 hc1 hQ1 hB0 hB1 hS1
  have hent := c29_padTridiag_block01_entries k A
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have h := hZ0
      ⟨{c27_fin2kEquiv k (Sum.inl a)}, Finset.card_singleton _⟩
      ⟨{c27_fin2kEquiv k (Sum.inl b)}, Finset.card_singleton _⟩
    rw [(c27_check_c3_alt (2 * k) 1 (c27_padTridiag k A) _ _).2.2,
      c33_subPerm_singleton, hent.1 a b] at h
    exact h
  · have h := hZ0
      ⟨{c27_fin2kEquiv k (Sum.inr a)}, Finset.card_singleton _⟩
      ⟨{c27_fin2kEquiv k (Sum.inl b)}, Finset.card_singleton _⟩
    rw [(c27_check_c3_alt (2 * k) 1 (c27_padTridiag k A) _ _).2.2,
      c33_subPerm_singleton, hent.2.1 a b] at h
    exact h

def c33_leftSet (k : ℕ) : {S : Finset (Fin (2 * k)) // S.card = k} :=
  ⟨Finset.univ.image (fun a : Fin k => c27_fin2kEquiv k (Sum.inl a)), by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_fin]
    · intro a b h
      exact Sum.inl.inj ((c27_fin2kEquiv k).injective h)⟩

def c33_rightSet (k : ℕ) : {S : Finset (Fin (2 * k)) // S.card = k} :=
  ⟨Finset.univ.image (fun a : Fin k => c27_fin2kEquiv k (Sum.inr a)), by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_fin]
    · intro a b h
      exact Sum.inr.inj ((c27_fin2kEquiv k).injective h)⟩

lemma c33_leftSet_compl (k : ℕ) :
    (c33_leftSet k).1ᶜ = (c33_rightSet k).1 ∧ (c33_rightSet k).1ᶜ = (c33_leftSet k).1 := by
  have h1 : (c33_leftSet k).1ᶜ = (c33_rightSet k).1 := by
    ext x
    obtain ⟨y, rfl⟩ := (c27_fin2kEquiv k).surjective x
    cases y with
    | inl a => simp [c33_leftSet, c33_rightSet]
    | inr b => simp [c33_leftSet, c33_rightSet]
  exact ⟨h1, by rw [← h1, compl_compl]⟩

lemma c33_leftSet_ne_rightSet (k : ℕ) (hk : 1 ≤ k) : c33_leftSet k ≠ c33_rightSet k := by
  intro h
  have hmem : c27_fin2kEquiv k (Sum.inl ⟨0, hk⟩) ∈ (c33_leftSet k).1 :=
    Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩
  rw [h] at hmem
  rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
  exact Sum.inr_ne_inl ((c27_fin2kEquiv k).injective hb)

lemma c33_padTridiag_Z_eq_zero_of_ne_left (k : ℕ)
    (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ)
    (S T : {X : Finset (Fin (2 * k)) // X.card = k}) (hT : T ≠ c33_leftSet k) :
    c3_Z (2 * k) k (c27_padTridiag k A) S T = 0 := by
  rw [(c27_check_c3_alt (2 * k) k (c27_padTridiag k A) S T).2.2]
  have hnot : ¬ T.1 ⊆ (c33_leftSet k).1 := fun hsub =>
    hT (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [T.2, (c33_leftSet k).2])))
  rw [Finset.not_subset] at hnot
  obtain ⟨x, hxT, hxL⟩ := hnot
  obtain ⟨y, rfl⟩ := (c27_fin2kEquiv k).surjective x
  cases y with
  | inl a =>
    exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩) hxL
  | inr b =>
    exact c29_subPerm_zero_col _ S.1 T.1
      ⟨c27_fin2kEquiv k (Sum.inr b), hxT, fun u _ =>
        (c29_padTridiag_block01_entries k A).2.2 u b⟩

lemma c33_padTridiag_Q0_offdiag_zero (k : ℕ)
    (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ)
    (h02 : ∀ a b : Fin k, A (0, a) (2, b) = 0)
    (h20 : ∀ a b : Fin k, A (2, a) (0, b) = 0)
    (S T : {X : Finset (Fin (2 * k)) // X.card = k}) :
    (S = c33_leftSet k → T ≠ c33_leftSet k → c3_Q0 (2 * k) k (c27_padTridiag k A) S T = 0) ∧
    (T = c33_leftSet k → S ≠ c33_leftSet k → c3_Q0 (2 * k) k (c27_padTridiag k A) S T = 0) ∧
    (S = c33_rightSet k → T ≠ c33_rightSet k → c3_Q0 (2 * k) k (c27_padTridiag k A) S T = 0) ∧
    (T = c33_rightSet k → S ≠ c33_rightSet k → c3_Q0 (2 * k) k (c27_padTridiag k A) S T = 0) := by
  have hB00 := c29_padTridiag_block00 k A h02 h20
  have hLR : ∀ a b : Fin k, FullOldProblems.matrixBlock (c27_padTridiag k A) 0 0
      (c27_fin2kEquiv k (Sum.inl a)) (c27_fin2kEquiv k (Sum.inr b)) = 0 := fun a b => by
    have h := congrFun (congrFun hB00 (Sum.inl a)) (Sum.inr b)
    simpa [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂] using h
  have hRL : ∀ a b : Fin k, FullOldProblems.matrixBlock (c27_padTridiag k A) 0 0
      (c27_fin2kEquiv k (Sum.inr a)) (c27_fin2kEquiv k (Sum.inl b)) = 0 := fun a b => by
    have h := congrFun (congrFun hB00 (Sum.inr a)) (Sum.inl b)
    simpa [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁] using h
  have hcompl_card : ∀ U : {X : Finset (Fin (2 * k)) // X.card = k}, U.1ᶜ.card = k := fun U => by
    rw [Finset.card_compl, Fintype.card_fin, U.2]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hS hT
    rw [(c27_check_c3_alt (2 * k) k (c27_padTridiag k A) S T).1, hS, (c33_leftSet_compl k).1]
    have hnot : ¬ T.1ᶜ ⊆ (c33_rightSet k).1 := fun hsub => by
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcompl_card T, (c33_rightSet k).2])
      apply hT; apply Subtype.ext
      rw [← compl_compl T.1, heq, (c33_leftSet_compl k).2]
    obtain ⟨x, hxT, hxR⟩ := Finset.not_subset.mp hnot
    obtain ⟨y, rfl⟩ := (c27_fin2kEquiv k).surjective x
    cases y with
    | inr a => exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩) hxR
    | inl a =>
      refine c29_subPerm_zero_row _ T.1ᶜ (c33_rightSet k).1 ⟨_, hxT, fun z hz => ?_⟩
      rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
      exact hLR a b
  · intro hT hS
    rw [(c27_check_c3_alt (2 * k) k (c27_padTridiag k A) S T).1, hT, (c33_leftSet_compl k).1]
    have hnot : ¬ S.1ᶜ ⊆ (c33_rightSet k).1 := fun hsub => by
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcompl_card S, (c33_rightSet k).2])
      apply hS; apply Subtype.ext
      rw [← compl_compl S.1, heq, (c33_leftSet_compl k).2]
    obtain ⟨x, hxS, hxR⟩ := Finset.not_subset.mp hnot
    obtain ⟨y, rfl⟩ := (c27_fin2kEquiv k).surjective x
    cases y with
    | inr b => exact absurd (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩) hxR
    | inl b =>
      refine c29_subPerm_zero_col _ (c33_rightSet k).1 S.1ᶜ ⟨_, hxS, fun z hz => ?_⟩
      rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
      exact hRL a b
  · intro hS hT
    rw [(c27_check_c3_alt (2 * k) k (c27_padTridiag k A) S T).1, hS, (c33_leftSet_compl k).2]
    have hnot : ¬ T.1ᶜ ⊆ (c33_leftSet k).1 := fun hsub => by
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcompl_card T, (c33_leftSet k).2])
      apply hT; apply Subtype.ext
      rw [← compl_compl T.1, heq, (c33_leftSet_compl k).1]
    obtain ⟨x, hxT, hxL⟩ := Finset.not_subset.mp hnot
    obtain ⟨y, rfl⟩ := (c27_fin2kEquiv k).surjective x
    cases y with
    | inl a => exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩) hxL
    | inr a =>
      refine c29_subPerm_zero_row _ T.1ᶜ (c33_leftSet k).1 ⟨_, hxT, fun z hz => ?_⟩
      rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
      exact hRL a b
  · intro hT hS
    rw [(c27_check_c3_alt (2 * k) k (c27_padTridiag k A) S T).1, hT, (c33_leftSet_compl k).2]
    have hnot : ¬ S.1ᶜ ⊆ (c33_leftSet k).1 := fun hsub => by
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcompl_card S, (c33_leftSet k).2])
      apply hS; apply Subtype.ext
      rw [← compl_compl S.1, heq, (c33_leftSet_compl k).1]
    obtain ⟨x, hxS, hxL⟩ := Finset.not_subset.mp hnot
    obtain ⟨y, rfl⟩ := (c27_fin2kEquiv k).surjective x
    cases y with
    | inl b => exact absurd (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩) hxL
    | inr b =>
      refine c29_subPerm_zero_col _ (c33_leftSet k).1 S.1ᶜ ⟨_, hxS, fun z hz => ?_⟩
      rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
      exact hLR a b

lemma c34_perm_conjTranspose {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    M.conjTranspose.permanent = star M.permanent := by
  simp only [Matrix.permanent, Matrix.conjTranspose_apply, star_sum, star_prod]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ => ?_
  exact Fintype.prod_equiv σ _ _ fun i => by simp

def c35_leftEquiv (k : ℕ) : Fin k ≃ (c33_leftSet k).1 where
  toFun a := ⟨c27_fin2kEquiv k (Sum.inl a), Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  invFun x := ⟨x.1.1, by
    rcases Finset.mem_image.mp x.2 with ⟨a, _, ha⟩
    have hval : (c27_fin2kEquiv k (Sum.inl a)).1 = x.1.1 := congrArg Fin.val ha
    change a.1 = x.1.1 at hval
    omega⟩
  left_inv a := by
    ext
    rfl
  right_inv x := by
    ext
    rfl

def c35_rightEquiv (k : ℕ) : Fin k ≃ (c33_rightSet k).1 where
  toFun a := ⟨c27_fin2kEquiv k (Sum.inr a), Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  invFun x := ⟨x.1.1 - k, by
    rcases Finset.mem_image.mp x.2 with ⟨a, _, ha⟩
    have hval : (c27_fin2kEquiv k (Sum.inr a)).1 = x.1.1 := congrArg Fin.val ha
    change k + a.1 = x.1.1 at hval
    omega⟩
  left_inv a := by
    ext
    change (k + a.1) - k = a.1
    omega
  right_inv x := by
    ext
    rcases Finset.mem_image.mp x.2 with ⟨a, _, ha⟩
    have hval : (c27_fin2kEquiv k (Sum.inr a)).1 = x.1.1 := congrArg Fin.val ha
    change k + a.1 = x.1.1 at hval
    change k + (x.1.1 - k) = x.1.1
    omega

lemma c35_padTridiag_eval_Q_Z (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ) :
    c3_Q1 (2 * k) k (c27_padTridiag k A) (c33_leftSet k) (c33_leftSet k) = 1 ∧
    c3_Q0 (2 * k) k (c27_padTridiag k A) (c33_leftSet k) (c33_leftSet k) = (FullOldProblems.matrixBlock A 2 2).permanent ∧
    c3_Q0 (2 * k) k (c27_padTridiag k A) (c33_rightSet k) (c33_rightSet k) = (FullOldProblems.matrixBlock A 0 0).permanent ∧
    c3_Z (2 * k) k (c27_padTridiag k A) (c33_leftSet k) (c33_leftSet k) = (FullOldProblems.matrixBlock A 0 1).permanent ∧
    c3_Z (2 * k) k (c27_padTridiag k A) (c33_rightSet k) (c33_leftSet k) = (FullOldProblems.matrixBlock A 2 1).permanent := by
  have hcompl := c33_leftSet_compl k
  have hb11 := c29_padTridiag_block11 k A
  have hb01 := c29_padTridiag_block01_entries k A
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change c3_subPerm (FullOldProblems.matrixBlock (c27_padTridiag k A) 1 1)
      (c33_leftSet k).1ᶜ (c33_leftSet k).1ᶜ = 1
    rw [hcompl.1, c29_subPerm_eq_perm_equiv _ _ _ (c35_rightEquiv k) (c35_rightEquiv k)]
    have hM : (Matrix.of fun i j => FullOldProblems.matrixBlock (c27_padTridiag k A) 1 1
        ((c35_rightEquiv k i).1) ((c35_rightEquiv k j).1)) = (1 : Matrix (Fin k) (Fin k) ℂ) := by
      ext i j
      have h := congrFun (congrFun hb11 (Sum.inr i)) (Sum.inr j)
      simpa [c35_rightEquiv] using h
    rw [hM, c11_perm_one]
  · change c3_subPerm (FullOldProblems.matrixBlock (c27_padTridiag k A) 0 0)
      (c33_leftSet k).1ᶜ (c33_leftSet k).1ᶜ = (FullOldProblems.matrixBlock A 2 2).permanent
    rw [hcompl.1, c29_subPerm_eq_perm_equiv _ _ _ (c35_rightEquiv k) (c35_rightEquiv k)]
    congr 1
    ext i j
    simp only [Matrix.of_apply, c35_rightEquiv, Equiv.coe_fn_mk, FullOldProblems.matrixBlock,
      c27_padTridiag, Matrix.submatrix_apply, (c29_padEquiv_symm_fin2k k i).2.1,
      (c29_padEquiv_symm_fin2k k j).2.1, Matrix.fromBlocks_apply₁₁]
  · change c3_subPerm (FullOldProblems.matrixBlock (c27_padTridiag k A) 0 0)
      (c33_rightSet k).1ᶜ (c33_rightSet k).1ᶜ = (FullOldProblems.matrixBlock A 0 0).permanent
    rw [hcompl.2, c29_subPerm_eq_perm_equiv _ _ _ (c35_leftEquiv k) (c35_leftEquiv k)]
    congr 1
    ext i j
    simp only [Matrix.of_apply, c35_leftEquiv, Equiv.coe_fn_mk, FullOldProblems.matrixBlock,
      c27_padTridiag, Matrix.submatrix_apply, (c29_padEquiv_symm_fin2k k i).1,
      (c29_padEquiv_symm_fin2k k j).1, Matrix.fromBlocks_apply₁₁]
  · change c3_subPerm (FullOldProblems.matrixBlock (c27_padTridiag k A) 0 1)
      (c33_leftSet k).1 (c33_leftSet k).1 = (FullOldProblems.matrixBlock A 0 1).permanent
    rw [c29_subPerm_eq_perm_equiv _ _ _ (c35_leftEquiv k) (c35_leftEquiv k)]
    congr 1
    ext i j
    simpa [c35_leftEquiv, FullOldProblems.matrixBlock] using hb01.1 i j
  · change c3_subPerm (FullOldProblems.matrixBlock (c27_padTridiag k A) 0 1)
      (c33_rightSet k).1 (c33_leftSet k).1 = (FullOldProblems.matrixBlock A 2 1).permanent
    rw [c29_subPerm_eq_perm_equiv _ _ _ (c35_rightEquiv k) (c35_leftEquiv k)]
    congr 1
    ext i j
    simpa [c35_rightEquiv, c35_leftEquiv, FullOldProblems.matrixBlock] using hb01.2.1 i j

lemma c35_test_psd_sig (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A) :
    @Matrix.PosSemidef _ _ _ Complex.partialOrder _ (c27_padTridiag k A) :=
  c32_padTridiag_posSemidef k A hA

lemma c35_test_q0_quad (k : ℕ) (A : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ)
    (hA : @Matrix.PosSemidef _ _ _ Complex.partialOrder _ A)
    (v : {X : Finset (Fin (2 * k)) // X.card = k} → ℂ) :
    0 ≤ (star v ⬝ᵥ (c3_Q0 (2 * k) k (c27_padTridiag k A)).mulVec v).re ∧
    (star v ⬝ᵥ (c3_Q0 (2 * k) k (c27_padTridiag k A)).mulVec v).im = 0 := by
  have hP := c32_padTridiag_posSemidef k A hA
  have hQ0 := c6_Q0_posSemidef (2 * k) k (c27_padTridiag k A) hP
  have hnn := @Matrix.PosSemidef.dotProduct_mulVec_nonneg _ _ _ Complex.partialOrder _ _ _ hQ0 v
  have hle := @Complex.le_def _ _ |>.mp hnn
  exact ⟨hle.1, hle.2.symm⟩
