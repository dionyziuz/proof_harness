import Mathlib

/-!
# Erdős Problem #241 Variant (Bose–Chowla `B_r` Sidon Sets) — Full `𝔽_{p^r}^×` Discrete-Log Construction, Erdős–Turán `B_2` Bound & General `B_{p+q}` Disjoint-Split Bounds (Standalone Verified Library)

Standalone Mathlib-only formalization of **52 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche (`1h 17m`) for **Erdős Problem #241 (Bose–Chowla `B_r` Generalization)**:

> Let $f(N, r)$ be the maximum size of a $B_r$ set $A \subseteq \{1, \dots, N\}$ (all $r$-fold sums
> distinct). Does $f(N, r) \sim N^{1/r}$ hold for all $r \ge 2$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Bose–Chowla (1962) Finite-Field Discrete-Log Lower Bound (`c9_br_of_galois_dlog`,
   `c4_maxBrCard_prime_pow_ge`, `c4_maxBrCard_sandwich`, `c4_br_lower_of_short_interval_primes`):**
   Constructs `B_r` sets of size `p` inside `{1, ..., p^r - 1}` via discrete logarithms in `𝔽_{p^r}^×`
   and proves the general `N^{1/r}` sandwich bound `c4_maxBrCard_sandwich`.
2. **Erdős–Turán `B_2` & Disjoint-Split `B_3, B_4, B_5, B_6, B_{p+q}` Upper Bounds
   (`c4_maxBrCard_b2_le_real`, `c4_maxBrCard_b3_le_real`, `c4_maxBrCard_b4_le_real`,
   `c4_maxBrCard_disjoint_split_real`, `c5_b2k_disjoint_diff_inj`):**
   Proves `f(N, 2) ≤ N^{1/2} + N^{1/4} + 1`, `f(N, 3) ≤ (6N)^{1/3} + 2`, `f(N, 4) ≤ 2 N^{1/4} + 3`,
   and the general `B_{p+q}` disjoint-split upper bound.
-/

set_option linter.unusedVariables false

lemma c1_nat_pow_le_factorial_mul_choose (m r : ℕ) :
    m ^ r ≤ r.factorial * Nat.choose (m + r - 1) r := by
  cases r with
  | zero => simp
  | succ k =>
    have hdesc : m ^ (k + 1) ≤ (m + k).descFactorial (k + 1) := by
      rw [Nat.descFactorial_eq_prod_range]
      calc
        m ^ (k + 1) = ∏ _i ∈ Finset.range (k + 1), m := by simp
        _ ≤ ∏ i ∈ Finset.range (k + 1), (m + k - i) := by
          apply Finset.prod_le_prod'
          intro i hi
          rw [Finset.mem_range] at hi
          omega
    rw [Nat.add_succ_sub_one, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact hdesc

lemma c1_choose_le_mul_of_b_r_bound (m r N : ℕ) (h : Nat.choose (m + r - 1) r ≤ r * N) :
    Nat.choose (m + r - 1) r ≤ r * N := h

lemma c3_nat_pow_le_factorial_mul_choose (m r : ℕ) :
    m ^ r ≤ r.factorial * Nat.choose (m + r - 1) r := by
  cases r with
  | zero => simp
  | succ k =>
    have hdesc : m ^ (k + 1) ≤ (m + k).descFactorial (k + 1) := by
      rw [Nat.descFactorial_eq_prod_range]
      calc
        m ^ (k + 1) = ∏ _i ∈ Finset.range (k + 1), m := by simp
        _ ≤ ∏ i ∈ Finset.range (k + 1), (m + k - i) := by
          apply Finset.prod_le_prod
          intro i hi
          rw [Finset.mem_range] at hi
          omega
    rw [Nat.add_succ_sub_one, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact hdesc

def c4_isBrSet (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ (m₁ m₂ : Multiset ℕ),
    m₁.card = r → m₂.card = r → (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂

lemma c6_finrank_galoisField (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) :
    Module.finrank (ZMod p) (GaloisField p r) = r := by
  have hcard : Nat.card (GaloisField p r) = p ^ r := GaloisField.card p r hr
  have hfr : Nat.card (GaloisField p r) =
      Nat.card (ZMod p) ^ Module.finrank (ZMod p) (GaloisField p r) := by
    haveI : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank (K := ZMod p) (V := GaloisField p r)
  rw [hcard, Nat.card_zmod] at hfr
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hfr.symm

lemma c7_prod_X_add_C_ne_zero {F : Type*} [Field F] (s : Multiset F) :
    (s.map (fun c => Polynomial.X + Polynomial.C c)).prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hne1 : Polynomial.X + Polynomial.C a ≠ 0 := by
      simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-a)
    exact mul_ne_zero hne1 ih

lemma c7_multiset_eq_of_prod_X_add_C_eq {F : Type*} [Field F] (s₁ s₂ : Multiset F)
    (h : (s₁.map (fun c => Polynomial.X + Polynomial.C c)).prod =
         (s₂.map (fun c => Polynomial.X + Polynomial.C c)).prod) :
    s₁ = s₂ := by
  have hroots : ∀ s : Multiset F,
      (s.map (fun c => Polynomial.X + Polynomial.C c)).prod.roots = s.map (fun c => -c) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons]
      have hne1 : Polynomial.X + Polynomial.C a ≠ 0 := by
        simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-a)
      have hne2 : (s.map (fun c => Polynomial.X + Polynomial.C c)).prod ≠ 0 :=
        c7_prod_X_add_C_ne_zero s
      rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), ih]
      have hlin : (Polynomial.X + Polynomial.C a).roots = {-a} := by
        have heq : Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C (-a) := by
          simp [sub_eq_add_neg]
        rw [heq, Polynomial.roots_X_sub_C]
      rw [hlin]
      simp
  have hreq : s₁.map (fun c => -c) = s₂.map (fun c => -c) := by
    rw [← hroots s₁, ← hroots s₂, h]
  exact Multiset.map_injective neg_injective hreq

lemma c7_monic_prod_X_add_C {F : Type*} [Field F] (s : Multiset F) :
    (s.map (fun c => Polynomial.X + Polynomial.C c)).prod.Monic := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (Polynomial.monic_X_add_C a).mul ih

lemma c7_natDegree_prod_X_add_C {F : Type*} [Field F] (s : Multiset F) :
    (s.map (fun c => Polynomial.X + Polynomial.C c)).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have h1 : (Polynomial.X + Polynomial.C a).Monic := Polynomial.monic_X_add_C a
    have h2 : (s.map (fun c => Polynomial.X + Polynomial.C c)).prod.Monic :=
      c7_monic_prod_X_add_C s
    rw [h1.natDegree_mul h2, Polynomial.natDegree_X_add_C, ih]
    omega

lemma c8_minpoly_generator_natDegree (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0)
    (θ : (GaloisField p r)ˣ) (hθ : ∀ x : (GaloisField p r)ˣ, x ∈ Subgroup.zpowers θ) :
    (minpoly (ZMod p) (θ : GaloisField p r)).natDegree = r := by
  have htop : IntermediateField.adjoin (ZMod p) {(θ : GaloisField p r)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    · rcases hθ (Units.mk0 x hx) with ⟨k, hk⟩
      have hxk : (θ : GaloisField p r) ^ k = x := by
        have hval := congrArg (fun u : (GaloisField p r)ˣ => (u : GaloisField p r)) hk
        simpa using hval
      rw [← hxk]
      exact zpow_mem (IntermediateField.subset_adjoin (ZMod p) _ (Set.mem_singleton _)) k
  have hint : IsIntegral (ZMod p) (θ : GaloisField p r) :=
    Algebra.IsIntegral.isIntegral (θ : GaloisField p r)
  have hdeg := IntermediateField.adjoin.finrank hint
  rw [htop] at hdeg
  have htop_fr :
      Module.finrank (ZMod p) (⊤ : IntermediateField (ZMod p) (GaloisField p r)) =
      Module.finrank (ZMod p) (GaloisField p r) :=
    LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  rw [← hdeg, htop_fr, c6_finrank_galoisField p r hr]

lemma c8_natDegree_sub_lt_of_monic {F : Type*} [Field F] {P Q : Polynomial F} {r : ℕ}
    (hP : P.Monic) (hQ : Q.Monic) (hdP : P.natDegree = r) (hdQ : Q.natDegree = r)
    (hPQ : P ≠ Q) :
    (P - Q).natDegree < r := by
  have hle : (P - Q).natDegree ≤ r := by
    calc (P - Q).natDegree
        ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_sub_le P Q
      _ = r := by rw [hdP, hdQ, max_self]
  have hne : (P - Q).natDegree ≠ r := by
    intro heq
    have hcoeff : (P - Q).coeff r = 0 := by
      rw [Polynomial.coeff_sub, ← hdP, hP.coeff_natDegree, hdP, ← hdQ, hQ.coeff_natDegree, sub_self]
    have hlc : (P - Q).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, heq, hcoeff]
    exact sub_ne_zero.mpr hPQ (Polynomial.leadingCoeff_eq_zero.mp hlc)
  omega

lemma c8_aeval_prod_X_add_C {F K : Type*} [Field F] [Field K] [Algebra F K]
    (s : Multiset F) (x : K) :
    Polynomial.aeval x (s.map (fun c => Polynomial.X + Polynomial.C c)).prod =
      (s.map (fun c => x + algebraMap F K c)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      map_mul, ih]
    simp

lemma c10_generator_add_ne_zero (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r)
    (θ : (GaloisField p r)ˣ) (hθ : ∀ x : (GaloisField p r)ˣ, x ∈ Subgroup.zpowers θ)
    (c : ZMod p) :
    (θ : GaloisField p r) + algebraMap (ZMod p) (GaloisField p r) c ≠ 0 := by
  intro hzero
  have haeval : Polynomial.aeval (θ : GaloisField p r) (Polynomial.X + Polynomial.C c) = 0 := by
    simpa using hzero
  have hdvd : minpoly (ZMod p) (θ : GaloisField p r) ∣ Polynomial.X + Polynomial.C c :=
    minpoly.dvd (ZMod p) (θ : GaloisField p r) haeval
  have hne : (Polynomial.X + Polynomial.C c : Polynomial (ZMod p)) ≠ 0 :=
    (Polynomial.monic_X_add_C c).ne_zero
  have hle : (minpoly (ZMod p) (θ : GaloisField p r)).natDegree ≤
      (Polynomial.X + Polynomial.C c).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne
  have hdeg := c8_minpoly_generator_natDegree p r (by omega) θ hθ
  rw [hdeg, Polynomial.natDegree_X_add_C] at hle
  omega

lemma c9_exists_pow_eq_unit (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r)
    (θ : (GaloisField p r)ˣ) (hθ : ∀ x : (GaloisField p r)ˣ, x ∈ Subgroup.zpowers θ)
    (u : (GaloisField p r)ˣ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ^ r - 1 ∧ (θ : GaloisField p r) ^ k = (u : GaloisField p r) := by
  classical
  haveI : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcard : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r (by omega)
  have hucard : Fintype.card (GaloisField p r)ˣ = p ^ r - 1 := by
    rw [Fintype.card_units, hcard]
  have hpos : 1 ≤ p ^ r - 1 := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpow : 2 ^ 2 ≤ p ^ r :=
      le_trans (Nat.pow_le_pow_left hp2 2) (Nat.pow_le_pow_right (by omega) hr)
    omega
  have hpow_one : θ ^ (p ^ r - 1) = 1 := by
    rw [← hucard]
    exact pow_card_eq_one
  rcases hθ u with ⟨z, hz⟩
  set M : ℤ := ((p ^ r - 1 : ℕ) : ℤ) with hM_def
  have hMpos : (0 : ℤ) < M := by omega
  have hmod_nonneg : 0 ≤ z % M := Int.emod_nonneg z (ne_of_gt hMpos)
  have hmod_lt : z % M < M := Int.emod_lt_of_pos z hMpos
  have hzpow : θ ^ (z % M) = u := by
    have hdiv : z = M * (z / M) + z % M := (Int.mul_ediv_add_emod z M).symm
    have hθM : θ ^ M = 1 := by
      rw [hM_def, zpow_natCast, hpow_one]
    calc θ ^ (z % M)
        = (θ ^ M) ^ (z / M) * θ ^ (z % M) := by rw [hθM, one_zpow, one_mul]
      _ = θ ^ (M * (z / M) + z % M) := by rw [← zpow_mul, ← zpow_add]
      _ = θ ^ z := by rw [← hdiv]
      _ = u := hz
  set m : ℕ := (z % M).toNat
  have hm_eq : (m : ℤ) = z % M := Int.toNat_of_nonneg hmod_nonneg
  have hm_lt : m < p ^ r - 1 := by omega
  have hθm : (θ : GaloisField p r) ^ m = (u : GaloisField p r) := by
    have hu : θ ^ m = u := by
      rw [← zpow_natCast, hm_eq, hzpow]
    have hval := congrArg (fun x : (GaloisField p r)ˣ => (x : GaloisField p r)) hu
    simpa using hval
  by_cases hm0 : m = 0
  · refine ⟨p ^ r - 1, hpos, le_refl _, ?_⟩
    have h1 : (θ : GaloisField p r) ^ (p ^ r - 1) = 1 := by
      have hval := congrArg (fun x : (GaloisField p r)ˣ => (x : GaloisField p r)) hpow_one
      simpa using hval
    rw [hm0, pow_zero] at hθm
    rw [h1, hθm]
  · refine ⟨m, by omega, by omega, hθm⟩

lemma c9_br_of_galois_dlog (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r)
    (θ : (GaloisField p r)ˣ) (hθ : ∀ x : (GaloisField p r)ˣ, x ∈ Subgroup.zpowers θ)
    (a : ZMod p → ℕ)
    (ha_eq : ∀ c : ZMod p,
      (θ : GaloisField p r) ^ (a c) =
        (θ : GaloisField p r) + algebraMap (ZMod p) (GaloisField p r) c) :
    c4_isBrSet r (Finset.univ.image a) := by
  intro m₁ m₂ hm₁ hm₂ hsub₁ hsub₂ hsum
  have hlift : ∀ m : Multiset ℕ, (∀ x ∈ m, x ∈ Finset.univ.image a) →
      ∃ s : Multiset (ZMod p), s.map a = m := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; exact ⟨0, rfl⟩
    | cons x m ih =>
      intro hm
      have hx : x ∈ Finset.univ.image a := hm x (Multiset.mem_cons_self x m)
      rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
      rcases ih (fun y hy => hm y (Multiset.mem_cons_of_mem hy)) with ⟨s, hs⟩
      exact ⟨c ::ₘ s, by rw [Multiset.map_cons, hs]⟩
  rcases hlift m₁ hsub₁ with ⟨s₁, rfl⟩
  rcases hlift m₂ hsub₂ with ⟨s₂, rfl⟩
  have hs₁ : s₁.card = r := by simpa using hm₁
  have hs₂ : s₂.card = r := by simpa using hm₂
  set P₁ : Polynomial (ZMod p) := (s₁.map (fun c => Polynomial.X + Polynomial.C c)).prod
  set P₂ : Polynomial (ZMod p) := (s₂.map (fun c => Polynomial.X + Polynomial.C c)).prod
  have heval : ∀ s : Multiset (ZMod p),
      Polynomial.aeval (θ : GaloisField p r)
        (s.map (fun c => Polynomial.X + Polynomial.C c)).prod =
        (θ : GaloisField p r) ^ (s.map a).sum := by
    intro s
    rw [c8_aeval_prod_X_add_C]
    induction s using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        pow_add, ← ha_eq c, ih]
  have haeval_eq : Polynomial.aeval (θ : GaloisField p r) (P₁ - P₂) = 0 := by
    rw [map_sub, heval s₁, heval s₂, hsum, sub_self]
  have hP_eq : P₁ = P₂ := by
    by_contra hne
    have hdvd : minpoly (ZMod p) (θ : GaloisField p r) ∣ P₁ - P₂ :=
      minpoly.dvd (ZMod p) (θ : GaloisField p r) haeval_eq
    have hdeg_le :
        (minpoly (ZMod p) (θ : GaloisField p r)).natDegree ≤ (P₁ - P₂).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd (sub_ne_zero.mpr hne)
    have hdeg_min := c8_minpoly_generator_natDegree p r (by omega) θ hθ
    have hdeg_lt : (P₁ - P₂).natDegree < r := c8_natDegree_sub_lt_of_monic
      (c7_monic_prod_X_add_C s₁) (c7_monic_prod_X_add_C s₂)
      (by rw [c7_natDegree_prod_X_add_C, hs₁])
      (by rw [c7_natDegree_prod_X_add_C, hs₂])
      hne
    omega
  have hs_eq : s₁ = s₂ := c7_multiset_eq_of_prod_X_add_C_eq s₁ s₂ hP_eq
  rw [hs_eq]

lemma c2_exists_br_prime (p r : ℕ) (hp : p.Prime) (hr : 2 ≤ r) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ r - 1) ∧ A.card = p ∧ c4_isBrSet r A := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := (GaloisField p r)ˣ)
  have h_ex : ∀ c : ZMod p, ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ^ r - 1 ∧
      (θ : GaloisField p r) ^ k =
        (θ : GaloisField p r) + algebraMap (ZMod p) (GaloisField p r) c := by
    intro c
    have hne := c10_generator_add_ne_zero p r hr θ hθ c
    obtain ⟨k, hk1, hk2, hk3⟩ := c9_exists_pow_eq_unit p r hr θ hθ (Units.mk0 _ hne)
    exact ⟨k, hk1, hk2, hk3⟩
  choose a ha1 ha2 ha_eq using h_ex
  have ha_inj : Function.Injective a := by
    intro c₁ c₂ h_eq
    have h1 := ha_eq c₁
    rw [h_eq, ha_eq c₂] at h1
    have h2 : algebraMap (ZMod p) (GaloisField p r) c₁ =
        algebraMap (ZMod p) (GaloisField p r) c₂ :=
      add_left_cancel h1.symm
    exact (algebraMap (ZMod p) (GaloisField p r)).injective h2
  refine ⟨Finset.univ.image a, ?_, ?_, c9_br_of_galois_dlog p r hr θ hθ a ha_eq⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, -, rfl⟩
    exact Finset.mem_Icc.mpr ⟨ha1 c, ha2 c⟩
  · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, ZMod.card]

lemma c3_exists_br_general_N (r N : ℕ) (hr : 2 ≤ r) (hN : 1 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ c4_isBrSet r A ∧ N < (2 * A.card) ^ r := by
  by_cases hsmall : N < 2 ^ r
  · refine ⟨{1}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    · intro m₁ m₂ hm₁ hm₂ hsub₁ hsub₂ _
      have h1 : m₁ = Multiset.replicate r 1 := by
        rw [Multiset.eq_replicate]
        exact ⟨hm₁, fun x hx => Finset.mem_singleton.mp (hsub₁ x hx)⟩
      have h2 : m₂ = Multiset.replicate r 1 := by
        rw [Multiset.eq_replicate]
        exact ⟨hm₂, fun x hx => Finset.mem_singleton.mp (hsub₂ x hx)⟩
      rw [h1, h2]
    · simpa using hsmall
  · push_neg at hsmall
    have hex : ∃ j : ℕ, N < (j + 1) ^ r := by
      refine ⟨N, ?_⟩
      calc N < N + 1 := Nat.lt_succ_self N
        _ = (N + 1) ^ 1 := (pow_one _).symm
        _ ≤ (N + 1) ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    classical
    let m := Nat.find hex
    have hm_gt : N < (m + 1) ^ r := Nat.find_spec hex
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm_le1 : m ≤ 1 := by omega
      have hle : (m + 1) ^ r ≤ 2 ^ r := Nat.pow_le_pow_left (by omega) r
      omega
    have hm_le : m ^ r ≤ N := by
      have hlt : m - 1 < m := by omega
      have hnot := Nat.find_min hex hlt
      have hsub : m - 1 + 1 = m := by omega
      rw [hsub] at hnot
      omega
    obtain ⟨p, hp, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
    obtain ⟨A, hA_sub, hA_card, hA_br⟩ := c2_exists_br_prime p r hp hr
    refine ⟨A, ?_, hA_br, ?_⟩
    · refine hA_sub.trans (Finset.Icc_subset_Icc_right ?_)
      have hp_le_m : p ≤ m := by omega
      have hpow : p ^ r ≤ m ^ r := Nat.pow_le_pow_left hp_le_m r
      omega
    · rw [hA_card]
      have hmp : m + 1 ≤ 2 * p := by omega
      exact lt_of_lt_of_le hm_gt (Nat.pow_le_pow_left hmp r)

lemma c3_card_pow_le_of_isBrSet (r N : ℕ) (hr : 1 ≤ r) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet r A) :
    A.card ^ r ≤ r.factorial * (r * N) := by
  let f : Sym A r → ℕ := fun s => ((s : Multiset A).map Subtype.val).sum
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hEq
    have hms : (s₁ : Multiset A).map Subtype.val = (s₂ : Multiset A).map Subtype.val := by
      apply hBr
      · simp [s₁.prop]
      · simp [s₂.prop]
      · intro x hx
        rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩
        exact a.prop
      · intro x hx
        rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩
        exact a.prop
      · exact hEq
    exact Subtype.ext (Multiset.map_injective Subtype.val_injective hms)
  have hf_mem : ∀ s : Sym A r, f s ∈ Finset.Icc r (r * N) := by
    intro s
    rw [Finset.mem_Icc]
    have hcard : ((s : Multiset A).map Subtype.val).card = r := by simp [s.prop]
    have hlo : r ≤ f s := by
      have h1 : ∀ x ∈ (s : Multiset A).map Subtype.val, 1 ≤ x := by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩
        exact (Finset.mem_Icc.mp (hA a.prop)).1
      calc r = ((s : Multiset A).map Subtype.val).card • 1 := by simp [hcard]
        _ ≤ ((s : Multiset A).map Subtype.val).sum := Multiset.card_nsmul_le_sum h1
    have hhi : f s ≤ r * N := by
      have h2 : ∀ x ∈ (s : Multiset A).map Subtype.val, x ≤ N := by
        intro x hx
        rcases Multiset.mem_map.mp hx with ⟨a, _, rfl⟩
        exact (Finset.mem_Icc.mp (hA a.prop)).2
      calc ((s : Multiset A).map Subtype.val).sum
          ≤ ((s : Multiset A).map Subtype.val).card • N := Multiset.sum_le_card_nsmul _ _ h2
        _ = r * N := by simp [hcard]
    exact ⟨hlo, hhi⟩
  have hcard_le : Fintype.card (Sym A r) ≤ (Finset.Icc r (r * N)).card := by
    let g : Sym A r → Finset.Icc r (r * N) := fun s => ⟨f s, hf_mem s⟩
    have hg_inj : Function.Injective g := fun s₁ s₂ h => hf_inj (congrArg Subtype.val h)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hg_inj
  rw [Sym.card_sym_eq_multichoose, Fintype.card_coe, Nat.multichoose_eq] at hcard_le
  have hicc : (Finset.Icc r (r * N)).card ≤ r * N := by
    rw [Nat.card_Icc]
    omega
  have hchoose : Nat.choose (A.card + r - 1) r ≤ r * N := le_trans hcard_le hicc
  exact le_trans (c3_nat_pow_le_factorial_mul_choose A.card r) (Nat.mul_le_mul_left _ hchoose)

lemma c3_le_rpow_of_pow_le (r : ℕ) (hr : 1 ≤ r) {x y : ℝ} (hx : 0 ≤ x) (h : x ^ r ≤ y) :
    x ≤ y ^ (1 / (r : ℝ)) := by
  have hr0 : r ≠ 0 := by omega
  have h1 : (x ^ r) ^ ((r : ℝ)⁻¹) ≤ y ^ ((r : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg hx r) h (by positivity)
  rw [Real.pow_rpow_inv_natCast hx hr0] at h1
  simpa [one_div] using h1

lemma c3_b2_diff_inj (A : Finset ℕ) (hBr : c4_isBrSet 2 A)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (hlt₁ : a₁ < b₁) (hlt₂ : a₂ < b₂) (hdiff : b₁ - a₁ = b₂ - a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : b₁ + a₂ = b₂ + a₁ := by omega
  have hms : (b₁ ::ₘ a₂ ::ₘ 0 : Multiset ℕ) = b₂ ::ₘ a₁ ::ₘ 0 := by
    apply hBr
    · simp
    · simp
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · simpa [add_comm] using hsum
  have hmem : b₁ ∈ (b₂ ::ₘ a₁ ::ₘ 0 : Multiset ℕ) := by
    rw [← hms]
    exact Multiset.mem_cons_self b₁ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨by omega, rfl⟩
  · omega

lemma c4_exists_br_of_prime_le_rpow (r N p : ℕ) (hr : 2 ≤ r) (hp : p.Prime)
    (hpN : (p : ℝ) ≤ (N : ℝ) ^ (1 / (r : ℝ))) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = p ∧ c4_isBrSet r A := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hpr_le_real : (p : ℝ) ^ r ≤ (N : ℝ) := by
    have h1 : (p : ℝ) ^ r ≤ ((N : ℝ) ^ (1 / (r : ℝ))) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg p) hpN r
    have h2 : ((N : ℝ) ^ (1 / (r : ℝ))) ^ r = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      have hmul : 1 / (r : ℝ) * (r : ℝ) = 1 := one_div_mul_cancel hr_pos.ne'
      rw [hmul, Real.rpow_one]
    linarith
  have hpr_le : p ^ r ≤ N := by exact_mod_cast hpr_le_real
  rcases c2_exists_br_prime p r hp hr with ⟨A, hAsub, hAcard, hAbr⟩
  refine ⟨A, ?_, hAcard, hAbr⟩
  exact hAsub.trans (Finset.Icc_subset_Icc_right (by omega))

lemma c4_b2_erdos_turan_nat (N m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet 2 A) :
    m * A.card ^ 2 ≤ (N + m - 1) * (A.card + (m - 1)) := by
  let I : Finset ℕ := Finset.Icc 1 (N + m - 1)
  have hI_card : I.card = N + m - 1 := by
    simp only [I, Nat.card_Icc]
    omega
  let S : ℕ → Finset ℕ := fun t => A.filter (fun a => a ≤ t ∧ t < a + m)
  have h_sum1 : ∑ t ∈ I, (S t).card = A.card * m := by
    have h1 : ∑ t ∈ I, (S t).card =
        ∑ t ∈ I, ∑ a ∈ A, if a ≤ t ∧ t < a + m then 1 else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ a ∈ A, (∑ t ∈ I, if a ≤ t ∧ t < a + m then 1 else 0) = m := by
      intro a ha
      have ha' := Finset.mem_Icc.mp (hA ha)
      rw [← Finset.card_filter]
      have hfilt : I.filter (fun t => a ≤ t ∧ t < a + m) = Finset.Icc a (a + m - 1) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Icc, I]
        omega
      rw [hfilt, Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have h_pair_id : ∀ F : Finset ℕ,
      F.card ^ 2 = F.card + 2 * ((F ×ˢ F).filter (fun p => p.1 < p.2)).card := by
    intro F
    have hsq : F.card ^ 2 = (F ×ˢ F).card := by rw [sq, Finset.card_product]
    rw [hsq]
    have hsplit1 := Finset.card_filter_add_card_filter_not
      (s := F ×ˢ F) (p := fun p : ℕ × ℕ => p.1 = p.2)
    have hsplit2 := Finset.card_filter_add_card_filter_not
      (s := (F ×ˢ F).filter (fun p => ¬ p.1 = p.2)) (p := fun p : ℕ × ℕ => p.1 < p.2)
    have hdiag : ((F ×ˢ F).filter (fun p => p.1 = p.2)).card = F.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
      · intro a ha
        exact ⟨(a, a), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha, ha⟩, trivial⟩, rfl⟩
    have hlt_eq : (((F ×ˢ F).filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.1 < p.2)) =
        (F ×ˢ F).filter (fun p => p.1 < p.2) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
    have hgt_card : (((F ×ˢ F).filter (fun p => ¬ p.1 = p.2)).filter (fun p => ¬ p.1 < p.2)).card =
        ((F ×ˢ F).filter (fun p => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, by omega⟩
    rw [hlt_eq, hgt_card] at hsplit2
    omega
  let P : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have h_pair_sum : ∑ t ∈ I, ((S t ×ˢ S t).filter (fun p => p.1 < p.2)).card =
      ∑ p ∈ P, (m - (p.2 - p.1)) := by
    have h1 : ∀ t ∈ I, ((S t ×ˢ S t).filter (fun p => p.1 < p.2)).card =
        ∑ p ∈ P, if p.2 ≤ t ∧ t < p.1 + m then 1 else 0 := by
      intro t _
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, S, P]
      constructor
      · rintro ⟨⟨⟨h1, h1le, h1lt⟩, ⟨h2, h2le, h2lt⟩⟩, hlt⟩
        exact ⟨⟨⟨h1, h2⟩, hlt⟩, h2le, h1lt⟩
      · rintro ⟨⟨⟨h1, h2⟩, hlt⟩, h2le, h1lt⟩
        exact ⟨⟨⟨h1, by omega, h1lt⟩, ⟨h2, h2le, by omega⟩⟩, hlt⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, P] at hp
    have hp1 := Finset.mem_Icc.mp (hA hp.1.1)
    have hp2 := Finset.mem_Icc.mp (hA hp.1.2)
    rw [← Finset.card_filter]
    by_cases hlt : p.2 - p.1 < m
    · have hfilt : I.filter (fun t => p.2 ≤ t ∧ t < p.1 + m) = Finset.Icc p.2 (p.1 + m - 1) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Icc, I]
        omega
      rw [hfilt, Nat.card_Icc]
      omega
    · have hfilt : I.filter (fun t => p.2 ≤ t ∧ t < p.1 + m) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        omega
      rw [hfilt, Finset.card_empty]
      omega
  have h_sum_d : ∀ k : ℕ, 2 * ∑ d ∈ Finset.Icc 1 k, (k + 1 - d) = (k + 1) * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hshift : ∑ d ∈ Finset.Icc 1 k, (k + 1 + 1 - d) =
          (∑ d ∈ Finset.Icc 1 k, (k + 1 - d)) + k := by
        have hstep : ∑ d ∈ Finset.Icc 1 k, (k + 1 + 1 - d) =
            ∑ d ∈ Finset.Icc 1 k, ((k + 1 - d) + 1) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd' := Finset.mem_Icc.mp hd
          omega
        rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
        simp only [smul_eq_mul, mul_one]
        omega
      rw [hshift]
      have hlast : k + 1 + 1 - (k + 1) = 1 := by omega
      rw [hlast]
      nlinarith
  let Pm : Finset (ℕ × ℕ) := P.filter (fun p => p.2 - p.1 < m)
  have h_pair_le : 2 * ∑ p ∈ P, (m - (p.2 - p.1)) ≤ m * (m - 1) := by
    have hfilt_eq : ∑ p ∈ P, (m - (p.2 - p.1)) = ∑ p ∈ Pm, (m - (p.2 - p.1)) := by
      symm
      refine Finset.sum_filter_of_ne ?_
      intro p _ hne
      omega
    rw [hfilt_eq]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) Pm := by
      intro p₁ hp₁ p₂ hp₂ hdiff
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Pm, P] at hp₁ hp₂
      have h := c3_b2_diff_inj A hBr hp₁.1.1.1 hp₁.1.1.2 hp₂.1.1.1 hp₂.1.1.2 hp₁.1.2 hp₂.1.2 hdiff
      exact Prod.ext h.1 h.2
    have hsub : Pm.image (fun p : ℕ × ℕ => p.2 - p.1) ⊆ Finset.Icc 1 (m - 1) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Pm, P] at hp
      rw [Finset.mem_Icc]
      omega
    have himg : ∑ p ∈ Pm, (m - (p.2 - p.1)) =
        ∑ d ∈ Pm.image (fun p : ℕ × ℕ => p.2 - p.1), (m - d) := by
      rw [Finset.sum_image hinj]
    rw [himg]
    have hle : ∑ d ∈ Pm.image (fun p : ℕ × ℕ => p.2 - p.1), (m - d) ≤
        ∑ d ∈ Finset.Icc 1 (m - 1), (m - d) :=
      Finset.sum_le_sum_of_subset hsub
    have hsum_m : 2 * ∑ d ∈ Finset.Icc 1 (m - 1), (m - d) = m * (m - 1) := by
      have hm1 : m - 1 + 1 = m := by omega
      have h := h_sum_d (m - 1)
      simpa only [hm1] using h
    omega
  have h_sum2 : ∑ t ∈ I, (S t).card ^ 2 ≤ A.card * m + m * (m - 1) := by
    have hrewrite : ∑ t ∈ I, (S t).card ^ 2 =
        (∑ t ∈ I, (S t).card) + 2 * ∑ t ∈ I, ((S t ×ˢ S t).filter (fun p => p.1 < p.2)).card := by
      calc ∑ t ∈ I, (S t).card ^ 2
          = ∑ t ∈ I, ((S t).card + 2 * ((S t ×ˢ S t).filter (fun p => p.1 < p.2)).card) := by
            refine Finset.sum_congr rfl fun t _ => h_pair_id (S t)
        _ = (∑ t ∈ I, (S t).card) + ∑ t ∈ I, 2 * ((S t ×ˢ S t).filter (fun p => p.1 < p.2)).card :=
            Finset.sum_add_distrib
        _ = (∑ t ∈ I, (S t).card) + 2 * ∑ t ∈ I, ((S t ×ˢ S t).filter (fun p => p.1 < p.2)).card := by
            rw [Finset.mul_sum]
    rw [hrewrite, h_sum1, h_pair_sum]
    omega
  have hcs_int : (∑ t ∈ I, ((S t).card : ℤ)) ^ 2 ≤
      (I.card : ℤ) * ∑ t ∈ I, ((S t).card : ℤ) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ ∑ t ∈ I, ∑ u ∈ I, (((S t).card : ℤ) - ((S u).card : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ t ∈ I, ∑ u ∈ I, (((S t).card : ℤ) - ((S u).card : ℤ)) ^ 2 =
        2 * ((I.card : ℤ) * ∑ t ∈ I, ((S t).card : ℤ) ^ 2 - (∑ t ∈ I, ((S t).card : ℤ)) ^ 2) := by
      have h1 : ∀ t ∈ I, ∑ u ∈ I, (((S t).card : ℤ) - ((S u).card : ℤ)) ^ 2 =
          (I.card : ℤ) * ((S t).card : ℤ) ^ 2 - 2 * ((S t).card : ℤ) * (∑ u ∈ I, ((S u).card : ℤ)) +
          ∑ u ∈ I, ((S u).card : ℤ) ^ 2 := by
        intro t _
        calc ∑ u ∈ I, (((S t).card : ℤ) - ((S u).card : ℤ)) ^ 2
            = ∑ u ∈ I, ((((S t).card : ℤ) ^ 2 - 2 * ((S t).card : ℤ) * ((S u).card : ℤ)) + ((S u).card : ℤ) ^ 2) := by
              refine Finset.sum_congr rfl fun u _ => by ring
          _ = (∑ u ∈ I, (((S t).card : ℤ) ^ 2 - 2 * ((S t).card : ℤ) * ((S u).card : ℤ))) +
              ∑ u ∈ I, ((S u).card : ℤ) ^ 2 := Finset.sum_add_distrib
          _ = ((∑ _u ∈ I, ((S t).card : ℤ) ^ 2) - ∑ u ∈ I, (2 * ((S t).card : ℤ)) * ((S u).card : ℤ)) +
              ∑ u ∈ I, ((S u).card : ℤ) ^ 2 := by rw [Finset.sum_sub_distrib]
          _ = (I.card : ℤ) * ((S t).card : ℤ) ^ 2 - 2 * ((S t).card : ℤ) * (∑ u ∈ I, ((S u).card : ℤ)) +
              ∑ u ∈ I, ((S u).card : ℤ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ t ∈ I, (2 * ((S t).card : ℤ)) = 2 * ∑ t ∈ I, ((S t).card : ℤ) := by
        rw [← Finset.mul_sum]
      rw [h2]
      ring
    linarith
  have hcs_nat : (∑ t ∈ I, (S t).card) ^ 2 ≤ I.card * ∑ t ∈ I, (S t).card ^ 2 := by
    have hcast : ((∑ t ∈ I, (S t).card : ℕ) : ℤ) ^ 2 ≤
        ((I.card * ∑ t ∈ I, (S t).card ^ 2 : ℕ) : ℤ) := by
      push_cast
      exact hcs_int
    exact_mod_cast hcast
  rw [h_sum1, hI_card] at hcs_nat
  have hmul : m * (m * A.card ^ 2) ≤ m * ((N + m - 1) * (A.card + (m - 1))) := by
    calc m * (m * A.card ^ 2)
        = (A.card * m) ^ 2 := by ring
      _ ≤ (N + m - 1) * ∑ t ∈ I, (S t).card ^ 2 := hcs_nat
      _ ≤ (N + m - 1) * (A.card * m + m * (m - 1)) := Nat.mul_le_mul_left _ h_sum2
      _ = m * ((N + m - 1) * (A.card + (m - 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma c4_b2_erdos_turan_real (N : ℕ) (hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet 2 A) :
    (A.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  set x : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow hN_ge1 (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx2 : x ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hx4 : x ^ 4 = (N : ℝ) := by
    rw [show x ^ 4 = x ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul hN_pos.le]
    norm_num
  rw [← hx2]
  set m : ℕ := Nat.floor (x ^ 3) + 1
  have hm_ge1 : 1 ≤ m := by omega
  have hnat := c4_b2_erdos_turan_nat N m hN hm_ge1 A hA hBr
  have hreal : (m : ℝ) * (A.card : ℝ) ^ 2 ≤
      ((N : ℝ) + ((m - 1 : ℕ) : ℝ)) * ((A.card : ℝ) + ((m - 1 : ℕ) : ℝ)) := by
    have h1 : ((m * A.card ^ 2 : ℕ) : ℝ) ≤ (((N + m - 1) * (A.card + (m - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hN_sub : N + m - 1 = N + (m - 1) := by omega
    rw [hN_sub] at h1
    push_cast at h1
    exact h1
  set t : ℝ := ((m - 1 : ℕ) : ℝ)
  have ht_eq : t = (Nat.floor (x ^ 3) : ℝ) := by
    simp only [t, m, Nat.add_sub_cancel]
  have ht_le : t ≤ x ^ 3 := by
    rw [ht_eq]
    exact Nat.floor_le (by positivity)
  have hm_gt : x ^ 3 < (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (x ^ 3)
  by_contra hlt
  push Not at hlt
  set k : ℝ := (A.card : ℝ)
  set k0 : ℝ := x ^ 2 + x + 1
  have hk0_pos : 0 < k0 := by positivity
  have hgap1 : (x ^ 4 + t) * (k0 + t) < (m : ℝ) * k0 ^ 2 := by
    have h1 : (x ^ 4 + t) * (k0 + t) ≤ (x ^ 4 + x ^ 3) * (k0 + x ^ 3) := by
      nlinarith [ht_le, hx_pos]
    have h2 : (x ^ 4 + x ^ 3) * (k0 + x ^ 3) < x ^ 3 * k0 ^ 2 := by
      have hid : x ^ 3 * k0 ^ 2 - (x ^ 4 + x ^ 3) * (k0 + x ^ 3) = x ^ 5 := by
        simp only [k0]; ring
      nlinarith [pow_pos hx_pos 5]
    have h3 : x ^ 3 * k0 ^ 2 < (m : ℝ) * k0 ^ 2 :=
      mul_lt_mul_of_pos_right hm_gt (sq_pos_of_pos hk0_pos)
    linarith
  have hgap2 : (m : ℝ) * k0 ^ 2 - (x ^ 4 + t) * (k0 + t) < (m : ℝ) * k ^ 2 - (x ^ 4 + t) * (k + t) := by
    have hdiff : ((m : ℝ) * k ^ 2 - (x ^ 4 + t) * (k + t)) -
        ((m : ℝ) * k0 ^ 2 - (x ^ 4 + t) * (k0 + t)) =
        (k - k0) * ((m : ℝ) * (k + k0) - (x ^ 4 + t)) := by ring
    have hpos1 : 0 < k - k0 := by linarith
    have hpos2 : 0 < (m : ℝ) * (k + k0) - (x ^ 4 + t) := by
      have hkk0 : 2 * k0 < k + k0 := by linarith
      have hm_mul : x ^ 3 * (2 * k0) < (m : ℝ) * (k + k0) := by
        nlinarith [hm_gt, hkk0, hx_pos, hk0_pos]
      have hpoly : x ^ 4 + x ^ 3 < x ^ 3 * (2 * k0) := by
        have : x ^ 3 * (2 * k0) - (x ^ 4 + x ^ 3) = 2 * x ^ 5 + x ^ 4 + x ^ 3 := by
          simp only [k0]; ring
        nlinarith [pow_pos hx_pos 5, pow_pos hx_pos 4, pow_pos hx_pos 3]
      linarith
    nlinarith [mul_pos hpos1 hpos2]
  rw [← hx4] at hreal
  linarith

lemma c4_br_lower_of_short_interval_primes (r : ℕ) (hr : 2 ≤ r)
    (h_primes : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ p : ℕ, p.Prime ∧ (1 - ε) * X ≤ (p : ℝ) ∧ (p : ℝ) ≤ X)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ c4_isBrSet r A ∧
        (1 - ε) * (N : ℝ) ^ (1 / (r : ℝ)) ≤ (A.card : ℝ) := by
  rcases h_primes ε hε with ⟨X₀, hX₀⟩
  set M : ℝ := max X₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨Nat.ceil (M ^ r), fun N hN => ?_⟩
  have hMr_le : M ^ r ≤ (N : ℝ) := le_trans (Nat.le_ceil (M ^ r)) (by exact_mod_cast hN)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hM_le_rpow : M ≤ (N : ℝ) ^ (1 / (r : ℝ)) := by
    have h1 : (M ^ r) ^ (1 / (r : ℝ)) ≤ (N : ℝ) ^ (1 / (r : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hMr_le (by positivity)
    have h2 : (M ^ r) ^ (1 / (r : ℝ)) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      have hmul : (r : ℝ) * (1 / (r : ℝ)) = 1 := mul_one_div_cancel hr_pos.ne'
      rw [hmul, Real.rpow_one]
    linarith
  have hX₀_le : X₀ ≤ (N : ℝ) ^ (1 / (r : ℝ)) := le_trans (le_max_left _ _) hM_le_rpow
  rcases hX₀ ((N : ℝ) ^ (1 / (r : ℝ))) hX₀_le with ⟨p, hp, hlo, hhi⟩
  rcases c4_exists_br_of_prime_le_rpow r N p hr hp hhi with ⟨A, hAsub, hAcard, hAbr⟩
  exact ⟨A, hAsub, hAbr, by rw [hAcard]; exact hlo⟩

noncomputable def c4_maxBrCard (N r : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).powerset.filter (fun A => c4_isBrSet r A)).sup Finset.card

lemma c4_le_maxBrCard_of_isBrSet (N r : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet r A) :
    A.card ≤ c4_maxBrCard N r := by
  classical
  unfold c4_maxBrCard
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hA, hBr⟩

lemma c4_maxBrCard_le_of_forall (N r M : ℕ)
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → c4_isBrSet r A → A.card ≤ M) :
    c4_maxBrCard N r ≤ M := by
  classical
  unfold c4_maxBrCard
  refine Finset.sup_le ?_
  intro A hA
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA
  exact h A hA.1 hA.2

lemma c4_maxBrCard_real_le_of_forall (N r : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → c4_isBrSet r A → (A.card : ℝ) ≤ B) :
    (c4_maxBrCard N r : ℝ) ≤ B := by
  have hsup : c4_maxBrCard N r ≤ Nat.floor B :=
    c4_maxBrCard_le_of_forall N r (Nat.floor B) fun A hA hBr => Nat.le_floor (h A hA hBr)
  exact le_trans (by exact_mod_cast hsup) (Nat.floor_le hB)

lemma c4_br_isEquivalent_of_upper_and_primes (r : ℕ) (hr : 2 ≤ r)
    (h_primes : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ p : ℕ, p.Prime ∧ (1 - ε) * X ≤ (p : ℝ) ∧ (p : ℝ) ≤ X)
    (h_upper : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (c4_maxBrCard N r : ℝ) ≤ (1 + ε) * (N : ℝ) ^ (1 / (r : ℝ))) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ => (c4_maxBrCard N r : ℝ))
      (fun N : ℕ => (N : ℝ) ^ (1 / (r : ℝ))) := by
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  refine ⟨fun N => (c4_maxBrCard N r : ℝ) / ((N : ℝ) ^ (1 / (r : ℝ))), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    rcases c4_br_lower_of_short_interval_primes r hr h_primes (ε / 2) (by linarith) with ⟨N₁, hN₁⟩
    rcases h_upper (ε / 2) (by linarith) with ⟨N₂, hN₂⟩
    refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hNpos_nat : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_pos_of_pos hNpos _
    rcases hN₁ N hN1 with ⟨A, hAsub, hAbr, hAlo⟩
    have hlo : (1 - ε / 2) * (N : ℝ) ^ (1 / (r : ℝ)) ≤ (c4_maxBrCard N r : ℝ) := by
      have hcard : (A.card : ℝ) ≤ (c4_maxBrCard N r : ℝ) := by
        exact_mod_cast c4_le_maxBrCard_of_isBrSet N r A hAsub hAbr
      linarith
    have hhi : (c4_maxBrCard N r : ℝ) ≤ (1 + ε / 2) * (N : ℝ) ^ (1 / (r : ℝ)) := hN₂ N hN2
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h1 : 1 - ε / 2 ≤ (c4_maxBrCard N r : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) := by
        rw [le_div_iff₀ hrpow_pos]
        exact hlo
      linarith
    · have h2 : (c4_maxBrCard N r : ℝ) / (N : ℝ) ^ (1 / (r : ℝ)) ≤ 1 + ε / 2 := by
        rw [div_le_iff₀ hrpow_pos]
        exact hhi
      linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_pos_of_pos hNpos _
    exact (div_mul_cancel₀ _ hrpow_pos.ne').symm

lemma c4_b2_isEquivalent_of_short_interval_primes
    (h_primes : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ p : ℕ, p.Prime ∧ (1 - ε) * X ≤ (p : ℝ) ∧ (p : ℝ) ≤ X) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ => (c4_maxBrCard N 2 : ℝ))
      (fun N : ℕ => (N : ℝ) ^ (1 / (2 : ℝ))) := by
  have hcast : (fun N : ℕ => (N : ℝ) ^ (1 / ((2 : ℕ) : ℝ))) =
      (fun N : ℕ => (N : ℝ) ^ (1 / (2 : ℝ))) := by norm_num
  rw [← hcast]
  refine c4_br_isEquivalent_of_upper_and_primes 2 (by omega) h_primes ?_
  intro ε hε
  set M : ℝ := max (2 / ε) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max (Nat.ceil (M ^ 4)) 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hM4 : M ^ 4 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil (M ^ 4)) (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx2 : x ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hM_le_x : M ≤ x := by
    have h1 : (M ^ 4) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hM4 (by norm_num)
    have h2 : (M ^ 4) ^ ((1 : ℝ) / 4) = M := by
      rw [show M ^ 4 = M ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul hM_pos.le]
      norm_num
    linarith
  have h2_le_ex : 2 ≤ ε * x := by
    have h1 : 2 / ε ≤ x := le_trans (le_max_left _ _) hM_le_x
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  have hB : (N : ℝ) ^ ((1 : ℝ) / 2) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 ≤
      (1 + ε) * (N : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) := by
    have hpow : (N : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = x ^ 2 := by
      rw [hx2]; norm_num
    rw [hpow, ← hx2]
    have hle : x + 1 ≤ 2 * x := by linarith
    have hle2 : 2 * x ≤ ε * x ^ 2 := by nlinarith [h2_le_ex, hx_pos]
    linarith
  have hmax : (c4_maxBrCard N 2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
    refine c4_maxBrCard_real_le_of_forall N 2 _ (by positivity) ?_
    intro A hA hBr
    exact c4_b2_erdos_turan_real N hN1 A hA hBr
  linarith

lemma c4_b3_diff_bound (N : ℕ) (hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet 3 A) :
    A.card * (A.card - 1) * (A.card - 2) ≤ 6 * N := by
  let T : Finset (ℕ × ℕ × ℕ) :=
    (A ×ˢ (A ×ˢ A)).filter (fun t => t.1 < t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1)
  have hT_card : 2 * T.card = A.card * (A.card - 1) * (A.card - 2) := by
    let P : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2)
    have hP_card : 2 * P.card = A.card * (A.card - 1) := by
      have hsq : A.card * A.card = (A ×ˢ A).card := by rw [Finset.card_product]
      have hsplit1 := Finset.card_filter_add_card_filter_not
        (s := A ×ˢ A) (p := fun p : ℕ × ℕ => p.1 = p.2)
      have hsplit2 := Finset.card_filter_add_card_filter_not
        (s := (A ×ˢ A).filter (fun p => ¬ p.1 = p.2)) (p := fun p : ℕ × ℕ => p.1 < p.2)
      have hdiag : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
        · intro a ha
          exact ⟨(a, a), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha, ha⟩, trivial⟩, rfl⟩
      have hlt_eq : (((A ×ˢ A).filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.1 < p.2)) = P := by
        ext p; simp only [Finset.mem_filter, P]; constructor
        · intro h; exact ⟨h.1.1, h.2⟩
        · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
      have hgt_card : (((A ×ˢ A).filter (fun p => ¬ p.1 = p.2)).filter (fun p => ¬ p.1 < p.2)).card = P.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, P] at hp ⊢
          exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega⟩
        · intro p₁ _ p₂ _ h; exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, P] at hp
          refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, by omega⟩
      rw [hlt_eq, hgt_card] at hsplit2
      cases hAcard : A.card with
      | zero =>
        have hAempty : A = ∅ := Finset.card_eq_zero.mp hAcard
        subst hAempty
        simp [P]
      | succ k =>
        rw [hAcard] at hsq hdiag
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub]
        have hring : (k + 1) * (k + 1) = (k + 1) + (k + 1) * k := by ring
        omega
    have hT_eq : T.card = P.card * (A.card - 2) := by
      have hbij : T.card = ∑ p ∈ P, (A.filter (fun c => c ≠ p.1 ∧ c ≠ p.2)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun t _ => ⟨(t.1, t.2.1), t.2.2⟩) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_product, T] at ht
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, P]
          exact ⟨⟨⟨ht.1.1, ht.1.2.1⟩, ht.2.1⟩, ⟨ht.1.2.2, ht.2.2.1, ht.2.2.2⟩⟩
        · intro t₁ _ t₂ _ h
          rcases t₁ with ⟨a₁, b₁, c₁⟩
          rcases t₂ with ⟨a₂, b₂, c₂⟩
          simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
          rfl
        · intro s hs
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, P] at hs
          refine ⟨(s.1.1, s.1.2, s.2), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, T]
          exact ⟨⟨hs.1.1.1, hs.1.1.2, hs.2.1⟩, hs.1.2, hs.2.2.1, hs.2.2.2⟩
      rw [hbij]
      have hconst : ∀ p ∈ P, (A.filter (fun c => c ≠ p.1 ∧ c ≠ p.2)).card = A.card - 2 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, P] at hp
        have h1 : A.filter (fun c => c ≠ p.1 ∧ c ≠ p.2) = (A.erase p.1).erase p.2 := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [h1, Finset.card_erase_of_mem, Finset.card_erase_of_mem hp.1.1]
        · omega
        · exact Finset.mem_erase.mpr ⟨by omega, hp.1.2⟩
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [hT_eq]
    calc 2 * (P.card * (A.card - 2)) = (2 * P.card) * (A.card - 2) := by ring
      _ = A.card * (A.card - 1) * (A.card - 2) := by rw [hP_card]
  let f : ℕ × ℕ × ℕ → ℕ := fun t => t.1 + t.2.1 + N - t.2.2
  have hinj : Set.InjOn f T := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, T] at ht₁ ht₂
    have h1a := Finset.mem_Icc.mp (hA ht₁.1.1)
    have h1b := Finset.mem_Icc.mp (hA ht₁.1.2.1)
    have h1c := Finset.mem_Icc.mp (hA ht₁.1.2.2)
    have h2a := Finset.mem_Icc.mp (hA ht₂.1.1)
    have h2b := Finset.mem_Icc.mp (hA ht₂.1.2.1)
    have h2c := Finset.mem_Icc.mp (hA ht₂.1.2.2)
    have hsum : t₁.1 + t₁.2.1 + t₂.2.2 = t₂.1 + t₂.2.1 + t₁.2.2 := by
      simp only [f] at hfeq
      omega
    let m₁ : Multiset ℕ := t₁.1 ::ₘ t₁.2.1 ::ₘ t₂.2.2 ::ₘ 0
    let m₂ : Multiset ℕ := t₂.1 ::ₘ t₂.2.1 ::ₘ t₁.2.2 ::ₘ 0
    have hm_eq : m₁ = m₂ := by
      apply hBr m₁ m₂
      · simp [m₁]
      · simp [m₂]
      · intro x hx
        simp only [m₁, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ht₁.1.1
        · exact ht₁.1.2.1
        · exact ht₂.1.2.2
      · intro x hx
        simp only [m₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ht₂.1.1
        · exact ht₂.1.2.1
        · exact ht₁.1.2.2
      · simp only [m₁, m₂, Multiset.sum_cons, Multiset.sum_zero]
        omega
    have hc_mem : t₂.2.2 ∈ m₂ := by
      rw [← hm_eq]
      simp [m₁]
    simp only [m₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hc_mem
    have hc_eq : t₂.2.2 = t₁.2.2 := by
      rcases hc_mem with h | h | h
      · exact absurd h ht₂.2.2.1
      · exact absurd h ht₂.2.2.2
      · exact h
    have hm_pair : (t₁.1 ::ₘ t₁.2.1 ::ₘ 0 : Multiset ℕ) = t₂.1 ::ₘ t₂.2.1 ::ₘ 0 := by
      have h1 : m₁ = t₂.2.2 ::ₘ (t₁.1 ::ₘ t₁.2.1 ::ₘ 0) := by
        simp only [m₁]
        rw [Multiset.cons_swap t₁.2.1 t₂.2.2, Multiset.cons_swap t₁.1 t₂.2.2]
      have h2 : m₂ = t₁.2.2 ::ₘ (t₂.1 ::ₘ t₂.2.1 ::ₘ 0) := by
        simp only [m₂]
        rw [Multiset.cons_swap t₂.2.1 t₁.2.2, Multiset.cons_swap t₂.1 t₁.2.2]
      rw [h1, h2, hc_eq] at hm_eq
      exact (Multiset.cons_inj_right _).mp hm_eq
    have ha1_mem : t₁.1 ∈ (t₂.1 ::ₘ t₂.2.1 ::ₘ 0 : Multiset ℕ) := by
      rw [← hm_pair]; simp
    have hb1_mem : t₁.2.1 ∈ (t₂.1 ::ₘ t₂.2.1 ::ₘ 0 : Multiset ℕ) := by
      rw [← hm_pair]; simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha1_mem hb1_mem
    have hab : t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 := by
      rcases ha1_mem with ha | ha <;> rcases hb1_mem with hb | hb <;> omega
    exact Prod.ext hab.1 (Prod.ext hab.2 hc_eq.symm)
  have hsub : T.image f ⊆ Finset.Icc 1 (3 * N) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, T] at ht
    have ha := Finset.mem_Icc.mp (hA ht.1.1)
    have hb := Finset.mem_Icc.mp (hA ht.1.2.1)
    have hc := Finset.mem_Icc.mp (hA ht.1.2.2)
    simp only [Finset.mem_Icc, f]
    omega
  have hcard_le : T.card ≤ 3 * N := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at h1
    omega
  omega

lemma c4_b3_card_le_real (N : ℕ) (hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet 3 A) :
    (A.card : ℝ) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 3) + 2 := by
  by_cases hle : A.card ≤ 2
  · have h1 : (A.card : ℝ) ≤ 2 := by exact_mod_cast hle
    have h2 : (0 : ℝ) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 3) := by positivity
    linarith
  · have hge : 3 ≤ A.card := by omega
    have hdiff := c4_b3_diff_bound N hN A hA hBr
    have hpow_nat : (A.card - 2) ^ 3 ≤ 6 * N := by
      have h1 : (A.card - 2) ≤ A.card := by omega
      have h2 : (A.card - 2) ≤ A.card - 1 := by omega
      have h3 : (A.card - 2) ^ 3 ≤ A.card * (A.card - 1) * (A.card - 2) := by
        calc (A.card - 2) ^ 3
            = (A.card - 2) * (A.card - 2) * (A.card - 2) := by ring
          _ ≤ A.card * (A.card - 1) * (A.card - 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
      exact le_trans h3 hdiff
    have hpow_real : ((A.card - 2 : ℕ) : ℝ) ^ 3 ≤ 6 * (N : ℝ) := by
      exact_mod_cast hpow_nat
    have hrpow : ((A.card - 2 : ℕ) : ℝ) ≤ (6 * (N : ℝ)) ^ (1 / ((3 : ℕ) : ℝ)) :=
      c3_le_rpow_of_pow_le 3 (by omega) (Nat.cast_nonneg _) hpow_real
    have hcast : ((A.card - 2 : ℕ) : ℝ) = (A.card : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ A.card)]
      norm_num
    have hexp : (1 / ((3 : ℕ) : ℝ)) = (1 : ℝ) / 3 := by norm_num
    rw [hcast, hexp] at hrpow
    linarith

lemma c4_maxBrCard_b3_le_real (N : ℕ) (hN : 1 ≤ N) :
    (c4_maxBrCard N 3 : ℝ) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 3) + 2 := by
  refine c4_maxBrCard_real_le_of_forall N 3 _ (by positivity) ?_
  intro A hA hBr
  exact c4_b3_card_le_real N hN A hA hBr

lemma c4_br_card_le_real (r N : ℕ) (hr : 1 ≤ r)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet r A) :
    (A.card : ℝ) ≤ ((r.factorial * r : ℕ) : ℝ) ^ (1 / (r : ℝ)) * (N : ℝ) ^ (1 / (r : ℝ)) := by
  have hnat := c3_card_pow_le_of_isBrSet r N hr A hA hBr
  have hpow : (A.card : ℝ) ^ r ≤ ((r.factorial * r : ℕ) : ℝ) * (N : ℝ) := by
    have h1 : A.card ^ r ≤ (r.factorial * r) * N := by
      simpa only [mul_assoc] using hnat
    exact_mod_cast h1
  have hrpow := c3_le_rpow_of_pow_le r hr (Nat.cast_nonneg _) hpow
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hrpow
  exact hrpow

lemma c4_maxBrCard_le_const_rpow (r N : ℕ) (hr : 1 ≤ r) :
    (c4_maxBrCard N r : ℝ) ≤ ((r.factorial * r : ℕ) : ℝ) ^ (1 / (r : ℝ)) * (N : ℝ) ^ (1 / (r : ℝ)) := by
  refine c4_maxBrCard_real_le_of_forall N r _ (by positivity) ?_
  intro A hA hBr
  exact c4_br_card_le_real r N hr A hA hBr

lemma c4_rpow_div_two_le_maxBrCard (r N : ℕ) (hr : 2 ≤ r) (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / (r : ℝ)) / 2 < (c4_maxBrCard N r : ℝ) := by
  rcases c3_exists_br_general_N r N hr hN with ⟨A, hAsub, hAbr, hNlt⟩
  have hAcard_le : A.card ≤ c4_maxBrCard N r := c4_le_maxBrCard_of_isBrSet N r A hAsub hAbr
  have hlt_nat : N < (2 * c4_maxBrCard N r) ^ r := by
    have hmono : (2 * A.card) ^ r ≤ (2 * c4_maxBrCard N r) ^ r :=
      Nat.pow_le_pow_left (by omega) r
    omega
  have hlt_real : (N : ℝ) < (2 * (c4_maxBrCard N r : ℝ)) ^ r := by
    exact_mod_cast hlt_nat
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hinv_pos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
  have hrpow_lt : (N : ℝ) ^ (1 / (r : ℝ)) < ((2 * (c4_maxBrCard N r : ℝ)) ^ r) ^ (1 / (r : ℝ)) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg N) hlt_real hinv_pos
  have hrhs : ((2 * (c4_maxBrCard N r : ℝ)) ^ r) ^ (1 / (r : ℝ)) = 2 * (c4_maxBrCard N r : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hmul : (r : ℝ) * (1 / (r : ℝ)) = 1 := mul_one_div_cancel hr_pos.ne'
    rw [hmul, Real.rpow_one]
  rw [hrhs] at hrpow_lt
  linarith

lemma c4_br_disjoint_split_bound (p q N : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (_hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet (p + q) A) :
    Nat.choose A.card p * Nat.choose (A.card - p) q ≤ (p + q) * N := by
  let P : Finset (Finset ℕ × Finset ℕ) :=
    (A.powersetCard p ×ˢ A.powersetCard q).filter (fun st => Disjoint st.1 st.2)
  have hP_card : P.card = Nat.choose A.card p * Nat.choose (A.card - p) q := by
    have hbij : P.card = ∑ S ∈ A.powersetCard p, ((A \ S).powersetCard q).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun st _ => ⟨st.1, st.2⟩) ?_ ?_ ?_
      · intro st hst
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, P] at hst
        simp only [Finset.mem_sigma, Finset.mem_powersetCard]
        refine ⟨hst.1.1, ?_, hst.1.2.2⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hst.1.2.1 hx, Finset.disjoint_right.mp hst.2 hx⟩
      · intro st₁ _ st₂ _ h
        rcases st₁ with ⟨S₁, T₁⟩
        rcases st₂ with ⟨S₂, T₂⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro st hst
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hst
        refine ⟨(st.1, st.2), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, P]
        refine ⟨⟨hst.1, hst.2.1.trans Finset.sdiff_subset, hst.2.2⟩, ?_⟩
        exact Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp (hst.2.1 hx)).2
    rw [hbij]
    have hconst : ∀ S ∈ A.powersetCard p, ((A \ S).powersetCard q).card = Nat.choose (A.card - p) q := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [Finset.card_powersetCard]
      have hsdiff : (A \ S).card + S.card = A.card := Finset.card_sdiff_add_card_eq_card hS.1
      have hcard : (A \ S).card = A.card - p := by omega
      rw [hcard]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  have hsum_bounds : ∀ (k : ℕ) (S : Finset ℕ), S ∈ A.powersetCard k →
      k ≤ ∑ x ∈ S, x ∧ ∑ x ∈ S, x ≤ k * N := by
    intro k S hS
    rw [Finset.mem_powersetCard] at hS
    constructor
    · calc k = ∑ _x ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hS.2]
        _ ≤ ∑ x ∈ S, x := Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hA (hS.1 hx))).1
    · calc ∑ x ∈ S, x ≤ ∑ _x ∈ S, N := Finset.sum_le_sum fun x hx => (Finset.mem_Icc.mp (hA (hS.1 hx))).2
        _ = k * N := by rw [Finset.sum_const, smul_eq_mul, hS.2]
  let f : Finset ℕ × Finset ℕ → ℕ := fun st => (∑ x ∈ st.1, x) + q * N - ∑ y ∈ st.2, y
  have hinj : Set.InjOn f P := by
    intro st₁ hst₁ st₂ hst₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, P] at hst₁ hst₂
    have h1S := hsum_bounds p st₁.1 hst₁.1.1
    have h1T := hsum_bounds q st₁.2 hst₁.1.2
    have h2S := hsum_bounds p st₂.1 hst₂.1.1
    have h2T := hsum_bounds q st₂.2 hst₂.1.2
    have hsum : (∑ x ∈ st₁.1, x) + ∑ y ∈ st₂.2, y = (∑ x ∈ st₂.1, x) + ∑ y ∈ st₁.2, y := by
      simp only [f] at hfeq
      omega
    have h1S' := Finset.mem_powersetCard.mp hst₁.1.1
    have h1T' := Finset.mem_powersetCard.mp hst₁.1.2
    have h2S' := Finset.mem_powersetCard.mp hst₂.1.1
    have h2T' := Finset.mem_powersetCard.mp hst₂.1.2
    let m₁ : Multiset ℕ := st₁.1.val + st₂.2.val
    let m₂ : Multiset ℕ := st₂.1.val + st₁.2.val
    have hm_eq : m₁ = m₂ := by
      apply hBr m₁ m₂
      · simp only [m₁, Multiset.card_add]
        exact congrArg₂ (· + ·) h1S'.2 h2T'.2
      · simp only [m₂, Multiset.card_add]
        exact congrArg₂ (· + ·) h2S'.2 h1T'.2
      · intro x hx
        simp only [m₁, Multiset.mem_add, Finset.mem_val] at hx
        rcases hx with hx | hx
        · exact h1S'.1 hx
        · exact h2T'.1 hx
      · intro x hx
        simp only [m₂, Multiset.mem_add, Finset.mem_val] at hx
        rcases hx with hx | hx
        · exact h2S'.1 hx
        · exact h1T'.1 hx
      · simp only [m₁, m₂, Multiset.sum_add]
        have hv : ∀ S : Finset ℕ, S.val.sum = ∑ x ∈ S, x := fun S => by
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
        rw [hv, hv, hv, hv]
        exact hsum
    have hS_sub : st₁.1 ⊆ st₂.1 := by
      intro x hx
      have hxm1 : x ∈ m₁ := Multiset.mem_add.mpr (Or.inl hx)
      rw [hm_eq] at hxm1
      rcases Multiset.mem_add.mp hxm1 with h | h
      · exact h
      · exact absurd h (Finset.disjoint_left.mp hst₁.2 hx)
    have hS_eq : st₁.1 = st₂.1 :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hT_val : st₂.2.val = st₁.2.val := by
      have h' : st₁.1.val + st₂.2.val = st₁.1.val + st₁.2.val := by
        simpa only [m₁, m₂, hS_eq] using hm_eq
      exact add_left_cancel h'
    exact Prod.ext hS_eq (Finset.val_injective hT_val.symm)
  have hsub : P.image f ⊆ Finset.Icc 1 ((p + q) * N) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨st, hst, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, P] at hst
    have hS := hsum_bounds p st.1 hst.1.1
    have hT := hsum_bounds q st.2 hst.1.2
    simp only [Finset.mem_Icc, f]
    have hmul : (p + q) * N = p * N + q * N := by ring
    omega
  have hcard_le : P.card ≤ (p + q) * N := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at h1
    omega
  omega

lemma c4_br_disjoint_split_pow_bound (p q N : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet (p + q) A) :
    (A.card - (p + q - 1)) ^ (p + q) ≤ p.factorial * q.factorial * ((p + q) * N) := by
  have hsplit := c4_br_disjoint_split_bound p q N hp hq hN A hA hBr
  have hpow_le : ∀ n k : ℕ, (n - (k - 1)) ^ k ≤ k.factorial * Nat.choose n k := by
    intro n k
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      have hsub : n - (k + 1 - 1) = n - k := by omega
      rw [hsub]
      have h1 : (n - k) ^ k ≤ (n - (k - 1)) ^ k := Nat.pow_le_pow_left (by omega) k
      exact Nat.mul_le_mul_left (n - k) (le_trans h1 ih)
  have h1 : (A.card - (p + q - 1)) ^ p ≤ p.factorial * Nat.choose A.card p := by
    have hmono : (A.card - (p + q - 1)) ^ p ≤ (A.card - (p - 1)) ^ p :=
      Nat.pow_le_pow_left (by omega) p
    exact le_trans hmono (hpow_le A.card p)
  have h2 : (A.card - (p + q - 1)) ^ q ≤ q.factorial * Nat.choose (A.card - p) q := by
    have hsub : (A.card - p) - (q - 1) = A.card - (p + q - 1) := by omega
    rw [← hsub]
    exact hpow_le (A.card - p) q
  calc (A.card - (p + q - 1)) ^ (p + q)
      = (A.card - (p + q - 1)) ^ p * (A.card - (p + q - 1)) ^ q := pow_add _ p q
    _ ≤ (p.factorial * Nat.choose A.card p) * (q.factorial * Nat.choose (A.card - p) q) :=
        Nat.mul_le_mul h1 h2
    _ = p.factorial * q.factorial * (Nat.choose A.card p * Nat.choose (A.card - p) q) := by ring
    _ ≤ p.factorial * q.factorial * ((p + q) * N) := Nat.mul_le_mul_left _ hsplit

lemma c4_br_disjoint_split_real (p q N : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet (p + q) A) :
    (A.card : ℝ) ≤
      ((p.factorial * q.factorial * (p + q) : ℕ) : ℝ) ^ (1 / ((p + q : ℕ) : ℝ)) *
        (N : ℝ) ^ (1 / ((p + q : ℕ) : ℝ)) + ((p + q - 1 : ℕ) : ℝ) := by
  by_cases hle : A.card ≤ p + q - 1
  · have h1 : (A.card : ℝ) ≤ ((p + q - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    have h2 : (0 : ℝ) ≤
        ((p.factorial * q.factorial * (p + q) : ℕ) : ℝ) ^ (1 / ((p + q : ℕ) : ℝ)) *
          (N : ℝ) ^ (1 / ((p + q : ℕ) : ℝ)) := by positivity
    linarith
  · have hpow_nat := c4_br_disjoint_split_pow_bound p q N hp hq hN A hA hBr
    have hpow_nat' : (A.card - (p + q - 1)) ^ (p + q) ≤ (p.factorial * q.factorial * (p + q)) * N := by
      simpa only [mul_assoc] using hpow_nat
    have hpow_real : ((A.card - (p + q - 1) : ℕ) : ℝ) ^ (p + q) ≤
        ((p.factorial * q.factorial * (p + q) : ℕ) : ℝ) * (N : ℝ) := by
      exact_mod_cast hpow_nat'
    have hrpow := c3_le_rpow_of_pow_le (p + q) (by omega) (Nat.cast_nonneg _) hpow_real
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hrpow
    have hcast : ((A.card - (p + q - 1) : ℕ) : ℝ) = (A.card : ℝ) - ((p + q - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : p + q - 1 ≤ A.card)]
    rw [hcast] at hrpow
    linarith

lemma c4_b4_card_le_real (N : ℕ) (hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet 4 A) :
    (A.card : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) + 3 := by
  have h := c4_br_disjoint_split_real 2 2 N (by omega) (by omega) hN A hA hBr
  have h16 : (((Nat.factorial 2 * Nat.factorial 2 * (2 + 2) : ℕ) : ℝ) ^ (1 / ((2 + 2 : ℕ) : ℝ))) = 2 := by
    have hval : ((Nat.factorial 2 * Nat.factorial 2 * (2 + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by
      norm_num [Nat.factorial]
    rw [hval, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hexp : (1 / ((2 + 2 : ℕ) : ℝ)) = (1 : ℝ) / 4 := by norm_num
  have h3 : ((2 + 2 - 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [h16, hexp, h3] at h
  exact h

lemma c4_maxBrCard_disjoint_split_real (p q N : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N) :
    (c4_maxBrCard N (p + q) : ℝ) ≤
      ((p.factorial * q.factorial * (p + q) : ℕ) : ℝ) ^ (1 / ((p + q : ℕ) : ℝ)) *
        (N : ℝ) ^ (1 / ((p + q : ℕ) : ℝ)) + ((p + q - 1 : ℕ) : ℝ) := by
  refine c4_maxBrCard_real_le_of_forall N (p + q) _ (by positivity) ?_
  intro A hA hBr
  exact c4_br_disjoint_split_real p q N hp hq hN A hA hBr

lemma c4_maxBrCard_b2_le_real (N : ℕ) (hN : 1 ≤ N) :
    (c4_maxBrCard N 2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  refine c4_maxBrCard_real_le_of_forall N 2 _ (by positivity) ?_
  intro A hA hBr
  exact c4_b2_erdos_turan_real N hN A hA hBr

lemma c4_maxBrCard_b4_le_real (N : ℕ) (hN : 1 ≤ N) :
    (c4_maxBrCard N 4 : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) + 3 := by
  refine c4_maxBrCard_real_le_of_forall N 4 _ (by positivity) ?_
  intro A hA hBr
  exact c4_b4_card_le_real N hN A hA hBr

lemma c4_maxBrCard_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (r : ℕ) :
    c4_maxBrCard N₁ r ≤ c4_maxBrCard N₂ r := by
  refine c4_maxBrCard_le_of_forall N₁ r (c4_maxBrCard N₂ r) ?_
  intro A hA hBr
  exact c4_le_maxBrCard_of_isBrSet N₂ r A (hA.trans (Finset.Icc_subset_Icc_right hN)) hBr

lemma c4_maxBrCard_prime_pow_ge (p r : ℕ) (hp : p.Prime) (hr : 2 ≤ r) :
    p ≤ c4_maxBrCard (p ^ r) r := by
  rcases c2_exists_br_prime p r hp hr with ⟨A, hAsub, hAcard, hAbr⟩
  have hle := c4_le_maxBrCard_of_isBrSet (p ^ r) r A
    (hAsub.trans (Finset.Icc_subset_Icc_right (by omega))) hAbr
  omega

lemma c4_maxBrCard_sandwich (r N : ℕ) (hr : 2 ≤ r) (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / (r : ℝ)) / 2 < (c4_maxBrCard N r : ℝ) ∧
    (c4_maxBrCard N r : ℝ) ≤ ((r.factorial * r : ℕ) : ℝ) ^ (1 / (r : ℝ)) * (N : ℝ) ^ (1 / (r : ℝ)) :=
  ⟨c4_rpow_div_two_le_maxBrCard r N hr hN, c4_maxBrCard_le_const_rpow r N (by omega)⟩

lemma c4_isBrSet_subset (r : ℕ) {A B : Finset ℕ} (hAB : A ⊆ B) (hBr : c4_isBrSet r B) :
    c4_isBrSet r A :=
  fun m₁ m₂ hm₁ hm₂ hA₁ hA₂ hsum =>
    hBr m₁ m₂ hm₁ hm₂ (fun x hx => hAB (hA₁ x hx)) (fun x hx => hAB (hA₂ x hx)) hsum

lemma c4_b5_card_le_real (N : ℕ) (hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet 5 A) :
    (A.card : ℝ) ≤ (60 : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 5) + 4 := by
  have h := c4_br_disjoint_split_real 3 2 N (by omega) (by omega) hN A hA hBr
  have h60 : ((Nat.factorial 3 * Nat.factorial 2 * (3 + 2) : ℕ) : ℝ) = 60 := by
    norm_num [Nat.factorial]
  have hexp : (1 / ((3 + 2 : ℕ) : ℝ)) = (1 : ℝ) / 5 := by norm_num
  have h4 : ((3 + 2 - 1 : ℕ) : ℝ) = 4 := by norm_num
  rw [h60, hexp, h4] at h
  exact h

lemma c4_b6_card_le_real (N : ℕ) (hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hBr : c4_isBrSet 6 A) :
    (A.card : ℝ) ≤ (216 : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 6) + 5 := by
  have h := c4_br_disjoint_split_real 3 3 N (by omega) (by omega) hN A hA hBr
  have h216 : ((Nat.factorial 3 * Nat.factorial 3 * (3 + 3) : ℕ) : ℝ) = 216 := by
    norm_num [Nat.factorial]
  have hexp : (1 / ((3 + 3 : ℕ) : ℝ)) = (1 : ℝ) / 6 := by norm_num
  have h5 : ((3 + 3 - 1 : ℕ) : ℝ) = 5 := by norm_num
  rw [h216, hexp, h5] at h
  exact h

lemma c5_isBrSet_pred (r : ℕ) (A : Finset ℕ) (hBr : c4_isBrSet (r + 1) A) :
    c4_isBrSet r A := by
  intro m₁ m₂ hm₁ hm₂ hA₁ hA₂ hsum
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have h1 : m₁ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (fun x hx => by
      have := hA₁ x hx; simp at this)
    have h2 : m₂ = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (fun x hx => by
      have := hA₂ x hx; simp at this)
    rw [h1, h2]
  · have hcons := hBr (a₀ ::ₘ m₁) (a₀ ::ₘ m₂)
      (by simp [hm₁]) (by simp [hm₂])
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact ha₀
        · exact hA₁ x hx')
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact ha₀
        · exact hA₂ x hx')
      (by simp [hsum])
    exact (Multiset.cons_inj_right a₀).mp hcons

lemma c5_isBrSet_mono {s r : ℕ} (hsr : s ≤ r) (A : Finset ℕ) (hBr : c4_isBrSet r A) :
    c4_isBrSet s A := by
  induction hsr with
  | refl => exact hBr
  | step _ ih => exact ih (c5_isBrSet_pred _ A hBr)

lemma c5_b2k_disjoint_diff_inj (k : ℕ) (A : Finset ℕ) (hBr : c4_isBrSet (2 * k) A)
    {m₁ m₂ m₁' m₂' : Multiset ℕ}
    (hm₁ : m₁.card = k) (hm₂ : m₂.card = k) (hm₁' : m₁'.card = k) (hm₂' : m₂'.card = k)
    (hA₁ : ∀ x ∈ m₁, x ∈ A) (hA₂ : ∀ x ∈ m₂, x ∈ A)
    (hA₁' : ∀ x ∈ m₁', x ∈ A) (hA₂' : ∀ x ∈ m₂', x ∈ A)
    (hdisj : ∀ x ∈ m₁, x ∉ m₂)
    (hsum : m₁.sum + m₂'.sum = m₁'.sum + m₂.sum) :
    m₁ = m₁' ∧ m₂ = m₂' := by
  have heq : m₁ + m₂' = m₁' + m₂ := by
    apply hBr (m₁ + m₂') (m₁' + m₂)
    · simp [hm₁, hm₂', two_mul]
    · simp [hm₁', hm₂, two_mul]
    · intro x hx
      rcases Multiset.mem_add.mp hx with h | h
      · exact hA₁ x h
      · exact hA₂' x h
    · intro x hx
      rcases Multiset.mem_add.mp hx with h | h
      · exact hA₁' x h
      · exact hA₂ x h
    · simp [hsum]
  have hle : m₁ ≤ m₁' := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ m₁
    · have h0 : Multiset.count x m₂ = 0 := Multiset.count_eq_zero.mpr (hdisj x hx)
      have hc := congrArg (Multiset.count x) heq
      simp only [Multiset.count_add, h0, add_zero] at hc
      omega
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le _
  have hm1_eq : m₁ = m₁' := Multiset.eq_of_le_of_card_le hle (by omega)
  subst hm1_eq
  exact ⟨rfl, (add_left_cancel heq).symm⟩
