import Mathlib

/-!
# Erdős Problem #155 — Lindström's `√N + N^{1/4} + 1` Upper Bound, Golomb-Span Equivalence & Small-Step Closures

Standalone, Mathlib-only Lean 4 formalization of **60 kernel-verified declarations**
(`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
proved across 2 tranches (`10` cycles) in the autonomous `proof_harness` campaign on
**Erdős Problem #155**: for `F(N) = maxSidonSubsetCard {1, ..., N}`, is `F(N + k) ≤ F(N) + 1`
for every `k ≥ 1` and all sufficiently large `N`?

## Headline Verified Theorems Included
- **Lindström (1969) Upper Bound:** `c3_lindstrom_real_bound` (`F(N) ≤ √N + N^{1/4} + 1`).
- **Exact Small-Step Closures (`k = 1, 2`) & Subadditivity:** `c2_F_add_one_le`, `c2_F_add_two_le`,
  `c3_F_add_two_eventually_le_add_one`, and `c2_F_add_le_F_add_F` (`F(N + k) ≤ F(N) + F(k)`).
- **Exact Zero-Loss Golomb-Span Equivalence:** `c3_golombSpan`, `c3_golombSpan_gap_ge_two`, and
  `c3_target_iff_golombSpan_gap_tendsto` (`(∀ k ≥ 1, ∀ᶠ N, F(N+k) ≤ F(N)+1) ↔ (∀ k ≥ 1, ∃ m₀, ∀ m ≥ m₀, k ≤ G(m+1) - G(m))`).
- **Dual-Window Obstruction & Endpoint Rigidity:** `c4_k_jump_dual_window_obstruction`,
  `c2_k3_extremal_endpoint_profile`, and `c3_sidon_window_missing_diff_bound`.

> **Honest Status:** Erdős Problem #155 remains open even for `k = 3` (`G(m+1) - G(m) ≥ 3` eventually).
> All 60 theorems below are unconditionally proved in Lean 4 against Mathlib only.
-/

set_option linter.unusedVariables false

/-- A Sidon (`B₂[1]`) set in a commutative additive monoid. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → i₁ = j₁ ∧ i₂ = j₂ ∨ i₁ = j₂ ∧ i₂ = j₁

open Classical in
/-- Maximum cardinality of a Sidon subset of a finset `A`. -/
noncomputable def Finset.maxSidonSubsetCard {α : Type*} [AddCommMonoid α] (A : Finset α)
    [DecidableEq α] : ℕ :=
  (A.powerset.filter (fun B : Finset α => IsSidon (B : Set α))).sup Finset.card

namespace Erdos155

/-- Maximum cardinality of a Sidon subset of `{1, ..., N}`. -/
@[reducible] noncomputable def F (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).maxSidonSubsetCard

end Erdos155


lemma c1_isSidon_subset {α : Type*} [AddCommMonoid α] {A B : Set α}
    (hB : IsSidon B) (hAB : A ⊆ B) : IsSidon A := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
  exact hB i₁ (hAB hi₁) j₁ (hAB hj₁) i₂ (hAB hi₂) j₂ (hAB hj₂) h

lemma c1_isSidon_empty {α : Type*} [AddCommMonoid α] : IsSidon (∅ : Set α) := by
  intro i₁ hi₁
  exact False.elim hi₁

lemma c1_isSidon_singleton {α : Type*} [AddCommMonoid α] (a : α) : IsSidon ({a} : Set α) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ _
  simp only [Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
  left
  exact ⟨hi₁.trans hj₁.symm, hi₂.trans hj₂.symm⟩

lemma c1_le_maxSidonSubsetCard {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {A B : Finset α} (hBA : B ⊆ A) (hB : IsSidon (B : Set α)) :
    B.card ≤ A.maxSidonSubsetCard := by
  classical
  unfold Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hB⟩)

lemma c1_isSidon_diff_eq {A : Set ℕ} (hA : IsSidon A)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A)
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hd : a₂ - a₁ = b₂ - b₁) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  have hsum : a₂ + b₁ = b₂ + a₁ := by omega
  rcases hA a₂ ha₂ b₂ hb₂ b₁ hb₁ a₁ ha₁ hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h2.symm, h1⟩
  · omega

lemma c1_isSidon_image_add_left {A : Set ℕ} (hA : IsSidon A) (c : ℕ) :
    IsSidon ((fun x => c + x) '' A) := by
  rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨j₁, hj₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ h
  dsimp only at h
  have h' : i₁ + i₂ = j₁ + j₂ := by omega
  rcases hA i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by rw [h1], by rw [h2]⟩
  · right; exact ⟨by rw [h1], by rw [h2]⟩

lemma c1_isSidon_image_sub_right {A : Set ℕ} (hA : IsSidon A) (c : ℕ)
    (hc : ∀ x ∈ A, c ≤ x) :
    IsSidon ((fun x => x - c) '' A) := by
  rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨j₁, hj₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ h
  dsimp only at h
  have h1 := hc i₁ hi₁
  have h2 := hc j₁ hj₁
  have h3 := hc i₂ hi₂
  have h4 := hc j₂ hj₂
  have h' : i₁ + i₂ = j₁ + j₂ := by omega
  rcases hA i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; exact ⟨by rw [e1], by rw [e2]⟩
  · right; exact ⟨by rw [e1], by rw [e2]⟩

lemma c1_isSidon_image_reflect {A : Set ℕ} (hA : IsSidon A) (M : ℕ)
    (hM : ∀ x ∈ A, x ≤ M) :
    IsSidon ((fun x => M - x) '' A) := by
  rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨j₁, hj₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ h
  dsimp only at h
  have h1 := hM i₁ hi₁
  have h2 := hM j₁ hj₁
  have h3 := hM i₂ hi₂
  have h4 := hM j₂ hj₂
  have h' : i₁ + i₂ = j₁ + j₂ := by omega
  rcases hA i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; exact ⟨by rw [e1], by rw [e2]⟩
  · right; exact ⟨by rw [e1], by rw [e2]⟩

lemma c1_exists_isSidon_card_eq_maxSidonSubsetCard {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A : Finset α) :
    ∃ B ⊆ A, IsSidon (B : Set α) ∧ B.card = A.maxSidonSubsetCard := by
  classical
  have hemp : IsSidon ((∅ : Finset α) : Set α) := by
    rw [Finset.coe_empty]
    exact c1_isSidon_empty
  have hne : ({B ∈ A.powerset | IsSidon (B : Set α)} : Finset (Finset α)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), hemp⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rcases Finset.mem_filter.mp hBmem with ⟨hBpow, hBsid⟩
  exact ⟨B, Finset.mem_powerset.mp hBpow, hBsid, hBmax.symm⟩

lemma c1_maxSidonSubsetCard_mono {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {A B : Finset α} (hAB : A ⊆ B) :
    A.maxSidonSubsetCard ≤ B.maxSidonSubsetCard := by
  obtain ⟨S, hSA, hSsid, hScard⟩ := c1_exists_isSidon_card_eq_maxSidonSubsetCard A
  rw [← hScard]
  exact c1_le_maxSidonSubsetCard (hSA.trans hAB) hSsid

lemma c1_maxSidonSubsetCard_le_card {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A : Finset α) : A.maxSidonSubsetCard ≤ A.card := by
  obtain ⟨S, hSA, _, hScard⟩ := c1_exists_isSidon_card_eq_maxSidonSubsetCard A
  rw [← hScard]
  exact Finset.card_le_card hSA

lemma c1_maxSidonSubsetCard_union_le {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A B : Finset α) :
    (A ∪ B).maxSidonSubsetCard ≤ A.maxSidonSubsetCard + B.maxSidonSubsetCard := by
  obtain ⟨S, hSAB, hSsid, hScard⟩ := c1_exists_isSidon_card_eq_maxSidonSubsetCard (A ∪ B)
  have h1 : (S ∩ A).card ≤ A.maxSidonSubsetCard :=
    c1_le_maxSidonSubsetCard Finset.inter_subset_right
      (c1_isSidon_subset hSsid (by simp only [Finset.coe_inter]; exact Set.inter_subset_left))
  have h2 : (S ∩ B).card ≤ B.maxSidonSubsetCard :=
    c1_le_maxSidonSubsetCard Finset.inter_subset_right
      (c1_isSidon_subset hSsid (by simp only [Finset.coe_inter]; exact Set.inter_subset_left))
  have hsub : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
    intro x hx
    rcases Finset.mem_union.mp (hSAB hx) with hxA | hxB
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxB⟩)
  have hcard : S.card ≤ (S ∩ A).card + (S ∩ B).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma c1_F_mono : Monotone Erdos155.F := by
  intro a b hab
  exact c1_maxSidonSubsetCard_mono (Finset.Icc_subset_Icc_right hab)

lemma c1_F_zero : Erdos155.F 0 = 0 := by
  have h := c1_maxSidonSubsetCard_le_card (Finset.Icc 1 0)
  simp only [Nat.card_Icc] at h
  change Erdos155.F 0 ≤ 0 at h
  omega

lemma c1_F_one : Erdos155.F 1 = 1 := by
  have hle : Erdos155.F 1 ≤ 1 := by
    have h := c1_maxSidonSubsetCard_le_card (Finset.Icc 1 1)
    simpa [Erdos155.F] using h
  have hge : 1 ≤ Erdos155.F 1 := by
    have h1 : ({1} : Finset ℕ) ⊆ Finset.Icc 1 1 := by intro x hx; simpa using hx
    have hs : IsSidon (({1} : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_singleton]
      exact c1_isSidon_singleton 1
    have h := c1_le_maxSidonSubsetCard h1 hs
    simpa [Erdos155.F] using h
  omega

lemma c1_F_le (N : ℕ) : Erdos155.F N ≤ N := by
  have h := c1_maxSidonSubsetCard_le_card (Finset.Icc 1 N)
  simp only [Nat.card_Icc] at h
  change Erdos155.F N ≤ N + 1 - 1 at h
  omega

lemma c1_pow2_add_eq {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have h_le : ∀ {x y u v : ℕ}, x ≤ y → u ≤ v → x < u → 2 ^ x + 2 ^ y ≠ 2 ^ u + 2 ^ v := by
    intro x y u v hxy huv hxu heq
    have hd1 : 2 ^ (x + 1) ∣ 2 ^ u := Nat.pow_dvd_pow 2 hxu
    have hd2 : 2 ^ (x + 1) ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
    have hd_rhs : 2 ^ (x + 1) ∣ 2 ^ u + 2 ^ v := dvd_add hd1 hd2
    rw [← heq] at hd_rhs
    by_cases hxy' : x = y
    · subst hxy'
      have h1 : 2 ^ x + 2 ^ x = 2 ^ (x + 1) := by ring
      have h2 : 2 ^ (x + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hxu
      have h3 : 2 ^ (x + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 0 < 2 ^ (x + 1) := by positivity
      omega
    · have hxy_lt : x + 1 ≤ y := by omega
      have hdy : 2 ^ (x + 1) ∣ 2 ^ y := Nat.pow_dvd_pow 2 hxy_lt
      have hdx : 2 ^ (x + 1) ∣ 2 ^ x := (Nat.dvd_add_left hdy).mp hd_rhs
      have hle' : 2 ^ (x + 1) ≤ 2 ^ x := Nat.le_of_dvd (by positivity) hdx
      have hlt' : 2 ^ x < 2 ^ (x + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
  have hac : a = c := by
    rcases lt_trichotomy a c with hlt | heq | hgt
    · exact False.elim (h_le hab hcd hlt h)
    · exact heq
    · exact False.elim (h_le hcd hab hgt h.symm)
  subst hac
  have hbd : 2 ^ b = 2 ^ d := by omega
  exact ⟨rfl, Nat.pow_right_injective (by omega : 2 ≤ 2) hbd⟩

lemma c1_isSidon_pow2_set : IsSidon (Set.range (fun n : ℕ => 2 ^ n)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ _ ⟨b, rfl⟩ _ ⟨d, rfl⟩ h
  dsimp only at h
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rcases c1_pow2_add_eq hab hcd h with ⟨rfl, rfl⟩
    left; exact ⟨rfl, rfl⟩
  · have h' : 2 ^ a + 2 ^ b = 2 ^ d + 2 ^ c := by omega
    rcases c1_pow2_add_eq hab hdc h' with ⟨rfl, rfl⟩
    right; exact ⟨rfl, rfl⟩
  · have h' : 2 ^ b + 2 ^ a = 2 ^ c + 2 ^ d := by omega
    rcases c1_pow2_add_eq hba hcd h' with ⟨rfl, rfl⟩
    right; exact ⟨rfl, rfl⟩
  · have h' : 2 ^ b + 2 ^ a = 2 ^ d + 2 ^ c := by omega
    rcases c1_pow2_add_eq hba hdc h' with ⟨rfl, rfl⟩
    left; exact ⟨rfl, rfl⟩

lemma c2_sidon_endpoint_collision {A : Finset ℕ} {a₁ a₂ b₁ b₂ : ℕ}
    (hs : IsSidon (A : Set ℕ)) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (ha : a₁ < a₂) (hb : b₁ < b₂)
    (hsep : a₁ < b₁) : a₂ - a₁ ≠ b₂ - b₁ := by
  intro hd
  have h := c1_isSidon_diff_eq hs ha₁ ha₂ hb₁ hb₂ ha hb hd
  omega

lemma c2_maxSidonSubsetCard_Icc_shift (a N : ℕ) :
    (Finset.Icc (a + 1) (a + N)).maxSidonSubsetCard = Erdos155.F N := by
  apply le_antisymm
  · obtain ⟨B, hBsub, hBsid, hBcard⟩ :=
      c1_exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc (a + 1) (a + N))
    let B' := B.image (fun x => x - a)
    have hB'sub : B' ⊆ Finset.Icc 1 N := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_Icc.mp (hBsub hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hB'sid : IsSidon (B' : Set ℕ) := by
      rw [Finset.coe_image]
      exact c1_isSidon_image_sub_right hBsid a fun x hx =>
        le_trans (by omega) (Finset.mem_Icc.mp (hBsub hx)).1
    have hcard : B'.card = B.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := Finset.mem_Icc.mp (hBsub hx)
      have hy' := Finset.mem_Icc.mp (hBsub hy)
      omega
    have hle := c1_le_maxSidonSubsetCard hB'sub hB'sid
    dsimp only [Erdos155.F]
    omega
  · obtain ⟨B, hBsub, hBsid, hBcard⟩ :=
      c1_exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 N)
    let B' := B.image (fun x => a + x)
    have hB'sub : B' ⊆ Finset.Icc (a + 1) (a + N) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_Icc.mp (hBsub hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hB'sid : IsSidon (B' : Set ℕ) := by
      rw [Finset.coe_image]
      exact c1_isSidon_image_add_left hBsid a
    have hcard : B'.card = B.card := by
      apply Finset.card_image_of_injOn
      intro x _ y _ hxy
      dsimp only at hxy
      omega
    have hle := c1_le_maxSidonSubsetCard hB'sub hB'sid
    dsimp only [Erdos155.F]
    omega

lemma c2_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  zify
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    have h1 : ∀ i j : ι, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (f i : ℤ) ^ 2 + (f j : ℤ) ^ 2 - 2 * ((f i : ℤ) * (f j : ℤ)) := fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

lemma c2_two_mul_sum_Icc_sub (n : ℕ) :
    2 * ∑ d ∈ Finset.Icc 1 n, (n + 1 - d) = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hstep : ∑ d ∈ Finset.Icc 1 k, (k + 1 + 1 - d) =
        (∑ d ∈ Finset.Icc 1 k, (k + 1 - d)) + k := by
      have hcongr : ∑ d ∈ Finset.Icc 1 k, (k + 1 + 1 - d) =
          ∑ d ∈ Finset.Icc 1 k, ((k + 1 - d) + 1) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.mem_Icc] at hd
        omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      omega
    rw [hstep]
    have hlast : k + 1 + 1 - (k + 1) = 1 := by omega
    rw [hlast]
    nlinarith

lemma c2_card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬p x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma c2_F_add_le_F_add_F (N k : ℕ) :
    Erdos155.F (N + k) ≤ Erdos155.F N + Erdos155.F k := by
  have hsub : Finset.Icc 1 (N + k) ⊆ Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + k) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  calc Erdos155.F (N + k)
      ≤ (Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + k)).maxSidonSubsetCard :=
        c1_maxSidonSubsetCard_mono hsub
    _ ≤ (Finset.Icc 1 N).maxSidonSubsetCard + (Finset.Icc (N + 1) (N + k)).maxSidonSubsetCard :=
        c1_maxSidonSubsetCard_union_le _ _
    _ = Erdos155.F N + Erdos155.F k := by
        rw [c2_maxSidonSubsetCard_Icc_shift N k]

lemma c2_sidon_shift_window_le {A : Finset ℕ} {N j : ℕ}
    (hs : IsSidon (A : Set ℕ)) :
    A.card ≤ Erdos155.F N + (A.filter (fun x => x ≤ j ∨ j + N < x)).card := by
  have hsplit := c2_card_filter_add_not A (fun x => j + 1 ≤ x ∧ x ≤ j + N)
  have hmid_sub : A.filter (fun x => j + 1 ≤ x ∧ x ≤ j + N) ⊆ Finset.Icc (j + 1) (j + N) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_Icc.mpr hx.2
  have hmid_sid : IsSidon ((A.filter (fun x => j + 1 ≤ x ∧ x ≤ j + N) : Finset ℕ) : Set ℕ) :=
    c1_isSidon_subset hs (by exact_mod_cast Finset.filter_subset _ A)
  have hmid_le : (A.filter (fun x => j + 1 ≤ x ∧ x ≤ j + N)).card ≤ Erdos155.F N := by
    calc (A.filter (fun x => j + 1 ≤ x ∧ x ≤ j + N)).card
        ≤ (Finset.Icc (j + 1) (j + N)).maxSidonSubsetCard :=
          c1_le_maxSidonSubsetCard hmid_sub hmid_sid
      _ = Erdos155.F N := c2_maxSidonSubsetCard_Icc_shift j N
  have hneg : A.filter (fun x => ¬(j + 1 ≤ x ∧ x ≤ j + N)) =
      A.filter (fun x => x ≤ j ∨ j + N < x) := by
    ext x
    simp only [Finset.mem_filter]
    constructor <;> intro ⟨hx, hp⟩ <;> exact ⟨hx, by omega⟩
  rw [hneg] at hsplit
  omega

lemma c2_F_add_two_le (N : ℕ) (hN : 1 ≤ N) :
    Erdos155.F (N + 2) ≤ Erdos155.F N + 1 := by
  by_contra hlt
  obtain ⟨A, hAsub, hAsid, hAcard⟩ :=
    c1_exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 (N + 2))
  have hF2 : Erdos155.F (N + 2) = A.card := hAcard.symm
  have hAcard' : Erdos155.F N + 2 ≤ A.card := by omega
  have h0 := c2_sidon_shift_window_le (N := N) (j := 0) hAsid
  have h2 := c2_sidon_shift_window_le (N := N) (j := 2) hAsid
  have hRsub : A.filter (fun x => x ≤ 0 ∨ 0 + N < x) ⊆ {N + 1, N + 2} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx' := Finset.mem_Icc.mp (hAsub hx.1)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hLsub : A.filter (fun x => x ≤ 2 ∨ 2 + N < x) ⊆ {1, 2} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx' := Finset.mem_Icc.mp (hAsub hx.1)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hReq : A.filter (fun x => x ≤ 0 ∨ 0 + N < x) = {N + 1, N + 2} := by
    apply Finset.eq_of_subset_of_card_le hRsub
    have : ({N + 1, N + 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  have hLeq : A.filter (fun x => x ≤ 2 ∨ 2 + N < x) = {1, 2} := by
    apply Finset.eq_of_subset_of_card_le hLsub
    have : ({1, 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  have h1 : 1 ∈ A := (Finset.mem_filter.mp (hLeq ▸ Finset.mem_insert_self 1 {2})).1
  have h2m : 2 ∈ A :=
    (Finset.mem_filter.mp (hLeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 2))).1
  have hN1 : N + 1 ∈ A :=
    (Finset.mem_filter.mp (hReq ▸ Finset.mem_insert_self (N + 1) {N + 2})).1
  have hN2 : N + 2 ∈ A :=
    (Finset.mem_filter.mp (hReq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (N + 2)))).1
  have hcol := c2_sidon_endpoint_collision hAsid h1 h2m hN1 hN2
    (by omega) (by omega) (by omega)
  omega

lemma c2_target_of_eventually_step_one
    (h_gap : ∀ k ≥ 3, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A ⊆ Finset.Icc 1 (N + k), IsSidon (A : Set ℕ) → A.card = Erdos155.F (N + k) →
        ∃ j ≤ k, (A.filter (fun x => x ≤ j ∨ j + N < x)).card ≤ 1) :
    True ↔ ∀ k ≥ 1, ∀ᶠ (N : ℕ) in Filter.atTop, Erdos155.F (N + k) ≤ Erdos155.F N + 1 := by
  constructor
  · intro _ k hk
    by_cases hk1 : k = 1
    · subst hk1
      exact Filter.Eventually.of_forall fun N => by
        have h := c2_F_add_le_F_add_F N 1
        rw [c1_F_one] at h
        exact h
    · by_cases hk2 : k = 2
      · subst hk2
        exact Filter.eventually_atTop.mpr ⟨1, fun N hN => c2_F_add_two_le N hN⟩
      · have hk3 : k ≥ 3 := by omega
        obtain ⟨N₀, hN₀⟩ := h_gap k hk3
        refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
        obtain ⟨A, hAsub, hAsid, hAcard⟩ :=
          c1_exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 (N + k))
        have hFcard : A.card = Erdos155.F (N + k) := hAcard
        obtain ⟨j, _, hj⟩ := hN₀ N hN A hAsub hAsid hFcard
        have hwin := c2_sidon_shift_window_le (N := N) (j := j) hAsid
        omega
  · intro _
    trivial

lemma c2_card_sq_eq_card_add_two_mul_pairs (W : Finset ℕ) :
    W.card ^ 2 = W.card + 2 * ((W ×ˢ W).filter (fun p => p.1 < p.2)).card := by
  have htot : (W ×ˢ W).card = W.card ^ 2 := by
    rw [Finset.card_product, sq]
  have hsplit1 := c2_card_filter_add_not (W ×ˢ W) (fun p => p.1 = p.2)
  have hdiag : ((W ×ˢ W).filter (fun p => p.1 = p.2)).card = W.card := by
    have heq : (W ×ˢ W).filter (fun p => p.1 = p.2) = W.image (fun x => (x, x)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
    rw [heq, Finset.card_image_of_injOn]
    intro x _ y _ hxy
    exact (Prod.mk.inj hxy).1
  have hsplit2 := c2_card_filter_add_not ((W ×ˢ W).filter (fun p => ¬p.1 = p.2)) (fun p => p.1 < p.2)
  have hlt_eq : ((W ×ˢ W).filter (fun p => ¬p.1 = p.2)).filter (fun p => p.1 < p.2) =
      (W ×ˢ W).filter (fun p => p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
    · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, by omega⟩, hlt⟩
  have hgt_eq : (((W ×ˢ W).filter (fun p => ¬p.1 = p.2)).filter (fun p => ¬p.1 < p.2)).card =
      ((W ×ˢ W).filter (fun p => p.1 < p.2)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      dsimp only at h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, by omega⟩
  rw [hlt_eq, hgt_eq] at hsplit2
  omega

lemma c2_F_add_one_le (N : ℕ) : Erdos155.F (N + 1) ≤ Erdos155.F N + 1 := by
  have h := c2_F_add_le_F_add_F N 1
  rw [c1_F_one] at h
  exact h

lemma c2_F_add_three_le (N : ℕ) (hN : 1 ≤ N) : Erdos155.F (N + 3) ≤ Erdos155.F N + 2 := by
  have h1 : Erdos155.F (N + 3) ≤ Erdos155.F (N + 2) + 1 := c2_F_add_one_le (N + 2)
  have h2 : Erdos155.F (N + 2) ≤ Erdos155.F N + 1 := c2_F_add_two_le N hN
  omega

lemma c2_k3_extremal_endpoint_profile {A : Finset ℕ} {N : ℕ}
    (hN : 2 ≤ N) (hAsub : A ⊆ Finset.Icc 1 (N + 3)) (hAsid : IsSidon (A : Set ℕ))
    (hcard : Erdos155.F N + 2 ≤ A.card) :
    (1 ∈ A ∧ 2 ∈ A ∧ 3 ∉ A ∧ N + 1 ∈ A ∧ N + 2 ∉ A ∧ N + 3 ∈ A) ∨
    (1 ∈ A ∧ 2 ∉ A ∧ 3 ∈ A ∧ N + 1 ∉ A ∧ N + 2 ∈ A ∧ N + 3 ∈ A) := by
  have h0 := c2_sidon_shift_window_le (N := N) (j := 0) hAsid
  have h1 := c2_sidon_shift_window_le (N := N) (j := 1) hAsid
  have h2 := c2_sidon_shift_window_le (N := N) (j := 2) hAsid
  have h3 := c2_sidon_shift_window_le (N := N) (j := 3) hAsid
  have hS0 : A.filter (fun x => x ≤ 0 ∨ 0 + N < x) ⊆ A ∩ {N + 1, N + 2, N + 3} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx' := Finset.mem_Icc.mp (hAsub hx.1)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hx.1, by omega⟩
  have hS1 : A.filter (fun x => x ≤ 1 ∨ 1 + N < x) ⊆ A ∩ {1, N + 2, N + 3} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx' := Finset.mem_Icc.mp (hAsub hx.1)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hx.1, by omega⟩
  have hS2 : A.filter (fun x => x ≤ 2 ∨ 2 + N < x) ⊆ A ∩ {1, 2, N + 3} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx' := Finset.mem_Icc.mp (hAsub hx.1)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hx.1, by omega⟩
  have hS3 : A.filter (fun x => x ≤ 3 ∨ 3 + N < x) ⊆ A ∩ {1, 2, 3} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx' := Finset.mem_Icc.mp (hAsub hx.1)
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hx.1, by omega⟩
  have hc0 : 2 ≤ (A ∩ {N + 1, N + 2, N + 3}).card := by
    have := Finset.card_le_card hS0; omega
  have hc1 : 2 ≤ (A ∩ {1, N + 2, N + 3}).card := by
    have := Finset.card_le_card hS1; omega
  have hc2 : 2 ≤ (A ∩ {1, 2, N + 3}).card := by
    have := Finset.card_le_card hS2; omega
  have hc3 : 2 ≤ (A ∩ {1, 2, 3}).card := by
    have := Finset.card_le_card hS3; omega
  have htriple : ∀ a b c : ℕ, a ≠ b → a ≠ c → b ≠ c →
      (A ∩ {a, b, c}).card = (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) +
      (if c ∈ A then 1 else 0) := by
    intro a b c hab hac hbc
    have hsub1 : A ∩ {a, b, c} = ({a, b, c} : Finset ℕ).filter (fun x => x ∈ A) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    rw [hsub1, Finset.card_filter, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp only [Finset.mem_singleton]; exact hbc
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hab rfl
      · exact hac rfl
  rw [htriple (N + 1) (N + 2) (N + 3) (by omega) (by omega) (by omega)] at hc0
  rw [htriple 1 (N + 2) (N + 3) (by omega) (by omega) (by omega)] at hc1
  rw [htriple 1 2 (N + 3) (by omega) (by omega) (by omega)] at hc2
  rw [htriple 1 2 3 (by omega) (by omega) (by omega)] at hc3
  have hpair_of_miss : ∀ {p q r : Prop} [Decidable p] [Decidable q] [Decidable r],
      2 ≤ (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) →
      ¬p → q ∧ r := by
    intro p q r _ _ _ h hnp
    by_cases hq : q <;> by_cases hr : r <;> simp only [hnp, hq, hr, ↓reduceIte] at h <;>
      first | omega | exact ⟨hq, hr⟩
  have h1m : 1 ∈ A := by
    by_contra h1n
    have ⟨h2m, h3m⟩ := hpair_of_miss hc3 h1n
    have ⟨hN2, hN3⟩ := hpair_of_miss hc1 h1n
    have := c2_sidon_endpoint_collision hAsid h2m h3m hN2 hN3 (by omega) (by omega) (by omega)
    omega
  have hN3m : N + 3 ∈ A := by
    by_contra hN3n
    have hc0' : 2 ≤ (if N + 3 ∈ A then 1 else 0) + (if N + 1 ∈ A then 1 else 0) +
        (if N + 2 ∈ A then 1 else 0) := by omega
    have hc2' : 2 ≤ (if N + 3 ∈ A then 1 else 0) + (if 1 ∈ A then 1 else 0) +
        (if 2 ∈ A then 1 else 0) := by omega
    have ⟨hN1, hN2⟩ := hpair_of_miss hc0' hN3n
    have ⟨_, h2m⟩ := hpair_of_miss hc2' hN3n
    have := c2_sidon_endpoint_collision hAsid h1m h2m hN1 hN2 (by omega) (by omega) (by omega)
    omega
  by_cases h2m : 2 ∈ A
  · have hN2n : N + 2 ∉ A := by
      intro hN2
      have := c2_sidon_endpoint_collision hAsid h1m h2m hN2 hN3m (by omega) (by omega) (by omega)
      omega
    have hc0' : 2 ≤ (if N + 2 ∈ A then 1 else 0) + (if N + 1 ∈ A then 1 else 0) +
        (if N + 3 ∈ A then 1 else 0) := by omega
    have ⟨hN1m, _⟩ := hpair_of_miss hc0' hN2n
    have h3n : 3 ∉ A := by
      intro h3m
      have := c2_sidon_endpoint_collision hAsid h1m h3m hN1m hN3m (by omega) (by omega) (by omega)
      omega
    exact Or.inl ⟨h1m, h2m, h3n, hN1m, hN2n, hN3m⟩
  · have hc3' : 2 ≤ (if 2 ∈ A then 1 else 0) + (if 1 ∈ A then 1 else 0) +
        (if 3 ∈ A then 1 else 0) := by omega
    have ⟨_, h3m⟩ := hpair_of_miss hc3' h2m
    have hN1n : N + 1 ∉ A := by
      intro hN1m
      have := c2_sidon_endpoint_collision hAsid h1m h3m hN1m hN3m (by omega) (by omega) (by omega)
      omega
    have ⟨hN2m, _⟩ := hpair_of_miss hc0 hN1n
    exact Or.inr ⟨h1m, h2m, h3m, hN1n, hN2m, hN3m⟩

lemma c2_F_add_three_le_add_one_of_no_canonical_profile (N : ℕ) (hN : 2 ≤ N)
    (hno : ∀ A ⊆ Finset.Icc 1 (N + 3), IsSidon (A : Set ℕ) → A.card = Erdos155.F (N + 3) →
      ¬(1 ∈ A ∧ 2 ∈ A ∧ 3 ∉ A ∧ N + 1 ∈ A ∧ N + 2 ∉ A ∧ N + 3 ∈ A)) :
    Erdos155.F (N + 3) ≤ Erdos155.F N + 1 := by
  by_contra hlt
  obtain ⟨A, hAsub, hAsid, hAcard⟩ :=
    c1_exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 (N + 3))
  have hF3 : A.card = Erdos155.F (N + 3) := hAcard
  have hcard : Erdos155.F N + 2 ≤ A.card := by omega
  rcases c2_k3_extremal_endpoint_profile hN hAsub hAsid hcard with hp1 | hp2
  · exact hno A hAsub hAsid hF3 hp1
  · let B := A.image (fun x => N + 4 - x)
    have hBsub : B ⊆ Finset.Icc 1 (N + 3) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_Icc.mp (hAsub hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hBsid : IsSidon (B : Set ℕ) := by
      rw [Finset.coe_image]
      exact c1_isSidon_image_reflect hAsid (N + 4) fun x hx =>
        le_trans (Finset.mem_Icc.mp (hAsub hx)).2 (by omega)
    have hBcard : B.card = Erdos155.F (N + 3) := by
      rw [← hF3]
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := Finset.mem_Icc.mp (hAsub hx)
      have hy' := Finset.mem_Icc.mp (hAsub hy)
      omega
    have hmem : ∀ y, y ∈ B ↔ ∃ x ∈ A, N + 4 - x = y := fun y => Finset.mem_image
    have h1B : 1 ∈ B := (hmem 1).mpr ⟨N + 3, hp2.2.2.2.2.2, by omega⟩
    have h2B : 2 ∈ B := (hmem 2).mpr ⟨N + 2, hp2.2.2.2.2.1, by omega⟩
    have h3B : 3 ∉ B := by
      intro h3
      rcases (hmem 3).mp h3 with ⟨x, hxA, hxeq⟩
      have hx' := Finset.mem_Icc.mp (hAsub hxA)
      have hxval : x = N + 1 := by omega
      exact hp2.2.2.2.1 (hxval ▸ hxA)
    have hN1B : N + 1 ∈ B := (hmem (N + 1)).mpr ⟨3, hp2.2.2.1, by omega⟩
    have hN2B : N + 2 ∉ B := by
      intro hN2
      rcases (hmem (N + 2)).mp hN2 with ⟨x, hxA, hxeq⟩
      have hx' := Finset.mem_Icc.mp (hAsub hxA)
      have hxval : x = 2 := by omega
      exact hp2.2.1 (hxval ▸ hxA)
    have hN3B : N + 3 ∈ B := (hmem (N + 3)).mpr ⟨1, hp2.1, by omega⟩
    exact hno B hBsub hBsid hBcard ⟨h1B, h2B, h3B, hN1B, hN2B, hN3B⟩

lemma c3_F_add_two_eventually_le_add_one :
    ∀ᶠ (N : ℕ) in Filter.atTop, Erdos155.F (N + 2) ≤ Erdos155.F N + 1 :=
  Filter.eventually_atTop.mpr ⟨1, fun N hN => c2_F_add_two_le N hN⟩

lemma c3_lindstrom_real_bound {N x : ℕ} (hN : 1 ≤ N)
    (hquad : ∀ L : ℕ, 1 ≤ L → L * x ^ 2 ≤ (N + L - 1) * (x + L - 1)) :
    (x : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  set q : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hq1 : 1 ≤ q := Real.one_le_rpow hNpos (by norm_num)
  have hq0 : 0 ≤ q := by linarith
  have hq4 : q ^ 4 = (N : ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hN0]
    norm_num
  have hsqrt : Real.sqrt (N : ℝ) = q ^ 2 := by
    rw [← hq4]
    have hq2sq : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [hq2sq, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  set L : ℕ := ⌊q ^ 3⌋₊ + 1
  have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hLq_gt : q ^ 3 < (L : ℝ) := by
    dsimp only [L]
    push_cast
    exact Nat.lt_floor_add_one (q ^ 3)
  have hLq_le : (L : ℝ) ≤ q ^ 3 + 1 := by
    dsimp only [L]
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ q ^ 3 by positivity)]
  set θ : ℝ := (L : ℝ) - q ^ 3
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hL_eq : (L : ℝ) = q ^ 3 + θ := by linarith
  have hnat := hquad L hL
  have hreal : (L : ℝ) * (x : ℝ) ^ 2 ≤ ((N : ℝ) + (L : ℝ) - 1) * ((x : ℝ) + (L : ℝ) - 1) := by
    have h1 : 1 ≤ N + L := by omega
    have h2 : 1 ≤ x + L := by omega
    have hcast : ((L * x ^ 2 : ℕ) : ℝ) ≤ (((N + L - 1) * (x + L - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hcast
    exact hcast
  by_contra hgt
  push_neg at hgt
  set x0 : ℝ := q ^ 2 + q + 1
  set δ : ℝ := (x : ℝ) - x0
  have hδ : 0 < δ := by linarith
  have hx_eq : (x : ℝ) = x0 + δ := by linarith
  have hdecomp :
      (L : ℝ) * (x : ℝ) ^ 2 - ((N : ℝ) + (L : ℝ) - 1) * ((x : ℝ) + (L : ℝ) - 1) =
        ((q ^ 5 + q ^ 4 + 2 * q ^ 3 + q ^ 2 + q) + θ * (2 * q ^ 2 + q + 2 - θ)) +
        δ * ((2 * q ^ 5 + q ^ 4 + q ^ 3 + 1) + θ * (2 * q ^ 2 + 2 * q + 1) + (q ^ 3 + θ) * δ) := by
    rw [hx_eq, ← hq4, hL_eq]
    dsimp only [x0]
    ring
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hq3 : 1 ≤ q ^ 3 := by nlinarith
  have hq4' : 1 ≤ q ^ 4 := by nlinarith
  have hq5 : 1 ≤ q ^ 5 := by nlinarith
  have hterm1 : 0 < (q ^ 5 + q ^ 4 + 2 * q ^ 3 + q ^ 2 + q) + θ * (2 * q ^ 2 + q + 2 - θ) := by
    have hinner : 0 ≤ 2 * q ^ 2 + q + 2 - θ := by nlinarith
    have hmul : 0 ≤ θ * (2 * q ^ 2 + q + 2 - θ) := mul_nonneg hθ0 hinner
    linarith
  have hterm2 : 0 ≤ δ * ((2 * q ^ 5 + q ^ 4 + q ^ 3 + 1) + θ * (2 * q ^ 2 + 2 * q + 1) + (q ^ 3 + θ) * δ) := by
    have hinner : 0 ≤ (2 * q ^ 5 + q ^ 4 + q ^ 3 + 1) + θ * (2 * q ^ 2 + 2 * q + 1) + (q ^ 3 + θ) * δ := by
      have ha : 0 ≤ θ * (2 * q ^ 2 + 2 * q + 1) := mul_nonneg hθ0 (by nlinarith)
      have hb : 0 ≤ (q ^ 3 + θ) * δ := mul_nonneg (by linarith) (le_of_lt hδ)
      linarith
    exact mul_nonneg (le_of_lt hδ) hinner
  linarith

lemma c3_sidon_window_missing_diff_bound {A : Finset ℕ} {N L : ℕ}
    (hAsub : A ⊆ Finset.Icc 1 N) (hAsid : IsSidon (A : Set ℕ)) (hL : 1 ≤ L) :
    L ^ 2 * A.card ^ 2 +
      2 * (N + L - 1) * ∑ d ∈ (Finset.Icc 1 (L - 1)).filter
        (fun d => ¬ ∃ a ∈ A, ∃ b ∈ A, a + d = b), (L - d)
      ≤ (N + L - 1) * (L * A.card + L * (L - 1)) := by
  classical
  let J : Finset ℕ := Finset.Icc 1 (N + L - 1)
  let W : ℕ → Finset ℕ := fun j => A.filter (fun a => j ≤ a + (L - 1) ∧ a ≤ j)
  have hJcard : J.card = N + L - 1 := by
    simp only [J, Nat.card_Icc]
    omega
  have hsum1 : ∑ j ∈ J, (W j).card = L * A.card := by
    have hswap : ∑ j ∈ J, (W j).card =
        ∑ a ∈ A, (J.filter (fun j => j ≤ a + (L - 1) ∧ a ≤ j)).card := by
      simp only [W, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have heq : ∀ a ∈ A, (J.filter (fun j => j ≤ a + (L - 1) ∧ a ≤ j)).card = L := by
      intro a ha
      have ha' := Finset.mem_Icc.mp (hAsub ha)
      have hfilt : J.filter (fun j => j ≤ a + (L - 1) ∧ a ≤ j) = Finset.Icc a (a + (L - 1)) := by
        ext j
        simp only [J, Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfilt, Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcs : L ^ 2 * A.card ^ 2 ≤ (N + L - 1) * ∑ j ∈ J, (W j).card ^ 2 := by
    have h0 := c2_sq_sum_le_card_mul_sum_sq J (fun j => (W j).card)
    rw [hsum1, hJcard, mul_pow] at h0
    exact h0
  let P : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + (L - 1))
  have hpairs_eq : ∀ j ∈ J,
      ((W j ×ˢ W j).filter (fun p => p.1 < p.2)).card =
      (P.filter (fun p => p.2 ≤ j ∧ j ≤ p.1 + (L - 1))).card := by
    intro j _
    congr 1
    ext p
    simp only [W, P, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hp1, hj1, _⟩, ⟨hp2, _, hj4⟩⟩, hlt⟩
      exact ⟨⟨⟨hp1, hp2⟩, hlt, by omega⟩, hj4, hj1⟩
    · rintro ⟨⟨⟨hp1, hp2⟩, hlt, _⟩, hj1, hj2⟩
      exact ⟨⟨⟨hp1, hj2, by omega⟩, ⟨hp2, by omega, hj1⟩⟩, hlt⟩
  have hsum_pairs : ∑ j ∈ J, ((W j ×ˢ W j).filter (fun p => p.1 < p.2)).card =
      ∑ p ∈ P, (L - (p.2 - p.1)) := by
    rw [Finset.sum_congr rfl hpairs_eq]
    have hswap : ∑ j ∈ J, (P.filter (fun p => p.2 ≤ j ∧ j ≤ p.1 + (L - 1))).card =
        ∑ p ∈ P, (J.filter (fun j => p.2 ≤ j ∧ j ≤ p.1 + (L - 1))).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp1 := Finset.mem_Icc.mp (hAsub (Finset.mem_product.mp hp'.1).1)
    have hp2 := Finset.mem_Icc.mp (hAsub (Finset.mem_product.mp hp'.1).2)
    have hfilt : J.filter (fun j => p.2 ≤ j ∧ j ≤ p.1 + (L - 1)) =
        Finset.Icc p.2 (p.1 + (L - 1)) := by
      ext j
      simp only [J, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  let Dreal : Finset ℕ := (Finset.Icc 1 (L - 1)).filter (fun d => ∃ a ∈ A, ∃ b ∈ A, a + d = b)
  let Dmiss : Finset ℕ := (Finset.Icc 1 (L - 1)).filter (fun d => ¬ ∃ a ∈ A, ∃ b ∈ A, a + d = b)
  have hpairs_le : ∑ p ∈ P, (L - (p.2 - p.1)) ≤ ∑ d ∈ Dreal, (L - d) := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hp1 : p.1 ∈ (A : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_product.mp hp'.1).1
      have hp2 : p.2 ∈ (A : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_product.mp hp'.1).2
      have hq1 : q.1 ∈ (A : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_product.mp hq'.1).1
      have hq2 : q.2 ∈ (A : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_product.mp hq'.1).2
      have hpair := c1_isSidon_diff_eq hAsid hp1 hp2 hq1 hq2 hp'.2.1 hq'.2.1 heq
      exact Prod.ext hpair.1 hpair.2
    have himg : P.image (fun p : ℕ × ℕ => p.2 - p.1) ⊆ Dreal := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      have hp' := Finset.mem_filter.mp hp
      have hp1 : p.1 ∈ A := (Finset.mem_product.mp hp'.1).1
      have hp2 : p.2 ∈ A := (Finset.mem_product.mp hp'.1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, p.1, hp1, p.2, hp2, by omega⟩
    calc
      ∑ p ∈ P, (L - (p.2 - p.1))
          = ∑ d ∈ P.image (fun p : ℕ × ℕ => p.2 - p.1), (L - d) := by
            rw [Finset.sum_image (fun p hp q hq h => hinj hp hq h)]
      _ ≤ ∑ d ∈ Dreal, (L - d) := Finset.sum_le_sum_of_subset himg
  have hsum_sq : ∑ j ∈ J, (W j).card ^ 2 ≤ L * A.card + 2 * ∑ d ∈ Dreal, (L - d) := by
    have hexp : ∑ j ∈ J, (W j).card ^ 2 =
        ∑ j ∈ J, (W j).card + 2 * ∑ j ∈ J, ((W j ×ˢ W j).filter (fun p => p.1 < p.2)).card := by
      simp_rw [c2_card_sq_eq_card_add_two_mul_pairs]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hexp, hsum1, hsum_pairs]
    omega
  have hDsum : 2 * ∑ d ∈ Dreal, (L - d) + 2 * ∑ d ∈ Dmiss, (L - d) = L * (L - 1) := by
    have hsplit : (∑ d ∈ Dreal, (L - d)) + (∑ d ∈ Dmiss, (L - d)) =
        ∑ d ∈ Finset.Icc 1 (L - 1), (L - d) :=
      Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (L - 1))
        (fun d => ∃ a ∈ A, ∃ b ∈ A, a + d = b) (fun d => L - d)
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL
    have htri := c2_two_mul_sum_Icc_sub (L - 1)
    simp only [hL1] at htri
    omega
  have h1 : L ^ 2 * A.card ^ 2 ≤ (N + L - 1) * (L * A.card + 2 * ∑ d ∈ Dreal, (L - d)) :=
    le_trans hcs (Nat.mul_le_mul_left (N + L - 1) hsum_sq)
  calc
    L ^ 2 * A.card ^ 2 + 2 * (N + L - 1) * ∑ d ∈ Dmiss, (L - d)
        ≤ (N + L - 1) * (L * A.card + 2 * ∑ d ∈ Dreal, (L - d)) +
            2 * (N + L - 1) * ∑ d ∈ Dmiss, (L - d) := Nat.add_le_add_right h1 _
    _ = (N + L - 1) * (L * A.card + (2 * ∑ d ∈ Dreal, (L - d) + 2 * ∑ d ∈ Dmiss, (L - d))) := by
        ring
    _ = (N + L - 1) * (L * A.card + L * (L - 1)) := by rw [hDsum]

lemma c3_small_diff_in_extremal_sidon_defect {A : Finset ℕ} {N K : ℕ}
    (hAsub : A ⊆ Finset.Icc 1 N) (hAsid : IsSidon (A : Set ℕ)) (hK : 1 ≤ K) :
    2 * K * A.card ^ 2 + (N + 2 * K - 1) * ((Finset.Icc 1 K).filter
      (fun d => ¬ ∃ a ∈ A, ∃ b ∈ A, a + d = b)).card
      ≤ (N + 2 * K - 1) * (A.card + 2 * K - 1) := by
  classical
  have hL : 1 ≤ 2 * K := by omega
  have hmain := c3_sidon_window_missing_diff_bound hAsub hAsid hL
  let MK : Finset ℕ := (Finset.Icc 1 K).filter (fun d => ¬ ∃ a ∈ A, ∃ b ∈ A, a + d = b)
  let ML : Finset ℕ := (Finset.Icc 1 (2 * K - 1)).filter (fun d => ¬ ∃ a ∈ A, ∃ b ∈ A, a + d = b)
  have hsub : MK ⊆ ML := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hdI := Finset.mem_Icc.mp hd'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdI.1, by omega⟩, hd'.2⟩
  have hcard_le : K * MK.card ≤ ∑ d ∈ ML, (2 * K - d) := by
    calc
      K * MK.card = ∑ _d ∈ MK, K := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ d ∈ MK, (2 * K - d) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        omega
      _ ≤ ∑ d ∈ ML, (2 * K - d) := Finset.sum_le_sum_of_subset hsub
  have hmul : (2 * K) * (2 * K * A.card ^ 2 + (N + 2 * K - 1) * MK.card)
      ≤ (2 * K) * ((N + 2 * K - 1) * (A.card + 2 * K - 1)) := by
    have hstep : 2 * (N + 2 * K - 1) * (K * MK.card)
        ≤ 2 * (N + 2 * K - 1) * ∑ d ∈ ML, (2 * K - d) :=
      Nat.mul_le_mul_left _ hcard_le
    have hcomb : (2 * K) ^ 2 * A.card ^ 2 + 2 * (N + 2 * K - 1) * (K * MK.card)
        ≤ (N + 2 * K - 1) * (2 * K * A.card + 2 * K * (2 * K - 1)) :=
      le_trans (Nat.add_le_add_left hstep _) hmain
    have hlhs : (2 * K) * (2 * K * A.card ^ 2 + (N + 2 * K - 1) * MK.card) =
        (2 * K) ^ 2 * A.card ^ 2 + 2 * (N + 2 * K - 1) * (K * MK.card) := by ring
    have hrhs : (2 * K) * ((N + 2 * K - 1) * (A.card + 2 * K - 1)) =
        (N + 2 * K - 1) * (2 * K * A.card + 2 * K * (2 * K - 1)) := by
      have hsub_eq : A.card + 2 * K - 1 = A.card + (2 * K - 1) := by omega
      rw [hsub_eq]
      ring
    rw [hlhs, hrhs]
    exact hcomb
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma c3_F_lindstrom_upper (N : ℕ) :
    (Erdos155.F N : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  by_cases hN0 : N = 0
  · subst hN0
    rw [c1_F_zero]
    have h1 : (0 : ℝ) ≤ Real.sqrt (0 : ℝ) := Real.sqrt_nonneg 0
    have h2 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg 0) _
    linarith
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    apply c3_lindstrom_real_bound hN
    intro L hL
    have hF : (Finset.Icc 1 N).maxSidonSubsetCard = Erdos155.F N := rfl
    obtain ⟨A, hAsub, hAsid, hAcard⟩ :=
      c1_exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 N)
    rw [hF] at hAcard
    have hmain := c3_sidon_window_missing_diff_bound hAsub hAsid hL
    have hdrop : L ^ 2 * A.card ^ 2 ≤ (N + L - 1) * (L * A.card + L * (L - 1)) :=
      le_trans (Nat.le_add_right _ _) hmain
    have hmul : L * (L * A.card ^ 2) ≤ L * ((N + L - 1) * (A.card + L - 1)) := by
      have hsub_eq : A.card + L - 1 = A.card + (L - 1) := by omega
      have hlhs : L * (L * A.card ^ 2) = L ^ 2 * A.card ^ 2 := by ring
      have hrhs : L * ((N + L - 1) * (A.card + L - 1)) =
          (N + L - 1) * (L * A.card + L * (L - 1)) := by
        rw [hsub_eq]
        ring
      rw [hlhs, hrhs]
      exact hdrop
    rw [← hAcard]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma c3_F_ruzsa_prime_lower {p : ℕ} (hp : Nat.Prime p) :
    p - 1 ≤ Erdos155.F (p ^ 2 - p) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p - 1 := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  let a : ℕ → ℕ := fun k => ((g ^ k : (ZMod p)ˣ) : ZMod p).val
  let r : ℕ → ℕ := fun k => (k + (p - 1) - a k % (p - 1)) % (p - 1)
  let x : ℕ → ℕ := fun k => p * r k + a k
  have ha_lt : ∀ k, a k < p := fun k => ZMod.val_lt _
  have ha_pos : ∀ k, 1 ≤ a k := by
    intro k
    have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
    have hval : a k ≠ 0 := by
      intro h0
      exact hne ((ZMod.val_eq_zero _).mp h0)
    omega
  have hr_lt : ∀ k, r k < p - 1 := fun k => Nat.mod_lt _ (by omega)
  have hx_mod : ∀ k, x k % (p - 1) = k % (p - 1) := by
    intro k
    have hp_eq : p = (p - 1) + 1 := by omega
    have hdecomp : x k = r k + a k + (p - 1) * r k := by
      dsimp only [x]
      conv_lhs => rw [hp_eq]
      ring
    rw [hdecomp, Nat.add_mul_mod_self_left]
    have h1 : (r k + a k) % (p - 1) = (r k % (p - 1) + a k % (p - 1)) % (p - 1) :=
      Nat.add_mod (r k) (a k) (p - 1)
    have h2 : r k % (p - 1) = (k + (p - 1) - a k % (p - 1)) % (p - 1) := Nat.mod_mod _ _
    have h3 : ((k + (p - 1) - a k % (p - 1)) % (p - 1) + a k % (p - 1)) % (p - 1) =
        ((k + (p - 1) - a k % (p - 1)) + a k % (p - 1)) % (p - 1) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h4 : a k % (p - 1) ≤ k + (p - 1) := by
      have hlt := Nat.mod_lt (a k) (show 0 < p - 1 by omega)
      omega
    rw [h1, h2, h3, Nat.sub_add_cancel h4, Nat.add_mod_right]
  have hx_zmod : ∀ k, (x k : ZMod p) = ((g ^ k : (ZMod p)ˣ) : ZMod p) := by
    intro k
    dsimp only [x, a]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  let A : Finset ℕ := (Finset.range (p - 1)).image x
  have hAsub : A ⊆ Finset.Icc 1 (p ^ 2 - p) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    have ha1 := ha_pos k
    have hal := ha_lt k
    have hrl := hr_lt k
    have hpsq : p * (p - 1) = p ^ 2 - p := by
      have h1 : p ^ 2 = p * (p - 1) + p := by
        calc
          p ^ 2 = p * p := sq p
          _ = p * ((p - 1) + 1) := by congr 1; omega
          _ = p * (p - 1) + p := by ring
      omega
    have hupper : x k ≤ p ^ 2 - p := by
      have hstep : x k < p * (r k + 1) := by
        dsimp only [x]
        nlinarith
      have hstep2 : p * (r k + 1) ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
      omega
    exact Finset.mem_Icc.mpr ⟨by dsimp only [x]; omega, hupper⟩
  have hinj : Set.InjOn x ((Finset.range (p - 1) : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < p - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' : j < p - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have hmod : i % (p - 1) = j % (p - 1) := by
      rw [← hx_mod i, ← hx_mod j, hij]
    rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hmod
    exact hmod
  have hAcard : A.card = p - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hAsid : IsSidon (A : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ y₃ hy₃ y₄ hy₄ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₃) with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₄) with ⟨v, hv, rfl⟩
    have hi' : i < p - 1 := Finset.mem_range.mp hi
    have hu' : u < p - 1 := Finset.mem_range.mp hu
    have hj' : j < p - 1 := Finset.mem_range.mp hj
    have hv' : v < p - 1 := Finset.mem_range.mp hv
    have hsum : ((g ^ i : (ZMod p)ˣ) : ZMod p) + ((g ^ j : (ZMod p)ˣ) : ZMod p) =
        ((g ^ u : (ZMod p)ˣ) : ZMod p) + ((g ^ v : (ZMod p)ˣ) : ZMod p) := by
      have hcast : ((x i + x j : ℕ) : ZMod p) = ((x u + x v : ℕ) : ZMod p) :=
        congrArg (fun n : ℕ => (n : ZMod p)) heq
      push_cast at hcast
      rw [hx_zmod, hx_zmod, hx_zmod, hx_zmod] at hcast
      exact hcast
    have hmod_sum : (i + j) ≡ (u + v) [MOD p - 1] := by
      change (i + j) % (p - 1) = (u + v) % (p - 1)
      rw [Nat.add_mod, ← hx_mod i, ← hx_mod j, ← Nat.add_mod, heq,
          Nat.add_mod, hx_mod u, hx_mod v, ← Nat.add_mod]
    have hpow_eq : g ^ (i + j) = g ^ (u + v) := by
      rw [pow_eq_pow_iff_modEq, hord]
      exact hmod_sum
    have hprod : ((g ^ i : (ZMod p)ˣ) : ZMod p) * ((g ^ j : (ZMod p)ˣ) : ZMod p) =
        ((g ^ u : (ZMod p)ˣ) : ZMod p) * ((g ^ v : (ZMod p)ˣ) : ZMod p) := by
      have hval := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) hpow_eq
      simp only [pow_add, Units.val_mul] at hval
      exact hval
    set ai : ZMod p := ((g ^ i : (ZMod p)ˣ) : ZMod p)
    set aj : ZMod p := ((g ^ j : (ZMod p)ˣ) : ZMod p)
    set au : ZMod p := ((g ^ u : (ZMod p)ˣ) : ZMod p)
    set av : ZMod p := ((g ^ v : (ZMod p)ˣ) : ZMod p)
    have hvieta : (ai - au) * (ai - av) = 0 := by
      calc
        (ai - au) * (ai - av) = ai * (ai + aj - (au + av)) - (ai * aj - au * av) := by ring
        _ = 0 := by rw [hsum, hprod]; ring
    rcases mul_eq_zero.mp hvieta with h1 | h2
    · have haeq : ai = au := sub_eq_zero.mp h1
      have hgeq : g ^ i = g ^ u := Units.ext haeq
      have hmeq : i ≡ u [MOD p - 1] := by
        rw [← hord, ← pow_eq_pow_iff_modEq]
        exact hgeq
      have hiu : i = u := by
        change i % (p - 1) = u % (p - 1) at hmeq
        rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hu'] at hmeq
        exact hmeq
      left
      refine ⟨congrArg x hiu, ?_⟩
      rw [hiu] at heq
      omega
    · have haeq : ai = av := sub_eq_zero.mp h2
      have hgeq : g ^ i = g ^ v := Units.ext haeq
      have hmeq : i ≡ v [MOD p - 1] := by
        rw [← hord, ← pow_eq_pow_iff_modEq]
        exact hgeq
      have hiv : i = v := by
        change i % (p - 1) = v % (p - 1) at hmeq
        rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hv'] at hmeq
        exact hmeq
      right
      refine ⟨congrArg x hiv, ?_⟩
      rw [hiv] at heq
      omega
  have hle := c1_le_maxSidonSubsetCard hAsub hAsid
  rw [hAcard] at hle
  exact hle

lemma c3_F_sqrt_half_lower (N : ℕ) : Nat.sqrt N / 2 ≤ Erdos155.F N := by
  set m : ℕ := Nat.sqrt N / 2
  by_cases hm : m = 0
  · rw [hm]
    exact Nat.zero_le _
  · obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm
    have hp_le_sq : p ≤ Nat.sqrt N := by omega
    have hpsq : p ^ 2 ≤ N := by
      have h1 : p * p ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul hp_le_sq hp_le_sq
      have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      rw [sq]
      exact le_trans h1 h2
    have hle1 : m ≤ p - 1 := by omega
    have hle2 : p - 1 ≤ Erdos155.F (p ^ 2 - p) := c3_F_ruzsa_prime_lower hp
    have hle3 : Erdos155.F (p ^ 2 - p) ≤ Erdos155.F N := c1_F_mono (by omega)
    exact le_trans hle1 (le_trans hle2 hle3)

lemma c3_erdos155_camp1_complete :
    (∀ N k, Erdos155.F (N + k) ≤ Erdos155.F N + Erdos155.F k) ∧
    (∀ N, 1 ≤ N → Erdos155.F (N + 2) ≤ Erdos155.F N + 1) ∧
    (∀ p, Nat.Prime p → p - 1 ≤ Erdos155.F (p ^ 2 - p)) ∧
    (∀ N, (Erdos155.F N : ℝ) ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1) :=
  ⟨c2_F_add_le_F_add_F, c2_F_add_two_le, fun _ hp => c3_F_ruzsa_prime_lower hp, c3_F_lindstrom_upper⟩

lemma c3_exists_F_ge (m : ℕ) : ∃ N : ℕ, m ≤ Erdos155.F N := by
  refine ⟨(2 * m) ^ 2, ?_⟩
  have h := c3_F_sqrt_half_lower ((2 * m) ^ 2)
  have hsq : Nat.sqrt ((2 * m) ^ 2) = 2 * m := by
    rw [sq, Nat.sqrt_eq]
  rw [hsq] at h
  omega

noncomputable def c3_golombSpan (m : ℕ) : ℕ :=
  Nat.find (c3_exists_F_ge m)

lemma c3_le_F_golombSpan (m : ℕ) : m ≤ Erdos155.F (c3_golombSpan m) :=
  Nat.find_spec (c3_exists_F_ge m)

lemma c3_F_lt_of_lt_golombSpan {m N : ℕ} (h : N < c3_golombSpan m) :
    Erdos155.F N < m :=
  Nat.lt_of_not_ge (Nat.find_min (c3_exists_F_ge m) h)

lemma c3_golombSpan_le_iff {m N : ℕ} :
    c3_golombSpan m ≤ N ↔ m ≤ Erdos155.F N :=
  ⟨fun h => le_trans (c3_le_F_golombSpan m) (c1_F_mono h),
   fun h => Nat.find_min' (c3_exists_F_ge m) h⟩

lemma c3_F_golombSpan (m : ℕ) : Erdos155.F (c3_golombSpan m) = m := by
  by_cases hm : m = 0
  · subst hm
    have h0 : c3_golombSpan 0 = 0 :=
      Nat.eq_zero_of_le_zero (c3_golombSpan_le_iff.mpr (Nat.zero_le _))
    rw [h0, c1_F_zero]
  · have hpos : 1 ≤ c3_golombSpan m := by
      by_contra h0
      have hz : c3_golombSpan m = 0 := by omega
      have hge := c3_le_F_golombSpan m
      rw [hz, c1_F_zero] at hge
      omega
    have hprev : Erdos155.F (c3_golombSpan m - 1) < m :=
      c3_F_lt_of_lt_golombSpan (by omega)
    have hstep := c2_F_add_one_le (c3_golombSpan m - 1)
    have hsub : c3_golombSpan m - 1 + 1 = c3_golombSpan m := by omega
    rw [hsub] at hstep
    have hge := c3_le_F_golombSpan m
    omega

lemma c3_golombSpan_strictMono : StrictMono c3_golombSpan := by
  intro m n hmn
  by_contra hle
  have hle' : c3_golombSpan n ≤ c3_golombSpan m := by omega
  have hmono : Erdos155.F (c3_golombSpan n) ≤ Erdos155.F (c3_golombSpan m) := c1_F_mono hle'
  rw [c3_F_golombSpan n, c3_F_golombSpan m] at hmono
  omega

lemma c3_target_iff_golombSpan_gap_tendsto :
    (True ↔ ∀ k ≥ 1, ∀ᶠ (N : ℕ) in Filter.atTop, Erdos155.F (N + k) ≤ Erdos155.F N + 1) ↔
      (∀ k ≥ 1, ∃ m₀ : ℕ, ∀ m ≥ m₀, k ≤ c3_golombSpan (m + 1) - c3_golombSpan m) := by
  rw [true_iff]
  constructor
  · intro h k hk
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h k hk)
    refine ⟨N₀ + 1, fun m hm => ?_⟩
    have hGm_ge : m ≤ c3_golombSpan m := by
      have h1 := c1_F_le (c3_golombSpan m)
      rw [c3_F_golombSpan m] at h1
      exact h1
    have hN_ge : N₀ ≤ c3_golombSpan m - 1 := by omega
    have hlt_m : Erdos155.F (c3_golombSpan m - 1) < m :=
      c3_F_lt_of_lt_golombSpan (by omega)
    have hstep := hN₀ (c3_golombSpan m - 1) hN_ge
    have hle_m : Erdos155.F (c3_golombSpan m - 1 + k) ≤ m := by omega
    have hlt_Gm1 : c3_golombSpan m - 1 + k < c3_golombSpan (m + 1) := by
      by_contra hge
      have hge' : c3_golombSpan (m + 1) ≤ c3_golombSpan m - 1 + k := by omega
      have hmono := c1_F_mono hge'
      rw [c3_F_golombSpan (m + 1)] at hmono
      omega
    omega
  · intro h k hk
    obtain ⟨m₀, hm₀⟩ := h k hk
    refine Filter.eventually_atTop.mpr ⟨c3_golombSpan m₀, fun N hN => ?_⟩
    set r : ℕ := Erdos155.F N
    have hr_ge : m₀ ≤ r := by
      have h1 := c1_F_mono hN
      rw [c3_F_golombSpan m₀] at h1
      exact h1
    have hN_lt : N < c3_golombSpan (r + 1) := by
      by_contra hge
      have hge' : c3_golombSpan (r + 1) ≤ N := by omega
      have h1 := c3_golombSpan_le_iff.mp hge'
      omega
    have hgap : k ≤ c3_golombSpan (r + 2) - c3_golombSpan (r + 1) :=
      hm₀ (r + 1) (by omega)
    have hmonoG : c3_golombSpan (r + 1) < c3_golombSpan (r + 2) :=
      c3_golombSpan_strictMono (by omega)
    have hNk_lt : N + k < c3_golombSpan (r + 2) := by omega
    have hFlt : Erdos155.F (N + k) < r + 2 := c3_F_lt_of_lt_golombSpan hNk_lt
    omega

lemma c3_k3_jump_forces_pre_plateau {N : ℕ} (hN : 2 ≤ N)
    (hjump : Erdos155.F N + 2 ≤ Erdos155.F (N + 3)) :
    4 ≤ N ∧ Erdos155.F (N - 2) = Erdos155.F N := by
  have hF3 : (Finset.Icc 1 (N + 3)).maxSidonSubsetCard = Erdos155.F (N + 3) := rfl
  obtain ⟨A0, hA0sub, hA0sid, hA0card⟩ :=
    c1_exists_isSidon_card_eq_maxSidonSubsetCard (Finset.Icc 1 (N + 3))
  rw [hF3] at hA0card
  have hcard0 : Erdos155.F N + 2 ≤ A0.card := by omega
  have hprof := c2_k3_extremal_endpoint_profile hN hA0sub hA0sid hcard0
  have hcanon : ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (N + 3) ∧ IsSidon (A : Set ℕ) ∧
      Erdos155.F N + 2 ≤ A.card ∧
      1 ∈ A ∧ 2 ∈ A ∧ 3 ∉ A ∧ N + 1 ∈ A ∧ N + 2 ∉ A ∧ N + 3 ∈ A := by
    rcases hprof with h1 | h2
    · exact ⟨A0, hA0sub, hA0sid, hcard0, h1⟩
    · refine ⟨A0.image (fun x => N + 4 - x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hx' := Finset.mem_Icc.mp (hA0sub hx)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Finset.coe_image]
        exact c1_isSidon_image_reflect hA0sid (N + 4) (fun x hx => by
          have hx' := Finset.mem_Icc.mp (hA0sub (Finset.mem_coe.mp hx))
          omega)
      · have hinj : Set.InjOn (fun x => N + 4 - x) (A0 : Set ℕ) := by
          intro x hx y hy hxy
          dsimp only at hxy
          have hx' := Finset.mem_Icc.mp (hA0sub (Finset.mem_coe.mp hx))
          have hy' := Finset.mem_Icc.mp (hA0sub (Finset.mem_coe.mp hy))
          omega
        rw [Finset.card_image_of_injOn hinj]
        exact hcard0
      · exact Finset.mem_image.mpr ⟨N + 3, h2.2.2.2.2.2, by omega⟩
      · exact Finset.mem_image.mpr ⟨N + 2, h2.2.2.2.2.1, by omega⟩
      · intro h3
        rcases Finset.mem_image.mp h3 with ⟨x, hx, hx3⟩
        have hx' := Finset.mem_Icc.mp (hA0sub hx)
        have hxeq : x = N + 1 := by omega
        subst hxeq
        exact h2.2.2.2.1 hx
      · exact Finset.mem_image.mpr ⟨3, h2.2.2.1, by omega⟩
      · intro hN2
        rcases Finset.mem_image.mp hN2 with ⟨x, hx, hxN2⟩
        have hx' := Finset.mem_Icc.mp (hA0sub hx)
        have hxeq : x = 2 := by omega
        subst hxeq
        exact h2.2.1 hx
      · exact Finset.mem_image.mpr ⟨1, h2.1, by omega⟩
  rcases hcanon with ⟨A, hAsub, hAsid, hAcard, h1, h2, h3, hN1, hN2, hN3⟩
  have hNm1 : N - 1 ∉ A := by
    intro hmem
    have hpair := c1_isSidon_diff_eq hAsid
      (Finset.mem_coe.mpr hmem) (Finset.mem_coe.mpr hN1)
      (Finset.mem_coe.mpr hN1) (Finset.mem_coe.mpr hN3)
      (by omega) (by omega) (by omega)
    omega
  have hN4 : 4 ≤ N := by
    have hne2 : N ≠ 2 := by
      intro hEq
      subst hEq
      exact h3 hN1
    have hne3 : N ≠ 3 := by
      intro hEq
      subst hEq
      exact hNm1 h2
    omega
  have hNm : N ∉ A := by
    intro hmem
    have hpair := c1_isSidon_diff_eq hAsid
      (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2)
      (Finset.mem_coe.mpr hmem) (Finset.mem_coe.mpr hN1)
      (by omega) (by omega) (by omega)
    omega
  let B : Finset ℕ := (A.erase (N + 3)).erase (N + 1)
  have hBsub : B ⊆ Finset.Icc 1 (N - 2) := by
    intro x hx
    have hx1 : x ≠ N + 1 := (Finset.mem_erase.mp hx).1
    have hx2 : x ∈ A.erase (N + 3) := (Finset.mem_erase.mp hx).2
    have hx3 : x ≠ N + 3 := (Finset.mem_erase.mp hx2).1
    have hxA : x ∈ A := (Finset.mem_erase.mp hx2).2
    have hxI := Finset.mem_Icc.mp (hAsub hxA)
    have hxN2 : x ≠ N + 2 := fun h => hN2 (h ▸ hxA)
    have hxN : x ≠ N := fun h => hNm (h ▸ hxA)
    have hxNm1 : x ≠ N - 1 := fun h => hNm1 (h ▸ hxA)
    exact Finset.mem_Icc.mpr ⟨hxI.1, by omega⟩
  have hBsid : IsSidon (B : Set ℕ) :=
    c1_isSidon_subset hAsid (fun x hx =>
      Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx))))
  have hBcard : B.card = A.card - 2 := by
    have hN1e : N + 1 ∈ A.erase (N + 3) := Finset.mem_erase.mpr ⟨by omega, hN1⟩
    rw [Finset.card_erase_of_mem hN1e, Finset.card_erase_of_mem hN3]
    omega
  have hFm2 : (Finset.Icc 1 (N - 2)).maxSidonSubsetCard = Erdos155.F (N - 2) := rfl
  have hle : Erdos155.F N ≤ Erdos155.F (N - 2) := by
    have h1 := c1_le_maxSidonSubsetCard hBsub hBsid
    rw [hFm2, hBcard] at h1
    omega
  have hge : Erdos155.F (N - 2) ≤ Erdos155.F N := c1_F_mono (by omega)
  exact ⟨hN4, le_antisymm hge hle⟩

lemma c3_F_step_growth_smoothing_five {N : ℕ} (hN : 2 ≤ N) :
    Erdos155.F (N + 5) ≤ Erdos155.F N + 2 := by
  by_contra hlt
  have h3 : Erdos155.F N + 3 ≤ Erdos155.F (N + 5) := by omega
  have h2 : Erdos155.F (N + 2) ≤ Erdos155.F N + 1 := c2_F_add_two_le N (by omega)
  have hjump : Erdos155.F (N + 2) + 2 ≤ Erdos155.F ((N + 2) + 3) := by
    have h5 : (N + 2) + 3 = N + 5 := by omega
    rw [h5]
    omega
  have hplat := (c3_k3_jump_forces_pre_plateau (N := N + 2) (by omega) hjump).2
  have hsub : N + 2 - 2 = N := by omega
  rw [hsub] at hplat
  have hbd : Erdos155.F ((N + 2) + 3) ≤ Erdos155.F (N + 2) + 2 :=
    c2_F_add_three_le (N + 2) (by omega)
  have h5 : (N + 2) + 3 = N + 5 := by omega
  rw [h5, ← hplat] at hbd
  omega

lemma c3_golombSpan_gap_ge_two {m : ℕ} (hm : 2 ≤ m) :
    2 ≤ c3_golombSpan (m + 1) - c3_golombSpan m := by
  have hGm : 2 ≤ c3_golombSpan m := by
    have h1 := c1_F_le (c3_golombSpan m)
    rw [c3_F_golombSpan m] at h1
    omega
  have hprev : Erdos155.F (c3_golombSpan m - 1) < m :=
    c3_F_lt_of_lt_golombSpan (by omega)
  have h2 := c2_F_add_two_le (c3_golombSpan m - 1) (by omega)
  have hle : Erdos155.F (c3_golombSpan m - 1 + 2) ≤ m := by omega
  have hlt : c3_golombSpan m - 1 + 2 < c3_golombSpan (m + 1) := by
    by_contra hge
    have hge' : c3_golombSpan (m + 1) ≤ c3_golombSpan m - 1 + 2 := by omega
    have h1 := c1_F_mono hge'
    rw [c3_F_golombSpan (m + 1)] at h1
    omega
  omega

lemma c3_golombSpan_two_step_ge_five {m : ℕ} (hm : 3 ≤ m) :
    5 ≤ c3_golombSpan (m + 2) - c3_golombSpan m := by
  have hGm : 3 ≤ c3_golombSpan m := by
    have h1 := c1_F_le (c3_golombSpan m)
    rw [c3_F_golombSpan m] at h1
    omega
  have hprev : Erdos155.F (c3_golombSpan m - 1) < m :=
    c3_F_lt_of_lt_golombSpan (by omega)
  have h5 := c3_F_step_growth_smoothing_five (N := c3_golombSpan m - 1) (by omega)
  have hle : Erdos155.F (c3_golombSpan m - 1 + 5) ≤ m + 1 := by omega
  have hlt : c3_golombSpan m - 1 + 5 < c3_golombSpan (m + 2) := by
    by_contra hge
    have hge' : c3_golombSpan (m + 2) ≤ c3_golombSpan m - 1 + 5 := by omega
    have h1 := c1_F_mono hge'
    rw [c3_F_golombSpan (m + 2)] at h1
    omega
  omega

lemma c3_target_of_golombSpan_gap_tendsto
    (h_gap : ∀ k ≥ 1, ∃ m₀ : ℕ, ∀ m ≥ m₀, k ≤ c3_golombSpan (m + 1) - c3_golombSpan m) :
    True ↔ ∀ k ≥ 1, ∀ᶠ (N : ℕ) in Filter.atTop, Erdos155.F (N + k) ≤ Erdos155.F N + 1 :=
  c3_target_iff_golombSpan_gap_tendsto.mpr h_gap

lemma c4_card_le_F_of_subset_Icc_shift {A : Finset ℕ} {j N : ℕ}
    (hsub : A ⊆ Finset.Icc (j + 1) (j + N)) (hSid : IsSidon (A : Set ℕ)) :
    A.card ≤ Erdos155.F N := by
  have h := c2_sidon_shift_window_le (N := N) (j := j) hSid
  have hempty : A.filter (fun x => x ≤ j ∨ j + N < x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    have hxI := Finset.mem_Icc.mp (hsub hx)
    omega
  rw [hempty, Finset.card_empty, add_zero] at h
  exact h

lemma c4_tail_window_card_le_one_of_small_diff_blocked
    {N k : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 (N + k)) (hSid : IsSidon (A : Set ℕ))
    (hblk : ∀ d, 1 ≤ d → d < k →
      (∀ x ∈ A, ∀ y ∈ A, y - x ≠ d) ∨
      (∃ x ∈ A, ∃ y ∈ A, x < y ∧ x ≤ N ∧ y - x = d)) :
    (A ∩ Finset.Icc (N + 1) (N + k)).card ≤ 1 ∧ A.card ≤ Erdos155.F N + 1 := by
  have hcard1 : (A ∩ Finset.Icc (N + 1) (N + k)).card ≤ 1 := by
    by_contra hgt
    have hlt : 1 < (A ∩ Finset.Icc (N + 1) (N + k)).card := by omega
    rcases Finset.one_lt_card.mp hlt with ⟨b₁, hb₁, b₂, hb₂, hne⟩
    have hcontra : ∀ u ∈ A ∩ Finset.Icc (N + 1) (N + k),
        ∀ v ∈ A ∩ Finset.Icc (N + 1) (N + k), u < v → False := by
      intro u hu v hv huv
      have huA : u ∈ A := (Finset.mem_inter.mp hu).1
      have hvA : v ∈ A := (Finset.mem_inter.mp hv).1
      have huI := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).2
      have hvI := Finset.mem_Icc.mp (Finset.mem_inter.mp hv).2
      rcases hblk (v - u) (by omega) (by omega) with hno | ⟨x, hxA, y, hyA, hxy, hxN, hdiff⟩
      · exact hno u huA v hvA rfl
      · exact c2_sidon_endpoint_collision hSid hxA hyA huA hvA hxy huv (by omega) hdiff
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact hcontra b₁ hb₁ b₂ hb₂ h12
    · exact hcontra b₂ hb₂ b₁ hb₁ h21
  refine ⟨hcard1, ?_⟩
  have hsw := c2_sidon_shift_window_le (N := N) (j := 0) hSid
  have hsub : A.filter (fun x => x ≤ 0 ∨ 0 + N < x) ⊆ A ∩ Finset.Icc (N + 1) (N + k) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxA, hxcond⟩
    have hxI := Finset.mem_Icc.mp (hA hxA)
    exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hle := Finset.card_le_card hsub
  omega

lemma c4_k_jump_dual_window_obstruction
    {N k : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 (N + k)) (hSid : IsSidon (A : Set ℕ))
    (hcard : Erdos155.F N + 2 ≤ A.card) :
    (∀ j ≤ k, 2 ≤ (A ∩ Finset.Icc 1 j).card + (A ∩ Finset.Icc (N + j + 1) (N + k)).card) ∧
    (k ≤ N → ∀ a₁ ∈ A ∩ Finset.Icc 1 k, ∀ a₂ ∈ A ∩ Finset.Icc 1 k,
      ∀ b₁ ∈ A ∩ Finset.Icc (N + 1) (N + k), ∀ b₂ ∈ A ∩ Finset.Icc (N + 1) (N + k),
      a₁ < a₂ → b₁ < b₂ → a₂ - a₁ ≠ b₂ - b₁) := by
  refine ⟨?_, ?_⟩
  · intro j _hj
    have hsw := c2_sidon_shift_window_le (N := N) (j := j) hSid
    have hsub : A.filter (fun x => x ≤ j ∨ j + N < x) ⊆
        (A ∩ Finset.Icc 1 j) ∪ (A ∩ Finset.Icc (N + j + 1) (N + k)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hxcond⟩
      have hxI := Finset.mem_Icc.mp (hA hxA)
      rcases hxcond with hle | hgt
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxA, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxA, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_union_le (A ∩ Finset.Icc 1 j) (A ∩ Finset.Icc (N + j + 1) (N + k))
    omega
  · intro hkN a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ha hb
    have ha₁I := Finset.mem_Icc.mp (Finset.mem_inter.mp ha₁).2
    have hb₁I := Finset.mem_Icc.mp (Finset.mem_inter.mp hb₁).2
    exact c2_sidon_endpoint_collision hSid
      (Finset.mem_inter.mp ha₁).1 (Finset.mem_inter.mp ha₂).1
      (Finset.mem_inter.mp hb₁).1 (Finset.mem_inter.mp hb₂).1
      ha hb (by omega)

lemma c4_isSidon_subset {A B : Finset ℕ} (hAB : A ⊆ B) (hSid : IsSidon (B : Set ℕ)) :
    IsSidon (A : Set ℕ) :=
  fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h =>
    hSid i₁ (hAB hi₁) j₁ (hAB hj₁) i₂ (hAB hi₂) j₂ (hAB hj₂) h

def c4_HasTopStepMissingDiffs (r L t : ℕ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 L ∧ IsSidon (A : Set ℕ) ∧ A.card = r ∧
    2 ≤ L ∧ (L - 1) ∈ A ∧ L ∈ A ∧
    (∀ a ∈ A, ∀ b ∈ A, a < b → b - a = 1 ∨ t < b - a)

lemma c4_missing_diffs_span_ge {r L t : ℕ} (ht : 1 ≤ t) (hr : 3 ≤ r)
    (h : c4_HasTopStepMissingDiffs r L t) :
    c3_golombSpan (r - 1) + (t + 1) ≤ L := by
  rcases h with ⟨A, hAsub, hSid, hcard, hL2, hLm1, hL, hgap⟩
  have hL_ge : t + 2 ≤ L := by
    have hrem : 1 ≤ ((A.erase L).erase (L - 1)).card := by
      have h1 : (A.erase L).card = A.card - 1 := Finset.card_erase_of_mem hL
      have hLm1' : L - 1 ∈ A.erase L := Finset.mem_erase.mpr ⟨by omega, hLm1⟩
      have h2 : ((A.erase L).erase (L - 1)).card = (A.erase L).card - 1 :=
        Finset.card_erase_of_mem hLm1'
      omega
    rcases Finset.card_pos.mp (by omega : 0 < ((A.erase L).erase (L - 1)).card) with ⟨a, ha⟩
    have ha1 := Finset.mem_erase.mp ha
    have ha2 := Finset.mem_erase.mp ha1.2
    have haI := Finset.mem_Icc.mp (hAsub ha2.2)
    have hda := hgap a ha2.2 L hL (by omega)
    omega
  by_contra hlt
  have hLlt : L - (t + 1) < c3_golombSpan (r - 1) := by omega
  let A₁ := A ∩ Finset.Icc 1 (t + 1)
  let A₂ := A ∩ Finset.Icc (t + 2) L
  have hA_cov : A ⊆ A₁ ∪ A₂ := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hAsub hx)
    by_cases hle : x ≤ t + 1
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, hle⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hA2_sub : A₂ ⊆ Finset.Icc ((t + 1) + 1) ((t + 1) + (L - (t + 1))) := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA2_sid : IsSidon (A₂ : Set ℕ) :=
    c4_isSidon_subset (fun x hx => (Finset.mem_inter.mp hx).1) hSid
  have hA2_leF : A₂.card ≤ Erdos155.F (L - (t + 1)) :=
    c4_card_le_F_of_subset_Icc_shift hA2_sub hA2_sid
  have hFlt : Erdos155.F (L - (t + 1)) < r - 1 := c3_F_lt_of_lt_golombSpan hLlt
  have hcov_card : A.card ≤ A₁.card + A₂.card :=
    le_trans (Finset.card_le_card hA_cov) (Finset.card_union_le A₁ A₂)
  have hA1_gt1 : 1 < A₁.card := by omega
  rcases Finset.one_lt_card.mp hA1_gt1 with ⟨u, hu, v, hv, hne⟩
  have hcontra : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, a₁ < a₂ → False := by
    intro a₁ ha₁ a₂ ha₂ h12
    have ha₁A : a₁ ∈ A := (Finset.mem_inter.mp ha₁).1
    have ha₂A : a₂ ∈ A := (Finset.mem_inter.mp ha₂).1
    have ha₁I := Finset.mem_Icc.mp (Finset.mem_inter.mp ha₁).2
    have ha₂I := Finset.mem_Icc.mp (Finset.mem_inter.mp ha₂).2
    have hdiff := hgap a₁ ha₁A a₂ ha₂A h12
    have hcol := c2_sidon_endpoint_collision hSid ha₁A ha₂A hLm1 hL h12 (by omega) (by omega)
    omega
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · exact hcontra u hu v hv hlt'
  · exact hcontra v hv u hu hgt'

lemma c4_F_two_ge_two : 2 ≤ Erdos155.F 2 := by
  let A : Finset ℕ := {1, 2}
  have hsub : A ⊆ Finset.Icc (0 + 1) (0 + 2) := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    exact Finset.mem_Icc.mpr (by omega)
  have hSid : IsSidon (A : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
    omega
  have hle := c4_card_le_F_of_subset_Icc_shift hsub hSid
  have hcard : A.card = 2 := by decide
  omega
