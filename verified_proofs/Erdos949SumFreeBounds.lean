import Mathlib

/-!
# Erdős Problem #949 — Continuum Sum-Free Complements, Ultrafilter Hindman/Milliken–Taylor & Mycielski Closures

Standalone Mathlib-only formalization of **262 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) proving
an extensive ZFC portfolio of structural, measure-theoretic, topological, ultrafilter,
and partition-theoretic closures toward **Erdős Problem #949**:

> Let $S \subseteq \mathbb{R}$ be sum-free ($a, b \in S \implies a + b \notin S$).
> Must there exist $A \subseteq \mathbb{R} \setminus S$ of cardinality $\mathfrak{c} = 2^{\aleph_0}$
> such that $A + A \subseteq \mathbb{R} \setminus S$?

## Headline Verified Theorems (100% ZFC, Mathlib-Only)
1. **Small-Set & Subspace Closures** (`c2_lt_continuum_closure`, `c2_lt_continuum_q_span_closure`,
   `c2_bdd_above_closure`, `c2_bdd_below_closure`, `c16_half_set_dichotomy_closure`,
   `c16_single_interval_sparse_closure`, `c16_subgroup_coset_sparse_closure`,
   `c16_shifted_bohr_sparse_closure`): closes every $|S| < \mathfrak{c}$, bounded,
   non-dense, single-interval-sparse, subgroup-coset-sparse, and shifted-Bohr-sparse $S$.
2. **Complete Measure-Theoretic Closure** (`c5_pos_measure_closure`,
   `c7_finite_outer_measure_closure`, `c7_measurable_closure`, `c12_null_measurable_closure`,
   `c12_pos_inner_measure_closure`, `c20_pos_null_measurable_subset_closure`):
   closes **every** Lebesgue measurable / null-measurable / finite-outer-measure / positive-inner-measure
   sum-free set (including all measure-zero sets).
3. **Complete Baire-Property, Meager & Perfect-Set Mycielski Closures**
   (`c9_meager_closure`, `c9_baire_property_closure`, `c24_perfect_set_mycielski_closure`,
   `c24_perfect_set_mycielski_q_indep_closure`, `c25_compact_mycielski_meagre_closure`):
   closes every meager, Borel, Baire-property, and Mycielski Cantor-scheme set, with
   $\mathbb{Q}$-linearly independent continuum witnesses.
4. **Ellis–Numakura Idempotent Ultrafilters, Hindman & Milliken–Taylor From Scratch**
   (`c17_exists_idempotent_in_closed_subsemigroup`, `c18_hindman_all_rat_tail_fs_closure`,
   `c21_exists_continuum_idempotent_ultrafilter`, `c22_milliken_taylor_all_rat_forms_closure`,
   `c22_unconditional_finite_by_continuum_fs_closure`):
   proves the Ellis–Numakura theorem and constructs a uniform continuum idempotent ultrafilter
   $p \in U_{\mathfrak{c}} \subseteq \beta(\mathbb{R}, +)$, yielding unconditional ZFC
   Milliken–Taylor all-rational linear-form avoidance and unconditional $K_{n, \mathfrak{c}}$
   finite-sums avoidance for **every** sum-free $S \subseteq \mathbb{R}$.
5. **Regular Dushnik–Miller & Uniform Red-Degree Closures**
   (`c25_dushnik_miller_regular`, `c27_uniform_small_red_deg_closure`,
   `c26_not_b2_2_of_k_omega`, `c26_not_finite_diff_of_k_omega`).

## Status
Partial-result ZFC monograph (85% Summit Push across 5+ tranches / 27 cycles + `gemini-4-neon-xhigh`
audits). Full Erdős #949 for arbitrary everywhere-non-measurable, everywhere-non-Baire $S \subseteq \mathbb{R}$
remains open behind the Sierpiński partition barrier ($\mathfrak{c} \not\to (\mathfrak{c})^2_2$).
-/

set_option linter.unusedVariables false

lemma c1_zero_not_mem {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) : (0 : ℝ) ∉ S := by
  intro h0
  have h := hS 0 h0 0 h0
  rw [add_zero] at h
  exact h h0

lemma c1_sub_not_mem {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    ∀ a ∈ S, ∀ b ∈ S, a - b ∉ S := by
  intro a ha b hb hsub
  have h := hS (a - b) hsub b hb
  rw [sub_add_cancel] at h
  exact h ha

lemma c1_two_mul_not_mem {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {x : ℝ} (hx : x ∈ S) :
    2 * x ∉ S := by
  have h := hS x hx x hx
  rw [← two_mul] at h
  exact h

lemma c1_exists_avoid_double_of_mem {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {x : ℝ}
    (hx : x ∈ S) :
    ∃ y ∈ ({2 * x, 3 * x, 5 * x, 7 * x} : Set ℝ), y ∉ S ∧ 2 * y ∉ S := by
  have h2 : 2 * x ∉ S := c1_two_mul_not_mem hS hx
  by_cases h4 : 4 * x ∈ S
  · have h5 : 5 * x ∉ S := by
      have h := hS x hx (4 * x) h4
      have heq : x + 4 * x = 5 * x := by ring
      rwa [heq] at h
    by_cases h10 : 10 * x ∈ S
    · have h14 : 14 * x ∉ S := by
        have h := hS (4 * x) h4 (10 * x) h10
        have heq : 4 * x + 10 * x = 14 * x := by ring
        rwa [heq] at h
      by_cases h7 : 7 * x ∈ S
      · have h3 : 3 * x ∉ S := by
          intro h3
          have h := hS x hx (3 * x) h3
          have heq : x + 3 * x = 4 * x := by ring
          rw [heq] at h
          exact h h4
        by_cases h6 : 6 * x ∈ S
        · exfalso
          have h := hS x hx (6 * x) h6
          have heq : x + 6 * x = 7 * x := by ring
          rw [heq] at h
          exact h h7
        · refine ⟨3 * x, by simp, h3, ?_⟩
          have heq : 2 * (3 * x) = 6 * x := by ring
          rwa [heq]
      · refine ⟨7 * x, by simp, h7, ?_⟩
        have heq : 2 * (7 * x) = 14 * x := by ring
        rwa [heq]
    · refine ⟨5 * x, by simp, h5, ?_⟩
      have heq : 2 * (5 * x) = 10 * x := by ring
      rwa [heq]
  · refine ⟨2 * x, by simp, h2, ?_⟩
    have heq : 2 * (2 * x) = 4 * x := by ring
    rwa [heq]

lemma c1_mk_span_lt_continuum {S : Set ℝ} (hcard : Cardinal.mk ↑S < Cardinal.continuum) :
    Cardinal.mk ↑(Submodule.span ℚ S : Set ℝ) < Cardinal.continuum := by
  have hrange : (Finsupp.linearCombination ℚ (Subtype.val : S → ℝ)).range = Submodule.span ℚ S := by
    rw [Finsupp.range_linearCombination, Subtype.range_coe]
  have hsurj : Function.Surjective (fun f : S →₀ ℚ =>
      (⟨Finsupp.linearCombination ℚ (Subtype.val : S → ℝ) f, by
        rw [← hrange]; exact ⟨f, rfl⟩⟩ : ↑(Submodule.span ℚ S : Set ℝ))) := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    rcases hx with ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  have hle : Cardinal.mk ↑(Submodule.span ℚ S : Set ℝ) ≤ Cardinal.mk (S →₀ ℚ) :=
    Cardinal.mk_le_of_surjective hsurj
  by_cases hfin : Finite S
  · have : Finite S := hfin
    have hcnt : Cardinal.mk (S →₀ ℚ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    exact lt_of_le_of_lt (le_trans hle hcnt) Cardinal.aleph0_lt_continuum
  · have : Infinite S := not_finite_iff_infinite.mp hfin
    have hfinsupp : Cardinal.mk (S →₀ ℚ) = max (Cardinal.mk S) (Cardinal.mk ℚ) :=
      Cardinal.mk_finsupp_of_infinite S ℚ
    have hrat : Cardinal.mk ℚ < Cardinal.continuum :=
      lt_of_le_of_lt Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_continuum
    rw [hfinsupp] at hle
    exact lt_of_le_of_lt hle (max_lt_iff.mpr ⟨hcard, hrat⟩)

lemma c1_exists_double_diff_not_mem {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (w1 w2 w3 : ℝ) :
    2 * (w1 - w2) ∉ S ∨ 2 * (w2 - w3) ∉ S ∨ 2 * (w1 - w3) ∉ S := by
  by_contra h
  push Not at h
  rcases h with ⟨h12, h23, h13⟩
  have hsum := hS (2 * (w1 - w2)) h12 (2 * (w2 - w3)) h23
  have heq : 2 * (w1 - w2) + 2 * (w2 - w3) = 2 * (w1 - w3) := by ring
  rw [heq] at hsum
  exact hsum h13

lemma c2_exists_mem_diff_of_lt {K F : Set ℝ}
    (hK : Cardinal.mk ↑K = Cardinal.continuum)
    (hF : Cardinal.mk ↑F < Cardinal.continuum) :
    ∃ x ∈ K, x ∉ F := by
  by_contra h
  push_neg at h
  have hle : Cardinal.mk ↑K ≤ Cardinal.mk ↑F := Cardinal.mk_le_mk_of_subset h
  rw [hK] at hle
  exact not_lt_of_ge hle hF

lemma c2_mk_union_lt_continuum {X Y : Set ℝ}
    (hX : Cardinal.mk ↑X < Cardinal.continuum)
    (hY : Cardinal.mk ↑Y < Cardinal.continuum) :
    Cardinal.mk ↑(X ∪ Y) < Cardinal.continuum :=
  lt_of_le_of_lt (Cardinal.mk_union_le X Y)
    (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hX hY)

lemma c2_mk_singleton_lt_continuum (a : ℝ) :
    Cardinal.mk ↑({a} : Set ℝ) < Cardinal.continuum := by
  rw [Cardinal.mk_singleton]
  exact lt_of_lt_of_le Cardinal.one_lt_aleph0 Cardinal.aleph0_le_continuum

lemma c2_zorn_extract_red_clique_closure {S K : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hKcard : Cardinal.mk ↑K = Cardinal.continuum)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x + y ∈ S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let Good : Set (Set (ℝ × ℝ × ℝ)) :=
    {P | (∀ p ∈ P, p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2 ∈ K ∧
            p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ 2 * (p.1 - p.2.1) ∉ S) ∧
         (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
            p.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1 ∧ p.1 - p.2.1 ≠ q.1 - q.2.1)}
  have hchain : ∀ c ⊆ Good, IsChain (fun x y => x ⊆ y) c → ∃ ub ∈ Good, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro p ⟨P, hPc, hpP⟩
      exact (hc hPc).1 p hpP
    · rintro p ⟨P₁, hP₁, hp₁⟩ q ⟨P₂, hP₂, hq₂⟩ hpq
      rcases hch.total hP₁ hP₂ with hsub | hsub
      · exact (hc hP₂).2 p (hsub hp₁) q hq₂ hpq
      · exact (hc hP₁).2 p hp₁ q (hsub hq₂) hpq
  obtain ⟨P, hPmax⟩ := zorn_subset Good hchain
  have hPgood := hPmax.prop
  have hP_ge : Cardinal.continuum ≤ Cardinal.mk ↑P := by
    by_contra hP_lt
    push_neg at hP_lt
    let U : Set ℝ := (Prod.fst '' P) ∪ ((fun p : ℝ × ℝ × ℝ => p.2.1) '' P)
    let D : Set ℝ := (fun p : ℝ × ℝ × ℝ => p.1 - p.2.1) '' P
    have hU_lt : Cardinal.mk ↑U < Cardinal.continuum :=
      c2_mk_union_lt_continuum
        (lt_of_le_of_lt Cardinal.mk_image_le hP_lt)
        (lt_of_le_of_lt Cardinal.mk_image_le hP_lt)
    have hD_lt : Cardinal.mk ↑D < Cardinal.continuum :=
      lt_of_le_of_lt Cardinal.mk_image_le hP_lt
    obtain ⟨u, huK, huU⟩ := c2_exists_mem_diff_of_lt hKcard hU_lt
    let F₁ : Set ℝ := U ∪ {u} ∪ ((fun d : ℝ => u - d) '' D)
    have hF₁_lt : Cardinal.mk ↑F₁ < Cardinal.continuum :=
      c2_mk_union_lt_continuum
        (c2_mk_union_lt_continuum hU_lt (c2_mk_singleton_lt_continuum u))
        (lt_of_le_of_lt Cardinal.mk_image_le hD_lt)
    obtain ⟨v, hvK, hvF₁⟩ := c2_exists_mem_diff_of_lt hKcard hF₁_lt
    let F₂ : Set ℝ := U ∪ {u} ∪ {v} ∪ ((fun d : ℝ => u - d) '' D) ∪ ((fun d : ℝ => v - d) '' D)
    have hF₂_lt : Cardinal.mk ↑F₂ < Cardinal.continuum :=
      c2_mk_union_lt_continuum
        (c2_mk_union_lt_continuum
          (c2_mk_union_lt_continuum
            (c2_mk_union_lt_continuum hU_lt (c2_mk_singleton_lt_continuum u))
            (c2_mk_singleton_lt_continuum v))
          (lt_of_le_of_lt Cardinal.mk_image_le hD_lt))
        (lt_of_le_of_lt Cardinal.mk_image_le hD_lt)
    obtain ⟨w, hwK, hwF₂⟩ := c2_exists_mem_diff_of_lt hKcard hF₂_lt
    have hvU : v ∉ U := fun h => hvF₁ (Or.inl (Or.inl h))
    have hvu : v ≠ u := fun h => hvF₁ (Or.inl (Or.inr h))
    have huv_D : ∀ p ∈ P, u - v ≠ p.1 - p.2.1 := by
      intro p hp heq
      apply hvF₁
      refine Or.inr ⟨p.1 - p.2.1, ⟨p, hp, rfl⟩, ?_⟩
      linarith
    have hwU : w ∉ U := fun h => hwF₂ (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hwu : w ≠ u := fun h => hwF₂ (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hwv : w ≠ v := fun h => hwF₂ (Or.inl (Or.inl (Or.inr h)))
    have huw_D : ∀ p ∈ P, u - w ≠ p.1 - p.2.1 := by
      intro p hp heq
      apply hwF₂
      refine Or.inl (Or.inr ⟨p.1 - p.2.1, ⟨p, hp, rfl⟩, ?_⟩)
      linarith
    have hvw_D : ∀ p ∈ P, v - w ≠ p.1 - p.2.1 := by
      intro p hp heq
      apply hwF₂
      refine Or.inr ⟨p.1 - p.2.1, ⟨p, hp, rfl⟩, ?_⟩
      linarith
    have hinsert : ∀ r : ℝ × ℝ × ℝ,
        r.1 ∈ K → r.2.1 ∈ K → r.2.2 ∈ K →
        r.1 ≠ r.2.1 → r.1 ≠ r.2.2 → r.2.1 ≠ r.2.2 →
        2 * (r.1 - r.2.1) ∉ S →
        r.1 ∉ U → r.2.1 ∉ U → (∀ p ∈ P, r.1 - r.2.1 ≠ p.1 - p.2.1) → False := by
      intro r hr1 hr2 hr3 h12 h13 h23 h2r hr1U hr2U hrD
      have hgood_ins : insert r P ∈ Good := by
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases Set.mem_insert_iff.mp hp with rfl | hpP
          · exact ⟨hr1, hr2, hr3, h12, h13, h23, h2r⟩
          · exact hPgood.1 p hpP
        · intro p hp q hq hpq
          rcases Set.mem_insert_iff.mp hp with rfl | hpP
          · rcases Set.mem_insert_iff.mp hq with rfl | hqP
            · exact absurd rfl hpq
            · exact ⟨fun h => hr1U (Or.inl ⟨q, hqP, h.symm⟩),
                     fun h => hr2U (Or.inr ⟨q, hqP, h.symm⟩), hrD q hqP⟩
          · rcases Set.mem_insert_iff.mp hq with rfl | hqP
            · exact ⟨fun h => hr1U (Or.inl ⟨p, hpP, h⟩),
                     fun h => hr2U (Or.inr ⟨p, hpP, h⟩), fun h => hrD p hpP h.symm⟩
            · exact hPgood.2 p hpP q hqP hpq
      have hsub : insert r P ⊆ P := hPmax.le_of_ge hgood_ins (Set.subset_insert r P)
      have hrP : r ∈ P := hsub (Set.mem_insert r P)
      exact hr1U (Or.inl ⟨r, hrP, rfl⟩)
    rcases c1_exists_double_diff_not_mem hS u v w with h1 | h2 | h3
    · exact hinsert (u, v, w) huK hvK hwK hvu.symm hwu.symm hwv.symm h1 huU hvU huv_D
    · exact hinsert (v, w, u) hvK hwK huK hwv.symm hvu hwu h2 hvU hwU hvw_D
    · exact hinsert (u, w, v) huK hwK hvK hwu.symm hvu.symm hwv h3 huU hwU huw_D
  let A : Set ℝ := (fun p : ℝ × ℝ × ℝ => p.1 - p.2.1) '' P
  have hinjOn : Set.InjOn (fun p : ℝ × ℝ × ℝ => p.1 - p.2.1) P := by
    intro p hp q hq heq
    by_contra hpq
    exact (hPgood.2 p hp q hq hpq).2.2 heq
  have hA_eq : Cardinal.mk ↑A = Cardinal.mk ↑P :=
    Cardinal.mk_congr (Equiv.Set.imageOfInjOn (fun p : ℝ × ℝ × ℝ => p.1 - p.2.1) P hinjOn).symm
  have hA_card : Cardinal.mk ↑A = Cardinal.continuum :=
    le_antisymm (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) (hA_eq ▸ hP_ge)
  refine ⟨A, ?_, hA_card, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp1, hp2, hp3, _, h13, h23, _⟩ := hPgood.1 p hp
    have hsub := c1_sub_not_mem hS _ (hK _ hp1 _ hp3 h13) _ (hK _ hp2 _ hp3 h23)
    have heq : (p.1 + p.2.2) - (p.2.1 + p.2.2) = p.1 - p.2.1 := by ring
    rwa [heq] at hsub
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    by_cases hpq : p = q
    · subst hpq
      have h2 := (hPgood.1 p hp).2.2.2.2.2.2
      have heq : 2 * (p.1 - p.2.1) = (p.1 - p.2.1) + (p.1 - p.2.1) := by ring
      rwa [heq] at h2
    · obtain ⟨hp1, hp2, _⟩ := hPgood.1 p hp
      obtain ⟨hq1, hq2, _⟩ := hPgood.1 q hq
      obtain ⟨h1ne, h2ne, _⟩ := hPgood.2 p hp q hq hpq
      have hsub := c1_sub_not_mem hS _ (hK _ hp1 _ hq1 h1ne) _ (hK _ hp2 _ hq2 h2ne)
      have heq : (p.1 + q.1) - (p.2.1 + q.2.1) = (p.1 - p.2.1) + (q.1 - q.2.1) := by ring
      rwa [heq] at hsub

def c2_ResidualCore (S : Set ℝ) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) ∧
  Submodule.span ℚ S = ⊤ ∧
  (∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Sᶜ) ∧
  (∀ K : Set ℝ, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → x + y ∈ S) → Cardinal.mk ↑K < Cardinal.continuum) ∧
  (∀ d : ℝ, Cardinal.mk ↑{a : ℝ | a ∉ S ∧ a + d / 2 ∈ S ∧ a - d / 2 ∈ S} < Cardinal.continuum) ∧
  (∀ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, (x + y) / 2 ∈ S) → Cardinal.mk ↑K < Cardinal.continuum)

lemma c2_lt_continuum_q_span_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hspan : Submodule.span ℚ S ≠ ⊤) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  set U : Submodule ℚ ℝ := Submodule.span ℚ S
  have hU_le : Cardinal.mk ↑(U : Set ℝ) ≤ Cardinal.continuum :=
    le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le
  rcases lt_or_eq_of_le hU_le with hU_lt | hU_eq
  · obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
    have hW_le : Cardinal.mk ↑(W : Set ℝ) ≤ Cardinal.continuum :=
      le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le
    have hW_ge : Cardinal.continuum ≤ Cardinal.mk ↑(W : Set ℝ) := by
      by_contra hW_lt
      push Not at hW_lt
      let f : (↑(U : Set ℝ)) × (↑(W : Set ℝ)) → ℝ := fun p => p.1.1 + p.2.1
      have hsurj : Function.Surjective f := by
        intro x
        have hx : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; exact Submodule.mem_top
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
        exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), rfl⟩
      have hle : Cardinal.mk ℝ ≤ Cardinal.mk ((↑(U : Set ℝ)) × (↑(W : Set ℝ))) :=
        Cardinal.mk_le_of_surjective hsurj
      rw [Cardinal.mk_real, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id] at hle
      have hlt : Cardinal.mk ↑(U : Set ℝ) * Cardinal.mk ↑(W : Set ℝ) < Cardinal.continuum :=
        Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hU_lt hW_lt
      exact not_lt_of_ge hle hlt
    refine ⟨(W : Set ℝ), ?_, le_antisymm hW_le hW_ge, ?_⟩
    · intro w hw hwS
      have h0 : w ∈ U ⊓ W := ⟨Submodule.subset_span hwS, hw⟩
      rw [hUW.inf_eq_bot, Submodule.mem_bot] at h0
      exact c1_zero_not_mem hS (h0 ▸ hwS)
    · intro x hx y hy hxyS
      have h0 : x + y ∈ U ⊓ W := ⟨Submodule.subset_span hxyS, W.add_mem hx hy⟩
      rw [hUW.inf_eq_bot, Submodule.mem_bot] at h0
      exact c1_zero_not_mem hS (h0 ▸ hxyS)
  · have hv_ex : ∃ v : ℝ, v ∉ U := by
      by_contra h
      push Not at h
      exact hspan (Submodule.eq_top_iff'.mpr h)
    rcases hv_ex with ⟨v, hv⟩
    refine ⟨(fun u : ℝ => v + u) '' (U : Set ℝ), ?_, ?_, ?_⟩
    · intro x hx hxS
      rcases hx with ⟨u, hu, rfl⟩
      have hvu : v + u ∈ U := Submodule.subset_span hxS
      have hvU : v ∈ U := by
        have hsub := U.sub_mem hvu hu
        have heq : v + u - u = v := by ring
        rwa [heq] at hsub
      exact hv hvU
    · have hinj : Function.Injective (fun u : ℝ => v + u) := fun x y h => by linarith
      rw [Cardinal.mk_image_eq hinj, hU_eq]
    · intro x hx y hy hxyS
      rcases hx with ⟨u₁, hu₁, rfl⟩
      rcases hy with ⟨u₂, hu₂, rfl⟩
      have hsum : (v + u₁) + (v + u₂) ∈ U := Submodule.subset_span hxyS
      have h2v : v + v ∈ U := by
        have hsub := U.sub_mem hsum (U.add_mem hu₁ hu₂)
        have heq : (v + u₁) + (v + u₂) - (u₁ + u₂) = v + v := by ring
        rwa [heq] at hsub
      have hsmul : (2⁻¹ : ℚ) • (v + v) ∈ U := U.smul_mem (2⁻¹ : ℚ) h2v
      have hv_eq : (2⁻¹ : ℚ) • (v + v) = v := by
        rw [Rat.smul_def]
        push_cast
        ring
      exact hv (hv_eq ▸ hsmul)

lemma c2_lt_continuum_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hcard : Cardinal.mk ↑S < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  apply c2_lt_continuum_q_span_closure hS
  intro htop
  have hlt := c1_mk_span_lt_continuum hcard
  have hset : (Submodule.span ℚ S : Set ℝ) = Set.univ := by rw [htop]; rfl
  rw [hset, Cardinal.mk_univ, Cardinal.mk_real] at hlt
  exact lt_irrefl _ hlt

lemma c2_interval_compl_bdd_above_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    {a b : ℝ} (hab : a < b) (hI : Set.Ioo a b ⊆ Sᶜ) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let I : Set ℝ := Set.Ioo (a / 2) (b / 2)
  have hI_le : Cardinal.mk ↑(I ∩ Sᶜ) ≤ Cardinal.continuum :=
    le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le
  rcases lt_or_eq_of_le hI_le with hlt | heq
  · have hzero : Set.Ioo (-((b - a) / 2)) ((b - a) / 2) ⊆ Sᶜ := by
      intro t ht
      let J : Set ℝ := Set.Ioo (max (a / 2) (a / 2 + t)) (min (b / 2) (b / 2 + t))
      have hJ_lt : max (a / 2) (a / 2 + t) < min (b / 2) (b / 2 + t) := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨by linarith, by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith⟩⟩
      have hJ_card : Cardinal.mk ↑J = Cardinal.continuum := Cardinal.mk_Ioo_real hJ_lt
      let B₁ : Set ℝ := J ∩ Sᶜ
      let B₂ : Set ℝ := {x : ℝ | x ∈ J ∧ x - t ∉ S}
      have hB₁_lt : Cardinal.mk ↑B₁ < Cardinal.continuum := by
        have hsub : B₁ ⊆ I ∩ Sᶜ := by
          intro x hx
          have hax : a / 2 < x := lt_of_le_of_lt (le_max_left _ _) hx.1.1
          have hxb : x < b / 2 := lt_of_lt_of_le hx.1.2 (min_le_left _ _)
          exact ⟨⟨hax, hxb⟩, hx.2⟩
        exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) hlt
      have hB₂_lt : Cardinal.mk ↑B₂ < Cardinal.continuum := by
        have hinj : Function.Injective (fun x : ℝ => x - t) := fun x y h => by linarith
        have hsub : (fun x : ℝ => x - t) '' B₂ ⊆ I ∩ Sᶜ := by
          rintro _ ⟨x, hx, rfl⟩
          have hax : a / 2 + t < x := lt_of_le_of_lt (le_max_right _ _) hx.1.1
          have hxb : x < b / 2 + t := lt_of_lt_of_le hx.1.2 (min_le_right _ _)
          exact ⟨⟨by linarith, by linarith⟩, hx.2⟩
        have heq_img : Cardinal.mk ↑((fun x : ℝ => x - t) '' B₂) = Cardinal.mk ↑B₂ :=
          Cardinal.mk_image_eq hinj
        rw [← heq_img]
        exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) hlt
      obtain ⟨s, hsJ, hs_not⟩ :=
        c2_exists_mem_diff_of_lt hJ_card (c2_mk_union_lt_continuum hB₁_lt hB₂_lt)
      have hsS : s ∈ S := by
        by_contra hns
        exact hs_not (Or.inl ⟨hsJ, hns⟩)
      have hstS : s - t ∈ S := by
        by_contra hnst
        exact hs_not (Or.inr ⟨hsJ, hnst⟩)
      have hsub := c1_sub_not_mem hS s hsS (s - t) hstS
      have heq_t : s - (s - t) = t := by ring
      rwa [heq_t] at hsub
    refine ⟨Set.Ioo (-((b - a) / 4)) ((b - a) / 4), ?_, Cardinal.mk_Ioo_real (by linarith), ?_⟩
    · intro x hx
      exact hzero ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx y hy
      exact hzero ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  · refine ⟨I ∩ Sᶜ, Set.inter_subset_right, heq, ?_⟩
    intro x hx y hy
    exact hI ⟨by linarith [hx.1.1, hy.1.1], by linarith [hx.1.2, hy.1.2]⟩

lemma c2_bdd_above_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hbdd : BddAbove S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases hbdd with ⟨M, hM⟩
  refine c2_interval_compl_bdd_above_closure hS (a := M) (b := M + 1) (by linarith) ?_
  intro x hx hxS
  linarith [hx.1, hM hxS]

lemma c2_bdd_below_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hbdd : BddBelow S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases hbdd with ⟨m, hm⟩
  refine c2_interval_compl_bdd_above_closure hS (a := m - 1) (b := m) (by linarith) ?_
  intro x hx hxS
  linarith [hx.2, hm hxS]

lemma c2_target_of_open_gap
    (h_gap : ∀ S : Set ℝ, c2_ResidualCore S →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  intro S hS
  by_cases h1 : Submodule.span ℚ S = ⊤
  · by_cases h2 : ∀ a b : ℝ, a < b → ¬ Set.Ioo a b ⊆ Sᶜ
    · by_cases h3 : ∀ K : Set ℝ,
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → x + y ∈ S) → Cardinal.mk ↑K < Cardinal.continuum
      · by_cases h4 : ∀ d : ℝ,
          Cardinal.mk ↑{a : ℝ | a ∉ S ∧ a + d / 2 ∈ S ∧ a - d / 2 ∈ S} < Cardinal.continuum
        · by_cases h5 : ∀ K ⊆ S,
            (∀ x ∈ K, ∀ y ∈ K, (x + y) / 2 ∈ S) → Cardinal.mk ↑K < Cardinal.continuum
          · exact h_gap S ⟨hS, h1, h2, h3, h4, h5⟩
          · push Not at h5
            rcases h5 with ⟨K, hKS, hKmid, hKge⟩
            have hKeq : Cardinal.mk ↑K = Cardinal.continuum :=
              le_antisymm (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) hKge
            have hKne : K.Nonempty := by
              by_contra h
              rw [Set.not_nonempty_iff_eq_empty] at h
              subst h
              have hzero : Cardinal.mk (↑(∅ : Set ℝ)) = 0 := Cardinal.mk_eq_zero _
              rw [hzero] at hKeq
              exact Cardinal.continuum_ne_zero hKeq.symm
            rcases hKne with ⟨s₀, hs₀⟩
            have hinj : Function.Injective (fun s : ℝ => (s - s₀) / 2) := fun x y h => by linarith
            refine ⟨(fun s : ℝ => (s - s₀) / 2) '' K, ?_, ?_, ?_⟩
            · rintro _ ⟨s, hs, rfl⟩ haS
              have hmid : (s + s₀) / 2 ∈ S := hKmid s hs s₀ hs₀
              have hsum := hS _ haS _ (hKS hs₀)
              have heq : (s - s₀) / 2 + s₀ = (s + s₀) / 2 := by ring
              rw [heq] at hsum
              exact hsum hmid
            · rw [Cardinal.mk_image_eq hinj, hKeq]
            · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
              have hsub := c1_sub_not_mem hS _ (hKmid s₁ hs₁ s₂ hs₂) _ (hKS hs₀)
              have heq : (s₁ + s₂) / 2 - s₀ = (s₁ - s₀) / 2 + (s₂ - s₀) / 2 := by ring
              rwa [heq] at hsub
        · push Not at h4
          rcases h4 with ⟨d, hdge⟩
          refine ⟨{a : ℝ | a ∉ S ∧ a + d / 2 ∈ S ∧ a - d / 2 ∈ S}, ?_, ?_, ?_⟩
          · intro a ha; exact ha.1
          · exact le_antisymm (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) hdge
          · intro x hx y hy
            have hxy := hS _ hx.2.1 _ hy.2.2
            have heq : (x + d / 2) + (y - d / 2) = x + y := by ring
            rwa [heq] at hxy
      · push Not at h3
        rcases h3 with ⟨K, hK, hKge⟩
        have hKeq : Cardinal.mk ↑K = Cardinal.continuum :=
          le_antisymm (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) hKge
        exact c2_zorn_extract_red_clique_closure hS hKeq hK
    · push Not at h2
      rcases h2 with ⟨a, b, hab, hI⟩
      exact c2_interval_compl_bdd_above_closure hS hab hI
  · exact c2_lt_continuum_q_span_closure hS h1

lemma c3_subsemigroup_coset_avoid_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    {K : AddSubsemigroup ℝ} (hK : Cardinal.mk ↑(K : Set ℝ) = Cardinal.continuum)
    {c : ℝ} (hc : ∀ k ∈ K, c + k ∉ S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let H : Set ℝ := (fun k : ℝ => c / 2 + k) '' (K : Set ℝ)
  have hH_card : Cardinal.mk ↑H = Cardinal.continuum := by
    rw [Cardinal.mk_image_eq (fun _ _ h => by linarith), hK]
  have hH_sum : ∀ x ∈ H, ∀ y ∈ H, x + y ∉ S := by
    rintro _ ⟨k1, hk1, rfl⟩ _ ⟨k2, hk2, rfl⟩
    have hsum : (c / 2 + k1) + (c / 2 + k2) = c + (k1 + k2) := by ring
    rw [hsum]
    exact hc (k1 + k2) (K.add_mem hk1 hk2)
  by_cases hE : Cardinal.mk ↑(H \ S) < Cardinal.continuum
  · have hK_avoid : ∀ k ∈ K, k ∉ S := by
      intro k hk hkS
      let E : Set ℝ := H \ S
      let E' : Set ℝ := (fun x : ℝ => x - k) '' E
      have hE' : Cardinal.mk ↑E' < Cardinal.continuum := by
        rw [Cardinal.mk_image_eq (fun _ _ h => by linarith)]
        exact hE
      obtain ⟨x, hxH, hxU⟩ := c2_exists_mem_diff_of_lt hH_card (c2_mk_union_lt_continuum hE hE')
      have hxS : x ∈ S := Classical.byContradiction fun h => hxU (Or.inl ⟨hxH, h⟩)
      have hxkH : x + k ∈ H := by
        obtain ⟨k0, hk0, rfl⟩ := hxH
        refine ⟨k0 + k, K.add_mem hk0 hk, by ring⟩
      have hxkS : x + k ∈ S := Classical.byContradiction fun h =>
        hxU (Or.inr ⟨x + k, ⟨hxkH, h⟩, by ring⟩)
      have hsub := c1_sub_not_mem hS (x + k) hxkS x hxS
      have hring : (x + k) - x = k := by ring
      rw [hring] at hsub
      exact hsub hkS
    exact ⟨(K : Set ℝ), fun k hk => hK_avoid k hk, hK,
      fun x hx y hy => hK_avoid (x + y) (K.add_mem hx hy)⟩
  · refine ⟨H \ S, fun _ hx => hx.2, ?_, fun x hx y hy => hH_sum x hx.1 y hy.1⟩
    exact le_antisymm
      (le_trans (Cardinal.mk_le_mk_of_subset Set.sdiff_subset) hH_card.le)
      (le_of_not_gt hE)

lemma c3_coset_avoid_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    {K : AddSubgroup ℝ} (hK : Cardinal.mk ↑(K : Set ℝ) = Cardinal.continuum)
    {c : ℝ} (hc : ∀ k ∈ K, c + k ∉ S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c3_subsemigroup_coset_avoid_closure hS (K := K.toAddSubsemigroup) hK hc

lemma c3_exists_compl_of_lt_continuum {K U : Submodule ℚ ℝ}
    (hUK : U ≤ K)
    (hK : Cardinal.mk ↑(K : Set ℝ) = Cardinal.continuum)
    (hU : Cardinal.mk ↑(U : Set ℝ) < Cardinal.continuum) :
    ∃ W : Submodule ℚ ℝ, W ≤ K ∧ U ⊓ W = ⊥ ∧ Cardinal.mk ↑(W : Set ℝ) = Cardinal.continuum := by
  let U' : Submodule ℚ K := U.comap K.subtype
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl U'
  let W : Submodule ℚ ℝ := W'.map K.subtype
  have hWK : W ≤ K := by
    rintro x ⟨⟨y, hyK⟩, _, rfl⟩
    exact hyK
  have hUW : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU, ⟨⟨y, hyK⟩, hyW', rfl⟩⟩
    have h0 : (⟨y, hyK⟩ : K) ∈ U' ⊓ W' := ⟨hxU, hyW'⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at h0
    exact congrArg Subtype.val h0
  have hWcard : Cardinal.mk ↑(W : Set ℝ) = Cardinal.continuum := by
    refine le_antisymm (le_trans (Cardinal.mk_le_mk_of_subset hWK) hK.le) ?_
    by_contra hlt
    push Not at hlt
    let f : Prod ↥(U : Set ℝ) ↥(W : Set ℝ) → ↥(K : Set ℝ) :=
      fun p => ⟨p.1.1 + p.2.1, K.add_mem (hUK p.1.2) (hWK p.2.2)⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨x, hxK⟩
      have htop : (⟨x, hxK⟩ : K) ∈ U' ⊔ W' := by
        rw [hcompl.sup_eq_top]
        trivial
      obtain ⟨u', hu', w', hw', heq⟩ := Submodule.mem_sup.mp htop
      refine ⟨(⟨u'.1, hu'⟩, ⟨w'.1, ⟨w', hw', rfl⟩⟩), ?_⟩
      ext
      exact congrArg Subtype.val heq
    have hle := Cardinal.mk_le_of_surjective hsurj
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hK] at hle
    exact not_lt_of_ge hle (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hU hlt)
  exact ⟨W, hWK, hUW, hWcard⟩

lemma c3_basis_projection_sparse_coset_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    {K : Submodule ℚ ℝ} (hK : Cardinal.mk ↑(K : Set ℝ) = Cardinal.continuum)
    {c : ℝ} (hsparse : Cardinal.mk ↑(((fun k : ℝ => c + k) '' (K : Set ℝ)) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let Bbad : Set ℝ := {k : ℝ | k ∈ K ∧ c + k ∈ S}
  have hBbad_img : (fun k : ℝ => c + k) '' Bbad = ((fun k : ℝ => c + k) '' (K : Set ℝ)) ∩ S := by
    ext y
    constructor
    · rintro ⟨k, ⟨hkK, hckS⟩, rfl⟩
      exact ⟨⟨k, hkK, rfl⟩, hckS⟩
    · rintro ⟨⟨k, hkK, rfl⟩, hckS⟩
      exact ⟨k, ⟨hkK, hckS⟩, rfl⟩
  have hBbad_card : Cardinal.mk ↑Bbad < Cardinal.continuum := by
    rw [← Cardinal.mk_image_eq (f := fun k : ℝ => c + k) (fun _ _ h => by linarith), hBbad_img]
    exact hsparse
  let U : Submodule ℚ ℝ := Submodule.span ℚ Bbad
  have hUK : U ≤ K := Submodule.span_le.mpr (fun _ hk => hk.1)
  have hUcard : Cardinal.mk ↑(U : Set ℝ) < Cardinal.continuum := c1_mk_span_lt_continuum hBbad_card
  obtain ⟨W, hWK, hUW, hWcard⟩ := c3_exists_compl_of_lt_continuum hUK hK hUcard
  obtain ⟨w0, hw0W, hw0_ne⟩ := c2_exists_mem_diff_of_lt hWcard (c2_mk_singleton_lt_continuum 0)
  have hw0_ne0 : w0 ≠ 0 := by
    intro h0
    exact hw0_ne h0
  let L : Submodule ℚ ℝ := Submodule.span ℚ ({w0} : Set ℝ)
  have hLW : L ≤ W := Submodule.span_le.mpr (by intro x hx; rw [Set.mem_singleton_iff] at hx; rwa [hx])
  have hLcard : Cardinal.mk ↑(L : Set ℝ) < Cardinal.continuum :=
    c1_mk_span_lt_continuum (c2_mk_singleton_lt_continuum w0)
  obtain ⟨W', hW'W, hLW', hW'card⟩ := c3_exists_compl_of_lt_continuum hLW hWcard hLcard
  refine c3_coset_avoid_closure hS (K := W'.toAddSubgroup) hW'card (c := c + w0) ?_
  intro w' hw' hmem
  have hw_memK : w0 + w' ∈ K := hWK (W.add_mem hw0W (hW'W hw'))
  have hsum_eq : (c + w0) + w' = c + (w0 + w') := by ring
  rw [hsum_eq] at hmem
  have hw_in_U : w0 + w' ∈ U := Submodule.subset_span ⟨hw_memK, hmem⟩
  have hw_in_W : w0 + w' ∈ W := W.add_mem hw0W (hW'W hw')
  have hw_in_bot : w0 + w' ∈ U ⊓ W := ⟨hw_in_U, hw_in_W⟩
  rw [hUW, Submodule.mem_bot] at hw_in_bot
  have hw'_eq : w' = -w0 := by linarith
  have hw0_in_L : w0 ∈ L := Submodule.subset_span (Set.mem_singleton w0)
  have hw0_in_W' : w0 ∈ W' := by
    have hneg : -w' ∈ W' := W'.neg_mem hw'
    have heq : -w' = w0 := by linarith
    rwa [heq] at hneg
  have h0 : w0 ∈ L ⊓ W' := ⟨hw0_in_L, hw0_in_W'⟩
  rw [hLW', Submodule.mem_bot] at h0
  exact hw0_ne0 h0

lemma c3_add_avoid_S_sym_fiber_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {c : ℝ}
    (hcard : Cardinal.mk ↑{x : ℝ | x ∉ S ∧ c + x ∈ S ∧ c - x ∈ S} = Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  refine ⟨{x : ℝ | x ∉ S ∧ c + x ∈ S ∧ c - x ∈ S}, fun _ hx => hx.1, hcard, ?_⟩
  intro x hx y hy
  have hsub := c1_sub_not_mem hS (c + x) hx.2.1 (c - y) hy.2.2
  have heq : (c + x) - (c - y) = x + y := by ring
  rwa [heq] at hsub

lemma c3_exists_pos_rat_avoid_double {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (x : ℝ) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) * x ∉ S ∧ 2 * ((q : ℝ) * x) ∉ S := by
  by_cases hx : x ∈ S
  · obtain ⟨y, hy, hyS, h2yS⟩ := c1_exists_avoid_double_of_mem hS hx
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨2, by norm_num, by simpa using hyS, by simpa using h2yS⟩
    · exact ⟨3, by norm_num, by simpa using hyS, by simpa using h2yS⟩
    · exact ⟨5, by norm_num, by simpa using hyS, by simpa using h2yS⟩
    · exact ⟨7, by norm_num, by simpa using hyS, by simpa using h2yS⟩
  · by_cases h2x : 2 * x ∈ S
    · obtain ⟨y, hy, hyS, h2yS⟩ := c1_exists_avoid_double_of_mem hS h2x
      rcases hy with rfl | rfl | rfl | rfl
      · refine ⟨4, by norm_num, ?_, ?_⟩
        · have heq : ((4 : ℚ) : ℝ) * x = 2 * (2 * x) := by push_cast; ring
          rwa [heq]
        · have heq : 2 * (((4 : ℚ) : ℝ) * x) = 2 * (2 * (2 * x)) := by push_cast; ring
          rwa [heq]
      · refine ⟨6, by norm_num, ?_, ?_⟩
        · have heq : ((6 : ℚ) : ℝ) * x = 3 * (2 * x) := by push_cast; ring
          rwa [heq]
        · have heq : 2 * (((6 : ℚ) : ℝ) * x) = 2 * (3 * (2 * x)) := by push_cast; ring
          rwa [heq]
      · refine ⟨10, by norm_num, ?_, ?_⟩
        · have heq : ((10 : ℚ) : ℝ) * x = 5 * (2 * x) := by push_cast; ring
          rwa [heq]
        · have heq : 2 * (((10 : ℚ) : ℝ) * x) = 2 * (5 * (2 * x)) := by push_cast; ring
          rwa [heq]
      · refine ⟨14, by norm_num, ?_, ?_⟩
        · have heq : ((14 : ℚ) : ℝ) * x = 7 * (2 * x) := by push_cast; ring
          rwa [heq]
        · have heq : 2 * (((14 : ℚ) : ℝ) * x) = 2 * (7 * (2 * x)) := by push_cast; ring
          rwa [heq]
    · exact ⟨1, by norm_num, by simpa using hx, by simpa using h2x⟩

lemma c3_hamel_coloring_basis_dichotomy {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    ∃ B' : Set ℝ,
      Submodule.span ℚ B' = ⊤ ∧
      LinearIndependent ℚ (Subtype.val : B' → ℝ) ∧
      Cardinal.mk ↑B' = Cardinal.continuum ∧
      (∀ x ∈ B', x ∉ S ∧ 2 * x ∉ S) ∧
      ((∃ A ⊆ B', Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∉ S) ∨
       (∃ K ⊆ B', Cardinal.mk ↑K = Cardinal.continuum ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x + y ∈ S) →
       ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have hq : ∀ i, ∃ q : ℚ, 0 < q ∧ (q : ℝ) * b i ∉ S ∧ 2 * ((q : ℝ) * b i) ∉ S :=
    fun i => c3_exists_pos_rat_avoid_double hS (b i)
  choose q hq_pos hq_notS hq_not2S using hq
  let u : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℚˣ :=
    fun i => Units.mk0 (q i) (ne_of_gt (hq_pos i))
  let b' := b.unitsSMul u
  let B' : Set ℝ := Set.range b'
  have hspan : Submodule.span ℚ B' = ⊤ := b'.span_eq
  have hlin : LinearIndependent ℚ (Subtype.val : B' → ℝ) := by
    let e := Equiv.ofInjective b' b'.linearIndependent.injective
    have hcomp : (Subtype.val : B' → ℝ) = b' ∘ e.symm := by
      ext y
      have hy := e.apply_symm_apply y
      exact (congrArg Subtype.val hy).symm
    rw [hcomp]
    exact b'.linearIndependent.comp e.symm e.symm.injective
  have hcard : Cardinal.mk ↑B' = Cardinal.continuum := by
    refine le_antisymm ?_ ?_
    · rw [← Cardinal.mk_real]
      exact Cardinal.mk_set_le B'
    · by_contra hlt
      push Not at hlt
      have hsp := c1_mk_span_lt_continuum hlt
      rw [hspan] at hsp
      have htop : Cardinal.mk ↑((⊤ : Submodule ℚ ℝ) : Set ℝ) = Cardinal.continuum := by
        rw [Submodule.top_coe, Cardinal.mk_univ, Cardinal.mk_real]
      rw [htop] at hsp
      exact lt_irrefl _ hsp
  have havoid : ∀ x ∈ B', x ∉ S ∧ 2 * x ∉ S := by
    rintro x ⟨i, rfl⟩
    have hbi : b' i = (q i : ℝ) * b i := by
      rw [Module.Basis.unitsSMul_apply]
      change (q i : ℚ) • b i = (q i : ℝ) * b i
      rw [Rat.smul_def]
    rw [hbi]
    exact ⟨hq_notS i, hq_not2S i⟩
  refine ⟨B', hspan, hlin, hcard, havoid, ?_⟩
  rintro (⟨A, hAB', hAcard, hAblue⟩ | ⟨K, _, hKcard, hKred⟩)
  · refine ⟨A, fun x hx => (havoid x (hAB' hx)).1, hAcard, ?_⟩
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      have h2 : x + x = 2 * x := by ring
      rw [h2]
      exact (havoid x (hAB' hx)).2
    · exact hAblue x hx y hy hxy
  · exact c2_zorn_extract_red_clique_closure hS hKcard hKred

lemma c3_sumset_subset_diff_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    {A : Set ℝ} (hAS : A ⊆ Sᶜ) (hAcard : Cardinal.mk ↑A = Cardinal.continuum)
    (hAdiff : ∀ x ∈ A, ∀ y ∈ A, ∃ a ∈ S, ∃ b ∈ S, x + y = a - b) :
    ∃ B ⊆ Sᶜ, Cardinal.mk ↑B = Cardinal.continuum ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ S := by
  refine ⟨A, hAS, hAcard, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha, b, hb, hxy⟩ := hAdiff x hx y hy
  rw [hxy]
  exact c1_sub_not_mem hS a ha b hb

lemma c3_sumset_subset_sum_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    {A : Set ℝ} (hAS : A ⊆ Sᶜ) (hAcard : Cardinal.mk ↑A = Cardinal.continuum)
    (hAsum : ∀ x ∈ A, ∀ y ∈ A, ∃ a ∈ S, ∃ b ∈ S, x + y = a + b) :
    ∃ B ⊆ Sᶜ, Cardinal.mk ↑B = Cardinal.continuum ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ S := by
  refine ⟨A, hAS, hAcard, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha, b, hb, hxy⟩ := hAsum x hx y hy
  rw [hxy]
  exact hS a ha b hb

def c3_ResidualCore (S : Set ℝ) : Prop :=
  c2_ResidualCore S ∧
  (∀ K : AddSubgroup ℝ, Cardinal.mk ↑(K : Set ℝ) = Cardinal.continuum → ∀ c : ℝ, ∃ k ∈ K, c + k ∈ S) ∧
  (∀ K : Submodule ℚ ℝ, Cardinal.mk ↑(K : Set ℝ) = Cardinal.continuum →
    ∀ c : ℝ, Cardinal.mk ↑(((fun k : ℝ => c + k) '' (K : Set ℝ)) ∩ S) = Cardinal.continuum) ∧
  (∀ c : ℝ, Cardinal.mk ↑{x : ℝ | x ∉ S ∧ c + x ∈ S ∧ c - x ∈ S} < Cardinal.continuum)

lemma c3_target_of_open_gap
    (h_gap : ∀ S : Set ℝ, c3_ResidualCore S →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  refine c2_target_of_open_gap ?_
  intro S hcore2
  have hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S := hcore2.1
  by_cases h1 : ∀ K : AddSubgroup ℝ, Cardinal.mk ↑(K : Set ℝ) = Cardinal.continuum →
      ∀ c : ℝ, ∃ k ∈ K, c + k ∈ S
  · by_cases h2 : ∀ K : Submodule ℚ ℝ, Cardinal.mk ↑(K : Set ℝ) = Cardinal.continuum →
        ∀ c : ℝ, Cardinal.mk ↑(((fun k : ℝ => c + k) '' (K : Set ℝ)) ∩ S) = Cardinal.continuum
    · by_cases h3 : ∀ c : ℝ, Cardinal.mk ↑{x : ℝ | x ∉ S ∧ c + x ∈ S ∧ c - x ∈ S} < Cardinal.continuum
      · exact h_gap S ⟨hcore2, h1, h2, h3⟩
      · push Not at h3
        obtain ⟨c, hc⟩ := h3
        have hle : Cardinal.mk ↑{x : ℝ | x ∉ S ∧ c + x ∈ S ∧ c - x ∈ S} ≤ Cardinal.continuum := by
          rw [← Cardinal.mk_real]
          exact Cardinal.mk_set_le _
        exact c3_add_avoid_S_sym_fiber_closure hS (le_antisymm hle hc)
    · push Not at h2
      obtain ⟨K, hK, c, hne⟩ := h2
      have hle : Cardinal.mk ↑(((fun k : ℝ => c + k) '' (K : Set ℝ)) ∩ S) ≤ Cardinal.continuum := by
        rw [← Cardinal.mk_real]
        exact Cardinal.mk_set_le _
      exact c3_basis_projection_sparse_coset_closure hS hK (lt_of_le_of_ne hle hne)
  · push Not at h1
    obtain ⟨K, hK, c, hc⟩ := h1
    exact c3_coset_avoid_closure hS hK hc

lemma c4_diff_fiber_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {c : ℝ}
    (hcard : Cardinal.mk ↑{x : ℝ | x ∉ S ∧ x + c ∈ S ∧ x - c ∈ S} = Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  refine ⟨{x : ℝ | x ∉ S ∧ x + c ∈ S ∧ x - c ∈ S}, fun x hx => hx.1, hcard, ?_⟩
  intro x hx y hy
  have hxy : x + y = (x + c) + (y - c) := by ring
  rw [hxy]
  exact hS _ hx.2.1 _ hy.2.2

lemma c4_diff_fiber_mem_S_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {c : ℝ} (hc : c ∈ S)
    (hcard : Cardinal.mk ↑{x : ℝ | x + c ∈ S ∧ x - c ∈ S} = Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  apply c4_diff_fiber_closure hS (c := c)
  have hEq : {x : ℝ | x ∉ S ∧ x + c ∈ S ∧ x - c ∈ S} = {x : ℝ | x + c ∈ S ∧ x - c ∈ S} := by
    ext x
    constructor
    · intro hx; exact ⟨hx.2.1, hx.2.2⟩
    · intro hx; exact ⟨fun hxS => hS x hxS c hc hx.1, hx.1, hx.2⟩
  rw [hEq]
  exact hcard

lemma c4_sumset_in_S_closure {S B : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hBcard : Cardinal.mk ↑B = Cardinal.continuum)
    (hBsum : ∀ x ∈ B, ∀ y ∈ B, x + y ∈ S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  obtain ⟨b₀, hb₀, _⟩ := c2_exists_mem_diff_of_lt hBcard (c2_mk_singleton_lt_continuum 0)
  refine ⟨(fun b => b - b₀) '' B, ?_, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    have h1 : b - b₀ = (b + b₀) - (b₀ + b₀) := by ring
    rw [Set.mem_compl_iff]
    dsimp only
    rw [h1]
    exact c1_sub_not_mem hS _ (hBsum b hb b₀ hb₀) _ (hBsum b₀ hb₀ b₀ hb₀)
  · rw [Cardinal.mk_image_eq (fun x y (hxy : x - b₀ = y - b₀) => by linarith)]
    exact hBcard
  · rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
    have h2 : (b₁ - b₀) + (b₂ - b₀) = (b₁ + b₂) - (b₀ + b₀) := by ring
    dsimp only
    rw [h2]
    exact c1_sub_not_mem hS _ (hBsum b₁ hb₁ b₂ hb₂) _ (hBsum b₀ hb₀ b₀ hb₀)

lemma c4_thick_half_sumset_closure {S J U : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hJsum : ∀ x ∈ J, ∀ y ∈ J, x + y ∉ S)
    (hUcard : Cardinal.mk ↑U = Cardinal.continuum)
    (hU1 : ∀ x ∈ U, Cardinal.mk ↑(J ∩ ((fun y => y + x) '' J)) = Cardinal.continuum)
    (hU2 : ∀ x ∈ U, ∀ y ∈ U, Cardinal.mk ↑(J ∩ ((fun z => z + (x + y)) '' J)) = Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hlt : Cardinal.mk ↑(J \ S) < Cardinal.continuum
  · have h_avoid : ∀ t : ℝ, Cardinal.mk ↑(J ∩ ((fun y => y + t) '' J)) = Cardinal.continuum → t ∉ S := by
      intro t ht
      have hshift : Cardinal.mk ↑((fun y => y + t) '' (J \ S)) < Cardinal.continuum := by
        rw [Cardinal.mk_image_eq (fun x y (hxy : x + t = y + t) => by linarith)]
        exact hlt
      have hbad := c2_mk_union_lt_continuum hlt hshift
      obtain ⟨a, ⟨haJ, b, hbJ, rfl⟩, haBad⟩ := c2_exists_mem_diff_of_lt ht hbad
      have haS : b + t ∈ S := by
        by_contra hnot
        exact haBad (Or.inl ⟨haJ, hnot⟩)
      have hbS : b ∈ S := by
        by_contra hnot
        exact haBad (Or.inr ⟨b, ⟨hbJ, hnot⟩, rfl⟩)
      have hsub : t = (b + t) - b := by ring
      rw [hsub]
      exact c1_sub_not_mem hS _ haS _ hbS
    refine ⟨U, fun x hx => h_avoid x (hU1 x hx), hUcard, fun x hx y hy => h_avoid (x + y) (hU2 x hx y hy)⟩
  · have hle : Cardinal.mk ↑(J \ S) ≤ Cardinal.continuum := by
      calc Cardinal.mk ↑(J \ S) ≤ Cardinal.mk ℝ := Cardinal.mk_set_le (J \ S)
        _ = Cardinal.continuum := Cardinal.mk_real
    have heq : Cardinal.mk ↑(J \ S) = Cardinal.continuum := le_antisymm hle (not_lt.mp hlt)
    refine ⟨J \ S, fun x hx => hx.2, heq, fun x hx y hy => hJsum x hx.1 y hy.1⟩

lemma c4_blue_clique_closure {S B : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hBcard : Cardinal.mk ↑B = Cardinal.continuum)
    (hBblue : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ∈ S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c2_zorn_extract_red_clique_closure hS hBcard hBblue

lemma c4_exists_maximal_sumfree {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    ∃ M : Set ℝ, S ⊆ M ∧
      (∀ a ∈ M, ∀ b ∈ M, a + b ∉ M) ∧
      (∀ x : ℝ, x ∉ M → x = 0 ∨ 2 * x ∈ M ∨ (∃ a ∈ M, ∃ b ∈ M, x = a + b) ∨ (∃ a ∈ M, ∃ b ∈ M, x = a - b)) := by
  let F : Set (Set ℝ) := {T : Set ℝ | S ⊆ T ∧ ∀ a ∈ T, ∀ b ∈ T, a + b ∉ T}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ F, ∀ s ∈ c, s ⊆ ub := by
    intro c hcF hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨s₀, hs₀⟩
      exact (hcF hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
    · rintro a ⟨s₁, hs₁, ha⟩ b ⟨s₂, hs₂, hb⟩ ⟨s₃, hs₃, hab⟩
      have hsub12 : ∃ s₁₂ ∈ c, s₁ ⊆ s₁₂ ∧ s₂ ⊆ s₁₂ := by
        rcases hch.total hs₁ hs₂ with h12 | h21
        · exact ⟨s₂, hs₂, h12, subset_rfl⟩
        · exact ⟨s₁, hs₁, subset_rfl, h21⟩
      rcases hsub12 with ⟨s₁₂, hs₁₂, h1, h2⟩
      have hsub : ∃ s ∈ c, s₁₂ ⊆ s ∧ s₃ ⊆ s := by
        rcases hch.total hs₁₂ hs₃ with h | h
        · exact ⟨s₃, hs₃, h, subset_rfl⟩
        · exact ⟨s₁₂, hs₁₂, subset_rfl, h⟩
      rcases hsub with ⟨s, hs, h12s, h3s⟩
      exact (hcF hs).2 a (h12s (h1 ha)) b (h12s (h2 hb)) (h3s hab)
  have hSF : S ∈ F := ⟨subset_rfl, hS⟩
  obtain ⟨M, hSM, hMmax⟩ := zorn_subset_nonempty F hchain S hSF
  refine ⟨M, hSM, hMmax.prop.2, ?_⟩
  intro x hxM
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hx0, h2x, hsum, hdiff⟩
  have hMx : M ∪ {x} ∈ F := by
    refine ⟨hSM.trans Set.subset_union_left, ?_⟩
    intro a ha b hb hab
    rcases ha with haM | haX
    · rcases hb with hbM | hbX
      · rcases hab with habM | habX
        · exact hMmax.prop.2 a haM b hbM habM
        · exact hsum a haM b hbM (Set.mem_singleton_iff.mp habX).symm
      · rw [Set.mem_singleton_iff] at hbX
        rw [hbX] at hab
        rcases hab with habM | habX
        · exact hdiff (a + x) habM a haM (by ring)
        · have hx' : a + x = x := Set.mem_singleton_iff.mp habX
          have ha0 : a = 0 := by linarith
          exact c1_zero_not_mem hMmax.prop.2 (ha0 ▸ haM)
    · rw [Set.mem_singleton_iff] at haX
      rw [haX] at hab
      rcases hb with hbM | hbX
      · rcases hab with habM | habX
        · exact hdiff (x + b) habM b hbM (by ring)
        · have hx' : x + b = x := Set.mem_singleton_iff.mp habX
          have hb0 : b = 0 := by linarith
          exact c1_zero_not_mem hMmax.prop.2 (hb0 ▸ hbM)
      · rw [Set.mem_singleton_iff] at hbX
        rw [hbX] at hab
        rcases hab with habM | habX
        · have h2 : x + x = 2 * x := by ring
          rw [h2] at habM
          exact h2x habM
        · have hx' : x + x = x := Set.mem_singleton_iff.mp habX
          exact hx0 (by linarith)
  have hsub : M ∪ {x} ⊆ M := hMmax.le_of_ge hMx Set.subset_union_left
  exact hxM (hsub (Or.inr rfl))

lemma c4_addhom_preimage_Ioo_continuum (f : ℝ →+ ℝ) (hf : f ≠ 0) {c d : ℝ} (hcd : c < d) :
    Cardinal.mk ↑(f ⁻¹' Set.Ioo c d) = Cardinal.continuum := by
  have hne : ∃ x₀ : ℝ, f x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (AddMonoidHom.ext h)
  rcases hne with ⟨x₀, hx₀⟩
  have hpos : 0 < |f x₀| := abs_pos.mpr hx₀
  obtain ⟨q, hq0, hqlt⟩ := exists_rat_btwn (div_pos (sub_pos.mpr hcd) hpos)
  have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  let v : ℝ := if 0 < f x₀ then (q : ℚ) • x₀ else (-q : ℚ) • x₀
  have hfv : f v = (q : ℝ) * |f x₀| := by
    have hlin : ∀ (r : ℚ) (x : ℝ), f (r • x) = (r : ℝ) * f x := fun r x => by
      have h := f.toRatLinearMap.map_smul r x
      simpa [Rat.smul_def] using h
    by_cases hsign : 0 < f x₀
    · simp only [v, hsign, ite_true, hlin, abs_of_pos hsign]
    · have hneg : f x₀ < 0 := lt_of_le_of_ne (not_lt.mp hsign) hx₀
      simp only [v, hsign, ite_false, hlin, abs_of_neg hneg, Rat.cast_neg]
      ring
  set δ : ℝ := f v
  have hδpos : 0 < δ := by rw [hfv]; exact mul_pos hq0' hpos
  have hδlt : δ < d - c := by
    rw [hfv]
    exact (lt_div_iff₀ hpos).mp hqlt
  have hcov : (Set.univ : Set ℝ) ⊆ ⋃ n : ℤ, (fun y => y - n • v) '' (f ⁻¹' Set.Ioo c d) := by
    intro x _
    let n : ℤ := ⌊(c - f x) / δ⌋ + 1
    refine Set.mem_iUnion.mpr ⟨n, x + n • v, ?_, by simp⟩
    have hmem : f (x + n • v) = f x + (n : ℝ) * δ := by
      rw [map_add, map_zsmul, zsmul_eq_mul]
    rw [Set.mem_preimage, hmem, Set.mem_Ioo]
    have h1 : (c - f x) / δ < (n : ℝ) := by
      simp only [n, Int.cast_add, Int.cast_one]
      exact Int.lt_floor_add_one _
    have h2 : (n : ℝ) ≤ (c - f x) / δ + 1 := by
      simp only [n, Int.cast_add, Int.cast_one]
      linarith [Int.floor_le ((c - f x) / δ)]
    have h1' : c - f x < (n : ℝ) * δ := (div_lt_iff₀ hδpos).mp h1
    have h2' : (n : ℝ) * δ ≤ c - f x + δ := by
      have := mul_le_mul_of_nonneg_right h2 (le_of_lt hδpos)
      have hdiv : ((c - f x) / δ + 1) * δ = c - f x + δ := by field_simp [ne_of_gt hδpos]
      linarith
    constructor <;> linarith
  have hle_c : Cardinal.mk ↑(f ⁻¹' Set.Ioo c d) ≤ Cardinal.continuum := by
    calc Cardinal.mk ↑(f ⁻¹' Set.Ioo c d) ≤ Cardinal.mk ℝ := Cardinal.mk_set_le _
      _ = Cardinal.continuum := Cardinal.mk_real
  refine le_antisymm hle_c (not_lt.mp ?_)
  intro hlt
  have h1 : Cardinal.continuum ≤ Cardinal.mk ↑(⋃ n : ℤ, (fun y => y - n • v) '' (f ⁻¹' Set.Ioo c d)) := by
    calc Cardinal.continuum = Cardinal.mk ℝ := Cardinal.mk_real.symm
      _ = Cardinal.mk ↑(Set.univ : Set ℝ) := by simp
      _ ≤ _ := Cardinal.mk_le_mk_of_subset hcov
  have h2 : Cardinal.mk ↑(⋃ n : ℤ, (fun y => y - n • v) '' (f ⁻¹' Set.Ioo c d)) ≤
      Cardinal.aleph0 * Cardinal.mk ↑(f ⁻¹' Set.Ioo c d) := by
    calc Cardinal.mk ↑(⋃ n : ℤ, (fun y => y - n • v) '' (f ⁻¹' Set.Ioo c d))
        ≤ Cardinal.sum (fun n : ℤ => Cardinal.mk ↑((fun y => y - n • v) '' (f ⁻¹' Set.Ioo c d))) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ = Cardinal.sum (fun _ : ℤ => Cardinal.mk ↑(f ⁻¹' Set.Ioo c d)) := by
          congr 1; funext n
          exact Cardinal.mk_image_eq (fun a b (hab : a - n • v = b - n • v) => by linarith)
      _ = Cardinal.mk ℤ * Cardinal.mk ↑(f ⁻¹' Set.Ioo c d) := by
          rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
      _ = Cardinal.aleph0 * Cardinal.mk ↑(f ⁻¹' Set.Ioo c d) := by rw [Cardinal.mk_int]
  have h3 : Cardinal.aleph0 * Cardinal.mk ↑(f ⁻¹' Set.Ioo c d) < Cardinal.continuum :=
    Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum Cardinal.aleph0_lt_continuum hlt
  exact not_lt_of_ge (h1.trans h2) h3

lemma c4_addhom_open_avoid_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (f : ℝ →+ ℝ) (hf : f ≠ 0) {a b : ℝ} (hab : a < b)
    (hmiss : ∀ s ∈ S, f s ∉ Set.Ioo a b) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let J : Set ℝ := f ⁻¹' Set.Ioo (a / 2) (b / 2)
  let U : Set ℝ := f ⁻¹' Set.Ioo (-(b - a) / 16) ((b - a) / 16)
  let K : Set ℝ := f ⁻¹' Set.Ioo (a / 2 + (b - a) / 8) (b / 2 - (b - a) / 8)
  have hKcard : Cardinal.mk ↑K = Cardinal.continuum :=
    c4_addhom_preimage_Ioo_continuum f hf (by linarith)
  have hUcard : Cardinal.mk ↑U = Cardinal.continuum :=
    c4_addhom_preimage_Ioo_continuum f hf (by linarith)
  have hshift : ∀ t : ℝ, -(b - a) / 8 < f t → f t < (b - a) / 8 →
      Cardinal.mk ↑(J ∩ ((fun y => y + t) '' J)) = Cardinal.continuum := by
    intro t ht1 ht2
    have hKsub : K ⊆ J ∩ ((fun y => y + t) '' J) := by
      intro z hz
      rw [Set.mem_preimage, Set.mem_Ioo] at hz
      refine ⟨?_, z - t, ?_, by ring⟩
      · rw [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> linarith
      · rw [Set.mem_preimage, map_sub, Set.mem_Ioo]
        constructor <;> linarith
    refine le_antisymm ?_ (hKcard ▸ Cardinal.mk_le_mk_of_subset hKsub)
    calc Cardinal.mk ↑(J ∩ ((fun y => y + t) '' J)) ≤ Cardinal.mk ℝ := Cardinal.mk_set_le _
      _ = Cardinal.continuum := Cardinal.mk_real
  refine c4_thick_half_sumset_closure (J := J) hS ?_ hUcard ?_ ?_
  · intro x hx y hy hxy
    rw [Set.mem_preimage, Set.mem_Ioo] at hx hy
    apply hmiss (x + y) hxy
    rw [map_add, Set.mem_Ioo]
    constructor <;> linarith
  · intro x hx
    rw [Set.mem_preimage, Set.mem_Ioo] at hx
    exact hshift x (by linarith) (by linarith)
  · intro x hx y hy
    rw [Set.mem_preimage, Set.mem_Ioo] at hx hy
    exact hshift (x + y) (by rw [map_add]; linarith) (by rw [map_add]; linarith)

def c4_ResidualCore (S : Set ℝ) : Prop :=
  c3_ResidualCore S ∧
  (∀ x : ℝ, x ∉ S → x = 0 ∨ 2 * x ∈ S ∨ (∃ a ∈ S, ∃ b ∈ S, x = a + b) ∨ (∃ a ∈ S, ∃ b ∈ S, x = a - b)) ∧
  (∀ c : ℝ, Cardinal.mk ↑{x : ℝ | x ∉ S ∧ x + c ∈ S ∧ x - c ∈ S} < Cardinal.continuum) ∧
  (∀ f : ℝ →+ ℝ, f ≠ 0 → ∀ a b : ℝ, a < b → ∃ s ∈ S, f s ∈ Set.Ioo a b) ∧
  (∀ B : Set ℝ, Cardinal.mk ↑B = Cardinal.continuum → ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x + y ∉ S)

lemma c5_diff_fiber_dyadic_halving {S : Set ℝ}
    (_hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hdiff : ∀ c : ℝ, Cardinal.mk ↑{x : ℝ | x ∉ S ∧ x + c ∈ S ∧ x - c ∈ S} < Cardinal.continuum)
    {d : ℝ} (hd : Cardinal.mk ↑(S ∩ ((fun y => y + d) '' S)) = Cardinal.continuum) :
    Cardinal.mk ↑(S ∩ ((fun y => y + d / 2) '' S)) = Cardinal.continuum := by
  let E : Set ℝ := S ∩ ((fun y => y + d) '' S)
  let X : Set ℝ := (fun y => y - d / 2) '' E
  have hXcard : Cardinal.mk ↑X = Cardinal.continuum := by
    have hinj : Function.Injective (fun y : ℝ => y - d / 2) := fun a b hab => by linarith
    rw [Cardinal.mk_image_eq hinj]
    exact hd
  have hXbad : Cardinal.mk ↑(X \ S) < Cardinal.continuum := by
    have hsub : X \ S ⊆ {x : ℝ | x ∉ S ∧ x + d / 2 ∈ S ∧ x - d / 2 ∈ S} := by
      rintro x ⟨⟨y, ⟨hyS, z, hzS, rfl⟩, rfl⟩, hxnot⟩
      refine ⟨hxnot, ?_, ?_⟩
      · have : z + d - d / 2 + d / 2 = z + d := by ring
        rw [this]
        exact hyS
      · have : z + d - d / 2 - d / 2 = z := by ring
        rw [this]
        exact hzS
    exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) (hdiff (d / 2))
  have hXgood_ge : Cardinal.continuum ≤ Cardinal.mk ↑(X ∩ S) := by
    by_contra hlt
    have hlt' : Cardinal.mk ↑(X ∩ S) < Cardinal.continuum := lt_of_not_ge hlt
    have hcov : X ⊆ (X ∩ S) ∪ (X \ S) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hx, hxS⟩
      · exact Or.inr ⟨hx, hxS⟩
    have hle := Cardinal.mk_le_mk_of_subset hcov
    have hlt2 := lt_of_le_of_lt hle (c2_mk_union_lt_continuum hlt' hXbad)
    rw [hXcard] at hlt2
    exact lt_irrefl _ hlt2
  have hsub2 : X ∩ S ⊆ S ∩ ((fun y => y + d / 2) '' S) := by
    rintro x ⟨⟨y, ⟨_, z, hzS, rfl⟩, rfl⟩, hxS⟩
    refine ⟨hxS, z, hzS, by ring⟩
  exact le_antisymm
    (le_trans (Cardinal.mk_set_le _) (by rw [Cardinal.mk_real]))
    (le_trans hXgood_ge (Cardinal.mk_le_mk_of_subset hsub2))

lemma c5_bdd_diff_fiber_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hfib : ∃ κ : Cardinal, κ < Cardinal.continuum ∧
      ∀ t : ℝ, t ≠ 0 → Cardinal.mk ↑(S ∩ ((fun y => y + t) '' S)) ≤ κ) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases hfib with ⟨κ, hκ, hfib⟩
  by_cases hScard : Cardinal.mk ↑S < Cardinal.continuum
  · exact c2_lt_continuum_closure hS hScard
  have hS_eq : Cardinal.mk ↑S = Cardinal.continuum :=
    le_antisymm (le_trans (Cardinal.mk_set_le S) (by rw [Cardinal.mk_real])) (le_of_not_gt hScard)
  have h1_lt : (1 : Cardinal) < Cardinal.continuum :=
    lt_of_lt_of_le (by exact_mod_cast Cardinal.one_lt_aleph0) Cardinal.aleph0_le_continuum
  have hS_nontriv : ∃ s₀ ∈ S, ∃ s₁ ∈ S, s₀ ≠ s₁ := by
    by_contra h
    have hsub : S.Subsingleton := by
      intro a ha b hb
      by_contra hne
      exact h ⟨a, ha, b, hb, hne⟩
    have hle : Cardinal.mk ↑S ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr hsub.coe_sort
    exact hScard (lt_of_le_of_lt hle h1_lt)
  rcases hS_nontriv with ⟨s₀, hs₀, s₁, hs₁, hne⟩
  let B₀ : Set ℝ := {s ∈ S | 2 * (s + s₀) ∈ S}
  let B₁ : Set ℝ := {s ∈ S | 2 * (s + s₁) ∈ S}
  have hB01 : Cardinal.mk ↑(B₀ ∩ B₁) < Cardinal.continuum := by
    let f : ↑(B₀ ∩ B₁) → ↑(S ∩ ((fun y => y + 2 * (s₀ - s₁)) '' S)) := fun x =>
      ⟨2 * (x.1 + s₀), x.2.1.2, 2 * (x.1 + s₁), x.2.2.2, by ring⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have hval : 2 * (a.1 + s₀) = 2 * (b.1 + s₀) := congrArg Subtype.val hab
      linarith
    have hne2 : 2 * (s₀ - s₁) ≠ 0 := by
      intro h0
      exact hne (by linarith)
    exact lt_of_le_of_lt (le_trans (Cardinal.mk_le_of_injective hf) (hfib _ hne2)) hκ
  have hgood : ∃ sᵢ ∈ S, Cardinal.continuum ≤ Cardinal.mk ↑(S \ {s ∈ S | 2 * (s + sᵢ) ∈ S}) := by
    by_contra h
    have h0 : Cardinal.mk ↑(S \ B₀) < Cardinal.continuum :=
      lt_of_not_ge (fun hge => h ⟨s₀, hs₀, hge⟩)
    have h1 : Cardinal.mk ↑(S \ B₁) < Cardinal.continuum :=
      lt_of_not_ge (fun hge => h ⟨s₁, hs₁, hge⟩)
    have hcov : S ⊆ (B₀ ∩ B₁) ∪ ((S \ B₀) ∪ (S \ B₁)) := by
      intro s hs
      by_cases hb0 : s ∈ B₀
      · by_cases hb1 : s ∈ B₁
        · exact Or.inl ⟨hb0, hb1⟩
        · exact Or.inr (Or.inr ⟨hs, hb1⟩)
      · exact Or.inr (Or.inl ⟨hs, hb0⟩)
    have hlt := lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hcov)
      (c2_mk_union_lt_continuum hB01 (c2_mk_union_lt_continuum h0 h1))
    rw [hS_eq] at hlt
    exact lt_irrefl _ hlt
  rcases hgood with ⟨sᵢ, hsᵢ, hW0⟩
  let W : Set ℝ := (S \ {s ∈ S | 2 * (s + sᵢ) ∈ S}) \ {-2 * sᵢ}
  have hWcard : Cardinal.continuum ≤ Cardinal.mk ↑W := by
    by_contra hlt
    have hlt' : Cardinal.mk ↑W < Cardinal.continuum := lt_of_not_ge hlt
    have hsing : Cardinal.mk ↑({-2 * sᵢ} : Set ℝ) < Cardinal.continuum := by
      rw [Cardinal.mk_singleton]
      exact h1_lt
    have hcov : S \ {s ∈ S | 2 * (s + sᵢ) ∈ S} ⊆ W ∪ {-2 * sᵢ} := by
      intro s hs
      by_cases heq : s = -2 * sᵢ
      · exact Or.inr heq
      · exact Or.inl ⟨hs, heq⟩
    have hlt2 := lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hcov)
      (c2_mk_union_lt_continuum hlt' hsing)
    exact not_lt_of_ge hW0 hlt2
  let V : Set ℝ := (fun s => s + sᵢ) '' W
  have hVcard : Cardinal.mk ↑V = Cardinal.continuum := by
    have hinj : Function.Injective (fun s : ℝ => s + sᵢ) := fun a b hab => by linarith
    rw [Cardinal.mk_image_eq hinj]
    exact le_antisymm (le_trans (Cardinal.mk_set_le W) (by rw [Cardinal.mk_real])) hWcard
  have hV_sub : V ⊆ Sᶜ := by
    rintro x ⟨s, ⟨⟨hsS, _⟩, _⟩, rfl⟩
    exact hS s hsS sᵢ hsᵢ
  have hV_dbl : ∀ x ∈ V, 2 * x ∉ S := by
    rintro x ⟨s, ⟨⟨hsS, hnotB⟩, _⟩, rfl⟩ h2
    exact hnotB ⟨hsS, h2⟩
  have hV_deg : ∀ x ∈ V, Cardinal.mk ↑{y ∈ V | x + y ∈ S} ≤ κ := by
    rintro x ⟨s, ⟨⟨hsS, _⟩, hsne⟩, rfl⟩
    have htne : s + 2 * sᵢ ≠ 0 := by
      intro h0
      exact hsne (show s = -2 * sᵢ by linarith)
    let g : ↑{y ∈ V | (s + sᵢ) + y ∈ S} → ↑(S ∩ ((fun z => z + (s + 2 * sᵢ)) '' S)) := fun y =>
      ⟨(s + sᵢ) + y.1, y.2.2,
        y.1 - sᵢ,
        (by
          rcases y.2.1 with ⟨u, ⟨⟨huS, _⟩, _⟩, hyu⟩
          have : y.1 - sᵢ = u := by linarith
          rw [this]
          exact huS),
        by ring⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      have hval : (s + sᵢ) + a.1 = (s + sᵢ) + b.1 := congrArg Subtype.val hab
      linarith
    exact le_trans (Cardinal.mk_le_of_injective hg) (hfib _ htne)
  let ℱ : Set (Set ℝ) := {A | A ⊆ V ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S}
  have hempty : (∅ : Set ℝ) ∈ ℱ := ⟨Set.empty_subset V, fun _ hx => False.elim hx⟩
  have hzorn : ∃ A, (∅ : Set ℝ) ⊆ A ∧ Maximal (fun X => X ∈ ℱ) A := by
    apply zorn_subset_nonempty ℱ _ ∅ hempty
    intro c hc hchain _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨A, hAc, hxA⟩
      exact (hc hAc).1 hxA
    · intro x hx y hy
      rcases Set.mem_sUnion.mp hx with ⟨A₁, hA₁, hxA₁⟩
      rcases Set.mem_sUnion.mp hy with ⟨A₂, hA₂, hyA₂⟩
      rcases hchain.total hA₁ hA₂ with h12 | h21
      · exact (hc hA₂).2 x (h12 hxA₁) y hyA₂
      · exact (hc hA₁).2 x hxA₁ y (h21 hyA₂)
  rcases hzorn with ⟨A, _, hAmax⟩
  have hAℱ : A ∈ ℱ := hAmax.prop
  have hVcov : V ⊆ A ∪ ⋃ a : A, {y ∈ V | a.1 + y ∈ S} := by
    intro v hv
    by_cases hvA : v ∈ A
    · exact Or.inl hvA
    · right
      have hnotmem : insert v A ∉ ℱ := by
        intro hins
        have hle := hAmax.eq_of_subset hins (Set.subset_insert v A)
        exact hvA (hle ▸ Set.mem_insert v A)
      have hsub_ins : insert v A ⊆ V := Set.insert_subset hv hAℱ.1
      have hex : ∃ x ∈ insert v A, ∃ y ∈ insert v A, x + y ∈ S := by
        by_contra hno
        refine hnotmem ⟨hsub_ins, ?_⟩
        intro x hx y hy hxy
        exact hno ⟨x, hx, y, hy, hxy⟩
      rcases hex with ⟨x, hx, y, hy, hxy⟩
      rcases Set.mem_insert_iff.mp hx with hxv | hxA
      · rcases Set.mem_insert_iff.mp hy with hyv | hyA
        · rw [hxv, hyv] at hxy
          have : 2 * v ∈ S := by
            have h2 : 2 * v = v + v := by ring
            rw [h2]; exact hxy
          exact False.elim (hV_dbl v hv this)
        · rw [hxv] at hxy
          refine Set.mem_iUnion.mpr ⟨⟨y, hyA⟩, hv, ?_⟩
          rw [add_comm]; exact hxy
      · rcases Set.mem_insert_iff.mp hy with hyv | hyA
        · rw [hyv] at hxy
          exact Set.mem_iUnion.mpr ⟨⟨x, hxA⟩, hv, hxy⟩
        · exact False.elim (hAℱ.2 x hxA y hyA hxy)
  have hAcard : Cardinal.mk ↑A = Cardinal.continuum := by
    apply le_antisymm
    · exact le_trans (Cardinal.mk_set_le A) (by rw [Cardinal.mk_real])
    · by_contra hAlt
      have hAlt' : Cardinal.mk ↑A < Cardinal.continuum := lt_of_not_ge hAlt
      have hunion_lt : Cardinal.mk ↑(⋃ a : A, {y ∈ V | a.1 + y ∈ S}) < Cardinal.continuum := by
        have h1 : Cardinal.mk ↑(⋃ a : A, {y ∈ V | a.1 + y ∈ S}) ≤
            Cardinal.sum (fun a : A => Cardinal.mk ↑{y ∈ V | a.1 + y ∈ S}) :=
          Cardinal.mk_iUnion_le_sum_mk
        have h2 : Cardinal.sum (fun a : A => Cardinal.mk ↑{y ∈ V | a.1 + y ∈ S}) ≤
            Cardinal.sum (fun _ : A => κ) :=
          Cardinal.sum_le_sum _ _ (fun a => hV_deg a.1 (hAℱ.1 a.2))
        have h3 : Cardinal.sum (fun _ : A => κ) = Cardinal.mk ↑A * κ := by
          simp only [Cardinal.sum_const, Cardinal.lift_id]
        have h4 : Cardinal.mk ↑A * κ < Cardinal.continuum :=
          Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hAlt' hκ
        exact lt_of_le_of_lt (le_trans h1 (h3 ▸ h2)) h4
      have hVlt := lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hVcov)
        (c2_mk_union_lt_continuum hAlt' hunion_lt)
      rw [hVcard] at hVlt
      exact lt_irrefl _ hVlt
  exact ⟨A, Set.Subset.trans hAℱ.1 hV_sub, hAcard, hAℱ.2⟩

lemma c5_pos_measure_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hmeas : MeasurableSet S) (hpos : 0 < MeasureTheory.volume S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have hcov : S ⊆ ⋃ n : ℕ, S ∩ Set.Icc (-(n : ℝ)) (n : ℝ) := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n, hx, ?_, ?_⟩
    · have := neg_abs_le x; linarith [abs_nonneg x]
    · have := le_abs_self x; linarith
  have hex_n : ∃ n : ℕ, 0 < MeasureTheory.volume (S ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) := by
    by_contra h
    have hzero : ∀ n : ℕ, MeasureTheory.volume (S ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) = 0 := by
      intro n
      by_contra hne
      exact h ⟨n, pos_iff_ne_zero.mpr hne⟩
    have hle : MeasureTheory.volume S ≤ ∑' n : ℕ, MeasureTheory.volume (S ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) :=
      le_trans (MeasureTheory.measure_mono hcov) (MeasureTheory.measure_iUnion_le _)
    simp only [hzero, tsum_zero] at hle
    exact not_lt_of_ge hle hpos
  rcases hex_n with ⟨n, hnpos⟩
  let I : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)
  let S' : Set ℝ := S ∩ I
  have hI_lt_top : MeasureTheory.volume I < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hS'_meas : MeasurableSet S' := hmeas.inter measurableSet_Icc
  have hdiff_lt : MeasureTheory.volume (I \ S') < MeasureTheory.volume I := by
    have hadd : MeasureTheory.volume (I \ S') + MeasureTheory.volume S' = MeasureTheory.volume I := by
      have hdisj : Disjoint (I \ S') S' := Set.disjoint_sdiff_left
      have hunion : (I \ S') ∪ S' = I := Set.sdiff_union_of_subset Set.inter_subset_right
      rw [← MeasureTheory.measure_union hdisj hS'_meas, hunion]
    have hS'_ne : MeasureTheory.volume S' ≠ 0 := ne_of_gt hnpos
    have hdiff_ne : MeasureTheory.volume (I \ S') ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.sdiff_subset) hI_lt_top)
    rw [← hadd]
    exact ENNReal.lt_add_right hdiff_ne hS'_ne
  obtain ⟨V, hV_sup, hV_open, hV_lt⟩ := Set.exists_isOpen_lt_of_lt (I \ S') (MeasureTheory.volume I) hdiff_lt
  let K : Set ℝ := I \ V
  have hK_compact : IsCompact K := isCompact_Icc.diff hV_open
  have hK_sub_S' : K ⊆ S' := by
    intro x ⟨hxI, hxV⟩
    by_contra hxnot
    exact hxV (hV_sup ⟨hxI, hxnot⟩)
  have hK_sub_S : K ⊆ S := Set.Subset.trans hK_sub_S' Set.inter_subset_left
  have hK_pos : 0 < MeasureTheory.volume K := by
    by_contra hK0
    have hKeq : MeasureTheory.volume K = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hK0)
    have hIcov : I ⊆ K ∪ V := by
      intro x hxI
      by_cases hxV : x ∈ V
      · exact Or.inr hxV
      · exact Or.inl ⟨hxI, hxV⟩
    have hle : MeasureTheory.volume I ≤ MeasureTheory.volume K + MeasureTheory.volume V :=
      le_trans (MeasureTheory.measure_mono hIcov) (MeasureTheory.measure_union_le K V)
    rw [hKeq, zero_add] at hle
    exact not_lt_of_ge hle hV_lt
  have hK_lt_top : MeasureTheory.volume K < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.sdiff_subset) hI_lt_top
  have hK_lt_2K : MeasureTheory.volume K < MeasureTheory.volume K + MeasureTheory.volume K :=
    ENNReal.lt_add_right (ne_of_lt hK_lt_top) (ne_of_gt hK_pos)
  obtain ⟨U, hU_sup, hU_open, hU_lt⟩ :=
    Set.exists_isOpen_lt_of_lt K (MeasureTheory.volume K + MeasureTheory.volume K) hK_lt_2K
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_compact.exists_thickening_subset_open hU_open hU_sup
  have hmiss : ∀ s ∈ S, s ∉ Set.Ioo (-δ) δ := by
    intro t htS htIoo
    have hsub_t : (fun x => x + t) '' K ⊆ U := by
      rintro y ⟨x, hxK, rfl⟩
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨x, hxK, ?_⟩
      rw [Real.dist_eq]
      have : x + t - x = t := by ring
      rw [this, abs_lt]
      exact htIoo
    have hmeas_t : MeasureTheory.volume ((fun x => x + t) '' K) = MeasureTheory.volume K := by
      have heq : (fun x : ℝ => x + t) '' K = (fun x : ℝ => x + (-t)) ⁻¹' K := by
        ext y
        constructor
        · rintro ⟨x, hxK, rfl⟩
          change x + t + -t ∈ K
          have : x + t + -t = x := by ring
          rw [this]; exact hxK
        · intro hy
          refine ⟨y + (-t), hy, by ring⟩
      rw [heq, MeasureTheory.measure_preimage_add_right]
    have hnot_disj : ¬ Disjoint K ((fun x => x + t) '' K) := by
      intro hdisj
      have hKt_meas : MeasurableSet ((fun x => x + t) '' K) := by
        have hcont : Continuous (fun x : ℝ => x + t) := continuous_id.add continuous_const
        exact (hK_compact.image hcont).measurableSet
      have hsub_union : K ∪ ((fun x => x + t) '' K) ⊆ U := Set.union_subset hU_sup hsub_t
      have hle : MeasureTheory.volume (K ∪ ((fun x => x + t) '' K)) ≤ MeasureTheory.volume U :=
        MeasureTheory.measure_mono hsub_union
      rw [MeasureTheory.measure_union hdisj hKt_meas, hmeas_t] at hle
      exact not_lt_of_ge hle hU_lt
    rw [Set.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨z, hzK, x, hxK, hxz⟩
    have hzS : z ∈ S := hK_sub_S hzK
    have hxS : x ∈ S := hK_sub_S hxK
    rw [← hxz] at hzS
    exact hS x hxS t htS hzS
  exact c4_addhom_open_avoid_closure hS (AddMonoidHom.id ℝ)
    (by intro h0; have := congrArg (fun f : ℝ →+ ℝ => f 1) h0; norm_num at this)
    (by linarith : -δ < δ) (fun s hs => hmiss s hs)

lemma c7_compact_pos_measure_triple_shift {E : Set ℝ} (hEc : IsCompact E)
    (hEpos : 0 < MeasureTheory.volume E) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
      0 < MeasureTheory.volume
        (E ∩ (fun x => x + δ / 2) ⁻¹' E ∩ (fun x => x + δ) ⁻¹' E) := by
  have hEfin : MeasureTheory.volume E ≠ ⊤ := hEc.measure_lt_top.ne
  set rE : ℝ := (MeasureTheory.volume E).toReal with hrE_def
  have hrE_pos : 0 < rE := ENNReal.toReal_pos hEpos.ne' hEfin
  have h_eps_ne : ENNReal.ofReal (rE / 4) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨V, hEV, hVopen, _hVfin, hVE_lt⟩ :=
    hEc.measurableSet.exists_isOpen_sdiff_lt hEfin h_eps_ne
  have hcover : ∀ x : V, ∃ r : ℝ, 0 < r ∧ Set.Ioo ((x : ℝ) - r) ((x : ℝ) + r) ⊆ V := by
    intro x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVopen x.1 x.2
    refine ⟨r, hr, ?_⟩
    rw [← Real.ball_eq_Ioo]
    exact hball
  choose r hr_pos hr_sub using hcover
  have hE_sub : E ⊆ ⋃ x : V, Set.Ioo ((x : ℝ) - r x) ((x : ℝ) + r x) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hEV hx⟩, ?_⟩
    have hp := hr_pos ⟨x, hEV hx⟩
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht⟩ := hEc.elim_finite_subcover
    (fun x : V => Set.Ioo ((x : ℝ) - r x) ((x : ℝ) + r x))
    (fun _ => isOpen_Ioo) hE_sub
  set W : Set ℝ := ⋃ x ∈ t, Set.Ioo ((x : ℝ) - r x) ((x : ℝ) + r x) with hW_def
  have hWV : W ⊆ V := by
    intro y hy
    simp only [hW_def, Set.mem_iUnion] at hy
    obtain ⟨x, _, hyx⟩ := hy
    exact hr_sub x hyx
  have hWE_lt : MeasureTheory.volume (W \ E) < ENNReal.ofReal (rE / 4) :=
    lt_of_le_of_lt (MeasureTheory.measure_mono (Set.sdiff_subset_sdiff_left hWV)) hVE_lt
  have hWE_le : MeasureTheory.volume (W \ E) ≤ ENNReal.ofReal (rE / 4) := hWE_lt.le
  have h_shift_W : ∀ c : ℝ, 0 ≤ c →
      MeasureTheory.volume (W \ (fun y => y + c) ⁻¹' W) ≤
        (t.card : ENNReal) * ENNReal.ofReal c := by
    intro c hc
    have hsub : W \ (fun y => y + c) ⁻¹' W ⊆
        ⋃ x ∈ t, Set.Icc (((x : ℝ) + r x) - c) ((x : ℝ) + r x) := by
      intro y hy
      rw [Set.mem_sdiff] at hy
      rcases hy with ⟨hyW, hycW⟩
      simp only [hW_def, Set.mem_iUnion] at hyW
      obtain ⟨x, hxt, hyI⟩ := hyW
      simp only [Set.mem_iUnion]
      refine ⟨x, hxt, ?_⟩
      have hycI : y + c ∉ Set.Ioo ((x : ℝ) - r x) ((x : ℝ) + r x) := by
        intro hmem
        apply hycW
        simp only [Set.mem_preimage, hW_def, Set.mem_iUnion]
        exact ⟨x, hxt, hmem⟩
      rw [Set.mem_Ioo] at hyI hycI
      have hy_ge : (x : ℝ) + r x ≤ y + c :=
        le_of_not_gt (fun hlt => hycI ⟨by linarith, hlt⟩)
      rw [Set.mem_Icc]
      exact ⟨by linarith, hyI.2.le⟩
    calc MeasureTheory.volume (W \ (fun y => y + c) ⁻¹' W)
        ≤ MeasureTheory.volume (⋃ x ∈ t, Set.Icc (((x : ℝ) + r x) - c) ((x : ℝ) + r x)) :=
          MeasureTheory.measure_mono hsub
      _ ≤ ∑ x ∈ t, MeasureTheory.volume (Set.Icc (((x : ℝ) + r x) - c) ((x : ℝ) + r x)) :=
          MeasureTheory.measure_biUnion_finset_le t _
      _ = ∑ _x ∈ t, ENNReal.ofReal c := by
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [Real.volume_Icc]
          congr 1
          ring
      _ = (t.card : ENNReal) * ENNReal.ofReal c := by
          rw [Finset.sum_const, nsmul_eq_mul]
  set δ : ℝ := min (η / 2) (rE / (12 * ((t.card : ℝ) + 1))) with hδ_def
  have hdenom_pos : (0 : ℝ) < 12 * ((t.card : ℝ) + 1) := by positivity
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hrE_pos hdenom_pos)
  have hδ_lt_η : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_bound : δ ≤ rE / (12 * ((t.card : ℝ) + 1)) := min_le_right _ _
  have hcard_mul_δ : (t.card : ℝ) * δ ≤ rE / 12 := by
    have h1 : (t.card : ℝ) ≤ (t.card : ℝ) + 1 := by linarith
    have h2 : (t.card : ℝ) * δ ≤ ((t.card : ℝ) + 1) * (rE / (12 * ((t.card : ℝ) + 1))) :=
      mul_le_mul h1 hδ_le_bound hδ_pos.le (by positivity)
    have h3 : ((t.card : ℝ) + 1) * (rE / (12 * ((t.card : ℝ) + 1))) = rE / 12 := by
      field_simp
    linarith
  have hcard_mul_δ_enn : (t.card : ENNReal) * ENNReal.ofReal δ ≤ ENNReal.ofReal (rE / 12) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg t.card)]
    exact ENNReal.ofReal_le_ofReal hcard_mul_δ
  have hcard_mul_half_enn :
      (t.card : ENNReal) * ENNReal.ofReal (δ / 2) ≤ ENNReal.ofReal (rE / 24) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg t.card)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set E' : Set ℝ := E ∩ (fun x => x + δ / 2) ⁻¹' E ∩ (fun x => x + δ) ⁻¹' E
  have h_diff_sub : W \ E' ⊆
      (W \ E) ∪ ((fun x => x + δ / 2) ⁻¹' (W \ E)) ∪ (W \ (fun x => x + δ / 2) ⁻¹' W) ∪
      ((fun x => x + δ) ⁻¹' (W \ E)) ∪ (W \ (fun x => x + δ) ⁻¹' W) := by
    intro x hx
    rw [Set.mem_sdiff] at hx
    rcases hx with ⟨hxW, hxE'⟩
    by_cases hxE : x ∈ E
    · by_cases hx1W : x + δ / 2 ∈ W
      · by_cases hx1E : x + δ / 2 ∈ E
        · by_cases hx2W : x + δ ∈ W
          · have hx2E : x + δ ∉ E := fun h => hxE' ⟨⟨hxE, hx1E⟩, h⟩
            exact Or.inl (Or.inr ⟨hx2W, hx2E⟩)
          · exact Or.inr ⟨hxW, hx2W⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx1W, hx1E⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hxW, hx1W⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hxW, hxE⟩)))
  have h_mu1 : MeasureTheory.volume ((fun x => x + δ / 2) ⁻¹' (W \ E)) =
      MeasureTheory.volume (W \ E) :=
    MeasureTheory.measure_preimage_add_right MeasureTheory.volume (δ / 2) (W \ E)
  have h_mu2 : MeasureTheory.volume ((fun x => x + δ) ⁻¹' (W \ E)) =
      MeasureTheory.volume (W \ E) :=
    MeasureTheory.measure_preimage_add_right MeasureTheory.volume δ (W \ E)
  have h_union_le : MeasureTheory.volume (W \ E') ≤
      MeasureTheory.volume (W \ E) +
      MeasureTheory.volume ((fun x => x + δ / 2) ⁻¹' (W \ E)) +
      MeasureTheory.volume (W \ (fun x => x + δ / 2) ⁻¹' W) +
      MeasureTheory.volume ((fun x => x + δ) ⁻¹' (W \ E)) +
      MeasureTheory.volume (W \ (fun x => x + δ) ⁻¹' W) := by
    refine (MeasureTheory.measure_mono h_diff_sub).trans ?_
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    gcongr
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    gcongr
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    gcongr
    exact MeasureTheory.measure_union_le _ _
  have h_WE'_lt : MeasureTheory.volume (W \ E') < MeasureTheory.volume E := by
    have h1 : MeasureTheory.volume (W \ E') ≤
        MeasureTheory.volume (W \ E) + MeasureTheory.volume (W \ E) +
        ENNReal.ofReal (rE / 24) + MeasureTheory.volume (W \ E) +
        ENNReal.ofReal (rE / 12) := by
      refine h_union_le.trans ?_
      rw [h_mu1, h_mu2]
      gcongr
      · exact (h_shift_W (δ / 2) (by linarith)).trans hcard_mul_half_enn
      · exact (h_shift_W δ hδ_pos.le).trans hcard_mul_δ_enn
    have h2 : MeasureTheory.volume (W \ E) + MeasureTheory.volume (W \ E) +
        ENNReal.ofReal (rE / 24) + MeasureTheory.volume (W \ E) +
        ENNReal.ofReal (rE / 12) ≤
        ENNReal.ofReal (rE / 4) + ENNReal.ofReal (rE / 4) +
        ENNReal.ofReal (rE / 24) + ENNReal.ofReal (rE / 4) +
        ENNReal.ofReal (rE / 12) := by
      gcongr
    have h3 : ENNReal.ofReal (rE / 4) + ENNReal.ofReal (rE / 4) +
        ENNReal.ofReal (rE / 24) + ENNReal.ofReal (rE / 4) +
        ENNReal.ofReal (rE / 12) = ENNReal.ofReal (7 / 8 * rE) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    have hE_eq : MeasureTheory.volume E = ENNReal.ofReal rE := by
      rw [hrE_def, ENNReal.ofReal_toReal hEfin]
    have h4 : ENNReal.ofReal (7 / 8 * rE) < MeasureTheory.volume E := by
      rw [hE_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hrE_pos).mpr (by linarith)
    exact lt_of_le_of_lt (h1.trans (h2.trans h3.le)) h4
  refine ⟨δ, hδ_pos, hδ_lt_η, ?_⟩
  by_contra hE'0
  have hE'eq : MeasureTheory.volume E' = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hE'0)
  have hE_sub_union : E ⊆ (W \ E') ∪ E' := by
    intro x hx
    by_cases h : x ∈ E'
    · exact Or.inr h
    · exact Or.inl ⟨ht hx, h⟩
  have hle : MeasureTheory.volume E ≤ MeasureTheory.volume (W \ E') := by
    calc MeasureTheory.volume E
        ≤ MeasureTheory.volume ((W \ E') ∪ E') := MeasureTheory.measure_mono hE_sub_union
      _ ≤ MeasureTheory.volume (W \ E') + MeasureTheory.volume E' :=
          MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume (W \ E') := by rw [hE'eq, add_zero]
  exact not_lt_of_ge hle h_WE'_lt

lemma c7_nested_triple_shift_cantor {F : Set ℝ} (hFc : IsCompact F)
    (hE0pos : 0 < MeasureTheory.volume (F ∩ (fun x => 2 * x) ⁻¹' F)) :
    ∃ A ⊆ F, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∈ F := by
  let T : Set ℝ → ℝ → Set ℝ :=
    fun E δ => E ∩ (fun x => x + δ / 2) ⁻¹' E ∩ (fun x => x + δ) ⁻¹' E
  have hT_compact : ∀ {E : Set ℝ} {δ : ℝ}, IsCompact E → IsCompact (T E δ) := by
    intro E δ hEc
    exact (hEc.inter_right (hEc.isClosed.preimage (continuous_id.add continuous_const))).inter_right
      (hEc.isClosed.preimage (continuous_id.add continuous_const))
  let E0 : Set ℝ := F ∩ (fun x => 2 * x) ⁻¹' F
  have hE0c : IsCompact E0 :=
    hFc.inter_right (hFc.isClosed.preimage (continuous_const.mul continuous_id))
  let State := { p : Set ℝ × ℝ // IsCompact p.1 ∧ 0 < p.2 ∧ 0 < MeasureTheory.volume (T p.1 p.2) }
  have h0_ex := c7_compact_pos_measure_triple_shift hE0c hE0pos (by norm_num : (0 : ℝ) < 1)
  let s0 : State := ⟨(E0, Classical.choose h0_ex), hE0c,
    (Classical.choose_spec h0_ex).1, (Classical.choose_spec h0_ex).2.2⟩
  let nextEx : ∀ s : State,
      ∃ δ : ℝ, 0 < δ ∧ δ < s.1.2 / 3 ∧ 0 < MeasureTheory.volume (T (T s.1.1 s.1.2) δ) :=
    fun s => c7_compact_pos_measure_triple_shift (hT_compact s.2.1) s.2.2.2
      (div_pos s.2.2.1 (by norm_num : (0 : ℝ) < 3))
  let nextState : State → State := fun s =>
    ⟨(T s.1.1 s.1.2, Classical.choose (nextEx s)), hT_compact s.2.1,
      (Classical.choose_spec (nextEx s)).1, (Classical.choose_spec (nextEx s)).2.2⟩
  let step : ℕ → State := Nat.rec s0 (fun _ s => nextState s)
  let E : ℕ → Set ℝ := fun k => (step k).1.1
  let δ : ℕ → ℝ := fun k => (step k).1.2
  have hE_succ : ∀ k, E (k + 1) = T (E k) (δ k) := fun _ => rfl
  have hδ_pos : ∀ k, 0 < δ k := fun k => (step k).2.2.1
  have hδ_lt_third : ∀ k, δ (k + 1) < δ k / 3 :=
    fun k => (Classical.choose_spec (nextEx (step k))).2.1
  have hE_compact : ∀ k, IsCompact (E k) := fun k => (step k).2.1
  have hE_anti : ∀ k, E (k + 1) ⊆ E k := fun k _ hx => hx.1.1
  have hE_nonempty : ∀ k, (E k).Nonempty := by
    intro k
    have hpos : 0 < MeasureTheory.volume (E k) :=
      lt_of_lt_of_le (step k).2.2.2 (MeasureTheory.measure_mono (fun _ hx => hx.1.1))
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, MeasureTheory.measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x₀, hx₀⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      E hE_anti hE_nonempty (hE_compact 0) (fun k => (hE_compact k).isClosed)
  have hx₀_mem : ∀ k, x₀ ∈ E k := fun k => Set.mem_iInter.mp hx₀ k
  have hδ_decay : ∀ m j, δ (m + j) ≤ δ m * (1 / 3 : ℝ) ^ j := by
    intro m j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : δ (m + j + 1) ≤ δ (m + j) / 3 := (hδ_lt_third (m + j)).le
      rw [← Nat.add_assoc, pow_succ]
      linarith
  let term : (ℕ → Bool) → ℕ → ℝ := fun a j => if a j then δ j else 0
  have hterm_nonneg : ∀ a j, 0 ≤ term a j := by
    intro a j
    dsimp only [term]
    split_ifs
    · exact (hδ_pos j).le
    · exact le_rfl
  have hterm_le : ∀ a j, term a j ≤ δ j := by
    intro a j
    dsimp only [term]
    split_ifs
    · exact le_rfl
    · exact (hδ_pos j).le
  have hδ_summable : Summable δ :=
    Summable.of_nonneg_of_le (fun j => (hδ_pos j).le)
      (fun j => by simpa only [zero_add] using hδ_decay 0 j)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (δ 0))
  have hterm_summable : ∀ a, Summable (term a) :=
    fun a => Summable.of_nonneg_of_le (hterm_nonneg a) (hterm_le a) hδ_summable
  have h_inv : ∀ k, ∀ x ∈ E k, ∀ a b : ℕ → Bool,
      x + ∑ j ∈ Finset.range k, term a j ∈ F ∧
      2 * x + (∑ j ∈ Finset.range k, term a j) + (∑ j ∈ Finset.range k, term b j) ∈ F := by
    intro k
    induction k with
    | zero =>
      intro x hx _ _
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      exact ⟨hx.1, hx.2⟩
    | succ k ih =>
      intro x hx a b
      rw [hE_succ] at hx
      have hx0 : x ∈ E k := hx.1.1
      have hx1 : x + δ k / 2 ∈ E k := hx.1.2
      have hx2 : x + δ k ∈ E k := hx.2
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      constructor
      · cases ha : a k
        · have h := (ih x hx0 a b).1
          simp only [term, ha, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact h
        · have h := (ih (x + δ k) hx2 a b).1
          simp only [term, ha, ↓reduceIte]
          have heq : x + (∑ j ∈ Finset.range k, term a j + δ k) =
              x + δ k + ∑ j ∈ Finset.range k, term a j := by ring
          rw [heq]
          exact h
      · cases ha : a k <;> cases hb : b k
        · have h := (ih x hx0 a b).2
          simp only [term, ha, hb, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact h
        · have h := (ih (x + δ k / 2) hx1 a b).2
          simp only [term, ha, hb, Bool.false_eq_true, ↓reduceIte, add_zero]
          have heq : 2 * x + ∑ j ∈ Finset.range k, term a j +
              (∑ j ∈ Finset.range k, term b j + δ k) =
              2 * (x + δ k / 2) + ∑ j ∈ Finset.range k, term a j +
              ∑ j ∈ Finset.range k, term b j := by ring
          rw [heq]
          exact h
        · have h := (ih (x + δ k / 2) hx1 a b).2
          simp only [term, ha, hb, Bool.false_eq_true, ↓reduceIte, add_zero]
          have heq : 2 * x + (∑ j ∈ Finset.range k, term a j + δ k) +
              ∑ j ∈ Finset.range k, term b j =
              2 * (x + δ k / 2) + ∑ j ∈ Finset.range k, term a j +
              ∑ j ∈ Finset.range k, term b j := by ring
          rw [heq]
          exact h
        · have h := (ih (x + δ k) hx2 a b).2
          simp only [term, ha, hb, ↓reduceIte]
          have heq : 2 * x + (∑ j ∈ Finset.range k, term a j + δ k) +
              (∑ j ∈ Finset.range k, term b j + δ k) =
              2 * (x + δ k) + ∑ j ∈ Finset.range k, term a j +
              ∑ j ∈ Finset.range k, term b j := by ring
          rw [heq]
          exact h
  let g : (ℕ → Bool) → ℝ := fun a => x₀ + ∑' j, term a j
  have hg_mem : ∀ a, g a ∈ F := by
    intro a
    have hlim : Filter.Tendsto (fun k => x₀ + ∑ j ∈ Finset.range k, term a j)
        Filter.atTop (nhds (g a)) :=
      tendsto_const_nhds.add (hterm_summable a).hasSum.tendsto_sum_nat
    exact hFc.isClosed.mem_of_tendsto hlim
      (Filter.Eventually.of_forall (fun k => (h_inv k x₀ (hx₀_mem k) a a).1))
  have hg_add_mem : ∀ a b, g a + g b ∈ F := by
    intro a b
    have hlim : Filter.Tendsto
        (fun k => 2 * x₀ + (∑ j ∈ Finset.range k, term a j) + (∑ j ∈ Finset.range k, term b j))
        Filter.atTop (nhds (g a + g b)) := by
      have hlim0 := ((tendsto_const_nhds (x := 2 * x₀)).add
        (hterm_summable a).hasSum.tendsto_sum_nat).add
        (hterm_summable b).hasSum.tendsto_sum_nat
      have heq : 2 * x₀ + (∑' j, term a j) + (∑' j, term b j) = g a + g b := by
        dsimp only [g]; ring
      rw [heq] at hlim0
      exact hlim0
    exact hFc.isClosed.mem_of_tendsto hlim
      (Filter.Eventually.of_forall (fun k => (h_inv k x₀ (hx₀_mem k) a b).2))
  have hg_inj : Function.Injective g := by
    have h_lt : ∀ (m : ℕ) (u v : ℕ → Bool),
        (∀ j < m, u j = v j) → u m = true → v m = false → g v < g u := by
      intro m u v hpre hum hvm
      have hu_split := (hterm_summable u).sum_add_tsum_nat_add (m + 1)
      have hv_split := (hterm_summable v).sum_add_tsum_nat_add (m + 1)
      have hpre_sum : ∑ j ∈ Finset.range m, term u j = ∑ j ∈ Finset.range m, term v j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        dsimp only [term]
        rw [hpre j (Finset.mem_range.mp hj)]
      have hu_tail_nn : 0 ≤ ∑' i, term u (i + (m + 1)) :=
        tsum_nonneg (fun i => hterm_nonneg u (i + (m + 1)))
      have hv_tail_le : ∑' i, term v (i + (m + 1)) ≤ δ (m + 1) * (3 / 2 : ℝ) := by
        have h_geo : Summable (fun i : ℕ => δ (m + 1) * (1 / 3 : ℝ) ^ i) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (δ (m + 1))
        have h_tsum_le :
            ∑' i, term v (i + (m + 1)) ≤ ∑' i, δ (m + 1) * (1 / 3 : ℝ) ^ i :=
          ((hterm_summable v).comp_injective (add_left_injective (m + 1))).tsum_le_tsum
            (fun i => (hterm_le v (i + (m + 1))).trans (by rw [add_comm]; exact hδ_decay (m + 1) i))
            h_geo
        have h_geo_val : (∑' i : ℕ, δ (m + 1) * (1 / 3 : ℝ) ^ i) = δ (m + 1) * (3 / 2 : ℝ) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        linarith
      have hδ_step : δ (m + 1) < δ m / 3 := hδ_lt_third m
      have hδm_pos : 0 < δ m := hδ_pos m
      have hum_val : term u m = δ m := by simp only [term, hum, ↓reduceIte]
      have hvm_val : term v m = 0 := by simp only [term, hvm, Bool.false_eq_true, ↓reduceIte]
      dsimp only [g]
      rw [← hu_split, ← hv_split, Finset.sum_range_succ, Finset.sum_range_succ,
          hpre_sum, hum_val, hvm_val]
      linarith
    intro a b hab
    by_contra hne
    have hex : ∃ n, a n ≠ b n := Function.ne_iff.mp hne
    let m := Nat.find hex
    have hm : a m ≠ b m := Nat.find_spec hex
    have hpre : ∀ j < m, a j = b j := fun j hj => not_ne_iff.mp (Nat.find_min hex hj)
    cases ha : a m <;> cases hb : b m
    · exact hm (ha.trans hb.symm)
    · exact (h_lt m b a (fun j hj => (hpre j hj).symm) hb ha).ne hab
    · exact (h_lt m a b hpre ha hb).ne' hab
    · exact hm (ha.trans hb.symm)
  refine ⟨Set.range g, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hg_mem a
  · rw [Cardinal.mk_range_eq g hg_inj, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
        Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact hg_add_mem a b

lemma c7_finite_outer_measure_closure {S : Set ℝ} (hfin : MeasureTheory.volume S < ⊤) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  obtain ⟨U, hSU, hUopen, hUfin⟩ := Set.exists_isOpen_lt_of_lt S ⊤ hfin
  set u : ℝ := (MeasureTheory.volume U).toReal with hu_def
  have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
  have hU_eq : MeasureTheory.volume U = ENNReal.ofReal u := by
    rw [hu_def, ENNReal.ofReal_toReal hUfin.ne]
  set M : ℝ := 4 * u + 1 with hM_def
  have hM_pos : 0 < M := by linarith
  let F : Set ℝ := Set.Icc 0 (2 * M) \ U
  have hFc : IsCompact F := isCompact_Icc.diff hUopen
  have hF_sub : F ⊆ Sᶜ := fun x hx hxS => hx.2 (hSU hxS)
  let E0 : Set ℝ := F ∩ (fun x => 2 * x) ⁻¹' F
  have h_diff_sub : Set.Icc 0 M \ E0 ⊆ U ∪ (fun x => 2 * x) ⁻¹' U := by
    intro x hx
    rw [Set.mem_sdiff] at hx
    rcases hx with ⟨hxI, hxE0⟩
    rw [Set.mem_Icc] at hxI
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · right
      by_contra h2xU
      apply hxE0
      refine ⟨⟨⟨hxI.1, by linarith⟩, hxU⟩, ⟨⟨by linarith, by linarith⟩, h2xU⟩⟩
  have h_scale : MeasureTheory.volume ((fun x => 2 * x) ⁻¹' U) = ENNReal.ofReal (u / 2) := by
    rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0) U,
        abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), hU_eq,
        ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have h_excl_lt : MeasureTheory.volume (Set.Icc 0 M \ E0) < MeasureTheory.volume (Set.Icc 0 M) := by
    calc MeasureTheory.volume (Set.Icc 0 M \ E0)
        ≤ MeasureTheory.volume (U ∪ (fun x => 2 * x) ⁻¹' U) :=
          MeasureTheory.measure_mono h_diff_sub
      _ ≤ MeasureTheory.volume U + MeasureTheory.volume ((fun x => 2 * x) ⁻¹' U) :=
          MeasureTheory.measure_union_le _ _
      _ = ENNReal.ofReal u + ENNReal.ofReal (u / 2) := by rw [hU_eq, h_scale]
      _ = ENNReal.ofReal (3 / 2 * u) := by
          rw [← ENNReal.ofReal_add hu_nn (by linarith)]
          congr 1; ring
      _ < ENNReal.ofReal (M - 0) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      _ = MeasureTheory.volume (Set.Icc 0 M) := Real.volume_Icc.symm
  have hE0pos : 0 < MeasureTheory.volume E0 := by
    by_contra h0
    have hE0eq : MeasureTheory.volume E0 = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hsub : Set.Icc 0 M ⊆ (Set.Icc 0 M \ E0) ∪ E0 := by
      intro x hx
      by_cases h : x ∈ E0
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have hle : MeasureTheory.volume (Set.Icc 0 M) ≤ MeasureTheory.volume (Set.Icc 0 M \ E0) := by
      calc MeasureTheory.volume (Set.Icc 0 M)
          ≤ MeasureTheory.volume ((Set.Icc 0 M \ E0) ∪ E0) := MeasureTheory.measure_mono hsub
        _ ≤ MeasureTheory.volume (Set.Icc 0 M \ E0) + MeasureTheory.volume E0 :=
            MeasureTheory.measure_union_le _ _
        _ = MeasureTheory.volume (Set.Icc 0 M \ E0) := by rw [hE0eq, add_zero]
    exact not_lt_of_ge hle h_excl_lt
  obtain ⟨A, hAF, hAcard, hAsum⟩ := c7_nested_triple_shift_cantor hFc hE0pos
  exact ⟨A, hAF.trans hF_sub, hAcard, fun x hx y hy => hF_sub (hAsum x hx y hy)⟩

lemma c7_measurable_closure {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hmeas : MeasurableSet S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hzero : MeasureTheory.volume S = 0
  · exact c7_finite_outer_measure_closure (by rw [hzero]; exact ENNReal.zero_lt_top)
  · exact c5_pos_measure_closure hS hmeas (pos_iff_ne_zero.mpr hzero)

lemma c8_dense_open_exists_Ioo {c d : ℝ} (hcd : c < d)
    {V : Set ℝ} (hVopen : IsOpen V) (hVdense : Dense V) :
    ∃ u v : ℝ, c < u ∧ u < v ∧ v < d ∧ Set.Ioo u v ⊆ V := by
  have hne : (Set.Ioo c d).Nonempty := ⟨(c + d) / 2, by constructor <;> linarith⟩
  obtain ⟨x, hxV, hxIoo⟩ := hVdense.exists_mem_open isOpen_Ioo hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen x hxV
  rw [Real.ball_eq_Ioo] at hball
  have h1 : 0 < x - c := by linarith [hxIoo.1]
  have h2 : 0 < d - x := by linarith [hxIoo.2]
  set m1 := min (x - c) (d - x) with hm1
  set r := min m1 ε / 2 with hr_def
  have hr : 0 < r := by
    have hmin := lt_min (lt_min h1 h2) hε
    linarith [hr_def, hm1]
  have hr_le : 2 * r ≤ min m1 ε := by linarith [hr_def]
  have hr1 : r < x - c := by
    have h := le_trans (min_le_left m1 ε) (min_le_left (x - c) (d - x))
    linarith
  have hr2 : r < d - x := by
    have h := le_trans (min_le_left m1 ε) (min_le_right (x - c) (d - x))
    linarith
  have hr3 : r < ε := by
    have h := min_le_right m1 ε
    linarith
  refine ⟨x - r, x + r, by linarith, by linarith, by linarith, ?_⟩
  intro y hy
  exact hball ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma c8_shrink_single_self_sum {c d : ℝ} (hcd : c < d)
    {V : Set ℝ} (hVopen : IsOpen V) (hVdense : Dense V) :
    ∃ p q : ℝ, c < p ∧ p < q ∧ q < d ∧ Set.Ioo p q ⊆ V ∧
      ∀ x ∈ Set.Ioo p q, ∀ y ∈ Set.Ioo p q, x + y ∈ V := by
  obtain ⟨p₀, q₀, hcp₀, hpq₀, hq₀d, hsub₀⟩ := c8_dense_open_exists_Ioo hcd hVopen hVdense
  obtain ⟨u, v, hu, huv, hv, hsub₁⟩ :=
    c8_dense_open_exists_Ioo (by linarith : 2 * p₀ < 2 * q₀) hVopen hVdense
  refine ⟨u / 2, v / 2, by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro x hx
    exact hsub₀ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx y hy
    exact hsub₁ ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma c8_shrink_pair_sum {p q u v : ℝ} (hpq : p < q) (huv : u < v)
    {V : Set ℝ} (hVopen : IsOpen V) (hVdense : Dense V) :
    ∃ p' q' u' v' : ℝ,
      p < p' ∧ p' < q' ∧ q' < q ∧
      u < u' ∧ u' < v' ∧ v' < v ∧
      ∀ x ∈ Set.Ioo p' q', ∀ y ∈ Set.Ioo u' v', x + y ∈ V := by
  set x₀ := (p + q) / 2 with hx₀
  obtain ⟨w₁, w₂, hw₁, hw12, hw₂, hsub⟩ :=
    c8_dense_open_exists_Ioo (by linarith [hx₀] : x₀ + u < x₀ + v) hVopen hVdense
  set z := (w₁ + w₂) / 2 with hz
  set y₀ := z - x₀ with hy₀
  set m1 := min (x₀ - p) (q - x₀) with hm1
  set m2 := min (y₀ - u) (v - y₀) with hm2
  set m3 := min m2 ((w₂ - w₁) / 2) with hm3
  set r := min m1 m3 / 2 with hr_def
  have hr : 0 < r := by
    have h1 : 0 < x₀ - p := by linarith [hx₀]
    have h2 : 0 < q - x₀ := by linarith [hx₀]
    have h3 : 0 < y₀ - u := by linarith [hz, hy₀]
    have h4 : 0 < v - y₀ := by linarith [hz, hy₀]
    have h5 : 0 < (w₂ - w₁) / 2 := by linarith
    have hm1p : 0 < m1 := lt_min h1 h2
    have hm2p : 0 < m2 := lt_min h3 h4
    have hm3p : 0 < m3 := lt_min hm2p h5
    have hmin := lt_min hm1p hm3p
    linarith [hr_def]
  have hr_le : 2 * r ≤ min m1 m3 := by linarith [hr_def]
  have hr_xp : r < x₀ - p := by
    have h := le_trans (min_le_left m1 m3) (min_le_left (x₀ - p) (q - x₀))
    linarith
  have hr_qx : r < q - x₀ := by
    have h := le_trans (min_le_left m1 m3) (min_le_right (x₀ - p) (q - x₀))
    linarith
  have hr_yu : r < y₀ - u := by
    have h := le_trans (min_le_right m1 m3) (le_trans (min_le_left m2 ((w₂ - w₁) / 2)) (min_le_left (y₀ - u) (v - y₀)))
    linarith
  have hr_vy : r < v - y₀ := by
    have h := le_trans (min_le_right m1 m3) (le_trans (min_le_left m2 ((w₂ - w₁) / 2)) (min_le_right (y₀ - u) (v - y₀)))
    linarith
  have hr_w : 2 * r ≤ (w₂ - w₁) / 2 := by
    have h := le_trans (min_le_right m1 m3) (min_le_right m2 ((w₂ - w₁) / 2))
    linarith
  refine ⟨x₀ - r, x₀ + r, y₀ - r, y₀ + r,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro x hx y hy
  exact hsub ⟨by linarith [hx.1, hy.1, hz, hy₀, hr_w], by linarith [hx.2, hy.2, hz, hy₀, hr_w]⟩

lemma c8_residual_exists_dense_open_seq {G : Set ℝ} (hG : G ∈ residual ℝ) :
    ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ (∀ n, Dense (U n)) ∧ (⋂ n, U n) ⊆ G := by
  obtain ⟨t, htG, htGδ, htdense⟩ := mem_residual.mp hG
  obtain ⟨T, hTopen, hTcount, ht_eq⟩ := htGδ
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · refine ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => dense_univ, ?_⟩
    intro x _
    apply htG
    rw [ht_eq]
    simp only [Set.sInter_empty, Set.mem_univ]
  · obtain ⟨f, hf⟩ := Set.Countable.exists_surjective hTne hTcount
    refine ⟨fun n => (f n).1, fun n => hTopen _ (f n).2, ?_, ?_⟩
    · intro n
      refine htdense.mono ?_
      rw [ht_eq]
      exact Set.sInter_subset_of_mem (f n).2
    · intro x hx
      apply htG
      rw [ht_eq]
      intro s hs
      obtain ⟨n, hn⟩ := hf ⟨s, hs⟩
      have hxn : x ∈ (f n).1 := Set.mem_iInter.mp hx n
      rw [hn] at hxn
      exact hxn

def c8_bin_idx (α : ℕ → Bool) : (n : ℕ) → Fin (2 ^ n)
  | 0 => ⟨0, by norm_num⟩
  | n + 1 =>
    ⟨2 * (c8_bin_idx α n).val + if α n then 1 else 0, by
      have h := (c8_bin_idx α n).isLt
      rw [pow_succ']
      cases α n <;> simp <;> omega⟩

lemma probe_c4_rc (S : Set ℝ) (h : c4_ResidualCore S) : True := by
  trivial

lemma c9_shrink_finset_pairs {m : ℕ} {V : Set ℝ} (hVopen : IsOpen V) (hVdense : Dense V)
    (P : Finset (Fin m × Fin m)) (a b : Fin m → ℝ) (hab : ∀ i, a i < b i) :
    ∃ a' b' : Fin m → ℝ,
      (∀ i, a i < a' i ∧ a' i < b' i ∧ b' i < b i) ∧
      (∀ i, Set.Ioo (a' i) (b' i) ⊆ V) ∧
      (∀ p ∈ P, ∀ x ∈ Set.Ioo (a' p.1) (b' p.1), ∀ y ∈ Set.Ioo (a' p.2) (b' p.2), x + y ∈ V) := by
  induction P using Finset.induction_on with
  | empty =>
    have hch : ∀ i : Fin m, ∃ uv : ℝ × ℝ,
        a i < uv.1 ∧ uv.1 < uv.2 ∧ uv.2 < b i ∧ Set.Ioo uv.1 uv.2 ⊆ V := by
      intro i
      obtain ⟨u, v, h1, h2, h3, h4⟩ := c8_dense_open_exists_Ioo (hab i) hVopen hVdense
      exact ⟨(u, v), h1, h2, h3, h4⟩
    choose f hf using hch
    refine ⟨fun i => (f i).1, fun i => (f i).2, ?_, ?_, ?_⟩
    · intro i
      exact ⟨(hf i).1, (hf i).2.1, (hf i).2.2.1⟩
    · intro i
      exact (hf i).2.2.2
    · intro p hp
      exact False.elim (Finset.notMem_empty p hp)
  | @insert p₀ P hp₀ ih =>
    rcases ih with ⟨a₁, b₁, hnest₁, hsub₁, hP₁⟩
    rcases p₀ with ⟨i₀, j₀⟩
    by_cases hij : i₀ = j₀
    · subst hij
      obtain ⟨p, q, h1, h2, h3, _h4, h5⟩ :=
        c8_shrink_single_self_sum (hnest₁ i₀).2.1 hVopen hVdense
      let a' : Fin m → ℝ := Function.update a₁ i₀ p
      let b' : Fin m → ℝ := Function.update b₁ i₀ q
      have hsub_ioo : ∀ k : Fin m, Set.Ioo (a' k) (b' k) ⊆ Set.Ioo (a₁ k) (b₁ k) := by
        intro k x hx
        by_cases hk : k = i₀
        · subst hk
          simp only [a', b', Function.update_self, Set.mem_Ioo] at hx ⊢
          exact ⟨lt_trans h1 hx.1, lt_trans hx.2 h3⟩
        · simp only [a', b', Function.update_of_ne hk] at hx
          exact hx
      refine ⟨a', b', ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k = i₀
        · subst hk
          simp only [a', b', Function.update_self]
          exact ⟨lt_trans (hnest₁ k).1 h1, h2, lt_trans h3 (hnest₁ k).2.2⟩
        · simp only [a', b', Function.update_of_ne hk]
          exact hnest₁ k
      · intro k
        exact Set.Subset.trans (hsub_ioo k) (hsub₁ k)
      · intro r hr x hx y hy
        rcases Finset.mem_insert.mp hr with rfl | hrP
        · simp only [a', b', Function.update_self] at hx hy
          exact h5 x hx y hy
        · exact hP₁ r hrP x (hsub_ioo r.1 hx) y (hsub_ioo r.2 hy)
    · obtain ⟨p', q', u', v', h1, h2, h3, h4, h5, h6, h7⟩ :=
        c8_shrink_pair_sum (hnest₁ i₀).2.1 (hnest₁ j₀).2.1 hVopen hVdense
      let a' : Fin m → ℝ := Function.update (Function.update a₁ i₀ p') j₀ u'
      let b' : Fin m → ℝ := Function.update (Function.update b₁ i₀ q') j₀ v'
      have ha'i : a' i₀ = p' := by
        simp only [a', Function.update_of_ne hij, Function.update_self]
      have hb'i : b' i₀ = q' := by
        simp only [b', Function.update_of_ne hij, Function.update_self]
      have ha'j : a' j₀ = u' := by
        simp only [a', Function.update_self]
      have hb'j : b' j₀ = v' := by
        simp only [b', Function.update_self]
      have hsub_ioo : ∀ k : Fin m, Set.Ioo (a' k) (b' k) ⊆ Set.Ioo (a₁ k) (b₁ k) := by
        intro k x hx
        by_cases hkj : k = j₀
        · subst hkj
          rw [ha'j, hb'j] at hx
          exact ⟨lt_trans h4 hx.1, lt_trans hx.2 h6⟩
        · by_cases hki : k = i₀
          · subst hki
            rw [ha'i, hb'i] at hx
            exact ⟨lt_trans h1 hx.1, lt_trans hx.2 h3⟩
          · simp only [a', b', Function.update_of_ne hkj, Function.update_of_ne hki] at hx
            exact hx
      refine ⟨a', b', ?_, ?_, ?_⟩
      · intro k
        by_cases hkj : k = j₀
        · subst hkj
          rw [ha'j, hb'j]
          exact ⟨lt_trans (hnest₁ k).1 h4, h5, lt_trans h6 (hnest₁ k).2.2⟩
        · by_cases hki : k = i₀
          · subst hki
            rw [ha'i, hb'i]
            exact ⟨lt_trans (hnest₁ k).1 h1, h2, lt_trans h3 (hnest₁ k).2.2⟩
          · simp only [a', b', Function.update_of_ne hkj, Function.update_of_ne hki]
            exact hnest₁ k
      · intro k
        exact Set.Subset.trans (hsub_ioo k) (hsub₁ k)
      · intro r hr x hx y hy
        rcases Finset.mem_insert.mp hr with rfl | hrP
        · rw [ha'i, hb'i] at hx
          rw [ha'j, hb'j] at hy
          exact h7 x hx y hy
        · exact hP₁ r hrP x (hsub_ioo r.1 hx) y (hsub_ioo r.2 hy)

lemma probe_c4_rc_body (M : Set ℝ) (h : c4_ResidualCore M) : True := by
  dsimp only [c4_ResidualCore] at h
  trace_state
  trivial

lemma c9_mycielski_step {n : ℕ} {V : Set ℝ} (hVopen : IsOpen V) (hVdense : Dense V)
    (a b : Fin (2 ^ n) → ℝ) (hab : ∀ i, a i < b i) :
    ∃ a' b' : Fin (2 ^ (n + 1)) → ℝ,
      (∀ k, a' k < b' k) ∧
      (∀ k, Set.Ioo (a' k) (b' k) ⊆ V) ∧
      (∀ k₁ k₂, ∀ x ∈ Set.Ioo (a' k₁) (b' k₁), ∀ y ∈ Set.Ioo (a' k₂) (b' k₂), x + y ∈ V) ∧
      (∀ (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))), k.val = 2 * i.val →
        a i < a' k ∧ b' k < (a i + b i) / 2) ∧
      (∀ (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))), k.val = 2 * i.val + 1 →
        (a i + b i) / 2 < a' k ∧ b' k < b i) := by
  let parent : Fin (2 ^ (n + 1)) → Fin (2 ^ n) := fun k =>
    ⟨k.val / 2, by
      have hk : k.val < 2 ^ (n + 1) := k.isLt
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      omega⟩
  let a₀ : Fin (2 ^ (n + 1)) → ℝ := fun k =>
    if k.val % 2 = 0 then a (parent k) else (a (parent k) + b (parent k)) / 2
  let b₀ : Fin (2 ^ (n + 1)) → ℝ := fun k =>
    if k.val % 2 = 0 then (a (parent k) + b (parent k)) / 2 else b (parent k)
  have ha₀b₀ : ∀ k : Fin (2 ^ (n + 1)), a₀ k < b₀ k := by
    intro k
    dsimp only [a₀, b₀]
    by_cases hmod : k.val % 2 = 0
    · rw [if_pos hmod, if_pos hmod]
      linarith [hab (parent k)]
    · rw [if_neg hmod, if_neg hmod]
      linarith [hab (parent k)]
  obtain ⟨a', b', hnest, hsub, hsum⟩ :=
    c9_shrink_finset_pairs hVopen hVdense Finset.univ a₀ b₀ ha₀b₀
  refine ⟨a', b', fun k => (hnest k).2.1, hsub, ?_, ?_, ?_⟩
  · intro k₁ k₂ x hx y hy
    exact hsum (k₁, k₂) (Finset.mem_univ (k₁, k₂)) x hx y hy
  · intro i k hk
    have hp : parent k = i := Fin.ext (by change k.val / 2 = i.val; omega)
    have hmod : k.val % 2 = 0 := by omega
    have h1 := (hnest k).1
    have h2 := (hnest k).2.2
    dsimp only [a₀, b₀] at h1 h2
    rw [if_pos hmod, hp] at h1 h2
    exact ⟨h1, h2⟩
  · intro i k hk
    have hp : parent k = i := Fin.ext (by change k.val / 2 = i.val; omega)
    have hmod : ¬ (k.val % 2 = 0) := by omega
    have h1 := (hnest k).1
    have h2 := (hnest k).2.2
    dsimp only [a₀, b₀] at h1 h2
    rw [if_neg hmod, hp] at h1 h2
    exact ⟨h1, h2⟩

lemma c9_meager_closure {S : Set ℝ} (hS : Sᶜ ∈ residual ℝ) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  obtain ⟨U, hUopen, hUdense, hUsub⟩ := c8_residual_exists_dense_open_seq hS
  let P : (n : ℕ) → (Fin (2 ^ n) → ℝ) → (Fin (2 ^ n) → ℝ) → Prop := fun n a b =>
    (∀ k, a k < b k) ∧
    (∀ k, Set.Ioo (a k) (b k) ⊆ U n) ∧
    (∀ k₁ k₂, ∀ x ∈ Set.Ioo (a k₁) (b k₁), ∀ y ∈ Set.Ioo (a k₂) (b k₂), x + y ∈ U n)
  have hbase_ex : ∃ ab : (Fin (2 ^ 0) → ℝ) × (Fin (2 ^ 0) → ℝ), P 0 ab.1 ab.2 := by
    obtain ⟨a', b', hnest, hsub, hsum⟩ :=
      c9_shrink_finset_pairs (hUopen 0) (hUdense 0) Finset.univ
        (fun _ : Fin (2 ^ 0) => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    refine ⟨(a', b'), fun k => (hnest k).2.1, hsub, ?_⟩
    intro k₁ k₂ x hx y hy
    exact hsum (k₁, k₂) (Finset.mem_univ (k₁, k₂)) x hx y hy
  let base : { ab : (Fin (2 ^ 0) → ℝ) × (Fin (2 ^ 0) → ℝ) // P 0 ab.1 ab.2 } :=
    ⟨Classical.choose hbase_ex, Classical.choose_spec hbase_ex⟩
  let step : ∀ (n : ℕ)
      (prev : { ab : (Fin (2 ^ n) → ℝ) × (Fin (2 ^ n) → ℝ) // P n ab.1 ab.2 }),
      { nxt : (Fin (2 ^ (n + 1)) → ℝ) × (Fin (2 ^ (n + 1)) → ℝ) //
        P (n + 1) nxt.1 nxt.2 ∧
        (∀ (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))), k.val = 2 * i.val →
          prev.1.1 i < nxt.1 k ∧ nxt.2 k < (prev.1.1 i + prev.1.2 i) / 2) ∧
        (∀ (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))), k.val = 2 * i.val + 1 →
          (prev.1.1 i + prev.1.2 i) / 2 < nxt.1 k ∧ nxt.2 k < prev.1.2 i) } :=
    fun n prev =>
      let hex : ∃ nxt : (Fin (2 ^ (n + 1)) → ℝ) × (Fin (2 ^ (n + 1)) → ℝ),
          P (n + 1) nxt.1 nxt.2 ∧
          (∀ (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))), k.val = 2 * i.val →
            prev.1.1 i < nxt.1 k ∧ nxt.2 k < (prev.1.1 i + prev.1.2 i) / 2) ∧
          (∀ (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))), k.val = 2 * i.val + 1 →
            (prev.1.1 i + prev.1.2 i) / 2 < nxt.1 k ∧ nxt.2 k < prev.1.2 i) := by
        obtain ⟨a', b', h1, h2, h3, h4, h5⟩ :=
          c9_mycielski_step (hUopen (n + 1)) (hUdense (n + 1)) prev.1.1 prev.1.2 prev.2.1
        exact ⟨(a', b'), ⟨h1, h2, h3⟩, h4, h5⟩
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let T : (n : ℕ) → { ab : (Fin (2 ^ n) → ℝ) × (Fin (2 ^ n) → ℝ) // P n ab.1 ab.2 } :=
    Nat.rec base (fun n prev => ⟨(step n prev).1, (step n prev).2.1⟩)
  let a : (n : ℕ) → Fin (2 ^ n) → ℝ := fun n => (T n).1.1
  let b : (n : ℕ) → Fin (2 ^ n) → ℝ := fun n => (T n).1.2
  have hP : ∀ n, P n (a n) (b n) := fun n => (T n).2
  have hleft : ∀ (n : ℕ) (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))),
      k.val = 2 * i.val → a n i < a (n + 1) k ∧ b (n + 1) k < (a n i + b n i) / 2 :=
    fun n => (step n (T n)).2.2.1
  have hright : ∀ (n : ℕ) (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))),
      k.val = 2 * i.val + 1 → (a n i + b n i) / 2 < a (n + 1) k ∧ b (n + 1) k < b n i :=
    fun n => (step n (T n)).2.2.2
  let K : (ℕ → Bool) → ℕ → Set ℝ := fun α n =>
    Set.Icc (a n (c8_bin_idx α n)) (b n (c8_bin_idx α n))
  have hK_strict : ∀ α n, K α (n + 1) ⊆ Set.Ioo (a n (c8_bin_idx α n)) (b n (c8_bin_idx α n)) := by
    intro α n x hx
    have habn := (hP n).1 (c8_bin_idx α n)
    cases hα : α n
    · have hval : (c8_bin_idx α (n + 1)).val = 2 * (c8_bin_idx α n).val := by
        change 2 * (c8_bin_idx α n).val + (if α n = true then 1 else 0) = 2 * (c8_bin_idx α n).val
        rw [hα]
        simp only [Bool.false_eq_true, if_false, add_zero]
      have hl := hleft n (c8_bin_idx α n) (c8_bin_idx α (n + 1)) hval
      exact ⟨lt_of_lt_of_le hl.1 hx.1, lt_of_le_of_lt hx.2 (by linarith [hl.2, habn])⟩
    · have hval : (c8_bin_idx α (n + 1)).val = 2 * (c8_bin_idx α n).val + 1 := by
        change 2 * (c8_bin_idx α n).val + (if α n = true then 1 else 0) = 2 * (c8_bin_idx α n).val + 1
        rw [hα]
        simp only [if_true]
      have hr := hright n (c8_bin_idx α n) (c8_bin_idx α (n + 1)) hval
      exact ⟨lt_of_lt_of_le (by linarith [hr.1, habn]) hx.1, lt_of_le_of_lt hx.2 hr.2⟩
  have hK_inter : ∀ α : ℕ → Bool, (⋂ n, K α n).Nonempty := by
    intro α
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (K α)
      (fun n => Set.Subset.trans (hK_strict α n) Set.Ioo_subset_Icc_self)
      (fun n => Set.nonempty_Icc.mpr (le_of_lt ((hP n).1 (c8_bin_idx α n))))
      isCompact_Icc
      (fun _ => isClosed_Icc)
  choose g hg using hK_inter
  have hg_mem_Ioo : ∀ α n, g α ∈ Set.Ioo (a n (c8_bin_idx α n)) (b n (c8_bin_idx α n)) := by
    intro α n
    exact hK_strict α n (Set.mem_iInter.mp (hg α) (n + 1))
  have hg_inj : Function.Injective g := by
    intro α β hEq
    by_contra hne
    have hex : ∃ n, α n ≠ β n := Function.ne_iff.mp hne
    classical
    let m := Nat.find hex
    have hm_ne : α m ≠ β m := Nat.find_spec hex
    have hm_eq : ∀ k < m, α k = β k := by
      intro k hk
      by_contra hkne
      exact Nat.find_min hex hk hkne
    have hidx_eq : ∀ k ≤ m, c8_bin_idx α k = c8_bin_idx β k := by
      intro k
      induction k with
      | zero =>
        intro _
        rfl
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hαβ : α k = β k := hm_eq k (Nat.lt_of_succ_le hk)
        apply Fin.ext
        change 2 * (c8_bin_idx α k).val + (if α k = true then 1 else 0) =
               2 * (c8_bin_idx β k).val + (if β k = true then 1 else 0)
        rw [hprev, hαβ]
    have hidxm : c8_bin_idx α m = c8_bin_idx β m := hidx_eq m (le_refl m)
    have hga : g α ∈ K α (m + 1) := Set.mem_iInter.mp (hg α) (m + 1)
    have hgb : g β ∈ K β (m + 1) := Set.mem_iInter.mp (hg β) (m + 1)
    cases hαm : α m <;> cases hβm : β m
    · exact hm_ne (by rw [hαm, hβm])
    · have hval1 : (c8_bin_idx α (m + 1)).val = 2 * (c8_bin_idx α m).val := by
        change 2 * (c8_bin_idx α m).val + (if α m = true then 1 else 0) = 2 * (c8_bin_idx α m).val
        rw [hαm]; simp only [Bool.false_eq_true, if_false, add_zero]
      have hval2 : (c8_bin_idx β (m + 1)).val = 2 * (c8_bin_idx α m).val + 1 := by
        change 2 * (c8_bin_idx β m).val + (if β m = true then 1 else 0) = 2 * (c8_bin_idx α m).val + 1
        rw [hβm, hidxm]; simp only [if_true]
      have hl := hleft m (c8_bin_idx α m) (c8_bin_idx α (m + 1)) hval1
      have hr := hright m (c8_bin_idx α m) (c8_bin_idx β (m + 1)) hval2
      linarith [hga.2, hgb.1, hl.2, hr.1, hEq]
    · have hval1 : (c8_bin_idx β (m + 1)).val = 2 * (c8_bin_idx α m).val := by
        change 2 * (c8_bin_idx β m).val + (if β m = true then 1 else 0) = 2 * (c8_bin_idx α m).val
        rw [hβm, hidxm]; simp only [Bool.false_eq_true, if_false, add_zero]
      have hval2 : (c8_bin_idx α (m + 1)).val = 2 * (c8_bin_idx α m).val + 1 := by
        change 2 * (c8_bin_idx α m).val + (if α m = true then 1 else 0) = 2 * (c8_bin_idx α m).val + 1
        rw [hαm]; simp only [if_true]
      have hl := hleft m (c8_bin_idx α m) (c8_bin_idx β (m + 1)) hval1
      have hr := hright m (c8_bin_idx α m) (c8_bin_idx α (m + 1)) hval2
      linarith [hgb.2, hga.1, hl.2, hr.1, hEq]
    · exact hm_ne (by rw [hαm, hβm])
  refine ⟨Set.range g, ?_, ?_, ?_⟩
  · rintro _ ⟨α, rfl⟩
    apply hUsub
    exact Set.mem_iInter.mpr (fun n => (hP n).2.1 (c8_bin_idx α n) (hg_mem_Ioo α n))
  · rw [Cardinal.mk_range_eq g hg_inj]
    simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id,
      Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat, Cardinal.mk_denumerable,
      Cardinal.two_power_aleph0]
  · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
    have hmem : g α + g β ∈ Sᶜ :=
      hUsub (Set.mem_iInter.mpr (fun n =>
        (hP n).2.2 (c8_bin_idx α n) (c8_bin_idx β n)
          (g α) (hg_mem_Ioo α n) (g β) (hg_mem_Ioo β n)))
    exact hmem

lemma c9_baire_property_closure {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hBP : ∃ U : Set ℝ, IsOpen U ∧ (symmDiff S U)ᶜ ∈ residual ℝ) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  obtain ⟨U, hUopen, hUres⟩ := hBP
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hsd : symmDiff S ∅ = S := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_empty_iff_false, not_false_eq_true,
        and_true, false_and, or_false]
    rw [hsd] at hUres
    exact c9_meager_closure hUres
  · obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen x₀ hx₀
    have hIoo_sub_U : Set.Ioo (x₀ - r) (x₀ + r) ⊆ U := by
      rw [← Real.ball_eq_Ioo]
      exact hrball
    obtain ⟨V, hVopen, hVdense, hVsub⟩ := c8_residual_exists_dense_open_seq hUres
    have hmiss : ∀ s ∈ S, (AddMonoidHom.id ℝ) s ∉ Set.Ioo (-r) r := by
      intro t htS htIoo
      simp only [AddMonoidHom.id_apply, Set.mem_Ioo] at htIoo
      let B : Set ℝ := Set.Ioo (x₀ - r) (x₀ + r)
      let J : Set ℝ := B ∩ (fun x : ℝ => x - t) ⁻¹' B
      have hJopen : IsOpen J :=
        isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_id.sub continuous_const))
      have hJne : J.Nonempty := by
        refine ⟨x₀ + t / 2, ?_, ?_⟩
        · exact ⟨by linarith [htIoo.1, htIoo.2], by linarith [htIoo.1, htIoo.2]⟩
        · exact ⟨by linarith [htIoo.1, htIoo.2], by linarith [htIoo.1, htIoo.2]⟩
      let W : ℕ → Set ℝ := fun n => V n ∩ (fun x : ℝ => x - t) ⁻¹' (V n)
      have hWopen : ∀ n, IsOpen (W n) := fun n =>
        (hVopen n).inter ((hVopen n).preimage (continuous_id.sub continuous_const))
      have hVshift_dense : ∀ n, Dense ((fun x : ℝ => x - t) ⁻¹' (V n)) := by
        intro n
        rw [dense_iff_inter_open]
        intro O hOopen hOne
        let O' : Set ℝ := (fun z : ℝ => z + t) ⁻¹' O
        have hO'open : IsOpen O' := hOopen.preimage (continuous_id.add continuous_const)
        have hO'ne : O'.Nonempty := by
          obtain ⟨y, hy⟩ := hOne
          refine ⟨y - t, ?_⟩
          show (y - t) + t ∈ O
          simpa only [sub_add_cancel] using hy
        obtain ⟨z, hzO', hzV⟩ := (dense_iff_inter_open.mp (hVdense n)) O' hO'open hO'ne
        refine ⟨z + t, hzO', ?_⟩
        show (z + t) - t ∈ V n
        simpa only [add_sub_cancel_right] using hzV
      have hWdense : ∀ n, Dense (W n) := by
        intro n
        rw [dense_iff_inter_open]
        intro O hOopen hOne
        obtain ⟨y, hyO, hyV⟩ := (dense_iff_inter_open.mp (hVdense n)) O hOopen hOne
        have hOVopen : IsOpen (O ∩ V n) := hOopen.inter (hVopen n)
        have hOVne : (O ∩ V n).Nonempty := ⟨y, hyO, hyV⟩
        obtain ⟨z, ⟨hzO, hzV⟩, hzVt⟩ :=
          (dense_iff_inter_open.mp (hVshift_dense n)) (O ∩ V n) hOVopen hOVne
        exact ⟨z, hzO, hzV, hzVt⟩
      have hInter_dense : Dense (⋂ n, W n) := dense_iInter_of_isOpen hWopen hWdense
      obtain ⟨x, hxJ, hxW⟩ := hInter_dense.inter_open_nonempty J hJopen hJne
      have hxU : x ∈ U := hIoo_sub_U hxJ.1
      have hxtU : x - t ∈ U := hIoo_sub_U hxJ.2
      have hx_not_sd : x ∉ symmDiff S U :=
        hVsub (Set.mem_iInter.mpr (fun n => (Set.mem_iInter.mp hxW n).1))
      have hxt_not_sd : x - t ∉ symmDiff S U :=
        hVsub (Set.mem_iInter.mpr (fun n => (Set.mem_iInter.mp hxW n).2))
      have hxS : x ∈ S := by
        by_contra hxnotS
        exact hx_not_sd (Or.inr ⟨hxU, hxnotS⟩)
      have hxtS : x - t ∈ S := by
        by_contra hxtnotS
        exact hxt_not_sd (Or.inr ⟨hxtU, hxtnotS⟩)
      have hcontra := hS (x - t) hxtS t htS
      rw [sub_add_cancel] at hcontra
      exact hcontra hxS
    have hid_ne : (AddMonoidHom.id ℝ) ≠ 0 := by
      intro h0
      have h1 : (AddMonoidHom.id ℝ) 1 = (0 : ℝ →+ ℝ) 1 := congrFun (congrArg DFunLike.coe h0) 1
      norm_num at h1
    exact c4_addhom_open_avoid_closure hS (AddMonoidHom.id ℝ) hid_ne (by linarith) hmiss

lemma probe_c3_rc_body (M : Set ℝ) (_h : c3_ResidualCore M) : True := by
  dsimp only [c3_ResidualCore] at _h
  trace_state
  trivial

def c9_ResidualCore (M : Set ℝ) : Prop :=
  c4_ResidualCore M ∧
  ¬ MeasurableSet M ∧
  MeasureTheory.volume M = ⊤ ∧
  (¬ ∃ U : Set ℝ, IsOpen U ∧ (symmDiff M U)ᶜ ∈ residual ℝ) ∧
  (∀ κ : Cardinal, κ < Cardinal.continuum →
    ∃ t : ℝ, t ≠ 0 ∧ κ < Cardinal.mk ↑(M ∩ ((fun y => y + t) '' M)))

lemma probe_c2_rc_body (M : Set ℝ) (_h : c2_ResidualCore M) : True := by
  dsimp only [c2_ResidualCore] at _h
  trace_state
  trivial

lemma c10_ramsey_two_color (P : ℕ → ℕ → Prop) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ((∀ i j, i < j → P (f i) (f j)) ∨ (∀ i j, i < j → ¬ P (f i) (f j))) := by
  have hex_gt : ∀ (T : Set ℕ), T.Infinite → ∀ m : ℕ, ∃ k : ℕ, m < k ∧ k ∈ T := by
    intro T hT m
    by_contra h
    push Not at h
    apply hT
    refine ((Finset.range (m + 1)).finite_toSet).subset (fun k hk => ?_)
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact h k (by omega) hk
  have hex_enum : ∀ T : Set ℕ, T.Infinite → ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, g n ∈ T := by
    intro T hT
    let g : ℕ → ℕ := Nat.rec (Classical.choose (hex_gt T hT 0))
      (fun _ prev => Classical.choose (hex_gt T hT prev))
    have hgt : ∀ n, g n < g (n + 1) := fun n => (Classical.choose_spec (hex_gt T hT (g n))).1
    refine ⟨g, strictMono_nat_of_lt_succ hgt, fun n => ?_⟩
    cases n with
    | zero => exact (Classical.choose_spec (hex_gt T hT 0)).2
    | succ n => exact (Classical.choose_spec (hex_gt T hT (g n))).2
  have hstep_ex : ∀ A : {S : Set ℕ // S.Infinite},
      ∃ a : ℕ, ∃ b : Bool, ∃ B : {S : Set ℕ // S.Infinite},
        a ∈ A.1 ∧ B.1 ⊆ A.1 ∧ (∀ y ∈ B.1, a < y) ∧
        (∀ y ∈ B.1, if b then P a y else ¬ P a y) := by
    rintro ⟨A, hA⟩
    rcases hA.nonempty with ⟨a, ha⟩
    let A' : Set ℕ := {y ∈ A | a < y}
    have hA' : A'.Infinite := by
      intro hfin
      apply hA
      refine (hfin.union (Finset.range (a + 1)).finite_toSet).subset (fun y hy => ?_)
      by_cases hlt : a < y
      · exact Or.inl ⟨hy, hlt⟩
      · right
        rw [Finset.mem_coe, Finset.mem_range]
        omega
    let B₁ : Set ℕ := {y ∈ A' | P a y}
    let B₀ : Set ℕ := {y ∈ A' | ¬ P a y}
    have hcov : A' ⊆ B₁ ∪ B₀ := fun y hy => by
      by_cases hp : P a y
      · exact Or.inl ⟨hy, hp⟩
      · exact Or.inr ⟨hy, hp⟩
    by_cases hB₁ : B₁.Infinite
    · exact ⟨a, true, ⟨B₁, hB₁⟩, ha, fun _ hy => hy.1.1, fun _ hy => hy.1.2, fun _ hy => hy.2⟩
    · have hB₀ : B₀.Infinite := by
        intro hfin0
        exact hA' (((Set.not_infinite.mp hB₁).union hfin0).subset hcov)
      exact ⟨a, false, ⟨B₀, hB₀⟩, ha, fun _ hy => hy.1.1, fun _ hy => hy.1.2, fun _ hy => hy.2⟩
  let nextA : {S : Set ℕ // S.Infinite} → {S : Set ℕ // S.Infinite} :=
    fun st => Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep_ex st)))
  let seq : ℕ → {S : Set ℕ // S.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun _ st => nextA st)
  let x : ℕ → ℕ := fun n => Classical.choose (hstep_ex (seq n))
  let c : ℕ → Bool := fun n => Classical.choose (Classical.choose_spec (hstep_ex (seq n)))
  have hspec : ∀ n, x n ∈ (seq n).1 ∧ (seq (n + 1)).1 ⊆ (seq n).1 ∧
      (∀ y ∈ (seq (n + 1)).1, x n < y) ∧
      (∀ y ∈ (seq (n + 1)).1, if c n then P (x n) y else ¬ P (x n) y) := fun n =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep_ex (seq n))))
  have hsub : ∀ i j, i ≤ j → (seq j).1 ⊆ (seq i).1 := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hspec k).2.1.trans ih
  have hx_mem : ∀ i j, i < j → x j ∈ (seq (i + 1)).1 := fun i j hij =>
    hsub (i + 1) j hij (hspec j).1
  have hx_mono : StrictMono x := fun i j hij => (hspec i).2.2.1 (x j) (hx_mem i j hij)
  let I₁ : Set ℕ := {n : ℕ | c n = true}
  let I₀ : Set ℕ := {n : ℕ | c n = false}
  have hIcov : (Set.univ : Set ℕ) ⊆ I₁ ∪ I₀ := fun n _ => by
    cases hcn : c n
    · exact Or.inr hcn
    · exact Or.inl hcn
  by_cases hI₁ : I₁.Infinite
  · rcases hex_enum I₁ hI₁ with ⟨g, hg, hgmem⟩
    refine ⟨x ∘ g, hx_mono.comp hg, Or.inl ?_⟩
    intro i j hij
    have hcond := (hspec (g i)).2.2.2 (x (g j)) (hx_mem (g i) (g j) (hg hij))
    rw [hgmem i] at hcond
    exact hcond
  · have hI₀ : I₀.Infinite := by
      intro hfin0
      exact Set.infinite_univ (((Set.not_infinite.mp hI₁).union hfin0).subset hIcov)
    rcases hex_enum I₀ hI₀ with ⟨g, hg, hgmem⟩
    refine ⟨x ∘ g, hx_mono.comp hg, Or.inr ?_⟩
    intro i j hij
    have hcond := (hspec (g i)).2.2.2 (x (g j)) (hx_mem (g i) (g j) (hg hij))
    rw [hgmem i] at hcond
    exact hcond

lemma c10_sum_fiber_closure {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {c : ℝ}
    (hcard : Cardinal.mk ↑{x : ℝ | x ∉ S ∧ x + c ∈ S ∧ c - x ∈ S} = Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  refine ⟨{x : ℝ | x ∉ S ∧ x + c ∈ S ∧ c - x ∈ S}, ?_, hcard, ?_⟩
  · intro x hx
    exact hx.1
  · intro x hx y hy hxy
    have heq : x + y + (c - y) = x + c := by ring
    exact hS (x + y) hxy (c - y) hy.2.2 (heq ▸ hx.2.1)

lemma c10_sum_fiber_mem_S_closure {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {c : ℝ}
    (hc : c ∈ S)
    (hcard : Cardinal.mk ↑(S ∩ ((fun y => 2 * c - y) '' S)) = Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  set F : Set ℝ := {x : ℝ | x ∉ S ∧ x + c ∈ S ∧ c - x ∈ S}
  have hle : Cardinal.continuum ≤ Cardinal.mk ↑F := by
    rw [← hcard]
    refine Cardinal.mk_le_of_injective
      (f := fun y : ↑(S ∩ ((fun y => 2 * c - y) '' S)) =>
        (⟨y.1 - c, ?_⟩ : ↑F)) ?_
    · rcases y.2 with ⟨hyS, ⟨z, hzS, hzeq⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hmem
        have hsum : (y.1 - c) + c = y.1 := by ring
        have hmem2 : (y.1 - c) + c ∈ S := by rw [hsum]; exact hyS
        exact hS (y.1 - c) hmem c hc hmem2
      · have hsum : (y.1 - c) + c = y.1 := by ring
        rw [hsum]
        exact hyS
      · have hdiff : c - (y.1 - c) = z := by linarith
        rw [hdiff]
        exact hzS
    · intro y₁ y₂ h
      have hval : y₁.1 - c = y₂.1 - c := congrArg Subtype.val h
      exact Subtype.ext (by linarith)
  have hge : Cardinal.mk ↑F ≤ Cardinal.continuum := by
    calc Cardinal.mk ↑F ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le F
    _ = Cardinal.continuum := Cardinal.mk_real
  exact c10_sum_fiber_closure hS (le_antisymm hge hle)

lemma c10_bdd_sum_fiber_closure {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    {κ : Cardinal} (hκ : κ < Cardinal.continuum)
    (hbdd : ∀ t : ℝ, t ≠ 0 → Cardinal.mk ↑(S ∩ ((fun y => t - y) '' S)) ≤ κ) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hScard : Cardinal.mk ↑S < Cardinal.continuum
  · exact c2_lt_continuum_closure hS hScard
  have hSeq : Cardinal.mk ↑S = Cardinal.continuum :=
    le_antisymm ((Cardinal.mk_subtype_le S).trans_eq Cardinal.mk_real) (le_of_not_gt hScard)
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have h0 : (0 : Cardinal) = Cardinal.continuum := by
      simpa only [Cardinal.mk_eq_zero] using hSeq
    exact Cardinal.continuum_ne_zero h0.symm
  rcases hSne with ⟨s₀, hs₀⟩
  have hs₀_ne : s₀ ≠ 0 := by
    intro h0
    subst h0
    exact c1_zero_not_mem hS hs₀
  let c₁ : ℝ := (3 / 2 : ℝ) * s₀
  let c₂ : ℝ := s₀
  let S₁ : Set ℝ := {s ∈ S | 2 * (c₁ - s) ∉ S}
  let S₂ : Set ℝ := {s ∈ S | 2 * (c₂ - s) ∉ S}
  have hS_sub : S ⊆ S₁ ∪ S₂ := by
    intro s hs
    by_cases h1 : 2 * (c₁ - s) ∉ S
    · exact Or.inl ⟨hs, h1⟩
    · rw [not_not] at h1
      refine Or.inr ⟨hs, fun h2 => ?_⟩
      have heq : s₀ + 2 * (c₂ - s) = 2 * (c₁ - s) := by
        dsimp only [c₁, c₂]
        ring
      exact hS s₀ hs₀ (2 * (c₂ - s)) h2 (by rw [heq]; exact h1)
  have hhalf : ∃ c : ℝ, ∃ S' : Set ℝ, c ≠ 0 ∧ S' ⊆ S ∧
      Cardinal.mk ↑S' = Cardinal.continuum ∧ ∀ s ∈ S', 2 * (c - s) ∉ S := by
    by_cases h1 : Cardinal.mk ↑S₁ < Cardinal.continuum
    · by_cases h2 : Cardinal.mk ↑S₂ < Cardinal.continuum
      · exfalso
        have hlt : Cardinal.mk ↑S < Cardinal.continuum :=
          lt_of_le_of_lt ((Cardinal.mk_le_mk_of_subset hS_sub).trans (Cardinal.mk_union_le S₁ S₂))
            (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h1 h2)
        exact ne_of_lt hlt hSeq
      · refine ⟨c₂, S₂, hs₀_ne, fun _ hs => hs.1, ?_, fun _ hs => hs.2⟩
        exact le_antisymm ((Cardinal.mk_subtype_le S₂).trans_eq Cardinal.mk_real) (le_of_not_gt h2)
    · refine ⟨c₁, S₁, mul_ne_zero (by norm_num) hs₀_ne, fun _ hs => hs.1, ?_, fun _ hs => hs.2⟩
      exact le_antisymm ((Cardinal.mk_subtype_le S₁).trans_eq Cardinal.mk_real) (le_of_not_gt h1)
  rcases hhalf with ⟨c, S', hc_ne, hS'_sub, hS'_card, hS'_dbl⟩
  let T : Set ℝ := (fun s => c - s) '' S'
  let U : Set ℝ := T \ (S ∪ {-c})
  have hU_sub : U ⊆ Sᶜ := fun _ hu huS => hu.2 (Or.inl huS)
  have hU_dbl : ∀ u ∈ U, u + u ∉ S := by
    intro u hu
    rcases hu.1 with ⟨s, hs, rfl⟩
    have heq : (c - s) + (c - s) = 2 * (c - s) := by ring
    rw [heq]
    exact hS'_dbl s hs
  have hU_ne : ∀ u ∈ U, c + u ≠ 0 := by
    intro u hu h0
    apply hu.2
    right
    show u = -c
    linarith
  have hT_card : Cardinal.mk ↑T = Cardinal.continuum := by
    have hinj : Function.Injective (fun s : ℝ => c - s) := fun x y h => by linarith
    rw [Cardinal.mk_image_eq hinj, hS'_card]
  have hU_card : Cardinal.mk ↑U = Cardinal.continuum := by
    refine le_antisymm ((Cardinal.mk_subtype_le U).trans_eq Cardinal.mk_real) ?_
    by_contra hUlt
    push Not at hUlt
    have hT_cov : T ⊆ U ∪ ((T ∩ S) ∪ {-c}) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inr (Or.inl ⟨hx, hxS⟩)
      · by_cases hxneg : x = -c
        · exact Or.inr (Or.inr hxneg)
        · exact Or.inl ⟨hx, fun h => h.elim hxS hxneg⟩
    have hTS_sub : T ∩ S ⊆ S ∩ ((fun y => c - y) '' S) := by
      intro x hx
      rcases hx.1 with ⟨s, hs, hcs⟩
      exact ⟨hx.2, s, hS'_sub hs, hcs⟩
    have hTS_lt : Cardinal.mk ↑(T ∩ S) < Cardinal.continuum :=
      lt_of_le_of_lt ((Cardinal.mk_le_mk_of_subset hTS_sub).trans (hbdd c hc_ne)) hκ
    have hneg_lt : Cardinal.mk ↑({-c} : Set ℝ) < Cardinal.continuum := by
      rw [Cardinal.mk_singleton]
      exact lt_of_lt_of_le Cardinal.one_lt_aleph0 Cardinal.aleph0_le_continuum
    have hT_lt : Cardinal.mk ↑T < Cardinal.continuum := by
      calc Cardinal.mk ↑T
        _ ≤ Cardinal.mk ↑(U ∪ ((T ∩ S) ∪ {-c})) := Cardinal.mk_le_mk_of_subset hT_cov
        _ ≤ Cardinal.mk ↑U + Cardinal.mk ↑((T ∩ S) ∪ {-c}) := Cardinal.mk_union_le _ _
        _ ≤ Cardinal.mk ↑U + (Cardinal.mk ↑(T ∩ S) + Cardinal.mk ↑({-c} : Set ℝ)) :=
            add_le_add le_rfl (Cardinal.mk_union_le _ _)
        _ < Cardinal.continuum :=
            Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hUlt
              (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hTS_lt hneg_lt)
    exact ne_of_lt hT_lt hT_card
  let ℱ : Set (Set ℝ) := {A : Set ℝ | A ⊆ U ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S}
  have hzorn : ∃ A, Maximal (· ∈ ℱ) A := by
    refine zorn_subset ℱ ?_
    intro C hCℱ hCchain
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun A hA => Set.subset_sUnion_of_mem hA⟩
    · intro x ⟨A, hAC, hxA⟩
      exact (hCℱ hAC).1 hxA
    · intro x ⟨A, hAC, hxA⟩ y ⟨B, hBC, hyB⟩
      rcases hCchain.total hAC hBC with hAB | hBA
      · exact (hCℱ hBC).2 x (hAB hxA) y hyB
      · exact (hCℱ hAC).2 x hxA y (hBA hyB)
  rcases hzorn with ⟨A, hAmax⟩
  refine ⟨A, hAmax.1.1.trans hU_sub, ?_, hAmax.1.2⟩
  refine le_antisymm ((Cardinal.mk_subtype_le A).trans_eq Cardinal.mk_real) ?_
  by_contra hAlt
  push Not at hAlt
  have hcov : U ⊆ A ∪ ⋃ a : ↑A, (U ∩ ((fun s => s - a.1) '' S)) := by
    intro u hu
    by_cases huA : u ∈ A
    · exact Or.inl huA
    · right
      have hex : ∃ a ∈ A, u + a ∈ S := by
        by_contra hnone
        push Not at hnone
        have hins : insert u A ∈ ℱ := by
          refine ⟨Set.insert_subset hu hAmax.1.1, ?_⟩
          intro x hx y hy
          rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
          · exact hU_dbl _ hu
          · exact hnone y hyA
          · rw [add_comm]; exact hnone x hxA
          · exact hAmax.1.2 x hxA y hyA
        have hsub : insert u A ⊆ A := hAmax.2 hins (Set.subset_insert u A)
        exact huA (hsub (Set.mem_insert u A))
      rcases hex with ⟨a, haA, huaS⟩
      refine Set.mem_iUnion.mpr ⟨⟨a, haA⟩, hu, u + a, huaS, by ring⟩
  have hfib : ∀ a : ↑A, Cardinal.mk ↑(U ∩ ((fun s => s - a.1) '' S)) ≤ κ := by
    intro a
    have hca_ne : c + a.1 ≠ 0 := hU_ne a.1 (hAmax.1.1 a.2)
    let f : ↑(U ∩ ((fun s => s - a.1) '' S)) → ↑(S ∩ ((fun y => (c + a.1) - y) '' S)) :=
      fun u => ⟨c - u.1, by
        rcases u.2 with ⟨huU, hw⟩
        rcases huU.1 with ⟨s, hsS', hcs⟩
        rcases hw with ⟨w, hwS, hwa⟩
        dsimp only at hcs hwa
        refine ⟨?_, w, hwS, ?_⟩
        · have heq : c - u.1 = s := by linarith
          rw [heq]
          exact hS'_sub hsS'
        · show (c + a.1) - w = c - u.1
          linarith⟩
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ h
      have hval : c - u₁.1 = c - u₂.1 := congrArg Subtype.val h
      exact Subtype.ext (by linarith)
    exact (Cardinal.mk_le_of_injective hf_inj).trans (hbdd (c + a.1) hca_ne)
  have hsum_le : Cardinal.mk ↑(⋃ a : ↑A, (U ∩ ((fun s => s - a.1) '' S))) ≤ Cardinal.mk ↑A * κ := by
    calc Cardinal.mk ↑(⋃ a : ↑A, (U ∩ ((fun s => s - a.1) '' S)))
      _ ≤ Cardinal.sum (fun a : ↑A => Cardinal.mk ↑(U ∩ ((fun s => s - a.1) '' S))) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ↑A => κ) := Cardinal.sum_le_sum _ _ hfib
      _ = Cardinal.mk ↑A * κ := by simp only [Cardinal.sum_const, Cardinal.lift_id]
  have hU_lt : Cardinal.mk ↑U < Cardinal.continuum := by
    calc Cardinal.mk ↑U
      _ ≤ Cardinal.mk ↑(A ∪ ⋃ a : ↑A, (U ∩ ((fun s => s - a.1) '' S))) :=
          Cardinal.mk_le_mk_of_subset hcov
      _ ≤ Cardinal.mk ↑A + Cardinal.mk ↑(⋃ a : ↑A, (U ∩ ((fun s => s - a.1) '' S))) :=
          Cardinal.mk_union_le _ _
      _ ≤ Cardinal.mk ↑A + Cardinal.mk ↑A * κ := add_le_add le_rfl hsum_le
      _ < Cardinal.continuum :=
          Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hAlt
            (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hAlt hκ)
  exact ne_of_lt hU_lt hU_card

def c10_ResidualCore (M : Set ℝ) : Prop :=
  c9_ResidualCore M ∧
  (∀ c : ℝ, Cardinal.mk ↑{x : ℝ | x ∉ M ∧ x + c ∈ M ∧ c - x ∈ M} < Cardinal.continuum) ∧
  (∀ c ∈ M, Cardinal.mk ↑(M ∩ ((fun y => 2 * c - y) '' M)) < Cardinal.continuum) ∧
  (∀ κ : Cardinal, κ < Cardinal.continuum →
    ∃ t : ℝ, t ≠ 0 ∧ κ < Cardinal.mk ↑(M ∩ ((fun y => t - y) '' M)))

lemma c10_max_sumfree_to_c4_or_closure {M : Set ℝ}
    (hM : ∀ a ∈ M, ∀ b ∈ M, a + b ∉ M)
    (hMmax : ∀ x ∉ M, x = 0 ∨ 2 * x ∈ M ∨ (∃ a ∈ M, ∃ b ∈ M, x = a + b) ∨ ∃ a ∈ M, ∃ b ∈ M, x = a - b) :
    c4_ResidualCore M ∨
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M := by
  by_cases hcl : ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M
  · exact Or.inr hcl
  left
  have hlt_of_ne : ∀ (T : Set ℝ), (Cardinal.mk ↑T = Cardinal.continuum → False) →
      Cardinal.mk ↑T < Cardinal.continuum := fun T hne =>
    lt_of_le_of_ne ((Cardinal.mk_subtype_le T).trans_eq Cardinal.mk_real) hne
  have hc2 : c2_ResidualCore M := by
    refine ⟨hM, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hspan
      exact hcl (c2_lt_continuum_q_span_closure hM hspan)
    · intro a b hab hI
      exact hcl (c2_interval_compl_bdd_above_closure hM hab hI)
    · intro K hK
      exact hlt_of_ne K (fun hKc => hcl (c2_zorn_extract_red_clique_closure hM hKc hK))
    · intro d
      exact hlt_of_ne _ (fun hc => hcl (c4_diff_fiber_closure hM (c := d / 2) hc))
    · intro K _hKM hKmid
      refine hlt_of_ne K (fun hKc => ?_)
      let K' : Set ℝ := (fun x : ℝ => x / 2) '' K
      have hinj : Function.Injective (fun x : ℝ => x / 2) := fun x y h => by linarith
      have hK'c : Cardinal.mk ↑K' = Cardinal.continuum := by
        rw [Cardinal.mk_image_eq hinj, hKc]
      refine hcl (c2_zorn_extract_red_clique_closure hM hK'c ?_)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
      have heq : x / 2 + y / 2 = (x + y) / 2 := by ring
      rw [heq]
      exact hKmid x hx y hy
  have hc3 : c3_ResidualCore M := by
    refine ⟨hc2, ?_, ?_, ?_⟩
    · intro K hKc c
      by_contra hnone
      exact hcl (c3_coset_avoid_closure hM hKc (fun k hk hmem => hnone ⟨k, hk, hmem⟩))
    · intro K hKc c
      refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_real) ?_
      by_contra hlt
      exact hcl (c3_basis_projection_sparse_coset_closure hM hKc (lt_of_not_ge hlt))
    · intro c
      exact hlt_of_ne _ (fun hc => hcl (c3_add_avoid_S_sym_fiber_closure hM hc))
  refine ⟨hc3, hMmax, ?_, ?_, ?_⟩
  · intro c
    exact hlt_of_ne _ (fun hc => hcl (c4_diff_fiber_closure hM hc))
  · intro f hf a b hab
    by_contra hnone
    exact hcl (c4_addhom_open_avoid_closure hM f hf hab (fun s hs hmem => hnone ⟨s, hs, hmem⟩))
  · intro B hBc
    by_contra hnone
    refine hcl (c2_zorn_extract_red_clique_closure hM hBc ?_)
    intro x hx y hy hne
    by_contra hnot
    exact hnone ⟨x, hx, y, hy, hne, hnot⟩

lemma c10_target_of_open_gap
    (h_gap : ∀ M : Set ℝ, c10_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  intro S hS
  rcases c4_exists_maximal_sumfree hS with ⟨M, hSM, hM, hMmax⟩
  suffices hMcl : ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M by
    rcases hMcl with ⟨A, hAM, hAc, hAsum⟩
    exact ⟨A, hAM.trans (Set.compl_subset_compl.mpr hSM), hAc,
      fun x hx y hy hxy => hAsum x hx y hy (hSM hxy)⟩
  by_cases hcl : ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M
  · exact hcl
  refine h_gap M ?_
  have hc4 : c4_ResidualCore M :=
    (c10_max_sumfree_to_c4_or_closure hM hMmax).resolve_right hcl
  have hc9 : c9_ResidualCore M := by
    refine ⟨hc4, ?_, ?_, ?_, ?_⟩
    · exact fun hmeas => hcl (c7_measurable_closure hM hmeas)
    · by_contra hne
      exact hcl (c7_finite_outer_measure_closure (lt_top_iff_ne_top.mpr hne))
    · exact fun hBP => hcl (c9_baire_property_closure hM hBP)
    · intro κ hκ
      by_contra hnone
      push Not at hnone
      exact hcl (c5_bdd_diff_fiber_closure hM ⟨κ, hκ, hnone⟩)
  refine ⟨hc9, ?_, ?_, ?_⟩
  · intro c
    exact lt_of_le_of_ne ((Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_real)
      (fun hcard => hcl (c10_sum_fiber_closure hM hcard))
  · intro c hc
    exact lt_of_le_of_ne ((Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_real)
      (fun hcard => hcl (c10_sum_fiber_mem_S_closure hM hc hcard))
  · intro κ hκ
    by_contra hnone
    push Not at hnone
    exact hcl (c10_bdd_sum_fiber_closure hM hκ hnone)

open scoped Pointwise in
lemma c10_target_sumset_of_open_gap
    (h_gap : ∀ M : Set ℝ, c10_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    True ↔ ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ A + A ⊆ Sᶜ := by
  constructor
  · intro _ S hS
    rcases c10_target_of_open_gap h_gap S hS with ⟨A, hAS, hAc, hAsum⟩
    refine ⟨A, hAS, hAc, ?_⟩
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact hAsum x hx y hy
  · intro _
    trivial

lemma c11_countable_q_indep_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    ∃ A ⊆ Sᶜ, A.Infinite ∧ LinearIndependent ℚ (Subtype.val : A → ℝ) ∧
      ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases c3_hamel_coloring_basis_dichotomy hS with ⟨B', _, hBli, hBcard, hBavoid, _⟩
  have hBinf : Infinite B' :=
    Cardinal.infinite_iff.mpr (by rw [hBcard]; exact Cardinal.aleph0_le_continuum)
  let e : ℕ ↪ B' := @Infinite.natEmbedding B' hBinf
  let b : ℕ → ℝ := fun n => (e n : ℝ)
  have hbli : LinearIndependent ℚ b := hBli.comp e e.injective
  have hbavoid : ∀ n, b n ∉ S ∧ 2 * b n ∉ S := fun n => hBavoid (e n) (e n).2
  rcases c10_ramsey_two_color (fun i j => b i + b j ∈ S) with ⟨f, hf, hred | hblue⟩
  · have hred_ne : ∀ p q, p ≠ q → b (f p) + b (f q) ∈ S := by
      intro p q hpq
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact hred p q hlt
      · rw [add_comm]
        exact hred q p hgt
    have htriple : ∀ n : ℕ, ∃ i j r : ℕ,
        3 * n ≤ i ∧ i < 3 * n + 3 ∧
        3 * n ≤ j ∧ j < 3 * n + 3 ∧
        3 * n ≤ r ∧ r < 3 * n + 3 ∧
        i ≠ j ∧ i ≠ r ∧ j ≠ r ∧
        2 * (b (f i) - b (f j)) ∉ S := by
      intro n
      rcases c1_exists_double_diff_not_mem hS
          (b (f (3 * n))) (b (f (3 * n + 1))) (b (f (3 * n + 2))) with h1 | h2 | h3
      · exact ⟨3 * n, 3 * n + 1, 3 * n + 2, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, h1⟩
      · exact ⟨3 * n + 1, 3 * n + 2, 3 * n, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, h2⟩
      · exact ⟨3 * n, 3 * n + 2, 3 * n + 1, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, h3⟩
    choose i j r hi1 hi2 hj1 hj2 _ _ hij hir hjr h2diff using htriple
    let d : ℕ → ℝ := fun n => b (f (i n)) - b (f (j n))
    have hi_div : ∀ n, i n / 3 = n := fun n => by
      have h1 := hi1 n; have h2 := hi2 n; omega
    have hj_div : ∀ n, j n / 3 = n := fun n => by
      have h1 := hj1 n; have h2 := hj2 n; omega
    have hbf : LinearIndependent ℚ (fun k => b (f k)) := hbli.comp f hf.injective
    have hdli : LinearIndependent ℚ d := by
      rw [linearIndependent_iff']
      intro s c hsum n0 hn0
      let U : Finset ℕ := s.biUnion (fun n => ({i n, j n} : Finset ℕ))
      let g : ℕ → ℚ := fun k =>
        if k = i (k / 3) then c (k / 3)
        else if k = j (k / 3) then -c (k / 3)
        else 0
      have hgi : ∀ n, g (i n) = c n := by
        intro n
        dsimp only [g]
        rw [hi_div n]
        simp only [↓reduceIte]
      have hgj : ∀ n, g (j n) = -c n := by
        intro n
        have hne : j n ≠ i n := (hij n).symm
        dsimp only [g]
        rw [hj_div n]
        simp only [hne, ↓reduceIte]
      have hdisj : Set.PairwiseDisjoint (↑s : Set ℕ) (fun n => ({i n, j n} : Finset ℕ)) := by
        intro m _ n _ hmn
        change Disjoint ({i m, j m} : Finset ℕ) ({i n, j n} : Finset ℕ)
        rw [Finset.disjoint_left]
        intro k hkm hkn
        have hkm' : k / 3 = m := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
          rcases hkm with rfl | rfl
          · exact hi_div m
          · exact hj_div m
        have hkn' : k / 3 = n := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkn
          rcases hkn with rfl | rfl
          · exact hi_div n
          · exact hj_div n
        exact hmn (hkm'.symm.trans hkn')
      have hUsum : ∑ k ∈ U, g k • b (f k) = 0 := by
        rw [Finset.sum_biUnion hdisj]
        have hterm : ∀ n ∈ s, ∑ k ∈ ({i n, j n} : Finset ℕ), g k • b (f k) = c n • d n := by
          intro n _
          rw [Finset.sum_pair (hij n), hgi n, hgj n, neg_smul, ← sub_eq_add_neg, ← smul_sub]
        rw [Finset.sum_congr rfl hterm]
        exact hsum
      have hmem : i n0 ∈ U := by
        rw [Finset.mem_biUnion]
        exact ⟨n0, hn0, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or]⟩
      have hzero := linearIndependent_iff'.mp hbf U g hUsum (i n0) hmem
      rw [hgi n0] at hzero
      exact hzero
    have hdinj : Function.Injective d := hdli.injective
    refine ⟨Set.range d, ?_, Set.infinite_range_of_injective hdinj, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      have hir' : b (f (i n)) + b (f (r n)) ∈ S := hred_ne _ _ (hir n)
      have hjr' : b (f (j n)) + b (f (r n)) ∈ S := hred_ne _ _ (hjr n)
      have heq : d n = (b (f (i n)) + b (f (r n))) - (b (f (j n)) + b (f (r n))) := by
        dsimp [d]; ring
      rw [Set.mem_compl_iff, heq]
      exact c1_sub_not_mem hS _ hir' _ hjr'
    · let eqv := Equiv.ofInjective d hdinj
      have hcomp : (Subtype.val : Set.range d → ℝ) = d ∘ eqv.symm := by
        funext x
        exact (congrArg Subtype.val (eqv.apply_symm_apply x)).symm
      rw [hcomp]
      exact hdli.comp eqv.symm eqv.symm.injective
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      by_cases hmn : m = n
      · subst hmn
        have heq : d m + d m = 2 * (b (f (i m)) - b (f (j m))) := by
          dsimp [d]; ring
        rw [heq]
        exact h2diff m
      · have hi_ne : i m ≠ i n := by
          intro heq
          exact hmn ((hi_div m).symm.trans ((congrArg (· / 3) heq).trans (hi_div n)))
        have hj_ne : j m ≠ j n := by
          intro heq
          exact hmn ((hj_div m).symm.trans ((congrArg (· / 3) heq).trans (hj_div n)))
        have hii : b (f (i m)) + b (f (i n)) ∈ S := hred_ne _ _ hi_ne
        have hjj : b (f (j m)) + b (f (j n)) ∈ S := hred_ne _ _ hj_ne
        have heq : d m + d n = (b (f (i m)) + b (f (i n))) - (b (f (j m)) + b (f (j n))) := by
          dsimp [d]; ring
        rw [heq]
        exact c1_sub_not_mem hS _ hii _ hjj
  · let g : ℕ → ℝ := fun n => b (f n)
    have hgli : LinearIndependent ℚ g := hbli.comp f hf.injective
    have hginj : Function.Injective g := hgli.injective
    refine ⟨Set.range g, ?_, Set.infinite_range_of_injective hginj, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (hbavoid (f n)).1
    · let eqv := Equiv.ofInjective g hginj
      have hcomp : (Subtype.val : Set.range g → ℝ) = g ∘ eqv.symm := by
        funext x
        exact (congrArg Subtype.val (eqv.apply_symm_apply x)).symm
      rw [hcomp]
      exact hgli.comp eqv.symm eqv.symm.injective
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact hblue m n hlt
      · have heq : g m + g m = 2 * b (f m) := by dsimp [g]; ring
        rw [heq]
        exact (hbavoid (f m)).2
      · rw [add_comm]
        exact hblue n m hgt

lemma c11_unconditional_countable_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    ∃ A ⊆ Sᶜ, A.Infinite ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases c11_countable_q_indep_closure hS with ⟨A, hAS, hAinf, _, hAsum⟩
  exact ⟨A, hAS, hAinf, hAsum⟩

lemma c11_baire_core_closure {S B : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hBS : B ⊆ S)
    (hBP : ∃ U : Set ℝ, IsOpen U ∧ (symmDiff B U)ᶜ ∈ residual ℝ)
    (hBnm : Bᶜ ∉ residual ℝ) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases hBP with ⟨U, hUo, hsym⟩
  have hUne : U.Nonempty := by
    by_contra hUe
    rw [Set.not_nonempty_iff_eq_empty] at hUe
    subst hUe
    have heq : symmDiff B (∅ : Set ℝ) = B := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_empty_iff_false, not_false_eq_true, and_true,
        false_and, or_false]
    rw [heq] at hsym
    exact hBnm hsym
  rcases hUne with ⟨x0, hx0⟩
  rcases Metric.isOpen_iff.mp hUo x0 hx0 with ⟨ε, hεpos, hball⟩
  rcases c8_residual_exists_dense_open_seq hsym with ⟨W, hWo, hWd, hWsub⟩
  have hIoo_sub : Set.Ioo (x0 - ε) (x0 + ε) ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hIoo_avoid : ∀ t ∈ Set.Ioo (-ε) ε, t ∉ S := by
    intro t ht
    let V : Set ℝ :=
      Set.Ioo (x0 - ε) (x0 + ε) ∩ ((fun x : ℝ => x + (-t)) ⁻¹' Set.Ioo (x0 - ε) (x0 + ε))
    have hVo : IsOpen V :=
      isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_add_const (-t)))
    have hVne : V.Nonempty := by
      refine ⟨x0 + t / 2, ?_, ?_⟩
      · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    let W' : ℕ → Set ℝ := fun n => W n ∩ ((fun x : ℝ => x + (-t)) ⁻¹' W n)
    have hW'o : ∀ n, IsOpen (W' n) := fun n =>
      (hWo n).inter ((hWo n).preimage (continuous_add_const (-t)))
    have hW'd : ∀ n, Dense (W' n) := by
      intro n
      have hshift_d : Dense ((fun x : ℝ => x + (-t)) ⁻¹' W n) := by
        rw [Metric.dense_iff]
        intro x r hr
        rcases (Metric.dense_iff.mp (hWd n)) (x - t) r hr with ⟨z, hzdist, hzW⟩
        refine ⟨z + t, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq] at hzdist ⊢
          have heq : z + t - x = z - (x - t) := by ring
          rw [heq]
          exact hzdist
        · show z + t + (-t) ∈ W n
          have heq : z + t + (-t) = z := by ring
          rw [heq]
          exact hzW
      exact (hWd n).inter_of_isOpen_left hshift_d (hWo n)
    have hdense : Dense (⋂ n, W' n) := dense_iInter_of_isOpen hW'o hW'd
    rcases hdense.inter_open_nonempty V hVo hVne with ⟨y, hyV, hyW'⟩
    have hyW : y ∈ ⋂ n, W n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hyW' n).1
    have hytW : y + (-t) ∈ ⋂ n, W n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hyW' n).2
    have hyNotSym : y ∉ symmDiff B U := hWsub hyW
    have hytNotSym : y + (-t) ∉ symmDiff B U := hWsub hytW
    have hyU : y ∈ U := hIoo_sub hyV.1
    have hytU : y + (-t) ∈ U := hIoo_sub hyV.2
    have hyB : y ∈ B := by
      by_contra hyB'
      exact hyNotSym (Or.inr ⟨hyU, hyB'⟩)
    have hytB : y + (-t) ∈ B := by
      by_contra hytB'
      exact hytNotSym (Or.inr ⟨hytU, hytB'⟩)
    have ht_eq : t = y - (y + (-t)) := by ring
    rw [ht_eq]
    exact c1_sub_not_mem hS y (hBS hyB) (y + (-t)) (hBS hytB)
  refine ⟨Set.Ioo (-(ε / 2)) (ε / 2), ?_, Cardinal.mk_Ioo_real (by linarith), ?_⟩
  · intro x hx
    exact hIoo_avoid x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx y hy
    exact hIoo_avoid (x + y) ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma c12_subgroup_coset_closure {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (H : AddSubgroup ℝ) (hH : Cardinal.mk ↑(H : Set ℝ) = Cardinal.continuum)
    {s0 : ℝ} (hcoset : (fun h => s0 + h) '' (H : Set ℝ) ⊆ S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have hs0 : s0 ∈ S := by
    have h0 : s0 + 0 ∈ (fun h => s0 + h) '' (H : Set ℝ) := ⟨0, H.zero_mem, rfl⟩
    simpa only [add_zero] using hcoset h0
  have hHsub : (H : Set ℝ) ⊆ Sᶜ := by
    intro h hh hhS
    exact hS s0 hs0 h hhS (hcoset ⟨h, hh, rfl⟩)
  refine ⟨(H : Set ℝ), hHsub, hH, ?_⟩
  intro x hx y hy
  exact hHsub (H.add_mem hx hy)

lemma c12_addhom_surj_pullback {S : Set ℝ} (f : ℝ →+ ℝ) (hf : Function.Surjective f)
    (hImg : ∃ A' ⊆ (f '' S)ᶜ, Cardinal.mk ↑A' = Cardinal.continuum ∧
      ∀ u ∈ A', ∀ v ∈ A', u + v ∉ f '' S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases hImg with ⟨A', hA'sub, hA'card, hA'sum⟩
  refine ⟨f ⁻¹' A', ?_, ?_, ?_⟩
  · intro x hx hxS
    exact hA'sub hx ⟨x, hxS, rfl⟩
  · apply le_antisymm
    · calc
        Cardinal.mk ↑(f ⁻¹' A') ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le _
        _ = Cardinal.continuum := Cardinal.mk_real
    · rw [← hA'card]
      refine Cardinal.mk_le_of_surjective (f := fun x : ↑(f ⁻¹' A') => (⟨f x.1, x.2⟩ : ↑A')) ?_
      intro ⟨y, hy⟩
      rcases hf y with ⟨x, rfl⟩
      exact ⟨⟨x, hy⟩, rfl⟩
  · intro x hx y hy hxy
    exact hA'sum (f x) hx (f y) hy ⟨x + y, hxy, map_add f x y⟩

lemma c12_q_subspace_sparse_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (V : Submodule ℚ ℝ)
    (hV : Cardinal.mk ↑(V : Set ℝ) = Cardinal.continuum)
    (hVS : Cardinal.mk ↑((V : Set ℝ) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let T : Set ℝ := (V : Set ℝ) ∩ S
  let W : Submodule ℚ ℝ := Submodule.span ℚ T
  have hWcard : Cardinal.mk ↑(W : Set ℝ) < Cardinal.continuum :=
    c1_mk_span_lt_continuum hVS
  have hWV : W ≤ V := Submodule.span_le.mpr Set.inter_subset_left
  let W' : Submodule ℚ V := W.comap V.subtype
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl W'
  let U : Submodule ℚ ℝ := U'.map V.subtype
  have hUV : U ≤ V := by
    intro x hx
    rcases hx with ⟨v, _, rfl⟩
    exact v.2
  have hUW_disj : Disjoint U W := by
    rw [Submodule.disjoint_def]
    intro x hxU hxW
    rcases hxU with ⟨v, hvU', rfl⟩
    have hvW' : v ∈ W' := hxW
    have hv0 : v = 0 := Submodule.disjoint_def.mp hU'.disjoint v hvW' hvU'
    exact congrArg Subtype.val hv0
  have hU_sub_Sc : (U : Set ℝ) ⊆ Sᶜ := by
    intro x hxU hxS
    have hxT : x ∈ T := ⟨hUV hxU, hxS⟩
    have hxW : x ∈ W := Submodule.subset_span hxT
    have hx0 : x = 0 := Submodule.disjoint_def.mp hUW_disj x hxU hxW
    subst hx0
    exact c1_zero_not_mem hS hxS
  have hUcard : Cardinal.mk ↑(U : Set ℝ) = Cardinal.continuum := by
    apply le_antisymm
    · calc
        Cardinal.mk ↑(U : Set ℝ) ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le _
        _ = Cardinal.continuum := Cardinal.mk_real
    · by_contra hlt
      push Not at hlt
      have hsurj : Function.Surjective (fun p : ↑(U : Set ℝ) × ↑(W : Set ℝ) =>
          (⟨p.1.1 + p.2.1, V.add_mem (hUV p.1.2) (hWV p.2.2)⟩ : ↑(V : Set ℝ))) := by
        intro v
        have hv : v ∈ (⊤ : Submodule ℚ V) := trivial
        rw [← hU'.codisjoint.eq_top, Submodule.mem_sup] at hv
        rcases hv with ⟨w, hw, u, hu, hwu⟩
        refine ⟨(⟨u.1, ⟨u, hu, rfl⟩⟩, ⟨w.1, hw⟩), ?_⟩
        ext
        have hsum : w.1 + u.1 = v.1 := congrArg Subtype.val hwu
        linarith
      have hVle : Cardinal.mk ↑(V : Set ℝ) ≤ Cardinal.mk (↑(U : Set ℝ) × ↑(W : Set ℝ)) :=
        Cardinal.mk_le_of_surjective hsurj
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id] at hVle
      have hprod_lt : Cardinal.mk ↑(U : Set ℝ) * Cardinal.mk ↑(W : Set ℝ) < Cardinal.continuum :=
        Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hlt hWcard
      rw [hV] at hVle
      exact not_lt_of_ge hVle hprod_lt
  refine ⟨(U : Set ℝ), hU_sub_Sc, hUcard, ?_⟩
  intro x hx y hy
  exact hU_sub_Sc (U.add_mem hx hy)

lemma c12_bohr_avoid_closure {S : Set ℝ} {n : ℕ}
    (f : Fin n → (ℝ →+ ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ x : ℝ, (∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε) → x ∉ S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let m : ℕ := Nat.floor (2 / ε) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt : 2 / ε < (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 / ε)
  have h_inv_m : (1 : ℝ) / (m : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
    linarith
  let Φ : ℝ → (Fin n → Fin m) := fun x i =>
    ⟨Nat.floor ((m : ℝ) * Int.fract (f i x)), by
      have hnn : 0 ≤ (m : ℝ) * Int.fract (f i x) :=
        mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg _)
      have hlt : (m : ℝ) * Int.fract (f i x) < (m : ℝ) := by
        calc
          (m : ℝ) * Int.fract (f i x) < (m : ℝ) * 1 :=
            mul_lt_mul_of_pos_left (Int.fract_lt_one _) hm_pos
          _ = (m : ℝ) := mul_one _
      exact (Nat.floor_lt hnn).mpr hlt⟩
  have hex_fiber : ∃ c : Fin n → Fin m, Cardinal.mk ↑(Φ ⁻¹' {c}) = Cardinal.continuum := by
    by_contra hnone
    push Not at hnone
    have hlt_all : ∀ c : Fin n → Fin m, Cardinal.mk ↑(Φ ⁻¹' {c}) < Cardinal.continuum := by
      intro c
      have hle : Cardinal.mk ↑(Φ ⁻¹' {c}) ≤ Cardinal.continuum :=
        (Cardinal.mk_subtype_le _).trans Cardinal.mk_real.le
      exact lt_of_le_of_ne hle (hnone c)
    have hunion_lt : ∀ s : Finset (Fin n → Fin m),
        Cardinal.mk ↑(⋃ c ∈ s, Φ ⁻¹' {c}) < Cardinal.continuum := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : Cardinal.mk ↑(⋃ c ∈ (∅ : Finset (Fin n → Fin m)), Φ ⁻¹' {c}) = 0 := by
          rw [Cardinal.mk_eq_zero_iff]
          refine ⟨fun ⟨_, hx⟩ => ?_⟩
          simp only [Set.mem_iUnion] at hx
          rcases hx with ⟨c, hc, _⟩
          exact Finset.notMem_empty c hc
        rw [h0]
        exact Cardinal.aleph0_pos.trans_le Cardinal.aleph0_le_continuum
      | @insert c s hc ih =>
        have hset : (⋃ d ∈ insert c s, Φ ⁻¹' {d}) = (Φ ⁻¹' {c}) ∪ (⋃ d ∈ s, Φ ⁻¹' {d}) := by
          ext x
          simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
          constructor
          · rintro ⟨d, rfl | hd, hxd⟩
            · exact Or.inl hxd
            · exact Or.inr ⟨d, hd, hxd⟩
          · rintro (hxc | ⟨d, hd, hxd⟩)
            · exact ⟨c, Or.inl rfl, hxc⟩
            · exact ⟨d, Or.inr hd, hxd⟩
        rw [hset]
        exact (Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum (hlt_all c) ih)
    have huniv : (⋃ c ∈ (Finset.univ : Finset (Fin n → Fin m)), Φ ⁻¹' {c}) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
        exists_prop, true_and, Set.mem_univ, iff_true]
      exact ⟨Φ x, rfl⟩
    have hlt_univ := hunion_lt Finset.univ
    rw [huniv, Cardinal.mk_univ, Cardinal.mk_real] at hlt_univ
    exact lt_irrefl _ hlt_univ
  rcases hex_fiber with ⟨c, hc_card⟩
  have hc_ne : (Φ ⁻¹' {c}).Nonempty := by
    by_contra hempty
    have h0 : Cardinal.mk ↑(Φ ⁻¹' {c}) = 0 := by
      rw [Cardinal.mk_eq_zero_iff]
      exact ⟨fun ⟨x, hx⟩ => hempty ⟨x, hx⟩⟩
    rw [h0] at hc_card
    exact (Cardinal.aleph0_pos.trans_le Cardinal.aleph0_le_continuum).ne hc_card
  rcases hc_ne with ⟨x0, hx0⟩
  let A : Set ℝ := {x : ℝ | ∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε / 2}
  have hA_sub_Sc : A ⊆ Sᶜ := by
    intro x hx
    apply hB x
    intro i
    rcases hx i with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have hA_sum : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
    intro x hx y hy
    apply hB (x + y)
    intro i
    rcases hx i with ⟨k1, hk1⟩
    rcases hy i with ⟨k2, hk2⟩
    refine ⟨k1 + k2, ?_⟩
    have heq : f i (x + y) - ((k1 + k2 : ℤ) : ℝ) = (f i x - (k1 : ℝ)) + (f i y - (k2 : ℝ)) := by
      rw [map_add, Int.cast_add]
      ring
    rw [heq]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hshift_sub : (fun x => x - x0) '' (Φ ⁻¹' {c}) ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩ i
    have hΦeq : (Φ x i).1 = (Φ x0 i).1 := by
      have hx' : Φ x = c := hx
      have hx0' : Φ x0 = c := hx0
      rw [hx', hx0']
    let q : ℕ := Nat.floor ((m : ℝ) * Int.fract (f i x))
    have hq_eq : Nat.floor ((m : ℝ) * Int.fract (f i x0)) = q := hΦeq.symm
    have h1 : (q : ℝ) ≤ (m : ℝ) * Int.fract (f i x) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg _))
    have h2 : (m : ℝ) * Int.fract (f i x) < (q : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h3 : (q : ℝ) ≤ (m : ℝ) * Int.fract (f i x0) := by
      rw [← hq_eq]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg _))
    have h4 : (m : ℝ) * Int.fract (f i x0) < (q : ℝ) + 1 := by
      rw [← hq_eq]
      exact Nat.lt_floor_add_one _
    have hdiff_abs : |(m : ℝ) * (Int.fract (f i x) - Int.fract (f i x0))| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hfract_lt : |Int.fract (f i x) - Int.fract (f i x0)| < ε / 2 := by
      have hmul : (m : ℝ) * |Int.fract (f i x) - Int.fract (f i x0)| < 1 := by
        simpa only [abs_mul, abs_of_pos hm_pos] using hdiff_abs
      have hdiv : |Int.fract (f i x) - Int.fract (f i x0)| < (1 : ℝ) / (m : ℝ) := by
        rw [lt_div_iff₀ hm_pos]
        linarith
      exact hdiv.trans h_inv_m
    refine ⟨⌊f i x⌋ - ⌊f i x0⌋, ?_⟩
    have heq : f i (x - x0) - (((⌊f i x⌋ - ⌊f i x0⌋ : ℤ) : ℝ)) =
        Int.fract (f i x) - Int.fract (f i x0) := by
      rw [map_sub, Int.cast_sub]
      have hfx := Int.floor_add_fract (f i x)
      have hfx0 := Int.floor_add_fract (f i x0)
      linarith
    rw [heq]
    exact hfract_lt
  have hAcard : Cardinal.mk ↑A = Cardinal.continuum := by
    apply le_antisymm
    · calc
        Cardinal.mk ↑A ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le _
        _ = Cardinal.continuum := Cardinal.mk_real
    · calc
        Cardinal.continuum = Cardinal.mk ↑(Φ ⁻¹' {c}) := hc_card.symm
        _ ≤ Cardinal.mk ↑A := by
          refine Cardinal.mk_le_of_injective
            (f := fun x : ↑(Φ ⁻¹' {c}) => (⟨x.1 - x0, hshift_sub ⟨x.1, x.2, rfl⟩⟩ : ↑A)) ?_
          intro x y hxy
          ext
          have hval : x.1 - x0 = y.1 - x0 := congrArg Subtype.val hxy
          linarith
  exact ⟨A, hA_sub_Sc, hAcard, hA_sum⟩

lemma c12_pos_inner_measure_closure {S K : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hKS : K ⊆ S)
    (hKm : MeasurableSet K) (hKpos : 0 < MeasureTheory.volume K) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have hex_n : ∃ n : ℕ, 0 < MeasureTheory.volume (K ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) := by
    by_contra hall
    push Not at hall
    have hzero : ∀ n : ℕ, MeasureTheory.volume (K ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) = 0 :=
      fun n => le_antisymm (hall n) zero_le
    have hcov : K ⊆ ⋃ n : ℕ, K ∩ Set.Icc (-(n : ℝ)) (n : ℝ) := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      have hxI : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := abs_le.mp hn
      exact Set.mem_iUnion.mpr ⟨n, hx, hxI⟩
    have hle : MeasureTheory.volume K ≤ 0 := by
      calc
        MeasureTheory.volume K ≤ MeasureTheory.volume (⋃ n : ℕ, K ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) :=
          MeasureTheory.measure_mono hcov
        _ ≤ ∑' n : ℕ, MeasureTheory.volume (K ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) :=
          MeasureTheory.measure_iUnion_le _
        _ = 0 := by simp only [hzero, tsum_zero]
    exact (not_le_of_gt hKpos) hle
  rcases hex_n with ⟨n, hK1pos⟩
  let I : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)
  let K1 : Set ℝ := K ∩ I
  let E : Set ℝ := I \ K1
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hK1_meas : MeasurableSet K1 := hKm.inter hI_meas
  have hI_fin : MeasureTheory.volume I < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hI_eq : I = E ∪ K1 := by
    ext x
    simp only [E, K1, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hEK1_disj : Disjoint E K1 :=
    Set.disjoint_left.mpr (fun _ hxE hxK1 => hxE.2 hxK1)
  have hI_vol : MeasureTheory.volume I = MeasureTheory.volume E + MeasureTheory.volume K1 := by
    conv_lhs => rw [hI_eq]
    exact MeasureTheory.measure_union hEK1_disj hK1_meas
  have hE_ne_top : MeasureTheory.volume E ≠ ⊤ :=
    ((MeasureTheory.measure_mono Set.sdiff_subset).trans_lt hI_fin).ne
  have hE_lt_I : MeasureTheory.volume E < MeasureTheory.volume I := by
    rw [hI_vol]
    exact ENNReal.lt_add_right hE_ne_top hK1pos.ne'
  obtain ⟨V, hEV, hVo, hV_lt⟩ := E.exists_isOpen_lt_of_lt (MeasureTheory.volume I) hE_lt_I
  let C : Set ℝ := I \ V
  have hC_compact : IsCompact C := isCompact_Icc.diff hVo
  have hC_meas : MeasurableSet C := hC_compact.isClosed.measurableSet
  have hC_sub_K1 : C ⊆ K1 := by
    intro x ⟨hxI, hxV⟩
    by_contra hxK1
    exact hxV (hEV ⟨hxI, hxK1⟩)
  have hC_sub_S : C ⊆ S := hC_sub_K1.trans (Set.inter_subset_left.trans hKS)
  have hC_pos : 0 < MeasureTheory.volume C := by
    by_contra hC0
    push Not at hC0
    have hCeq0 : MeasureTheory.volume C = 0 := le_antisymm hC0 zero_le
    have hI_sub : I ⊆ V ∪ C := by
      intro x hxI
      by_cases hxV : x ∈ V
      · exact Or.inl hxV
      · exact Or.inr ⟨hxI, hxV⟩
    have hle : MeasureTheory.volume I ≤ MeasureTheory.volume V := by
      calc
        MeasureTheory.volume I ≤ MeasureTheory.volume (V ∪ C) := MeasureTheory.measure_mono hI_sub
        _ ≤ MeasureTheory.volume V + MeasureTheory.volume C := MeasureTheory.measure_union_le V C
        _ = MeasureTheory.volume V := by rw [hCeq0, add_zero]
    exact (not_le_of_gt hV_lt) hle
  have hC_ne_top : MeasureTheory.volume C ≠ ⊤ :=
    ((MeasureTheory.measure_mono Set.sdiff_subset).trans_lt hI_fin).ne
  have hC_lt_2C : MeasureTheory.volume C < MeasureTheory.volume C + MeasureTheory.volume C :=
    ENNReal.lt_add_right hC_ne_top hC_pos.ne'
  obtain ⟨U, hCU, hUo, hU_lt⟩ :=
    C.exists_isOpen_lt_of_lt (MeasureTheory.volume C + MeasureTheory.volume C) hC_lt_2C
  have hball : ∀ x : ↑C, ∃ r : ℝ, 0 < r ∧ Metric.ball (x : ℝ) r ⊆ U :=
    fun x => Metric.isOpen_iff.mp hUo x.1 (hCU x.2)
  choose r hr_pos hr_sub using hball
  have hcov_U : C ⊆ ⋃ x : ↑C, Metric.ball (x : ℝ) (r x / 2) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    exact Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))
  obtain ⟨F, hFcov⟩ := hC_compact.elim_finite_subcover
    (fun x : ↑C => Metric.ball (x : ℝ) (r x / 2))
    (fun _ => Metric.isOpen_ball) hcov_U
  have hC_ne : C.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, MeasureTheory.measure_empty] at hC_pos
    exact lt_irrefl _ hC_pos
  have hFne : F.Nonempty := by
    rcases hC_ne with ⟨y0, hy0⟩
    have hyF := hFcov hy0
    simp only [Set.mem_iUnion] at hyF
    rcases hyF with ⟨x, hxF, _⟩
    exact ⟨x, hxF⟩
  let ε : ℝ := F.inf' hFne (fun x => r x / 2)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro x _
    exact half_pos (hr_pos x)
  have htube : ∀ y ∈ C, ∀ t : ℝ, |t| < ε → y + t ∈ U := by
    intro y hy t ht
    have hyF := hFcov hy
    simp only [Set.mem_iUnion] at hyF
    rcases hyF with ⟨x, hxF, hyx⟩
    have hε_le : ε ≤ r x / 2 := Finset.inf'_le (fun z => r z / 2) hxF
    have hdist : |y - x.1| < r x / 2 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hyx
    apply hr_sub x
    rw [Metric.mem_ball, Real.dist_eq]
    have htri : |(y + t) - x.1| ≤ |y - x.1| + |t| := by
      have heq : (y + t) - x.1 = (y - x.1) + t := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  have havoid : ∀ t : ℝ, |t| < ε → t ∉ S := by
    intro t ht
    let Ct : Set ℝ := (fun y => y + (-t)) ⁻¹' C
    have hCt_meas : MeasurableSet Ct := hC_meas.preimage (measurable_id.add_const (-t))
    have hCt_vol : MeasureTheory.volume Ct = MeasureTheory.volume C :=
      MeasureTheory.measure_preimage_add_right MeasureTheory.volume (-t) C
    have hCt_sub_U : Ct ⊆ U := by
      intro z hz
      have hzt : (z + (-t)) + t ∈ U := htube (z + (-t)) hz t ht
      have heq : (z + (-t)) + t = z := by ring
      rwa [heq] at hzt
    have hnon_disj : ¬ Disjoint C Ct := by
      intro hdisj
      have hunion_sub : C ∪ Ct ⊆ U := Set.union_subset hCU hCt_sub_U
      have hle : MeasureTheory.volume C + MeasureTheory.volume C ≤ MeasureTheory.volume U := by
        calc
          MeasureTheory.volume C + MeasureTheory.volume C
              = MeasureTheory.volume C + MeasureTheory.volume Ct := by rw [hCt_vol]
          _ = MeasureTheory.volume (C ∪ Ct) := (MeasureTheory.measure_union hdisj hCt_meas).symm
          _ ≤ MeasureTheory.volume U := MeasureTheory.measure_mono hunion_sub
      exact (not_le_of_gt hU_lt) hle
    rw [Set.not_disjoint_iff] at hnon_disj
    rcases hnon_disj with ⟨z, hzC, hzCt⟩
    have hsub := c1_sub_not_mem hS z (hC_sub_S hzC) (z + (-t)) (hC_sub_S hzCt)
    have heq : z - (z + (-t)) = t := by ring
    rwa [heq] at hsub
  let A : Set ℝ := Set.Ioo (-(ε / 2)) (ε / 2)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx
    apply havoid x
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · exact Cardinal.mk_Ioo_real (by linarith)
  · intro x hx y hy
    apply havoid (x + y)
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma c12_null_measurable_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hNm : MeasureTheory.NullMeasurableSet S MeasureTheory.volume) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases h0 : MeasureTheory.volume S = 0
  · exact c7_finite_outer_measure_closure (by rw [h0]; exact ENNReal.zero_lt_top)
  · have hSpos : 0 < MeasureTheory.volume S := pos_iff_ne_zero.mpr h0
    rcases hNm with ⟨B, hBm, hSB⟩
    let N : Set ℝ := MeasureTheory.toMeasurable MeasureTheory.volume (B \ S)
    have hNm_meas : MeasurableSet N := MeasureTheory.measurableSet_toMeasurable _ _
    have hBS_zero : MeasureTheory.volume (B \ S) = 0 :=
      (MeasureTheory.ae_eq_set.mp hSB).2
    have hN_zero : MeasureTheory.volume N = 0 := by
      rw [MeasureTheory.measure_toMeasurable]
      exact hBS_zero
    let K : Set ℝ := B \ N
    have hKS : K ⊆ S := by
      intro x ⟨hxB, hxN⟩
      by_contra hxS
      exact hxN (MeasureTheory.subset_toMeasurable _ _ ⟨hxB, hxS⟩)
    have hKm : MeasurableSet K := hBm.diff hNm_meas
    have hKpos : 0 < MeasureTheory.volume K := by
      have hB_eq : MeasureTheory.volume S = MeasureTheory.volume B :=
        MeasureTheory.measure_congr hSB
      have hB_sub : B ⊆ K ∪ N := by
        intro x hxB
        by_cases hxN : x ∈ N
        · exact Or.inr hxN
        · exact Or.inl ⟨hxB, hxN⟩
      have hB_le : MeasureTheory.volume B ≤ MeasureTheory.volume K := by
        calc
          MeasureTheory.volume B ≤ MeasureTheory.volume (K ∪ N) := MeasureTheory.measure_mono hB_sub
          _ ≤ MeasureTheory.volume K + MeasureTheory.volume N := MeasureTheory.measure_union_le K N
          _ = MeasureTheory.volume K := by rw [hN_zero, add_zero]
      rw [hB_eq] at hSpos
      exact hSpos.trans_le hB_le
    exact c12_pos_inner_measure_closure hS hKS hKm hKpos

lemma c12_addhom_surj_finite_measure_closure {S : Set ℝ} (f : ℝ →+ ℝ)
    (hf : Function.Surjective f) (hfin : MeasureTheory.volume (f '' S) < ⊤) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c12_addhom_surj_pullback f hf (c7_finite_outer_measure_closure hfin)

lemma c12_addhom_surj_meager_closure {S : Set ℝ} (f : ℝ →+ ℝ)
    (hf : Function.Surjective f) (hM : (f '' S)ᶜ ∈ residual ℝ) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c12_addhom_surj_pullback f hf (c9_meager_closure hM)

lemma c12_addequiv_sumfree {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (e : ℝ ≃+ ℝ) :
    ∀ a ∈ e '' S, ∀ b ∈ e '' S, a + b ∉ e '' S := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨c, hc, hce⟩
  have hcab : c = a + b := e.injective (by rw [hce, map_add])
  subst hcab
  exact hS a ha b hb hc

lemma c12_addequiv_null_measurable_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (e : ℝ ≃+ ℝ)
    (hNm : MeasureTheory.NullMeasurableSet (e '' S) MeasureTheory.volume) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c12_addhom_surj_pullback e.toAddMonoidHom e.surjective
    (c12_null_measurable_closure (c12_addequiv_sumfree hS e) hNm)

lemma c12_addequiv_pos_inner_measure_closure {S K : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (e : ℝ ≃+ ℝ) (hKS : K ⊆ e '' S)
    (hKm : MeasurableSet K) (hKpos : 0 < MeasureTheory.volume K) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c12_addhom_surj_pullback e.toAddMonoidHom e.surjective
    (c12_pos_inner_measure_closure (c12_addequiv_sumfree hS e) hKS hKm hKpos)

lemma c12_addequiv_baire_core_closure {S B : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (e : ℝ ≃+ ℝ) (hBS : B ⊆ e '' S)
    (hBP : ∃ U : Set ℝ, IsOpen U ∧ (symmDiff B U)ᶜ ∈ residual ℝ)
    (hBnm : Bᶜ ∉ residual ℝ) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c12_addhom_surj_pullback e.toAddMonoidHom e.surjective
    (c11_baire_core_closure (c12_addequiv_sumfree hS e) hBS hBP hBnm)

lemma c12_lt_continuum_unconditional {S : Set ℝ}
    (hSlt : Cardinal.mk ↑S < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let W : Submodule ℚ ℝ := Submodule.span ℚ S
  have hWcard : Cardinal.mk ↑(W : Set ℝ) < Cardinal.continuum :=
    c1_mk_span_lt_continuum hSlt
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  have hUcard : Cardinal.mk ↑(U : Set ℝ) = Cardinal.continuum := by
    apply le_antisymm
    · calc
        Cardinal.mk ↑(U : Set ℝ) ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le _
        _ = Cardinal.continuum := Cardinal.mk_real
    · by_contra hlt
      push Not at hlt
      have hsurj : Function.Surjective
          (fun p : ↑(U : Set ℝ) × ↑(W : Set ℝ) => p.1.1 + p.2.1) := by
        intro x
        have hx : x ∈ (⊤ : Submodule ℚ ℝ) := trivial
        rw [← hU.codisjoint.eq_top, Submodule.mem_sup] at hx
        rcases hx with ⟨w, hw, u, hu, hwu⟩
        refine ⟨(⟨u, hu⟩, ⟨w, hw⟩), ?_⟩
        linarith [hwu]
      have hRle : Cardinal.mk ℝ ≤ Cardinal.mk (↑(U : Set ℝ) × ↑(W : Set ℝ)) :=
        Cardinal.mk_le_of_surjective hsurj
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real] at hRle
      have hprod_lt : Cardinal.mk ↑(U : Set ℝ) * Cardinal.mk ↑(W : Set ℝ) < Cardinal.continuum :=
        Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hlt hWcard
      exact not_lt_of_ge hRle hprod_lt
  let A : Set ℝ := {x : ℝ | x ∈ (U : Set ℝ) ∧ 0 < x}
  have hA_sub_Sc : A ⊆ Sᶜ := by
    intro x hx hxS
    have hxW : x ∈ W := Submodule.subset_span hxS
    have hx0 : x = 0 := Submodule.disjoint_def.mp hU.disjoint x hxW hx.1
    linarith [hx.2, hx0]
  have hA_ne : A.Nonempty := by
    by_contra hAe
    have hU0 : ∀ x ∈ (U : Set ℝ), x = 0 := by
      intro x hxU
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · exfalso
        exact hAe ⟨-x, U.neg_mem hxU, by linarith⟩
      · rfl
      · exfalso
        exact hAe ⟨x, hxU, hpos⟩
    have hW_univ : (W : Set ℝ) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      have hx : x ∈ (⊤ : Submodule ℚ ℝ) := trivial
      rw [← hU.codisjoint.eq_top, Submodule.mem_sup] at hx
      rcases hx with ⟨w, hw, u, hu, hwu⟩
      have hu0 : u = 0 := hU0 u hu
      have hwx : w = x := by linarith [hu0, hwu]
      rw [← hwx]
      exact hw
    have hWeq : Cardinal.mk ↑(W : Set ℝ) = Cardinal.continuum := by
      rw [hW_univ, Cardinal.mk_univ, Cardinal.mk_real]
    rw [hWeq] at hWcard
    exact lt_irrefl _ hWcard
  rcases hA_ne with ⟨a0, ha0⟩
  have hAcard : Cardinal.mk ↑A = Cardinal.continuum := by
    apply le_antisymm
    · exact (Cardinal.mk_subtype_le _).trans Cardinal.mk_real.le
    · by_contra hlt
      push Not at hlt
      let Aneg : Set ℝ := (fun x => -x) '' A
      have hAneg_le : Cardinal.mk ↑Aneg ≤ Cardinal.mk ↑A := by
        refine Cardinal.mk_le_of_surjective
          (f := fun x : ↑A => (⟨-x.1, ⟨x.1, x.2, rfl⟩⟩ : ↑Aneg)) ?_
        rintro ⟨_, ⟨x, hx, rfl⟩⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      have hAneg_lt : Cardinal.mk ↑Aneg < Cardinal.continuum :=
        hAneg_le.trans_lt hlt
      have h0_le : Cardinal.mk ↑({(0 : ℝ)} : Set ℝ) ≤ Cardinal.mk ↑A := by
        refine Cardinal.mk_le_of_surjective
          (f := fun _ : ↑A => (⟨0, Set.mem_singleton (0 : ℝ)⟩ : ↑({(0 : ℝ)} : Set ℝ))) ?_
        rintro ⟨x, hx⟩
        have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
        exact ⟨⟨a0, ha0⟩, Subtype.ext hx0.symm⟩
      have h0_lt : Cardinal.mk ↑({(0 : ℝ)} : Set ℝ) < Cardinal.continuum :=
        h0_le.trans_lt hlt
      have hU_sub : (U : Set ℝ) ⊆ ({(0 : ℝ)} : Set ℝ) ∪ (A ∪ Aneg) := by
        intro x hxU
        rcases lt_trichotomy x 0 with hneg | rfl | hpos
        · exact Or.inr (Or.inr ⟨-x, ⟨U.neg_mem hxU, by linarith⟩, by ring⟩)
        · exact Or.inl (Set.mem_singleton (0 : ℝ))
        · exact Or.inr (Or.inl ⟨hxU, hpos⟩)
      have hU_le : Cardinal.mk ↑(U : Set ℝ) ≤
          Cardinal.mk ↑(({(0 : ℝ)} : Set ℝ) ∪ (A ∪ Aneg)) := by
        refine Cardinal.mk_le_of_injective
          (f := fun x : ↑(U : Set ℝ) =>
            (⟨x.1, hU_sub x.2⟩ : ↑(({(0 : ℝ)} : Set ℝ) ∪ (A ∪ Aneg)))) ?_
        intro x y hxy
        have hval : x.1 = y.1 :=
          congrArg (fun z : ↑(({(0 : ℝ)} : Set ℝ) ∪ (A ∪ Aneg)) => z.1) hxy
        exact Subtype.ext hval
      have hAA_lt : Cardinal.mk ↑(A ∪ Aneg) < Cardinal.continuum :=
        (Cardinal.mk_union_le A Aneg).trans_lt
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt hAneg_lt)
      have hU_lt : Cardinal.mk ↑(U : Set ℝ) < Cardinal.continuum :=
        (hU_le.trans (Cardinal.mk_union_le _ _)).trans_lt
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h0_lt hAA_lt)
      rw [hUcard] at hU_lt
      exact lt_irrefl _ hU_lt
  refine ⟨A, hA_sub_Sc, hAcard, ?_⟩
  intro x hx y hy
  exact hA_sub_Sc ⟨U.add_mem hx.1 hy.1, add_pos hx.2 hy.2⟩

def c12_ResidualCore (M : Set ℝ) : Prop :=
  c10_ResidualCore M ∧
    ¬ MeasureTheory.NullMeasurableSet M MeasureTheory.volume ∧
    (∀ K ⊆ M, MeasurableSet K → MeasureTheory.volume K = 0) ∧
    (∀ B ⊆ M, (∃ U : Set ℝ, IsOpen U ∧ (symmDiff B U)ᶜ ∈ residual ℝ) → Bᶜ ∈ residual ℝ) ∧
    (∀ (n : ℕ) (f : Fin n → (ℝ →+ ℝ)) (ε : ℝ), 0 < ε →
      ∃ x ∈ M, ∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε) ∧
    (∀ V : Submodule ℚ ℝ, Cardinal.mk ↑(V : Set ℝ) = Cardinal.continuum →
      Cardinal.mk ↑((V : Set ℝ) ∩ M) = Cardinal.continuum) ∧
    (∀ H : AddSubgroup ℝ, Cardinal.mk ↑(H : Set ℝ) = Cardinal.continuum →
      ∀ s0 : ℝ, ¬ ((fun h => s0 + h) '' (H : Set ℝ) ⊆ M)) ∧
    (∀ f : ℝ →+ ℝ, Function.Surjective f →
      MeasureTheory.volume (f '' M) = ⊤ ∧ (f '' M)ᶜ ∉ residual ℝ) ∧
    (∀ e : ℝ ≃+ ℝ,
      ¬ MeasureTheory.NullMeasurableSet (e '' M) MeasureTheory.volume ∧
      (∀ K ⊆ e '' M, MeasurableSet K → MeasureTheory.volume K = 0) ∧
      (∀ B ⊆ e '' M, (∃ U : Set ℝ, IsOpen U ∧ (symmDiff B U)ᶜ ∈ residual ℝ) → Bᶜ ∈ residual ℝ))

lemma c12_residual10_sumfree {M : Set ℝ} (hM : c10_ResidualCore M) :
    ∀ a ∈ M, ∀ b ∈ M, a + b ∉ M :=
  hM.1.1.1.1.1

lemma c12_residual10_to_c12_or_closure {M : Set ℝ} (hM10 : c10_ResidualCore M) :
    c12_ResidualCore M ∨
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M := by
  have hMsf : ∀ a ∈ M, ∀ b ∈ M, a + b ∉ M := c12_residual10_sumfree hM10
  by_cases hNm : MeasureTheory.NullMeasurableSet M MeasureTheory.volume
  · exact Or.inr (c12_null_measurable_closure hMsf hNm)
  by_cases hInner : ∃ K ⊆ M, MeasurableSet K ∧ 0 < MeasureTheory.volume K
  · rcases hInner with ⟨K, hKM, hKm, hKpos⟩
    exact Or.inr (c12_pos_inner_measure_closure hMsf hKM hKm hKpos)
  by_cases hBaire : ∃ B ⊆ M,
      (∃ U : Set ℝ, IsOpen U ∧ (symmDiff B U)ᶜ ∈ residual ℝ) ∧ Bᶜ ∉ residual ℝ
  · rcases hBaire with ⟨B, hBM, hBP, hBnm⟩
    exact Or.inr (c11_baire_core_closure hMsf hBM hBP hBnm)
  by_cases hBohr : ∃ (n : ℕ) (f : Fin n → (ℝ →+ ℝ)) (ε : ℝ), 0 < ε ∧
      ∀ x : ℝ, (∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε) → x ∉ M
  · rcases hBohr with ⟨n, f, ε, hε, hB⟩
    exact Or.inr (c12_bohr_avoid_closure f hε hB)
  by_cases hSub : ∃ V : Submodule ℚ ℝ, Cardinal.mk ↑(V : Set ℝ) = Cardinal.continuum ∧
      Cardinal.mk ↑((V : Set ℝ) ∩ M) < Cardinal.continuum
  · rcases hSub with ⟨V, hV, hVM⟩
    exact Or.inr (c12_q_subspace_sparse_closure hMsf V hV hVM)
  by_cases hCoset : ∃ (H : AddSubgroup ℝ) (s0 : ℝ),
      Cardinal.mk ↑(H : Set ℝ) = Cardinal.continuum ∧ (fun h => s0 + h) '' (H : Set ℝ) ⊆ M
  · rcases hCoset with ⟨H, s0, hH, hcos⟩
    exact Or.inr (c12_subgroup_coset_closure hMsf H hH hcos)
  by_cases hHomFin : ∃ f : ℝ →+ ℝ, Function.Surjective f ∧ MeasureTheory.volume (f '' M) < ⊤
  · rcases hHomFin with ⟨f, hf, hfin⟩
    exact Or.inr (c12_addhom_surj_finite_measure_closure f hf hfin)
  by_cases hHomMeag : ∃ f : ℝ →+ ℝ, Function.Surjective f ∧ (f '' M)ᶜ ∈ residual ℝ
  · rcases hHomMeag with ⟨f, hf, hmeag⟩
    exact Or.inr (c12_addhom_surj_meager_closure f hf hmeag)
  by_cases hEqNm : ∃ e : ℝ ≃+ ℝ, MeasureTheory.NullMeasurableSet (e '' M) MeasureTheory.volume
  · rcases hEqNm with ⟨e, heNm⟩
    exact Or.inr (c12_addequiv_null_measurable_closure hMsf e heNm)
  by_cases hEqInner : ∃ (e : ℝ ≃+ ℝ) (K : Set ℝ),
      K ⊆ e '' M ∧ MeasurableSet K ∧ 0 < MeasureTheory.volume K
  · rcases hEqInner with ⟨e, K, hKeM, hKm, hKpos⟩
    exact Or.inr (c12_addequiv_pos_inner_measure_closure hMsf e hKeM hKm hKpos)
  by_cases hEqBaire : ∃ (e : ℝ ≃+ ℝ) (B : Set ℝ),
      B ⊆ e '' M ∧ (∃ U : Set ℝ, IsOpen U ∧ (symmDiff B U)ᶜ ∈ residual ℝ) ∧ Bᶜ ∉ residual ℝ
  · rcases hEqBaire with ⟨e, B, hBeM, hBP, hBnm⟩
    exact Or.inr (c12_addequiv_baire_core_closure hMsf e hBeM hBP hBnm)
  refine Or.inl ⟨hM10, hNm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hKM hKm
    by_contra hne
    exact hInner ⟨K, hKM, hKm, pos_iff_ne_zero.mpr hne⟩
  · intro B hBM hBP
    by_contra hnm
    exact hBaire ⟨B, hBM, hBP, hnm⟩
  · intro n f ε hε
    by_contra hall
    push Not at hall
    exact hBohr ⟨n, f, ε, hε, fun x hx hxM => by
      rcases hall x hxM with ⟨i, hi⟩
      rcases hx i with ⟨k, hk⟩
      exact not_lt_of_ge (hi k) hk⟩
  · intro V hV
    apply le_antisymm
    · calc
        Cardinal.mk ↑((V : Set ℝ) ∩ M) ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le _
        _ = Cardinal.continuum := Cardinal.mk_real
    · by_contra hlt
      push Not at hlt
      exact hSub ⟨V, hV, hlt⟩
  · intro H hH s0 hcos
    exact hCoset ⟨H, s0, hH, hcos⟩
  · intro f hf
    refine ⟨?_, ?_⟩
    · by_contra hne
      exact hHomFin ⟨f, hf, lt_top_iff_ne_top.mpr hne⟩
    · intro hmeag
      exact hHomMeag ⟨f, hf, hmeag⟩
  · intro e
    refine ⟨?_, ?_, ?_⟩
    · intro heNm
      exact hEqNm ⟨e, heNm⟩
    · intro K hKeM hKm
      by_contra hne
      exact hEqInner ⟨e, K, hKeM, hKm, pos_iff_ne_zero.mpr hne⟩
    · intro B hBeM hBP
      by_contra hnm
      exact hEqBaire ⟨e, B, hBeM, hBP, hnm⟩

lemma c12_target_of_open_gap
    (h_gap : ∀ M : Set ℝ, c12_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  apply c10_target_of_open_gap
  intro M hM10
  rcases c12_residual10_to_c12_or_closure hM10 with hM12 | hClose
  · exact h_gap M hM12
  · exact hClose

lemma c12_target_sumset_of_open_gap
    (h_gap : ∀ M : Set ℝ, c12_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    True ↔ ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ Set.image2 (· + ·) A A ⊆ Sᶜ := by
  apply c10_target_sumset_of_open_gap
  intro M hM10
  rcases c12_residual10_to_c12_or_closure hM10 with hM12 | hClose
  · exact h_gap M hM12
  · exact hClose

lemma c13_zorn_avoid_small_in_set {H F : Set ℝ}
    (hH : Cardinal.mk ↑H = Cardinal.continuum)
    (hF : Cardinal.mk ↑F < Cardinal.continuum) :
    ∃ B ⊆ H, Cardinal.mk ↑B = Cardinal.continuum ∧
      (∀ x ∈ B, x ∉ F) ∧ (∀ x ∈ B, ∀ y ∈ B, x + y ∉ F) := by
  let P : Set (Set ℝ) :=
    {B | B ⊆ H ∧ (∀ x ∈ B, x ∉ F) ∧ (∀ x ∈ B, ∀ y ∈ B, x + y ∉ F)}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ B ∈ c, B ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun B hB => Set.subset_sUnion_of_mem hB⟩
    · intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨B, hBc, hxB⟩
      exact (hc hBc).1 hxB
    · intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨B, hBc, hxB⟩
      exact (hc hBc).2.1 x hxB
    · intro x hx y hy
      rcases Set.mem_sUnion.mp hx with ⟨B1, hB1, hx1⟩
      rcases Set.mem_sUnion.mp hy with ⟨B2, hB2, hy2⟩
      rcases hch.total hB1 hB2 with hsub | hsub
      · exact (hc hB2).2.2 x (hsub hx1) y hy2
      · exact (hc hB1).2.2 x hx1 y (hsub hy2)
  rcases zorn_subset P hchain with ⟨B, hBmax⟩
  have hBP : B ∈ P := hBmax.prop
  refine ⟨B, hBP.1, ?_, hBP.2.1, hBP.2.2⟩
  have hBle : Cardinal.mk ↑B ≤ Cardinal.continuum :=
    hH ▸ Cardinal.mk_le_mk_of_subset hBP.1
  rcases lt_or_eq_of_le hBle with hBlt | hBeq
  · exfalso
    have hinf : Cardinal.aleph0 ≤ Cardinal.continuum := le_of_lt Cardinal.aleph0_lt_continuum
    let E1 : Set ℝ := (fun p : ℝ × ℝ => p.1 - p.2) '' (F ×ˢ B)
    let E2 : Set ℝ := (fun t : ℝ => t / 2) '' F
    let E : Set ℝ := B ∪ F ∪ E1 ∪ E2
    have hE1 : Cardinal.mk ↑E1 < Cardinal.continuum := by
      have hprod : Cardinal.mk ↑(F ×ˢ B) = Cardinal.mk ↑F * Cardinal.mk ↑B := by
        rw [Cardinal.mk_congr (Equiv.Set.prod F B), Cardinal.mk_prod,
          Cardinal.lift_id, Cardinal.lift_id]
      exact lt_of_le_of_lt (Cardinal.mk_image_le.trans_eq hprod)
        (Cardinal.mul_lt_of_lt hinf hF hBlt)
    have hE2 : Cardinal.mk ↑E2 < Cardinal.continuum :=
      lt_of_le_of_lt Cardinal.mk_image_le hF
    have hBF : Cardinal.mk ↑(B ∪ F) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_union_le B F) (Cardinal.add_lt_of_lt hinf hBlt hF)
    have hBFE1 : Cardinal.mk ↑(B ∪ F ∪ E1) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_union_le (B ∪ F) E1) (Cardinal.add_lt_of_lt hinf hBF hE1)
    have hE : Cardinal.mk ↑E < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_union_le (B ∪ F ∪ E1) E2) (Cardinal.add_lt_of_lt hinf hBFE1 hE2)
    have hnot : ¬ H ⊆ E := by
      intro hsub
      have hle : Cardinal.mk ↑H ≤ Cardinal.mk ↑E := Cardinal.mk_le_mk_of_subset hsub
      rw [hH] at hle
      exact not_lt_of_ge hle hE
    rcases Set.not_subset.mp hnot with ⟨h, hhH, hhE⟩
    have hhB : h ∉ B := fun hx => hhE (Or.inl (Or.inl (Or.inl hx)))
    have hhF : h ∉ F := fun hx => hhE (Or.inl (Or.inl (Or.inr hx)))
    have hhE1 : h ∉ E1 := fun hx => hhE (Or.inl (Or.inr hx))
    have hhE2 : h ∉ E2 := fun hx => hhE (Or.inr hx)
    have h_add_B : ∀ x ∈ B, h + x ∉ F := by
      intro x hx hmem
      apply hhE1
      exact ⟨(h + x, x), ⟨hmem, hx⟩, by ring⟩
    have h_add_self : h + h ∉ F := by
      intro hmem
      apply hhE2
      exact ⟨h + h, hmem, by ring⟩
    have hB'P : insert h B ∈ P := by
      refine ⟨Set.insert_subset hhH hBP.1, ?_, ?_⟩
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hxB
        · exact hhF
        · exact hBP.2.1 x hxB
      · intro x hx y hy
        rcases Set.mem_insert_iff.mp hx with rfl | hxB
        · rcases Set.mem_insert_iff.mp hy with rfl | hyB
          · exact h_add_self
          · exact h_add_B y hyB
        · rcases Set.mem_insert_iff.mp hy with rfl | hyB
          · rw [add_comm]
            exact h_add_B x hxB
          · exact hBP.2.2 x hxB y hyB
    have hsub : insert h B ⊆ B := hBmax.le_of_ge hB'P (Set.subset_insert h B)
    exact hhB (hsub (Set.mem_insert h B))
  · exact hBeq

lemma c13_almost_sumfree_subset_closure {S H : Set ℝ}
    (hH : Cardinal.mk ↑H = Cardinal.continuum)
    (h1 : Cardinal.mk ↑(H ∩ S) < Cardinal.continuum)
    (h2 : Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let F : Set ℝ := (H ∩ S) ∪ (Set.image2 (· + ·) H H ∩ S)
  have hF : Cardinal.mk ↑F < Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.mk_union_le _ _)
      (Cardinal.add_lt_of_lt (le_of_lt Cardinal.aleph0_lt_continuum) h1 h2)
  rcases c13_zorn_avoid_small_in_set hH hF with ⟨B, hBH, hBcard, hBF, hB2F⟩
  refine ⟨B, ?_, hBcard, ?_⟩
  · intro x hxB hxS
    exact hBF x hxB (Or.inl ⟨hBH hxB, hxS⟩)
  · intro x hxB y hyB hxyS
    exact hB2F x hxB y hyB (Or.inr ⟨⟨x, hBH hxB, y, hBH hyB, rfl⟩, hxyS⟩)

lemma c13_mk_empty_lt_continuum :
    Cardinal.mk ↑(∅ : Set ℝ) < Cardinal.continuum := by
  have : IsEmpty ↑(∅ : Set ℝ) := ⟨fun x => x.2⟩
  rw [Cardinal.mk_eq_zero]
  exact lt_of_le_of_lt zero_le Cardinal.aleph0_lt_continuum

lemma c13_addhom_rat_mul (f : ℝ →+ ℝ) (q : ℚ) (x : ℝ) :
    f ((q : ℝ) * x) = (q : ℝ) * f x := by
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hden_ne : (q.den : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hq : (q.den : ℝ) * ((q : ℝ) * x) = (q.num : ℝ) * x := by
    have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def]
      field_simp [hden_ne]
    calc (q.den : ℝ) * ((q : ℝ) * x) = ((q.den : ℝ) * (q : ℝ)) * x := by ring
      _ = (q.num : ℝ) * x := by rw [hmul]
  have h1 : (q.den : ℝ) * f ((q : ℝ) * x) = f ((q.den : ℕ) • ((q : ℝ) * x)) := by
    rw [map_nsmul, nsmul_eq_mul]
  have h2 : (q.den : ℕ) • ((q : ℝ) * x) = q.num • x := by
    rw [nsmul_eq_mul, zsmul_eq_mul]
    exact hq
  have h3 : (q.den : ℝ) * f ((q : ℝ) * x) = (q.num : ℝ) * f x := by
    rw [h1, h2, map_zsmul, zsmul_eq_mul]
  have hmul' : (q.den : ℝ) * ((q : ℝ) * f x) = (q.num : ℝ) * f x := by
    have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def]
      field_simp [hden_ne]
    calc (q.den : ℝ) * ((q : ℝ) * f x) = ((q.den : ℝ) * (q : ℝ)) * f x := by ring
      _ = (q.num : ℝ) * f x := by rw [hmul]
  exact mul_left_cancel₀ hden_ne (h3.trans hmul'.symm)

lemma c13_open_interval_pair_sparse_closure {S : Set ℝ} {a b : ℝ} (hab : a < b)
    (h1 : Cardinal.mk ↑(Set.Ioo a b ∩ S) < Cardinal.continuum)
    (h2 : Cardinal.mk ↑(Set.Ioo (2 * a) (2 * b) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have hH : Cardinal.mk ↑(Set.Ioo a b) = Cardinal.continuum := Cardinal.mk_Ioo_real hab
  have hsub : Set.image2 (· + ·) (Set.Ioo a b) (Set.Ioo a b) ∩ S ⊆
      Set.Ioo (2 * a) (2 * b) ∩ S := by
    rintro z ⟨⟨x, ⟨hax, hxb⟩, y, ⟨hay, hyb⟩, rfl⟩, hzS⟩
    exact ⟨⟨by linarith, by linarith⟩, hzS⟩
  have h2' : Cardinal.mk ↑(Set.image2 (· + ·) (Set.Ioo a b) (Set.Ioo a b) ∩ S) <
      Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) h2
  exact c13_almost_sumfree_subset_closure hH h1 h2'

lemma c13_scale_avoid_sparse_closure {S : Set ℝ} {q : ℝ} (hq : q ≠ 0)
    (h1 : Cardinal.mk ↑(((fun s => q * s) '' S) ∩ S) < Cardinal.continuum)
    (h2 : Cardinal.mk ↑(((fun s => q * s) '' Set.image2 (· + ·) S S) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hlt : Cardinal.mk ↑S < Cardinal.continuum
  · exact c12_lt_continuum_unconditional hlt
  · have hScard : Cardinal.mk ↑S = Cardinal.continuum :=
      le_antisymm ((Cardinal.mk_set_le S).trans_eq Cardinal.mk_real) (not_lt.mp hlt)
    let H : Set ℝ := (fun s => q * s) '' S
    have hH : Cardinal.mk ↑H = Cardinal.continuum := by
      rw [Cardinal.mk_image_eq (mul_right_injective₀ hq), hScard]
    have hsub : Set.image2 (· + ·) H H ∩ S ⊆
        ((fun s => q * s) '' Set.image2 (· + ·) S S) ∩ S := by
      rintro z ⟨⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, hzS⟩
      exact ⟨⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩, hzS⟩
    have h2' : Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) h2
    exact c13_almost_sumfree_subset_closure hH h1 h2'

lemma c13_two_mul_sumset_sparse_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (h2 : Cardinal.mk ↑(((fun s => 2 * s) '' Set.image2 (· + ·) S S) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have h1empty : ((fun s : ℝ => 2 * s) '' S) ∩ S = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨s, hs, rfl⟩ h2s
    exact c1_two_mul_not_mem hS hs h2s
  have h1 : Cardinal.mk ↑(((fun s : ℝ => 2 * s) '' S) ∩ S) < Cardinal.continuum := by
    rw [h1empty]
    exact c13_mk_empty_lt_continuum
  exact c13_scale_avoid_sparse_closure (q := 2) (by norm_num) h1 h2

lemma c13_four_sum_sparse_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (h4 : Cardinal.mk ↑(Set.image2 (· + ·) (Set.image2 (· + ·) S S)
          (Set.image2 (· + ·) S S) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hlt : Cardinal.mk ↑S < Cardinal.continuum
  · exact c12_lt_continuum_unconditional hlt
  · have hScard : Cardinal.mk ↑S = Cardinal.continuum :=
      le_antisymm ((Cardinal.mk_set_le S).trans_eq Cardinal.mk_real) (not_lt.mp hlt)
    have hSne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hlt
      exact hlt c13_mk_empty_lt_continuum
    rcases hSne with ⟨s0, hs0⟩
    let H : Set ℝ := Set.image2 (· + ·) S S
    have hH : Cardinal.mk ↑H = Cardinal.continuum := by
      refine le_antisymm ((Cardinal.mk_set_le H).trans_eq Cardinal.mk_real) ?_
      have hsub : (fun s => s0 + s) '' S ⊆ H := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨s0, hs0, s, hs, rfl⟩
      have hinj : Function.Injective (fun s : ℝ => s0 + s) := fun a b hab => by linarith
      calc Cardinal.continuum = Cardinal.mk ↑S := hScard.symm
        _ = Cardinal.mk ↑((fun s => s0 + s) '' S) := (Cardinal.mk_image_eq hinj).symm
        _ ≤ Cardinal.mk ↑H := Cardinal.mk_le_mk_of_subset hsub
    have h1empty : H ∩ S = ∅ := by
      ext x
      simp only [H, Set.mem_inter_iff, Set.mem_image2, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨a, ha, b, hb, rfl⟩ hmem
      exact hS a ha b hb hmem
    have h1 : Cardinal.mk ↑(H ∩ S) < Cardinal.continuum := by
      rw [h1empty]
      exact c13_mk_empty_lt_continuum
    exact c13_almost_sumfree_subset_closure hH h1 h4

lemma c13_double_diff_sparse_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (h23 : Cardinal.mk ↑(Set.image2 (· + ·) (Set.image2 (· - ·) S S)
           (Set.image2 (· - ·) S S) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hlt : Cardinal.mk ↑S < Cardinal.continuum
  · exact c12_lt_continuum_unconditional hlt
  · have hScard : Cardinal.mk ↑S = Cardinal.continuum :=
      le_antisymm ((Cardinal.mk_set_le S).trans_eq Cardinal.mk_real) (not_lt.mp hlt)
    have hSne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hlt
      exact hlt c13_mk_empty_lt_continuum
    rcases hSne with ⟨s0, hs0⟩
    let H : Set ℝ := Set.image2 (· - ·) S S
    have hH : Cardinal.mk ↑H = Cardinal.continuum := by
      refine le_antisymm ((Cardinal.mk_set_le H).trans_eq Cardinal.mk_real) ?_
      have hsub : (fun s => s - s0) '' S ⊆ H := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨s, hs, s0, hs0, rfl⟩
      have hinj : Function.Injective (fun s : ℝ => s - s0) := fun a b hab => by linarith
      calc Cardinal.continuum = Cardinal.mk ↑S := hScard.symm
        _ = Cardinal.mk ↑((fun s => s - s0) '' S) := (Cardinal.mk_image_eq hinj).symm
        _ ≤ Cardinal.mk ↑H := Cardinal.mk_le_mk_of_subset hsub
    have h1empty : H ∩ S = ∅ := by
      ext x
      simp only [H, Set.mem_inter_iff, Set.mem_image2, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨a, ha, b, hb, rfl⟩ hmem
      exact c1_sub_not_mem hS a ha b hb hmem
    have h1 : Cardinal.mk ↑(H ∩ S) < Cardinal.continuum := by
      rw [h1empty]
      exact c13_mk_empty_lt_continuum
    exact c13_almost_sumfree_subset_closure hH h1 h23

lemma c13_shift_sumset_sparse_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {t : ℝ} (ht : t ∈ S)
    (h2t : Cardinal.mk ↑(((fun x => 2 * t + x) '' Set.image2 (· + ·) S S) ∩ S) <
      Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hlt : Cardinal.mk ↑S < Cardinal.continuum
  · exact c12_lt_continuum_unconditional hlt
  · have hScard : Cardinal.mk ↑S = Cardinal.continuum :=
      le_antisymm ((Cardinal.mk_set_le S).trans_eq Cardinal.mk_real) (not_lt.mp hlt)
    let H : Set ℝ := (fun s => t + s) '' S
    have hinj : Function.Injective (fun s : ℝ => t + s) := fun a b hab => by linarith
    have hH : Cardinal.mk ↑H = Cardinal.continuum := by
      rw [Cardinal.mk_image_eq hinj, hScard]
    have h1empty : H ∩ S = ∅ := by
      ext x
      simp only [H, Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨s, hs, rfl⟩ hmem
      exact hS t ht s hs hmem
    have h1 : Cardinal.mk ↑(H ∩ S) < Cardinal.continuum := by
      rw [h1empty]
      exact c13_mk_empty_lt_continuum
    have hsub : Set.image2 (· + ·) H H ∩ S ⊆
        ((fun x => 2 * t + x) '' Set.image2 (· + ·) S S) ∩ S := by
      rintro z ⟨⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, hzS⟩
      exact ⟨⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩, hzS⟩
    have h2 : Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) h2t
    exact c13_almost_sumfree_subset_closure hH h1 h2

lemma c13_sub_shift_sumset_sparse_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {t : ℝ} (ht : t ∈ S)
    (h2t : Cardinal.mk ↑(((fun x => x - 2 * t) '' Set.image2 (· + ·) S S) ∩ S) <
      Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hlt : Cardinal.mk ↑S < Cardinal.continuum
  · exact c12_lt_continuum_unconditional hlt
  · have hScard : Cardinal.mk ↑S = Cardinal.continuum :=
      le_antisymm ((Cardinal.mk_set_le S).trans_eq Cardinal.mk_real) (not_lt.mp hlt)
    let H : Set ℝ := (fun s => s - t) '' S
    have hinj : Function.Injective (fun s : ℝ => s - t) := fun a b hab => by linarith
    have hH : Cardinal.mk ↑H = Cardinal.continuum := by
      rw [Cardinal.mk_image_eq hinj, hScard]
    have h1empty : H ∩ S = ∅ := by
      ext x
      simp only [H, Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨s, hs, rfl⟩ hmem
      exact c1_sub_not_mem hS s hs t ht hmem
    have h1 : Cardinal.mk ↑(H ∩ S) < Cardinal.continuum := by
      rw [h1empty]
      exact c13_mk_empty_lt_continuum
    have hsub : Set.image2 (· + ·) H H ∩ S ⊆
        ((fun x => x - 2 * t) '' Set.image2 (· + ·) S S) ∩ S := by
      rintro z ⟨⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, hzS⟩
      exact ⟨⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩, hzS⟩
    have h2 : Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) h2t
    exact c13_almost_sumfree_subset_closure hH h1 h2

lemma c13_rev_shift_sumset_sparse_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {t : ℝ} (ht : t ∈ S)
    (h2t : Cardinal.mk ↑(((fun x => 2 * t - x) '' Set.image2 (· + ·) S S) ∩ S) <
      Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hlt : Cardinal.mk ↑S < Cardinal.continuum
  · exact c12_lt_continuum_unconditional hlt
  · have hScard : Cardinal.mk ↑S = Cardinal.continuum :=
      le_antisymm ((Cardinal.mk_set_le S).trans_eq Cardinal.mk_real) (not_lt.mp hlt)
    let H : Set ℝ := (fun s => t - s) '' S
    have hinj : Function.Injective (fun s : ℝ => t - s) := fun a b hab => by linarith
    have hH : Cardinal.mk ↑H = Cardinal.continuum := by
      rw [Cardinal.mk_image_eq hinj, hScard]
    have h1empty : H ∩ S = ∅ := by
      ext x
      simp only [H, Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨s, hs, rfl⟩ hmem
      exact c1_sub_not_mem hS t ht s hs hmem
    have h1 : Cardinal.mk ↑(H ∩ S) < Cardinal.continuum := by
      rw [h1empty]
      exact c13_mk_empty_lt_continuum
    have hsub : Set.image2 (· + ·) H H ∩ S ⊆
        ((fun x => 2 * t - x) '' Set.image2 (· + ·) S S) ∩ S := by
      rintro z ⟨⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, hzS⟩
      exact ⟨⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩, hzS⟩
    have h2 : Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) h2t
    exact c13_almost_sumfree_subset_closure hH h1 h2

lemma c13_subgroup_coset_pair_sparse_closure {S : Set ℝ} {G : AddSubgroup ℝ}
    (hG : Cardinal.mk ↑(G : Set ℝ) = Cardinal.continuum) (x : ℝ)
    (h1 : Cardinal.mk ↑(((fun g => x + g) '' (G : Set ℝ)) ∩ S) < Cardinal.continuum)
    (h2 : Cardinal.mk ↑(((fun g => 2 * x + g) '' (G : Set ℝ)) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let H : Set ℝ := (fun g => x + g) '' (G : Set ℝ)
  have hinj : Function.Injective (fun g : ℝ => x + g) := fun a b hab => by linarith
  have hH : Cardinal.mk ↑H = Cardinal.continuum := by
    rw [Cardinal.mk_image_eq hinj, hG]
  have hsub : Set.image2 (· + ·) H H ∩ S ⊆ ((fun g => 2 * x + g) '' (G : Set ℝ)) ∩ S := by
    rintro z ⟨⟨_, ⟨g1, hg1, rfl⟩, _, ⟨g2, hg2, rfl⟩, rfl⟩, hzS⟩
    exact ⟨⟨g1 + g2, G.add_mem hg1 hg2, by ring⟩, hzS⟩
  have h2' : Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S) < Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) h2
  exact c13_almost_sumfree_subset_closure hH h1 h2'

lemma c13_subgroup_coset_almost_subset_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    {G : AddSubgroup ℝ} (hG : Cardinal.mk ↑(G : Set ℝ) = Cardinal.continuum) {s0 : ℝ}
    (hmiss : Cardinal.mk ↑(((fun g => s0 + g) '' (G : Set ℝ)) \ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have hinj0 : Function.Injective (fun g : ℝ => s0 + g) := fun a b hab => by linarith
  have hcos_card : Cardinal.mk ↑((fun g => s0 + g) '' (G : Set ℝ)) = Cardinal.continuum := by
    rw [Cardinal.mk_image_eq hinj0, hG]
  have hnot : ¬ ((fun g => s0 + g) '' (G : Set ℝ)) ⊆ ((fun g => s0 + g) '' (G : Set ℝ)) \ S := by
    intro hsub
    have hle := Cardinal.mk_le_mk_of_subset hsub
    rw [hcos_card] at hle
    exact not_lt_of_ge hle hmiss
  rcases Set.not_subset.mp hnot with ⟨z0, ⟨h0, hh0G, rfl⟩, hz0not⟩
  have hs0h0 : s0 + h0 ∈ S := by
    by_contra hns
    exact hz0not ⟨⟨h0, hh0G, rfl⟩, hns⟩
  have hsub1 : (fun x => s0 + h0 + x) '' ((G : Set ℝ) ∩ S) ⊆
      ((fun g => s0 + g) '' (G : Set ℝ)) \ S := by
    rintro z ⟨x, ⟨hxG, hxS⟩, rfl⟩
    refine ⟨⟨h0 + x, G.add_mem hh0G hxG, by ring⟩, ?_⟩
    exact hS (s0 + h0) hs0h0 x hxS
  have hinj1 : Function.Injective (fun x : ℝ => s0 + h0 + x) := fun a b hab => by linarith
  have h1 : Cardinal.mk ↑((G : Set ℝ) ∩ S) < Cardinal.continuum := by
    calc Cardinal.mk ↑((G : Set ℝ) ∩ S)
        = Cardinal.mk ↑((fun x => s0 + h0 + x) '' ((G : Set ℝ) ∩ S)) :=
          (Cardinal.mk_image_eq hinj1).symm
      _ ≤ Cardinal.mk ↑(((fun g => s0 + g) '' (G : Set ℝ)) \ S) :=
          Cardinal.mk_le_mk_of_subset hsub1
      _ < Cardinal.continuum := hmiss
  have hsub2 : Set.image2 (· + ·) (G : Set ℝ) (G : Set ℝ) ∩ S ⊆ (G : Set ℝ) ∩ S := by
    rintro z ⟨⟨a, ha, b, hb, rfl⟩, hzS⟩
    exact ⟨G.add_mem ha hb, hzS⟩
  have h2 : Cardinal.mk ↑(Set.image2 (· + ·) (G : Set ℝ) (G : Set ℝ) ∩ S) <
      Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub2) h1
  exact c13_almost_sumfree_subset_closure hG h1 h2

lemma c13_proper_subgroup_sparse_compl_closure {S : Set ℝ} {G : AddSubgroup ℝ}
    (hG : G ≠ ⊤) (hSc : Cardinal.mk ↑(S \ (G : Set ℝ)) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hGlt : Cardinal.mk ↑(G : Set ℝ) < Cardinal.continuum
  · have hsub : S ⊆ (G : Set ℝ) ∪ (S \ (G : Set ℝ)) := by
      intro s hs
      by_cases hsG : s ∈ (G : Set ℝ)
      · exact Or.inl hsG
      · exact Or.inr ⟨hs, hsG⟩
    have hSlt : Cardinal.mk ↑S < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub)
        (lt_of_le_of_lt (Cardinal.mk_union_le _ _)
          (Cardinal.add_lt_of_lt (le_of_lt Cardinal.aleph0_lt_continuum) hGlt hSc))
    exact c12_lt_continuum_unconditional hSlt
  · have hGcard : Cardinal.mk ↑(G : Set ℝ) = Cardinal.continuum :=
      le_antisymm ((Cardinal.mk_set_le (G : Set ℝ)).trans_eq Cardinal.mk_real) (not_lt.mp hGlt)
    have hnotall : ¬ ∀ y : ℝ, y ∈ G := by
      intro hall
      apply hG
      ext y
      simp only [AddSubgroup.mem_top, iff_true]
      exact hall y
    rcases Classical.not_forall.mp hnotall with ⟨y, hyG⟩
    let x : ℝ := y / 2
    have hxG : x ∉ G := by
      intro hmem
      have h2x : x + x ∈ G := G.add_mem hmem hmem
      have hyeq : x + x = y := by dsimp [x]; ring
      rw [hyeq] at h2x
      exact hyG h2x
    have hsub1 : ((fun g => x + g) '' (G : Set ℝ)) ∩ S ⊆ S \ (G : Set ℝ) := by
      rintro z ⟨⟨g, hg, rfl⟩, hzS⟩
      refine ⟨hzS, ?_⟩
      intro hxg
      have hxm : x ∈ G := by
        have hsub' : (x + g) - g ∈ G := G.sub_mem hxg hg
        have heq : (x + g) - g = x := by ring
        rwa [heq] at hsub'
      exact hxG hxm
    have hsub2 : ((fun g => 2 * x + g) '' (G : Set ℝ)) ∩ S ⊆ S \ (G : Set ℝ) := by
      rintro z ⟨⟨g, hg, rfl⟩, hzS⟩
      refine ⟨hzS, ?_⟩
      intro h2xg
      have hym : y ∈ G := by
        have hsub' : (2 * x + g) - g ∈ G := G.sub_mem h2xg hg
        have heq : (2 * x + g) - g = y := by dsimp [x]; ring
        rwa [heq] at hsub'
      exact hyG hym
    have h1 : Cardinal.mk ↑(((fun g => x + g) '' (G : Set ℝ)) ∩ S) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub1) hSc
    have h2 : Cardinal.mk ↑(((fun g => 2 * x + g) '' (G : Set ℝ)) ∩ S) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub2) hSc
    exact c13_subgroup_coset_pair_sparse_closure hGcard x h1 h2

lemma c13_bohr_sparse_closure {S : Set ℝ} {n : ℕ} (f : Fin n → (ℝ →+ ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hB : Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε} ∩ S) <
      Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let U : Set ℝ := {x : ℝ | ∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε / 2}
  have hU_compl : ∀ x : ℝ, (∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε / 2) → x ∉ Uᶜ :=
    fun _ hx hnot => hnot hx
  rcases c12_bohr_avoid_closure f (half_pos hε) hU_compl with ⟨H, hHsub, hHcard, _⟩
  have hHU : H ⊆ U := fun _ hx => not_not.mp (hHsub hx)
  have hsub1 : H ∩ S ⊆ {x : ℝ | ∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε} ∩ S := by
    rintro x ⟨hxH, hxS⟩
    refine ⟨fun i => ?_, hxS⟩
    rcases hHU hxH i with ⟨k, hk⟩
    exact ⟨k, lt_trans hk (half_lt_self hε)⟩
  have hsub2 : Set.image2 (· + ·) H H ∩ S ⊆
      {x : ℝ | ∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε} ∩ S := by
    rintro z ⟨⟨x, hxH, y, hyH, rfl⟩, hzS⟩
    refine ⟨fun i => ?_, hzS⟩
    rcases hHU hxH i with ⟨kx, hkx⟩
    rcases hHU hyH i with ⟨ky, hky⟩
    refine ⟨kx + ky, ?_⟩
    have hsplit : f i (x + y) - ((kx + ky : ℤ) : ℝ) =
        (f i x - (kx : ℝ)) + (f i y - (ky : ℝ)) := by
      rw [map_add, Int.cast_add]
      ring
    rw [hsplit]
    calc |(f i x - (kx : ℝ)) + (f i y - (ky : ℝ))|
        ≤ |f i x - (kx : ℝ)| + |f i y - (ky : ℝ)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hkx hky
      _ = ε := add_halves ε
  have h1 : Cardinal.mk ↑(H ∩ S) < Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub1) hB
  have h2 : Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S) < Cardinal.continuum :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub2) hB
  exact c13_almost_sumfree_subset_closure hHcard h1 h2

lemma c13_multi_addhom_zero_nbhd_continuum {n : ℕ} (f : Fin n → (ℝ →+ ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, |f i x| < ε}) = Cardinal.continuum := by
  let U : Set ℝ := {x : ℝ | ∀ i : Fin n, |f i x| < ε}
  refine le_antisymm ((Cardinal.mk_set_le U).trans_eq Cardinal.mk_real) ?_
  by_contra hlt
  have hUlt : Cardinal.mk ↑U < Cardinal.continuum := lt_of_not_ge hlt
  let g : ℕ × ℝ → ℝ := fun p => ((p.1 + 1 : ℕ) : ℝ) * p.2
  have hcover : (Set.univ : Set ℝ) ⊆ g '' ((Set.univ : Set ℕ) ×ˢ U) := by
    intro x _
    rcases exists_nat_gt ((∑ i : Fin n, |f i x|) / ε) with ⟨k, hk⟩
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hkne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hkpos
    let q : ℚ := ((k + 1 : ℕ) : ℚ)⁻¹
    have hq_cast : (q : ℝ) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
      simp only [q, Rat.cast_inv, Rat.cast_natCast]
    let z : ℝ := (q : ℝ) * x
    have hzU : z ∈ U := by
      intro i
      have hfz : f i z = (q : ℝ) * f i x := c13_addhom_rat_mul (f i) q x
      rw [hfz, hq_cast, abs_mul, abs_inv, abs_of_pos hkpos]
      have hle_sum : |f i x| ≤ ∑ j : Fin n, |f j x| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (f j x)) (Finset.mem_univ i)
      have hlt_k : ∑ j : Fin n, |f j x| < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      have hlt_k1 : |f i x| < ((k + 1 : ℕ) : ℝ) * ε := by
        push_cast
        linarith
      calc (((k + 1 : ℕ) : ℝ))⁻¹ * |f i x|
          < (((k + 1 : ℕ) : ℝ))⁻¹ * (((k + 1 : ℕ) : ℝ) * ε) :=
            mul_lt_mul_of_pos_left hlt_k1 (inv_pos.mpr hkpos)
        _ = ε := by field_simp [hkne]
    refine ⟨(k, z), ⟨Set.mem_univ k, hzU⟩, ?_⟩
    dsimp only [g, z]
    rw [hq_cast]
    field_simp [hkne]
  have hprod : Cardinal.mk ↑((Set.univ : Set ℕ) ×ˢ U) = Cardinal.aleph0 * Cardinal.mk ↑U := by
    rw [Cardinal.mk_congr (Equiv.Set.prod Set.univ U), Cardinal.mk_prod,
      Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_univ, Cardinal.mk_nat]
  have hle : Cardinal.continuum ≤ Cardinal.aleph0 * Cardinal.mk ↑U := by
    calc Cardinal.continuum = Cardinal.mk ↑(Set.univ : Set ℝ) := by
          rw [Cardinal.mk_univ, Cardinal.mk_real]
      _ ≤ Cardinal.mk ↑(g '' ((Set.univ : Set ℕ) ×ˢ U)) := Cardinal.mk_le_mk_of_subset hcover
      _ ≤ Cardinal.mk ↑((Set.univ : Set ℕ) ×ˢ U) := Cardinal.mk_image_le
      _ = Cardinal.aleph0 * Cardinal.mk ↑U := hprod
  have hmul_lt : Cardinal.aleph0 * Cardinal.mk ↑U < Cardinal.continuum :=
    Cardinal.mul_lt_of_lt (le_of_lt Cardinal.aleph0_lt_continuum)
      Cardinal.aleph0_lt_continuum hUlt
  exact not_lt_of_ge hle hmul_lt

lemma c13_multi_addhom_box_pair_sparse_closure {S : Set ℝ} {n : ℕ}
    (f : Fin n → (ℝ →+ ℝ)) (a b : Fin n → ℝ)
    (hx0 : ∃ x0 : ℝ, ∀ i : Fin n, a i < f i x0 ∧ f i x0 < b i)
    (h1 : Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, a i < f i x ∧ f i x < b i} ∩ S) <
      Cardinal.continuum)
    (h2 : Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, 2 * a i < f i x ∧ f i x < 2 * b i} ∩ S) <
      Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases hx0 with ⟨x0, hx0⟩
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin n, δ ≤ min (f i x0 - a i) (b i - f i x0) := by
    by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
    · refine ⟨Finset.univ.inf' hn (fun i => min (f i x0 - a i) (b i - f i x0)), ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro i _
        have hi := hx0 i
        exact lt_min (by linarith) (by linarith)
      · intro i
        exact Finset.inf'_le (fun j => min (f j x0 - a j) (b j - f j x0)) (Finset.mem_univ i)
    · refine ⟨1, by norm_num, fun i => False.elim (hn ⟨i, Finset.mem_univ i⟩)⟩
  rcases hδ with ⟨δ, hδpos, hδle⟩
  let U : Set ℝ := {u : ℝ | ∀ i : Fin n, |f i u| < δ}
  have hUcard : Cardinal.mk ↑U = Cardinal.continuum :=
    c13_multi_addhom_zero_nbhd_continuum f hδpos
  let H : Set ℝ := (fun u => x0 + u) '' U
  have hinj : Function.Injective (fun u : ℝ => x0 + u) := fun u v huv => by linarith
  have hHcard : Cardinal.mk ↑H = Cardinal.continuum := by
    rw [Cardinal.mk_image_eq hinj, hUcard]
  have hHbox : H ⊆ {x : ℝ | ∀ i : Fin n, a i < f i x ∧ f i x < b i} := by
    rintro x ⟨u, huU, rfl⟩ i
    have habs : |f i u| < δ := huU i
    have hbd := abs_lt.mp habs
    have hle1 : δ ≤ f i x0 - a i := le_trans (hδle i) (min_le_left _ _)
    have hle2 : δ ≤ b i - f i x0 := le_trans (hδle i) (min_le_right _ _)
    rw [map_add]
    exact ⟨by linarith, by linarith⟩
  have hsub1 : H ∩ S ⊆ {x : ℝ | ∀ i : Fin n, a i < f i x ∧ f i x < b i} ∩ S :=
    Set.inter_subset_inter_left S hHbox
  have hsub2 : Set.image2 (· + ·) H H ∩ S ⊆
      {x : ℝ | ∀ i : Fin n, 2 * a i < f i x ∧ f i x < 2 * b i} ∩ S := by
    rintro z ⟨⟨x, hxH, y, hyH, rfl⟩, hzS⟩
    refine ⟨fun i => ?_, hzS⟩
    have hx := hHbox hxH i
    have hy := hHbox hyH i
    rw [map_add]
    exact ⟨by linarith, by linarith⟩
  exact c13_almost_sumfree_subset_closure hHcard
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub1) h1)
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub2) h2)

lemma c13_multi_addhom_zero_nbhd_sparse_closure {S : Set ℝ} {n : ℕ}
    (f : Fin n → (ℝ →+ ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hU : Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, |f i x| < ε} ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have hx0 : ∃ x0 : ℝ, ∀ i : Fin n, -(ε / 2) < f i x0 ∧ f i x0 < ε / 2 := by
    refine ⟨0, fun i => ?_⟩
    rw [map_zero]
    exact ⟨by linarith, by linarith⟩
  have hsub1 : {x : ℝ | ∀ i : Fin n, -(ε / 2) < f i x ∧ f i x < ε / 2} ∩ S ⊆
      {x : ℝ | ∀ i : Fin n, |f i x| < ε} ∩ S := by
    rintro x ⟨hx, hxS⟩
    refine ⟨fun i => abs_lt.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩, hxS⟩
  have hsub2 : {x : ℝ | ∀ i : Fin n, 2 * -(ε / 2) < f i x ∧ f i x < 2 * (ε / 2)} ∩ S ⊆
      {x : ℝ | ∀ i : Fin n, |f i x| < ε} ∩ S := by
    rintro x ⟨hx, hxS⟩
    refine ⟨fun i => abs_lt.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩, hxS⟩
  exact c13_multi_addhom_box_pair_sparse_closure f (fun _ => -(ε / 2)) (fun _ => ε / 2) hx0
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub1) hU)
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub2) hU)

lemma c13_addhom_open_interval_pair_sparse_closure {S : Set ℝ}
    (f : ℝ →+ ℝ) (hf : f ≠ 0) {a b : ℝ} (hab : a < b)
    (h1 : Cardinal.mk ↑((f ⁻¹' Set.Ioo a b) ∩ S) < Cardinal.continuum)
    (h2 : Cardinal.mk ↑((f ⁻¹' Set.Ioo (2 * a) (2 * b)) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have hex : ∃ x1 : ℝ, 0 < f x1 := by
    have hne : ∃ x : ℝ, f x ≠ 0 := by
      by_contra hall
      apply hf
      ext x
      by_contra hfx
      exact hall ⟨x, hfx⟩
    rcases hne with ⟨x, hx⟩
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · refine ⟨-x, ?_⟩
      rw [map_neg]
      linarith
    · exact ⟨x, hpos⟩
  rcases hex with ⟨x1, hpos⟩
  have hdiv : a / f x1 < b / f x1 := div_lt_div_of_pos_right hab hpos
  rcases exists_rat_btwn hdiv with ⟨q, haq, hqb⟩
  have hx0a : a < f ((q : ℝ) * x1) := by
    rw [c13_addhom_rat_mul]
    exact (div_lt_iff₀ hpos).mp haq
  have hx0b : f ((q : ℝ) * x1) < b := by
    rw [c13_addhom_rat_mul]
    exact (lt_div_iff₀ hpos).mp hqb
  have h1' : Cardinal.mk ↑({x : ℝ | ∀ _ : Fin 1, a < f x ∧ f x < b} ∩ S) < Cardinal.continuum := by
    refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) h1
    rintro x ⟨hx, hxS⟩
    exact ⟨hx 0, hxS⟩
  have h2' : Cardinal.mk ↑({x : ℝ | ∀ _ : Fin 1, 2 * a < f x ∧ f x < 2 * b} ∩ S) <
      Cardinal.continuum := by
    refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) h2
    rintro x ⟨hx, hxS⟩
    exact ⟨hx 0, hxS⟩
  exact c13_multi_addhom_box_pair_sparse_closure (fun _ : Fin 1 => f)
    (fun _ => a) (fun _ => b) ⟨(q : ℝ) * x1, fun _ => ⟨hx0a, hx0b⟩⟩ h1' h2'

lemma c13_addhom_almost_bdd_above_closure {S : Set ℝ}
    (f : ℝ →+ ℝ) (hf : f ≠ 0) {B : ℝ}
    (hB : Cardinal.mk ↑({x : ℝ | B < f x} ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let M : ℝ := max B 0
  have hBM : B ≤ M := le_max_left B 0
  have h0M : 0 ≤ M := le_max_right B 0
  have hlt : M < M + 1 := by linarith
  have hsub1 : (f ⁻¹' Set.Ioo M (M + 1)) ∩ S ⊆ {x : ℝ | B < f x} ∩ S := by
    rintro x ⟨⟨h1, _⟩, hxS⟩
    exact ⟨show B < f x by linarith, hxS⟩
  have hsub2 : (f ⁻¹' Set.Ioo (2 * M) (2 * (M + 1))) ∩ S ⊆ {x : ℝ | B < f x} ∩ S := by
    rintro x ⟨⟨h1, _⟩, hxS⟩
    exact ⟨show B < f x by linarith, hxS⟩
  exact c13_addhom_open_interval_pair_sparse_closure f hf hlt
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub1) hB)
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub2) hB)

lemma c13_addhom_almost_bdd_below_closure {S : Set ℝ}
    (f : ℝ →+ ℝ) (hf : f ≠ 0) {B : ℝ}
    (hB : Cardinal.mk ↑({x : ℝ | f x < B} ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let M : ℝ := min B 0
  have hMB : M ≤ B := min_le_left B 0
  have hM0 : M ≤ 0 := min_le_right B 0
  have hlt : M - 1 < M := by linarith
  have hsub1 : (f ⁻¹' Set.Ioo (M - 1) M) ∩ S ⊆ {x : ℝ | f x < B} ∩ S := by
    rintro x ⟨⟨_, h2⟩, hxS⟩
    exact ⟨show f x < B by linarith, hxS⟩
  have hsub2 : (f ⁻¹' Set.Ioo (2 * (M - 1)) (2 * M)) ∩ S ⊆ {x : ℝ | f x < B} ∩ S := by
    rintro x ⟨⟨_, h2⟩, hxS⟩
    exact ⟨show f x < B by linarith, hxS⟩
  exact c13_addhom_open_interval_pair_sparse_closure f hf hlt
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub1) hB)
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub2) hB)

lemma c13_affine_avoid_sparse_closure {S : Set ℝ} (t : ℝ) {q : ℝ} (hq : q ≠ 0)
    (h1 : Cardinal.mk ↑(((fun s => t + q * s) '' S) ∩ S) < Cardinal.continuum)
    (h2 : Cardinal.mk ↑(((fun x => 2 * t + q * x) '' Set.image2 (· + ·) S S) ∩ S) <
      Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hlt : Cardinal.mk ↑S < Cardinal.continuum
  · exact c12_lt_continuum_unconditional hlt
  · have hScard : Cardinal.mk ↑S = Cardinal.continuum :=
      le_antisymm ((Cardinal.mk_set_le S).trans_eq Cardinal.mk_real) (not_lt.mp hlt)
    let H : Set ℝ := (fun s => t + q * s) '' S
    have hinj : Function.Injective (fun s : ℝ => t + q * s) := by
      intro a b hab
      have hmul : q * a = q * b := by linarith
      exact mul_left_cancel₀ hq hmul
    have hH : Cardinal.mk ↑H = Cardinal.continuum := by
      rw [Cardinal.mk_image_eq hinj, hScard]
    have hsub : Set.image2 (· + ·) H H ∩ S ⊆
        ((fun x => 2 * t + q * x) '' Set.image2 (· + ·) S S) ∩ S := by
      rintro z ⟨⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, hzS⟩
      exact ⟨⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩, hzS⟩
    have h2' : Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) h2
    exact c13_almost_sumfree_subset_closure hH h1 h2'

def c13_ResidualCore (M : Set ℝ) : Prop :=
  c12_ResidualCore M ∧
    (∀ q : ℝ, q ≠ 0 →
      Cardinal.mk ↑(((fun s => q * s) '' M) ∩ M) = Cardinal.continuum ∨
      Cardinal.mk ↑(((fun s => q * s) '' Set.image2 (· + ·) M M) ∩ M) = Cardinal.continuum) ∧
    (∀ (t q : ℝ), q ≠ 0 →
      Cardinal.mk ↑(((fun s => t + q * s) '' M) ∩ M) = Cardinal.continuum ∨
      Cardinal.mk ↑(((fun x => 2 * t + q * x) '' Set.image2 (· + ·) M M) ∩ M) =
        Cardinal.continuum) ∧
    Cardinal.mk ↑(((fun s => 2 * s) '' Set.image2 (· + ·) M M) ∩ M) = Cardinal.continuum ∧
    Cardinal.mk ↑(Set.image2 (· + ·) (Set.image2 (· + ·) M M)
      (Set.image2 (· + ·) M M) ∩ M) = Cardinal.continuum ∧
    Cardinal.mk ↑(Set.image2 (· + ·) (Set.image2 (· - ·) M M)
      (Set.image2 (· - ·) M M) ∩ M) = Cardinal.continuum ∧
    (∀ t ∈ M,
      Cardinal.mk ↑(((fun x => 2 * t + x) '' Set.image2 (· + ·) M M) ∩ M) =
        Cardinal.continuum) ∧
    (∀ t ∈ M,
      Cardinal.mk ↑(((fun x => x - 2 * t) '' Set.image2 (· + ·) M M) ∩ M) =
        Cardinal.continuum) ∧
    (∀ t ∈ M,
      Cardinal.mk ↑(((fun x => 2 * t - x) '' Set.image2 (· + ·) M M) ∩ M) =
        Cardinal.continuum) ∧
    (∀ (G : AddSubgroup ℝ), Cardinal.mk ↑(G : Set ℝ) = Cardinal.continuum → ∀ x : ℝ,
      Cardinal.mk ↑(((fun g => x + g) '' (G : Set ℝ)) ∩ M) = Cardinal.continuum ∨
      Cardinal.mk ↑(((fun g => 2 * x + g) '' (G : Set ℝ)) ∩ M) = Cardinal.continuum) ∧
    (∀ (G : AddSubgroup ℝ), Cardinal.mk ↑(G : Set ℝ) = Cardinal.continuum → ∀ s0 : ℝ,
      Cardinal.mk ↑(((fun g => s0 + g) '' (G : Set ℝ)) \ M) = Cardinal.continuum) ∧
    (∀ (G : AddSubgroup ℝ), G ≠ ⊤ →
      Cardinal.mk ↑(M \ (G : Set ℝ)) = Cardinal.continuum) ∧
    (∀ (n : ℕ) (f : Fin n → (ℝ →+ ℝ)) (ε : ℝ), 0 < ε →
      Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε} ∩ M) =
        Cardinal.continuum) ∧
    (∀ (n : ℕ) (f : Fin n → (ℝ →+ ℝ)) (ε : ℝ), 0 < ε →
      Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, |f i x| < ε} ∩ M) = Cardinal.continuum) ∧
    (∀ (n : ℕ) (f : Fin n → (ℝ →+ ℝ)) (a b : Fin n → ℝ),
      (∃ x0 : ℝ, ∀ i : Fin n, a i < f i x0 ∧ f i x0 < b i) →
      Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, a i < f i x ∧ f i x < b i} ∩ M) =
        Cardinal.continuum ∨
      Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, 2 * a i < f i x ∧ f i x < 2 * b i} ∩ M) =
        Cardinal.continuum) ∧
    (∀ (f : ℝ →+ ℝ), f ≠ 0 → ∀ (a b : ℝ), a < b →
      Cardinal.mk ↑((f ⁻¹' Set.Ioo a b) ∩ M) = Cardinal.continuum ∨
      Cardinal.mk ↑((f ⁻¹' Set.Ioo (2 * a) (2 * b)) ∩ M) = Cardinal.continuum) ∧
    (∀ (a b : ℝ), a < b →
      Cardinal.mk ↑(Set.Ioo a b ∩ M) = Cardinal.continuum ∨
      Cardinal.mk ↑(Set.Ioo (2 * a) (2 * b) ∩ M) = Cardinal.continuum) ∧
    (∀ (f : ℝ →+ ℝ), f ≠ 0 → ∀ B : ℝ,
      Cardinal.mk ↑({x : ℝ | B < f x} ∩ M) = Cardinal.continuum) ∧
    (∀ (f : ℝ →+ ℝ), f ≠ 0 → ∀ B : ℝ,
      Cardinal.mk ↑({x : ℝ | f x < B} ∩ M) = Cardinal.continuum) ∧
    AddSubgroup.closure M = ⊤

lemma c13_residual12_to_c13_or_closure {M : Set ℝ} (hM12 : c12_ResidualCore M) :
    c13_ResidualCore M ∨
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M := by
  have hM_sf : ∀ a ∈ M, ∀ b ∈ M, a + b ∉ M := c12_residual10_sumfree hM12.1
  by_cases hscale : ∀ q : ℝ, q ≠ 0 →
      Cardinal.mk ↑(((fun s => q * s) '' M) ∩ M) = Cardinal.continuum ∨
      Cardinal.mk ↑(((fun s => q * s) '' Set.image2 (· + ·) M M) ∩ M) = Cardinal.continuum
  · by_cases haff : ∀ (t q : ℝ), q ≠ 0 →
        Cardinal.mk ↑(((fun s => t + q * s) '' M) ∩ M) = Cardinal.continuum ∨
        Cardinal.mk ↑(((fun x => 2 * t + q * x) '' Set.image2 (· + ·) M M) ∩ M) =
          Cardinal.continuum
    · by_cases h2m : Cardinal.mk ↑(((fun s => 2 * s) '' Set.image2 (· + ·) M M) ∩ M) =
          Cardinal.continuum
      · by_cases h4m : Cardinal.mk ↑(Set.image2 (· + ·) (Set.image2 (· + ·) M M)
            (Set.image2 (· + ·) M M) ∩ M) = Cardinal.continuum
        · by_cases hdd : Cardinal.mk ↑(Set.image2 (· + ·) (Set.image2 (· - ·) M M)
              (Set.image2 (· - ·) M M) ∩ M) = Cardinal.continuum
          · by_cases hsh1 : ∀ t ∈ M,
                Cardinal.mk ↑(((fun x => 2 * t + x) '' Set.image2 (· + ·) M M) ∩ M) =
                  Cardinal.continuum
            · by_cases hsh2 : ∀ t ∈ M,
                  Cardinal.mk ↑(((fun x => x - 2 * t) '' Set.image2 (· + ·) M M) ∩ M) =
                    Cardinal.continuum
              · by_cases hsh3 : ∀ t ∈ M,
                    Cardinal.mk ↑(((fun x => 2 * t - x) '' Set.image2 (· + ·) M M) ∩ M) =
                      Cardinal.continuum
                · by_cases hcos : ∀ (G : AddSubgroup ℝ),
                      Cardinal.mk ↑(G : Set ℝ) = Cardinal.continuum → ∀ x : ℝ,
                      Cardinal.mk ↑(((fun g => x + g) '' (G : Set ℝ)) ∩ M) = Cardinal.continuum ∨
                      Cardinal.mk ↑(((fun g => 2 * x + g) '' (G : Set ℝ)) ∩ M) = Cardinal.continuum
                  · by_cases hmiss : ∀ (G : AddSubgroup ℝ),
                        Cardinal.mk ↑(G : Set ℝ) = Cardinal.continuum → ∀ s0 : ℝ,
                        Cardinal.mk ↑(((fun g => s0 + g) '' (G : Set ℝ)) \ M) = Cardinal.continuum
                    · by_cases hprop : ∀ (G : AddSubgroup ℝ), G ≠ ⊤ →
                          Cardinal.mk ↑(M \ (G : Set ℝ)) = Cardinal.continuum
                      · by_cases hbohr : ∀ (n : ℕ) (f : Fin n → (ℝ →+ ℝ)) (ε : ℝ), 0 < ε →
                            Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, ∃ k : ℤ, |f i x - (k : ℝ)| < ε} ∩ M) =
                              Cardinal.continuum
                        · by_cases hznbhd : ∀ (n : ℕ) (f : Fin n → (ℝ →+ ℝ)) (ε : ℝ), 0 < ε →
                              Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, |f i x| < ε} ∩ M) =
                                Cardinal.continuum
                          · by_cases hbox : ∀ (n : ℕ) (f : Fin n → (ℝ →+ ℝ)) (a b : Fin n → ℝ),
                                (∃ x0 : ℝ, ∀ i : Fin n, a i < f i x0 ∧ f i x0 < b i) →
                                Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, a i < f i x ∧ f i x < b i} ∩ M) =
                                  Cardinal.continuum ∨
                                Cardinal.mk ↑({x : ℝ | ∀ i : Fin n, 2 * a i < f i x ∧ f i x < 2 * b i} ∩ M) =
                                  Cardinal.continuum
                            · by_cases hfioo : ∀ (f : ℝ →+ ℝ), f ≠ 0 → ∀ (a b : ℝ), a < b →
                                  Cardinal.mk ↑((f ⁻¹' Set.Ioo a b) ∩ M) = Cardinal.continuum ∨
                                  Cardinal.mk ↑((f ⁻¹' Set.Ioo (2 * a) (2 * b)) ∩ M) =
                                    Cardinal.continuum
                              · by_cases hioo : ∀ (a b : ℝ), a < b →
                                    Cardinal.mk ↑(Set.Ioo a b ∩ M) = Cardinal.continuum ∨
                                    Cardinal.mk ↑(Set.Ioo (2 * a) (2 * b) ∩ M) = Cardinal.continuum
                                · by_cases hfabv : ∀ (f : ℝ →+ ℝ), f ≠ 0 → ∀ B : ℝ,
                                      Cardinal.mk ↑({x : ℝ | B < f x} ∩ M) = Cardinal.continuum
                                  · by_cases hfblw : ∀ (f : ℝ →+ ℝ), f ≠ 0 → ∀ B : ℝ,
                                        Cardinal.mk ↑({x : ℝ | f x < B} ∩ M) = Cardinal.continuum
                                    · left
                                      have hcl : AddSubgroup.closure M = ⊤ := by
                                        by_contra hne
                                        have hcard := hprop (AddSubgroup.closure M) hne
                                        have hempty : M \ (AddSubgroup.closure M : Set ℝ) = ∅ := by
                                          ext x
                                          simp only [Set.mem_sdiff, Set.mem_empty_iff_false,
                                            iff_false, not_and, not_not]
                                          exact fun hx => AddSubgroup.subset_closure hx
                                        rw [hempty] at hcard
                                        exact ne_of_lt c13_mk_empty_lt_continuum hcard
                                      exact ⟨hM12, hscale, haff, h2m, h4m, hdd, hsh1, hsh2, hsh3,
                                        hcos, hmiss, hprop, hbohr, hznbhd, hbox, hfioo, hioo,
                                        hfabv, hfblw, hcl⟩
                                    · right
                                      push Not at hfblw
                                      rcases hfblw with ⟨f, hf, B, hne⟩
                                      exact c13_addhom_almost_bdd_below_closure f hf
                                        (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne)
                                  · right
                                    push Not at hfabv
                                    rcases hfabv with ⟨f, hf, B, hne⟩
                                    exact c13_addhom_almost_bdd_above_closure f hf
                                      (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne)
                                · right
                                  push Not at hioo
                                  rcases hioo with ⟨a, b, hab, hne1, hne2⟩
                                  exact c13_open_interval_pair_sparse_closure hab
                                    (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne1)
                                    (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne2)
                              · right
                                push Not at hfioo
                                rcases hfioo with ⟨f, hf, a, b, hab, hne1, hne2⟩
                                exact c13_addhom_open_interval_pair_sparse_closure f hf hab
                                  (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne1)
                                  (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne2)
                            · right
                              push Not at hbox
                              rcases hbox with ⟨n, f, a, b, hx0, hne1, hne2⟩
                              exact c13_multi_addhom_box_pair_sparse_closure f a b hx0
                                (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne1)
                                (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne2)
                          · right
                            push Not at hznbhd
                            rcases hznbhd with ⟨n, f, ε, hε, hne⟩
                            exact c13_multi_addhom_zero_nbhd_sparse_closure f hε
                              (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne)
                        · right
                          push Not at hbohr
                          rcases hbohr with ⟨n, f, ε, hε, hne⟩
                          exact c13_bohr_sparse_closure f hε
                            (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne)
                      · right
                        push Not at hprop
                        rcases hprop with ⟨G, hG, hne⟩
                        exact c13_proper_subgroup_sparse_compl_closure hG
                          (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne)
                    · right
                      push Not at hmiss
                      rcases hmiss with ⟨G, hG, s0, hne⟩
                      exact c13_subgroup_coset_almost_subset_closure hM_sf hG
                        (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne)
                  · right
                    push Not at hcos
                    rcases hcos with ⟨G, hG, x, hne1, hne2⟩
                    exact c13_subgroup_coset_pair_sparse_closure hG x
                      (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne1)
                      (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne2)
                · right
                  push Not at hsh3
                  rcases hsh3 with ⟨t, ht, hne⟩
                  exact c13_rev_shift_sumset_sparse_closure hM_sf ht
                    (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne)
              · right
                push Not at hsh2
                rcases hsh2 with ⟨t, ht, hne⟩
                exact c13_sub_shift_sumset_sparse_closure hM_sf ht
                  (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne)
            · right
              push Not at hsh1
              rcases hsh1 with ⟨t, ht, hne⟩
              exact c13_shift_sumset_sparse_closure hM_sf ht
                (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne)
          · right
            exact c13_double_diff_sparse_closure hM_sf
              (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hdd)
        · right
          exact c13_four_sum_sparse_closure hM_sf
            (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) h4m)
      · right
        exact c13_two_mul_sumset_sparse_closure hM_sf
          (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) h2m)
    · right
      push Not at haff
      rcases haff with ⟨t, q, hq, hne1, hne2⟩
      exact c13_affine_avoid_sparse_closure t hq
        (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne1)
        (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne2)
  · right
    push Not at hscale
    rcases hscale with ⟨q, hq, hne1, hne2⟩
    exact c13_scale_avoid_sparse_closure hq
      (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne1)
      (lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) hne2)

lemma c13_target_of_open_gap
    (h_gap : ∀ M : Set ℝ, c13_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  refine c12_target_of_open_gap ?_
  intro M hM12
  rcases c13_residual12_to_c13_or_closure hM12 with hM13 | hcl
  · exact h_gap M hM13
  · exact hcl

lemma c13_target_sumset_of_open_gap
    (h_gap : ∀ M : Set ℝ, c13_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    True ↔ ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ Set.image2 (· + ·) A A ⊆ Sᶜ := by
  refine c12_target_sumset_of_open_gap ?_
  intro M hM12
  rcases c13_residual12_to_c13_or_closure hM12 with hM13 | hcl
  · exact h_gap M hM13
  · exact hcl

lemma c14_addhom_surj_pullback {S : Set ℝ} (f : ℝ →+ ℝ) (hsurj : Function.Surjective f)
    (hB : ∃ B ⊆ (f '' S)ᶜ, Cardinal.mk ↑B = Cardinal.continuum ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ f '' S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  obtain ⟨B, hBsub, hBcard, hBsum⟩ := hB
  let g : ℝ → ℝ := Function.surjInv hsurj
  have hfg : ∀ y : ℝ, f (g y) = y := Function.surjInv_eq hsurj
  have hginj : Function.Injective g := Function.injective_surjInv hsurj
  refine ⟨g '' B, ?_, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩ hmem
    have : b ∈ f '' S := ⟨g b, hmem, hfg b⟩
    exact hBsub hb this
  · rw [Cardinal.mk_image_eq hginj]
    exact hBcard
  · rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hmem
    have : b₁ + b₂ ∈ f '' S := by
      refine ⟨g b₁ + g b₂, hmem, ?_⟩
      rw [map_add, hfg, hfg]
    exact hBsum b₁ hb₁ b₂ hb₂ this

lemma c14_compl_pair_pos_measure_closure {S F₁ F₂ : Set ℝ}
    (hF₁ : F₁ ⊆ Sᶜ) (hF₂ : F₂ ⊆ Sᶜ)
    (hm₁ : MeasurableSet F₁) (hm₂ : MeasurableSet F₂)
    (hpos : 0 < MeasureTheory.volume (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂)) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let F : Set ℝ := F₁ ∪ F₂
  have hFsub : F ⊆ Sᶜ := Set.union_subset hF₁ hF₂
  have hmF : MeasurableSet F := hm₁.union hm₂
  have hFpos : 0 < MeasureTheory.volume (F ∩ (fun x : ℝ => 2 * x) ⁻¹' F) := by
    refine lt_of_lt_of_le hpos (MeasureTheory.measure_mono ?_)
    intro x hx
    exact ⟨Or.inl hx.1, Or.inr hx.2⟩
  let E : ℕ → Set ℝ := fun n =>
    (F ∩ Set.Icc (-(2 * (n : ℝ))) (2 * (n : ℝ))) ∩
      (fun x : ℝ => 2 * x) ⁻¹' (F ∩ Set.Icc (-(2 * (n : ℝ))) (2 * (n : ℝ)))
  have hcover : F ∩ (fun x : ℝ => 2 * x) ⁻¹' F ⊆ ⋃ n : ℕ, E n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hx_abs : |x| ≤ (n : ℝ) := le_of_lt hn
    have h1 : -(2 * (n : ℝ)) ≤ x ∧ x ≤ 2 * (n : ℝ) := by
      have := abs_le.mp hx_abs
      constructor <;> linarith
    have h2 : -(2 * (n : ℝ)) ≤ 2 * x ∧ 2 * x ≤ 2 * (n : ℝ) := by
      have := abs_le.mp hx_abs
      constructor <;> linarith
    exact ⟨⟨hx.1, h1⟩, ⟨hx.2, h2⟩⟩
  have hex_n : ∃ n : ℕ, 0 < MeasureTheory.volume (E n) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ n : ℕ, MeasureTheory.volume (E n) = 0 := fun n =>
      le_antisymm (hnone n) bot_le
    have hunion : MeasureTheory.volume (⋃ n : ℕ, E n) = 0 :=
      MeasureTheory.measure_iUnion_null hzero
    have hle : MeasureTheory.volume (F ∩ (fun x : ℝ => 2 * x) ⁻¹' F) ≤ 0 := by
      rw [← hunion]
      exact MeasureTheory.measure_mono hcover
    exact not_lt_of_ge hle hFpos
  obtain ⟨n, hn_pos⟩ := hex_n
  let FN : Set ℝ := F ∩ Set.Icc (-(2 * (n : ℝ))) (2 * (n : ℝ))
  have hmFN : MeasurableSet FN := hmF.inter measurableSet_Icc
  have hFN_lt_top : MeasureTheory.volume FN < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_right) (by simp)
  have hε_ne : MeasureTheory.volume (E n) / 2 ≠ 0 := by
    intro h0
    have hmul : MeasureTheory.volume (E n) / 2 * 2 = 0 := by rw [h0, zero_mul]
    rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at hmul
    exact (ne_of_gt hn_pos) hmul
  obtain ⟨K, hKsub, hKc, hKdiff⟩ :=
    hmFN.exists_isCompact_sdiff_lt (ne_of_lt hFN_lt_top) hε_ne
  have hKpos : 0 < MeasureTheory.volume (K ∩ (fun x : ℝ => 2 * x) ⁻¹' K) := by
    have hsub : E n ⊆ (K ∩ (fun x : ℝ => 2 * x) ⁻¹' K) ∪
        ((FN \ K) ∪ (fun x : ℝ => 2 * x) ⁻¹' (FN \ K)) := by
      intro x hx
      by_cases hxK : x ∈ K
      · by_cases h2xK : 2 * x ∈ K
        · exact Or.inl ⟨hxK, h2xK⟩
        · exact Or.inr (Or.inr ⟨hx.2, h2xK⟩)
      · exact Or.inr (Or.inl ⟨hx.1, hxK⟩)
    have hle1 : MeasureTheory.volume (E n) ≤
        MeasureTheory.volume (K ∩ (fun x : ℝ => 2 * x) ⁻¹' K) +
        (MeasureTheory.volume (FN \ K) +
          MeasureTheory.volume ((fun x : ℝ => 2 * x) ⁻¹' (FN \ K))) :=
      le_trans (MeasureTheory.measure_mono hsub)
        (le_trans (MeasureTheory.measure_union_le _ _)
          (add_le_add le_rfl (MeasureTheory.measure_union_le _ _)))
    have hpre : MeasureTheory.volume ((fun x : ℝ => 2 * x) ⁻¹' (FN \ K)) ≤
        MeasureTheory.volume (FN \ K) := by
      rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0)]
      have h1 : ENNReal.ofReal |(2 : ℝ)⁻¹| ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        norm_num
      calc ENNReal.ofReal |(2 : ℝ)⁻¹| * MeasureTheory.volume (FN \ K)
          ≤ 1 * MeasureTheory.volume (FN \ K) := mul_le_mul h1 le_rfl bot_le bot_le
        _ = MeasureTheory.volume (FN \ K) := one_mul _
    have herr_lt : MeasureTheory.volume (FN \ K) +
        MeasureTheory.volume ((fun x : ℝ => 2 * x) ⁻¹' (FN \ K)) <
        MeasureTheory.volume (E n) := by
      calc MeasureTheory.volume (FN \ K) +
            MeasureTheory.volume ((fun x : ℝ => 2 * x) ⁻¹' (FN \ K))
          ≤ MeasureTheory.volume (FN \ K) + MeasureTheory.volume (FN \ K) :=
            add_le_add le_rfl hpre
        _ < MeasureTheory.volume (E n) / 2 + MeasureTheory.volume (E n) / 2 :=
            ENNReal.add_lt_add hKdiff hKdiff
        _ = MeasureTheory.volume (E n) := ENNReal.add_halves _
    by_contra hK0
    push Not at hK0
    have hKeq : MeasureTheory.volume (K ∩ (fun x : ℝ => 2 * x) ⁻¹' K) = 0 :=
      le_antisymm hK0 bot_le
    rw [hKeq, zero_add] at hle1
    exact not_lt_of_ge hle1 herr_lt
  obtain ⟨A, hAK, hAcard, hAsum⟩ := c7_nested_triple_shift_cantor hKc hKpos
  refine ⟨A, ?_, hAcard, ?_⟩
  · exact Set.Subset.trans hAK (Set.Subset.trans hKsub (Set.Subset.trans Set.inter_subset_left hFsub))
  · intro x hx y hy
    exact hFsub ((hKsub (hAsum x hx y hy)).1)

lemma c14_interval_pair_outer_measure_closure {S : Set ℝ} {a b : ℝ} (_hab : a < b)
    (hvol : 2 * MeasureTheory.volume (S ∩ Set.Ioo a b) +
      MeasureTheory.volume (S ∩ Set.Ioo (2 * a) (2 * b)) < ENNReal.ofReal (2 * (b - a))) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let N₁ : Set ℝ := MeasureTheory.toMeasurable MeasureTheory.volume (S ∩ Set.Ioo a b)
  let N₂ : Set ℝ := MeasureTheory.toMeasurable MeasureTheory.volume (S ∩ Set.Ioo (2 * a) (2 * b))
  let F₁ : Set ℝ := Set.Ioo a b \ N₁
  let F₂ : Set ℝ := Set.Ioo (2 * a) (2 * b) \ N₂
  have hF₁ : F₁ ⊆ Sᶜ := by
    intro x hx hxS
    exact hx.2 (MeasureTheory.subset_toMeasurable _ _ ⟨hxS, hx.1⟩)
  have hF₂ : F₂ ⊆ Sᶜ := by
    intro x hx hxS
    exact hx.2 (MeasureTheory.subset_toMeasurable _ _ ⟨hxS, hx.1⟩)
  have hm₁ : MeasurableSet F₁ := measurableSet_Ioo.diff (MeasureTheory.measurableSet_toMeasurable _ _)
  have hm₂ : MeasurableSet F₂ := measurableSet_Ioo.diff (MeasureTheory.measurableSet_toMeasurable _ _)
  have hpos : 0 < MeasureTheory.volume (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂) := by
    have hsub : Set.Ioo a b ⊆ (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂) ∪
        (N₁ ∪ (fun x : ℝ => 2 * x) ⁻¹' N₂) := by
      intro x hx
      by_cases hx1 : x ∈ N₁
      · exact Or.inr (Or.inl hx1)
      · by_cases hx2 : 2 * x ∈ N₂
        · exact Or.inr (Or.inr hx2)
        · refine Or.inl ⟨⟨hx, hx1⟩, ⟨?_, hx2⟩⟩
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hle : MeasureTheory.volume (Set.Ioo a b) ≤
        MeasureTheory.volume (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂) +
        (MeasureTheory.volume N₁ + MeasureTheory.volume ((fun x : ℝ => 2 * x) ⁻¹' N₂)) :=
      le_trans (MeasureTheory.measure_mono hsub)
        (le_trans (MeasureTheory.measure_union_le _ _)
          (add_le_add le_rfl (MeasureTheory.measure_union_le _ _)))
    have h2le : 2 * MeasureTheory.volume (Set.Ioo a b) ≤
        2 * MeasureTheory.volume (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂) +
        (2 * MeasureTheory.volume N₁ + 2 * MeasureTheory.volume ((fun x : ℝ => 2 * x) ⁻¹' N₂)) := by
      have hm' : (2 : ENNReal) * MeasureTheory.volume (Set.Ioo a b) ≤
          2 * (MeasureTheory.volume (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂) +
            (MeasureTheory.volume N₁ + MeasureTheory.volume ((fun x : ℝ => 2 * x) ⁻¹' N₂))) :=
        mul_le_mul le_rfl hle bot_le bot_le
      simpa only [mul_add] using hm'
    have hLHS : 2 * MeasureTheory.volume (Set.Ioo a b) = ENNReal.ofReal (2 * (b - a)) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [ENNReal.ofReal_ofNat]
    have hN1 : MeasureTheory.volume N₁ = MeasureTheory.volume (S ∩ Set.Ioo a b) :=
      MeasureTheory.measure_toMeasurable _
    have hN2 : 2 * MeasureTheory.volume ((fun x : ℝ => 2 * x) ⁻¹' N₂) =
        MeasureTheory.volume (S ∩ Set.Ioo (2 * a) (2 * b)) := by
      rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0),
        MeasureTheory.measure_toMeasurable, ← mul_assoc]
      have h2half : (2 : ENNReal) * ENNReal.ofReal |(2 : ℝ)⁻¹| = 1 := by
        have h : |(2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ := abs_of_nonneg (by norm_num)
        rw [h, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h2half, one_mul]
    rw [hLHS, hN1, hN2] at h2le
    by_contra h0
    push Not at h0
    have heq : MeasureTheory.volume (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂) = 0 :=
      le_antisymm h0 bot_le
    rw [heq, mul_zero, zero_add] at h2le
    exact not_lt_of_ge h2le hvol
  exact c14_compl_pair_pos_measure_closure hF₁ hF₂ hm₁ hm₂ hpos

lemma c14_addhom_surj_interval_pair_outer_measure_closure {S : Set ℝ}
    (f : ℝ →+ ℝ) (hsurj : Function.Surjective f) {a b : ℝ} (hab : a < b)
    (hvol : 2 * MeasureTheory.volume ((f '' S) ∩ Set.Ioo a b) +
      MeasureTheory.volume ((f '' S) ∩ Set.Ioo (2 * a) (2 * b)) < ENNReal.ofReal (2 * (b - a))) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c12_addhom_surj_pullback f hsurj (c14_interval_pair_outer_measure_closure hab hvol)

lemma c14_addhom_surj_compl_pair_pos_measure_closure {S F₁ F₂ : Set ℝ}
    (f : ℝ →+ ℝ) (hsurj : Function.Surjective f)
    (hF₁ : F₁ ⊆ (f '' S)ᶜ) (hF₂ : F₂ ⊆ (f '' S)ᶜ)
    (hm₁ : MeasurableSet F₁) (hm₂ : MeasurableSet F₂)
    (hpos : 0 < MeasureTheory.volume (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂)) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c12_addhom_surj_pullback f hsurj (c14_compl_pair_pos_measure_closure hF₁ hF₂ hm₁ hm₂ hpos)

lemma c14_addhom_surj_circle_half_measure_closure {S : Set ℝ}
    (f : ℝ →+ ℝ) (hsurj : Function.Surjective f)
    (hvol : 2 * MeasureTheory.volume ({y ∈ Set.Ioo (0 : ℝ) 1 | ∃ k : ℤ, y + (k : ℝ) ∈ f '' S}) < 1) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let E : Set ℝ := {y ∈ Set.Ioo (0 : ℝ) 1 | ∃ k : ℤ, y + (k : ℝ) ∈ f '' S}
  have h1 : MeasureTheory.volume ((f '' S) ∩ Set.Ioo (0 : ℝ) 1) ≤ MeasureTheory.volume E := by
    refine MeasureTheory.measure_mono ?_
    intro y hy
    refine ⟨hy.2, 0, ?_⟩
    simpa only [Int.cast_zero, add_zero] using hy.1
  have h2 : MeasureTheory.volume ((f '' S) ∩ Set.Ioo (2 * (0 : ℝ)) (2 * 1)) ≤
      2 * MeasureTheory.volume E := by
    have hsub : (f '' S) ∩ Set.Ioo (2 * (0 : ℝ)) (2 * 1) ⊆
        E ∪ (({1} : Set ℝ) ∪ (fun x : ℝ => x + (-1)) ⁻¹' E) := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.2.1]
      have hy2 : y < 2 := by linarith [hy.2.2]
      rcases lt_trichotomy y 1 with hlt | rfl | hgt
      · refine Or.inl ⟨⟨hy0, hlt⟩, 0, ?_⟩
        simpa only [Int.cast_zero, add_zero] using hy.1
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ?_)
        change y + (-1) ∈ E
        refine ⟨⟨by linarith, by linarith⟩, 1, ?_⟩
        have heq : y + (-1) + ((1 : ℤ) : ℝ) = y := by push_cast; ring
        rw [heq]
        exact hy.1
    have hle : MeasureTheory.volume ((f '' S) ∩ Set.Ioo (2 * (0 : ℝ)) (2 * 1)) ≤
        MeasureTheory.volume E +
        (MeasureTheory.volume ({1} : Set ℝ) +
          MeasureTheory.volume ((fun x : ℝ => x + (-1)) ⁻¹' E)) :=
      le_trans (MeasureTheory.measure_mono hsub)
        (le_trans (MeasureTheory.measure_union_le E _)
          (add_le_add le_rfl (MeasureTheory.measure_union_le ({1} : Set ℝ) _)))
    have hshift : MeasureTheory.volume ((fun x : ℝ => x + (-1)) ⁻¹' E) = MeasureTheory.volume E :=
      MeasureTheory.measure_preimage_add_right MeasureTheory.volume (-1 : ℝ) E
    have hsing : MeasureTheory.volume ({1} : Set ℝ) = 0 := Real.volume_singleton
    rw [hshift, hsing, zero_add, ← two_mul] at hle
    exact hle
  have hpair : 2 * MeasureTheory.volume ((f '' S) ∩ Set.Ioo (0 : ℝ) 1) +
      MeasureTheory.volume ((f '' S) ∩ Set.Ioo (2 * (0 : ℝ)) (2 * 1)) <
      ENNReal.ofReal (2 * ((1 : ℝ) - 0)) := by
    have hle : 2 * MeasureTheory.volume ((f '' S) ∩ Set.Ioo (0 : ℝ) 1) +
        MeasureTheory.volume ((f '' S) ∩ Set.Ioo (2 * (0 : ℝ)) (2 * 1)) ≤
        2 * (2 * MeasureTheory.volume E) := by
      calc 2 * MeasureTheory.volume ((f '' S) ∩ Set.Ioo (0 : ℝ) 1) +
            MeasureTheory.volume ((f '' S) ∩ Set.Ioo (2 * (0 : ℝ)) (2 * 1))
          ≤ 2 * MeasureTheory.volume E + 2 * MeasureTheory.volume E :=
            add_le_add (mul_le_mul le_rfl h1 bot_le bot_le) h2
        _ = 2 * (2 * MeasureTheory.volume E) := (two_mul _).symm
    have hlt : 2 * (2 * MeasureTheory.volume E) < ENNReal.ofReal (2 * ((1 : ℝ) - 0)) := by
      have h2eq : ENNReal.ofReal (2 * ((1 : ℝ) - 0)) = (2 : ENNReal) * 1 := by
        norm_num
      rw [h2eq]
      have hmul := ENNReal.mul_lt_mul_left (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤) hvol
      simpa only [mul_comm] using hmul
    exact lt_of_le_of_lt hle hlt
  exact c14_addhom_surj_interval_pair_outer_measure_closure f hsurj (by norm_num : (0 : ℝ) < 1) hpair

lemma c14_interval_pair_meager_closure {S : Set ℝ} {a b : ℝ} (hab : a < b)
    (hm₁ : IsMeagre (S ∩ Set.Ioo a b))
    (hm₂ : IsMeagre (S ∩ Set.Ioo (2 * a) (2 * b))) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have hres : ((S ∩ Set.Ioo a b) ∪ (S ∩ Set.Ioo (2 * a) (2 * b)))ᶜ ∈ residual ℝ := by
    rw [Set.compl_union]
    exact Filter.inter_mem hm₁ hm₂
  obtain ⟨G, hGsub, hGδ, hGdense⟩ := mem_residual.mp hres
  obtain ⟨U, hUopen, hGeq⟩ := hGδ.eq_iInter_nat
  let V : ℕ → Set ℝ := fun n => ⋂ i ∈ Finset.range (n + 1), U i
  have hVopen : ∀ n : ℕ, IsOpen (V n) := fun n =>
    isOpen_biInter_finset (fun i _ => hUopen i)
  have hVdense : ∀ n : ℕ, Dense (V n) := by
    intro n
    have hsub : G ⊆ V n := by
      rw [hGeq]
      intro x hx
      simp only [V, Set.mem_iInter]
      intro i _
      exact Set.mem_iInter.mp hx i
    exact hGdense.mono hsub
  let State : ℕ → Type := fun n =>
    { p : (Fin (2 ^ n) → ℝ) × (Fin (2 ^ n) → ℝ) // ∀ i, p.1 i < p.2 i }
  let step : ∀ n : ℕ, State n → State (n + 1) := fun n st =>
    let hex := c9_mycielski_step (hVopen n) (hVdense n) st.1.1 st.1.2 st.2
    let a' := Classical.choose hex
    let hex2 := Classical.choose_spec hex
    let b' := Classical.choose hex2
    let hspec := Classical.choose_spec hex2
    ⟨(a', b'), hspec.1⟩
  let seq : ∀ n : ℕ, State n := Nat.rec
    ⟨(fun _ => a, fun _ => b), fun _ => hab⟩ step
  let L : ∀ n : ℕ, Fin (2 ^ n) → ℝ := fun n => (seq n).1.1
  let R : ∀ n : ℕ, Fin (2 ^ n) → ℝ := fun n => (seq n).1.2
  have hLR : ∀ n i, L n i < R n i := fun n => (seq n).2
  have hstep_spec : ∀ n : ℕ,
      (∀ k, L (n + 1) k < R (n + 1) k) ∧
      (∀ k, Set.Ioo (L (n + 1) k) (R (n + 1) k) ⊆ V n) ∧
      (∀ k₁ k₂, ∀ x ∈ Set.Ioo (L (n + 1) k₁) (R (n + 1) k₁),
        ∀ y ∈ Set.Ioo (L (n + 1) k₂) (R (n + 1) k₂), x + y ∈ V n) ∧
      (∀ (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))), k.val = 2 * i.val →
        L n i < L (n + 1) k ∧ R (n + 1) k < (L n i + R n i) / 2) ∧
      (∀ (i : Fin (2 ^ n)) (k : Fin (2 ^ (n + 1))), k.val = 2 * i.val + 1 →
        (L n i + R n i) / 2 < L (n + 1) k ∧ R (n + 1) k < R n i) := by
    intro n
    exact Classical.choose_spec (Classical.choose_spec
      (c9_mycielski_step (hVopen n) (hVdense n) (seq n).1.1 (seq n).1.2 (seq n).2))
  let idx : (ℕ → Bool) → ∀ n : ℕ, Fin (2 ^ n) := fun σ n =>
    Nat.rec ⟨0, by simp⟩ (fun k i =>
      if σ k then ⟨2 * i.val + 1, by have := i.isLt; rw [pow_succ]; omega⟩
      else ⟨2 * i.val, by have := i.isLt; rw [pow_succ]; omega⟩) n
  have hnest : ∀ σ n, L n (idx σ n) < L (n + 1) (idx σ (n + 1)) ∧
      R (n + 1) (idx σ (n + 1)) < R n (idx σ n) := by
    intro σ n
    have hspec := hstep_spec n
    have hmid := hLR n (idx σ n)
    cases hσ : σ n
    · have hk : (idx σ (n + 1)).val = 2 * (idx σ n).val := by simp [idx, hσ]
      obtain ⟨h1, h2⟩ := hspec.2.2.2.1 (idx σ n) (idx σ (n + 1)) hk
      exact ⟨h1, by linarith⟩
    · have hk : (idx σ (n + 1)).val = 2 * (idx σ n).val + 1 := by simp [idx, hσ]
      obtain ⟨h1, h2⟩ := hspec.2.2.2.2 (idx σ n) (idx σ (n + 1)) hk
      exact ⟨by linarith, h2⟩
  have hnonempty : ∀ σ : ℕ → Bool, (⋂ n : ℕ, Set.Icc (L n (idx σ n)) (R n (idx σ n))).Nonempty := by
    intro σ
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => Set.Icc (L n (idx σ n)) (R n (idx σ n))) ?_ ?_ isCompact_Icc (fun _ => isClosed_Icc)
    · intro n x hx
      obtain ⟨h1, h2⟩ := hnest σ n
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro n
      exact ⟨L n (idx σ n), le_rfl, le_of_lt (hLR n (idx σ n))⟩
  let φ : (ℕ → Bool) → ℝ := fun σ => Classical.choose (hnonempty σ)
  have hφ_mem : ∀ σ n, φ σ ∈ Set.Icc (L n (idx σ n)) (R n (idx σ n)) := fun σ n =>
    Set.mem_iInter.mp (Classical.choose_spec (hnonempty σ)) n
  have hφ_Ioo : ∀ σ n, φ σ ∈ Set.Ioo (L n (idx σ n)) (R n (idx σ n)) := by
    intro σ n
    obtain ⟨h1, h2⟩ := hnest σ n
    have hnext := hφ_mem σ (n + 1)
    exact ⟨by linarith [hnext.1], by linarith [hnext.2]⟩
  have hφ_in_ab : ∀ σ, φ σ ∈ Set.Ioo a b := fun σ => hφ_Ioo σ 0
  have hφ_inj : Function.Injective φ := by
    intro σ τ hEq
    by_contra hne
    have hex : ∃ n : ℕ, σ n ≠ τ n := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let m := Nat.find hex
    have hm_ne : σ m ≠ τ m := Nat.find_spec hex
    have hsame : ∀ k < m, σ k = τ k := fun k hk => by
      by_contra h
      exact Nat.find_min hex hk h
    have hidx_eq : idx σ m = idx τ m := by
      have hgen : ∀ k ≤ m, idx σ k = idx τ k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hkm
          have hprev := ih (by omega)
          have hsk : σ k = τ k := hsame k (by omega)
          simp only [idx, hprev, hsk]
      exact hgen m le_rfl
    have hspec := hstep_spec m
    have hφσ := hφ_Ioo σ (m + 1)
    have hφτ := hφ_Ioo τ (m + 1)
    cases hσm : σ m <;> cases hτm : τ m
    · exact hm_ne (hσm.trans hτm.symm)
    · have hk1 : (idx σ (m + 1)).val = 2 * (idx σ m).val := by simp [idx, hσm]
      have hk2 : (idx τ (m + 1)).val = 2 * (idx τ m).val + 1 := by simp [idx, hτm]
      have h1 := (hspec.2.2.2.1 (idx σ m) (idx σ (m + 1)) hk1).2
      have h2 := (hspec.2.2.2.2 (idx τ m) (idx τ (m + 1)) hk2).1
      rw [← hidx_eq] at h2
      linarith [hφσ.2, hφτ.1, hEq]
    · have hk1 : (idx σ (m + 1)).val = 2 * (idx σ m).val + 1 := by simp [idx, hσm]
      have hk2 : (idx τ (m + 1)).val = 2 * (idx τ m).val := by simp [idx, hτm]
      have h1 := (hspec.2.2.2.2 (idx σ m) (idx σ (m + 1)) hk1).1
      have h2 := (hspec.2.2.2.1 (idx τ m) (idx τ (m + 1)) hk2).2
      rw [← hidx_eq] at h2
      linarith [hφσ.1, hφτ.2, hEq]
    · exact hm_ne (hσm.trans hτm.symm)
  refine ⟨Set.range φ, ?_, ?_, ?_⟩
  · rintro _ ⟨σ, rfl⟩ hxS
    have hGmem : φ σ ∈ G := by
      rw [hGeq]
      refine Set.mem_iInter.mpr fun n => ?_
      have hVn : φ σ ∈ V n := (hstep_spec n).2.1 (idx σ (n + 1)) (hφ_Ioo σ (n + 1))
      exact (Set.mem_iInter₂.mp hVn) n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hGsub hGmem (Or.inl ⟨hxS, hφ_in_ab σ⟩)
  · rw [Cardinal.mk_range_eq φ hφ_inj]
    simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_bool,
      Cardinal.mk_denumerable, Cardinal.lift_id, Nat.cast_ofNat, Cardinal.two_power_aleph0]
  · rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ hsumS
    have hGmem : φ σ + φ τ ∈ G := by
      rw [hGeq]
      refine Set.mem_iInter.mpr fun n => ?_
      have hVn : φ σ + φ τ ∈ V n :=
        (hstep_spec n).2.2.1 (idx σ (n + 1)) (idx τ (n + 1))
          (φ σ) (hφ_Ioo σ (n + 1)) (φ τ) (hφ_Ioo τ (n + 1))
      exact (Set.mem_iInter₂.mp hVn) n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have h2ab : φ σ + φ τ ∈ Set.Ioo (2 * a) (2 * b) := by
      have h1 := hφ_in_ab σ
      have h2 := hφ_in_ab τ
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    exact hGsub hGmem (Or.inr ⟨hsumS, h2ab⟩)

lemma c14_addhom_surj_interval_pair_meager_closure {S : Set ℝ}
    (f : ℝ →+ ℝ) (hsurj : Function.Surjective f) {a b : ℝ} (hab : a < b)
    (hm₁ : IsMeagre ((f '' S) ∩ Set.Ioo a b))
    (hm₂ : IsMeagre ((f '' S) ∩ Set.Ioo (2 * a) (2 * b))) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c12_addhom_surj_pullback f hsurj (c14_interval_pair_meager_closure hab hm₁ hm₂)

lemma c14_compl_pair_baire_closure {S B₁ B₂ U₁ U₂ : Set ℝ}
    (hB₁ : B₁ ⊆ Sᶜ) (hB₂ : B₂ ⊆ Sᶜ)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hBP₁ : IsMeagre (symmDiff B₁ U₁))
    (hBP₂ : IsMeagre (symmDiff B₂ U₂))
    (hnm : ¬ IsMeagre (B₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' B₂)) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let W : Set ℝ := U₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' U₂
  have hWopen : IsOpen W :=
    hU₁.inter (hU₂.preimage (continuous_const.mul continuous_id))
  have hWne : W.Nonempty := by
    by_contra hWempty
    rw [Set.not_nonempty_iff_eq_empty] at hWempty
    have hpre : IsMeagre ((fun x : ℝ => 2 * x) ⁻¹' (symmDiff B₂ U₂)) := by
      change ((fun x : ℝ => 2 * x) ⁻¹' (symmDiff B₂ U₂))ᶜ ∈ residual ℝ
      obtain ⟨G, hGsub, hGδ, hGdense⟩ := mem_residual.mp hBP₂
      let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (2 : ℝ) (by norm_num)
      have he_eq : (e : ℝ → ℝ) = fun x : ℝ => 2 * x := rfl
      refine mem_residual.mpr ⟨e ⁻¹' G, ?_, hGδ.preimage e.continuous, ?_⟩
      · intro x hx
        exact hGsub hx
      · rw [dense_iff_inter_open]
        intro O hO hOne
        have heO : IsOpen (e '' O) := e.isOpenMap O hO
        have heOne : (e '' O).Nonempty := hOne.image e
        obtain ⟨y, hyO, hyG⟩ := dense_iff_inter_open.mp hGdense (e '' O) heO heOne
        obtain ⟨x, hxO, rfl⟩ := hyO
        exact ⟨x, hxO, hyG⟩
    have hunion : ((symmDiff B₁ U₁) ∪ (fun x : ℝ => 2 * x) ⁻¹' (symmDiff B₂ U₂))ᶜ ∈ residual ℝ := by
      rw [Set.compl_union]
      exact Filter.inter_mem hBP₁ hpre
    have hsub : B₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' B₂ ⊆
        (symmDiff B₁ U₁) ∪ (fun x : ℝ => 2 * x) ⁻¹' (symmDiff B₂ U₂) := by
      intro x hx
      by_cases hxU₁ : x ∈ U₁
      · by_cases h2xU₂ : 2 * x ∈ U₂
        · have hxW : x ∈ W := ⟨hxU₁, h2xU₂⟩
          rw [hWempty] at hxW
          exact False.elim hxW
        · exact Or.inr (Or.inl ⟨hx.2, h2xU₂⟩)
      · exact Or.inl (Or.inl ⟨hx.1, hxU₁⟩)
    exact hnm (Filter.mem_of_superset hunion (Set.compl_subset_compl.mpr hsub))
  obtain ⟨a, b, hab, hIoo⟩ := hWopen.exists_Ioo_subset hWne
  have hm₁ : IsMeagre (S ∩ Set.Ioo a b) := by
    have hsub : S ∩ Set.Ioo a b ⊆ symmDiff B₁ U₁ := by
      intro x hx
      refine Or.inr ⟨(hIoo hx.2).1, ?_⟩
      intro hxB₁
      exact hB₁ hxB₁ hx.1
    exact Filter.mem_of_superset hBP₁ (Set.compl_subset_compl.mpr hsub)
  have hm₂ : IsMeagre (S ∩ Set.Ioo (2 * a) (2 * b)) := by
    have hsub : S ∩ Set.Ioo (2 * a) (2 * b) ⊆ symmDiff B₂ U₂ := by
      intro y hy
      have hyhalf : y / 2 ∈ Set.Ioo a b := ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
      have hyU₂ : y ∈ U₂ := by
        have h := (hIoo hyhalf).2
        change 2 * (y / 2) ∈ U₂ at h
        have heq : 2 * (y / 2) = y := by ring
        rwa [heq] at h
      refine Or.inr ⟨hyU₂, ?_⟩
      intro hyB₂
      exact hB₂ hyB₂ hy.1
    exact Filter.mem_of_superset hBP₂ (Set.compl_subset_compl.mpr hsub)
  exact c14_interval_pair_meager_closure hab hm₁ hm₂

lemma c14_addhom_surj_compl_pair_baire_closure {S B₁ B₂ U₁ U₂ : Set ℝ}
    (f : ℝ →+ ℝ) (hsurj : Function.Surjective f)
    (hB₁ : B₁ ⊆ (f '' S)ᶜ) (hB₂ : B₂ ⊆ (f '' S)ᶜ)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hBP₁ : IsMeagre (symmDiff B₁ U₁))
    (hBP₂ : IsMeagre (symmDiff B₂ U₂))
    (hnm : ¬ IsMeagre (B₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' B₂)) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c12_addhom_surj_pullback f hsurj (c14_compl_pair_baire_closure hB₁ hB₂ hU₁ hU₂ hBP₁ hBP₂ hnm)

def c14_ResidualCore (M : Set ℝ) : Prop :=
  c13_ResidualCore M ∧
  (∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ F₁ F₂ : Set ℝ,
    F₁ ⊆ (f '' M)ᶜ → F₂ ⊆ (f '' M)ᶜ → MeasurableSet F₁ → MeasurableSet F₂ →
    MeasureTheory.volume (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂) = 0) ∧
  (∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ a b : ℝ, a < b →
    ENNReal.ofReal (2 * (b - a)) ≤
      2 * MeasureTheory.volume ((f '' M) ∩ Set.Ioo a b) +
      MeasureTheory.volume ((f '' M) ∩ Set.Ioo (2 * a) (2 * b))) ∧
  (∀ (f : ℝ →+ ℝ), Function.Surjective f →
    1 ≤ 2 * MeasureTheory.volume ({y ∈ Set.Ioo (0 : ℝ) 1 | ∃ k : ℤ, y + (k : ℝ) ∈ f '' M})) ∧
  (∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ a b : ℝ, a < b →
    ¬ IsMeagre ((f '' M) ∩ Set.Ioo a b) ∨ ¬ IsMeagre ((f '' M) ∩ Set.Ioo (2 * a) (2 * b))) ∧
  (∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ B₁ B₂ U₁ U₂ : Set ℝ,
    B₁ ⊆ (f '' M)ᶜ → B₂ ⊆ (f '' M)ᶜ → IsOpen U₁ → IsOpen U₂ →
    IsMeagre (symmDiff B₁ U₁) → IsMeagre (symmDiff B₂ U₂) →
    IsMeagre (B₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' B₂))

lemma c14_residual13_to_c14_or_closure {M : Set ℝ} (hM13 : c13_ResidualCore M) :
    c14_ResidualCore M ∨
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M := by
  by_cases h1 : ∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ F₁ F₂ : Set ℝ,
      F₁ ⊆ (f '' M)ᶜ → F₂ ⊆ (f '' M)ᶜ → MeasurableSet F₁ → MeasurableSet F₂ →
      MeasureTheory.volume (F₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' F₂) = 0
  · by_cases h2 : ∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ a b : ℝ, a < b →
        ENNReal.ofReal (2 * (b - a)) ≤
          2 * MeasureTheory.volume ((f '' M) ∩ Set.Ioo a b) +
          MeasureTheory.volume ((f '' M) ∩ Set.Ioo (2 * a) (2 * b))
    · by_cases h3 : ∀ (f : ℝ →+ ℝ), Function.Surjective f →
          1 ≤ 2 * MeasureTheory.volume ({y ∈ Set.Ioo (0 : ℝ) 1 | ∃ k : ℤ, y + (k : ℝ) ∈ f '' M})
      · by_cases h4 : ∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ a b : ℝ, a < b →
            ¬ IsMeagre ((f '' M) ∩ Set.Ioo a b) ∨ ¬ IsMeagre ((f '' M) ∩ Set.Ioo (2 * a) (2 * b))
        · by_cases h5 : ∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ B₁ B₂ U₁ U₂ : Set ℝ,
              B₁ ⊆ (f '' M)ᶜ → B₂ ⊆ (f '' M)ᶜ → IsOpen U₁ → IsOpen U₂ →
              IsMeagre (symmDiff B₁ U₁) → IsMeagre (symmDiff B₂ U₂) →
              IsMeagre (B₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' B₂)
          · exact Or.inl ⟨hM13, h1, h2, h3, h4, h5⟩
          · push Not at h5
            obtain ⟨f, hsurj, B₁, B₂, U₁, U₂, hB₁, hB₂, hU₁, hU₂, hBP₁, hBP₂, hnm⟩ := h5
            exact Or.inr (c14_addhom_surj_compl_pair_baire_closure f hsurj hB₁ hB₂ hU₁ hU₂ hBP₁ hBP₂ hnm)
        · push Not at h4
          obtain ⟨f, hsurj, a, b, hab, hm₁, hm₂⟩ := h4
          exact Or.inr (c14_addhom_surj_interval_pair_meager_closure f hsurj hab hm₁ hm₂)
      · push Not at h3
        obtain ⟨f, hsurj, hvol⟩ := h3
        exact Or.inr (c14_addhom_surj_circle_half_measure_closure f hsurj hvol)
    · push Not at h2
      obtain ⟨f, hsurj, a, b, hab, hvol⟩ := h2
      exact Or.inr (c14_addhom_surj_interval_pair_outer_measure_closure f hsurj hab hvol)
  · push Not at h1
    obtain ⟨f, hsurj, F₁, F₂, hF₁, hF₂, hm₁, hm₂, hne⟩ := h1
    exact Or.inr (c14_addhom_surj_compl_pair_pos_measure_closure f hsurj hF₁ hF₂ hm₁ hm₂ (pos_iff_ne_zero.mpr hne))

lemma c14_target_of_open_gap
    (h_gap : ∀ M : Set ℝ, c14_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  refine c13_target_of_open_gap ?_
  intro M hM13
  rcases c14_residual13_to_c14_or_closure hM13 with hM14 | hclose
  · exact h_gap M hM14
  · exact hclose

lemma c15_biclique_diff_inter_closure {S X Y : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hYne : Y.Nonempty)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ S)
    (hcard : Cardinal.mk ↑({d : ℝ | (∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ - x₂ = d) ∧
        (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ - y₂ = d)}) = Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S := by
  let A : Set ℝ := {d : ℝ | (∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ - x₂ = d) ∧
      (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ - y₂ = d)}
  refine ⟨A, ?_, hcard, ?_⟩
  · intro d hd hdS
    rcases hd.1 with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases hYne with ⟨y₀, hy₀⟩
    have h1 : x₁ + y₀ ∈ S := hXY x₁ hx₁ y₀ hy₀
    have h2 : x₂ + y₀ ∈ S := hXY x₂ hx₂ y₀ hy₀
    have h3 : (x₁ - x₂) + (x₂ + y₀) = x₁ + y₀ := by ring
    exact hS _ hdS _ h2 (by rw [h3]; exact h1)
  · intro a ha b hb habS
    rcases ha.1 with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases hb.2 with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have h1 : x₁ + y₁ ∈ S := hXY x₁ hx₁ y₁ hy₁
    have h2 : x₂ + y₂ ∈ S := hXY x₂ hx₂ y₂ hy₂
    have h3 : ((x₁ - x₂) + (y₁ - y₂)) + (x₂ + y₂) = x₁ + y₁ := by ring
    exact hS _ habS _ h2 (by rw [h3]; exact h1)

lemma c15_addhom_surj_group_pullback {G : Type} [AddCommGroup G] {S : Set ℝ}
    (f : ℝ →+ G) (hsurj : Function.Surjective f)
    (hB : ∃ B ⊆ (f '' S)ᶜ, Cardinal.mk ↑B = Cardinal.continuum ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ f '' S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases hB with ⟨B, hBsub, hBcard, hBsum⟩
  choose g hg using hsurj
  refine ⟨g '' B, ?_, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩ hmem
    exact hBsub hb ⟨g b, hmem, hg b⟩
  · have hg_inj : Function.Injective g := by
      intro x y hxy
      have := congrArg f hxy
      rw [hg, hg] at this
      exact this
    rw [Cardinal.mk_image_eq hg_inj, hBcard]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hsum
    apply hBsum x hx y hy
    refine ⟨g x + g y, hsum, ?_⟩
    rw [map_add, hg, hg]

lemma c16_test_rc14_sf {M : Set ℝ} (h : c14_ResidualCore M) :
    ∀ a ∈ M, ∀ b ∈ M, a + b ∉ M := h.1.1.1.1.1.1.1.1

lemma c16_card_union_image_prod_lt {A B C : Set ℝ} (f : ℝ × ℝ → ℝ)
    (hA : Cardinal.mk ↑A < Cardinal.continuum)
    (hB : Cardinal.mk ↑B < Cardinal.continuum)
    (hC : Cardinal.mk ↑C < Cardinal.continuum) :
    Cardinal.mk ↑(A ∪ f '' (B ×ˢ C)) < Cardinal.continuum := by
  have hprod : Cardinal.mk ↑(B ×ˢ C) < Cardinal.continuum := by
    rw [Cardinal.mk_congr (Equiv.Set.prod B C), Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hB hC
  have himg : Cardinal.mk ↑(f '' (B ×ˢ C)) < Cardinal.continuum :=
    lt_of_le_of_lt Cardinal.mk_image_le hprod
  exact lt_of_le_of_lt (Cardinal.mk_union_le A (f '' (B ×ˢ C)))
    (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hA himg)

lemma c16_half_set_dichotomy_closure {S U V W W₀ W₁ : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hVV : ∀ x ∈ V, ∀ y ∈ V, x + y ∈ U)
    (hW_sub : W ⊆ V)
    (hWW₀ : ∀ x ∈ W, ∀ t ∈ W₀, x + t ∈ V)
    (hW₁_sub : W₁ ⊆ W₀)
    (hW₁_add : ∀ x ∈ W₁, ∀ y ∈ W₁, x + y ∈ W₀)
    (hW_card : Cardinal.mk ↑W = Cardinal.continuum)
    (hW₁_card : Cardinal.mk ↑W₁ = Cardinal.continuum)
    (hU_sparse : Cardinal.mk ↑(U ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  have hle : Cardinal.mk ↑(V \ S) ≤ Cardinal.continuum :=
    le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hW₀_sub : W₀ ⊆ Sᶜ := by
      intro t ht
      have hbad : Cardinal.mk ↑((V \ S) ∪ (fun y => y - t) '' (V \ S)) < Cardinal.continuum :=
        lt_of_le_of_lt (Cardinal.mk_union_le _ _)
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt
            (lt_of_le_of_lt Cardinal.mk_image_le hlt))
      have hne : (W \ ((V \ S) ∪ (fun y => y - t) '' (V \ S))).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have hW_le := Cardinal.mk_le_mk_of_subset hempty
        rw [hW_card] at hW_le
        exact not_lt_of_ge hW_le hbad
      rcases hne with ⟨x, hxW, hxnot⟩
      have hxV : x ∈ V := hW_sub hxW
      have hxS : x ∈ S := by
        by_contra hxnotS
        exact hxnot (Or.inl ⟨hxV, hxnotS⟩)
      have hxtV : x + t ∈ V := hWW₀ x hxW t ht
      have hxtS : x + t ∈ S := by
        by_contra hxtnotS
        exact hxnot (Or.inr ⟨x + t, ⟨hxtV, hxtnotS⟩, by ring⟩)
      have hsub := c1_sub_not_mem hS (x + t) hxtS x hxS
      have hring : x + t - x = t := by ring
      rwa [hring] at hsub
    refine ⟨W₁, Set.Subset.trans hW₁_sub hW₀_sub, hW₁_card, ?_⟩
    intro x hx y hy
    exact hW₀_sub (hW₁_add x hx y hy)
  · refine c13_almost_sumfree_subset_closure heq ?_ ?_
    · have h_empty : (V \ S) ∩ S = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
        intro ⟨_, hnotS⟩ hS'
        exact hnotS hS'
      rw [h_empty]
      exact c13_mk_empty_lt_continuum
    · have hsub : Set.image2 (· + ·) (V \ S) (V \ S) ∩ S ⊆ U ∩ S := by
        rintro z ⟨⟨x, hx, y, hy, rfl⟩, hzS⟩
        exact ⟨hVV x hx.1 y hy.1, hzS⟩
      exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) hU_sparse

lemma c16_single_interval_sparse_closure {S : Set ℝ} {a b : ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hab : a < b)
    (hsparse : Cardinal.mk ↑(Set.Ioo a b ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let δ : ℝ := (b - a) / 8
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  refine c16_half_set_dichotomy_closure hS
    (U := Set.Ioo a b)
    (V := Set.Ioo (a / 2) (b / 2))
    (W := Set.Ioo ((3 * a + b) / 8) ((a + 3 * b) / 8))
    (W₀ := Set.Ioo (-δ) δ)
    (W₁ := Set.Ioo (-(δ / 2)) (δ / 2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsparse
  · intro x hx y hy; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · intro x hx; constructor <;> linarith [hx.1, hx.2]
  · intro x hx t ht; dsimp only [δ] at ht; constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
  · intro x hx; constructor <;> linarith [hx.1, hx.2, hδ]
  · intro x hx y hy; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · exact Cardinal.mk_Ioo_real (by linarith)
  · exact Cardinal.mk_Ioo_real (by linarith)

lemma c16_not_dense_closure {S : Set ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hnd : ¬ Dense S) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rw [Dense] at hnd
  push Not at hnd
  rcases hnd with ⟨x, hx⟩
  have hopen : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
  rw [Metric.isOpen_iff] at hopen
  rcases hopen x hx with ⟨ε, hε, hball⟩
  have h_empty : Set.Ioo (x - ε) (x + ε) ∩ S = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hyS
    have hdist : dist y x < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    exact hball hdist (subset_closure hyS)
  refine c16_single_interval_sparse_closure hS (a := x - ε) (b := x + ε) (by linarith) ?_
  rw [h_empty]
  exact c13_mk_empty_lt_continuum

lemma c16_addhom_surj_single_interval_sparse_closure {S : Set ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (f : ℝ →+ ℝ) (hsurj : Function.Surjective f)
    {a b : ℝ} (hab : a < b)
    (hsparse : Cardinal.mk ↑((f ⁻¹' Set.Ioo a b) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let δ : ℝ := (b - a) / 8
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hmk : ∀ p q : ℝ, p < q → Cardinal.mk ↑(f ⁻¹' Set.Ioo p q) = Cardinal.continuum := by
    intro p q hpq
    apply le_antisymm
    · exact le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le
    · rw [← Cardinal.mk_Ioo_real hpq]
      let g : ℝ → ℝ := fun y => Classical.choose (hsurj y)
      have hg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
      refine Cardinal.mk_le_of_injective
        (f := fun y : Set.Ioo p q => (⟨g y.1, by simp only [Set.mem_preimage, hg]; exact y.2⟩ : f ⁻¹' Set.Ioo p q)) ?_
      intro y₁ y₂ h
      apply Subtype.ext
      have h' : g y₁.1 = g y₂.1 := congrArg Subtype.val h
      have hf := congrArg f h'
      rwa [hg, hg] at hf
  refine c16_half_set_dichotomy_closure hS
    (U := f ⁻¹' Set.Ioo a b)
    (V := f ⁻¹' Set.Ioo (a / 2) (b / 2))
    (W := f ⁻¹' Set.Ioo ((3 * a + b) / 8) ((a + 3 * b) / 8))
    (W₀ := f ⁻¹' Set.Ioo (-δ) δ)
    (W₁ := f ⁻¹' Set.Ioo (-(δ / 2)) (δ / 2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsparse
  · intro x hx y hy
    simp only [Set.mem_preimage, map_add, Set.mem_Ioo] at hx hy ⊢
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · intro x hx
    simp only [Set.mem_preimage, Set.mem_Ioo] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  · intro x hx t ht
    simp only [Set.mem_preimage, map_add, Set.mem_Ioo] at hx ht ⊢
    dsimp only [δ] at ht
    constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
  · intro x hx
    simp only [Set.mem_preimage, Set.mem_Ioo] at hx ⊢
    constructor <;> linarith [hx.1, hx.2, hδ]
  · intro x hx y hy
    simp only [Set.mem_preimage, map_add, Set.mem_Ioo] at hx hy ⊢
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · exact hmk _ _ (by linarith)
  · exact hmk _ _ (by linarith)

lemma c16_subgroup_coset_sparse_closure {S : Set ℝ} {H : AddSubgroup ℝ} {a : ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hH : Cardinal.mk ↑(H : Set ℝ) = Cardinal.continuum)
    (hsparse : Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  refine c16_half_set_dichotomy_closure hS
    (U := (fun h => a + h) '' (H : Set ℝ))
    (V := (fun h => a / 2 + h) '' (H : Set ℝ))
    (W := (fun h => a / 2 + h) '' (H : Set ℝ))
    (W₀ := (H : Set ℝ))
    (W₁ := (H : Set ℝ))
    ?_ Set.Subset.rfl ?_ Set.Subset.rfl ?_ ?_ hH hsparse
  · rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩
    exact ⟨h₁ + h₂, H.add_mem hh₁ hh₂, by ring⟩
  · rintro _ ⟨h₁, hh₁, rfl⟩ t ht
    exact ⟨h₁ + t, H.add_mem hh₁ ht, by ring⟩
  · intro x hx y hy
    exact H.add_mem hx hy
  · rw [Cardinal.mk_image_eq (add_right_injective (a / 2)), hH]

lemma c16_subgroup_coset_cosparse_closure {S : Set ℝ} {H : AddSubgroup ℝ} {a : ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hH : Cardinal.mk ↑(H : Set ℝ) = Cardinal.continuum)
    (hcosparse : Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) \ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let V : Set ℝ := (fun h => a + h) '' (H : Set ℝ)
  have hV_card : Cardinal.mk ↑V = Cardinal.continuum := by
    dsimp only [V]
    rw [Cardinal.mk_image_eq (add_right_injective a), hH]
  have hH_sub : (H : Set ℝ) ⊆ Sᶜ := by
    intro t ht
    have hbad : Cardinal.mk ↑((V \ S) ∪ (fun y => y - t) '' (V \ S)) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_union_le _ _)
        (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hcosparse
          (lt_of_le_of_lt Cardinal.mk_image_le hcosparse))
    have hne : (V \ ((V \ S) ∪ (fun y => y - t) '' (V \ S))).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hV_le := Cardinal.mk_le_mk_of_subset hempty
      rw [hV_card] at hV_le
      exact not_lt_of_ge hV_le hbad
    rcases hne with ⟨x, hxV, hxnot⟩
    have hxS : x ∈ S := by
      by_contra hxnotS
      exact hxnot (Or.inl ⟨hxV, hxnotS⟩)
    have hxtV : x + t ∈ V := by
      rcases hxV with ⟨h₁, hh₁, rfl⟩
      exact ⟨h₁ + t, H.add_mem hh₁ ht, by ring⟩
    have hxtS : x + t ∈ S := by
      by_contra hxtnotS
      exact hxnot (Or.inr ⟨x + t, ⟨hxtV, hxtnotS⟩, by ring⟩)
    have hsub := c1_sub_not_mem hS (x + t) hxtS x hxS
    have hring : x + t - x = t := by ring
    rwa [hring] at hsub
  refine ⟨(H : Set ℝ), hH_sub, hH, ?_⟩
  intro x hx y hy
  exact hH_sub (H.add_mem hx hy)

def c16_bohrBox (n : ℕ) (c : Fin n → ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {v | ∀ i, ∃ k : ℤ, |v i - c i - (k : ℝ)| < ε}

lemma c16_shifted_bohr_sparse_closure {S : Set ℝ} {n : ℕ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (f : ℝ →+ (Fin n → ℝ)) (hsurj : Function.Surjective f)
    (c : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsparse : Cardinal.mk ↑((f ⁻¹' c16_bohrBox n c ε) ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hn : n = 0
  · subst hn
    have hsub : S ⊆ (f ⁻¹' c16_bohrBox 0 c ε) ∩ S := by
      intro x hx
      refine ⟨?_, hx⟩
      intro i
      exact Fin.elim0 i
    exact c2_lt_continuum_closure hS (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) hsparse)
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hnpos⟩
    have hmk : ∀ (d : Fin n → ℝ) (r : ℝ), 0 < r →
        Cardinal.mk ↑(f ⁻¹' c16_bohrBox n d r) = Cardinal.continuum := by
      intro d r hr
      apply le_antisymm
      · exact le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le
      · rw [← Cardinal.mk_Ioo_real (show -r < r by linarith)]
        let g : (Fin n → ℝ) → ℝ := fun v => Classical.choose (hsurj v)
        have hg : ∀ v, f (g v) = v := fun v => Classical.choose_spec (hsurj v)
        refine Cardinal.mk_le_of_injective
          (f := fun t : Set.Ioo (-r) r =>
            (⟨g (Function.update d i₀ (d i₀ + t.1)), ?_⟩ : f ⁻¹' c16_bohrBox n d r)) ?_
        · simp only [Set.mem_preimage, c16_bohrBox, Set.mem_ofPred_eq, hg]
          intro i
          by_cases hi : i = i₀
          · subst hi
            refine ⟨0, ?_⟩
            simp only [Function.update_self, Int.cast_zero, sub_zero, add_sub_cancel_left]
            exact abs_lt.mpr ⟨t.2.1, t.2.2⟩
          · refine ⟨0, ?_⟩
            simp only [Function.update_of_ne hi, Int.cast_zero, sub_self, abs_zero]
            exact hr
        · intro t₁ t₂ h
          apply Subtype.ext
          have h' : g (Function.update d i₀ (d i₀ + t₁.1)) = g (Function.update d i₀ (d i₀ + t₂.1)) :=
            congrArg Subtype.val h
          have hf := congrArg (fun x => f x i₀) h'
          simp only [hg, Function.update_self] at hf
          linarith
    refine c16_half_set_dichotomy_closure hS
      (U := f ⁻¹' c16_bohrBox n c ε)
      (V := f ⁻¹' c16_bohrBox n (fun i => c i / 2) (ε / 2))
      (W := f ⁻¹' c16_bohrBox n (fun i => c i / 2) (ε / 4))
      (W₀ := f ⁻¹' c16_bohrBox n 0 (ε / 4))
      (W₁ := f ⁻¹' c16_bohrBox n 0 (ε / 8))
      ?_ ?_ ?_ ?_ ?_ (hmk _ _ (by linarith)) (hmk _ _ (by linarith)) hsparse
    · intro x hx y hy i
      rcases hx i with ⟨k₁, hk₁⟩
      rcases hy i with ⟨k₂, hk₂⟩
      refine ⟨k₁ + k₂, ?_⟩
      simp only [map_add, Pi.add_apply, Int.cast_add]
      have hring : f x i + f y i - c i - ((k₁ : ℝ) + (k₂ : ℝ)) =
          (f x i - c i / 2 - (k₁ : ℝ)) + (f y i - c i / 2 - (k₂ : ℝ)) := by ring
      rw [hring]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    · intro x hx i
      rcases hx i with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · intro x hx t ht i
      rcases hx i with ⟨k₁, hk₁⟩
      rcases ht i with ⟨k₂, hk₂⟩
      refine ⟨k₁ + k₂, ?_⟩
      simp only [map_add, Pi.add_apply, Int.cast_add, Pi.zero_apply, sub_zero] at hk₂ ⊢
      have hring : f x i + f t i - c i / 2 - ((k₁ : ℝ) + (k₂ : ℝ)) =
          (f x i - c i / 2 - (k₁ : ℝ)) + (f t i - (k₂ : ℝ)) := by ring
      rw [hring]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    · intro x hx i
      rcases hx i with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · intro x hx y hy i
      rcases hx i with ⟨k₁, hk₁⟩
      rcases hy i with ⟨k₂, hk₂⟩
      refine ⟨k₁ + k₂, ?_⟩
      simp only [map_add, Pi.add_apply, Int.cast_add, Pi.zero_apply, sub_zero] at hk₁ hk₂ ⊢
      have hring : f x i + f y i - ((k₁ : ℝ) + (k₂ : ℝ)) =
          (f x i - (k₁ : ℝ)) + (f y i - (k₂ : ℝ)) := by ring
      rw [hring]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

lemma c16_extract_disjoint_schur_triples {S X : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hX : Cardinal.mk ↑X = Cardinal.continuum) :
    ∃ P : Set (ℝ × ℝ × ℝ),
      Cardinal.mk ↑P = Cardinal.continuum ∧
      (∀ z ∈ P, z.1 ∈ X ∧ z.2.1 ∈ X ∧ z.2.2 ∈ X ∧
        z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2 ∧
        2 * (z.1 - z.2.1) ∉ S) ∧
      (∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
        z₁.1 ≠ z₂.1 ∧ z₁.1 ≠ z₂.2.1 ∧ z₁.1 ≠ z₂.2.2 ∧
        z₁.2.1 ≠ z₂.1 ∧ z₁.2.1 ≠ z₂.2.1 ∧ z₁.2.1 ≠ z₂.2.2 ∧
        z₁.2.2 ≠ z₂.1 ∧ z₁.2.2 ≠ z₂.2.1 ∧ z₁.2.2 ≠ z₂.2.2 ∧
        z₁.1 - z₁.2.1 ≠ z₂.1 - z₂.2.1) := by
  let F : Set (Set (ℝ × ℝ × ℝ)) :=
    {T | (∀ z ∈ T, z.1 ∈ X ∧ z.2.1 ∈ X ∧ z.2.2 ∈ X ∧
            z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2 ∧
            2 * (z.1 - z.2.1) ∉ S) ∧
         (∀ z₁ ∈ T, ∀ z₂ ∈ T, z₁ ≠ z₂ →
            z₁.1 ≠ z₂.1 ∧ z₁.1 ≠ z₂.2.1 ∧ z₁.1 ≠ z₂.2.2 ∧
            z₁.2.1 ≠ z₂.1 ∧ z₁.2.1 ≠ z₂.2.1 ∧ z₁.2.1 ≠ z₂.2.2 ∧
            z₁.2.2 ≠ z₂.1 ∧ z₁.2.2 ≠ z₂.2.1 ∧ z₁.2.2 ≠ z₂.2.2 ∧
            z₁.1 - z₁.2.1 ≠ z₂.1 - z₂.2.1)}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ ub ∈ F, ∀ T ∈ c, T ⊆ ub := by
    intro c hcF hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun T hT => Set.subset_sUnion_of_mem hT⟩
    · rintro z ⟨T, hTc, hzT⟩
      exact (hcF hTc).1 z hzT
    · rintro z₁ ⟨T₁, hT₁c, hz₁⟩ z₂ ⟨T₂, hT₂c, hz₂⟩ hne
      rcases hch.total hT₁c hT₂c with hsub | hsub
      · exact (hcF hT₂c).2 z₁ (hsub hz₁) z₂ hz₂ hne
      · exact (hcF hT₁c).2 z₁ hz₁ z₂ (hsub hz₂) hne
  rcases zorn_subset F hchain with ⟨P, hPmax⟩
  have hP_mem : P ∈ F := hPmax.prop
  have hP_le : Cardinal.mk ↑P ≤ Cardinal.continuum := by
    rw [← Cardinal.mk_real]
    refine Cardinal.mk_le_of_injective (f := fun z : P => z.1.1) ?_
    intro z₁ z₂ h
    by_contra hne
    have hval : z₁.1 ≠ z₂.1 := fun heq => hne (Subtype.ext heq)
    exact (hP_mem.2 z₁.1 z₁.2 z₂.1 z₂.2 hval).1 h
  have hP_eq : Cardinal.mk ↑P = Cardinal.continuum := by
    rcases lt_or_eq_of_le hP_le with hlt | heq
    · exfalso
      let U : Set ℝ :=
        (fun z : ℝ × ℝ × ℝ => z.1) '' P ∪
        ((fun z : ℝ × ℝ × ℝ => z.2.1) '' P ∪ (fun z : ℝ × ℝ × ℝ => z.2.2) '' P)
      let D : Set ℝ := (fun z : ℝ × ℝ × ℝ => z.1 - z.2.1) '' P
      have hU_lt : Cardinal.mk ↑U < Cardinal.continuum := by
        have h1 : Cardinal.mk ↑((fun z : ℝ × ℝ × ℝ => z.1) '' P) < Cardinal.continuum :=
          lt_of_le_of_lt Cardinal.mk_image_le hlt
        have h2 : Cardinal.mk ↑((fun z : ℝ × ℝ × ℝ => z.2.1) '' P) < Cardinal.continuum :=
          lt_of_le_of_lt Cardinal.mk_image_le hlt
        have h3 : Cardinal.mk ↑((fun z : ℝ × ℝ × ℝ => z.2.2) '' P) < Cardinal.continuum :=
          lt_of_le_of_lt Cardinal.mk_image_le hlt
        have h23 : Cardinal.mk ↑((fun z : ℝ × ℝ × ℝ => z.2.1) '' P ∪ (fun z : ℝ × ℝ × ℝ => z.2.2) '' P) < Cardinal.continuum :=
          lt_of_le_of_lt (Cardinal.mk_union_le _ _)
            (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h2 h3)
        exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h1 h23)
      have hD_lt : Cardinal.mk ↑D < Cardinal.continuum :=
        lt_of_le_of_lt Cardinal.mk_image_le hlt
      have hpick : ∀ B : Set ℝ, Cardinal.mk ↑B < Cardinal.continuum → (X \ B).Nonempty := by
        intro B hB
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have hXle := Cardinal.mk_le_mk_of_subset hempty
        rw [hX] at hXle
        exact not_lt_of_ge hXle hB
      have hsing : ∀ a : ℝ, Cardinal.mk ↑({a} : Set ℝ) < Cardinal.continuum := by
        intro a
        rw [Cardinal.mk_singleton]
        exact lt_of_lt_of_le Cardinal.one_lt_aleph0 Cardinal.aleph0_le_continuum
      rcases hpick U hU_lt with ⟨u, huX, huU⟩
      let B₁ : Set ℝ := (U ∪ {u}) ∪ (fun d => u - d) '' D
      have hB₁_lt : Cardinal.mk ↑B₁ < Cardinal.continuum := by
        have hUu : Cardinal.mk ↑(U ∪ {u}) < Cardinal.continuum :=
          lt_of_le_of_lt (Cardinal.mk_union_le _ _)
            (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hU_lt (hsing u))
        have huD : Cardinal.mk ↑((fun d => u - d) '' D) < Cardinal.continuum :=
          lt_of_le_of_lt Cardinal.mk_image_le hD_lt
        exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hUu huD)
      rcases hpick B₁ hB₁_lt with ⟨v, hvX, hvB₁⟩
      let B₂ : Set ℝ := (B₁ ∪ {v}) ∪ (fun d => v - d) '' D
      have hB₂_lt : Cardinal.mk ↑B₂ < Cardinal.continuum := by
        have hBv : Cardinal.mk ↑(B₁ ∪ {v}) < Cardinal.continuum :=
          lt_of_le_of_lt (Cardinal.mk_union_le _ _)
            (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hB₁_lt (hsing v))
        have hvD : Cardinal.mk ↑((fun d => v - d) '' D) < Cardinal.continuum :=
          lt_of_le_of_lt Cardinal.mk_image_le hD_lt
        exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hBv hvD)
      rcases hpick B₂ hB₂_lt with ⟨w, hwX, hwB₂⟩
      have hvU : v ∉ U := fun h => hvB₁ (Or.inl (Or.inl h))
      have huv : u ≠ v := fun h => hvB₁ (Or.inl (Or.inr h.symm))
      have huvD : u - v ∉ D := fun h => hvB₁ (Or.inr ⟨u - v, h, by ring⟩)
      have hwU : w ∉ U := fun h => hwB₂ (Or.inl (Or.inl (Or.inl (Or.inl h))))
      have huw : u ≠ w := fun h => hwB₂ (Or.inl (Or.inl (Or.inl (Or.inr h.symm))))
      have hvw : v ≠ w := fun h => hwB₂ (Or.inl (Or.inr h.symm))
      have huwD : u - w ∉ D := fun h => hwB₂ (Or.inl (Or.inl (Or.inr ⟨u - w, h, by ring⟩)))
      have hvwD : v - w ∉ D := fun h => hwB₂ (Or.inr ⟨v - w, h, by ring⟩)
      have hschur : ∃ t : ℝ × ℝ × ℝ,
          t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.2.2 ∈ X ∧
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          t.1 ∉ U ∧ t.2.1 ∉ U ∧ t.2.2 ∉ U ∧
          t.1 - t.2.1 ∉ D ∧ 2 * (t.1 - t.2.1) ∉ S := by
        by_cases h1 : 2 * (u - v) ∈ S
        · by_cases h2 : 2 * (v - w) ∈ S
          · refine ⟨(u, w, v), huX, hwX, hvX, huw, huv, hvw.symm, huU, hwU, hvU, huwD, ?_⟩
            have hadd := hS (2 * (u - v)) h1 (2 * (v - w)) h2
            have hring : 2 * (u - v) + 2 * (v - w) = 2 * (u - w) := by ring
            rwa [hring] at hadd
          · exact ⟨(v, w, u), hvX, hwX, huX, hvw, huv.symm, huw.symm, hvU, hwU, huU, hvwD, h2⟩
        · exact ⟨(u, v, w), huX, hvX, hwX, huv, huw, hvw, huU, hvU, hwU, huvD, h1⟩
      rcases hschur with ⟨t, ht1X, ht2X, ht3X, ht12, ht13, ht23, ht1U, ht2U, ht3U, htD, ht2S⟩
      have ht_notP : t ∉ P := fun htP => ht1U (Or.inl ⟨t, htP, rfl⟩)
      have hins_mem : insert t P ∈ F := by
        refine ⟨?_, ?_⟩
        · rintro z (rfl | hzP)
          · exact ⟨ht1X, ht2X, ht3X, ht12, ht13, ht23, ht2S⟩
          · exact hP_mem.1 z hzP
        · rintro z₁ (rfl | hz₁P) z₂ (rfl | hz₂P) hne
          · exact False.elim (hne rfl)
          · exact ⟨fun h => ht1U (Or.inl ⟨z₂, hz₂P, h.symm⟩),
                   fun h => ht1U (Or.inr (Or.inl ⟨z₂, hz₂P, h.symm⟩)),
                   fun h => ht1U (Or.inr (Or.inr ⟨z₂, hz₂P, h.symm⟩)),
                   fun h => ht2U (Or.inl ⟨z₂, hz₂P, h.symm⟩),
                   fun h => ht2U (Or.inr (Or.inl ⟨z₂, hz₂P, h.symm⟩)),
                   fun h => ht2U (Or.inr (Or.inr ⟨z₂, hz₂P, h.symm⟩)),
                   fun h => ht3U (Or.inl ⟨z₂, hz₂P, h.symm⟩),
                   fun h => ht3U (Or.inr (Or.inl ⟨z₂, hz₂P, h.symm⟩)),
                   fun h => ht3U (Or.inr (Or.inr ⟨z₂, hz₂P, h.symm⟩)),
                   fun h => htD ⟨z₂, hz₂P, h.symm⟩⟩
          · exact ⟨fun h => ht1U (Or.inl ⟨z₁, hz₁P, h⟩),
                   fun h => ht2U (Or.inl ⟨z₁, hz₁P, h⟩),
                   fun h => ht3U (Or.inl ⟨z₁, hz₁P, h⟩),
                   fun h => ht1U (Or.inr (Or.inl ⟨z₁, hz₁P, h⟩)),
                   fun h => ht2U (Or.inr (Or.inl ⟨z₁, hz₁P, h⟩)),
                   fun h => ht3U (Or.inr (Or.inl ⟨z₁, hz₁P, h⟩)),
                   fun h => ht1U (Or.inr (Or.inr ⟨z₁, hz₁P, h⟩)),
                   fun h => ht2U (Or.inr (Or.inr ⟨z₁, hz₁P, h⟩)),
                   fun h => ht3U (Or.inr (Or.inr ⟨z₁, hz₁P, h⟩)),
                   fun h => htD ⟨z₁, hz₁P, h⟩⟩
          · exact hP_mem.2 z₁ hz₁P z₂ hz₂P hne
      have hsub_back : insert t P ⊆ P := hPmax.le_of_ge hins_mem (Set.subset_insert t P)
      exact ht_notP (hsub_back (Set.mem_insert t P))
    · exact heq
  exact ⟨P, hP_eq, hP_mem.1, hP_mem.2⟩

lemma c16_almost_shifted_sumset_in_S_closure {S X E : Set ℝ} {t : ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hX : Cardinal.mk ↑X = Cardinal.continuum)
    (hE : Cardinal.mk ↑E < Cardinal.continuum)
    (hsub : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y + t ∈ S ∪ E) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S := by
  let F : Set (Set ℝ) := {Y | Y ⊆ X ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → x + y + t ∈ S}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ ub ∈ F, ∀ Y ∈ c, Y ⊆ ub := by
    intro c hcF hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun Y hY => Set.subset_sUnion_of_mem hY⟩
    · rintro x ⟨Y, hYc, hxY⟩
      exact (hcF hYc).1 hxY
    · rintro x ⟨Y₁, hY₁c, hx⟩ y ⟨Y₂, hY₂c, hy⟩ hne
      rcases hch.total hY₁c hY₂c with hle | hle
      · exact (hcF hY₂c).2 x (hle hx) y hy hne
      · exact (hcF hY₁c).2 x hx y (hle hy) hne
  rcases zorn_subset F hchain with ⟨X', hX'max⟩
  have hX'_mem : X' ∈ F := hX'max.prop
  have hX'_le : Cardinal.mk ↑X' ≤ Cardinal.continuum :=
    le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le
  have hX'_eq : Cardinal.mk ↑X' = Cardinal.continuum := by
    rcases lt_or_eq_of_le hX'_le with hlt | heq
    · exfalso
      have hcov : X ⊆ X' ∪ (fun p : ℝ × ℝ => p.2 - p.1 - t) '' (X' ×ˢ E) := by
        intro x hxX
        by_cases hx' : x ∈ X'
        · exact Or.inl hx'
        · right
          by_contra hnot
          have hins : insert x X' ∈ F := by
            refine ⟨Set.insert_subset hxX hX'_mem.1, ?_⟩
            rintro a (rfl | ha) b (rfl | hb) hne
            · exact False.elim (hne rfl)
            · rcases hsub a hxX b (hX'_mem.1 hb) hne with hS' | hE'
              · exact hS'
              · exfalso
                exact hnot ⟨(b, a + b + t), ⟨hb, hE'⟩, by ring⟩
            · rcases hsub a (hX'_mem.1 ha) b hxX hne with hS' | hE'
              · exact hS'
              · exfalso
                exact hnot ⟨(a, a + b + t), ⟨ha, hE'⟩, by ring⟩
            · exact hX'_mem.2 a ha b hb hne
          have hback : insert x X' ⊆ X' := hX'max.le_of_ge hins (Set.subset_insert x X')
          exact hx' (hback (Set.mem_insert x X'))
      have hbad : Cardinal.mk ↑(X' ∪ (fun p : ℝ × ℝ => p.2 - p.1 - t) '' (X' ×ˢ E)) < Cardinal.continuum :=
        c16_card_union_image_prod_lt (fun p : ℝ × ℝ => p.2 - p.1 - t) hlt hlt hE
      have hXle := Cardinal.mk_le_mk_of_subset hcov
      rw [hX] at hXle
      exact not_lt_of_ge hXle hbad
    · exact heq
  rcases c16_extract_disjoint_schur_triples hS hX'_eq with ⟨P, hP_card, hP_el, hP_disj⟩
  let A : Set ℝ := (fun z : ℝ × ℝ × ℝ => z.1 - z.2.1) '' P
  have hA_card : Cardinal.mk ↑A = Cardinal.continuum := by
    dsimp only [A]
    rw [Cardinal.mk_image_eq_of_injOn]
    · exact hP_card
    · intro z₁ hz₁ z₂ hz₂ heq
      by_contra hne
      exact (hP_disj z₁ hz₁ z₂ hz₂ hne).2.2.2.2.2.2.2.2.2 heq
  refine ⟨A, ?_, hA_card, ?_⟩
  · rintro _ ⟨z, hzP, rfl⟩
    rcases hP_el z hzP with ⟨hz1, hz2, hz3, _, h13, h23, _⟩
    have h1 : z.1 + z.2.2 + t ∈ S := hX'_mem.2 z.1 hz1 z.2.2 hz3 h13
    have h2 : z.2.1 + z.2.2 + t ∈ S := hX'_mem.2 z.2.1 hz2 z.2.2 hz3 h23
    have hns := c1_sub_not_mem hS _ h1 _ h2
    have hring : (z.1 + z.2.2 + t) - (z.2.1 + z.2.2 + t) = z.1 - z.2.1 := by ring
    rwa [hring] at hns
  · rintro _ ⟨z₁, hz₁P, rfl⟩ _ ⟨z₂, hz₂P, rfl⟩
    by_cases heq : z₁ = z₂
    · subst heq
      have h2 := (hP_el z₁ hz₁P).2.2.2.2.2.2
      have hring : (z₁.1 - z₁.2.1) + (z₁.1 - z₁.2.1) = 2 * (z₁.1 - z₁.2.1) := by ring
      rwa [hring]
    · rcases hP_el z₁ hz₁P with ⟨h11, h12, _, _, _, _, _⟩
      rcases hP_el z₂ hz₂P with ⟨h21, h22, _, _, _, _, _⟩
      have hd := hP_disj z₁ hz₁P z₂ hz₂P heq
      have hp : z₁.1 + z₂.1 + t ∈ S := hX'_mem.2 z₁.1 h11 z₂.1 h21 hd.1
      have hq : z₁.2.1 + z₂.2.1 + t ∈ S := hX'_mem.2 z₁.2.1 h12 z₂.2.1 h22 hd.2.2.2.2.1
      have hns := c1_sub_not_mem hS _ hp _ hq
      have hring : (z₁.1 + z₂.1 + t) - (z₁.2.1 + z₂.2.1 + t) = (z₁.1 - z₁.2.1) + (z₂.1 - z₂.2.1) := by ring
      rwa [hring] at hns

lemma c16_almost_shifted_diffset_in_S_closure {S X E : Set ℝ} {t : ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hX : Cardinal.mk ↑X = Cardinal.continuum)
    (hE : Cardinal.mk ↑E < Cardinal.continuum)
    (hsub : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x - y + t ∈ S ∪ E) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S := by
  let F : Set (Set ℝ) := {Y | Y ⊆ X ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → x - y + t ∈ S}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ ub ∈ F, ∀ Y ∈ c, Y ⊆ ub := by
    intro c hcF hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun Y hY => Set.subset_sUnion_of_mem hY⟩
    · rintro x ⟨Y, hYc, hxY⟩
      exact (hcF hYc).1 hxY
    · rintro x ⟨Y₁, hY₁c, hx⟩ y ⟨Y₂, hY₂c, hy⟩ hne
      rcases hch.total hY₁c hY₂c with hle | hle
      · exact (hcF hY₂c).2 x (hle hx) y hy hne
      · exact (hcF hY₁c).2 x hx y (hle hy) hne
  rcases zorn_subset F hchain with ⟨X', hX'max⟩
  have hX'_mem : X' ∈ F := hX'max.prop
  have hX'_le : Cardinal.mk ↑X' ≤ Cardinal.continuum :=
    le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le
  have hX'_eq : Cardinal.mk ↑X' = Cardinal.continuum := by
    rcases lt_or_eq_of_le hX'_le with hlt | heq
    · exfalso
      let Bad1 : Set ℝ := X' ∪ (fun p : ℝ × ℝ => p.1 + p.2 - t) '' (X' ×ˢ E)
      let Bad : Set ℝ := Bad1 ∪ (fun p : ℝ × ℝ => p.1 - p.2 + t) '' (X' ×ˢ E)
      have hcov : X ⊆ Bad := by
        intro x hxX
        by_cases hx' : x ∈ X'
        · exact Or.inl (Or.inl hx')
        · by_contra hnot
          have hins : insert x X' ∈ F := by
            refine ⟨Set.insert_subset hxX hX'_mem.1, ?_⟩
            rintro a (rfl | ha) b (rfl | hb) hne
            · exact False.elim (hne rfl)
            · rcases hsub a hxX b (hX'_mem.1 hb) hne with hS' | hE'
              · exact hS'
              · exfalso
                exact hnot (Or.inl (Or.inr ⟨(b, a - b + t), ⟨hb, hE'⟩, by ring⟩))
            · rcases hsub a (hX'_mem.1 ha) b hxX hne with hS' | hE'
              · exact hS'
              · exfalso
                exact hnot (Or.inr ⟨(a, a - b + t), ⟨ha, hE'⟩, by ring⟩)
            · exact hX'_mem.2 a ha b hb hne
          have hback : insert x X' ⊆ X' := hX'max.le_of_ge hins (Set.subset_insert x X')
          exact hx' (hback (Set.mem_insert x X'))
      have hBad1 : Cardinal.mk ↑Bad1 < Cardinal.continuum :=
        c16_card_union_image_prod_lt (fun p : ℝ × ℝ => p.1 + p.2 - t) hlt hlt hE
      have hBad : Cardinal.mk ↑Bad < Cardinal.continuum :=
        c16_card_union_image_prod_lt (fun p : ℝ × ℝ => p.1 - p.2 + t) hBad1 hlt hE
      have hXle := Cardinal.mk_le_mk_of_subset hcov
      rw [hX] at hXle
      exact not_lt_of_ge hXle hBad
    · exact heq
  rcases c16_extract_disjoint_schur_triples hS hX'_eq with ⟨P, hP_card, hP_el, hP_disj⟩
  let A : Set ℝ := (fun z : ℝ × ℝ × ℝ => z.1 - z.2.1) '' P
  have hA_card : Cardinal.mk ↑A = Cardinal.continuum := by
    dsimp only [A]
    rw [Cardinal.mk_image_eq_of_injOn]
    · exact hP_card
    · intro z₁ hz₁ z₂ hz₂ heq
      by_contra hne
      exact (hP_disj z₁ hz₁ z₂ hz₂ hne).2.2.2.2.2.2.2.2.2 heq
  refine ⟨A, ?_, hA_card, ?_⟩
  · rintro _ ⟨z, hzP, rfl⟩
    rcases hP_el z hzP with ⟨hz1, hz2, hz3, _, h13, h23, _⟩
    have h1 : z.1 - z.2.2 + t ∈ S := hX'_mem.2 z.1 hz1 z.2.2 hz3 h13
    have h2 : z.2.1 - z.2.2 + t ∈ S := hX'_mem.2 z.2.1 hz2 z.2.2 hz3 h23
    have hns := c1_sub_not_mem hS _ h1 _ h2
    have hring : (z.1 - z.2.2 + t) - (z.2.1 - z.2.2 + t) = z.1 - z.2.1 := by ring
    rwa [hring] at hns
  · rintro _ ⟨z₁, hz₁P, rfl⟩ _ ⟨z₂, hz₂P, rfl⟩
    by_cases heq : z₁ = z₂
    · subst heq
      have h2 := (hP_el z₁ hz₁P).2.2.2.2.2.2
      have hring : (z₁.1 - z₁.2.1) + (z₁.1 - z₁.2.1) = 2 * (z₁.1 - z₁.2.1) := by ring
      rwa [hring]
    · rcases hP_el z₁ hz₁P with ⟨h11, h12, _, _, _, _, _⟩
      rcases hP_el z₂ hz₂P with ⟨h21, h22, _, _, _, _, _⟩
      have hd := hP_disj z₁ hz₁P z₂ hz₂P heq
      have hp : z₁.1 - z₂.2.1 + t ∈ S := hX'_mem.2 z₁.1 h11 z₂.2.1 h22 hd.2.1
      have hq : z₁.2.1 - z₂.1 + t ∈ S := hX'_mem.2 z₁.2.1 h12 z₂.1 h21 hd.2.2.2.1
      have hns := c1_sub_not_mem hS _ hp _ hq
      have hring : (z₁.1 - z₂.2.1 + t) - (z₁.2.1 - z₂.1 + t) = (z₁.1 - z₁.2.1) + (z₂.1 - z₂.2.1) := by ring
      rwa [hring] at hns

def c16_ResidualCore (M : Set ℝ) : Prop :=
  c14_ResidualCore M ∧
  Dense M ∧
  (∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ a b : ℝ, a < b →
    Cardinal.mk ↑((f ⁻¹' Set.Ioo a b) ∩ M) = Cardinal.continuum) ∧
  (∀ (H : AddSubgroup ℝ) (a : ℝ), Cardinal.mk ↑(H : Set ℝ) = Cardinal.continuum →
    Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) ∩ M) = Cardinal.continuum ∧
    Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) \ M) = Cardinal.continuum) ∧
  (∀ (n : ℕ) (f : ℝ →+ (Fin n → ℝ)), Function.Surjective f → ∀ (c : Fin n → ℝ) (ε : ℝ), 0 < ε →
    Cardinal.mk ↑((f ⁻¹' c16_bohrBox n c ε) ∩ M) = Cardinal.continuum) ∧
  (∀ (X Y : Set ℝ), Y.Nonempty → (∀ x ∈ X, ∀ y ∈ Y, x + y ∈ M) →
    Cardinal.mk ↑({d : ℝ | (∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ - x₂ = d) ∧ (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ - y₂ = d)}) <
      Cardinal.continuum) ∧
  (∀ (X E : Set ℝ) (t : ℝ), Cardinal.mk ↑X = Cardinal.continuum →
    Cardinal.mk ↑E < Cardinal.continuum →
    ¬ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y + t ∈ M ∪ E)) ∧
  (∀ (X E : Set ℝ) (t : ℝ), Cardinal.mk ↑X = Cardinal.continuum →
    Cardinal.mk ↑E < Cardinal.continuum →
    ¬ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x - y + t ∈ M ∪ E)) ∧
  (∀ (U V W W₀ W₁ : Set ℝ),
    (∀ x ∈ V, ∀ y ∈ V, x + y ∈ U) →
    W ⊆ V →
    (∀ x ∈ W, ∀ t ∈ W₀, x + t ∈ V) →
    W₁ ⊆ W₀ →
    (∀ x ∈ W₁, ∀ y ∈ W₁, x + y ∈ W₀) →
    Cardinal.mk ↑W = Cardinal.continuum →
    Cardinal.mk ↑W₁ = Cardinal.continuum →
    Cardinal.mk ↑(U ∩ M) = Cardinal.continuum)

lemma c16_residual14_to_c16_or_closure {M : Set ℝ} (hM14 : c14_ResidualCore M) :
    c16_ResidualCore M ∨
    ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M := by
  have hM : ∀ a ∈ M, ∀ b ∈ M, a + b ∉ M := hM14.1.1.1.1.1.1.1.1
  by_cases hDense : Dense M
  · by_cases hInt : ∀ (f : ℝ →+ ℝ), Function.Surjective f → ∀ a b : ℝ, a < b →
        Cardinal.mk ↑((f ⁻¹' Set.Ioo a b) ∩ M) = Cardinal.continuum
    · by_cases hCoset : ∀ (H : AddSubgroup ℝ) (a : ℝ),
          Cardinal.mk ↑(H : Set ℝ) = Cardinal.continuum →
          Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) ∩ M) = Cardinal.continuum ∧
          Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) \ M) = Cardinal.continuum
      · by_cases hBohr : ∀ (n : ℕ) (f : ℝ →+ (Fin n → ℝ)), Function.Surjective f →
            ∀ (c : Fin n → ℝ) (ε : ℝ), 0 < ε →
            Cardinal.mk ↑((f ⁻¹' c16_bohrBox n c ε) ∩ M) = Cardinal.continuum
        · by_cases hBic : ∀ (X Y : Set ℝ), Y.Nonempty → (∀ x ∈ X, ∀ y ∈ Y, x + y ∈ M) →
              Cardinal.mk ↑({d : ℝ | (∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ - x₂ = d) ∧ (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ - y₂ = d)}) <
                Cardinal.continuum
          · by_cases hSum : ∀ (X E : Set ℝ) (t : ℝ), Cardinal.mk ↑X = Cardinal.continuum →
                Cardinal.mk ↑E < Cardinal.continuum →
                ¬ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y + t ∈ M ∪ E)
            · by_cases hDiff : ∀ (X E : Set ℝ) (t : ℝ), Cardinal.mk ↑X = Cardinal.continuum →
                  Cardinal.mk ↑E < Cardinal.continuum →
                  ¬ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x - y + t ∈ M ∪ E)
              · by_cases hHalf : ∀ (U V W W₀ W₁ : Set ℝ),
                    (∀ x ∈ V, ∀ y ∈ V, x + y ∈ U) →
                    W ⊆ V →
                    (∀ x ∈ W, ∀ t ∈ W₀, x + t ∈ V) →
                    W₁ ⊆ W₀ →
                    (∀ x ∈ W₁, ∀ y ∈ W₁, x + y ∈ W₀) →
                    Cardinal.mk ↑W = Cardinal.continuum →
                    Cardinal.mk ↑W₁ = Cardinal.continuum →
                    Cardinal.mk ↑(U ∩ M) = Cardinal.continuum
                · exact Or.inl ⟨hM14, hDense, hInt, hCoset, hBohr, hBic, hSum, hDiff, hHalf⟩
                · right
                  push Not at hHalf
                  rcases hHalf with ⟨U, V, W, W₀, W₁, hVV, hWsub, hWW₀, hW₁sub, hW₁add, hWc, hW₁c, hne⟩
                  have hlt : Cardinal.mk ↑(U ∩ M) < Cardinal.continuum :=
                    lt_of_le_of_ne (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) hne
                  exact c16_half_set_dichotomy_closure hM hVV hWsub hWW₀ hW₁sub hW₁add hWc hW₁c hlt
              · right
                push Not at hDiff
                rcases hDiff with ⟨X, E, t, hX, hE, hsub⟩
                exact c16_almost_shifted_diffset_in_S_closure hM hX hE hsub
            · right
              push Not at hSum
              rcases hSum with ⟨X, E, t, hX, hE, hsub⟩
              exact c16_almost_shifted_sumset_in_S_closure hM hX hE hsub
          · right
            push Not at hBic
            rcases hBic with ⟨X, Y, hYne, hXY, hge⟩
            have heq : Cardinal.mk ↑({d : ℝ | (∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ - x₂ = d) ∧ (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ - y₂ = d)}) =
                Cardinal.continuum :=
              le_antisymm (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) hge
            exact c15_biclique_diff_inter_closure hM hYne hXY heq
        · right
          push Not at hBohr
          rcases hBohr with ⟨n, f, hsurj, c, ε, hε, hne⟩
          have hlt : Cardinal.mk ↑((f ⁻¹' c16_bohrBox n c ε) ∩ M) < Cardinal.continuum :=
            lt_of_le_of_ne (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) hne
          exact c16_shifted_bohr_sparse_closure hM f hsurj c hε hlt
      · right
        push Not at hCoset
        rcases hCoset with ⟨H, a, hH, hne⟩
        by_cases h1 : Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) ∩ M) = Cardinal.continuum
        · have hne2 : Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) \ M) ≠ Cardinal.continuum := hne h1
          have hlt2 : Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) \ M) < Cardinal.continuum :=
            lt_of_le_of_ne (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) hne2
          exact c16_subgroup_coset_cosparse_closure hM hH hlt2
        · have hlt1 : Cardinal.mk ↑(((fun h => a + h) '' (H : Set ℝ)) ∩ M) < Cardinal.continuum :=
            lt_of_le_of_ne (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) h1
          exact c16_subgroup_coset_sparse_closure hM hH hlt1
    · right
      push Not at hInt
      rcases hInt with ⟨f, hsurj, a, b, hab, hne⟩
      have hlt : Cardinal.mk ↑((f ⁻¹' Set.Ioo a b) ∩ M) < Cardinal.continuum :=
        lt_of_le_of_ne (le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le) hne
      exact c16_addhom_surj_single_interval_sparse_closure hM f hsurj hab hlt
  · exact Or.inr (c16_not_dense_closure hM hDense)

lemma c16_target_of_open_gap
    (h_gap : ∀ M : Set ℝ, c16_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  refine c14_target_of_open_gap ?_
  intro M hM14
  rcases c16_residual14_to_c16_or_closure hM14 with hM16 | hclose
  · exact h_gap M hM16
  · exact hclose

open scoped Pointwise in
lemma c16_target_sumset_of_open_gap
    (h_gap : ∀ M : Set ℝ, c16_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    True ↔ ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ A + A ⊆ Sᶜ := by
  refine ⟨fun _ S hS => ?_, fun _ => trivial⟩
  rcases c16_target_of_open_gap h_gap S hS with ⟨A, hAsub, hAcard, hAsum⟩
  refine ⟨A, hAsub, hAcard, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hAsum a ha b hb

lemma c16_addhom_surj_single_interval_cosparse_closure {S : Set ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (f : ℝ →+ ℝ) (hsurj : Function.Surjective f)
    {a b : ℝ} (hab : a < b)
    (hcosparse : Cardinal.mk ↑((f ⁻¹' Set.Ioo a b) \ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let δ : ℝ := (b - a) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hmk : ∀ p q : ℝ, p < q → Cardinal.mk ↑(f ⁻¹' Set.Ioo p q) = Cardinal.continuum := by
    intro p q hpq
    apply le_antisymm
    · exact le_trans (Cardinal.mk_subtype_le _) Cardinal.mk_real.le
    · rw [← Cardinal.mk_Ioo_real hpq]
      let g : ℝ → ℝ := fun y => Classical.choose (hsurj y)
      have hg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
      refine Cardinal.mk_le_of_injective
        (f := fun y : Set.Ioo p q => (⟨g y.1, by simp only [Set.mem_preimage, hg]; exact y.2⟩ : f ⁻¹' Set.Ioo p q)) ?_
      intro y₁ y₂ h
      apply Subtype.ext
      have h' : g y₁.1 = g y₂.1 := congrArg Subtype.val h
      have hf := congrArg f h'
      rwa [hg, hg] at hf
  let V : Set ℝ := f ⁻¹' Set.Ioo a b
  let W : Set ℝ := f ⁻¹' Set.Ioo ((3 * a + b) / 4) ((a + 3 * b) / 4)
  let W₀ : Set ℝ := f ⁻¹' Set.Ioo (-δ) δ
  let W₁ : Set ℝ := f ⁻¹' Set.Ioo (-(δ / 2)) (δ / 2)
  have hW_card : Cardinal.mk ↑W = Cardinal.continuum := hmk _ _ (by linarith)
  have hW₁_card : Cardinal.mk ↑W₁ = Cardinal.continuum := hmk _ _ (by linarith)
  have hW₀_sub : W₀ ⊆ Sᶜ := by
    intro t ht
    have hbad : Cardinal.mk ↑((V \ S) ∪ (fun y => y - t) '' (V \ S)) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_union_le _ _)
        (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hcosparse
          (lt_of_le_of_lt Cardinal.mk_image_le hcosparse))
    have hne : (W \ ((V \ S) ∪ (fun y => y - t) '' (V \ S))).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hW_le := Cardinal.mk_le_mk_of_subset hempty
      rw [hW_card] at hW_le
      exact not_lt_of_ge hW_le hbad
    rcases hne with ⟨x, hxW, hxnot⟩
    have hxV : x ∈ V := by
      simp only [V, W, Set.mem_preimage, Set.mem_Ioo] at hxW ⊢
      constructor <;> linarith [hxW.1, hxW.2]
    have hxS : x ∈ S := by
      by_contra hxnotS
      exact hxnot (Or.inl ⟨hxV, hxnotS⟩)
    have hxtV : x + t ∈ V := by
      simp only [V, W, W₀, Set.mem_preimage, map_add, Set.mem_Ioo] at hxW ht ⊢
      dsimp only [δ] at ht
      constructor <;> linarith [hxW.1, hxW.2, ht.1, ht.2]
    have hxtS : x + t ∈ S := by
      by_contra hxtnotS
      exact hxnot (Or.inr ⟨x + t, ⟨hxtV, hxtnotS⟩, by ring⟩)
    have hsub := c1_sub_not_mem hS (x + t) hxtS x hxS
    have hring : x + t - x = t := by ring
    rwa [hring] at hsub
  refine ⟨W₁, ?_, hW₁_card, ?_⟩
  · intro x hx
    apply hW₀_sub
    simp only [W₁, W₀, Set.mem_preimage, Set.mem_Ioo] at hx ⊢
    constructor <;> linarith [hx.1, hx.2, hδ]
  · intro x hx y hy
    apply hW₀_sub
    simp only [W₁, W₀, Set.mem_preimage, map_add, Set.mem_Ioo] at hx hy ⊢
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma c16_single_interval_cosparse_closure {S : Set ℝ} {a b : ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hab : a < b)
    (hcosparse : Cardinal.mk ↑(Set.Ioo a b \ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S :=
  c16_addhom_surj_single_interval_cosparse_closure hS (AddMonoidHom.id ℝ) (fun y => ⟨y, rfl⟩) hab hcosparse

lemma c16_open_nonempty_sparse_closure {S U : Set ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hsparse : Cardinal.mk ↑(U ∩ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases hUne with ⟨x, hx⟩
  rw [Metric.isOpen_iff] at hUopen
  rcases hUopen x hx with ⟨ε, hε, hball⟩
  have hsub : Set.Ioo (x - ε) (x + ε) ∩ S ⊆ U ∩ S := by
    rintro y ⟨hy, hyS⟩
    have hdist : dist y x < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    exact ⟨hball hdist, hyS⟩
  exact c16_single_interval_sparse_closure hS (a := x - ε) (b := x + ε) (by linarith)
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) hsparse)

lemma c16_open_nonempty_cosparse_closure {S U : Set ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hcosparse : Cardinal.mk ↑(U \ S) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  rcases hUne with ⟨x, hx⟩
  rw [Metric.isOpen_iff] at hUopen
  rcases hUopen x hx with ⟨ε, hε, hball⟩
  have hsub : Set.Ioo (x - ε) (x + ε) \ S ⊆ U \ S := by
    rintro y ⟨hy, hyS⟩
    have hdist : dist y x < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    exact ⟨hball hdist, hyS⟩
  exact c16_single_interval_cosparse_closure hS (a := x - ε) (b := x + ε) (by linarith)
    (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) hcosparse)

lemma c16_almost_scaled_sumset_in_S_closure {S X E : Set ℝ} {r t : ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hr : r ≠ 0)
    (hX : Cardinal.mk ↑X = Cardinal.continuum)
    (hE : Cardinal.mk ↑E < Cardinal.continuum)
    (hsub : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r * (x + y) + t ∈ S ∪ E) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S := by
  have hinj : Function.Injective (fun x : ℝ => r * x) := by
    intro x y h
    have h0 : r * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hr0 | hxy
    · exact False.elim (hr hr0)
    · linarith
  have hX' : Cardinal.mk ↑((fun x : ℝ => r * x) '' X) = Cardinal.continuum := by
    rw [Cardinal.mk_image_eq hinj, hX]
  refine c16_almost_shifted_sumset_in_S_closure (t := t) hS hX' hE ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h => hne (by rw [h])
  have hmem := hsub x hx y hy hxy
  have hring : r * x + r * y + t = r * (x + y) + t := by ring
  rwa [hring]

lemma c16_almost_scaled_diffset_in_S_closure {S X E : Set ℝ} {r t : ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hr : r ≠ 0)
    (hX : Cardinal.mk ↑X = Cardinal.continuum)
    (hE : Cardinal.mk ↑E < Cardinal.continuum)
    (hsub : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r * (x - y) + t ∈ S ∪ E) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ S := by
  have hinj : Function.Injective (fun x : ℝ => r * x) := by
    intro x y h
    have h0 : r * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hr0 | hxy
    · exact False.elim (hr hr0)
    · linarith
  have hX' : Cardinal.mk ↑((fun x : ℝ => r * x) '' X) = Cardinal.continuum := by
    rw [Cardinal.mk_image_eq hinj, hX]
  refine c16_almost_shifted_diffset_in_S_closure (t := t) hS hX' hE ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h => hne (by rw [h])
  have hmem := hsub x hx y hy hxy
  have hring : r * x - r * y + t = r * (x - y) + t := by ring
  rwa [hring]

def c17_ultraprod {α : Type*} (mul : α → α → α) (p q : Ultrafilter α) : Ultrafilter α :=
  p.bind (fun x => q.map (fun y => mul x y))

lemma c17_mem_ultraprod {α : Type*} (mul : α → α → α) (p q : Ultrafilter α) (A : Set α) :
    A ∈ c17_ultraprod mul p q ↔ { x | { y | mul x y ∈ A } ∈ q } ∈ p := by
  rfl

lemma c17_ultraprod_assoc {α : Type*} (mul : α → α → α)
    (hmul : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (p q r : Ultrafilter α) :
    c17_ultraprod mul (c17_ultraprod mul p q) r = c17_ultraprod mul p (c17_ultraprod mul q r) := by
  apply Ultrafilter.ext
  intro A
  simp only [c17_mem_ultraprod, Set.mem_setOf_eq, hmul]

lemma c17_u_univ_mem {α : Type*} (p : Ultrafilter α) : Set.univ ∈ p :=
  (Ultrafilter.mem_coe).mp Filter.univ_mem

lemma c17_u_inter_mem {α : Type*} {p : Ultrafilter α} {A B : Set α}
    (hA : A ∈ p) (hB : B ∈ p) : A ∩ B ∈ p :=
  (Ultrafilter.mem_coe).mp (Filter.inter_mem ((Ultrafilter.mem_coe).mpr hA) ((Ultrafilter.mem_coe).mpr hB))

lemma c17_u_mem_of_superset {α : Type*} {p : Ultrafilter α} {A B : Set α}
    (hA : A ∈ p) (hAB : A ⊆ B) : B ∈ p :=
  (Ultrafilter.mem_coe).mp (Filter.mem_of_superset ((Ultrafilter.mem_coe).mpr hA) hAB)

def c17_IsClosedU {α : Type*} (C : Set (Ultrafilter α)) : Prop :=
  ∀ p : Ultrafilter α, p ∉ C → ∃ A : Set α, A ∈ p ∧ ∀ q ∈ C, A ∉ q

lemma c17_mem_of_closedU {α : Type*} {C : Set (Ultrafilter α)} (hC : c17_IsClosedU C)
    {p : Ultrafilter α} (hp : ∀ A ∈ p, ∃ q ∈ C, A ∈ q) : p ∈ C := by
  by_contra h
  obtain ⟨A, hAp, hA⟩ := hC p h
  obtain ⟨q, hqC, hAq⟩ := hp A hAp
  exact hA q hqC hAq

lemma c17_isClosedU_sInter {α : Type*} {S : Set (Set (Ultrafilter α))}
    (hS : ∀ C ∈ S, c17_IsClosedU C) : c17_IsClosedU (⋂₀ S) := by
  intro p hp
  simp only [Set.mem_sInter, not_forall] at hp
  obtain ⟨C, hCS, hpC⟩ := hp
  obtain ⟨A, hAp, hA⟩ := hS C hCS p hpC
  exact ⟨A, hAp, fun q hq => hA q (hq C hCS)⟩

lemma c17_sInter_chain_nonempty {α : Type*} {c : Set (Set (Ultrafilter α))}
    (hcne : c.Nonempty) (hcchain : IsChain (· ⊆ ·) c)
    (hclosed : ∀ L ∈ c, c17_IsClosedU L) (hne : ∀ L ∈ c, L.Nonempty) :
    (⋂₀ c).Nonempty := by
  let F : Filter α :=
    { sets := { A : Set α | ∃ L ∈ c, ∀ q ∈ L, A ∈ q }
      univ_sets := by
        obtain ⟨L, hL⟩ := hcne
        exact ⟨L, hL, fun q _ => c17_u_univ_mem q⟩
      sets_of_superset := by
        rintro A B ⟨L, hL, hLA⟩ hAB
        exact ⟨L, hL, fun q hq => c17_u_mem_of_superset (hLA q hq) hAB⟩
      inter_sets := by
        rintro A B ⟨L₁, hL₁, hA⟩ ⟨L₂, hL₂, hB⟩
        rcases hcchain.total hL₁ hL₂ with hsub | hsub
        · exact ⟨L₁, hL₁, fun q hq => c17_u_inter_mem (hA q hq) (hB q (hsub hq))⟩
        · exact ⟨L₂, hL₂, fun q hq => c17_u_inter_mem (hA q (hsub hq)) (hB q hq)⟩ }
  have hFne : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set α) ∈ F := by
      rw [hbot]
      exact Filter.mem_bot
    obtain ⟨L, hL, hLe⟩ := hempty
    obtain ⟨q, hq⟩ := hne L hL
    exact Ultrafilter.empty_notMem (hLe q hq)
  let p : Ultrafilter α := @Ultrafilter.of α F hFne
  refine ⟨p, fun L hL => c17_mem_of_closedU (hclosed L hL) fun A hAp => ?_⟩
  by_contra hno
  push Not at hno
  have hAc : Aᶜ ∈ F := ⟨L, hL, fun q hq => (Ultrafilter.compl_mem_iff_notMem).mpr (hno q hq)⟩
  have hAcp : Aᶜ ∈ p := (Ultrafilter.mem_coe).mp ((@Ultrafilter.of_le α F hFne) hAc)
  exact ((Ultrafilter.compl_mem_iff_notMem).mp hAcp) hAp

lemma c17_isClosedU_right_mul_image {α : Type*} (mul : α → α → α)
    {L : Set (Ultrafilter α)} (hLclosed : c17_IsClosedU L) (p : Ultrafilter α) :
    c17_IsClosedU ((fun r => c17_ultraprod mul r p) '' L) := by
  intro u hu
  by_contra hno
  push Not at hno
  let B : Set α → Set α := fun A => { x | { y | mul x y ∈ A } ∈ p }
  have hB_inter : ∀ A₁ A₂ : Set α, B (A₁ ∩ A₂) = B A₁ ∩ B A₂ := by
    intro A₁ A₂
    ext x
    constructor
    · intro hx
      exact ⟨c17_u_mem_of_superset hx fun y hy => hy.1, c17_u_mem_of_superset hx fun y hy => hy.2⟩
    · rintro ⟨hx₁, hx₂⟩
      exact c17_u_inter_mem hx₁ hx₂
  let G : Filter α :=
    { sets := { W : Set α | ∃ A ∈ u, ∃ E : Set α, (∀ r ∈ L, E ∈ r) ∧ B A ∩ E ⊆ W }
      univ_sets := ⟨Set.univ, c17_u_univ_mem u, Set.univ, fun r _ => c17_u_univ_mem r, Set.subset_univ _⟩
      sets_of_superset := by
        rintro W₁ W₂ ⟨A, hAu, E, hE, hsub⟩ hW
        exact ⟨A, hAu, E, hE, Set.Subset.trans hsub hW⟩
      inter_sets := by
        rintro W₁ W₂ ⟨A₁, hA₁, E₁, hE₁, hsub₁⟩ ⟨A₂, hA₂, E₂, hE₂, hsub₂⟩
        refine ⟨A₁ ∩ A₂, c17_u_inter_mem hA₁ hA₂, E₁ ∩ E₂,
          fun r hr => c17_u_inter_mem (hE₁ r hr) (hE₂ r hr), ?_⟩
        rw [hB_inter]
        intro x hx
        exact ⟨hsub₁ ⟨hx.1.1, hx.2.1⟩, hsub₂ ⟨hx.1.2, hx.2.2⟩⟩ }
  have hGne : G.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set α) ∈ G := by
      rw [hbot]
      exact Filter.mem_bot
    obtain ⟨A, hAu, E, hE, hsub⟩ := hempty
    obtain ⟨w, ⟨r, hrL, rfl⟩, hAw⟩ := hno A hAu
    have hBAr : B A ∈ r := (c17_mem_ultraprod mul r p A).mp hAw
    have hinter : B A ∩ E ∈ r := c17_u_inter_mem hBAr (hE r hrL)
    exact Ultrafilter.empty_notMem (c17_u_mem_of_superset hinter hsub)
  let rstar : Ultrafilter α := @Ultrafilter.of α G hGne
  have hrstarL : rstar ∈ L := by
    refine c17_mem_of_closedU hLclosed fun D hDr => ?_
    by_contra hnoD
    push Not at hnoD
    have hDcG : Dᶜ ∈ G :=
      ⟨Set.univ, c17_u_univ_mem u, Dᶜ,
        fun r hr => (Ultrafilter.compl_mem_iff_notMem).mpr (hnoD r hr),
        Set.inter_subset_right⟩
    have hDcr : Dᶜ ∈ rstar := (Ultrafilter.mem_coe).mp ((@Ultrafilter.of_le α G hGne) hDcG)
    exact ((Ultrafilter.compl_mem_iff_notMem).mp hDcr) hDr
  have heq : c17_ultraprod mul rstar p = u := by
    apply Ultrafilter.ext
    intro A
    constructor
    · intro hA
      by_contra hAu
      have hAcu : Aᶜ ∈ u := (Ultrafilter.compl_mem_iff_notMem).mpr hAu
      have hBAcG : B Aᶜ ∈ G :=
        ⟨Aᶜ, hAcu, Set.univ, fun r _ => c17_u_univ_mem r, Set.inter_subset_left⟩
      have hBAcr : B Aᶜ ∈ rstar := (Ultrafilter.mem_coe).mp ((@Ultrafilter.of_le α G hGne) hBAcG)
      have hAcprod : Aᶜ ∈ c17_ultraprod mul rstar p := (c17_mem_ultraprod mul rstar p Aᶜ).mpr hBAcr
      exact ((Ultrafilter.compl_mem_iff_notMem).mp hAcprod) hA
    · intro hAu
      have hBAG : B A ∈ G :=
        ⟨A, hAu, Set.univ, fun r _ => c17_u_univ_mem r, Set.inter_subset_left⟩
      have hBAr : B A ∈ rstar := (Ultrafilter.mem_coe).mp ((@Ultrafilter.of_le α G hGne) hBAG)
      exact (c17_mem_ultraprod mul rstar p A).mpr hBAr
  exact hu ⟨rstar, hrstarL, heq⟩

lemma c17_exists_idempotent_in_closed_subsemigroup {α : Type*}
    (mul : α → α → α) (hmul : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    {K : Set (Ultrafilter α)} (hKne : K.Nonempty) (hKclosed : c17_IsClosedU K)
    (hKmul : ∀ p ∈ K, ∀ q ∈ K, c17_ultraprod mul p q ∈ K) :
    ∃ p ∈ K, c17_ultraprod mul p p = p := by
  let S : Set (Set (Ultrafilter α)) :=
    { L | L ⊆ K ∧ L.Nonempty ∧ c17_IsClosedU L ∧
          ∀ p ∈ L, ∀ q ∈ L, c17_ultraprod mul p q ∈ L }
  have hKS : K ∈ S := ⟨Set.Subset.rfl, hKne, hKclosed, hKmul⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ L ∈ c, lb ⊆ L := by
    intro c hcS hcchain hcne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun L hL => Set.sInter_subset_of_mem hL⟩
    · obtain ⟨L₀, hL₀⟩ := hcne
      exact Set.Subset.trans (Set.sInter_subset_of_mem hL₀) (hcS hL₀).1
    · exact c17_sInter_chain_nonempty hcne hcchain
        (fun L hL => (hcS hL).2.2.1) (fun L hL => (hcS hL).2.1)
    · exact c17_isClosedU_sInter (fun L hL => (hcS hL).2.2.1)
    · intro p hp q hq L hL
      exact (hcS hL).2.2.2 p (hp L hL) q (hq L hL)
  obtain ⟨L, _, hLmin⟩ := zorn_superset_nonempty S hchain K hKS
  have hLS : L ∈ S := hLmin.1
  obtain ⟨hLK, hLne, hLclosed, hLmul⟩ := hLS
  obtain ⟨p, hpL⟩ := hLne
  let L₁ : Set (Ultrafilter α) := (fun r => c17_ultraprod mul r p) '' L
  have hL₁_sub : L₁ ⊆ L := by
    rintro _ ⟨r, hrL, rfl⟩
    exact hLmul r hrL p hpL
  have hL₁_S : L₁ ∈ S := by
    refine ⟨Set.Subset.trans hL₁_sub hLK, ⟨c17_ultraprod mul p p, p, hpL, rfl⟩,
      c17_isClosedU_right_mul_image mul hLclosed p, ?_⟩
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
    refine ⟨c17_ultraprod mul (c17_ultraprod mul r₁ p) r₂,
      hLmul _ (hLmul r₁ hr₁ p hpL) r₂ hr₂, ?_⟩
    exact c17_ultraprod_assoc mul hmul (c17_ultraprod mul r₁ p) r₂ p
  have hL₁_eq : L₁ = L := Set.Subset.antisymm hL₁_sub (hLmin.2 hL₁_S hL₁_sub)
  let L₂ : Set (Ultrafilter α) := { r ∈ L | c17_ultraprod mul r p = p }
  have hL₂_sub : L₂ ⊆ L := fun _ hr => hr.1
  have hL₂_ne : L₂.Nonempty := by
    have hpL₁ : p ∈ L₁ := by rw [hL₁_eq]; exact hpL
    obtain ⟨r, hrL, hrp⟩ := hpL₁
    exact ⟨r, hrL, hrp⟩
  have hL₂_closed : c17_IsClosedU L₂ := by
    intro u hu
    by_cases huL : u ∈ L
    · have hne : c17_ultraprod mul u p ≠ p := fun h => hu ⟨huL, h⟩
      have hex : ∃ A : Set α, A ∈ c17_ultraprod mul u p ∧ A ∉ p := by
        by_contra hno
        push Not at hno
        apply hne
        apply Ultrafilter.ext
        intro A
        constructor
        · exact hno A
        · intro hAp
          by_contra hAu
          have hAcu : Aᶜ ∈ c17_ultraprod mul u p := (Ultrafilter.compl_mem_iff_notMem).mpr hAu
          exact ((Ultrafilter.compl_mem_iff_notMem).mp (hno Aᶜ hAcu)) hAp
      obtain ⟨A, hAu, hAp⟩ := hex
      refine ⟨{ x | { y | mul x y ∈ A } ∈ p }, (c17_mem_ultraprod mul u p A).mp hAu, ?_⟩
      intro q hq hAq
      have hAqp : A ∈ c17_ultraprod mul q p := (c17_mem_ultraprod mul q p A).mpr hAq
      rw [hq.2] at hAqp
      exact hAp hAqp
    · obtain ⟨A, hAu, hA⟩ := hLclosed u huL
      exact ⟨A, hAu, fun q hq => hA q hq.1⟩
  have hL₂_mul : ∀ r₁ ∈ L₂, ∀ r₂ ∈ L₂, c17_ultraprod mul r₁ r₂ ∈ L₂ := by
    intro r₁ hr₁ r₂ hr₂
    refine ⟨hLmul r₁ hr₁.1 r₂ hr₂.1, ?_⟩
    rw [c17_ultraprod_assoc mul hmul r₁ r₂ p, hr₂.2, hr₁.2]
  have hL₂_S : L₂ ∈ S := ⟨Set.Subset.trans hL₂_sub hLK, hL₂_ne, hL₂_closed, hL₂_mul⟩
  have hL₂_eq : L₂ = L := Set.Subset.antisymm hL₂_sub (hLmin.2 hL₂_S hL₂_sub)
  have hpL₂ : p ∈ L₂ := by rw [hL₂_eq]; exact hpL
  exact ⟨p, hLK hpL, hpL₂.2⟩

def c17_tailSet (N : ℕ) : Set (Finset ℕ) :=
  { F : Finset ℕ | F.Nonempty ∧ ∀ n ∈ F, N ≤ n }

lemma c17_exists_tail_idempotent :
    ∃ p : Ultrafilter (Finset ℕ),
      (∀ N : ℕ, c17_tailSet N ∈ p) ∧ c17_ultraprod (· ∪ ·) p p = p := by
  let K : Set (Ultrafilter (Finset ℕ)) := { p | ∀ N : ℕ, c17_tailSet N ∈ p }
  have hKne : K.Nonempty := by
    let F : Filter (Finset ℕ) :=
      { sets := { A : Set (Finset ℕ) | ∃ N : ℕ, c17_tailSet N ⊆ A }
        univ_sets := ⟨0, Set.subset_univ _⟩
        sets_of_superset := by
          rintro A B ⟨N, hNA⟩ hAB
          exact ⟨N, Set.Subset.trans hNA hAB⟩
        inter_sets := by
          rintro A B ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
          refine ⟨max N₁ N₂, fun X hX => ⟨h₁ ⟨hX.1, fun n hn => le_trans (le_max_left _ _) (hX.2 n hn)⟩,
            h₂ ⟨hX.1, fun n hn => le_trans (le_max_right _ _) (hX.2 n hn)⟩⟩⟩ }
    have hFne : F.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have hempty : (∅ : Set (Finset ℕ)) ∈ F := by
        rw [hbot]
        exact Filter.mem_bot
      obtain ⟨N, hN⟩ := hempty
      have hsing : ({N} : Finset ℕ) ∈ c17_tailSet N :=
        ⟨Finset.singleton_nonempty N, fun n hn => by rw [Finset.mem_singleton.mp hn]⟩
      exact hN hsing
    refine ⟨@Ultrafilter.of (Finset ℕ) F hFne, fun N => ?_⟩
    exact (Ultrafilter.mem_coe).mp ((@Ultrafilter.of_le (Finset ℕ) F hFne) ⟨N, Set.Subset.rfl⟩)
  have hKclosed : c17_IsClosedU K := by
    intro p hp
    simp only [K, Set.mem_ofPred_eq, not_forall] at hp
    obtain ⟨N, hN⟩ := hp
    refine ⟨(c17_tailSet N)ᶜ, (Ultrafilter.compl_mem_iff_notMem).mpr hN, fun q hq => ?_⟩
    exact fun hqc => ((Ultrafilter.compl_mem_iff_notMem).mp hqc) (hq N)
  have hKmul : ∀ p ∈ K, ∀ q ∈ K, c17_ultraprod (· ∪ ·) p q ∈ K := by
    intro p hp q hq N
    rw [c17_mem_ultraprod]
    refine c17_u_mem_of_superset (hp N) fun x hx => ?_
    refine c17_u_mem_of_superset (hq N) fun y hy => ?_
    refine ⟨hx.1.mono Finset.subset_union_left, fun n hn => ?_⟩
    rcases Finset.mem_union.mp hn with hnx | hny
    · exact hx.2 n hnx
    · exact hy.2 n hny
  exact c17_exists_idempotent_in_closed_subsemigroup (· ∪ ·) Finset.union_assoc hKne hKclosed hKmul

lemma c17_not_mem_tail_idempotent_of_sumfree {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (b : ℕ → ℝ) (r : ℝ)
    {p : Ultrafilter (Finset ℕ)} (hpT : ∀ N : ℕ, c17_tailSet N ∈ p)
    (hpIdem : c17_ultraprod (· ∪ ·) p p = p) :
    { F : Finset ℕ | r * (∑ k ∈ F, b k) ∉ S } ∈ p := by
  let C : Set (Finset ℕ) := { F : Finset ℕ | r * (∑ k ∈ F, b k) ∈ S }
  change Cᶜ ∈ p
  rw [Ultrafilter.compl_mem_iff_notMem]
  intro hC
  have hCprod : C ∈ c17_ultraprod (· ∪ ·) p p := by
    rw [hpIdem]
    exact hC
  have hD : { x : Finset ℕ | { y : Finset ℕ | x ∪ y ∈ C } ∈ p } ∈ p :=
    (c17_mem_ultraprod (· ∪ ·) p p C).mp hCprod
  obtain ⟨x, hxC, hxD⟩ := Ultrafilter.nonempty_of_mem (c17_u_inter_mem hC hD)
  let N : ℕ := x.sup (· + 1)
  have htriple : c17_tailSet N ∩ (C ∩ { y : Finset ℕ | x ∪ y ∈ C }) ∈ p :=
    c17_u_inter_mem (hpT N) (c17_u_inter_mem hC hxD)
  obtain ⟨y, hyT, hyC, hxyC⟩ := Ultrafilter.nonempty_of_mem htriple
  have hdisj : Disjoint x y := by
    rw [Finset.disjoint_left]
    intro k hkx hky
    have hle1 : k + 1 ≤ N := Finset.le_sup (f := fun n : ℕ => n + 1) hkx
    have hle2 : N ≤ k := hyT.2 k hky
    omega
  have hsum : r * (∑ k ∈ x ∪ y, b k) = r * (∑ k ∈ x, b k) + r * (∑ k ∈ y, b k) := by
    rw [Finset.sum_union hdisj, mul_add]
  have hxyS : r * (∑ k ∈ x, b k) + r * (∑ k ∈ y, b k) ∈ S := by
    rw [← hsum]
    exact hxyC
  exact hS _ hxC _ hyC hxyS

lemma c17_exists_q_indep_nat : ∃ b : ℕ → ℝ, LinearIndependent ℚ b := by
  have hempty : ∀ a ∈ (∅ : Set ℝ), ∀ b ∈ (∅ : Set ℝ), a + b ∉ (∅ : Set ℝ) := by
    intro a ha
    exact False.elim ha
  obtain ⟨A, _, hAinf, hAli, _⟩ := c11_countable_q_indep_closure hempty
  haveI : Infinite A := hAinf.to_subtype
  let e : ℕ ↪ A := Infinite.natEmbedding A
  exact ⟨fun n => (e n : ℝ), hAli.comp e e.injective⟩

def c17_FS (a : ℕ → ℝ) : Set ℝ :=
  { x : ℝ | ∃ I : Finset ℕ, I.Nonempty ∧ x = ∑ i ∈ I, a i }

lemma c18_block_sum_linearIndependent {b : ℕ → ℝ} (hb : LinearIndependent ℚ b)
    {f : ℕ → Finset ℕ} (hfne : ∀ n, (f n).Nonempty)
    (hdisj : ∀ m n, m < n → Disjoint (f m) (f n)) :
    LinearIndependent ℚ (fun i => ∑ k ∈ f i, b k) := by
  have hpw : Pairwise (fun m n => Disjoint (f m) (f n)) := by
    intro m n hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj m n hlt
    · exact (hdisj n m hgt).symm
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hsum : ∑ k ∈ s.biUnion f,
      (if h : ∃ j ∈ s, k ∈ f j then g (Classical.choose h) else (0 : ℚ)) • b k = 0 := by
    rw [Finset.sum_biUnion (fun x _ y _ hxy => hpw hxy)]
    have hterm : ∀ j ∈ s,
        ∑ k ∈ f j, (if h : ∃ j' ∈ s, k ∈ f j' then g (Classical.choose h) else (0 : ℚ)) • b k =
        g j • ∑ k ∈ f j, b k := by
      intro j hj
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hex : ∃ j' ∈ s, k ∈ f j' := ⟨j, hj, hk⟩
      rw [dif_pos hex]
      have hch := Classical.choose_spec hex
      have heq : Classical.choose hex = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hpw hne) hch.2 hk
      rw [heq]
    rw [Finset.sum_congr rfl hterm]
    exact hg
  rcases hfne i with ⟨k0, hk0⟩
  have hk0_mem : k0 ∈ s.biUnion f := Finset.mem_biUnion.mpr ⟨i, hi, hk0⟩
  have hcoeff := (linearIndependent_iff'.mp hb) (s.biUnion f)
    (fun k => if h : ∃ j ∈ s, k ∈ f j then g (Classical.choose h) else 0) hsum k0 hk0_mem
  have hex : ∃ j ∈ s, k0 ∈ f j := ⟨i, hi, hk0⟩
  rw [dif_pos hex] at hcoeff
  have hch := Classical.choose_spec hex
  have heq : Classical.choose hex = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hpw hne) hch.2 hk0
  rwa [heq] at hcoeff

lemma c18_diagonal_hindman_extract {p : Ultrafilter (Finset ℕ)}
    (hpT : ∀ N : ℕ, c17_tailSet N ∈ p) (hpIdem : c17_ultraprod (· ∪ ·) p p = p)
    (D : ℕ → Set (Finset ℕ)) (hD : ∀ n : ℕ, D n ∈ p) :
    ∃ f : ℕ → Finset ℕ, (∀ n, (f n).Nonempty) ∧
      (∀ m n, m < n → Disjoint (f m) (f n)) ∧
      (∀ I : Finset ℕ, (hI : I.Nonempty) → I.biUnion f ∈ D (I.min' hI)) := by
  have hpick : ∀ (A : Set (Finset ℕ)) (N : ℕ), A ∈ p →
      ∃ x : Finset ℕ, x ∈ A ∧ { y : Finset ℕ | x ∪ y ∈ A } ∈ p ∧ x ∈ c17_tailSet N := by
    intro A N hA
    have hA' : A ∈ c17_ultraprod (· ∪ ·) p p := hpIdem.symm ▸ hA
    have hstar : { x : Finset ℕ | { y : Finset ℕ | x ∪ y ∈ A } ∈ p } ∈ p :=
      (c17_mem_ultraprod (· ∪ ·) p p A).mp hA'
    have hmem : (A ∩ { x : Finset ℕ | { y : Finset ℕ | x ∪ y ∈ A } ∈ p }) ∩ c17_tailSet N ∈ p :=
      c17_u_inter_mem (c17_u_inter_mem hA hstar) (hpT N)
    have hne : ((A ∩ { x : Finset ℕ | { y : Finset ℕ | x ∪ y ∈ A } ∈ p }) ∩ c17_tailSet N).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact p.empty_notMem (hempty ▸ hmem)
    rcases hne with ⟨x, ⟨hxA, hxstar⟩, hxT⟩
    exact ⟨x, hxA, hxstar, hxT⟩
  let step : ℕ → { s : Set (Finset ℕ) × ℕ // s.1 ∈ p } → { s : Set (Finset ℕ) × ℕ // s.1 ∈ p } :=
    fun n st =>
      let h := hpick st.1.1 st.1.2 st.2
      let x := Classical.choose h
      have hx := Classical.choose_spec h
      ⟨((st.1.1 ∩ { y : Finset ℕ | x ∪ y ∈ st.1.1 }) ∩ D (n + 1), x.sup (· + 1)),
        c17_u_inter_mem (c17_u_inter_mem st.2 hx.2.1) (hD (n + 1))⟩
  let st : ℕ → { s : Set (Finset ℕ) × ℕ // s.1 ∈ p } :=
    Nat.rec ⟨(D 0, 0), hD 0⟩ step
  let A : ℕ → Set (Finset ℕ) := fun n => (st n).1.1
  let N : ℕ → ℕ := fun n => (st n).1.2
  let f : ℕ → Finset ℕ := fun n => Classical.choose (hpick (A n) (N n) (st n).2)
  have hf_spec : ∀ n, f n ∈ A n ∧ { y : Finset ℕ | f n ∪ y ∈ A n } ∈ p ∧ f n ∈ c17_tailSet (N n) :=
    fun n => Classical.choose_spec (hpick (A n) (N n) (st n).2)
  have hA_succ : ∀ n, A (n + 1) = (A n ∩ { y : Finset ℕ | f n ∪ y ∈ A n }) ∩ D (n + 1) :=
    fun _ => rfl
  have hN_succ : ∀ n, N (n + 1) = (f n).sup (· + 1) :=
    fun _ => rfl
  have hA_sub_D : ∀ n, A n ⊆ D n := by
    intro n
    cases n with
    | zero => exact Set.Subset.rfl
    | succ k =>
      rw [hA_succ k]
      exact Set.inter_subset_right
  have hA_anti : ∀ m n, m ≤ n → A n ⊆ A m := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih =>
      exact Set.Subset.trans (by rw [hA_succ]; exact Set.Subset.trans Set.inter_subset_left Set.inter_subset_left) ih
  have hA_shift : ∀ m n, m < n → ∀ y ∈ A n, f m ∪ y ∈ A m := by
    intro m n hmn y hy
    have h1 : y ∈ A (m + 1) := hA_anti (m + 1) n hmn hy
    rw [hA_succ m] at h1
    exact h1.1.2
  have hN_strict : StrictMono N := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    have hT : f n ∈ c17_tailSet (N n) := (hf_spec n).2.2
    rcases hT.1 with ⟨k, hk⟩
    have hNk : N n ≤ k := hT.2 k hk
    have hsup : k + 1 ≤ (f n).sup (· + 1) := Finset.le_sup (f := (· + 1)) hk
    rw [hN_succ n]
    omega
  have hdisj : ∀ m n, m < n → Disjoint (f m) (f n) := by
    intro m n hmn
    rw [Finset.disjoint_left]
    intro k hkm hkn
    have hk_lt : k < N (m + 1) := by
      have hsup : k + 1 ≤ (f m).sup (· + 1) := Finset.le_sup (f := (· + 1)) hkm
      rw [hN_succ m]
      omega
    have hN_le : N (m + 1) ≤ N n := hN_strict.monotone hmn
    have hN_le_k : N n ≤ k := (hf_spec n).2.2.2 k hkn
    omega
  have hbiUnion_mem : ∀ I : Finset ℕ, (hI : I.Nonempty) → I.biUnion f ∈ A (I.min' hI) := by
    intro I hI
    generalize hc : I.card = c
    induction c generalizing I with
    | zero =>
      exact False.elim ((Finset.card_ne_zero.mpr hI) hc)
    | succ c ih =>
      let m := I.min' hI
      have hmI : m ∈ I := Finset.min'_mem I hI
      let J := I.erase m
      by_cases hJ : J.Nonempty
      · have hJcard : J.card = c := by
          dsimp only [J]
          rw [Finset.card_erase_of_mem hmI]
          omega
        have hJmem : J.biUnion f ∈ A (J.min' hJ) := ih J hJ hJcard
        have hm_lt : m < J.min' hJ := by
          have hminJ : J.min' hJ ∈ J := Finset.min'_mem J hJ
          have hmemI : J.min' hJ ∈ I := Finset.mem_of_mem_erase hminJ
          have hne : J.min' hJ ≠ m := Finset.ne_of_mem_erase hminJ
          have hle : m ≤ J.min' hJ := Finset.min'_le I _ hmemI
          omega
        have hshift : f m ∪ J.biUnion f ∈ A m := hA_shift m (J.min' hJ) hm_lt _ hJmem
        have hIeq : I = insert m J := (Finset.insert_erase hmI).symm
        have hbi : I.biUnion f = f m ∪ J.biUnion f := by
          calc I.biUnion f = (insert m J).biUnion f := congrArg (fun s => s.biUnion f) hIeq
            _ = f m ∪ J.biUnion f := Finset.biUnion_insert
        rw [hbi]
        exact hshift
      · rw [Finset.not_nonempty_iff_eq_empty] at hJ
        have hIeq : I = {m} := by
          have h1 : insert m J = I := Finset.insert_erase hmI
          rw [hJ] at h1
          exact h1.symm
        have hbi : I.biUnion f = f m := by
          calc I.biUnion f = ({m} : Finset ℕ).biUnion f := congrArg (fun s => s.biUnion f) hIeq
            _ = f m := Finset.singleton_biUnion
        rw [hbi]
        exact (hf_spec m).1
  refine ⟨f, fun n => (hf_spec n).2.2.1, hdisj, fun I hI => hA_sub_D (I.min' hI) (hbiUnion_mem I hI)⟩

lemma c18_hindman_finset_mult_fs_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (R : Finset ℝ) :
    ∃ a : ℕ → ℝ, LinearIndependent ℚ a ∧
      ∀ r ∈ R, ∀ x ∈ c17_FS a, r * x ∉ S := by
  rcases c17_exists_tail_idempotent with ⟨p, hpT, hpIdem⟩
  rcases c17_exists_q_indep_nat with ⟨b, hb⟩
  have hD_mem : ∀ F_R : Finset ℝ, (⋂ r ∈ F_R, { F : Finset ℕ | r * (∑ k ∈ F, b k) ∉ S }) ∈ p := by
    intro F_R
    induction F_R using Finset.induction_on with
    | empty =>
      have : (⋂ r ∈ (∅ : Finset ℝ), { F : Finset ℕ | r * (∑ k ∈ F, b k) ∉ S }) = Set.univ := by
        ext F; simp
      rw [this]
      exact c17_u_univ_mem p
    | @insert r0 s _ ih =>
      have : (⋂ r ∈ insert r0 s, { F : Finset ℕ | r * (∑ k ∈ F, b k) ∉ S }) =
          { F : Finset ℕ | r0 * (∑ k ∈ F, b k) ∉ S } ∩
          (⋂ r ∈ s, { F : Finset ℕ | r * (∑ k ∈ F, b k) ∉ S }) := by
        ext F; simp
      rw [this]
      exact c17_u_inter_mem (c17_not_mem_tail_idempotent_of_sumfree hS b r0 hpT hpIdem) ih
  let D : ℕ → Set (Finset ℕ) := fun _ => ⋂ r ∈ R, { F : Finset ℕ | r * (∑ k ∈ F, b k) ∉ S }
  rcases c18_diagonal_hindman_extract hpT hpIdem D (fun _ => hD_mem R) with ⟨f, hfne, hdisj, hFS⟩
  refine ⟨fun i => ∑ k ∈ f i, b k, c18_block_sum_linearIndependent hb hfne hdisj, ?_⟩
  intro r hr x hx
  rcases hx with ⟨I, hI, rfl⟩
  have hmem := hFS I hI
  have hpw : (I : Set ℕ).PairwiseDisjoint f := by
    intro m _ n _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj m n hlt
    · exact (hdisj n m hgt).symm
  have hsum : ∑ i ∈ I, ∑ k ∈ f i, b k = ∑ k ∈ I.biUnion f, b k :=
    (Finset.sum_biUnion hpw).symm
  rw [hsum]
  exact Set.mem_iInter₂.mp hmem r hr

lemma c18_hindman_countable_mult_tail_fs_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (r : ℕ → ℝ) :
    ∃ a : ℕ → ℝ, LinearIndependent ℚ a ∧
      ∀ n : ℕ, ∀ I : Finset ℕ, I.Nonempty → (∀ i ∈ I, n ≤ i) →
        r n * (∑ i ∈ I, a i) ∉ S := by
  rcases c17_exists_tail_idempotent with ⟨p, hpT, hpIdem⟩
  rcases c17_exists_q_indep_nat with ⟨b, hb⟩
  let D : ℕ → Set (Finset ℕ) :=
    fun n => ⋂ j ∈ Finset.range (n + 1), { F : Finset ℕ | r j * (∑ k ∈ F, b k) ∉ S }
  have hD : ∀ n, D n ∈ p := by
    intro n
    have hrec : ∀ s : Finset ℕ, (⋂ j ∈ s, { F : Finset ℕ | r j * (∑ k ∈ F, b k) ∉ S }) ∈ p := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have : (⋂ j ∈ (∅ : Finset ℕ), { F : Finset ℕ | r j * (∑ k ∈ F, b k) ∉ S }) = Set.univ := by
          ext F; simp
        rw [this]
        exact c17_u_univ_mem p
      | @insert j0 s _ ih =>
        have : (⋂ j ∈ insert j0 s, { F : Finset ℕ | r j * (∑ k ∈ F, b k) ∉ S }) =
            { F : Finset ℕ | r j0 * (∑ k ∈ F, b k) ∉ S } ∩
            (⋂ j ∈ s, { F : Finset ℕ | r j * (∑ k ∈ F, b k) ∉ S }) := by
          ext F; simp
        rw [this]
        exact c17_u_inter_mem (c17_not_mem_tail_idempotent_of_sumfree hS b (r j0) hpT hpIdem) ih
    exact hrec (Finset.range (n + 1))
  rcases c18_diagonal_hindman_extract hpT hpIdem D hD with ⟨f, hfne, hdisj, hFS⟩
  refine ⟨fun i => ∑ k ∈ f i, b k, c18_block_sum_linearIndependent hb hfne hdisj, ?_⟩
  intro n I hI hge
  have hmem := hFS I hI
  have hn_le : n ≤ I.min' hI := hge (I.min' hI) (Finset.min'_mem I hI)
  have hn_mem : n ∈ Finset.range (I.min' hI + 1) := Finset.mem_range.mpr (by omega)
  have hpw : (I : Set ℕ).PairwiseDisjoint f := by
    intro m _ n' _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj m n' hlt
    · exact (hdisj n' m hgt).symm
  have hsum : ∑ i ∈ I, ∑ k ∈ f i, b k = ∑ k ∈ I.biUnion f, b k :=
    (Finset.sum_biUnion hpw).symm
  rw [hsum]
  exact Set.mem_iInter₂.mp hmem n hn_mem

lemma c18_hindman_all_rat_tail_fs_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    ∃ a : ℕ → ℝ, LinearIndependent ℚ a ∧
      ∀ q : ℚ, ∃ N : ℕ, ∀ I : Finset ℕ, I.Nonempty → (∀ i ∈ I, N ≤ i) →
        (q : ℝ) * (∑ i ∈ I, a i) ∉ S := by
  rcases exists_surjective_nat ℚ with ⟨e, he⟩
  rcases c18_hindman_countable_mult_tail_fs_closure hS (fun n => (e n : ℝ)) with ⟨a, ha, htail⟩
  refine ⟨a, ha, ?_⟩
  intro q
  rcases he q with ⟨n, rfl⟩
  exact ⟨n, htail n⟩

lemma c19_exists_q_indep_subset_continuum {A : Set ℝ}
    (hA : Cardinal.mk ↑A = Cardinal.continuum) :
    ∃ B ⊆ A, Cardinal.mk ↑B = Cardinal.continuum ∧ LinearIndependent ℚ ((↑) : B → ℝ) := by
  obtain ⟨B, hBA, hspan, hli⟩ := exists_linearIndependent ℚ A
  refine ⟨B, hBA, ?_, hli⟩
  apply le_antisymm
  · exact le_trans (Cardinal.mk_le_mk_of_subset hBA) hA.le
  · by_contra hlt
    push Not at hlt
    let f : List (ℚ × B) → ℝ := fun l => (l.map (fun p => (p.1 : ℝ) * (p.2 : ℝ))).sum
    have hsub : A ⊆ Set.range f := by
      intro a ha
      have hmem : a ∈ Submodule.span ℚ B := by
        rw [hspan]
        exact Submodule.subset_span ha
      refine Submodule.span_induction (p := fun x _ => x ∈ Set.range f) ?_ ?_ ?_ ?_ hmem
      · intro x hx
        refine ⟨[(1, ⟨x, hx⟩)], ?_⟩
        simp [f]
      · refine ⟨[], ?_⟩
        simp [f]
      · intro x y _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
        refine ⟨l₁ ++ l₂, ?_⟩
        simp [f, List.map_append, List.sum_append, hl₁, hl₂]
      · intro q x _ ⟨l, hl⟩
        refine ⟨l.map (fun p => (q * p.1, p.2)), ?_⟩
        have hmul : ∀ m : List (ℚ × B),
            f (m.map (fun p => (q * p.1, p.2))) = (q : ℝ) * f m := by
          intro m
          induction m with
          | nil => simp [f]
          | cons hd tl ih =>
            simp only [f, List.map_cons, List.sum_cons, Rat.cast_mul, mul_assoc] at ih ⊢
            rw [ih, mul_add]
        rw [hmul, hl, Rat.smul_def]
    have hcard_A : Cardinal.mk ↑A ≤ Cardinal.mk (List (ℚ × B)) :=
      le_trans (Cardinal.mk_le_mk_of_subset hsub) Cardinal.mk_range_le
    have hprod_lt : Cardinal.mk (ℚ × B) < Cardinal.continuum := by
      simp only [Cardinal.mk_prod, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum
        (lt_of_le_of_lt Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_continuum) hlt
    have hlist_lt : Cardinal.mk (List (ℚ × B)) < Cardinal.continuum :=
      lt_of_le_of_lt (Cardinal.mk_list_le_max _)
        (max_lt Cardinal.aleph0_lt_continuum hprod_lt)
    have : Cardinal.continuum < Cardinal.continuum := by
      calc Cardinal.continuum = Cardinal.mk ↑A := hA.symm
        _ ≤ Cardinal.mk (List (ℚ × B)) := hcard_A
        _ < Cardinal.continuum := hlist_lt
    exact lt_irrefl _ this

lemma c19_continuum_closure_to_q_indep {S A : Set ℝ}
    (hAS : A ⊆ Sᶜ) (hAcard : Cardinal.mk ↑A = Cardinal.continuum)
    (hAA : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S) :
    ∃ B ⊆ Sᶜ, Cardinal.mk ↑B = Cardinal.continuum ∧
      LinearIndependent ℚ ((↑) : B → ℝ) ∧ ∀ x ∈ B, ∀ y ∈ B, x + y ∉ S := by
  obtain ⟨B, hBA, hBcard, hBli⟩ := c19_exists_q_indep_subset_continuum hAcard
  exact ⟨B, hBA.trans hAS, hBcard, hBli, fun x hx y hy => hAA x (hBA hx) y (hBA hy)⟩

lemma c19_compact_pos_measure_three_shift {K : Set ℝ}
    (hK : IsCompact K) (hpos : 0 < MeasureTheory.volume K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ,
      0 < MeasureTheory.volume
        (K ∩ ((fun x => x + t / 2) ⁻¹' K) ∩ ((fun x => x + t) ⁻¹' K)) := by
  have hlt_top : MeasureTheory.volume K < ⊤ := hK.measure_lt_top
  have htoReal_pos : 0 < (MeasureTheory.volume K).toReal :=
    ENNReal.toReal_pos hpos.ne' hlt_top.ne
  set ε : ENNReal := ENNReal.ofReal ((MeasureTheory.volume K).toReal / 3)
  have hε_ne : ε ≠ 0 := by
    simp only [ε, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨U, hKU, hUopen, hUlt, hUdiff⟩ :=
    hK.measurableSet.exists_isOpen_sdiff_lt hlt_top.ne hε_ne
  obtain ⟨r, hrpos, hrsub⟩ := hK.exists_thickening_subset_open hUopen hKU
  set t : ℝ := min (δ / 2) (r / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_lt_r : t < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨t, ⟨ht_pos, ht_lt_δ⟩, ?_⟩
  set L := K ∩ ((fun x => x + t / 2) ⁻¹' K) ∩ ((fun x => x + t) ⁻¹' K)
  have hcover : K ⊆ L ∪ ((fun x => x + t / 2) ⁻¹' (U \ K)) ∪ ((fun x => x + t) ⁻¹' (U \ K)) := by
    intro x hx
    by_cases h1 : x + t / 2 ∈ K
    · by_cases h2 : x + t ∈ K
      · exact Or.inl (Or.inl ⟨⟨hx, h1⟩, h2⟩)
      · right
        refine ⟨hrsub ?_, h2⟩
        rw [Metric.mem_thickening_iff]
        refine ⟨x, hx, ?_⟩
        rw [Real.dist_eq]
        have : |x + t - x| = t := by
          rw [show x + t - x = t by ring, abs_of_pos ht_pos]
        rw [this]
        exact ht_lt_r
    · left
      right
      refine ⟨hrsub ?_, h1⟩
      rw [Metric.mem_thickening_iff]
      refine ⟨x, hx, ?_⟩
      rw [Real.dist_eq]
      have : |x + t / 2 - x| = t / 2 := by
        rw [show x + t / 2 - x = t / 2 by ring, abs_of_pos (by linarith)]
      rw [this]
      linarith
  have hmeas_le : MeasureTheory.volume K ≤
      MeasureTheory.volume L + MeasureTheory.volume (U \ K) + MeasureTheory.volume (U \ K) := by
    calc MeasureTheory.volume K
        ≤ MeasureTheory.volume (L ∪ ((fun x => x + t / 2) ⁻¹' (U \ K)) ∪ ((fun x => x + t) ⁻¹' (U \ K))) :=
          MeasureTheory.measure_mono hcover
      _ ≤ MeasureTheory.volume (L ∪ ((fun x => x + t / 2) ⁻¹' (U \ K))) +
            MeasureTheory.volume ((fun x => x + t) ⁻¹' (U \ K)) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ MeasureTheory.volume L + MeasureTheory.volume ((fun x => x + t / 2) ⁻¹' (U \ K)) +
            MeasureTheory.volume ((fun x => x + t) ⁻¹' (U \ K)) :=
          add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
      _ = MeasureTheory.volume L + MeasureTheory.volume (U \ K) + MeasureTheory.volume (U \ K) := by
          rw [MeasureTheory.measure_preimage_add_right, MeasureTheory.measure_preimage_add_right]
  by_contra hL0
  push Not at hL0
  have hLzero : MeasureTheory.volume L = 0 := le_antisymm hL0 bot_le
  rw [hLzero, zero_add] at hmeas_le
  have hdiff_ne : MeasureTheory.volume (U \ K) ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.sdiff_subset) hUlt)
  have htoReal_le : (MeasureTheory.volume K).toReal ≤
      (MeasureTheory.volume (U \ K)).toReal + (MeasureTheory.volume (U \ K)).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdiff_ne, hdiff_ne⟩) hmeas_le
    rwa [ENNReal.toReal_add hdiff_ne hdiff_ne] at h1
  have htoReal_lt : (MeasureTheory.volume (U \ K)).toReal < (MeasureTheory.volume K).toReal / 3 := by
    have h2 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hUdiff
    rwa [ENNReal.toReal_ofReal (by linarith)] at h2
  linarith

lemma c19_compact_pair_cantor_closure {S K₁ K₂ : Set ℝ}
    (hK₁_sub : K₁ ⊆ Sᶜ) (hK₂_sub : K₂ ⊆ Sᶜ) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hpos : 0 < MeasureTheory.volume (K₁ ∩ (fun x => 2 * x) ⁻¹' K₂)) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  let H₀ : Set ℝ := K₁ ∩ (fun x => 2 * x) ⁻¹' K₂
  have hH₀_comp : IsCompact H₀ :=
    hK₁.inter_right (hK₂.isClosed.preimage (continuous_const.mul continuous_id))
  let State := { p : Set ℝ × ℝ // IsCompact p.1 ∧ 0 < MeasureTheory.volume p.1 ∧ 0 < p.2 }
  let step : State → State := fun s =>
    let h := c19_compact_pos_measure_three_shift s.2.1 s.2.2.1 (by linarith [s.2.2.2] : 0 < s.1.2 / 3)
    let t := Classical.choose h
    have ht := Classical.choose_spec h
    let H' := s.1.1 ∩ ((fun x => x + t / 2) ⁻¹' s.1.1) ∩ ((fun x => x + t) ⁻¹' s.1.1)
    have hH'_comp : IsCompact H' :=
      (s.2.1.inter_right (s.2.1.isClosed.preimage (continuous_id.add continuous_const))).inter_right
        (s.2.1.isClosed.preimage (continuous_id.add continuous_const))
    ⟨(H', t), hH'_comp, ht.2, ht.1.1⟩
  let seq : ℕ → State := Nat.rec ⟨(H₀, 1), hH₀_comp, hpos, by norm_num⟩ (fun _ s => step s)
  let H : ℕ → Set ℝ := fun n => (seq n).1.1
  let t : ℕ → ℝ := fun n => (seq (n + 1)).1.2
  have hH_comp : ∀ n, IsCompact (H n) := fun n => (seq n).2.1
  have hH_pos : ∀ n, 0 < MeasureTheory.volume (H n) := fun n => (seq n).2.2.1
  have ht_pos : ∀ n, 0 < t n := fun n => (seq (n + 1)).2.2.2
  have ht_spec : ∀ n, t n < (seq n).1.2 / 3 ∧
      H (n + 1) = H n ∩ ((fun x => x + t n / 2) ⁻¹' H n) ∩ ((fun x => x + t n) ⁻¹' H n) := by
    intro n
    have h := Classical.choose_spec
      (c19_compact_pos_measure_three_shift (seq n).2.1 (seq n).2.2.1
        (by linarith [(seq n).2.2.2] : 0 < (seq n).1.2 / 3))
    exact ⟨h.1.2, rfl⟩
  have ht_0 : t 0 < 1 / 3 := (ht_spec 0).1
  have ht_succ : ∀ n, t (n + 1) < t n / 3 := fun n => (ht_spec (n + 1)).1
  have hH_anti : ∀ n, H (n + 1) ⊆ H n := by
    intro n x hx
    rw [(ht_spec n).2] at hx
    exact hx.1.1
  have hH_ne : ∀ n, (H n).Nonempty := by
    intro n
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hH_pos n
    rw [h, MeasureTheory.measure_empty] at this
    exact lt_irrefl _ this
  obtain ⟨x₀, hx₀⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      H hH_anti hH_ne (hH_comp 0) (fun n => (hH_comp n).isClosed)
  have hx₀_mem : ∀ n, x₀ ∈ H n := Set.mem_iInter.mp hx₀
  have ht_bound : ∀ n, t n ≤ (1 / 3 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => linarith [ht_0]
    | succ k ih =>
      have hk := ht_succ k
      rw [pow_succ]
      linarith
  have ht_tail_bound : ∀ m k, t (m + 1 + k) ≤ (t m / 3) * (1 / 3 : ℝ) ^ k := by
    intro m k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, mul_one]
      linarith [ht_succ m]
    | succ k ih =>
      have hk := ht_succ (m + 1 + k)
      have hidx : m + 1 + (k + 1) = m + 1 + k + 1 := by omega
      rw [hidx, pow_succ]
      linarith
  have hgeom_sum : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht_summable : Summable t := by
    refine Summable.of_nonneg_of_le (fun n => (ht_pos n).le) (fun n => ?_) (hgeom_sum.mul_left (1 / 3))
    have := ht_bound n
    rw [pow_succ'] at this
    exact this
  let term : (ℕ → Bool) → ℕ → ℝ := fun b n => if b n then t n else 0
  have hterm_summable : ∀ b, Summable (term b) := fun b =>
    Summable.of_nonneg_of_le
      (fun n => by dsimp only [term]; split_ifs <;> linarith [ht_pos n])
      (fun n => by dsimp only [term]; split_ifs <;> linarith [ht_pos n])
      ht_summable
  let φ : (ℕ → Bool) → ℝ := fun b => x₀ + ∑' n, term b n
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ heq
    by_contra hne
    have hex : ∃ n, b₁ n ≠ b₂ n := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    classical
    let m := Nat.find hex
    have hm_ne : b₁ m ≠ b₂ m := Nat.find_spec hex
    have hm_lt : ∀ i < m, b₁ i = b₂ i := fun i hi => by
      by_contra h
      exact Nat.find_min hex hi h
    have htsum_eq : ∑' n, term b₁ n = ∑' n, term b₂ n := add_left_cancel heq
    have hs1 := (hterm_summable b₁).sum_add_tsum_nat_add (m + 1)
    have hs2 := (hterm_summable b₂).sum_add_tsum_nat_add (m + 1)
    have hpref : ∑ i ∈ Finset.range m, term b₁ i = ∑ i ∈ Finset.range m, term b₂ i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [term, hm_lt i (Finset.mem_range.mp hi)]
    have htail_le : ∀ b, ∑' k, term b (k + (m + 1)) ≤ t m / 2 := by
      intro b
      have h1 : ∑' k, term b (k + (m + 1)) ≤ ∑' k, (t m / 3) * (1 / 3 : ℝ) ^ k := by
        apply Summable.tsum_le_tsum _ ((hterm_summable b).comp_injective (add_left_injective (m + 1)))
          (hgeom_sum.mul_left (t m / 3))
        intro k
        change term b (k + (m + 1)) ≤ (t m / 3) * (1 / 3 : ℝ) ^ k
        have hidx : k + (m + 1) = m + 1 + k := by omega
        rw [hidx]
        dsimp only [term]
        split_ifs
        · exact ht_tail_bound m k
        · exact mul_nonneg (by linarith [ht_pos m]) (pow_nonneg (by norm_num) k)
      have h2 : ∑' k, (t m / 3) * (1 / 3 : ℝ) ^ k = t m / 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      linarith
    have htail_nonneg : ∀ b, 0 ≤ ∑' k, term b (k + (m + 1)) := fun b =>
      tsum_nonneg (fun k => by dsimp only [term]; split_ifs <;> linarith [ht_pos (k + (m + 1))])
    rw [Finset.sum_range_succ] at hs1 hs2
    have hdiff_eq : term b₁ m + ∑' k, term b₁ (k + (m + 1)) =
        term b₂ m + ∑' k, term b₂ (k + (m + 1)) := by
      linarith [hs1, hs2, htsum_eq, hpref]
    cases hb₁ : b₁ m <;> cases hb₂ : b₂ m
    · exact hm_ne (hb₁.trans hb₂.symm)
    · simp only [term, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hdiff_eq
      linarith [htail_le b₁, htail_nonneg b₂, ht_pos m]
    · simp only [term, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hdiff_eq
      linarith [htail_le b₂, htail_nonneg b₁, ht_pos m]
    · exact hm_ne (hb₁.trans hb₂.symm)
  have h_shift : ∀ d k y, y ∈ H (k + d) → ∀ c : ℕ → ℝ,
      (∀ i, c i = 0 ∨ c i = 1 / 2 ∨ c i = 1) →
      y + ∑ i ∈ Finset.Ico k (k + d), c i * t i ∈ H k := by
    intro d
    induction d with
    | zero =>
      intro k y hy c _
      simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
      exact hy
    | succ d ih =>
      intro k y hy c hc
      have hidx : k + (d + 1) = (k + 1) + d := by omega
      rw [hidx] at hy
      have hz : y + ∑ i ∈ Finset.Ico (k + 1) ((k + 1) + d), c i * t i ∈ H (k + 1) :=
        ih (k + 1) y hy c hc
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + (d + 1)), hidx]
      have hrew : y + (c k * t k + ∑ i ∈ Finset.Ico (k + 1) ((k + 1) + d), c i * t i) =
          (y + ∑ i ∈ Finset.Ico (k + 1) ((k + 1) + d), c i * t i) + c k * t k := by ring
      rw [hrew]
      rw [(ht_spec k).2] at hz
      rcases hc k with h0 | h12 | h1
      · rw [h0, zero_mul, add_zero]; exact hz.1.1
      · rw [h12, show (1 / 2 : ℝ) * t k = t k / 2 by ring]; exact hz.1.2
      · rw [h1, one_mul]; exact hz.2
  refine ⟨Set.range φ, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    have hmem_K₁ : φ b ∈ K₁ := by
      have htend : Filter.Tendsto
          (fun d => x₀ + ∑ i ∈ Finset.range d, term b i)
          Filter.atTop (nhds (φ b)) :=
        tendsto_const_nhds.add (hterm_summable b).hasSum.tendsto_sum_nat
      apply hK₁.isClosed.mem_of_tendsto htend
      filter_upwards with d
      have hstep := h_shift d 0 x₀ (by simpa using hx₀_mem d)
        (fun i => if b i then 1 else 0)
        (fun i => by split_ifs <;> simp)
      have heq_sum : ∑ i ∈ Finset.range d, term b i =
          ∑ i ∈ Finset.Ico 0 (0 + d), (if b i then (1 : ℝ) else 0) * t i := by
        simp only [zero_add, Nat.Ico_zero_eq_range]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [term]
        split_ifs <;> ring
      rw [heq_sum]
      exact hstep.1
    exact hK₁_sub hmem_K₁
  · rw [Cardinal.mk_range_eq φ hφ_inj, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0]
  · rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩
    have hmem_K₂ : φ b₁ + φ b₂ ∈ K₂ := by
      have htend : Filter.Tendsto
          (fun d => (x₀ + ∑ i ∈ Finset.range d, term b₁ i) +
            (x₀ + ∑ i ∈ Finset.range d, term b₂ i))
          Filter.atTop (nhds (φ b₁ + φ b₂)) :=
        (tendsto_const_nhds.add (hterm_summable b₁).hasSum.tendsto_sum_nat).add
          (tendsto_const_nhds.add (hterm_summable b₂).hasSum.tendsto_sum_nat)
      apply hK₂.isClosed.mem_of_tendsto htend
      filter_upwards with d
      let c : ℕ → ℝ := fun i => ((if b₁ i then (1 : ℝ) else 0) + (if b₂ i then 1 else 0)) / 2
      have hc : ∀ i, c i = 0 ∨ c i = 1 / 2 ∨ c i = 1 := by
        intro i
        dsimp only [c]
        cases b₁ i <;> cases b₂ i <;> norm_num
      have hstep := h_shift d 0 x₀ (by simpa using hx₀_mem d) c hc
      have h2 := hstep.2
      have hrew : (x₀ + ∑ i ∈ Finset.range d, term b₁ i) +
          (x₀ + ∑ i ∈ Finset.range d, term b₂ i) =
          2 * (x₀ + ∑ i ∈ Finset.Ico 0 (0 + d), c i * t i) := by
        simp only [zero_add, Nat.Ico_zero_eq_range]
        rw [mul_add, Finset.mul_sum]
        have hsum : ∑ i ∈ Finset.range d, term b₁ i + ∑ i ∈ Finset.range d, term b₂ i =
            ∑ i ∈ Finset.range d, 2 * (c i * t i) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [term, c]
          cases b₁ i <;> cases b₂ i <;> simp <;> ring
        linarith
      rw [hrew]
      exact h2
    exact hK₂_sub hmem_K₂

lemma c19_exists_compact_subset_pos_measure {M : Set ℝ}
    (hM : MeasurableSet M) (hpos : 0 < MeasureTheory.volume M) :
    ∃ K ⊆ M, IsCompact K ∧ 0 < MeasureTheory.volume K := by
  have hexR : ∃ R : ℕ, 0 < MeasureTheory.volume (M ∩ Set.Icc (-(R : ℝ)) R) := by
    by_contra hall
    push Not at hall
    have hzero : ∀ R : ℕ, MeasureTheory.volume (M ∩ Set.Icc (-(R : ℝ)) R) = 0 :=
      fun R => le_antisymm (hall R) bot_le
    have hcov : M ⊆ ⋃ R : ℕ, M ∩ Set.Icc (-(R : ℝ)) R := by
      intro x hx
      obtain ⟨R, hR⟩ := exists_nat_gt |x|
      refine Set.mem_iUnion.mpr ⟨R, hx, ?_, ?_⟩
      · have := (abs_lt.mp hR).1; linarith
      · have := (abs_lt.mp hR).2; linarith
    have hM0 : MeasureTheory.volume M = 0 :=
      le_antisymm (le_trans (MeasureTheory.measure_mono hcov) (MeasureTheory.measure_iUnion_null hzero).le) bot_le
    rw [hM0] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨R, hRpos⟩ := hexR
  set I : Set ℝ := Set.Icc (-(R : ℝ)) R
  set E : Set ℝ := M ∩ I
  have hEmeas : MeasurableSet E := hM.inter measurableSet_Icc
  have hElt : MeasureTheory.volume E < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_right) isCompact_Icc.measure_lt_top
  have hEtoReal_pos : 0 < (MeasureTheory.volume E).toReal :=
    ENNReal.toReal_pos hRpos.ne' hElt.ne
  set C : Set ℝ := I \ E
  have hCmeas : MeasurableSet C := measurableSet_Icc.diff hEmeas
  have hClt : MeasureTheory.volume C < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.sdiff_subset) isCompact_Icc.measure_lt_top
  set ε : ENNReal := ENNReal.ofReal ((MeasureTheory.volume E).toReal / 2)
  have hε_ne : ε ≠ 0 := by
    simp only [ε, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨U, hCU, hUopen, hUlt, hUdiff⟩ := hCmeas.exists_isOpen_sdiff_lt hClt.ne hε_ne
  set K : Set ℝ := I \ U
  have hKcomp : IsCompact K := isCompact_Icc.diff hUopen
  have hKE : K ⊆ E := by
    intro x ⟨hxI, hxU⟩
    by_contra hxE
    exact hxU (hCU ⟨hxI, hxE⟩)
  have hEcov : E ⊆ K ∪ (U \ C) := by
    intro x hxE
    by_cases hxU : x ∈ U
    · exact Or.inr ⟨hxU, fun hxC => hxC.2 hxE⟩
    · exact Or.inl ⟨hxE.2, hxU⟩
  refine ⟨K, hKE.trans Set.inter_subset_left, hKcomp, ?_⟩
  by_contra hK0
  push Not at hK0
  have hKzero : MeasureTheory.volume K = 0 := le_antisymm hK0 bot_le
  have hEle : MeasureTheory.volume E ≤ MeasureTheory.volume (U \ C) := by
    calc MeasureTheory.volume E
        ≤ MeasureTheory.volume (K ∪ (U \ C)) := MeasureTheory.measure_mono hEcov
      _ ≤ MeasureTheory.volume K + MeasureTheory.volume (U \ C) := MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume (U \ C) := by rw [hKzero, zero_add]
  have hdiff_ne : MeasureTheory.volume (U \ C) ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.sdiff_subset) hUlt)
  have h1 := ENNReal.toReal_mono hdiff_ne hEle
  have h2 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hUdiff
  rw [ENNReal.toReal_ofReal (by linarith)] at h2
  linarith

lemma c19_compl_pair_measure_closure {S B₁ B₂ : Set ℝ}
    (hB₁ : B₁ ⊆ Sᶜ) (hB₂ : B₂ ⊆ Sᶜ)
    (hM₁ : MeasureTheory.NullMeasurableSet B₁ MeasureTheory.volume)
    (hM₂ : MeasureTheory.NullMeasurableSet B₂ MeasureTheory.volume)
    (hpos : 0 < MeasureTheory.volume (B₁ ∩ (fun x => 2 * x) ⁻¹' B₂)) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  obtain ⟨M₁, hM₁B, hM₁m, hM₁ae⟩ := hM₁.exists_measurable_subset_ae_eq
  obtain ⟨M₂, hM₂B, hM₂m, hM₂ae⟩ := hM₂.exists_measurable_subset_ae_eq
  have hdiff1 : MeasureTheory.volume (B₁ \ M₁) = 0 := (MeasureTheory.ae_eq_set.mp hM₁ae).2
  have hdiff2 : MeasureTheory.volume (B₂ \ M₂) = 0 := (MeasureTheory.ae_eq_set.mp hM₂ae).2
  have hpre2 : MeasureTheory.volume ((fun x : ℝ => 2 * x) ⁻¹' (B₂ \ M₂)) = 0 := by
    rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), hdiff2, mul_zero]
  have hcov : B₁ ∩ (fun x => 2 * x) ⁻¹' B₂ ⊆
      (M₁ ∩ (fun x => 2 * x) ⁻¹' M₂) ∪ (B₁ \ M₁) ∪ ((fun x => 2 * x) ⁻¹' (B₂ \ M₂)) := by
    intro x ⟨hx1, hx2⟩
    by_cases hm1 : x ∈ M₁
    · by_cases hm2 : 2 * x ∈ M₂
      · exact Or.inl (Or.inl ⟨hm1, hm2⟩)
      · exact Or.inr ⟨hx2, hm2⟩
    · exact Or.inl (Or.inr ⟨hx1, hm1⟩)
  have hMpos : 0 < MeasureTheory.volume (M₁ ∩ (fun x => 2 * x) ⁻¹' M₂) := by
    have hle : MeasureTheory.volume (B₁ ∩ (fun x => 2 * x) ⁻¹' B₂) ≤
        MeasureTheory.volume (M₁ ∩ (fun x => 2 * x) ⁻¹' M₂) := by
      calc MeasureTheory.volume (B₁ ∩ (fun x => 2 * x) ⁻¹' B₂)
          ≤ MeasureTheory.volume ((M₁ ∩ (fun x => 2 * x) ⁻¹' M₂) ∪ (B₁ \ M₁) ∪
              ((fun x => 2 * x) ⁻¹' (B₂ \ M₂))) := MeasureTheory.measure_mono hcov
        _ ≤ MeasureTheory.volume ((M₁ ∩ (fun x => 2 * x) ⁻¹' M₂) ∪ (B₁ \ M₁)) +
              MeasureTheory.volume ((fun x => 2 * x) ⁻¹' (B₂ \ M₂)) := MeasureTheory.measure_union_le _ _
        _ ≤ MeasureTheory.volume (M₁ ∩ (fun x => 2 * x) ⁻¹' M₂) +
              MeasureTheory.volume (B₁ \ M₁) +
              MeasureTheory.volume ((fun x => 2 * x) ⁻¹' (B₂ \ M₂)) :=
            add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
        _ = MeasureTheory.volume (M₁ ∩ (fun x => 2 * x) ⁻¹' M₂) := by
            rw [hdiff1, hpre2, add_zero, add_zero]
    exact lt_of_lt_of_le hpos hle
  exact c14_compl_pair_pos_measure_closure (hM₁B.trans hB₁) (hM₂B.trans hB₂) hM₁m hM₂m hMpos

lemma c19_interval_pair_baire_closure {S : Set ℝ} {a b : ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hab : a < b)
    (hB₁ : ∃ U₁ : Set ℝ, IsOpen U₁ ∧ IsMeagre (symmDiff (S ∩ Set.Ioo a b) U₁))
    (hB₂ : ∃ U₂ : Set ℝ, IsOpen U₂ ∧ IsMeagre (symmDiff (S ∩ Set.Ioo (2 * a) (2 * b)) U₂)) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases hm₁ : IsMeagre (S ∩ Set.Ioo a b)
  · by_cases hm₂ : IsMeagre (S ∩ Set.Ioo (2 * a) (2 * b))
    · exact c14_interval_pair_meager_closure hab hm₁ hm₂
    · exact c11_baire_core_closure hS Set.inter_subset_left hB₂ hm₂
  · exact c11_baire_core_closure hS Set.inter_subset_left hB₁ hm₁

def c19_ResidualCore (M : Set ℝ) : Prop :=
  c16_ResidualCore M ∧
    (∀ B : Set ℝ, B ⊆ M → MeasureTheory.NullMeasurableSet B MeasureTheory.volume →
      MeasureTheory.volume B = 0) ∧
    (∀ B₁ B₂ : Set ℝ, B₁ ⊆ Mᶜ → B₂ ⊆ Mᶜ →
      MeasureTheory.NullMeasurableSet B₁ MeasureTheory.volume →
      MeasureTheory.NullMeasurableSet B₂ MeasureTheory.volume →
      MeasureTheory.volume (B₁ ∩ (fun x : ℝ => 2 * x) ⁻¹' B₂) = 0) ∧
    (∀ a b : ℝ, a < b →
      ¬ (MeasureTheory.NullMeasurableSet (M ∩ Set.Ioo a b) MeasureTheory.volume ∧
         MeasureTheory.NullMeasurableSet (M ∩ Set.Ioo (2 * a) (2 * b)) MeasureTheory.volume)) ∧
    (∀ a b : ℝ, a < b →
      ¬ ((∃ U₁ : Set ℝ, IsOpen U₁ ∧ IsMeagre (symmDiff (M ∩ Set.Ioo a b) U₁)) ∧
         (∃ U₂ : Set ℝ, IsOpen U₂ ∧ IsMeagre (symmDiff (M ∩ Set.Ioo (2 * a) (2 * b)) U₂))))

lemma probe_c19_core (M : Set ℝ) (h : c19_ResidualCore M) : True := by
  dsimp [c19_ResidualCore] at h
  trace_state
  trivial

lemma probe_c16_core (M : Set ℝ) (h : c16_ResidualCore M) : True := by
  dsimp [c16_ResidualCore] at h
  trace_state
  trivial

lemma probe_c19_def (M : Set ℝ) (h : c19_ResidualCore M) : True := by
  unfold c19_ResidualCore at h
  trace_state
  trivial

lemma c20_pos_null_measurable_subset_closure {S B : Set ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hB : B ⊆ S)
    (hM : MeasureTheory.NullMeasurableSet B MeasureTheory.volume)
    (hpos : 0 < MeasureTheory.volume B) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  obtain ⟨M, hMB, hMm, hMae⟩ := hM.exists_measurable_subset_ae_eq
  have hMpos : 0 < MeasureTheory.volume M := by
    rwa [MeasureTheory.measure_congr hMae]
  exact c12_pos_inner_measure_closure hS (hMB.trans hB) hMm hMpos

lemma c20_interval_pair_null_measurable_closure {S : Set ℝ} {a b : ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hab : a < b)
    (hM₁ : MeasureTheory.NullMeasurableSet (S ∩ Set.Ioo a b) MeasureTheory.volume)
    (hM₂ : MeasureTheory.NullMeasurableSet (S ∩ Set.Ioo (2 * a) (2 * b)) MeasureTheory.volume) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  by_cases h1 : 0 < MeasureTheory.volume (S ∩ Set.Ioo a b)
  · exact c20_pos_null_measurable_subset_closure hS Set.inter_subset_left hM₁ h1
  by_cases h2 : 0 < MeasureTheory.volume (S ∩ Set.Ioo (2 * a) (2 * b))
  · exact c20_pos_null_measurable_subset_closure hS Set.inter_subset_left hM₂ h2
  have hz1 : MeasureTheory.volume (S ∩ Set.Ioo a b) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h1)
  have hz2 : MeasureTheory.volume (S ∩ Set.Ioo (2 * a) (2 * b)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h2)
  set B₁ : Set ℝ := Set.Ioo a b ∩ (S ∩ Set.Ioo a b)ᶜ
  set B₂ : Set ℝ := Set.Ioo (2 * a) (2 * b) ∩ (S ∩ Set.Ioo (2 * a) (2 * b))ᶜ
  have hB₁_sub : B₁ ⊆ Sᶜ := by
    intro x hx hxS
    exact hx.2 ⟨hxS, hx.1⟩
  have hB₂_sub : B₂ ⊆ Sᶜ := by
    intro x hx hxS
    exact hx.2 ⟨hxS, hx.1⟩
  have hB₁_nm : MeasureTheory.NullMeasurableSet B₁ MeasureTheory.volume :=
    measurableSet_Ioo.nullMeasurableSet.inter hM₁.compl
  have hB₂_nm : MeasureTheory.NullMeasurableSet B₂ MeasureTheory.volume :=
    measurableSet_Ioo.nullMeasurableSet.inter hM₂.compl
  have hcov : Set.Ioo a b ⊆
      (B₁ ∩ (fun x => 2 * x) ⁻¹' B₂) ∪
      ((S ∩ Set.Ioo a b) ∪ (fun x => 2 * x) ⁻¹' (S ∩ Set.Ioo (2 * a) (2 * b))) := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inr (Or.inl ⟨hxS, hx⟩)
    · have h2x : 2 * x ∈ Set.Ioo (2 * a) (2 * b) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      by_cases h2xS : 2 * x ∈ S
      · exact Or.inr (Or.inr ⟨h2xS, h2x⟩)
      · exact Or.inl ⟨⟨hx, fun h => hxS h.1⟩, ⟨h2x, fun h => h2xS h.1⟩⟩
  have hpre0 : MeasureTheory.volume ((fun x => 2 * x) ⁻¹' (S ∩ Set.Ioo (2 * a) (2 * b))) = 0 := by
    rw [Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), hz2, mul_zero]
  have hIpos : 0 < MeasureTheory.volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hle : MeasureTheory.volume (Set.Ioo a b) ≤
      MeasureTheory.volume (B₁ ∩ (fun x => 2 * x) ⁻¹' B₂) := by
    calc MeasureTheory.volume (Set.Ioo a b)
        ≤ MeasureTheory.volume ((B₁ ∩ (fun x => 2 * x) ⁻¹' B₂) ∪
            ((S ∩ Set.Ioo a b) ∪ (fun x => 2 * x) ⁻¹' (S ∩ Set.Ioo (2 * a) (2 * b)))) :=
          MeasureTheory.measure_mono hcov
      _ ≤ MeasureTheory.volume (B₁ ∩ (fun x => 2 * x) ⁻¹' B₂) +
            (MeasureTheory.volume (S ∩ Set.Ioo a b) +
              MeasureTheory.volume ((fun x => 2 * x) ⁻¹' (S ∩ Set.Ioo (2 * a) (2 * b)))) :=
          (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl (MeasureTheory.measure_union_le _ _))
      _ = MeasureTheory.volume (B₁ ∩ (fun x => 2 * x) ⁻¹' B₂) := by
          rw [hz1, hpre0, add_zero, add_zero]
  exact c19_compl_pair_measure_closure hB₁_sub hB₂_sub hB₁_nm hB₂_nm (lt_of_lt_of_le hIpos hle)

lemma c20_tailSet_mem_iff (N : ℕ) (I : Finset ℕ) :
    I ∈ c17_tailSet N ↔ I.Nonempty ∧ ∀ i ∈ I, N ≤ i := by
  rfl

lemma c20_residual16_to_c19_or_closure {M : Set ℝ} (h16 : c16_ResidualCore M) :
    c19_ResidualCore M ∨
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M := by
  by_cases h19 : c19_ResidualCore M
  · exact Or.inl h19
  right
  have hM : ∀ a ∈ M, ∀ b ∈ M, a + b ∉ M := c12_residual10_sumfree h16.1.1.1.1
  by_cases h1 : ∀ B ⊆ M, MeasureTheory.NullMeasurableSet B MeasureTheory.volume →
      MeasureTheory.volume B = 0
  · by_cases h2 : ∀ (B₁ B₂ : Set ℝ), B₁ ⊆ Mᶜ → B₂ ⊆ Mᶜ →
        MeasureTheory.NullMeasurableSet B₁ MeasureTheory.volume →
        MeasureTheory.NullMeasurableSet B₂ MeasureTheory.volume →
        MeasureTheory.volume (B₁ ∩ (fun x => 2 * x) ⁻¹' B₂) = 0
    · by_cases h3 : ∀ (a b : ℝ), a < b →
          ¬(MeasureTheory.NullMeasurableSet (M ∩ Set.Ioo a b) MeasureTheory.volume ∧
            MeasureTheory.NullMeasurableSet (M ∩ Set.Ioo (2 * a) (2 * b)) MeasureTheory.volume)
      · by_cases h4 : ∀ (a b : ℝ), a < b →
            ¬((∃ U₁, IsOpen U₁ ∧ IsMeagre (symmDiff (M ∩ Set.Ioo a b) U₁)) ∧
              ∃ U₂, IsOpen U₂ ∧ IsMeagre (symmDiff (M ∩ Set.Ioo (2 * a) (2 * b)) U₂))
        · exact absurd ⟨h16, h1, h2, h3, h4⟩ h19
        · push Not at h4
          obtain ⟨a, b, hab, hB₁, hB₂⟩ := h4
          exact c19_interval_pair_baire_closure hM hab hB₁ hB₂
      · push Not at h3
        obtain ⟨a, b, hab, hM₁, hM₂⟩ := h3
        exact c20_interval_pair_null_measurable_closure hM hab hM₁ hM₂
    · push Not at h2
      obtain ⟨B₁, B₂, hB₁, hB₂, hM₁, hM₂, hne⟩ := h2
      exact c19_compl_pair_measure_closure hB₁ hB₂ hM₁ hM₂ (pos_iff_ne_zero.mpr hne)
  · push Not at h1
    obtain ⟨B, hBM, hBnm, hBne⟩ := h1
    exact c20_pos_null_measurable_subset_closure hM hBM hBnm (pos_iff_ne_zero.mpr hBne)

lemma c20_target_of_open_gap
    (h_gap : ∀ M : Set ℝ, c19_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S := by
  apply c16_target_of_open_gap
  intro M h16
  rcases c20_residual16_to_c19_or_closure h16 with h19 | hcl
  · exact h_gap M h19
  · exact hcl

open scoped Pointwise in
lemma c20_target_q_indep_sumset_of_open_gap
    (h_gap : ∀ M : Set ℝ, c19_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧
        LinearIndependent ℚ ((↑) : A → ℝ) ∧ A + A ⊆ Sᶜ := by
  intro S hS
  obtain ⟨A, hAS, hAcard, hAA⟩ := c20_target_of_open_gap h_gap S hS
  obtain ⟨B, hBS, hBcard, hBind, hBB⟩ := c19_continuum_closure_to_q_indep hAS hAcard hAA
  refine ⟨B, hBS, hBcard, hBind, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hBB x hx y hy

open scoped Pointwise in
lemma c20_target_sumset_of_open_gap
    (h_gap : ∀ M : Set ℝ, c19_ResidualCore M →
      ∃ A ⊆ Mᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ M) :
    True ↔ ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
      ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ A + A ⊆ Sᶜ := by
  refine ⟨fun _ S hS => ?_, fun _ => trivial⟩
  obtain ⟨A, hAS, hAcard, _, hAA⟩ := c20_target_q_indep_sumset_of_open_gap h_gap S hS
  exact ⟨A, hAS, hAcard, hAA⟩

def c20_AvoidForm (S : Set ℝ) (Φ : Finset ℕ → ℝ) (p : Ultrafilter (Finset ℕ)) :
    List ℝ → ℝ → Prop
  | [], w => w ∉ S
  | c :: cs, w => {I : Finset ℕ | c20_AvoidForm S Φ p cs (w + c * Φ I)} ∈ p

def c21_UniformContinuumU : Set (Ultrafilter ℝ) :=
  { p : Ultrafilter ℝ | ∀ A ∈ p, Cardinal.mk ↑A = Cardinal.continuum }

lemma c21_compl_lt_continuum_mem {p : Ultrafilter ℝ} (hp : p ∈ c21_UniformContinuumU)
    {E : Set ℝ} (hE : Cardinal.mk ↑E < Cardinal.continuum) : Eᶜ ∈ p := by
  rw [Ultrafilter.compl_mem_iff_notMem]
  intro hmem
  exact hE.ne (hp E hmem)

lemma c21_compl_countable_mem {p : Ultrafilter ℝ} (hp : p ∈ c21_UniformContinuumU)
    {E : Set ℝ} (hE : E.Countable) : Eᶜ ∈ p := by
  haveI : Countable ↑E := Set.countable_coe_iff.mpr hE
  exact c21_compl_lt_continuum_mem hp
    (lt_of_le_of_lt Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_continuum)

def c21_AvoidForm (p : Ultrafilter ℝ) (S : Set ℝ) : List ℝ → ℝ → Prop
  | [], t => t ∉ S
  | c :: cs, t => { x : ℝ | c21_AvoidForm p S cs (t + c * x) } ∈ p

lemma c21_not_avoidForm_add {p : Ultrafilter ℝ} {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hp : c17_ultraprod (· + ·) p p = p)
    (cs : List ℝ) :
    ∀ t₁ t₂ : ℝ, ¬ c21_AvoidForm p S cs t₁ → ¬ c21_AvoidForm p S cs t₂ →
      c21_AvoidForm p S cs (t₁ + t₂) := by
  induction cs with
  | nil =>
    intro t₁ t₂ h₁ h₂
    dsimp only [c21_AvoidForm] at h₁ h₂ ⊢
    rw [not_not] at h₁ h₂
    exact hS t₁ h₁ t₂ h₂
  | cons c cs ih =>
    intro t₁ t₂ h₁ h₂
    by_contra h₁₂
    dsimp only [c21_AvoidForm] at h₁ h₂ h₁₂
    have hB₁ : { x : ℝ | ¬ c21_AvoidForm p S cs (t₁ + c * x) } ∈ p :=
      Ultrafilter.compl_mem_iff_notMem.mpr h₁
    have hB₂ : { x : ℝ | ¬ c21_AvoidForm p S cs (t₂ + c * x) } ∈ p :=
      Ultrafilter.compl_mem_iff_notMem.mpr h₂
    have hB₁₂ : { x : ℝ | ¬ c21_AvoidForm p S cs (t₁ + t₂ + c * x) } ∈ p :=
      Ultrafilter.compl_mem_iff_notMem.mpr h₁₂
    have hB₁₂' : { x : ℝ | ¬ c21_AvoidForm p S cs (t₁ + t₂ + c * x) } ∈ c17_ultraprod (· + ·) p p := by
      rw [hp]
      exact hB₁₂
    rw [c17_mem_ultraprod] at hB₁₂'
    have hinter₁ := Filter.inter_mem hB₁ hB₁₂'
    obtain ⟨x₁, hx₁, hx₁'⟩ := p.nonempty_of_mem hinter₁
    have hinter₂ := Filter.inter_mem hB₂ hx₁'
    obtain ⟨x₂, hx₂, hx₁₂⟩ := p.nonempty_of_mem hinter₂
    have hres := ih (t₁ + c * x₁) (t₂ + c * x₂) hx₁ hx₂
    have heq : (t₁ + c * x₁) + (t₂ + c * x₂) = t₁ + t₂ + c * (x₁ + x₂) := by ring
    rw [heq] at hres
    exact hx₁₂ hres

lemma c21_avoidForm_zero {p : Ultrafilter ℝ} {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hp : c17_ultraprod (· + ·) p p = p)
    (cs : List ℝ) :
    c21_AvoidForm p S cs 0 := by
  by_contra h
  have h0 := c21_not_avoidForm_add hS hp cs 0 0 h h
  rw [zero_add] at h0
  exact h h0

lemma c21_avoidForm_mem_next {p : Ultrafilter ℝ} {S : Set ℝ} {c : ℝ} {cs : List ℝ} {t : ℝ}
    (h : c21_AvoidForm p S (c :: cs) t) :
    { x : ℝ | c21_AvoidForm p S cs (t + c * x) } ∈ p := h

lemma c21_exists_continuum_idempotent_ultrafilter :
    ∃ p ∈ c21_UniformContinuumU, c17_ultraprod (· + ·) p p = p := by
  have hne : c21_UniformContinuumU.Nonempty := by
    let F : Filter ℝ :=
      { sets := { A : Set ℝ | Cardinal.mk ↑(Aᶜ) < Cardinal.continuum }
        univ_sets := by
          change Cardinal.mk ↑((Set.univ : Set ℝ)ᶜ) < Cardinal.continuum
          rw [Set.compl_univ]
          exact c13_mk_empty_lt_continuum
        sets_of_superset := by
          intro A B hA hAB
          exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (Set.compl_subset_compl.mpr hAB)) hA
        inter_sets := by
          intro A B hA hB
          change Cardinal.mk ↑((A ∩ B)ᶜ) < Cardinal.continuum
          rw [Set.compl_inter]
          exact lt_of_le_of_lt (Cardinal.mk_union_le Aᶜ Bᶜ)
            (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hA hB) }
    have hFne : F.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have hempty : (∅ : Set ℝ) ∈ F := by
        rw [hbot]
        trivial
      change Cardinal.mk ↑((∅ : Set ℝ)ᶜ) < Cardinal.continuum at hempty
      rw [Set.compl_empty, Cardinal.mk_univ, Cardinal.mk_real] at hempty
      exact lt_irrefl _ hempty
    obtain ⟨p, hp⟩ := Ultrafilter.exists_le F
    refine ⟨p, ?_⟩
    intro A hA
    apply le_antisymm
    · calc
        Cardinal.mk ↑A ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le A
        _ = Cardinal.continuum := Cardinal.mk_real
    · by_contra hlt
      push Not at hlt
      have hAcF : Aᶜ ∈ F := by
        change Cardinal.mk ↑(Aᶜᶜ) < Cardinal.continuum
        rw [compl_compl]
        exact hlt
      have hAcp : Aᶜ ∈ p := hp hAcF
      have hempty : (∅ : Set ℝ) ∈ p := by
        rw [← Set.inter_compl_self A]
        exact Filter.inter_mem hA hAcp
      exact p.empty_notMem hempty
  have hclosed : c17_IsClosedU c21_UniformContinuumU := by
    intro p hp
    dsimp only [c21_UniformContinuumU, Set.mem_ofPred_eq] at hp
    push Not at hp
    obtain ⟨A, hAp, hAcard⟩ := hp
    refine ⟨A, hAp, fun q hq hAq => hAcard (hq A hAq)⟩
  have hmul : ∀ p ∈ c21_UniformContinuumU, ∀ q ∈ c21_UniformContinuumU,
      c17_ultraprod (· + ·) p q ∈ c21_UniformContinuumU := by
    intro p _ q hq A hA
    rw [c17_mem_ultraprod] at hA
    obtain ⟨x₀, hx₀⟩ := p.nonempty_of_mem hA
    let B : Set ℝ := { y : ℝ | x₀ + y ∈ A }
    have hBcard : Cardinal.mk ↑B = Cardinal.continuum := hq B hx₀
    apply le_antisymm
    · calc
        Cardinal.mk ↑A ≤ Cardinal.mk ℝ := Cardinal.mk_subtype_le A
        _ = Cardinal.continuum := Cardinal.mk_real
    · rw [← hBcard]
      refine Cardinal.mk_le_of_injective (f := fun y : B => (⟨x₀ + y.1, y.2⟩ : A)) ?_
      intro y₁ y₂ h
      apply Subtype.ext
      have hval : x₀ + y₁.1 = x₀ + y₂.1 := congrArg Subtype.val h
      exact add_left_cancel hval
  exact c17_exists_idempotent_in_closed_subsemigroup (· + ·) add_assoc hne hclosed hmul

def c21_avoidStepSet (p : Ultrafilter ℝ) (S : Set ℝ) : List ℝ × ℝ → Set ℝ
  | ([], _) => Set.univ
  | (c :: cs, t) =>
      { x : ℝ | c21_AvoidForm p S cs (t + c * x) } ∩
      { x : ℝ | c21_AvoidForm p S (c :: cs) (t + c * x) }

def c21_avoidListSet (p : Ultrafilter ℝ) (S : Set ℝ) (Ω : List (List ℝ × ℝ)) : Set ℝ :=
  { x : ℝ | ∀ u ∈ Ω, x ∈ c21_avoidStepSet p S u }

def c21_advanceEntry (xn : ℝ) : List ℝ × ℝ → List (List ℝ × ℝ)
  | ([], t) => [([], t)]
  | (c :: cs, t) => [(c :: cs, t), (cs, t + c * xn), (c :: cs, t + c * xn)]

lemma c21_advanceEntry_avoid {p : Ultrafilter ℝ} {S : Set ℝ} {xn : ℝ}
    {u : List ℝ × ℝ} (hu : c21_AvoidForm p S u.1 u.2)
    (hxn : xn ∈ c21_avoidStepSet p S u) :
    ∀ v ∈ c21_advanceEntry xn u, c21_AvoidForm p S v.1 v.2 := by
  rcases u with ⟨cs, t⟩
  cases cs with
  | nil =>
    intro v hv
    simp only [c21_advanceEntry, List.mem_singleton] at hv
    rw [hv]
    exact hu
  | cons c cs' =>
    intro v hv
    simp only [c21_advanceEntry, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hu
    · exact hxn.1
    · exact hxn.2

lemma c21_avoidForm_mem_stay {p : Ultrafilter ℝ} {S : Set ℝ} {c : ℝ} {cs : List ℝ} {t : ℝ}
    (hp : c17_ultraprod (· + ·) p p = p)
    (h : c21_AvoidForm p S (c :: cs) t) :
    { x : ℝ | c21_AvoidForm p S (c :: cs) (t + c * x) } ∈ p := by
  have h' : { x : ℝ | c21_AvoidForm p S cs (t + c * x) } ∈ c17_ultraprod (· + ·) p p := by
    rw [hp]
    exact h
  rw [c17_mem_ultraprod] at h'
  have hEq : { x : ℝ | { y : ℝ | c21_AvoidForm p S cs (t + c * (x + y)) } ∈ p } =
      { x : ℝ | c21_AvoidForm p S (c :: cs) (t + c * x) } := by
    ext x
    dsimp only [c21_AvoidForm, Set.mem_ofPred_eq]
    have hset : { y : ℝ | c21_AvoidForm p S cs (t + c * (x + y)) } =
        { y : ℝ | c21_AvoidForm p S cs (t + c * x + c * y) } := by
      ext y
      dsimp only [Set.mem_ofPred_eq]
      have heq : t + c * (x + y) = t + c * x + c * y := by ring
      rw [heq]
    rw [hset]
  rw [← hEq]
  exact h'

lemma c21_linearIndependent_of_not_mem_prefix_span (x : ℕ → ℝ)
    (hx : ∀ n : ℕ, x n ∉ Set.range (fun (c : Fin n → ℚ) => ∑ i : Fin n, (c i : ℝ) * x i.val)) :
    LinearIndependent ℚ x := by
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  let t : Finset ℕ := s.filter (fun i => g i ≠ 0)
  have ht_ne : t.Nonempty := by
    obtain ⟨i, his, hgi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨his, hgi⟩⟩
  let m : ℕ := t.max' ht_ne
  have hm_mem : m ∈ t := Finset.max'_mem t ht_ne
  have hgm_ne : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have htsum : ∑ i ∈ t, g i • x i = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ s) ?_
    intro i his hit
    have hgi : g i = 0 := by
      by_contra h0
      exact hit (Finset.mem_filter.mpr ⟨his, h0⟩)
    rw [hgi, zero_smul]
  have hsplit : g m • x m + ∑ i ∈ t.erase m, g i • x i = 0 := by
    rw [Finset.add_sum_erase t (fun i => g i • x i) hm_mem]
    exact htsum
  have hgm_real : (g m : ℝ) ≠ 0 := by exact_mod_cast hgm_ne
  have hxm_eq : x m = ∑ i ∈ t.erase m, ((-(g m)⁻¹ * g i : ℚ) : ℝ) * x i := by
    have h1 : (g m : ℝ) * x m = - ∑ i ∈ t.erase m, (g i : ℝ) * x i := by
      simp only [Rat.smul_def] at hsplit
      linarith
    have h2 : x m = (g m : ℝ)⁻¹ * (- ∑ i ∈ t.erase m, (g i : ℝ) * x i) := by
      rw [← h1, inv_mul_cancel_left₀ hgm_real]
    rw [h2, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    push_cast
    ring
  let f : ℕ → ℚ := fun i => if i ∈ t.erase m then -(g m)⁻¹ * g i else 0
  let c : Fin m → ℚ := fun j => f j.val
  apply hx m
  refine ⟨c, ?_⟩
  dsimp only
  rw [hxm_eq]
  have hlt : ∀ i ∈ t.erase m, i < m := by
    intro i hi
    exact lt_of_le_of_ne (Finset.le_max' t i (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1
  have hfin : ∑ j : Fin m, (c j : ℝ) * x j.val =
      ∑ i ∈ Finset.range m, (f i : ℝ) * x i := by
    exact Fin.sum_univ_eq_sum_range (fun i => (f i : ℝ) * x i) m
  rw [hfin]
  have hsub : t.erase m ⊆ Finset.range m := fun i hi => Finset.mem_range.mpr (hlt i hi)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    dsimp only [f]
    rw [if_pos hi]
  · intro i _ hi
    dsimp only [f]
    rw [if_neg hi, Rat.cast_zero, zero_mul]

lemma c21_avoidStepSet_mem {p : Ultrafilter ℝ} {S : Set ℝ}
    (hp : c17_ultraprod (· + ·) p p = p)
    {u : List ℝ × ℝ} (hu : c21_AvoidForm p S u.1 u.2) :
    c21_avoidStepSet p S u ∈ p := by
  rcases u with ⟨cs, t⟩
  cases cs with
  | nil => exact Filter.univ_mem
  | cons c cs' =>
    exact Filter.inter_mem (c21_avoidForm_mem_next hu) (c21_avoidForm_mem_stay hp hu)

lemma c21_avoidListSet_mem {p : Ultrafilter ℝ} {S : Set ℝ}
    (hp : c17_ultraprod (· + ·) p p = p)
    (Ω : List (List ℝ × ℝ)) (hΩ : ∀ u ∈ Ω, c21_AvoidForm p S u.1 u.2) :
    c21_avoidListSet p S Ω ∈ p := by
  induction Ω with
  | nil =>
    have hEq : c21_avoidListSet p S [] = Set.univ := by
      ext x
      simp only [c21_avoidListSet, Set.mem_ofPred_eq, List.not_mem_nil, false_implies,
        implies_true, Set.mem_univ]
    rw [hEq]
    exact Filter.univ_mem
  | cons u Ω' ih =>
    have hEq : c21_avoidListSet p S (u :: Ω') =
        c21_avoidStepSet p S u ∩ c21_avoidListSet p S Ω' := by
      ext x
      simp only [c21_avoidListSet, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp,
        Set.mem_inter_iff]
    rw [hEq]
    exact Filter.inter_mem
      (c21_avoidStepSet_mem hp (hΩ u (List.mem_cons_self ..)))
      (ih (fun v hv => hΩ v (List.mem_cons_of_mem u hv)))

lemma c21_advanceEntry_self_mem (xn : ℝ) (u : List ℝ × ℝ) :
    u ∈ c21_advanceEntry xn u := by
  rcases u with ⟨cs, t⟩
  cases cs with
  | nil => exact List.mem_singleton_self _
  | cons c cs' => exact List.mem_cons_self ..

lemma c21_advanceEntry_next_mem (xn : ℝ) (c : ℝ) (cs : List ℝ) (t : ℝ) :
    (cs, t + c * xn) ∈ c21_advanceEntry xn (c :: cs, t) := by
  simp only [c21_advanceEntry, List.mem_cons, true_or, or_true]

lemma c21_advanceEntry_stay_mem (xn : ℝ) (c : ℝ) (cs : List ℝ) (t : ℝ) :
    (c :: cs, t + c * xn) ∈ c21_advanceEntry xn (c :: cs, t) := by
  simp only [c21_advanceEntry, List.mem_cons, true_or, or_true]

lemma c21_mt_step_exists {p : Ultrafilter ℝ} {S : Set ℝ}
    (hpU : p ∈ c21_UniformContinuumU)
    (hpIdem : c17_ultraprod (· + ·) p p = p)
    (n : ℕ) (f : ℕ → ℝ) (Ω : List (List ℝ × ℝ))
    (hΩ : ∀ u ∈ Ω, c21_AvoidForm p S u.1 u.2) :
    ∃ xn : ℝ,
      xn ∉ Set.range (fun (c : Fin n → ℚ) => ∑ i : Fin n, (c i : ℝ) * f i.val) ∧
      (∀ u ∈ Ω, xn ∈ c21_avoidStepSet p S u) := by
  have hE : (Set.range (fun (c : Fin n → ℚ) => ∑ i : Fin n, (c i : ℝ) * f i.val))ᶜ ∈ p :=
    c21_compl_countable_mem hpU (Set.countable_range _)
  have hA : c21_avoidListSet p S Ω ∈ p :=
    c21_avoidListSet_mem hpIdem Ω hΩ
  obtain ⟨xn, hxnE, hxnA⟩ := p.nonempty_of_mem (Filter.inter_mem hE hA)
  exact ⟨xn, hxnE, hxnA⟩

lemma c21_omega_mono {Ω : ℕ → List (List ℝ × ℝ)}
    (hmono : ∀ n, ∀ u ∈ Ω n, u ∈ Ω (n + 1))
    {m n : ℕ} (hmn : m ≤ n) {u : List ℝ × ℝ} (hu : u ∈ Ω m) : u ∈ Ω n := by
  induction hmn with
  | refl => exact hu
  | step _ ih => exact hmono _ u ih

lemma c22_mt_state_engine {p : Ultrafilter ℝ} {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hpU : p ∈ c21_UniformContinuumU)
    (hpIdem : c17_ultraprod (· + ·) p p = p)
    (seed : ℕ → List (List ℝ)) :
    ∃ (x : ℕ → ℝ) (Ω : ℕ → List (List ℝ × ℝ)),
      LinearIndependent ℚ x ∧
      (∀ n, ∀ u ∈ Ω n, c21_AvoidForm p S u.1 u.2) ∧
      (∀ n, ∀ cs ∈ seed n, (cs, (0 : ℝ)) ∈ Ω n) ∧
      (∀ n, ∀ u ∈ Ω n, u ∈ Ω (n + 1)) ∧
      (∀ n c cs t, (c :: cs, t) ∈ Ω n → (cs, t + c * x n) ∈ Ω (n + 1)) ∧
      (∀ n c cs t, (c :: cs, t) ∈ Ω n → (c :: cs, t + c * x n) ∈ Ω (n + 1)) := by
  let State := { s : (ℕ → ℝ) × List (List ℝ × ℝ) // ∀ u ∈ s.2, c21_AvoidForm p S u.1 u.2 }
  let init : State :=
    ⟨(fun _ => (0 : ℝ), (seed 0).map (fun cs => (cs, (0 : ℝ)))), by
      intro u hu
      rcases List.mem_map.mp hu with ⟨cs, _, rfl⟩
      exact c21_avoidForm_zero hS hpIdem cs⟩
  let step : ℕ → State → State := fun n s =>
    let hex := c21_mt_step_exists hpU hpIdem n s.1.1 s.1.2 s.2
    let xn : ℝ := Classical.choose hex
    let hspec := Classical.choose_spec hex
    ⟨(Function.update s.1.1 n xn,
      (seed (n + 1)).map (fun cs => (cs, (0 : ℝ))) ++ s.1.2.flatMap (c21_advanceEntry xn)), by
      intro v hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · rcases List.mem_map.mp hv1 with ⟨cs, _, rfl⟩
        exact c21_avoidForm_zero hS hpIdem cs
      · rcases List.mem_flatMap.mp hv2 with ⟨u, hu, hvu⟩
        exact c21_advanceEntry_avoid (s.2 u hu) (hspec.2 u hu) v hvu⟩
  let st : ℕ → State := fun n => Nat.rec init step n
  let x : ℕ → ℝ := fun n => (st (n + 1)).1.1 n
  let Ω : ℕ → List (List ℝ × ℝ) := fun n => (st n).1.2
  have hxn_eq : ∀ n, x n = Classical.choose (c21_mt_step_exists hpU hpIdem n (st n).1.1 (st n).1.2 (st n).2) := by
    intro n
    show (step n (st n)).1.1 n = _
    simp only [step, Function.update_self]
  have hprefix : ∀ m k, k < m → (st m).1.1 k = x k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      omega
    | succ m ih =>
      intro k hk
      by_cases hkm : k = m
      · subst hkm
        rfl
      · have hlt : k < m := by omega
        have hupd : (st (m + 1)).1.1 k = (st m).1.1 k := by
          show (step m (st m)).1.1 k = (st m).1.1 k
          simp only [step, Function.update_of_ne hkm]
        rw [hupd]
        exact ih k hlt
  have hli : LinearIndependent ℚ x := by
    apply c21_linearIndependent_of_not_mem_prefix_span
    intro n hmem
    have hspec := Classical.choose_spec (c21_mt_step_exists hpU hpIdem n (st n).1.1 (st n).1.2 (st n).2)
    apply hspec.1
    rw [← hxn_eq n]
    rcases hmem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hprefix n i.val i.isLt]
  refine ⟨x, Ω, hli, ?_, ?_, ?_, ?_, ?_⟩
  · intro n u hu
    exact (st n).2 u hu
  · intro n cs hcs
    cases n with
    | zero =>
      show (cs, (0 : ℝ)) ∈ (seed 0).map (fun cs => (cs, (0 : ℝ)))
      exact List.mem_map.mpr ⟨cs, hcs, rfl⟩
    | succ n =>
      show (cs, (0 : ℝ)) ∈ (step n (st n)).1.2
      exact List.mem_append_left _ (List.mem_map.mpr ⟨cs, hcs, rfl⟩)
  · intro n u hu
    show u ∈ (step n (st n)).1.2
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, ?_⟩)
    exact c21_advanceEntry_self_mem _ u
  · intro n c cs t hu
    show (cs, t + c * x n) ∈ (step n (st n)).1.2
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c :: cs, t), hu, ?_⟩)
    rw [hxn_eq n]
    exact c21_advanceEntry_next_mem _ c cs t
  · intro n c cs t hu
    show (c :: cs, t + c * x n) ∈ (step n (st n)).1.2
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c :: cs, t), hu, ?_⟩)
    rw [hxn_eq n]
    exact c21_advanceEntry_stay_mem _ c cs t

lemma c22_omega_block_peel {x : ℕ → ℝ} {Ω : ℕ → List (List ℝ × ℝ)}
    (hmono : ∀ n, ∀ u ∈ Ω n, u ∈ Ω (n + 1))
    (hnext : ∀ n c cs t, (c :: cs, t) ∈ Ω n → (cs, t + c * x n) ∈ Ω (n + 1))
    (hstay : ∀ n c cs t, (c :: cs, t) ∈ Ω n → (c :: cs, t + c * x n) ∈ Ω (n + 1))
    {c : ℝ} {cs : List ℝ} {n N : ℕ} {t : ℝ} {F : Finset ℕ}
    (hF : F.Nonempty) (hlo : ∀ a ∈ F, n ≤ a) (hhi : ∀ a ∈ F, a < N)
    (hu : (c :: cs, t) ∈ Ω n) :
    (cs, t + c * ∑ i ∈ F, x i) ∈ Ω N := by
  have haux : ∀ k : ℕ, ∀ (F : Finset ℕ) (n : ℕ) (t : ℝ),
      F.card = k + 1 →
      (∀ a ∈ F, n ≤ a) →
      (∀ a ∈ F, a < N) →
      (c :: cs, t) ∈ Ω n →
      (cs, t + c * ∑ i ∈ F, x i) ∈ Ω N := by
    intro k
    induction k with
    | zero =>
      intro F n t hcard hlo hhi hu
      rcases Finset.card_eq_one.mp hcard with ⟨m, rfl⟩
      have hnm : n ≤ m := hlo m (Finset.mem_singleton_self m)
      have hmN : m + 1 ≤ N := hhi m (Finset.mem_singleton_self m)
      have hum : (c :: cs, t) ∈ Ω m := c21_omega_mono hmono hnm hu
      have hstep : (cs, t + c * x m) ∈ Ω (m + 1) := hnext m c cs t hum
      have hfinal : (cs, t + c * x m) ∈ Ω N := c21_omega_mono hmono hmN hstep
      simpa only [Finset.sum_singleton] using hfinal
    | succ k ih =>
      intro F n t hcard hlo hhi hu
      have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      let m := F.min' hFne
      have hm_mem : m ∈ F := F.min'_mem hFne
      have hnm : n ≤ m := hlo m hm_mem
      have hum : (c :: cs, t) ∈ Ω m := c21_omega_mono hmono hnm hu
      have hstay_m : (c :: cs, t + c * x m) ∈ Ω (m + 1) := hstay m c cs t hum
      let F' := F.erase m
      have hcard_erase : F'.card = F.card - 1 := Finset.card_erase_of_mem hm_mem
      have hcard' : F'.card = k + 1 := by omega
      have hlo' : ∀ a ∈ F', m + 1 ≤ a := by
        intro a ha
        have haF : a ∈ F := Finset.mem_of_mem_erase ha
        have hne : a ≠ m := Finset.ne_of_mem_erase ha
        have hle : m ≤ a := F.min'_le a haF
        omega
      have hhi' : ∀ a ∈ F', a < N := fun a ha => hhi a (Finset.mem_of_mem_erase ha)
      have hih := ih F' (m + 1) (t + c * x m) hcard' hlo' hhi' hstay_m
      have hsum : t + c * ∑ i ∈ F, x i = (t + c * x m) + c * ∑ i ∈ F', x i := by
        rw [← Finset.add_sum_erase F x hm_mem]
        ring
      rw [hsum]
      exact hih
  have hpos : 0 < F.card := Finset.card_pos.mpr hF
  exact haux (F.card - 1) F n t (by omega) hlo hhi hu

lemma c22_omega_list_peel {x : ℕ → ℝ} {Ω : ℕ → List (List ℝ × ℝ)}
    (hmono : ∀ n, ∀ u ∈ Ω n, u ∈ Ω (n + 1))
    (hnext : ∀ n c cs t, (c :: cs, t) ∈ Ω n → (cs, t + c * x n) ∈ Ω (n + 1))
    (hstay : ∀ n c cs t, (c :: cs, t) ∈ Ω n → (c :: cs, t + c * x n) ∈ Ω (n + 1))
    {cs_pre cs_suf : List ℝ} {blocks : List (Finset ℕ)} {n N : ℕ} {t : ℝ}
    (hlen : cs_pre.length = blocks.length) (hnN : n ≤ N)
    (hne : ∀ F ∈ blocks, F.Nonempty)
    (hlo : ∀ F ∈ blocks, ∀ a ∈ F, n ≤ a) (hhi : ∀ F ∈ blocks, ∀ a ∈ F, a < N)
    (hord : blocks.Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, a < b))
    (hu : (cs_pre ++ cs_suf, t) ∈ Ω n) :
    (cs_suf, t + (List.zipWith (fun c F => c * ∑ i ∈ F, x i) cs_pre blocks).sum) ∈ Ω N := by
  induction cs_pre generalizing blocks n t with
  | nil =>
    cases blocks with
    | nil =>
      simp only [List.zipWith_nil_left, List.sum_nil, add_zero]
      exact c21_omega_mono hmono hnN hu
    | cons _ _ =>
      simp only [List.length_nil, List.length_cons] at hlen
      omega
  | cons c cs' ih =>
    cases blocks with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons F rest =>
      simp only [List.length_cons] at hlen
      have hlen' : cs'.length = rest.length := by omega
      have hF : F.Nonempty := hne F List.mem_cons_self
      let N₁ := F.max' hF + 1
      have hF_lo : ∀ a ∈ F, n ≤ a := hlo F List.mem_cons_self
      have hF_hi : ∀ a ∈ F, a < N₁ := by
        intro a ha
        have hle : a ≤ F.max' hF := F.le_max' a ha
        omega
      have hpeel : (cs' ++ cs_suf, t + c * ∑ i ∈ F, x i) ∈ Ω N₁ :=
        c22_omega_block_peel hmono hnext hstay hF hF_lo hF_hi hu
      have hN₁N : N₁ ≤ N := by
        have hmax_lt : F.max' hF < N := hhi F List.mem_cons_self (F.max' hF) (F.max'_mem hF)
        omega
      have hpw := List.pairwise_cons.mp hord
      have hrest_ne : ∀ B ∈ rest, B.Nonempty := fun B hB => hne B (List.mem_cons_of_mem F hB)
      have hrest_lo : ∀ B ∈ rest, ∀ b ∈ B, N₁ ≤ b := by
        intro B hB b hb
        have hlt : F.max' hF < b := hpw.1 B hB (F.max' hF) (F.max'_mem hF) b hb
        omega
      have hrest_hi : ∀ B ∈ rest, ∀ b ∈ B, b < N :=
        fun B hB b hb => hhi B (List.mem_cons_of_mem F hB) b hb
      have hih := ih hlen' hN₁N hrest_ne hrest_lo hrest_hi hpw.2 hpeel
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [← add_assoc]
      exact hih

lemma c22_milliken_taylor_linear_forms_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (e : ℕ → List ℝ) :
    ∃ x : ℕ → ℝ, LinearIndependent ℚ x ∧
      ∀ (m : ℕ) (F : Fin (e m).length → Finset ℕ),
        (∀ j, (F j).Nonempty) →
        (∀ j : Fin (e m).length, ∀ a ∈ F j, m ≤ a) →
        (∀ j k : Fin (e m).length, j < k → ∀ a ∈ F j, ∀ b ∈ F k, a < b) →
        (∑ j : Fin (e m).length, (e m)[j] * ∑ i ∈ F j, x i) ∉ S := by
  rcases c21_exists_continuum_idempotent_ultrafilter with ⟨p, hpU, hpIdem⟩
  rcases c22_mt_state_engine hS hpU hpIdem (fun n => [e n]) with
    ⟨x, Ω, hli, havoid, hseed, hmono, hnext, hstay⟩
  refine ⟨x, hli, ?_⟩
  intro m F hne hlo hord
  let N : ℕ := m + 1 + ∑ j : Fin (e m).length, (F j).sup id
  let blocks : List (Finset ℕ) := List.ofFn F
  have hlen : (e m).length = blocks.length := by
    simp only [blocks, List.length_ofFn]
  have hnN : m ≤ N := by omega
  have hblocks_ne : ∀ B ∈ blocks, B.Nonempty := by
    intro B hB
    rcases List.mem_ofFn.mp hB with ⟨j, rfl⟩
    exact hne j
  have hblocks_lo : ∀ B ∈ blocks, ∀ a ∈ B, m ≤ a := by
    intro B hB a ha
    rcases List.mem_ofFn.mp hB with ⟨j, rfl⟩
    exact hlo j a ha
  have hblocks_hi : ∀ B ∈ blocks, ∀ a ∈ B, a < N := by
    intro B hB a ha
    rcases List.mem_ofFn.mp hB with ⟨j, rfl⟩
    have h1 : a ≤ (F j).sup id := Finset.le_sup (f := id) ha
    have h2 : (F j).sup id ≤ ∑ k : Fin (e m).length, (F k).sup id :=
      Finset.single_le_sum (f := fun k : Fin (e m).length => (F k).sup id)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hblocks_ord : blocks.Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, a < b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [blocks, List.getElem_ofFn]
    exact hord ⟨i, by simpa only [blocks, List.length_ofFn] using hi⟩
      ⟨j, by simpa only [blocks, List.length_ofFn] using hj⟩ (Fin.mk_lt_mk.mpr hij)
  have hu : (e m ++ [], (0 : ℝ)) ∈ Ω m := by
    rw [List.append_nil]
    exact hseed m (e m) List.mem_cons_self
  have hpeel := c22_omega_list_peel hmono hnext hstay hlen hnN
    hblocks_ne hblocks_lo hblocks_hi hblocks_ord hu
  have hzip : List.zipWith (fun c B => c * ∑ i ∈ B, x i) (e m) blocks =
      List.ofFn (fun j : Fin (e m).length => (e m)[j] * ∑ i ∈ F j, x i) := by
    apply List.ext_getElem
    · simp only [blocks, List.length_zipWith, List.length_ofFn, min_self]
    · intro i h1 h2
      simp only [blocks, List.getElem_zipWith, List.getElem_ofFn]
      rfl
  rw [hzip, List.sum_ofFn, zero_add] at hpeel
  exact havoid N _ hpeel

lemma c22_unconditional_finite_by_continuum_fs_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (n : ℕ) (forms : List (List ℝ × ℝ)) :
    ∃ (x : Fin n → ℝ) (B : Set ℝ),
      LinearIndependent ℚ x ∧ B ⊆ Sᶜ ∧ Cardinal.mk ↑B = Cardinal.continuum ∧
      (∀ b ∈ B, 2 * b ∉ S) ∧
      (∀ F : Finset (Fin n), F.Nonempty → (∑ i ∈ F, x i) ∉ S) ∧
      (∀ F : Finset (Fin n), F.Nonempty → ∀ b ∈ B, (∑ i ∈ F, x i) + b ∉ S) ∧
      (∀ q ∈ forms, ∀ (F : Fin q.1.length → Finset (Fin n)),
        (∀ j, (F j).Nonempty) →
        (∀ j k, j < k → ∀ a ∈ F j, ∀ b ∈ F k, a < b) →
        ∀ b ∈ B, (∑ j : Fin q.1.length, q.1[j] * ∑ i ∈ F j, x i) + q.2 * b ∉ S) := by
  rcases c21_exists_continuum_idempotent_ultrafilter with ⟨p, hpU, hpIdem⟩
  let seed : ℕ → List (List ℝ) := fun k =>
    match k with
    | 0 => [[(1 : ℝ)], [(1 : ℝ), (1 : ℝ)], [(2 : ℝ)]] ++ forms.map (fun q => q.1 ++ [q.2])
    | _ + 1 => []
  rcases c22_mt_state_engine hS hpU hpIdem seed with
    ⟨x₀, Ω, hli₀, havoid, hseed, hmono, hnext, hstay⟩
  let x : Fin n → ℝ := fun i => x₀ i.val
  let B : Set ℝ := c21_avoidListSet p S (Ω n)
  have hli : LinearIndependent ℚ x := hli₀.comp (fun i : Fin n => i.val) Fin.val_injective
  have hB_card : Cardinal.mk ↑B = Cardinal.continuum :=
    hpU B (c21_avoidListSet_mem hpIdem (Ω n) (havoid n))
  have hstep : ∀ c t, ([c], t) ∈ Ω n → ∀ b ∈ B, t + c * b ∉ S := by
    intro c t hu b hb
    have hmem : b ∈ c21_avoidStepSet p S ([c], t) := by
      change ∀ u ∈ Ω n, b ∈ c21_avoidStepSet p S u at hb
      exact hb ([c], t) hu
    exact hmem.1
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hseed0_1 : ([(1 : ℝ)], (0 : ℝ)) ∈ Ω 0 :=
    hseed 0 [(1 : ℝ)] (List.mem_append_left _ List.mem_cons_self)
  have hseed0_11 : ([(1 : ℝ), (1 : ℝ)], (0 : ℝ)) ∈ Ω 0 :=
    hseed 0 [(1 : ℝ), (1 : ℝ)] (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hseed0_2 : ([(2 : ℝ)], (0 : ℝ)) ∈ Ω 0 :=
    hseed 0 [(2 : ℝ)] (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨x, B, hli, ?_, hB_card, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have hu : ([(1 : ℝ)], (0 : ℝ)) ∈ Ω n := c21_omega_mono hmono (Nat.zero_le n) hseed0_1
    have hnot := hstep 1 0 hu b hb
    rw [zero_add, one_mul] at hnot
    exact hnot
  · intro b hb
    have hu : ([(2 : ℝ)], (0 : ℝ)) ∈ Ω n := c21_omega_mono hmono (Nat.zero_le n) hseed0_2
    have hnot := hstep 2 0 hu b hb
    rw [zero_add] at hnot
    exact hnot
  · intro F hF
    let F' : Finset ℕ := F.map emb
    have hF' : F'.Nonempty := Finset.map_nonempty.mpr hF
    have hlo : ∀ a ∈ F', 0 ≤ a := fun _ _ => Nat.zero_le _
    have hhi : ∀ a ∈ F', a < n := by
      intro a ha
      rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
      exact i.isLt
    have hpeel := c22_omega_block_peel hmono hnext hstay hF' hlo hhi hseed0_1
    have hnot : (0 : ℝ) + 1 * ∑ i ∈ F', x₀ i ∉ S := havoid n _ hpeel
    simpa only [F', emb, Finset.sum_map, Function.Embedding.coeFn_mk, zero_add, one_mul] using hnot
  · intro F hF b hb
    let F' : Finset ℕ := F.map emb
    have hF' : F'.Nonempty := Finset.map_nonempty.mpr hF
    have hlo : ∀ a ∈ F', 0 ≤ a := fun _ _ => Nat.zero_le _
    have hhi : ∀ a ∈ F', a < n := by
      intro a ha
      rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
      exact i.isLt
    have hpeel := c22_omega_block_peel hmono hnext hstay hF' hlo hhi hseed0_11
    have hnot := hstep 1 ((0 : ℝ) + 1 * ∑ i ∈ F', x₀ i) hpeel b hb
    simpa only [F', emb, Finset.sum_map, Function.Embedding.coeFn_mk, zero_add, one_mul] using hnot
  · intro q hq F hne hord b hb
    have hu : (q.1 ++ [q.2], (0 : ℝ)) ∈ Ω 0 :=
      hseed 0 (q.1 ++ [q.2]) (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    let F' : Fin q.1.length → Finset ℕ := fun j => (F j).map emb
    let blocks : List (Finset ℕ) := List.ofFn F'
    have hlen : q.1.length = blocks.length := by
      simp only [blocks, List.length_ofFn]
    have hblocks_ne : ∀ C ∈ blocks, C.Nonempty := by
      intro C hC
      rcases List.mem_ofFn.mp hC with ⟨j, rfl⟩
      exact Finset.map_nonempty.mpr (hne j)
    have hblocks_lo : ∀ C ∈ blocks, ∀ a ∈ C, 0 ≤ a := fun _ _ _ _ => Nat.zero_le _
    have hblocks_hi : ∀ C ∈ blocks, ∀ a ∈ C, a < n := by
      intro C hC a ha
      rcases List.mem_ofFn.mp hC with ⟨j, rfl⟩
      rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
      exact i.isLt
    have hblocks_ord : blocks.Pairwise (fun C D => ∀ a ∈ C, ∀ d ∈ D, a < d) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [blocks, List.getElem_ofFn]
      intro a ha d hd
      rcases Finset.mem_map.mp ha with ⟨ia, hia, rfl⟩
      rcases Finset.mem_map.mp hd with ⟨ib, hib, rfl⟩
      exact hord ⟨i, by simpa only [blocks, List.length_ofFn] using hi⟩
        ⟨j, by simpa only [blocks, List.length_ofFn] using hj⟩ (Fin.mk_lt_mk.mpr hij) ia hia ib hib
    have hpeel := c22_omega_list_peel hmono hnext hstay hlen (Nat.zero_le n)
      hblocks_ne hblocks_lo hblocks_hi hblocks_ord hu
    have hzip : List.zipWith (fun c C => c * ∑ i ∈ C, x₀ i) q.1 blocks =
        List.ofFn (fun j : Fin q.1.length => q.1[j] * ∑ i ∈ F j, x i) := by
      apply List.ext_getElem
      · simp only [blocks, List.length_zipWith, List.length_ofFn, min_self]
      · intro i h1 h2
        simp only [blocks, F', emb, List.getElem_zipWith, List.getElem_ofFn,
          Finset.sum_map, Function.Embedding.coeFn_mk]
        rfl
    rw [hzip, List.sum_ofFn, zero_add] at hpeel
    exact hstep q.2 _ hpeel b hb

lemma c22_milliken_taylor_all_rat_forms_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    ∃ x : ℕ → ℝ, LinearIndependent ℚ x ∧
      ∀ (cs : List ℚ), ∃ m : ℕ,
        ∀ (F : Fin cs.length → Finset ℕ),
          (∀ j, (F j).Nonempty) →
          (∀ j : Fin cs.length, ∀ a ∈ F j, m ≤ a) →
          (∀ j k : Fin cs.length, j < k → ∀ a ∈ F j, ∀ b ∈ F k, a < b) →
          (∑ j : Fin cs.length, (cs[j] : ℝ) * ∑ i ∈ F j, x i) ∉ S := by
  rcases exists_surjective_nat (List ℚ) with ⟨eQ, heQ⟩
  let e : ℕ → List ℝ := fun n => (eQ n).map (fun q : ℚ => (q : ℝ))
  rcases c22_milliken_taylor_linear_forms_closure hS e with ⟨x, hli, hmt⟩
  refine ⟨x, hli, ?_⟩
  intro cs
  rcases heQ cs with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  intro F hne hlo hord
  have hlen : (e m).length = cs.length := by
    simp only [e, hm, List.length_map]
  let F' : Fin (e m).length → Finset ℕ := fun j => F (Fin.cast hlen j)
  have hne' : ∀ j, (F' j).Nonempty := fun j => hne (Fin.cast hlen j)
  have hlo' : ∀ j, ∀ a ∈ F' j, m ≤ a := fun j a ha => hlo (Fin.cast hlen j) a ha
  have hord' : ∀ j k, j < k → ∀ a ∈ F' j, ∀ b ∈ F' k, a < b :=
    fun j k hjk => hord (Fin.cast hlen j) (Fin.cast hlen k)
      (by simpa only [Fin.lt_def, Fin.val_cast] using hjk)
  have hnot := hmt m F' hne' hlo' hord'
  have hsum : (∑ j : Fin (e m).length, (e m)[j] * ∑ i ∈ F' j, x i) =
      (∑ j : Fin cs.length, (cs[j] : ℝ) * ∑ i ∈ F j, x i) := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ ?_
    intro j
    have hcoeff : (e m)[j] = (cs[Fin.cast hlen j] : ℝ) := by
      change (e m)[j.val]'(j.isLt) = (cs[(Fin.cast hlen j).val]'((Fin.cast hlen j).isLt) : ℝ)
      simp only [e, hm, List.getElem_map, Fin.val_cast]
    rw [hcoeff]
    rfl
  rw [hsum] at hnot
  exact hnot

open scoped Pointwise in
lemma c23_sumset_compl_of_forall {S A : Set ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S) : A + A ⊆ Sᶜ := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

lemma c23_mk_eq_continuum_of_subset_union_lt {B G E : Set ℝ}
    (hB : Cardinal.mk ↑B = Cardinal.continuum)
    (hE : Cardinal.mk ↑E < Cardinal.continuum)
    (hsub : B ⊆ G ∪ E) :
    Cardinal.mk ↑G = Cardinal.continuum := by
  apply le_antisymm
  · calc Cardinal.mk ↑G ≤ Cardinal.mk ℝ := Cardinal.mk_set_le G
      _ = Cardinal.continuum := Cardinal.mk_real
  · by_contra hlt
    push Not at hlt
    have h1 : Cardinal.mk ↑B ≤ Cardinal.mk ↑(G ∪ E : Set ℝ) :=
      Cardinal.mk_le_mk_of_subset hsub
    have h2 : Cardinal.mk ↑(G ∪ E : Set ℝ) ≤ Cardinal.mk ↑G + Cardinal.mk ↑E :=
      Cardinal.mk_union_le G E
    have h3 : Cardinal.mk ↑G + Cardinal.mk ↑E < Cardinal.continuum :=
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt hE
    rw [hB] at h1
    exact not_lt_of_ge (h1.trans h2) h3

open scoped Pointwise in
lemma c23_shifted_subsemigroup_dichotomy_closure {S C : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hCmk : Cardinal.mk ↑C = Cardinal.continuum) (t : ℝ)
    (h : Cardinal.mk ↑({ x ∈ C | t + x ∉ S }) < Cardinal.continuum ∨
         (Cardinal.mk ↑({ x ∈ C | t + x ∈ S }) < Cardinal.continuum ∧
          Cardinal.mk ↑({ x ∈ C | (t + t) + x ∈ S }) < Cardinal.continuum)) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ A + A ⊆ Sᶜ := by
  rcases h with hE | ⟨hG, h2G⟩
  · -- Cosparse branch: |{x ∈ C | t + x ∉ S}| < 𝔠 forces C ⊆ Sᶜ
    set E : Set ℝ := { x ∈ C | t + x ∉ S }
    set G : Set ℝ := { x ∈ C | t + x ∈ S }
    have hGmk : Cardinal.mk ↑G = Cardinal.continuum := by
      apply c23_mk_eq_continuum_of_subset_union_lt hCmk hE
      intro x hx
      by_cases htx : t + x ∈ S
      · exact Or.inl ⟨hx, htx⟩
      · exact Or.inr ⟨hx, htx⟩
    have hCS : C ⊆ Sᶜ := by
      intro c hc hcS
      have hinj : Function.Injective (fun x : G =>
          (⟨c + x.1, hC c hc x.1 x.2.1, by
            have heq : t + (c + x.1) = c + (t + x.1) := by ring
            rw [heq]
            exact hS c hcS (t + x.1) x.2.2⟩ : E)) := by
        intro x y hxy
        ext
        have hval : c + x.1 = c + y.1 := congrArg Subtype.val hxy
        linarith
      have hle : Cardinal.mk ↑G ≤ Cardinal.mk ↑E :=
        Cardinal.mk_le_of_injective hinj
      rw [hGmk] at hle
      exact not_lt_of_ge hle hE
    refine ⟨C, hCS, hCmk, c23_sumset_compl_of_forall fun x hx y hy => hCS (hC x hx y hy)⟩
  · -- Sparse branch: apply c13_almost_sumfree_subset_closure to H = (t + ·) '' C
    set H : Set ℝ := (fun x => t + x) '' C
    have hHmk : Cardinal.mk ↑H = Cardinal.continuum := by
      rw [Cardinal.mk_image_eq (add_right_injective t), hCmk]
    have hHS : Cardinal.mk ↑(H ∩ S) < Cardinal.continuum := by
      have hsub : H ∩ S ⊆ (fun x => t + x) '' { x ∈ C | t + x ∈ S } := by
        rintro z ⟨⟨x, hxC, rfl⟩, hzS⟩
        exact ⟨x, ⟨hxC, hzS⟩, rfl⟩
      calc Cardinal.mk ↑(H ∩ S)
          ≤ Cardinal.mk ↑((fun x => t + x) '' { x ∈ C | t + x ∈ S }) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ = Cardinal.mk ↑({ x ∈ C | t + x ∈ S }) :=
            Cardinal.mk_image_eq (add_right_injective t)
        _ < Cardinal.continuum := hG
    have hHHS : Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S) < Cardinal.continuum := by
      have hsub : Set.image2 (· + ·) H H ∩ S ⊆
          (fun w => (t + t) + w) '' { w ∈ C | (t + t) + w ∈ S } := by
        rintro z ⟨⟨a, ⟨x, hxC, rfl⟩, b, ⟨y, hyC, rfl⟩, rfl⟩, hzS⟩
        refine ⟨x + y, ⟨hC x hxC y hyC, ?_⟩, by ring⟩
        have heq : (t + t) + (x + y) = (t + x) + (t + y) := by ring
        rw [heq]
        exact hzS
      calc Cardinal.mk ↑(Set.image2 (· + ·) H H ∩ S)
          ≤ Cardinal.mk ↑((fun w => (t + t) + w) '' { w ∈ C | (t + t) + w ∈ S }) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ = Cardinal.mk ↑({ w ∈ C | (t + t) + w ∈ S }) :=
            Cardinal.mk_image_eq (add_right_injective (t + t))
        _ < Cardinal.continuum := h2G
    obtain ⟨A, hAsub, hAmk, hAsf⟩ := c13_almost_sumfree_subset_closure hHmk hHS hHHS
    exact ⟨A, hAsub, hAmk, c23_sumset_compl_of_forall hAsf⟩

open scoped Pointwise in
lemma c23_sum_avoid_fiber_sparse_closure {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (a : ℝ) (hE : Cardinal.mk ↑({ z : ℝ | z ∉ S ∧ a + z ∉ S }) < Cardinal.continuum) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ A + A ⊆ Sᶜ := by
  by_cases hSlt : Cardinal.mk ↑S < Cardinal.continuum
  · obtain ⟨A, hAsub, hAmk, hAsf⟩ := c2_lt_continuum_closure hS hSlt
    exact ⟨A, hAsub, hAmk, c23_sumset_compl_of_forall hAsf⟩
  · push Not at hSlt
    set E : Set ℝ := { z : ℝ | z ∉ S ∧ a + z ∉ S }
    have hClaim1 : ∀ s ∈ S, a + s ∉ S := by
      intro s hs has
      have hinj : Function.Injective (fun x : S =>
          (⟨s + x.1, hS s hs x.1 x.2, by
            have heq : a + (s + x.1) = (a + s) + x.1 := by ring
            rw [heq]
            exact hS (a + s) has x.1 x.2⟩ : E)) := by
        intro x y hxy
        ext
        have hval : s + x.1 = s + y.1 := congrArg Subtype.val hxy
        linarith
      have hle : Cardinal.mk ↑S ≤ Cardinal.mk ↑E := Cardinal.mk_le_of_injective hinj
      exact not_lt_of_ge (hSlt.trans hle) hE
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hSlt
      exact not_lt_of_ge hSlt c13_mk_empty_lt_continuum
    obtain ⟨s₀, hs₀⟩ := hSne
    have hSc_mk : Cardinal.mk ↑(Sᶜ : Set ℝ) = Cardinal.continuum := by
      apply le_antisymm
      · calc Cardinal.mk ↑(Sᶜ : Set ℝ) ≤ Cardinal.mk ℝ := Cardinal.mk_set_le Sᶜ
          _ = Cardinal.continuum := Cardinal.mk_real
      · have hsub : (fun x => s₀ + x) '' S ⊆ Sᶜ := by
          rintro z ⟨x, hx, rfl⟩
          exact hS s₀ hs₀ x hx
        calc Cardinal.continuum ≤ Cardinal.mk ↑S := hSlt
          _ = Cardinal.mk ↑((fun x => s₀ + x) '' S) :=
            (Cardinal.mk_image_eq (add_right_injective s₀)).symm
          _ ≤ Cardinal.mk ↑(Sᶜ : Set ℝ) := Cardinal.mk_le_mk_of_subset hsub
    set W : Set ℝ := Sᶜ \ E
    have hWmk : Cardinal.mk ↑W = Cardinal.continuum := by
      apply c23_mk_eq_continuum_of_subset_union_lt hSc_mk hE
      intro x hx
      by_cases hxE : x ∈ E
      · exact Or.inr hxE
      · exact Or.inl ⟨hx, hxE⟩
    have hWS : Cardinal.mk ↑(W ∩ S) < Cardinal.continuum := by
      have hempty : W ∩ S = ∅ := by
        ext x
        simp only [W, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h hxS
        exact h.1 hxS
      rw [hempty]
      exact c13_mk_empty_lt_continuum
    have hWWS : Cardinal.mk ↑(Set.image2 (· + ·) W W ∩ S) < Cardinal.continuum := by
      have hsub : (fun z => a + z) '' (Set.image2 (· + ·) W W ∩ S) ⊆ E := by
        rintro w ⟨z, ⟨⟨x, hxW, y, hyW, rfl⟩, hzS⟩, rfl⟩
        have hax : a + x ∈ S := by
          by_contra hax'
          exact hxW.2 ⟨hxW.1, hax'⟩
        have hay : a + y ∈ S := by
          by_contra hay'
          exact hyW.2 ⟨hyW.1, hay'⟩
        refine ⟨hClaim1 (x + y) hzS, ?_⟩
        have heq : a + (a + (x + y)) = (a + x) + (a + y) := by ring
        rw [heq]
        exact hS (a + x) hax (a + y) hay
      calc Cardinal.mk ↑(Set.image2 (· + ·) W W ∩ S)
          = Cardinal.mk ↑((fun z => a + z) '' (Set.image2 (· + ·) W W ∩ S)) :=
            (Cardinal.mk_image_eq (add_right_injective a)).symm
        _ ≤ Cardinal.mk ↑E := Cardinal.mk_le_mk_of_subset hsub
        _ < Cardinal.continuum := hE
    obtain ⟨A, hAsub, hAmk, hAsf⟩ := c13_almost_sumfree_subset_closure hWmk hWS hWWS
    exact ⟨A, hAsub, hAmk, c23_sumset_compl_of_forall hAsf⟩

def c23_cyl (p : List Bool) : Set (ℕ → Bool) :=
  { u | ∀ i : Fin p.length, u i.val = p[i.val]'i.isLt }

lemma c23_cyl_isOpen (p : List Bool) : IsOpen (c23_cyl p) := by
  have heq : c23_cyl p = ⋂ i : Fin p.length, (fun u : ℕ → Bool => u i.val) ⁻¹' {p[i.val]'i.isLt} := by
    ext u
    simp only [c23_cyl, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply i.val)

lemma c23_cyl_nonempty (p : List Bool) : (c23_cyl p).Nonempty := by
  refine ⟨fun n => if h : n < p.length then p[n]'h else false, ?_⟩
  intro i
  exact dif_pos i.isLt

lemma c23_cyl_mono_prefix {p q : List Bool} (hpq : p <+: q) : c23_cyl q ⊆ c23_cyl p := by
  rcases hpq with ⟨r, rfl⟩
  intro u hu i
  have hi : i.val < (p ++ r).length := by
    simp only [List.length_append]
    omega
  have h1 := hu ⟨i.val, hi⟩
  rw [List.getElem_append_left i.isLt] at h1
  exact h1

lemma c23_mem_cyl_snoc_apply {p : List Bool} {b : Bool} {u : ℕ → Bool}
    (hu : u ∈ c23_cyl (p ++ [b])) : u p.length = b := by
  have hlt : p.length < (p ++ [b]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have h1 := hu ⟨p.length, hlt⟩
  rw [List.getElem_append_right (le_refl p.length)] at h1
  simp only [Nat.sub_self, List.getElem_cons_zero] at h1
  exact h1

lemma c23_exists_cyl_sub_open {U : Set (ℕ → Bool)} (hU : IsOpen U) {x : ℕ → Bool} (hx : x ∈ U)
    (k : ℕ) :
    ∃ q : List Bool, k ≤ q.length ∧ x ∈ c23_cyl q ∧ c23_cyl q ⊆ U := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  set N : ℕ := max k (I.sup id + 1)
  refine ⟨List.ofFn (fun i : Fin N => x i.val), ?_, ?_, ?_⟩
  · simp only [List.length_ofFn]
    exact le_max_left k _
  · intro i
    simp only [List.getElem_ofFn]
  · intro y hy
    apply hsub
    intro a ha
    have ha_le : a ≤ I.sup id := Finset.le_sup (f := id) ha
    have ha_lt : a < (List.ofFn (fun i : Fin N => x i.val)).length := by
      simp only [List.length_ofFn]
      omega
    have hya : y a = x a := by
      have h1 := hy ⟨a, ha_lt⟩
      simp only [List.getElem_ofFn] at h1
      exact h1
    rw [hya]
    exact (hu a ha).2

lemma c23_prefix_of_mem_cyl {p q : List Bool} {x : ℕ → Bool}
    (hxp : x ∈ c23_cyl p) (hxq : x ∈ c23_cyl q) (hlen : p.length ≤ q.length) :
    p <+: q := by
  refine ⟨q.drop p.length, ?_⟩
  have htake : q.take p.length = p := by
    apply List.ext_getElem
    · simp only [List.length_take, Nat.min_eq_left hlen]
    · intro i hi1 hi2
      rw [List.getElem_take]
      have h1 := hxp ⟨i, hi2⟩
      have h2 := hxq ⟨i, Nat.lt_of_lt_of_le hi2 hlen⟩
      exact h2.symm.trans h1
  calc p ++ q.drop p.length = q.take p.length ++ q.drop p.length := by rw [htake]
    _ = q := List.take_append_drop p.length q

lemma c23_exists_cyl_ext_sub_open_dense {U : Set (ℕ → Bool)} (hU_open : IsOpen U)
    (hU_dense : Dense U) (p : List Bool) (k : ℕ) :
    ∃ q : List Bool, p <+: q ∧ k ≤ q.length ∧ c23_cyl q ⊆ U := by
  obtain ⟨x, hxp, hxU⟩ :=
    hU_dense.inter_open_nonempty (c23_cyl p) (c23_cyl_isOpen p) (c23_cyl_nonempty p)
  obtain ⟨q, hlen, hxq, hqU⟩ := c23_exists_cyl_sub_open hU_open hxU (max p.length k)
  exact ⟨q, c23_prefix_of_mem_cyl hxp hxq (le_trans (le_max_left _ _) hlen),
    le_trans (le_max_right _ _) hlen, hqU⟩

lemma c23_exists_cyl_pair_ext_sub_open_dense {V : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hV_open : IsOpen V) (hV_dense : Dense V) (p₁ p₂ : List Bool) :
    ∃ q₁ q₂ : List Bool, p₁ <+: q₁ ∧ p₂ <+: q₂ ∧ c23_cyl q₁ ×ˢ c23_cyl q₂ ⊆ V := by
  have hprod_open : IsOpen (c23_cyl p₁ ×ˢ c23_cyl p₂) :=
    (c23_cyl_isOpen p₁).prod (c23_cyl_isOpen p₂)
  have hprod_ne : (c23_cyl p₁ ×ˢ c23_cyl p₂).Nonempty :=
    (c23_cyl_nonempty p₁).prod (c23_cyl_nonempty p₂)
  obtain ⟨⟨x₁, x₂⟩, ⟨hx₁p, hx₂p⟩, hxV⟩ := hV_dense.inter_open_nonempty _ hprod_open hprod_ne
  obtain ⟨u, v, hu_open, hv_open, hx₁u, hx₂v, huvV⟩ := isOpen_prod_iff.mp hV_open x₁ x₂ hxV
  obtain ⟨q₁, hlen₁, hx₁q, hq₁u⟩ := c23_exists_cyl_sub_open hu_open hx₁u p₁.length
  obtain ⟨q₂, hlen₂, hx₂q, hq₂v⟩ := c23_exists_cyl_sub_open hv_open hx₂v p₂.length
  refine ⟨q₁, q₂, c23_prefix_of_mem_cyl hx₁p hx₁q hlen₁,
    c23_prefix_of_mem_cyl hx₂p hx₂q hlen₂, ?_⟩
  exact (Set.prod_mono hq₁u hq₂v).trans huvV

lemma c23_dense_inter_open {α : Type*} [TopologicalSpace α] {U V : Set α}
    (hU_open : IsOpen U) (hU_dense : Dense U) (hV_dense : Dense V) :
    Dense (U ∩ V) := by
  rw [dense_iff_inter_open]
  intro W hW_open hW_ne
  have hWU_open : IsOpen (W ∩ U) := hW_open.inter hU_open
  have hWU_ne : (W ∩ U).Nonempty := hU_dense.inter_open_nonempty W hW_open hW_ne
  obtain ⟨x, ⟨hxW, hxU⟩, hxV⟩ := hV_dense.inter_open_nonempty (W ∩ U) hWU_open hWU_ne
  exact ⟨x, hxW, hxU, hxV⟩

lemma c23_refine_list_pairs {ι : Type*} [DecidableEq ι]
    {V : Set ((ℕ → Bool) × (ℕ → Bool))} (hV_open : IsOpen V) (hV_dense : Dense V)
    (L : List (ι × ι)) (hL : ∀ p ∈ L, p.1 ≠ p.2) (P : ι → List Bool) :
    ∃ Q : ι → List Bool,
      (∀ i, P i <+: Q i) ∧ (∀ p ∈ L, c23_cyl (Q p.1) ×ˢ c23_cyl (Q p.2) ⊆ V) := by
  induction L generalizing P with
  | nil =>
    exact ⟨P, fun _ => List.prefix_refl _, fun _ hp => False.elim (List.not_mem_nil hp)⟩
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    have hab : a ≠ b := hL (a, b) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 ≠ p.2 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    obtain ⟨q₁, q₂, hq₁, hq₂, hqV⟩ :=
      c23_exists_cyl_pair_ext_sub_open_dense hV_open hV_dense (P a) (P b)
    let P' : ι → List Bool := fun i => if i = a then q₁ else if i = b then q₂ else P i
    have hPP' : ∀ i, P i <+: P' i := by
      intro i
      dsimp only [P']
      split_ifs with h1 h2
      · subst h1; exact hq₁
      · subst h2; exact hq₂
      · exact List.prefix_refl _
    have hP'a : P' a = q₁ := by simp only [P', ↓reduceIte]
    have hP'b : P' b = q₂ := by
      have hba : b ≠ a := hab.symm
      simp only [P', hba, ↓reduceIte]
    obtain ⟨Q, hP'Q, hQrest⟩ := ih hrest P'
    refine ⟨Q, fun i => (hPP' i).trans (hP'Q i), ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpre
    · have hQa : q₁ <+: Q a := by rw [← hP'a]; exact hP'Q a
      have hQb : q₂ <+: Q b := by rw [← hP'b]; exact hP'Q b
      exact (Set.prod_mono (c23_cyl_mono_prefix hQa) (c23_cyl_mono_prefix hQb)).trans hqV
    · exact hQrest p hpre

lemma c23_mycielski_step (n : ℕ) (prev : (Fin n → Bool) → List Bool)
    {U : Set (ℕ → Bool)} (hU_open : IsOpen U) (hU_dense : Dense U)
    {V : Set ((ℕ → Bool) × (ℕ → Bool))} (hV_open : IsOpen V) (hV_dense : Dense V) :
    ∃ next : (Fin (n + 1) → Bool) → List Bool,
      (∀ w, n + 1 ≤ (next w).length) ∧
      (∀ w, prev (Fin.init w) ++ [w (Fin.last n)] <+: next w) ∧
      (∀ w, c23_cyl (next w) ⊆ U) ∧
      (∀ w₁ w₂, w₁ ≠ w₂ → c23_cyl (next w₁) ×ˢ c23_cyl (next w₂) ⊆ V) := by
  let split : (Fin (n + 1) → Bool) → List Bool := fun w => prev (Fin.init w) ++ [w (Fin.last n)]
  have hunary : ∀ w, ∃ q, split w <+: q ∧ n + 1 ≤ q.length ∧ c23_cyl q ⊆ U :=
    fun w => c23_exists_cyl_ext_sub_open_dense hU_open hU_dense (split w) (n + 1)
  let P₁ : (Fin (n + 1) → Bool) → List Bool := fun w => Classical.choose (hunary w)
  have hP₁ : ∀ w, split w <+: P₁ w ∧ n + 1 ≤ (P₁ w).length ∧ c23_cyl (P₁ w) ⊆ U :=
    fun w => Classical.choose_spec (hunary w)
  let L : List ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)) :=
    ((Finset.univ : Finset ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool))).filter
      (fun p => p.1 ≠ p.2)).toList
  have hL : ∀ p ∈ L, p.1 ≠ p.2 := by
    intro p hp
    simp only [L, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp
  obtain ⟨next, hP₁next, hnextV⟩ := c23_refine_list_pairs hV_open hV_dense L hL P₁
  refine ⟨next, ?_, ?_, ?_, ?_⟩
  · intro w
    exact le_trans (hP₁ w).2.1 (hP₁next w).length_le
  · intro w
    exact (hP₁ w).1.trans (hP₁next w)
  · intro w
    exact (c23_cyl_mono_prefix (hP₁next w)).trans (hP₁ w).2.2
  · intro w₁ w₂ hne
    apply hnextV (w₁, w₂)
    simp only [L, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hne

lemma c23_residual_exists_antitone_seq {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : S ∈ residual α) :
    ∃ G : ℕ → Set α,
      (∀ n, IsOpen (G n)) ∧ (∀ n, Dense (G n)) ∧ (∀ m n, m ≤ n → G n ⊆ G m) ∧ (⋂ n, G n) ⊆ S := by
  obtain ⟨t, hopen, hdense, hcount, hsub⟩ := mem_residual_iff.mp hS
  by_cases ht : t.Nonempty
  · obtain ⟨seq, hseq⟩ := hcount.exists_eq_range ht
    have hseq_open : ∀ n, IsOpen (seq n) := fun n => hopen _ (by rw [hseq]; exact ⟨n, rfl⟩)
    have hseq_dense : ∀ n, Dense (seq n) := fun n => hdense _ (by rw [hseq]; exact ⟨n, rfl⟩)
    let G : ℕ → Set α := Nat.rec (seq 0) (fun n prev => prev ∩ seq (n + 1))
    have hG_od : ∀ n, IsOpen (G n) ∧ Dense (G n) := by
      intro n
      induction n with
      | zero => exact ⟨hseq_open 0, hseq_dense 0⟩
      | succ n ih =>
        exact ⟨ih.1.inter (hseq_open (n + 1)),
          c23_dense_inter_open ih.1 ih.2 (hseq_dense (n + 1))⟩
    have hG_step : ∀ n, G (n + 1) ⊆ G n := fun _ => Set.inter_subset_left
    have hG_anti : ∀ m n, m ≤ n → G n ⊆ G m := by
      intro m n hmn
      induction hmn with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact (hG_step _).trans ih
    have hG_le_seq : ∀ n, G n ⊆ seq n := by
      intro n
      cases n with
      | zero => exact Set.Subset.rfl
      | succ n => exact Set.inter_subset_right
    refine ⟨G, fun n => (hG_od n).1, fun n => (hG_od n).2, hG_anti, ?_⟩
    intro x hx
    apply hsub
    rw [hseq, Set.mem_sInter]
    rintro _ ⟨n, rfl⟩
    exact hG_le_seq n (Set.mem_iInter.mp hx n)
  · rw [Set.not_nonempty_iff_eq_empty] at ht
    rw [ht, Set.sInter_empty] at hsub
    exact ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => dense_univ,
      fun _ _ _ => Set.Subset.rfl, fun x _ => hsub (Set.mem_univ x)⟩

lemma c23_getElem_of_prefix {p q : List Bool} (hpq : p <+: q) {k : ℕ} (hk : k < p.length) :
    p[k]'hk = q[k]'(Nat.lt_of_lt_of_le hk hpq.length_le) := by
  rcases hpq with ⟨r, rfl⟩
  exact (List.getElem_append_left hk).symm

lemma c23_mycielski_exists_tree
    {U : ℕ → Set (ℕ → Bool)} (hU_open : ∀ n, IsOpen (U n)) (hU_dense : ∀ n, Dense (U n))
    {V : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hV_open : ∀ n, IsOpen (V n)) (hV_dense : ∀ n, Dense (V n)) :
    ∃ P : ∀ n : ℕ, (Fin n → Bool) → List Bool,
      (∀ n w, n ≤ (P n w).length) ∧
      (∀ n w, P n (Fin.init w) ++ [w (Fin.last n)] <+: P (n + 1) w) ∧
      (∀ n w, c23_cyl (P (n + 1) w) ⊆ U n) ∧
      (∀ n w₁ w₂, w₁ ≠ w₂ → c23_cyl (P (n + 1) w₁) ×ˢ c23_cyl (P (n + 1) w₂) ⊆ V n) := by
  let step : ∀ (n : ℕ), ((Fin n → Bool) → List Bool) → ((Fin (n + 1) → Bool) → List Bool) :=
    fun n prev =>
      Classical.choose (c23_mycielski_step n prev (hU_open n) (hU_dense n) (hV_open n) (hV_dense n))
  have hstep : ∀ n prev,
      (∀ w, n + 1 ≤ (step n prev w).length) ∧
      (∀ w, prev (Fin.init w) ++ [w (Fin.last n)] <+: step n prev w) ∧
      (∀ w, c23_cyl (step n prev w) ⊆ U n) ∧
      (∀ w₁ w₂, w₁ ≠ w₂ → c23_cyl (step n prev w₁) ×ˢ c23_cyl (step n prev w₂) ⊆ V n) :=
    fun n prev =>
      Classical.choose_spec
        (c23_mycielski_step n prev (hU_open n) (hU_dense n) (hV_open n) (hV_dense n))
  let P : ∀ n : ℕ, (Fin n → Bool) → List Bool :=
    Nat.rec (fun _ => []) (fun n prev => step n prev)
  refine ⟨P, ?_, fun n => (hstep n (P n)).2.1, fun n => (hstep n (P n)).2.2.1,
    fun n => (hstep n (P n)).2.2.2⟩
  intro n w
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact (hstep n (P n)).1 w

lemma c24_mycielski_tree_embedding
    {U : ℕ → Set (ℕ → Bool)} (hU_open : ∀ n, IsOpen (U n)) (hU_dense : ∀ n, Dense (U n))
    {V : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hV_open : ∀ n, IsOpen (V n))
    (hV_dense : ∀ n, Dense (V n)) (hV_anti : ∀ m n, m ≤ n → V n ⊆ V m) :
    ∃ g : (ℕ → Bool) → (ℕ → Bool),
      Function.Injective g ∧ Continuous g ∧
      (∀ α n, g α ∈ U n) ∧ (∀ α β, α ≠ β → ∀ n, (g α, g β) ∈ V n) := by
  obtain ⟨P, hP_len, hP_ext, hP_U, hP_V⟩ :=
    c23_mycielski_exists_tree hU_open hU_dense hV_open hV_dense
  let pref : (ℕ → Bool) → ∀ n : ℕ, Fin n → Bool := fun α _ i => α i.val
  have hpref_init : ∀ α n, Fin.init (pref α (n + 1)) = pref α n := by
    intro α n
    funext i
    rfl
  have hpref_last : ∀ α n, pref α (n + 1) (Fin.last n) = α n := by
    intro α n
    rfl
  have hpref_step : ∀ α n, P n (pref α n) ++ [α n] <+: P (n + 1) (pref α (n + 1)) := by
    intro α n
    simpa only [hpref_init α n, hpref_last α n] using hP_ext n (pref α (n + 1))
  have hpref_le : ∀ α {n m : ℕ}, n ≤ m → P n (pref α n) <+: P m (pref α m) := by
    intro α n m hnm
    induction hnm with
    | refl => exact List.prefix_rfl
    | @step k _ ih =>
      exact ih.trans ((List.prefix_append (P k (pref α k)) [α k]).trans (hpref_step α k))
  let g : (ℕ → Bool) → (ℕ → Bool) := fun α k =>
    (P (k + 1) (pref α (k + 1)))[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hP_len (k + 1) _))
  have hg_cyl : ∀ α n, g α ∈ c23_cyl (P n (pref α n)) := by
    intro α n k
    dsimp only [g]
    rcases le_total (k.val + 1) n with hkn | hnk
    · exact c23_getElem_of_prefix (hpref_le α hkn)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self k.val) (hP_len (k.val + 1) _))
    · exact (c23_getElem_of_prefix (hpref_le α hnk) k.isLt).symm
  have hg_inj : Function.Injective g := by
    intro α β hEq
    by_contra hne
    have hex : ∃ k : ℕ, α k ≠ β k := by
      by_contra hall
      apply hne
      funext k
      by_contra hk
      exact hall ⟨k, hk⟩
    classical
    let m : ℕ := Nat.find hex
    have hm_ne : α m ≠ β m := Nat.find_spec hex
    have hpref_eq : pref α m = pref β m := by
      funext i
      by_contra hi
      exact Nat.find_min hex i.isLt hi
    have ha_snoc : g α ∈ c23_cyl (P m (pref α m) ++ [α m]) :=
      c23_cyl_mono_prefix (hpref_step α m) (hg_cyl α (m + 1))
    have hb_snoc : g β ∈ c23_cyl (P m (pref β m) ++ [β m]) :=
      c23_cyl_mono_prefix (hpref_step β m) (hg_cyl β (m + 1))
    have ha_at : g α (P m (pref α m)).length = α m := c23_mem_cyl_snoc_apply ha_snoc
    have hb_at : g β (P m (pref β m)).length = β m := c23_mem_cyl_snoc_apply hb_snoc
    rw [← hpref_eq] at hb_at
    rw [hEq] at ha_at
    exact hm_ne (ha_at.symm.trans hb_at)
  have hg_cont : Continuous g := by
    refine continuous_pi fun k => ?_
    let f_k : (Fin (k + 1) → Bool) → Bool := fun w =>
      (P (k + 1) w)[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hP_len (k + 1) w))
    have hf_cont : Continuous f_k := continuous_of_discreteTopology
    have hpref_cont : Continuous (fun α : ℕ → Bool => pref α (k + 1)) :=
      continuous_pi fun i => continuous_apply i.val
    exact hf_cont.comp hpref_cont
  have hg_U : ∀ α n, g α ∈ U n := fun α n => hP_U n (pref α (n + 1)) (hg_cyl α (n + 1))
  have hg_V : ∀ α β, α ≠ β → ∀ n, (g α, g β) ∈ V n := by
    intro α β hne n
    have hex : ∃ m : ℕ, α m ≠ β m := by
      by_contra hall
      apply hne
      funext m
      by_contra hm
      exact hall ⟨m, hm⟩
    obtain ⟨m, hm⟩ := hex
    let N : ℕ := max m n
    have hpref_ne : pref α (N + 1) ≠ pref β (N + 1) := by
      intro hEq
      have hm_lt : m < N + 1 := Nat.lt_succ_of_le (le_max_left m n)
      have := congrFun hEq ⟨m, hm_lt⟩
      exact hm this
    have hmemN : (g α, g β) ∈ V N :=
      hP_V N (pref α (N + 1)) (pref β (N + 1)) hpref_ne
        ⟨hg_cyl α (N + 1), hg_cyl β (N + 1)⟩
    exact hV_anti n N (le_max_right m n) hmemN
  exact ⟨g, hg_inj, hg_cont, hg_U, hg_V⟩

open scoped Pointwise in
lemma c24_perfect_set_mycielski_closure {S : Set ℝ}
    (f : (ℕ → Bool) → ℝ) (hf : Function.Injective f)
    (h0 : {u | f u ∉ S} ∈ residual (ℕ → Bool))
    (hdiag : {u | f u + f u ∉ S} ∈ residual (ℕ → Bool))
    (hpair : {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 + f p.2 ∉ S} ∈ residual ((ℕ → Bool) × (ℕ → Bool))) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ A + A ⊆ Sᶜ := by
  have hU_res : {u | f u ∉ S} ∩ {u | f u + f u ∉ S} ∈ residual (ℕ → Bool) :=
    Filter.inter_mem h0 hdiag
  obtain ⟨U, hU_open, hU_dense, _, hU_sub⟩ := c23_residual_exists_antitone_seq hU_res
  obtain ⟨V, hV_open, hV_dense, hV_anti, hV_sub⟩ := c23_residual_exists_antitone_seq hpair
  obtain ⟨g, hg_inj, _, hg_U, hg_V⟩ :=
    c24_mycielski_tree_embedding hU_open hU_dense hV_open hV_dense hV_anti
  refine ⟨Set.range (f ∘ g), ?_, ?_, ?_⟩
  · rintro _ ⟨α, rfl⟩
    have hmem : g α ∈ ⋂ n, U n := Set.mem_iInter.mpr (hg_U α)
    exact (hU_sub hmem).1
  · rw [Cardinal.mk_range_eq (f ∘ g) (hf.comp hg_inj)]
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id,
      Cardinal.two_power_aleph0]
  · apply c23_sumset_compl_of_forall
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
    by_cases hαβ : α = β
    · subst hαβ
      have hmem : g α ∈ ⋂ n, U n := Set.mem_iInter.mpr (hg_U α)
      exact (hU_sub hmem).2
    · have hpair_mem : (g α, g β) ∈ ⋂ n, V n := Set.mem_iInter.mpr (hg_V α β hαβ)
      exact hV_sub hpair_mem

open scoped Pointwise in
lemma c24_compact_mycielski_closure {S : Set ℝ}
    (f : (ℕ → Bool) → ℝ) (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (h0 : {u | f u ∉ S} ∈ residual (ℕ → Bool))
    (hdiag : {u | f u + f u ∉ S} ∈ residual (ℕ → Bool))
    (hpair : {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 + f p.2 ∉ S} ∈ residual ((ℕ → Bool) × (ℕ → Bool))) :
    ∃ K ⊆ Sᶜ, IsCompact K ∧ Cardinal.mk ↑K = Cardinal.continuum ∧ K + K ⊆ Sᶜ := by
  have hU_res : {u | f u ∉ S} ∩ {u | f u + f u ∉ S} ∈ residual (ℕ → Bool) :=
    Filter.inter_mem h0 hdiag
  obtain ⟨U, hU_open, hU_dense, _, hU_sub⟩ := c23_residual_exists_antitone_seq hU_res
  obtain ⟨V, hV_open, hV_dense, hV_anti, hV_sub⟩ := c23_residual_exists_antitone_seq hpair
  obtain ⟨g, hg_inj, hg_cont, hg_U, hg_V⟩ :=
    c24_mycielski_tree_embedding hU_open hU_dense hV_open hV_dense hV_anti
  refine ⟨Set.range (f ∘ g), ?_, isCompact_range (hf_cont.comp hg_cont), ?_, ?_⟩
  · rintro _ ⟨α, rfl⟩
    have hmem : g α ∈ ⋂ n, U n := Set.mem_iInter.mpr (hg_U α)
    exact (hU_sub hmem).1
  · rw [Cardinal.mk_range_eq (f ∘ g) (hf_inj.comp hg_inj)]
    simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id,
      Cardinal.two_power_aleph0]
  · apply c23_sumset_compl_of_forall
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
    by_cases hαβ : α = β
    · subst hαβ
      have hmem : g α ∈ ⋂ n, U n := Set.mem_iInter.mpr (hg_U α)
      exact (hU_sub hmem).2
    · have hpair_mem : (g α, g β) ∈ ⋂ n, V n := Set.mem_iInter.mpr (hg_V α β hαβ)
      exact hV_sub hpair_mem

def c24_ResidualCore (S : Set ℝ) : Prop :=
  c19_ResidualCore S ∧
  (∀ f : (ℕ → Bool) → ℝ, Function.Injective f →
    ¬ ({u | f u ∉ S} ∈ residual (ℕ → Bool) ∧
       {u | f u + f u ∉ S} ∈ residual (ℕ → Bool) ∧
       {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 + f p.2 ∉ S} ∈ residual ((ℕ → Bool) × (ℕ → Bool)))) ∧
  (∀ C : Set ℝ, (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) → Cardinal.mk ↑C = Cardinal.continuum →
    ∀ t : ℝ, ¬ (Cardinal.mk ↑({ x ∈ C | t + x ∉ S }) < Cardinal.continuum ∨
      (Cardinal.mk ↑({ x ∈ C | t + x ∈ S }) < Cardinal.continuum ∧
       Cardinal.mk ↑({ x ∈ C | (t + t) + x ∈ S }) < Cardinal.continuum))) ∧
  (∀ a : ℝ, ¬ (Cardinal.mk ↑({ z : ℝ | z ∉ S ∧ a + z ∉ S }) < Cardinal.continuum))

open scoped Pointwise in
lemma c24_perfect_set_mycielski_q_indep_closure {S : Set ℝ}
    (f : (ℕ → Bool) → ℝ) (hf : Function.Injective f)
    (h0 : {u | f u ∉ S} ∈ residual (ℕ → Bool))
    (hdiag : {u | f u + f u ∉ S} ∈ residual (ℕ → Bool))
    (hpair : {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 + f p.2 ∉ S} ∈ residual ((ℕ → Bool) × (ℕ → Bool))) :
    ∃ B ⊆ Sᶜ, Cardinal.mk ↑B = Cardinal.continuum ∧
      LinearIndependent ℚ ((↑) : B → ℝ) ∧ B + B ⊆ Sᶜ := by
  obtain ⟨A, hAS, hAcard, hAA⟩ := c24_perfect_set_mycielski_closure f hf h0 hdiag hpair
  obtain ⟨B, hBS, hBcard, hBindep, hBB⟩ :=
    c19_continuum_closure_to_q_indep hAS hAcard (fun x hx y hy => hAA (Set.add_mem_add hx hy))
  exact ⟨B, hBS, hBcard, hBindep, c23_sumset_compl_of_forall hBB⟩

open scoped Pointwise in
lemma c25_compact_mycielski_meagre_closure {S : Set ℝ}
    (f : (ℕ → Bool) → ℝ) (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (h0 : IsMeagre {u | f u ∈ S})
    (hdiag : IsMeagre {u | f u + f u ∈ S})
    (hpair : IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 + f p.2 ∈ S}) :
    ∃ K ⊆ Sᶜ, IsCompact K ∧ Cardinal.mk ↑K = Cardinal.continuum ∧ K + K ⊆ Sᶜ :=
  c24_compact_mycielski_closure f hf_cont hf_inj h0 hdiag hpair

lemma c25_exists_small_red_deg_subset {α : Type} {κ : Cardinal}
    (hκ : Cardinal.aleph0 ≤ κ) {X : Set α} (hX : Cardinal.mk ↑X = κ)
    {R : α → α → Prop} (hRsym : ∀ x y, R x y → R y x)
    (hNoRed : ¬ ∃ f : ℕ → α, Function.Injective f ∧ (∀ n, f n ∈ X) ∧ ∀ i j, i ≠ j → R (f i) (f j)) :
    ∃ Z ⊆ X, Cardinal.mk ↑Z = κ ∧ ∀ x ∈ Z, Cardinal.mk ↑({y ∈ Z | R x y}) < κ := by
  classical
  by_contra hnot
  push Not at hnot
  have hstep : ∀ Z : Set α, Z ⊆ X → Cardinal.mk ↑Z = κ →
      ∃ x ∈ Z, Cardinal.mk ↑({y ∈ Z | y ≠ x ∧ R x y}) = κ := by
    intro Z hZX hZκ
    obtain ⟨x, hxZ, hxdeg⟩ := hnot Z hZX hZκ
    refine ⟨x, hxZ, le_antisymm ?_ ?_⟩
    · calc Cardinal.mk ↑({y ∈ Z | y ≠ x ∧ R x y})
          ≤ Cardinal.mk ↑Z := Cardinal.mk_subtype_le_of_subset (fun y hy => hy.1)
        _ = κ := hZκ
    · by_contra hlt
      push Not at hlt
      have hsub : {y ∈ Z | R x y} ⊆ ({x} : Set α) ∪ {y ∈ Z | y ≠ x ∧ R x y} := by
        intro y hy
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr ⟨hy.1, hyx, hy.2⟩
      have hle : κ ≤ Cardinal.mk ↑(({x} : Set α) ∪ {y ∈ Z | y ≠ x ∧ R x y}) :=
        le_trans hxdeg (Cardinal.mk_subtype_le_of_subset hsub)
      have hle2 : Cardinal.mk ↑(({x} : Set α) ∪ {y ∈ Z | y ≠ x ∧ R x y}) ≤
          (1 : Cardinal) + Cardinal.mk ↑({y ∈ Z | y ≠ x ∧ R x y}) := by
        calc Cardinal.mk ↑(({x} : Set α) ∪ {y ∈ Z | y ≠ x ∧ R x y})
            ≤ Cardinal.mk ↑({x} : Set α) + Cardinal.mk ↑({y ∈ Z | y ≠ x ∧ R x y}) :=
              Cardinal.mk_union_le _ _
          _ = 1 + Cardinal.mk ↑({y ∈ Z | y ≠ x ∧ R x y}) := by simp only [Cardinal.mk_singleton]
      have h1lt : (1 : Cardinal) < κ := lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ
      have hsumlt : (1 : Cardinal) + Cardinal.mk ↑({y ∈ Z | y ≠ x ∧ R x y}) < κ :=
        Cardinal.add_lt_of_lt hκ h1lt hlt
      exact not_lt_of_ge (le_trans hle hle2) hsumlt
  let SType := {Z : Set α // Z ⊆ X ∧ Cardinal.mk ↑Z = κ}
  let next : SType → α × SType := fun S =>
    let x := Classical.choose (hstep S.1 S.2.1 S.2.2)
    let hx := Classical.choose_spec (hstep S.1 S.2.1 S.2.2)
    (x, ⟨{y ∈ S.1 | y ≠ x ∧ R x y}, fun y hy => S.2.1 hy.1, hx.2⟩)
  let seq : ℕ → SType := Nat.rec ⟨X, Set.Subset.rfl, hX⟩ (fun _ S => (next S).2)
  let f : ℕ → α := fun n => (next (seq n)).1
  have hf_mem : ∀ n, f n ∈ (seq n).1 := fun n =>
    (Classical.choose_spec (hstep (seq n).1 (seq n).2.1 (seq n).2.2)).1
  have hseq_sub : ∀ n, (seq (n + 1)).1 = {y ∈ (seq n).1 | y ≠ f n ∧ R (f n) y} := fun _ => rfl
  have hseq_mono : ∀ m n, m ≤ n → (seq n).1 ⊆ (seq m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih =>
      intro y hy
      rw [hseq_sub] at hy
      exact ih hy.1
  have hlt_rel : ∀ i j, i < j → f j ≠ f i ∧ R (f i) (f j) := by
    intro i j hij
    have hmem : f j ∈ (seq (i + 1)).1 := hseq_mono (i + 1) j hij (hf_mem j)
    rw [hseq_sub] at hmem
    exact hmem.2
  refine hNoRed ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlt_rel i j hlt).1 hij.symm
    · exact (hlt_rel j i hgt).1 hij
  · intro n
    exact (seq n).2.1 (hf_mem n)
  · intro i j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlt_rel i j hlt).2
    · exact hRsym _ _ (hlt_rel j i hgt).2

lemma c25_dushnik_miller_regular {α : Type} {κ : Cardinal}
    (hreg : κ.IsRegular) {X : Set α} (hX : κ ≤ Cardinal.mk ↑X)
    {R : α → α → Prop} (hRsym : ∀ x y, R x y → R y x)
    (hNoRed : ¬ ∃ f : ℕ → α, Function.Injective f ∧ (∀ n, f n ∈ X) ∧ ∀ i j, i ≠ j → R (f i) (f j)) :
    ∃ B ⊆ X, Cardinal.mk ↑B = κ ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y := by
  classical
  have hle_out : Nonempty (Quotient.out κ ↪ ↑X) := by
    rw [← Cardinal.le_def, Cardinal.mk_out]
    exact hX
  obtain ⟨e⟩ := hle_out
  let X₀ : Set α := Set.range (fun a => (e a : α))
  have hX₀_sub : X₀ ⊆ X := by
    rintro _ ⟨a, rfl⟩
    exact (e a).2
  have hX₀_card : Cardinal.mk ↑X₀ = κ := by
    have hinj : Function.Injective (fun a => (e a : α)) :=
      Subtype.coe_injective.comp e.injective
    rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_out]
  have hNoRed₀ : ¬ ∃ f : ℕ → α, Function.Injective f ∧ (∀ n, f n ∈ X₀) ∧ ∀ i j, i ≠ j → R (f i) (f j) := by
    rintro ⟨f, hfinj, hfX₀, hfR⟩
    exact hNoRed ⟨f, hfinj, fun n => hX₀_sub (hfX₀ n), hfR⟩
  obtain ⟨Z, hZX₀, hZκ, hdeg⟩ :=
    c25_exists_small_red_deg_subset hreg.aleph0_le hX₀_card hRsym hNoRed₀
  let Indep : Set (Set α) := {B | B ⊆ Z ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y}
  have hzorn : ∃ m, Maximal (fun x => x ∈ Indep) m := by
    refine zorn_subset Indep ?_
    intro c hcS hcChain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun B hB => Set.subset_sUnion_of_mem hB⟩
    · intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨B, hBc, hxB⟩
      exact (hcS hBc).1 hxB
    · intro x hx y hy hxy
      rcases Set.mem_sUnion.mp hx with ⟨B₁, hB₁c, hxB₁⟩
      rcases Set.mem_sUnion.mp hy with ⟨B₂, hB₂c, hyB₂⟩
      rcases hcChain.total hB₁c hB₂c with h12 | h21
      · exact (hcS hB₂c).2 x (h12 hxB₁) y hyB₂ hxy
      · exact (hcS hB₁c).2 x hxB₁ y (h21 hyB₂) hxy
  obtain ⟨B, hBmax⟩ := hzorn
  have hBIndep : B ∈ Indep := hBmax.prop
  refine ⟨B, hBIndep.1.trans (hZX₀.trans hX₀_sub), le_antisymm ?_ ?_, hBIndep.2⟩
  · calc Cardinal.mk ↑B
        ≤ Cardinal.mk ↑Z := Cardinal.mk_subtype_le_of_subset hBIndep.1
      _ = κ := hZκ
  · by_contra hBlt
    push Not at hBlt
    have hZcov : Z ⊆ B ∪ ⋃ b : ↑B, {y ∈ Z | R b.1 y} := by
      intro z hzZ
      by_cases hzB : z ∈ B
      · exact Or.inl hzB
      · right
        by_contra hno
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and] at hno
        have hins : insert z B ∈ Indep := by
          refine ⟨Set.insert_subset hzZ hBIndep.1, ?_⟩
          intro x hx y hy hxy
          rcases Set.mem_insert_iff.mp hx with rfl | hxB <;>
            rcases Set.mem_insert_iff.mp hy with rfl | hyB
          · exact (hxy rfl).elim
          · exact fun hR => hno ⟨y, hyB⟩ hzZ (hRsym _ _ hR)
          · exact fun hR => hno ⟨x, hxB⟩ hzZ hR
          · exact hBIndep.2 x hxB y hyB hxy
        have hsub := hBmax.le_of_ge hins (Set.subset_insert z B)
        exact hzB (hsub (Set.mem_insert z B))
    have hsum_lt : Cardinal.sum (fun b : ↑B => Cardinal.mk ↑({y ∈ Z | R b.1 y})) < κ :=
      Cardinal.sum_lt_lift_of_isRegular hreg
        (by simpa only [Cardinal.lift_id] using hBlt)
        (fun b : ↑B => hdeg b.1 (hBIndep.1 b.2))
    have hU_lt : Cardinal.mk ↑(⋃ b : ↑B, {y ∈ Z | R b.1 y}) < κ :=
      lt_of_le_of_lt Cardinal.mk_iUnion_le_sum_mk hsum_lt
    have htot_lt : Cardinal.mk ↑(B ∪ ⋃ b : ↑B, {y ∈ Z | R b.1 y}) < κ :=
      lt_of_le_of_lt (Cardinal.mk_union_le _ _)
        (Cardinal.add_lt_of_lt hreg.aleph0_le hBlt hU_lt)
    have hZle : κ ≤ Cardinal.mk ↑(B ∪ ⋃ b : ↑B, {y ∈ Z | R b.1 y}) := by
      rw [← hZκ]
      exact Cardinal.mk_subtype_le_of_subset hZcov
    exact not_lt_of_ge hZle htot_lt

lemma c26_compl_avoid_double_mk_continuum {S : Set ℝ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    Cardinal.mk ↑({x : ℝ | x ∉ S ∧ 2 * x ∉ S}) = Cardinal.continuum := by
  rcases c21_exists_continuum_idempotent_ultrafilter with ⟨p, hpU, hpIdem⟩
  have h1 : {x : ℝ | x ∉ S} ∈ p := by
    have h := c21_avoidForm_zero hS hpIdem [1]
    simpa only [c21_AvoidForm, zero_add, one_mul] using h
  have h2 : {x : ℝ | 2 * x ∉ S} ∈ p := by
    have h := c21_avoidForm_zero hS hpIdem [2]
    simpa only [c21_AvoidForm, zero_add] using h
  have hX : {x : ℝ | x ∉ S ∧ 2 * x ∉ S} ∈ p := Filter.inter_mem h1 h2
  apply le_antisymm
  · calc Cardinal.mk ↑({x : ℝ | x ∉ S ∧ 2 * x ∉ S})
        ≤ Cardinal.mk ℝ := Cardinal.mk_set_le _
      _ = Cardinal.continuum := Cardinal.mk_real
  · by_contra hlt
    push Not at hlt
    have hXc : ({x : ℝ | x ∉ S ∧ 2 * x ∉ S})ᶜ ∈ p :=
      c21_compl_lt_continuum_mem hpU hlt
    exact (Ultrafilter.compl_mem_iff_notMem.mp hXc) hX

lemma c26_not_finite_diff_of_k_omega {S : Set ℝ} {r : ℕ → ℝ}
    (hr : Function.Injective r) (hsum : ∀ i j, i < j → r i + r j ∈ S) :
    ∃ d ≠ 0, ¬ (S ∩ {x : ℝ | x + d ∈ S}).Finite := by
  refine ⟨r 1 - r 0, sub_ne_zero.mpr (fun h => by have := hr h; omega), ?_⟩
  let g : ℕ → ℝ := fun k => r 0 + r (k + 2)
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ h
    have h' : r (k₁ + 2) = r (k₂ + 2) := add_left_cancel h
    have := hr h'
    omega
  have hg_sub : Set.range g ⊆ S ∩ {x : ℝ | x + (r 1 - r 0) ∈ S} := by
    rintro _ ⟨k, rfl⟩
    refine ⟨hsum 0 (k + 2) (by omega), ?_⟩
    have heq : r 0 + r (k + 2) + (r 1 - r 0) = r 1 + r (k + 2) := by ring
    change r 0 + r (k + 2) + (r 1 - r 0) ∈ S
    rw [heq]
    exact hsum 1 (k + 2) (by omega)
  intro hfin
  exact (Set.infinite_range_of_injective hg_inj) (hfin.subset hg_sub)

lemma c26_not_b2_2_of_k_omega {S : Set ℝ} {r : ℕ → ℝ}
    (hr : Function.Injective r) (hsum : ∀ i j, i < j → r i + r j ∈ S) :
    ∃ s₁ t₁ s₂ t₂ s₃ t₃ : ℝ,
      s₁ ∈ S ∧ t₁ ∈ S ∧ s₂ ∈ S ∧ t₂ ∈ S ∧ s₃ ∈ S ∧ t₃ ∈ S ∧
      s₁ + t₁ = s₂ + t₂ ∧ s₂ + t₂ = s₃ + t₃ ∧
      ({s₁, t₁} : Set ℝ) ≠ {s₂, t₂} ∧ ({s₁, t₁} : Set ℝ) ≠ {s₃, t₃} ∧
      ({s₂, t₂} : Set ℝ) ≠ {s₃, t₃} := by
  refine ⟨r 0 + r 1, r 2 + r 3, r 0 + r 2, r 1 + r 3, r 0 + r 3, r 1 + r 2,
    hsum 0 1 (by omega), hsum 2 3 (by omega), hsum 0 2 (by omega),
    hsum 1 3 (by omega), hsum 0 3 (by omega), hsum 1 2 (by omega),
    by ring, by ring, ?_, ?_, ?_⟩
  · intro h
    have hmem : r 0 + r 1 ∈ ({r 0 + r 2, r 1 + r 3} : Set ℝ) := by
      rw [← h]; exact Set.mem_insert _ _
    rcases hmem with h1 | h2
    · have : r 1 = r 2 := by linarith
      have := hr this; omega
    · rw [Set.mem_singleton_iff] at h2
      have : r 0 = r 3 := by linarith
      have := hr this; omega
  · intro h
    have hmem : r 0 + r 1 ∈ ({r 0 + r 3, r 1 + r 2} : Set ℝ) := by
      rw [← h]; exact Set.mem_insert _ _
    rcases hmem with h1 | h2
    · have : r 1 = r 3 := by linarith
      have := hr this; omega
    · rw [Set.mem_singleton_iff] at h2
      have : r 0 = r 2 := by linarith
      have := hr this; omega
  · intro h
    have hmem : r 0 + r 2 ∈ ({r 0 + r 3, r 1 + r 2} : Set ℝ) := by
      rw [← h]; exact Set.mem_insert _ _
    rcases hmem with h1 | h2
    · have : r 2 = r 3 := by linarith
      have := hr this; omega
    · rw [Set.mem_singleton_iff] at h2
      have : r 0 = r 1 := by linarith
      have := hr this; omega

lemma c26_sidon_of_q_indep {S : Set ℝ}
    (hInd : LinearIndependent ℚ ((↑) : S → ℝ)) :
    ∀ s₁ ∈ S, ∀ t₁ ∈ S, ∀ s₂ ∈ S, ∀ t₂ ∈ S,
      s₁ + t₁ = s₂ + t₂ → ({s₁, t₁} : Set ℝ) = {s₂, t₂} := by
  intro s₁ hs₁ t₁ ht₁ s₂ hs₂ t₂ ht₂ heq
  let a₁ : S := ⟨s₁, hs₁⟩
  let b₁ : S := ⟨t₁, ht₁⟩
  let a₂ : S := ⟨s₂, hs₂⟩
  let b₂ : S := ⟨t₂, ht₂⟩
  let v : S →₀ ℚ :=
    Finsupp.single a₁ 1 + Finsupp.single b₁ 1 - Finsupp.single a₂ 1 - Finsupp.single b₂ 1
  have hv0 : v = 0 := by
    apply (linearIndependent_iff.mp hInd) v
    simp only [v, map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    change s₁ + t₁ - s₂ - t₂ = 0
    linarith
  have hval : ∀ x : S, v x = 0 := fun x => by rw [hv0]; rfl
  have hsub1 : ({s₁, t₁} : Set ℝ) ⊆ {s₂, t₂} := by
    intro x hx
    by_contra hxnot
    have hxS : x ∈ S := by rcases hx with rfl | rfl <;> assumption
    let y : S := ⟨x, hxS⟩
    have hy0 := hval y
    have hya₂ : a₂ ≠ y := fun h => hxnot (Or.inl (congrArg Subtype.val h).symm)
    have hyb₂ : b₂ ≠ y := fun h => hxnot (Or.inr (congrArg Subtype.val h).symm)
    have hy_eval : v y = (if a₁ = y then (1 : ℚ) else 0) + (if b₁ = y then 1 else 0) := by
      simp only [v, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply,
        if_neg hya₂, if_neg hyb₂, sub_zero]
    have hy_pos : (0 : ℚ) < v y := by
      rw [hy_eval]
      rcases hx with rfl | rfl
      · have h1 : a₁ = y := rfl
        rw [if_pos h1]
        split_ifs <;> norm_num
      · have h2 : b₁ = y := rfl
        rw [if_pos h2]
        split_ifs <;> norm_num
    linarith
  have hsub2 : ({s₂, t₂} : Set ℝ) ⊆ {s₁, t₁} := by
    intro x hx
    by_contra hxnot
    have hxS : x ∈ S := by rcases hx with rfl | rfl <;> assumption
    let y : S := ⟨x, hxS⟩
    have hy0 := hval y
    have hya₁ : a₁ ≠ y := fun h => hxnot (Or.inl (congrArg Subtype.val h).symm)
    have hyb₁ : b₁ ≠ y := fun h => hxnot (Or.inr (congrArg Subtype.val h).symm)
    have hy_eval : v y = -((if a₂ = y then (1 : ℚ) else 0) + (if b₂ = y then 1 else 0)) := by
      simp only [v, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply,
        if_neg hya₁, if_neg hyb₁, zero_add, zero_sub]
      ring
    have hy_neg : v y < (0 : ℚ) := by
      rw [hy_eval]
      rcases hx with rfl | rfl
      · have h1 : a₂ = y := rfl
        rw [if_pos h1]
        split_ifs <;> norm_num
      · have h2 : b₂ = y := rfl
        rw [if_pos h2]
        split_ifs <;> norm_num
    linarith
  exact Set.Subset.antisymm hsub1 hsub2

lemma c26_succ_lt_of_not_isRegular {κ c : Cardinal} (hκ : Cardinal.aleph0 ≤ κ)
    (hreg : ¬ κ.IsRegular) (hc : c < κ) : Order.succ c < κ := by
  by_contra h
  have hle : Order.succ c ≤ κ := Order.succ_le_of_lt hc
  have heq : Order.succ c = κ := le_antisymm hle (le_of_not_gt h)
  by_cases hc0 : Cardinal.aleph0 ≤ c
  · exact hreg (heq ▸ Cardinal.isRegular_succ hc0)
  · push Not at hc0
    have hsucc_lt : Order.succ c < Cardinal.aleph0 :=
      Cardinal.isSuccLimit_aleph0.succ_lt hc0
    exact not_lt_of_ge hκ (heq ▸ hsucc_lt)

lemma c26_exists_three_sum_reps_of_k4 {S : Set ℝ} {f : ℕ → ℝ}
    (hf : Function.Injective f) (hsum : ∀ i j, i < j → f i + f j ∈ S) :
    ∃ s₁ t₁ s₂ t₂ s₃ t₃ : ℝ,
      s₁ ∈ S ∧ t₁ ∈ S ∧ s₂ ∈ S ∧ t₂ ∈ S ∧ s₃ ∈ S ∧ t₃ ∈ S ∧
      s₁ + t₁ = s₂ + t₂ ∧ s₂ + t₂ = s₃ + t₃ ∧
      ({s₁, t₁} : Set ℝ) ≠ {s₂, t₂} ∧
      ({s₁, t₁} : Set ℝ) ≠ {s₃, t₃} ∧
      ({s₂, t₂} : Set ℝ) ≠ {s₃, t₃} := by
  have hab : f 0 ≠ f 1 := fun h => by have := hf h; omega
  have hac : f 0 ≠ f 2 := fun h => by have := hf h; omega
  have had : f 0 ≠ f 3 := fun h => by have := hf h; omega
  have hbc : f 1 ≠ f 2 := fun h => by have := hf h; omega
  have hbd : f 1 ≠ f 3 := fun h => by have := hf h; omega
  have hcd : f 2 ≠ f 3 := fun h => by have := hf h; omega
  refine ⟨f 0 + f 1, f 2 + f 3, f 0 + f 2, f 1 + f 3, f 0 + f 3, f 1 + f 2,
    hsum 0 1 (by omega), hsum 2 3 (by omega),
    hsum 0 2 (by omega), hsum 1 3 (by omega),
    hsum 0 3 (by omega), hsum 1 2 (by omega),
    by ring, by ring, ?_, ?_, ?_⟩
  · intro h
    have hmem : f 0 + f 1 ∈ ({f 0 + f 2, f 1 + f 3} : Set ℝ) := by
      rw [← h]
      exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.mp hmem with h1 | h2
    · exact hbc (by linarith)
    · have h2' : f 0 + f 1 = f 1 + f 3 := Set.mem_singleton_iff.mp h2
      exact had (by linarith)
  · intro h
    have hmem : f 0 + f 1 ∈ ({f 0 + f 3, f 1 + f 2} : Set ℝ) := by
      rw [← h]
      exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.mp hmem with h1 | h2
    · exact hbd (by linarith)
    · have h2' : f 0 + f 1 = f 1 + f 2 := Set.mem_singleton_iff.mp h2
      exact hac (by linarith)
  · intro h
    have hmem : f 0 + f 2 ∈ ({f 0 + f 3, f 1 + f 2} : Set ℝ) := by
      rw [← h]
      exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.mp hmem with h1 | h2
    · exact hcd (by linarith)
    · have h2' : f 0 + f 2 = f 1 + f 2 := Set.mem_singleton_iff.mp h2
      exact hab (by linarith)

lemma c26_infinite_diff_rep_of_k_omega {S : Set ℝ} {f : ℕ → ℝ}
    (hf : Function.Injective f) (hsum : ∀ i j, i < j → f i + f j ∈ S) :
    ∃ d : ℝ, d ≠ 0 ∧ (S ∩ {x : ℝ | x + d ∈ S}).Infinite := by
  refine ⟨f 1 - f 0, ?_, ?_⟩
  · intro h
    have h01 : f 0 = f 1 := by linarith
    have := hf h01
    omega
  · let g : ℕ → ℝ := fun k => f 0 + f (k + 2)
    have hg : Function.Injective g := by
      intro k₁ k₂ h
      have hfeq : f (k₁ + 2) = f (k₂ + 2) := by
        dsimp only [g] at h
        linarith
      have := hf hfeq
      omega
    have hsub : Set.range g ⊆ S ∩ {x : ℝ | x + (f 1 - f 0) ∈ S} := by
      rintro _ ⟨k, rfl⟩
      refine ⟨hsum 0 (k + 2) (by omega), ?_⟩
      have heq : g k + (f 1 - f 0) = f 1 + f (k + 2) := by
        dsimp only [g]
        ring
      change g k + (f 1 - f 0) ∈ S
      rw [heq]
      exact hsum 1 (k + 2) (by omega)
    exact (Set.infinite_range_of_injective hg).mono hsub

lemma c27_exists_subset_mk_eq {α : Type} {κ : Cardinal} {X : Set α} (hX : κ ≤ Cardinal.mk ↑X) :
    ∃ Y ⊆ X, Cardinal.mk ↑Y = κ := by
  have hle' : Cardinal.mk (Quotient.out κ) ≤ Cardinal.mk ↑X := by
    rwa [Cardinal.mk_out]
  rcases (Cardinal.le_def _ _).mp hle' with ⟨f⟩
  let g : Quotient.out κ → α := fun t => (f t).1
  have hg : Function.Injective g := Subtype.val_injective.comp f.injective
  refine ⟨Set.range g, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (f t).2
  · rw [Cardinal.mk_range_eq g hg, Cardinal.mk_out]

lemma c27_exists_blue_clique_of_uniform_red_deg {α : Type} {κ μ : Cardinal}
    (hκ : Cardinal.aleph0 ≤ κ) (hμ : μ < κ) {X : Set α} (hX : κ ≤ Cardinal.mk ↑X)
    {R : α → α → Prop} (hRsym : ∀ x y, R x y → R y x)
    (hdeg : ∀ x ∈ X, Cardinal.mk ↑{y ∈ X | R x y} ≤ μ) :
    ∃ B ⊆ X, Cardinal.mk ↑B = κ ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y := by
  let 𝒮 : Set (Set α) := {B | B ⊆ X ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨s, hsc, hxs⟩
      exact (hc hsc).1 hxs
    · intro x hx y hy hxy
      rcases Set.mem_sUnion.mp hx with ⟨s₁, hs₁, hxs₁⟩
      rcases Set.mem_sUnion.mp hy with ⟨s₂, hs₂, hys₂⟩
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 x (h12 hxs₁) y hys₂ hxy
      · exact (hc hs₁).2 x hxs₁ y (h21 hys₂) hxy
  rcases zorn_subset 𝒮 hchain with ⟨B, hBmax⟩
  have hBsub : B ⊆ X := hBmax.prop.1
  have hBblue : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ R x y := hBmax.prop.2
  have hBge : κ ≤ Cardinal.mk ↑B := by
    by_contra hlt
    push Not at hlt
    let N : Set α := ⋃ x : ↑B, {y ∈ X | R x.1 y}
    have hNle : Cardinal.mk ↑N ≤ Cardinal.mk ↑B * μ := by
      calc Cardinal.mk ↑N
          ≤ Cardinal.sum (fun x : ↑B => Cardinal.mk ↑{y ∈ X | R x.1 y}) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : ↑B => μ) :=
            Cardinal.sum_le_sum _ _ (fun x => hdeg x.1 (hBsub x.2))
        _ = Cardinal.mk ↑B * μ := Cardinal.sum_const' ↑B μ
    have hNlt : Cardinal.mk ↑N < κ :=
      lt_of_le_of_lt hNle (Cardinal.mul_lt_of_lt hκ hlt hμ)
    have hBNlt : Cardinal.mk ↑(B ∪ N) < κ :=
      lt_of_le_of_lt (Cardinal.mk_union_le B N) (Cardinal.add_lt_of_lt hκ hlt hNlt)
    have hnsub : ¬ X ⊆ B ∪ N := by
      intro hsub
      exact not_lt_of_ge (le_trans hX (Cardinal.mk_le_mk_of_subset hsub)) hBNlt
    rcases Set.not_subset.mp hnsub with ⟨z, hzX, hzBN⟩
    have hzB : z ∉ B := fun h => hzBN (Or.inl h)
    have hzN : z ∉ N := fun h => hzBN (Or.inr h)
    have hBz : insert z B ∈ 𝒮 := by
      refine ⟨Set.insert_subset hzX hBsub, ?_⟩
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxB <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyB
      · exact (hxy rfl).elim
      · intro hR
        exact hzN (Set.mem_iUnion.mpr ⟨⟨y, hyB⟩, ⟨hzX, hRsym _ _ hR⟩⟩)
      · intro hR
        exact hzN (Set.mem_iUnion.mpr ⟨⟨x, hxB⟩, ⟨hzX, hR⟩⟩)
      · exact hBblue x hxB y hyB hxy
    have heq : B = insert z B := hBmax.eq_of_le hBz (Set.subset_insert z B)
    exact hzB (heq ▸ Set.mem_insert z B)
  obtain ⟨B', hB'sub, hB'card⟩ := c27_exists_subset_mk_eq hBge
  exact ⟨B', hB'sub.trans hBsub, hB'card, fun x hx y hy hxy => hBblue x (hB'sub hx) y (hB'sub hy) hxy⟩

open scoped Pointwise in
lemma c27_uniform_small_red_deg_closure {S : Set ℝ} {μ : Cardinal}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hμ : μ < Cardinal.continuum)
    (hdeg : ∀ x ∈ {x : ℝ | x ∉ S ∧ 2 * x ∉ S},
      Cardinal.mk ↑{y ∈ {x : ℝ | x ∉ S ∧ 2 * x ∉ S} | x + y ∈ S} ≤ μ) :
    ∃ A ⊆ Sᶜ, Cardinal.mk ↑A = Cardinal.continuum ∧ A + A ⊆ Sᶜ := by
  let X : Set ℝ := {x : ℝ | x ∉ S ∧ 2 * x ∉ S}
  have hX : Cardinal.mk ↑X = Cardinal.continuum := c26_compl_avoid_double_mk_continuum hS
  obtain ⟨A, hAX, hAcard, hAblue⟩ :=
    c27_exists_blue_clique_of_uniform_red_deg (le_of_lt Cardinal.aleph0_lt_continuum) hμ hX.ge
      (fun x y (h : x + y ∈ S) => by rwa [add_comm]) hdeg
  refine ⟨A, fun a ha => (hAX ha).1, hAcard, ?_⟩
  intro z hz
  rcases Set.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
  by_cases hab : a = b
  · subst hab
    show a + a ∉ S
    rw [show a + a = 2 * a by ring]
    exact (hAX ha).2
  · exact hAblue a ha b hb hab

lemma c27_mk_sdiff_eq_of_lt {α : Type} {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ)
    {W F : Set α} (hW : Cardinal.mk ↑W = κ) (hF : Cardinal.mk ↑F < κ) :
    Cardinal.mk ↑(W \ F) = κ := by
  apply le_antisymm
  · exact le_trans (Cardinal.mk_le_mk_of_subset Set.sdiff_subset) hW.le
  · by_contra hlt
    push Not at hlt
    have hsub : W ⊆ (W \ F) ∪ F := fun x hx =>
      (Classical.em (x ∈ F)).elim Or.inr (fun h => Or.inl ⟨hx, h⟩)
    have hle : κ ≤ Cardinal.mk ↑((W \ F) ∪ F) :=
      hW ▸ Cardinal.mk_le_mk_of_subset hsub
    have hlt' : Cardinal.mk ↑((W \ F) ∪ F) < κ :=
      lt_of_le_of_lt (Cardinal.mk_union_le (W \ F) F) (Cardinal.add_lt_of_lt hκ hlt hF)
    exact not_lt_of_ge hle hlt'

lemma c27_sum_lt_of_lt_cof {ι : Type} {κ : Cardinal}
    (hκ : Cardinal.aleph0 ≤ κ) (hι : Cardinal.mk ι < κ.ord.cof)
    {f : ι → Cardinal} (hf : ∀ i, f i < κ) :
    Cardinal.sum f < κ := by
  have hord : (⨆ i, (f i).ord) < κ.ord :=
    Ordinal.iSup_lt_of_lt_cof hι (fun i => Cardinal.ord_lt_ord.mpr (hf i))
  let μ : Cardinal := (⨆ i, (f i).ord).card
  have hμ : μ < κ := Cardinal.lt_ord.mp hord
  have hle_μ : ∀ i, f i ≤ μ := by
    intro i
    have h1 : (f i).ord ≤ ⨆ j, (f j).ord := Ordinal.le_iSup (fun j => (f j).ord) i
    simpa [Cardinal.card_ord] using Ordinal.card_le_card h1
  have hsum : Cardinal.sum f ≤ Cardinal.mk ι * μ := by
    calc Cardinal.sum f
        ≤ Cardinal.sum (fun _ : ι => μ) := Cardinal.sum_le_sum _ _ hle_μ
      _ = Cardinal.mk ι * μ := Cardinal.sum_const' ι μ
  have hι_lt_κ : Cardinal.mk ι < κ := lt_of_lt_of_le hι (Ordinal.cof_ord_le κ)
  exact lt_of_le_of_lt hsum (Cardinal.mul_lt_of_lt hκ hι_lt_κ hμ)

lemma c27_equiv_Iio_ordinal (o : Ordinal.{0}) :
    Nonempty (Quotient.out o.card ≃ ↑(Set.Iio o)) := by
  have hmk : Cardinal.mk (ULift.{1, 0} (Quotient.out o.card)) = Cardinal.mk ↑(Set.Iio o) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_out, Cardinal.mk_Iio_ordinal]
  rcases Cardinal.eq.mp hmk with ⟨e⟩
  exact ⟨Equiv.ulift.symm.trans e⟩

lemma c27_mk_iUnion_Iio_lt_of_lt_cof {α : Type} {κ : Cardinal} {o : Ordinal.{0}}
    (hκ : Cardinal.aleph0 ≤ κ) (ho : o.card < κ.ord.cof)
    (S : ↑(Set.Iio o) → Set α) (hS : ∀ x, Cardinal.mk ↑(S x) < κ) :
    Cardinal.mk ↑(⋃ x : ↑(Set.Iio o), S x) < κ := by
  rcases c27_equiv_Iio_ordinal o with ⟨e⟩
  have hEq : (⋃ x : ↑(Set.Iio o), S x) = ⋃ i : Quotient.out o.card, S (e i) := by
    ext a
    constructor
    · intro ha
      rcases Set.mem_iUnion.mp ha with ⟨x, hx⟩
      exact Set.mem_iUnion.mpr ⟨e.symm x, by simpa using hx⟩
    · intro ha
      rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨e i, hi⟩
  rw [hEq]
  have hle : Cardinal.mk ↑(⋃ i : Quotient.out o.card, S (e i)) ≤
      Cardinal.sum (fun i : Quotient.out o.card => Cardinal.mk ↑(S (e i))) :=
    Cardinal.mk_iUnion_le_sum_mk
  have hlt : Cardinal.sum (fun i : Quotient.out o.card => Cardinal.mk ↑(S (e i))) < κ :=
    c27_sum_lt_of_lt_cof hκ (by rwa [Cardinal.mk_out]) (fun i => hS (e i))
  exact lt_of_le_of_lt hle hlt

lemma c27_exists_Iio_bucket_ge {α : Type} {κ μ : Cardinal} {o : Ordinal.{0}}
    (hκ : Cardinal.aleph0 ≤ κ) (ho : o.card < κ) (hμ : μ < κ)
    {Y : Set α} (hY : κ ≤ Cardinal.mk ↑Y)
    (A : ↑(Set.Iio o) → Set α) (hcov : Y ⊆ ⋃ x : ↑(Set.Iio o), A x) :
    ∃ x : ↑(Set.Iio o), μ ≤ Cardinal.mk ↑(A x) := by
  by_contra hall
  push Not at hall
  rcases c27_equiv_Iio_ordinal o with ⟨e⟩
  have hcov' : Y ⊆ ⋃ i : Quotient.out o.card, A (e i) := by
    intro a ha
    rcases Set.mem_iUnion.mp (hcov ha) with ⟨x, hx⟩
    exact Set.mem_iUnion.mpr ⟨e.symm x, by simpa using hx⟩
  have hle : κ ≤ Cardinal.mk (Quotient.out o.card) * μ := by
    calc κ ≤ Cardinal.mk ↑Y := hY
      _ ≤ Cardinal.mk ↑(⋃ i : Quotient.out o.card, A (e i)) := Cardinal.mk_le_mk_of_subset hcov'
      _ ≤ Cardinal.sum (fun i : Quotient.out o.card => Cardinal.mk ↑(A (e i))) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : Quotient.out o.card => μ) :=
          Cardinal.sum_le_sum _ _ (fun i => (hall (e i)).le)
      _ = Cardinal.mk (Quotient.out o.card) * μ := Cardinal.sum_const' _ μ
  rw [Cardinal.mk_out] at hle
  exact not_lt_of_ge hle (Cardinal.mul_lt_of_lt hκ ho hμ)
