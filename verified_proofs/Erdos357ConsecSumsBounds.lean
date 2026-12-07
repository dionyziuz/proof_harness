import Mathlib

/-!
# Erdős Problem #357 Part (i) — Distinct Consecutive Sums in `{1, …, n}`: Erdős–Harzheim `n/2 + O(√n)` Bound, Multi-Length Interval Packing & Prefix-Sum Sidon Equivalence (Standalone Verified Library)

Standalone Mathlib-only formalization of **40 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 6 autonomous
cycles for **Erdős Problem #357 Part (i) (Erdős–Harzheim, 1986)**:

> Let $f(n)$ be the maximal $k$ such that there exist $1 \le a_1 < \dots < a_k \le n$ with all
> consecutive sums $\sum_{u \le i \le v} a_i$ distinct. Is $f(n) = o(n)$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Erdős–Harzheim / Hegyvári `n/2 + O(√n)` Upper Bound (`c3_consec_sums_le_half_add_sqrt`,
   `c3_multi_length_interval_packing`, `c3_toy_above_half_below_eleven_twentyfourths`):**
   Proves the classical `k ≤ n/2 + O(√n)` upper bound via dyadic multi-length interval packing and
   breaks below `n/2` (`11/24`) for sequences with `a_i > n/2`.
2. **Prefix-Sum Sidon Equivalence & AP-Run Obstructions (`c5_prefixSum_sidon_iff`,
   `c2_sidon_erdos_turan_ineq`, `c4_toy_ap_run_le_sqrt`, `c4_cast_fin_int_to_nat`).**
-/

set_option linter.unusedVariables false

def c1_prefixSum (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  (Finset.range m).sum a

lemma c1_prefixSum_succ (a : ℕ → ℕ) (m : ℕ) :
    c1_prefixSum a (m + 1) = c1_prefixSum a m + a m := by
  exact Finset.sum_range_succ a m

lemma c1_prefixSum_strictMono (a : ℕ → ℕ) (hpos : ∀ i, 0 < a i) :
    StrictMono (c1_prefixSum a) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [c1_prefixSum_succ]
  have hm := hpos m
  omega

lemma c1_prefixSum_mono (a : ℕ → ℕ) :
    Monotone (c1_prefixSum a) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [c1_prefixSum_succ]
  omega

lemma c1_prefixSum_add_sum_Ico (a : ℕ → ℕ) {u v : ℕ} (huv : u ≤ v) :
    c1_prefixSum a u + (Finset.Ico u v).sum a = c1_prefixSum a v := by
  exact Finset.sum_range_add_sum_Ico a huv

lemma c1_sum_Ico_eq_sub (a : ℕ → ℕ) {u v : ℕ} (huv : u ≤ v) :
    (Finset.Ico u v).sum a = c1_prefixSum a v - c1_prefixSum a u := by
  have h := c1_prefixSum_add_sum_Ico a huv
  omega

lemma c1_prefixSum_le_mul (a : ℕ → ℕ) (k n : ℕ) (hle : ∀ i < k, a i ≤ n) :
    c1_prefixSum a k ≤ k * n := by
  unfold c1_prefixSum
  calc
    (Finset.range k).sum a ≤ (Finset.range k).sum (fun _ => n) := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact hle i (Finset.mem_range.mp hi)
    _ = k * n := by
      simp [Finset.sum_const, smul_eq_mul]

lemma c3_strictMono_le_sub (k n : ℕ) (a : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hle : ∀ i < k, a i ≤ n) :
    ∀ i < k, a i + (k - 1 - i) ≤ n := by
  intro i hi
  induction h : k - 1 - i generalizing i with
  | zero =>
    have := hle i hi
    omega
  | succ d ih =>
    have hi1 : i + 1 < k := by omega
    have hlt : a i < a (i + 1) := hmono i (i + 1) (by omega) hi1
    have hstep := ih (i + 1) hi1 (by omega)
    omega

lemma c3_sum_strictMono_le (k n : ℕ) (a : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hle : ∀ i < k, a i ≤ n) :
    2 * (∑ i ∈ Finset.range k, a i) + k * (k - 1) ≤ 2 * (k * n) := by
  have hbound : ∀ i ∈ Finset.range k, a i + (k - 1 - i) ≤ n := by
    intro i hi
    exact c3_strictMono_le_sub k n a hmono hle i (Finset.mem_range.mp hi)
  have hsum : (∑ i ∈ Finset.range k, (a i + (k - 1 - i))) ≤ ∑ _i ∈ Finset.range k, n :=
    Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hrev : (∑ i ∈ Finset.range k, (k - 1 - i)) = ∑ i ∈ Finset.range k, i := by
    simpa using Finset.sum_range_reflect (fun i => i) k
  have htri : 2 * (∑ i ∈ Finset.range k, i) = k * (k - 1) := by
    have := Finset.sum_range_id_mul_two k
    omega
  omega

lemma c3_card_pairs_lt (k : ℕ) :
    ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 < p.2)).card * 2 =
      k * (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hcard :
        ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun p => p.1 < p.2)).card =
        ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 < p.2)).card + (k + 1) := by
      have hdisj :
          (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun p => p.1 < p.2) =
          ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 < p.2)) ∪
          (Finset.range (k + 1)).image (fun u => (u, k + 1)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, hv⟩, huv⟩
          by_cases hv' : v < k + 1
          · exact Or.inl ⟨⟨by omega, hv'⟩, huv⟩
          · refine Or.inr ⟨u, by omega, rfl, by omega⟩
        · rintro (⟨⟨hu, hv⟩, huv⟩ | ⟨u', hu', rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, huv⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hdisj, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective]
        · rw [Finset.card_range]
        · intro x y hxy
          exact (Prod.mk.inj hxy).1
      · rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
        simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
        rcases h2 with ⟨u', _, _, rfl⟩
        omega
    rw [hcard]
    nlinarith

lemma c4_distinct_consec_card_le_max (k M : ℕ) (a : ℕ → ℕ)
    (hpos : ∀ i < k, 0 < a i)
    (hmax : (∑ i ∈ Finset.range k, a i) ≤ M)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) →
      u₁ = u₂ ∧ v₁ = v₂) :
    k * (k + 1) ≤ 2 * M := by
  let P := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 < p.2)
  let f : ℕ × ℕ → ℕ := fun p => ∑ i ∈ Finset.Ico p.1 p.2, a i
  have hsub : P.image f ⊆ Finset.Icc 1 M := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨u, v⟩, hp, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨hu, hv⟩, huv⟩
    rw [Finset.mem_Icc]
    dsimp only [f]
    constructor
    · have hu_mem : u ∈ Finset.Ico u v := Finset.mem_Ico.mpr ⟨le_rfl, huv⟩
      have hle_sum : a u ≤ ∑ i ∈ Finset.Ico u v, a i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu_mem
      have hpos_u : 0 < a u := hpos u (by omega)
      omega
    · have hsub_ico : Finset.Ico u v ⊆ Finset.range k := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_range]
        omega
      have hle_k : (∑ i ∈ Finset.Ico u v, a i) ≤ ∑ i ∈ Finset.range k, a i :=
        Finset.sum_le_sum_of_subset hsub_ico
      omega
  have hinjOn : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hEq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    have hpair := hinj u₁ v₁ u₂ v₂ h1.2 (by omega) h2.2 (by omega) hEq
    exact Prod.ext hpair.1 hpair.2
  have hcard_le : P.card ≤ M := by
    calc
      P.card = (P.image f).card := (Finset.card_image_of_injOn hinjOn).symm
      _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
      _ = M := by simp
  have hP : P.card * 2 = k * (k + 1) := c3_card_pairs_lt k
  omega

lemma c4_distinct_consec_sum_le_threshold (k T : ℕ) (a : ℕ → ℕ)
    (hpos : ∀ i < k, 0 < a i)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) →
      u₁ = u₂ ∧ v₁ = v₂) :
    (((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
      (fun p => p.1 < p.2 ∧ (∑ i ∈ Finset.Ico p.1 p.2, a i) ≤ T)).card) ≤ T := by
  let P := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
    (fun p => p.1 < p.2 ∧ (∑ i ∈ Finset.Ico p.1 p.2, a i) ≤ T)
  let f : ℕ × ℕ → ℕ := fun p => ∑ i ∈ Finset.Ico p.1 p.2, a i
  have hsub : P.image f ⊆ Finset.Icc 1 T := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨⟨u, v⟩, hp, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨hu, hv⟩, huv, hleT⟩
    rw [Finset.mem_Icc]
    dsimp only [f]
    constructor
    · have hu_mem : u ∈ Finset.Ico u v := Finset.mem_Ico.mpr ⟨le_rfl, huv⟩
      have hle_sum : a u ≤ ∑ i ∈ Finset.Ico u v, a i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu_mem
      have hpos_u : 0 < a u := hpos u (by omega)
      omega
    · exact hleT
  have hinjOn : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hEq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    have hpair := hinj u₁ v₁ u₂ v₂ h1.2.1 (by omega) h2.2.1 (by omega) hEq
    exact Prod.ext hpair.1 hpair.2
  calc
    P.card = (P.image f).card := (Finset.card_image_of_injOn hinjOn).symm
    _ ≤ (Finset.Icc 1 T).card := Finset.card_le_card hsub
    _ = T := by simp

lemma c5_fin_Ico_ordConnected {k : ℕ} (u v : ℕ) :
    ((Finset.univ.filter (fun i : Fin k => u ≤ i.1 ∧ i.1 < v) : Finset (Fin k)) : Set (Fin k)).OrdConnected := by
  rw [Set.ordConnected_iff]
  intro x hx y hy _ z hz
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  rcases hz with ⟨hxz, hzy⟩
  have h1 : x.1 ≤ z.1 := hxz
  have h2 : z.1 ≤ y.1 := hzy
  omega

lemma c5_nat_cauchy_schwarz (N : ℕ) (c : ℕ → ℕ) :
    (∑ t ∈ Finset.range N, c t) ^ 2 ≤ N * (∑ t ∈ Finset.range N, (c t) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℤ)) (fun t => (c t : ℤ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hcast :
      ((∑ t ∈ Finset.range N, c t : ℕ) : ℤ) ^ 2 ≤
        (N : ℤ) * ((∑ t ∈ Finset.range N, (c t) ^ 2 : ℕ) : ℤ) := by
    simpa [Nat.cast_sum, Nat.cast_pow] using h
  exact_mod_cast hcast

lemma c6_card_sq_eq_card_add_two_pairs (A : Finset ℕ) :
    A.card ^ 2 = A.card + 2 * ((A ×ˢ A).filter (fun p => p.1 < p.2)).card := by
  have hpart :
      A ×ˢ A =
        ((A ×ˢ A).filter (fun p => p.1 = p.2)) ∪
        (((A ×ˢ A).filter (fun p => p.1 < p.2)) ∪
         ((A ×ˢ A).filter (fun p => p.2 < p.1))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_product, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨h, hlt⟩)
      · exact Or.inl ⟨h, heq⟩
      · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint ((A ×ˢ A).filter (fun p => p.1 = p.2))
      (((A ×ˢ A).filter (fun p => p.1 < p.2)) ∪ ((A ×ˢ A).filter (fun p => p.2 < p.1))) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_union] at h1 h2
    rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have hd2 : Disjoint ((A ×ˢ A).filter (fun p => p.1 < p.2))
      ((A ×ˢ A).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hdiag : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
    have heq : (A ×ˢ A).filter (fun p => p.1 = p.2) = A.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩
        exact ⟨x, hx, rfl, rfl⟩
      · rintro ⟨z, hz, rfl, rfl⟩
        exact ⟨⟨hz, hz⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective]
    intro x y hxy
    exact (Prod.mk.inj hxy).1
  have hswap : ((A ×ˢ A).filter (fun p => p.2 < p.1)).card =
      ((A ×ˢ A).filter (fun p => p.1 < p.2)).card := by
    have heq : (A ×ˢ A).filter (fun p => p.2 < p.1) =
        ((A ×ˢ A).filter (fun p => p.1 < p.2)).image Prod.swap := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hgt⟩
        exact ⟨y, x, ⟨⟨hy, hx⟩, hgt⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩
        exact ⟨⟨hb, ha⟩, hlt⟩
    rw [heq, Finset.card_image_of_injective]
    exact Prod.swap_injective
  calc
    A.card ^ 2 = (A ×ˢ A).card := by rw [Finset.card_product, sq]
    _ = (((A ×ˢ A).filter (fun p => p.1 = p.2)) ∪
        (((A ×ˢ A).filter (fun p => p.1 < p.2)) ∪
         ((A ×ˢ A).filter (fun p => p.2 < p.1)))).card := congrArg Finset.card hpart
    _ = ((A ×ˢ A).filter (fun p => p.1 = p.2)).card +
        (((A ×ˢ A).filter (fun p => p.1 < p.2)).card +
         ((A ×ˢ A).filter (fun p => p.2 < p.1)).card) := by
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    _ = A.card + 2 * ((A ×ˢ A).filter (fun p => p.1 < p.2)).card := by
        rw [hdiag, hswap]
        omega

lemma c6_two_mul_sum_Ico_sub (H : ℕ) :
    2 * (∑ d ∈ Finset.Ico 1 H, (H - d)) = H * (H - 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    cases H with
    | zero => simp
    | succ H =>
      have hsplit : Finset.Ico 1 (H + 2) = insert (H + 1) (Finset.Ico 1 (H + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hcongr : ∑ d ∈ Finset.Ico 1 (H + 1), (H + 2 - d) =
          (∑ d ∈ Finset.Ico 1 (H + 1), (H + 1 - d)) + H := by
        calc
          ∑ d ∈ Finset.Ico 1 (H + 1), (H + 2 - d)
              = ∑ d ∈ Finset.Ico 1 (H + 1), ((H + 1 - d) + 1) := by
                refine Finset.sum_congr rfl fun d hd => ?_
                rw [Finset.mem_Ico] at hd
                omega
          _ = (∑ d ∈ Finset.Ico 1 (H + 1), (H + 1 - d)) + ∑ _d ∈ Finset.Ico 1 (H + 1), 1 :=
                Finset.sum_add_distrib
          _ = (∑ d ∈ Finset.Ico 1 (H + 1), (H + 1 - d)) + H := by
                simp
      have h1 : H + 1 + 1 - (H + 1) = 1 := by omega
      have h2 : H + 1 + 1 - 1 = H + 1 := by omega
      have h3 : H + 1 - 1 = H := by omega
      rw [hcongr, h1, h2]
      rw [h3] at ih
      calc
        2 * (1 + ((∑ d ∈ Finset.Ico 1 (H + 1), (H + 1 - d)) + H))
            = 2 * (∑ d ∈ Finset.Ico 1 (H + 1), (H + 1 - d)) + 2 * H + 2 := by ring
        _ = (H + 1) * H + 2 * H + 2 := by rw [ih]
        _ = (H + 1 + 1) * (H + 1) := by ring

lemma c2_sidon_erdos_turan_ineq (S : Finset ℕ) (M H : ℕ)
    (hH : 1 ≤ H) (hS : ∀ x ∈ S, x ≤ M)
    (hsidon : ∀ x₁ y₁ x₂ y₂, x₁ ∈ S → y₁ ∈ S → x₂ ∈ S → y₂ ∈ S →
      x₁ < y₁ → x₂ < y₂ → y₁ - x₁ = y₂ - x₂ → x₁ = x₂ ∧ y₁ = y₂) :
    S.card ^ 2 * H ≤ (M + H) * (S.card + H - 1) := by
  let c : ℕ → ℕ := fun t => (S.filter (fun x => x ≤ t ∧ t < x + H)).card
  have hsum_c : ∑ t ∈ Finset.range (M + H), c t = S.card * H := by
    calc ∑ t ∈ Finset.range (M + H), c t
        = ∑ t ∈ Finset.range (M + H), ∑ x ∈ S, if x ≤ t ∧ t < x + H then 1 else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [c, Finset.card_filter]
      _ = ∑ x ∈ S, ∑ t ∈ Finset.range (M + H), if x ≤ t ∧ t < x + H then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ x ∈ S, H := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxM : x ≤ M := hS x hx
            have hfilt : (Finset.range (M + H)).filter (fun t => x ≤ t ∧ t < x + H) =
                Finset.Ico x (x + H) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
              omega
            rw [← Finset.card_filter, hfilt, Nat.card_Ico]
            omega
      _ = S.card * H := by
            simp only [Finset.sum_const, smul_eq_mul]
  have hsum_sq : ∑ t ∈ Finset.range (M + H), (c t) ^ 2 ≤ S.card * H + H * (H - 1) := by
    let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
    have hexpand : ∑ t ∈ Finset.range (M + H), (c t) ^ 2 =
        (∑ t ∈ Finset.range (M + H), c t) +
        2 * ∑ t ∈ Finset.range (M + H),
          (((S.filter (fun x => x ≤ t ∧ t < x + H)) ×ˢ
            (S.filter (fun x => x ≤ t ∧ t < x + H))).filter (fun p => p.1 < p.2)).card := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      exact c6_card_sq_eq_card_add_two_pairs (S.filter (fun x => x ≤ t ∧ t < x + H))
    rw [hexpand, hsum_c]
    have hpairs : ∑ t ∈ Finset.range (M + H),
          (((S.filter (fun x => x ≤ t ∧ t < x + H)) ×ˢ
            (S.filter (fun x => x ≤ t ∧ t < x + H))).filter (fun p => p.1 < p.2)).card =
        ∑ p ∈ P, (H - (p.2 - p.1)) := by
      calc ∑ t ∈ Finset.range (M + H),
            (((S.filter (fun x => x ≤ t ∧ t < x + H)) ×ˢ
              (S.filter (fun x => x ≤ t ∧ t < x + H))).filter (fun p => p.1 < p.2)).card
          = ∑ t ∈ Finset.range (M + H),
              ∑ p ∈ P, if p.2 ≤ t ∧ t < p.1 + H then 1 else 0 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← Finset.card_filter]
              congr 1
              ext ⟨x, y⟩
              simp only [P, Finset.mem_filter, Finset.mem_product]
              constructor
              · rintro ⟨⟨⟨hxS, hxt, hxH⟩, ⟨hyS, hyt, _⟩⟩, hxy⟩
                exact ⟨⟨⟨hxS, hyS⟩, hxy⟩, hyt, hxH⟩
              · rintro ⟨⟨⟨hxS, hyS⟩, hxy⟩, hyt, hxH⟩
                exact ⟨⟨⟨hxS, by omega, hxH⟩, ⟨hyS, hyt, by omega⟩⟩, hxy⟩
        _ = ∑ p ∈ P, ∑ t ∈ Finset.range (M + H), if p.2 ≤ t ∧ t < p.1 + H then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ p ∈ P, (H - (p.2 - p.1)) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hp1 : p.1 ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
              have hp1M : p.1 ≤ M := hS p.1 hp1
              have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
              have hfilt : (Finset.range (M + H)).filter (fun t => p.2 ≤ t ∧ t < p.1 + H) =
                  Finset.Ico p.2 (p.1 + H) := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
                omega
              rw [← Finset.card_filter, hfilt, Nat.card_Ico]
              omega
    rw [hpairs]
    have hle_ico : ∑ p ∈ P, (H - (p.2 - p.1)) ≤ ∑ d ∈ Finset.Ico 1 H, (H - d) := by
      let P' := P.filter (fun p => p.2 - p.1 < H)
      have hdrop : ∑ p ∈ P, (H - (p.2 - p.1)) = ∑ p ∈ P', (H - (p.2 - p.1)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hp' => ?_
        simp only [P', Finset.mem_filter, not_and, not_lt] at hp'
        have hge : H ≤ p.2 - p.1 := hp' hp
        omega
      rw [hdrop]
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P' : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [P', P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        have h := hsidon p₁.1 p₁.2 p₂.1 p₂.2 hp₁.1.1.1 hp₁.1.1.2 hp₂.1.1.1 hp₂.1.1.2
          hp₁.1.2 hp₂.1.2 heq
        exact Prod.ext h.1 h.2
      have hsub : P'.image (fun p => p.2 - p.1) ⊆ Finset.Ico 1 H := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
        simp only [P', P, Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.mem_Ico]
        omega
      calc ∑ p ∈ P', (H - (p.2 - p.1))
          = ∑ d ∈ P'.image (fun p => p.2 - p.1), (H - d) := by
              rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)]
        _ ≤ ∑ d ∈ Finset.Ico 1 H, (H - d) :=
              Finset.sum_le_sum_of_subset hsub
    have h2 : 2 * ∑ p ∈ P, (H - (p.2 - p.1)) ≤ H * (H - 1) := by
      calc 2 * ∑ p ∈ P, (H - (p.2 - p.1))
          ≤ 2 * ∑ d ∈ Finset.Ico 1 H, (H - d) := Nat.mul_le_mul_left 2 hle_ico
        _ = H * (H - 1) := c6_two_mul_sum_Ico_sub H
    omega
  have hcs := c5_nat_cauchy_schwarz (M + H) c
  rw [hsum_c] at hcs
  have hmul : (S.card * H) ^ 2 ≤ (M + H) * (S.card * H + H * (H - 1)) :=
    le_trans hcs (Nat.mul_le_mul_left (M + H) hsum_sq)
  have hfactor : S.card * H + H * (H - 1) = (S.card + H - 1) * H := by
    have : S.card + H - 1 = S.card + (H - 1) := by omega
    rw [this, Nat.add_mul, Nat.mul_comm H (H - 1)]
  rw [hfactor] at hmul
  have hsq : (S.card * H) ^ 2 = S.card ^ 2 * H * H := by ring
  rw [hsq, ← Nat.mul_assoc] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < H)

lemma c2_consec_sums_linear_bound (k n s : ℕ) (a : ℕ → ℕ)
    (hs : 1 ≤ s) (hpos : ∀ i, 0 < a i)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hle : ∀ i < k, a i ≤ n)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) →
      u₁ = u₂ ∧ v₁ = v₂) :
    (3 * s + 1) * k ≤ 2 * (s + 1) * n + 2 * s * (s + 1) := by
  cases k with
  | zero => simp
  | succ k' =>
    set k := k' + 1
    have hk_pos : 0 < k := Nat.succ_pos k'
    have hsm : StrictMono (c1_prefixSum a) := c1_prefixSum_strictMono a hpos
    let S := (Finset.range (k + 1)).image (c1_prefixSum a)
    have hcard : S.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_range]
    have hS : ∀ x ∈ S, x ≤ c1_prefixSum a k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact c1_prefixSum_mono a (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    have hsidon : ∀ x₁ y₁ x₂ y₂, x₁ ∈ S → y₁ ∈ S → x₂ ∈ S → y₂ ∈ S →
        x₁ < y₁ → x₂ < y₂ → y₁ - x₁ = y₂ - x₂ → x₁ = x₂ ∧ y₁ = y₂ := by
      intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hlt₁ hlt₂ heq
      rcases Finset.mem_image.mp hx₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hy₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨u₂, hu₂, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨v₂, hv₂, rfl⟩
      have huv₁ : u₁ < v₁ := hsm.lt_iff_lt.mp hlt₁
      have huv₂ : u₂ < v₂ := hsm.lt_iff_lt.mp hlt₂
      have hv₁' : v₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv₁)
      have hv₂' : v₂ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv₂)
      have hsum_eq : (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) := by
        rw [c1_sum_Ico_eq_sub a (le_of_lt huv₁), c1_sum_Ico_eq_sub a (le_of_lt huv₂)]
        exact heq
      have hpair := hinj u₁ v₁ u₂ v₂ huv₁ hv₁' huv₂ hv₂' hsum_eq
      exact ⟨congrArg (c1_prefixSum a) hpair.1, congrArg (c1_prefixSum a) hpair.2⟩
    have hH : 1 ≤ s * k := Nat.mul_pos hs hk_pos
    have het := c2_sidon_erdos_turan_ineq S (c1_prefixSum a k) (s * k) hH hS hsidon
    rw [hcard] at het
    have hP0 : c1_prefixSum a 0 = 0 := by
      have h0 := c1_prefixSum_le_mul a 0 0 (fun i hi => by omega)
      omega
    have hPk : c1_prefixSum a k = ∑ i ∈ Finset.range k, a i := by
      have hadd := c1_prefixSum_add_sum_Ico a (Nat.zero_le k)
      rw [hP0, zero_add, Nat.Ico_zero_eq_range] at hadd
      exact hadd.symm
    have hsum_le := c3_sum_strictMono_le k n a hmono hle
    rw [← hPk] at hsum_le
    have hsub : k + 1 + s * k - 1 = (s + 1) * k := by
      have : k + 1 + s * k - 1 = k + s * k := by omega
      rw [this]
      ring
    rw [hsub] at het
    have het2 : (k + 1) ^ 2 * s ≤ (c1_prefixSum a k + s * k) * (s + 1) := by
      have h1 : (k + 1) ^ 2 * s * k ≤ (c1_prefixSum a k + s * k) * (s + 1) * k := by
        calc (k + 1) ^ 2 * s * k
            = (k + 1) ^ 2 * (s * k) := by ring
          _ ≤ (c1_prefixSum a k + s * k) * ((s + 1) * k) := het
          _ = (c1_prefixSum a k + s * k) * (s + 1) * k := by ring
      exact Nat.le_of_mul_le_mul_right h1 hk_pos
    have hmul : (3 * s + 1) * k * k ≤ (2 * (s + 1) * n + 2 * s * (s + 1)) * k := by
      have hk1 : k * (k - 1) = k * k' := by simp [k]
      have hsum_le' : 2 * c1_prefixSum a k + k * k' ≤ 2 * (k * n) := by
        rw [← hk1]; exact hsum_le
      have hA : 2 * ((k + 1) ^ 2 * s) ≤ 2 * ((c1_prefixSum a k + s * k) * (s + 1)) :=
        Nat.mul_le_mul_left 2 het2
      have hB : (2 * c1_prefixSum a k + k * k') * (s + 1) ≤ (2 * (k * n)) * (s + 1) :=
        Nat.mul_le_mul_right (s + 1) hsum_le'
      have hC : 2 * ((k + 1) ^ 2 * s) + k * k' * (s + 1) ≤
          2 * (k * n) * (s + 1) + 2 * (s * k) * (s + 1) := by
        linarith
      have hD : (3 * s + 1) * k * k ≤ 2 * ((k + 1) ^ 2 * s) + k * k' * (s + 1) := by
        have hk_eq : k = k' + 1 := rfl
        nlinarith
      have hE : 2 * (k * n) * (s + 1) + 2 * (s * k) * (s + 1) =
          (2 * (s + 1) * n + 2 * s * (s + 1)) * k := by ring
      linarith
    exact Nat.le_of_mul_le_mul_right hmul hk_pos

lemma c2_pow_two_sum_eq_imp_eq {m : ℕ} (J₁ J₂ : Finset (Fin m))
    (h : ∑ i ∈ J₁, (2 : ℕ) ^ i.1 = ∑ i ∈ J₂, (2 : ℕ) ^ i.1) : J₁ = J₂ := by
  induction m with
  | zero =>
    ext i; exact i.elim0
  | succ m ih =>
    let split : Finset (Fin (m + 1)) → Finset (Fin m) :=
      fun J => Finset.univ.filter (fun i : Fin m => i.castSucc ∈ J)
    have hdecomp : ∀ J : Finset (Fin (m + 1)),
        ∑ i ∈ J, (2 : ℕ) ^ i.1 =
          (∑ i ∈ split J, (2 : ℕ) ^ i.1) + (if Fin.last m ∈ J then 2 ^ m else 0) := by
      intro J
      have h1 : J = (J.erase (Fin.last m)) ∪ (if Fin.last m ∈ J then {Fin.last m} else ∅) := by
        split_ifs with hmem
        · exact (Finset.insert_erase hmem).symm.trans (by simp)
        · simp [Finset.erase_eq_of_notMem hmem]
      conv_lhs => rw [h1]
      rw [Finset.sum_union (by split_ifs <;> simp)]
      congr 1
      · symm
        refine Finset.sum_nbij (fun j : Fin m => j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [split, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last j).ne, hj⟩
        · intro j₁ _ j₂ _ heq
          exact Fin.castSucc_injective m heq
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_erase] at hi
          have hlt : i.1 < m := by
            have hne : i.1 ≠ m := fun heq => hi.1 (Fin.ext heq)
            omega
          refine ⟨⟨i.1, hlt⟩, ?_, Fin.ext rfl⟩
          simp only [split, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          convert hi.2 using 1
          exact Fin.ext rfl
        · intro j _
          rfl
      · split_ifs <;> simp
    have hlt_pow : ∀ K : Finset (Fin m), ∑ i ∈ K, (2 : ℕ) ^ i.1 < 2 ^ m := by
      intro K
      have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range k, (2 : ℕ) ^ i + 1 = 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
      calc ∑ i ∈ K, (2 : ℕ) ^ i.1
          ≤ ∑ i : Fin m, (2 : ℕ) ^ i.1 :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ K)
        _ = ∑ i ∈ Finset.range m, (2 : ℕ) ^ i := by
            refine Finset.sum_nbij (fun i : Fin m => i.1) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_range.mpr i.2
            · intro i₁ _ i₂ _ heq; exact Fin.ext heq
            · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, by simp, rfl⟩
            · intro i _; rfl
        _ < 2 ^ m := by have := hgeom m; omega
    rw [hdecomp J₁, hdecomp J₂] at h
    have hlt1 := hlt_pow (split J₁)
    have hlt2 := hlt_pow (split J₂)
    have hlast_iff : Fin.last m ∈ J₁ ↔ Fin.last m ∈ J₂ := by
      by_cases h1 : Fin.last m ∈ J₁ <;> by_cases h2 : Fin.last m ∈ J₂ <;>
        simp only [h1, h2, ↓reduceIte, add_zero] at h ⊢ <;> constructor <;> intro _ <;> omega
    have hsplit_sum : ∑ i ∈ split J₁, (2 : ℕ) ^ i.1 = ∑ i ∈ split J₂, (2 : ℕ) ^ i.1 := by
      by_cases h1 : Fin.last m ∈ J₁
      · have h2 : Fin.last m ∈ J₂ := hlast_iff.mp h1
        simp only [h1, h2, ↓reduceIte] at h
        omega
      · have h2 : Fin.last m ∉ J₂ := fun h2 => h1 (hlast_iff.mpr h2)
        simp only [h1, h2, ↓reduceIte, add_zero] at h
        exact h
    have hsplit_eq : split J₁ = split J₂ := ih (split J₁) (split J₂) hsplit_sum
    ext i
    refine Fin.lastCases hlast_iff ?_ i
    intro j
    have := Finset.ext_iff.mp hsplit_eq j
    simp only [split, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this

lemma c3_consec_sums_le_half_add_sqrt (k n : ℕ) (a : ℕ → ℕ)
    (hpos : ∀ i < k, 0 < a i)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hle : ∀ i < k, a i ≤ n)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    k ≤ (n + 1) / 2 + Nat.sqrt n := by
  set m := n / 2
  have hge : ∀ i < k, i + 1 ≤ a i := by
    intro i hi
    induction i with
    | zero =>
      have := hpos 0 hi
      omega
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := hmono i (i + 1) (by omega) hi
      omega
  have htri : ∀ v ≤ k, v * (v + 1) ≤ 2 * (∑ i ∈ Finset.Ico 0 v, a i) := by
    intro v hv
    induction v with
    | zero => simp only [zero_mul, Finset.Ico_self, Finset.sum_empty, mul_zero, le_refl]
    | succ v ih =>
      have h1 := ih (by omega)
      have h2 := hge v (by omega)
      rw [Finset.sum_Ico_succ_top (Nat.zero_le v)]
      nlinarith
  set L := (Finset.Icc 1 k).filter (fun v => (∑ i ∈ Finset.Ico 0 v, a i) ≤ m)
  set H := (Finset.Icc 1 k).filter (fun v => ¬ ((∑ i ∈ Finset.Ico 0 v, a i) ≤ m))
  have hsplit : L.card + H.card = k := by
    have h1 : L.card + H.card = (Finset.Icc 1 k).card :=
      Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 k)
        (p := fun v => (∑ i ∈ Finset.Ico 0 v, a i) ≤ m)
    rw [Nat.card_Icc] at h1
    omega
  have hL_card : L.card ≤ Nat.sqrt n := by
    have hsub : L ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro v hv
      simp only [L, Finset.mem_filter, Finset.mem_Icc] at hv ⊢
      refine ⟨hv.1.1, Nat.le_sqrt.mpr ?_⟩
      have h1 := htri v hv.1.2
      have h2 : v * v ≤ v * (v + 1) := Nat.mul_le_mul_left v (Nat.le_succ v)
      omega
    have hle_c := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle_c
    omega
  have hH_ne : ∀ v ∈ H, ((Finset.range v).filter (fun u => m < ∑ i ∈ Finset.Ico u v, a i)).Nonempty := by
    intro v hv
    simp only [H, Finset.mem_filter, Finset.mem_Icc, not_le] at hv
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv.2⟩⟩
  let f : ℕ → ℕ := fun v =>
    if h : ((Finset.range v).filter (fun u => m < ∑ i ∈ Finset.Ico u v, a i)).Nonempty then
      ∑ i ∈ Finset.Ico (((Finset.range v).filter (fun u => m < ∑ i ∈ Finset.Ico u v, a i)).max' h) v, a i
    else 0
  have hH_card : H.card ≤ (n + 1) / 2 := by
    have hmaps : ∀ v ∈ H, f v ∈ Finset.Ioc m n := by
      intro v hvH
      have hne := hH_ne v hvH
      simp only [H, Finset.mem_filter, Finset.mem_Icc, not_le] at hvH
      set Sv := (Finset.range v).filter (fun u => m < ∑ i ∈ Finset.Ico u v, a i)
      set u := Sv.max' hne
      have hu_mem : u ∈ Sv := Finset.max'_mem Sv hne
      have hu_lt : u < v := Finset.mem_range.mp (Finset.mem_filter.mp hu_mem).1
      have hu_gt : m < ∑ i ∈ Finset.Ico u v, a i := (Finset.mem_filter.mp hu_mem).2
      have hu_le : (∑ i ∈ Finset.Ico u v, a i) ≤ n := by
        by_cases huv : u + 1 = v
        · have hEq : Finset.Ico u v = {u} := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_singleton]
            omega
          rw [hEq, Finset.sum_singleton]
          exact hle u (by omega)
        · have hu1_lt : u + 1 < v := by omega
          have hu1_not : u + 1 ∉ Sv := by
            intro hmem
            have := Finset.le_max' Sv (u + 1) hmem
            omega
          have hu1_sum : (∑ i ∈ Finset.Ico (u + 1) v, a i) ≤ m := by
            by_contra hle'
            have hgt : m < ∑ i ∈ Finset.Ico (u + 1) v, a i := lt_of_not_ge hle'
            exact hu1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu1_lt, hgt⟩)
          have hlast_le : a (v - 1) ≤ m := by
            by_contra hle'
            have hgt : m < a (v - 1) := lt_of_not_ge hle'
            have hmem : v - 1 ∈ Sv := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
              have hEq : Finset.Ico (v - 1) v = {v - 1} := by
                ext x
                simp only [Finset.mem_Ico, Finset.mem_singleton]
                omega
              rw [hEq, Finset.sum_singleton]
              exact hgt
            have := Finset.le_max' Sv (v - 1) hmem
            omega
          have hau_le : a u ≤ m := by
            have := hmono u (v - 1) (by omega) (by omega)
            omega
          have hdecomp : ∑ i ∈ Finset.Ico u v, a i = a u + ∑ i ∈ Finset.Ico (u + 1) v, a i :=
            Finset.sum_eq_sum_Ico_succ_bot hu_lt a
          omega
      have hf_eq : f v = ∑ i ∈ Finset.Ico u v, a i := by
        dsimp only [f]
        split_ifs with h
        · rfl
        · exact absurd hne h
      rw [hf_eq, Finset.mem_Ioc]
      exact ⟨hu_gt, hu_le⟩
    have hinj_on : Set.InjOn f (H : Set ℕ) := by
      intro v₁ hv₁ v₂ hv₂ hfeq
      have hne₁ := hH_ne v₁ hv₁
      have hne₂ := hH_ne v₂ hv₂
      have hv₁' : v₁ ∈ H := hv₁
      have hv₂' : v₂ ∈ H := hv₂
      simp only [H, Finset.mem_filter, Finset.mem_Icc, not_le] at hv₁' hv₂'
      set u₁ := ((Finset.range v₁).filter (fun u => m < ∑ i ∈ Finset.Ico u v₁, a i)).max' hne₁
      set u₂ := ((Finset.range v₂).filter (fun u => m < ∑ i ∈ Finset.Ico u v₂, a i)).max' hne₂
      have hf₁ : f v₁ = ∑ i ∈ Finset.Ico u₁ v₁, a i := by
        dsimp only [f]
        split_ifs
        rfl
      have hf₂ : f v₂ = ∑ i ∈ Finset.Ico u₂ v₂, a i := by
        dsimp only [f]
        split_ifs
        rfl
      rw [hf₁, hf₂] at hfeq
      have hu₁ : u₁ < v₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne₁)).1
      have hu₂ : u₂ < v₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne₂)).1
      exact (hinj u₁ v₁ u₂ v₂ hu₁ hv₁'.1.2 hu₂ hv₂'.1.2 hfeq).2
    have hle_c := Finset.card_le_card_of_injOn f hmaps hinj_on
    rw [Nat.card_Ioc] at hle_c
    omega
  omega

lemma c3_toy_above_half_below_eleven_twentyfourths (k n : ℕ) (a : ℕ → ℕ)
    (hgt : ∀ i < k, n / 2 < a i)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hle : ∀ i < k, a i ≤ n)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    24 * k ≤ 11 * n + 28 := by
  set A := (Finset.range k).image a
  set U := Finset.Ioc (n / 2) n
  set M := U \ A
  have hA_sub : A ⊆ U := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    exact Finset.mem_Ioc.mpr ⟨hgt i hi, hle i hi⟩
  have hA_card : A.card = k := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range k
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · exact absurd hij (ne_of_lt (hmono i j hlt hj))
      · exact absurd hij (ne_of_gt (hmono j i hgt' hi))
  have hM_add : k + M.card = (n + 1) / 2 := by
    have h1 : M.card + A.card = U.card := Finset.card_sdiff_add_card_eq_card hA_sub
    have hU : U.card = n - n / 2 := Nat.card_Ioc (n / 2) n
    omega
  set T := Finset.Icc (n / 4 + 1) ((n - 2) / 3)
  let S : ℕ → Finset ℕ := fun t => {2 * t, 2 * t + 1, 2 * t + 2, 3 * t + 1, 3 * t + 2}
  have hadj : ∀ i j, i < k → j < k → a j = a i + 1 → j = i + 1 := by
    intro i j hi hj hEq
    have hij : i < j := by
      by_contra hnot
      have hle' : j ≤ i := le_of_not_gt hnot
      rcases eq_or_lt_of_le hle' with rfl | hlt
      · omega
      · have := hmono j i hlt hi
        omega
    by_contra hne
    have h1 := hmono i (i + 1) (by omega) (by omega)
    have h2 := hmono (i + 1) j (by omega) hj
    omega
  have hhit : ∀ t ∈ T, 1 ≤ (M.filter (fun y => y ∈ S t)).card := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    by_contra h0
    have hemp : M.filter (fun y => y ∈ S t) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS_sub_A : S t ⊆ A := by
      intro y hy
      have hyU : y ∈ U := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_Ioc]
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
      by_contra hyA
      have hyM : y ∈ M := Finset.mem_sdiff.mpr ⟨hyU, hyA⟩
      have : y ∈ M.filter (fun y => y ∈ S t) := Finset.mem_filter.mpr ⟨hyM, hy⟩
      rw [hemp] at this
      exact Finset.notMem_empty y this
    have hmemA : ∀ y ∈ S t, ∃ i < k, a i = y := by
      intro y hy
      rcases Finset.mem_image.mp (hS_sub_A hy) with ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_range.mp hi, rfl⟩
    rcases hmemA (2 * t) (by simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or]) with ⟨i₀, hi₀, ha₀⟩
    rcases hmemA (2 * t + 1) (by simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) with ⟨i₁, hi₁, ha₁⟩
    rcases hmemA (2 * t + 2) (by simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) with ⟨i₂, hi₂, ha₂⟩
    rcases hmemA (3 * t + 1) (by simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) with ⟨j₀, hj₀, hb₀⟩
    rcases hmemA (3 * t + 2) (by simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) with ⟨j₁, hj₁, hb₁⟩
    have hi₁_eq : i₁ = i₀ + 1 := hadj i₀ i₁ hi₀ hi₁ (by omega)
    have hi₂_eq : i₂ = i₀ + 2 := by
      have := hadj i₁ i₂ hi₁ hi₂ (by omega)
      omega
    have hj₁_eq : j₁ = j₀ + 1 := hadj j₀ j₁ hj₀ hj₁ (by omega)
    have hsum3 : ∑ i ∈ Finset.Ico i₀ (i₀ + 3), a i = 6 * t + 3 := by
      have h1 : Finset.Ico i₀ (i₀ + 3) = {i₀, i₀ + 1, i₀ + 2} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
      rw [← hi₁_eq, ← hi₂_eq]
      omega
    have hsum2 : ∑ i ∈ Finset.Ico j₀ (j₀ + 2), a i = 6 * t + 3 := by
      have h1 : Finset.Ico j₀ (j₀ + 2) = {j₀, j₀ + 1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
      rw [← hj₁_eq]
      omega
    have hcol := hinj i₀ (i₀ + 3) j₀ (j₀ + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have hmult : ∀ y ∈ M, (T.filter (fun t => y ∈ S t)).card ≤ 2 := by
    intro y _hy
    by_cases hy_small : y ≤ 2 * ((n - 2) / 3) + 2
    · have hsub : T.filter (fun t => y ∈ S t) ⊆ {y / 2, y / 2 - 1} := by
        intro t ht
        simp only [T, Finset.mem_filter, Finset.mem_Icc, S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨⟨ht1, ht2⟩, rfl | rfl | rfl | rfl | rfl⟩ <;> omega
      calc (T.filter (fun t => y ∈ S t)).card
          ≤ ({y / 2, y / 2 - 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ ({y / 2 - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by rw [Finset.card_singleton]
    · have hsub : T.filter (fun t => y ∈ S t) ⊆ {(y - 1) / 3} := by
        intro t ht
        simp only [T, Finset.mem_filter, Finset.mem_Icc, S, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨⟨ht1, ht2⟩, rfl | rfl | rfl | rfl | rfl⟩ <;> omega
      calc (T.filter (fun t => y ∈ S t)).card
          ≤ ({(y - 1) / 3} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := by rw [Finset.card_singleton]; omega
  have hdc : T.card ≤ 2 * M.card := by
    calc T.card
        = ∑ _t ∈ T, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ t ∈ T, (M.filter (fun y => y ∈ S t)).card := Finset.sum_le_sum hhit
      _ = ∑ t ∈ T, ∑ y ∈ M, if y ∈ S t then 1 else 0 := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [Finset.card_filter]
      _ = ∑ y ∈ M, ∑ t ∈ T, if y ∈ S t then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ M, (T.filter (fun t => y ∈ S t)).card := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.card_filter]
      _ ≤ ∑ _y ∈ M, 2 := Finset.sum_le_sum hmult
      _ = 2 * M.card := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]
  have hT_card : T.card = (n - 2) / 3 + 1 - (n / 4 + 1) := Nat.card_Icc _ _
  omega

lemma c3_top_half_card_le (k n : ℕ) (a : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hle : ∀ i < k, a i ≤ n)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    24 * ((Finset.range k).filter (fun i => n / 2 < a i)).card ≤ 11 * n + 28 := by
  set H := (Finset.range k).filter (fun i => n / 2 < a i)
  by_cases hne : H.Nonempty
  · set p := H.min' hne
    have hp_mem : p ∈ H := Finset.min'_mem H hne
    have hp_lt : p < k := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
    have hp_gt : n / 2 < a p := (Finset.mem_filter.mp hp_mem).2
    have hH_eq : H = Finset.Ico p k := by
      ext i
      simp only [H, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · intro hi
        have himem : i ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hi.2⟩
        exact ⟨Finset.min'_le H i himem, hi.1⟩
      · intro ⟨hpi, hik⟩
        refine ⟨hik, ?_⟩
        rcases eq_or_lt_of_le hpi with rfl | hlt
        · exact hp_gt
        · have := hmono p i hlt hik
          omega
    rw [hH_eq, Nat.card_Ico]
    let b : ℕ → ℕ := fun i => a (p + i)
    have hb_gt : ∀ i < k - p, n / 2 < b i := by
      intro i hi
      dsimp only [b]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simpa only [add_zero] using hp_gt
      · have := hmono p (p + i) (by omega) (by omega)
        omega
    have hb_mono : ∀ i j, i < j → j < k - p → b i < b j := by
      intro i j hij hjk
      exact hmono (p + i) (p + j) (by omega) (by omega)
    have hb_le : ∀ i < k - p, b i ≤ n := by
      intro i hi
      exact hle (p + i) (by omega)
    have hb_inj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k - p → u₂ < v₂ → v₂ ≤ k - p →
        (∑ i ∈ Finset.Ico u₁ v₁, b i) = (∑ i ∈ Finset.Ico u₂ v₂, b i) → u₁ = u₂ ∧ v₁ = v₂ := by
      intro u₁ v₁ u₂ v₂ huv₁ hv₁ huv₂ hv₂ hsum
      have hshift : ∀ u v, (∑ i ∈ Finset.Ico u v, b i) = ∑ i ∈ Finset.Ico (p + u) (p + v), a i := by
        intro u v
        refine Finset.sum_nbij (fun i => p + i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi ⊢
          omega
        · intro i₁ _ i₂ _ h
          dsimp only at h
          omega
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Ico] at hj
          refine ⟨j - p, ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_Ico]
            omega
          · dsimp only
            omega
        · intro i _
          rfl
      rw [hshift u₁ v₁, hshift u₂ v₂] at hsum
      have hcol := hinj (p + u₁) (p + v₁) (p + u₂) (p + v₂) (by omega) (by omega) (by omega) (by omega) hsum
      omega
    exact c3_toy_above_half_below_eleven_twentyfourths (k - p) n b hb_gt hb_mono hb_le hb_inj
  · have hcard0 : H.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [hcard0]
    omega

lemma c3_dyadic_interval_card_le (k m : ℕ) (a : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    24 * ((Finset.range k).filter (fun i => m / 2 < a i ∧ a i ≤ m)).card ≤ 11 * m + 28 := by
  set H := (Finset.range k).filter (fun i => m / 2 < a i ∧ a i ≤ m)
  by_cases hne : H.Nonempty
  · set p := H.min' hne
    set q := H.max' hne
    have hp_mem : p ∈ H := Finset.min'_mem H hne
    have hq_mem : q ∈ H := Finset.max'_mem H hne
    have hpq : p ≤ q := Finset.min'_le H q hq_mem
    simp only [H, Finset.mem_filter, Finset.mem_range] at hp_mem hq_mem
    have hH_eq : H = Finset.Icc p q := by
      ext i
      simp only [H, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · intro hi
        have himem : i ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hi.2⟩
        exact ⟨Finset.min'_le H i himem, Finset.le_max' H i himem⟩
      · intro ⟨hpi, hiq⟩
        have hik : i < k := by omega
        refine ⟨hik, ?_, ?_⟩
        · rcases eq_or_lt_of_le hpi with rfl | hlt
          · exact hp_mem.2.1
          · have := hmono p i hlt hik
            omega
        · rcases eq_or_lt_of_le hiq with rfl | hlt
          · exact hq_mem.2.2
          · have := hmono i q hlt hq_mem.1
            omega
    rw [hH_eq, Nat.card_Icc]
    let b : ℕ → ℕ := fun i => a (p + i)
    have hb_gt : ∀ i < q + 1 - p, m / 2 < b i := by
      intro i hi
      dsimp only [b]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simpa only [add_zero] using hp_mem.2.1
      · have := hmono p (p + i) (by omega) (by omega)
        omega
    have hb_mono : ∀ i j, i < j → j < q + 1 - p → b i < b j := by
      intro i j hij hjk
      exact hmono (p + i) (p + j) (by omega) (by omega)
    have hb_le : ∀ i < q + 1 - p, b i ≤ m := by
      intro i hi
      dsimp only [b]
      rcases eq_or_lt_of_le (show p + i ≤ q by omega) with heq | hlt
      · rw [heq]
        exact hq_mem.2.2
      · have := hmono (p + i) q hlt hq_mem.1
        omega
    have hb_inj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ q + 1 - p → u₂ < v₂ → v₂ ≤ q + 1 - p →
        (∑ i ∈ Finset.Ico u₁ v₁, b i) = (∑ i ∈ Finset.Ico u₂ v₂, b i) → u₁ = u₂ ∧ v₁ = v₂ := by
      intro u₁ v₁ u₂ v₂ huv₁ hv₁ huv₂ hv₂ hsum
      have hshift : ∀ u v, (∑ i ∈ Finset.Ico u v, b i) = ∑ i ∈ Finset.Ico (p + u) (p + v), a i := by
        intro u v
        refine Finset.sum_nbij (fun i => p + i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi ⊢
          omega
        · intro i₁ _ i₂ _ h
          dsimp only at h
          omega
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Ico] at hj
          refine ⟨j - p, ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_Ico]
            omega
          · dsimp only
            omega
        · intro i _
          rfl
      rw [hshift u₁ v₁, hshift u₂ v₂] at hsum
      have hcol := hinj (p + u₁) (p + v₁) (p + u₂) (p + v₂) (by omega) (by omega) (by omega) (by omega) hsum
      omega
    exact c3_toy_above_half_below_eleven_twentyfourths (q + 1 - p) m b hb_gt hb_mono hb_le hb_inj
  · have hcard0 : H.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [hcard0]
    omega

lemma c3_five_tuple_missing_bound (k Tlo Thi : ℕ) (a : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    (Finset.Icc Tlo Thi).card ≤
      2 * ((Finset.Icc (2 * Tlo) (2 * Thi + 2)) \ (Finset.range k).image a).card
      + ((Finset.Icc (3 * Tlo + 1) (3 * Thi + 2)) \ (Finset.range k).image a).card := by
  set A := (Finset.range k).image a
  set T := Finset.Icc Tlo Thi
  set M₂ := Finset.Icc (2 * Tlo) (2 * Thi + 2) \ A
  set M₃ := Finset.Icc (3 * Tlo + 1) (3 * Thi + 2) \ A
  let S₂ : ℕ → Finset ℕ := fun t => {2 * t, 2 * t + 1, 2 * t + 2}
  let S₃ : ℕ → Finset ℕ := fun t => {3 * t + 1, 3 * t + 2}
  have hadj : ∀ i j, i < k → j < k → a j = a i + 1 → j = i + 1 := by
    intro i j hi hj hEq
    have hij : i < j := by
      by_contra hnot
      have hle' : j ≤ i := le_of_not_gt hnot
      rcases eq_or_lt_of_le hle' with rfl | hlt
      · omega
      · have := hmono j i hlt hi
        omega
    by_contra hne
    have h1 := hmono i (i + 1) (by omega) (by omega)
    have h2 := hmono (i + 1) j (by omega) hj
    omega
  have hhit : ∀ t ∈ T,
      1 ≤ (M₂.filter (fun y => y ∈ S₂ t)).card + (M₃.filter (fun y => y ∈ S₃ t)).card := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    by_contra h0
    have hemp₂ : M₂.filter (fun y => y ∈ S₂ t) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hemp₃ : M₃.filter (fun y => y ∈ S₃ t) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS₂_sub : S₂ t ⊆ A := by
      intro y hy
      have hyI : y ∈ Finset.Icc (2 * Tlo) (2 * Thi + 2) := by
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_Icc]
        rcases hy with rfl | rfl | rfl <;> omega
      by_contra hyA
      have hyM : y ∈ M₂ := Finset.mem_sdiff.mpr ⟨hyI, hyA⟩
      have : y ∈ M₂.filter (fun y => y ∈ S₂ t) := Finset.mem_filter.mpr ⟨hyM, hy⟩
      rw [hemp₂] at this
      exact Finset.notMem_empty y this
    have hS₃_sub : S₃ t ⊆ A := by
      intro y hy
      have hyI : y ∈ Finset.Icc (3 * Tlo + 1) (3 * Thi + 2) := by
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_Icc]
        rcases hy with rfl | rfl <;> omega
      by_contra hyA
      have hyM : y ∈ M₃ := Finset.mem_sdiff.mpr ⟨hyI, hyA⟩
      have : y ∈ M₃.filter (fun y => y ∈ S₃ t) := Finset.mem_filter.mpr ⟨hyM, hy⟩
      rw [hemp₃] at this
      exact Finset.notMem_empty y this
    have hmemA : ∀ y ∈ A, ∃ i < k, a i = y := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_range.mp hi, rfl⟩
    rcases hmemA (2 * t) (hS₂_sub (by simp only [S₂, Finset.mem_insert, Finset.mem_singleton, true_or])) with ⟨i₀, hi₀, ha₀⟩
    rcases hmemA (2 * t + 1) (hS₂_sub (by simp only [S₂, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])) with ⟨i₁, hi₁, ha₁⟩
    rcases hmemA (2 * t + 2) (hS₂_sub (by simp only [S₂, Finset.mem_insert, Finset.mem_singleton, or_true])) with ⟨i₂, hi₂, ha₂⟩
    rcases hmemA (3 * t + 1) (hS₃_sub (by simp only [S₃, Finset.mem_insert, Finset.mem_singleton, true_or])) with ⟨j₀, hj₀, hb₀⟩
    rcases hmemA (3 * t + 2) (hS₃_sub (by simp only [S₃, Finset.mem_insert, Finset.mem_singleton, or_true])) with ⟨j₁, hj₁, hb₁⟩
    have hi₁_eq : i₁ = i₀ + 1 := hadj i₀ i₁ hi₀ hi₁ (by omega)
    have hi₂_eq : i₂ = i₀ + 2 := by
      have := hadj i₁ i₂ hi₁ hi₂ (by omega)
      omega
    have hj₁_eq : j₁ = j₀ + 1 := hadj j₀ j₁ hj₀ hj₁ (by omega)
    have hsum3 : ∑ i ∈ Finset.Ico i₀ (i₀ + 3), a i = 6 * t + 3 := by
      have h1 : Finset.Ico i₀ (i₀ + 3) = {i₀, i₀ + 1, i₀ + 2} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
      rw [← hi₁_eq, ← hi₂_eq]
      omega
    have hsum2 : ∑ i ∈ Finset.Ico j₀ (j₀ + 2), a i = 6 * t + 3 := by
      have h1 : Finset.Ico j₀ (j₀ + 2) = {j₀, j₀ + 1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
      rw [← hj₁_eq]
      omega
    have hcol := hinj i₀ (i₀ + 3) j₀ (j₀ + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have hmult₂ : ∀ y ∈ M₂, (T.filter (fun t => y ∈ S₂ t)).card ≤ 2 := by
    intro y _hy
    have hsub : T.filter (fun t => y ∈ S₂ t) ⊆ {y / 2, y / 2 - 1} := by
      intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_Icc, S₂, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with ⟨_, rfl | rfl | rfl⟩ <;> omega
    calc (T.filter (fun t => y ∈ S₂ t)).card
        ≤ ({y / 2, y / 2 - 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ ({y / 2 - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_singleton]
  have hmult₃ : ∀ y ∈ M₃, (T.filter (fun t => y ∈ S₃ t)).card ≤ 1 := by
    intro y _hy
    have hsub : T.filter (fun t => y ∈ S₃ t) ⊆ {(y - 1) / 3} := by
      intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_Icc, S₃, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with ⟨_, rfl | rfl⟩ <;> omega
    calc (T.filter (fun t => y ∈ S₃ t)).card
        ≤ ({(y - 1) / 3} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
  have hdc₂ : ∑ t ∈ T, (M₂.filter (fun y => y ∈ S₂ t)).card ≤ 2 * M₂.card := by
    calc ∑ t ∈ T, (M₂.filter (fun y => y ∈ S₂ t)).card
        = ∑ t ∈ T, ∑ y ∈ M₂, if y ∈ S₂ t then 1 else 0 :=
          Finset.sum_congr rfl (fun t _ => Finset.card_filter _ _)
      _ = ∑ y ∈ M₂, ∑ t ∈ T, if y ∈ S₂ t then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ M₂, (T.filter (fun t => y ∈ S₂ t)).card :=
          Finset.sum_congr rfl (fun y _ => (Finset.card_filter _ _).symm)
      _ ≤ ∑ _y ∈ M₂, 2 := Finset.sum_le_sum hmult₂
      _ = 2 * M₂.card := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdc₃ : ∑ t ∈ T, (M₃.filter (fun y => y ∈ S₃ t)).card ≤ M₃.card := by
    calc ∑ t ∈ T, (M₃.filter (fun y => y ∈ S₃ t)).card
        = ∑ t ∈ T, ∑ y ∈ M₃, if y ∈ S₃ t then 1 else 0 :=
          Finset.sum_congr rfl (fun t _ => Finset.card_filter _ _)
      _ = ∑ y ∈ M₃, ∑ t ∈ T, if y ∈ S₃ t then 1 else 0 := Finset.sum_comm
      _ = ∑ y ∈ M₃, (T.filter (fun t => y ∈ S₃ t)).card :=
          Finset.sum_congr rfl (fun y _ => (Finset.card_filter _ _).symm)
      _ ≤ ∑ _y ∈ M₃, 1 := Finset.sum_le_sum hmult₃
      _ = M₃.card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
  calc T.card
      = ∑ _t ∈ T, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ t ∈ T, ((M₂.filter (fun y => y ∈ S₂ t)).card + (M₃.filter (fun y => y ∈ S₃ t)).card) :=
        Finset.sum_le_sum hhit
    _ = (∑ t ∈ T, (M₂.filter (fun y => y ∈ S₂ t)).card) +
        (∑ t ∈ T, (M₃.filter (fun y => y ∈ S₃ t)).card) := Finset.sum_add_distrib
    _ ≤ 2 * M₂.card + M₃.card := Nat.add_le_add hdc₂ hdc₃

lemma c3_sum_length_L_steps_eq (k L : ℕ) (a : ℕ → ℕ)
    (hL : L ≤ k)
    (hmono : ∀ i j, i < j → j < k → a i ≤ a j) :
    (∑ i ∈ Finset.range (k - L),
      ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j)))
      + (∑ j ∈ Finset.range L, a j)
      = ∑ j ∈ Finset.range L, a ((k - L) + j) := by
  by_cases hL0 : L = 0
  · subst hL0
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, tsub_self, Finset.sum_const_zero,
      Finset.range_zero]
  · have hstep : ∀ i ∈ Finset.range (k - L),
        ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j)) + a i = a (i + L) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : (∑ j ∈ Finset.Ico i (i + L), a j) + a (i + L) = ∑ j ∈ Finset.Ico i (i + 1 + L), a j := by
        have hEq : i + 1 + L = (i + L) + 1 := by omega
        rw [hEq, Finset.sum_Ico_succ_top (by omega)]
      have h2 : ∑ j ∈ Finset.Ico i (i + 1 + L), a j = a i + ∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) a
      have h3 : a i ≤ a (i + L) := hmono i (i + L) (by omega) (by omega)
      omega
    have hsum_eq :
        (∑ i ∈ Finset.range (k - L),
          ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j)))
        + (∑ i ∈ Finset.range (k - L), a i)
        = ∑ i ∈ Finset.range (k - L), a (i + L) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hstep
    have hsplit1 : ∑ j ∈ Finset.range k, a j =
        (∑ j ∈ Finset.range L, a j) + ∑ i ∈ Finset.range (k - L), a (i + L) := by
      have hk : k = L + (k - L) := by omega
      conv_lhs => rw [hk]
      rw [Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [add_comm]
    have hsplit2 : ∑ j ∈ Finset.range k, a j =
        (∑ i ∈ Finset.range (k - L), a i) + ∑ i ∈ Finset.range L, a ((k - L) + i) := by
      have hk : k = (k - L) + L := by omega
      conv_lhs => rw [hk]
      rw [Finset.sum_range_add]
    omega

lemma c3_sum_length_L_steps_le (k n L : ℕ) (a : ℕ → ℕ)
    (hL : L ≤ k)
    (hmono : ∀ i j, i < j → j < k → a i ≤ a j)
    (hle : ∀ i < k, a i ≤ n) :
    (∑ i ∈ Finset.range (k - L),
      ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j))) ≤ L * n := by
  by_cases hL0 : L = 0
  · subst hL0
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, tsub_self, Finset.sum_const_zero,
      zero_mul, le_refl]
  · have hstep : ∀ i ∈ Finset.range (k - L),
        ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j)) + a i = a (i + L) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : (∑ j ∈ Finset.Ico i (i + L), a j) + a (i + L) = ∑ j ∈ Finset.Ico i (i + 1 + L), a j := by
        have hEq : i + 1 + L = (i + L) + 1 := by omega
        rw [hEq, Finset.sum_Ico_succ_top (by omega)]
      have h2 : ∑ j ∈ Finset.Ico i (i + 1 + L), a j = a i + ∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) a
      have h3 : a i ≤ a (i + L) := hmono i (i + L) (by omega) (by omega)
      omega
    have hsum_eq :
        (∑ i ∈ Finset.range (k - L),
          ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j)))
        + (∑ i ∈ Finset.range (k - L), a i)
        = ∑ i ∈ Finset.range (k - L), a (i + L) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hstep
    have hsplit1 : ∑ j ∈ Finset.range k, a j =
        (∑ j ∈ Finset.range L, a j) + ∑ i ∈ Finset.range (k - L), a (i + L) := by
      have hk : k = L + (k - L) := by omega
      conv_lhs => rw [hk]
      rw [Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [add_comm]
    have hsplit2 : ∑ j ∈ Finset.range k, a j =
        (∑ i ∈ Finset.range (k - L), a i) + ∑ i ∈ Finset.range L, a ((k - L) + i) := by
      have hk : k = (k - L) + L := by omega
      conv_lhs => rw [hk]
      rw [Finset.sum_range_add]
    have htop : (∑ i ∈ Finset.range L, a ((k - L) + i)) ≤ L * n := by
      calc ∑ i ∈ Finset.range L, a ((k - L) + i)
          ≤ ∑ _i ∈ Finset.range L, n := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            rw [Finset.mem_range] at hi
            exact hle ((k - L) + i) (by omega)
        _ = L * n := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

lemma c3_card_large_length_L_steps_le (k n L M : ℕ) (a : ℕ → ℕ)
    (hL : L ≤ k)
    (hmono : ∀ i j, i < j → j < k → a i ≤ a j)
    (hle : ∀ i < k, a i ≤ n) :
    ((Finset.range (k - L)).filter (fun i =>
      M < (∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j))).card
      * (M + 1) ≤ L * n := by
  set G := (Finset.range (k - L)).filter (fun i =>
    M < (∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j))
  have hsub : G ⊆ Finset.range (k - L) := Finset.filter_subset _ _
  have hstep : ∀ i ∈ G, M + 1 ≤
      (∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j) := by
    intro i hi
    have hgt := (Finset.mem_filter.mp hi).2
    omega
  calc G.card * (M + 1)
      = ∑ _i ∈ G, (M + 1) := by simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ G, ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j)) :=
        Finset.sum_le_sum hstep
    _ ≤ ∑ i ∈ Finset.range (k - L),
          ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ L * n := c3_sum_length_L_steps_le k n L a hL hmono hle

lemma c3_exists_small_length_L_step (k n L : ℕ) (a : ℕ → ℕ)
    (hL : L < k)
    (hmono : ∀ i j, i < j → j < k → a i ≤ a j)
    (hle : ∀ i < k, a i ≤ n) :
    ∃ i < k - L,
      (k - L) * ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j))
        ≤ L * n := by
  by_contra hall
  simp only [not_exists, not_and, not_le] at hall
  have hsum_gt :
      (k - L) * (L * n) <
      (k - L) * (∑ i ∈ Finset.range (k - L),
        ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j))) := by
    rw [Finset.mul_sum]
    have hne : (Finset.range (k - L)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    calc (k - L) * (L * n)
        = ∑ _i ∈ Finset.range (k - L), (L * n) := by
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ < ∑ i ∈ Finset.range (k - L),
            (k - L) * ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j)) := by
          refine Finset.sum_lt_sum_of_nonempty hne (fun i hi => ?_)
          exact hall i (Finset.mem_range.mp hi)
  have hbound := c3_sum_length_L_steps_le k n L a (by omega) hmono hle
  have hmul_le :
      (k - L) * (∑ i ∈ Finset.range (k - L),
        ((∑ j ∈ Finset.Ico (i + 1) (i + 1 + L), a j) - (∑ j ∈ Finset.Ico i (i + L), a j)))
      ≤ (k - L) * (L * n) := Nat.mul_le_mul_left (k - L) hbound
  omega

lemma c3_multi_length_interval_packing (k X Y : ℕ) (a : ℕ → ℕ) (F : Finset ℕ)
    (hF : ∀ L ∈ F, 1 ≤ L)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    (∑ L ∈ F, (((Finset.range k).filter (fun i => X / L < a i ∧ a i ≤ Y / L)).card - (L - 1)))
      ≤ Y - X := by
  let idx : ℕ → Finset ℕ := fun L =>
    (Finset.range k).filter (fun i => X / L < a i ∧ a i ≤ Y / L)
  let good : ℕ → Finset ℕ := fun L =>
    if h : (idx L).Nonempty then
      Finset.Ico ((idx L).min' h) ((idx L).max' h + 2 - L)
    else ∅
  have hmono_le : ∀ i j, i ≤ j → j < k → a i ≤ a j := by
    intro i j hij hjk
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (hmono i j hlt hjk)
  have hidx_eq : ∀ L (h : (idx L).Nonempty),
      idx L = Finset.Icc ((idx L).min' h) ((idx L).max' h) := by
    intro L h
    set p := (idx L).min' h
    set q := (idx L).max' h
    have hp_mem : p ∈ idx L := Finset.min'_mem (idx L) h
    have hq_mem : q ∈ idx L := Finset.max'_mem (idx L) h
    simp only [idx, Finset.mem_filter, Finset.mem_range] at hp_mem hq_mem
    ext j
    simp only [idx, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · intro hj
      have hj_mem : j ∈ idx L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, hj.2⟩
      exact ⟨Finset.min'_le (idx L) j hj_mem, Finset.le_max' (idx L) j hj_mem⟩
    · intro ⟨hpj, hjq⟩
      have hjk : j < k := by omega
      have h1 : a p ≤ a j := hmono_le p j hpj hjk
      have h2 : a j ≤ a q := hmono_le j q hjq hq_mem.1
      exact ⟨hjk, by omega, by omega⟩
  have hgood_card : ∀ L ∈ F, (good L).card = (idx L).card - (L - 1) := by
    intro L hLF
    have hL1 : 1 ≤ L := hF L hLF
    by_cases h : (idx L).Nonempty
    · have hgood_def : good L = Finset.Ico ((idx L).min' h) ((idx L).max' h + 2 - L) := by
        dsimp only [good]
        split_ifs
        rfl
      have hcard_idx : (idx L).card = (idx L).max' h + 1 - (idx L).min' h := by
        rw [congrArg Finset.card (hidx_eq L h), Nat.card_Icc]
      rw [hgood_def, Nat.card_Ico, hcard_idx]
      have hpq : (idx L).min' h ≤ (idx L).max' h :=
        Finset.min'_le (idx L) ((idx L).max' h) (Finset.max'_mem (idx L) h)
      omega
    · have hgood_def : good L = ∅ := by
        dsimp only [good]
        split_ifs
        rfl
      have hcard0 : (idx L).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
      rw [hgood_def, Finset.card_empty, hcard0]
      omega
  set P := F.sigma good
  let g : (Σ _ : ℕ, ℕ) → ℕ := fun x => ∑ j ∈ Finset.Ico x.2 (x.2 + x.1), a j
  have hmaps : ∀ x ∈ P, g x ∈ Finset.Ioc X Y := by
    intro x hx
    rcases x with ⟨L, i⟩
    simp only [P, Finset.mem_sigma] at hx
    rcases hx with ⟨hLF, hi⟩
    have hL1 : 1 ≤ L := hF L hLF
    have hne : (idx L).Nonempty := by
      by_contra hnot
      have hgood_empty : good L = ∅ := by
        dsimp only [good]
        split_ifs
        rfl
      rw [hgood_empty] at hi
      exact Finset.notMem_empty i hi
    have hgood_def : good L = Finset.Ico ((idx L).min' hne) ((idx L).max' hne + 2 - L) := by
      dsimp only [good]
      split_ifs
      rfl
    rw [hgood_def, Finset.mem_Ico] at hi
    set p := (idx L).min' hne
    set q := (idx L).max' hne
    have hp_mem : p ∈ idx L := Finset.min'_mem (idx L) hne
    have hq_mem : q ∈ idx L := Finset.max'_mem (idx L) hne
    simp only [idx, Finset.mem_filter, Finset.mem_range] at hp_mem hq_mem
    have hiL_le : i + L ≤ q + 1 := by omega
    have hlo : L * a i ≤ ∑ j ∈ Finset.Ico i (i + L), a j := by
      calc L * a i
          = ∑ _j ∈ Finset.Ico i (i + L), a i := by
            simp only [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Ico i (i + L), a j := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rw [Finset.mem_Ico] at hj
            exact hmono_le i j hj.1 (by omega)
    have hhi : (∑ j ∈ Finset.Ico i (i + L), a j) ≤ L * a (i + L - 1) := by
      calc ∑ j ∈ Finset.Ico i (i + L), a j
          ≤ ∑ _j ∈ Finset.Ico i (i + L), a (i + L - 1) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rw [Finset.mem_Ico] at hj
            exact hmono_le j (i + L - 1) (by omega) (by omega)
        _ = L * a (i + L - 1) := by
            simp only [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, smul_eq_mul]
    have hai_gt : X / L < a i := by
      have := hmono_le p i hi.1 (by omega)
      omega
    have ha_end_le : a (i + L - 1) ≤ Y / L := by
      have := hmono_le (i + L - 1) q (by omega) hq_mem.1
      omega
    have hX_lt : X < L * a i := by
      have hdiv : L * (X / L) + X % L = X := Nat.div_add_mod X L
      have hmod : X % L < L := Nat.mod_lt X (by omega)
      have hmul : L * (X / L + 1) ≤ L * a i := Nat.mul_le_mul_left L (by omega)
      nlinarith
    have hY_ge : L * a (i + L - 1) ≤ Y := by
      calc L * a (i + L - 1) ≤ L * (Y / L) := Nat.mul_le_mul_left L ha_end_le
        _ ≤ Y := Nat.mul_div_le Y L
    dsimp only [g]
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hinj_on : Set.InjOn g (P : Set (Σ _ : ℕ, ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ hgeq
    rcases x₁ with ⟨L₁, i₁⟩
    rcases x₂ with ⟨L₂, i₂⟩
    have hx₁' : (⟨L₁, i₁⟩ : Σ _ : ℕ, ℕ) ∈ P := hx₁
    have hx₂' : (⟨L₂, i₂⟩ : Σ _ : ℕ, ℕ) ∈ P := hx₂
    simp only [P, Finset.mem_sigma] at hx₁' hx₂'
    have hL₁ : 1 ≤ L₁ := hF L₁ hx₁'.1
    have hL₂ : 1 ≤ L₂ := hF L₂ hx₂'.1
    have hbd : ∀ L i, i ∈ good L → 1 ≤ L → i + L ≤ k := by
      intro L i hi hL
      have hne : (idx L).Nonempty := by
        by_contra hnot
        have hgood_empty : good L = ∅ := by
          dsimp only [good]
          split_ifs
          rfl
        rw [hgood_empty] at hi
        exact Finset.notMem_empty i hi
      have hgood_def : good L = Finset.Ico ((idx L).min' hne) ((idx L).max' hne + 2 - L) := by
        dsimp only [good]
        split_ifs
        rfl
      rw [hgood_def, Finset.mem_Ico] at hi
      have hq : (idx L).max' hne < k :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (idx L) hne)).1
      omega
    have h1 := hbd L₁ i₁ hx₁'.2 hL₁
    have h2 := hbd L₂ i₂ hx₂'.2 hL₂
    have heq := hinj i₁ (i₁ + L₁) i₂ (i₂ + L₂) (by omega) h1 (by omega) h2 hgeq
    have hL_eq : L₁ = L₂ := by omega
    have hi_eq : i₁ = i₂ := heq.1
    subst hL_eq
    subst hi_eq
    rfl
  have hcard_le : P.card ≤ (Finset.Ioc X Y).card :=
    Finset.card_le_card_of_injOn g hmaps hinj_on
  rw [Finset.card_sigma, Nat.card_Ioc] at hcard_le
  have hsum_eq : ∑ L ∈ F, (good L).card = ∑ L ∈ F, ((idx L).card - (L - 1)) :=
    Finset.sum_congr rfl hgood_card
  change ∑ L ∈ F, ((idx L).card - (L - 1)) ≤ Y - X
  rw [← hsum_eq]
  exact hcard_le

lemma c3_length_L_sums_disjoint (k L₁ L₂ : ℕ) (a : ℕ → ℕ)
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hne : L₁ ≠ L₂)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    Disjoint
      ((Finset.range (k + 1 - L₁)).image (fun i => ∑ j ∈ Finset.Ico i (i + L₁), a j))
      ((Finset.range (k + 1 - L₂)).image (fun i => ∑ j ∈ Finset.Ico i (i + L₂), a j)) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rcases Finset.mem_image.mp hy₁ with ⟨i₁, hi₁, rfl⟩
  rcases Finset.mem_image.mp hy₂ with ⟨i₂, hi₂, hsum⟩
  rw [Finset.mem_range] at hi₁ hi₂
  have hcol := hinj i₁ (i₁ + L₁) i₂ (i₂ + L₂) (by omega) (by omega) (by omega) (by omega) hsum.symm
  omega

lemma c3_card_biUnion_length_L_sums (k : ℕ) (a : ℕ → ℕ) (F : Finset ℕ)
    (hF : ∀ L ∈ F, 1 ≤ L)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    (F.biUnion (fun L =>
      (Finset.range (k + 1 - L)).image (fun i => ∑ j ∈ Finset.Ico i (i + L), a j))).card
      = ∑ L ∈ F, (k + 1 - L) := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun L hLF => ?_)
    have hL1 : 1 ≤ L := hF L hLF
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (k + 1 - L)
    · intro i₁ hi₁ i₂ hi₂ hsum
      rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
      exact (hinj i₁ (i₁ + L) i₂ (i₂ + L) (by omega) (by omega) (by omega) (by omega) hsum).1
  · intro L₁ hL₁ L₂ hL₂ hne
    exact c3_length_L_sums_disjoint k L₁ L₂ a (hF L₁ hL₁) (hF L₂ hL₂) hne hinj

lemma c4_sum_Ico_ap_step (m d u s : ℕ) :
    2 * (∑ t ∈ Finset.Ico u (u + s), (m + d * t)) = s * (2 * m + 2 * d * u + d * (s - 1)) := by
  induction s with
  | zero => simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, zero_mul]
  | succ s ih =>
    have hsplit : Finset.Ico u (u + (s + 1)) = insert (u + s) (Finset.Ico u (u + s)) := by
      rw [← add_assoc]
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : u + s ∉ Finset.Ico u (u + s) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih]
    cases s with
    | zero => ring
    | succ s =>
      simp only [Nat.add_sub_cancel]
      ring

lemma c4_cast_fin_int_to_nat (k n : ℕ) (a : Fin k → ℤ)
    (hrange : ∀ i : Fin k, 1 ≤ a i ∧ a i ≤ n) (hmono : StrictMono a)
    (hdist : ∀ J₁ J₂ : Finset (Fin k), J₁.Nonempty → J₂.Nonempty →
      Set.OrdConnected (J₁ : Set (Fin k)) → Set.OrdConnected (J₂ : Set (Fin k)) →
      ∑ i ∈ J₁, a i = ∑ i ∈ J₂, a i → J₁ = J₂) :
    ∃ b : ℕ → ℕ, (∀ i < k, 0 < b i ∧ b i ≤ n) ∧
      (∀ i j, i < j → j < k → b i < b j) ∧
      (∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
        (∑ i ∈ Finset.Ico u₁ v₁, b i) = (∑ i ∈ Finset.Ico u₂ v₂, b i) → u₁ = u₂ ∧ v₁ = v₂) := by
  refine ⟨fun i => if hi : i < k then (a ⟨i, hi⟩).toNat else 0, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, ↓reduceDIte]
    have h1 := (hrange ⟨i, hi⟩).1
    have h2 := (hrange ⟨i, hi⟩).2
    omega
  · intro i j hij hj
    have hi : i < k := lt_trans hij hj
    simp only [hi, hj, ↓reduceDIte]
    have hlt : a ⟨i, hi⟩ < a ⟨j, hj⟩ := hmono (show (⟨i, hi⟩ : Fin k) < ⟨j, hj⟩ from hij)
    have h1 := (hrange ⟨i, hi⟩).1
    have h2 := (hrange ⟨j, hj⟩).1
    omega
  · intro u₁ v₁ u₂ v₂ huv₁ hv₁ huv₂ hv₂ hsum
    let J₁ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => u₁ ≤ i.1 ∧ i.1 < v₁)
    let J₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => u₂ ≤ i.1 ∧ i.1 < v₂)
    have hJ₁_ne : J₁.Nonempty := ⟨⟨u₁, lt_of_lt_of_le huv₁ hv₁⟩, by
      simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_rfl, huv₁⟩⟩
    have hJ₂_ne : J₂.Nonempty := ⟨⟨u₂, lt_of_lt_of_le huv₂ hv₂⟩, by
      simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_rfl, huv₂⟩⟩
    have hJ₁_ord : Set.OrdConnected (J₁ : Set (Fin k)) := c5_fin_Ico_ordConnected u₁ v₁
    have hJ₂_ord : Set.OrdConnected (J₂ : Set (Fin k)) := c5_fin_Ico_ordConnected u₂ v₂
    have hcast : ∀ u v, v ≤ k →
        ((∑ i ∈ Finset.Ico u v, (if hi : i < k then (a ⟨i, hi⟩).toNat else 0) : ℕ) : ℤ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => u ≤ i.1 ∧ i.1 < v), a i := by
      intro u v hv
      rw [Nat.cast_sum]
      refine Finset.sum_bij (fun i hi => ⟨i, lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hv⟩) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
      · intro i₁ _ i₂ _ h
        exact congrArg Fin.val h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.1, Finset.mem_Ico.mpr hj, Fin.ext rfl⟩
      · intro i hi
        have hik : i < k := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hv
        simp only [hik, ↓reduceDIte]
        have hpos := (hrange ⟨i, hik⟩).1
        omega
    have hsum_int : ∑ i ∈ J₁, a i = ∑ i ∈ J₂, a i := by
      rw [← hcast u₁ v₁ hv₁, ← hcast u₂ v₂ hv₂, hsum]
    have hJeq : J₁ = J₂ := hdist J₁ J₂ hJ₁_ne hJ₂_ne hJ₁_ord hJ₂_ord hsum_int
    have hmem : ∀ x < k, (u₁ ≤ x ∧ x < v₁) ↔ (u₂ ≤ x ∧ x < v₂) := by
      intro x hx
      have hiff : (⟨x, hx⟩ : Fin k) ∈ J₁ ↔ (⟨x, hx⟩ : Fin k) ∈ J₂ := by rw [hJeq]
      simpa only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] using hiff
    have hu₁ : u₂ ≤ u₁ ∧ u₁ < v₂ := (hmem u₁ (lt_of_lt_of_le huv₁ hv₁)).mp ⟨le_rfl, huv₁⟩
    have hu₂ : u₁ ≤ u₂ ∧ u₂ < v₁ := (hmem u₂ (lt_of_lt_of_le huv₂ hv₂)).mpr ⟨le_rfl, huv₂⟩
    have hv₁' : u₂ ≤ v₁ - 1 ∧ v₁ - 1 < v₂ := (hmem (v₁ - 1) (by omega)).mp (by omega)
    have hv₂' : u₁ ≤ v₂ - 1 ∧ v₂ - 1 < v₁ := (hmem (v₂ - 1) (by omega)).mpr (by omega)
    omega

lemma c4_toy_ap_run_le_sqrt (R m : ℕ) (_hm : 1 ≤ m)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ R → u₂ < v₂ → v₂ ≤ R →
      (∑ t ∈ Finset.Ico u₁ v₁, (m + t)) = (∑ t ∈ Finset.Ico u₂ v₂, (m + t)) → u₁ = u₂ ∧ v₁ = v₂) :
    R < 3 * Nat.sqrt m + 3 := by
  by_contra hR
  have hR' : 3 * Nat.sqrt m + 3 ≤ R := Nat.le_of_not_lt hR
  let L := Nat.sqrt m + 1
  have hLpos : 0 < L := Nat.succ_pos _
  have hLsq : m < L * L := by
    have hlt := Nat.lt_succ_sqrt m
    dsimp only [L]
    nlinarith
  let r := (m + L) % L
  let q := (m + L) / L
  let j := (L - r) % L
  let i := q + j + (r + j) / L
  have hrlt : r < L := Nat.mod_lt _ hLpos
  have hjlt : j < L := Nat.mod_lt _ hLpos
  have hdiv : L * q + r = m + L := Nat.div_add_mod (m + L) L
  have hqle : q ≤ L := by nlinarith
  have hrj : L * ((r + j) / L) = r + j := by
    have hmod : (r + j) % L = 0 := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · have hj0 : j = 0 := by simp only [j, hr0, Nat.sub_zero, Nat.mod_self]
        simp only [hr0, hj0, add_zero, Nat.zero_mod]
      · have hj_eq : j = L - r := Nat.mod_eq_of_lt (by omega)
        rw [hj_eq, Nat.add_sub_of_le (le_of_lt hrlt), Nat.mod_self]
    have hdm := Nat.div_add_mod (r + j) L
    omega
  have hdiv_le : (r + j) / L ≤ 1 := by
    have : r + j < 2 * L := by omega
    nlinarith
  have hLi : L * i = m + L + (L + 1) * j := by
    have h1 : L * i = L * q + L * j + L * ((r + j) / L) := by dsimp only [i]; ring
    rw [h1, hrj]
    linarith
  have hiL : i + L ≤ R := by dsimp only [i, L] at *; omega
  have hjL1 : j + (L + 1) ≤ R := by dsimp only [L] at *; omega
  have hsum_eq : (∑ t ∈ Finset.Ico i (i + L), (m + t)) =
      ∑ t ∈ Finset.Ico j (j + (L + 1)), (m + t) := by
    have h1 := c4_sum_Ico_ap_step m 1 i L
    have h2 := c4_sum_Ico_ap_step m 1 j (L + 1)
    simp only [one_mul, mul_one, Nat.add_sub_cancel] at h1 h2
    have hLsub : L - 1 = Nat.sqrt m := by dsimp only [L]; omega
    rw [hLsub] at h1
    have heq2 : 2 * (∑ t ∈ Finset.Ico i (i + L), (m + t)) =
        2 * (∑ t ∈ Finset.Ico j (j + (L + 1)), (m + t)) := by
      rw [h1, h2]
      dsimp only [L] at hLi ⊢
      nlinarith
    omega
  have hpair := hinj i (i + L) j (j + (L + 1)) (by omega) hiL (by omega) hjL1 hsum_eq
  omega

lemma c5_prefixSum_sidon_iff (k : ℕ) (a : ℕ → ℕ)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      c1_prefixSum a v₁ + c1_prefixSum a u₂ = c1_prefixSum a v₂ + c1_prefixSum a u₁ →
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro u₁ v₁ u₂ v₂ h1 hv1 h2 hv2 heq
  have hs1 : c1_prefixSum a u₁ + ∑ i ∈ Finset.Ico u₁ v₁, a i = c1_prefixSum a v₁ :=
    c1_prefixSum_add_sum_Ico a (le_of_lt h1)
  have hs2 : c1_prefixSum a u₂ + ∑ i ∈ Finset.Ico u₂ v₂, a i = c1_prefixSum a v₂ :=
    c1_prefixSum_add_sum_Ico a (le_of_lt h2)
  exact hinj u₁ v₁ u₂ v₂ h1 hv1 h2 hv2 (by omega)

lemma c6_consecutive_run_sum (k L m : ℕ) (a : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hcov : ∀ j < L, ∃ i < k, a i = m + j) :
    ∃ u, u + L ≤ k ∧ ∀ j < L, a (u + j) = m + j := by
  cases L with
  | zero => exact ⟨0, Nat.zero_le k, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ L' =>
    obtain ⟨u, hu, hau⟩ := hcov 0 (Nat.zero_lt_succ L')
    have hstep : ∀ j < L' + 1, u + j < k ∧ a (u + j) = m + j := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨hu, hau⟩
      | succ j ih =>
        intro hj
        have ⟨huj_lt, hauj⟩ := ih (Nat.lt_of_succ_lt hj)
        obtain ⟨i, hik, hai⟩ := hcov (j + 1) hj
        have hlt_i : u + j < i := by
          by_contra hle
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hle) with hlt | heq
          · have := hmono i (u + j) hlt huj_lt
            omega
          · rw [heq] at hai
            omega
        have hle_i : u + (j + 1) ≤ i := by omega
        have hlt_k : u + (j + 1) < k := Nat.lt_of_le_of_lt hle_i hik
        have hgt : m + j < a (u + (j + 1)) := by
          have := hmono (u + j) (u + (j + 1)) (by omega) hlt_k
          omega
        have heq_i : u + (j + 1) = i := by
          by_contra hne
          have hlt2 : u + (j + 1) < i := Nat.lt_of_le_of_ne hle_i hne
          have := hmono (u + (j + 1)) i hlt2 hik
          omega
        exact ⟨hlt_k, by rw [heq_i]; exact hai⟩
    refine ⟨u, ?_, fun j hj => (hstep j hj).2⟩
    have := (hstep L' (Nat.lt_succ_self L')).1
    omega

lemma c6_toy_block_4v5_collision (k t : ℕ) (a : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    ∃ x ∈ ({8 * t, 8 * t + 1, 8 * t + 2, 8 * t + 3, 8 * t + 4,
            10 * t + 1, 10 * t + 2, 10 * t + 3, 10 * t + 4} : Finset ℕ),
      ∀ i < k, a i ≠ x := by
  by_contra hall
  have hall' : ∀ x ∈ ({8 * t, 8 * t + 1, 8 * t + 2, 8 * t + 3, 8 * t + 4,
      10 * t + 1, 10 * t + 2, 10 * t + 3, 10 * t + 4} : Finset ℕ), ∃ i < k, a i = x := by
    intro x hx
    by_contra hno
    exact hall ⟨x, hx, fun i hi hEq => hno ⟨i, hi, hEq⟩⟩
  have hcov5 : ∀ j < 5, ∃ i < k, a i = 8 * t + j := by
    intro j hj
    have hmem : 8 * t + j ∈ ({8 * t, 8 * t + 1, 8 * t + 2, 8 * t + 3, 8 * t + 4,
        10 * t + 1, 10 * t + 2, 10 * t + 3, 10 * t + 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact hall' (8 * t + j) hmem
  have hcov4 : ∀ j < 4, ∃ i < k, a i = (10 * t + 1) + j := by
    intro j hj
    have hmem : (10 * t + 1) + j ∈ ({8 * t, 8 * t + 1, 8 * t + 2, 8 * t + 3, 8 * t + 4,
        10 * t + 1, 10 * t + 2, 10 * t + 3, 10 * t + 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact hall' ((10 * t + 1) + j) hmem
  obtain ⟨u₁, hu₁, ha₁⟩ := c6_consecutive_run_sum k 5 (8 * t) a hmono hcov5
  obtain ⟨u₂, hu₂, ha₂⟩ := c6_consecutive_run_sum k 4 (10 * t + 1) a hmono hcov4
  have hs1 : ∑ i ∈ Finset.Ico u₁ (u₁ + 5), a i = 40 * t + 10 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [ha₁ 0 (by omega), ha₁ 1 (by omega), ha₁ 2 (by omega), ha₁ 3 (by omega), ha₁ 4 (by omega)]
    omega
  have hs2 : ∑ i ∈ Finset.Ico u₂ (u₂ + 4), a i = 40 * t + 10 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [ha₂ 0 (by omega), ha₂ 1 (by omega), ha₂ 2 (by omega), ha₂ 3 (by omega)]
    omega
  have hres := hinj u₁ (u₁ + 5) u₂ (u₂ + 4) (by omega) hu₁ (by omega) hu₂ (hs1.trans hs2.symm)
  omega

lemma c6_mid_band_missing_ge_card_T (k n : ℕ) (a : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    ((Finset.range k).filter (fun i => n / 2 < a i ∧ a i ≤ 2 * n / 3)).card +
      (Finset.Ioc (n / 16) ((n - 6) / 15)).card ≤
      2 * n / 3 - n / 2 := by
  let B : ℕ → Finset ℕ := fun t =>
    {8 * t, 8 * t + 1, 8 * t + 2, 8 * t + 3, 8 * t + 4,
     10 * t + 1, 10 * t + 2, 10 * t + 3, 10 * t + 4}
  let T := Finset.Ioc (n / 16) ((n - 6) / 15)
  let I_mid := Finset.Ioc (n / 2) (2 * n / 3)
  let idx_mid := (Finset.range k).filter (fun i => n / 2 < a i ∧ a i ≤ 2 * n / 3)
  let A_mid := idx_mid.image a
  have hA_card : A_mid.card = idx_mid.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj heq
    simp only [Finset.mem_coe, idx_mid, Finset.mem_filter, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := hmono i j hlt hj.1; omega
    · rfl
    · have := hmono j i hgt hi.1; omega
  have hA_sub : A_mid ⊆ I_mid := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [idx_mid, Finset.mem_filter, Finset.mem_range] at hi
    exact Finset.mem_Ioc.mpr hi.2
  have hex : ∀ t, ∃ x ∈ B t, ∀ i < k, a i ≠ x :=
    fun t => c6_toy_block_4v5_collision k t a hmono hinj
  let w : ℕ → ℕ := fun t => Classical.choose (hex t)
  have hw_mem : ∀ t, w t ∈ B t := fun t => (Classical.choose_spec (hex t)).1
  have hw_ne : ∀ t, ∀ i < k, a i ≠ w t := fun t => (Classical.choose_spec (hex t)).2
  let M := T.image w
  have hM_sub : M ⊆ I_mid := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    simp only [T, Finset.mem_Ioc] at ht
    have hwm := hw_mem t
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hwm
    simp only [I_mid, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint A_mid M := by
    rw [Finset.disjoint_left]
    intro x hxA hxM
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨t, _, hwt⟩ := Finset.mem_image.mp hxM
    simp only [idx_mid, Finset.mem_filter, Finset.mem_range] at hi
    exact hw_ne t i hi.1 hwt.symm
  have hw_inj : Set.InjOn w (T : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, T, Finset.mem_Ioc] at ht₁ ht₂
    have h1 := hw_mem t₁
    have h2 := hw_mem t₂
    rw [heq] at h1
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    omega
  have hM_card : M.card = T.card := Finset.card_image_of_injOn hw_inj
  have hI_card : I_mid.card = 2 * n / 3 - n / 2 := Nat.card_Ioc (n / 2) (2 * n / 3)
  have hcard := Finset.card_le_card (Finset.union_subset hA_sub hM_sub)
  rw [Finset.card_union_of_disjoint hdisj, hA_card, hM_card, hI_card] at hcard
  exact hcard

lemma c6_outside_mid_band_le_third_add_sqrt (k n : ℕ) (a : ℕ → ℕ)
    (hn : 1 ≤ n)
    (hpos : ∀ i < k, 0 < a i) (hle : ∀ i < k, a i ≤ n)
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    ((Finset.range k).filter (fun i => a i ≤ n / 2 ∨ 2 * n / 3 < a i)).card ≤
      (n - 2 * n / 3) + 11 * Nat.sqrt n := by
  let X := 2 * n / 3
  let s := Nat.sqrt n
  let r₀ := Nat.log 2 s
  let R := r₀ + 1
  let p := 2 ^ r₀
  have hs_pos : 1 ≤ s := Nat.sqrt_pos.mpr hn
  have hp_pos : 1 ≤ p := Nat.one_le_pow r₀ 2 (by omega)
  have hp_le_s : p ≤ s := Nat.pow_log_le_self 2 (by omega : s ≠ 0)
  have hs_lt_2p : s < 2 * p := by
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) s
    simpa [p, r₀, pow_succ, mul_comm] using hlt
  have h2R : 2 ^ R = 2 * p := by
    simp only [R, p, pow_succ, mul_comm]
  have hn_lt : n < 4 * p * p := by
    have h1 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have h2 : s + 1 ≤ 2 * p := by omega
    have h3 : (s + 1) * (s + 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul h2 h2
    nlinarith
  have htail_le : X / (3 * p) ≤ s := by
    have h1 : X / (3 * p) = (2 * n) / (9 * p) := by
      change (2 * n / 3) / (3 * p) = (2 * n) / (9 * p)
      rw [Nat.div_div_eq_div_mul]
      ring_nf
    have h2 : (2 * n) / (9 * p) < p := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 9 * p)]
      nlinarith
    omega
  let F₁ : Finset ℕ := {1}
  let F₂ : Finset ℕ := (Finset.range R).image (fun r => 2 ^ (r + 1))
  let F₃ : Finset ℕ := (Finset.range R).image (fun r => 3 * 2 ^ r)
  let F : Finset ℕ := F₁ ∪ F₂ ∪ F₃
  have hF_pos : ∀ L ∈ F, 1 ≤ L := by
    intro L hL
    simp only [F, F₁, F₂, F₃, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hL
    rcases hL with ((rfl | ⟨r, _, rfl⟩) | ⟨r, _, rfl⟩)
    · omega
    · exact Nat.one_le_pow (r + 1) 2 (by omega)
    · have := Nat.one_le_pow r 2 (by omega)
      omega
  let g : ℕ → ℕ := fun j => if j % 2 = 0 then 2 ^ (j / 2 + 1) else 3 * 2 ^ (j / 2)
  have hg_mem : ∀ j < 2 * R, g j ∈ F := by
    intro j hj
    simp only [g]
    split_ifs with hev
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr (by omega), rfl⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr (by omega), rfl⟩
  have hg_pos : ∀ j, 0 < g j := by
    intro j
    simp only [g]
    split_ifs
    · exact Nat.pos_of_ne_zero (by positivity)
    · have := Nat.one_le_pow (j / 2) 2 (by omega)
      omega
  have hg_step : ∀ j, 2 * g (j + 1) ≤ 3 * g j := by
    intro j
    simp only [g]
    split_ifs with h1 h2 h3
    · omega
    · have hd : (j + 1) / 2 = j / 2 + 1 := by omega
      rw [hd, pow_succ, pow_succ]
      omega
    · have hd : (j + 1) / 2 = j / 2 := by omega
      rw [hd, pow_succ]
      omega
    · omega
  have hg_div : ∀ j, X / g j ≤ n / g (j + 1) := by
    intro j
    change (2 * n / 3) / g j ≤ n / g (j + 1)
    rw [Nat.div_div_eq_div_mul]
    have h1 : (2 * n) / (3 * g j) ≤ (2 * n) / (2 * g (j + 1)) :=
      Nat.div_le_div_left (hg_step j) (by have := hg_pos (j + 1); omega)
    have h2 : (2 * n) / (2 * g (j + 1)) = n / g (j + 1) :=
      Nat.mul_div_mul_left n (g (j + 1)) (by omega)
    omega
  have hg_last : g (2 * R - 1) = 3 * p := by
    simp only [g]
    split_ifs with hev
    · omega
    · have hd : (2 * R - 1) / 2 = r₀ := by omega
      rw [hd]
  let S_tail := (Finset.range k).filter (fun i => a i ≤ X / (3 * p))
  let S_L := fun L => (Finset.range k).filter (fun i => X / L < a i ∧ a i ≤ n / L)
  have hsub : (Finset.range k).filter (fun i => a i ≤ n / 2 ∨ X < a i) ⊆
      S_tail ∪ F.biUnion S_L := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hik, hcond⟩ := hi
    rcases hcond with hle_half | hgt_X
    · by_cases hsmall : a i ≤ X / (3 * p)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, hsmall⟩)
      · apply Finset.mem_union_right
        have hgt_last : X / g (2 * R - 1) < a i := by rw [hg_last]; omega
        have hcover : ∀ d j, j + d = 2 * R - 1 → a i ≤ n / g j →
            ∃ t < 2 * R, X / g t < a i ∧ a i ≤ n / g t := by
          intro d
          induction d with
          | zero =>
            intro j hj hle_j
            have hj_eq : j = 2 * R - 1 := by omega
            refine ⟨j, by omega, ?_, hle_j⟩
            rw [hj_eq]
            exact hgt_last
          | succ d ih =>
            intro j hj hle_j
            by_cases hgt_j : X / g j < a i
            · exact ⟨j, by omega, hgt_j, hle_j⟩
            · have hnext : a i ≤ n / g (j + 1) := le_trans (by omega) (hg_div j)
              exact ih (j + 1) (by omega) hnext
        have h0 : a i ≤ n / g 0 := by
          simpa [g] using hle_half
        obtain ⟨t, ht_lt, ht_gt, ht_le⟩ := hcover (2 * R - 1) 0 (by omega) h0
        exact Finset.mem_biUnion.mpr ⟨g t, hg_mem t ht_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, ht_gt, ht_le⟩⟩
    · apply Finset.mem_union_right
      have h1_mem : (1 : ℕ) ∈ F := by simp [F, F₁]
      refine Finset.mem_biUnion.mpr ⟨1, h1_mem, ?_⟩
      simp only [S_L, Finset.mem_filter, Finset.mem_range, Nat.div_one]
      exact ⟨hik, hgt_X, hle i hik⟩
  have htail_card : S_tail.card ≤ s := by
    have hinj_a : Set.InjOn a (S_tail : Set ℕ) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, S_tail, Finset.mem_filter, Finset.mem_range] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have := hmono i j hlt hj.1; omega
      · rfl
      · have := hmono j i hgt hi.1; omega
    have hmaps : Set.MapsTo a (S_tail : Set ℕ) ((Finset.Ioc 0 (X / (3 * p))) : Set ℕ) := by
      intro i hi
      simp only [Finset.mem_coe, S_tail, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hi ⊢
      exact ⟨hpos i hi.1, hi.2⟩
    have hcard_le := Finset.card_le_card_of_injOn a hmaps hinj_a
    rw [Nat.card_Ioc, Nat.sub_zero] at hcard_le
    omega
  have hgeom : ∀ m : ℕ, ∑ r ∈ Finset.range m, (2 : ℕ) ^ r ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hloss : ∑ L ∈ F, (L - 1) ≤ 10 * s := by
    have hunion1 : ∑ L ∈ F₁ ∪ F₂ ∪ F₃, (L - 1) ≤
        (∑ L ∈ F₁ ∪ F₂, (L - 1)) + ∑ L ∈ F₃, (L - 1) := by
      have := Finset.sum_union_inter (s₁ := F₁ ∪ F₂) (s₂ := F₃) (f := fun L => L - 1)
      omega
    have hunion2 : ∑ L ∈ F₁ ∪ F₂, (L - 1) ≤
        (∑ L ∈ F₁, (L - 1)) + ∑ L ∈ F₂, (L - 1) := by
      have := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := fun L => L - 1)
      omega
    have hsum1 : ∑ L ∈ F₁, (L - 1) = 0 := by simp [F₁]
    have hsum2 : ∑ L ∈ F₂, (L - 1) ≤ 4 * p := by
      have hinj2 : Set.InjOn (fun r => 2 ^ (r + 1)) (Finset.range R : Set ℕ) := by
        intro r₁ _ r₂ _ heq
        have := Nat.pow_right_injective (by omega : 2 ≤ 2) heq
        omega
      rw [Finset.sum_image hinj2]
      calc ∑ r ∈ Finset.range R, (2 ^ (r + 1) - 1)
          ≤ ∑ r ∈ Finset.range R, (2 * 2 ^ r) := by
            apply Finset.sum_le_sum
            intro r _
            rw [pow_succ]
            omega
        _ = 2 * ∑ r ∈ Finset.range R, 2 ^ r := by rw [← Finset.mul_sum]
        _ ≤ 2 * 2 ^ R := Nat.mul_le_mul_left 2 (hgeom R)
        _ = 4 * p := by rw [h2R]; omega
    have hsum3 : ∑ L ∈ F₃, (L - 1) ≤ 6 * p := by
      have hinj3 : Set.InjOn (fun r => 3 * 2 ^ r) (Finset.range R : Set ℕ) := by
        intro r₁ _ r₂ _ heq
        dsimp only at heq
        have hpow : 2 ^ r₁ = 2 ^ r₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) heq
        exact Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
      rw [Finset.sum_image hinj3]
      calc ∑ r ∈ Finset.range R, (3 * 2 ^ r - 1)
          ≤ ∑ r ∈ Finset.range R, (3 * 2 ^ r) := by
            apply Finset.sum_le_sum
            intro r _
            omega
        _ = 3 * ∑ r ∈ Finset.range R, 2 ^ r := by rw [← Finset.mul_sum]
        _ ≤ 3 * 2 ^ R := Nat.mul_le_mul_left 3 (hgeom R)
        _ = 6 * p := by rw [h2R]; omega
    change ∑ L ∈ F₁ ∪ F₂ ∪ F₃, (L - 1) ≤ 10 * s
    omega
  have hpack : ∑ L ∈ F, ((S_L L).card - (L - 1)) ≤ n - X :=
    c3_multi_length_interval_packing k X n a F hF_pos hmono hinj
  have hsum_SL : ∑ L ∈ F, (S_L L).card ≤ (n - X) + 10 * s := by
    have hsplit : ∑ L ∈ F, (S_L L).card ≤
        (∑ L ∈ F, ((S_L L).card - (L - 1))) + ∑ L ∈ F, (L - 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro L _
      omega
    omega
  calc ((Finset.range k).filter (fun i => a i ≤ n / 2 ∨ X < a i)).card
      ≤ (S_tail ∪ F.biUnion S_L).card := Finset.card_le_card hsub
    _ ≤ S_tail.card + (F.biUnion S_L).card := Finset.card_union_le _ _
    _ ≤ S_tail.card + ∑ L ∈ F, (S_L L).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (n - X) + 11 * s := by omega

lemma c6_prefixSum_cross_length_ne (k u v L₁ L₂ : ℕ) (a : ℕ → ℕ)
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hne : L₁ ≠ L₂)
    (hu : u + L₁ ≤ k) (hv : v + L₂ ≤ k)
    (hinj : ∀ u₁ v₁ u₂ v₂, u₁ < v₁ → v₁ ≤ k → u₂ < v₂ → v₂ ≤ k →
      (∑ i ∈ Finset.Ico u₁ v₁, a i) = (∑ i ∈ Finset.Ico u₂ v₂, a i) → u₁ = u₂ ∧ v₁ = v₂) :
    c1_prefixSum a (u + L₁) + c1_prefixSum a v ≠
      c1_prefixSum a (v + L₂) + c1_prefixSum a u := by
  intro heq
  have hsid := c5_prefixSum_sidon_iff k a hinj u (u + L₁) v (v + L₂)
    (by omega) hu (by omega) hv heq
  omega
