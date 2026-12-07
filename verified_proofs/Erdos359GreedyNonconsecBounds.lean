import Mathlib

/-!
# Erdős Problem #359 Part (i) — MacMahon's Greedy Non-Consecutive-Sum Sequence: Unconditional `2/3` Upper Density, Period-3 Exclusion, Harmonic Covering & Greedy Shell Partition (Standalone Verified Library)

Standalone Mathlib-only formalization of **136 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche (`1h 58m`) for **Erdős Problem #359 Part (i) (Erdős–Graham, 1980)**:

> Let $a_1 = 1$ and let $a_{i+1}$ be the least positive integer not expressible as a sum of
> consecutive earlier terms. Does $a_k / k \to \infty$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional `2/3` Upper Density & Period-3 Window Exclusion (`c2_count_le_two_thirds`,
   `c2_count_sub_quarter_le_half`, `c3_erdos359_no_period3_window`):**
   Constructs `c1_erdos359` cleanly in pure `ℕ`, proves `A(x) ≤ 2x/3 + O(1)`, and eliminates
   length-2/3 period-3 windows unconditionally.
2. **Harmonic Greedy Covering, Second-Moment Shell Bounds & Exact Greedy Shell Partition
   (`c3_harmonic_covering_bound`, `c3_second_moment_shell_bound`, `c3_card_lenSums_shell_ge`,
   `c5_greedy_shell_partition`, `c5_residue_max_shell_bound`).**
-/

set_option linter.unusedVariables false

def c1_prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => c1_prefixSum f n + f n

lemma c1_prefixSum_mono (f : ℕ → ℕ) {u v : ℕ} (h : u ≤ v) :
    c1_prefixSum f u ≤ c1_prefixSum f v := by
  induction v with
  | zero =>
    have hu : u = 0 := by omega
    subst hu
    exact le_refl _
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_refl _
    · have h1 := ih (by omega)
      simp only [c1_prefixSum]
      omega

lemma c1_prefixSum_strictMono (f : ℕ → ℕ) {u v n : ℕ}
    (huv : u < v) (hvn : v ≤ n) (hpos : ∀ i < n, 0 < f i) :
    c1_prefixSum f u < c1_prefixSum f v := by
  cases v with
  | zero => omega
  | succ m =>
    have hle := c1_prefixSum_mono f (by omega : u ≤ m)
    have hm : 0 < f m := hpos m (by omega)
    simp only [c1_prefixSum]
    omega

lemma c1_prefixSum_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i = g i) :
    c1_prefixSum f n = c1_prefixSum g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [c1_prefixSum]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

def c1_pairSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 < p.2)

lemma c1_mem_pairSet {n : ℕ} {p : ℕ × ℕ} :
    p ∈ c1_pairSet n ↔ p.1 < p.2 ∧ p.2 ≤ n := by
  simp only [c1_pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma c1_pairSet_succ (n : ℕ) :
    c1_pairSet (n + 1) = c1_pairSet n ∪ (Finset.range (n + 1)).image (fun u => (u, n + 1)) := by
  ext ⟨u, v⟩
  simp only [c1_mem_pairSet, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · intro ⟨huv, hv⟩
    rcases Nat.eq_or_lt_of_le hv with rfl | hlt
    · right
      exact ⟨u, huv, rfl, rfl⟩
    · left
      exact ⟨huv, by omega⟩
  · intro h
    rcases h with ⟨huv, hv⟩ | ⟨w, hw, rfl, rfl⟩
    · exact ⟨huv, by omega⟩
    · exact ⟨hw, le_refl _⟩

lemma c1_pairSet_disjoint (n : ℕ) :
    Disjoint (c1_pairSet n) ((Finset.range (n + 1)).image (fun u => (u, n + 1))) := by
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ h1 h2
  rw [c1_mem_pairSet] at h1
  simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
  rcases h2 with ⟨_, _, _, hv⟩
  omega

lemma c1_card_pairSet_double (n : ℕ) :
    2 * (c1_pairSet n).card = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [c1_pairSet_succ, Finset.card_union_of_disjoint (c1_pairSet_disjoint m)]
    have himg : ((Finset.range (m + 1)).image (fun u => (u, m + 1))).card = m + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    rw [himg]
    have hmul : 2 * ((c1_pairSet m).card + (m + 1)) = 2 * (c1_pairSet m).card + 2 * (m + 1) := by
      ring
    rw [hmul, ih]
    ring

lemma c1_card_pairSet (n : ℕ) :
    (c1_pairSet n).card = n * (n + 1) / 2 := by
  have h := c1_card_pairSet_double n
  omega

def c1_consecSums (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (c1_pairSet n).image (fun p => c1_prefixSum f p.2 - c1_prefixSum f p.1)

lemma c1_mem_consecSums {f : ℕ → ℕ} {n x : ℕ} :
    x ∈ c1_consecSums f n ↔ ∃ u v, u < v ∧ v ≤ n ∧ c1_prefixSum f v - c1_prefixSum f u = x := by
  simp only [c1_consecSums, Finset.mem_image, c1_mem_pairSet]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨huv, hv⟩, rfl⟩
    exact ⟨u, v, huv, hv, rfl⟩
  · rintro ⟨u, v, huv, hv, rfl⟩
    exact ⟨(u, v), ⟨huv, hv⟩, rfl⟩

lemma c1_consecSums_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i = g i) :
    c1_consecSums f n = c1_consecSums g n := by
  ext x
  simp only [c1_mem_consecSums]
  constructor <;> rintro ⟨u, v, huv, hv, rfl⟩
  · refine ⟨u, v, huv, hv, ?_⟩
    rw [c1_prefixSum_congr f g v (fun i hi => h i (by omega)),
        c1_prefixSum_congr f g u (fun i hi => h i (by omega))]
  · refine ⟨u, v, huv, hv, ?_⟩
    rw [c1_prefixSum_congr f g v (fun i hi => h i (by omega)),
        c1_prefixSum_congr f g u (fun i hi => h i (by omega))]

lemma c1_consecSums_mono (f : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    c1_consecSums f m ⊆ c1_consecSums f n := by
  intro x hx
  rw [c1_mem_consecSums] at hx ⊢
  rcases hx with ⟨u, v, huv, hv, rfl⟩
  exact ⟨u, v, huv, le_trans hv hmn, rfl⟩

lemma c1_card_consecSums_le (f : ℕ → ℕ) (n : ℕ) :
    (c1_consecSums f n).card ≤ n * (n + 1) / 2 := by
  calc (c1_consecSums f n).card
      ≤ (c1_pairSet n).card := Finset.card_image_le
    _ = n * (n + 1) / 2 := c1_card_pairSet n

lemma c1_term_mem_consecSums (f : ℕ → ℕ) {i n : ℕ} (hi : i < n) :
    f i ∈ c1_consecSums f n := by
  rw [c1_mem_consecSums]
  refine ⟨i, i + 1, by omega, by omega, ?_⟩
  simp only [c1_prefixSum]
  omega

lemma c1_consecSums_le_prefixSum (f : ℕ → ℕ) {n x : ℕ} (hx : x ∈ c1_consecSums f n) :
    x ≤ c1_prefixSum f n := by
  rw [c1_mem_consecSums] at hx
  rcases hx with ⟨u, v, _, hv, rfl⟩
  have hle := c1_prefixSum_mono f hv
  omega

lemma c1_prefixSum_mem_consecSums (f : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    c1_prefixSum f n ∈ c1_consecSums f n := by
  rw [c1_mem_consecSums]
  exact ⟨0, n, hn, le_refl n, by simp [c1_prefixSum]⟩

lemma c1_consecSums_pos (f : ℕ → ℕ) {n x : ℕ} (hx : x ∈ c1_consecSums f n)
    (hpos : ∀ i < n, 0 < f i) : 0 < x := by
  rw [c1_mem_consecSums] at hx
  rcases hx with ⟨u, v, huv, hv, rfl⟩
  have hlt := c1_prefixSum_strictMono f huv hv hpos
  omega

lemma c1_exists_not_mem_Icc (S : Finset ℕ) :
    ∃ x ∈ Finset.Icc 1 (S.card + 1), x ∉ S := by
  by_contra h
  have hsub : Finset.Icc 1 (S.card + 1) ⊆ S := by
    intro x hx
    by_contra hxS
    exact h ⟨x, hx, hxS⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

def c1_mexPos (S : Finset ℕ) : ℕ :=
  (Finset.Icc 1 (S.card + 1) \ S).min' (by
    obtain ⟨x, hx1, hx2⟩ := c1_exists_not_mem_Icc S
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hx1, hx2⟩⟩)

lemma c1_mexPos_mem_sdiff (S : Finset ℕ) :
    c1_mexPos S ∈ Finset.Icc 1 (S.card + 1) \ S :=
  Finset.min'_mem _ _

lemma c1_mexPos_pos (S : Finset ℕ) : 1 ≤ c1_mexPos S := by
  have h := Finset.mem_sdiff.mp (c1_mexPos_mem_sdiff S)
  exact (Finset.mem_Icc.mp h.1).1

lemma c1_mexPos_le_card_add_one (S : Finset ℕ) : c1_mexPos S ≤ S.card + 1 := by
  have h := Finset.mem_sdiff.mp (c1_mexPos_mem_sdiff S)
  exact (Finset.mem_Icc.mp h.1).2

lemma c1_mexPos_not_mem (S : Finset ℕ) : c1_mexPos S ∉ S :=
  (Finset.mem_sdiff.mp (c1_mexPos_mem_sdiff S)).2

lemma c1_mexPos_minimal (S : Finset ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < c1_mexPos S) :
    k ∈ S := by
  by_contra hk
  have hle : k ≤ S.card + 1 := by
    have := c1_mexPos_le_card_add_one S
    omega
  have hmem : k ∈ Finset.Icc 1 (S.card + 1) \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hle⟩, hk⟩
  have hmin : c1_mexPos S ≤ k := Finset.min'_le _ k hmem
  omega

lemma c1_mexPos_mono {S T : Finset ℕ} (h : S ⊆ T) :
    c1_mexPos S ≤ c1_mexPos T := by
  by_contra hlt
  have hlt' : c1_mexPos T < c1_mexPos S := by omega
  have hmem : c1_mexPos T ∈ S := c1_mexPos_minimal S (c1_mexPos_pos T) hlt'
  exact c1_mexPos_not_mem T (h hmem)

def c1_erdos359List : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let L := c1_erdos359List n
    L ++ [c1_mexPos (c1_consecSums (fun i => L[i]?.getD 0) n)]

lemma c1_erdos359List_length (n : ℕ) : (c1_erdos359List n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [c1_erdos359List, List.length_append, List.length_singleton]
    omega

lemma c1_erdos359List_getElem_of_le {m n i : ℕ} (hi : i < m) (hmn : m ≤ n) :
    (c1_erdos359List m)[i]? = (c1_erdos359List n)[i]? := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have h1 := ih (by omega)
      have hlen : i < (c1_erdos359List k).length := by
        rw [c1_erdos359List_length]
        omega
      simp only [c1_erdos359List]
      rw [List.getElem?_append_left hlen]
      exact h1

def c1_erdos359 (n : ℕ) : ℕ :=
  (c1_erdos359List (n + 1))[n]?.getD 0

lemma c1_erdos359List_getElem_eq (n i : ℕ) (hi : i < n) :
    (c1_erdos359List n)[i]?.getD 0 = c1_erdos359 i := by
  unfold c1_erdos359
  rw [c1_erdos359List_getElem_of_le (by omega : i < i + 1) (by omega : i + 1 ≤ n)]

lemma c1_erdos359_rec (n : ℕ) :
    c1_erdos359 n = c1_mexPos (c1_consecSums c1_erdos359 n) := by
  unfold c1_erdos359
  simp only [c1_erdos359List]
  have hlen : (c1_erdos359List n).length = n := c1_erdos359List_length n
  rw [List.getElem?_append_right (le_of_eq hlen)]
  have h0 :
      ([c1_mexPos (c1_consecSums (fun i => (c1_erdos359List n)[i]?.getD 0) n)])[
        n - (c1_erdos359List n).length]?.getD 0 =
      c1_mexPos (c1_consecSums (fun i => (c1_erdos359List n)[i]?.getD 0) n) := by
    rw [hlen, Nat.sub_self]
    rfl
  rw [h0]
  congr 1
  exact c1_consecSums_congr _ _ n (fun i hi => c1_erdos359List_getElem_eq n i hi)

lemma c1_erdos359_pos (n : ℕ) : 1 ≤ c1_erdos359 n := by
  rw [c1_erdos359_rec]
  exact c1_mexPos_pos _

lemma c1_erdos359_not_mem (n : ℕ) :
    c1_erdos359 n ∉ c1_consecSums c1_erdos359 n := by
  rw [c1_erdos359_rec]
  exact c1_mexPos_not_mem _

lemma c1_erdos359_minimal (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < c1_erdos359 n) :
    k ∈ c1_consecSums c1_erdos359 n := by
  rw [c1_erdos359_rec] at hk2
  exact c1_mexPos_minimal _ hk1 hk2

lemma c1_erdos359_strictMono {m n : ℕ} (h : m < n) :
    c1_erdos359 m < c1_erdos359 n := by
  have hle : c1_erdos359 m ≤ c1_erdos359 n := by
    rw [c1_erdos359_rec m, c1_erdos359_rec n]
    exact c1_mexPos_mono (c1_consecSums_mono c1_erdos359 (le_of_lt h))
  have hne : c1_erdos359 m ≠ c1_erdos359 n := by
    intro heq
    have hmem : c1_erdos359 m ∈ c1_consecSums c1_erdos359 n :=
      c1_term_mem_consecSums c1_erdos359 h
    rw [heq] at hmem
    exact c1_erdos359_not_mem n hmem
  omega

lemma c1_erdos359_ge_succ (n : ℕ) : n + 1 ≤ c1_erdos359 n := by
  induction n with
  | zero => exact c1_erdos359_pos 0
  | succ m ih =>
    have hst := c1_erdos359_strictMono (by omega : m < m + 1)
    omega

lemma c1_erdos359_le_quad (n : ℕ) : c1_erdos359 n ≤ n * (n + 1) / 2 + 1 := by
  rw [c1_erdos359_rec]
  have h1 := c1_mexPos_le_card_add_one (c1_consecSums c1_erdos359 n)
  have h2 := c1_card_consecSums_le c1_erdos359 n
  omega

lemma c1_prefixSum_erdos359_ge_quad (n : ℕ) :
    n * (n + 1) / 2 ≤ c1_prefixSum c1_erdos359 n := by
  have h2 : n * (n + 1) ≤ 2 * c1_prefixSum c1_erdos359 n := by
    induction n with
    | zero => simp [c1_prefixSum]
    | succ m ih =>
      have hge := c1_erdos359_ge_succ m
      simp only [c1_prefixSum]
      nlinarith
  omega

lemma c1_erdos359_add_large_sums_le (n : ℕ) :
    (c1_erdos359 n - 1) +
      ((c1_consecSums c1_erdos359 n).filter (fun x => c1_erdos359 n < x)).card ≤
      (c1_consecSums c1_erdos359 n).card := by
  let A := Finset.Icc 1 (c1_erdos359 n - 1)
  let B := (c1_consecSums c1_erdos359 n).filter (fun x => c1_erdos359 n < x)
  have hA : A ⊆ c1_consecSums c1_erdos359 n := by
    intro x hx
    simp only [A, Finset.mem_Icc] at hx
    have hpos := c1_erdos359_pos n
    exact c1_erdos359_minimal n hx.1 (by omega)
  have hB : B ⊆ c1_consecSums c1_erdos359 n := Finset.filter_subset _ _
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_Icc] at hxA
    simp only [B, Finset.mem_filter] at hxB
    omega
  have hcard : A.card + B.card ≤ (c1_consecSums c1_erdos359 n).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hA hB)
  have hAcard : A.card = c1_erdos359 n - 1 := by
    simp only [A, Nat.card_Icc]
    have hpos := c1_erdos359_pos n
    omega
  rw [hAcard] at hcard
  exact hcard

lemma c1_erdos359_add_large_sums_le_quad (n : ℕ) :
    (c1_erdos359 n - 1) +
      ((c1_consecSums c1_erdos359 n).filter (fun x => c1_erdos359 n < x)).card ≤
      n * (n + 1) / 2 :=
  le_trans (c1_erdos359_add_large_sums_le n) (c1_card_consecSums_le c1_erdos359 n)

lemma c2_consecSums_succ (f : ℕ → ℕ) (n : ℕ) :
    c1_consecSums f (n + 1) =
      c1_consecSums f n ∪
        (Finset.range (n + 1)).image (fun u => c1_prefixSum f (n + 1) - c1_prefixSum f u) := by
  ext x
  simp only [c1_mem_consecSums, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨u, v, huv, hv, rfl⟩
    rcases Nat.eq_or_lt_of_le hv with rfl | hlt
    · right
      exact ⟨u, huv, rfl⟩
    · left
      exact ⟨u, v, huv, by omega, rfl⟩
  · rintro (⟨u, v, huv, hv, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, v, huv, by omega, rfl⟩
    · exact ⟨u, n + 1, hu, le_refl _, rfl⟩

lemma c2_card_consecSums_succ_le (f : ℕ → ℕ) (n : ℕ) :
    (c1_consecSums f (n + 1)).card ≤ (c1_consecSums f n).card + (n + 1) := by
  rw [c2_consecSums_succ]
  calc
    (c1_consecSums f n ∪
        (Finset.range (n + 1)).image (fun u => c1_prefixSum f (n + 1) - c1_prefixSum f u)).card
      ≤ (c1_consecSums f n).card +
          ((Finset.range (n + 1)).image (fun u => c1_prefixSum f (n + 1) - c1_prefixSum f u)).card :=
        Finset.card_union_le _ _
    _ ≤ (c1_consecSums f n).card + (Finset.range (n + 1)).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = (c1_consecSums f n).card + (n + 1) := by rw [Finset.card_range]

lemma c2_erdos359_le_prefixSum_add_one (n : ℕ) :
    c1_erdos359 n ≤ c1_prefixSum c1_erdos359 n + 1 := by
  by_contra hlt
  have hmem : c1_prefixSum c1_erdos359 n + 1 ∈ c1_consecSums c1_erdos359 n :=
    c1_erdos359_minimal n (by omega) (by omega)
  have hle := c1_consecSums_le_prefixSum c1_erdos359 hmem
  omega

lemma c2_prefixSum_erdos359_succ_le (n : ℕ) :
    c1_prefixSum c1_erdos359 (n + 1) ≤ 2 * c1_prefixSum c1_erdos359 n + 1 := by
  have h := c2_erdos359_le_prefixSum_add_one n
  simp only [c1_prefixSum]
  omega

lemma c2_tail_sums_strictAnti (f : ℕ → ℕ) {n u v : ℕ}
    (huv : u < v) (hvn : v ≤ n) (hpos : ∀ i < n + 1, 0 < f i) :
    c1_prefixSum f (n + 1) - c1_prefixSum f v < c1_prefixSum f (n + 1) - c1_prefixSum f u := by
  have h1 := c1_prefixSum_strictMono f huv (by omega : v ≤ n + 1) hpos
  have h2 := c1_prefixSum_mono f (by omega : v ≤ n + 1)
  omega

lemma c2_erdos359_strictMono_fun : StrictMono c1_erdos359 :=
  fun _ _ h => c1_erdos359_strictMono h

def c2_count (A : ℕ → ℕ) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun k => A k ≤ x)).card

lemma c2_count_ge_succ_of_strictMono {A : ℕ → ℕ} (hA : StrictMono A) (k : ℕ) :
    k + 1 ≤ c2_count A (A k) := by
  have hsub : Finset.range (k + 1) ⊆ (Finset.range (A k + 1)).filter (fun j => A j ≤ A k) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    have hle : A j ≤ A k := hA.monotone (by omega)
    have hid : j ≤ A j := hA.id_le j
    exact ⟨by omega, hle⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  exact hcard

lemma c2_tendsto_div_of_forall_eventually_ge (A : ℕ → ℕ)
    (h : ∀ C : ℕ, ∃ N : ℕ, ∀ k ≥ N, C * k ≤ A k) :
    Filter.Tendsto (fun k : ℕ => (A k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let C : ℕ := Nat.ceil (max b 0)
  obtain ⟨N, hN⟩ := h C
  refine ⟨max N 1, fun k hk => ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCk : C * k ≤ A k := hN k hkN
  have hCkR : (C : ℝ) * (k : ℝ) ≤ (A k : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr hCk
  have hdiv : (C : ℝ) ≤ (A k : ℝ) / (k : ℝ) := (le_div_iff₀ hkpos).mpr hCkR
  have hbC : b ≤ (C : ℝ) := le_trans (le_max_left b 0) (Nat.le_ceil (max b 0))
  exact le_trans hbC hdiv

lemma c2_tendsto_div_of_zero_density (A : ℕ → ℕ) (hA : StrictMono A)
    (hdens : ∀ C : ℕ, ∃ X : ℕ, ∀ x ≥ X, C * c2_count A x ≤ x) :
    Filter.Tendsto (fun k : ℕ => (A k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop := by
  apply c2_tendsto_div_of_forall_eventually_ge
  intro C
  obtain ⟨X, hX⟩ := hdens C
  refine ⟨X, fun k hk => ?_⟩
  have hAk : X ≤ A k := le_trans hk (hA.id_le k)
  have h1 : k + 1 ≤ c2_count A (A k) := c2_count_ge_succ_of_strictMono hA k
  have h2 : C * c2_count A (A k) ≤ A k := hX (A k) hAk
  have h3 : C * k ≤ C * c2_count A (A k) := Nat.mul_le_mul_left C (by omega)
  exact le_trans h3 h2

lemma c2_erdos359_tendsto_of_zero_density
    (hdens : ∀ C : ℕ, ∃ X : ℕ, ∀ x ≥ X, C * c2_count c1_erdos359 x ≤ x) :
    Filter.Tendsto (fun k : ℕ => (c1_erdos359 k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop :=
  c2_tendsto_div_of_zero_density c1_erdos359 c2_erdos359_strictMono_fun hdens

lemma c3_eq_mexPos_of_spec (S : Finset ℕ) (m : ℕ)
    (hpos : 1 ≤ m) (hnot : m ∉ S) (hmin : ∀ k, 1 ≤ k → k < m → k ∈ S) :
    m = c1_mexPos S := by
  have hle1 : m ≤ c1_mexPos S := by
    by_contra hlt
    exact c1_mexPos_not_mem S (hmin (c1_mexPos S) (c1_mexPos_pos S) (by omega))
  have hle2 : c1_mexPos S ≤ m := by
    by_contra hlt
    exact hnot (c1_mexPos_minimal S hpos (by omega))
  omega

lemma c3_eq_erdos359_of_rec (f : ℕ → ℕ)
    (hrec : ∀ n, f n = c1_mexPos (c1_consecSums f n)) :
    ∀ n, f n = c1_erdos359 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [hrec n, c1_erdos359_rec n]
    congr 1
    exact c1_consecSums_congr f c1_erdos359 n ih

lemma c3_eq_erdos359_of_greedy (f : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ f n)
    (hnot : ∀ n, f n ∉ c1_consecSums f n)
    (hmin : ∀ n k, 1 ≤ k → k < f n → k ∈ c1_consecSums f n) :
    ∀ n, f n = c1_erdos359 n :=
  c3_eq_erdos359_of_rec f (fun n =>
    c3_eq_mexPos_of_spec (c1_consecSums f n) (f n) (hpos n) (hnot n) (hmin n))

lemma c3_prefixSum_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    c1_prefixSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [c1_prefixSum]
  | succ m ih =>
    rw [c1_prefixSum, Finset.sum_range_succ, ih]

lemma c3_prefixSum_sub_eq_sum_Ico (f : ℕ → ℕ) {u v : ℕ} (huv : u ≤ v) :
    c1_prefixSum f v - c1_prefixSum f u = ∑ i ∈ Finset.Ico u v, f i := by
  rw [c3_prefixSum_eq_sum_range, c3_prefixSum_eq_sum_range]
  have hsum : ∑ i ∈ Finset.range u, f i + ∑ i ∈ Finset.Ico u v, f i =
      ∑ i ∈ Finset.range v, f i := by
    have hunion : Finset.range u ∪ Finset.Ico u v = Finset.range v := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range u) (Finset.Ico u v) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
    rw [← Finset.sum_union hdisj, hunion]
  omega

lemma c3_mem_consecSums_iff_sum_Ico {f : ℕ → ℕ} {n x : ℕ} :
    x ∈ c1_consecSums f n ↔ ∃ u v, u < v ∧ v ≤ n ∧ ∑ i ∈ Finset.Ico u v, f i = x := by
  rw [c1_mem_consecSums]
  constructor
  · rintro ⟨u, v, huv, hv, rfl⟩
    exact ⟨u, v, huv, hv, (c3_prefixSum_sub_eq_sum_Ico f (le_of_lt huv)).symm⟩
  · rintro ⟨u, v, huv, hv, rfl⟩
    exact ⟨u, v, huv, hv, c3_prefixSum_sub_eq_sum_Ico f (le_of_lt huv)⟩

lemma c3_erdos359_ne_sum_Ico {u v n : ℕ} (huv : u < v) (hvn : v ≤ n) :
    ∑ i ∈ Finset.Ico u v, c1_erdos359 i ≠ c1_erdos359 n := by
  intro heq
  have hmem : c1_erdos359 n ∈ c1_consecSums c1_erdos359 n := by
    rw [c3_mem_consecSums_iff_sum_Ico]
    exact ⟨u, v, huv, hvn, heq⟩
  exact c1_erdos359_not_mem n hmem

lemma c3_erdos359_ne_add_adj {i n : ℕ} (hi : i + 1 < n) :
    c1_erdos359 i + c1_erdos359 (i + 1) ≠ c1_erdos359 n := by
  have hsum : ∑ j ∈ Finset.Ico i (i + 2), c1_erdos359 j =
      c1_erdos359 i + c1_erdos359 (i + 1) := by
    rw [← c3_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + 2)]
    simp only [c1_prefixSum]
    omega
  rw [← hsum]
  exact c3_erdos359_ne_sum_Ico (by omega) (by omega)

lemma c3_card_tailSums (f : ℕ → ℕ) (n : ℕ) (hpos : ∀ i < n, 0 < f i) :
    ((Finset.range n).image (fun u => c1_prefixSum f n - c1_prefixSum f u)).card = n := by
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range n
  · intro u hu v hv heq
    rw [Finset.mem_coe, Finset.mem_range] at hu hv
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with huv | hvu
    · have h1 := c1_prefixSum_strictMono f huv (le_of_lt hv) hpos
      have h2 := c1_prefixSum_mono f (le_of_lt hv)
      omega
    · have h1 := c1_prefixSum_strictMono f hvu (le_of_lt hu) hpos
      have h2 := c1_prefixSum_mono f (le_of_lt hu)
      omega

lemma c3_count_mono (A : ℕ → ℕ) {x y : ℕ} (hxy : x ≤ y) :
    c2_count A x ≤ c2_count A y := by
  unfold c2_count
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨by omega, le_trans hk.2 hxy⟩

lemma c3_count_le_succ (A : ℕ → ℕ) (x : ℕ) :
    c2_count A x ≤ x + 1 := by
  unfold c2_count
  calc
    ((Finset.range (x + 1)).filter (fun k => A k ≤ x)).card
      ≤ (Finset.range (x + 1)).card := Finset.card_filter_le _ _
    _ = x + 1 := Finset.card_range (x + 1)

lemma c3_count_eq_of_strictMono {A : ℕ → ℕ} (hA : StrictMono A) (k : ℕ) :
    c2_count A (A k) = k + 1 := by
  unfold c2_count
  have hset : (Finset.range (A k + 1)).filter (fun j => A j ≤ A k) = Finset.range (k + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨_, hle⟩
      have hjk : j ≤ k := hA.le_iff_le.mp hle
      omega
    · intro hj
      have hle : A j ≤ A k := hA.monotone (by omega)
      have hid : j ≤ A j := hA.id_le j
      exact ⟨by omega, hle⟩
  rw [hset, Finset.card_range]

lemma c3_zero_density_of_tendsto_div (A : ℕ → ℕ) (hA : StrictMono A)
    (htend : Filter.Tendsto (fun k : ℕ => (A k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop) :
    ∀ C : ℕ, ∃ X : ℕ, ∀ x ≥ X, C * c2_count A x ≤ x := by
  intro C
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨K, hK⟩ := htend ((C + 1 : ℕ) : ℝ)
  refine ⟨C * (max K C + 1), fun x hx => ?_⟩
  by_cases hsmall : c2_count A x ≤ max K C + 1
  · exact le_trans (Nat.mul_le_mul_left C hsmall) hx
  · have hm : max K C + 2 ≤ c2_count A x := by omega
    let m := c2_count A x - 1
    have hmK : K ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hAm : A m ≤ x := by
      by_contra hgt
      have hsub : (Finset.range (x + 1)).filter (fun j => A j ≤ x) ⊆ Finset.range m := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_range]
        by_contra hjm
        have hle : A m ≤ A j := hA.monotone (by omega)
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      change c2_count A x ≤ m at hcard
      omega
    have hdiv : ((C + 1 : ℕ) : ℝ) ≤ (A m : ℝ) / (m : ℝ) := hK m hmK
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmulR : ((C + 1 : ℕ) : ℝ) * (m : ℝ) ≤ (A m : ℝ) := (le_div_iff₀ hmpos).mp hdiv
    have hmul : (C + 1) * m ≤ A m := by
      rw [← Nat.cast_mul] at hmulR
      exact Nat.cast_le.mp hmulR
    have hCm : C * c2_count A x ≤ (C + 1) * m := by
      have hceq : c2_count A x = m + 1 := by omega
      rw [hceq]
      have hCm2 : C ≤ m := by omega
      nlinarith
    exact le_trans hCm (le_trans hmul hAm)

lemma c3_tendsto_div_iff_zero_density (A : ℕ → ℕ) (hA : StrictMono A) :
    Filter.Tendsto (fun k : ℕ => (A k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop ↔
      ∀ C : ℕ, ∃ X : ℕ, ∀ x ≥ X, C * c2_count A x ≤ x :=
  ⟨c3_zero_density_of_tendsto_div A hA, c2_tendsto_div_of_zero_density A hA⟩

lemma c4_erdos359_ne_add_three {i n : ℕ} (hi : i + 2 < n) :
    c1_erdos359 i + c1_erdos359 (i + 1) + c1_erdos359 (i + 2) ≠ c1_erdos359 n := by
  have hsum : ∑ j ∈ Finset.Ico i (i + 3), c1_erdos359 j =
      c1_erdos359 i + c1_erdos359 (i + 1) + c1_erdos359 (i + 2) := by
    rw [← c3_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + 3)]
    simp only [c1_prefixSum]
    omega
  rw [← hsum]
  exact c3_erdos359_ne_sum_Ico (by omega) (by omega)

lemma c4_card_consecSums_ge (f : ℕ → ℕ) (n : ℕ) (hpos : ∀ i < n, 0 < f i) :
    n ≤ (c1_consecSums f n).card := by
  have hsub :
      (Finset.range n).image (fun u => c1_prefixSum f n - c1_prefixSum f u) ⊆
        c1_consecSums f n := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨u, hu, rfl⟩
    rw [c1_mem_consecSums]
    exact ⟨u, n, hu, le_refl n, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [c3_card_tailSums f n hpos] at hcard
  exact hcard

lemma c4_strictMono_add_le {A : ℕ → ℕ} (hA : StrictMono A) {m n : ℕ} (hmn : m ≤ n) :
    A m + (n - m) ≤ A n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · omega
    · have hih := ih (by omega)
      have hst : A k < A (k + 1) := hA (by omega)
      omega

lemma c4_mem_count_filter_iff {A : ℕ → ℕ} (hA : StrictMono A) {x k : ℕ} :
    k ∈ (Finset.range (x + 1)).filter (fun j => A j ≤ x) ↔ A k ≤ x := by
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have hid : k ≤ A k := hA.id_le k
    exact ⟨by omega, h⟩

lemma c4_zero_density_of_tendsto_zero (A : ℕ → ℕ)
    (htend : Filter.Tendsto (fun x : ℕ => (c2_count A x : ℝ) / (x : ℝ)) Filter.atTop (nhds 0)) :
    ∀ C : ℕ, ∃ X : ℕ, ∀ x ≥ X, C * c2_count A x ≤ x := by
  intro C
  by_cases hC : C = 0
  · subst hC
    exact ⟨0, fun x _ => by omega⟩
  · have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε : (0 : ℝ) < 1 / (C : ℝ) := div_pos zero_lt_one hCpos
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / (C : ℝ)) hε
    refine ⟨max N 1, fun x hx => ?_⟩
    have hxN : N ≤ x := le_trans (le_max_left N 1) hx
    have hx1 : 1 ≤ x := le_trans (le_max_right N 1) hx
    have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdist := hN x hxN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hdist
    have hle1 : (c2_count A x : ℝ) / (x : ℝ) ≤ 1 / (C : ℝ) := le_of_lt hdist
    have hle2 : (c2_count A x : ℝ) ≤ (1 / (C : ℝ)) * (x : ℝ) := (div_le_iff₀ hxpos).mp hle1
    have hle3 : (C : ℝ) * (c2_count A x : ℝ) ≤ (C : ℝ) * ((1 / (C : ℝ)) * (x : ℝ)) :=
      mul_le_mul_of_nonneg_left hle2 (le_of_lt hCpos)
    have hmul : (C : ℝ) * ((1 / (C : ℝ)) * (x : ℝ)) = (x : ℝ) := by field_simp
    rw [hmul, ← Nat.cast_mul] at hle3
    exact Nat.cast_le.mp hle3

lemma c4_tendsto_div_of_count_div_tendsto_zero (A : ℕ → ℕ) (hA : StrictMono A)
    (htend : Filter.Tendsto (fun x : ℕ => (c2_count A x : ℝ) / (x : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ => (A k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop :=
  c2_tendsto_div_of_zero_density A hA (c4_zero_density_of_tendsto_zero A htend)

lemma c5_prefixSum_strictMono_fun (f : ℕ → ℕ) (hpos : ∀ i, 0 < f i) :
    StrictMono (c1_prefixSum f) :=
  fun _ v huv => c1_prefixSum_strictMono f huv (le_refl v) (fun i _ => hpos i)

lemma c5_prefixSum_erdos359_strictMono : StrictMono (c1_prefixSum c1_erdos359) :=
  c5_prefixSum_strictMono_fun c1_erdos359 (fun i => by have := c1_erdos359_pos i; omega)

lemma c5_card_consecSums_erdos359_eq (n : ℕ) :
    (c1_consecSums c1_erdos359 n).card =
      (c1_erdos359 n - 1) +
        ((c1_consecSums c1_erdos359 n).filter (fun x => c1_erdos359 n < x)).card := by
  let A := Finset.Icc 1 (c1_erdos359 n - 1)
  let B := (c1_consecSums c1_erdos359 n).filter (fun x => c1_erdos359 n < x)
  have hun : c1_consecSums c1_erdos359 n = A ∪ B := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hx
      have hxpos : 0 < x :=
        c1_consecSums_pos c1_erdos359 hx (fun i _ => by have := c1_erdos359_pos i; omega)
      have hxne : x ≠ c1_erdos359 n := fun heq => c1_erdos359_not_mem n (heq ▸ hx)
      by_cases hlt : x < c1_erdos359 n
      · left
        omega
      · right
        exact ⟨hx, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨hx, _⟩)
      · have hpos := c1_erdos359_pos n
        exact c1_erdos359_minimal n h1 (by omega)
      · exact hx
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_Icc] at hxA
    simp only [B, Finset.mem_filter] at hxB
    omega
  have hAcard : A.card = c1_erdos359 n - 1 := by
    simp only [A, Nat.card_Icc]
    have hpos := c1_erdos359_pos n
    omega
  calc (c1_consecSums c1_erdos359 n).card
      = (A ∪ B).card := congrArg Finset.card hun
    _ = A.card + B.card := Finset.card_union_of_disjoint hdisj
    _ = (c1_erdos359 n - 1) + B.card := by rw [hAcard]

lemma c5_large_sums_ge_of_lt_prefixSum {m n : ℕ} (hm : 1 ≤ m) (_hmn : m ≤ n)
    (hlt : c1_erdos359 n < c1_prefixSum c1_erdos359 m) :
    n + 1 - m ≤ ((c1_consecSums c1_erdos359 n).filter (fun x => c1_erdos359 n < x)).card := by
  have hsub : (Finset.Icc m n).image (c1_prefixSum c1_erdos359) ⊆
      (c1_consecSums c1_erdos359 n).filter (fun x => c1_erdos359 n < x) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_Icc] at hx
    rcases hx with ⟨v, ⟨hmv, hvn⟩, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · exact c1_consecSums_mono c1_erdos359 hvn (c1_prefixSum_mem_consecSums c1_erdos359 (by omega))
    · have hle := c1_prefixSum_mono c1_erdos359 hmv
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ c5_prefixSum_erdos359_strictMono.injective, Nat.card_Icc] at hcard
  exact hcard

lemma c5_erdos359_add_tail_le_quad {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hlt : c1_erdos359 n < c1_prefixSum c1_erdos359 m) :
    c1_erdos359 n + (n - m) ≤ n * (n + 1) / 2 := by
  have h1 := c1_erdos359_add_large_sums_le_quad n
  have h2 := c5_large_sums_ge_of_lt_prefixSum hm hmn hlt
  have hpos := c1_erdos359_pos n
  omega

lemma c5_lt_of_count {A : ℕ → ℕ} (hA : StrictMono A) (x : ℕ) :
    x < A (c2_count A x) := by
  by_contra hle
  have hAx : A (c2_count A x) ≤ x := by omega
  have hsub : Finset.range (c2_count A x + 1) ⊆
      (Finset.range (x + 1)).filter (fun j => A j ≤ x) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [c4_mem_count_filter_iff hA]
    exact le_trans (hA.monotone (by omega)) hAx
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  change c2_count A x + 1 ≤ c2_count A x at hcard
  omega

lemma c5_le_count_quad (x : ℕ) :
    x ≤ c2_count c1_erdos359 x * (c2_count c1_erdos359 x + 1) / 2 := by
  have hlt := c5_lt_of_count c2_erdos359_strictMono_fun x
  have hle := c1_erdos359_le_quad (c2_count c1_erdos359 x)
  omega

lemma c5_consecSums_le_subset_count (f : ℕ → ℕ) (hf : StrictMono f) (n x : ℕ) :
    (c1_consecSums f n).filter (fun s => s ≤ x) ⊆ c1_consecSums f (c2_count f x) := by
  intro s hs
  rw [Finset.mem_filter, c1_mem_consecSums] at hs
  rcases hs with ⟨⟨u, v, huv, _, rfl⟩, hsx⟩
  have hfv : f (v - 1) ≤ x := by
    have hmono := c1_prefixSum_mono f (by omega : u ≤ v - 1)
    have hstep : c1_prefixSum f v = c1_prefixSum f (v - 1) + f (v - 1) := by
      cases v with
      | zero => omega
      | succ k => simp [c1_prefixSum]
    omega
  have hv_le : v ≤ c2_count f x := by
    have hsub : Finset.range v ⊆ (Finset.range (x + 1)).filter (fun j => f j ≤ x) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [c4_mem_count_filter_iff hf]
      exact le_trans (hf.monotone (by omega : j ≤ v - 1)) hfv
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact hcard
  rw [c1_mem_consecSums]
  exact ⟨u, v, huv, hv_le, rfl⟩

lemma c5_consecSums_concat {f : ℕ → ℕ} {n u v w : ℕ}
    (huv : u < v) (hvw : v < w) (hw : w ≤ n) :
    (c1_prefixSum f v - c1_prefixSum f u) + (c1_prefixSum f w - c1_prefixSum f v) ∈
      c1_consecSums f n := by
  have h1 := c1_prefixSum_mono f (le_of_lt huv)
  have h2 := c1_prefixSum_mono f (le_of_lt hvw)
  rw [c1_mem_consecSums]
  exact ⟨u, w, lt_trans huv hvw, hw, by omega⟩

lemma c5_tendsto_div_of_sublinear_count (A : ℕ → ℕ) (hA : StrictMono A)
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x ≥ X, (c2_count A x : ℝ) ≤ ε * (x : ℝ)) :
    Filter.Tendsto (fun k : ℕ => (A k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop := by
  apply c2_tendsto_div_of_zero_density A hA
  intro C
  by_cases hC : C = 0
  · subst hC
    exact ⟨0, fun x _ => by omega⟩
  · have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨X, hX⟩ := hsub (1 / (C : ℝ)) (div_pos zero_lt_one hCpos)
    refine ⟨X, fun x hx => ?_⟩
    have hle := hX x hx
    have hmul : (C : ℝ) * (c2_count A x : ℝ) ≤ (C : ℝ) * ((1 / (C : ℝ)) * (x : ℝ)) :=
      mul_le_mul_of_nonneg_left hle (le_of_lt hCpos)
    have hcancel : (C : ℝ) * ((1 / (C : ℝ)) * (x : ℝ)) = (x : ℝ) := by field_simp
    rw [hcancel, ← Nat.cast_mul] at hmul
    exact Nat.cast_le.mp hmul

lemma c6_mem_consecSums_self {k : ℕ} (hk : 1 ≤ k) :
    k ∈ c1_consecSums c1_erdos359 k := by
  have hge := c1_erdos359_ge_succ k
  exact c1_erdos359_minimal k hk (by omega)

lemma c6_Icc_subset_consecSums_count (x : ℕ) :
    Finset.Icc 1 x ⊆ c1_consecSums c1_erdos359 (c2_count c1_erdos359 x) := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hlt := c5_lt_of_count c2_erdos359_strictMono_fun x
  exact c1_erdos359_minimal (c2_count c1_erdos359 x) hk.1 (by omega)

lemma c6_erdos359_succ_ge_of_mem {n k : ℕ}
    (hmem : ∀ j, c1_erdos359 n < j → j < k → j ∈ c1_consecSums c1_erdos359 (n + 1)) :
    k ≤ c1_erdos359 (n + 1) := by
  by_contra hlt
  have hst : c1_erdos359 n < c1_erdos359 (n + 1) := c1_erdos359_strictMono (by omega)
  exact c1_erdos359_not_mem (n + 1) (hmem (c1_erdos359 (n + 1)) hst (by omega))

lemma c6_large_sums_ge_of_tail_gt {m n : ℕ} (hmn : m ≤ n)
    (hlt : c1_erdos359 n < c1_prefixSum c1_erdos359 n - c1_prefixSum c1_erdos359 (m - 1)) :
    m ≤ ((c1_consecSums c1_erdos359 n).filter (fun x => c1_erdos359 n < x)).card := by
  let f := fun u => c1_prefixSum c1_erdos359 n - c1_prefixSum c1_erdos359 u
  have hsub : (Finset.range m).image f ⊆
      (c1_consecSums c1_erdos359 n).filter (fun x => c1_erdos359 n < x) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [c1_mem_consecSums]
      exact ⟨u, n, by omega, le_refl n, rfl⟩
    · have hle : c1_prefixSum c1_erdos359 u ≤ c1_prefixSum c1_erdos359 (m - 1) :=
        c1_prefixSum_mono c1_erdos359 (by omega)
      dsimp only [f]
      omega
  have hinj : Set.InjOn f (Finset.range m : Set ℕ) := by
    intro u hu v hv heq
    rw [Finset.mem_coe, Finset.mem_range] at hu hv
    dsimp only [f] at heq
    by_contra hne
    have hpos : ∀ i < n, 0 < c1_erdos359 i := fun i _ => by have := c1_erdos359_pos i; omega
    rcases lt_or_gt_of_ne hne with huv | hvu
    · have h1 := c1_prefixSum_strictMono c1_erdos359 huv (by omega : v ≤ n) hpos
      have h2 := c1_prefixSum_mono c1_erdos359 (by omega : v ≤ n)
      omega
    · have h1 := c1_prefixSum_strictMono c1_erdos359 hvu (by omega : u ≤ n) hpos
      have h2 := c1_prefixSum_mono c1_erdos359 (by omega : u ≤ n)
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  exact hcard

lemma c6_erdos359_add_tail_gt_le_quad {m n : ℕ} (hmn : m ≤ n)
    (hlt : c1_erdos359 n < c1_prefixSum c1_erdos359 n - c1_prefixSum c1_erdos359 (m - 1)) :
    (c1_erdos359 n - 1) + m ≤ n * (n + 1) / 2 := by
  have h1 := c1_erdos359_add_large_sums_le_quad n
  have h2 := c6_large_sums_ge_of_tail_gt hmn hlt
  omega

lemma c6_count_le_of_lt {A : ℕ → ℕ} (hA : StrictMono A) {x k : ℕ} (hlt : x < A k) :
    c2_count A x ≤ k := by
  have hsub : (Finset.range (x + 1)).filter (fun j => A j ≤ x) ⊆ Finset.range k := by
    intro j hj
    rw [c4_mem_count_filter_iff hA] at hj
    rw [Finset.mem_range]
    exact hA.lt_iff_lt.mp (lt_of_le_of_lt hj hlt)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  exact hcard

lemma c6_count_eq_zero_of_lt {A : ℕ → ℕ} (hA : StrictMono A) {x : ℕ} (hlt : x < A 0) :
    c2_count A x = 0 := by
  have h := c6_count_le_of_lt hA hlt
  omega

lemma c6_count_sub_le {A : ℕ → ℕ} (hA : StrictMono A) {x y : ℕ} (hxy : x ≤ y) :
    c2_count A y ≤ c2_count A x + (y - x) := by
  let Sx := (Finset.range (x + 1)).filter (fun j => A j ≤ x)
  let Sy := (Finset.range (y + 1)).filter (fun j => A j ≤ y)
  have hsub : Sx ⊆ Sy := by
    intro j hj
    simp only [Sx, Sy, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, le_trans hj.2 hxy⟩
  have hdiff : (Sy \ Sx).image A ⊆ Finset.Ioc x y := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_sdiff, Sx, Sy, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Ioc] at hv ⊢
    rcases hv with ⟨j, ⟨⟨_, hjy⟩, hnot⟩, rfl⟩
    have hjgt : x < A j := by
      by_contra hle
      have hle' : A j ≤ x := by omega
      have hid : j ≤ A j := hA.id_le j
      exact hnot ⟨by omega, hle'⟩
    exact ⟨hjgt, hjy⟩
  have hcard1 : (Sy \ Sx).card ≤ y - x := by
    calc (Sy \ Sx).card
        = ((Sy \ Sx).image A).card := (Finset.card_image_of_injective _ hA.injective).symm
      _ ≤ (Finset.Ioc x y).card := Finset.card_le_card hdiff
      _ = y - x := Nat.card_Ioc x y
  have hdisj : Disjoint Sx (Sy \ Sx) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_sdiff.mp hj2).2 hj1
  have hunion : Sx ∪ (Sy \ Sx) = Sy := by
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hj | ⟨hj, _⟩)
      · exact hsub hj
      · exact hj
    · intro hj
      by_cases h : j ∈ Sx
      · exact Or.inl h
      · exact Or.inr ⟨hj, h⟩
  have hcard2 : Sx.card + (Sy \ Sx).card = Sy.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change Sy.card ≤ Sx.card + (y - x)
  omega

lemma c6_exists_dyadic_bracket {M x : ℕ} (hx : 2 ^ M ≤ x) :
    ∃ m, M ≤ m ∧ 2 ^ m ≤ x ∧ x < 2 ^ (m + 1) := by
  induction x with
  | zero =>
    have hpos : 0 < 2 ^ M := Nat.pow_pos (by omega)
    omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hx with hEq | hlt
    · refine ⟨M, le_refl M, le_of_eq hEq, ?_⟩
      rw [← hEq, pow_succ]
      have hpos : 0 < 2 ^ M := Nat.pow_pos (by omega)
      omega
    · obtain ⟨m, hmM, hle, hlt'⟩ := ih (by omega)
      by_cases hstep : k + 1 < 2 ^ (m + 1)
      · exact ⟨m, hmM, by omega, hstep⟩
      · refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [pow_succ]
        omega

lemma c6_zero_density_of_dyadic (A : ℕ → ℕ)
    (hdyad : ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, C * c2_count A (2 ^ m) ≤ 2 ^ m) :
    ∀ C : ℕ, ∃ X : ℕ, ∀ x ≥ X, C * c2_count A x ≤ x := by
  intro C
  obtain ⟨M, hM⟩ := hdyad (2 * C)
  refine ⟨2 ^ M, fun x hx => ?_⟩
  obtain ⟨m, hmM, hle, hlt⟩ := c6_exists_dyadic_bracket hx
  have hcnt : c2_count A x ≤ c2_count A (2 ^ (m + 1)) := c3_count_mono A (le_of_lt hlt)
  have hbound : (2 * C) * c2_count A (2 ^ (m + 1)) ≤ 2 ^ (m + 1) := hM (m + 1) (by omega)
  have h2 : 2 * (C * c2_count A x) ≤ 2 * x := by
    calc 2 * (C * c2_count A x)
        = (2 * C) * c2_count A x := by ring
      _ ≤ (2 * C) * c2_count A (2 ^ (m + 1)) := Nat.mul_le_mul_left (2 * C) hcnt
      _ ≤ 2 ^ (m + 1) := hbound
      _ = 2 * 2 ^ m := by rw [pow_succ]; ring
      _ ≤ 2 * x := Nat.mul_le_mul_left 2 hle
  omega

lemma c6_tendsto_div_of_dyadic (A : ℕ → ℕ) (hA : StrictMono A)
    (hdyad : ∀ C : ℕ, ∃ M : ℕ, ∀ m ≥ M, C * c2_count A (2 ^ m) ≤ 2 ^ m) :
    Filter.Tendsto (fun k : ℕ => (A k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop :=
  c2_tendsto_div_of_zero_density A hA (c6_zero_density_of_dyadic A hdyad)

def c2_lenSums (L x : ℕ) : Finset ℕ :=
  ((Finset.range (c2_count c1_erdos359 x)).image
    (fun i => c1_prefixSum c1_erdos359 (i + L) - c1_prefixSum c1_erdos359 i)).filter
    (fun s => s ≤ x)

lemma c2_erdos359_strictMono_fn : StrictMono c1_erdos359 :=
  fun _ _ h => c1_erdos359_strictMono h

lemma c2_erdos359_le_of_lt_count {x i : ℕ} (hi : i < c2_count c1_erdos359 x) :
    c1_erdos359 i ≤ x := by
  by_contra h
  push_neg at h
  have hle := c6_count_le_of_lt c2_erdos359_strictMono_fn h
  omega

lemma c2_lt_count_of_erdos359_le {x i : ℕ} (hi : c1_erdos359 i ≤ x) :
    i < c2_count c1_erdos359 x := by
  have hlt : c1_erdos359 i < c1_erdos359 (c2_count c1_erdos359 x) :=
    lt_of_le_of_lt hi (c5_lt_of_count c2_erdos359_strictMono_fn x)
  exact c2_erdos359_strictMono_fn.lt_iff_lt.mp hlt

lemma c2_count_mono {x y : ℕ} (hxy : x ≤ y) :
    c2_count c1_erdos359 x ≤ c2_count c1_erdos359 y :=
  c6_count_le_of_lt c2_erdos359_strictMono_fn
    (lt_of_le_of_lt hxy (c5_lt_of_count c2_erdos359_strictMono_fn y))

lemma c2_prefixSum_sub_eq_sum_Ico (f : ℕ → ℕ) {u v : ℕ} (huv : u ≤ v) :
    c1_prefixSum f v - c1_prefixSum f u = ∑ j ∈ Finset.Ico u v, f j := by
  rw [c3_prefixSum_eq_sum_range, c3_prefixSum_eq_sum_range, ← Finset.sum_range_add_sum_Ico f huv]
  omega

lemma c2_lenSums_subset_Icc {L x : ℕ} (hL : 1 ≤ L) :
    c2_lenSums L x ⊆ Finset.Icc 1 x := by
  intro s hs
  simp only [c2_lenSums, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hs
  rcases hs with ⟨⟨i, _, rfl⟩, hsx⟩
  have hlt : c1_prefixSum c1_erdos359 i < c1_prefixSum c1_erdos359 (i + L) :=
    c5_prefixSum_erdos359_strictMono (by omega)
  exact Finset.mem_Icc.mpr ⟨by omega, hsx⟩

lemma c2_erdos359_ne_lenSums {L i k : ℕ} (hL : 2 ≤ L) :
    c1_erdos359 k ≠ c1_prefixSum c1_erdos359 (i + L) - c1_prefixSum c1_erdos359 i := by
  intro heq
  rw [c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + L)] at heq
  have hsub : ({i, i + L - 1} : Finset ℕ) ⊆ Finset.Ico i (i + L) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_Ico]
    omega
  have hsum_ge : c1_erdos359 i + c1_erdos359 (i + L - 1) ≤
      ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j := by
    calc c1_erdos359 i + c1_erdos359 (i + L - 1)
        = ∑ j ∈ ({i, i + L - 1} : Finset ℕ), c1_erdos359 j := by
          rw [Finset.sum_pair (by omega)]
      _ ≤ ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j :=
          Finset.sum_le_sum_of_subset hsub
  have hpos : 1 ≤ c1_erdos359 i := by
    have := c1_erdos359_ge_succ i
    omega
  have hlt : c1_erdos359 (i + L - 1) < c1_erdos359 k := by omega
  have hik : i + L - 1 < k := c2_erdos359_strictMono_fn.lt_iff_lt.mp hlt
  exact c3_erdos359_ne_sum_Ico (by omega : i < i + L) (by omega : i + L ≤ k) heq.symm

lemma c2_card_lenSums_le (L x : ℕ) (hL : 1 ≤ L) :
    (c2_lenSums L x).card ≤ c2_count c1_erdos359 (x / L) := by
  have hsub : c2_lenSums L x ⊆ (Finset.range (c2_count c1_erdos359 (x / L))).image
      (fun i => c1_prefixSum c1_erdos359 (i + L) - c1_prefixSum c1_erdos359 i) := by
    intro s hs
    simp only [c2_lenSums, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hs
    rcases hs with ⟨⟨i, _, rfl⟩, hsx⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩
    rw [c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + L)] at hsx
    have hmul : L * c1_erdos359 i ≤ ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j := by
      calc L * c1_erdos359 i
          = ∑ _j ∈ Finset.Ico i (i + L), c1_erdos359 i := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
            congr 1
            omega
        _ ≤ ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j := by
            apply Finset.sum_le_sum
            intro j hj
            exact c2_erdos359_strictMono_fn.monotone (Finset.mem_Ico.mp hj).1
    have hle : c1_erdos359 i ≤ x / L := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < L)]
      rw [mul_comm]
      exact le_trans hmul hsx
    exact c2_lt_count_of_erdos359_le hle
  calc (c2_lenSums L x).card
      ≤ ((Finset.range (c2_count c1_erdos359 (x / L))).image
          (fun i => c1_prefixSum c1_erdos359 (i + L) - c1_prefixSum c1_erdos359 i)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (c2_count c1_erdos359 (x / L))).card := Finset.card_image_le
    _ = c2_count c1_erdos359 (x / L) := Finset.card_range _

lemma c2_covering_sum_lenSums (x : ℕ) :
    x ≤ c2_count c1_erdos359 x +
      ∑ L ∈ Finset.Icc 2 (c2_count c1_erdos359 x), (c2_lenSums L x).card := by
  have hcov : Finset.Icc 1 x ⊆
      (Finset.Icc 1 (c2_count c1_erdos359 x)).biUnion (fun L => c2_lenSums L x) := by
    intro s hs
    have hs_mem := c6_Icc_subset_consecSums_count x hs
    rw [c1_mem_consecSums] at hs_mem
    rcases hs_mem with ⟨u, v, huv, hv, hsum⟩
    refine Finset.mem_biUnion.mpr ⟨v - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [c2_lenSums, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    refine ⟨⟨u, by omega, ?_⟩, (Finset.mem_Icc.mp hs).2⟩
    have huv_eq : u + (v - u) = v := by omega
    rw [huv_eq, hsum]
  have hcard : x ≤ ∑ L ∈ Finset.Icc 1 (c2_count c1_erdos359 x), (c2_lenSums L x).card := by
    calc x = (Finset.Icc 1 x).card := by rw [Nat.card_Icc]; omega
      _ ≤ ((Finset.Icc 1 (c2_count c1_erdos359 x)).biUnion (fun L => c2_lenSums L x)).card :=
        Finset.card_le_card hcov
      _ ≤ ∑ L ∈ Finset.Icc 1 (c2_count c1_erdos359 x), (c2_lenSums L x).card :=
        Finset.card_biUnion_le
  by_cases h0 : c2_count c1_erdos359 x = 0
  · rw [h0] at hcard
    simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty] at hcard
    omega
  · have hsplit : Finset.Icc 1 (c2_count c1_erdos359 x) =
        insert 1 (Finset.Icc 2 (c2_count c1_erdos359 x)) := by
      ext L
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)] at hcard
    have h1 : (c2_lenSums 1 x).card ≤ c2_count c1_erdos359 x := by
      have := c2_card_lenSums_le 1 x (le_refl 1)
      simpa using this
    omega

lemma c2_count_add_biUnion_lenSums_le (K x : ℕ) :
    c2_count c1_erdos359 x +
      ((Finset.Icc 2 K).biUnion (fun L => c2_lenSums L x)).card ≤ x := by
  let E : Finset ℕ := (Finset.range (c2_count c1_erdos359 x)).image c1_erdos359
  let U : Finset ℕ := (Finset.Icc 2 K).biUnion (fun L => c2_lenSums L x)
  have hE_sub : E ⊆ Finset.Icc 1 x := by
    intro s hs
    simp only [E, Finset.mem_image, Finset.mem_range] at hs
    rcases hs with ⟨k, hk, rfl⟩
    have hpos := c1_erdos359_ge_succ k
    exact Finset.mem_Icc.mpr ⟨by omega, c2_erdos359_le_of_lt_count hk⟩
  have hU_sub : U ⊆ Finset.Icc 1 x := by
    intro s hs
    simp only [U, Finset.mem_biUnion, Finset.mem_Icc] at hs
    rcases hs with ⟨L, ⟨hL2, _⟩, hsL⟩
    exact c2_lenSums_subset_Icc (by omega) hsL
  have hdisj : Disjoint E U := by
    rw [Finset.disjoint_left]
    intro s hsE hsU
    simp only [E, Finset.mem_image, Finset.mem_range] at hsE
    rcases hsE with ⟨k, _, rfl⟩
    simp only [U, Finset.mem_biUnion, Finset.mem_Icc, c2_lenSums, Finset.mem_filter,
      Finset.mem_image, Finset.mem_range] at hsU
    rcases hsU with ⟨L, ⟨hL2, _⟩, ⟨i, _, hi⟩, _⟩
    exact c2_erdos359_ne_lenSums hL2 hi.symm
  have hE_card : E.card = c2_count c1_erdos359 x := by
    simp only [E, Finset.card_image_of_injective _ c2_erdos359_strictMono_fn.injective,
      Finset.card_range]
  have hcard : (E ∪ U).card ≤ (Finset.Icc 1 x).card :=
    Finset.card_le_card (Finset.union_subset hE_sub hU_sub)
  rw [Finset.card_union_of_disjoint hdisj, hE_card, Nat.card_Icc] at hcard
  dsimp only [U] at hcard
  omega

lemma c2_tendsto_of_union_lenSums_gap
    (h_cov : ∀ C : ℕ, 0 < C → ∃ X : ℕ, ∀ x ≥ X,
      ∃ K : ℕ, 2 ≤ K ∧
        C * (x - ((Finset.Icc 2 K).biUnion (fun L => c2_lenSums L x)).card) ≤ x) :
    Filter.Tendsto (fun k : ℕ => (c1_erdos359 k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop := by
  apply c5_tendsto_div_of_sublinear_count c1_erdos359 c2_erdos359_strictMono_fn
  intro ε hε
  obtain ⟨C, hC_lt⟩ := exists_nat_one_div_lt hε
  obtain ⟨X, hX⟩ := h_cov (C + 1) (Nat.succ_pos C)
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨K, _, hK⟩ := hX x hx
  have hle_sub : c2_count c1_erdos359 x ≤
      x - ((Finset.Icc 2 K).biUnion (fun L => c2_lenSums L x)).card := by
    have h := c2_count_add_biUnion_lenSums_le K x
    omega
  have hmul_nat : (C + 1) * c2_count c1_erdos359 x ≤ x :=
    le_trans (Nat.mul_le_mul_left (C + 1) hle_sub) hK
  have hmul_real : ((C + 1 : ℕ) : ℝ) * (c2_count c1_erdos359 x : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hmul_nat
  have hCpos : (0 : ℝ) < ((C + 1 : ℕ) : ℝ) := by positivity
  have hdiv : (c2_count c1_erdos359 x : ℝ) ≤ (x : ℝ) * (1 / ((C + 1 : ℕ) : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hCpos, mul_comm]
    exact hmul_real
  have h1 : (1 : ℝ) / ((C + 1 : ℕ) : ℝ) ≤ ε := by
    push_cast
    exact le_of_lt hC_lt
  calc (c2_count c1_erdos359 x : ℝ)
      ≤ (x : ℝ) * (1 / ((C + 1 : ℕ) : ℝ)) := hdiv
    _ ≤ (x : ℝ) * ε := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg x)
    _ = ε * (x : ℝ) := mul_comm _ _

lemma c2_count_sub_quarter_le_half (x : ℕ) :
    c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 4) ≤ (x + 1) / 2 + 1 := by
  set k1 := c2_count c1_erdos359 (x / 4)
  set k2 := c2_count c1_erdos359 (x / 2)
  set k3 := c2_count c1_erdos359 x
  have hk12 : k1 ≤ k2 := c2_count_mono (by omega)
  have hk23 : k2 ≤ k3 := c2_count_mono (by omega)
  by_cases hsmall : k2 ≤ k1 + 1
  · have hsub := c6_count_sub_le c2_erdos359_strictMono_fn (by omega : x / 2 ≤ x)
    omega
  · have hbig : k1 + 1 < k2 := Nat.lt_of_not_ge hsmall
    let E : Finset ℕ := (Finset.Ico k2 k3).image c1_erdos359
    let f2 : ℕ → ℕ := fun i => c1_erdos359 i + c1_erdos359 (i + 1)
    let F : Finset ℕ := (Finset.Ico k1 (k2 - 1)).image f2
    have hE_sub : E ⊆ Finset.Ioc (x / 2) x := by
      intro s hs
      simp only [E, Finset.mem_image, Finset.mem_Ico] at hs
      rcases hs with ⟨k, ⟨hk2, hk3⟩, rfl⟩
      have hgt : x / 2 < c1_erdos359 k :=
        lt_of_lt_of_le (c5_lt_of_count c2_erdos359_strictMono_fn (x / 2))
          (c2_erdos359_strictMono_fn.monotone hk2)
      exact Finset.mem_Ioc.mpr ⟨hgt, c2_erdos359_le_of_lt_count hk3⟩
    have hF_sub : F ⊆ Finset.Ioc (x / 2) x := by
      intro s hs
      simp only [F, Finset.mem_image, Finset.mem_Ico] at hs
      rcases hs with ⟨i, ⟨hi1, hi2⟩, rfl⟩
      have h1 : x / 4 < c1_erdos359 i :=
        lt_of_lt_of_le (c5_lt_of_count c2_erdos359_strictMono_fn (x / 4))
          (c2_erdos359_strictMono_fn.monotone hi1)
      have h2 : c1_erdos359 i < c1_erdos359 (i + 1) :=
        c1_erdos359_strictMono (by omega)
      have h3 : c1_erdos359 i ≤ x / 2 := c2_erdos359_le_of_lt_count (by omega)
      have h4 : c1_erdos359 (i + 1) ≤ x / 2 := c2_erdos359_le_of_lt_count (by omega)
      dsimp only [f2]
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hdisj : Disjoint E F := by
      rw [Finset.disjoint_left]
      intro s hsE hsF
      simp only [E, Finset.mem_image, Finset.mem_Ico] at hsE
      rcases hsE with ⟨k, ⟨hk2, _⟩, rfl⟩
      simp only [F, Finset.mem_image, Finset.mem_Ico] at hsF
      rcases hsF with ⟨i, ⟨_, hi2⟩, hi_eq⟩
      dsimp only [f2] at hi_eq
      exact c3_erdos359_ne_add_adj (by omega : i + 1 < k) hi_eq
    have hf2_mono : StrictMono f2 := fun a b hab =>
      Nat.add_lt_add (c1_erdos359_strictMono hab) (c1_erdos359_strictMono (by omega))
    have hE_card : E.card = k3 - k2 := by
      simp only [E, Finset.card_image_of_injective _ c2_erdos359_strictMono_fn.injective,
        Nat.card_Ico]
    have hF_card : F.card = k2 - 1 - k1 := by
      simp only [F, Finset.card_image_of_injective _ hf2_mono.injective, Nat.card_Ico]
    have hcard : (E ∪ F).card ≤ (Finset.Ioc (x / 2) x).card :=
      Finset.card_le_card (Finset.union_subset hE_sub hF_sub)
    rw [Finset.card_union_of_disjoint hdisj, hE_card, hF_card, Nat.card_Ioc] at hcard
    omega

lemma c2_count_le_two_thirds (x : ℕ) :
    3 * c2_count c1_erdos359 x ≤ 2 * x + 4 * (Nat.log 4 x + 1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 4
    · have h0 : c2_count c1_erdos359 0 = 0 :=
        c6_count_eq_zero_of_lt c2_erdos359_strictMono_fn (by have := c1_erdos359_ge_succ 0; omega)
      have hle : c2_count c1_erdos359 x ≤ x := by
        have := c6_count_sub_le c2_erdos359_strictMono_fn (Nat.zero_le x)
        omega
      omega
    · have hx4 : 4 ≤ x := Nat.le_of_not_lt hx
      have hih := ih (x / 4) (by omega)
      have hshell := c2_count_sub_quarter_le_half x
      have hmono : c2_count c1_erdos359 (x / 4) ≤ c2_count c1_erdos359 x :=
        c2_count_mono (by omega)
      have hlog : Nat.log 4 x = Nat.log 4 (x / 4) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) hx4
      omega

lemma c3_toy_period3_step1 (f : ℕ → ℕ)
    (hper : ∀ n, f (n + 2) = f n + 3)
    (hstep : f 1 = f 0 + 1)
    (h2 : ∀ i k, f k ≠ f i + f (i + 1)) :
    ∃ i k, f k = f i + f (i + 1) + f (i + 2) := by
  have heven : ∀ m, f (2 * m) = f 0 + 3 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hper (2 * m)
      have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2m, h1, ih]
      omega
  have hodd : ∀ m, f (2 * m + 1) = f 0 + 1 + 3 * m := by
    intro m
    induction m with
    | zero => simp [hstep]
    | succ m ih =>
      have h1 := hper (2 * m + 1)
      have h2m : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h2m, h1, ih]
      omega
  have hf1 : f (0 + 1) = f 0 + 1 := hstep
  have hf2 : f (0 + 2) = f 0 + 3 := hper 0
  have hmod : f 0 % 3 = 1 := by
    by_contra hne
    have hcases : f 0 % 3 = 0 ∨ f 0 % 3 = 2 := by omega
    rcases hcases with h0 | h2m
    · have hm := hodd (f 0 / 3)
      have hk := h2 0 (2 * (f 0 / 3) + 1)
      omega
    · have hm := heven ((f 0 + 1) / 3)
      have hk := h2 0 (2 * ((f 0 + 1) / 3))
      omega
  refine ⟨0, 2 * ((2 * f 0 + 4) / 3), ?_⟩
  have hm := heven ((2 * f 0 + 4) / 3)
  omega

lemma c3_toy_no_period3_avoiding_len2_len3 (f : ℕ → ℕ)
    (hmono : StrictMono f) (hper : ∀ n, f (n + 2) = f n + 3)
    (h2 : ∀ i k, f k ≠ f i + f (i + 1)) :
    ∃ i k, f k = f i + f (i + 1) + f (i + 2) := by
  have h01 : f 0 < f 1 := hmono (by omega : 0 < 1)
  have h12 : f 1 < f 2 := hmono (by omega : 1 < 2)
  have hf2 : f 2 = f 0 + 3 := hper 0
  have hcases : f 1 = f 0 + 1 ∨ f 1 = f 0 + 2 := by omega
  rcases hcases with hstep | hstep
  · exact c3_toy_period3_step1 f hper hstep h2
  · have hgper : ∀ n, (fun m => f (m + 1)) (n + 2) = (fun m => f (m + 1)) n + 3 := by
      intro n
      exact hper (n + 1)
    have hgstep : (fun m => f (m + 1)) 1 = (fun m => f (m + 1)) 0 + 1 := by
      change f 2 = f 1 + 1
      omega
    have hg2 : ∀ i k, (fun m => f (m + 1)) k ≠ (fun m => f (m + 1)) i + (fun m => f (m + 1)) (i + 1) := by
      intro i k
      exact h2 (i + 1) (k + 1)
    obtain ⟨i, k, hik⟩ := c3_toy_period3_step1 (fun m => f (m + 1)) hgper hgstep hg2
    exact ⟨i + 1, k + 1, hik⟩

lemma c3_finite_window_no_period3_avoiding_len2_len3 (f : ℕ → ℕ)
    (hmono : StrictMono f) (m : ℕ)
    (hper : ∀ n, m ≤ n → n + 2 ≤ m + 2 * ((2 * f (m + 1) + 4) / 3) + 1 → f (n + 2) = f n + 3)
    (h2 : ∀ i k, f k ≠ f i + f (i + 1)) :
    ∃ i k, f k = f i + f (i + 1) + f (i + 2) := by
  have h01 : f m < f (m + 1) := hmono (by omega : m < m + 1)
  have h12 : f (m + 1) < f (m + 2) := hmono (by omega : m + 1 < m + 2)
  have hfm2 : f (m + 2) = f m + 3 := hper m (le_refl m) (by omega)
  have hstep_cases : f (m + 1) = f m + 1 ∨ f (m + 1) = f m + 2 := by omega
  have hcore : ∀ a : ℕ, (∀ n, a ≤ n → n + 2 ≤ a + 2 * ((2 * f a + 4) / 3) → f (n + 2) = f n + 3) →
      f (a + 1) = f a + 1 → ∃ i k, f k = f i + f (i + 1) + f (i + 2) := by
    intro a hpa hst
    have heven : ∀ j, 2 * j ≤ 2 * ((2 * f a + 4) / 3) → f (a + 2 * j) = f a + 3 * j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := hpa (a + 2 * j) (by omega) (by omega)
        have h2j : a + 2 * (j + 1) = (a + 2 * j) + 2 := by omega
        rw [h2j, h1, ih (by omega)]
        omega
    have hodd : ∀ j, 2 * j + 1 ≤ 2 * ((2 * f a + 4) / 3) → f (a + 2 * j + 1) = f a + 1 + 3 * j := by
      intro j
      induction j with
      | zero => intro _; simpa using hst
      | succ j ih =>
        intro hj
        have h1 := hpa (a + 2 * j + 1) (by omega) (by omega)
        have h2j : a + 2 * (j + 1) + 1 = (a + 2 * j + 1) + 2 := by omega
        rw [h2j, h1, ih (by omega)]
        omega
    have hmod : f a % 3 = 1 := by
      by_contra hne
      have hcases : f a % 3 = 0 ∨ f a % 3 = 2 := by omega
      rcases hcases with h0 | h2m
      · have hm := hodd (f a / 3) (by omega)
        have hk := h2 a (a + 2 * (f a / 3) + 1)
        omega
      · have hm := heven ((f a + 1) / 3) (by omega)
        have hk := h2 a (a + 2 * ((f a + 1) / 3))
        omega
    refine ⟨a, a + 2 * ((2 * f a + 4) / 3), ?_⟩
    have hm := heven ((2 * f a + 4) / 3) (le_refl _)
    have hf2 := hpa a (le_refl a) (by omega)
    omega
  rcases hstep_cases with hst | hst
  · refine hcore m (fun n h1 h2n => hper n h1 (by omega)) hst
  · have hm2 : f (m + 1 + 1) = f (m + 1) + 1 := by
      change f (m + 2) = f (m + 1) + 1
      omega
    refine hcore (m + 1) (fun n h1 h2n => hper n (by omega) (by omega)) hm2

lemma c3_erdos359_no_period3_window (m : ℕ) :
    ∃ n, m ≤ n ∧ n + 2 ≤ m + 2 * ((2 * c1_erdos359 (m + 1) + 4) / 3) + 1 ∧
      c1_erdos359 (n + 2) ≠ c1_erdos359 n + 3 := by
  by_contra h
  have hper : ∀ n, m ≤ n → n + 2 ≤ m + 2 * ((2 * c1_erdos359 (m + 1) + 4) / 3) + 1 →
      c1_erdos359 (n + 2) = c1_erdos359 n + 3 := by
    intro n h1 h2
    by_contra hne
    exact h ⟨n, h1, h2, hne⟩
  have h2 : ∀ i k, c1_erdos359 k ≠ c1_erdos359 i + c1_erdos359 (i + 1) := by
    intro i k heq
    have hne := c2_erdos359_ne_lenSums (L := 2) (i := i) (k := k) (by omega : 2 ≤ 2)
    rw [c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + 2)] at hne
    have hIco : Finset.Ico i (i + 2) = {i, i + 1} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hIco, Finset.sum_pair (by omega : i ≠ i + 1)] at hne
    exact hne heq
  obtain ⟨i, k, hik⟩ := c3_finite_window_no_period3_avoiding_len2_len3
    c1_erdos359 c2_erdos359_strictMono_fn m hper h2
  have hne3 := c2_erdos359_ne_lenSums (L := 3) (i := i) (k := k) (by omega : 2 ≤ 3)
  rw [c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + 3)] at hne3
  have hIco3 : Finset.Ico i (i + 3) = insert i {i + 1, i + 2} := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIco3, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair (by omega : i + 1 ≠ i + 2)] at hne3
  omega

lemma c3_second_moment_count_bound (W : Finset ℕ) (hW : ∀ L ∈ W, 2 ≤ L) (x : ℕ) :
    (∑ L ∈ W, (c2_lenSums L x).card) ^ 2 ≤
      (x - c2_count c1_erdos359 x) *
        (∑ L₁ ∈ W, ∑ L₂ ∈ W, (c2_lenSums L₁ x ∩ c2_lenSums L₂ x).card) := by
  by_cases hWe : W.Nonempty
  · set U : Finset ℕ := W.biUnion (fun L => c2_lenSums L x) with hU_def
    set r : ℕ → ℕ := fun n => (W.filter (fun L => n ∈ c2_lenSums L x)).card with hr_def
    have hM1 : ∑ n ∈ U, r n = ∑ L ∈ W, (c2_lenSums L x).card := by
      simp_rw [hr_def, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [← Finset.card_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hn
      exact Finset.mem_biUnion.mpr ⟨L, hL, hn⟩
    have hM2 : ∑ n ∈ U, (r n) ^ 2 =
        ∑ L₁ ∈ W, ∑ L₂ ∈ W, (c2_lenSums L₁ x ∩ c2_lenSums L₂ x).card := by
      have hsq : ∀ n, (r n) ^ 2 =
          ∑ L₁ ∈ W, ∑ L₂ ∈ W, if n ∈ c2_lenSums L₁ x ∩ c2_lenSums L₂ x then 1 else 0 := by
        intro n
        rw [sq]
        simp only [hr_def, Finset.card_filter]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun L₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun L₂ _ => ?_
        by_cases h1 : n ∈ c2_lenSums L₁ x <;> by_cases h2 : n ∈ c2_lenSums L₂ x <;>
          simp [h1, h2]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L₁ hL₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L₂ _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hn
      exact Finset.mem_biUnion.mpr ⟨L₁, hL₁, (Finset.mem_inter.mp hn).1⟩
    have hcs : (∑ n ∈ U, r n) ^ 2 ≤ U.card * ∑ n ∈ U, (r n) ^ 2 := by
      have hcsZ : ((∑ n ∈ U, (r n : ℤ)) ^ 2 : ℤ) ≤
          (U.card : ℤ) * ∑ n ∈ U, ((r n : ℤ) ^ 2) := by
        have hnn : (0 : ℤ) ≤ ∑ a ∈ U, ∑ b ∈ U, ((r a : ℤ) - (r b : ℤ)) ^ 2 :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
        have hexp : ∑ a ∈ U, ∑ b ∈ U, ((r a : ℤ) - (r b : ℤ)) ^ 2 =
            2 * ((U.card : ℤ) * ∑ n ∈ U, (r n : ℤ) ^ 2 - (∑ n ∈ U, (r n : ℤ)) ^ 2) := by
          have h1 : ∀ a ∈ U, ∑ b ∈ U, ((r a : ℤ) - (r b : ℤ)) ^ 2 =
              (U.card : ℤ) * (r a : ℤ) ^ 2 - 2 * (r a : ℤ) * ∑ b ∈ U, (r b : ℤ) +
                ∑ b ∈ U, (r b : ℤ) ^ 2 := by
            intro a _
            simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1]
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        linarith
      exact_mod_cast hcsZ
    have hU_card : U.card ≤ x - c2_count c1_erdos359 x := by
      set K := W.sup id
      have hsub : U ⊆ (Finset.Icc 2 K).biUnion (fun L => c2_lenSums L x) := by
        intro n hn
        obtain ⟨L, hL, hnL⟩ := Finset.mem_biUnion.mp hn
        refine Finset.mem_biUnion.mpr ⟨L, ?_, hnL⟩
        exact Finset.mem_Icc.mpr ⟨hW L hL, Finset.le_sup (f := id) hL⟩
      have hle := c2_count_add_biUnion_lenSums_le K x
      have hc := Finset.card_le_card hsub
      omega
    rw [← hM1, ← hM2]
    exact hcs.trans (Nat.mul_le_mul_right _ hU_card)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hWe]
    simp

lemma c3_second_moment_shell_bound (W : Finset ℕ) (hW : ∀ L ∈ W, 2 ≤ L) (x : ℕ) :
    (∑ L ∈ W, ((c2_lenSums L x).filter (fun s => x / 2 < s)).card) ^ 2 ≤
      ((x + 1) / 2 - (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 2))) *
        (∑ L₁ ∈ W, ∑ L₂ ∈ W,
          (((c2_lenSums L₁ x).filter (fun s => x / 2 < s)) ∩
            ((c2_lenSums L₂ x).filter (fun s => x / 2 < s))).card) := by
  by_cases hWe : W.Nonempty
  · set S : ℕ → Finset ℕ := fun L => (c2_lenSums L x).filter (fun s => x / 2 < s)
    set U : Finset ℕ := W.biUnion S
    set r : ℕ → ℕ := fun n => (W.filter (fun L => n ∈ S L)).card
    have hM1 : ∑ n ∈ U, r n = ∑ L ∈ W, (S L).card := by
      simp_rw [r, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [← Finset.card_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hn
      exact Finset.mem_biUnion.mpr ⟨L, hL, hn⟩
    have hM2 : ∑ n ∈ U, (r n) ^ 2 = ∑ L₁ ∈ W, ∑ L₂ ∈ W, (S L₁ ∩ S L₂).card := by
      have hsq : ∀ n, (r n) ^ 2 =
          ∑ L₁ ∈ W, ∑ L₂ ∈ W, if n ∈ S L₁ ∩ S L₂ then 1 else 0 := by
        intro n
        rw [sq]
        simp only [r, Finset.card_filter]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun L₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun L₂ _ => ?_
        by_cases h1 : n ∈ S L₁ <;> by_cases h2 : n ∈ S L₂ <;> simp [h1, h2]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L₁ hL₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L₂ _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hn
      exact Finset.mem_biUnion.mpr ⟨L₁, hL₁, (Finset.mem_inter.mp hn).1⟩
    have hcs : (∑ n ∈ U, r n) ^ 2 ≤ U.card * ∑ n ∈ U, (r n) ^ 2 := by
      have hcsZ : ((∑ n ∈ U, (r n : ℤ)) ^ 2 : ℤ) ≤
          (U.card : ℤ) * ∑ n ∈ U, ((r n : ℤ) ^ 2) := by
        have hnn : (0 : ℤ) ≤ ∑ a ∈ U, ∑ b ∈ U, ((r a : ℤ) - (r b : ℤ)) ^ 2 :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
        have hexp : ∑ a ∈ U, ∑ b ∈ U, ((r a : ℤ) - (r b : ℤ)) ^ 2 =
            2 * ((U.card : ℤ) * ∑ n ∈ U, (r n : ℤ) ^ 2 - (∑ n ∈ U, (r n : ℤ)) ^ 2) := by
          have h1 : ∀ a ∈ U, ∑ b ∈ U, ((r a : ℤ) - (r b : ℤ)) ^ 2 =
              (U.card : ℤ) * (r a : ℤ) ^ 2 - 2 * (r a : ℤ) * ∑ b ∈ U, (r b : ℤ) +
                ∑ b ∈ U, (r b : ℤ) ^ 2 := by
            intro a _
            simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1]
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        linarith
      exact_mod_cast hcsZ
    have hU_card : U.card ≤ (x + 1) / 2 - (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 2)) := by
      set k2 := c2_count c1_erdos359 (x / 2)
      set k3 := c2_count c1_erdos359 x
      set E : Finset ℕ := (Finset.Ico k2 k3).image c1_erdos359
      have hE_sub : E ⊆ Finset.Ioc (x / 2) x := by
        intro s hs
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_Ioc]
        refine ⟨?_, c2_erdos359_le_of_lt_count hi.2⟩
        by_contra hle
        have hlt := c2_lt_count_of_erdos359_le (Nat.le_of_not_lt hle)
        omega
      have hU_sub : U ⊆ Finset.Ioc (x / 2) x := by
        intro s hs
        obtain ⟨L, hL, hsL⟩ := Finset.mem_biUnion.mp hs
        rw [Finset.mem_filter] at hsL
        have hIcc := c2_lenSums_subset_Icc (by have := hW L hL; omega) hsL.1
        rw [Finset.mem_Icc] at hIcc
        exact Finset.mem_Ioc.mpr ⟨hsL.2, hIcc.2⟩
      have hdisj : Disjoint E U := by
        rw [Finset.disjoint_left]
        intro s hsE hsU
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hsE
        obtain ⟨L, hL, hsL⟩ := Finset.mem_biUnion.mp hsU
        have hmem : c1_erdos359 k ∈ c2_lenSums L x := (Finset.mem_filter.mp hsL).1
        unfold c2_lenSums at hmem
        rw [Finset.mem_filter] at hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem.1
        exact c2_erdos359_ne_lenSums (hW L hL) hi.symm
      have hcard := Finset.card_le_card (Finset.union_subset hE_sub hU_sub)
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ioc] at hcard
      have hE_card : E.card = k3 - k2 := by
        rw [Finset.card_image_of_injective _ c2_erdos359_strictMono_fn.injective, Nat.card_Ico]
      omega
    rw [← hM1, ← hM2]
    exact hcs.trans (Nat.mul_le_mul_right _ hU_card)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hWe]
    simp

lemma c3_target_of_second_moment_decorrelation
    (hdec : ∀ C : ℕ, 1 ≤ C → ∃ M : ℕ, ∀ m ≥ M, ∃ W : Finset ℕ,
      (∀ L ∈ W, 2 ≤ L) ∧
      0 < (∑ L₁ ∈ W, ∑ L₂ ∈ W, (c2_lenSums L₁ (2 ^ m) ∩ c2_lenSums L₂ (2 ^ m)).card) ∧
      (C - 1) * (2 ^ m) *
          (∑ L₁ ∈ W, ∑ L₂ ∈ W, (c2_lenSums L₁ (2 ^ m) ∩ c2_lenSums L₂ (2 ^ m)).card) ≤
        C * (∑ L ∈ W, (c2_lenSums L (2 ^ m)).card) ^ 2) :
    Filter.Tendsto (fun k : ℕ => (c1_erdos359 k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop := by
  apply c6_tendsto_div_of_dyadic c1_erdos359 c2_erdos359_strictMono_fn
  intro C
  by_cases hC : C = 0
  · refine ⟨0, fun m _ => ?_⟩
    simp [hC]
  · have hC1 : 1 ≤ C := by omega
    obtain ⟨M, hM⟩ := hdec C hC1
    refine ⟨M, fun m hm => ?_⟩
    obtain ⟨W, hW, hM2pos, hineq⟩ := hM m hm
    have hsm := c3_second_moment_count_bound W hW (2 ^ m)
    have hmul : C * (∑ L ∈ W, (c2_lenSums L (2 ^ m)).card) ^ 2 ≤
        C * ((2 ^ m - c2_count c1_erdos359 (2 ^ m)) *
          (∑ L₁ ∈ W, ∑ L₂ ∈ W, (c2_lenSums L₁ (2 ^ m) ∩ c2_lenSums L₂ (2 ^ m)).card)) :=
      Nat.mul_le_mul_left C hsm
    have hchain : (C - 1) * (2 ^ m) *
        (∑ L₁ ∈ W, ∑ L₂ ∈ W, (c2_lenSums L₁ (2 ^ m) ∩ c2_lenSums L₂ (2 ^ m)).card) ≤
        C * (2 ^ m - c2_count c1_erdos359 (2 ^ m)) *
          (∑ L₁ ∈ W, ∑ L₂ ∈ W, (c2_lenSums L₁ (2 ^ m) ∩ c2_lenSums L₂ (2 ^ m)).card) := by
      calc (C - 1) * (2 ^ m) * _ ≤ C * (∑ L ∈ W, (c2_lenSums L (2 ^ m)).card) ^ 2 := hineq
        _ ≤ C * ((2 ^ m - c2_count c1_erdos359 (2 ^ m)) * _) := hmul
        _ = C * (2 ^ m - c2_count c1_erdos359 (2 ^ m)) * _ := by ring
    have hcancel : (C - 1) * (2 ^ m) ≤ C * (2 ^ m - c2_count c1_erdos359 (2 ^ m)) :=
      Nat.le_of_mul_le_mul_right hchain hM2pos
    have hcnt_le : c2_count c1_erdos359 (2 ^ m) ≤ 2 ^ m := by
      have h0 := c2_count_add_biUnion_lenSums_le 2 (2 ^ m)
      omega
    have hcancelZ : ((C : ℤ) - 1) * (2 ^ m : ℤ) ≤
        (C : ℤ) * ((2 ^ m : ℤ) - (c2_count c1_erdos359 (2 ^ m) : ℤ)) := by
      have h1 : (((C - 1) * 2 ^ m : ℕ) : ℤ) ≤
          ((C * (2 ^ m - c2_count c1_erdos359 (2 ^ m)) : ℕ) : ℤ) := by
        exact_mod_cast hcancel
      push_cast [Nat.cast_sub hC1, Nat.cast_sub hcnt_le] at h1
      exact h1
    have hgoalZ : (C : ℤ) * (c2_count c1_erdos359 (2 ^ m) : ℤ) ≤ (2 ^ m : ℤ) := by
      nlinarith
    exact_mod_cast hgoalZ

lemma c3_second_moment_offdiag_split (W : Finset ℕ) (x : ℕ) :
    ∑ L₁ ∈ W, ∑ L₂ ∈ W, (c2_lenSums L₁ x ∩ c2_lenSums L₂ x).card =
      (∑ L ∈ W, (c2_lenSums L x).card) +
        ∑ L₁ ∈ W, ∑ L₂ ∈ W.erase L₁, (c2_lenSums L₁ x ∩ c2_lenSums L₂ x).card := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun L₁ hL₁ => ?_
  rw [← Finset.add_sum_erase _ _ hL₁, Finset.inter_self]

lemma c3_target_of_offdiag_decorrelation
    (hdec : ∀ C : ℕ, 1 ≤ C → ∃ M : ℕ, ∀ m ≥ M, ∃ W : Finset ℕ,
      (∀ L ∈ W, 2 ≤ L) ∧
      0 < (∑ L ∈ W, (c2_lenSums L (2 ^ m)).card) ∧
      (C - 1) * (2 ^ m) *
          ((∑ L ∈ W, (c2_lenSums L (2 ^ m)).card) +
            ∑ L₁ ∈ W, ∑ L₂ ∈ W.erase L₁,
              (c2_lenSums L₁ (2 ^ m) ∩ c2_lenSums L₂ (2 ^ m)).card) ≤
        C * (∑ L ∈ W, (c2_lenSums L (2 ^ m)).card) ^ 2) :
    Filter.Tendsto (fun k : ℕ => (c1_erdos359 k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop := by
  apply c3_target_of_second_moment_decorrelation
  intro C hC
  obtain ⟨M, hM⟩ := hdec C hC
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨W, hW, hM1pos, hineq⟩ := hM m hm
  refine ⟨W, hW, ?_, ?_⟩
  · rw [c3_second_moment_offdiag_split]
    omega
  · rw [c3_second_moment_offdiag_split]
    exact hineq

lemma c3_card_lenSums_ge (L x : ℕ) (hL : 1 ≤ L) :
    c2_count c1_erdos359 (x / L) - (L - 1) ≤ (c2_lenSums L x).card := by
  set k := c2_count c1_erdos359 (x / L)
  set g : ℕ → ℕ := fun i => c1_prefixSum c1_erdos359 (i + L) - c1_prefixSum c1_erdos359 i
  have hg_mono : StrictMono g := by
    intro i j hij
    change c1_prefixSum c1_erdos359 (i + L) - c1_prefixSum c1_erdos359 i <
      c1_prefixSum c1_erdos359 (j + L) - c1_prefixSum c1_erdos359 j
    rw [c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + L),
      c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : j ≤ j + L)]
    have hshift : ∀ a : ℕ, ∑ t ∈ Finset.Ico a (a + L), c1_erdos359 t =
        ∑ d ∈ Finset.range L, c1_erdos359 (a + d) := by
      intro a
      refine Finset.sum_bij (fun t _ => t - a) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Ico] at ht
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_Ico] at ht₁ ht₂
        omega
      · intro d hd
        rw [Finset.mem_range] at hd
        exact ⟨a + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Ico] at ht
        congr 1
        omega
    rw [hshift i, hshift j]
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ ?_
    intro d _
    exact c2_erdos359_strictMono_fn (by omega : i + d < j + d)
  set F : Finset ℕ := (Finset.range (k - (L - 1))).image g
  have hF_sub : F ⊆ c2_lenSums L x := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_range] at hi
    unfold c2_lenSums
    rw [Finset.mem_filter]
    have hk_le : k ≤ c2_count c1_erdos359 x := c2_count_mono (Nat.div_le_self x L)
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
    change c1_prefixSum c1_erdos359 (i + L) - c1_prefixSum c1_erdos359 i ≤ x
    rw [c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + L)]
    have hsum_le : ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j ≤
        ∑ _j ∈ Finset.Ico i (i + L), (x / L) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact c2_erdos359_le_of_lt_count (by omega : j < k)
    calc ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j
        ≤ ∑ _j ∈ Finset.Ico i (i + L), (x / L) := hsum_le
      _ = L * (x / L) := by simp [Nat.card_Ico]
      _ ≤ x := Nat.mul_div_le x L
  have hF_card : F.card = k - (L - 1) := by
    rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_range]
  rw [← hF_card]
  exact Finset.card_le_card hF_sub

lemma c3_second_moment_count_lower_bound (W : Finset ℕ) (hW : ∀ L ∈ W, 2 ≤ L) (x : ℕ) :
    (∑ L ∈ W, (c2_count c1_erdos359 (x / L) - (L - 1))) ^ 2 ≤
      (x - c2_count c1_erdos359 x) *
        (∑ L₁ ∈ W, ∑ L₂ ∈ W, (c2_lenSums L₁ x ∩ c2_lenSums L₂ x).card) := by
  have hsum : ∑ L ∈ W, (c2_count c1_erdos359 (x / L) - (L - 1)) ≤
      ∑ L ∈ W, (c2_lenSums L x).card := by
    refine Finset.sum_le_sum fun L hL => ?_
    exact c3_card_lenSums_ge L x (by have := hW L hL; omega)
  have hsq : (∑ L ∈ W, (c2_count c1_erdos359 (x / L) - (L - 1))) ^ 2 ≤
      (∑ L ∈ W, (c2_lenSums L x).card) ^ 2 :=
    Nat.pow_le_pow_left hsum 2
  exact hsq.trans (c3_second_moment_count_bound W hW x)

lemma c3_harmonic_covering_bound (x : ℕ) :
    x ≤ ∑ L ∈ Finset.Icc 1 (c2_count c1_erdos359 x), c2_count c1_erdos359 (x / L) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hcnt1 : 1 ≤ c2_count c1_erdos359 x := by
      have h0 : c1_erdos359 0 ≤ x := by
        have hle := c1_erdos359_le_quad 0
        omega
      have hlt := c2_lt_count_of_erdos359_le h0
      omega
    have hcov := c2_covering_sum_lenSums x
    have hle_sum : ∑ L ∈ Finset.Icc 2 (c2_count c1_erdos359 x), (c2_lenSums L x).card ≤
        ∑ L ∈ Finset.Icc 2 (c2_count c1_erdos359 x), c2_count c1_erdos359 (x / L) := by
      refine Finset.sum_le_sum fun L hL => ?_
      rw [Finset.mem_Icc] at hL
      exact c2_card_lenSums_le L x (by omega)
    have hIcc : Finset.Icc 1 (c2_count c1_erdos359 x) =
        insert 1 (Finset.Icc 2 (c2_count c1_erdos359 x)) := by
      ext L
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.div_one]
    omega

lemma c3_card_lenSums_shell_ge (L x : ℕ) (hL : 2 ≤ L) :
    c2_count c1_erdos359 (x / L) - c2_count c1_erdos359 (x / (2 * L)) - (L - 1) ≤
      ((c2_lenSums L x).filter (fun s => x / 2 < s)).card := by
  set k1 := c2_count c1_erdos359 (x / (2 * L))
  set k2 := c2_count c1_erdos359 (x / L)
  set k3 := c2_count c1_erdos359 x
  have hk23 : k2 ≤ k3 := c2_count_mono (Nat.div_le_self x L)
  set g : ℕ → ℕ := fun i => c1_prefixSum c1_erdos359 (i + L) - c1_prefixSum c1_erdos359 i
  have hg_mono : StrictMono g := by
    intro i j hij
    change c1_prefixSum c1_erdos359 (i + L) - c1_prefixSum c1_erdos359 i <
      c1_prefixSum c1_erdos359 (j + L) - c1_prefixSum c1_erdos359 j
    rw [c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + L),
      c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : j ≤ j + L)]
    have hshift : ∀ a : ℕ, ∑ t ∈ Finset.Ico a (a + L), c1_erdos359 t =
        ∑ d ∈ Finset.range L, c1_erdos359 (a + d) := by
      intro a
      refine Finset.sum_bij (fun t _ => t - a) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Ico] at ht
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_Ico] at ht₁ ht₂
        omega
      · intro d hd
        rw [Finset.mem_range] at hd
        exact ⟨a + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Ico] at ht
        congr 1
        omega
    rw [hshift i, hshift j]
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ ?_
    intro d _
    exact c2_erdos359_strictMono_fn (by omega : i + d < j + d)
  set F : Finset ℕ := (Finset.Ico k1 (k2 - (L - 1))).image g
  have hF_sub : F ⊆ (c2_lenSums L x).filter (fun s => x / 2 < s) := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter]
    have ha_gt : x / (2 * L) < c1_erdos359 i := by
      by_contra hle
      have hlt := c2_lt_count_of_erdos359_le (Nat.le_of_not_lt hle)
      omega
    have hsum_eq : g i = ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j :=
      c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + L)
    have hg_le : g i ≤ x := by
      rw [hsum_eq]
      have hle_sum : ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j ≤
          ∑ _j ∈ Finset.Ico i (i + L), (x / L) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        exact c2_erdos359_le_of_lt_count (by omega : j < k2)
      calc ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j
          ≤ ∑ _j ∈ Finset.Ico i (i + L), (x / L) := hle_sum
        _ = L * (x / L) := by simp [Nat.card_Ico]
        _ ≤ x := Nat.mul_div_le x L
    have hg_gt : x / 2 < g i := by
      rw [hsum_eq]
      have hge_sum : ∑ _j ∈ Finset.Ico i (i + L), (x / (2 * L) + 1) ≤
          ∑ j ∈ Finset.Ico i (i + L), c1_erdos359 j := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hmono : c1_erdos359 i ≤ c1_erdos359 j :=
          c2_erdos359_strictMono_fn.monotone hj.1
        omega
      have hconst : ∑ _j ∈ Finset.Ico i (i + L), (x / (2 * L) + 1) =
          L * (x / (2 * L) + 1) := by simp [Nat.card_Ico]
      have hmul_gt : x / 2 < L * (x / (2 * L) + 1) := by
        have hdiv : x / (2 * L) = (x / 2) / L := by
          rw [Nat.div_div_eq_div_mul]
        rw [hdiv]
        have hlt := Nat.lt_mul_div_succ (x / 2) (by omega : 0 < L)
        linarith
      omega
    refine ⟨?_, hg_gt⟩
    unfold c2_lenSums
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega : i < k3), rfl⟩, hg_le⟩
  have hF_card : F.card = (k2 - (L - 1)) - k1 := by
    rw [Finset.card_image_of_injective _ hg_mono.injective, Nat.card_Ico]
  have hle := Finset.card_le_card hF_sub
  rw [hF_card] at hle
  omega

lemma c3_count_shell_add_lenL_shell_le (L x : ℕ) (hL : 2 ≤ L) :
    (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 2)) +
      (c2_count c1_erdos359 (x / L) - c2_count c1_erdos359 (x / (2 * L))) ≤
      (x + 1) / 2 + (L - 1) := by
  set k2 := c2_count c1_erdos359 (x / 2)
  set k3 := c2_count c1_erdos359 x
  set E : Finset ℕ := (Finset.Ico k2 k3).image c1_erdos359
  set SL : Finset ℕ := (c2_lenSums L x).filter (fun s => x / 2 < s)
  have hE_sub : E ⊆ Finset.Ioc (x / 2) x := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Ioc]
    refine ⟨?_, c2_erdos359_le_of_lt_count hi.2⟩
    by_contra hle
    have hlt := c2_lt_count_of_erdos359_le (Nat.le_of_not_lt hle)
    omega
  have hSL_sub : SL ⊆ Finset.Ioc (x / 2) x := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hIcc := c2_lenSums_subset_Icc (by omega : 1 ≤ L) hs.1
    rw [Finset.mem_Icc] at hIcc
    exact Finset.mem_Ioc.mpr ⟨hs.2, hIcc.2⟩
  have hdisj : Disjoint E SL := by
    rw [Finset.disjoint_left]
    intro s hsE hsL
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hsE
    have hmem : c1_erdos359 k ∈ c2_lenSums L x := (Finset.mem_filter.mp hsL).1
    unfold c2_lenSums at hmem
    rw [Finset.mem_filter] at hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem.1
    exact c2_erdos359_ne_lenSums hL hi.symm
  have hbound : E.card + SL.card ≤ (x + 1) / 2 := by
    have h1 := Finset.card_le_card (Finset.union_subset hE_sub hSL_sub)
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ioc] at h1
    omega
  have hE_card : E.card = k3 - k2 := by
    rw [Finset.card_image_of_injective _ c2_erdos359_strictMono_fn.injective, Nat.card_Ico]
  have hSL_ge : c2_count c1_erdos359 (x / L) - c2_count c1_erdos359 (x / (2 * L)) - (L - 1) ≤
      SL.card := c3_card_lenSums_shell_ge L x hL
  omega

lemma c3_count_sub_quarter_add_len3_excess (x : ℕ) :
    (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 4)) +
      (((c2_lenSums 3 x).filter (fun s => x / 2 < s)) \
        ((c2_lenSums 2 x).filter (fun s => x / 2 < s))).card ≤
      (x + 1) / 2 + 1 := by
  set k1 := c2_count c1_erdos359 (x / 4)
  set k2 := c2_count c1_erdos359 (x / 2)
  set k3 := c2_count c1_erdos359 x
  have hk12 : k1 ≤ k2 := c2_count_mono (by omega : x / 4 ≤ x / 2)
  have hk23 : k2 ≤ k3 := c2_count_mono (by omega : x / 2 ≤ x)
  set E : Finset ℕ := (Finset.Ico k2 k3).image c1_erdos359
  set S2 : Finset ℕ := (c2_lenSums 2 x).filter (fun s => x / 2 < s)
  set S3 : Finset ℕ := (c2_lenSums 3 x).filter (fun s => x / 2 < s)
  set D : Finset ℕ := S3 \ S2
  have hE_sub : E ⊆ Finset.Ioc (x / 2) x := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Ioc]
    refine ⟨?_, c2_erdos359_le_of_lt_count hi.2⟩
    by_contra hle
    have hlt := c2_lt_count_of_erdos359_le (Nat.le_of_not_lt hle)
    omega
  have hS2_sub : S2 ⊆ Finset.Ioc (x / 2) x := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hIcc := c2_lenSums_subset_Icc (by omega : 1 ≤ 2) hs.1
    rw [Finset.mem_Icc] at hIcc
    exact Finset.mem_Ioc.mpr ⟨hs.2, hIcc.2⟩
  have hD_sub : D ⊆ Finset.Ioc (x / 2) x := by
    intro s hs
    have hs3 : s ∈ S3 := (Finset.mem_sdiff.mp hs).1
    rw [Finset.mem_filter] at hs3
    have hIcc := c2_lenSums_subset_Icc (by omega : 1 ≤ 3) hs3.1
    rw [Finset.mem_Icc] at hIcc
    exact Finset.mem_Ioc.mpr ⟨hs3.2, hIcc.2⟩
  have hdisj_ES2 : Disjoint E S2 := by
    rw [Finset.disjoint_left]
    intro s hsE hs2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hsE
    have hmem : c1_erdos359 k ∈ c2_lenSums 2 x := (Finset.mem_filter.mp hs2).1
    unfold c2_lenSums at hmem
    rw [Finset.mem_filter] at hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem.1
    exact c2_erdos359_ne_lenSums (by omega : 2 ≤ 2) hi.symm
  have hdisj_ED : Disjoint E D := by
    rw [Finset.disjoint_left]
    intro s hsE hsD
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hsE
    have hmem : c1_erdos359 k ∈ c2_lenSums 3 x :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsD).1).1
    unfold c2_lenSums at hmem
    rw [Finset.mem_filter] at hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem.1
    exact c2_erdos359_ne_lenSums (by omega : 2 ≤ 3) hi.symm
  have hdisj_S2D : Disjoint S2 D := Finset.disjoint_sdiff
  have hunion_sub : E ∪ S2 ∪ D ⊆ Finset.Ioc (x / 2) x :=
    Finset.union_subset (Finset.union_subset hE_sub hS2_sub) hD_sub
  have hunion_card : (E ∪ S2 ∪ D).card = E.card + S2.card + D.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ED, hdisj_S2D⟩),
      Finset.card_union_of_disjoint hdisj_ES2]
  have hbound : E.card + S2.card + D.card ≤ (x + 1) / 2 := by
    have h1 := Finset.card_le_card hunion_sub
    rw [hunion_card, Nat.card_Ioc] at h1
    omega
  have hE_card : E.card = k3 - k2 := by
    rw [Finset.card_image_of_injective _ c2_erdos359_strictMono_fn.injective, Nat.card_Ico]
  set g : ℕ → ℕ := fun i => c1_prefixSum c1_erdos359 (i + 2) - c1_prefixSum c1_erdos359 i
  have hg_eq : ∀ i, g i = c1_erdos359 i + c1_erdos359 (i + 1) := by
    intro i
    change c1_prefixSum c1_erdos359 (i + 2) - c1_prefixSum c1_erdos359 i = _
    rw [c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + 2)]
    have hIco : Finset.Ico i (i + 2) = {i, i + 1} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hIco, Finset.sum_pair (by omega : i ≠ i + 1)]
  have hg_mono : StrictMono g := by
    intro i j hij
    rw [hg_eq i, hg_eq j]
    have h1 := c2_erdos359_strictMono_fn hij
    have h2 := c2_erdos359_strictMono_fn (by omega : i + 1 < j + 1)
    omega
  set F : Finset ℕ := (Finset.Ico k1 (k2 - 1)).image g
  have hF_sub : F ⊆ S2 := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter]
    have ha_gt : x / 4 < c1_erdos359 i := by
      by_contra hle
      have hlt := c2_lt_count_of_erdos359_le (Nat.le_of_not_lt hle)
      omega
    have hab : c1_erdos359 i < c1_erdos359 (i + 1) := c2_erdos359_strictMono_fn (by omega : i < i + 1)
    have hb_le : c1_erdos359 (i + 1) ≤ x / 2 := c2_erdos359_le_of_lt_count (by omega : i + 1 < k2)
    have ha_le : c1_erdos359 i ≤ x / 2 := c2_erdos359_le_of_lt_count (by omega : i < k2)
    have hg_gt : x / 2 < g i := by
      rw [hg_eq i]
      omega
    have hg_le : g i ≤ x := by
      rw [hg_eq i]
      omega
    refine ⟨?_, hg_gt⟩
    unfold c2_lenSums
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega : i < k3), rfl⟩, hg_le⟩
  have hF_card : F.card = (k2 - 1) - k1 := by
    rw [Finset.card_image_of_injective _ hg_mono.injective, Nat.card_Ico]
  have hS2_ge : (k2 - 1) - k1 ≤ S2.card := by
    rw [← hF_card]
    exact Finset.card_le_card hF_sub
  omega

lemma c3_count_sub_quarter_add_len3_sub_inter (x : ℕ) :
    (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 4)) +
      (c2_count c1_erdos359 (x / 3) - c2_count c1_erdos359 (x / 6)) ≤
      (x + 1) / 2 + 3 +
        (((c2_lenSums 3 x).filter (fun s => x / 2 < s)) ∩
          ((c2_lenSums 2 x).filter (fun s => x / 2 < s))).card := by
  set S2 := (c2_lenSums 2 x).filter (fun s => x / 2 < s)
  set S3 := (c2_lenSums 3 x).filter (fun s => x / 2 < s)
  have h1 : (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 4)) + (S3 \ S2).card ≤
      (x + 1) / 2 + 1 := c3_count_sub_quarter_add_len3_excess x
  have h2 : c2_count c1_erdos359 (x / 3) - c2_count c1_erdos359 (x / 6) - 2 ≤ S3.card := by
    simpa using c3_card_lenSums_shell_ge 3 x (by omega : 2 ≤ 3)
  have hsplit : (S3 \ S2).card + (S3 ∩ S2).card = S3.card :=
    Finset.card_sdiff_add_card_inter S3 S2
  change (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 4)) +
      (c2_count c1_erdos359 (x / 3) - c2_count c1_erdos359 (x / 6)) ≤
      (x + 1) / 2 + 3 + (S3 ∩ S2).card
  omega

lemma c3_count_sub_quarter_add_biUnion_excess (W : Finset ℕ) (hW : ∀ L ∈ W, 2 ≤ L) (x : ℕ) :
    (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 4)) +
      ((W.biUnion (fun L => (c2_lenSums L x).filter (fun s => x / 2 < s))) \
        ((c2_lenSums 2 x).filter (fun s => x / 2 < s))).card ≤
      (x + 1) / 2 + 1 := by
  set k1 := c2_count c1_erdos359 (x / 4)
  set k2 := c2_count c1_erdos359 (x / 2)
  set k3 := c2_count c1_erdos359 x
  have hk12 : k1 ≤ k2 := c2_count_mono (by omega : x / 4 ≤ x / 2)
  have hk23 : k2 ≤ k3 := c2_count_mono (by omega : x / 2 ≤ x)
  set E : Finset ℕ := (Finset.Ico k2 k3).image c1_erdos359
  set S2 : Finset ℕ := (c2_lenSums 2 x).filter (fun s => x / 2 < s)
  set SW : Finset ℕ := W.biUnion (fun L => (c2_lenSums L x).filter (fun s => x / 2 < s))
  set D : Finset ℕ := SW \ S2
  have hE_sub : E ⊆ Finset.Ioc (x / 2) x := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Ioc]
    refine ⟨?_, c2_erdos359_le_of_lt_count hi.2⟩
    by_contra hle
    have hlt := c2_lt_count_of_erdos359_le (Nat.le_of_not_lt hle)
    omega
  have hS2_sub : S2 ⊆ Finset.Ioc (x / 2) x := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hIcc := c2_lenSums_subset_Icc (by omega : 1 ≤ 2) hs.1
    rw [Finset.mem_Icc] at hIcc
    exact Finset.mem_Ioc.mpr ⟨hs.2, hIcc.2⟩
  have hD_sub : D ⊆ Finset.Ioc (x / 2) x := by
    intro s hs
    have hsW : s ∈ SW := (Finset.mem_sdiff.mp hs).1
    obtain ⟨L, hL, hsL⟩ := Finset.mem_biUnion.mp hsW
    rw [Finset.mem_filter] at hsL
    have hL1 : 1 ≤ L := by have := hW L hL; omega
    have hIcc := c2_lenSums_subset_Icc hL1 hsL.1
    rw [Finset.mem_Icc] at hIcc
    exact Finset.mem_Ioc.mpr ⟨hsL.2, hIcc.2⟩
  have hdisj_ES2 : Disjoint E S2 := by
    rw [Finset.disjoint_left]
    intro s hsE hs2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hsE
    have hmem : c1_erdos359 k ∈ c2_lenSums 2 x := (Finset.mem_filter.mp hs2).1
    unfold c2_lenSums at hmem
    rw [Finset.mem_filter] at hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem.1
    exact c2_erdos359_ne_lenSums (by omega : 2 ≤ 2) hi.symm
  have hdisj_ED : Disjoint E D := by
    rw [Finset.disjoint_left]
    intro s hsE hsD
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hsE
    have hsW : c1_erdos359 k ∈ SW := (Finset.mem_sdiff.mp hsD).1
    obtain ⟨L, hL, hsL⟩ := Finset.mem_biUnion.mp hsW
    have hmem : c1_erdos359 k ∈ c2_lenSums L x := (Finset.mem_filter.mp hsL).1
    unfold c2_lenSums at hmem
    rw [Finset.mem_filter] at hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem.1
    exact c2_erdos359_ne_lenSums (hW L hL) hi.symm
  have hdisj_S2D : Disjoint S2 D := Finset.disjoint_sdiff
  have hunion_sub : E ∪ S2 ∪ D ⊆ Finset.Ioc (x / 2) x :=
    Finset.union_subset (Finset.union_subset hE_sub hS2_sub) hD_sub
  have hunion_card : (E ∪ S2 ∪ D).card = E.card + S2.card + D.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ED, hdisj_S2D⟩),
      Finset.card_union_of_disjoint hdisj_ES2]
  have hbound : E.card + S2.card + D.card ≤ (x + 1) / 2 := by
    have h1 := Finset.card_le_card hunion_sub
    rw [hunion_card, Nat.card_Ioc] at h1
    omega
  have hE_card : E.card = k3 - k2 := by
    rw [Finset.card_image_of_injective _ c2_erdos359_strictMono_fn.injective, Nat.card_Ico]
  set g : ℕ → ℕ := fun i => c1_prefixSum c1_erdos359 (i + 2) - c1_prefixSum c1_erdos359 i
  have hg_eq : ∀ i, g i = c1_erdos359 i + c1_erdos359 (i + 1) := by
    intro i
    change c1_prefixSum c1_erdos359 (i + 2) - c1_prefixSum c1_erdos359 i = _
    rw [c2_prefixSum_sub_eq_sum_Ico c1_erdos359 (by omega : i ≤ i + 2)]
    have hIco : Finset.Ico i (i + 2) = {i, i + 1} := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hIco, Finset.sum_pair (by omega : i ≠ i + 1)]
  have hg_mono : StrictMono g := by
    intro i j hij
    rw [hg_eq i, hg_eq j]
    have h1 := c2_erdos359_strictMono_fn hij
    have h2 := c2_erdos359_strictMono_fn (by omega : i + 1 < j + 1)
    omega
  set F : Finset ℕ := (Finset.Ico k1 (k2 - 1)).image g
  have hF_sub : F ⊆ S2 := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter]
    have ha_gt : x / 4 < c1_erdos359 i := by
      by_contra hle
      have hlt := c2_lt_count_of_erdos359_le (Nat.le_of_not_lt hle)
      omega
    have hab : c1_erdos359 i < c1_erdos359 (i + 1) := c2_erdos359_strictMono_fn (by omega : i < i + 1)
    have hb_le : c1_erdos359 (i + 1) ≤ x / 2 := c2_erdos359_le_of_lt_count (by omega : i + 1 < k2)
    have ha_le : c1_erdos359 i ≤ x / 2 := c2_erdos359_le_of_lt_count (by omega : i < k2)
    have hg_gt : x / 2 < g i := by
      rw [hg_eq i]
      omega
    have hg_le : g i ≤ x := by
      rw [hg_eq i]
      omega
    refine ⟨?_, hg_gt⟩
    unfold c2_lenSums
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega : i < k3), rfl⟩, hg_le⟩
  have hF_card : F.card = (k2 - 1) - k1 := by
    rw [Finset.card_image_of_injective _ hg_mono.injective, Nat.card_Ico]
  have hS2_ge : (k2 - 1) - k1 ≤ S2.card := by
    rw [← hF_card]
    exact Finset.card_le_card hF_sub
  omega

lemma c3_count_add_len3_excess_le_two_thirds (x : ℕ) :
    3 * c2_count c1_erdos359 x +
      3 * (((c2_lenSums 3 x).filter (fun s => x / 2 < s)) \
        ((c2_lenSums 2 x).filter (fun s => x / 2 < s))).card ≤
      2 * x + 4 * (Nat.log 4 x + 2) := by
  have h1 := c3_count_sub_quarter_add_len3_excess x
  have h2 := c2_count_le_two_thirds (x / 4)
  have hlog : Nat.log 4 (x / 4) ≤ Nat.log 4 x := Nat.log_mono_right (Nat.div_le_self x 4)
  have hcnt : c2_count c1_erdos359 (x / 4) ≤ c2_count c1_erdos359 x :=
    c2_count_mono (Nat.div_le_self x 4)
  omega

lemma c3_count_add_telescoped_len3_excess (x : ℕ) :
    3 * c2_count c1_erdos359 x +
      3 * (∑ j ∈ Finset.range (Nat.log 4 x + 1),
        (((c2_lenSums 3 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s)) \
          ((c2_lenSums 2 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))).card) ≤
      2 * x + 6 * (Nat.log 4 x + 1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 4
    · have hlog : Nat.log 4 x = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hx)
      rw [hlog]
      simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one]
      have h1 := c3_count_sub_quarter_add_len3_excess x
      have hq : x / 4 = 0 := by omega
      have h0 : c2_count c1_erdos359 0 = 0 :=
        c6_count_eq_zero_of_lt c2_erdos359_strictMono_fn (by
          have hpos : 0 < c1_erdos359 0 := by
            have hle := c2_count_add_biUnion_lenSums_le 2 0
            by_contra hc
            have hz : c1_erdos359 0 = 0 := by omega
            have hlt := c2_lt_count_of_erdos359_le (x := 0) (i := 0) (by omega)
            omega
          exact hpos)
      rw [hq, h0] at h1
      omega
    · have hx4 : 4 ≤ x := by omega
      have hlt : x / 4 < x := Nat.div_lt_self (by omega) (by omega)
      have hlog : Nat.log 4 x = Nat.log 4 (x / 4) + 1 := by
        rw [Nat.log_eq_iff (by omega)]
        have hbase := Nat.pow_log_le_self 4 (by omega : x / 4 ≠ 0)
        have htop := Nat.lt_pow_succ_log_self (by omega : 1 < 4) (x / 4)
        constructor
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
      have hih := ih (x / 4) hlt
      have hstep := c3_count_sub_quarter_add_len3_excess x
      have hcnt : c2_count c1_erdos359 (x / 4) ≤ c2_count c1_erdos359 x :=
        c2_count_mono (Nat.div_le_self x 4)
      have hsum_split :
          ∑ j ∈ Finset.range (Nat.log 4 x + 1),
            (((c2_lenSums 3 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s)) \
              ((c2_lenSums 2 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))).card =
          (((c2_lenSums 3 x).filter (fun s => x / 2 < s)) \
            ((c2_lenSums 2 x).filter (fun s => x / 2 < s))).card +
          ∑ j ∈ Finset.range (Nat.log 4 (x / 4) + 1),
            (((c2_lenSums 3 ((x / 4) / 4 ^ j)).filter (fun s => ((x / 4) / 4 ^ j) / 2 < s)) \
              ((c2_lenSums 2 ((x / 4) / 4 ^ j)).filter (fun s => ((x / 4) / 4 ^ j) / 2 < s))).card := by
        rw [hlog, Finset.sum_range_succ']
        simp only [pow_zero, Nat.div_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdiv : x / 4 ^ (j + 1) = (x / 4) / 4 ^ j := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [hdiv]
      rw [hsum_split, hlog]
      omega

lemma c3_count_add_telescoped_biUnion_excess (W : Finset ℕ) (hW : ∀ L ∈ W, 2 ≤ L) (x : ℕ) :
    3 * c2_count c1_erdos359 x +
      3 * (∑ j ∈ Finset.range (Nat.log 4 x + 1),
        ((W.biUnion (fun L => (c2_lenSums L (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))) \
          ((c2_lenSums 2 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))).card) ≤
      2 * x + 6 * (Nat.log 4 x + 1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 4
    · have hlog : Nat.log 4 x = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hx)
      rw [hlog]
      simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one]
      have h1 := c3_count_sub_quarter_add_biUnion_excess W hW x
      have hq : x / 4 = 0 := by omega
      have h0 : c2_count c1_erdos359 0 = 0 :=
        c6_count_eq_zero_of_lt c2_erdos359_strictMono_fn (by
          have hpos : 0 < c1_erdos359 0 := by
            have hle := c2_count_add_biUnion_lenSums_le 2 0
            by_contra hc
            have hz : c1_erdos359 0 = 0 := by omega
            have hlt := c2_lt_count_of_erdos359_le (x := 0) (i := 0) (by omega)
            omega
          exact hpos)
      rw [hq, h0] at h1
      omega
    · have hx4 : 4 ≤ x := by omega
      have hlt : x / 4 < x := Nat.div_lt_self (by omega) (by omega)
      have hlog : Nat.log 4 x = Nat.log 4 (x / 4) + 1 := by
        rw [Nat.log_eq_iff (by omega)]
        have hbase := Nat.pow_log_le_self 4 (by omega : x / 4 ≠ 0)
        have htop := Nat.lt_pow_succ_log_self (by omega : 1 < 4) (x / 4)
        constructor
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
      have hih := ih (x / 4) hlt
      have hstep := c3_count_sub_quarter_add_biUnion_excess W hW x
      have hcnt : c2_count c1_erdos359 (x / 4) ≤ c2_count c1_erdos359 x :=
        c2_count_mono (Nat.div_le_self x 4)
      have hsum_split :
          ∑ j ∈ Finset.range (Nat.log 4 x + 1),
            ((W.biUnion (fun L => (c2_lenSums L (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))) \
              ((c2_lenSums 2 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))).card =
          ((W.biUnion (fun L => (c2_lenSums L x).filter (fun s => x / 2 < s))) \
            ((c2_lenSums 2 x).filter (fun s => x / 2 < s))).card +
          ∑ j ∈ Finset.range (Nat.log 4 (x / 4) + 1),
            ((W.biUnion (fun L => (c2_lenSums L ((x / 4) / 4 ^ j)).filter (fun s => ((x / 4) / 4 ^ j) / 2 < s))) \
              ((c2_lenSums 2 ((x / 4) / 4 ^ j)).filter (fun s => ((x / 4) / 4 ^ j) / 2 < s))).card := by
        rw [hlog, Finset.sum_range_succ']
        simp only [pow_zero, Nat.div_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdiv : x / 4 ^ (j + 1) = (x / 4) / 4 ^ j := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [hdiv]
      rw [hsum_split, hlog]
      omega

lemma c3_count_le_of_telescoped_excess (W : Finset ℕ) (hW : ∀ L ∈ W, 2 ≤ L) (D x : ℕ)
    (hexcess : x ≤ D * ∑ j ∈ Finset.range (Nat.log 4 x + 1),
      ((W.biUnion (fun L => (c2_lenSums L (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))) \
        ((c2_lenSums 2 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))).card) :
    3 * D * c2_count c1_erdos359 x + 3 * x ≤ 2 * D * x + 6 * D * (Nat.log 4 x + 1) := by
  have htel := c3_count_add_telescoped_biUnion_excess W hW x
  nlinarith

lemma c3_four_adic_sum_ge (x : ℕ) :
    4 * x ≤ 3 * (∑ j ∈ Finset.range (Nat.log 4 x + 1), x / 4 ^ j) + 3 * (Nat.log 4 x + 1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 4
    · have hlog : Nat.log 4 x = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hx)
      rw [hlog]
      simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one]
      omega
    · have hlt : x / 4 < x := Nat.div_lt_self (by omega) (by omega)
      have hlog : Nat.log 4 x = Nat.log 4 (x / 4) + 1 := by
        rw [Nat.log_eq_iff (by omega)]
        have hbase := Nat.pow_log_le_self 4 (by omega : x / 4 ≠ 0)
        have htop := Nat.lt_pow_succ_log_self (by omega : 1 < 4) (x / 4)
        constructor
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
      have hih := ih (x / 4) hlt
      have hsplit : ∑ j ∈ Finset.range (Nat.log 4 x + 1), x / 4 ^ j =
          x + ∑ j ∈ Finset.range (Nat.log 4 (x / 4) + 1), (x / 4) / 4 ^ j := by
        rw [hlog, Finset.sum_range_succ']
        simp only [pow_zero, Nat.div_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hsplit, hlog]
      omega

lemma c3_count_lt_two_thirds_of_uniform_shell_excess
    (W : Finset ℕ) (hW : ∀ L ∈ W, 2 ≤ L) (D C : ℕ)
    (hstep : ∀ y : ℕ, y ≤ D * ((W.biUnion (fun L => (c2_lenSums L y).filter (fun s => y / 2 < s))) \
      ((c2_lenSums 2 y).filter (fun s => y / 2 < s))).card + C) (x : ℕ) :
    3 * D * c2_count c1_erdos359 x + 4 * x ≤
      2 * D * x + (6 * D + 3 * C + 3) * (Nat.log 4 x + 1) := by
  have htel := c3_count_add_telescoped_biUnion_excess W hW x
  have hgeom := c3_four_adic_sum_ge x
  have hsum_le : ∑ j ∈ Finset.range (Nat.log 4 x + 1), x / 4 ^ j ≤
      D * (∑ j ∈ Finset.range (Nat.log 4 x + 1),
        ((W.biUnion (fun L => (c2_lenSums L (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))) \
          ((c2_lenSums 2 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))).card) +
        C * (Nat.log 4 x + 1) := by
    calc ∑ j ∈ Finset.range (Nat.log 4 x + 1), x / 4 ^ j
        ≤ ∑ j ∈ Finset.range (Nat.log 4 x + 1),
            (D * ((W.biUnion (fun L => (c2_lenSums L (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))) \
              ((c2_lenSums 2 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))).card + C) :=
          Finset.sum_le_sum fun j _ => hstep (x / 4 ^ j)
      _ = D * (∑ j ∈ Finset.range (Nat.log 4 x + 1),
            ((W.biUnion (fun L => (c2_lenSums L (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))) \
              ((c2_lenSums 2 (x / 4 ^ j)).filter (fun s => (x / 4 ^ j) / 2 < s))).card) +
          C * (Nat.log 4 x + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            smul_eq_mul, mul_comm C]
  nlinarith

lemma c4_target_of_no_positive_peak_density
    (h_no_peak : ∀ (Q p : ℕ), 1 ≤ p → p ≤ Q →
      (∃ Y₀ : ℕ, ∀ y ≥ Y₀, Q * c2_count c1_erdos359 y ≤ (p + 1) * y) →
      ¬ (∀ N : ℕ, ∃ x ≥ N, p * x ≤ Q * c2_count c1_erdos359 x)) :
    Filter.Tendsto (fun k : ℕ => (c1_erdos359 k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop := by
  classical
  rw [c3_tendsto_div_iff_zero_density c1_erdos359 c2_erdos359_strictMono_fn]
  intro C
  by_contra hC
  push Not at hC
  have hC1 : 1 ≤ C := by
    by_contra h0
    have hC0 : C = 0 := by omega
    subst hC0
    obtain ⟨x, _, hx⟩ := hC 0
    simp at hx
  let S : Finset ℕ := (Finset.Icc 1 C).filter
    (fun q => ∀ N : ℕ, ∃ x ≥ N, q * x ≤ C * c2_count c1_erdos359 x)
  have h1S : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, hC1⟩, ?_⟩
    intro N
    obtain ⟨x, hxN, hx⟩ := hC N
    exact ⟨x, hxN, by omega⟩
  have hne : S.Nonempty := ⟨1, h1S⟩
  let p := S.max' hne
  have hpS : p ∈ S := Finset.max'_mem S hne
  have hp_mem : p ∈ Finset.Icc 1 C := (Finset.mem_filter.mp hpS).1
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem).1
  have hpC : p ≤ C := (Finset.mem_Icc.mp hp_mem).2
  have hp_inf : ∀ N : ℕ, ∃ x ≥ N, p * x ≤ C * c2_count c1_erdos359 x :=
    (Finset.mem_filter.mp hpS).2
  have henv : ∃ Y₀ : ℕ, ∀ y ≥ Y₀, C * c2_count c1_erdos359 y ≤ (p + 1) * y := by
    by_cases hlt : p + 1 ≤ C
    · have hnot : p + 1 ∉ S := by
        intro hmem
        have hle := Finset.le_max' S (p + 1) hmem
        omega
      have hnot_inf : ¬ (∀ N : ℕ, ∃ x ≥ N, (p + 1) * x ≤ C * c2_count c1_erdos359 x) := by
        intro hinf
        apply hnot
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hlt⟩, hinf⟩
      push Not at hnot_inf
      obtain ⟨Y₀, hY₀⟩ := hnot_inf
      exact ⟨Y₀, fun y hy => le_of_lt (hY₀ y hy)⟩
    · refine ⟨0, fun y _ => ?_⟩
      have hle : c2_count c1_erdos359 y ≤ y := by
        have h0 : c2_count c1_erdos359 0 = 0 :=
          c6_count_eq_zero_of_lt c2_erdos359_strictMono_fn (by have := c1_erdos359_pos 0; omega)
        have hsub := c6_count_sub_le c2_erdos359_strictMono_fn (Nat.zero_le y)
        omega
      have hp_eq : p = C := by omega
      nlinarith
  exact h_no_peak C p hp1 hpC henv hp_inf

lemma c5_residue_max_shell_bound (q : ℕ) (hq : 1 ≤ q) (W : Finset ℕ)
    (hW : ∀ L ∈ W, 2 ≤ L) (x : ℕ) :
    (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 2)) +
      ∑ r ∈ Finset.range q,
        W.sup (fun L => ((c2_lenSums L x).filter (fun s => x / 2 < s ∧ s % q = r)).card) ≤
      x - x / 2 := by
  let A_shell : Finset ℕ :=
    (Finset.Ico (c2_count c1_erdos359 (x / 2)) (c2_count c1_erdos359 x)).image c1_erdos359
  have hA_card : A_shell.card = c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 2) := by
    rw [Finset.card_image_of_injective _ c2_erdos359_strictMono_fn.injective, Nat.card_Ico]
  have hA_sub : A_shell ⊆ Finset.Ioc (x / 2) x := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Ioc]
    refine ⟨?_, c2_erdos359_le_of_lt_count hi.2⟩
    by_contra hle
    push_neg at hle
    have hlt := c2_lt_count_of_erdos359_le hle
    omega
  have hper_r : ∀ r ∈ Finset.range q,
      (A_shell.filter (fun s => s % q = r)).card +
        W.sup (fun L => ((c2_lenSums L x).filter (fun s => x / 2 < s ∧ s % q = r)).card) ≤
      ((Finset.Ioc (x / 2) x).filter (fun s => s % q = r)).card := by
    intro r _
    have hA_r_le : (A_shell.filter (fun s => s % q = r)).card ≤
        ((Finset.Ioc (x / 2) x).filter (fun s => s % q = r)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hA_sub)
    have hsup : W.sup (fun L => ((c2_lenSums L x).filter (fun s => x / 2 < s ∧ s % q = r)).card) ≤
        ((Finset.Ioc (x / 2) x).filter (fun s => s % q = r)).card -
          (A_shell.filter (fun s => s % q = r)).card := by
      refine Finset.sup_le ?_
      intro L hL
      have hL2 : 2 ≤ L := hW L hL
      have hL_sub : (c2_lenSums L x).filter (fun s => x / 2 < s ∧ s % q = r) ⊆
          (Finset.Ioc (x / 2) x).filter (fun s => s % q = r) := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        have hIcc := c2_lenSums_subset_Icc (L := L) (x := x) (by omega) hs.1
        rw [Finset.mem_Icc] at hIcc
        exact ⟨Finset.mem_Ioc.mpr ⟨hs.2.1, hIcc.2⟩, hs.2.2⟩
      have hdisj : Disjoint (A_shell.filter (fun s => s % q = r))
          ((c2_lenSums L x).filter (fun s => x / 2 < s ∧ s % q = r)) := by
        rw [Finset.disjoint_left]
        intro s hsA hsL
        rw [Finset.mem_filter] at hsA hsL
        rcases Finset.mem_image.mp hsA.1 with ⟨k, _, rfl⟩
        unfold c2_lenSums at hsL
        rw [Finset.mem_filter] at hsL
        rcases Finset.mem_image.mp hsL.1.1 with ⟨i, _, hi⟩
        exact c2_erdos359_ne_lenSums hL2 hi.symm
      have hunion_sub : A_shell.filter (fun s => s % q = r) ∪
          (c2_lenSums L x).filter (fun s => x / 2 < s ∧ s % q = r) ⊆
          (Finset.Ioc (x / 2) x).filter (fun s => s % q = r) :=
        Finset.union_subset (Finset.filter_subset_filter _ hA_sub) hL_sub
      have hcard := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      omega
    omega
  have hsum := Finset.sum_le_sum hper_r
  rw [Finset.sum_add_distrib] at hsum
  have hA_fib : A_shell.card =
      ∑ r ∈ Finset.range q, (A_shell.filter (fun s => s % q = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun s _ => Finset.mem_range.mpr (Nat.mod_lt s (by omega)))
  have hI_fib : (Finset.Ioc (x / 2) x).card =
      ∑ r ∈ Finset.range q, ((Finset.Ioc (x / 2) x).filter (fun s => s % q = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun s _ => Finset.mem_range.mpr (Nat.mod_lt s (by omega)))
  rw [← hA_fib, hA_card, ← hI_fib, Nat.card_Ioc] at hsum
  exact hsum

lemma c5_greedy_mem_or_lenSums {x m : ℕ} (hm1 : 1 ≤ m) (hmx : m ≤ x) :
    (∃ k < c2_count c1_erdos359 x, c1_erdos359 k = m) ∨
      ∃ L ∈ Finset.Icc 2 (c2_count c1_erdos359 x), m ∈ c2_lenSums L x := by
  set n := c2_count c1_erdos359 x
  have hxn : x < c1_erdos359 n := by
    by_contra hle
    have hlt := c2_lt_count_of_erdos359_le (Nat.not_lt.mp hle)
    omega
  have hmem : m ∈ c1_consecSums c1_erdos359 n :=
    c1_erdos359_minimal n hm1 (by omega)
  unfold c1_consecSums at hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨u, v⟩, huv, hsum⟩
  dsimp only at hsum
  unfold c1_pairSet at huv
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at huv
  have hu : u < v := huv.2
  have hv : v ≤ n := by omega
  by_cases hL : v - u = 1
  · left
    refine ⟨u, by omega, ?_⟩
    have hv_eq : v = u + 1 := by omega
    rw [hv_eq] at hsum
    have hps : c1_prefixSum c1_erdos359 (u + 1) = c1_prefixSum c1_erdos359 u + c1_erdos359 u := by
      rfl
    omega
  · right
    refine ⟨v - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    unfold c2_lenSums
    rw [Finset.mem_filter]
    refine ⟨?_, hmx⟩
    rw [Finset.mem_image]
    refine ⟨u, Finset.mem_range.mpr (by omega), ?_⟩
    have hv_eq : u + (v - u) = v := by omega
    rw [hv_eq]
    exact hsum

lemma c5_greedy_shell_partition (x : ℕ) :
    (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 2)) +
      ((Finset.Icc 2 (c2_count c1_erdos359 x)).biUnion
        (fun L => (c2_lenSums L x).filter (fun s => x / 2 < s))).card =
      x - x / 2 := by
  let A_shell : Finset ℕ :=
    (Finset.Ico (c2_count c1_erdos359 (x / 2)) (c2_count c1_erdos359 x)).image c1_erdos359
  let U_shell : Finset ℕ :=
    (Finset.Icc 2 (c2_count c1_erdos359 x)).biUnion
      (fun L => (c2_lenSums L x).filter (fun s => x / 2 < s))
  have hA_card : A_shell.card = c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 2) := by
    rw [Finset.card_image_of_injective _ c2_erdos359_strictMono_fn.injective, Nat.card_Ico]
  have hdisj : Disjoint A_shell U_shell := by
    rw [Finset.disjoint_left]
    intro s hsA hsU
    rcases Finset.mem_image.mp hsA with ⟨k, _, rfl⟩
    rcases Finset.mem_biUnion.mp hsU with ⟨L, hL, hsL⟩
    have hL2 : 2 ≤ L := (Finset.mem_Icc.mp hL).1
    rw [Finset.mem_filter] at hsL
    unfold c2_lenSums at hsL
    rw [Finset.mem_filter] at hsL
    rcases Finset.mem_image.mp hsL.1.1 with ⟨i, _, hi⟩
    exact c2_erdos359_ne_lenSums hL2 hi.symm
  have hunion : A_shell ∪ U_shell = Finset.Ioc (x / 2) x := by
    ext m
    simp only [Finset.mem_union, Finset.mem_Ioc]
    constructor
    · intro hm
      rcases hm with hmA | hmU
      · rcases Finset.mem_image.mp hmA with ⟨i, hi, rfl⟩
        rw [Finset.mem_Ico] at hi
        refine ⟨?_, c2_erdos359_le_of_lt_count hi.2⟩
        by_contra hle
        have hlt := c2_lt_count_of_erdos359_le (Nat.not_lt.mp hle)
        omega
      · rcases Finset.mem_biUnion.mp hmU with ⟨L, hL, hmL⟩
        have hL2 : 2 ≤ L := (Finset.mem_Icc.mp hL).1
        rw [Finset.mem_filter] at hmL
        have hIcc := c2_lenSums_subset_Icc (L := L) (x := x) (by omega) hmL.1
        rw [Finset.mem_Icc] at hIcc
        exact ⟨hmL.2, hIcc.2⟩
    · intro ⟨hgt, hle⟩
      rcases c5_greedy_mem_or_lenSums (by omega) hle with ⟨k, hk, rfl⟩ | ⟨L, hL, hmL⟩
      · left
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨?_, hk⟩, rfl⟩
        by_contra hlt
        have hk' := c2_erdos359_le_of_lt_count (Nat.lt_of_not_ge hlt)
        omega
      · right
        exact Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_filter.mpr ⟨hmL, hgt⟩⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hA_card, Nat.card_Ioc] at hcard
  exact hcard

lemma c5_target_of_greedy_peak_union_bound
    (h_greedy_cover : ∀ (Q p : ℕ), 1 ≤ p → p ≤ Q →
      (∃ Y₀ : ℕ, ∀ y ≥ Y₀, Q * c2_count c1_erdos359 y ≤ (p + 1) * y) →
      ∃ N : ℕ, ∀ x ≥ N,
        4 * Q * ((x - x / 2) -
          ((Finset.Icc 2 (c2_count c1_erdos359 x)).biUnion
            (fun L => (c2_lenSums L x).filter (fun s => x / 2 < s))).card) +
        4 * Q * ((x / 2 - x / 4) -
          ((Finset.Icc 2 (c2_count c1_erdos359 (x / 2))).biUnion
            (fun L => (c2_lenSums L (x / 2)).filter (fun s => (x / 2) / 2 < s))).card) <
        (3 * p - 1) * x) :
    Filter.Tendsto (fun k : ℕ => (c1_erdos359 k : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop := by
  refine c4_target_of_no_positive_peak_density ?_
  intro Q p hp hpQ h_env h_peak
  rcases h_env with ⟨Y₀, hY₀⟩
  rcases h_greedy_cover Q p hp hpQ ⟨Y₀, hY₀⟩ with ⟨N, hN⟩
  rcases h_peak (max N (4 * Y₀)) with ⟨x, hx, hpx⟩
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hxY : Y₀ ≤ x / 4 := by
    have : 4 * Y₀ ≤ x := le_trans (le_max_right _ _) hx
    omega
  have hbound := hN x hxN
  have hp1 := c5_greedy_shell_partition x
  have hp2 := c5_greedy_shell_partition (x / 2)
  have hdiv : (x / 2) / 2 = x / 4 := by omega
  rw [hdiv] at hp2
  have hsub1 : (x - x / 2) -
      ((Finset.Icc 2 (c2_count c1_erdos359 x)).biUnion
        (fun L => (c2_lenSums L x).filter (fun s => x / 2 < s))).card =
      c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 2) := by omega
  have hsub2 : (x / 2 - x / 4) -
      ((Finset.Icc 2 (c2_count c1_erdos359 (x / 2))).biUnion
        (fun L => (c2_lenSums L (x / 2)).filter (fun s => (x / 2) / 2 < s))).card =
      c2_count c1_erdos359 (x / 2) - c2_count c1_erdos359 (x / 4) := by
    rw [hdiv]
    omega
  rw [hsub1, hsub2] at hbound
  have hm1 : c2_count c1_erdos359 (x / 4) ≤ c2_count c1_erdos359 (x / 2) :=
    c2_count_mono (by omega)
  have hm2 : c2_count c1_erdos359 (x / 2) ≤ c2_count c1_erdos359 x :=
    c2_count_mono (by omega)
  have hquarter : Q * c2_count c1_erdos359 (x / 4) ≤ (p + 1) * (x / 4) := hY₀ (x / 4) hxY
  have h4q : 4 * (Q * c2_count c1_erdos359 (x / 4)) ≤ (p + 1) * x := by
    have h1 : 4 * ((p + 1) * (x / 4)) ≤ (p + 1) * x := by
      have : 4 * (x / 4) ≤ x := by omega
      nlinarith
    nlinarith
  have h4x : 4 * p * x ≤ 4 * (Q * c2_count c1_erdos359 x) := by nlinarith
  have htel : 4 * Q * (c2_count c1_erdos359 x - c2_count c1_erdos359 (x / 2)) +
      4 * Q * (c2_count c1_erdos359 (x / 2) - c2_count c1_erdos359 (x / 4)) +
      4 * (Q * c2_count c1_erdos359 (x / 4)) =
      4 * (Q * c2_count c1_erdos359 x) := by
    zify [hm1, hm2]
    ring
  have h3p : (3 * p - 1) * x + (p + 1) * x = 4 * p * x := by
    have h3 : 3 * p - 1 + (p + 1) = 4 * p := by omega
    calc
      (3 * p - 1) * x + (p + 1) * x = (3 * p - 1 + (p + 1)) * x := (Nat.add_mul _ _ _).symm
      _ = 4 * p * x := by rw [h3]
  omega
