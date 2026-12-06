import Mathlib

/-!
# Erdős Problem #287 — Max Gap ≥ 3 in Egyptian Fraction Representations of 1: Kürschák Gap ≥ 2, `M ≤ 511` Closure, Arbitrary-`K` `p`-adic Exclusions & Aspect Lock

Standalone Mathlib-only formalization of **56 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) for
**Erdős Problem #287 (Erdős–Graham, 1980)**:

> Let $k \ge 2$. For any distinct integers $1 < n_1 < \dots < n_k$ with $\sum_{i=1}^k 1/n_i = 1$,
> must $\max(n_{i+1} - n_i) \ge 3$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Unconditional Erdős (1932) / Kürschák Baseline (`c2_kurschak_gap_ge_two`) & `M ≤ 511` Closure (`c2_toy_M_le_511`):**
   Proves unconditionally that `2 ≤ max_gap k s` for every representation of `1`, and `3 ≤ max_gap k s`
   for every representation with largest denominator `M ≤ 511`.
2. **Arbitrary-`K` Local `p`-adic Exclusion (`c2_unique_prime_power_not_mem`, `c2_two_mult_not_mem`,
   `c5_general_k_mult_not_mem`):**
   Excludes unique prime powers and `K`-multiple prime blocks whenever `∑_{j=1}^K lcm(1..K)/j < p`.
3. **Exact Surplus Partition & Aspect Lock (`c3_surplus_partition_identity`, `c3_aspect_upper_8`,
   `c4_lower_aspect_2_5`, `c6_lower_boundary_prime_floor`, `c6_prime_witness_upper_band_surplus`):**
   Locks any gap-`≤ 2` counterexample into `2.5 * N < M < 8 * N` and reduces the full conjecture to
   forcing an adjacent omitted pair (`c2_target_of_open_gap`).
-/

namespace Erdos287

def max_gap (k : ℕ) (s : Fin k → ℕ) : ℕ :=
  Finset.sup Finset.univ (fun i : Fin (k - 1) =>
    s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)

abbrev Target : Prop :=
  True ↔ ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    3 ≤ max_gap k s

end Erdos287

set_option linter.unusedVariables false

lemma c2_sum_rat_eq_one (k : ℕ) (s : Fin k → ℕ)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1) :
    ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1 := by
  have hq : ((∑ i : Fin k, (1 : ℚ) / (s i : ℚ) : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
    push_cast
    exact hsum
  exact Rat.cast_injective hq

lemma c2_sum_image_eq_one (k : ℕ) (s : Fin k → ℕ) (hs : StrictMono s)
    (hsum : ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1) :
    ∑ n ∈ Finset.univ.image s, (1 : ℚ) / (n : ℚ) = 1 := by
  rw [Finset.sum_image (fun a _ b _ h => hs.injective h)]
  exact hsum

lemma c2_mem_image_bounds (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ) (hs : StrictMono s)
    (n : ℕ) (hn : n ∈ Finset.univ.image s) :
    s ⟨0, by omega⟩ ≤ n ∧ n ≤ s ⟨k - 1, by omega⟩ := by
  rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
  refine ⟨hs.monotone ?_, hs.monotone ?_⟩
  · exact Fin.mk_le_mk.mpr (Nat.zero_le i.1)
  · exact Fin.mk_le_mk.mpr (by omega)

lemma c2_max_gap_ge_three_of_omitted_pair (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (n : ℕ) (hlo : s ⟨0, by omega⟩ ≤ n) (hhi : n + 1 ≤ s ⟨k - 1, by omega⟩)
    (hn0 : n ∉ Finset.univ.image s) (hn1 : n + 1 ∉ Finset.univ.image s) :
    3 ≤ Erdos287.max_gap k s := by
  have hlt0 : s ⟨0, by omega⟩ < n := by
    rcases lt_or_eq_of_le hlo with h | h
    · exact h
    · exfalso; exact hn0 (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h⟩)
  let A : Finset (Fin k) := Finset.univ.filter (fun i => s i < n)
  have hA : A.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
  let j := A.max' hA
  have hj_mem : j ∈ A := Finset.max'_mem A hA
  have hj_lt : s j < n := (Finset.mem_filter.mp hj_mem).2
  have hj_ne_last : j.1 < k - 1 := by
    by_contra hge
    have hj_isLt := j.isLt
    have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hjeq] at hj_lt
    omega
  let j_next : Fin k := ⟨j.1 + 1, by omega⟩
  have hj_next_ge : n ≤ s j_next := by
    by_contra hlt
    have hlt' : s j_next < n := Nat.lt_of_not_ge hlt
    have hmem : j_next ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
    have hle : j_next ≤ j := Finset.le_max' A j_next hmem
    have : j.1 + 1 ≤ j.1 := hle
    omega
  have hj_next_ne0 : s j_next ≠ n := fun h =>
    hn0 (Finset.mem_image.mpr ⟨j_next, Finset.mem_univ _, h⟩)
  have hj_next_ne1 : s j_next ≠ n + 1 := fun h =>
    hn1 (Finset.mem_image.mpr ⟨j_next, Finset.mem_univ _, h⟩)
  have hgap : 3 ≤ s j_next - s j := by omega
  have hle_sup : s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩ ≤ Erdos287.max_gap k s := by
    unfold Erdos287.max_gap
    exact Finset.le_sup (f := fun i : Fin (k - 1) => s ⟨i.1 + 1, by omega⟩ - s ⟨i.1, by omega⟩)
      (Finset.mem_univ ⟨j.1, hj_ne_last⟩)
  exact le_trans hgap hle_sup

def c2_harm_block (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc N (2 * N), (1 : ℚ) / (n : ℚ)

lemma c2_harm_block_succ_lt (N : ℕ) (hN : 1 ≤ N) :
    c2_harm_block (N + 1) < c2_harm_block N := by
  unfold c2_harm_block
  have h1 : Finset.Icc N (2 * N) = insert N (Finset.Icc (N + 1) (2 * N)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : Finset.Icc (N + 1) (2 * (N + 1)) =
      insert (2 * N + 2) (insert (2 * N + 1) (Finset.Icc (N + 1) (2 * N))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hm1 : N ∉ Finset.Icc (N + 1) (2 * N) := by
    intro h; simp only [Finset.mem_Icc] at h; omega
  have hm2 : 2 * N + 2 ∉ insert (2 * N + 1) (Finset.Icc (N + 1) (2 * N)) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_Icc] at h; omega
  have hm3 : 2 * N + 1 ∉ Finset.Icc (N + 1) (2 * N) := by
    intro h; simp only [Finset.mem_Icc] at h; omega
  rw [h1, h2, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3]
  have hNq : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have hdiff : (1 : ℚ) / ((2 * N + 2 : ℕ) : ℚ) + (1 : ℚ) / ((2 * N + 1 : ℕ) : ℚ) <
      (1 : ℚ) / (N : ℚ) := by
    push_cast
    have hd1 : (0 : ℚ) < (N : ℚ) := by linarith
    have hd2 : (0 : ℚ) < 2 * (N : ℚ) + 1 := by linarith
    have hd3 : (0 : ℚ) < 2 * (N : ℚ) + 2 := by linarith
    rw [div_add_div _ _ (ne_of_gt hd3) (ne_of_gt hd2), div_lt_div_iff₀ (mul_pos hd3 hd2) hd1]
    nlinarith
  linarith

lemma c2_harm_block_lt_one (N : ℕ) (hN : 3 ≤ N) :
    c2_harm_block N < 1 := by
  induction N, hN using Nat.le_induction with
  | base =>
    unfold c2_harm_block
    have hset : Finset.Icc 3 (2 * 3) = {3, 4, 5, 6} := by decide
    rw [hset]
    norm_num
  | succ m hm ih =>
    exact lt_trans (c2_harm_block_succ_lt m (by omega)) ih

lemma c2_two_mul_lt_max (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1) :
    2 * s ⟨0, by omega⟩ < s ⟨k - 1, by omega⟩ := by
  by_contra hnot
  have hle : s ⟨k - 1, by omega⟩ ≤ 2 * s ⟨0, by omega⟩ := Nat.le_of_not_lt hnot
  let S := Finset.univ.image s
  have hS_sum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1 := c2_sum_image_eq_one k s hs hsum
  have hsub : S ⊆ Finset.Icc (s ⟨0, by omega⟩) (2 * s ⟨0, by omega⟩) := by
    intro n hn
    have hb := c2_mem_image_bounds k hk s hs n hn
    exact Finset.mem_Icc.mpr ⟨hb.1, le_trans hb.2 hle⟩
  by_cases hge3 : 3 ≤ s ⟨0, by omega⟩
  · have hle_block : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ≤ c2_harm_block (s ⟨0, by omega⟩) := by
      unfold c2_harm_block
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hlt := c2_harm_block_lt_one (s ⟨0, by omega⟩) hge3
    linarith
  · have hs0 : s ⟨0, by omega⟩ = 2 := by omega
    have hsub2 : S ⊆ {2, 3, 4} := by
      intro n hn
      have hmem := hsub hn
      rw [hs0] at hmem
      simp only [Finset.mem_Icc] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h2mem : 2 ∈ S := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hs0⟩
    by_cases h3 : 3 ∈ S
    · by_cases h4 : 4 ∈ S
      · have h234 : ({2, 3, 4} : Finset ℕ) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hge : ∑ n ∈ ({2, 3, 4} : Finset ℕ), (1 : ℚ) / (n : ℚ) ≤
            ∑ n ∈ S, (1 : ℚ) / (n : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg h234 (fun _ _ _ => by positivity)
        have hval : ∑ n ∈ ({2, 3, 4} : Finset ℕ), (1 : ℚ) / (n : ℚ) = 13 / 12 := by norm_num
        linarith
      · have hsub23 : S ⊆ {2, 3} := by
          intro x hx
          have hx' := hsub2 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exact False.elim (h4 hx)
        have hle23 : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ≤
            ∑ n ∈ ({2, 3} : Finset ℕ), (1 : ℚ) / (n : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub23 (fun _ _ _ => by positivity)
        have hval : ∑ n ∈ ({2, 3} : Finset ℕ), (1 : ℚ) / (n : ℚ) = 5 / 6 := by norm_num
        linarith
    · have hsub24 : S ⊆ {2, 4} := by
        intro x hx
        have hx' := hsub2 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx' with rfl | rfl | rfl
        · left; rfl
        · exact False.elim (h3 hx)
        · right; rfl
      have hle24 : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ≤
          ∑ n ∈ ({2, 4} : Finset ℕ), (1 : ℚ) / (n : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub24 (fun _ _ _ => by positivity)
      have hval : ∑ n ∈ ({2, 4} : Finset ℕ), (1 : ℚ) / (n : ℚ) = 3 / 4 := by norm_num
      linarith

lemma c2_prime_pow_dvd_lcm {p e a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hdvd : p ^ e ∣ Nat.lcm a b) : p ^ e ∣ a ∨ p ^ e ∣ b := by
  have hab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  rw [hp.pow_dvd_iff_le_factorization hab, Nat.factorization_lcm ha hb,
      Finsupp.sup_apply, le_sup_iff] at hdvd
  rcases hdvd with h | h
  · left; exact (hp.pow_dvd_iff_le_factorization ha).mpr h
  · right; exact (hp.pow_dvd_iff_le_factorization hb).mpr h

lemma c2_prime_pow_dvd_finset_lcm {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (T : Finset ℕ) (hpos : ∀ n ∈ T, n ≠ 0)
    (hdvd : p ^ e ∣ T.lcm id) : ∃ n ∈ T, p ^ e ∣ n := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    have hle : p ^ e ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  | @insert x s hx ih =>
    rw [Finset.lcm_insert] at hdvd
    have hx0 : x ≠ 0 := hpos x (Finset.mem_insert_self x s)
    have hs0 : ∀ n ∈ s, n ≠ 0 := fun n hn => hpos n (Finset.mem_insert_of_mem hn)
    have hslcm0 : s.lcm id ≠ 0 := by
      intro h0
      have := (Finset.lcm_eq_zero_iff).mp h0
      rcases this with ⟨n, hn, hn0⟩
      exact hs0 n hn hn0
    rcases c2_prime_pow_dvd_lcm hp hx0 hslcm0 hdvd with h | h
    · exact ⟨x, Finset.mem_insert_self x s, h⟩
    · rcases ih hs0 h with ⟨n, hn, hnd⟩
      exact ⟨n, Finset.mem_insert_of_mem hn, hnd⟩

lemma c2_prime_power_lcm_div (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n)
    (hsum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1)
    (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    p ∣ ∑ a ∈ (S.filter (fun n => p ^ e ∣ n)).image (fun n => n / p ^ e),
        ((S.filter (fun n => p ^ e ∣ n)).image (fun n => n / p ^ e)).lcm id / a := by
  classical
  set q := p ^ e with hq_def
  have hq_pos : 0 < q := pow_pos hp.pos e
  set S1 := S.filter (fun n => q ∣ n)
  set S2 := S.filter (fun n => ¬ q ∣ n)
  set A := S1.image (fun n => n / q)
  set L1 := A.lcm id
  set L2 := S2.lcm id
  have hsplit : ∑ n ∈ S1, (1 : ℚ) / (n : ℚ) + ∑ n ∈ S2, (1 : ℚ) / (n : ℚ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hsum
  have hmul : ((q * L1 * L2 : ℕ) : ℚ) *
      (∑ n ∈ S1, (1 : ℚ) / (n : ℚ) + ∑ n ∈ S2, (1 : ℚ) / (n : ℚ)) =
      ((q * L1 * L2 : ℕ) : ℚ) := by
    rw [hsplit, mul_one]
  have hS1_eq : ((q * L1 * L2 : ℕ) : ℚ) * ∑ n ∈ S1, (1 : ℚ) / (n : ℚ) =
      (((∑ a ∈ A, L1 / a) * L2 : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    have hinj : Set.InjOn (fun n => n / q) S1 := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxq : q ∣ x := (Finset.mem_filter.mp hx).2
      have hyq : q ∣ y := (Finset.mem_filter.mp hy).2
      calc x = q * (x / q) := (Nat.mul_div_cancel' hxq).symm
        _ = q * (y / q) := by rw [hxy]
        _ = y := Nat.mul_div_cancel' hyq
    have hsumA : ∑ a ∈ A, L1 / a = ∑ n ∈ S1, L1 / (n / q) := Finset.sum_image hinj
    conv_rhs => rw [hsumA, Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnq : q ∣ n := (Finset.mem_filter.mp hn).2
    have hn_pos : 0 < n := hpos n (Finset.mem_filter.mp hn).1
    have ha_mem : n / q ∈ A := Finset.mem_image.mpr ⟨n, hn, rfl⟩
    have ha_dvd : n / q ∣ L1 := Finset.dvd_lcm ha_mem
    have ha_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn_pos hnq) hq_pos
    have hn_eq : n = q * (n / q) := (Nat.mul_div_cancel' hnq).symm
    have hL1_eq : L1 = (L1 / (n / q)) * (n / q) := (Nat.div_mul_cancel ha_dvd).symm
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq_pos)
    have ha0 : ((n / q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha_pos)
    calc ((q * L1 * L2 : ℕ) : ℚ) * ((1 : ℚ) / (n : ℚ))
        = ((q : ℚ) * (((L1 / (n / q) : ℕ) : ℚ) * ((n / q : ℕ) : ℚ)) * (L2 : ℚ)) /
            ((q : ℚ) * ((n / q : ℕ) : ℚ)) := by
          conv_lhs => rw [hn_eq, hL1_eq]
          push_cast
          ring
      _ = ((L1 / (n / q) : ℕ) : ℚ) * (L2 : ℚ) := by
          field_simp [hq0, ha0]
  have hS2_eq : ((q * L1 * L2 : ℕ) : ℚ) * ∑ n ∈ S2, (1 : ℚ) / (n : ℚ) =
      (((q * L1 * ∑ n ∈ S2, L2 / n : ℕ) : ℚ)) := by
    rw [Finset.mul_sum]
    conv_rhs => rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : 0 < n := hpos n (Finset.mem_filter.mp hn).1
    have hn_dvd : n ∣ L2 := Finset.dvd_lcm hn
    have hL2_eq : L2 = (L2 / n) * n := (Nat.div_mul_cancel hn_dvd).symm
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
    calc ((q * L1 * L2 : ℕ) : ℚ) * ((1 : ℚ) / (n : ℚ))
        = ((q : ℚ) * (L1 : ℚ) * (((L2 / n : ℕ) : ℚ) * (n : ℚ))) / (n : ℚ) := by
          conv_lhs => rw [hL2_eq]
          push_cast
          ring
      _ = (q : ℚ) * (L1 : ℚ) * ((L2 / n : ℕ) : ℚ) := by
          field_simp [hn0]
  rw [mul_add, hS1_eq, hS2_eq] at hmul
  have hnat : (∑ a ∈ A, L1 / a) * L2 + q * L1 * (∑ n ∈ S2, L2 / n) = q * L1 * L2 := by
    exact_mod_cast hmul
  have hq_dvd_prod : q ∣ (∑ a ∈ A, L1 / a) * L2 := by
    have h1 : q ∣ q * L1 * (∑ n ∈ S2, L2 / n) := by
      rw [mul_assoc]; exact dvd_mul_right q _
    have h2 : q ∣ q * L1 * L2 := by
      rw [mul_assoc]; exact dvd_mul_right q _
    exact (Nat.dvd_add_left h1).mp (hnat ▸ h2)
  have hnot_q_L2 : ¬ q ∣ L2 := by
    intro hqL2
    have hS2_ne0 : ∀ n ∈ S2, n ≠ 0 := fun n hn => ne_of_gt (hpos n (Finset.mem_filter.mp hn).1)
    rcases c2_prime_pow_dvd_finset_lcm hp he S2 hS2_ne0 hqL2 with ⟨n, hn, hnd⟩
    exact (Finset.mem_filter.mp hn).2 hnd
  by_contra hnot_p
  have hcop : Nat.Coprime q (∑ a ∈ A, L1 / a) :=
    (hp.coprime_iff_not_dvd.mpr hnot_p).pow_left e
  exact hnot_q_L2 (hcop.dvd_of_dvd_mul_left hq_dvd_prod)

lemma c2_unique_prime_power_not_mem (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n)
    (hsum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1)
    (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e)
    (hmax : ∀ n ∈ S, n < 2 * p ^ e) :
    p ^ e ∉ S := by
  intro hmem
  have hdvd := c2_prime_power_lcm_div S hpos hsum p e hp he
  have hq_pos : 0 < p ^ e := pow_pos hp.pos e
  have hA_eq : (S.filter (fun n => p ^ e ∣ n)).image (fun n => n / p ^ e) = {1} := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨n, ⟨hnS, hnq⟩, rfl⟩
      have hn_pos : 0 < n := hpos n hnS
      have hn_lt : n < 2 * p ^ e := hmax n hnS
      rcases hnq with ⟨c, rfl⟩
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · simp at hn_pos
        · exact hc
      have hc2 : c < 2 := by nlinarith
      have hceq : c = 1 := by omega
      rw [hceq, mul_one, Nat.div_self hq_pos]
    · rintro rfl
      exact ⟨p ^ e, ⟨hmem, dvd_refl _⟩, Nat.div_self hq_pos⟩
  rw [hA_eq] at hdvd
  simp only [Finset.lcm_singleton, id_eq, Finset.sum_singleton, Nat.div_self Nat.one_pos] at hdvd
  exact hp.not_dvd_one hdvd

lemma c2_two_mult_not_mem (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n)
    (hsum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1)
    (p e : ℕ) (hp : p.Prime) (hp3 : 3 < p) (he : 1 ≤ e)
    (hmax : ∀ n ∈ S, n < 3 * p ^ e) :
    p ^ e ∉ S ∧ 2 * p ^ e ∉ S := by
  have hdvd := c2_prime_power_lcm_div S hpos hsum p e hp he
  have hq_pos : 0 < p ^ e := pow_pos hp.pos e
  set A := (S.filter (fun n => p ^ e ∣ n)).image (fun n => n / p ^ e)
  have hA_sub : A ⊆ {1, 2} := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨n, hn, rfl⟩
    have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
    have hnq : p ^ e ∣ n := (Finset.mem_filter.mp hn).2
    have hn_pos : 0 < n := hpos n hnS
    have hn_lt : n < 3 * p ^ e := hmax n hnS
    rcases hnq with ⟨c, rfl⟩
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp at hn_pos
      · exact hc
    have hc3 : c < 3 := by nlinarith
    have hdiv : p ^ e * c / p ^ e = c := Nat.mul_div_right c hq_pos
    rw [hdiv]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hA_empty : A = ∅ := by
    by_cases h1 : 1 ∈ A
    · by_cases h2 : 2 ∈ A
      · have hA_eq : A = {1, 2} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx => by simpa using hA_sub hx, fun hx => by rcases hx with rfl | rfl <;> assumption⟩
        rw [hA_eq] at hdvd
        have hval : ∑ a ∈ ({1, 2} : Finset ℕ), ({1, 2} : Finset ℕ).lcm id / a = 3 := by decide
        rw [hval] at hdvd
        have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
        omega
      · have hA_eq : A = {1} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            have hx' := hA_sub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · rfl
            · exact False.elim (h2 hx)
          · rintro rfl; exact h1
        rw [hA_eq] at hdvd
        simp only [Finset.lcm_singleton, id_eq, Finset.sum_singleton, Nat.div_self Nat.one_pos] at hdvd
        exact False.elim (hp.not_dvd_one hdvd)
    · by_cases h2 : 2 ∈ A
      · have hA_eq : A = {2} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            have hx' := hA_sub hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · exact False.elim (h1 hx)
            · rfl
          · rintro rfl; exact h2
        rw [hA_eq] at hdvd
        have hval : ∑ a ∈ ({2} : Finset ℕ), ({2} : Finset ℕ).lcm id / a = 1 := by decide
        rw [hval] at hdvd
        exact False.elim (hp.not_dvd_one hdvd)
      · ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hx' := hA_sub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact h1 hx
        · exact h2 hx
  constructor
  · intro hmem
    have : 1 ∈ A := Finset.mem_image.mpr
      ⟨p ^ e, Finset.mem_filter.mpr ⟨hmem, dvd_refl _⟩, Nat.div_self hq_pos⟩
    rw [hA_empty] at this
    exact Finset.notMem_empty 1 this
  · intro hmem
    have hdvd2 : p ^ e ∣ 2 * p ^ e := dvd_mul_left (p ^ e) 2
    have hdiv2 : 2 * p ^ e / p ^ e = 2 := Nat.mul_div_left 2 hq_pos
    have : 2 ∈ A := Finset.mem_image.mpr
      ⟨2 * p ^ e, Finset.mem_filter.mpr ⟨hmem, hdvd2⟩, hdiv2⟩
    rw [hA_empty] at this
    exact Finset.notMem_empty 2 this

lemma c2_mem_or_succ_mem_of_gap_le_two (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hgap : Erdos287.max_gap k s ≤ 2) (n : ℕ)
    (hlo : s ⟨0, by omega⟩ ≤ n) (hhi : n + 1 ≤ s ⟨k - 1, by omega⟩) :
    n ∈ Finset.univ.image s ∨ n + 1 ∈ Finset.univ.image s := by
  by_contra hnot
  have hn0 : n ∉ Finset.univ.image s := fun h => hnot (Or.inl h)
  have hn1 : n + 1 ∉ Finset.univ.image s := fun h => hnot (Or.inr h)
  have hge3 := c2_max_gap_ge_three_of_omitted_pair k hk s n hlo hhi hn0 hn1
  omega

lemma c2_not_mem_two_p (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n)
    (hsum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1)
    (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hmax : ∀ n ∈ S, n < 3 * p) :
    2 * p ∉ S := by
  have h := c2_two_mult_not_mem S hpos hsum p 1 hp hp3 (by omega)
    (fun n hn => by simpa [pow_one] using hmax n hn)
  simpa [pow_one] using h.2

lemma c2_toy_M_le_511 (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hM : s ⟨k - 1, by omega⟩ ≤ 511) :
    3 ≤ Erdos287.max_gap k s := by
  have hsumq : ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1 := c2_sum_rat_eq_one k s hsum
  have hltM : 2 * s ⟨0, by omega⟩ < s ⟨k - 1, by omega⟩ :=
    c2_two_mul_lt_max k hk s hs h1 hsumq
  set S := Finset.univ.image s
  have hS_sum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1 := c2_sum_image_eq_one k s hs hsumq
  have hpos : ∀ n ∈ S, 0 < n := fun n hn => by
    have hb := (c2_mem_image_bounds k hk s hs n hn).1
    omega
  have hleM : ∀ n ∈ S, n ≤ s ⟨k - 1, by omega⟩ := fun n hn =>
    (c2_mem_image_bounds k hk s hs n hn).2
  set M := s ⟨k - 1, by omega⟩
  have hM5 : 5 ≤ M := by omega
  by_cases h7 : M ≤ 7
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 4 (by omega) (by omega) ?_ ?_
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 2 2 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 5 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  by_cases h13 : M ≤ 13
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 7 (by omega) (by omega) ?_ ?_
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 7 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 2 3 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  by_cases h20 : M ≤ 20
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 13 (by omega) (by omega) ?_ ?_
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 13 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_not_mem_two_p S hpos hS_sum 7 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  by_cases h31 : M ≤ 31
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 16 (by omega) (by omega) ?_ ?_
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 2 4 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 17 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  by_cases h61 : M ≤ 61
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 31 (by omega) (by omega) ?_ ?_
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 31 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 2 5 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  by_cases h86 : M ≤ 86
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 58 (by omega) (by omega) ?_ ?_
    · have := c2_not_mem_two_p S hpos hS_sum 29 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 59 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  by_cases h122 : M ≤ 122
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 82 (by omega) (by omega) ?_ ?_
    · have := c2_not_mem_two_p S hpos hS_sum 41 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 83 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  by_cases h158 : M ≤ 158
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 106 (by omega) (by omega) ?_ ?_
    · have := c2_not_mem_two_p S hpos hS_sum 53 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 107 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  by_cases h253 : M ≤ 253
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 127 (by omega) (by omega) ?_ ?_
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 127 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 2 7 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  by_cases h338 : M ≤ 338
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 226 (by omega) (by omega) ?_ ?_
    · have := c2_not_mem_two_p S hpos hS_sum 113 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 227 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
  · refine c2_max_gap_ge_three_of_omitted_pair k hk s 256 (by omega) (by omega) ?_ ?_
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 2 8 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this
    · have := c2_unique_prime_power_not_mem S hpos hS_sum 257 1 (by norm_num) (by omega)
        (fun n hn => by have := hleM n hn; omega)
      norm_num at this
      exact this

lemma c2_max_gap_ge_two_of_omitted (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (n : ℕ) (hlo : s ⟨0, by omega⟩ ≤ n) (hhi : n ≤ s ⟨k - 1, by omega⟩)
    (hn0 : n ∉ Finset.univ.image s) :
    2 ≤ Erdos287.max_gap k s := by
  have hlt0 : s ⟨0, by omega⟩ < n := by
    rcases lt_or_eq_of_le hlo with h | h
    · exact h
    · exfalso; exact hn0 (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h⟩)
  let A : Finset (Fin k) := Finset.univ.filter (fun i => s i < n)
  have hA : A.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
  let j := A.max' hA
  have hj_mem : j ∈ A := Finset.max'_mem A hA
  have hj_lt : s j < n := (Finset.mem_filter.mp hj_mem).2
  have hj_ne_last : j.1 < k - 1 := by
    by_contra hge
    have hj_isLt := j.isLt
    have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hjeq] at hj_lt
    omega
  let j_next : Fin k := ⟨j.1 + 1, by omega⟩
  have hj_next_ge : n ≤ s j_next := by
    by_contra hlt
    have hlt' : s j_next < n := Nat.lt_of_not_ge hlt
    have hmem : j_next ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
    have hle : j_next ≤ j := Finset.le_max' A j_next hmem
    have : j.1 + 1 ≤ j.1 := hle
    omega
  have hj_next_ne0 : s j_next ≠ n := fun h =>
    hn0 (Finset.mem_image.mpr ⟨j_next, Finset.mem_univ _, h⟩)
  have hgap : 2 ≤ s j_next - s j := by omega
  have hle_sup : s ⟨j.1 + 1, by omega⟩ - s ⟨j.1, by omega⟩ ≤ Erdos287.max_gap k s := by
    unfold Erdos287.max_gap
    exact Finset.le_sup (f := fun i : Fin (k - 1) => s ⟨i.1 + 1, by omega⟩ - s ⟨i.1, by omega⟩)
      (Finset.mem_univ ⟨j.1, hj_ne_last⟩)
  exact le_trans hgap hle_sup

lemma c2_kurschak_gap_ge_two (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1) :
    2 ≤ Erdos287.max_gap k s := by
  have hsumq : ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1 := c2_sum_rat_eq_one k s hsum
  have hltM : 2 * s ⟨0, by omega⟩ < s ⟨k - 1, by omega⟩ :=
    c2_two_mul_lt_max k hk s hs h1 hsumq
  set S := Finset.univ.image s
  have hS_sum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1 := c2_sum_image_eq_one k s hs hsumq
  have hpos : ∀ n ∈ S, 0 < n := fun n hn => by
    have hb := (c2_mem_image_bounds k hk s hs n hn).1
    omega
  have hleM : ∀ n ∈ S, n ≤ s ⟨k - 1, by omega⟩ := fun n hn =>
    (c2_mem_image_bounds k hk s hs n hn).2
  set M := s ⟨k - 1, by omega⟩
  set e := Nat.log 2 M
  have hM_ge : 2 ^ 1 ≤ M := by omega
  have he1 : 1 ≤ e := Nat.le_log_of_pow_le (by decide) hM_ge
  have hpow_le : 2 ^ e ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : M < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hlt_two_pow : M < 2 * 2 ^ e := by
    rw [pow_succ'] at hlt_pow
    exact hlt_pow
  have hlo : s ⟨0, by omega⟩ ≤ 2 ^ e := by omega
  have hnotmem : 2 ^ e ∉ S :=
    c2_unique_prime_power_not_mem S hpos hS_sum 2 e (by norm_num) he1
      (fun n hn => by have := hleM n hn; omega)
  exact c2_max_gap_ge_two_of_omitted k hk s (2 ^ e) hlo hpow_le hnotmem

def c2_OpenCoreProp : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1 →
    512 ≤ s ⟨k - 1, by omega⟩ →
    ∃ n : ℕ, s ⟨0, by omega⟩ ≤ n ∧ n + 1 ≤ s ⟨k - 1, by omega⟩ ∧
      n ∉ Finset.univ.image s ∧ n + 1 ∉ Finset.univ.image s

lemma c2_target_of_open_gap (hopen : c2_OpenCoreProp) :
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1 →
      3 ≤ Erdos287.max_gap k s := by
  intro k hk s hs h1 hsum
  by_cases hM : s ⟨k - 1, by omega⟩ ≤ 511
  · exact c2_toy_M_le_511 k hk s hs h1 hsum hM
  · rcases hopen k hk s hs h1 hsum (by omega) with ⟨n, hlo, hhi, hn0, hn1⟩
    exact c2_max_gap_ge_three_of_omitted_pair k hk s n hlo hhi hn0 hn1

lemma c3_surplus_partition_identity (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2) :
    let S := Finset.univ.image s
    let I := Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩)
    let T := I \ S
    let E := S \ (T.image (fun t => t - 1))
    (∑ m ∈ I, (1 : ℚ) / (m : ℚ)) + (∑ x ∈ E, (1 : ℚ) / (x : ℚ)) +
      (∑ t ∈ T, (1 : ℚ) / ((t : ℚ) * ((t : ℚ) - 1))) = 2 := by
  intro S I T E
  set N := s ⟨0, by omega⟩
  set M := s ⟨k - 1, by omega⟩
  set T' := T.image (fun t => t - 1)
  have hS_sub : S ⊆ I := by
    intro n hn
    exact Finset.mem_Icc.mpr (c2_mem_image_bounds k hk s hs n hn)
  have hN_mem : N ∈ S := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hT_gt : ∀ t ∈ T, N < t ∧ t ≤ M := by
    intro t ht
    have htI : t ∈ I := (Finset.mem_sdiff.mp ht).1
    have htS : t ∉ S := (Finset.mem_sdiff.mp ht).2
    have hbounds := Finset.mem_Icc.mp htI
    have hne : t ≠ N := fun h => htS (h ▸ hN_mem)
    exact ⟨by omega, hbounds.2⟩
  have hT'_sub : T' ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    have htb := hT_gt t ht
    have htS : t ∉ S := (Finset.mem_sdiff.mp ht).2
    have hor := c2_mem_or_succ_mem_of_gap_le_two k hk s hgap (t - 1) (by omega) (by omega)
    have hsucc : t - 1 + 1 = t := by omega
    rw [hsucc] at hor
    exact hor.resolve_right htS
  have hST_union : S ∪ T = I := Finset.union_sdiff_of_subset hS_sub
  have hST_disj : Disjoint S T := Finset.disjoint_sdiff
  have hET'_union : E ∪ T' = S := Finset.sdiff_union_of_subset hT'_sub
  have hET'_disj : Disjoint E T' := Finset.sdiff_disjoint
  have h_inj : Set.InjOn (fun t : ℕ => t - 1) (T : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' := hT_gt a ha
    have hb' := hT_gt b hb
    omega
  have hsum_S : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1 :=
    c2_sum_image_eq_one k s hs (c2_sum_rat_eq_one k s hsum)
  have hsum_I : ∑ m ∈ I, (1 : ℚ) / (m : ℚ) =
      (∑ m ∈ S, (1 : ℚ) / (m : ℚ)) + (∑ t ∈ T, (1 : ℚ) / (t : ℚ)) := by
    rw [← hST_union, Finset.sum_union hST_disj]
  have hsum_S_split : ∑ x ∈ S, (1 : ℚ) / (x : ℚ) =
      (∑ x ∈ E, (1 : ℚ) / (x : ℚ)) + (∑ x ∈ T', (1 : ℚ) / (x : ℚ)) := by
    rw [← hET'_union, Finset.sum_union hET'_disj]
  have hsum_T' : ∑ x ∈ T', (1 : ℚ) / (x : ℚ) =
      ∑ t ∈ T, (1 : ℚ) / ((t - 1 : ℕ) : ℚ) := Finset.sum_image h_inj
  have hsum_combine :
      (∑ t ∈ T, (1 : ℚ) / (t : ℚ)) +
        (∑ t ∈ T, (1 : ℚ) / ((t : ℚ) * ((t : ℚ) - 1))) =
      ∑ t ∈ T, (1 : ℚ) / ((t - 1 : ℕ) : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htb := hT_gt t ht
    have ht_ge2 : 2 ≤ t := by omega
    have ht_ne : (t : ℚ) ≠ 0 := by positivity
    have htm1_ne : (t : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht_ge2
      linarith
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [ht_ne, htm1_ne]
    ring
  linarith

def c3_harm_lower8 (N : ℕ) : ℚ :=
  ∑ m ∈ Finset.Ioc N (8 * N), (1 : ℚ) / (m : ℚ)

lemma c3_harm_lower8_lt_succ (N : ℕ) (hN : 1 ≤ N) :
    c3_harm_lower8 N < c3_harm_lower8 (N + 1) := by
  unfold c3_harm_lower8
  have h_split1 : Finset.Ioc N (8 * N) = insert (N + 1) (Finset.Ioc (N + 1) (8 * N)) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have h_not_mem : N + 1 ∉ Finset.Ioc (N + 1) (8 * N) := by
    simp only [Finset.mem_Ioc]
    omega
  have h_split2 : Finset.Ioc (N + 1) (8 * (N + 1)) =
      Finset.Ioc (N + 1) (8 * N) ∪ Finset.Ioc (8 * N) (8 * (N + 1)) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have h_disj : Disjoint (Finset.Ioc (N + 1) (8 * N)) (Finset.Ioc (8 * N) (8 * (N + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ioc] at hx1 hx2
    omega
  rw [h_split1, Finset.sum_insert h_not_mem, h_split2, Finset.sum_union h_disj]
  have h_tail : (1 : ℚ) / ((N + 1 : ℕ) : ℚ) <
      ∑ m ∈ Finset.Ioc (8 * N) (8 * (N + 1)), (1 : ℚ) / (m : ℚ) := by
    have h_card : (Finset.Ioc (8 * N) (8 * (N + 1))).card = 8 := by
      rw [Nat.card_Ioc]
      omega
    have h_mem_lo : 8 * N + 1 ∈ Finset.Ioc (8 * N) (8 * (N + 1)) := by
      simp only [Finset.mem_Ioc]
      omega
    have h_ge : ∀ m ∈ Finset.Ioc (8 * N) (8 * (N + 1)),
        (1 : ℚ) / ((8 * (N + 1) : ℕ) : ℚ) ≤ (1 : ℚ) / (m : ℚ) := by
      intro m hm
      simp only [Finset.mem_Ioc] at hm
      have hm_pos : (0 : ℚ) < (m : ℚ) := by
        have : 0 < m := by omega
        exact_mod_cast this
      have hm_le : (m : ℚ) ≤ ((8 * (N + 1) : ℕ) : ℚ) := by exact_mod_cast hm.2
      exact one_div_le_one_div_of_le hm_pos hm_le
    have h_strict : (1 : ℚ) / ((8 * (N + 1) : ℕ) : ℚ) < (1 : ℚ) / ((8 * N + 1 : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < ((8 * N + 1 : ℕ) : ℚ) := by positivity
      have hlt : ((8 * N + 1 : ℕ) : ℚ) < ((8 * (N + 1) : ℕ) : ℚ) := by
        exact_mod_cast (show 8 * N + 1 < 8 * (N + 1) by omega)
      exact one_div_lt_one_div_of_lt hpos hlt
    have h_sum_lt :
        ∑ _m ∈ Finset.Ioc (8 * N) (8 * (N + 1)), (1 : ℚ) / ((8 * (N + 1) : ℕ) : ℚ) <
        ∑ m ∈ Finset.Ioc (8 * N) (8 * (N + 1)), (1 : ℚ) / (m : ℚ) :=
      Finset.sum_lt_sum h_ge ⟨8 * N + 1, h_mem_lo, h_strict⟩
    rw [Finset.sum_const, h_card, nsmul_eq_mul] at h_sum_lt
    have h_eq : (8 : ℚ) * ((1 : ℚ) / ((8 * (N + 1) : ℕ) : ℚ)) = (1 : ℚ) / ((N + 1 : ℕ) : ℚ) := by
      push_cast
      have hne : (N : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  linarith

lemma c3_harm_lower8_gt_two (N : ℕ) (hN : 6 ≤ N) : 2 < c3_harm_lower8 N := by
  induction N, hN using Nat.le_induction with
  | base =>
    unfold c3_harm_lower8
    norm_num [Finset.sum_Ioc_succ_top]
  | succ m hm ih =>
    exact lt_trans ih (c3_harm_lower8_lt_succ m (by omega))

lemma c3_aspect_upper_8 (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2) :
    s ⟨k - 1, by omega⟩ < 8 * s ⟨0, by omega⟩ := by
  set N := s ⟨0, by omega⟩
  set M := s ⟨k - 1, by omega⟩
  set S := Finset.univ.image s
  set I := Finset.Icc N M
  set T := I \ S
  set T' := T.image (fun t => t - 1)
  set E := S \ T'
  have hid := c3_surplus_partition_identity k hk s hs h1 hsum hgap
  dsimp only at hid
  have hM_mem_S : M ∈ S := Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hM_not_T' : M ∉ T' := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
    have htI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht).1
    omega
  have hM_mem_E : M ∈ E := Finset.mem_sdiff.mpr ⟨hM_mem_S, hM_not_T'⟩
  have hE_pos : 0 < ∑ x ∈ E, (1 : ℚ) / (x : ℚ) := by
    have hM_pos : (0 : ℚ) < (1 : ℚ) / (M : ℚ) := by
      have : 0 < M := by
        have := c2_mem_image_bounds k hk s hs M hM_mem_S
        omega
      positivity
    have hnonneg : ∀ x ∈ E, (0 : ℚ) ≤ (1 : ℚ) / (x : ℚ) := fun x _ => by positivity
    exact lt_of_lt_of_le hM_pos (Finset.single_le_sum hnonneg hM_mem_E)
  have hT_nonneg : 0 ≤ ∑ t ∈ T, (1 : ℚ) / ((t : ℚ) * ((t : ℚ) - 1)) := by
    refine Finset.sum_nonneg fun t ht => ?_
    have htI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht).1
    have ht2 : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast (show 2 ≤ t by omega)
    have hden : (0 : ℚ) ≤ (t : ℚ) * ((t : ℚ) - 1) := by nlinarith
    exact div_nonneg zero_le_one hden
  have hI_lt_two : ∑ m ∈ I, (1 : ℚ) / (m : ℚ) < 2 := by linarith
  by_contra hge
  push Not at hge
  have h_sub_Icc : Finset.Icc N (8 * N) ⊆ I := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
  have h_Icc_le_I : ∑ m ∈ Finset.Icc N (8 * N), (1 : ℚ) / (m : ℚ) ≤ ∑ m ∈ I, (1 : ℚ) / (m : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub_Icc (fun m _ _ => by positivity)
  have h_Icc_gt_two : 2 < ∑ m ∈ Finset.Icc N (8 * N), (1 : ℚ) / (m : ℚ) := by
    by_cases hN6 : 6 ≤ N
    · have hsub : Finset.Ioc N (8 * N) ⊆ Finset.Icc N (8 * N) := by
        intro m hm
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢
        omega
      have hle : c3_harm_lower8 N ≤ ∑ m ∈ Finset.Icc N (8 * N), (1 : ℚ) / (m : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
      exact lt_of_lt_of_le (c3_harm_lower8_gt_two N hN6) hle
    · have hcases : N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 := by omega
      rcases hcases with hN | hN | hN | hN <;>
        rw [hN] <;> norm_num [Finset.sum_Icc_succ_top]
  linarith

lemma c3_aspect_lock (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2) :
    2 * s ⟨0, by omega⟩ < s ⟨k - 1, by omega⟩ ∧ s ⟨k - 1, by omega⟩ < 8 * s ⟨0, by omega⟩ :=
  ⟨c2_two_mul_lt_max k hk s hs h1 (c2_sum_rat_eq_one k s hsum),
   c3_aspect_upper_8 k hk s hs h1 hsum hgap⟩

lemma c3_parity_switch_mem_surplus (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hgap : Erdos287.max_gap k s ≤ 2)
    (t1 t2 : ℕ)
    (ht1 : t1 ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s)
    (ht2 : t2 ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s)
    (hlt : t1 < t2) (hpar : t1 % 2 ≠ t2 % 2) :
    ∃ x ∈ Finset.univ.image s \
        ((Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s).image (fun t => t - 1)),
      t1 < x ∧ x < t2 := by
  set S := Finset.univ.image s
  set N := s ⟨0, by omega⟩
  set M := s ⟨k - 1, by omega⟩
  set I := Finset.Icc N M
  set T := I \ S
  set T' := T.image (fun t => t - 1)
  set E := S \ T'
  by_contra hno
  push_neg at hno
  have ht1_bounds : N ≤ t1 ∧ t1 ≤ M := Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht1).1
  have ht2_bounds : N ≤ t2 ∧ t2 ≤ M := Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht2).1
  have hstep : ∀ d : ℕ, t1 + 2 * d < t2 → t1 + 2 * d ∈ T := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using ht1
    | succ d ih =>
      intro hlt'
      have huT : t1 + 2 * d ∈ T := ih (by omega)
      have huS : t1 + 2 * d ∉ S := (Finset.mem_sdiff.mp huT).2
      have hor := c2_mem_or_succ_mem_of_gap_le_two k hk s hgap (t1 + 2 * d) (by omega) (by omega)
      have hu1S : t1 + 2 * d + 1 ∈ S := hor.resolve_left huS
      have hu1_not_E : t1 + 2 * d + 1 ∉ E := by
        intro hmem
        have := hno (t1 + 2 * d + 1) hmem (by omega)
        omega
      have hu1T' : t1 + 2 * d + 1 ∈ T' := by
        by_contra hnot
        exact hu1_not_E (Finset.mem_sdiff.mpr ⟨hu1S, hnot⟩)
      rcases Finset.mem_image.mp hu1T' with ⟨w, hwT, hw_eq⟩
      have hw_bounds := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hwT).1
      have hw_eq2 : w = t1 + 2 * (d + 1) := by omega
      rw [← hw_eq2]
      exact hwT
  have hd_eq : t1 + 2 * ((t2 - t1 - 1) / 2) = t2 - 1 := by omega
  have ht2m1_T : t2 - 1 ∈ T := by
    rw [← hd_eq]
    exact hstep ((t2 - t1 - 1) / 2) (by omega)
  have ht2m1_not_S : t2 - 1 ∉ S := (Finset.mem_sdiff.mp ht2m1_T).2
  have ht2_not_S : t2 ∉ S := (Finset.mem_sdiff.mp ht2).2
  have hor := c2_mem_or_succ_mem_of_gap_le_two k hk s hgap (t2 - 1) (by omega) (by omega)
  have hsucc : t2 - 1 + 1 = t2 := by omega
  rw [hsucc] at hor
  exact hor.elim ht2m1_not_S ht2_not_S

lemma c3_alternating_omitted_sum_lt_two (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2)
    (r : ℕ) (f : Fin (r + 1) → ℕ) (hf_mono : StrictMono f)
    (hf_mem : ∀ i : Fin (r + 1),
      f i ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s)
    (hf_par : ∀ i : Fin r, f i.castSucc % 2 ≠ f i.succ % 2) :
    (∑ m ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (m : ℚ)) +
      (∑ i : Fin r, (1 : ℚ) / (f i.succ : ℚ)) < 2 := by
  set N := s ⟨0, by omega⟩
  set M := s ⟨k - 1, by omega⟩
  set S := Finset.univ.image s
  set I := Finset.Icc N M
  set T := I \ S
  set T' := T.image (fun t => t - 1)
  set E := S \ T'
  have hid := c3_surplus_partition_identity k hk s hs h1 hsum hgap
  dsimp only at hid
  have h_exists : ∀ i : Fin r, ∃ x ∈ E, f i.castSucc < x ∧ x < f i.succ := fun i =>
    c3_parity_switch_mem_surplus k hk s hs h1 hgap (f i.castSucc) (f i.succ)
      (hf_mem i.castSucc) (hf_mem i.succ) (hf_mono Fin.castSucc_lt_succ) (hf_par i)
  choose g hg_mem hg_gt hg_lt using h_exists
  have hg_mono : StrictMono g := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by
      change i.1 + 1 ≤ j.1
      have : i.1 < j.1 := hij
      omega
    exact lt_trans (hg_lt i) (lt_of_le_of_lt (hf_mono.monotone hle) (hg_gt j))
  have hg_sub : Finset.univ.image g ⊆ E := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hg_mem i
  have hM_mem_S : M ∈ S := Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hM_not_T' : M ∉ T' := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
    have htI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht).1
    omega
  have hM_mem_E : M ∈ E := Finset.mem_sdiff.mpr ⟨hM_mem_S, hM_not_T'⟩
  have hM_not_img : M ∉ Finset.univ.image g := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have hfi := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hf_mem i.succ)).1
    have := hg_lt i
    omega
  have h_ins_sub : insert M (Finset.univ.image g) ⊆ E :=
    Finset.insert_subset hM_mem_E hg_sub
  have h_sum_le_E :
      (1 : ℚ) / (M : ℚ) + ∑ i : Fin r, (1 : ℚ) / (g i : ℚ) ≤
        ∑ x ∈ E, (1 : ℚ) / (x : ℚ) := by
    have h1_le : ∑ x ∈ insert M (Finset.univ.image g), (1 : ℚ) / (x : ℚ) ≤
        ∑ x ∈ E, (1 : ℚ) / (x : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg h_ins_sub (fun x _ _ => by positivity)
    rw [Finset.sum_insert hM_not_img,
        Finset.sum_image (fun a _ b _ hab => hg_mono.injective hab)] at h1_le
    exact h1_le
  have h_f_le_g :
      ∑ i : Fin r, (1 : ℚ) / (f i.succ : ℚ) ≤ ∑ i : Fin r, (1 : ℚ) / (g i : ℚ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hg_pos : (0 : ℚ) < (g i : ℚ) := by
      have hfi := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hf_mem i.castSucc)).1
      have : 0 < g i := by have := hg_gt i; omega
      exact_mod_cast this
    have hlt : (g i : ℚ) ≤ (f i.succ : ℚ) := by exact_mod_cast le_of_lt (hg_lt i)
    exact one_div_le_one_div_of_le hg_pos hlt
  have hM_pos : (0 : ℚ) < (1 : ℚ) / (M : ℚ) := by
    have := c2_mem_image_bounds k hk s hs M hM_mem_S
    have : 0 < M := by omega
    positivity
  have hT_nonneg : 0 ≤ ∑ t ∈ T, (1 : ℚ) / ((t : ℚ) * ((t : ℚ) - 1)) := by
    refine Finset.sum_nonneg fun t ht => ?_
    have htI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht).1
    have ht2 : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast (show 2 ≤ t by omega)
    have hden : (0 : ℚ) ≤ (t : ℚ) * ((t : ℚ) - 1) := by nlinarith
    exact div_nonneg zero_le_one hden
  linarith

lemma c3_max_gap_ge_three_of_alternating_ge_two (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (r : ℕ) (f : Fin (r + 1) → ℕ) (hf_mono : StrictMono f)
    (hf_mem : ∀ i : Fin (r + 1),
      f i ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s)
    (hf_par : ∀ i : Fin r, f i.castSucc % 2 ≠ f i.succ % 2)
    (hge : 2 ≤ (∑ m ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (m : ℚ)) +
      (∑ i : Fin r, (1 : ℚ) / (f i.succ : ℚ))) :
    3 ≤ Erdos287.max_gap k s := by
  by_contra hlt
  have hgap : Erdos287.max_gap k s ≤ 2 := by omega
  have hlt2 := c3_alternating_omitted_sum_lt_two k hk s hs h1 hsum hgap r f hf_mono hf_mem hf_par
  linarith

lemma c3_alternating_count_bound (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2)
    (r : ℕ) (f : Fin (r + 1) → ℕ) (hf_mono : StrictMono f)
    (hf_mem : ∀ i : Fin (r + 1),
      f i ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s)
    (hf_par : ∀ i : Fin r, f i.castSucc % 2 ≠ f i.succ % 2) :
    (∑ m ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (m : ℚ)) +
      (r : ℚ) / (s ⟨k - 1, by omega⟩ : ℚ) < 2 := by
  have hlt := c3_alternating_omitted_sum_lt_two k hk s hs h1 hsum hgap r f hf_mono hf_mem hf_par
  have hle : (r : ℚ) / (s ⟨k - 1, by omega⟩ : ℚ) ≤
      ∑ i : Fin r, (1 : ℚ) / (f i.succ : ℚ) := by
    have hconst : ∑ _i : Fin r, (1 : ℚ) / (s ⟨k - 1, by omega⟩ : ℚ) =
        (r : ℚ) / (s ⟨k - 1, by omega⟩ : ℚ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [← hconst]
    refine Finset.sum_le_sum fun i _ => ?_
    have hfi := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hf_mem i.succ)).1
    have hf_pos : (0 : ℚ) < (f i.succ : ℚ) := by
      have : 0 < f i.succ := by omega
      exact_mod_cast this
    have hf_le : (f i.succ : ℚ) ≤ (s ⟨k - 1, by omega⟩ : ℚ) := by exact_mod_cast hfi.2
    exact one_div_le_one_div_of_le hf_pos hf_le
  linarith

lemma c3_three_mult_not_mem (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n)
    (hsum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1)
    (p e : ℕ) (hp : p.Prime) (hp_ex : p = 7 ∨ 11 < p) (he : 1 ≤ e)
    (hmax : ∀ n ∈ S, n < 4 * p ^ e) (a : ℕ) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    a * p ^ e ∉ S := by
  intro hmem
  have hdiv := c2_prime_power_lcm_div S hpos hsum p e hp he
  set A := (S.filter (fun n => p ^ e ∣ n)).image (fun n => n / p ^ e)
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have ha_mem : a ∈ A := by
    refine Finset.mem_image.mpr ⟨a * p ^ e, ?_, Nat.mul_div_cancel a hpe_pos⟩
    exact Finset.mem_filter.mpr ⟨hmem, dvd_mul_left (p ^ e) a⟩
  have hA_sub : A ⊆ {1, 2, 3} := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨n, hn, rfl⟩
    have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
    have hndvd : p ^ e ∣ n := (Finset.mem_filter.mp hn).2
    have hn_pos : 0 < n := hpos n hnS
    have hn_lt : n < 4 * p ^ e := hmax n hnS
    rcases hndvd with ⟨q, hq⟩
    have hq_eq : n / p ^ e = q := by
      rw [hq, Nat.mul_div_cancel_left q hpe_pos]
    rw [hq_eq]
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hq_le : q ≤ 3 := by
      by_contra h4
      have : 4 * p ^ e ≤ p ^ e * q := by nlinarith
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hA_ne : A.Nonempty := ⟨a, ha_mem⟩
  have hmem_pow : A ∈ ({1, 2, 3} : Finset ℕ).powerset := Finset.mem_powerset.mpr hA_sub
  have hval_all : ∀ B ∈ ({1, 2, 3} : Finset ℕ).powerset,
      B.Nonempty → (∑ b ∈ B, B.lcm id / b) ∈ ({1, 3, 4, 5, 11} : Finset ℕ) := by
    decide
  have hval := hval_all A hmem_pow hA_ne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hval
  rcases hval with h | h | h | h | h
  · rw [h] at hdiv
    exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  · rw [h] at hdiv
    exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  · rw [h] at hdiv
    exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  · rw [h] at hdiv
    exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
  · rw [h] at hdiv
    have hle := Nat.le_of_dvd (by omega) hdiv
    rcases hp_ex with rfl | hgt
    · norm_num at hdiv
    · omega

lemma c3_four_mult_not_mem (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n)
    (hsum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1)
    (p e : ℕ) (hp : p.Prime) (hp_ex : p = 17 ∨ 19 < p) (he : 1 ≤ e)
    (hmax : ∀ n ∈ S, n < 5 * p ^ e) (a : ℕ) (_ha1 : 1 ≤ a) (_ha4 : a ≤ 4) :
    a * p ^ e ∉ S := by
  intro hmem
  have hdiv := c2_prime_power_lcm_div S hpos hsum p e hp he
  set A := (S.filter (fun n => p ^ e ∣ n)).image (fun n => n / p ^ e)
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have ha_mem : a ∈ A :=
    Finset.mem_image.mpr ⟨a * p ^ e,
      Finset.mem_filter.mpr ⟨hmem, dvd_mul_left (p ^ e) a⟩,
      Nat.mul_div_cancel a hpe_pos⟩
  have hA_sub : A ⊆ {1, 2, 3, 4} := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨n, hn, rfl⟩
    have hnS := (Finset.mem_filter.mp hn).1
    rcases (Finset.mem_filter.mp hn).2 with ⟨q, hq⟩
    have hn_pos := hpos n hnS
    have hn_lt := hmax n hnS
    rw [hq, Nat.mul_div_cancel_left q hpe_pos]
    have hq_pos : 1 ≤ q := by
      by_contra h0; have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have hq_le : q ≤ 4 := by
      by_contra h5; have : 5 * p ^ e ≤ p ^ e * q := by nlinarith
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hval_all : ∀ B ∈ ({1, 2, 3, 4} : Finset ℕ).powerset,
      B.Nonempty → (∑ b ∈ B, B.lcm id / b) ∈ ({1, 3, 4, 5, 7, 11, 13, 19, 25} : Finset ℕ) := by
    decide
  have hval := hval_all A (Finset.mem_powerset.mpr hA_sub) ⟨a, ha_mem⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hval
  rcases hp_ex with rfl | hgt
  · rcases hval with h | h | h | h | h | h | h | h | h <;> rw [h] at hdiv <;> norm_num at hdiv
  · by_cases h25 : ∑ b ∈ A, A.lcm id / b = 25
    · rw [h25] at hdiv
      have h5 : p ∣ 5 * 5 := by simpa using hdiv
      rcases hp.dvd_mul.mp h5 with h5' | h5'
      · exact absurd (Nat.le_of_dvd (by omega) h5') (by omega)
      · exact absurd (Nat.le_of_dvd (by omega) h5') (by omega)
    · have hpos_s : 0 < ∑ b ∈ A, A.lcm id / b := by omega
      have hle_s : ∑ b ∈ A, A.lcm id / b ≤ 19 := by omega
      exact absurd (Nat.le_of_dvd hpos_s hdiv) (by omega)

def c3_OpenCoreProp : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s →
    1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1 →
    512 ≤ s ⟨k - 1, by omega⟩ →
    2 * s ⟨0, by omega⟩ < s ⟨k - 1, by omega⟩ →
    s ⟨k - 1, by omega⟩ < 8 * s ⟨0, by omega⟩ →
    Erdos287.max_gap k s ≤ 2 →
    False

lemma c3_target_of_open_gap (hopen : c3_OpenCoreProp) :
    Erdos287.Target := by
  refine iff_of_true trivial ?_
  intro k hk s hs h1 hsum
  by_cases hM : s ⟨k - 1, by omega⟩ ≤ 511
  · exact c2_toy_M_le_511 k hk s hs h1 hsum hM
  · by_contra hlt
    have hgap : Erdos287.max_gap k s ≤ 2 := by omega
    have hlock := c3_aspect_lock k hk s hs h1 hsum hgap
    exact hopen k hk s hs h1 hsum (by omega) hlock.1 hlock.2 hgap

lemma c3_probe_target_type (h : ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1 →
    3 ≤ Erdos287.max_gap k s) :
    Erdos287.Target := by
  exact iff_of_true trivial h

def c4_harm_5_2_even (q : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc (2 * q) (5 * q), (1 : ℚ) / (n : ℚ)

def c4_harm_5_2_odd (q : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc (2 * q + 1) (5 * q + 2), (1 : ℚ) / (n : ℚ)

lemma c4_harm_5_2_even_succ_lt (q : ℕ) (hq : 1 ≤ q) :
    c4_harm_5_2_even (q + 1) < c4_harm_5_2_even q := by
  unfold c4_harm_5_2_even
  have h1 : Finset.Icc (2 * q) (5 * (q + 1)) =
      Finset.Icc (2 * q) (5 * q) ∪ Finset.Icc (5 * q + 1) (5 * q + 5) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc (2 * q) (5 * q)) (Finset.Icc (5 * q + 1) (5 * q + 5)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have h2 : Finset.Icc (2 * q) (5 * (q + 1)) =
      Finset.Icc (2 * q) (2 * q + 1) ∪ Finset.Icc (2 * (q + 1)) (5 * (q + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd2 : Disjoint (Finset.Icc (2 * q) (2 * q + 1)) (Finset.Icc (2 * (q + 1)) (5 * (q + 1))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsum1 : ∑ n ∈ Finset.Icc (2 * q) (5 * (q + 1)), (1 : ℚ) / (n : ℚ) =
      (∑ n ∈ Finset.Icc (2 * q) (5 * q), (1 : ℚ) / (n : ℚ)) +
      ∑ n ∈ Finset.Icc (5 * q + 1) (5 * q + 5), (1 : ℚ) / (n : ℚ) := by
    rw [h1, Finset.sum_union hd1]
  have hsum2 : ∑ n ∈ Finset.Icc (2 * q) (5 * (q + 1)), (1 : ℚ) / (n : ℚ) =
      (∑ n ∈ Finset.Icc (2 * q) (2 * q + 1), (1 : ℚ) / (n : ℚ)) +
      ∑ n ∈ Finset.Icc (2 * (q + 1)) (5 * (q + 1)), (1 : ℚ) / (n : ℚ) := by
    rw [h2, Finset.sum_union hd2]
  have hadd : ∑ n ∈ Finset.Icc (5 * q + 1) (5 * q + 5), (1 : ℚ) / (n : ℚ) ≤
      2 / (5 * (q : ℚ) + 1) + 3 / (5 * (q : ℚ) + 3) := by
    have hset : Finset.Icc (5 * q + 1) (5 * q + 5) =
        {5 * q + 1, 5 * q + 2, 5 * q + 3, 5 * q + 4, 5 * q + 5} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
    push_cast
    have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have h_a : (1 : ℚ) / (5 * q + 2) ≤ 1 / (5 * q + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_b : (1 : ℚ) / (5 * q + 4) ≤ 1 / (5 * q + 3) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_c : (1 : ℚ) / (5 * q + 5) ≤ 1 / (5 * q + 3) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2eq : (2 : ℚ) / (5 * q + 1) = 1 / (5 * q + 1) + 1 / (5 * q + 1) := by ring
    have h3eq : (3 : ℚ) / (5 * q + 3) = 1 / (5 * q + 3) + 1 / (5 * q + 3) + 1 / (5 * q + 3) := by ring
    linarith
  have hsub : ∑ n ∈ Finset.Icc (2 * q) (2 * q + 1), (1 : ℚ) / (n : ℚ) =
      1 / (2 * (q : ℚ)) + 1 / (2 * (q : ℚ) + 1) := by
    have hset : Finset.Icc (2 * q) (2 * q + 1) = {2 * q, 2 * q + 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_pair (by omega)]; push_cast; ring
  have hlt : 2 / (5 * (q : ℚ) + 1) + 3 / (5 * (q : ℚ) + 3) <
      1 / (2 * (q : ℚ)) + 1 / (2 * (q : ℚ) + 1) := by
    have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have h1p : (0 : ℚ) < 5 * q + 1 := by linarith
    have h2p : (0 : ℚ) < 5 * q + 3 := by linarith
    have h3p : (0 : ℚ) < 2 * q := by linarith
    have h4p : (0 : ℚ) < 2 * q + 1 := by linarith
    rw [← sub_pos]
    have heq : (1 / (2 * (q : ℚ)) + 1 / (2 * q + 1)) - (2 / (5 * q + 1) + 3 / (5 * q + 3)) =
        (19 * q ^ 2 + 14 * q + 3) / ((5 * q + 1) * (5 * q + 3) * (2 * q) * (2 * q + 1)) := by
      field_simp; ring
    rw [heq]; positivity
  linarith

lemma c4_harm_5_2_odd_succ_lt (q : ℕ) (hq : 1 ≤ q) :
    c4_harm_5_2_odd (q + 1) < c4_harm_5_2_odd q := by
  unfold c4_harm_5_2_odd
  have h1 : Finset.Icc (2 * q + 1) (5 * (q + 1) + 2) =
      Finset.Icc (2 * q + 1) (5 * q + 2) ∪ Finset.Icc (5 * q + 3) (5 * q + 7) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc (2 * q + 1) (5 * q + 2)) (Finset.Icc (5 * q + 3) (5 * q + 7)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have h2 : Finset.Icc (2 * q + 1) (5 * (q + 1) + 2) =
      Finset.Icc (2 * q + 1) (2 * q + 2) ∪ Finset.Icc (2 * (q + 1) + 1) (5 * (q + 1) + 2) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd2 : Disjoint (Finset.Icc (2 * q + 1) (2 * q + 2)) (Finset.Icc (2 * (q + 1) + 1) (5 * (q + 1) + 2)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsum1 : ∑ n ∈ Finset.Icc (2 * q + 1) (5 * (q + 1) + 2), (1 : ℚ) / (n : ℚ) =
      (∑ n ∈ Finset.Icc (2 * q + 1) (5 * q + 2), (1 : ℚ) / (n : ℚ)) +
      ∑ n ∈ Finset.Icc (5 * q + 3) (5 * q + 7), (1 : ℚ) / (n : ℚ) := by
    rw [h1, Finset.sum_union hd1]
  have hsum2 : ∑ n ∈ Finset.Icc (2 * q + 1) (5 * (q + 1) + 2), (1 : ℚ) / (n : ℚ) =
      (∑ n ∈ Finset.Icc (2 * q + 1) (2 * q + 2), (1 : ℚ) / (n : ℚ)) +
      ∑ n ∈ Finset.Icc (2 * (q + 1) + 1) (5 * (q + 1) + 2), (1 : ℚ) / (n : ℚ) := by
    rw [h2, Finset.sum_union hd2]
  have hadd : ∑ n ∈ Finset.Icc (5 * q + 3) (5 * q + 7), (1 : ℚ) / (n : ℚ) ≤
      2 / (5 * (q : ℚ) + 3) + 3 / (5 * (q : ℚ) + 5) := by
    have hset : Finset.Icc (5 * q + 3) (5 * q + 7) =
        {5 * q + 3, 5 * q + 4, 5 * q + 5, 5 * q + 6, 5 * q + 7} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
    push_cast
    have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have h_a : (1 : ℚ) / (5 * q + 4) ≤ 1 / (5 * q + 3) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_b : (1 : ℚ) / (5 * q + 6) ≤ 1 / (5 * q + 5) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h_c : (1 : ℚ) / (5 * q + 7) ≤ 1 / (5 * q + 5) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2eq : (2 : ℚ) / (5 * q + 3) = 1 / (5 * q + 3) + 1 / (5 * q + 3) := by ring
    have h3eq : (3 : ℚ) / (5 * q + 5) = 1 / (5 * q + 5) + 1 / (5 * q + 5) + 1 / (5 * q + 5) := by ring
    linarith
  have hsub : ∑ n ∈ Finset.Icc (2 * q + 1) (2 * q + 2), (1 : ℚ) / (n : ℚ) =
      1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 2) := by
    have hset : Finset.Icc (2 * q + 1) (2 * q + 2) = {2 * q + 1, 2 * q + 2} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_pair (by omega)]; push_cast; ring
  have hlt : 2 / (5 * (q : ℚ) + 3) + 3 / (5 * (q : ℚ) + 5) <
      1 / (2 * (q : ℚ) + 1) + 1 / (2 * (q : ℚ) + 2) := by
    have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have h1p : (0 : ℚ) < 5 * q + 3 := by linarith
    have h2p : (0 : ℚ) < 5 * q + 5 := by linarith
    have h3p : (0 : ℚ) < 2 * q + 1 := by linarith
    have h4p : (0 : ℚ) < 2 * q + 2 := by linarith
    rw [← sub_pos]
    have heq : (1 / (2 * (q : ℚ) + 1) + 1 / (2 * q + 2)) - (2 / (5 * q + 3) + 3 / (5 * q + 5)) =
        (9 * q ^ 2 + 16 * q + 7) / ((5 * q + 3) * (5 * q + 5) * (2 * q + 1) * (2 * q + 2)) := by
      field_simp; ring
    rw [heq]; positivity
  linarith

lemma c4_harm_5_2_even_lt_one (q : ℕ) (hq : 6 ≤ q) :
    c4_harm_5_2_even q < 1 := by
  induction q, hq using Nat.le_induction with
  | base =>
    unfold c4_harm_5_2_even
    norm_num [Finset.sum_Icc_succ_top]
  | succ m hm ih =>
    exact lt_trans (c4_harm_5_2_even_succ_lt m (by omega)) ih

lemma c4_harm_5_2_odd_lt_one (q : ℕ) (hq : 6 ≤ q) :
    c4_harm_5_2_odd q < 1 := by
  induction q, hq using Nat.le_induction with
  | base =>
    unfold c4_harm_5_2_odd
    norm_num [Finset.sum_Icc_succ_top]
  | succ m hm ih =>
    exact lt_trans (c4_harm_5_2_odd_succ_lt m (by omega)) ih

lemma c4_lower_aspect_2_5 (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hM : 512 ≤ s ⟨k - 1, by omega⟩) (hgap : Erdos287.max_gap k s ≤ 2) :
    5 * s ⟨0, by omega⟩ < 2 * s ⟨k - 1, by omega⟩ := by
  have hlock := c3_aspect_lock k hk s hs h1 hsum hgap
  have hN12 : 12 ≤ s ⟨0, by omega⟩ := by omega
  by_contra hlt
  have hle : 2 * s ⟨k - 1, by omega⟩ ≤ 5 * s ⟨0, by omega⟩ := by omega
  have hsum_q : ∑ n ∈ Finset.univ.image s, (1 : ℚ) / (n : ℚ) = 1 :=
    c2_sum_image_eq_one k s hs (c2_sum_rat_eq_one k s hsum)
  have hsub : Finset.univ.image s ⊆ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    simp only [Finset.mem_Icc]
    constructor
    · exact hs.monotone (show (⟨0, by omega⟩ : Fin k) ≤ i by simp [Fin.le_def])
    · exact hs.monotone (show i ≤ (⟨k - 1, by omega⟩ : Fin k) by simp [Fin.le_def]; omega)
  have hsum_le : (1 : ℚ) ≤ ∑ n ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (n : ℚ) := by
    calc (1 : ℚ) = ∑ n ∈ Finset.univ.image s, (1 : ℚ) / (n : ℚ) := hsum_q.symm
    _ ≤ ∑ n ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (n : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  set N := s ⟨0, by omega⟩
  set M := s ⟨k - 1, by omega⟩
  rcases Nat.even_or_odd' N with ⟨q, hq | hq⟩
  · have hMle : M ≤ 5 * q := by omega
    have hsub2 : Finset.Icc N M ⊆ Finset.Icc (2 * q) (5 * q) := by
      intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    have hle2 : ∑ n ∈ Finset.Icc N M, (1 : ℚ) / (n : ℚ) ≤ c4_harm_5_2_even q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
    have hlt1 : c4_harm_5_2_even q < 1 := c4_harm_5_2_even_lt_one q (by omega)
    linarith
  · have hMle : M ≤ 5 * q + 2 := by omega
    have hsub2 : Finset.Icc N M ⊆ Finset.Icc (2 * q + 1) (5 * q + 2) := by
      intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    have hle2 : ∑ n ∈ Finset.Icc N M, (1 : ℚ) / (n : ℚ) ≤ c4_harm_5_2_odd q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
    have hlt1 : c4_harm_5_2_odd q < 1 := c4_harm_5_2_odd_lt_one q (by omega)
    linarith

def c4_harm_15_2_even (q : ℕ) : ℚ :=
  ∑ n ∈ Finset.Ioc (2 * q) (15 * q), (1 : ℚ) / (n : ℚ)

def c4_harm_15_2_odd (q : ℕ) : ℚ :=
  ∑ n ∈ Finset.Ioc (2 * q + 1) (15 * q + 8), (1 : ℚ) / (n : ℚ)

lemma c5_general_k_mult_not_mem (S : Finset ℕ) (hpos : ∀ n ∈ S, 0 < n)
    (hsum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1) (p e K : ℕ)
    (hp : p.Prime) (he : 1 ≤ e) (hK : 1 ≤ K)
    (hmax : ∀ n ∈ S, n < (K + 1) * p ^ e)
    (hp_gt : ∑ a ∈ Finset.Icc 1 K, ((Finset.Icc 1 K).lcm id / a) < p) :
    ∀ a ∈ Finset.Icc 1 K, a * p ^ e ∉ S := by
  intro a₀ ha₀ ha₀S
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  let S₁ := S.filter (fun n => p ^ e ∣ n)
  let A := S₁.image (fun n => n / p ^ e)
  have hdvd : p ∣ ∑ a ∈ A, (A.lcm id / a) :=
    c2_prime_power_lcm_div S hpos hsum p e hp he
  have hA_sub : A ⊆ Finset.Icc 1 K := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨n, hn, rfl⟩
    rcases Finset.mem_filter.mp hn with ⟨hnS, hndvd⟩
    have hn_pos : 0 < n := hpos n hnS
    have h1 : 1 ≤ n / p ^ e := Nat.div_pos (Nat.le_of_dvd hn_pos hndvd) hpe_pos
    have h2 : n / p ^ e ≤ K := by
      have hmul : (n / p ^ e) * p ^ e = n := Nat.div_mul_cancel hndvd
      have hlt : (n / p ^ e) * p ^ e < (K + 1) * p ^ e := by rw [hmul]; exact hmax n hnS
      have hlt' : n / p ^ e < K + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have ha₀A : a₀ ∈ A := by
    refine Finset.mem_image.mpr ⟨a₀ * p ^ e, ?_, Nat.mul_div_cancel a₀ hpe_pos⟩
    exact Finset.mem_filter.mpr ⟨ha₀S, dvd_mul_left (p ^ e) a₀⟩
  have hLK_ne : (Finset.Icc 1 K).lcm id ≠ 0 := by
    refine Finset.lcm_ne_zero_iff.mpr (fun x hx => ?_)
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    dsimp
    omega
  have hLA_dvd_LK : A.lcm id ∣ (Finset.Icc 1 K).lcm id := by
    refine Finset.lcm_dvd (fun a ha => ?_)
    exact Finset.dvd_lcm (hA_sub ha)
  have hLA_pos : 0 < A.lcm id := by
    refine Nat.pos_of_ne_zero (fun h0 => hLK_ne ?_)
    rw [h0] at hLA_dvd_LK
    exact zero_dvd_iff.mp hLA_dvd_LK
  have hsum_pos : 0 < ∑ a ∈ A, (A.lcm id / a) := by
    have ha₀_pos : 0 < a₀ := (Finset.mem_Icc.mp ha₀).1
    have ha₀_dvd : a₀ ∣ A.lcm id := Finset.dvd_lcm ha₀A
    have ha₀_le : a₀ ≤ A.lcm id := Nat.le_of_dvd hLA_pos ha₀_dvd
    have hterm_pos : 0 < A.lcm id / a₀ := Nat.div_pos ha₀_le ha₀_pos
    have hle : A.lcm id / a₀ ≤ ∑ a ∈ A, (A.lcm id / a) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha₀A
    omega
  have hLA_le_LK : A.lcm id ≤ (Finset.Icc 1 K).lcm id :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hLK_ne) hLA_dvd_LK
  have hsum_le : ∑ a ∈ A, (A.lcm id / a) ≤ ∑ a ∈ Finset.Icc 1 K, ((Finset.Icc 1 K).lcm id / a) := by
    calc ∑ a ∈ A, (A.lcm id / a)
        ≤ ∑ a ∈ A, ((Finset.Icc 1 K).lcm id / a) :=
          Finset.sum_le_sum (fun a _ => Nat.div_le_div_right hLA_le_LK)
      _ ≤ ∑ a ∈ Finset.Icc 1 K, ((Finset.Icc 1 K).lcm id / a) :=
          Finset.sum_le_sum_of_subset hA_sub
  have hp_le : p ≤ ∑ a ∈ A, (A.lcm id / a) := Nat.le_of_dvd hsum_pos hdvd
  omega

lemma c5_lower_boundary_overflow (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1) (F : Finset ℕ)
    (hF_sub : F ⊆ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩))
    (hF_disj : ∀ x ∈ F, x ∉ Finset.univ.image s)
    (hover : ∑ n ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (n : ℚ)
      < 1 + ∑ x ∈ F, (1 : ℚ) / (x : ℚ)) : False := by
  have _h1 := h1
  have hsumQ : ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1 := by
    have hR : ((∑ i : Fin k, (1 : ℚ) / (s i : ℚ) : ℚ) : ℝ) = 1 := by
      push_cast
      exact hsum
    exact_mod_cast hR
  let S := Finset.univ.image s
  have hS_sum : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) = 1 :=
    c2_sum_image_eq_one k s hs hsumQ
  have hS_sub : S ⊆ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    refine Finset.mem_Icc.mpr ⟨hs.monotone ?_, hs.monotone ?_⟩
    · change 0 ≤ i.val; omega
    · change i.val ≤ k - 1; omega
  have hdisj : Disjoint S F := Finset.disjoint_right.mpr hF_disj
  have hSF_sub : S ∪ F ⊆ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) :=
    Finset.union_subset hS_sub hF_sub
  have hSF_sum : ∑ n ∈ S ∪ F, (1 : ℚ) / (n : ℚ) = 1 + ∑ x ∈ F, (1 : ℚ) / (x : ℚ) := by
    rw [Finset.sum_union hdisj, hS_sum]
  have hle : ∑ n ∈ S ∪ F, (1 : ℚ) / (n : ℚ) ≤
      ∑ n ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (n : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSF_sub (fun n _ _ => by positivity)
  linarith

lemma c5_interval_parity_switch (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hgap : Erdos287.max_gap k s ≤ 2)
    (a b : ℕ) (hord : s ⟨0, by omega⟩ ≤ a ∧ a ≤ b ∧ b ≤ s ⟨k - 1, by omega⟩)
    (t u : ℕ)
    (ht : t ∈ Finset.Icc a b ∧ Odd t ∧ t ∉ Finset.univ.image s)
    (hu : u ∈ Finset.Icc a b ∧ Even u ∧ u ∉ Finset.univ.image s) :
    ∃ x ∈ Finset.Icc a (b - 1),
      x ∈ Finset.univ.image s ∧ x + 1 ∈ Finset.univ.image s ∧
      x ∉ ((Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s).image (fun y => y - 1)) := by
  rcases hord with ⟨hNa, hab, hbM⟩
  rcases Finset.mem_Icc.mp ht.1 with ⟨hat, htb⟩
  rcases Finset.mem_Icc.mp hu.1 with ⟨hau, hub⟩
  have ht_mod : t % 2 = 1 := Nat.odd_iff.mp ht.2.1
  have hu_mod : u % 2 = 0 := Nat.even_iff.mp hu.2.1
  have htT : t ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht.2.2⟩
  have huT : u ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hu.2.2⟩
  have hex : ∃ x ∈ Finset.univ.image s \
      ((Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s).image (fun y => y - 1)),
      a ≤ x ∧ x ≤ b - 1 := by
    by_cases htu : t < u
    · rcases c3_parity_switch_mem_surplus k hk s hs h1 hgap t u htT huT htu (by omega) with
        ⟨x, hx, htx, hxu⟩
      exact ⟨x, hx, by omega, by omega⟩
    · have hut : u < t := by omega
      rcases c3_parity_switch_mem_surplus k hk s hs h1 hgap u t huT htT hut (by omega) with
        ⟨x, hx, hux, hxt⟩
      exact ⟨x, hx, by omega, by omega⟩
  rcases hex with ⟨x, hx, hx_lo, hx_hi⟩
  rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxNotImg⟩
  have hx1_in_S : x + 1 ∈ Finset.univ.image s := by
    by_contra hx1_notS
    have hx1_in_T : x + 1 ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \ Finset.univ.image s :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx1_notS⟩
    apply hxNotImg
    exact Finset.mem_image.mpr ⟨x + 1, hx1_in_T, by omega⟩
  exact ⟨x, Finset.mem_Icc.mpr ⟨hx_lo, hx_hi⟩, hxS, hx1_in_S, hxNotImg⟩

lemma c5_toy_block_parity_switch (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hgap : Erdos287.max_gap k s ≤ 2)
    (a₁ b₁ a₂ b₂ : ℕ)
    (hord : s ⟨0, by omega⟩ ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ < a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ s ⟨k - 1, by omega⟩)
    (t₁ u₁ t₂ u₂ : ℕ)
    (ht₁ : t₁ ∈ Finset.Icc a₁ b₁ ∧ Odd t₁ ∧ t₁ ∉ Finset.univ.image s)
    (hu₁ : u₁ ∈ Finset.Icc a₁ b₁ ∧ Even u₁ ∧ u₁ ∉ Finset.univ.image s)
    (ht₂ : t₂ ∈ Finset.Icc a₂ b₂ ∧ Odd t₂ ∧ t₂ ∉ Finset.univ.image s)
    (hu₂ : u₂ ∈ Finset.Icc a₂ b₂ ∧ Even u₂ ∧ u₂ ∉ Finset.univ.image s) :
    ∃ x₁ ∈ Finset.Icc a₁ (b₁ - 1), ∃ x₂ ∈ Finset.Icc a₂ (b₂ - 1),
      x₁ ≠ x₂ ∧
      x₁ ∈ Finset.univ.image s ∧ x₁ + 1 ∈ Finset.univ.image s ∧
      x₂ ∈ Finset.univ.image s ∧ x₂ + 1 ∈ Finset.univ.image s := by
  rcases hord with ⟨hNa₁, ha₁b₁, hb₁a₂, ha₂b₂, hb₂M⟩
  rcases c5_interval_parity_switch k hk s hs h1 hgap a₁ b₁
      ⟨hNa₁, ha₁b₁, by omega⟩ t₁ u₁ ht₁ hu₁ with ⟨x₁, hx₁I, hx₁S, hx₁1S, _⟩
  rcases c5_interval_parity_switch k hk s hs h1 hgap a₂ b₂
      ⟨by omega, ha₂b₂, hb₂M⟩ t₂ u₂ ht₂ hu₂ with ⟨x₂, hx₂I, hx₂S, hx₂1S, _⟩
  rcases Finset.mem_Icc.mp hx₁I with ⟨_, hx₁_hi⟩
  rcases Finset.mem_Icc.mp hx₂I with ⟨hx₂_lo, _⟩
  exact ⟨x₁, hx₁I, x₂, hx₂I, by omega, hx₁S, hx₁1S, hx₂S, hx₂1S⟩

lemma c5_disjoint_mixed_blocks_surplus (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2) (m : ℕ) (a b : Fin m → ℕ)
    (hord : ∀ j : Fin m, s ⟨0, by omega⟩ ≤ a j ∧ a j ≤ b j ∧ b j ≤ s ⟨k - 1, by omega⟩)
    (hdisj : ∀ i j : Fin m, i < j → b i < a j)
    (hmix : ∀ j : Fin m, (∃ t ∈ Finset.Icc (a j) (b j), Odd t ∧ t ∉ Finset.univ.image s) ∧
                         (∃ u ∈ Finset.Icc (a j) (b j), Even u ∧ u ∉ Finset.univ.image s)) :
    ∃ X : Finset ℕ, X.card = m ∧
      (∀ x ∈ X, x ∈ Finset.univ.image s ∧ x + 1 ∈ Finset.univ.image s) ∧
      (∑ j : Fin m, (1 : ℚ) / (b j : ℚ) ≤ ∑ x ∈ X, (1 : ℚ) / ((x + 1 : ℕ) : ℚ)) := by
  have _hsum := hsum
  have hpick : ∀ j : Fin m, ∃ x ∈ Finset.Icc (a j) (b j - 1),
      x ∈ Finset.univ.image s ∧ x + 1 ∈ Finset.univ.image s := by
    intro j
    rcases (hmix j).1 with ⟨t, htI, htOdd, htNotS⟩
    rcases (hmix j).2 with ⟨u, huI, huEven, huNotS⟩
    rcases c5_interval_parity_switch k hk s hs h1 hgap (a j) (b j) (hord j) t u
        ⟨htI, htOdd, htNotS⟩ ⟨huI, huEven, huNotS⟩ with ⟨x, hxI, hxS, hx1S, _⟩
    exact ⟨x, hxI, hxS, hx1S⟩
  choose f hfI hfS hf1S using hpick
  have hf_strict : StrictMono f := by
    intro i j hij
    rcases Finset.mem_Icc.mp (hfI i) with ⟨_, hi_hi⟩
    rcases Finset.mem_Icc.mp (hfI j) with ⟨hj_lo, _⟩
    have hba := hdisj i j hij
    omega
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact ⟨hfS j, hf1S j⟩
  · rw [Finset.sum_image (fun i _ j _ h => hf_strict.injective h)]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rcases Finset.mem_Icc.mp (hfI j) with ⟨_, hj_hi⟩
    rcases hord j with ⟨hNa, hab, _⟩
    have hfj_pos : (0 : ℚ) < ((f j + 1 : ℕ) : ℚ) := by positivity
    have hle : ((f j + 1 : ℕ) : ℚ) ≤ (b j : ℚ) := by
      have : f j + 1 ≤ b j := by omega
      exact_mod_cast this
    exact one_div_le_one_div_of_le hfj_pos hle

lemma c5_upper_band_mixed_blocks_le_two (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2) (m : ℕ) (a b : Fin m → ℕ)
    (hord : ∀ j : Fin m, s ⟨0, by omega⟩ ≤ a j ∧ a j ≤ b j ∧ b j ≤ s ⟨k - 1, by omega⟩)
    (hdisj : ∀ i j : Fin m, i < j → b i < a j)
    (hmix : ∀ j : Fin m, (∃ t ∈ Finset.Icc (a j) (b j), Odd t ∧ t ∉ Finset.univ.image s) ∧
                         (∃ u ∈ Finset.Icc (a j) (b j), Even u ∧ u ∉ Finset.univ.image s)) :
    ∑ n ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (n : ℚ) +
      ∑ j : Fin m, (1 : ℚ) / (b j : ℚ) ≤ 2 := by
  let S := Finset.univ.image s
  let I := Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩)
  let T := I \ S
  let E := S \ T.image (fun t => t - 1)
  have hpart := c3_surplus_partition_identity k hk s hs h1 hsum hgap
  dsimp only at hpart
  have hpick : ∀ j : Fin m, ∃ x ∈ Finset.Icc (a j) (b j - 1), x ∈ E := by
    intro j
    rcases (hmix j).1 with ⟨t, htI, htOdd, htNotS⟩
    rcases (hmix j).2 with ⟨u, huI, huEven, huNotS⟩
    rcases c5_interval_parity_switch k hk s hs h1 hgap (a j) (b j) (hord j) t u
        ⟨htI, htOdd, htNotS⟩ ⟨huI, huEven, huNotS⟩ with ⟨x, hxI, hxS, _, hxNotImg⟩
    exact ⟨x, hxI, Finset.mem_sdiff.mpr ⟨hxS, hxNotImg⟩⟩
  choose f hfI hfE using hpick
  have hf_strict : StrictMono f := by
    intro i j hij
    rcases Finset.mem_Icc.mp (hfI i) with ⟨_, hi_hi⟩
    rcases Finset.mem_Icc.mp (hfI j) with ⟨hj_lo, _⟩
    have hba := hdisj i j hij
    omega
  have hX_sub : Finset.univ.image f ⊆ E := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hfE j
  have hsum_b_le_f : ∑ j : Fin m, (1 : ℚ) / (b j : ℚ) ≤
      ∑ x ∈ Finset.univ.image f, (1 : ℚ) / (x : ℚ) := by
    rw [Finset.sum_image (fun i _ j _ h => hf_strict.injective h)]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rcases Finset.mem_Icc.mp (hfI j) with ⟨hj_lo, hj_hi⟩
    rcases hord j with ⟨hNa, hab, _⟩
    have hfj_pos : (0 : ℚ) < (f j : ℚ) := by
      have : 0 < f j := by omega
      exact_mod_cast this
    have hle : (f j : ℚ) ≤ (b j : ℚ) := by
      have : f j ≤ b j := by omega
      exact_mod_cast this
    exact one_div_le_one_div_of_le hfj_pos hle
  have hsum_f_le_E : ∑ x ∈ Finset.univ.image f, (1 : ℚ) / (x : ℚ) ≤
      ∑ x ∈ E, (1 : ℚ) / (x : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hX_sub (fun _ _ _ => by positivity)
  have hT_nonneg : (0 : ℚ) ≤ ∑ t ∈ T, (1 : ℚ) / ((t : ℚ) * ((t : ℚ) - 1)) := by
    refine Finset.sum_nonneg (fun t ht => ?_)
    have htI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht).1
    have ht2 : (2 : ℚ) ≤ (t : ℚ) := by
      have : 2 ≤ t := by omega
      exact_mod_cast this
    have hden : (0 : ℚ) < (t : ℚ) * ((t : ℚ) - 1) := by nlinarith
    exact div_nonneg zero_le_one hden.le
  linarith

lemma c6_inv_pair_ge (a d : ℚ) (h1 : 0 < a - d) (h2 : 0 < a + d) :
    2 / a ≤ 1 / (a - d) + 1 / (a + d) := by
  have ha : 0 < a := by linarith
  have h1' : a - d ≠ 0 := ne_of_gt h1
  have h2' : a + d ≠ 0 := ne_of_gt h2
  rw [div_add_div _ _ h1' h2', div_le_div_iff₀ ha (mul_pos h1 h2)]
  nlinarith [sq_nonneg d]

lemma c6_sum_Icc_add (a m : ℕ) :
    ∑ i ∈ Finset.Icc a (a + m), (1 : ℚ) / (i : ℚ) =
    ∑ j ∈ Finset.range (m + 1), (1 : ℚ) / ((a + j : ℕ) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1, Finset.sum_Icc_succ_top (by omega : a ≤ a + m + 1),
        Finset.sum_range_succ, ih, h1]

lemma c6_lower_boundary_prime_floor (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (F : Finset ℕ)
    (hF_sub : F ⊆ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩))
    (hF_cert : ∀ x ∈ F, ∃ p e K a, p.Prime ∧ 1 ≤ e ∧ 1 ≤ K ∧ 1 ≤ a ∧ a ≤ K ∧
      x = a * p ^ e ∧ s ⟨k - 1, by omega⟩ < (K + 1) * p ^ e ∧
      ∑ j ∈ Finset.Icc 1 K, ((Finset.Icc 1 K).lcm id / j) < p) :
    1 + ∑ x ∈ F, (1 : ℚ) / (x : ℚ) ≤
      ∑ n ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (n : ℚ) := by
  by_contra hnot
  have hlt : ∑ n ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (n : ℚ) <
      1 + ∑ x ∈ F, (1 : ℚ) / (x : ℚ) := lt_of_not_ge hnot
  have hsum_q : ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1 := c2_sum_rat_eq_one k s hsum
  have hS_sum : ∑ n ∈ Finset.univ.image s, (1 : ℚ) / (n : ℚ) = 1 := by
    rw [Finset.sum_image (fun i _ j _ hij => hs.injective hij)]
    exact hsum_q
  have hS_pos : ∀ n ∈ Finset.univ.image s, 0 < n := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    have hi : s ⟨0, by omega⟩ ≤ s i := hs.monotone (by simp [Fin.le_def])
    omega
  have hF_disj : ∀ x ∈ F, x ∉ Finset.univ.image s := by
    intro x hx
    rcases hF_cert x hx with ⟨p, e, K, a, hp, he, hK, ha1, haK, rfl, hmaxM, hp_gt⟩
    have hmax : ∀ n ∈ Finset.univ.image s, n < (K + 1) * p ^ e := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
      have hi : s i ≤ s ⟨k - 1, by omega⟩ := hs.monotone (by simp [Fin.le_def]; omega)
      omega
    exact c5_general_k_mult_not_mem (Finset.univ.image s) hS_pos hS_sum p e K hp he hK hmax hp_gt
      a (Finset.mem_Icc.mpr ⟨ha1, haK⟩)
  exact c5_lower_boundary_overflow k hk s hs h1 hsum F hF_sub hF_disj hlt

lemma c6_block15_mid_ge (a : ℕ) (ha : 1 ≤ a) :
    (15 : ℚ) / ((a + 7 : ℕ) : ℚ) ≤ ∑ i ∈ Finset.Icc a (a + 14), (1 : ℚ) / (i : ℚ) := by
  rw [c6_sum_Icc_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_add, Nat.cast_ofNat]
  have haq : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have p1 := c6_inv_pair_ge ((a : ℚ) + 7) 1 (by linarith) (by linarith)
  have p2 := c6_inv_pair_ge ((a : ℚ) + 7) 2 (by linarith) (by linarith)
  have p3 := c6_inv_pair_ge ((a : ℚ) + 7) 3 (by linarith) (by linarith)
  have p4 := c6_inv_pair_ge ((a : ℚ) + 7) 4 (by linarith) (by linarith)
  have p5 := c6_inv_pair_ge ((a : ℚ) + 7) 5 (by linarith) (by linarith)
  have p6 := c6_inv_pair_ge ((a : ℚ) + 7) 6 (by linarith) (by linarith)
  have p7 := c6_inv_pair_ge ((a : ℚ) + 7) 7 (by linarith) (by linarith)
  have r1 : (a : ℚ) + 7 - 1 = (a : ℚ) + 6 := by ring
  have r2 : (a : ℚ) + 7 + 1 = (a : ℚ) + 8 := by ring
  have r3 : (a : ℚ) + 7 - 2 = (a : ℚ) + 5 := by ring
  have r4 : (a : ℚ) + 7 + 2 = (a : ℚ) + 9 := by ring
  have r5 : (a : ℚ) + 7 - 3 = (a : ℚ) + 4 := by ring
  have r6 : (a : ℚ) + 7 + 3 = (a : ℚ) + 10 := by ring
  have r7 : (a : ℚ) + 7 - 4 = (a : ℚ) + 3 := by ring
  have r8 : (a : ℚ) + 7 + 4 = (a : ℚ) + 11 := by ring
  have r9 : (a : ℚ) + 7 - 5 = (a : ℚ) + 2 := by ring
  have r10 : (a : ℚ) + 7 + 5 = (a : ℚ) + 12 := by ring
  have r11 : (a : ℚ) + 7 - 6 = (a : ℚ) + 1 := by ring
  have r12 : (a : ℚ) + 7 + 6 = (a : ℚ) + 13 := by ring
  have r13 : (a : ℚ) + 7 - 7 = (a : ℚ) := by ring
  have r14 : (a : ℚ) + 7 + 7 = (a : ℚ) + 14 := by ring
  rw [r1, r2] at p1; rw [r3, r4] at p2; rw [r5, r6] at p3; rw [r7, r8] at p4
  rw [r9, r10] at p5; rw [r11, r12] at p6; rw [r13, r14] at p7
  have h0 : (a : ℚ) + (0 : ℕ) = (a : ℚ) := by simp
  rw [h0]
  have h15 : (15 : ℚ) / ((a : ℚ) + 7) = 7 * (2 / ((a : ℚ) + 7)) + 1 / ((a : ℚ) + 7) := by ring
  linarith

lemma c6_prime_witness_mixed_block (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2)
    (a b p e q f : ℕ) (hord : s ⟨0, by omega⟩ ≤ a ∧ a ≤ b ∧ b ≤ s ⟨k - 1, by omega⟩)
    (hp : p.Prime) (hp_odd : Odd p) (he : 1 ≤ e) (hp_in : p ^ e ∈ Finset.Icc a b)
    (hp_hi : s ⟨k - 1, by omega⟩ < 2 * p ^ e)
    (hq : q.Prime) (hq3 : 3 < q) (hf : 1 ≤ f) (hq_in : 2 * q ^ f ∈ Finset.Icc a b)
    (hq_hi : s ⟨k - 1, by omega⟩ < 3 * q ^ f) :
    ∃ x ∈ Finset.Icc a (b - 1),
      x ∈ Finset.univ.image s ∧ x + 1 ∈ Finset.univ.image s ∧
      x ∉ ((Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩) \
        Finset.univ.image s).image (fun y => y - 1)) := by
  have hsum_q : ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1 := c2_sum_rat_eq_one k s hsum
  have hS_sum : ∑ n ∈ Finset.univ.image s, (1 : ℚ) / (n : ℚ) = 1 := by
    rw [Finset.sum_image (fun i _ j _ hij => hs.injective hij)]
    exact hsum_q
  have hS_pos : ∀ n ∈ Finset.univ.image s, 0 < n := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    have hi : s ⟨0, by omega⟩ ≤ s i := hs.monotone (by simp [Fin.le_def])
    omega
  have hmax_p : ∀ n ∈ Finset.univ.image s, n < 2 * p ^ e := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    have hi : s i ≤ s ⟨k - 1, by omega⟩ := hs.monotone (by simp [Fin.le_def]; omega)
    omega
  have hmax_q : ∀ n ∈ Finset.univ.image s, n < 3 * q ^ f := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    have hi : s i ≤ s ⟨k - 1, by omega⟩ := hs.monotone (by simp [Fin.le_def]; omega)
    omega
  have hp_not : p ^ e ∉ Finset.univ.image s :=
    c2_unique_prime_power_not_mem (Finset.univ.image s) hS_pos hS_sum p e hp he hmax_p
  have hq_not : 2 * q ^ f ∉ Finset.univ.image s :=
    (c2_two_mult_not_mem (Finset.univ.image s) hS_pos hS_sum q f hq hq3 hf hmax_q).2
  exact c5_interval_parity_switch k hk s hs h1 hgap a b hord (p ^ e) (2 * q ^ f)
    ⟨hp_in, hp_odd.pow, hp_not⟩ ⟨hq_in, ⟨q ^ f, by ring⟩, hq_not⟩

lemma c6_prime_witness_upper_band_surplus (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    (hgap : Erdos287.max_gap k s ≤ 2)
    (m : ℕ) (a b : Fin m → ℕ)
    (hord : ∀ j : Fin m, s ⟨0, by omega⟩ ≤ a j ∧ a j ≤ b j ∧ b j ≤ s ⟨k - 1, by omega⟩)
    (hdisj : ∀ i j : Fin m, i < j → b i < a j)
    (hpw : ∀ j : Fin m, ∃ p e, p.Prime ∧ Odd p ∧ 1 ≤ e ∧
      p ^ e ∈ Finset.Icc (a j) (b j) ∧ s ⟨k - 1, by omega⟩ < 2 * p ^ e)
    (hqw : ∀ j : Fin m, ∃ q f, q.Prime ∧ 3 < q ∧ 1 ≤ f ∧
      2 * q ^ f ∈ Finset.Icc (a j) (b j) ∧ s ⟨k - 1, by omega⟩ < 3 * q ^ f) :
    ∑ n ∈ Finset.Icc (s ⟨0, by omega⟩) (s ⟨k - 1, by omega⟩), (1 : ℚ) / (n : ℚ) +
      ∑ j : Fin m, (1 : ℚ) / (b j : ℚ) ≤ 2 := by
  have hsum_q : ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1 := c2_sum_rat_eq_one k s hsum
  have hS_sum : ∑ n ∈ Finset.univ.image s, (1 : ℚ) / (n : ℚ) = 1 := by
    rw [Finset.sum_image (fun i _ j _ hij => hs.injective hij)]
    exact hsum_q
  have hS_pos : ∀ n ∈ Finset.univ.image s, 0 < n := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    have hi : s ⟨0, by omega⟩ ≤ s i := hs.monotone (by simp [Fin.le_def])
    omega
  have hmix : ∀ j : Fin m,
      (∃ t ∈ Finset.Icc (a j) (b j), Odd t ∧ t ∉ Finset.univ.image s) ∧
      (∃ u ∈ Finset.Icc (a j) (b j), Even u ∧ u ∉ Finset.univ.image s) := by
    intro j
    constructor
    · rcases hpw j with ⟨p, e, hp, hp_odd, he, hp_in, hp_hi⟩
      have hmax_p : ∀ n ∈ Finset.univ.image s, n < 2 * p ^ e := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
        have hi : s i ≤ s ⟨k - 1, by omega⟩ := hs.monotone (by simp [Fin.le_def]; omega)
        omega
      exact ⟨p ^ e, hp_in, hp_odd.pow,
        c2_unique_prime_power_not_mem (Finset.univ.image s) hS_pos hS_sum p e hp he hmax_p⟩
    · rcases hqw j with ⟨q, f, hq, hq3, hf, hq_in, hq_hi⟩
      have hmax_q : ∀ n ∈ Finset.univ.image s, n < 3 * q ^ f := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
        have hi : s i ≤ s ⟨k - 1, by omega⟩ := hs.monotone (by simp [Fin.le_def]; omega)
        omega
      exact ⟨2 * q ^ f, hq_in, ⟨q ^ f, by ring⟩,
        (c2_two_mult_not_mem (Finset.univ.image s) hS_pos hS_sum q f hq hq3 hf hmax_q).2⟩
  exact c5_upper_band_mixed_blocks_le_two k hk s hs h1 hsum hgap m a b hord hdisj hmix
