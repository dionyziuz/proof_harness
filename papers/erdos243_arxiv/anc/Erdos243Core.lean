import Mathlib

/-!
# Erdős Problem #243 — CRT-Free Core Formalization (`Erdos243Core.lean`)

Self-contained Mathlib-only Lean 4 formalization of the CRT-free core results for
Erdős Problem #243 (Erdős–Graham 1980, p. 64; Erdős–Straus 1964):
- Classical baselines (Badea 1987/1993, Erdős–Straus 1964) and exact `liminf` product-ratio /
  prefix-LCM equivalences (`c1_`, `c8_`, `c72_`).
- Sublinear positive-variation rigidity, linear positive-variation coprimality dichotomy,
  and multi-harmonic + superpolynomial overlap rigidity (`c62_`, `c66_`, `c68_`).
- Zero-density non-coprime collisions and divisibility irrationality (`c69_`).
- Single-step Sylvester lock-in, exponential repulsion dichotomy, exact-square irrationality,
  and infinitely-often linear-defect equivalence (`c73_`).
- Aho–Sloane excess divergence dichotomy and sharp `[1/2, 3/2)` floor-shift phase transition,
  including classical `Int.floor` positive-denominator tail-guarded theorems eliminating
  `Nat.floor` / `1/0 = 0` edge cases (`c74_`).

Pinned build: `leanprover/lean4:v4.35.0-rc2`, Mathlib rev `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
Verified via `cd anc && lake exe cache get && lake build` (`0 sorry`, `0 native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/


private lemma c1_strictMono_ge (a : ℕ → ℕ) (ha : StrictMono a) (n : ℕ) : n ≤ a n :=
  ha.id_le n

def c1_sylvester (s0 : ℕ) : ℕ → ℕ
  | 0 => s0
  | k + 1 => (c1_sylvester s0 k) ^ 2 - c1_sylvester s0 k + 1

private lemma c1_sylvester_ge_two (s0 : ℕ) (hs0 : 2 ≤ s0) (k : ℕ) : 2 ≤ c1_sylvester s0 k := by
  induction k with
  | zero => exact hs0
  | succ k ih =>
    simp only [c1_sylvester]
    have hsq : c1_sylvester s0 k + 1 ≤ (c1_sylvester s0 k) ^ 2 := by nlinarith
    omega

private lemma c1_sylvester_le_of_step (a : ℕ → ℕ) (N : ℕ) (haN : 2 ≤ a N)
    (hstep : ∀ k ≥ N, a k ^ 2 - a k + 1 ≤ a (k + 1)) (m : ℕ) :
    c1_sylvester (a N) m ≤ a (m + N) := by
  induction m with
  | zero => simp [c1_sylvester]
  | succ m ih =>
    simp only [c1_sylvester]
    have hge : 2 ≤ c1_sylvester (a N) m := c1_sylvester_ge_two (a N) haN m
    have hmono : c1_sylvester (a N) m ^ 2 - c1_sylvester (a N) m + 1 ≤
        a (m + N) ^ 2 - a (m + N) + 1 := by
      have h1 : c1_sylvester (a N) m ≤ c1_sylvester (a N) m ^ 2 := by nlinarith
      have h2 : a (m + N) ≤ a (m + N) ^ 2 := by nlinarith
      zify [h1, h2]
      nlinarith
    have hnext := hstep (m + N) (by omega)
    have hidx : m + 1 + N = m + N + 1 := by omega
    rw [hidx]
    omega

private lemma c1_sylvester_telescope_step (s : ℕ) (hs : 2 ≤ s) :
    (1 : ℝ) / ((s - 1 : ℕ) : ℝ) - (1 : ℝ) / (((s ^ 2 - s + 1) - 1 : ℕ) : ℝ) =
      (1 : ℝ) / (s : ℝ) := by
  have h1 : (s ^ 2 - s + 1) - 1 = s * (s - 1) := by
    have hsub : (s ^ 2 - s + 1) - 1 = s ^ 2 - s := by omega
    rw [hsub, Nat.mul_sub_left_distrib, Nat.mul_one, sq]
  rw [h1, Nat.cast_mul]
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hs1 : ((s - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < s - 1 := by omega
    positivity
  have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp
  linarith [hcast]

private lemma c1_sylvester_partial_sum (s0 : ℕ) (hs0 : 2 ≤ s0) (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (c1_sylvester s0 k : ℝ) =
      (1 : ℝ) / ((s0 - 1 : ℕ) : ℝ) - (1 : ℝ) / ((c1_sylvester s0 n - 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp [c1_sylvester]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hge : 2 ≤ c1_sylvester s0 n := c1_sylvester_ge_two s0 hs0 n
    have hstep := c1_sylvester_telescope_step (c1_sylvester s0 n) hge
    simp only [c1_sylvester]
    linarith

private lemma c1_sylvester_ge_add (s0 : ℕ) (hs0 : 2 ≤ s0) (n : ℕ) :
    s0 + n ≤ c1_sylvester s0 n := by
  induction n with
  | zero => simp [c1_sylvester]
  | succ n ih =>
    simp only [c1_sylvester]
    have hge : 2 ≤ c1_sylvester s0 n := c1_sylvester_ge_two s0 hs0 n
    have hsq : 2 * c1_sylvester s0 n ≤ (c1_sylvester s0 n) ^ 2 := by nlinarith
    omega

private lemma c1_sylvester_hasSum (s0 : ℕ) (hs0 : 2 ≤ s0) :
    HasSum (fun k => (1 : ℝ) / (c1_sylvester s0 k : ℝ)) ((1 : ℝ) / ((s0 - 1 : ℕ) : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have heq : (fun n => ∑ k ∈ Finset.range n, (1 : ℝ) / (c1_sylvester s0 k : ℝ)) =
      (fun n => (1 : ℝ) / ((s0 - 1 : ℕ) : ℝ) - (1 : ℝ) / ((c1_sylvester s0 n - 1 : ℕ) : ℝ)) := by
    funext n
    exact c1_sylvester_partial_sum s0 hs0 n
  rw [heq]
  have hzero : Filter.Tendsto (fun n => (1 : ℝ) / ((c1_sylvester s0 n - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine Filter.tendsto_atTop.mpr (fun b => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h1 : s0 + n ≤ c1_sylvester s0 n := c1_sylvester_ge_add s0 hs0 n
    have h2 : N ≤ c1_sylvester s0 n - 1 := by omega
    have h3 : (N : ℝ) ≤ ((c1_sylvester s0 n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  simpa using tendsto_const_nhds.sub hzero

private lemma c1_hasSum_real_of_rat (a : ℕ → ℕ)
    (hsum : Summable fun x => (1 : ℚ) / (a x : ℚ)) :
    ∃ q : ℚ, HasSum (fun x => (1 : ℝ) / (a x : ℝ)) (q : ℝ) := by
  obtain ⟨q, hq⟩ := hsum
  refine ⟨q, ?_⟩
  have hmap : HasSum (fun x => (((1 : ℚ) / (a x : ℚ) : ℚ) : ℝ)) (q : ℝ) :=
    hq.map (Rat.castHom ℝ) (by fun_prop)
  simpa using hmap

private lemma c1_tail_hasSum (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) :
    HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (S - ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ)) := by
  exact (hasSum_nat_add_iff' (f := fun x => (1 : ℝ) / (a x : ℝ)) N).mpr hS

private lemma c1_tail_hasSum_rat (a : ℕ → ℕ) (q : ℚ)
    (hq : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) (q : ℝ)) (N : ℕ) :
    HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (((q - ∑ i ∈ Finset.range N, (1 : ℚ) / (a i : ℚ) : ℚ) : ℝ)) := by
  have h := c1_tail_hasSum a (q : ℝ) hq N
  simpa [Rat.cast_sub, Rat.cast_sum] using h

private lemma c1_tail_sum_eq_sub (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) =
      S - ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ) :=
  (c1_tail_hasSum a S hS N).tsum_eq

private lemma c1_tail_step (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) =
      (1 : ℝ) / (a N : ℝ) + ∑' k, (1 : ℝ) / (a (k + (N + 1)) : ℝ) := by
  rw [c1_tail_sum_eq_sub a S hS N, c1_tail_sum_eq_sub a S hS (N + 1), Finset.sum_range_succ]
  ring

private lemma c1_tail_pos (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) :
    0 < ∑' k, (1 : ℝ) / (a (k + N) : ℝ) := by
  have htail : Summable (fun k => (1 : ℝ) / (a (k + N) : ℝ)) :=
    (c1_tail_hasSum a S hS N).summable
  have hle : (1 : ℝ) / (a (1 + N) : ℝ) ≤ ∑' k, (1 : ℝ) / (a (k + N) : ℝ) :=
    htail.le_tsum 1 (fun k _ => by positivity)
  have hpos : 0 < a (1 + N) := by
    have := c1_strictMono_ge a ha (1 + N)
    omega
  have h1 : (0 : ℝ) < (1 : ℝ) / (a (1 + N) : ℝ) := by positivity
  linarith

def c1_badea_V (a : ℕ → ℕ) (N : ℕ) (v0 : ℕ) : ℕ → ℕ
  | 0 => v0
  | j + 1 => c1_badea_V a N v0 j * a (N + j)

def c1_badea_U (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ) : ℕ → ℤ
  | 0 => u0
  | j + 1 => c1_badea_U a N u0 v0 j * (a (N + j) : ℤ) - (c1_badea_V a N v0 j : ℤ)

private lemma c1_badea_V_pos (a : ℕ → ℕ) (N : ℕ) (v0 : ℕ) (hv0 : 0 < v0)
    (hapos : ∀ j, 0 < a (N + j)) (j : ℕ) :
    0 < c1_badea_V a N v0 j := by
  induction j with
  | zero => exact hv0
  | succ j ih =>
    simp only [c1_badea_V]
    exact Nat.mul_pos ih (hapos j)

private lemma c1_badea_invariant (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (u0 : ℤ) (v0 : ℕ) (hv0 : 0 < v0)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (u0 : ℝ) / (v0 : ℝ)) (j : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) =
      (c1_badea_U a N u0 v0 j : ℝ) / (c1_badea_V a N v0 j : ℝ) := by
  induction j with
  | zero => simpa [c1_badea_U, c1_badea_V] using hinit
  | succ j ih =>
    have hstep := c1_tail_step a S hS (N + j)
    have hidx : N + (j + 1) = (N + j) + 1 := by omega
    rw [hidx]
    have hsub : (∑' k, (1 : ℝ) / (a (k + (N + j + 1)) : ℝ)) =
        (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) - (1 : ℝ) / (a (N + j) : ℝ) := by
      linarith
    rw [hsub, ih]
    simp only [c1_badea_U, c1_badea_V, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    have hV : (c1_badea_V a N v0 j : ℝ) ≠ 0 := by
      have := c1_badea_V_pos a N v0 hv0 hapos j
      positivity
    have ha : (a (N + j) : ℝ) ≠ 0 := by
      have := hapos j
      positivity
    field_simp

private lemma c1_badea_U_pos (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (u0 : ℤ) (v0 : ℕ) (hv0 : 0 < v0)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (u0 : ℝ) / (v0 : ℝ)) (j : ℕ) :
    0 < c1_badea_U a N u0 v0 j := by
  have hinv := c1_badea_invariant a S hS N u0 v0 hv0 hapos hinit j
  have hpos := c1_tail_pos a ha S hS (N + j)
  rw [hinv] at hpos
  have hV : (0 : ℝ) < (c1_badea_V a N v0 j : ℝ) := by
    have := c1_badea_V_pos a N v0 hv0 hapos j
    positivity
  have hU : (0 : ℝ) < (c1_badea_U a N u0 v0 j : ℝ) := (div_pos_iff_of_pos_right hV).mp hpos
  exact_mod_cast hU

private lemma c1_badea_U_le_of_tail_le (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ) (j : ℕ)
    (hV : 0 < c1_badea_V a N v0 j) (ha2 : 2 ≤ a (N + j))
    (hle : (c1_badea_U a N u0 v0 j : ℝ) / (c1_badea_V a N v0 j : ℝ) ≤
      (1 : ℝ) / ((a (N + j) - 1 : ℕ) : ℝ)) :
    c1_badea_U a N u0 v0 (j + 1) ≤ c1_badea_U a N u0 v0 j := by
  have hVR : (0 : ℝ) < (c1_badea_V a N v0 j : ℝ) := by positivity
  have ha1 : (0 : ℝ) < ((a (N + j) - 1 : ℕ) : ℝ) := by
    have : 0 < a (N + j) - 1 := by omega
    positivity
  have hmul : (c1_badea_U a N u0 v0 j : ℝ) * ((a (N + j) - 1 : ℕ) : ℝ) ≤
      (c1_badea_V a N v0 j : ℝ) := by
    have h1 := (div_le_div_iff₀ hVR ha1).mp hle
    linarith
  have hcast : ((a (N + j) - 1 : ℕ) : ℝ) = (a (N + j) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hmul
  have hR : (c1_badea_U a N u0 v0 (j + 1) : ℝ) ≤ (c1_badea_U a N u0 v0 j : ℝ) := by
    simp only [c1_badea_U, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linarith
  exact_mod_cast hR

private lemma c1_badea_U_lt_of_tail_lt (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 : ℕ) (j : ℕ)
    (hV : 0 < c1_badea_V a N v0 j) (ha2 : 2 ≤ a (N + j))
    (hlt : (c1_badea_U a N u0 v0 j : ℝ) / (c1_badea_V a N v0 j : ℝ) <
      (1 : ℝ) / ((a (N + j) - 1 : ℕ) : ℝ)) :
    c1_badea_U a N u0 v0 (j + 1) < c1_badea_U a N u0 v0 j := by
  have hVR : (0 : ℝ) < (c1_badea_V a N v0 j : ℝ) := by positivity
  have ha1 : (0 : ℝ) < ((a (N + j) - 1 : ℕ) : ℝ) := by
    have : 0 < a (N + j) - 1 := by omega
    positivity
  have hmul : (c1_badea_U a N u0 v0 j : ℝ) * ((a (N + j) - 1 : ℕ) : ℝ) <
      (c1_badea_V a N v0 j : ℝ) := by
    have h1 := (div_lt_div_iff₀ hVR ha1).mp hlt
    linarith
  have hcast : ((a (N + j) - 1 : ℕ) : ℝ) = (a (N + j) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hmul
  have hR : (c1_badea_U a N u0 v0 (j + 1) : ℝ) < (c1_badea_U a N u0 v0 j : ℝ) := by
    simp only [c1_badea_U, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linarith
  exact_mod_cast hR

private lemma c1_antitone_int_nonneg_eventually_const (f : ℕ → ℤ)
    (hnn : ∀ j, 0 ≤ f j) (hanti : ∀ j, f (j + 1) ≤ f j) :
    ∃ J, ∀ j ≥ J, f (j + 1) = f j := by
  classical
  have hle : ∀ {i j}, i ≤ j → f j ≤ f i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans (hanti m) ih
  have hex : ∃ m : ℕ, ∃ j : ℕ, (f j).toNat = m := ⟨(f 0).toNat, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨J, hJ⟩ := Nat.find_spec hex
  refine ⟨J, fun j hj => ?_⟩
  have h1 : f j ≤ f J := hle hj
  have h2 : f (j + 1) ≤ f j := hanti j
  have hmin1 : m ≤ (f j).toNat := Nat.find_min' hex ⟨j, rfl⟩
  have hmin2 : m ≤ (f (j + 1)).toNat := Nat.find_min' hex ⟨j + 1, rfl⟩
  have hnnJ := hnn J
  have hnnj := hnn j
  have hnnj1 := hnn (j + 1)
  omega

private lemma c1_tail_le_sylvester (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (haN : 2 ≤ a N)
    (hstep : ∀ k ≥ N, a k ^ 2 - a k + 1 ≤ a (k + 1)) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) ≤ (1 : ℝ) / ((a N - 1 : ℕ) : ℝ) := by
  have hta : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) :=
    (c1_tail_hasSum a S hS N).summable.hasSum
  have hts : HasSum (fun k => (1 : ℝ) / (c1_sylvester (a N) k : ℝ))
      ((1 : ℝ) / ((a N - 1 : ℕ) : ℝ)) :=
    c1_sylvester_hasSum (a N) haN
  refine hasSum_le (fun k => ?_) hta hts
  have hge2 : 2 ≤ c1_sylvester (a N) k := c1_sylvester_ge_two (a N) haN k
  have hle : c1_sylvester (a N) k ≤ a (k + N) := c1_sylvester_le_of_step a N haN hstep k
  have hpos : (0 : ℝ) < (c1_sylvester (a N) k : ℝ) := by positivity
  have hleR : (c1_sylvester (a N) k : ℝ) ≤ (a (k + N) : ℝ) := by exact_mod_cast hle
  exact one_div_le_one_div_of_le hpos hleR

private lemma c1_tail_lt_sylvester_of_strict (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (haN : 2 ≤ a N)
    (hstep : ∀ k ≥ N, a k ^ 2 - a k + 1 ≤ a (k + 1))
    (hstrict : a N ^ 2 - a N + 1 < a (N + 1)) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) < (1 : ℝ) / ((a N - 1 : ℕ) : ℝ) := by
  have hta : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) :=
    (c1_tail_hasSum a S hS N).summable.hasSum
  have hts : HasSum (fun k => (1 : ℝ) / (c1_sylvester (a N) k : ℝ))
      ((1 : ℝ) / ((a N - 1 : ℕ) : ℝ)) :=
    c1_sylvester_hasSum (a N) haN
  refine hasSum_lt (i := 1) (fun k => ?_) ?_ hta hts
  · have hge2 : 2 ≤ c1_sylvester (a N) k := c1_sylvester_ge_two (a N) haN k
    have hle : c1_sylvester (a N) k ≤ a (k + N) := c1_sylvester_le_of_step a N haN hstep k
    have hpos : (0 : ℝ) < (c1_sylvester (a N) k : ℝ) := by positivity
    have hleR : (c1_sylvester (a N) k : ℝ) ≤ (a (k + N) : ℝ) := by exact_mod_cast hle
    exact one_div_le_one_div_of_le hpos hleR
  · have hpos : (0 : ℝ) < (c1_sylvester (a N) 1 : ℝ) := by
      have := c1_sylvester_ge_two (a N) haN 1
      positivity
    have hlt : c1_sylvester (a N) 1 < a (1 + N) := by
      simp only [c1_sylvester]
      have hidx : 1 + N = N + 1 := by omega
      rw [hidx]
      exact hstrict
    have hltR : (c1_sylvester (a N) 1 : ℝ) < (a (1 + N) : ℝ) := by exact_mod_cast hlt
    exact one_div_lt_one_div_of_lt hpos hltR

lemma c1_badea_super_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (hsum : Summable fun x => (1 : ℚ) / (a x : ℚ))
    (hsuper : ∀ᶠ n in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨q, hq⟩ := c1_hasSum_real_of_rat a hsum
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hsuper
  let N := max N0 2
  have hstep : ∀ k ≥ N, a k ^ 2 - a k + 1 ≤ a (k + 1) := by
    intro k hk
    have hk1 : N0 ≤ k + 1 := by omega
    have h := hN0 (k + 1) hk1
    simpa using h
  have hapos : ∀ j, 0 < a (N + j) := by
    intro j
    have := c1_strictMono_ge a ha (N + j)
    omega
  have ha2 : ∀ j, 2 ≤ a (N + j) := by
    intro j
    have := c1_strictMono_ge a ha (N + j)
    omega
  let r0 : ℚ := q - ∑ i ∈ Finset.range N, (1 : ℚ) / (a i : ℚ)
  have hr0 : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0.num : ℝ) / (r0.den : ℝ) := by
    have ht := (c1_tail_hasSum_rat a q hq N).tsum_eq
    rw [ht, ← Rat.cast_def]
  have hv0 : 0 < r0.den := r0.pos
  have hinv := c1_badea_invariant a (q : ℝ) hq N r0.num r0.den hv0 hapos hr0
  have hUpos := c1_badea_U_pos a ha (q : ℝ) hq N r0.num r0.den hv0 hapos hr0
  have hUanti : ∀ j, c1_badea_U a N r0.num r0.den (j + 1) ≤ c1_badea_U a N r0.num r0.den j := by
    intro j
    have htle : (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) ≤
        (1 : ℝ) / ((a (N + j) - 1 : ℕ) : ℝ) :=
      c1_tail_le_sylvester a (q : ℝ) hq (N + j) (ha2 j) (fun k hk => hstep k (by omega))
    rw [hinv j] at htle
    exact c1_badea_U_le_of_tail_le a N r0.num r0.den j
      (c1_badea_V_pos a N r0.den hv0 hapos j) (ha2 j) htle
  obtain ⟨J, hJ⟩ := c1_antitone_int_nonneg_eventually_const
    (c1_badea_U a N r0.num r0.den) (fun j => le_of_lt (hUpos j)) hUanti
  refine Filter.eventually_atTop.mpr ⟨N + J + 1, fun n hn => ?_⟩
  let j := n - 1 - N
  have hj : J ≤ j := by omega
  have hNj : N + j = n - 1 := by omega
  have hNj1 : N + j + 1 = n := by omega
  have hle : a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n := by
    have h1 := hstep (N + j) (by omega)
    rw [hNj1, hNj] at h1
    exact h1
  by_contra hne
  have hlt : a (N + j) ^ 2 - a (N + j) + 1 < a (N + j + 1) := by
    rw [hNj1, hNj]
    omega
  have htlt : (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) <
      (1 : ℝ) / ((a (N + j) - 1 : ℕ) : ℝ) :=
    c1_tail_lt_sylvester_of_strict a (q : ℝ) hq (N + j) (ha2 j)
      (fun k hk => hstep k (by omega)) hlt
  rw [hinv j] at htlt
  have hdrop := c1_badea_U_lt_of_tail_lt a N r0.num r0.den j
    (c1_badea_V_pos a N r0.den hv0 hapos j) (ha2 j) htlt
  have heq := hJ j hj
  omega

private lemma c1_geom_lower_of_doubling (a : ℕ → ℕ) (N : ℕ)
    (hdbl : ∀ k ≥ N, 2 * a k ≤ a (k + 1)) (k : ℕ) :
    2 ^ k * a N ≤ a (k + N) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hdbl (k + N) (by omega)
    have hidx : k + 1 + N = k + N + 1 := by omega
    rw [hidx, pow_succ']
    calc 2 * 2 ^ k * a N = 2 * (2 ^ k * a N) := by ring
      _ ≤ 2 * a (k + N) := Nat.mul_le_mul_left 2 ih
      _ ≤ a (k + N + 1) := hstep

private lemma c1_tail_le_two_div_of_doubling (a : ℕ → ℕ) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (haN : 0 < a N)
    (hdbl : ∀ k ≥ N, 2 * a k ≤ a (k + 1)) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) ≤ (2 : ℝ) / (a N : ℝ) := by
  have hta : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) :=
    (c1_tail_hasSum a S hS N).summable.hasSum
  have hgeom : HasSum (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num at h
    exact h
  have hts : HasSum (fun k : ℕ => (1 : ℝ) / (a N : ℝ) * (1 / 2 : ℝ) ^ k) ((2 : ℝ) / (a N : ℝ)) := by
    have h := hgeom.mul_left ((1 : ℝ) / (a N : ℝ))
    convert h using 1
    ring
  refine hasSum_le (fun k => ?_) hta hts
  have hle : 2 ^ k * a N ≤ a (k + N) := c1_geom_lower_of_doubling a N hdbl k
  have hpos : (0 : ℝ) < ((2 ^ k * a N : ℕ) : ℝ) := by positivity
  have hleR : ((2 ^ k * a N : ℕ) : ℝ) ≤ (a (k + N) : ℝ) := by exact_mod_cast hle
  have hdiv := one_div_le_one_div_of_le hpos hleR
  have heq : (1 : ℝ) / ((2 ^ k * a N : ℕ) : ℝ) = (1 : ℝ) / (a N : ℝ) * (1 / 2 : ℝ) ^ k := by
    push_cast
    rw [one_div_pow]
    ring
  linarith

private lemma c1_tendsto_ratio_succ (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (a (n + 1) : ℝ) / (a n : ℝ) ^ 2) Filter.atTop (nhds 1) := by
  have h := htend.comp (Filter.tendsto_add_atTop_nat 1)
  exact h.congr (fun n => by simp only [Function.comp_apply, Nat.add_sub_cancel])

private lemma c1_eventually_doubling (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop, 2 * a n ≤ a (n + 1) := by
  have hsucc := c1_tendsto_ratio_succ a htend
  have hhalf : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 :=
    hsucc.eventually (Ioi_mem_nhds (by norm_num))
  have hge4 : ∀ᶠ n in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
  filter_upwards [hhalf, hge4] with n hratio hn4
  have ha4 : 4 ≤ a n := le_trans hn4 (c1_strictMono_ge a ha n)
  have haR : (4 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha4
  have hpos : (0 : ℝ) < (a n : ℝ) ^ 2 := by positivity
  have hmul : (1 / 2 : ℝ) * (a n : ℝ) ^ 2 < (a (n + 1) : ℝ) := (lt_div_iff₀ hpos).mp hratio
  have h2R : (2 * a n : ℝ) ≤ (a (n + 1) : ℝ) := by
    nlinarith
  exact_mod_cast h2R

private lemma c1_tendsto_mul_tail (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (a n : ℝ) * ∑' k, (1 : ℝ) / (a (k + n) : ℝ)) Filter.atTop (nhds 1) := by
  have hdbl := c1_eventually_doubling a ha htend
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hdbl
  have hlower : ∀ᶠ n in Filter.atTop, (1 : ℝ) ≤ (a n : ℝ) * ∑' k, (1 : ℝ) / (a (k + n) : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hapos : 0 < a n := by
      have := c1_strictMono_ge a ha n
      omega
    have hstep := c1_tail_step a S hS n
    have htp := c1_tail_pos a ha S hS (n + 1)
    have hge : (1 : ℝ) / (a n : ℝ) ≤ ∑' k, (1 : ℝ) / (a (k + n) : ℝ) := by linarith
    have haR : (0 : ℝ) < (a n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt haR)
    have hcancel : (a n : ℝ) * ((1 : ℝ) / (a n : ℝ)) = 1 := by field_simp
    linarith
  have hupper : ∀ᶠ n in Filter.atTop,
      (a n : ℝ) * ∑' k, (1 : ℝ) / (a (k + n) : ℝ) ≤ 1 + 2 * (a n : ℝ) / (a (n + 1) : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨max N0 1, fun n hn => ?_⟩
    have hapos : 0 < a n := by
      have := c1_strictMono_ge a ha n
      omega
    have hapos1 : 0 < a (n + 1) := by
      have := c1_strictMono_ge a ha (n + 1)
      omega
    have hstep := c1_tail_step a S hS n
    have htail2 : (∑' k, (1 : ℝ) / (a (k + (n + 1)) : ℝ)) ≤ (2 : ℝ) / (a (n + 1) : ℝ) :=
      c1_tail_le_two_div_of_doubling a S hS (n + 1) hapos1 (fun k hk => hN0 k (by omega))
    have hle : (∑' k, (1 : ℝ) / (a (k + n) : ℝ)) ≤
        (1 : ℝ) / (a n : ℝ) + (2 : ℝ) / (a (n + 1) : ℝ) := by linarith
    have haR : (0 : ℝ) < (a n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt haR)
    have hsimp : (a n : ℝ) * ((1 : ℝ) / (a n : ℝ) + (2 : ℝ) / (a (n + 1) : ℝ)) =
        1 + 2 * (a n : ℝ) / (a (n + 1) : ℝ) := by
      field_simp
    linarith
  have hzero : Filter.Tendsto (fun n => (a n : ℝ) / (a (n + 1) : ℝ)) Filter.atTop (nhds 0) := by
    have hsucc := c1_tendsto_ratio_succ a htend
    have hinv : Filter.Tendsto (fun n => ((a (n + 1) : ℝ) / (a n : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 1) := by
      simpa using hsucc.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have h1a : Filter.Tendsto (fun n => (1 : ℝ) / (a n : ℝ)) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine Filter.tendsto_atTop.mpr (fun b => ?_)
      obtain ⟨M, hM⟩ := exists_nat_gt b
      refine Filter.eventually_atTop.mpr ⟨M, fun n hn => ?_⟩
      have hle : M ≤ a n := le_trans hn (c1_strictMono_ge a ha n)
      have hleR : (M : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hle
      linarith
    have hprod := hinv.mul h1a
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hapos : 0 < a n := by
      have := c1_strictMono_ge a ha n
      omega
    have hapos1 : 0 < a (n + 1) := by
      have := c1_strictMono_ge a ha (n + 1)
      omega
    have haR : (a n : ℝ) ≠ 0 := by positivity
    have ha1R : (a (n + 1) : ℝ) ≠ 0 := by positivity
    field_simp
  have hup_tend : Filter.Tendsto (fun n => 1 + 2 * (a n : ℝ) / (a (n + 1) : ℝ)) Filter.atTop (nhds 1) := by
    have h2 : Filter.Tendsto (fun n => 1 + 2 * ((a n : ℝ) / (a (n + 1) : ℝ))) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hzero.const_mul 2)
    refine h2.congr (fun n => by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend hlower hupper

private lemma c2_nat_sylvester_of_int_eq (x y : ℕ)
    (h : (y : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) + 1) :
    y = x ^ 2 - x + 1 := by
  have hx : x ≤ x ^ 2 := by simpa only [sq] using Nat.le_mul_self x
  have h1 : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hx, Nat.cast_pow, Nat.cast_one]
  exact_mod_cast h.trans h1.symm

private lemma c2_badea_V_eq_mul_prod (a : ℕ → ℕ) (N v0 j : ℕ) :
    c1_badea_V a N v0 j = v0 * ∏ i ∈ Finset.range j, a (N + i) := by
  induction j with
  | zero => simp only [c1_badea_V, Finset.range_zero, Finset.prod_empty, mul_one]
  | succ j ih =>
    simp only [c1_badea_V, Finset.prod_range_succ]
    rw [ih, mul_assoc]

private lemma c2_rat_den_dvd_of_mul_eq_int (q : ℚ) (n : ℕ) (z : ℤ)
    (h : q * (n : ℚ) = (z : ℚ)) : q.den ∣ n := by
  have hqmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have h1 : (z : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (n : ℚ) := by
    calc
      (z : ℚ) * (q.den : ℚ) = (q * (n : ℚ)) * (q.den : ℚ) := by rw [h]
      _ = (q * (q.den : ℚ)) * (n : ℚ) := by ring
      _ = (q.num : ℚ) * (n : ℚ) := by rw [hqmul]
  have h2 : z * (q.den : ℤ) = q.num * (n : ℤ) := by
    exact_mod_cast h1
  have h3 : z.natAbs * q.den = q.num.natAbs * n := by
    have := congrArg Int.natAbs h2
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvd : q.den ∣ q.num.natAbs * n := ⟨z.natAbs, by rw [mul_comm q.den z.natAbs]; exact h3.symm⟩
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd

private lemma c2_rat_sub_unit_den_dvd_lcm (r : ℚ) (m : ℕ) (hm : 0 < m) :
    (r - (1 : ℚ) / (m : ℚ)).den ∣ Nat.lcm r.den m := by
  set L : ℕ := Nat.lcm r.den m
  obtain ⟨k1, hk1⟩ := Nat.dvd_lcm_left r.den m
  obtain ⟨k2, hk2⟩ := Nat.dvd_lcm_right r.den m
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hrmul : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
  have hL1 : (L : ℚ) = (r.den : ℚ) * (k1 : ℚ) := by exact_mod_cast hk1
  have hL2 : (L : ℚ) = (m : ℚ) * (k2 : ℚ) := by exact_mod_cast hk2
  have hterm1 : r * (L : ℚ) = (r.num : ℚ) * (k1 : ℚ) := by
    rw [hL1, ← mul_assoc, hrmul]
  have hterm2 : (1 : ℚ) / (m : ℚ) * (L : ℚ) = (k2 : ℚ) := by
    rw [hL2, ← mul_assoc, one_div_mul_cancel hm0, one_mul]
  have hmul : (r - (1 : ℚ) / (m : ℚ)) * (L : ℚ) = ((r.num * (k1 : ℤ) - (k2 : ℤ) : ℤ) : ℚ) := by
    rw [sub_mul, hterm1, hterm2]
    push_cast
    ring
  exact c2_rat_den_dvd_of_mul_eq_int (r - (1 : ℚ) / (m : ℚ)) L (r.num * (k1 : ℤ) - (k2 : ℤ)) hmul

private lemma c2_rat_tail_den_dvd_lcm (a : ℕ → ℕ) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j)) (j : ℕ) :
    (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).den ∣
      Nat.lcm r0.den ((Finset.range j).lcm (fun i => a (N + i))) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Finset.lcm_empty, Nat.lcm_one_right]
    exact dvd_refl _
  | succ j ih =>
    rw [Finset.sum_range_succ, ← sub_sub]
    have h1 := c2_rat_sub_unit_den_dvd_lcm
      (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)) (a (N + j)) (hapos j)
    have h2 : Nat.lcm (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).den (a (N + j)) ∣
        Nat.lcm r0.den ((Finset.range (j + 1)).lcm (fun i => a (N + i))) := by
      apply Nat.lcm_dvd
      · refine dvd_trans ih (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ?_)
        refine dvd_trans (Finset.lcm_dvd fun i hi => ?_) (Nat.dvd_lcm_right _ _)
        exact Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
      · refine dvd_trans ?_ (Nat.dvd_lcm_right _ _)
        exact Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_self j))
    exact dvd_trans h1 h2

private lemma c2_rat_tail_eq_badea_div (a : ℕ → ℕ) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j)) (j : ℕ) :
    ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) =
      (c1_badea_U a N r0.num r0.den j : ℝ) / (c1_badea_V a N r0.den j : ℝ) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, c1_badea_U, c1_badea_V, Rat.cast_def]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← sub_sub, Rat.cast_sub, ih]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have hV : (c1_badea_V a N r0.den j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (c1_badea_V_pos a N r0.den r0.pos hapos j))
    have ha : (a (N + j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hapos j))
    simp only [c1_badea_U, c1_badea_V, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp [hV, ha]

def c2_badea_g (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 j : ℕ) : ℕ :=
  Nat.gcd (c1_badea_U a N u0 v0 j).natAbs (c1_badea_V a N v0 j)

private lemma c2_badea_g_dvd_succ (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 j : ℕ) :
    c2_badea_g a N u0 v0 j ∣ c2_badea_g a N u0 v0 (j + 1) := by
  have hdu : c2_badea_g a N u0 v0 j ∣ (c1_badea_U a N u0 v0 j).natAbs := Nat.gcd_dvd_left _ _
  have hdv : c2_badea_g a N u0 v0 j ∣ c1_badea_V a N v0 j := Nat.gcd_dvd_right _ _
  have hduZ : (c2_badea_g a N u0 v0 j : ℤ) ∣ c1_badea_U a N u0 v0 j := Int.natCast_dvd.mpr hdu
  have hdvZ : (c2_badea_g a N u0 v0 j : ℤ) ∣ (c1_badea_V a N v0 j : ℤ) := Int.ofNat_dvd.mpr hdv
  have hu1Z : (c2_badea_g a N u0 v0 j : ℤ) ∣ c1_badea_U a N u0 v0 (j + 1) := by
    change (c2_badea_g a N u0 v0 j : ℤ) ∣
      c1_badea_U a N u0 v0 j * (a (N + j) : ℤ) - (c1_badea_V a N v0 j : ℤ)
    exact dvd_sub (dvd_mul_of_dvd_left hduZ _) hdvZ
  have hu1 : c2_badea_g a N u0 v0 j ∣ (c1_badea_U a N u0 v0 (j + 1)).natAbs :=
    Int.natCast_dvd.mp hu1Z
  have hv1 : c2_badea_g a N u0 v0 j ∣ c1_badea_V a N v0 (j + 1) :=
    dvd_mul_of_dvd_left hdv _
  exact Nat.dvd_gcd hu1 hv1

private lemma c2_badea_g_mul_reduced (a : ℕ → ℕ) (N : ℕ) (u0 : ℤ) (v0 j : ℕ)
    (hUpos : 0 < c1_badea_U a N u0 v0 j) (hVpos : 0 < c1_badea_V a N v0 j)
    (r : ℚ) (hr : (r : ℝ) = (c1_badea_U a N u0 v0 j : ℝ) / (c1_badea_V a N v0 j : ℝ)) :
    (c2_badea_g a N u0 v0 j : ℤ) * r.num = c1_badea_U a N u0 v0 j ∧
    c2_badea_g a N u0 v0 j * r.den = c1_badea_V a N v0 j := by
  have hdenne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hVne : (c1_badea_V a N v0 j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hVpos)
  have hcrossR : (r.num : ℝ) * (c1_badea_V a N v0 j : ℝ) =
      (c1_badea_U a N u0 v0 j : ℝ) * (r.den : ℝ) := by
    rw [Rat.cast_def] at hr
    exact (div_eq_div_iff hdenne hVne).mp hr
  have hcross : r.num * (c1_badea_V a N v0 j : ℤ) =
      c1_badea_U a N u0 v0 j * (r.den : ℤ) := by
    exact_mod_cast hcrossR
  have hnumpos : 0 < r.num := by
    have hVposZ : (0 : ℤ) < (c1_badea_V a N v0 j : ℤ) := by exact_mod_cast hVpos
    have hdenposZ : (0 : ℤ) < (r.den : ℤ) := by exact_mod_cast r.pos
    nlinarith
  have hcrossNat : r.num.natAbs * c1_badea_V a N v0 j =
      (c1_badea_U a N u0 v0 j).natAbs * r.den := by
    have := congrArg Int.natAbs hcross
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvdV : r.den ∣ c1_badea_V a N v0 j := by
    have hdvd : r.den ∣ r.num.natAbs * c1_badea_V a N v0 j :=
      ⟨(c1_badea_U a N u0 v0 j).natAbs, by rw [mul_comm r.den]; exact hcrossNat⟩
    exact r.reduced.symm.dvd_of_dvd_mul_left hdvd
  obtain ⟨d, hd⟩ := hdvdV
  have hUeqNat : (c1_badea_U a N u0 v0 j).natAbs = d * r.num.natAbs := by
    have h1 : (d * r.num.natAbs) * r.den = (c1_badea_U a N u0 v0 j).natAbs * r.den := by
      calc
        (d * r.num.natAbs) * r.den = r.num.natAbs * (r.den * d) := by ring
        _ = r.num.natAbs * c1_badea_V a N v0 j := by rw [← hd]
        _ = (c1_badea_U a N u0 v0 j).natAbs * r.den := hcrossNat
    exact (Nat.mul_right_cancel r.pos h1).symm
  have hVeqNat : c1_badea_V a N v0 j = d * r.den := by rw [hd, mul_comm]
  have hg : c2_badea_g a N u0 v0 j = d := by
    unfold c2_badea_g
    rw [hUeqNat, hVeqNat, Nat.gcd_mul_left, r.reduced.gcd_eq_one, mul_one]
  rw [hg]
  refine ⟨?_, hVeqNat.symm⟩
  have hnum_abs : ((r.num.natAbs : ℕ) : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnumpos)
  have hU_abs : (((c1_badea_U a N u0 v0 j).natAbs : ℕ) : ℤ) = c1_badea_U a N u0 v0 j :=
    Int.natAbs_of_nonneg (le_of_lt hUpos)
  have hZ : ((d * r.num.natAbs : ℕ) : ℤ) = (((c1_badea_U a N u0 v0 j).natAbs : ℕ) : ℤ) := by
    exact_mod_cast hUeqNat.symm
  rw [Nat.cast_mul, hnum_abs, hU_abs] at hZ
  exact hZ

private lemma c3_badea_U_diff_ratio_tendsto (a : ℕ → ℕ)
    (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (u0 : ℤ) (v0 : ℕ) (hv0 : 0 < v0) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (u0 : ℝ) / (v0 : ℝ)) :
    Filter.Tendsto
      (fun j => ((c1_badea_U a N u0 v0 (j + 1) : ℝ) - (c1_badea_U a N u0 v0 j : ℝ)) /
        (c1_badea_U a N u0 v0 j : ℝ))
      Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun j : ℕ => N + j) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun j hj => by omega⟩
  have h1 : Filter.Tendsto (fun j => (a (N + j) : ℝ) * ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ))
      Filter.atTop (nhds 1) :=
    (c1_tendsto_mul_tail a ha S hS htend).comp hshift
  have h2 : Filter.Tendsto
      (fun j => (a (N + (j + 1)) : ℝ) * ∑' k, (1 : ℝ) / (a (k + (N + (j + 1))) : ℝ))
      Filter.atTop (nhds 1) :=
    h1.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : Filter.Tendsto (fun j => (a (N + j + 1) : ℝ) / (a (N + j) : ℝ) ^ 2)
      Filter.atTop (nhds 1) :=
    (c1_tendsto_ratio_succ a htend).comp hshift
  have hq : Filter.Tendsto
      (fun j =>
        (((a (N + (j + 1)) : ℝ) * ∑' k, (1 : ℝ) / (a (k + (N + (j + 1))) : ℝ)) /
          ((a (N + j) : ℝ) * ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ))) /
        ((a (N + j + 1) : ℝ) / (a (N + j) : ℝ) ^ 2) - 1)
      Filter.atTop (nhds 0) := by
    have hdiv1 := h2.div h1 (by norm_num)
    have hdiv2 := hdiv1.div h3 (by norm_num)
    have hsub := hdiv2.sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [Function.comp_def] using hsub
  refine hq.congr fun j => ?_
  have hinv_j := c1_badea_invariant a S hS N u0 v0 hv0 hapos hinit j
  have hinv_j1 := c1_badea_invariant a S hS N u0 v0 hv0 hapos hinit (j + 1)
  have hVj_pos : (0 : ℝ) < (c1_badea_V a N v0 j : ℝ) := by
    exact_mod_cast c1_badea_V_pos a N v0 hv0 hapos j
  have hUj_pos : (0 : ℝ) < (c1_badea_U a N u0 v0 j : ℝ) := by
    exact_mod_cast c1_badea_U_pos a ha S hS N u0 v0 hv0 hapos hinit j
  have ha0_pos : (0 : ℝ) < (a (N + j) : ℝ) := by exact_mod_cast hapos j
  have ha1_pos : (0 : ℝ) < (a (N + (j + 1)) : ℝ) := by exact_mod_cast hapos (j + 1)
  have hVsucc_nat : c1_badea_V a N v0 (j + 1) = c1_badea_V a N v0 j * a (N + j) := rfl
  have hVsucc : (c1_badea_V a N v0 (j + 1) : ℝ) = (c1_badea_V a N v0 j : ℝ) * (a (N + j) : ℝ) := by
    rw [hVsucc_nat, Nat.cast_mul]
  have hidx : N + j + 1 = N + (j + 1) := by omega
  rw [hinv_j, hinv_j1, hVsucc, hidx]
  set x : ℝ := (c1_badea_U a N u0 v0 j : ℝ)
  set x1 : ℝ := (c1_badea_U a N u0 v0 (j + 1) : ℝ)
  set v : ℝ := (c1_badea_V a N v0 j : ℝ)
  set a0 : ℝ := (a (N + j) : ℝ)
  set a1 : ℝ := (a (N + (j + 1)) : ℝ)
  have hv0' : v ≠ 0 := ne_of_gt hVj_pos
  have hx0' : x ≠ 0 := ne_of_gt hUj_pos
  have ha0' : a0 ≠ 0 := ne_of_gt ha0_pos
  have ha1' : a1 ≠ 0 := ne_of_gt ha1_pos
  field_simp [hv0', hx0', ha0', ha1']

private lemma c3_reduced_step_rec (a : ℕ → ℕ)
    (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    let rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
    let rj1 : ℚ := r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)
    let c : ℕ := c2_badea_g a N r0.num r0.den (j + 1) / c2_badea_g a N r0.num r0.den j
    let sj : ℤ := (rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num
    let sj1 : ℤ := (rj1.den : ℤ) - ((a (N + (j + 1)) : ℤ) - 1) * rj1.num
    let δj : ℤ := (a (N + (j + 1)) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)
    (c : ℤ) * rj1.num = rj.num - sj ∧
    c * rj1.den = a (N + j) * rj.den ∧
    δj * (rj.num - sj) + (c : ℤ) * sj1 = (a (N + j) : ℤ) ^ 2 * sj := by
  intro rj rj1 c sj sj1 δj
  have hv0 : 0 < r0.den := r0.pos
  have hinit' : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0.num : ℝ) / (r0.den : ℝ) := by
    rw [hinit, Rat.cast_def]
  have hUpos := c1_badea_U_pos a ha S hS N r0.num r0.den hv0 hapos hinit'
  have hVpos := c1_badea_V_pos a N r0.den hv0 hapos
  have hgj := c2_badea_g_mul_reduced a N r0.num r0.den j (hUpos j) (hVpos j) rj
    (c2_rat_tail_eq_badea_div a N r0 hapos j)
  have hgj1 := c2_badea_g_mul_reduced a N r0.num r0.den (j + 1) (hUpos (j + 1)) (hVpos (j + 1)) rj1
    (c2_rat_tail_eq_badea_div a N r0 hapos (j + 1))
  have hdvd : c2_badea_g a N r0.num r0.den j ∣ c2_badea_g a N r0.num r0.den (j + 1) :=
    c2_badea_g_dvd_succ a N r0.num r0.den j
  have hgc : c2_badea_g a N r0.num r0.den j * c = c2_badea_g a N r0.num r0.den (j + 1) :=
    Nat.mul_div_cancel' hdvd
  have hgpos : 0 < c2_badea_g a N r0.num r0.den j := by
    have hV := hVpos j
    have h2 := hgj.2
    by_contra h0
    have hze : c2_badea_g a N r0.num r0.den j = 0 := by omega
    rw [hze, zero_mul] at h2
    omega
  have hgc_int : (c2_badea_g a N r0.num r0.den j : ℤ) * (c : ℤ) =
      (c2_badea_g a N r0.num r0.den (j + 1) : ℤ) := by
    exact_mod_cast hgc
  have hUeq : (c2_badea_g a N r0.num r0.den j : ℤ) * ((c : ℤ) * rj1.num) =
      (c2_badea_g a N r0.num r0.den j : ℤ) * (rj.num - sj) := by
    have hrec : c1_badea_U a N r0.num r0.den (j + 1) =
        c1_badea_U a N r0.num r0.den j * (a (N + j) : ℤ) - (c1_badea_V a N r0.den j : ℤ) := rfl
    have hVint : (c2_badea_g a N r0.num r0.den j : ℤ) * (rj.den : ℤ) =
        (c1_badea_V a N r0.den j : ℤ) := by
      exact_mod_cast hgj.2
    calc (c2_badea_g a N r0.num r0.den j : ℤ) * ((c : ℤ) * rj1.num)
        = (c2_badea_g a N r0.num r0.den (j + 1) : ℤ) * rj1.num := by rw [← hgc_int]; ring
      _ = c1_badea_U a N r0.num r0.den (j + 1) := hgj1.1
      _ = c1_badea_U a N r0.num r0.den j * (a (N + j) : ℤ) - (c1_badea_V a N r0.den j : ℤ) := hrec
      _ = ((c2_badea_g a N r0.num r0.den j : ℤ) * rj.num) * (a (N + j) : ℤ) -
            (c2_badea_g a N r0.num r0.den j : ℤ) * (rj.den : ℤ) := by rw [hgj.1, hVint]
      _ = (c2_badea_g a N r0.num r0.den j : ℤ) * (rj.num - sj) := by dsimp only [sj]; ring
  have h1 : (c : ℤ) * rj1.num = rj.num - sj :=
    mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt hgpos) hUeq
  have hVeq : c2_badea_g a N r0.num r0.den j * (c * rj1.den) =
      c2_badea_g a N r0.num r0.den j * (a (N + j) * rj.den) := by
    have hrec : c1_badea_V a N r0.den (j + 1) = c1_badea_V a N r0.den j * a (N + j) := rfl
    calc c2_badea_g a N r0.num r0.den j * (c * rj1.den)
        = (c2_badea_g a N r0.num r0.den j * c) * rj1.den := by ring
      _ = c2_badea_g a N r0.num r0.den (j + 1) * rj1.den := by rw [hgc]
      _ = c1_badea_V a N r0.den (j + 1) := hgj1.2
      _ = c1_badea_V a N r0.den j * a (N + j) := hrec
      _ = (c2_badea_g a N r0.num r0.den j * rj.den) * a (N + j) := by rw [hgj.2]
      _ = c2_badea_g a N r0.num r0.den j * (a (N + j) * rj.den) := by ring
  have h2 : c * rj1.den = a (N + j) * rj.den :=
    Nat.eq_of_mul_eq_mul_left hgpos hVeq
  have h2_int : (c : ℤ) * (rj1.den : ℤ) = (a (N + j) : ℤ) * (rj.den : ℤ) := by
    exact_mod_cast h2
  have h3 : δj * (rj.num - sj) + (c : ℤ) * sj1 = (a (N + j) : ℤ) ^ 2 * sj := by
    have hcsj1 : (c : ℤ) * sj1 =
        (c : ℤ) * (rj1.den : ℤ) - ((a (N + (j + 1)) : ℤ) - 1) * ((c : ℤ) * rj1.num) := by
      dsimp only [sj1]; ring
    rw [hcsj1, h2_int, h1]
    dsimp only [sj, δj]
    ring
  exact ⟨h1, h2, h3⟩

private lemma c3_reduced_residue_ratio_tendsto (a : ℕ → ℕ)
    (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) :
    Filter.Tendsto
      (fun j =>
        let rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
        (((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num : ℤ) : ℝ) / (rj.num : ℝ))
      Filter.atTop (nhds 0) := by
  have hv0 : 0 < r0.den := r0.pos
  have hinit' : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0.num : ℝ) / (r0.den : ℝ) := by
    rw [hinit, Rat.cast_def]
  have hUpos := c1_badea_U_pos a ha S hS N r0.num r0.den hv0 hapos hinit'
  have hVpos := c1_badea_V_pos a N r0.den hv0 hapos
  have hdiff := (c3_badea_U_diff_ratio_tendsto a ha S hS htend N r0.num r0.den hv0 hapos hinit').neg
  have h0 : Filter.Tendsto
      (fun j => -(((c1_badea_U a N r0.num r0.den (j + 1) : ℝ) -
        (c1_badea_U a N r0.num r0.den j : ℝ)) / (c1_badea_U a N r0.num r0.den j : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [neg_zero] using hdiff
  refine h0.congr fun j => ?_
  dsimp only
  set rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
  have hg := c2_badea_g_mul_reduced a N r0.num r0.den j (hUpos j) (hVpos j) rj
    (c2_rat_tail_eq_badea_div a N r0 hapos j)
  set gJ : ℕ := c2_badea_g a N r0.num r0.den j
  have hgV_int : (gJ : ℤ) * (rj.den : ℤ) = (c1_badea_V a N r0.den j : ℤ) := by
    exact_mod_cast hg.2
  have hg_pos : 0 < gJ := by
    have hV := hVpos j
    have h2 := hg.2
    by_contra h0'
    have hze : gJ = 0 := by omega
    rw [hze, zero_mul] at h2
    omega
  have hgR : (gJ : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hg_pos
  have hdiff_eq : -(c1_badea_U a N r0.num r0.den (j + 1) - c1_badea_U a N r0.num r0.den j) =
      (gJ : ℤ) * ((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num) := by
    have hUrec : c1_badea_U a N r0.num r0.den (j + 1) =
        c1_badea_U a N r0.num r0.den j * (a (N + j) : ℤ) - (c1_badea_V a N r0.den j : ℤ) := rfl
    rw [hUrec, ← hg.1, ← hgV_int]
    ring
  have hnum_cast : -((c1_badea_U a N r0.num r0.den (j + 1) : ℝ) -
      (c1_badea_U a N r0.num r0.den j : ℝ)) =
      (gJ : ℝ) * (((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num : ℤ) : ℝ) := by
    exact_mod_cast hdiff_eq
  have hden_cast : (c1_badea_U a N r0.num r0.den j : ℝ) = (gJ : ℝ) * (rj.num : ℝ) := by
    exact_mod_cast hg.1.symm
  rw [← neg_div, hnum_cast, hden_cast]
  exact mul_div_mul_left _ _ hgR

private lemma c4_exp_neg_two_mul_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by
    have := Real.add_one_le_exp (2 * t)
    linarith
  have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by
    nlinarith
  have h3 : 1 ≤ (1 - t) * Real.exp (2 * t) := by
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith
  have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
  rw [show (-2 * t : ℝ) = -(2 * t) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ hexp_pos).mpr (by linarith)

private lemma c4_prod_ratio_telescope (a : ℕ → ℕ) (N : ℕ) (hapos : ∀ j, 0 < a (N + j)) (j : ℕ) :
    (∏ i ∈ Finset.range j, (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2) =
      (a (N + j) : ℝ) / ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)) := by
  induction j with
  | zero =>
    have h0 : (a N : ℝ) ≠ 0 := by
      exact_mod_cast (hapos 0).ne'
    simp [h0]
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]
    have haN : (a N : ℝ) ≠ 0 := by exact_mod_cast (hapos 0).ne'
    have haj : (a (N + j) : ℝ) ≠ 0 := by exact_mod_cast (hapos j).ne'
    have hprod : (∏ i ∈ Finset.range j, (a (N + i) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (hapos i).ne'
    have hadd : N + (j + 1) = N + j + 1 := by omega
    rw [hadd]
    field_simp

private lemma c4_exp_neg_two_tsum_le_prod (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1 / 2)
    (hsum : Summable f) (j : ℕ) :
    Real.exp (-2 * ∑' i, f i) ≤ ∏ i ∈ Finset.range j, (1 - f i) := by
  have hprod_le : ∀ m, (∏ i ∈ Finset.range m, Real.exp (-2 * f i)) ≤
      ∏ i ∈ Finset.range m, (1 - f i) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hpos_prod : 0 ≤ ∏ i ∈ Finset.range k, Real.exp (-2 * f i) :=
        Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)
      have hstep := c4_exp_neg_two_mul_le (f k) (hf0 k) (hf1 k)
      exact mul_le_mul ih hstep (Real.exp_pos _).le (le_trans hpos_prod ih)
  have hle : ∑ i ∈ Finset.range j, f i ≤ ∑' i, f i :=
    hsum.sum_le_tsum (Finset.range j) (fun i _ => hf0 i)
  have hexp_le : Real.exp (-2 * ∑' i, f i) ≤ Real.exp (-2 * ∑ i ∈ Finset.range j, f i) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hexp_prod : Real.exp (-2 * ∑ i ∈ Finset.range j, f i) =
      ∏ i ∈ Finset.range j, Real.exp (-2 * f i) := by
    rw [Finset.mul_sum, Real.exp_sum]
  linarith [hprod_le j]

private lemma c4_reduced_num_pos (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    0 < (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num := by
  have hinit' : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0.num : ℝ) / (r0.den : ℝ) := by
    rw [hinit, Rat.cast_def]
  have hUpos : 0 < c1_badea_U a N r0.num r0.den j :=
    c1_badea_U_pos a ha S hS N r0.num r0.den r0.den_pos hapos hinit' j
  have hVpos : 0 < c1_badea_V a N r0.den j := by
    rw [c2_badea_V_eq_mul_prod]
    exact Nat.mul_pos r0.den_pos (Finset.prod_pos (fun i _ => hapos i))
  have hr : ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) =
      (c1_badea_U a N r0.num r0.den j : ℝ) / (c1_badea_V a N r0.den j : ℝ) :=
    c2_rat_tail_eq_badea_div a N r0 hapos j
  have hg := c2_badea_g_mul_reduced a N r0.num r0.den j hUpos hVpos
    (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)) hr
  have hg_nonneg : (0 : ℤ) ≤ (c2_badea_g a N r0.num r0.den j : ℤ) := Nat.cast_nonneg _
  nlinarith [hg.1]

private lemma c4_reduced_step_gcd_eq (a : ℕ → ℕ)
    (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    let rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
    let rj1 : ℚ := r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)
    let sj : ℤ := (rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num
    let M : ℕ := (rj.num - sj).natAbs
    Nat.Coprime M rj.num.natAbs ∧
    ∃ c : ℕ, c = Nat.gcd M (a (N + j) ^ 2) ∧ 0 < c ∧
      (c : ℤ) * rj1.num = rj.num - sj ∧
      c * rj1.den = a (N + j) * rj.den := by
  intro rj rj1 sj M
  have hrec := c3_reduced_step_rec a ha S hS N r0 hapos hinit j
  dsimp only at hrec
  set c : ℕ := c2_badea_g a N r0.num r0.den (j + 1) / c2_badea_g a N r0.num r0.den j
  have hnum_j : 0 < rj.num := c4_reduced_num_pos a ha S hS N r0 hapos hinit j
  have hnum_j1 : 0 < rj1.num := c4_reduced_num_pos a ha S hS N r0 hapos hinit (j + 1)
  have hc_pos : 0 < c := by
    refine Nat.pos_of_ne_zero ?_
    intro hc0
    have hmul : 0 = a (N + j) * rj.den := by
      have h2 := hrec.2.1
      rw [hc0, zero_mul] at h2
      exact h2
    have hpos : 0 < a (N + j) * rj.den := Nat.mul_pos (hapos j) rj.den_pos
    exact hpos.ne' hmul.symm
  have hM_int : (M : ℤ) = rj.num - sj := by
    have hpos : 0 < rj.num - sj := by nlinarith [hrec.1]
    exact Int.natAbs_of_nonneg hpos.le
  have hxj_int : (rj.num.natAbs : ℤ) = rj.num := Int.natAbs_of_nonneg hnum_j.le
  have hxj1_int : (rj1.num.natAbs : ℤ) = rj1.num := Int.natAbs_of_nonneg hnum_j1.le
  have hsum_nat : rj.den + M = a (N + j) * rj.num.natAbs := by
    have hsum_int : (rj.den : ℤ) + (M : ℤ) = (a (N + j) : ℤ) * (rj.num.natAbs : ℤ) := by
      rw [hM_int, hxj_int]
      dsimp only [sj]
      ring
    exact_mod_cast hsum_int
  have hcop_M : Nat.Coprime M rj.num.natAbs := by
    have hred : Nat.Coprime rj.den rj.num.natAbs := rj.reduced.symm
    have h1 : Nat.gcd M rj.num.natAbs = Nat.gcd rj.den rj.num.natAbs := by
      have hdiv : ∀ d, d ∣ M ∧ d ∣ rj.num.natAbs ↔ d ∣ rj.den ∧ d ∣ rj.num.natAbs := by
        intro d
        constructor
        · rintro ⟨hdM, hdx⟩
          refine ⟨?_, hdx⟩
          have hdsum : d ∣ rj.den + M := by
            rw [hsum_nat]
            exact dvd_mul_of_dvd_right hdx (a (N + j))
          exact (Nat.dvd_add_left hdM).mp hdsum
        · rintro ⟨hdy, hdx⟩
          refine ⟨?_, hdx⟩
          have hdsum : d ∣ rj.den + M := by
            rw [hsum_nat]
            exact dvd_mul_of_dvd_right hdx (a (N + j))
          exact (Nat.dvd_add_right hdy).mp hdsum
      exact Nat.dvd_antisymm
        (Nat.dvd_gcd ((hdiv _).mp ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩).1
          (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd ((hdiv _).mpr ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩).1
          (Nat.gcd_dvd_right _ _))
    exact h1.trans hred
  have hc_mul_M : c * rj1.num.natAbs = M := by
    have h1 : ((c * rj1.num.natAbs : ℕ) : ℤ) = (M : ℤ) := by
      rw [Nat.cast_mul, hxj1_int, hM_int]
      exact hrec.1
    exact_mod_cast h1
  have hc_eq_gcd1 : c = Nat.gcd M (a (N + j) * rj.den) := by
    rw [← hc_mul_M, ← hrec.2.1, Nat.gcd_mul_left, rj1.reduced.gcd_eq_one, mul_one]
  have hgcd_add : Nat.gcd M (a (N + j) * rj.den) = Nat.gcd M (a (N + j) ^ 2 * rj.num.natAbs) := by
    have heq : a (N + j) * rj.den + a (N + j) * M = a (N + j) ^ 2 * rj.num.natAbs := by
      have : a (N + j) * (rj.den + M) = a (N + j) * (a (N + j) * rj.num.natAbs) := by
        rw [hsum_nat]
      linarith [this]
    rw [← heq, add_comm, Nat.gcd_add_mul_right_right]
  have hgcd_cop : Nat.gcd M (a (N + j) ^ 2 * rj.num.natAbs) = Nat.gcd M (a (N + j) ^ 2) := by
    rw [Nat.gcd_comm, hcop_M.symm.gcd_mul_right_cancel (a (N + j) ^ 2), Nat.gcd_comm]
  refine ⟨hcop_M, c, ?_, hc_pos, hrec.1, hrec.2.1⟩
  rw [hc_eq_gcd1, hgcd_add, hgcd_cop]

private lemma c5_master_dip_residue_eq (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ) :
    let r := fun k => r0 - ∑ i ∈ Finset.range k, (1 : ℚ) / (a (N + i) : ℚ)
    let s := fun k => ((r k).den : ℤ) - ((a (N + k) : ℤ) - 1) * (r k).num
    let c := ((r j).num - s j).natAbs.gcd (a (N + j) ^ 2)
    ((a (N + j) : ℤ) ^ 2) * s j - (c : ℤ) * s (j + 1) =
      ((a (N + j + 1) : ℤ) - ((a (N + j) : ℤ) ^ 2 - (a (N + j) : ℤ) + 1)) * ((r j).num - s j) := by
  dsimp only
  have hgcd := c4_reduced_step_gcd_eq a ha S hS N r0 hapos hinit j
  rcases hgcd with ⟨_, c, hc_eq, _, hcx, hcy⟩
  rw [← hc_eq]
  have hcy_z : (c : ℤ) * ((r0 - ∑ i ∈ Finset.range (j + 1), (1 : ℚ) / (a (N + i) : ℚ)).den : ℤ) =
      (a (N + j) : ℤ) * ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).den : ℤ) := by
    exact_mod_cast hcy
  linear_combination ((a (N + j + 1) : ℤ) - 1) * hcx - hcy_z

private lemma c7_denom_growth_lcm_div_bridge (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S) (N : ℕ) (r0 : ℚ)
    (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ)) (j : ℕ)
    (htail_le : ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) ≤
      2 / (a (N + j) : ℝ)) :
    ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) *
      (∏ i ∈ Finset.range j, (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2) ≤
      2 * (r0.den : ℝ) / (a N : ℝ) := by
  have _hnum_pos := c4_reduced_num_pos a ha S hS N r0 hapos hinit j
  set rj : ℚ := r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)
  have hdvd1 := c2_rat_tail_den_dvd_lcm a N r0 hapos j
  have hlcm_dvd_prod :
      (Finset.range j).lcm (fun i => a (N + i)) ∣ ∏ i ∈ Finset.range j, a (N + i) :=
    Finset.lcm_dvd (fun i hi => Finset.dvd_prod_of_mem _ hi)
  have hdvd2 :
      Nat.lcm r0.den ((Finset.range j).lcm (fun i => a (N + i))) ∣
        r0.den * ∏ i ∈ Finset.range j, a (N + i) :=
    Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_of_dvd_right hlcm_dvd_prod _)
  have hprod_pos : 0 < ∏ i ∈ Finset.range j, a (N + i) :=
    Finset.prod_pos (fun i _ => hapos i)
  have hden_le : rj.den ≤ r0.den * ∏ i ∈ Finset.range j, a (N + i) :=
    Nat.le_of_dvd (Nat.mul_pos r0.pos hprod_pos) (dvd_trans hdvd1 hdvd2)
  have hden_le_R : (rj.den : ℝ) ≤ (r0.den : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ) := by
    exact_mod_cast hden_le
  have hden_pos : (0 : ℝ) < (rj.den : ℝ) := Nat.cast_pos.mpr rj.pos
  have haNj_pos : (0 : ℝ) < (a (N + j) : ℝ) := Nat.cast_pos.mpr (hapos j)
  have haN_pos : (0 : ℝ) < (a N : ℝ) := Nat.cast_pos.mpr (by simpa using hapos 0)
  have hprod_pos_R : (0 : ℝ) < ∏ i ∈ Finset.range j, (a (N + i) : ℝ) :=
    Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (hapos i))
  have hnum_le : (rj.num : ℝ) ≤ 2 * (rj.den : ℝ) / (a (N + j) : ℝ) := by
    have hcast : (rj : ℝ) = (rj.num : ℝ) / (rj.den : ℝ) := Rat.cast_def rj
    rw [hcast, div_le_div_iff₀ hden_pos haNj_pos] at htail_le
    rw [le_div_iff₀ haNj_pos]
    linarith
  rw [c4_prod_ratio_telescope a N hapos j]
  calc
    (rj.num : ℝ) * ((a (N + j) : ℝ) / ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)))
        ≤ (2 * (rj.den : ℝ) / (a (N + j) : ℝ)) *
            ((a (N + j) : ℝ) / ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ))) :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
    _ = 2 * (rj.den : ℝ) / ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)) := by
          field_simp
    _ ≤ 2 * ((r0.den : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)) /
          ((a N : ℝ) * ∏ i ∈ Finset.range j, (a (N + i) : ℝ)) := by
          gcongr
    _ = 2 * (r0.den : ℝ) / (a N : ℝ) := by
          field_simp

private lemma c7_target_of_liminf_reduced_num_bdd (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ))
    (hbdd : ∃ B : ℕ, ∀ J : ℕ, ∃ j ≥ J,
      (r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num ≤ (B : ℤ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  let r : ℕ → ℚ := fun k => r0 - ∑ i ∈ Finset.range k, (1 : ℚ) / (a (N + i) : ℚ)
  let s : ℕ → ℤ := fun k => ((r k).den : ℤ) - ((a (N + k) : ℤ) - 1) * (r k).num
  have hnum_pos : ∀ k, 0 < (r k).num := fun k =>
    c4_reduced_num_pos a ha S hS N r0 hapos hinit k
  rcases hbdd with ⟨B, hB⟩
  have hrat := c3_reduced_residue_ratio_tendsto a ha S hS htend N r0 hapos hinit
  have hε : (0 : ℝ) < 1 / ((B : ℝ) + 1) := by positivity
  rw [Metric.tendsto_atTop] at hrat
  rcases hrat (1 / ((B : ℝ) + 1)) hε with ⟨J0, hJ0⟩
  have hsmall : ∀ k ≥ J0, |s k| * ((B : ℤ) + 1) < (r k).num := by
    intro k hk
    have hdk := hJ0 k hk
    dsimp only [r, s] at hdk ⊢
    rw [Real.dist_eq, sub_zero] at hdk
    have hkp : (0 : ℝ) < ((r k).num : ℝ) := Int.cast_pos.mpr (hnum_pos k)
    have hBp : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    rw [abs_div, abs_of_pos hkp, div_lt_div_iff₀ hkp hBp, one_mul] at hdk
    have hdk' : ((|s k| * ((B : ℤ) + 1) : ℤ) : ℝ) < (((r k).num : ℤ) : ℝ) := by
      push_cast
      exact hdk
    exact_mod_cast hdk'
  have hsmall1 : ∀ k ≥ J0, |s k| < (r k).num := by
    intro k hk
    have h1 := hsmall k hk
    have h2 : (0 : ℤ) ≤ |s k| := abs_nonneg _
    have h3 : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
    nlinarith
  rcases hB J0 with ⟨j0, hj0_ge, hj0_le⟩
  have hsj0 : s j0 = 0 := by
    have h1 := hsmall j0 hj0_ge
    have hlt1 : |s j0| < 1 := by
      by_contra h
      push Not at h
      have hB0 : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
      nlinarith
    have habs := abs_lt.mp hlt1
    omega
  have hnum_one : ∀ k, s k = 0 → (r k).num = 1 := by
    intro k hsk
    have hkp := hnum_pos k
    have hdvdZ : (r k).num ∣ ((r k).den : ℤ) := by
      refine ⟨(a (N + k) : ℤ) - 1, ?_⟩
      dsimp only [s] at hsk
      linarith
    have hdvdN : (r k).num.natAbs ∣ (r k).den := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa using h
    have hgcd : (r k).num.natAbs ∣ Nat.gcd (r k).num.natAbs (r k).den :=
      Nat.dvd_gcd (dvd_refl _) hdvdN
    rw [(r k).reduced] at hgcd
    have habs1 : (r k).num.natAbs = 1 := Nat.eq_one_of_dvd_one hgcd
    omega
  have hlock : ∀ t : ℕ, s (j0 + t) = 0 ∧ (r (j0 + t)).num = 1 := by
    intro t
    induction t with
    | zero =>
      simpa using And.intro hsj0 (hnum_one j0 hsj0)
    | succ t ih =>
      rcases ih with ⟨hst, hnt⟩
      have hstep := c4_reduced_step_gcd_eq a ha S hS N r0 hapos hinit (j0 + t)
      dsimp only at hstep
      rcases hstep.2 with ⟨c, _, hcpos, hcmul, _⟩
      have hnt1_pos := hnum_pos (j0 + t + 1)
      have hcmul' : (c : ℤ) * (r (j0 + t + 1)).num = 1 := by
        change (c : ℤ) * (r (j0 + t + 1)).num = (r (j0 + t)).num - s (j0 + t) at hcmul
        rw [hnt, hst] at hcmul
        linarith
      have hnt1 : (r (j0 + t + 1)).num = 1 := by
        have hc1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hcpos
        nlinarith
      have hlt1 : |s (j0 + t + 1)| < 1 := by
        have hsm := hsmall1 (j0 + t + 1) (by omega)
        rwa [hnt1] at hsm
      have hst1 : s (j0 + t + 1) = 0 := by
        have habs := abs_lt.mp hlt1
        omega
      rw [show j0 + (t + 1) = j0 + t + 1 by omega]
      exact ⟨hst1, hnt1⟩
  rw [Filter.eventually_atTop]
  refine ⟨N + j0 + 1, fun n hn => ?_⟩
  set t : ℕ := n - (N + j0 + 1)
  have hnt_eq : N + (j0 + t) + 1 = n := by omega
  have hnt_prev : N + (j0 + t) = n - 1 := by omega
  have hm := c5_master_dip_residue_eq a ha S hS N r0 hapos hinit (j0 + t)
  dsimp only at hm
  rcases hlock t with ⟨hst, hnt⟩
  rcases hlock (t + 1) with ⟨hst1, _⟩
  have hst1' : s (j0 + t + 1) = 0 := by rwa [show j0 + (t + 1) = j0 + t + 1 by omega] at hst1
  have hΔ : (a (N + (j0 + t) + 1) : ℤ) =
      (a (N + (j0 + t)) : ℤ) ^ 2 - (a (N + (j0 + t)) : ℤ) + 1 := by
    change ((a (N + (j0 + t)) : ℤ) ^ 2) * s (j0 + t) - _ * s (j0 + t + 1) =
      ((a (N + (j0 + t) + 1) : ℤ) - ((a (N + (j0 + t)) : ℤ) ^ 2 - (a (N + (j0 + t)) : ℤ) + 1)) *
        ((r (j0 + t)).num - s (j0 + t)) at hm
    rw [hst, hst1', hnt] at hm
    linarith
  have hnat := c2_nat_sylvester_of_int_eq (a (N + (j0 + t))) (a (N + (j0 + t) + 1)) hΔ
  rwa [hnt_eq, hnt_prev] at hnat

lemma c8_target_of_prod_ratio_limsup_pos
    (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ))
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ J : ℕ, ∃ j ≥ J,
      δ ≤ ∏ i ∈ Finset.range j, (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases hpos with ⟨δ, hδ, hP⟩
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp (c1_eventually_doubling a ha htend)
  have hsum_shift : Summable (fun k => (1 : ℝ) / (a (k + N) : ℝ)) :=
    hS.summable.comp_injective (add_left_injective N)
  refine c7_target_of_liminf_reduced_num_bdd a ha S hS htend N r0 hapos hinit ?_
  refine ⟨Nat.ceil ((2 * (r0.den : ℝ) / (a N : ℝ)) / δ), fun J => ?_⟩
  obtain ⟨j, hj, hδj⟩ := hP (max J J0)
  refine ⟨j, le_trans (le_max_left J J0) hj, ?_⟩
  have hjJ0 : J0 ≤ j := le_trans (le_max_right J J0) hj
  have htail_eq :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) =
        ∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ) := by
    have hsplit := hsum_shift.sum_add_tsum_nat_add j
    rw [hinit] at hsplit
    have hsum_eq :
        (∑ i ∈ Finset.range j, (1 : ℝ) / (a (i + N) : ℝ)) =
          (∑ i ∈ Finset.range j, (1 : ℝ) / (a (N + i) : ℝ)) :=
      Finset.sum_congr rfl (fun i _ => by rw [add_comm])
    have htsum_eq :
        (∑' k, (1 : ℝ) / (a (k + j + N) : ℝ)) =
          (∑' k, (1 : ℝ) / (a (k + (N + j)) : ℝ)) :=
      tsum_congr (fun k => by rw [add_assoc, add_comm j N])
    rw [hsum_eq, htsum_eq] at hsplit
    push_cast
    linarith
  have htail_le :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ) : ℚ) : ℝ) ≤
        2 / (a (N + j) : ℝ) := by
    rw [htail_eq]
    exact c1_tail_le_two_div_of_doubling a S hS (N + j) (hapos j)
      (fun k hk => hJ0 k (by omega))
  have hbridge := c7_denom_growth_lcm_div_bridge a ha S hS N r0 hapos hinit j htail_le
  have hxpos : (0 : ℝ) < ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) := by
    exact_mod_cast c4_reduced_num_pos a ha S hS N r0 hapos hinit j
  have hmul :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) * δ ≤
        2 * (r0.den : ℝ) / (a N : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hδj (le_of_lt hxpos)) hbridge
  have hle_div :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) ≤
        (2 * (r0.den : ℝ) / (a N : ℝ)) / δ :=
    (le_div_iff₀ hδ).2 hmul
  have hle_ceil :
      ((r0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N + i) : ℚ)).num : ℝ) ≤
        ((Nat.ceil ((2 * (r0.den : ℝ) / (a N : ℝ)) / δ) : ℕ) : ℝ) :=
    le_trans hle_div (Nat.le_ceil _)
  exact_mod_cast hle_ceil

lemma c8_target_of_summable_sub_sylvester
    (a : ℕ → ℕ) (ha : StrictMono a) (S : ℝ)
    (hS : HasSum (fun x => (1 : ℝ) / (a x : ℝ)) S)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (r0 : ℚ) (hapos : ∀ j, 0 < a (N + j))
    (hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (r0 : ℝ))
    (hsum : Summable fun i : ℕ =>
      max (0 : ℝ) (1 - (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  let g : ℕ → ℝ := fun i => (a (N + i + 1) : ℝ) / (a (N + i) : ℝ) ^ 2
  let f : ℕ → ℝ := fun i => max (0 : ℝ) (1 - g i)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hf_le : ∀ i : ℕ, f (K + i) ≤ 1 / 2 := by
    intro i
    have hdist := hK (N + (K + i) + 1) (by omega)
    rw [Real.dist_eq, Nat.add_sub_cancel] at hdist
    have habs := abs_lt.mp hdist
    exact max_le (by norm_num) (by linarith)
  have hf_nonneg : ∀ i : ℕ, 0 ≤ f (K + i) := fun i => le_max_left _ _
  have hsum_tail : Summable (fun i : ℕ => f (K + i)) :=
    hsum.comp_injective (add_right_injective K)
  have hPK_pos : 0 < ∏ i ∈ Finset.range K, g i := by
    refine Finset.prod_pos (fun i _ => ?_)
    have h1 : (0 : ℝ) < (a (N + i + 1) : ℝ) := by exact_mod_cast hapos (i + 1)
    have h2 : (0 : ℝ) < (a (N + i) : ℝ) := by exact_mod_cast hapos i
    exact div_pos h1 (pow_pos h2 2)
  have hprod_mono : ∀ m : ℕ,
      ∏ i ∈ Finset.range m, (1 - f (K + i)) ≤ ∏ i ∈ Finset.range m, g (K + i) := by
    intro m
    induction m with
    | zero => simp only [Finset.prod_range_zero, le_refl]
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 : 0 ≤ ∏ i ∈ Finset.range m, (1 - f (K + i)) :=
        Finset.prod_nonneg (fun i _ => by linarith [hf_le i])
      have h2 : 0 ≤ 1 - f (K + m) := by linarith [hf_le m]
      have h3 : 1 - f (K + m) ≤ g (K + m) := by
        have hle : 1 - g (K + m) ≤ f (K + m) := le_max_right _ _
        linarith
      exact mul_le_mul ih h3 h2 (le_trans h1 ih)
  refine c8_target_of_prod_ratio_limsup_pos a ha S hS htend N r0 hapos hinit ?_
  refine ⟨(∏ i ∈ Finset.range K, g i) * Real.exp (-2 * ∑' i, f (K + i)),
    mul_pos hPK_pos (Real.exp_pos _), fun J => ?_⟩
  refine ⟨max J K, le_max_left J K, ?_⟩
  have hsplit : max J K = K + (max J K - K) := by omega
  rw [hsplit, Finset.prod_range_add]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hPK_pos)
  exact le_trans
    (c4_exp_neg_two_tsum_le_prod (fun i => f (K + i)) hf_nonneg hf_le hsum_tail (max J K - K))
    (hprod_mono (max J K - K))

private lemma c17_quad_sandwich_of_tendsto_one (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    ∃ N0 : ℕ, ∀ n ≥ N0, 8 ≤ a n ∧ 3 * a n ^ 2 ≤ 4 * a (n + 1) ∧ a (n + 1) ≤ 2 * a n ^ 2 := by
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp htend (1 / 4) (by norm_num)
  refine ⟨max N1 8, fun n hn => ?_⟩
  have h8 : 8 ≤ a n := le_trans (le_trans (le_max_right N1 8) hn) (ha.id_le n)
  have hn1 : N1 ≤ n + 1 := by omega
  have hdist := hN1 (n + 1) hn1
  rw [Real.dist_eq, Nat.add_sub_cancel] at hdist
  have habs := abs_lt.mp hdist
  have hpos : (0 : ℝ) < (a n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast (show 0 < a n by omega)
    positivity
  have hloR : (3 : ℝ) * (a n : ℝ) ^ 2 ≤ 4 * (a (n + 1) : ℝ) := by
    have h1 : (3 / 4 : ℝ) < (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 := by linarith [habs.1]
    have h2 : (3 / 4 : ℝ) * (a n : ℝ) ^ 2 < (a (n + 1) : ℝ) := (lt_div_iff₀ hpos).mp h1
    linarith
  have hhiR : (a (n + 1) : ℝ) ≤ 2 * (a n : ℝ) ^ 2 := by
    have h1 : (a (n + 1) : ℝ) / (a n : ℝ) ^ 2 < 2 := by linarith [habs.2]
    have h2 : (a (n + 1) : ℝ) < 2 * (a n : ℝ) ^ 2 := (div_lt_iff₀ hpos).mp h1
    linarith
  refine ⟨h8, ?_, ?_⟩
  · exact_mod_cast hloR
  · exact_mod_cast hhiR

def c18_tail_rat (a : ℕ → ℕ) (r0 : ℚ) (n : ℕ) : ℚ :=
  r0 - Finset.sum (Finset.range n) (fun i => (1 : ℚ) / (a i : ℚ))

private lemma c18_hasSum_real_of_rat_summable (a : ℕ → ℕ)
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    HasSum (fun n => (1 : ℝ) / (a n : ℝ))
      ((tsum (fun n => (1 : ℚ) / (a n : ℚ)) : ℚ) : ℝ) := by
  have h1 : HasSum (fun n => (1 : ℚ) / (a n : ℚ)) (tsum (fun n => (1 : ℚ) / (a n : ℚ))) :=
    hsum.hasSum
  have hcont : Continuous (fun q : ℚ => (q : ℝ)) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    exact ⟨ε, hε, fun y hy => by simpa only [Rat.dist_eq, Real.dist_eq, Rat.cast_sub, Rat.cast_abs] using hy⟩
  have h2 := h1.map (Rat.castHom ℝ).toAddMonoidHom hcont
  simpa only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Rat.coe_castHom,
    Function.comp_def, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h2

private lemma c18_tail_rat_shift (a : ℕ → ℕ) (r0 : ℚ) (N j : ℕ) :
    c18_tail_rat a r0 (N + j) =
      c18_tail_rat a r0 N - Finset.sum (Finset.range j) (fun i => (1 : ℚ) / (a (N + i) : ℚ)) := by
  unfold c18_tail_rat
  rw [Finset.sum_range_add]
  ring

private lemma c18_tail_hasSum_eq (a : ℕ → ℕ) (r0 : ℚ)
    (hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ) :
    tsum (fun k => (1 : ℝ) / (a (k + N) : ℝ)) = ((c18_tail_rat a r0 N : ℚ) : ℝ) := by
  have hadd := (hasSum_nat_add_iff' N).mpr hr0
  have hts : tsum (fun k => (1 : ℝ) / (a (k + N) : ℝ)) =
      (r0 : ℝ) - Finset.sum (Finset.range N) (fun i => (1 : ℝ) / (a i : ℝ)) := hadd.tsum_eq
  rw [hts]
  unfold c18_tail_rat
  push_cast
  rfl

private lemma c44_step_num_natAbs_eq (r : ℚ) (b S : ℕ) (hnum : 0 < r.num) (hlt : r.den < b * r.num.natAbs) :
    (r.num - ((r.den : ℤ) - ((b : ℤ) - 1) * r.num)).natAbs = b * r.num.natAbs - r.den ∧
    (b * r.num.natAbs - r.den ≤ r.num.natAbs + S ↔
      -(S : ℤ) ≤ (r.den : ℤ) - ((b : ℤ) - 1) * r.num) := by
  have hx : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnum)
  have hmul : (b : ℤ) * r.num = ((b * r.num.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hx]
  have hsub : r.num - ((r.den : ℤ) - ((b : ℤ) - 1) * r.num) =
      ((b * r.num.natAbs : ℕ) : ℤ) - (r.den : ℤ) := by
    rw [← hmul]
    ring
  have hs : (r.den : ℤ) - ((b : ℤ) - 1) * r.num =
      (r.den : ℤ) + (r.num.natAbs : ℤ) - ((b * r.num.natAbs : ℕ) : ℤ) := by
    rw [← hmul, hx]
    ring
  rw [hsub, hs]
  constructor <;> omega

private lemma c44_gcd_mul_eq_gcd_sq (x y b M : ℕ) (hcop : x.Coprime y) (hM_eq : M + y = b * x) :
    M.gcd (b * y) = M.gcd (b ^ 2) := by
  have hmul : b * M + b * y = b ^ 2 * x := by
    calc
      b * M + b * y = b * (M + y) := by ring
      _ = b * (b * x) := by rw [hM_eq]
      _ = b ^ 2 * x := by ring
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left M (b * y)) ?_
    have hd_M : M.gcd (b * y) ∣ M := Nat.gcd_dvd_left M (b * y)
    have hd_by : M.gcd (b * y) ∣ b * y := Nat.gcd_dvd_right M (b * y)
    have hd_b2x : M.gcd (b * y) ∣ b ^ 2 * x := by
      rw [← hmul]
      exact dvd_add (dvd_mul_of_dvd_right hd_M b) hd_by
    have hd_cop : (M.gcd (b * y)).Coprime x := by
      refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      have hk_M : (M.gcd (b * y)).gcd x ∣ M := dvd_trans (Nat.gcd_dvd_left _ _) hd_M
      have hk_x : (M.gcd (b * y)).gcd x ∣ x := Nat.gcd_dvd_right _ _
      have hk_y : (M.gcd (b * y)).gcd x ∣ y :=
        (Nat.dvd_add_right hk_M).mp (by rw [hM_eq]; exact dvd_mul_of_dvd_right hk_x b)
      exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hk_x hk_y)
    exact hd_cop.dvd_of_dvd_mul_right hd_b2x
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left M (b ^ 2)) ?_
    have hg_M : M.gcd (b ^ 2) ∣ M := Nat.gcd_dvd_left M (b ^ 2)
    have hg_b2 : M.gcd (b ^ 2) ∣ b ^ 2 := Nat.gcd_dvd_right M (b ^ 2)
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hg_M b)).mp
      (by rw [hmul]; exact dvd_mul_of_dvd_left hg_b2 x)

private lemma c44_reduced_step_eq (r1 r2 : ℚ) (b : ℕ) (hb : 0 < b) (hr2 : 0 < r2)
    (hstep : r2 = r1 - 1 / (b : ℚ)) :
    0 < r1.num ∧
    r1.den < b * r1.num.natAbs ∧
    0 < b * r1.num.natAbs - r1.den ∧
    (b * r1.num.natAbs - r1.den) + r1.den = b * r1.num.natAbs ∧
    (b * r1.num.natAbs - r1.den).gcd (b ^ 2) * r2.num.natAbs = b * r1.num.natAbs - r1.den ∧
    (b * r1.num.natAbs - r1.den).gcd (b ^ 2) * r2.den = b * r1.den := by
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hr1 : 0 < r1 := by
    have hinv : (0 : ℚ) < 1 / (b : ℚ) := div_pos zero_lt_one hb_q
    linarith
  have hnum1 : 0 < r1.num := Rat.num_pos.mpr hr1
  have hnum2 : 0 < r2.num := Rat.num_pos.mpr hr2
  have hx1_cast : (r1.num.natAbs : ℚ) = (r1.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnum1)]
  have hx2_cast : (r2.num.natAbs : ℚ) = (r2.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnum2)]
  have hr1_eq : r1 = (r1.num.natAbs : ℚ) / (r1.den : ℚ) := by
    rw [hx1_cast, Rat.num_div_den]
  have hr2_eq : r2 = (r2.num.natAbs : ℚ) / (r2.den : ℚ) := by
    rw [hx2_cast, Rat.num_div_den]
  have hy1_q : (0 : ℚ) < (r1.den : ℚ) := Nat.cast_pos.mpr r1.pos
  have hy2_q : (0 : ℚ) < (r2.den : ℚ) := Nat.cast_pos.mpr r2.pos
  have hlt : r1.den < b * r1.num.natAbs := by
    have hdiff : (0 : ℚ) < (r1.num.natAbs : ℚ) / (r1.den : ℚ) - 1 / (b : ℚ) := by
      rw [← hr1_eq, ← hstep]
      exact hr2
    have hmul : (0 : ℚ) < ((b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ)) / ((b : ℚ) * (r1.den : ℚ)) := by
      have hrew : (r1.num.natAbs : ℚ) / (r1.den : ℚ) - 1 / (b : ℚ) =
          ((b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ)) / ((b : ℚ) * (r1.den : ℚ)) := by
        field_simp
      rwa [← hrew]
    have hnum_pos : (0 : ℚ) < (b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ) := by
      have hden_pos : (0 : ℚ) < (b : ℚ) * (r1.den : ℚ) := mul_pos hb_q hy1_q
      exact (div_pos_iff_of_pos_right hden_pos).mp hmul
    have hq : ((r1.den : ℕ) : ℚ) < ((b * r1.num.natAbs : ℕ) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hq
  set M : ℕ := b * r1.num.natAbs - r1.den with hM_def
  have hM_pos : 0 < M := Nat.sub_pos_of_lt hlt
  have hM_eq : M + r1.den = b * r1.num.natAbs := Nat.sub_add_cancel (le_of_lt hlt)
  have hcross : r2.num.natAbs * (b * r1.den) = M * r2.den := by
    have hM_cast : (M : ℚ) = (b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ) := by
      have hle : r1.den ≤ b * r1.num.natAbs := le_of_lt hlt
      rw [hM_def, Nat.cast_sub hle, Nat.cast_mul]
    have hq_eq : (r2.num.natAbs : ℚ) / (r2.den : ℚ) = (M : ℚ) / ((b : ℚ) * (r1.den : ℚ)) := by
      calc
        (r2.num.natAbs : ℚ) / (r2.den : ℚ) = r2 := hr2_eq.symm
        _ = r1 - 1 / (b : ℚ) := hstep
        _ = (r1.num.natAbs : ℚ) / (r1.den : ℚ) - 1 / (b : ℚ) := congrArg (· - 1 / (b : ℚ)) hr1_eq
        _ = ((b : ℚ) * (r1.num.natAbs : ℚ) - (r1.den : ℚ)) / ((b : ℚ) * (r1.den : ℚ)) := by
          field_simp
        _ = (M : ℚ) / ((b : ℚ) * (r1.den : ℚ)) := by rw [hM_cast]
    have hq_cross : ((r2.num.natAbs * (b * r1.den) : ℕ) : ℚ) = ((M * r2.den : ℕ) : ℚ) := by
      push_cast
      have h1 : (r2.den : ℚ) ≠ 0 := ne_of_gt hy2_q
      have h2 : (b : ℚ) * (r1.den : ℚ) ≠ 0 := ne_of_gt (mul_pos hb_q hy1_q)
      have := (div_eq_div_iff h1 h2).mp hq_eq
      linarith
    exact Nat.cast_inj.mp hq_cross
  have hgcd_eq : M.gcd (b * r1.den) = M.gcd (b ^ 2) :=
    c44_gcd_mul_eq_gcd_sq r1.num.natAbs r1.den b M r1.reduced hM_eq
  set g : ℕ := M.gcd (b * r1.den)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hM_pos
  have hMg : g * (M / g) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M (b * r1.den))
  have hbg : g * ((b * r1.den) / g) = b * r1.den :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right M (b * r1.den))
  have hcop_md : (M / g).Coprime ((b * r1.den) / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hred_cross : r2.num.natAbs * ((b * r1.den) / g) = (M / g) * r2.den := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      g * (r2.num.natAbs * ((b * r1.den) / g)) = r2.num.natAbs * (g * ((b * r1.den) / g)) := by ring
      _ = r2.num.natAbs * (b * r1.den) := by rw [hbg]
      _ = M * r2.den := hcross
      _ = (g * (M / g)) * r2.den := by rw [hMg]
      _ = g * ((M / g) * r2.den) := by ring
  have hx2_eq : r2.num.natAbs = M / g := by
    apply Nat.dvd_antisymm
    · exact r2.reduced.dvd_of_dvd_mul_right ⟨(b * r1.den) / g, hred_cross.symm⟩
    · exact hcop_md.dvd_of_dvd_mul_right ⟨r2.den, hred_cross⟩
  have hx2_pos : 0 < r2.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum2)
  have hy2_eq : r2.den = (b * r1.den) / g := by
    apply Nat.eq_of_mul_eq_mul_left hx2_pos
    calc
      r2.num.natAbs * r2.den = (M / g) * r2.den := by rw [hx2_eq]
      _ = r2.num.natAbs * ((b * r1.den) / g) := hred_cross.symm
  refine ⟨hnum1, hlt, hM_pos, hM_eq, ?_, ?_⟩
  · rw [← hgcd_eq, hx2_eq]
    exact hMg
  · rw [← hgcd_eq, hy2_eq]
    exact hbg

def c53_prodRatio (a : ℕ → ℕ) (N0 j : ℕ) : ℚ :=
  ∏ k ∈ Finset.range j, ((a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ))

private lemma c53_prodRatio_pos (a : ℕ → ℕ) (N0 j : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    0 < c53_prodRatio a N0 j := by
  unfold c53_prodRatio
  refine Finset.prod_pos ?_
  intro k _
  have h1 : (0 : ℚ) < (a (N0 + k) : ℚ) := Nat.cast_pos.mpr (hpos k)
  have h2 : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by
    rw [Nat.add_assoc]
    exact Nat.cast_pos.mpr (hpos (k + 1))
  positivity

private lemma c53_prodRatio_shift (a : ℕ → ℕ) (N0 N j : ℕ) (hN : N0 ≤ N) :
    c53_prodRatio a N0 ((N - N0) + j) =
      c53_prodRatio a N0 (N - N0) * c53_prodRatio a N j := by
  unfold c53_prodRatio
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro k _
  have h1 : N0 + (N - N0 + k) = N + k := by omega
  rw [h1]

private lemma c53_y_div_b_eq_prod_ratio (y b c : ℕ → ℕ)
    (hb_pos : ∀ k, 0 < b k) (hc_pos : ∀ k, 0 < c k)
    (hy1 : ∀ k, c k * y (k + 1) = b k * y k) (j : ℕ) :
    (y j : ℚ) / (b j : ℚ) =
      ((y 0 : ℚ) / (b 0 : ℚ)) * (∏ k ∈ Finset.range j, ((b k : ℚ) ^ 2 / (b (k + 1) : ℚ))) /
        ((∏ k ∈ Finset.range j, c k : ℕ) : ℚ) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hb_j : (b j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hb_pos j).ne'
    have hb_j1 : (b (j + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hb_pos (j + 1)).ne'
    have hc_j : (c j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hc_pos j).ne'
    have hC_pos : 0 < ∏ k ∈ Finset.range j, c k := Finset.prod_pos (fun k _ => hc_pos k)
    have hC_ne : ((∏ k ∈ Finset.range j, c k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
    have hy1_q : (c j : ℚ) * (y (j + 1) : ℚ) = (b j : ℚ) * (y j : ℚ) := by
      exact_mod_cast hy1 j
    have hy_step : (y (j + 1) : ℚ) / (b (j + 1) : ℚ) =
        ((y j : ℚ) / (b j : ℚ)) * ((b j : ℚ) ^ 2 / (b (j + 1) : ℚ)) / (c j : ℚ) := by
      field_simp [hb_j, hb_j1, hc_j]
      nlinarith [hy1_q]
    rw [hy_step, ih, Finset.prod_range_succ, Finset.prod_range_succ, Nat.cast_mul]
    field_simp [hC_ne, hc_j]

private lemma c53_two_pow_mul_le (a : ℕ → ℕ) (N j m : ℕ)
    (hb8 : ∀ k, 8 ≤ a (N + k)) (hb_low : ∀ k, a (N + k) ^ 2 ≤ 2 * a (N + k + 1)) :
    2 ^ m * a (N + j) ≤ a (N + j + m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h8 : 8 ≤ a (N + (j + m)) := hb8 (j + m)
    have hlow : a (N + (j + m)) ^ 2 ≤ 2 * a (N + (j + m) + 1) := hb_low (j + m)
    have hstep : 2 * a (N + (j + m)) ≤ a (N + (j + m) + 1) := by nlinarith
    have heq1 : N + j + m = N + (j + m) := by omega
    have heq2 : N + j + (m + 1) = N + (j + m) + 1 := by omega
    rw [heq2, pow_succ', mul_assoc]
    rw [heq1] at ih
    exact le_trans (Nat.mul_le_mul_left 2 ih) hstep

private lemma c53_tail_rat_le_two_div (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (N j : ℕ) (hb8 : ∀ k, 8 ≤ a (N + k))
    (hb_low : ∀ k, a (N + k) ^ 2 ≤ 2 * a (N + k + 1)) :
    ((c18_tail_rat a r0 (N + j) : ℚ) : ℝ) ≤ 2 / (a (N + j) : ℝ) := by
  rw [← c18_tail_hasSum_eq a r0 hsum (N + j)]
  have hsum_tail : Summable (fun k : ℕ => (1 : ℝ) / (a (k + (N + j)) : ℝ)) :=
    (summable_nat_add_iff (N + j)).mpr hsum.summable
  have hgeom : HasSum (fun k : ℕ => (1 / (a (N + j) : ℝ)) * ((1 / 2 : ℝ) ^ k))
      ((1 / (a (N + j) : ℝ)) * 2) :=
    hasSum_geometric_two.mul_left (1 / (a (N + j) : ℝ))
  have hle : tsum (fun k : ℕ => (1 : ℝ) / (a (k + (N + j)) : ℝ)) ≤
      tsum (fun k : ℕ => (1 / (a (N + j) : ℝ)) * ((1 / 2 : ℝ) ^ k)) := by
    refine hsum_tail.tsum_le_tsum (fun k => ?_) hgeom.summable
    have hpow := c53_two_pow_mul_le a N j k hb8 hb_low
    have hidx : k + (N + j) = N + j + k := by omega
    rw [hidx]
    have hpos1 : (0 : ℝ) < (a (N + j) : ℝ) := by
      have := hb8 j
      positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k * (a (N + j) : ℝ) := by positivity
    have hpow_r : (2 : ℝ) ^ k * (a (N + j) : ℝ) ≤ (a (N + j + k) : ℝ) := by
      exact_mod_cast hpow
    have h1 : (1 : ℝ) / (a (N + j + k) : ℝ) ≤ 1 / ((2 : ℝ) ^ k * (a (N + j) : ℝ)) :=
      one_div_le_one_div_of_le hpos2 hpow_r
    have h2 : (1 : ℝ) / ((2 : ℝ) ^ k * (a (N + j) : ℝ)) =
        (1 / (a (N + j) : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
      rw [one_div_pow]
      ring
    exact h1.trans_eq h2
  calc
    tsum (fun k : ℕ => (1 : ℝ) / (a (k + (N + j)) : ℝ))
        ≤ tsum (fun k : ℕ => (1 / (a (N + j) : ℝ)) * ((1 / 2 : ℝ) ^ k)) := hle
    _ = (1 / (a (N + j) : ℝ)) * 2 := hgeom.tsum_eq
    _ = 2 / (a (N + j) : ℝ) := by ring

private lemma c53_neg_dip_lt_of_prod_increment (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (N : ℕ) (c : ℕ → ℕ)
    (hb8 : ∀ j, 8 ≤ a (N + j)) (hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1))
    (hc_pos : ∀ j, 0 < c j)
    (hy1 : ∀ j, c j * (c18_tail_rat a r0 (N + j + 1)).den =
      a (N + j) * (c18_tail_rat a r0 (N + j)).den) (j : ℕ) :
    -(((c18_tail_rat a r0 (N + j)).den : ℤ) -
        ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num : ℝ) <
      (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
        (((c53_prodRatio a N (j + 1) - c53_prodRatio a N j : ℚ) : ℝ)) /
        ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
  set rj : ℚ := c18_tail_rat a r0 (N + j)
  set rj2 : ℚ := c18_tail_rat a r0 (N + j + 2)
  have hshift2 : rj2 = rj - (1 / (a (N + j) : ℚ) + 1 / (a (N + j + 1) : ℚ)) := by
    have hs := c18_tail_rat_shift a r0 (N + j) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, zero_add] at hs
    exact hs
  have hrj_split_r : (rj : ℝ) =
      1 / (a (N + j) : ℝ) + 1 / (a (N + j + 1) : ℝ) + (rj2 : ℝ) := by
    have hq : rj = 1 / (a (N + j) : ℚ) + 1 / (a (N + j + 1) : ℚ) + rj2 := by linarith
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
    simpa [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hr
  have hbj8 : 8 ≤ a (N + j) := hb8 j
  have hbj1_8 : 8 ≤ a (N + j + 1) := by
    simpa [Nat.add_assoc] using hb8 (j + 1)
  have hbj2_8 : 8 ≤ a (N + j + 2) := by
    simpa [Nat.add_assoc] using hb8 (j + 2)
  have hbj_pos : (0 : ℝ) < (a (N + j) : ℝ) := by positivity
  have hbj1_pos : (0 : ℝ) < (a (N + j + 1) : ℝ) := by positivity
  have hbj2_pos : (0 : ℝ) < (a (N + j + 2) : ℝ) := by positivity
  have hlow0 : a (N + j) ^ 2 ≤ 2 * a (N + j + 1) := hb_low j
  have hlow1 : a (N + j + 1) ^ 2 ≤ 2 * a (N + j + 2) := by
    simpa [Nat.add_assoc] using hb_low (j + 1)
  have hrj2_le : (rj2 : ℝ) ≤ 2 / (a (N + j + 2) : ℝ) := by
    have h := c53_tail_rat_le_two_div a r0 hsum N (j + 2) hb8 hb_low
    simpa [rj2, Nat.add_assoc] using h
  have h2div_le : 2 / (a (N + j + 2) : ℝ) ≤ 4 / (a (N + j + 1) : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hbj2_pos (by positivity)]
    have hlow1_r : (a (N + j + 1) : ℝ) ^ 2 ≤ 2 * (a (N + j + 2) : ℝ) := by
      exact_mod_cast hlow1
    linarith
  have herr_neg : ((a (N + j) : ℝ) - 1) * (rj2 : ℝ) < 1 / (a (N + j + 1) : ℝ) := by
    have hbm1_pos : (0 : ℝ) ≤ (a (N + j) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (a (N + j) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a (N + j))
      linarith
    have h1 : ((a (N + j) : ℝ) - 1) * (rj2 : ℝ) ≤
        ((a (N + j) : ℝ) - 1) * (4 / (a (N + j + 1) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (hrj2_le.trans h2div_le) hbm1_pos
    have h4b : 4 * a (N + j) ≤ a (N + j + 1) := by nlinarith
    have h4b_r : 4 * (a (N + j) : ℝ) ≤ (a (N + j + 1) : ℝ) := by exact_mod_cast h4b
    have h2 : ((a (N + j) : ℝ) - 1) * (4 / (a (N + j + 1) : ℝ) ^ 2) <
        1 / (a (N + j + 1) : ℝ) := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) hbj1_pos]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hyj_pos : (0 : ℝ) < (rj.den : ℝ) := Nat.cast_pos.mpr rj.pos
  have hnum_eq : (rj.num : ℝ) = (rj.den : ℝ) * (rj : ℝ) := by
    have hdef : (rj : ℝ) = (rj.num : ℝ) / (rj.den : ℝ) := Rat.cast_def rj
    rw [hdef]
    field_simp [hyj_pos.ne']
  have hlhs_eq :
      -(((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num : ℤ) : ℝ) =
        ((rj.den : ℝ) / (a (N + j) : ℝ)) *
          ((a (N + j) : ℝ) ^ 2 / (a (N + j + 1) : ℝ) - 1) +
        (rj.den : ℝ) * (((a (N + j) : ℝ) - 1) * (rj2 : ℝ) - 1 / (a (N + j + 1) : ℝ)) := by
    push_cast
    rw [hnum_eq, hrj_split_r]
    field_simp [hbj_pos.ne', hbj1_pos.ne']
    ring
  have hlhs_lt :
      -(((rj.den : ℤ) - ((a (N + j) : ℤ) - 1) * rj.num : ℤ) : ℝ) <
        ((rj.den : ℝ) / (a (N + j) : ℝ)) *
          ((a (N + j) : ℝ) ^ 2 / (a (N + j + 1) : ℝ) - 1) := by
    rw [hlhs_eq]
    have hneg : (rj.den : ℝ) * (((a (N + j) : ℝ) - 1) * (rj2 : ℝ) - 1 / (a (N + j + 1) : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg hyj_pos (sub_neg.mpr herr_neg)
    linarith
  have htrans_q :
      (rj.den : ℚ) / (a (N + j) : ℚ) =
        (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)) * (c53_prodRatio a N j) /
          ((∏ k ∈ Finset.range j, c k : ℕ) : ℚ) := by
    have h := c53_y_div_b_eq_prod_ratio
      (fun k => (c18_tail_rat a r0 (N + k)).den)
      (fun k => a (N + k)) c
      (fun k => lt_of_lt_of_le (by omega) (hb8 k))
      hc_pos
      (fun k => by simpa [Nat.add_assoc] using hy1 k) j
    simpa [rj, c53_prodRatio, Nat.add_assoc] using h
  have htrans_r :
      (rj.den : ℝ) / (a (N + j) : ℝ) =
        (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) * ((c53_prodRatio a N j : ℚ) : ℝ) /
          ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
    have hr := congrArg (fun q : ℚ => (q : ℝ)) htrans_q
    simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hr
  have hinc_q :
      c53_prodRatio a N (j + 1) - c53_prodRatio a N j =
        c53_prodRatio a N j * ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ) - 1) := by
    unfold c53_prodRatio
    rw [Finset.prod_range_succ]
    ring
  have hinc_r :
      ((c53_prodRatio a N (j + 1) - c53_prodRatio a N j : ℚ) : ℝ) =
        ((c53_prodRatio a N j : ℚ) : ℝ) * ((a (N + j) : ℝ) ^ 2 / (a (N + j + 1) : ℝ) - 1) := by
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hinc_q
    simpa [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one,
      Rat.cast_natCast] using hr
  have hrhs_eq :
      ((rj.den : ℝ) / (a (N + j) : ℝ)) *
          ((a (N + j) : ℝ) ^ 2 / (a (N + j + 1) : ℝ) - 1) =
        (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
          (((c53_prodRatio a N (j + 1) - c53_prodRatio a N j : ℚ) : ℝ)) /
          ((∏ k ∈ Finset.range j, c k : ℕ) : ℝ) := by
    rw [htrans_r, hinc_r]
    ring
  rw [← hrhs_eq]
  simpa [rj] using hlhs_lt

private lemma c54_tail_rat_pos (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ)
    (hpos : 0 < a N) :
    0 < c18_tail_rat a r0 N := by
  have htsum := c18_tail_hasSum_eq a r0 hsum N
  have hs : Summable (fun k => (1 : ℝ) / (a (k + N) : ℝ)) :=
    (summable_nat_add_iff N).2 hsum.summable
  have h0 : (0 : ℝ) < (1 : ℝ) / (a (0 + N) : ℝ) := by
    rw [zero_add]
    have ha : (0 : ℝ) < (a N : ℝ) := Nat.cast_pos.2 hpos
    positivity
  have hle : (1 : ℝ) / (a (0 + N) : ℝ) ≤ ∑' k, (1 : ℝ) / (a (k + N) : ℝ) :=
    hs.le_tsum 0 (fun k _ => by positivity)
  have hreal : (0 : ℝ) < ((c18_tail_rat a r0 N : ℚ) : ℝ) := by
    rw [← htsum]
    linarith
  exact Rat.cast_pos.1 hreal

private lemma c54_tail_rat_step (a : ℕ → ℕ) (r0 : ℚ) (n : ℕ) :
    c18_tail_rat a r0 (n + 1) = c18_tail_rat a r0 n - 1 / (a n : ℚ) := by
  simp only [c18_tail_rat, Finset.sum_range_succ]
  ring

private lemma c58_cancel_seq_props
    (a : ℕ → ℕ) (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (N : ℕ) (hb_pos : ∀ j, 0 < a (N + j)) (k : ℕ) :
    0 < Nat.gcd (((c18_tail_rat a r0 (N + k)).num -
          (((c18_tail_rat a r0 (N + k)).den : ℤ) -
            ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num)).natAbs)
        (a (N + k) ^ 2) ∧
      Nat.gcd (((c18_tail_rat a r0 (N + k)).num -
          (((c18_tail_rat a r0 (N + k)).den : ℤ) -
            ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num)).natAbs)
        (a (N + k) ^ 2) * (c18_tail_rat a r0 (N + k + 1)).den =
      a (N + k) * (c18_tail_rat a r0 (N + k)).den := by
  have hb : 0 < a (N + k) := hb_pos k
  have hr2 : 0 < c18_tail_rat a r0 (N + k + 1) := c54_tail_rat_pos a r0 hsum (N + k + 1) (hb_pos (k + 1))
  have hstep : c18_tail_rat a r0 (N + k + 1) = c18_tail_rat a r0 (N + k) - 1 / (a (N + k) : ℚ) :=
    c54_tail_rat_step a r0 (N + k)
  have hred := c44_reduced_step_eq (c18_tail_rat a r0 (N + k)) (c18_tail_rat a r0 (N + k + 1))
    (a (N + k)) hb hr2 hstep
  have hM := (c44_step_num_natAbs_eq (c18_tail_rat a r0 (N + k)) (a (N + k)) 0 hred.1 hred.2.1).1
  rw [hM]
  refine ⟨Nat.gcd_pos_of_pos_right _ (by positivity), hred.2.2.2.2.2⟩

private lemma c60_tail_hasSum_shift (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ) :
    HasSum (fun k => (1 : ℝ) / (a (N + k) : ℝ)) (c18_tail_rat a r0 N : ℝ) := by
  have hshift : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ))
      ((r0 : ℝ) - ∑ i ∈ Finset.range N, (1 : ℝ) / (a i : ℝ)) :=
    (hasSum_nat_add_iff' (f := fun n => (1 : ℝ) / (a n : ℝ)) N).2 hsum
  have hcomm : (fun k => (1 : ℝ) / (a (N + k) : ℝ)) = (fun k => (1 : ℝ) / (a (k + N) : ℝ)) := by
    funext k
    rw [Nat.add_comm]
  rw [hcomm]
  convert hshift using 1
  simp only [c18_tail_rat, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]

private lemma c60_tail_tsum_add_eq (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (c18_tail_rat a r0 N : ℝ) := by
  have h := c60_tail_hasSum_shift a r0 hsum N
  have hcomm : (fun k => (1 : ℝ) / (a (k + N) : ℝ)) = (fun k => (1 : ℝ) / (a (N + k) : ℝ)) := by
    funext k
    rw [Nat.add_comm]
  rw [hcomm]
  exact h.tsum_eq

private lemma c61_telescope_Ico_drift (f g : ℕ → ℚ) (J W : ℕ)
    (hstep : ∀ k ∈ Finset.Ico J (J + W), 1 + f (k + 1) ≤ f k + g k) :
    (W : ℚ) + f (J + W) ≤ f J + ∑ k ∈ Finset.Ico J (J + W), g k := by
  have h1 : ∀ i ∈ Finset.range W, 1 + (f (J + (i + 1)) - f (J + i)) ≤ g (J + i) := by
    intro i hi
    have hiW : i < W := Finset.mem_range.mp hi
    have hmem : J + i ∈ Finset.Ico J (J + W) := Finset.mem_Ico.mpr ⟨Nat.le_add_right J i, by omega⟩
    have hs := hstep (J + i) hmem
    have heq : J + i + 1 = J + (i + 1) := by omega
    rw [heq] at hs
    linarith
  have hsum := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_range_sub (fun i => f (J + i)) W, Nat.add_zero] at hsum
  have hico : ∑ k ∈ Finset.Ico J (J + W), g k = ∑ i ∈ Finset.range W, g (J + i) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
  rw [hico]
  linarith

private lemma c61_step_drift_int (r : ℚ) (b : ℕ) (hb : 0 < b) (hr : 0 < r)
    (hr' : 0 < r - 1 / (b : ℚ)) (hx2 : 2 ≤ r.num.natAbs) :
    1 + ((r - 1 / (b : ℚ)).num.natAbs : ℤ) ≤
      (r.num.natAbs : ℤ) + 2 * max 0 (-((r.den : ℤ) - ((b : ℤ) - 1) * r.num)) := by
  set r' : ℚ := r - 1 / (b : ℚ)
  set s : ℤ := (r.den : ℤ) - ((b : ℤ) - 1) * r.num
  have hr_num : 0 < r.num := Rat.num_pos.mpr hr
  have hr'_num : 0 < r'.num := Rat.num_pos.mpr hr'
  have hx_eq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hr_num)
  have hrat_eq : (r'.num : ℚ) / (r'.den : ℚ) = ((r.num - s : ℤ) : ℚ) / ((r.den * b : ℕ) : ℚ) := by
    rw [Rat.num_div_den]
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
    have hmul : ((r.den * b : ℕ) : ℚ) = (r.den : ℚ) * (b : ℚ) := Nat.cast_mul r.den b
    rw [hmul, show r' = (r.num : ℚ) / (r.den : ℚ) - 1 / (b : ℚ) by rw [Rat.num_div_den]]
    have hs_cast : ((r.num - s : ℤ) : ℚ) = (b : ℚ) * (r.num : ℚ) - (r.den : ℚ) := by
      simp only [s]
      push_cast
      ring
    rw [hs_cast]
    field_simp
  have hcross_q : (r'.num : ℚ) * ((r.den * b : ℕ) : ℚ) = ((r.num - s : ℤ) : ℚ) * (r'.den : ℚ) := by
    have hd1 : (r'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r'.den_nz
    have hd2 : ((r.den * b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero r.den_nz (Nat.ne_of_gt hb))
    exact (div_eq_div_iff hd1 hd2).mp hrat_eq
  have hcross_z : r'.num * (r.den * b : ℕ) = (r.num - s) * (r'.den : ℕ) := by
    exact_mod_cast hcross_q
  have hM_pos : 0 < r.num - s := by
    have h1 : 0 < r'.num * ((r.den * b : ℕ) : ℤ) :=
      mul_pos hr'_num (Nat.cast_pos.mpr (Nat.mul_pos r.den_pos hb))
    rw [hcross_z] at h1
    have hden_pos : (0 : ℤ) < (r'.den : ℤ) := Nat.cast_pos.mpr r'.den_pos
    nlinarith
  have hcross_n : r'.num.natAbs * (r.den * b) = (r.num - s).natAbs * r'.den := by
    have h1 := congrArg Int.natAbs hcross_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
  have hdvd : r'.num.natAbs ∣ (r.num - s).natAbs := by
    have h1 : r'.num.natAbs ∣ (r.num - s).natAbs * r'.den := ⟨r.den * b, hcross_n.symm⟩
    exact r'.reduced.dvd_of_dvd_mul_right h1
  have hM_nat_pos : 0 < (r.num - s).natAbs := Int.natAbs_pos.mpr (ne_of_gt hM_pos)
  have hle_n : r'.num.natAbs ≤ (r.num - s).natAbs := Nat.le_of_dvd hM_nat_pos hdvd
  have hle_z : (r'.num.natAbs : ℤ) ≤ r.num - s := by
    have hM_eq : ((r.num - s).natAbs : ℤ) = r.num - s := Int.natAbs_of_nonneg (le_of_lt hM_pos)
    omega
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hden_eq : (r.den : ℤ) = ((b : ℤ) - 1) * r.num := by omega
    have hden_nat : r.den = (b - 1) * r.num.natAbs := by
      have hb1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb
      have h1 : (r.den : ℤ) = ((b - 1 : ℕ) : ℤ) * (r.num.natAbs : ℤ) := by
        rw [hb1, hx_eq, hden_eq]
      exact_mod_cast h1
    have hdvd_den : r.num.natAbs ∣ r.den := ⟨b - 1, by rw [hden_nat, mul_comm]⟩
    have hdvd_one : r.num.natAbs ∣ 1 := by
      rw [← r.reduced]
      exact Nat.dvd_gcd dvd_rfl hdvd_den
    have hle1 : r.num.natAbs ≤ 1 := Nat.le_of_dvd (by decide) hdvd_one
    omega
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt <;> omega

private lemma c61_step_num_drift_of_ge_two (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N : ℕ)
    (hb8 : ∀ j, 8 ≤ a (N + j)) (hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1))
    (k : ℕ) (hx2 : 2 ≤ (c18_tail_rat a r0 (N + k)).num.natAbs) :
    1 + ((c18_tail_rat a r0 (N + k + 1)).num.natAbs : ℚ) ≤
      ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ) +
        2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := by
  have hb_pos : ∀ j, 0 < a (N + j) := fun j => by have := hb8 j; omega
  have hr_pos : 0 < c18_tail_rat a r0 (N + k) := c54_tail_rat_pos a r0 hsum (N + k) (hb_pos k)
  have hr'_pos : 0 < c18_tail_rat a r0 (N + k + 1) :=
    c54_tail_rat_pos a r0 hsum (N + k + 1) (hb_pos (k + 1))
  have hstep_eq : c18_tail_rat a r0 (N + k + 1) =
      c18_tail_rat a r0 (N + k) - 1 / (a (N + k) : ℚ) := c54_tail_rat_step a r0 (N + k)
  have hdrift := c61_step_drift_int (c18_tail_rat a r0 (N + k)) (a (N + k))
    (hb_pos k) hr_pos (hstep_eq ▸ hr'_pos) hx2
  rw [← hstep_eq] at hdrift
  set s : ℤ := ((c18_tail_rat a r0 (N + k)).den : ℤ) -
    ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num
  set c : ℕ → ℕ := fun j =>
    Nat.gcd (((c18_tail_rat a r0 (N + j)).num -
      (((c18_tail_rat a r0 (N + j)).den : ℤ) -
        ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num)).natAbs) (a (N + j) ^ 2)
  have hc_pos : ∀ j, 0 < c j := fun j => (c58_cancel_seq_props a r0 hsum N hb_pos j).1
  have hy1 : ∀ j, c j * (c18_tail_rat a r0 (N + j + 1)).den =
      a (N + j) * (c18_tail_rat a r0 (N + j)).den :=
    fun j => (c58_cancel_seq_props a r0 hsum N hb_pos j).2
  have hdip_r := c53_neg_dip_lt_of_prod_increment a r0 hsum N c hb8 hb_low hc_pos hy1 k
  have hCk_ge1 : 1 ≤ ∏ i ∈ Finset.range k, c i :=
    Finset.one_le_prod (fun i _ => Nat.succ_le_of_lt (hc_pos i))
  have hCk_r : (1 : ℝ) ≤ ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) := by exact_mod_cast hCk_ge1
  have hmax_dip_r : (((max 0 (-s) : ℤ) : ℚ) : ℝ) ≤
      ((((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) := by
    rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    have hcoeff_nn : (0 : ℝ) ≤ ((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ) := by positivity
    have hmaxQ_nn : (0 : ℝ) ≤ ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := le_max_left _ _
      exact_mod_cast this
    rcases le_total (-s) 0 with hle | hge
    · rw [max_eq_left hle, Int.cast_zero]
      exact mul_nonneg hcoeff_nn hmaxQ_nn
    · rw [max_eq_right hge]
      have hdQ_le : ((c53_prodRatio a N (k + 1) - c53_prodRatio a N k : ℚ) : ℝ) ≤
          ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) := by
        have : c53_prodRatio a N (k + 1) - c53_prodRatio a N k ≤
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := le_max_right _ _
        exact_mod_cast this
      have h1 : (((-s : ℤ) : ℝ)) <
          (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((c53_prodRatio a N (k + 1) - c53_prodRatio a N k : ℚ) : ℝ) /
              ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) := by
        simpa only [s, Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hdip_r
      have h2 : (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((c53_prodRatio a N (k + 1) - c53_prodRatio a N k : ℚ) : ℝ) /
              ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) ≤
          (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) /
              ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) := by gcongr
      have h3 : (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) /
              ((∏ i ∈ Finset.range k, c i : ℕ) : ℝ) ≤
          (((c18_tail_rat a r0 N).den : ℝ) / (a N : ℝ)) *
            ((max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) : ℚ) : ℝ) :=
        div_le_self (mul_nonneg hcoeff_nn hmaxQ_nn) hCk_r
      linarith
  have hmax_dip_q : ((max 0 (-s) : ℤ) : ℚ) ≤
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) :=
    Rat.cast_le.mp hmax_dip_r
  have hdrift_q : 1 + ((c18_tail_rat a r0 (N + k + 1)).num.natAbs : ℚ) ≤
      ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ) + 2 * ((max 0 (-s) : ℤ) : ℚ) := by
    have h1 : ((1 + ((c18_tail_rat a r0 (N + k + 1)).num.natAbs : ℤ) : ℤ) : ℚ) ≤
        ((((c18_tail_rat a r0 (N + k)).num.natAbs : ℤ) + 2 * max 0 (-s) : ℤ) : ℚ) :=
      Int.cast_le.mpr hdrift
    simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] using h1
  have hmul : 2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
      max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) =
      2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := by ring
  linarith

private lemma c61_exists_num_eq_one_of_pos_var_window (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N J W : ℕ)
    (hb8 : ∀ j, 8 ≤ a (N + j)) (hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1))
    (hwin : 2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        (c53_prodRatio a N J +
          ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) ≤
      (W : ℚ)) :
    ∃ k ∈ Finset.Ico J (J + W), (c18_tail_rat a r0 (N + k)).num.natAbs = 1 := by
  by_contra hnone
  have hb_pos : ∀ j, 0 < a (N + j) := fun j => by have := hb8 j; omega
  have hge2 : ∀ k ∈ Finset.Ico J (J + W), 2 ≤ (c18_tail_rat a r0 (N + k)).num.natAbs := by
    intro k hk
    have hrpos : 0 < c18_tail_rat a r0 (N + k) := c54_tail_rat_pos a r0 hsum (N + k) (hb_pos k)
    have hnum_pos : 0 < (c18_tail_rat a r0 (N + k)).num := Rat.num_pos.mpr hrpos
    have hnat_pos : 0 < (c18_tail_rat a r0 (N + k)).num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
    have hne1 : (c18_tail_rat a r0 (N + k)).num.natAbs ≠ 1 := fun h1 => hnone ⟨k, hk, h1⟩
    omega
  have hstep : ∀ k ∈ Finset.Ico J (J + W),
      1 + ((c18_tail_rat a r0 (N + (k + 1))).num.natAbs : ℚ) ≤
        ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ) +
          2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := by
    intro k hk
    have h := c61_step_num_drift_of_ge_two a r0 hsum N hb8 hb_low k (hge2 k hk)
    have heq : N + (k + 1) = N + k + 1 := by omega
    rw [heq]
    exact h
  have htele := c61_telescope_Ico_drift
    (fun k => ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ))
    (fun k => 2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
      max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) J W hstep
  have hJW_pos : 1 ≤ ((c18_tail_rat a r0 (N + (J + W))).num.natAbs : ℚ) := by
    have hrpos : 0 < c18_tail_rat a r0 (N + (J + W)) :=
      c54_tail_rat_pos a r0 hsum (N + (J + W)) (hb_pos (J + W))
    have hnum_pos : 0 < (c18_tail_rat a r0 (N + (J + W))).num := Rat.num_pos.mpr hrpos
    have hnat_pos : 1 ≤ (c18_tail_rat a r0 (N + (J + W))).num.natAbs :=
      Nat.succ_le_of_lt (Int.natAbs_pos.mpr (ne_of_gt hnum_pos))
    exact_mod_cast hnat_pos
  have hxJ_le : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℚ) ≤
      2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J := by
    have hle_r := c53_tail_rat_le_two_div a r0 hsum N J hb8 hb_low
    have hle_q : c18_tail_rat a r0 (N + J) ≤ 2 / (a (N + J) : ℚ) := by
      rw [← Rat.cast_le (K := ℝ)]
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hle_r
    have hrJ_pos : 0 < c18_tail_rat a r0 (N + J) := c54_tail_rat_pos a r0 hsum (N + J) (hb_pos J)
    have hnum_eq : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℚ) =
        ((c18_tail_rat a r0 (N + J)).num : ℚ) := by
      have h1 : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℤ) = (c18_tail_rat a r0 (N + J)).num :=
        Int.natAbs_of_nonneg (le_of_lt (Rat.num_pos.mpr hrJ_pos))
      have h2 := congrArg (Int.cast (R := ℚ)) h1
      simpa only [Int.cast_natCast] using h2
    have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 (N + J)).den : ℚ) :=
      Nat.cast_pos.mpr (c18_tail_rat a r0 (N + J)).den_pos
    have hx_div : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℚ) ≤
        2 * (((c18_tail_rat a r0 (N + J)).den : ℚ) / (a (N + J) : ℚ)) := by
      have h1 : ((c18_tail_rat a r0 (N + J)).num.natAbs : ℚ) /
          ((c18_tail_rat a r0 (N + J)).den : ℚ) ≤ 2 / (a (N + J) : ℚ) := by
        rw [hnum_eq, Rat.num_div_den]
        exact hle_q
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hden_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at h2
      have h3 : 2 / (a (N + J) : ℚ) * ((c18_tail_rat a r0 (N + J)).den : ℚ) =
          2 * (((c18_tail_rat a r0 (N + J)).den : ℚ) / (a (N + J) : ℚ)) := by ring
      linarith
    set c : ℕ → ℕ := fun j =>
      Nat.gcd (((c18_tail_rat a r0 (N + j)).num -
        (((c18_tail_rat a r0 (N + j)).den : ℤ) -
          ((a (N + j) : ℤ) - 1) * (c18_tail_rat a r0 (N + j)).num)).natAbs) (a (N + j) ^ 2)
    have hc_pos : ∀ j, 0 < c j := fun j => (c58_cancel_seq_props a r0 hsum N hb_pos j).1
    have hy1 : ∀ j, c j * (c18_tail_rat a r0 (N + j + 1)).den =
        a (N + j) * (c18_tail_rat a r0 (N + j)).den :=
      fun j => (c58_cancel_seq_props a r0 hsum N hb_pos j).2
    have hy_div := c53_y_div_b_eq_prod_ratio (fun j => (c18_tail_rat a r0 (N + j)).den)
      (fun j => a (N + j)) c hb_pos hc_pos hy1 J
    have hprod_eq : (∏ k ∈ Finset.range J, ((a (N + k) : ℚ) ^ 2 / (a (N + (k + 1)) : ℚ))) =
        c53_prodRatio a N J := rfl
    rw [Nat.add_zero, hprod_eq] at hy_div
    have hCJ_ge1 : (1 : ℚ) ≤ ((∏ k ∈ Finset.range J, c k : ℕ) : ℚ) := by
      have : 1 ≤ ∏ k ∈ Finset.range J, c k :=
        Finset.one_le_prod (fun i _ => Nat.succ_le_of_lt (hc_pos i))
      exact_mod_cast this
    have hnum_nn : (0 : ℚ) ≤ ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J := by
      have hQpos := c53_prodRatio_pos a N J hb_pos
      positivity
    have hy_le : ((c18_tail_rat a r0 (N + J)).den : ℚ) / (a (N + J) : ℚ) ≤
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J := by
      rw [hy_div]
      exact div_le_self hnum_nn hCJ_ge1
    have hmul : 2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J) =
        2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N J := by ring
    linarith
  rw [← Finset.mul_sum] at htele
  linarith

private lemma c62_le_one_add_sum_pos_var (Q : ℕ → ℚ) (hQ0 : Q 0 = 1) (j : ℕ) :
    Q j ≤ 1 + ∑ k ∈ Finset.range j, max 0 (Q (k + 1) - Q k) := by
  induction j with
  | zero =>
    simp only [hQ0, Finset.range_zero, Finset.sum_empty, add_zero, le_refl]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hstep : Q (j + 1) - Q j ≤ max 0 (Q (j + 1) - Q j) := le_max_right _ _
    linarith

private lemma c62_calm_window_of_sublinear_pos_var (Q : ℕ → ℚ) (hQ0 : Q 0 = 1)
    (hvar : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k)) ≤ (n : ℚ)) :
    ∀ M : ℕ, ∃ J W, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (Q J + ∑ k ∈ Finset.Ico J (J + W), max 0 (Q (k + 1) - Q k)) ≤ (W : ℚ) := by
  intro M
  rcases hvar (4 * M + 1) with ⟨n, hn_ge, _hn_pos, hn_var⟩
  refine ⟨M, n - M, le_rfl, by omega, ?_⟩
  have hMn : M ≤ n := by omega
  have hadd : M + (n - M) = n := by omega
  rw [hadd]
  have hQJ : Q M ≤ 1 + ∑ k ∈ Finset.range M, max 0 (Q (k + 1) - Q k) :=
    c62_le_one_add_sum_pos_var Q hQ0 M
  have hsplit :
      (∑ k ∈ Finset.range M, max 0 (Q (k + 1) - Q k)) +
        (∑ k ∈ Finset.Ico M n, max 0 (Q (k + 1) - Q k)) =
      ∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k) :=
    Finset.sum_range_add_sum_Ico _ hMn
  have hV_nonneg : 0 ≤ ∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k) :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hsum_le :
      Q M + ∑ k ∈ Finset.Ico M n, max 0 (Q (k + 1) - Q k) ≤
        1 + ∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k) := by
    linarith
  have hM_nonneg : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hmul_le :
      (M : ℚ) * (Q M + ∑ k ∈ Finset.Ico M n, max 0 (Q (k + 1) - Q k)) ≤
        (M : ℚ) * (1 + ∑ k ∈ Finset.range n, max 0 (Q (k + 1) - Q k)) :=
    mul_le_mul_of_nonneg_left hsum_le hM_nonneg
  have hcast_n : ((4 * M + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn_ge
  have hcast_W : ((n - M : ℕ) : ℚ) = (n : ℚ) - (M : ℚ) := Nat.cast_sub hMn
  push_cast at hcast_n hn_var
  rw [hcast_W]
  linarith

private lemma c62_prodRatio_zero (a : ℕ → ℕ) (N0 : ℕ) :
    c53_prodRatio a N0 0 = 1 := by
  simp only [c53_prodRatio, Finset.range_zero, Finset.prod_empty]

private lemma c62_prodRatio_window_shift (a : ℕ → ℕ) (N0 N J' W : ℕ)
    (hN : N0 ≤ N) (hN0_pos : ∀ j, 0 < a (N0 + j)) :
    c53_prodRatio a N0 ((N - N0) + J') +
        ∑ k ∈ Finset.Ico ((N - N0) + J') (((N - N0) + J') + W),
          max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) =
      c53_prodRatio a N0 (N - N0) *
        (c53_prodRatio a N J' +
          ∑ k ∈ Finset.Ico J' (J' + W),
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) := by
  set K : ℕ := N - N0
  set qK : ℚ := c53_prodRatio a N0 K
  have hqK_nonneg : 0 ≤ qK := (c53_prodRatio_pos a N0 K hN0_pos).le
  have hQ_head : c53_prodRatio a N0 (K + J') = qK * c53_prodRatio a N J' :=
    c53_prodRatio_shift a N0 N J' hN
  have hadd_end : (K + J') + W = K + (J' + W) := by omega
  rw [hQ_head, hadd_end, mul_add, Finset.mul_sum]
  congr 1
  rw [show K + J' = J' + K by omega, show K + (J' + W) = (J' + W) + K by omega]
  rw [← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl ?_
  intro k _hk
  have h1 : k + K + 1 = K + (k + 1) := by omega
  have h2 : k + K = K + k := by omega
  rw [h1, h2, c53_prodRatio_shift a N0 N (k + 1) hN, c53_prodRatio_shift a N0 N k hN]
  rw [← mul_sub, mul_max_of_nonneg 0 _ hqK_nonneg, mul_zero]

private lemma c62_target_of_calm_prod_ratio_windows
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hcalm : ∀ M : ℕ, ∃ J W, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W),
          max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ (W : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N1, hN1⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  set N : ℕ := max N0 N1
  have hN0N : N0 ≤ N := le_max_left _ _
  have hN1N : N1 ≤ N := le_max_right _ _
  have hb8 : ∀ j, 8 ≤ a (N + j) := fun j => (hN1 (N + j) (by omega)).1
  have hb_low : ∀ j, a (N + j) ^ 2 ≤ 2 * a (N + j + 1) := fun j => by
    have h := (hN1 (N + j) (by omega)).2.1
    omega
  have hb_pos : ∀ j, 0 < a (N + j) := fun j => by
    have h := hb8 j
    omega
  set K : ℕ := N - N0
  set qK : ℚ := c53_prodRatio a N0 K
  have hqK_pos : 0 < qK := c53_prodRatio_pos a N0 K hN0_pos
  set C0 : ℚ := 2 * ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)
  obtain ⟨M0, hM0⟩ := exists_nat_ge (C0 / qK)
  refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N
    (c18_tail_rat a r0 N) hb_pos (c60_tail_tsum_add_eq a r0 hsum N) ?_
  refine ⟨1, fun m => ?_⟩
  set M : ℕ := max (K + m) M0
  rcases hcalm M with ⟨J, W, hMJ, _hW_pos, hwin_N0⟩
  have hKJ : K ≤ J := by
    have : K + m ≤ M := le_max_left _ _
    omega
  set J' : ℕ := J - K
  have hJ_eq : K + J' = J := by omega
  have hmJ' : m ≤ J' := by
    have : K + m ≤ M := le_max_left _ _
    omega
  have hshift := c62_prodRatio_window_shift a N0 N J' W hN0N hN0_pos
  rw [← hJ_eq] at hwin_N0
  change (M : ℚ) * (c53_prodRatio a N0 ((N - N0) + J') +
    ∑ k ∈ Finset.Ico ((N - N0) + J') (((N - N0) + J') + W),
      max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ (W : ℚ) at hwin_N0
  rw [hshift] at hwin_N0
  set S : ℚ := c53_prodRatio a N J' +
    ∑ k ∈ Finset.Ico J' (J' + W),
      max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)
  have hS_nonneg : 0 ≤ S := add_nonneg (c53_prodRatio_pos a N J' hb_pos).le
    (Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  have hM0_le_M : (M0 : ℚ) ≤ (M : ℚ) := by exact_mod_cast (le_max_right (K + m) M0)
  have hC0_le : C0 ≤ (M : ℚ) * qK := by
    have h1 : C0 / qK ≤ (M : ℚ) := le_trans hM0 hM0_le_M
    exact (div_le_iff₀ hqK_pos).mp h1
  have hwin_N : C0 * S ≤ (W : ℚ) := by
    have h1 : C0 * S ≤ ((M : ℚ) * qK) * S := mul_le_mul_of_nonneg_right hC0_le hS_nonneg
    have h2 : ((M : ℚ) * qK) * S = (M : ℚ) * (qK * S) := mul_assoc _ _ _
    exact le_trans h1 (by rw [h2]; exact hwin_N0)
  obtain ⟨k, hk_mem, hk_num⟩ :=
    c61_exists_num_eq_one_of_pos_var_window a r0 hsum N J' W hb8 hb_low hwin_N
  have hJ'k : J' ≤ k := (Finset.mem_Ico.mp hk_mem).1
  refine ⟨k, le_trans hmJ' hJ'k, ?_⟩
  rw [← c18_tail_rat_shift a r0 N k]
  have hle_abs := Int.le_natAbs (a := (c18_tail_rat a r0 (N + k)).num)
  omega

private lemma c62_target_of_sublinear_prod_ratio_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hvar : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n,
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ (n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c62_target_of_calm_prod_ratio_windows a ha r0 hsum htend N0 hN0_pos
    (c62_calm_window_of_sublinear_pos_var (c53_prodRatio a N0) (c62_prodRatio_zero a N0) hvar)

lemma c62_target_of_summable_sublinear_prod_ratio_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hvar : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n,
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤ (n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c62_target_of_sublinear_prod_ratio_pos_var a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hvar

def c63_cancelStep (a : ℕ → ℕ) (r0 : ℚ) (m : ℕ) : ℕ :=
  ((c18_tail_rat a r0 m).den * a m) / (c18_tail_rat a r0 (m + 1)).den

def c63_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N j : ℕ) : ℕ :=
  ∏ k ∈ Finset.range j, c63_cancelStep a r0 (N + k)

private lemma c63_cancelStep_mul_den (a : ℕ → ℕ) (r0 : ℚ) (m : ℕ) (hm : 0 < a m)
    (hstep : c18_tail_rat a r0 (m + 1) = c18_tail_rat a r0 m - 1 / (a m : ℚ)) :
    (c18_tail_rat a r0 (m + 1)).den * c63_cancelStep a r0 m =
      (c18_tail_rat a r0 m).den * a m ∧
    1 ≤ c63_cancelStep a r0 m := by
  set r := c18_tail_rat a r0 m
  set q := c18_tail_rat a r0 (m + 1)
  have hden_r : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.den_pos)
  have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
  have ha_ne : (a m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hmul_q : (q.num : ℚ) * ((r.den * a m : ℕ) : ℚ) =
      ((r.num : ℚ) * (a m : ℚ) - (r.den : ℚ)) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (r.num : ℚ) / (r.den : ℚ) - 1 / (a m : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den]
      exact hstep
    rw [Nat.cast_mul]
    field_simp [hden_q, hden_r, ha_ne] at h1
    linarith
  have hmul_int : q.num * ((r.den * a m : ℕ) : ℤ) =
      (r.num * (a m : ℤ) - (r.den : ℤ)) * (q.den : ℤ) := by
    exact_mod_cast hmul_q
  have hdvd_int : (q.den : ℤ) ∣ q.num * ((r.den * a m : ℕ) : ℤ) := by
    refine ⟨r.num * (a m : ℤ) - (r.den : ℤ), ?_⟩
    linarith
  have hdvd_nat : q.den ∣ q.num.natAbs * (r.den * a m) := by
    have h1 : ((q.den : ℤ)).natAbs ∣ (q.num * ((r.den * a m : ℕ) : ℤ)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using h1
  have hdvd : q.den ∣ r.den * a m :=
    q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  have hprod : q.den * c63_cancelStep a r0 m = r.den * a m := by
    dsimp only [c63_cancelStep]
    exact Nat.mul_div_cancel' hdvd
  have hpos_prod : 0 < q.den * c63_cancelStep a r0 m := by
    rw [hprod]
    exact Nat.mul_pos r.den_pos hm
  have hc_pos : 0 < c63_cancelStep a r0 m := Nat.pos_of_mul_pos_left hpos_prod
  exact ⟨hprod, hc_pos⟩

private lemma c63_cancelProd_shift (a : ℕ → ℕ) (r0 : ℚ) (N0 N J' : ℕ) (hN : N0 ≤ N) :
    c63_cancelProd a r0 N0 ((N - N0) + J') =
      c63_cancelProd a r0 N0 (N - N0) * c63_cancelProd a r0 N J' := by
  dsimp only [c63_cancelProd]
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro k _
  have hidx : N0 + (N - N0 + k) = N + k := by omega
  rw [hidx]

private lemma c63_cancelProd_pos (a : ℕ → ℕ) (r0 : ℚ) (N j : ℕ)
    (hpos : ∀ k, 0 < a (N + k)) :
    1 ≤ c63_cancelProd a r0 N j := by
  dsimp only [c63_cancelProd]
  exact Finset.one_le_prod fun k _ =>
    (c63_cancelStep_mul_den a r0 (N + k) (hpos k) (c54_tail_rat_step a r0 (N + k))).2

private lemma c63_cancelProd_mono (a : ℕ → ℕ) (r0 : ℚ) (N j k : ℕ) (hjk : j ≤ k)
    (hpos : ∀ i, 0 < a (N + i)) :
    c63_cancelProd a r0 N j ≤ c63_cancelProd a r0 N k := by
  have hk : k = j + (k - j) := by omega
  rw [hk]
  dsimp only [c63_cancelProd]
  rw [Finset.prod_range_add]
  have h1 : 1 ≤ ∏ x ∈ Finset.range (k - j), c63_cancelStep a r0 (N + (j + x)) := by
    refine Finset.one_le_prod fun x _ => ?_
    exact (c63_cancelStep_mul_den a r0 (N + (j + x))
      (by simpa only [Nat.add_assoc] using hpos (j + x))
      (c54_tail_rat_step a r0 (N + (j + x)))).2
  exact Nat.le_mul_of_pos_right _ h1

private lemma c63_y_div_b_mul_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N j : ℕ)
    (hpos : ∀ k, 0 < a (N + k))
    (hstep : ∀ k, c18_tail_rat a r0 (N + k + 1) = c18_tail_rat a r0 (N + k) - 1 / (a (N + k) : ℚ)) :
    ((c18_tail_rat a r0 (N + j)).den : ℚ) / (a (N + j) : ℚ) * (c63_cancelProd a r0 N j : ℚ) =
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N j := by
  induction j with
  | zero =>
    simp only [Nat.add_zero, c63_cancelProd, Finset.range_zero, Finset.prod_empty,
      Nat.cast_one, mul_one, c62_prodRatio_zero]
  | succ j ih =>
    have hmul := (c63_cancelStep_mul_den a r0 (N + j) (hpos j) (hstep j)).1
    have hmul_q : ((c18_tail_rat a r0 (N + j + 1)).den : ℚ) * (c63_cancelStep a r0 (N + j) : ℚ) =
        ((c18_tail_rat a r0 (N + j)).den : ℚ) * (a (N + j) : ℚ) := by
      exact_mod_cast hmul
    have hC : (c63_cancelProd a r0 N (j + 1) : ℚ) =
        (c63_cancelProd a r0 N j : ℚ) * (c63_cancelStep a r0 (N + j) : ℚ) := by
      dsimp only [c63_cancelProd]
      rw [Finset.prod_range_succ, Nat.cast_mul]
    have hQ : c53_prodRatio a N (j + 1) =
        c53_prodRatio a N j * ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ)) := by
      dsimp only [c53_prodRatio]
      rw [Finset.prod_range_succ]
    have hb0 : (a (N + j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos j))
    have hb1 : (a (N + j + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos (j + 1)))
    have hidx : N + (j + 1) = N + j + 1 := by omega
    rw [hidx, hC, hQ]
    calc
      ((c18_tail_rat a r0 (N + j + 1)).den : ℚ) / (a (N + j + 1) : ℚ) *
          ((c63_cancelProd a r0 N j : ℚ) * (c63_cancelStep a r0 (N + j) : ℚ))
        = (((c18_tail_rat a r0 (N + j + 1)).den : ℚ) * (c63_cancelStep a r0 (N + j) : ℚ)) /
            (a (N + j + 1) : ℚ) * (c63_cancelProd a r0 N j : ℚ) := by ring
      _ = (((c18_tail_rat a r0 (N + j)).den : ℚ) * (a (N + j) : ℚ)) /
            (a (N + j + 1) : ℚ) * (c63_cancelProd a r0 N j : ℚ) := by rw [hmul_q]
      _ = (((c18_tail_rat a r0 (N + j)).den : ℚ) / (a (N + j) : ℚ) *
            (c63_cancelProd a r0 N j : ℚ)) * ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ)) := by
          field_simp [hb0, hb1]
      _ = (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) * c53_prodRatio a N j) *
            ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ)) := by rw [ih]
      _ = ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
            (c53_prodRatio a N j * ((a (N + j) : ℚ) ^ 2 / (a (N + j + 1) : ℚ))) := by ring

private lemma c63_cancelProd_ge_two_pow
    (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hinf : ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)) :
    ∀ t : ℕ, ∃ J : ℕ, 2 ^ t ≤ c63_cancelProd a r0 N0 J := by
  intro t
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [pow_zero, c63_cancelProd, Finset.range_zero, Finset.prod_empty, le_refl]
  | succ t ih =>
    obtain ⟨J0, hJ0⟩ := ih
    obtain ⟨k, hJ0k, hk2⟩ := hinf J0
    refine ⟨k + 1, ?_⟩
    have hmono : c63_cancelProd a r0 N0 J0 ≤ c63_cancelProd a r0 N0 k :=
      c63_cancelProd_mono a r0 N0 J0 k hJ0k hN0_pos
    have hsucc : c63_cancelProd a r0 N0 (k + 1) =
        c63_cancelProd a r0 N0 k * c63_cancelStep a r0 (N0 + k) := by
      dsimp only [c63_cancelProd]
      rw [Finset.prod_range_succ]
    rw [hsucc, pow_succ]
    exact Nat.mul_le_mul (le_trans hJ0 hmono) hk2

private lemma c65_neg_dip_le_div_cancelProd
    (a : ℕ → ℕ) (r0 : ℚ) (N J k : ℕ) (hJk : J ≤ k)
    (hpos : ∀ i, 0 < a (N + i))
    (hstep : ∀ i, c18_tail_rat a r0 (N + i + 1) =
      c18_tail_rat a r0 (N + i) - 1 / (a (N + i) : ℚ))
    (hle2 : c18_tail_rat a r0 (N + k + 2) ≤ 2 / (a (N + k + 2) : ℚ))
    (hgap : 2 * a (N + k) * a (N + k + 1) ≤ a (N + k + 2)) :
    ((((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
        ((c18_tail_rat a r0 (N + k)).den : ℤ) : ℤ) : ℚ) ≤
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
        max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
          (c63_cancelProd a r0 N J : ℚ) := by
  set rk := c18_tail_rat a r0 (N + k)
  set bk : ℚ := (a (N + k) : ℚ)
  set bk1 : ℚ := (a (N + k + 1) : ℚ)
  set bk2 : ℚ := (a (N + k + 2) : ℚ)
  have hbk_pos : (0 : ℚ) < bk := Nat.cast_pos.mpr (hpos k)
  have hbk1_pos : (0 : ℚ) < bk1 := Nat.cast_pos.mpr (hpos (k + 1))
  have hbk2_pos : (0 : ℚ) < bk2 := Nat.cast_pos.mpr (hpos (k + 2))
  have hb0_pos : (0 : ℚ) < (a N : ℚ) := Nat.cast_pos.mpr (by simpa using hpos 0)
  have hrk_eq : rk = 1 / bk + 1 / bk1 + c18_tail_rat a r0 (N + k + 2) := by
    have h1 := hstep k
    have h2 := hstep (k + 1)
    have hidx1 : N + (k + 1) = N + k + 1 := by omega
    have hidx2 : N + k + 1 + 1 = N + k + 2 := by omega
    rw [hidx1, hidx2] at h2
    change c18_tail_rat a r0 (N + k + 1) = rk - 1 / bk at h1
    change c18_tail_rat a r0 (N + k + 2) = c18_tail_rat a r0 (N + k + 1) - 1 / bk1 at h2
    linarith
  have hbk_ge1 : (1 : ℚ) ≤ bk := by
    change (1 : ℚ) ≤ (a (N + k) : ℚ)
    exact_mod_cast (hpos k)
  have hrem_le : (bk - 1) * c18_tail_rat a r0 (N + k + 2) - 1 / bk1 ≤ 0 := by
    have hmul : (bk - 1) * c18_tail_rat a r0 (N + k + 2) ≤ (bk - 1) * (2 / bk2) :=
      mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr hbk_ge1)
    have hgap_q : 2 * bk * bk1 ≤ bk2 := by
      change 2 * (a (N + k) : ℚ) * (a (N + k + 1) : ℚ) ≤ (a (N + k + 2) : ℚ)
      exact_mod_cast hgap
    have hfrac : (bk - 1) * (2 / bk2) ≤ 1 / bk1 := by
      rw [mul_div_assoc', div_le_div_iff₀ hbk2_pos hbk1_pos]
      nlinarith
    linarith
  have hnum_eq : (rk.num : ℚ) = rk * (rk.den : ℚ) := by
    have hden_ne : (rk.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rk.den_nz
    have h := rk.num_div_den
    field_simp [hden_ne] at h ⊢
    linarith
  have hden_nonneg : (0 : ℚ) ≤ (rk.den : ℚ) := Nat.cast_nonneg _
  have hmain :
      ((((a (N + k) : ℤ) - 1) * rk.num - (rk.den : ℤ) : ℤ) : ℚ) ≤
        ((rk.den : ℚ) / bk) * (bk ^ 2 / bk1 - 1) := by
    have hcast :
        ((((a (N + k) : ℤ) - 1) * rk.num - (rk.den : ℤ) : ℤ) : ℚ) =
          (rk.den : ℚ) * ((bk - 1) * rk - 1) := by
      push_cast
      rw [hnum_eq]
      ring
    have halg :
        (bk - 1) * rk - 1 =
          (bk ^ 2 / bk1 - 1) / bk +
            ((bk - 1) * c18_tail_rat a r0 (N + k + 2) - 1 / bk1) := by
      rw [hrk_eq]
      field_simp [hbk_pos.ne', hbk1_pos.ne']
      ring
    rw [hcast, halg]
    have hmul_le :
        (rk.den : ℚ) * ((bk - 1) * c18_tail_rat a r0 (N + k + 2) - 1 / bk1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hden_nonneg hrem_le
    nlinarith [show (rk.den : ℚ) * ((bk ^ 2 / bk1 - 1) / bk) =
      ((rk.den : ℚ) / bk) * (bk ^ 2 / bk1 - 1) by ring]
  have hCk_pos : (0 : ℚ) < (c63_cancelProd a r0 N k : ℚ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N k hpos))
  have hCJ_pos : (0 : ℚ) < (c63_cancelProd a r0 N J : ℚ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N J hpos))
  have hC_le : (c63_cancelProd a r0 N J : ℚ) ≤ (c63_cancelProd a r0 N k : ℚ) :=
    Nat.cast_le.mpr (c63_cancelProd_mono a r0 N J k hJk hpos)
  have htrans := c63_y_div_b_mul_cancelProd a r0 N k hpos hstep
  have hyb_eq :
      (rk.den : ℚ) / bk =
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          c53_prodRatio a N k / (c63_cancelProd a r0 N k : ℚ) := by
    rw [eq_div_iff hCk_pos.ne']
    exact htrans
  have hQ_succ : c53_prodRatio a N (k + 1) = c53_prodRatio a N k * (bk ^ 2 / bk1) := by
    simp only [c53_prodRatio, Finset.prod_range_succ, bk, bk1, Nat.add_assoc]
  have hprod_eq :
      ((rk.den : ℚ) / bk) * (bk ^ 2 / bk1 - 1) =
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N k : ℚ) := by
    rw [hyb_eq, hQ_succ]
    ring
  have hK0_nonneg : (0 : ℚ) ≤ ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) hb0_pos.le
  have hstep1 :
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N k : ℚ) ≤
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N k : ℚ) := by
    gcongr
    exact le_max_right _ _
  have hstep2 :
      ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N k : ℚ) ≤
        ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ) *
          max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) /
            (c63_cancelProd a r0 N J : ℚ) := by
    gcongr
  exact le_trans hmain (hprod_eq ▸ le_trans hstep1 hstep2)

private lemma c65_exists_num_eq_one_of_cancel_weighted_window
    (a : ℕ → ℕ) (r0 : ℚ) (N J W : ℕ)
    (hpos : ∀ i, 0 < a (N + i))
    (hstep : ∀ i, c18_tail_rat a r0 (N + i + 1) =
      c18_tail_rat a r0 (N + i) - 1 / (a (N + i) : ℚ))
    (hrpos : ∀ i, 0 < c18_tail_rat a r0 (N + i))
    (hle2 : ∀ i, c18_tail_rat a r0 (N + i) ≤ 2 / (a (N + i) : ℚ))
    (hgap : ∀ i, 2 * a (N + i) * a (N + i + 1) ≤ a (N + i + 2))
    (hbudget :
      2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)) *
        (c53_prodRatio a N J +
          ∑ k ∈ Finset.Ico J (J + W),
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) ≤
        (c63_cancelProd a r0 N J : ℚ) * (W : ℚ)) :
    ∃ k ∈ Finset.Ico J (J + W), (c18_tail_rat a r0 (N + k)).num = 1 := by
  by_contra hno
  have hall : ∀ k ∈ Finset.Ico J (J + W),
      2 ≤ (c18_tail_rat a r0 (N + k)).num.natAbs := by
    intro k hk
    have hne : (c18_tail_rat a r0 (N + k)).num ≠ 1 := fun h1 => hno ⟨k, hk, h1⟩
    have hnp : 0 < (c18_tail_rat a r0 (N + k)).num := Rat.num_pos.mpr (hrpos k)
    omega
  set K0 : ℚ := ((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ)
  set CJ : ℚ := (c63_cancelProd a r0 N J : ℚ)
  have hb0_pos : (0 : ℚ) < (a N : ℚ) := Nat.cast_pos.mpr (by simpa using hpos 0)
  have hK0_nonneg : (0 : ℚ) ≤ K0 := div_nonneg (Nat.cast_nonneg _) hb0_pos.le
  have hCJ_pos : (0 : ℚ) < CJ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N J hpos))
  let f : ℕ → ℚ := fun k => ((c18_tail_rat a r0 (N + k)).num.natAbs : ℚ)
  let g : ℕ → ℚ := fun k =>
    (2 * K0 / CJ) * max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)
  have hdrift : ∀ k ∈ Finset.Ico J (J + W), 1 + f (k + 1) ≤ f k + g k := by
    intro k hk
    have hJk : J ≤ k := (Finset.mem_Ico.mp hk).1
    have hidx : N + (k + 1) = N + k + 1 := by omega
    have hrk1_pos : 0 < c18_tail_rat a r0 (N + k) - 1 / (a (N + k) : ℚ) := by
      rw [← hstep k, ← hidx]
      exact hrpos (k + 1)
    have hint :=
      c61_step_drift_int (c18_tail_rat a r0 (N + k)) (a (N + k))
        (hpos k) (hrpos k) hrk1_pos (hall k hk)
    rw [← hstep k, ← hidx] at hint
    have hneg :
        -(((c18_tail_rat a r0 (N + k)).den : ℤ) -
            ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num) =
          ((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
            ((c18_tail_rat a r0 (N + k)).den : ℤ) := by
      ring
    rw [hneg] at hint
    have hq :
        1 + f (k + 1) ≤
          f k + 2 * max (0 : ℚ)
            ((((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
              ((c18_tail_rat a r0 (N + k)).den : ℤ) : ℤ) : ℚ) := by
      have hcast :
          ((1 + ((c18_tail_rat a r0 (N + (k + 1))).num.natAbs : ℤ) : ℤ) : ℚ) ≤
            ((((c18_tail_rat a r0 (N + k)).num.natAbs : ℤ) +
              2 * max (0 : ℤ) (((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
                ((c18_tail_rat a r0 (N + k)).den : ℤ)) : ℤ) : ℚ) :=
        Int.cast_le.mpr hint
      simpa only [f, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Int.cast_max, Int.cast_zero] using hcast
    have hdip :=
      c65_neg_dip_le_div_cancelProd a r0 N J k hJk hpos hstep
        (by
          have hidx2 : N + k + 2 = N + (k + 2) := by omega
          rw [hidx2]
          exact hle2 (k + 2))
        (hgap k)
    have hnonneg :
        (0 : ℚ) ≤ K0 * max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) / CJ :=
      div_nonneg (mul_nonneg hK0_nonneg (le_max_left _ _)) hCJ_pos.le
    have hmax_le :
        max (0 : ℚ)
          ((((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
            ((c18_tail_rat a r0 (N + k)).den : ℤ) : ℤ) : ℚ) ≤
        K0 * max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) / CJ :=
      max_le hnonneg hdip
    have hmul2 :
        2 * max (0 : ℚ)
          ((((a (N + k) : ℤ) - 1) * (c18_tail_rat a r0 (N + k)).num -
            ((c18_tail_rat a r0 (N + k)).den : ℤ) : ℤ) : ℚ) ≤ g k := by
      have hg_eq : g k = 2 * (K0 * max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) / CJ) := by
        dsimp only [g]
        ring
      rw [hg_eq]
      exact mul_le_mul_of_nonneg_left hmax_le (by norm_num)
    linarith
  have htele := c61_telescope_Ico_drift f g J W hdrift
  have hf_end : (1 : ℚ) ≤ f (J + W) := by
    have hnp : 0 < (c18_tail_rat a r0 (N + (J + W))).num := Rat.num_pos.mpr (hrpos (J + W))
    have h1 : 1 ≤ (c18_tail_rat a r0 (N + (J + W))).num.natAbs := by omega
    dsimp only [f]
    exact_mod_cast h1
  have hf_J : f J ≤ (2 * K0 / CJ) * c53_prodRatio a N J := by
    set rJ := c18_tail_rat a r0 (N + J)
    have hnp : 0 < rJ.num := Rat.num_pos.mpr (hrpos J)
    have hnatAbs : (rJ.num.natAbs : ℚ) = (rJ.num : ℚ) := by
      have h1 : ((rJ.num.natAbs : ℤ) : ℚ) = (rJ.num : ℚ) :=
        congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hnp.le)
      simpa only [Int.cast_natCast] using h1
    have hnum_eq : (rJ.num : ℚ) = rJ * (rJ.den : ℚ) := by
      have hden_ne : (rJ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rJ.den_nz
      have h := rJ.num_div_den
      field_simp [hden_ne] at h ⊢
      linarith
    have hleJ : rJ * (rJ.den : ℚ) ≤ (2 / (a (N + J) : ℚ)) * (rJ.den : ℚ) :=
      mul_le_mul_of_nonneg_right (hle2 J) (Nat.cast_nonneg _)
    have htrans := c63_y_div_b_mul_cancelProd a r0 N J hpos hstep
    have hyb_eq : (rJ.den : ℚ) / (a (N + J) : ℚ) = K0 * c53_prodRatio a N J / CJ := by
      rw [eq_div_iff hCJ_pos.ne']
      exact htrans
    have heq : (2 / (a (N + J) : ℚ)) * (rJ.den : ℚ) = (2 * K0 / CJ) * c53_prodRatio a N J := by
      calc (2 / (a (N + J) : ℚ)) * (rJ.den : ℚ)
          = 2 * ((rJ.den : ℚ) / (a (N + J) : ℚ)) := by ring
        _ = 2 * (K0 * c53_prodRatio a N J / CJ) := by rw [hyb_eq]
        _ = (2 * K0 / CJ) * c53_prodRatio a N J := by ring
    dsimp only [f]
    rw [hnatAbs, hnum_eq]
    exact le_trans hleJ heq.le
  have hsum_g :
      ∑ k ∈ Finset.Ico J (J + W), g k =
        (2 * K0 / CJ) *
          ∑ k ∈ Finset.Ico J (J + W),
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) := by
    dsimp only [g]
    rw [← Finset.mul_sum]
  have hbud_div :
      (2 * K0 / CJ) *
        (c53_prodRatio a N J +
          ∑ k ∈ Finset.Ico J (J + W),
            max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) ≤ (W : ℚ) := by
    have hmul_eq :
        (2 * K0 / CJ) *
          (c53_prodRatio a N J +
            ∑ k ∈ Finset.Ico J (J + W),
              max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)) =
          (2 * K0 *
            (c53_prodRatio a N J +
              ∑ k ∈ Finset.Ico J (J + W),
                max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k))) / CJ := by
      ring
    rw [hmul_eq, div_le_iff₀ hCJ_pos]
    linarith [hbudget]
  linarith

private lemma c66_cancel_weighted_calm_windows_of_linear_pos_var_and_unbdd_cancel
    (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ))
    (hinf : ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)) :
    ∀ M : ℕ, ∃ J W : ℕ, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
      ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ) := by
  intro M
  rcases hlin with ⟨K, hK⟩
  set K0 : ℚ := max K 1
  have hK_le : K ≤ K0 := le_max_left K 1
  have hK0_nonneg : (0 : ℚ) ≤ K0 := le_trans zero_le_one (le_max_right K 1)
  obtain ⟨t, ht⟩ := exists_nat_gt (4 * (M : ℚ) * K0)
  have ht_pow : 4 * (M : ℚ) * K0 ≤ ((2 ^ t : ℕ) : ℚ) := by
    have hltq : (t : ℚ) < ((2 ^ t : ℕ) : ℚ) := Nat.cast_lt.mpr Nat.lt_two_pow_self
    linarith
  obtain ⟨J1, hJ1⟩ := c63_cancelProd_ge_two_pow a r0 N0 hN0_pos hinf t
  set J : ℕ := max M J1
  have hMJ : M ≤ J := le_max_left M J1
  have hC_ge_pow : 2 ^ t ≤ c63_cancelProd a r0 N0 J :=
    le_trans hJ1 (c63_cancelProd_mono a r0 N0 J1 J (le_max_right M J1) hN0_pos)
  have hC_ge_4MK0 : 4 * (M : ℚ) * K0 ≤ (c63_cancelProd a r0 N0 J : ℚ) :=
    le_trans ht_pow (Nat.cast_le.mpr hC_ge_pow)
  have hC_one : (1 : ℚ) ≤ (c63_cancelProd a r0 N0 J : ℚ) := by
    exact_mod_cast c63_cancelProd_pos a r0 N0 J hN0_pos
  obtain ⟨M0, hM0⟩ := exists_nat_gt (4 * (M : ℚ) * c53_prodRatio a N0 J)
  obtain ⟨n, hn_ge, hn_var⟩ := hK (max (2 * J + 1) M0)
  have hn_2J : 2 * J + 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_M0 : M0 ≤ n := le_trans (le_max_right _ _) hn_ge
  set W : ℕ := n - J
  have hW_pos : 0 < W := by omega
  have hn_le_2W : (n : ℚ) ≤ 2 * (W : ℚ) := by
    exact_mod_cast (show n ≤ 2 * W by omega)
  have hW_nonneg : (0 : ℚ) ≤ (W : ℚ) := Nat.cast_nonneg W
  have hW_le_CW : (W : ℚ) ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC_one hW_nonneg
  have hM0_le_n : (M0 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn_M0
  have hfirst : 2 * ((M : ℚ) * c53_prodRatio a N0 J) ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ) := by
    linarith
  have hsub : Finset.Ico J (J + W) ⊆ Finset.range n := by
    intro k hk
    exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega)
  have hsum_le :
      ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)
      ≤ ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left 0 _)
  have hKn_le : K * (n : ℚ) ≤ K0 * (n : ℚ) :=
    mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg n)
  have hK0n_le : K0 * (n : ℚ) ≤ K0 * (2 * (W : ℚ)) :=
    mul_le_mul_of_nonneg_left hn_le_2W hK0_nonneg
  have hwin_le :
      ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)
      ≤ 2 * K0 * (W : ℚ) := by
    linarith
  have hM_nonneg : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hsecond1 :
      2 * ((M : ℚ) * ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
      ≤ (4 * (M : ℚ) * K0) * (W : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hwin_le (show (0 : ℚ) ≤ 2 * (M : ℚ) by linarith)
    linarith
  have hsecond2 : (4 * (M : ℚ) * K0) * (W : ℚ) ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ) :=
    mul_le_mul_of_nonneg_right hC_ge_4MK0 hW_nonneg
  refine ⟨J, W, hMJ, hW_pos, ?_⟩
  linarith

private lemma c66_eventually_unit_cancel_of_not_unbdd
    (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hnot : ¬ ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)) :
    ∀ᶠ k in Filter.atTop, c63_cancelStep a r0 (N0 + k) = 1 := by
  obtain ⟨m, hm⟩ := not_forall.mp hnot
  rw [Filter.eventually_atTop]
  refine ⟨m, fun k hk => ?_⟩
  have hstep : c18_tail_rat a r0 (N0 + k + 1) = c18_tail_rat a r0 (N0 + k) - 1 / (a (N0 + k) : ℚ) := by
    simpa only [Finset.sum_range_one, add_zero] using c18_tail_rat_shift a r0 (N0 + k) 1
  have hge1 : 1 ≤ c63_cancelStep a r0 (N0 + k) :=
    (c63_cancelStep_mul_den a r0 (N0 + k) (hN0_pos k) hstep).2
  have hnot2 : ¬ 2 ≤ c63_cancelStep a r0 (N0 + k) := fun h2 => hm ⟨k, hk, h2⟩
  omega

private lemma c66_target_of_cancel_weighted_calm_windows
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hcalm : ∀ M : ℕ, ∃ J W : ℕ, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
      ≤ (c63_cancelProd a r0 N0 J : ℚ) * (W : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨N1, hN1⟩ := c17_quad_sandwich_of_tendsto_one a ha htend
  set N : ℕ := max N0 N1
  have hN0_le : N0 ≤ N := le_max_left N0 N1
  have hN1_le : N1 ≤ N := le_max_right N0 N1
  have hN_sand : ∀ k, N ≤ k → 8 ≤ a k ∧ 3 * a k ^ 2 ≤ 4 * a (k + 1) ∧ a (k + 1) ≤ 2 * a k ^ 2 :=
    fun k hk => hN1 k (le_trans hN1_le hk)
  have hb8 : ∀ i, 8 ≤ a (N + i) := fun i => (hN_sand (N + i) (by omega)).1
  have hpos : ∀ i, 0 < a (N + i) := fun i => by have := hb8 i; omega
  have hb_low : ∀ i, a (N + i) ^ 2 ≤ 2 * a (N + i + 1) := fun i => by
    have h := (hN_sand (N + i) (by omega)).2.1
    omega
  have hgap : ∀ i, 2 * a (N + i) * a (N + i + 1) ≤ a (N + i + 2) := fun i => by
    have h1 := hN_sand (N + i) (by omega)
    have h2 := hN_sand (N + i + 1) (by omega)
    have hlin : 8 * a (N + i) ≤ 3 * a (N + i + 1) := by nlinarith [h1.1, h1.2.1]
    nlinarith [hlin, h2.2.1]
  have hstep : ∀ i, c18_tail_rat a r0 (N + i + 1) = c18_tail_rat a r0 (N + i) - 1 / (a (N + i) : ℚ) :=
    fun i => by simpa only [Finset.sum_range_one, add_zero] using c18_tail_rat_shift a r0 (N + i) 1
  have hrpos : ∀ i, 0 < c18_tail_rat a r0 (N + i) :=
    fun i => c54_tail_rat_pos a r0 hsum (N + i) (hpos i)
  have hle2 : ∀ i, c18_tail_rat a r0 (N + i) ≤ 2 / (a (N + i) : ℚ) := fun i => by
    have hreal := c53_tail_rat_le_two_div a r0 hsum N i hb8 hb_low
    exact (Rat.cast_le (K := ℝ)).mp (by simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hreal)
  have hinit : (∑' k, (1 : ℝ) / (a (k + N) : ℝ)) = (c18_tail_rat a r0 N : ℝ) := by
    have hs : HasSum (fun k => (1 : ℝ) / (a (k + N) : ℝ)) (c18_tail_rat a r0 N : ℝ) := by
      simpa only [add_comm] using c60_tail_hasSum_shift a r0 hsum N
    exact hs.tsum_eq
  refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N (c18_tail_rat a r0 N) hpos hinit ?_
  refine ⟨1, fun J_req => ?_⟩
  set D : ℕ := N - N0
  set Q0 : ℚ := c53_prodRatio a N0 D
  have hQ0_pos : 0 < Q0 := c53_prodRatio_pos a N0 D hN0_pos
  set C0 : ℚ := (c63_cancelProd a r0 N0 D : ℚ)
  have hC0_pos : 0 < C0 := by
    change (0 : ℚ) < (c63_cancelProd a r0 N0 D : ℚ)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N0 D hN0_pos))
  set K0 : ℚ := 2 * (((c18_tail_rat a r0 N).den : ℚ) / (a N : ℚ))
  obtain ⟨M1, hM1⟩ := exists_nat_gt (K0 * C0 / Q0)
  set M : ℕ := max (D + J_req) M1
  have hM_ge_M1 : (M1 : ℚ) ≤ (M : ℚ) := Nat.cast_le.mpr (le_max_right _ _)
  have hKC_le : K0 * C0 ≤ (M : ℚ) * Q0 :=
    (div_le_iff₀ hQ0_pos).mp (le_trans (le_of_lt hM1) hM_ge_M1)
  obtain ⟨J, W, hMJ, _hW_pos, hwin⟩ := hcalm M
  set J' : ℕ := J - D
  have hDJ' : D + J' = J := by
    have : D + J_req ≤ J := le_trans (le_max_left _ _) hMJ
    omega
  have hJ'_ge : J_req ≤ J' := by
    have : D + J_req ≤ J := le_trans (le_max_left _ _) hMJ
    omega
  set S' : ℚ := c53_prodRatio a N J' +
    ∑ k ∈ Finset.Ico J' (J' + W), max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k)
  have hS'_nonneg : 0 ≤ S' := by
    have hq : 0 < c53_prodRatio a N J' := c53_prodRatio_pos a N J' hpos
    have hs : 0 ≤ ∑ k ∈ Finset.Ico J' (J' + W), max 0 (c53_prodRatio a N (k + 1) - c53_prodRatio a N k) :=
      Finset.sum_nonneg (fun _ _ => le_max_left 0 _)
    linarith
  have hwin_eq : c53_prodRatio a N0 J +
      ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) = Q0 * S' := by
    rw [← hDJ']
    exact c62_prodRatio_window_shift a N0 N J' W hN0_le hN0_pos
  have hC_eq : (c63_cancelProd a r0 N0 J : ℚ) = C0 * (c63_cancelProd a r0 N J' : ℚ) := by
    rw [← hDJ', c63_cancelProd_shift a r0 N0 N J' hN0_le, Nat.cast_mul]
  have hwin' : (M : ℚ) * (Q0 * S') ≤ C0 * (c63_cancelProd a r0 N J' : ℚ) * (W : ℚ) := by
    rw [← hwin_eq, ← hC_eq]
    exact hwin
  have hK0_mul : C0 * (K0 * S') ≤ C0 * ((c63_cancelProd a r0 N J' : ℚ) * (W : ℚ)) := by
    have hmul := mul_le_mul_of_nonneg_right hKC_le hS'_nonneg
    linarith
  have hbudget : K0 * S' ≤ (c63_cancelProd a r0 N J' : ℚ) * (W : ℚ) :=
    le_of_mul_le_mul_left hK0_mul hC0_pos
  obtain ⟨k, hk_mem, hk_num⟩ :=
    c65_exists_num_eq_one_of_cancel_weighted_window a r0 N J' W hpos hstep hrpos hle2 hgap hbudget
  refine ⟨k, le_trans hJ'_ge (Finset.mem_Ico.mp hk_mem).1, ?_⟩
  rw [← c18_tail_rat_shift a r0 N k, hk_num]
  simp only [Nat.cast_one, le_refl]

private lemma c66_target_of_linear_pos_var_and_unbdd_cancel
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ))
    (hinf : ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c66_target_of_cancel_weighted_calm_windows a ha r0 hsum htend N0 hN0_pos
    (c66_cancel_weighted_calm_windows_of_linear_pos_var_and_unbdd_cancel a r0 N0 hN0_pos hlin hinf)

private lemma c66_eventually_sylvester_or_eventually_unit_cancel_of_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ᶠ k in Filter.atTop, c63_cancelStep a r0 (N0 + k) = 1) := by
  by_cases hinf : ∀ m : ℕ, ∃ k, m ≤ k ∧ 2 ≤ c63_cancelStep a r0 (N0 + k)
  · exact Or.inl (c66_target_of_linear_pos_var_and_unbdd_cancel a ha r0 hsum htend N0 hN0_pos hlin hinf)
  · exact Or.inr (c66_eventually_unit_cancel_of_not_unbdd a r0 N0 hN0_pos hinf)

private lemma c66_coprime_den_of_unit_cancelStep
    (a : ℕ → ℕ) (r0 : ℚ) (m : ℕ) (hm : 0 < a m)
    (hstep : c18_tail_rat a r0 (m + 1) = c18_tail_rat a r0 m - 1 / (a m : ℚ))
    (hc : c63_cancelStep a r0 m = 1) :
    (c18_tail_rat a r0 (m + 1)).den = (c18_tail_rat a r0 m).den * a m ∧
    Nat.Coprime (c18_tail_rat a r0 m).den (a m) := by
  have hmul := (c63_cancelStep_mul_den a r0 m hm hstep).1
  rw [hc, mul_one] at hmul
  refine ⟨hmul, ?_⟩
  set q : ℚ := c18_tail_rat a r0 m
  set q' : ℚ := c18_tail_rat a r0 (m + 1)
  have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb_ne : (a m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hq'_den : (q'.den : ℚ) = (q.den : ℚ) * (a m : ℚ) := by
    exact_mod_cast hmul
  have hq_num : q * (q.den : ℚ) = (q.num : ℚ) := by
    calc
      q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den q]
      _ = (q.num : ℚ) := div_mul_cancel₀ _ hq_den
  have hq'_num_eq : q' * (q'.den : ℚ) = (q'.num : ℚ) := by
    calc
      q' * (q'.den : ℚ) = ((q'.num : ℚ) / (q'.den : ℚ)) * (q'.den : ℚ) := by rw [Rat.num_div_den q']
      _ = (q'.num : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q'.den_nz)
  have hq'_num_q : (q'.num : ℚ) = ((q.num * (a m : ℤ) - (q.den : ℤ) : ℤ) : ℚ) := by
    calc
      (q'.num : ℚ) = q' * (q'.den : ℚ) := hq'_num_eq.symm
      _ = (q - 1 / (a m : ℚ)) * ((q.den : ℚ) * (a m : ℚ)) := congrArg₂ (· * ·) hstep hq'_den
      _ = (q * (q.den : ℚ)) * (a m : ℚ) - (q.den : ℚ) * ((1 / (a m : ℚ)) * (a m : ℚ)) := by ring
      _ = (q.num : ℚ) * (a m : ℚ) - (q.den : ℚ) := by rw [hq_num, one_div_mul_cancel hb_ne, mul_one]
      _ = ((q.num * (a m : ℤ) - (q.den : ℤ) : ℤ) : ℚ) := by push_cast; ring
  have hq'_num : q'.num = q.num * (a m : ℤ) - (q.den : ℤ) := Int.cast_injective hq'_num_q
  set d : ℕ := Nat.gcd q.den (a m)
  have hd_q : d ∣ q.den := Nat.gcd_dvd_left q.den (a m)
  have hd_b : d ∣ a m := Nat.gcd_dvd_right q.den (a m)
  have hd_num_int : (d : ℤ) ∣ q'.num := by
    rw [hq'_num]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd_b) q.num)
      (Int.natCast_dvd_natCast.mpr hd_q)
  have hd_num : d ∣ q'.num.natAbs := Int.natCast_dvd.mp hd_num_int
  have hd_den : d ∣ q'.den := by
    rw [hmul]
    exact dvd_mul_of_dvd_left hd_q (a m)
  have hd_gcd : d ∣ Nat.gcd q'.num.natAbs q'.den := Nat.dvd_gcd hd_num hd_den
  have hred : Nat.gcd q'.num.natAbs q'.den = 1 := q'.reduced
  rw [hred] at hd_gcd
  exact Nat.dvd_one.mp hd_gcd

private lemma c66_eventually_pairwise_coprime_of_eventually_unit_cancel
    (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hunit : ∀ᶠ k in Filter.atTop, c63_cancelStep a r0 (N0 + k) = 1) :
    ∃ M : ℕ, ∀ j k : ℕ, M ≤ j → j < k → Nat.Coprime (a (N0 + j)) (a (N0 + k)) := by
  rw [Filter.eventually_atTop] at hunit
  obtain ⟨M, hM⟩ := hunit
  have hstep_all : ∀ k, c18_tail_rat a r0 (N0 + k + 1) = c18_tail_rat a r0 (N0 + k) - 1 / (a (N0 + k) : ℚ) :=
    fun k => by simpa only [Finset.sum_range_one, add_zero] using c18_tail_rat_shift a r0 (N0 + k) 1
  have hprops : ∀ k, M ≤ k →
      (c18_tail_rat a r0 (N0 + k + 1)).den = (c18_tail_rat a r0 (N0 + k)).den * a (N0 + k) ∧
      Nat.Coprime (c18_tail_rat a r0 (N0 + k)).den (a (N0 + k)) :=
    fun k hk => c66_coprime_den_of_unit_cancelStep a r0 (N0 + k) (hN0_pos k) (hstep_all k) (hM k hk)
  refine ⟨M, fun j k hMj hjk => ?_⟩
  have hdvd_aux : ∀ t : ℕ, a (N0 + j) ∣ (c18_tail_rat a r0 (N0 + (j + 1 + t))).den := by
    intro t
    induction t with
    | zero =>
      have hidx : N0 + (j + 1 + 0) = N0 + j + 1 := by omega
      rw [hidx, (hprops j hMj).1]
      exact dvd_mul_left (a (N0 + j)) _
    | succ t ih =>
      have hge : M ≤ j + 1 + t := by omega
      have hnext := (hprops (j + 1 + t) hge).1
      have hidx : N0 + (j + 1 + (t + 1)) = N0 + (j + 1 + t) + 1 := by omega
      rw [hidx, hnext]
      exact dvd_mul_of_dvd_left ih (a (N0 + (j + 1 + t)))
  have hdvd : a (N0 + j) ∣ (c18_tail_rat a r0 (N0 + k)).den := by
    have hk_eq : k = j + 1 + (k - (j + 1)) := by omega
    rw [hk_eq]
    exact hdvd_aux (k - (j + 1))
  have hcop : Nat.Coprime (c18_tail_rat a r0 (N0 + k)).den (a (N0 + k)) :=
    (hprops k (le_trans hMj (le_of_lt hjk))).2
  exact hcop.coprime_dvd_left hdvd

private lemma c66_eventually_sylvester_or_eventually_pairwise_coprime_of_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∃ M : ℕ, ∀ j k : ℕ, M ≤ j → j < k → Nat.Coprime (a (N0 + j)) (a (N0 + k))) := by
  rcases c66_eventually_sylvester_or_eventually_unit_cancel_of_linear_pos_var
      a ha r0 hsum htend N0 hN0_pos hlin with hsyl | hunit
  · exact Or.inl hsyl
  · exact Or.inr (c66_eventually_pairwise_coprime_of_eventually_unit_cancel a r0 N0 hN0_pos hunit)

lemma c66_eventually_sylvester_or_eventually_pairwise_coprime_of_summable_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∃ M : ℕ, ∀ j k : ℕ, M ≤ j → j < k → Nat.Coprime (a (N0 + j)) (a (N0 + k))) :=
  c66_eventually_sylvester_or_eventually_pairwise_coprime_of_linear_pos_var a ha
    (∑' n, (1 : ℚ) / (a n : ℚ)) (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos hlin

def c67_prefixLcm (a : ℕ → ℕ) (N0 : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (c67_prefixLcm a N0 k) (a (N0 + k))

def c67_lcmOverlap (a : ℕ → ℕ) (N0 n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k))

private lemma c67_lcmOverlap_pos (a : ℕ → ℕ) (N0 n : ℕ) (hpos : ∀ j, 0 < a (N0 + j)) :
    0 < c67_lcmOverlap a N0 n :=
  Finset.prod_pos fun k _ => Nat.gcd_pos_of_pos_right _ (hpos k)

private lemma c67_dvd_prefixLcm (a : ℕ → ℕ) (N0 : ℕ) :
    ∀ {n i : ℕ}, i < n → a (N0 + i) ∣ c67_prefixLcm a N0 n
  | 0, _, hi => by omega
  | k + 1, i, hi => by
      simp only [c67_prefixLcm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact dvd_trans (c67_dvd_prefixLcm a N0 hlt) (Nat.dvd_lcm_left _ _)
      · exact Nat.dvd_lcm_right _ _

private lemma c67_prefixLcm_mul_lcmOverlap (a : ℕ → ℕ) (N0 : ℕ) :
    ∀ n : ℕ, c67_prefixLcm a N0 n * c67_lcmOverlap a N0 n = ∏ k ∈ Finset.range n, a (N0 + k)
  | 0 => by simp only [c67_prefixLcm, c67_lcmOverlap, Finset.range_zero, Finset.prod_empty, mul_one]
  | k + 1 => by
      have ih := c67_prefixLcm_mul_lcmOverlap a N0 k
      calc
        c67_prefixLcm a N0 (k + 1) * c67_lcmOverlap a N0 (k + 1)
            = (Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) *
                Nat.lcm (c67_prefixLcm a N0 k) (a (N0 + k))) * c67_lcmOverlap a N0 k := by
              simp only [c67_prefixLcm, c67_lcmOverlap, Finset.prod_range_succ]
              ring
        _ = (c67_prefixLcm a N0 k * c67_lcmOverlap a N0 k) * a (N0 + k) := by
              rw [Nat.gcd_mul_lcm]
              ring
        _ = ∏ j ∈ Finset.range (k + 1), a (N0 + j) := by
              rw [ih, Finset.prod_range_succ]

private lemma c67_tail_den_dvd_mul_prefixLcm (a : ℕ → ℕ) (r0 : ℚ) (N0 n : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    (c18_tail_rat a r0 (N0 + n)).den ∣
      (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 n := by
  set r := c18_tail_rat a r0 N0
  set rn := c18_tail_rat a r0 (N0 + n)
  set L := c67_prefixLcm a N0 n
  set S : ℕ := ∑ i ∈ Finset.range n, L / a (N0 + i)
  have hsum_mul :
      (∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ)) * (L : ℚ) = (S : ℚ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hda : a (N0 + i) ∣ L := c67_dvd_prefixLcm a N0 hi'
    have ha_ne : (a (N0 + i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos i))
    have hL : ((L / a (N0 + i) : ℕ) : ℚ) * (a (N0 + i) : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hda
    field_simp [ha_ne]
    linarith
  have hrn_eq :
      rn * ((r.den * L : ℕ) : ℚ) =
        ((r.num * (L : ℤ) - ((r.den * S : ℕ) : ℤ) : ℤ) : ℚ) := by
    have hshift : rn = r - ∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ) :=
      c18_tail_rat_shift a r0 N0 n
    have hr_den : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    rw [hshift, sub_mul, Nat.cast_mul, ← mul_assoc, hr_den]
    have h2 :
        (∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ)) * ((r.den : ℚ) * (L : ℚ)) =
          (r.den : ℚ) * (S : ℚ) := by
      calc
        (∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ)) * ((r.den : ℚ) * (L : ℚ))
            = (r.den : ℚ) * ((∑ i ∈ Finset.range n, (1 : ℚ) / (a (N0 + i) : ℚ)) * (L : ℚ)) := by ring
        _ = (r.den : ℚ) * (S : ℚ) := by rw [hsum_mul]
    rw [h2]
    push_cast
    ring
  set M : ℤ := r.num * (L : ℤ) - ((r.den * S : ℕ) : ℤ)
  have hZ : rn.num * ((r.den * L : ℕ) : ℤ) = M * (rn.den : ℤ) := by
    have hQ : ((rn.num * ((r.den * L : ℕ) : ℤ) : ℤ) : ℚ) = ((M * (rn.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      calc
        (rn.num : ℚ) * ((r.den : ℚ) * (L : ℚ))
            = (rn * (rn.den : ℚ)) * ((r.den * L : ℕ) : ℚ) := by
              rw [Rat.mul_den_eq_num, Nat.cast_mul]
        _ = (rn * ((r.den * L : ℕ) : ℚ)) * (rn.den : ℚ) := by ring
        _ = (M : ℚ) * (rn.den : ℚ) := by rw [hrn_eq]
    exact Int.cast_injective hQ
  have hN : rn.num.natAbs * (r.den * L) = M.natAbs * rn.den := by
    have := congrArg Int.natAbs hZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvd : rn.den ∣ rn.num.natAbs * (r.den * L) := ⟨M.natAbs, by rw [hN, mul_comm]⟩
  exact rn.reduced.symm.dvd_of_dvd_mul_left hdvd

private lemma c67_lcmOverlap_ge_two_pow_collisions (a : ℕ → ℕ) (N0 n : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    2 ^ ((Finset.range n).filter (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card ≤
      c67_lcmOverlap a N0 n := by
  set P : ℕ → Prop := fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k))
  set S := (Finset.range n).filter P
  have h1 : 2 ^ S.card ≤ ∏ k ∈ S, Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun k hk => ?_
    rcases (Finset.mem_filter.mp hk).2 with ⟨i, hik, hncop⟩
    have hg_pos : 0 < Nat.gcd (a (N0 + i)) (a (N0 + k)) := Nat.gcd_pos_of_pos_left _ (hpos i)
    have hg_ne1 : Nat.gcd (a (N0 + i)) (a (N0 + k)) ≠ 1 := hncop
    have hg_ge2 : 2 ≤ Nat.gcd (a (N0 + i)) (a (N0 + k)) := by omega
    have hg_dvd : Nat.gcd (a (N0 + i)) (a (N0 + k)) ∣ Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (c67_dvd_prefixLcm a N0 hik)) (Nat.gcd_dvd_right _ _)
    have hgk_pos : 0 < Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) :=
      Nat.gcd_pos_of_pos_right _ (hpos k)
    exact le_trans hg_ge2 (Nat.le_of_dvd hgk_pos hg_dvd)
  have h2 :
      (∏ k ∈ S, Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k))) ≤
        ∏ k ∈ Finset.range n, Nat.gcd (c67_prefixLcm a N0 k) (a (N0 + k)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) P]
    refine Nat.le_mul_of_pos_right _ ?_
    exact Finset.prod_pos fun k _ => Nat.gcd_pos_of_pos_right _ (hpos k)
  exact le_trans h1 h2

private lemma c67_den_mul_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    ∀ n : ℕ,
      (c18_tail_rat a r0 (N0 + n)).den * c63_cancelProd a r0 N0 n =
        (c18_tail_rat a r0 N0).den * ∏ k ∈ Finset.range n, a (N0 + k)
  | 0 => by
      simp only [add_zero, c63_cancelProd, Finset.range_zero, Finset.prod_empty, mul_one]
  | k + 1 => by
      have ih := c67_den_mul_cancelProd a r0 N0 hpos k
      have hstep : c18_tail_rat a r0 (N0 + k + 1) =
          c18_tail_rat a r0 (N0 + k) - 1 / (a (N0 + k) : ℚ) := by
        have h := c18_tail_rat_shift a r0 (N0 + k) 1
        simpa only [Finset.sum_range_one, add_zero] using h
      have hstep_den := (c63_cancelStep_mul_den a r0 (N0 + k) (hpos k) hstep).1
      have hprod : c63_cancelProd a r0 N0 (k + 1) =
          c63_cancelProd a r0 N0 k * c63_cancelStep a r0 (N0 + k) := by
        simp only [c63_cancelProd, Finset.prod_range_succ]
      rw [show N0 + (k + 1) = N0 + k + 1 by omega, hprod]
      calc
        (c18_tail_rat a r0 (N0 + k + 1)).den *
            (c63_cancelProd a r0 N0 k * c63_cancelStep a r0 (N0 + k))
            = ((c18_tail_rat a r0 (N0 + k + 1)).den * c63_cancelStep a r0 (N0 + k)) *
                c63_cancelProd a r0 N0 k := by ring
        _ = ((c18_tail_rat a r0 (N0 + k)).den * a (N0 + k)) * c63_cancelProd a r0 N0 k := by
              rw [hstep_den]
        _ = ((c18_tail_rat a r0 (N0 + k)).den * c63_cancelProd a r0 N0 k) * a (N0 + k) := by ring
        _ = ((c18_tail_rat a r0 N0).den * ∏ j ∈ Finset.range k, a (N0 + j)) * a (N0 + k) := by
              rw [ih]
        _ = (c18_tail_rat a r0 N0).den * ∏ j ∈ Finset.range (k + 1), a (N0 + j) := by
              rw [Finset.prod_range_succ]; ring

private lemma c67_lcmOverlap_dvd_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N0 n : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    c67_lcmOverlap a N0 n ∣ c63_cancelProd a r0 N0 n := by
  rcases c67_tail_den_dvd_mul_prefixLcm a r0 N0 n hpos with ⟨d, hd⟩
  have h1 := c67_den_mul_cancelProd a r0 N0 hpos n
  have h2 := c67_prefixLcm_mul_lcmOverlap a N0 n
  have hden_pos : 0 < (c18_tail_rat a r0 (N0 + n)).den := (c18_tail_rat a r0 (N0 + n)).pos
  have hmul :
      (c18_tail_rat a r0 (N0 + n)).den * c63_cancelProd a r0 N0 n =
        (c18_tail_rat a r0 (N0 + n)).den * (d * c67_lcmOverlap a N0 n) := by
    calc
      (c18_tail_rat a r0 (N0 + n)).den * c63_cancelProd a r0 N0 n
          = (c18_tail_rat a r0 N0).den * ∏ k ∈ Finset.range n, a (N0 + k) := h1
      _ = (c18_tail_rat a r0 N0).den * (c67_prefixLcm a N0 n * c67_lcmOverlap a N0 n) := by rw [h2]
      _ = ((c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 n) * c67_lcmOverlap a N0 n := by ring
      _ = ((c18_tail_rat a r0 (N0 + n)).den * d) * c67_lcmOverlap a N0 n := by rw [hd]
      _ = (c18_tail_rat a r0 (N0 + n)).den * (d * c67_lcmOverlap a N0 n) := by ring
  have hcancel : c63_cancelProd a r0 N0 n = d * c67_lcmOverlap a N0 n :=
    Nat.eq_of_mul_eq_mul_left hden_pos hmul
  exact ⟨d, by rw [hcancel, mul_comm]⟩

private lemma c67_lcmOverlap_le_cancelProd (a : ℕ → ℕ) (r0 : ℚ) (N0 n : ℕ)
    (hpos : ∀ j, 0 < a (N0 + j)) :
    c67_lcmOverlap a N0 n ≤ c63_cancelProd a r0 N0 n :=
  Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one (c63_cancelProd_pos a r0 N0 n hpos))
    (c67_lcmOverlap_dvd_cancelProd a r0 N0 n hpos)

private lemma c67_target_of_lcm_overlap_calm_windows
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hcalm : ∀ M : ℕ, ∃ J W : ℕ, M ≤ J ∧ 0 < W ∧
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + W), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (c67_lcmOverlap a N0 J : ℚ) * (W : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine c66_target_of_cancel_weighted_calm_windows a ha r0 hsum htend N0 hN0_pos fun M => ?_
  rcases hcalm M with ⟨J, W, hMJ, hW, hle⟩
  refine ⟨J, W, hMJ, hW, le_trans hle ?_⟩
  have hGC : (c67_lcmOverlap a N0 J : ℚ) ≤ (c63_cancelProd a r0 N0 J : ℚ) := by
    exact_mod_cast c67_lcmOverlap_le_cancelProd a r0 N0 J hN0_pos
  exact mul_le_mul_of_nonneg_right hGC (Nat.cast_nonneg W)

private lemma c67_target_of_sub_lcm_overlap_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hsub : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine c67_target_of_lcm_overlap_calm_windows a ha r0 hsum htend N0 hN0_pos fun M => ?_
  rcases hsub (2 * M + 2) with ⟨J, hMJ', hJpos, hsubJ⟩
  refine ⟨J, J, by omega, hJpos, ?_⟩
  have hQ := c62_le_one_add_sum_pos_var (c53_prodRatio a N0) (c62_prodRatio_zero a N0) J
  have hsplit :
      (∑ k ∈ Finset.range J, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) +
        (∑ k ∈ Finset.Ico J (J + J), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) =
      ∑ k ∈ Finset.range (2 * J), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) := by
    rw [Finset.sum_range_add_sum_Ico _ (Nat.le_add_right J J), ← two_mul]
  have hG1 : (1 : ℚ) ≤ (c67_lcmOverlap a N0 J : ℚ) := by
    have := c67_lcmOverlap_pos a N0 J hN0_pos
    exact_mod_cast this
  have h2MJ : 2 * (M : ℚ) ≤ (J : ℚ) := by
    have : 2 * M ≤ J := by omega
    exact_mod_cast this
  have h2M_GJ : 2 * (M : ℚ) ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ) := by
    have hJ0 : (0 : ℚ) ≤ (J : ℚ) := Nat.cast_nonneg J
    nlinarith
  have hM'_cast : 2 * (M : ℚ) ≤ ((2 * M + 2 : ℕ) : ℚ) := by
    push_cast
    linarith
  have hV_nonneg : 0 ≤ ∑ k ∈ Finset.range (2 * J),
      max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  have h2M_V :
      2 * (M : ℚ) * (∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ) :=
    le_trans (mul_le_mul_of_nonneg_right hM'_cast hV_nonneg) hsubJ
  have hM_nonneg : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hcomb :
      (M : ℚ) * (c53_prodRatio a N0 J +
        ∑ k ∈ Finset.Ico J (J + J), max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (M : ℚ) * (1 + ∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) :=
    mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
  linarith

private lemma c67_target_of_poly_pos_var_and_superpoly_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 d : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hpoly : ∃ A : ℚ, ∀ᶠ n in Filter.atTop,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        A * (n : ℚ) ^ d)
    (hsuper : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (J : ℚ) ^ d ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases hpoly with ⟨A, hEv⟩
  rcases Filter.eventually_atTop.mp hEv with ⟨N1, hN1⟩
  rcases exists_nat_ge (max A 0 * (2 : ℚ) ^ d) with ⟨K, hK⟩
  refine c67_target_of_sub_lcm_overlap_pos_var a ha r0 hsum htend N0 hN0_pos fun M => ?_
  set M' : ℕ := max (max M N1) (M * K + 1)
  rcases hsuper M' with ⟨J, hMJ', hJpos, hJsup⟩
  refine ⟨J, by omega, hJpos, ?_⟩
  have h2J : N1 ≤ 2 * J := by omega
  have hV := hN1 (2 * J) h2J
  have hA2 : A * (2 : ℚ) ^ d ≤ (K : ℚ) := by
    have h2pos : (0 : ℚ) ≤ (2 : ℚ) ^ d := by positivity
    exact le_trans (mul_le_mul_of_nonneg_right (le_max_left A 0) h2pos) hK
  have hJd_nonneg : (0 : ℚ) ≤ (J : ℚ) ^ d := by positivity
  have hV_le :
      (∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)) ≤
      (K : ℚ) * (J : ℚ) ^ d := by
    calc
      (∑ k ∈ Finset.range (2 * J),
          max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
          ≤ A * ((2 * J : ℕ) : ℚ) ^ d := hV
      _ = (A * (2 : ℚ) ^ d) * (J : ℚ) ^ d := by push_cast; ring
      _ ≤ (K : ℚ) * (J : ℚ) ^ d := mul_le_mul_of_nonneg_right hA2 hJd_nonneg
  have hMK : (M : ℚ) * (K : ℚ) ≤ (M' : ℚ) := by
    have : M * K ≤ M' := by omega
    exact_mod_cast this
  calc
    (M : ℚ) * (∑ k ∈ Finset.range (2 * J),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k))
        ≤ (M : ℚ) * ((K : ℚ) * (J : ℚ) ^ d) :=
          mul_le_mul_of_nonneg_left hV_le (Nat.cast_nonneg M)
    _ = ((M : ℚ) * (K : ℚ)) * (J : ℚ) ^ d := by ring
    _ ≤ (M' : ℚ) * (J : ℚ) ^ d := mul_le_mul_of_nonneg_right hMK hJd_nonneg
    _ ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ) := hJsup

private lemma c67_target_of_summable_poly_pos_var_and_superpoly_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 d : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hpoly : ∃ A : ℚ, ∀ᶠ n in Filter.atTop,
      ∑ k ∈ Finset.range n, max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        A * (n : ℚ) ^ d)
    (hsuper : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (J : ℚ) ^ d ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c67_target_of_poly_pos_var_and_superpoly_lcm_overlap a ha (∑' n, (1 : ℚ) / (a n : ℚ))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 d hN0_pos hpoly hsuper

def c67_fallingProd (c n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range c, (n - j)

private lemma c67_fallingProd_pos (c n : ℕ) (hcn : c ≤ n) : 0 < c67_fallingProd c n :=
  Finset.prod_pos fun j hj => by
    have hjc : j < c := Finset.mem_range.mp hj
    omega

private lemma c67_fallingProd_mono (c n : ℕ) : c67_fallingProd c n ≤ c67_fallingProd c (n + 1) := by
  refine Finset.prod_le_prod fun j _ => ?_
  omega

private lemma c67_fallingProd_le_pow (c n : ℕ) : c67_fallingProd c n ≤ n ^ c := by
  calc
    c67_fallingProd c n ≤ ∏ _j ∈ Finset.range c, n :=
      Finset.prod_le_prod fun j _ => Nat.sub_le n j
    _ = n ^ c := by simp only [Finset.prod_const, Finset.card_range]

private lemma c67_fallingProd_step (c k : ℕ) :
    (k + 1) * c67_fallingProd c k = (k + 1 - c) * c67_fallingProd c (k + 1) := by
  cases c with
  | zero =>
      simp only [c67_fallingProd, Finset.range_zero, Finset.prod_empty, Nat.sub_zero]
  | succ m =>
      have h1 : c67_fallingProd (m + 1) k = c67_fallingProd m k * (k - m) := by
        simp only [c67_fallingProd, Finset.prod_range_succ]
      have h2 : c67_fallingProd (m + 1) (k + 1) = c67_fallingProd m k * (k + 1) := by
        simp only [c67_fallingProd, Finset.prod_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [h1, h2, Nat.succ_sub_succ_eq_sub]
      ring

private lemma c68_pow_one_add_inv_lt_three_halves (D : ℕ) (hD : 1 ≤ D) :
    (1 + 1 / (3 * (D : ℚ))) ^ D < 3 / 2 := by
  have hD_pos : (0 : ℚ) < D := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hden_pos : (0 : ℚ) < 3 * (D : ℚ) + 1 := by linarith
  have hinv : (1 + 1 / (3 * (D : ℚ))) * (1 + (-(1 / (3 * (D : ℚ) + 1)))) = 1 := by
    field_simp
    ring
  have hx : (-2 : ℚ) ≤ -(1 / (3 * (D : ℚ) + 1)) := by
    have h1 : (1 : ℚ) ≤ 3 * (D : ℚ) + 1 := by linarith
    have h2 : 1 / (3 * (D : ℚ) + 1) ≤ 1 := (div_le_one hden_pos).mpr h1
    linarith
  have hbern : 1 + (D : ℚ) * (-(1 / (3 * (D : ℚ) + 1))) ≤
      (1 + (-(1 / (3 * (D : ℚ) + 1)))) ^ D :=
    one_add_mul_le_pow hx D
  have hgt : (2 : ℚ) / 3 < 1 + (D : ℚ) * (-(1 / (3 * (D : ℚ) + 1))) := by
    have h3 : (2 : ℚ) / 3 * (3 * (D : ℚ) + 1) < (2 * (D : ℚ) + 1) := by linarith
    have h4 : 1 + (D : ℚ) * (-(1 / (3 * (D : ℚ) + 1))) =
        (2 * (D : ℚ) + 1) / (3 * (D : ℚ) + 1) := by
      field_simp
      ring
    rw [h4, lt_div_iff₀ hden_pos]
    exact h3
  have hpow_gt : (2 : ℚ) / 3 < (1 + (-(1 / (3 * (D : ℚ) + 1)))) ^ D := lt_of_lt_of_le hgt hbern
  have hmul : (1 + 1 / (3 * (D : ℚ))) ^ D * (1 + (-(1 / (3 * (D : ℚ) + 1)))) ^ D = 1 := by
    rw [← mul_pow, hinv, one_pow]
  have hpos : (0 : ℚ) < (1 + 1 / (3 * (D : ℚ))) ^ D := by positivity
  nlinarith

private lemma c68_fallingProd_diff_rat (c k : ℕ) (hck : c ≤ k) :
    (c : ℚ) * (c67_fallingProd c k : ℚ) =
      ((k : ℚ) + 1 - (c : ℚ)) *
        ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ)) := by
  have hstep : ((k + 1 : ℕ) : ℚ) * (c67_fallingProd c k : ℚ) =
      ((k + 1 - c : ℕ) : ℚ) * (c67_fallingProd c (k + 1) : ℚ) := by
    exact_mod_cast c67_fallingProd_step c k
  have hsub : ((k + 1 - c : ℕ) : ℚ) = (k : ℚ) + 1 - (c : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsub] at hstep
  push_cast at hstep
  linarith

private lemma c68_prodRatio_succ (a : ℕ → ℕ) (N0 k : ℕ) :
    c53_prodRatio a N0 (k + 1) =
      c53_prodRatio a N0 k * ((a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ)) := by
  unfold c53_prodRatio
  rw [Finset.prod_range_succ]

private lemma c68_poly_pos_var_of_multi_harmonic_rate
    (a : ℕ → ℕ) (N0 c K0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hrate : ∀ k ≥ K0, (k + 1 - c) * a (N0 + k) ^ 2 ≤ (k + 1) * a (N0 + k + 1)) :
    ∃ A : ℚ, ∀ᶠ n in Filter.atTop,
      ∑ k ∈ Finset.range n,
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤ A * (n : ℚ) ^ c := by
  set K1 : ℕ := max K0 c
  have hK0 : K0 ≤ K1 := le_max_left K0 c
  have hcK1 : c ≤ K1 := le_max_right K0 c
  have hPK1_pos : (0 : ℚ) < (c67_fallingProd c K1 : ℚ) := by
    exact_mod_cast c67_fallingProd_pos c K1 hcK1
  set M : ℚ := c53_prodRatio a N0 K1 / (c67_fallingProd c K1 : ℚ)
  have hQK1_pos : 0 < c53_prodRatio a N0 K1 := c53_prodRatio_pos a N0 K1 hN0_pos
  have hM_nonneg : 0 ≤ M := le_of_lt (div_pos hQK1_pos hPK1_pos)
  have hstep_ineq : ∀ k ≥ K1,
      ((k + 1 - c : ℕ) : ℚ) * c53_prodRatio a N0 (k + 1) ≤
        ((k + 1 : ℕ) : ℚ) * c53_prodRatio a N0 k := by
    intro k hk
    have ha_pos : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by
      have := hN0_pos (k + 1)
      rw [← add_assoc] at this
      exact_mod_cast this
    have hQk_pos : 0 < c53_prodRatio a N0 k := c53_prodRatio_pos a N0 k hN0_pos
    have hrq : ((k + 1 - c : ℕ) : ℚ) * (a (N0 + k) : ℚ) ^ 2 ≤
        ((k + 1 : ℕ) : ℚ) * (a (N0 + k + 1) : ℚ) := by
      exact_mod_cast hrate k (le_trans hK0 hk)
    rw [c68_prodRatio_succ]
    have hmul : ((k + 1 - c : ℕ) : ℚ) *
        (c53_prodRatio a N0 k * ((a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ))) =
        (((k + 1 - c : ℕ) : ℚ) * (a (N0 + k) : ℚ) ^ 2) *
          (c53_prodRatio a N0 k / (a (N0 + k + 1) : ℚ)) := by ring
    rw [hmul]
    calc
      (((k + 1 - c : ℕ) : ℚ) * (a (N0 + k) : ℚ) ^ 2) *
          (c53_prodRatio a N0 k / (a (N0 + k + 1) : ℚ))
        ≤ (((k + 1 : ℕ) : ℚ) * (a (N0 + k + 1) : ℚ)) *
            (c53_prodRatio a N0 k / (a (N0 + k + 1) : ℚ)) := by
          exact mul_le_mul_of_nonneg_right hrq (le_of_lt (div_pos hQk_pos ha_pos))
      _ = ((k + 1 : ℕ) : ℚ) * c53_prodRatio a N0 k := by
          field_simp [ne_of_gt ha_pos]
  have hQ_le : ∀ m : ℕ,
      c53_prodRatio a N0 (K1 + m) ≤ M * (c67_fallingProd c (K1 + m) : ℚ) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, M]
      rw [div_mul_cancel₀ _ (ne_of_gt hPK1_pos)]
    | succ m ih =>
      have hk1 : K1 ≤ K1 + m := Nat.le_add_right K1 m
      have hsub_pos : (0 : ℚ) < ((K1 + m + 1 - c : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < K1 + m + 1 - c)
      have hst := hstep_ineq (K1 + m) hk1
      have hfstep : ((K1 + m + 1 : ℕ) : ℚ) * (c67_fallingProd c (K1 + m) : ℚ) =
          ((K1 + m + 1 - c : ℕ) : ℚ) * (c67_fallingProd c (K1 + m + 1) : ℚ) := by
        exact_mod_cast c67_fallingProd_step c (K1 + m)
      have h1 : ((K1 + m + 1 - c : ℕ) : ℚ) * c53_prodRatio a N0 (K1 + m + 1) ≤
          ((K1 + m + 1 - c : ℕ) : ℚ) * (M * (c67_fallingProd c (K1 + m + 1) : ℚ)) := by
        calc
          ((K1 + m + 1 - c : ℕ) : ℚ) * c53_prodRatio a N0 (K1 + m + 1)
            ≤ ((K1 + m + 1 : ℕ) : ℚ) * c53_prodRatio a N0 (K1 + m) := hst
          _ ≤ ((K1 + m + 1 : ℕ) : ℚ) * (M * (c67_fallingProd c (K1 + m) : ℚ)) := by
            exact mul_le_mul_of_nonneg_left ih (by positivity)
          _ = M * (((K1 + m + 1 : ℕ) : ℚ) * (c67_fallingProd c (K1 + m) : ℚ)) := by ring
          _ = M * (((K1 + m + 1 - c : ℕ) : ℚ) * (c67_fallingProd c (K1 + m + 1) : ℚ)) := by
            rw [hfstep]
          _ = ((K1 + m + 1 - c : ℕ) : ℚ) * (M * (c67_fallingProd c (K1 + m + 1) : ℚ)) := by ring
      have h2 := le_of_mul_le_mul_left h1 hsub_pos
      simpa only [← add_assoc] using h2
  have hstep_max : ∀ k ≥ K1,
      max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        M * ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ)) := by
    intro k hk
    have hck : c ≤ k := le_trans hcK1 hk
    have hmono : (c67_fallingProd c k : ℚ) ≤ (c67_fallingProd c (k + 1) : ℚ) := by
      exact_mod_cast c67_fallingProd_mono c k
    refine max_le (mul_nonneg hM_nonneg (sub_nonneg.mpr hmono)) ?_
    have hsub_eq : ((k + 1 - c : ℕ) : ℚ) = (k : ℚ) + 1 - (c : ℚ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hsub_pos : (0 : ℚ) < (k : ℚ) + 1 - (c : ℚ) := by
      rw [← hsub_eq]
      exact_mod_cast (by omega : 0 < k + 1 - c)
    have hst := hstep_ineq k hk
    rw [hsub_eq] at hst
    push_cast at hst
    have hQk_le : c53_prodRatio a N0 k ≤ M * (c67_fallingProd c k : ℚ) := by
      have h := hQ_le (k - K1)
      rwa [Nat.add_sub_of_le hk] at h
    have hdiff := c68_fallingProd_diff_rat c k hck
    have h1 : ((k : ℚ) + 1 - (c : ℚ)) * (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        ((k : ℚ) + 1 - (c : ℚ)) *
          (M * ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ))) := by
      have hlin : ((k : ℚ) + 1 - (c : ℚ)) * (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
          (c : ℚ) * c53_prodRatio a N0 k := by linarith
      have hcm : (c : ℚ) * c53_prodRatio a N0 k ≤ (c : ℚ) * (M * (c67_fallingProd c k : ℚ)) :=
        mul_le_mul_of_nonneg_left hQk_le (by positivity)
      calc
        ((k : ℚ) + 1 - (c : ℚ)) * (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)
          ≤ (c : ℚ) * c53_prodRatio a N0 k := hlin
        _ ≤ (c : ℚ) * (M * (c67_fallingProd c k : ℚ)) := hcm
        _ = M * ((c : ℚ) * (c67_fallingProd c k : ℚ)) := by ring
        _ = M * (((k : ℚ) + 1 - (c : ℚ)) *
              ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ))) := by rw [hdiff]
        _ = ((k : ℚ) + 1 - (c : ℚ)) *
              (M * ((c67_fallingProd c (k + 1) : ℚ) - (c67_fallingProd c k : ℚ))) := by ring
    exact le_of_mul_le_mul_left h1 hsub_pos
  set V_K1 : ℚ := ∑ k ∈ Finset.range K1,
    max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k)
  have hV_K1_nonneg : 0 ≤ V_K1 :=
    Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hV_le : ∀ m : ℕ,
      ∑ k ∈ Finset.range (K1 + m),
        max 0 (c53_prodRatio a N0 (k + 1) - c53_prodRatio a N0 k) ≤
        V_K1 + M * ((c67_fallingProd c (K1 + m) : ℚ) - (c67_fallingProd c K1 : ℚ)) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, sub_self, mul_zero, add_zero]
      exact le_rfl
    | succ m ih =>
      rw [← add_assoc, Finset.sum_range_succ]
      have hst := hstep_max (K1 + m) (Nat.le_add_right K1 m)
      linarith
  refine ⟨V_K1 + M, Filter.eventually_atTop.mpr ⟨max K1 1, fun n hn => ?_⟩⟩
  have hK1_le : K1 ≤ n := le_trans (le_max_left K1 1) hn
  have h1_le : 1 ≤ n := le_trans (le_max_right K1 1) hn
  have hVn := hV_le (n - K1)
  rw [Nat.add_sub_of_le hK1_le] at hVn
  have hpow_ge1 : (1 : ℚ) ≤ (n : ℚ) ^ c := one_le_pow₀ (by exact_mod_cast h1_le)
  have hfall_le : (c67_fallingProd c n : ℚ) ≤ (n : ℚ) ^ c := by
    exact_mod_cast c67_fallingProd_le_pow c n
  have h1 : V_K1 ≤ V_K1 * (n : ℚ) ^ c := by nlinarith
  have h2 : M * (c67_fallingProd c n : ℚ) ≤ M * (n : ℚ) ^ c :=
    mul_le_mul_of_nonneg_left hfall_le hM_nonneg
  have h3 : 0 ≤ M * (c67_fallingProd c K1 : ℚ) := mul_nonneg hM_nonneg (le_of_lt hPK1_pos)
  linarith

lemma c68_target_of_summable_multi_harmonic_rate_and_superpoly_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 c K0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (hrate : ∀ k ≥ K0, (k + 1 - c) * a (N0 + k) ^ 2 ≤ (k + 1) * a (N0 + k + 1))
    (hsuper : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (J : ℚ) ^ c ≤ (c67_lcmOverlap a N0 J : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c67_target_of_summable_poly_pos_var_and_superpoly_lcm_overlap a ha htend hsum N0 c hN0_pos
    (c68_poly_pos_var_of_multi_harmonic_rate a N0 c K0 hN0_pos hrate) hsuper

private lemma c68_cancelProd_le_const_mul_prodRatio
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j)) :
    ∃ J0 : ℕ, ∀ j ≥ J0,
      (c63_cancelProd a r0 N0 j : ℚ) ≤
        (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) * c53_prodRatio a N0 j := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  refine ⟨N1, fun j hj => ?_⟩
  have hb8 : ∀ k, 8 ≤ a ((N0 + N1) + k) := fun k => (hN1 ((N0 + N1) + k) (by omega)).1
  have hb_low : ∀ k, a ((N0 + N1) + k) ^ 2 ≤ 2 * a ((N0 + N1) + k + 1) := by
    intro k
    have h := (hN1 ((N0 + N1) + k) (by omega)).2.1
    omega
  have hle_real := c53_tail_rat_le_two_div a r0 hsum (N0 + N1) (j - N1) hb8 hb_low
  have hidx : (N0 + N1) + (j - N1) = N0 + j := by omega
  rw [hidx] at hle_real
  have hle_rat : c18_tail_rat a r0 (N0 + j) ≤ 2 / (a (N0 + j) : ℚ) := by
    have hcast : ((c18_tail_rat a r0 (N0 + j) : ℚ) : ℝ) ≤
        (((2 : ℚ) / (a (N0 + j) : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact hle_real
    exact_mod_cast hcast
  have hr_pos : 0 < c18_tail_rat a r0 (N0 + j) :=
    c54_tail_rat_pos a r0 hsum (N0 + j) (hN0_pos j)
  have hnum_ge1 : (1 : ℚ) ≤ ((c18_tail_rat a r0 (N0 + j)).num : ℚ) := by
    have h1 : (1 : ℤ) ≤ (c18_tail_rat a r0 (N0 + j)).num := Rat.num_pos.mpr hr_pos
    exact_mod_cast h1
  have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 (N0 + j)).den : ℚ) :=
    Nat.cast_pos.mpr (c18_tail_rat a r0 (N0 + j)).den_pos
  have ha_pos : (0 : ℚ) < (a (N0 + j) : ℚ) := by exact_mod_cast hN0_pos j
  have hinv_le : (1 : ℚ) / ((c18_tail_rat a r0 (N0 + j)).den : ℚ) ≤ 2 / (a (N0 + j) : ℚ) := by
    calc
      (1 : ℚ) / ((c18_tail_rat a r0 (N0 + j)).den : ℚ)
        ≤ ((c18_tail_rat a r0 (N0 + j)).num : ℚ) / ((c18_tail_rat a r0 (N0 + j)).den : ℚ) :=
          div_le_div_of_nonneg_right hnum_ge1 (le_of_lt hden_pos)
      _ = c18_tail_rat a r0 (N0 + j) := Rat.num_div_den _
      _ ≤ 2 / (a (N0 + j) : ℚ) := hle_rat
  have hhalf_le : (1 : ℚ) / 2 ≤ ((c18_tail_rat a r0 (N0 + j)).den : ℚ) / (a (N0 + j) : ℚ) := by
    rw [div_le_div_iff₀ hden_pos ha_pos] at hinv_le
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) ha_pos]
    linarith
  have hstep : ∀ k, c18_tail_rat a r0 (N0 + k + 1) =
      c18_tail_rat a r0 (N0 + k) - 1 / (a (N0 + k) : ℚ) := by
    intro k
    have hs := c18_tail_rat_shift a r0 (N0 + k) 1
    simp only [Finset.sum_range_one, add_zero] at hs
    exact hs
  have hid := c63_y_div_b_mul_cancelProd a r0 N0 j hN0_pos hstep
  have hC_nonneg : (0 : ℚ) ≤ (c63_cancelProd a r0 N0 j : ℚ) := Nat.cast_nonneg _
  have hmul_le : (1 / 2 : ℚ) * (c63_cancelProd a r0 N0 j : ℚ) ≤
      ((c18_tail_rat a r0 (N0 + j)).den : ℚ) / (a (N0 + j) : ℚ) *
        (c63_cancelProd a r0 N0 j : ℚ) :=
    mul_le_mul_of_nonneg_right hhalf_le hC_nonneg
  rw [hid] at hmul_le
  have hring : (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) * c53_prodRatio a N0 j =
      2 * (((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) * c53_prodRatio a N0 j) := by ring
  linarith

private lemma c68_lcmOverlap_le_const_mul_prodRatio
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j)) :
    ∃ J0 : ℕ, ∀ j ≥ J0,
      (c67_lcmOverlap a N0 j : ℚ) ≤
        (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) * c53_prodRatio a N0 j := by
  rcases c68_cancelProd_le_const_mul_prodRatio a ha r0 hsum htend N0 hN0_pos with ⟨J0, hJ0⟩
  refine ⟨J0, fun j hj => ?_⟩
  have hle : (c67_lcmOverlap a N0 j : ℚ) ≤ (c63_cancelProd a r0 N0 j : ℚ) := by
    exact_mod_cast c67_lcmOverlap_le_cancelProd a r0 N0 j hN0_pos
  exact le_trans hle (hJ0 j hj)

private lemma c69_pos_shift_one (a : ℕ → ℕ) (ha : StrictMono a) : ∀ j : ℕ, 0 < a (1 + j) := by
  intro j
  have h : a 0 < a (1 + j) := ha (by omega)
  omega

private lemma c69_eventually_prodRatio_step_le
    (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (ε : ℚ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, c53_prodRatio a N0 (k + 1) ≤ c53_prodRatio a N0 k * (1 + ε) := by
  have h1ε_gt_q : (1 : ℚ) < 1 + ε := by linarith
  have h1ε_pos_q : (0 : ℚ) < 1 + ε := by linarith
  have h1ε_gt_r : (1 : ℝ) < ((1 + ε : ℚ) : ℝ) := by exact_mod_cast h1ε_gt_q
  have h1ε_pos_r : (0 : ℝ) < ((1 + ε : ℚ) : ℝ) := by exact_mod_cast h1ε_pos_q
  have hlt1 : (1 : ℝ) / ((1 + ε : ℚ) : ℝ) < 1 := (div_lt_one h1ε_pos_r).mpr h1ε_gt_r
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hlt1))
  refine ⟨K, fun k hk => ?_⟩
  have hdiv := hK (N0 + k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hdiv
  have ha_k_pos_r : (0 : ℝ) < (a (N0 + k) : ℝ) := by exact_mod_cast hN0_pos k
  have hsq_pos : (0 : ℝ) < (a (N0 + k) : ℝ) ^ 2 := by positivity
  rw [div_lt_div_iff₀ h1ε_pos_r hsq_pos, one_mul, mul_comm (a (N0 + k + 1) : ℝ)] at hdiv
  have hle_r : (((a (N0 + k) : ℚ) ^ 2 : ℚ) : ℝ) ≤ (((1 + ε) * (a (N0 + k + 1) : ℚ) : ℚ) : ℝ) := by
    push_cast at hdiv ⊢
    exact le_of_lt hdiv
  have hle_q : (a (N0 + k) : ℚ) ^ 2 ≤ (1 + ε) * (a (N0 + k + 1) : ℚ) := by exact_mod_cast hle_r
  have ha_k1_pos_q : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by exact_mod_cast hN0_pos (k + 1)
  have hratio : (a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ) ≤ 1 + ε :=
    (div_le_iff₀ ha_k1_pos_q).mpr hle_q
  rw [c68_prodRatio_succ]
  exact mul_le_mul_of_nonneg_left hratio (le_of_lt (c53_prodRatio_pos a N0 k hN0_pos))

private lemma c69_prodRatio_subexp
    (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (ε : ℚ) (hε : 0 < ε) :
    ∃ A : ℚ, 0 < A ∧ ∀ n : ℕ, c53_prodRatio a N0 n ≤ A * (1 + ε) ^ n := by
  obtain ⟨K, hK⟩ := c69_eventually_prodRatio_step_le a htend N0 hN0_pos ε hε
  let A : ℚ := ∑ j ∈ Finset.range (K + 1), c53_prodRatio a N0 j
  have hQ_le_A : ∀ j ≤ K, c53_prodRatio a N0 j ≤ A := fun j hj =>
    Finset.single_le_sum (fun m _ => le_of_lt (c53_prodRatio_pos a N0 m hN0_pos))
      (Finset.mem_range.mpr (by omega))
  have hA_pos : 0 < A := lt_of_lt_of_le (c53_prodRatio_pos a N0 0 hN0_pos) (hQ_le_A 0 (Nat.zero_le K))
  have h1ε_ge : (1 : ℚ) ≤ 1 + ε := by linarith
  have htail : ∀ t : ℕ, c53_prodRatio a N0 (K + t) ≤ c53_prodRatio a N0 K * (1 + ε) ^ t := by
    intro t
    induction t with
    | zero => simp only [add_zero, pow_zero, mul_one, le_refl]
    | succ t ih =>
      rw [← add_assoc, pow_succ, ← mul_assoc]
      exact le_trans (hK (K + t) (by omega))
        (mul_le_mul_of_nonneg_right ih (by linarith))
  refine ⟨A, hA_pos, fun n => ?_⟩
  by_cases hn : n ≤ K
  · exact le_trans (hQ_le_A n hn)
      (le_mul_of_one_le_right (le_of_lt hA_pos) (one_le_pow₀ h1ε_ge))
  · have hKn : K + (n - K) = n := by omega
    calc c53_prodRatio a N0 n
        = c53_prodRatio a N0 (K + (n - K)) := by rw [hKn]
      _ ≤ c53_prodRatio a N0 K * (1 + ε) ^ (n - K) := htail (n - K)
      _ ≤ A * (1 + ε) ^ (n - K) :=
          mul_le_mul_of_nonneg_right (hQ_le_A K (le_refl K)) (by positivity)
      _ ≤ A * (1 + ε) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1ε_ge (Nat.sub_le n K)) (le_of_lt hA_pos)

private lemma c69_zero_density_of_two_pow_le_const_mul_prodRatio
    (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (g : ℕ → ℕ) (K : ℚ) (hK : 0 < K) (J0 : ℕ)
    (hg : ∀ j ≥ J0, (2 : ℚ) ^ (g j) ≤ K * c53_prodRatio a N0 j)
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop, D * g j < j := by
  let ε : ℚ := 1 / (3 * (D : ℚ))
  have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast (by omega : 0 < D)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨A, hA_pos, hA⟩ := c69_prodRatio_subexp a htend N0 hN0_pos ε hε
  have hpowD : (1 + ε) ^ D < 3 / 2 := c68_pow_one_add_inv_lt_three_halves D hD
  let B : ℚ := (K * A) ^ D
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨J1, hJ1⟩ := exists_nat_gt (3 * B)
  rw [Filter.eventually_atTop]
  refine ⟨max J0 J1, fun j hj => ?_⟩
  by_contra hle
  have hjd : j ≤ D * g j := Nat.le_of_not_lt hle
  have hj0 : J0 ≤ j := le_trans (le_max_left J0 J1) hj
  have hj1 : J1 ≤ j := le_trans (le_max_right J0 J1) hj
  have hgj : (2 : ℚ) ^ (g j) ≤ K * A * (1 + ε) ^ j := by
    calc (2 : ℚ) ^ (g j) ≤ K * c53_prodRatio a N0 j := hg j hj0
      _ ≤ K * (A * (1 + ε) ^ j) := mul_le_mul_of_nonneg_left (hA j) (le_of_lt hK)
      _ = K * A * (1 + ε) ^ j := by ring
  have h2_le : (2 : ℚ) ^ j ≤ B * (3 / 2 : ℚ) ^ j := by
    calc (2 : ℚ) ^ j ≤ (2 : ℚ) ^ (D * g j) := pow_le_pow_right₀ (by norm_num) hjd
      _ = ((2 : ℚ) ^ (g j)) ^ D := by rw [mul_comm, pow_mul]
      _ ≤ (K * A * (1 + ε) ^ j) ^ D := pow_le_pow_left₀ (by positivity) hgj D
      _ = B * ((1 + ε) ^ D) ^ j := by
          dsimp only [B]; rw [mul_pow, ← pow_mul, mul_comm j D, pow_mul]
      _ ≤ B * (3 / 2 : ℚ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_lt hpowD) j) hB_nonneg
  have h2_split : (2 : ℚ) ^ j = (4 / 3 : ℚ) ^ j * (3 / 2 : ℚ) ^ j := by
    rw [← mul_pow]; norm_num
  rw [h2_split] at h2_le
  have h43_le : (4 / 3 : ℚ) ^ j ≤ B := le_of_mul_le_mul_right h2_le (by positivity)
  have hbern : 1 + (j : ℚ) * (1 / 3 : ℚ) ≤ (4 / 3 : ℚ) ^ j := by
    have h43 : (1 : ℚ) + 1 / 3 = 4 / 3 := by norm_num
    rw [← h43]; exact one_add_mul_le_pow (by norm_num) j
  have hj_gt : 3 * B < (j : ℚ) := lt_of_lt_of_le hJ1 (Nat.cast_le.mpr hj1)
  linarith

private lemma c69_zero_density_collisions_of_rat_sum
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter
        (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card < j := by
  obtain ⟨J0, hJ0⟩ := c68_lcmOverlap_le_const_mul_prodRatio a ha r0 hsum htend N0 hN0_pos
  have hden_pos : (0 : ℚ) < ((c18_tail_rat a r0 N0).den : ℚ) := by
    exact_mod_cast (c18_tail_rat a r0 N0).pos
  have ha0_pos : (0 : ℚ) < (a N0 : ℚ) := by
    have h0 := hN0_pos 0; rw [add_zero] at h0; exact_mod_cast h0
  have hK_pos : (0 : ℚ) < 2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ) := by positivity
  refine c69_zero_density_of_two_pow_le_const_mul_prodRatio a htend N0 hN0_pos
    (fun j => ((Finset.range j).filter
      (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card)
    (2 * ((c18_tail_rat a r0 N0).den : ℚ) / (a N0 : ℚ)) hK_pos J0 (fun j hj => ?_) D hD
  have h2pow : (2 : ℚ) ^ ((Finset.range j).filter
      (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card ≤
      (c67_lcmOverlap a N0 j : ℚ) := by
    exact_mod_cast c67_lcmOverlap_ge_two_pow_collisions a N0 j hN0_pos
  exact le_trans h2pow (hJ0 j hj)

lemma c69_zero_density_collisions_of_summable
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter
        (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card < j :=
  c69_zero_density_collisions_of_rat_sum a ha (tsum (fun n => (1 : ℚ) / (a n : ℚ)))
    (c18_hasSum_real_of_rat_summable a hsum) htend N0 hN0_pos D hD

lemma c69_irrational_of_pos_upper_density_collisions
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hN0_pos : ∀ j, 0 < a (N0 + j))
    (D : ℕ) (hD : 1 ≤ D)
    (hdens : ∀ M : ℕ, ∃ j ≥ M, j ≤ D * ((Finset.range j).filter
      (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card) :
    ¬ ∃ r0 : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) := by
  rintro ⟨r0, hsum⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (c69_zero_density_collisions_of_rat_sum a ha r0 hsum htend N0 hN0_pos D hD)
  obtain ⟨j, hj, hle⟩ := hdens M
  exact not_lt_of_ge hle (hM j hj)

private lemma c69_card_dvd_le_collisions_add_one
    (a : ℕ → ℕ) (N0 j d : ℕ) (hd : 2 ≤ d) :
    ((Finset.range j).filter (fun k => d ∣ a (N0 + k))).card ≤
      ((Finset.range j).filter (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card + 1 := by
  set S := (Finset.range j).filter (fun k => d ∣ a (N0 + k))
  set T := (Finset.range j).filter (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))
  by_cases hne : S.Nonempty
  · let k0 := S.min' hne
    have hk0_mem : k0 ∈ S := Finset.min'_mem S hne
    have hk0_dvd : d ∣ a (N0 + k0) := (Finset.mem_filter.mp hk0_mem).2
    have hsub : S.erase k0 ⊆ T := by
      intro k hk
      have hkne : k ≠ k0 := (Finset.mem_erase.mp hk).1
      have hk_S : k ∈ S := (Finset.mem_erase.mp hk).2
      have hk_range : k ∈ Finset.range j := (Finset.mem_filter.mp hk_S).1
      have hk_dvd : d ∣ a (N0 + k) := (Finset.mem_filter.mp hk_S).2
      have hk0_le : k0 ≤ k := Finset.min'_le S k hk_S
      have hk0_lt : k0 < k := lt_of_le_of_ne hk0_le (Ne.symm hkne)
      refine Finset.mem_filter.mpr ⟨hk_range, k0, hk0_lt, ?_⟩
      intro hcop
      have hd_dvd_gcd : d ∣ Nat.gcd (a (N0 + k0)) (a (N0 + k)) := Nat.dvd_gcd hk0_dvd hk_dvd
      rw [hcop.gcd_eq_one] at hd_dvd_gcd
      have hd_le_one : d ≤ 1 := Nat.le_of_dvd (by omega) hd_dvd_gcd
      omega
    have hcard_le : (S.erase k0).card ≤ T.card := Finset.card_le_card hsub
    have hcard_erase : (S.erase k0).card + 1 = S.card := Finset.card_erase_add_one hk0_mem
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma c69_card_dvd_le_shift_one_add_one (a : ℕ → ℕ) (j d : ℕ) :
    ((Finset.range j).filter (fun k => d ∣ a k)).card ≤
      ((Finset.range j).filter (fun k => d ∣ a (1 + k))).card + 1 := by
  cases j with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    omega
  | succ j =>
    have hlhs : ((Finset.range (j + 1)).filter (fun k => d ∣ a k)).card =
        (∑ k ∈ Finset.range j, if d ∣ a (k + 1) then 1 else 0) + (if d ∣ a 0 then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_range_succ']
    have h1 : (∑ k ∈ Finset.range j, if d ∣ a (k + 1) then 1 else 0) =
        ((Finset.range j).filter (fun k => d ∣ a (1 + k))).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_comm]
    have hmono : ((Finset.range j).filter (fun k => d ∣ a (1 + k))).card ≤
        ((Finset.range (j + 1)).filter (fun k => d ∣ a (1 + k))).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ j)))
    rw [hlhs, h1]
    split_ifs <;> omega

private lemma c69_zero_density_dvd_of_rat_sum
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter (fun k => d ∣ a k)).card < j := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (c69_zero_density_collisions_of_rat_sum a ha r0 hsum htend 1
      (c69_pos_shift_one a ha) (2 * D) (by omega))
  rw [Filter.eventually_atTop]
  refine ⟨max M (4 * D), fun j hj => ?_⟩
  have hjM : M ≤ j := le_trans (le_max_left M (4 * D)) hj
  have hj4D : 4 * D ≤ j := le_trans (le_max_right M (4 * D)) hj
  have hlt := hM j hjM
  have h1 := c69_card_dvd_le_shift_one_add_one a j d
  have h2 := c69_card_dvd_le_collisions_add_one a 1 j d hd
  set C := ((Finset.range j).filter
    (fun k => ∃ i < k, ¬ Nat.Coprime (a (1 + i)) (a (1 + k)))).card
  set S0 := ((Finset.range j).filter (fun k => d ∣ a k)).card
  have hS0 : S0 ≤ C + 2 := by omega
  have hmul : D * S0 ≤ D * (C + 2) := Nat.mul_le_mul_left D hS0
  nlinarith

lemma c69_irrational_of_pos_upper_density_dvd_unshifted
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (hdens : ∀ M : ℕ, ∃ j ≥ M, j ≤ D * ((Finset.range j).filter (fun k => d ∣ a k)).card) :
    ¬ ∃ r0 : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) := by
  rintro ⟨r0, hsum⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (c69_zero_density_dvd_of_rat_sum a ha r0 hsum htend d D hd hD)
  obtain ⟨j, hj, hle⟩ := hdens M
  exact not_lt_of_ge hle (hM j hj)

private lemma c70_seq_mul_prodRatio_eq (a : ℕ → ℕ) (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    ∀ j : ℕ, (a (N0 + j) : ℚ) * c53_prodRatio a N0 j =
      (a N0 : ℚ) * (∏ k ∈ Finset.range j, (a (N0 + k) : ℚ))
  | 0 => by
    simp only [Nat.add_zero, c53_prodRatio, Finset.range_zero, Finset.prod_empty, mul_one]
  | j + 1 => by
    have ih := c70_seq_mul_prodRatio_eq a N0 hpos j
    have hidx : N0 + (j + 1) = N0 + j + 1 := by omega
    have hne : (a (N0 + j + 1) : ℚ) ≠ 0 := by
      have h := hpos (j + 1)
      rw [hidx] at h
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt h)
    have hstep : c53_prodRatio a N0 (j + 1) =
        c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ)) := by
      unfold c53_prodRatio
      rw [Finset.prod_range_succ]
    rw [hstep, Finset.prod_range_succ, hidx]
    calc
      (a (N0 + j + 1) : ℚ) * (c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ)))
          = ((a (N0 + j) : ℚ) * c53_prodRatio a N0 j) * (a (N0 + j) : ℚ) := by
            field_simp [hne]
      _ = ((a N0 : ℚ) * ∏ k ∈ Finset.range j, (a (N0 + k) : ℚ)) * (a (N0 + j) : ℚ) := by rw [ih]
      _ = (a N0 : ℚ) * ((∏ k ∈ Finset.range j, (a (N0 + k) : ℚ)) * (a (N0 + j) : ℚ)) := by ring

private lemma c70_prodRatio_sylvester_eq (a : ℕ → ℕ) (N : ℕ)
    (hge : ∀ k, 2 ≤ a (N + k))
    (hsyl : ∀ k, a (N + k + 1) = a (N + k) ^ 2 - a (N + k) + 1) :
    ∀ m : ℕ, c53_prodRatio a N m =
      ((a N : ℚ) / ((a N : ℚ) - 1)) * (((a (N + m) : ℚ) - 1) / (a (N + m) : ℚ))
  | 0 => by
    have h0 : (2 : ℚ) ≤ (a N : ℚ) := by
      have h := hge 0
      simp only [Nat.add_zero] at h
      exact_mod_cast h
    have hne1 : (a N : ℚ) ≠ 0 := by linarith
    have hne2 : (a N : ℚ) - 1 ≠ 0 := by linarith
    simp only [Nat.add_zero, c53_prodRatio, Finset.range_zero, Finset.prod_empty]
    field_simp [hne1, hne2]
  | m + 1 => by
    have ih := c70_prodRatio_sylvester_eq a N hge hsyl m
    have hidx : N + (m + 1) = N + m + 1 := by omega
    have hstep : c53_prodRatio a N (m + 1) =
        c53_prodRatio a N m * ((a (N + m) : ℚ) ^ 2 / (a (N + m + 1) : ℚ)) := by
      unfold c53_prodRatio
      rw [Finset.prod_range_succ]
    have hrec_nat : a (N + m + 1) - 1 = a (N + m) * (a (N + m) - 1) := by
      have hrec := hsyl m
      have h2 := hge m
      have hsq : a (N + m) ≤ a (N + m) ^ 2 := by nlinarith
      have hmul : a (N + m) * (a (N + m) - 1) = a (N + m) ^ 2 - a (N + m) := by
        rw [Nat.mul_sub_left_distrib, mul_one, sq]
      omega
    have hrecQ : (a (N + m + 1) : ℚ) - 1 = (a (N + m) : ℚ) * ((a (N + m) : ℚ) - 1) := by
      have h1 : 1 ≤ a (N + m + 1) := by
        have h := hge (m + 1)
        rw [hidx] at h
        omega
      have h2 : 1 ≤ a (N + m) := by
        have h := hge m
        omega
      have hcast : ((a (N + m + 1) - 1 : ℕ) : ℚ) = ((a (N + m) * (a (N + m) - 1) : ℕ) : ℚ) := by
        exact_mod_cast hrec_nat
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2] at hcast
      simpa only [Nat.cast_one] using hcast
    have haN : (2 : ℚ) ≤ (a N : ℚ) := by
      have h := hge 0
      simp only [Nat.add_zero] at h
      exact_mod_cast h
    have ham : (2 : ℚ) ≤ (a (N + m) : ℚ) := by exact_mod_cast hge m
    have ham1 : (2 : ℚ) ≤ (a (N + m + 1) : ℚ) := by
      have h := hge (m + 1)
      rw [hidx] at h
      exact_mod_cast h
    have hneN1 : (a N : ℚ) - 1 ≠ 0 := by linarith
    have hnem : (a (N + m) : ℚ) ≠ 0 := by linarith
    have hnem1 : (a (N + m + 1) : ℚ) ≠ 0 := by linarith
    rw [hstep, ih, hidx, hrecQ]
    field_simp [hneN1, hnem, hnem1]

private lemma c70_tail_rat_step (a : ℕ → ℕ) (r0 : ℚ) (m : ℕ) :
    c18_tail_rat a r0 (m + 1) = c18_tail_rat a r0 m - 1 / (a m : ℚ) := by
  have h := c18_tail_rat_shift a r0 m 1
  simpa only [Finset.sum_range_one, Nat.add_zero] using h

private lemma c70_eventually_tail_rat_le_two_div (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) :
    ∃ J0 : ℕ, ∀ j ≥ J0, c18_tail_rat a r0 (N0 + j) ≤ 2 / (a (N0 + j) : ℚ) := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  let N : ℕ := max N0 N1
  refine ⟨N - N0, ?_⟩
  intro j hj
  have hidx : N0 + j = N + (j - (N - N0)) := by omega
  have hb8 : ∀ k, 8 ≤ a (N + k) := fun k => (hN1 (N + k) (by omega)).1
  have hblow : ∀ k, a (N + k) ^ 2 ≤ 2 * a (N + k + 1) := by
    intro k
    have h := (hN1 (N + k) (by omega)).2.1
    omega
  have hreal :
      ((c18_tail_rat a r0 (N + (j - (N - N0))) : ℚ) : ℝ) ≤
        2 / (a (N + (j - (N - N0))) : ℝ) :=
    c53_tail_rat_le_two_div a r0 hsum N (j - (N - N0)) hb8 hblow
  rw [← hidx] at hreal
  have hcast : ((c18_tail_rat a r0 (N0 + j) : ℚ) : ℝ) ≤ ((2 / (a (N0 + j) : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact hreal
  exact Rat.cast_le.mp hcast

private lemma c70_tsum_tail_eq_tail_rat (a : ℕ → ℕ) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ)) (N0 : ℕ) :
    (∑' k, (1 : ℝ) / (a (k + N0) : ℝ)) = (c18_tail_rat a r0 N0 : ℝ) := by
  have hsplit := hsum.summable.sum_add_tsum_nat_add N0
  rw [hsum.tsum_eq] at hsplit
  have hrat : c18_tail_rat a r0 N0 = r0 - ∑ i ∈ Finset.range N0, (1 : ℚ) / (a i : ℚ) := by
    unfold c18_tail_rat
    rfl
  rw [hrat]
  push_cast
  linarith

private lemma c70_eventually_exp_le_seq (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (q : ℚ) (hq : 1 < q) :
    ∀ᶠ j in Filter.atTop, q ^ j ≤ (a (N0 + j) : ℚ) := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  rcases exists_nat_ge q with ⟨Q0, hQ0⟩
  let Q : ℕ := max Q0 2
  have hQ_ge2 : 2 ≤ Q := le_max_right Q0 2
  have hq_leQ : q ≤ (Q : ℚ) := le_trans hQ0 (by exact_mod_cast le_max_left Q0 2)
  let K : ℕ := max N1 (4 * Q)
  have hgrow : ∀ m : ℕ, 2 * (2 * Q) ^ (m + 1) ≤ a (N0 + K + m) := by
    intro m
    induction m with
    | zero =>
      have h1 : N0 + K ≤ a (N0 + K) := ha.id_le _
      have h2 : 4 * Q ≤ K := le_max_right N1 (4 * Q)
      simp only [Nat.add_zero, Nat.zero_add, pow_one]
      omega
    | succ t iht =>
      have hstep : 3 * a (N0 + K + t) ^ 2 ≤ 4 * a (N0 + K + t + 1) :=
        (hN1 (N0 + K + t) (by omega)).2.1
      have hlow : a (N0 + K + t) ^ 2 ≤ 2 * a (N0 + K + t + 1) := by omega
      have hsq : (2 * (2 * Q) ^ (t + 1)) ^ 2 ≤ a (N0 + K + t) ^ 2 :=
        Nat.pow_le_pow_left iht 2
      have hpow_le : (2 * Q) ^ (t + 1 + 1) ≤ (2 * Q) ^ (2 * (t + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_eq : (2 * (2 * Q) ^ (t + 1)) ^ 2 = 2 * (2 * (2 * Q) ^ (2 * (t + 1))) := by
        have hmul2 : (t + 1) * 2 = 2 * (t + 1) := by omega
        rw [mul_pow, ← pow_mul, hmul2]
        ring
      have hmid : 2 * (2 * (2 * Q) ^ (t + 1 + 1)) ≤ 2 * a (N0 + K + t + 1) := by
        calc
          2 * (2 * (2 * Q) ^ (t + 1 + 1)) ≤ 2 * (2 * (2 * Q) ^ (2 * (t + 1))) := by
            gcongr
          _ = (2 * (2 * Q) ^ (t + 1)) ^ 2 := hpow_eq.symm
          _ ≤ a (N0 + K + t) ^ 2 := hsq
          _ ≤ 2 * a (N0 + K + t + 1) := hlow
      have hidx : N0 + K + (t + 1) = N0 + K + t + 1 := by omega
      rw [hidx]
      omega
  rw [Filter.eventually_atTop]
  refine ⟨K + Q * K, ?_⟩
  intro j hj
  let m : ℕ := j - K
  have hjm : j = K + m := by omega
  have hm_ge : Q * K ≤ m := by omega
  have hQK_le : Q ^ K ≤ 2 ^ m := by
    calc
      Q ^ K ≤ (2 ^ Q) ^ K := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) K
      _ = 2 ^ (Q * K) := (Nat.pow_mul 2 Q K).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_ge
  have hnat : Q ^ j ≤ a (N0 + j) := by
    rw [hjm]
    have hidx : N0 + (K + m) = N0 + K + m := by omega
    rw [hidx]
    calc
      Q ^ (K + m) = Q ^ K * Q ^ m := Nat.pow_add Q K m
      _ ≤ 2 ^ m * Q ^ m := Nat.mul_le_mul_right (Q ^ m) hQK_le
      _ = (2 * Q) ^ m := (Nat.mul_pow 2 Q m).symm
      _ ≤ 2 * (2 * Q) ^ (m + 1) := by
        have h1 : (2 * Q) ^ m ≤ (2 * Q) ^ (m + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
        omega
      _ ≤ a (N0 + K + m) := hgrow m
  have hq_nonneg : (0 : ℚ) ≤ q := by linarith
  calc
    q ^ j ≤ (Q : ℚ) ^ j := pow_le_pow_left₀ hq_nonneg hq_leQ j
    _ ≤ (a (N0 + j) : ℚ) := by exact_mod_cast hnat

private lemma c70_prefixLcm_pos (a : ℕ → ℕ) (N0 : ℕ) (hN0_pos : ∀ k, 0 < a (N0 + k)) (j : ℕ) :
    0 < c67_prefixLcm a N0 j := by
  induction j with
  | zero => simp only [c67_prefixLcm, Nat.zero_lt_one]
  | succ t iht =>
    simp only [c67_prefixLcm]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt iht) (Nat.ne_of_gt (hN0_pos t)))

private lemma c70_bernoulli_rat (δ : ℚ) (hδ : 0 ≤ δ) :
    ∀ j : ℕ, 1 + (j : ℚ) * δ ≤ (1 + δ) ^ j
  | 0 => by simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, le_refl]
  | j + 1 => by
    have ih := c70_bernoulli_rat δ hδ j
    have hmul : (1 + (j : ℚ) * δ) * (1 + δ) ≤ (1 + δ) ^ j * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [pow_succ]
    have hcast : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; ring
    rw [hcast]
    have hsq : 0 ≤ (j : ℚ) * δ ^ 2 := by positivity
    nlinarith

private lemma c71_prodRatio_add (a : ℕ → ℕ) (N0 m k : ℕ) :
    c53_prodRatio a N0 (m + k) = c53_prodRatio a N0 m * c53_prodRatio a (N0 + m) k := by
  simp only [c53_prodRatio, Finset.prod_range_add, Nat.add_assoc]

private lemma c71_prefixLcm_le_seq_mul_prodRatio (a : ℕ → ℕ) (N0 : ℕ)
    (hpos : ∀ k, 0 < a (N0 + k)) (j : ℕ) :
    (c67_prefixLcm a N0 j : ℚ) * (a N0 : ℚ) ≤ (a (N0 + j) : ℚ) * c53_prodRatio a N0 j := by
  have hprod_pos : 0 < ∏ k ∈ Finset.range j, a (N0 + k) :=
    Finset.prod_pos fun k _ => hpos k
  have hmul := c67_prefixLcm_mul_lcmOverlap a N0 j
  have hG_pos : 0 < c67_lcmOverlap a N0 j := Nat.pos_of_mul_pos_left (hmul.symm ▸ hprod_pos)
  have hle_nat : c67_prefixLcm a N0 j ≤ ∏ k ∈ Finset.range j, a (N0 + k) := by
    rw [← hmul]
    exact Nat.le_mul_of_pos_right _ hG_pos
  have hle_q : (c67_prefixLcm a N0 j : ℚ) ≤ ∏ k ∈ Finset.range j, (a (N0 + k) : ℚ) := by
    simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℚ)).mpr hle_nat
  have ha0_nonneg : (0 : ℚ) ≤ (a N0 : ℚ) := Nat.cast_nonneg _
  rw [c70_seq_mul_prodRatio_eq a N0 hpos j, mul_comm (a N0 : ℚ)]
  exact mul_le_mul_of_nonneg_right hle_q ha0_nonneg

private lemma c71_prodRatio_bdd_of_eventually_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) :
    ∃ B : ℚ, ∀ j : ℕ, c53_prodRatio a N0 j ≤ B := by
  rw [Filter.eventually_atTop] at hsyl
  rcases hsyl with ⟨N1, hN1⟩
  let K := max N1 2
  have hK1 : N1 ≤ K := le_max_left _ _
  have hK2 : 2 ≤ K := le_max_right _ _
  have hge : ∀ k, 2 ≤ a (N0 + K + k) := fun k => by
    have h_id : N0 + K + k ≤ a (N0 + K + k) := ha.id_le (N0 + K + k)
    omega
  have hsyl_K : ∀ k, a (N0 + K + k + 1) = a (N0 + K + k) ^ 2 - a (N0 + K + k) + 1 := fun k => by
    have h := hN1 (N0 + K + k + 1) (by omega)
    simpa only [Nat.add_sub_cancel] using h
  refine ⟨max (∑ i ∈ Finset.range K, c53_prodRatio a N0 i) (c53_prodRatio a N0 K * 2), fun j => ?_⟩
  by_cases hj : j < K
  · refine le_trans ?_ (le_max_left _ _)
    exact Finset.single_le_sum (fun i _ => le_of_lt (c53_prodRatio_pos a N0 i hpos))
      (Finset.mem_range.mpr hj)
  · refine le_trans ?_ (le_max_right _ _)
    have hsplit : j = K + (j - K) := by omega
    rw [hsplit, c71_prodRatio_add]
    have hQpos : 0 ≤ c53_prodRatio a N0 K := le_of_lt (c53_prodRatio_pos a N0 K hpos)
    refine mul_le_mul_of_nonneg_left ?_ hQpos
    rw [c70_prodRatio_sylvester_eq a (N0 + K) hge hsyl_K (j - K)]
    have h1 : (2 : ℚ) ≤ (a (N0 + K) : ℚ) := by
      have := hge 0
      rw [Nat.add_zero] at this
      exact_mod_cast this
    have h2 : (2 : ℚ) ≤ (a (N0 + K + (j - K)) : ℚ) := by exact_mod_cast hge (j - K)
    have hfrac1 : (a (N0 + K) : ℚ) / ((a (N0 + K) : ℚ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hfrac2 : ((a (N0 + K + (j - K)) : ℚ) - 1) / (a (N0 + K + (j - K)) : ℚ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hfrac1_nn : 0 ≤ (a (N0 + K) : ℚ) / ((a (N0 + K) : ℚ) - 1) :=
      div_nonneg (by linarith) (by linarith)
    nlinarith

private lemma c71_tail_num_mul_seq_le_two_mul_lcm (a : ℕ → ℕ) (ha : StrictMono a)
    (r0 : ℚ) (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    ∃ J0 : ℕ, ∀ j ≥ J0,
      (c18_tail_rat a r0 (N0 + j)).num.natAbs * a (N0 + j) ≤
        2 * (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j := by
  rcases c70_eventually_tail_rat_le_two_div a ha r0 hsum htend N0 with ⟨J0, hJ0⟩
  refine ⟨J0, fun j hj => ?_⟩
  set r := c18_tail_rat a r0 (N0 + j)
  have hr_pos : 0 < r := c54_tail_rat_pos a r0 hsum (N0 + j) (hpos j)
  have hr_le : r ≤ 2 / (a (N0 + j) : ℚ) := hJ0 j hj
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  have ha_pos : (0 : ℚ) < (a (N0 + j) : ℚ) := Nat.cast_pos.mpr (hpos j)
  have hdiv : (r.num : ℚ) / (r.den : ℚ) ≤ 2 / (a (N0 + j) : ℚ) := by
    rwa [Rat.num_div_den]
  have hmul_q : (r.num : ℚ) * (a (N0 + j) : ℚ) ≤ 2 * (r.den : ℚ) := by
    rw [div_le_div_iff₀ hden_pos ha_pos] at hdiv
    linarith
  have hnat_eq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have hq : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    have := congrArg (Int.cast (R := ℚ)) hnat_eq
    simpa only [Int.cast_natCast] using this
  have hmul_nat_q : ((r.num.natAbs * a (N0 + j) : ℕ) : ℚ) ≤ ((2 * r.den : ℕ) : ℚ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [hq]
    exact hmul_q
  have hmul_nat : r.num.natAbs * a (N0 + j) ≤ 2 * r.den := Nat.cast_le.mp hmul_nat_q
  have hdvd : r.den ∣ (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j :=
    c67_tail_den_dvd_mul_prefixLcm a r0 N0 j hpos
  have hL_pos : 0 < (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j :=
    Nat.mul_pos (c18_tail_rat a r0 N0).den_pos (c70_prefixLcm_pos a N0 hpos j)
  have hden_le : r.den ≤ (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j :=
    Nat.le_of_dvd hL_pos hdvd
  calc r.num.natAbs * a (N0 + j)
      ≤ 2 * r.den := hmul_nat
    _ ≤ 2 * ((c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j) := Nat.mul_le_mul_left 2 hden_le
    _ = 2 * (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j := (Nat.mul_assoc _ _ _).symm

private lemma c72_tail_rat_add_eq_sub_sum (a : ℕ → ℕ) (r0 : ℚ) (N0 : ℕ) :
    ∀ j : ℕ, c18_tail_rat a r0 (N0 + j) =
      c18_tail_rat a r0 N0 - ∑ i ∈ Finset.range j, (1 : ℚ) / (a (N0 + i) : ℚ)
  | 0 => by simp only [add_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
  | j + 1 => by
      rw [← add_assoc, c70_tail_rat_step, c72_tail_rat_add_eq_sub_sum a r0 N0 j,
        Finset.sum_range_succ]
      ring

private lemma c72_target_iff_liminf_lcm_div_bdd
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, (c67_prefixLcm a N0 j : ℚ) ≤ B * (a (N0 + j) : ℚ) := by
  have ha0 : (0 : ℚ) < (a N0 : ℚ) := by exact_mod_cast hpos 0
  constructor
  · intro hsyl
    obtain ⟨B, hB⟩ := c71_prodRatio_bdd_of_eventually_sylvester a ha N0 hpos hsyl
    refine ⟨B / (a N0 : ℚ), fun K => ⟨K, le_refl K, ?_⟩⟩
    have haK : (0 : ℚ) < (a (N0 + K) : ℚ) := by exact_mod_cast hpos K
    rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
    calc (c67_prefixLcm a N0 K : ℚ) * (a N0 : ℚ)
        ≤ (a (N0 + K) : ℚ) * c53_prodRatio a N0 K :=
          c71_prefixLcm_le_seq_mul_prodRatio a N0 hpos K
      _ ≤ (a (N0 + K) : ℚ) * B := mul_le_mul_of_nonneg_left (hB K) (le_of_lt haK)
      _ = B * (a (N0 + K) : ℚ) := mul_comm _ _
  · rintro ⟨B, hB⟩
    obtain ⟨J0, hJ0⟩ := c71_tail_num_mul_seq_le_two_mul_lcm a ha r0 hsum htend N0 hpos
    refine c7_target_of_liminf_reduced_num_bdd a ha (r0 : ℝ) hsum htend N0
      (c18_tail_rat a r0 N0) hpos (c70_tsum_tail_eq_tail_rat a r0 hsum N0) ?_
    refine ⟨Nat.ceil (2 * ((c18_tail_rat a r0 N0).den : ℚ) * B), fun J => ?_⟩
    obtain ⟨j, hj, hL⟩ := hB (max J J0)
    refine ⟨j, le_trans (le_max_left J J0) hj, ?_⟩
    rw [← c72_tail_rat_add_eq_sub_sum a r0 N0 j]
    have hx_nat := hJ0 j (le_trans (le_max_right J J0) hj)
    have hx_q : ((c18_tail_rat a r0 (N0 + j)).num.natAbs : ℚ) * (a (N0 + j) : ℚ) ≤
        2 * ((c18_tail_rat a r0 N0).den : ℚ) * (c67_prefixLcm a N0 j : ℚ) := by
      exact_mod_cast hx_nat
    have ha_pos : (0 : ℚ) < (a (N0 + j) : ℚ) := by exact_mod_cast hpos j
    have hy0_nn : (0 : ℚ) ≤ 2 * ((c18_tail_rat a r0 N0).den : ℚ) := by positivity
    have hmul : ((c18_tail_rat a r0 (N0 + j)).num.natAbs : ℚ) * (a (N0 + j) : ℚ) ≤
        (2 * ((c18_tail_rat a r0 N0).den : ℚ) * B) * (a (N0 + j) : ℚ) := by
      calc ((c18_tail_rat a r0 (N0 + j)).num.natAbs : ℚ) * (a (N0 + j) : ℚ)
          ≤ 2 * ((c18_tail_rat a r0 N0).den : ℚ) * (c67_prefixLcm a N0 j : ℚ) := hx_q
        _ ≤ 2 * ((c18_tail_rat a r0 N0).den : ℚ) * (B * (a (N0 + j) : ℚ)) :=
            mul_le_mul_of_nonneg_left hL hy0_nn
        _ = (2 * ((c18_tail_rat a r0 N0).den : ℚ) * B) * (a (N0 + j) : ℚ) := by ring
    have hx_le : ((c18_tail_rat a r0 (N0 + j)).num.natAbs : ℚ) ≤
        2 * ((c18_tail_rat a r0 N0).den : ℚ) * B := le_of_mul_le_mul_right hmul ha_pos
    have hnat : (c18_tail_rat a r0 (N0 + j)).num.natAbs ≤
        Nat.ceil (2 * ((c18_tail_rat a r0 N0).den : ℚ) * B) := by
      exact_mod_cast le_trans hx_le (Nat.le_ceil _)
    omega

private lemma c72_target_iff_liminf_prodRatio_bdd
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, c53_prodRatio a N0 j ≤ B := by
  have ha0 : (0 : ℚ) < (a N0 : ℚ) := by exact_mod_cast hpos 0
  constructor
  · intro hsyl
    obtain ⟨B, hB⟩ := c71_prodRatio_bdd_of_eventually_sylvester a ha N0 hpos hsyl
    exact ⟨B, fun K => ⟨K, le_refl K, hB K⟩⟩
  · rintro ⟨B, hB⟩
    apply (c72_target_iff_liminf_lcm_div_bdd a ha r0 hsum htend N0 hpos).mpr
    refine ⟨B / (a N0 : ℚ), fun K => ?_⟩
    obtain ⟨j, hj, hQj⟩ := hB K
    refine ⟨j, hj, ?_⟩
    have haj : (0 : ℚ) < (a (N0 + j) : ℚ) := by exact_mod_cast hpos j
    rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
    calc (c67_prefixLcm a N0 j : ℚ) * (a N0 : ℚ)
        ≤ (a (N0 + j) : ℚ) * c53_prodRatio a N0 j :=
          c71_prefixLcm_le_seq_mul_prodRatio a N0 hpos j
      _ ≤ (a (N0 + j) : ℚ) * B := mul_le_mul_of_nonneg_left hQj (le_of_lt haj)
      _ = B * (a (N0 + j) : ℚ) := mul_comm _ _

def c72_invSqBarrier (c k : ℕ) : ℚ :=
  (2 * (k : ℚ) - 2 * (c : ℚ)) / (k : ℚ)

private lemma c72_invSqBarrier_gt_one (c k : ℕ) (hk : 2 * c + 1 ≤ k) :
    1 < c72_invSqBarrier c k := by
  have hk_q : 2 * (c : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  unfold c72_invSqBarrier
  rw [one_lt_div hk_pos]
  linarith

private lemma c72_invSqBarrier_le_two (c k : ℕ) (hk : 2 * c + 1 ≤ k) :
    c72_invSqBarrier c k ≤ 2 := by
  have hk_q : 2 * (c : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  unfold c72_invSqBarrier
  rw [div_le_iff₀ hk_pos]
  linarith [Nat.cast_nonneg (α := ℚ) c]

private lemma c72_inv_sq_barrier_step (c k : ℕ) (hk : 2 * c + 1 ≤ k) :
    ((k + 1 : ℚ) ^ 2) / ((k + 1 : ℚ) ^ 2 - (c : ℚ)) ≤
      c72_invSqBarrier c (k + 1) / c72_invSqBarrier c k := by
  have hk_q : 2 * (c : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk
  have hc_nn : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg c
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by linarith
  have hden1 : (0 : ℚ) < (k + 1 : ℚ) ^ 2 - (c : ℚ) := by nlinarith
  have hgk_pos : (0 : ℚ) < c72_invSqBarrier c k :=
    lt_trans zero_lt_one (c72_invSqBarrier_gt_one c k hk)
  rw [div_le_div_iff₀ hden1 hgk_pos]
  unfold c72_invSqBarrier
  push_cast
  rw [mul_div_assoc', ← sub_nonneg]
  have hdiff :
      (2 * ((k : ℚ) + 1) - 2 * (c : ℚ)) / ((k : ℚ) + 1) * ((k + 1 : ℚ) ^ 2 - (c : ℚ)) -
        (k + 1 : ℚ) ^ 2 * (2 * (k : ℚ) - 2 * (c : ℚ)) / (k : ℚ) =
      (2 * (c : ℚ) * ((c : ℚ) + 1) * (k : ℚ) + 2 * (c : ℚ)) / ((k : ℚ) * ((k : ℚ) + 1)) := by
    field_simp
    ring
  rw [hdiff]
  positivity

private lemma c72_prodRatio_succ (a : ℕ → ℕ) (N0 j : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    c53_prodRatio a N0 (j + 1) =
      c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ)) := by
  have h1 := c70_seq_mul_prodRatio_eq a N0 hpos j
  have h2 := c70_seq_mul_prodRatio_eq a N0 hpos (j + 1)
  rw [Finset.prod_range_succ, ← mul_assoc, ← h1] at h2
  have ha1 : (a (N0 + (j + 1)) : ℚ) ≠ 0 := by exact_mod_cast (hpos (j + 1)).ne'
  rw [← add_assoc] at h2 ha1
  field_simp [ha1]
  linear_combination h2

private lemma c72_prodRatio_div_barrier_le
    (a : ℕ → ℕ) (N0 K0 c : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hrate : ∀ k ≥ K0,
      ((k + 1 : ℚ) ^ 2 - (c : ℚ)) * (a (N0 + k) : ℚ) ^ 2 ≤
        (k + 1 : ℚ) ^ 2 * (a (N0 + k + 1) : ℚ)) :
    ∀ m : ℕ,
      c53_prodRatio a N0 (max K0 (2 * c + 1) + m) /
          c72_invSqBarrier c (max K0 (2 * c + 1) + m) ≤
        c53_prodRatio a N0 (max K0 (2 * c + 1)) /
          c72_invSqBarrier c (max K0 (2 * c + 1))
  | 0 => by simp only [add_zero, le_refl]
  | m + 1 => by
      set K1 := max K0 (2 * c + 1)
      have ih := c72_prodRatio_div_barrier_le a N0 K0 c hpos hrate m
      set k := K1 + m
      have hk_K0 : K0 ≤ k := le_trans (le_max_left K0 (2 * c + 1)) (Nat.le_add_right K1 m)
      have hk_2c : 2 * c + 1 ≤ k := le_trans (le_max_right K0 (2 * c + 1)) (Nat.le_add_right K1 m)
      have hk_q : 2 * (c : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hk_2c
      have hc_nn : (0 : ℚ) ≤ (c : ℚ) := Nat.cast_nonneg c
      have hden1 : (0 : ℚ) < (k + 1 : ℚ) ^ 2 - (c : ℚ) := by nlinarith
      have ha1_pos : (0 : ℚ) < (a (N0 + k + 1) : ℚ) := by
        have := hpos (k + 1)
        rw [← add_assoc] at this
        exact_mod_cast this
      have hratio_le : (a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ) ≤
          ((k + 1 : ℚ) ^ 2) / ((k + 1 : ℚ) ^ 2 - (c : ℚ)) := by
        rw [div_le_div_iff₀ ha1_pos hden1]
        linarith [hrate k hk_K0]
      have hstep_le : (a (N0 + k) : ℚ) ^ 2 / (a (N0 + k + 1) : ℚ) ≤
          c72_invSqBarrier c (k + 1) / c72_invSqBarrier c k :=
        le_trans hratio_le (c72_inv_sq_barrier_step c k hk_2c)
      have hQk_pos : 0 < c53_prodRatio a N0 k := c53_prodRatio_pos a N0 k hpos
      have hgk_pos : 0 < c72_invSqBarrier c k :=
        lt_trans zero_lt_one (c72_invSqBarrier_gt_one c k hk_2c)
      have hgk1_pos : 0 < c72_invSqBarrier c (k + 1) :=
        lt_trans zero_lt_one (c72_invSqBarrier_gt_one c (k + 1) (by omega))
      have hQ_step : c53_prodRatio a N0 (k + 1) / c72_invSqBarrier c (k + 1) ≤
          c53_prodRatio a N0 k / c72_invSqBarrier c k := by
        rw [c72_prodRatio_succ a N0 k hpos, div_le_div_iff₀ hgk1_pos hgk_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hgk_pos).mp hstep_le) (le_of_lt hQk_pos)
      rw [← add_assoc]
      exact le_trans hQ_step ih

private lemma c72_prodRatio_bdd_of_one_sided_inv_sq_rate
    (a : ℕ → ℕ) (N0 K0 c : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hrate : ∀ k ≥ K0,
      ((k + 1 : ℚ) ^ 2 - (c : ℚ)) * (a (N0 + k) : ℚ) ^ 2 ≤
        (k + 1 : ℚ) ^ 2 * (a (N0 + k + 1) : ℚ)) :
    ∃ B : ℚ, ∀ j : ℕ, c53_prodRatio a N0 j ≤ B := by
  set K1 := max K0 (2 * c + 1)
  have hK1_pos : 0 < K1 := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right K0 (2 * c + 1))
  have hne : (Finset.range K1).Nonempty := ⟨0, Finset.mem_range.mpr hK1_pos⟩
  refine ⟨max (2 * c53_prodRatio a N0 K1)
      ((Finset.range K1).sup' hne (fun j => c53_prodRatio a N0 j)), fun j => ?_⟩
  rcases lt_or_ge j K1 with hj | hj
  · exact le_trans (Finset.le_sup' (f := fun i => c53_prodRatio a N0 i)
      (Finset.mem_range.mpr hj)) (le_max_right _ _)
  · have hK1_2c : 2 * c + 1 ≤ K1 := le_max_right K0 (2 * c + 1)
    have hgj_pos : 0 < c72_invSqBarrier c j :=
      lt_trans zero_lt_one (c72_invSqBarrier_gt_one c j (le_trans hK1_2c hj))
    have hgj_le : c72_invSqBarrier c j ≤ 2 :=
      c72_invSqBarrier_le_two c j (le_trans hK1_2c hj)
    have hgK1_gt : 1 < c72_invSqBarrier c K1 := c72_invSqBarrier_gt_one c K1 hK1_2c
    have hdiv := c72_prodRatio_div_barrier_le a N0 K0 c hpos hrate (j - K1)
    rw [Nat.add_sub_cancel' hj] at hdiv
    have hQK1_pos : 0 < c53_prodRatio a N0 K1 := c53_prodRatio_pos a N0 K1 hpos
    have hQ_div_le : c53_prodRatio a N0 K1 / c72_invSqBarrier c K1 ≤ c53_prodRatio a N0 K1 := by
      rw [div_le_iff₀ (lt_trans zero_lt_one hgK1_gt)]
      nlinarith
    have hQj_le : c53_prodRatio a N0 j ≤ 2 * c53_prodRatio a N0 K1 := by
      have h1 : c53_prodRatio a N0 j ≤ c53_prodRatio a N0 K1 * c72_invSqBarrier c j :=
        (div_le_iff₀ hgj_pos).mp (le_trans hdiv hQ_div_le)
      nlinarith
    exact le_trans hQj_le (le_max_left _ _)

private lemma c72_target_of_one_sided_inv_sq_rate
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 K0 c : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hrate : ∀ k ≥ K0,
      ((k + 1 : ℚ) ^ 2 - (c : ℚ)) * (a (N0 + k) : ℚ) ^ 2 ≤
        (k + 1 : ℚ) ^ 2 * (a (N0 + k + 1) : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  obtain ⟨B, hB⟩ := c72_prodRatio_bdd_of_one_sided_inv_sq_rate a N0 K0 c hpos hrate
  exact (c72_target_iff_liminf_prodRatio_bdd a ha r0 hsum htend N0 hpos).mpr
    ⟨B, fun K => ⟨K, le_refl K, hB K⟩⟩

private lemma c72_target_of_summable_one_sided_inv_sq_rate
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 K0 c : ℕ) (hpos : ∀ k, 0 < a (N0 + k))
    (hrate : ∀ k ≥ K0,
      ((k + 1 : ℚ) ^ 2 - (c : ℚ)) * (a (N0 + k) : ℚ) ^ 2 ≤
        (k + 1 : ℚ) ^ 2 * (a (N0 + k + 1) : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  c72_target_of_one_sided_inv_sq_rate a ha _ (c18_hasSum_real_of_rat_summable a hsum)
    htend N0 K0 c hpos hrate

private lemma c72_pos_of_strictMono_add_one (a : ℕ → ℕ) (ha : StrictMono a) (k : ℕ) :
    0 < a (1 + k) := by
  have h : a 0 < a (1 + k) := ha (by omega)
  omega

lemma c72_target_iff_summable_liminf_lcm_div_bdd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, (c67_prefixLcm a N0 j : ℚ) ≤ B * (a (N0 + j) : ℚ) :=
  c72_target_iff_liminf_lcm_div_bdd a ha _ (c18_hasSum_real_of_rat_summable a hsum) htend N0 hpos

lemma c72_target_iff_summable_liminf_prodRatio_bdd
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ B : ℚ, ∀ K : ℕ, ∃ j ≥ K, c53_prodRatio a N0 j ≤ B :=
  c72_target_iff_liminf_prodRatio_bdd a ha _ (c18_hasSum_real_of_rat_summable a hsum) htend N0 hpos

lemma c72_target_of_summable_one_sided_inv_sq_rate_unshifted
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (K0 c : ℕ)
    (hrate : ∀ n ≥ K0,
      ((n : ℚ) ^ 2 - (c : ℚ)) * (a n : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 * (a (n + 1) : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  refine c72_target_of_summable_one_sided_inv_sq_rate a ha htend hsum 1 K0 c
    (c72_pos_of_strictMono_add_one a ha) (fun k hk => ?_)
  have h := hrate (k + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at h
  rw [add_comm 1 k]
  exact h

private lemma c73_sylvester_step_of_tail_eq_inv_pred
    (a : ℕ → ℕ) (r0 : ℚ) (k : ℕ)
    (h8_0 : 8 ≤ a k) (h8_1 : 8 ≤ a (k + 1)) (h8_2 : 8 ≤ a (k + 2))
    (hlo_1 : 3 * a (k + 1) ^ 2 ≤ 4 * a (k + 2))
    (hlo_2 : 3 * a (k + 2) ^ 2 ≤ 4 * a (k + 3))
    (hrpos : 0 < c18_tail_rat a r0 (k + 2))
    (hrup : c18_tail_rat a r0 (k + 3) ≤ 2 / (a (k + 3) : ℚ))
    (hrk : c18_tail_rat a r0 k = 1 / ((a k : ℚ) - 1)) :
    a (k + 1) = a k ^ 2 - a k + 1 ∧
      c18_tail_rat a r0 (k + 1) = 1 / ((a (k + 1) : ℚ) - 1) := by
  have ha0 : (8 : ℚ) ≤ (a k : ℚ) := by exact_mod_cast h8_0
  have ha1 : (8 : ℚ) ≤ (a (k + 1) : ℚ) := by exact_mod_cast h8_1
  have ha2 : (8 : ℚ) ≤ (a (k + 2) : ℚ) := by exact_mod_cast h8_2
  have h6 : 6 * a (k + 2) ≤ a (k + 3) := by nlinarith
  have ha3 : (6 : ℚ) * (a (k + 2) : ℚ) ≤ (a (k + 3) : ℚ) := by exact_mod_cast h6
  have ha0_ne : (a k : ℚ) ≠ 0 := by linarith
  have ha01_ne : (a k : ℚ) - 1 ≠ 0 := by linarith
  have ha1_ne : (a (k + 1) : ℚ) ≠ 0 := by linarith
  have hr1 : c18_tail_rat a r0 (k + 1) = 1 / ((a k : ℚ) * ((a k : ℚ) - 1)) := by
    rw [c70_tail_rat_step, hrk]; field_simp; ring
  have hr2 : c18_tail_rat a r0 (k + 2) =
      ((a (k + 1) : ℚ) - (a k : ℚ) * ((a k : ℚ) - 1)) /
        ((a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1)) := by
    rw [c70_tail_rat_step, hr1]; field_simp
  have hden_pos : 0 < (a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hnum_pos : 0 < (a (k + 1) : ℚ) - (a k : ℚ) * ((a k : ℚ) - 1) := by
    rw [hr2, div_pos_iff_of_pos_right hden_pos] at hrpos; exact hrpos
  have hle_ak : a k ≤ a k ^ 2 := by nlinarith
  have hcast_sub : ((a k ^ 2 - a k : ℕ) : ℚ) = (a k : ℚ) * ((a k : ℚ) - 1) := by
    rw [Nat.cast_sub hle_ak]; push_cast; ring
  have hgt : a k ^ 2 - a k < a (k + 1) := by
    exact_mod_cast (by linarith : ((a k ^ 2 - a k : ℕ) : ℚ) < (a (k + 1) : ℚ))
  have hr2_step : c18_tail_rat a r0 (k + 2) =
      1 / (a (k + 2) : ℚ) + c18_tail_rat a r0 (k + 3) := by
    have h := c70_tail_rat_step a r0 (k + 2); linarith
  have h2_div : 2 / (a (k + 3) : ℚ) ≤ 1 / (3 * (a (k + 2) : ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hlo1_q : 3 * (a (k + 1) : ℚ) ^ 2 ≤ 4 * (a (k + 2) : ℚ) := by exact_mod_cast hlo_1
  have h4_div : 4 / (3 * (a (k + 2) : ℚ)) ≤ 16 / (9 * (a (k + 1) : ℚ) ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have h16_lt : 16 / (9 * (a (k + 1) : ℚ) ^ 2) < 2 / (a (k + 1) : ℚ) ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hr2_lt : c18_tail_rat a r0 (k + 2) < 2 / (a (k + 1) : ℚ) ^ 2 := by
    have hsum_le : 1 / (a (k + 2) : ℚ) + 2 / (a (k + 3) : ℚ) ≤ 4 / (3 * (a (k + 2) : ℚ)) := by
      have : 1 / (a (k + 2) : ℚ) + 1 / (3 * (a (k + 2) : ℚ)) = 4 / (3 * (a (k + 2) : ℚ)) := by
        have : (a (k + 2) : ℚ) ≠ 0 := by linarith
        field_simp; ring
      linarith
    linarith
  have hnot_ge : ¬ (a k ^ 2 - a k + 2 ≤ a (k + 1)) := by
    intro hge
    have hge_q : ((a k ^ 2 - a k + 2 : ℕ) : ℚ) ≤ (a (k + 1) : ℚ) := by exact_mod_cast hge
    rw [Nat.cast_add, Nat.cast_ofNat, hcast_sub] at hge_q
    have h2_le : 2 / ((a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1)) ≤
        c18_tail_rat a r0 (k + 2) := by
      rw [hr2]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)
    have hprod_lt : (a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1) < (a (k + 1) : ℚ) ^ 2 := by
      have hm := mul_lt_mul_of_pos_left (by linarith : (a k : ℚ) * ((a k : ℚ) - 1) < (a (k + 1) : ℚ))
        (by linarith : (0 : ℚ) < (a (k + 1) : ℚ))
      linarith
    have h2_lt : 2 / (a (k + 1) : ℚ) ^ 2 <
        2 / ((a (k + 1) : ℚ) * (a k : ℚ) * ((a k : ℚ) - 1)) := by
      rw [div_lt_div_iff₀ (by positivity) hden_pos]; linarith
    linarith
  have heq : a (k + 1) = a k ^ 2 - a k + 1 := by omega
  refine ⟨heq, ?_⟩
  rw [hr1]
  have hsub1 : (a (k + 1) : ℚ) - 1 = (a k : ℚ) * ((a k : ℚ) - 1) := by
    rw [heq, Nat.cast_add, Nat.cast_one, hcast_sub]; ring
  rw [hsub1]

lemma c73_eventually_sylvester_of_tail_eq_inv_pred
    (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    ∃ J2 : ℕ, ∀ k ≥ J2,
      c18_tail_rat a r0 k = 1 / ((a k : ℚ) - 1) →
        ∀ n ≥ k, a (n + 1) = a n ^ 2 - a n + 1 := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  rcases c70_eventually_tail_rat_le_two_div a ha r0 hsum htend 0 with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun k hk hrk => ?_⟩
  have hstep : ∀ m ≥ k,
      c18_tail_rat a r0 m = 1 / ((a m : ℚ) - 1) →
        a (m + 1) = a m ^ 2 - a m + 1 ∧
          c18_tail_rat a r0 (m + 1) = 1 / ((a (m + 1) : ℚ) - 1) := by
    intro m hm hrm
    have h0 := hN1 m (by omega)
    have h1 := hN1 (m + 1) (by omega)
    have h2 := hN1 (m + 2) (by omega)
    have hrp := c54_tail_rat_pos a r0 hsum (m + 2) (by omega)
    have hru : c18_tail_rat a r0 (m + 3) ≤ 2 / (a (m + 3) : ℚ) := by
      have h := hN2 (m + 3) (by omega); rwa [zero_add] at h
    exact c73_sylvester_step_of_tail_eq_inv_pred a r0 m h0.1 h1.1 h2.1 h1.2.1 h2.2.1 hrp hru hrm
  have htail : ∀ d : ℕ, c18_tail_rat a r0 (k + d) = 1 / ((a (k + d) : ℚ) - 1) := by
    intro d
    induction d with
    | zero => simpa only [add_zero] using hrk
    | succ d ih => exact (hstep (k + d) (by omega) ih).2
  intro n hn
  have hprev : k + (n - k) = n := by omega
  have hrm : c18_tail_rat a r0 n = 1 / ((a n : ℚ) - 1) := by
    rw [← hprev]; exact htail (n - k)
  exact (hstep n hn hrm).1

def c73_sylDefect (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  (a (n + 1) : ℤ) - ((a n : ℤ) ^ 2 - (a n : ℤ) + 1)

def c73_lockInt (a : ℕ → ℕ) (r0 : ℚ) (n : ℕ) : ℤ :=
  (c18_tail_rat a r0 n).num * ((a n : ℤ) - 1) - ((c18_tail_rat a r0 n).den : ℤ)

private lemma c73_lockInt_cast_eq (a : ℕ → ℕ) (r0 : ℚ) (n : ℕ)
    (ha0 : 0 < a n) (ha1 : 0 < a (n + 1)) :
    (c73_lockInt a r0 n : ℚ) =
      ((c18_tail_rat a r0 n).den : ℚ) *
        (-(((c73_sylDefect a n : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))) +
          ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2)) := by
  have ha0_ne : (a n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha0)
  have ha1_ne : (a (n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha1)
  have hden_ne : ((c18_tail_rat a r0 n).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (c18_tail_rat a r0 n).den_nz
  have hnum : ((c18_tail_rat a r0 n).num : ℚ) =
      c18_tail_rat a r0 n * ((c18_tail_rat a r0 n).den : ℚ) :=
    (div_eq_iff hden_ne).mp (Rat.num_div_den (c18_tail_rat a r0 n))
  have hr_eq : c18_tail_rat a r0 n =
      1 / (a n : ℚ) + 1 / (a (n + 1) : ℚ) + c18_tail_rat a r0 (n + 2) := by
    have h1 := c70_tail_rat_step a r0 n
    have h2 := c70_tail_rat_step a r0 (n + 1)
    linarith
  simp only [c73_lockInt, c73_sylDefect, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_add, Int.cast_pow, Int.cast_one]
  rw [hnum, hr_eq]
  field_simp
  ring

private lemma c73_natAbs_cast_rat (z : ℤ) : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
  rcases Int.natAbs_eq z with h | h
  · have hq : (z : ℚ) = ((z.natAbs : ℕ) : ℚ) := by
      have h' := congrArg (fun t : ℤ => (t : ℚ)) h
      simpa only [Int.cast_natCast] using h'
    rw [hq, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hq : (z : ℚ) = -((z.natAbs : ℕ) : ℚ) := by
      have h' := congrArg (fun t : ℤ => (t : ℚ)) h
      simpa only [Int.cast_neg, Int.cast_natCast] using h'
    rw [hq, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma c73_abs_int_defect_le (a : ℕ → ℕ) (ha : StrictMono a) (r0 : ℚ)
    (hsum : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ))
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N0 : ℕ) (hpos : ∀ k, 0 < a (N0 + k)) :
    ∀ᶠ j in Filter.atTop,
      (c73_lockInt a r0 (N0 + j)).natAbs * a (N0 + j) * a (N0 + j + 1) ≤
        9 * (c18_tail_rat a r0 N0).den *
          ((c73_sylDefect a (N0 + j)).natAbs + 1) * c67_prefixLcm a N0 j := by
  rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
  rcases c70_eventually_tail_rat_le_two_div a ha r0 hsum htend N0 with ⟨N2, hN2⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N1 N2, fun j hj => ?_⟩
  set n := N0 + j
  have h0 := hN1 n (by omega)
  have h1 := hN1 (n + 1) (by omega)
  have ha0 : 0 < a n := by omega
  have ha1 : 0 < a (n + 1) := by omega
  have ha2 : 0 < a (n + 2) := by
    have : 0 < a (N0 + (j + 2)) := hpos (j + 2)
    simpa only [n, add_assoc] using this
  have hprod_pos : (0 : ℚ) < (a n : ℚ) * (a (n + 1) : ℚ) := by positivity
  have hden_le_nat : (c18_tail_rat a r0 n).den ≤
      (c18_tail_rat a r0 N0).den * c67_prefixLcm a N0 j :=
    Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (c70_prefixLcm_pos a N0 hpos j))
      (c67_tail_den_dvd_mul_prefixLcm a r0 N0 j hpos)
  have hden_le : ((c18_tail_rat a r0 n).den : ℚ) ≤
      ((c18_tail_rat a r0 N0).den : ℚ) * (c67_prefixLcm a N0 j : ℚ) := by exact_mod_cast hden_le_nat
  have hscale_nat : a n ^ 2 * a (n + 1) ≤ 2 * a (n + 2) := by
    have h9 : 9 * (a n ^ 2 * a (n + 1)) ≤ 16 * a (n + 2) := by
      have ha_sq : 3 * a n ^ 2 * a (n + 1) ≤ 4 * a (n + 1) * a (n + 1) :=
        Nat.mul_le_mul_right (a (n + 1)) h0.2.1
      nlinarith [h1.2.1]
    omega
  have hscale : (a n : ℚ) ^ 2 * (a (n + 1) : ℚ) ≤ 2 * (a (n + 2) : ℚ) := by exact_mod_cast hscale_nat
  have hr2_pos : 0 < c18_tail_rat a r0 (n + 2) := c54_tail_rat_pos a r0 hsum (n + 2) ha2
  have hr2_le : c18_tail_rat a r0 (n + 2) ≤ 2 / (a (n + 2) : ℚ) := by
    have h := hN2 (j + 2) (by omega)
    simpa only [n, add_assoc] using h
  have hterm2_nonneg : 0 ≤ ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2) := by
    have : (1 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast (by omega : 1 ≤ a n)
    exact mul_nonneg (by linarith) (le_of_lt hr2_pos)
  have hterm2_le : ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2) ≤
      4 / ((a n : ℚ) * (a (n + 1) : ℚ)) := by
    have hstep1 : ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2) ≤
        (a n : ℚ) * (2 / (a (n + 2) : ℚ)) := by
      calc ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2)
          ≤ (a n : ℚ) * c18_tail_rat a r0 (n + 2) := by nlinarith
        _ ≤ (a n : ℚ) * (2 / (a (n + 2) : ℚ)) :=
            mul_le_mul_of_nonneg_left hr2_le (Nat.cast_nonneg _)
    have hstep2 : (a n : ℚ) * (2 / (a (n + 2) : ℚ)) ≤ 4 / ((a n : ℚ) * (a (n + 1) : ℚ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hprod_pos]
      nlinarith
    linarith
  have hinner : |-(((c73_sylDefect a n : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))) +
      ((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2)| ≤
      9 * (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ)) := by
    have htri := abs_add_le
      (-(((c73_sylDefect a n : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))))
      (((a n : ℚ) - 1) * c18_tail_rat a r0 (n + 2))
    rw [abs_neg, abs_div, abs_of_pos hprod_pos, abs_of_nonneg hterm2_nonneg] at htri
    have hd_tri : |(c73_sylDefect a n : ℚ) + 1| ≤ ((c73_sylDefect a n).natAbs : ℚ) + 1 := by
      have h := abs_add_le (c73_sylDefect a n : ℚ) (1 : ℚ)
      rw [abs_one, ← c73_natAbs_cast_rat] at h
      exact h
    have hdiv1 : |(c73_sylDefect a n : ℚ) + 1| / ((a n : ℚ) * (a (n + 1) : ℚ)) ≤
        (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ)) :=
      div_le_div_of_nonneg_right hd_tri (le_of_lt hprod_pos)
    have hsum_le : (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ)) +
        4 / ((a n : ℚ) * (a (n + 1) : ℚ)) ≤
        9 * (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ)) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hprod_pos)
      have : (0 : ℚ) ≤ ((c73_sylDefect a n).natAbs : ℚ) := Nat.cast_nonneg _
      linarith
    linarith
  have habs_lock : ((c73_lockInt a r0 n).natAbs : ℚ) ≤
      ((c18_tail_rat a r0 n).den : ℚ) *
        (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))) := by
    rw [c73_natAbs_cast_rat, c73_lockInt_cast_eq a r0 n ha0 ha1, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
  have hmul_q : ((c73_lockInt a r0 n).natAbs : ℚ) * (a n : ℚ) * (a (n + 1) : ℚ) ≤
      9 * ((c18_tail_rat a r0 N0).den : ℚ) *
        (((c73_sylDefect a n).natAbs : ℚ) + 1) * (c67_prefixLcm a N0 j : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right habs_lock (le_of_lt hprod_pos)
    have hcancel : ((c18_tail_rat a r0 n).den : ℚ) *
        (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1) / ((a n : ℚ) * (a (n + 1) : ℚ))) *
        ((a n : ℚ) * (a (n + 1) : ℚ)) =
        ((c18_tail_rat a r0 n).den : ℚ) * (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1)) := by
      have hp_ne : (a n : ℚ) * (a (n + 1) : ℚ) ≠ 0 := ne_of_gt hprod_pos
      field_simp
    rw [hcancel] at h1
    have h2 : ((c18_tail_rat a r0 n).den : ℚ) * (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1)) ≤
        (((c18_tail_rat a r0 N0).den : ℚ) * (c67_prefixLcm a N0 j : ℚ)) *
          (9 * (((c73_sylDefect a n).natAbs : ℚ) + 1)) :=
      mul_le_mul_of_nonneg_right hden_le (by positivity)
    linarith
  exact_mod_cast hmul_q

private lemma c73_eventually_const_mul_pow_lt_pow (C r1 r2 : ℚ) (hr1 : 0 < r1) (hlt : r1 < r2) :
    ∃ N : ℕ, ∀ n ≥ N, C * r1 ^ n < r2 ^ n := by
  set δ : ℚ := (r2 - r1) / r1
  have hδ : 0 < δ := div_pos (by linarith) hr1
  rcases exists_nat_gt (C / δ) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hbern := c70_bernoulli_rat δ (le_of_lt hδ) n
  have h1d : 1 + δ = r2 / r1 := by
    simp only [δ]; field_simp; ring
  rw [h1d, div_pow] at hbern
  have hr1_pow_pos : 0 < r1 ^ n := pow_pos hr1 n
  have hC_lt : C < 1 + (n : ℚ) * δ := by
    have hN_le : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hC_lt_nd : C < (n : ℚ) * δ := by
      have h1 : C / δ < (n : ℚ) := lt_of_lt_of_le hN hN_le
      exact (div_lt_iff₀ hδ).mp h1
    linarith
  have hC_div : C < r2 ^ n / r1 ^ n := lt_of_lt_of_le hC_lt hbern
  exact (lt_div_iff₀ hr1_pow_pos).mp hC_div

private lemma c73_eventually_sylvester_or_defect_exp_repulsion
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ q : ℚ, 1 < q → ∀ᶠ n in Filter.atTop,
      (a (n + 1) : ℚ) / q ^ n < |(c73_sylDefect a n : ℚ)|) := by
  by_cases hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1
  · exact Or.inl hsyl
  · refine Or.inr (fun q hq => ?_)
    set r0 : ℚ := tsum (fun n => (1 : ℚ) / (a n : ℚ))
    have hr0 : HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r0 : ℝ) :=
      c18_hasSum_real_of_rat_summable a hsum
    have hpos : ∀ k, 0 < a (1 + k) := c72_pos_of_strictMono_add_one a ha
    rcases c73_eventually_sylvester_of_tail_eq_inv_pred a ha r0 hr0 htend with ⟨J2, hJ2⟩
    rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N1, hN1⟩
    have habs := c73_abs_int_defect_le a ha r0 hr0 htend 1 hpos
    rw [Filter.eventually_atTop] at habs
    rcases habs with ⟨J1, hJ1⟩
    set ε : ℚ := (q - 1) / 2
    have hε : 0 < ε := by simp only [ε]; linarith
    rcases c69_prodRatio_subexp a htend 1 hpos ε hε with ⟨A, hA_pos, hA_bd⟩
    set y0 : ℕ := (c18_tail_rat a r0 1).den
    rcases c73_eventually_const_mul_pow_lt_pow (18 * (y0 : ℚ) * A) (1 + ε) q
      (by linarith) (by simp only [ε]; linarith) with ⟨J3, hJ3⟩
    have hexp := c70_eventually_exp_le_seq a ha htend 1 q hq
    rw [Filter.eventually_atTop] at hexp
    rcases hexp with ⟨J4, hJ4⟩
    rw [Filter.eventually_atTop]
    refine ⟨1 + max (max J1 J2) (max (max N1 J3) J4), fun n hn => ?_⟩
    set j := n - 1
    have hnj : 1 + j = n := by omega
    have hj1 : J1 ≤ j := by omega
    have hj2 : J2 ≤ 1 + j := by omega
    have hjn1 : N1 ≤ 1 + j := by omega
    have hj3 : J3 ≤ j := by omega
    have hj4 : J4 ≤ j := by omega
    have hlock_pos : 1 ≤ (c73_lockInt a r0 (1 + j)).natAbs := by
      by_contra hlt
      have hnat0 : (c73_lockInt a r0 (1 + j)).natAbs = 0 := by omega
      have hzero : c73_lockInt a r0 (1 + j) = 0 := Int.natAbs_eq_zero.mp hnat0
      have h0 : (c73_lockInt a r0 (1 + j) : ℚ) = 0 := by exact_mod_cast hzero
      simp only [c73_lockInt, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h0
      have hden_ne : ((c18_tail_rat a r0 (1 + j)).den : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (c18_tail_rat a r0 (1 + j)).den_nz
      have ha_sub_ne : (a (1 + j) : ℚ) - 1 ≠ 0 := by
        have : (8 : ℚ) ≤ (a (1 + j) : ℚ) := by exact_mod_cast (hN1 (1 + j) hjn1).1
        linarith
      have hr_eq : c18_tail_rat a r0 (1 + j) = 1 / ((a (1 + j) : ℚ) - 1) := by
        rw [← Rat.num_div_den (c18_tail_rat a r0 (1 + j))]
        field_simp
        linarith
      exact hsyl (Filter.eventually_atTop.mpr ⟨1 + j + 1, fun m hm => by
        have hm1 : (m - 1) + 1 = m := by omega
        have heq := hJ2 (1 + j) hj2 hr_eq (m - 1) (by omega)
        rwa [hm1] at heq⟩)
    have hbd_nat : a (1 + j) * a (1 + j + 1) ≤
        9 * y0 * ((c73_sylDefect a (1 + j)).natAbs + 1) * c67_prefixLcm a 1 j := by
      have h1 := hJ1 j hj1
      have hmul : a (1 + j) * a (1 + j + 1) ≤
          (c73_lockInt a r0 (1 + j)).natAbs * a (1 + j) * a (1 + j + 1) := by
        have hm := Nat.mul_le_mul_right (a (1 + j) * a (1 + j + 1)) hlock_pos
        simpa only [one_mul, mul_assoc] using hm
      exact le_trans hmul h1
    have hbd_q : (a (1 + j) : ℚ) * (a (1 + j + 1) : ℚ) ≤
        9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1) * (c67_prefixLcm a 1 j : ℚ) := by
      exact_mod_cast hbd_nat
    have hlcm_le : (c67_prefixLcm a 1 j : ℚ) ≤ (a (1 + j) : ℚ) * c53_prodRatio a 1 j := by
      have ha1_ge : (1 : ℚ) ≤ (a 1 : ℚ) := by exact_mod_cast hpos 0
      have h1 : (c67_prefixLcm a 1 j : ℚ) ≤ (c67_prefixLcm a 1 j : ℚ) * (a 1 : ℚ) := by
        nlinarith [Nat.cast_nonneg (α := ℚ) (c67_prefixLcm a 1 j)]
      exact le_trans h1 (c71_prefixLcm_le_seq_mul_prodRatio a 1 hpos j)
    have ha_pos_q : (0 : ℚ) < (a (1 + j) : ℚ) := by exact_mod_cast hpos j
    have ha1_le_prod : (a (1 + j + 1) : ℚ) ≤
        9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1) * c53_prodRatio a 1 j := by
      have hmul : (a (1 + j) : ℚ) * (a (1 + j + 1) : ℚ) ≤
          (a (1 + j) : ℚ) * (9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1) *
            c53_prodRatio a 1 j) := by
        have hstep := mul_le_mul_of_nonneg_left hlcm_le
          (by positivity : 0 ≤ 9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1))
        linarith
      exact le_of_mul_le_mul_left hmul ha_pos_q
    have ha1_le_exp : (a (1 + j + 1) : ℚ) ≤
        9 * (y0 : ℚ) * A * (1 + ε) ^ j * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1) := by
      have hstep := mul_le_mul_of_nonneg_left (hA_bd j)
        (by positivity : 0 ≤ 9 * (y0 : ℚ) * (((c73_sylDefect a (1 + j)).natAbs : ℚ) + 1))
      linarith
    have hpow_lt : 18 * (y0 : ℚ) * A * (1 + ε) ^ j < q ^ j := hJ3 j hj3
    have hq_lt_a1 : q ^ j < (a (1 + j + 1) : ℚ) := by
      have hle : q ^ j ≤ (a (1 + j) : ℚ) := hJ4 j hj4
      have hlt : (a (1 + j) : ℚ) < (a (1 + j + 1) : ℚ) := by
        exact_mod_cast ha (Nat.lt_succ_self (1 + j))
      exact lt_of_le_of_lt hle hlt
    have hd_pos_nat : 1 ≤ (c73_sylDefect a (1 + j)).natAbs := by
      by_contra h0
      have hd0 : (c73_sylDefect a (1 + j)).natAbs = 0 := by omega
      rw [hd0, Nat.cast_zero, zero_add, mul_one] at ha1_le_exp
      have hnonneg : 0 ≤ 9 * (y0 : ℚ) * A * (1 + ε) ^ j := by positivity
      linarith
    have hd_pos_q : (1 : ℚ) ≤ ((c73_sylDefect a (1 + j)).natAbs : ℚ) := by exact_mod_cast hd_pos_nat
    have ha1_lt_q : (a (1 + j + 1) : ℚ) < q ^ j * ((c73_sylDefect a (1 + j)).natAbs : ℚ) := by
      have hle2 : (a (1 + j + 1) : ℚ) ≤
          18 * (y0 : ℚ) * A * (1 + ε) ^ j * ((c73_sylDefect a (1 + j)).natAbs : ℚ) := by
        have hnonneg : 0 ≤ 9 * (y0 : ℚ) * A * (1 + ε) ^ j := by positivity
        nlinarith
      have hlt2 := mul_lt_mul_of_pos_right hpow_lt (by linarith : (0 : ℚ) < ((c73_sylDefect a (1 + j)).natAbs : ℚ))
      exact lt_of_le_of_lt hle2 hlt2
    have hqj_lt : q ^ j < q ^ (1 + j) := by
      rw [add_comm, pow_succ]
      have : 0 < q ^ j := pow_pos (by linarith) j
      nlinarith
    have ha1_lt_qn : (a (1 + j + 1) : ℚ) < q ^ (1 + j) * |(c73_sylDefect a (1 + j) : ℚ)| := by
      rw [← c73_natAbs_cast_rat]
      have hlt3 := mul_lt_mul_of_pos_right hqj_lt (by linarith : (0 : ℚ) < ((c73_sylDefect a (1 + j)).natAbs : ℚ))
      exact lt_trans ha1_lt_q hlt3
    rw [hnj] at ha1_lt_qn
    exact (div_lt_iff₀ (pow_pos (by linarith) n)).mpr (by linarith)

lemma c73_eventually_sylvester_or_exp_repulsion
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ q : ℚ, 1 < q → ∀ᶠ n in Filter.atTop,
      (1 : ℚ) / q ^ n < |(a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1|) := by
  rcases c73_eventually_sylvester_or_defect_exp_repulsion a ha htend hsum with hsyl | hdef
  · exact Or.inl hsyl
  · refine Or.inr (fun q hq => ?_)
    set q0 : ℚ := (1 + q) / 2
    have hq0 : 1 < q0 := by simp only [q0]; linarith
    have hq0_lt : q0 < q := by simp only [q0]; linarith
    have hdef0 := hdef q0 hq0
    rw [Filter.eventually_atTop] at hdef0
    rcases hdef0 with ⟨N1, hN1⟩
    rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N2, hN2⟩
    have hexp := c70_eventually_exp_le_seq a ha htend 0 (4 * q0) (by linarith)
    rw [Filter.eventually_atTop] at hexp
    rcases hexp with ⟨N3, hN3⟩
    rcases c73_eventually_const_mul_pow_lt_pow 4 q0 q (by linarith) hq0_lt with ⟨N4, hN4⟩
    rw [Filter.eventually_atTop]
    refine ⟨max (max N1 N2) (max (max N3 N4) 1), fun n hn => ?_⟩
    have hsand := hN2 n (by omega)
    have ha_ge8 : (8 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast hsand.1
    have ha_pos : (0 : ℚ) < (a n : ℚ) := by linarith
    have ha_sq_pos : (0 : ℚ) < (a n : ℚ) ^ 2 := by positivity
    have hq0_pow_pos : (0 : ℚ) < q0 ^ n := pow_pos (by linarith) n
    have hq_pow_pos : (0 : ℚ) < q ^ n := pow_pos (by linarith) n
    have h34 : 3 * (a n : ℚ) ^ 2 ≤ 4 * (a (n + 1) : ℚ) := by exact_mod_cast hsand.2.1
    have hdef_n : (a (n + 1) : ℚ) / q0 ^ n < |(c73_sylDefect a n : ℚ)| := hN1 n (by omega)
    have hdef_div : (1 : ℚ) / (2 * q0 ^ n) < |(c73_sylDefect a n : ℚ)| / (a n : ℚ) ^ 2 := by
      have h1 : (a (n + 1) : ℚ) / (q0 ^ n * (a n : ℚ) ^ 2) <
          |(c73_sylDefect a n : ℚ)| / (a n : ℚ) ^ 2 := by
        rw [← div_div]
        exact div_lt_div_of_pos_right hdef_n ha_sq_pos
      have h2 : (1 : ℚ) / (2 * q0 ^ n) ≤ (a (n + 1) : ℚ) / (q0 ^ n * (a n : ℚ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact lt_of_le_of_lt h2 h1
    have hid : ((a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1) + ((a n : ℚ) - 1) / (a n : ℚ) ^ 2 =
        (c73_sylDefect a n : ℚ) / (a n : ℚ) ^ 2 := by
      simp only [c73_sylDefect, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one]
      have ha_ne : (a n : ℚ) ≠ 0 := ne_of_gt ha_pos
      field_simp
      ring
    have htri : |(c73_sylDefect a n : ℚ)| / (a n : ℚ) ^ 2 ≤
        |(a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1| + 1 / (a n : ℚ) := by
      have h1 := abs_add_le ((a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1)
        (((a n : ℚ) - 1) / (a n : ℚ) ^ 2)
      rw [hid, abs_div, abs_of_pos ha_sq_pos] at h1
      have h2 : |((a n : ℚ) - 1) / (a n : ℚ) ^ 2| ≤ 1 / (a n : ℚ) := by
        rw [abs_of_nonneg (div_nonneg (by linarith) (le_of_lt ha_sq_pos)),
          div_le_div_iff₀ ha_sq_pos ha_pos]
        nlinarith
      linarith
    have h4pow : 4 * q0 ^ n ≤ (a n : ℚ) := by
      have h1 : (4 * q0) ^ n ≤ (a n : ℚ) := by
        have h := hN3 n (by omega); rwa [zero_add] at h
      have h4le : (4 : ℚ) ≤ (4 : ℚ) ^ n := le_self_pow₀ (by norm_num) (by omega)
      have h2 : 4 * q0 ^ n ≤ (4 * q0) ^ n := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h4le (le_of_lt hq0_pow_pos)
      exact le_trans h2 h1
    have hinv_a : 1 / (a n : ℚ) ≤ 1 / (4 * q0 ^ n) := by
      rw [div_le_div_iff₀ ha_pos (by positivity)]
      linarith
    have hinv_q : (1 : ℚ) / q ^ n < 1 / (4 * q0 ^ n) := by
      rw [div_lt_div_iff₀ hq_pow_pos (by positivity)]
      have hlt := hN4 n (by omega)
      linarith
    have hsub : (1 : ℚ) / (2 * q0 ^ n) - 1 / (4 * q0 ^ n) = 1 / (4 * q0 ^ n) := by
      have hne : q0 ^ n ≠ 0 := ne_of_gt hq0_pow_pos
      field_simp
      ring
    linarith

private lemma c73_not_summable_of_exp_close_non_sylvester_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (q : ℚ) (hq : 1 < q)
    (hclose : ∀ N : ℕ, ∃ n ≥ N, |(a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1| ≤ (1 : ℚ) / q ^ n)
    (hnonsyl : ∀ N : ℕ, ∃ n ≥ N, a n ≠ a (n - 1) ^ 2 - a (n - 1) + 1) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  intro hsum
  rcases c73_eventually_sylvester_or_exp_repulsion a ha htend hsum with hsyl | hrep
  · rw [Filter.eventually_atTop] at hsyl
    rcases hsyl with ⟨N, hN⟩
    rcases hnonsyl N with ⟨n, hn, hne⟩
    exact hne (hN n hn)
  · have hq_ev := hrep q hq
    rw [Filter.eventually_atTop] at hq_ev
    rcases hq_ev with ⟨N, hN⟩
    rcases hclose N with ⟨n, hn, hle⟩
    exact not_lt_of_ge hle (hN n hn)

private lemma c73_eventually_sylvester_of_sylvester_step_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (hstep : ∀ N : ℕ, ∃ n ≥ N, a (n + 1) = a n ^ 2 - a n + 1) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c73_eventually_sylvester_or_defect_exp_repulsion a ha htend hsum with hsyl | hrep
  · exact hsyl
  · exfalso
    have h2 := hrep 2 (by norm_num)
    rw [Filter.eventually_atTop] at h2
    rcases h2 with ⟨N, hN⟩
    rcases hstep (max N 1) with ⟨n, hn, heq⟩
    have hd0 : c73_sylDefect a n = 0 := by
      have ha_le : a n ≤ a n ^ 2 := by nlinarith
      have hcast : (a (n + 1) : ℤ) = (a n : ℤ) ^ 2 - (a n : ℤ) + 1 := by
        rw [heq, Nat.cast_add, Nat.cast_sub ha_le]; push_cast; ring
      simp only [c73_sylDefect, hcast, sub_self]
    have hlt := hN n (by omega)
    rw [hd0, Int.cast_zero, abs_zero] at hlt
    have hnonneg : (0 : ℚ) ≤ (a (n + 1) : ℚ) / (2 : ℚ) ^ n := by positivity
    linarith

lemma c73_not_summable_of_exact_sq_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsq : ∀ N : ℕ, ∃ n ≥ N, a (n + 1) = a n ^ 2) :
    ¬ Summable (fun n => (1 : ℚ) / (a n : ℚ)) := by
  refine c73_not_summable_of_exp_close_non_sylvester_io a ha htend 2 (by norm_num) ?_ ?_
  · intro N
    rcases hsq (max N 1) with ⟨n, hn, heq⟩
    refine ⟨n, by omega, ?_⟩
    have ha_pos : 0 < a n := by
      have h := c72_pos_of_strictMono_add_one a ha (n - 1)
      have hn1 : 1 + (n - 1) = n := by omega
      rwa [hn1] at h
    have ha_ne : (a n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha_pos)
    have hratio : (a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1 = 0 := by
      rw [heq, Nat.cast_pow]
      field_simp
      ring
    rw [hratio, abs_zero]
    positivity
  · intro N
    rcases hsq (max N 2) with ⟨n, hn, heq⟩
    refine ⟨n + 1, by omega, ?_⟩
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub, heq]
    have ha_ge2 : 2 ≤ a n := by
      have h0 : 0 ≤ a 0 := Nat.zero_le _
      have h1 : a 0 < a 1 := ha (by omega)
      have h2 : a 1 < a 2 := ha (by omega)
      have h3 : a 2 ≤ a n := ha.monotone (by omega)
      omega
    have ha_le : a n ≤ a n ^ 2 := by nlinarith
    omega

lemma c73_target_iff_sylvester_step_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
    (∀ N : ℕ, ∃ n ≥ N, a (n + 1) = a n ^ 2 - a n + 1) := by
  constructor
  · intro hsyl N
    rw [Filter.eventually_atTop] at hsyl
    rcases hsyl with ⟨M, hM⟩
    refine ⟨max N M, le_max_left _ _, ?_⟩
    have h := hM (max N M + 1) (by omega)
    simpa only [Nat.add_sub_cancel] using h
  · exact c73_eventually_sylvester_of_sylvester_step_io a ha htend hsum

private lemma c73_eventually_sylvester_or_linear_repulsion
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ q : ℚ, 1 < q → ∀ᶠ n in Filter.atTop,
      (a n : ℚ) * q ^ n < |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2|) := by
  rcases c73_eventually_sylvester_or_defect_exp_repulsion a ha htend hsum with hsyl | hdef
  · exact Or.inl hsyl
  · refine Or.inr (fun q hq => ?_)
    have hdef2 := hdef 2 (by norm_num)
    rw [Filter.eventually_atTop] at hdef2
    rcases hdef2 with ⟨N1, hN1⟩
    rcases c17_quad_sandwich_of_tendsto_one a ha htend with ⟨N2, hN2⟩
    have hexp := c70_eventually_exp_le_seq a ha htend 0 (4 * q) (by linarith)
    rw [Filter.eventually_atTop] at hexp
    rcases hexp with ⟨N3, hN3⟩
    rw [Filter.eventually_atTop]
    refine ⟨max (max N1 N2) (max N3 2), fun n hn => ?_⟩
    have hsand := hN2 n (by omega)
    have ha_ge8 : (8 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast hsand.1
    have ha_pos : (0 : ℚ) < (a n : ℚ) := by linarith
    have h34 : 3 * (a n : ℚ) ^ 2 ≤ 4 * (a (n + 1) : ℚ) := by exact_mod_cast hsand.2.1
    have hdef_n : (a (n + 1) : ℚ) / (2 : ℚ) ^ n < |(c73_sylDefect a n : ℚ)| := hN1 n (by omega)
    have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := pow_pos (by norm_num) n
    have hqn_ge1 : (1 : ℚ) ≤ q ^ n := one_le_pow₀ (le_of_lt hq)
    have h2n_ge4 : (4 : ℚ) ≤ (2 : ℚ) ^ n := by
      calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
        _ ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4qn : 4 * (2 : ℚ) ^ n * q ^ n ≤ (a n : ℚ) := by
      have h1 : (4 * q) ^ n ≤ (a n : ℚ) := by
        have h := hN3 n (by omega); rwa [zero_add] at h
      have h4_eq : (4 * q) ^ n = (2 : ℚ) ^ n * (2 : ℚ) ^ n * q ^ n := by
        rw [mul_pow, show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
      have h2 : 4 * (2 : ℚ) ^ n * q ^ n ≤ (2 : ℚ) ^ n * (2 : ℚ) ^ n * q ^ n := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right h2n_ge4 (mul_nonneg (le_of_lt h2n_pos) (by linarith))
      linarith
    have hlow : 3 * ((a n : ℚ) * q ^ n) ≤ (a (n + 1) : ℚ) / (2 : ℚ) ^ n := by
      rw [le_div_iff₀ h2n_pos]
      have hstep : 3 * (a n : ℚ) * (4 * (2 : ℚ) ^ n * q ^ n) ≤ 3 * (a n : ℚ) * (a n : ℚ) :=
        mul_le_mul_of_nonneg_left h4qn (by linarith)
      have hmul_eq : 3 * (a n : ℚ) * (4 * (2 : ℚ) ^ n * q ^ n) =
          4 * (3 * ((a n : ℚ) * q ^ n) * (2 : ℚ) ^ n) := by ring
      have hsq : 3 * (a n : ℚ) * (a n : ℚ) = 3 * (a n : ℚ) ^ 2 := by ring
      linarith
    have htri : |(c73_sylDefect a n : ℚ)| ≤
        |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2| + (a n : ℚ) := by
      have hid : (c73_sylDefect a n : ℚ) =
          ((a (n + 1) : ℚ) - (a n : ℚ) ^ 2) + ((a n : ℚ) - 1) := by
        simp only [c73_sylDefect, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one]
        ring
      rw [hid]
      have h1 := abs_add_le ((a (n + 1) : ℚ) - (a n : ℚ) ^ 2) ((a n : ℚ) - 1)
      rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ (a n : ℚ) - 1)] at h1
      linarith
    have ha_le_aq : (a n : ℚ) ≤ (a n : ℚ) * q ^ n := by
      have := mul_le_mul_of_nonneg_left hqn_ge1 (le_of_lt ha_pos)
      linarith
    linarith

private lemma c73_eventually_sylvester_of_linear_defect_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (C : ℚ)
    (hlin : ∀ N : ℕ, ∃ n ≥ N, |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2| ≤ C * (a n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rcases c73_eventually_sylvester_or_linear_repulsion a ha htend hsum with hsyl | hrep
  · exact hsyl
  · exfalso
    have h2 := hrep 2 (by norm_num)
    rw [Filter.eventually_atTop] at h2
    rcases h2 with ⟨N1, hN1⟩
    rcases c73_eventually_const_mul_pow_lt_pow C 1 2 (by norm_num) (by norm_num) with ⟨N2, hN2⟩
    rcases hlin (max (max N1 N2) 1) with ⟨n, hn, hle⟩
    have hlt := hN1 n (by omega)
    have hC_lt : C < (2 : ℚ) ^ n := by
      have h := hN2 n (by omega)
      simpa only [one_pow, mul_one] using h
    have ha_pos : (0 : ℚ) < (a n : ℚ) := by
      have h := c72_pos_of_strictMono_add_one a ha (n - 1)
      have hn1 : 1 + (n - 1) = n := by omega
      rw [hn1] at h
      exact_mod_cast h
    have hmul : C * (a n : ℚ) < (a n : ℚ) * (2 : ℚ) ^ n := by
      rw [mul_comm C (a n : ℚ)]
      exact mul_lt_mul_of_pos_left hC_lt ha_pos
    linarith

lemma c73_target_iff_linear_defect_io
    (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
    (∃ C : ℚ, ∀ N : ℕ, ∃ n ≥ N, |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2| ≤ C * (a n : ℚ)) := by
  constructor
  · intro hsyl
    refine ⟨1, fun N => ?_⟩
    rw [Filter.eventually_atTop] at hsyl
    rcases hsyl with ⟨M, hM⟩
    refine ⟨max (max N M) 1, by omega, ?_⟩
    set n := max (max N M) 1
    have hsyl_n : a (n + 1) = a n ^ 2 - a n + 1 := by
      have h := hM (n + 1) (by omega)
      simpa only [Nat.add_sub_cancel] using h
    have ha_le : a n ≤ a n ^ 2 := by nlinarith
    have hq : (a (n + 1) : ℚ) = (a n : ℚ) ^ 2 - (a n : ℚ) + 1 := by
      rw [hsyl_n, Nat.cast_add, Nat.cast_sub ha_le]; push_cast; ring
    have hsub : (a (n + 1) : ℚ) - (a n : ℚ) ^ 2 = -((a n : ℚ) - 1) := by linarith
    have ha_ge1 : (1 : ℚ) ≤ (a n : ℚ) := by
      have h : n ≤ a n := ha.id_le n
      have h1 : 1 ≤ a n := by omega
      exact_mod_cast h1
    rw [hsub, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · rintro ⟨C, hlin⟩
    exact c73_eventually_sylvester_of_linear_defect_io a ha htend hsum C hlin

noncomputable def c74_ahoLogSeq (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log (a n : ℝ) / (2 : ℝ) ^ n

noncomputable def c74_ahoLogDiff (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  c74_ahoLogSeq a (k + 2) - c74_ahoLogSeq a (k + 1)

noncomputable def c74_ahoLogBase (a : ℕ → ℕ) : ℝ :=
  c74_ahoLogSeq a 1 + ∑' k : ℕ, c74_ahoLogDiff a k

noncomputable def c74_ahoBase (a : ℕ → ℕ) : ℝ :=
  Real.exp (c74_ahoLogBase a)

noncomputable def c74_ahoExcess (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log ((a n : ℝ) / (c74_ahoBase a) ^ (2 ^ n))

private lemma c74_ahoLogDiff_eq (a : ℕ → ℕ) (ha : StrictMono a) (k : ℕ) :
    c74_ahoLogDiff a k =
      Real.log ((a (k + 2) : ℝ) / (a (k + 1) : ℝ) ^ 2) / (2 : ℝ) ^ (k + 2) := by
  have h1 : (0 : ℝ) < (a (k + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.succ_pos k) (ha.id_le (k + 1))
  have h2 : (0 : ℝ) < (a (k + 2) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.succ_pos (k + 1)) (ha.id_le (k + 2))
  unfold c74_ahoLogDiff c74_ahoLogSeq
  rw [Real.log_div h2.ne' (pow_ne_zero 2 h1.ne'), Real.log_pow]
  push_cast
  have hpow : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 := by rw [pow_succ]
  rw [hpow]
  field_simp

private lemma c74_ahoExcess_eq_sub (a : ℕ → ℕ) (ha : StrictMono a) {n : ℕ} (hn : 1 ≤ n) :
    c74_ahoExcess a n = Real.log (a n : ℝ) - (2 : ℝ) ^ n * c74_ahoLogBase a := by
  have ha_pos : (0 : ℝ) < (a n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (ha.id_le n)
  unfold c74_ahoExcess c74_ahoBase
  rw [← Real.exp_nat_mul, Real.log_div ha_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
  push_cast
  rfl

private lemma c74_log_ratio_tendsto_zero (a : ℕ → ℕ)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k : ℕ => Real.log ((a (k + 2) : ℝ) / (a (k + 1) : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun k : ℕ => (a (k + 2) : ℝ) / (a (k + 1) : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
    have h := htend.comp (Filter.tendsto_add_atTop_nat 2)
    refine h.congr (fun k => ?_)
    have hsub : k + 2 - 1 = k + 1 := by omega
    simp only [Function.comp_def, hsub]
  have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hshift
  simpa only [Real.log_one, Function.comp_def] using hlog

private lemma c74_summable_norm_ahoLogDiff (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Summable (fun k : ℕ => ‖c74_ahoLogDiff a k‖) := by
  have hlog := Metric.tendsto_atTop.mp (c74_log_ratio_tendsto_zero a htend) 1 zero_lt_one
  rcases hlog with ⟨N, hN⟩
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom
  rw [c74_ahoLogDiff_eq a ha (j + N), Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (j + N + 2))]
  have hlt : |Real.log ((a (j + N + 2) : ℝ) / (a (j + N + 1) : ℝ) ^ 2)| < 1 := by
    simpa only [Real.dist_eq, sub_zero] using hN (j + N) (by omega)
  have hpow_ge : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + N + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    |Real.log ((a (j + N + 2) : ℝ) / (a (j + N + 1) : ℝ) ^ 2)| / (2 : ℝ) ^ (j + N + 2)
        ≤ 1 / (2 : ℝ) ^ (j + N + 2) :=
      div_le_div_of_nonneg_right hlt.le (by positivity)
    _ ≤ 1 / (2 : ℝ) ^ j := one_div_le_one_div_of_le (by positivity) hpow_ge
    _ = (1 / 2 : ℝ) ^ j := by rw [div_pow, one_pow]

private lemma c74_ahoLogSeq_succ_eq_sum (a : ℕ → ℕ) (n : ℕ) :
    c74_ahoLogSeq a (n + 1) =
      c74_ahoLogSeq a 1 + ∑ k ∈ Finset.range n, c74_ahoLogDiff a k := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    unfold c74_ahoLogDiff
    ring

private lemma c74_ahoExcess_tendsto_zero (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (c74_ahoExcess a) Filter.atTop (nhds 0) := by
  have hsum_norm : Summable (fun k => ‖c74_ahoLogDiff a k‖) :=
    c74_summable_norm_ahoLogDiff a ha htend
  have hsum : Summable (c74_ahoLogDiff a) := hsum_norm.of_norm
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_geom : (∑' j : ℕ, (1 / 2 : ℝ) ^ j) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog := Metric.tendsto_atTop.mp (c74_log_ratio_tendsto_zero a htend) (ε / 2) (by linarith)
  rcases hlog with ⟨N, hN⟩
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m0, rfl⟩ : ∃ m0, n = m0 + 1 := ⟨n - 1, by omega⟩
  have h1le : 1 ≤ m0 + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hex : c74_ahoExcess a (m0 + 1) =
      -((2 : ℝ) ^ (m0 + 1) * ∑' j : ℕ, c74_ahoLogDiff a (j + m0)) := by
    rw [c74_ahoExcess_eq_sub a ha h1le]
    have hsplit : ∑ k ∈ Finset.range m0, c74_ahoLogDiff a k +
        ∑' j : ℕ, c74_ahoLogDiff a (j + m0) = ∑' k : ℕ, c74_ahoLogDiff a k :=
      hsum.sum_add_tsum_nat_add m0
    have hseq : c74_ahoLogSeq a (m0 + 1) - c74_ahoLogBase a =
        -(∑' j : ℕ, c74_ahoLogDiff a (j + m0)) := by
      unfold c74_ahoLogBase
      rw [c74_ahoLogSeq_succ_eq_sum, ← hsplit]
      ring
    have hmul : Real.log (a (m0 + 1) : ℝ) = (2 : ℝ) ^ (m0 + 1) * c74_ahoLogSeq a (m0 + 1) := by
      unfold c74_ahoLogSeq
      have hpos : (2 : ℝ) ^ (m0 + 1) ≠ 0 := by positivity
      field_simp
    rw [hmul, ← mul_sub, hseq]
    ring
  rw [Real.dist_eq, sub_zero, hex, abs_neg, abs_mul,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (m0 + 1))]
  have hshift_norm : Summable (fun j : ℕ => ‖c74_ahoLogDiff a (j + m0)‖) :=
    (summable_nat_add_iff m0).mpr hsum_norm
  have htail_le : |∑' j : ℕ, c74_ahoLogDiff a (j + m0)| ≤
      ∑' j : ℕ, ‖c74_ahoLogDiff a (j + m0)‖ := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hshift_norm
  have hterm : ∀ j : ℕ, ‖c74_ahoLogDiff a (j + m0)‖ ≤
      ((ε / 4) / (2 : ℝ) ^ (m0 + 1)) * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [c74_ahoLogDiff_eq a ha (j + m0), Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (j + m0 + 2))]
    have hlt : |Real.log ((a (j + m0 + 2) : ℝ) / (a (j + m0 + 1) : ℝ) ^ 2)| < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hN (j + m0) (by omega)
    have hpow : (2 : ℝ) ^ (j + m0 + 2) = 2 * (2 : ℝ) ^ (m0 + 1) * (2 : ℝ) ^ j := by
      rw [show j + m0 + 2 = (m0 + 1) + 1 + j by omega, pow_add, pow_add, pow_one]
      ring
    rw [hpow, div_le_iff₀ (by positivity)]
    have h12 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have h2ne : (2 : ℝ) ^ (m0 + 1) ≠ 0 := by positivity
    have hrhs : (ε / 4) / (2 : ℝ) ^ (m0 + 1) * (1 / 2 : ℝ) ^ j *
        (2 * (2 : ℝ) ^ (m0 + 1) * (2 : ℝ) ^ j) = ε / 2 := by
      calc
        (ε / 4) / (2 : ℝ) ^ (m0 + 1) * (1 / 2 : ℝ) ^ j *
            (2 * (2 : ℝ) ^ (m0 + 1) * (2 : ℝ) ^ j)
            = ((ε / 4) / (2 : ℝ) ^ (m0 + 1) * (2 * (2 : ℝ) ^ (m0 + 1))) *
              ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j) := by ring
        _ = (ε / 2) * 1 := by rw [h12]; field_simp; ring
        _ = ε / 2 := by ring
    rw [hrhs]
    exact le_of_lt hlt
  have htsum_le : ∑' j : ℕ, ‖c74_ahoLogDiff a (j + m0)‖ ≤ (ε / 2) / (2 : ℝ) ^ (m0 + 1) := by
    have h1 := Summable.tsum_le_tsum hterm hshift_norm (hgeom.mul_left _)
    rw [tsum_mul_left, htsum_geom] at h1
    have heq : (ε / 4) / (2 : ℝ) ^ (m0 + 1) * 2 = (ε / 2) / (2 : ℝ) ^ (m0 + 1) := by ring
    rwa [heq] at h1
  have hprod : (2 : ℝ) ^ (m0 + 1) * |∑' j : ℕ, c74_ahoLogDiff a (j + m0)| ≤ ε / 2 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m0 + 1) := by positivity
    calc
      (2 : ℝ) ^ (m0 + 1) * |∑' j : ℕ, c74_ahoLogDiff a (j + m0)|
          ≤ (2 : ℝ) ^ (m0 + 1) * ((ε / 2) / (2 : ℝ) ^ (m0 + 1)) :=
        mul_le_mul_of_nonneg_left (le_trans htail_le htsum_le) h2pos.le
      _ = ε / 2 := mul_div_cancel₀ _ h2pos.ne'
  linarith

private lemma c74_one_lt_ahoBase (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    1 < c74_ahoBase a := by
  have h0 := Metric.tendsto_atTop.mp (c74_ahoExcess_tendsto_zero a ha htend) (1 / 2) (by norm_num)
  rcases h0 with ⟨N, hN⟩
  let n : ℕ := max N (Nat.ceil (Real.exp 1) + 1)
  have hn1 : 1 ≤ n := by omega
  have hex : |c74_ahoExcess a n| < 1 / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hN n (le_max_left _ _)
  have hlt_exp : Real.exp 1 < (a n : ℝ) := by
    have h1 : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp 1) < n := by omega
    have h3 : n ≤ a n := ha.id_le n
    have h4 : (Nat.ceil (Real.exp 1) : ℝ) < (a n : ℝ) := by exact_mod_cast lt_of_lt_of_le h2 h3
    linarith
  have hlog_gt : (1 : ℝ) < Real.log (a n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) hlt_exp
    rwa [Real.log_exp] at this
  have hsub := c74_ahoExcess_eq_sub a ha hn1
  have hlt : c74_ahoExcess a n < 1 / 2 := (abs_lt.mp hex).2
  have hmul_pos : 0 < (2 : ℝ) ^ n * c74_ahoLogBase a := by linarith
  have hbase_pos : 0 < c74_ahoLogBase a := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  unfold c74_ahoBase
  exact Real.one_lt_exp_iff.mpr hbase_pos

lemma c74_ahoLogSeq_tendsto (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (c74_ahoLogSeq a) Filter.atTop (nhds (c74_ahoLogBase a)) := by
  have hhalf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Filter.Tendsto (fun n => c74_ahoExcess a n * (1 / 2 : ℝ) ^ n + c74_ahoLogBase a)
      Filter.atTop (nhds (0 * 0 + c74_ahoLogBase a)) :=
    ((c74_ahoExcess_tendsto_zero a ha htend).mul hhalf).add tendsto_const_nhds
  simp only [zero_mul, zero_add] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [c74_ahoExcess_eq_sub a ha hn]
  unfold c74_ahoLogSeq
  have hpow : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
  rw [hpow]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

private lemma c74_ahoBase_eq_of_div_tendsto_one (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (β : ℝ) (hβ : 0 < β)
    (hdiv : Filter.Tendsto (fun n => (a n : ℝ) / β ^ (2 ^ n)) Filter.atTop (nhds 1)) :
    c74_ahoBase a = β := by
  have hhalf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hseq1 := c74_ahoLogSeq_tendsto a ha htend
  have hlogβ : Filter.Tendsto (fun n => Real.log ((a n : ℝ) / β ^ (2 ^ n)))
      Filter.atTop (nhds 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hdiv
    simpa only [Real.log_one, Function.comp_def] using h
  have hseq2 : Filter.Tendsto (c74_ahoLogSeq a) Filter.atTop (nhds (Real.log β)) := by
    have hmul : Filter.Tendsto
        (fun n => Real.log ((a n : ℝ) / β ^ (2 ^ n)) * (1 / 2 : ℝ) ^ n + Real.log β)
        Filter.atTop (nhds (0 * 0 + Real.log β)) :=
      (hlogβ.mul hhalf).add tendsto_const_nhds
    simp only [zero_mul, zero_add] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have ha_pos : (0 : ℝ) < (a n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (ha.id_le n)
    rw [Real.log_div ha_pos.ne' (pow_ne_zero _ hβ.ne'), Real.log_pow]
    unfold c74_ahoLogSeq
    have hpow : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
    rw [hpow]
    push_cast
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  have heq : c74_ahoLogBase a = Real.log β := tendsto_nhds_unique hseq1 hseq2
  unfold c74_ahoBase
  rw [heq, Real.exp_log hβ]

-- ============================================================
-- Chunk 2: Exact Log-Excess Telescoping & Summable-Defect Rigidity
-- ============================================================

private lemma c74_log_prodRatio_eq_sum_ahoExcess (a : ℕ → ℕ) (ha : StrictMono a)
    (N0 : ℕ) (hN0 : 1 ≤ N0) (j : ℕ) :
    Real.log (c53_prodRatio a N0 j : ℝ) - Real.log (c53_prodRatio a N0 0 : ℝ) =
      c74_ahoExcess a N0 - c74_ahoExcess a (N0 + j) +
        ∑ k ∈ Finset.range j, c74_ahoExcess a (N0 + k) := by
  have hpos : ∀ k, 0 < a (N0 + k) := fun k =>
    lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hN0 (Nat.le_add_right N0 k)))
      (ha.id_le (N0 + k))
  induction j with
  | zero =>
    simp only [add_zero, Finset.range_zero, Finset.sum_empty]
    ring
  | succ j ih =>
    have hstep : c53_prodRatio a N0 (j + 1) =
        c53_prodRatio a N0 j * ((a (N0 + j) : ℚ) ^ 2 / (a (N0 + j + 1) : ℚ)) :=
      c72_prodRatio_succ a N0 j hpos
    have hQpos : (0 : ℝ) < (c53_prodRatio a N0 j : ℝ) := by
      exact_mod_cast c53_prodRatio_pos a N0 j hpos
    have ha0 : (0 : ℝ) < (a (N0 + j) : ℝ) := by exact_mod_cast hpos j
    have ha1 : (0 : ℝ) < (a (N0 + j + 1) : ℝ) := by
      exact_mod_cast hpos (j + 1)
    have hcast : ((c53_prodRatio a N0 (j + 1) : ℚ) : ℝ) =
        ((c53_prodRatio a N0 j : ℚ) : ℝ) * ((a (N0 + j) : ℝ) ^ 2 / (a (N0 + j + 1) : ℝ)) := by
      rw [hstep]
      push_cast
      rfl
    have hlog_step : Real.log ((c53_prodRatio a N0 (j + 1) : ℚ) : ℝ) =
        Real.log ((c53_prodRatio a N0 j : ℚ) : ℝ) +
          (2 * Real.log (a (N0 + j) : ℝ) - Real.log (a (N0 + j + 1) : ℝ)) := by
      rw [hcast, Real.log_mul hQpos.ne' (div_pos (pow_pos ha0 2) ha1).ne',
        Real.log_div (pow_pos ha0 2).ne' ha1.ne', Real.log_pow]
      push_cast
      ring
    have hex0 := c74_ahoExcess_eq_sub a ha (show 1 ≤ N0 + j by omega)
    have hex1 := c74_ahoExcess_eq_sub a ha (show 1 ≤ N0 + j + 1 by omega)
    have hpow : (2 : ℝ) ^ (N0 + j + 1) = 2 * (2 : ℝ) ^ (N0 + j) := by rw [pow_succ]; ring
    have hdiff : 2 * Real.log (a (N0 + j) : ℝ) - Real.log (a (N0 + j + 1) : ℝ) =
        2 * c74_ahoExcess a (N0 + j) - c74_ahoExcess a (N0 + j + 1) := by
      rw [hex0, hex1, hpow]
      ring
    rw [hlog_step, hdiff, Finset.sum_range_succ]
    have hassoc : N0 + (j + 1) = N0 + j + 1 := (Nat.add_assoc N0 j 1).symm
    rw [hassoc]
    linarith

lemma c74_target_iff_ahoExcess_sum_bdd_above (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0 : 1 ≤ N0) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ M : ℝ, ∀ K : ℕ, ∃ j ≥ K, ∑ k ∈ Finset.range j, c74_ahoExcess a (N0 + k) ≤ M := by
  have hpos : ∀ k, 0 < a (N0 + k) := fun k =>
    lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hN0 (Nat.le_add_right N0 k)))
      (ha.id_le (N0 + k))
  rw [c72_target_iff_summable_liminf_prodRatio_bdd a ha htend hsum N0 hpos]
  have h0 := Metric.tendsto_atTop.mp (c74_ahoExcess_tendsto_zero a ha htend) 1 zero_lt_one
  rcases h0 with ⟨J0, hJ0⟩
  have hlog0 : Real.log ((c53_prodRatio a N0 0 : ℚ) : ℝ) = 0 := by
    rw [c62_prodRatio_zero]
    simp only [Rat.cast_one, Real.log_one]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨j0, _, hj0⟩ := hB 0
    have hBpos : (0 : ℝ) < (B : ℝ) := by
      have hQpos : (0 : ℝ) < (c53_prodRatio a N0 j0 : ℝ) := by
        exact_mod_cast c53_prodRatio_pos a N0 j0 hpos
      have hle : (c53_prodRatio a N0 j0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hj0
      linarith
    refine ⟨Real.log (B : ℝ) - c74_ahoExcess a N0 + 1, fun K => ?_⟩
    obtain ⟨j, hj, hQB⟩ := hB (max K J0)
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have hQpos : (0 : ℝ) < (c53_prodRatio a N0 j : ℝ) := by
      exact_mod_cast c53_prodRatio_pos a N0 j hpos
    have hle : (c53_prodRatio a N0 j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hQB
    have hlog_le : Real.log ((c53_prodRatio a N0 j : ℚ) : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log hQpos hle
    have htele := c74_log_prodRatio_eq_sum_ahoExcess a ha N0 hN0 j
    rw [hlog0, sub_zero] at htele
    have habs : |c74_ahoExcess a (N0 + j)| < 1 := by
      simpa only [Real.dist_eq, sub_zero] using hJ0 (N0 + j) (by omega)
    have hlt1 : c74_ahoExcess a (N0 + j) < 1 := (abs_lt.mp habs).2
    linarith
  · rintro ⟨M, hM⟩
    obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp (c74_ahoExcess a N0 + 1 + M))
    refine ⟨(B : ℚ), fun K => ?_⟩
    obtain ⟨j, hj, hsum_le⟩ := hM (max K J0)
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have htele := c74_log_prodRatio_eq_sum_ahoExcess a ha N0 hN0 j
    rw [hlog0, sub_zero] at htele
    have habs : |c74_ahoExcess a (N0 + j)| < 1 := by
      simpa only [Real.dist_eq, sub_zero] using hJ0 (N0 + j) (by omega)
    have hgt : -1 < c74_ahoExcess a (N0 + j) := (abs_lt.mp habs).1
    have hlog_le : Real.log ((c53_prodRatio a N0 j : ℚ) : ℝ) ≤ c74_ahoExcess a N0 + 1 + M := by
      linarith
    have hQpos : (0 : ℝ) < (c53_prodRatio a N0 j : ℝ) := by
      exact_mod_cast c53_prodRatio_pos a N0 j hpos
    have hQ_le : ((c53_prodRatio a N0 j : ℚ) : ℝ) ≤ (B : ℝ) := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log hQpos] at hexp
      linarith
    exact_mod_cast hQ_le

private lemma c74_target_of_summable_aho_pos_excess (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (hpos_ex : Summable (fun n => max (0 : ℝ) ((a n : ℝ) / (c74_ahoBase a) ^ (2 ^ n) - 1))) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  rw [c74_target_iff_ahoExcess_sum_bdd_above a ha htend hsum 1 le_rfl]
  let f : ℕ → ℝ := fun n => max (0 : ℝ) ((a n : ℝ) / (c74_ahoBase a) ^ (2 ^ n) - 1)
  have hf_shift : Summable (fun k => f (1 + k)) := by
    have h1 : Summable (fun k => f (k + 1)) := (summable_nat_add_iff 1).mpr hpos_ex
    simpa only [Nat.add_comm] using h1
  refine ⟨∑' k : ℕ, f (1 + k), fun K => ⟨K, le_rfl, ?_⟩⟩
  have hle1 : ∑ k ∈ Finset.range K, c74_ahoExcess a (1 + k) ≤
      ∑ k ∈ Finset.range K, f (1 + k) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    have ha_pos : (0 : ℝ) < (a (1 + k) : ℝ) := by
      exact_mod_cast c72_pos_of_strictMono_add_one a ha k
    have hb_pos : (0 : ℝ) < (c74_ahoBase a) ^ (2 ^ (1 + k)) :=
      pow_pos (Real.exp_pos _) _
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    exact le_trans hlog (le_max_right _ _)
  exact le_trans hle1 (hf_shift.sum_le_tsum (Finset.range K) (fun k _ => le_max_left _ _))

noncomputable def c74_sylLogSeq (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  Real.log ((a k : ℝ) - 1 / 2) / (2 : ℝ) ^ k

private lemma c74_exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have hneg : 1 - t ≤ Real.exp (-t) := by
    have h := Real.add_one_le_exp (-t)
    linarith
  have hprod : Real.exp t * (1 - t) ≤ 1 := by
    calc
      Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left hneg (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hquad : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
  exact le_of_mul_le_mul_right (le_trans hprod hquad) (by linarith)

private lemma c74_sum_inv_two_pow_succ (M : ℕ) :
    ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ M := by
  induction M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma c74_sylLogSeq_tendsto (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (N : ℕ) (hge : ∀ k ≥ N, (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2) :
    Filter.Tendsto (c74_sylLogSeq a) Filter.atTop (nhds (c74_ahoLogBase a)) := by
  have hhalf : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdiff0 : Filter.Tendsto (fun k => c74_sylLogSeq a k - c74_ahoLogSeq a k)
      Filter.atTop (nhds 0) := by
    have hlo : Filter.Tendsto (fun k : ℕ => Real.log (1 / 2) * (1 / 2 : ℝ) ^ k)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hhalf.const_mul (Real.log (1 / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hbk : (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2 := hge k hk
      have ha_pos : (0 : ℝ) < (a k : ℝ) := by linarith
      have hdiv_ge : (1 / 2 : ℝ) ≤ ((a k : ℝ) - 1 / 2) / (a k : ℝ) := by
        rw [le_div_iff₀ ha_pos]; linarith
      have hlog_ge : Real.log (1 / 2) ≤ Real.log ((a k : ℝ) - 1 / 2) - Real.log (a k : ℝ) := by
        rw [← Real.log_div (by linarith) ha_pos.ne']
        exact Real.log_le_log (by norm_num) hdiv_ge
      have hpow : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      unfold c74_sylLogSeq c74_ahoLogSeq
      rw [hpow, ← sub_div, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hlog_ge (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hbk : (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2 := hge k hk
      have hlog_le : Real.log ((a k : ℝ) - 1 / 2) ≤ Real.log (a k : ℝ) :=
        Real.log_le_log (by linarith) (by linarith)
      unfold c74_sylLogSeq c74_ahoLogSeq
      rw [← sub_div]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog_le) (by positivity)
  have hsum_t := (c74_ahoLogSeq_tendsto a ha htend).add hdiff0
  simp only [add_zero] at hsum_t
  refine hsum_t.congr (fun k => ?_)
  ring

private lemma c74_sylLogSeq_step_bounds (a : ℕ → ℕ) (ha : StrictMono a) (N : ℕ)
    (hge : ∀ k ≥ N, (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2)
    (hstep : ∀ k ≥ N, (a (k + 1) : ℝ) - 1 / 2 = ((a k : ℝ) - 1 / 2) ^ 2 + 1 / 4)
    {n : ℕ} (hn : N ≤ n) (m : ℕ) :
    0 < c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m) ∧
      c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m) ≤
        ((1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (m + 1) := by
  have hbn : (5 / 2 : ℝ) ≤ (a n : ℝ) - 1 / 2 := hge n hn
  have hbm : (5 / 2 : ℝ) ≤ (a (n + m) : ℝ) - 1 / 2 := hge (n + m) (by omega)
  have hbs := hstep (n + m) (by omega)
  have hbm_pos : 0 < (a (n + m) : ℝ) - 1 / 2 := by linarith
  have hcancel :
      ((a (n + m) : ℝ) - 1 / 2) ^ 2 * (1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) = 1 / 4 := by
    have hsq_ne : ((a (n + m) : ℝ) - 1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hbm_pos.ne'
    rw [mul_one_div, mul_comm (4 : ℝ), div_mul_eq_div_div, div_self hsq_ne]
  have hfac : (a (n + m + 1) : ℝ) - 1 / 2 =
      ((a (n + m) : ℝ) - 1 / 2) ^ 2 * (1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) := by
    rw [hbs, mul_add, mul_one, hcancel]
  have hlog : Real.log ((a (n + m + 1) : ℝ) - 1 / 2) =
      2 * Real.log ((a (n + m) : ℝ) - 1 / 2) +
        Real.log (1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) := by
    rw [hfac, Real.log_mul (pow_ne_zero 2 hbm_pos.ne') (ne_of_gt (by positivity)), Real.log_pow]
    push_cast
    rfl
  have hdiff : c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m) =
      Real.log (1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ (n + m + 1) := by
    unfold c74_sylLogSeq
    rw [hlog, show (2 : ℝ) ^ (n + m + 1) = 2 * (2 : ℝ) ^ (n + m) by rw [pow_succ]; ring,
      add_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [hdiff]
  constructor
  · have hterm_pos : 0 < 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2) := by positivity
    exact div_pos (Real.log_pos (by linarith)) (by positivity)
  · have hbm_ge : (a n : ℝ) - 1 / 2 ≤ (a (n + m) : ℝ) - 1 / 2 := by
      have hle : (a n : ℝ) ≤ (a (n + m) : ℝ) := by exact_mod_cast ha.monotone (Nat.le_add_right n m)
      linarith
    have hlog_le : Real.log (1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2)) ≤
        1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2) := by
      have h1 := Real.log_le_sub_one_of_pos
        (show 0 < 1 + 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2) by positivity)
      have h2 : 1 / (4 * ((a (n + m) : ℝ) - 1 / 2) ^ 2) ≤ 1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      linarith
    have hpow : (2 : ℝ) ^ (n + m + 1) = (2 : ℝ) ^ n * (2 : ℝ) ^ (m + 1) := by
      rw [show n + m + 1 = n + (m + 1) by omega, pow_add]
    have hhalf : (1 / 2 : ℝ) ^ (m + 1) = ((2 : ℝ) ^ (m + 1))⁻¹ := by rw [one_div, inv_pow]
    rw [hpow, hhalf, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_right hlog_le (by positivity)

private lemma c74_eventually_sylvester_ahoBase_bracket (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) :
    ∀ᶠ n in Filter.atTop,
      (a n : ℝ) - 1 / 2 < (c74_ahoBase a) ^ (2 ^ n) ∧
        (c74_ahoBase a) ^ (2 ^ n) ≤ (a n : ℝ) - 1 / 2 + 1 / (2 * ((a n : ℝ) - 1 / 2)) := by
  rcases Filter.eventually_atTop.mp hsyl with ⟨N1, hN1⟩
  let N : ℕ := max N1 3
  have hge : ∀ k ≥ N, (5 / 2 : ℝ) ≤ (a k : ℝ) - 1 / 2 := by
    intro k hk
    have h3 : (3 : ℝ) ≤ (a k : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right N1 3) hk) (ha.id_le k)
    linarith
  have hstep : ∀ k ≥ N, (a (k + 1) : ℝ) - 1 / 2 = ((a k : ℝ) - 1 / 2) ^ 2 + 1 / 4 := by
    intro k hk
    have hst : a (k + 1) = a k ^ 2 - a k + 1 := by
      simpa only [Nat.add_sub_cancel] using
        hN1 (k + 1) (le_trans (le_max_left N1 3) (Nat.le_succ_of_le hk))
    have h3 : 3 ≤ a k := le_trans (le_trans (le_max_right N1 3) hk) (ha.id_le k)
    have hle : a k ≤ a k ^ 2 := by nlinarith
    have hcast : (a (k + 1) : ℝ) = (a k : ℝ) ^ 2 - (a k : ℝ) + 1 := by
      rw [hst, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    rw [hcast]
    ring
  have hg_tend := c74_sylLogSeq_tendsto a ha htend N hge
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hbn : (5 / 2 : ℝ) ≤ (a n : ℝ) - 1 / 2 := hge n hn
  have hbd := fun m => c74_sylLogSeq_step_bounds a ha N hge hstep hn m
  have htele : ∀ M : ℕ, c74_sylLogSeq a (n + M) - c74_sylLogSeq a n =
      ∑ m ∈ Finset.range M, (c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m)) := by
    intro M
    induction M with
    | zero => simp only [add_zero, sub_self, Finset.range_zero, Finset.sum_empty]
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih, show n + (M + 1) = n + M + 1 by omega]
      ring
  have hg_shift : Filter.Tendsto (fun M : ℕ => c74_sylLogSeq a (n + M))
      Filter.atTop (nhds (c74_ahoLogBase a)) := by
    have h := hg_tend.comp (Filter.tendsto_add_atTop_nat n)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hlo_base : c74_sylLogSeq a n + (c74_sylLogSeq a (n + 0 + 1) - c74_sylLogSeq a (n + 0)) ≤
      c74_ahoLogBase a := by
    refine ge_of_tendsto hg_shift ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hmem : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum
      (f := fun m => c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m))
      (fun m _ => (hbd m).1.le) hmem
    have ht := htele M
    linarith
  have hhi_base : c74_ahoLogBase a ≤
      c74_sylLogSeq a n + (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n := by
    refine le_of_tendsto hg_shift ?_
    filter_upwards with M
    have hsum_le : ∑ m ∈ Finset.range M,
        (c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m)) ≤
          (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n := by
      calc
        ∑ m ∈ Finset.range M, (c74_sylLogSeq a (n + m + 1) - c74_sylLogSeq a (n + m))
            ≤ ∑ m ∈ Finset.range M,
                ((1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (m + 1) :=
          Finset.sum_le_sum (fun m _ => (hbd m).2)
        _ = ((1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n) *
              (1 - (1 / 2 : ℝ) ^ M) := by
          rw [← Finset.mul_sum, c74_sum_inv_two_pow_succ]
        _ ≤ ((1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
          linarith
        _ = (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2)) / (2 : ℝ) ^ n := mul_one _
    have ht := htele M
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlt_log : Real.log ((a n : ℝ) - 1 / 2) < (2 : ℝ) ^ n * c74_ahoLogBase a := by
    have hgt : c74_sylLogSeq a n < c74_ahoLogBase a :=
      lt_of_lt_of_le (by linarith [(hbd 0).1]) hlo_base
    have hmul := mul_lt_mul_of_pos_left hgt h2pos
    unfold c74_sylLogSeq at hmul
    rwa [mul_div_cancel₀ _ h2pos.ne'] at hmul
  have hle_log : (2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2) ≤
      1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hhi_base h2pos.le
    unfold c74_sylLogSeq at hmul
    rw [mul_add, mul_div_cancel₀ _ h2pos.ne', mul_div_cancel₀ _ h2pos.ne'] at hmul
    linarith
  have hpow_eq : (c74_ahoBase a) ^ (2 ^ n) = Real.exp ((2 : ℝ) ^ n * c74_ahoLogBase a) := by
    unfold c74_ahoBase
    rw [← Real.exp_nat_mul]
    push_cast
    rfl
  constructor
  · rw [hpow_eq]
    have hexp := Real.exp_lt_exp.mpr hlt_log
    rwa [Real.exp_log (by linarith : 0 < (a n : ℝ) - 1 / 2)] at hexp
  · have ht0 : 0 ≤ (2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2) := by linarith
    have ht1 : (2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2) ≤ 1 / 2 := by
      have h1 : 1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact le_trans hle_log h1
    have hdecomp : (c74_ahoBase a) ^ (2 ^ n) =
        ((a n : ℝ) - 1 / 2) * Real.exp ((2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2)) := by
      rw [hpow_eq, Real.exp_sub, Real.exp_log (by linarith : 0 < (a n : ℝ) - 1 / 2),
        mul_div_cancel₀ _ (by linarith : (a n : ℝ) - 1 / 2 ≠ 0)]
    rw [hdecomp]
    have hexp_le := c74_exp_le_one_add_two_mul ht0 ht1
    have hmul_le : ((a n : ℝ) - 1 / 2) *
        Real.exp ((2 : ℝ) ^ n * c74_ahoLogBase a - Real.log ((a n : ℝ) - 1 / 2)) ≤
          ((a n : ℝ) - 1 / 2) * (1 + 2 * (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hident : ((a n : ℝ) - 1 / 2) * (1 + 2 * (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2))) =
        ((a n : ℝ) - 1 / 2) + 1 / (2 * ((a n : ℝ) - 1 / 2)) := by
      have hne : (a n : ℝ) - 1 / 2 ≠ 0 := by linarith
      rw [mul_add, mul_one]
      congr 1
      have h1 : ((a n : ℝ) - 1 / 2) * (2 * (1 / (4 * ((a n : ℝ) - 1 / 2) ^ 2))) =
          (2 * ((a n : ℝ) - 1 / 2)) / (4 * ((a n : ℝ) - 1 / 2) ^ 2) := by ring
      rw [h1, show 4 * ((a n : ℝ) - 1 / 2) ^ 2 =
          (2 * ((a n : ℝ) - 1 / 2)) * (2 * ((a n : ℝ) - 1 / 2)) by ring,
        div_mul_eq_div_div, div_self (mul_ne_zero (by norm_num) hne)]
    linarith

private lemma c74_not_summable_floor_pow_two_pow_add_const_of_ge_two (α c : ℝ)
    (hα : 2 ≤ α) (hαc : 2 ≤ α + c) (hcout : c < 1 / 2 ∨ 3 / 2 ≤ c) :
    ¬ Summable (fun n : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ n) + c) : ℕ) : ℚ)) := by
  let a : ℕ → ℕ := fun n => Nat.floor (α ^ (2 ^ n) + c)
  have hpow_ge_two : ∀ n : ℕ, (2 : ℝ) ^ n ≤ α ^ (2 ^ n) := by
    intro n
    calc
      (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) :=
        pow_le_pow_right₀ (by norm_num) (le_of_lt Nat.lt_two_pow_self)
      _ ≤ α ^ (2 ^ n) := pow_le_pow_left₀ (by norm_num) hα _
  have hpow_ge_α : ∀ n : ℕ, α ≤ α ^ (2 ^ n) := fun n =>
    le_self_pow₀ (by linarith) (Nat.ne_of_gt (pow_pos (by norm_num : 0 < 2) n))
  have harg_ge2 : ∀ n : ℕ, 2 ≤ α ^ (2 ^ n) + c := fun n => by
    have := hpow_ge_α n; linarith
  have ha_strict : StrictMono a := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    have hfl : (a n : ℝ) ≤ α ^ (2 ^ n) + c := Nat.floor_le (by linarith [harg_ge2 n])
    have hx : 2 ≤ α ^ (2 ^ n) := le_trans hα (hpow_ge_α n)
    have hsq : α ^ (2 ^ (n + 1)) = (α ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hstep : (a n : ℝ) + 1 ≤ α ^ (2 ^ (n + 1)) + c := by
      rw [hsq]
      nlinarith
    have hle_fl : a n + 1 ≤ a (n + 1) := by
      refine Nat.le_floor ?_
      push_cast
      exact hstep
    omega
  have hinv0 : Filter.Tendsto (fun n : ℕ => (α ^ (2 ^ n))⁻¹) Filter.atTop (nhds 0) := by
    have hhalf : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf
      (fun n => inv_nonneg.mpr (by linarith [hpow_ge_α n])) (fun n => ?_)
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (hpow_ge_two n)
  have hdiv : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / α ^ (2 ^ n)) Filter.atTop (nhds 1) := by
    have hlo : Filter.Tendsto (fun n : ℕ => 1 + (c - 1) * (α ^ (2 ^ n))⁻¹)
        Filter.atTop (nhds 1) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv0.const_mul (c - 1))
    have hhi : Filter.Tendsto (fun n : ℕ => 1 + c * (α ^ (2 ^ n))⁻¹)
        Filter.atTop (nhds 1) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv0.const_mul c)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
    · have hpos : 0 < α ^ (2 ^ n) := by linarith [hpow_ge_α n]
      have hlt : α ^ (2 ^ n) + c - 1 < (a n : ℝ) := by
        have := Nat.lt_floor_add_one (α ^ (2 ^ n) + c)
        dsimp only [a]; linarith
      rw [div_eq_mul_inv]
      have : 1 + (c - 1) * (α ^ (2 ^ n))⁻¹ = (α ^ (2 ^ n) + c - 1) * (α ^ (2 ^ n))⁻¹ := by
        have hne : α ^ (2 ^ n) ≠ 0 := hpos.ne'
        field_simp
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlt.le (inv_nonneg.mpr hpos.le)
    · have hpos : 0 < α ^ (2 ^ n) := by linarith [hpow_ge_α n]
      have hle : (a n : ℝ) ≤ α ^ (2 ^ n) + c := Nat.floor_le (by linarith [harg_ge2 n])
      rw [div_eq_mul_inv]
      have : 1 + c * (α ^ (2 ^ n))⁻¹ = (α ^ (2 ^ n) + c) * (α ^ (2 ^ n))⁻¹ := by
        have hne : α ^ (2 ^ n) ≠ 0 := hpos.ne'
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le)
  have htend :
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1) := by
    have hprev : Filter.Tendsto (fun n : ℕ => (a (n - 1) : ℝ) / α ^ (2 ^ (n - 1)))
        Filter.atTop (nhds 1) :=
      hdiv.comp (Filter.tendsto_sub_atTop_nat 1)
    have hq : Filter.Tendsto
        (fun n : ℕ => ((a n : ℝ) / α ^ (2 ^ n)) / (((a (n - 1) : ℝ) / α ^ (2 ^ (n - 1))) ^ 2))
        Filter.atTop (nhds (1 / 1 ^ 2)) :=
      hdiv.div (hprev.pow 2) (by norm_num)
    simp only [one_pow, div_one] at hq
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have ha_pos : (0 : ℝ) < (a (n - 1) : ℝ) := by
      have hge2 : 2 ≤ a (n - 1) := Nat.le_floor (by push_cast; exact harg_ge2 (n - 1))
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hge2
    have hsq : α ^ (2 ^ n) = (α ^ (2 ^ (n - 1))) ^ 2 := by
      have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [h2, pow_mul]
    have hpow_ne : α ^ (2 ^ (n - 1)) ≠ 0 := by linarith [hpow_ge_α (n - 1)]
    rw [hsq]
    field_simp
  have hbase : c74_ahoBase a = α :=
    c74_ahoBase_eq_of_div_tendsto_one a ha_strict htend α (by linarith) hdiv
  intro hsum
  have hpos_ex : Summable (fun n => max (0 : ℝ) ((a n : ℝ) / (c74_ahoBase a) ^ (2 ^ n) - 1)) := by
    rw [hbase]
    have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ => le_max_left _ _) (fun n => ?_) (hgeom.mul_left |c|)
    refine max_le (by positivity) ?_
    have hpos : 0 < α ^ (2 ^ n) := by linarith [hpow_ge_α n]
    have hfl : (a n : ℝ) ≤ α ^ (2 ^ n) + c := Nat.floor_le (by linarith [harg_ge2 n])
    have h1 : (a n : ℝ) / α ^ (2 ^ n) - 1 ≤ c / α ^ (2 ^ n) := by
      have hsub : (a n : ℝ) / α ^ (2 ^ n) - 1 = ((a n : ℝ) - α ^ (2 ^ n)) / α ^ (2 ^ n) := by
        field_simp
      rw [hsub]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    have h2 : c / α ^ (2 ^ n) ≤ |c| / (2 : ℝ) ^ n := by
      calc
        c / α ^ (2 ^ n) ≤ |c| / α ^ (2 ^ n) :=
          div_le_div_of_nonneg_right (le_abs_self c) hpos.le
        _ ≤ |c| / (2 : ℝ) ^ n := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (hpow_ge_two n)) (abs_nonneg c)
    have h3 : |c| / (2 : ℝ) ^ n = |c| * (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    linarith
  have hsyl := c74_target_of_summable_aho_pos_excess a ha_strict htend hsum hpos_ex
  have hbr := c74_eventually_sylvester_ahoBase_bracket a ha_strict htend hsyl
  rw [hbase] at hbr
  rcases hcout with h12 | h32
  · let δ : ℝ := 1 / 2 - c
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hcomb := hbr.and (Filter.eventually_ge_atTop (Nat.ceil (1 / (2 * δ)) + 2))
    rcases hcomb.exists with ⟨n, ⟨⟨_, hhi⟩, hn⟩⟩
    have hfl : (a n : ℝ) ≤ α ^ (2 ^ n) + c := Nat.floor_le (by linarith [harg_ge2 n])
    have hn_le : n ≤ a n := ha_strict.id_le n
    have han_gt : 1 / (2 * δ) + 1 < (a n : ℝ) := by
      have h1 : 1 / (2 * δ) ≤ (Nat.ceil (1 / (2 * δ)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 / (2 * δ)) + 1 < a n := by omega
      have h2r : (Nat.ceil (1 / (2 * δ)) : ℝ) + 1 < (a n : ℝ) := by exact_mod_cast h2
      linarith
    have hden_pos : 0 < 2 * ((a n : ℝ) - 1 / 2) := by
      have : 0 < 1 / (2 * δ) := by positivity
      linarith
    have hfrac_lt : 1 / (2 * ((a n : ℝ) - 1 / 2)) < δ := by
      rw [div_lt_iff₀ hden_pos]
      have hmul : 2 * δ * (1 / (2 * δ) + 1 / 2) = 1 + δ := by
        rw [mul_add, mul_one_div_cancel (by positivity : (2 : ℝ) * δ ≠ 0)]
        ring
      nlinarith
    dsimp only [δ] at hfrac_lt
    linarith
  · rcases hbr.exists with ⟨n, ⟨hlo, _⟩⟩
    have hlt : α ^ (2 ^ n) + c < (a n : ℝ) + 1 := Nat.lt_floor_add_one (α ^ (2 ^ n) + c)
    linarith

lemma c74_not_summable_floor_pow_two_pow_add_const (α c : ℝ)
    (hα : 1 < α) (hcout : c < 1 / 2 ∨ 3 / 2 ≤ c) :
    ¬ Summable (fun n : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ n) + c) : ℕ) : ℚ)) := by
  have ht := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hα) (max 2 (2 - c)))
  rcases ht with ⟨N0, hN0⟩
  have hge : max 2 (2 - c) ≤ α ^ (2 ^ N0) :=
    hN0 (2 ^ N0) (le_of_lt Nat.lt_two_pow_self)
  let β : ℝ := α ^ (2 ^ N0)
  have hβ : 2 ≤ β := le_trans (le_max_left _ _) hge
  have hβc : 2 ≤ β + c := by
    have : 2 - c ≤ β := le_trans (le_max_right _ _) hge
    linarith
  intro hsum
  have hshift :
      Summable (fun k : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ (k + N0)) + c) : ℕ) : ℚ)) :=
    (summable_nat_add_iff N0).mpr hsum
  have heq : (fun k : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ (k + N0)) + c) : ℕ) : ℚ)) =
      (fun k : ℕ => (1 : ℚ) / ((Nat.floor (β ^ (2 ^ k) + c) : ℕ) : ℚ)) := by
    funext k
    have hpow : β ^ (2 ^ k) = α ^ (2 ^ (k + N0)) := by
      dsimp only [β]
      rw [← pow_mul, ← pow_add, Nat.add_comm N0 k]
    rw [hpow]
  rw [heq] at hshift
  exact c74_not_summable_floor_pow_two_pow_add_const_of_ge_two β c hβ hβc hcout hshift

lemma c74_not_summable_floor_pow_two_pow (α : ℝ) (hα : 1 < α) :
    ¬ Summable (fun n : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ n)) : ℕ) : ℚ)) := by
  have h := c74_not_summable_floor_pow_two_pow_add_const α 0 hα (Or.inl (by norm_num))
  simpa only [add_zero] using h

-- ============================================================
-- Chunk 5: Dichotomy, Contrapositives & Sharp [1/2, 3/2) Characterization
-- ============================================================

lemma c74_eventually_sylvester_or_ahoExcess_sum_tendsto_atTop (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ) (hN0 : 1 ≤ N0) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
      Filter.Tendsto (fun j => ∑ k ∈ Finset.range j, c74_ahoExcess a (N0 + k))
        Filter.atTop Filter.atTop := by
  by_cases hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1
  · exact Or.inl hsyl
  · right
    rw [Filter.tendsto_atTop_atTop]
    intro M
    by_contra hnot
    apply hsyl
    rw [c74_target_iff_ahoExcess_sum_bdd_above a ha htend hsum N0 hN0]
    refine ⟨M, fun K => ?_⟩
    by_contra hK
    apply hnot
    refine ⟨K, fun j hj => ?_⟩
    by_contra hlt
    exact hK ⟨j, hj, le_of_not_ge hlt⟩

private lemma c74_eventually_eq_floor_ahoBase_add_const_of_sylvester (a : ℕ → ℕ) (ha : StrictMono a)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsyl : ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1)
    (c : ℝ) (hc1 : 1 / 2 ≤ c) (hc2 : c < 3 / 2) :
    ∀ᶠ n in Filter.atTop, a n = Nat.floor ((c74_ahoBase a) ^ (2 ^ n) + c) := by
  let δ : ℝ := 3 / 2 - c
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hbr := c74_eventually_sylvester_ahoBase_bracket a ha htend hsyl
  filter_upwards [hbr, Filter.eventually_ge_atTop (max (Nat.ceil (1 / (2 * δ)) + 2) 3)] with n ⟨hlo, hhi⟩ hn
  have hn_le : n ≤ a n := ha.id_le n
  have han_gt : 1 / (2 * δ) + 1 < (a n : ℝ) := by
    have h1 : 1 / (2 * δ) ≤ (Nat.ceil (1 / (2 * δ)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (1 / (2 * δ)) + 1 < a n := by omega
    have h2r : (Nat.ceil (1 / (2 * δ)) : ℝ) + 1 < (a n : ℝ) := by exact_mod_cast h2
    linarith
  have hden_pos : 0 < 2 * ((a n : ℝ) - 1 / 2) := by
    have : 0 < 1 / (2 * δ) := by positivity
    linarith
  have hfrac_lt : 1 / (2 * ((a n : ℝ) - 1 / 2)) < δ := by
    rw [div_lt_iff₀ hden_pos]
    have hmul : 2 * δ * (1 / (2 * δ) + 1 / 2) = 1 + δ := by
      rw [mul_add, mul_one_div_cancel (by positivity : (2 : ℝ) * δ ≠ 0)]
      ring
    nlinarith
  have hnn : 0 ≤ (c74_ahoBase a) ^ (2 ^ n) + c := by
    have ha0 : (0 : ℝ) ≤ (a n : ℝ) := Nat.cast_nonneg _
    linarith
  symm
  rw [Nat.floor_eq_iff hnn]
  dsimp only [δ] at hfrac_lt
  exact ⟨by linarith, by linarith⟩

def c74_sylSeq : ℕ → ℕ
  | 0 => 2
  | n + 1 => c74_sylSeq n ^ 2 - c74_sylSeq n + 1

private lemma c74_sylSeq_ge (n : ℕ) : n + 2 ≤ c74_sylSeq n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [c74_sylSeq]
    have hsq : c74_sylSeq n + (c74_sylSeq n + 1) ≤ c74_sylSeq n ^ 2 + 1 := by nlinarith
    omega

private lemma c74_sylSeq_strictMono : StrictMono c74_sylSeq := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  have h2 : 2 ≤ c74_sylSeq n := le_trans (by omega) (c74_sylSeq_ge n)
  simp only [c74_sylSeq]
  have hsq : c74_sylSeq n + c74_sylSeq n < c74_sylSeq n ^ 2 + 1 := by nlinarith
  omega

private lemma c74_sylSeq_tendsto :
    Filter.Tendsto (fun n => (c74_sylSeq n : ℝ) / (c74_sylSeq (n - 1) : ℝ) ^ 2)
      Filter.atTop (nhds 1) := by
  have hinv0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (c74_sylSeq (n - 1) : ℝ))
      Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnat
      (fun n => by positivity) (fun n => ?_)
    have hge : n + 1 ≤ c74_sylSeq (n - 1) := by
      have := c74_sylSeq_ge (n - 1); omega
    have hger : (n : ℝ) + 1 ≤ (c74_sylSeq (n - 1) : ℝ) := by exact_mod_cast hge
    exact one_div_le_one_div_of_le (by positivity) hger
  have hcomb : Filter.Tendsto
      (fun n : ℕ => 1 - (1 : ℝ) / (c74_sylSeq (n - 1) : ℝ) +
        ((1 : ℝ) / (c74_sylSeq (n - 1) : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
    simpa only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
      (tendsto_const_nhds.sub hinv0).add (hinv0.pow 2)
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hstep : c74_sylSeq n = c74_sylSeq (n - 1) ^ 2 - c74_sylSeq (n - 1) + 1 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rfl
  have h2 : 2 ≤ c74_sylSeq (n - 1) := le_trans (by omega) (c74_sylSeq_ge (n - 1))
  have hle : c74_sylSeq (n - 1) ≤ c74_sylSeq (n - 1) ^ 2 := by nlinarith
  have hcast : (c74_sylSeq n : ℝ) =
      (c74_sylSeq (n - 1) : ℝ) ^ 2 - (c74_sylSeq (n - 1) : ℝ) + 1 := by
    rw [hstep, Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
  have hne : (c74_sylSeq (n - 1) : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (c74_sylSeq (n - 1) : ℝ) := by exact_mod_cast h2
    linarith
  rw [hcast]
  field_simp

private lemma c74_sylSeq_partial_sum (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / (c74_sylSeq k : ℚ) =
      1 - 1 / ((c74_sylSeq N : ℚ) - 1) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, c74_sylSeq]
    norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : 2 ≤ c74_sylSeq N := le_trans (by omega) (c74_sylSeq_ge N)
    have hle : c74_sylSeq N ≤ c74_sylSeq N ^ 2 := by nlinarith
    have hcast : (c74_sylSeq (N + 1) : ℚ) =
        (c74_sylSeq N : ℚ) ^ 2 - (c74_sylSeq N : ℚ) + 1 := by
      simp only [c74_sylSeq]
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    have hne0 : (c74_sylSeq N : ℚ) ≠ 0 := by
      have : (2 : ℚ) ≤ (c74_sylSeq N : ℚ) := by exact_mod_cast h2
      linarith
    have hne1 : (c74_sylSeq N : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (c74_sylSeq N : ℚ) := by exact_mod_cast h2
      linarith
    have hne2 : (c74_sylSeq (N + 1) : ℚ) - 1 ≠ 0 := by
      rw [hcast]
      have : (2 : ℚ) ≤ (c74_sylSeq N : ℚ) := by exact_mod_cast h2
      nlinarith
    rw [hcast]
    field_simp
    ring

private lemma c74_sylSeq_summable_rat :
    Summable (fun n : ℕ => (1 : ℚ) / (c74_sylSeq n : ℚ)) := by
  let f : ℕ → ℚ := fun n => (1 : ℚ) / (c74_sylSeq n : ℚ)
  have hnn : ∀ n : ℕ, (0 : ℚ) ≤ f n := fun n => by positivity
  refine ⟨1, ?_⟩
  change Filter.Tendsto (fun s : Finset ℕ => ∑ i ∈ s, f i) Filter.atTop (nhds (1 : ℚ))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
  refine ⟨Finset.range N0, fun s hs => ?_⟩
  have hlo : ∑ k ∈ Finset.range N0, f k ≤ ∑ k ∈ s, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hnn _)
  let M : ℕ := s.sup id + 1
  have hsM : s ⊆ Finset.range M := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hhi : ∑ k ∈ s, f k ≤ ∑ k ∈ Finset.range M, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsM (fun _ _ _ => hnn _)
  have hsumN0 : ∑ k ∈ Finset.range N0, f k = 1 - 1 / ((c74_sylSeq N0 : ℚ) - 1) :=
    c74_sylSeq_partial_sum N0
  have hsumM : ∑ k ∈ Finset.range M, f k = 1 - 1 / ((c74_sylSeq M : ℚ) - 1) :=
    c74_sylSeq_partial_sum M
  have hposN0 : (0 : ℚ) < (c74_sylSeq N0 : ℚ) - 1 := by
    have hge : (N0 : ℚ) + 2 ≤ (c74_sylSeq N0 : ℚ) := by exact_mod_cast c74_sylSeq_ge N0
    linarith
  have hposM : (0 : ℚ) < (c74_sylSeq M : ℚ) - 1 := by
    have hge : (M : ℚ) + 2 ≤ (c74_sylSeq M : ℚ) := by exact_mod_cast c74_sylSeq_ge M
    linarith
  have hle1 : ∑ k ∈ s, f k ≤ 1 := by
    have : (0 : ℚ) < 1 / ((c74_sylSeq M : ℚ) - 1) := one_div_pos.mpr hposM
    linarith
  have hlo_q : 1 - 1 / ((c74_sylSeq N0 : ℚ) - 1) ≤ ∑ k ∈ s, f k := by linarith
  have hlo_r : (1 : ℝ) - 1 / ((c74_sylSeq N0 : ℝ) - 1) ≤ ((∑ k ∈ s, f k : ℚ) : ℝ) := by
    have h1 : ((1 - 1 / ((c74_sylSeq N0 : ℚ) - 1) : ℚ) : ℝ) ≤ ((∑ k ∈ s, f k : ℚ) : ℝ) := by
      exact_mod_cast hlo_q
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using h1
  have hle1_r : ((∑ k ∈ s, f k : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hle1
  have hposN0r : (0 : ℝ) < (c74_sylSeq N0 : ℝ) - 1 := by exact_mod_cast hposN0
  have hdist_r : |((∑ k ∈ s, f k : ℚ) : ℝ) - 1| ≤ 1 / ((c74_sylSeq N0 : ℝ) - 1) := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hlt_eps : 1 / ((c74_sylSeq N0 : ℝ) - 1) < ε := by
    rw [div_lt_iff₀ hposN0r]
    have hN0_lt : 1 / ε < (c74_sylSeq N0 : ℝ) - 1 := by
      have hge : (N0 : ℝ) + 2 ≤ (c74_sylSeq N0 : ℝ) := by exact_mod_cast c74_sylSeq_ge N0
      linarith
    have hmul := mul_lt_mul_of_pos_left hN0_lt hε
    rwa [mul_one_div_cancel hε.ne'] at hmul
  rw [Rat.dist_eq]
  have hcast_eq : ((((∑ k ∈ s, f k : ℚ) - (1 : ℚ)) : ℚ) : ℝ) = ((∑ k ∈ s, f k : ℚ) : ℝ) - 1 := by
    rw [Rat.cast_sub, Rat.cast_one]
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_one] using lt_of_le_of_lt hdist_r hlt_eps

lemma c74_exists_summable_floor_pow_two_pow_add_const_iff (c : ℝ) :
    (∃ α : ℝ, 1 < α ∧
      Summable (fun n : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ n) + c) : ℕ) : ℚ))) ↔
    1 / 2 ≤ c ∧ c < 3 / 2 := by
  constructor
  · rintro ⟨α, hα, hsum⟩
    by_contra hnot
    have hcout : c < 1 / 2 ∨ 3 / 2 ≤ c := by
      by_cases h1 : c < 1 / 2
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        exact hnot ⟨not_lt.mp h1, not_le.mp h2⟩
    exact c74_not_summable_floor_pow_two_pow_add_const α c hα hcout hsum
  · rintro ⟨hc1, hc2⟩
    refine ⟨c74_ahoBase c74_sylSeq, c74_one_lt_ahoBase c74_sylSeq c74_sylSeq_strictMono c74_sylSeq_tendsto, ?_⟩
    have hsyl : ∀ᶠ n in Filter.atTop,
        c74_sylSeq n = c74_sylSeq (n - 1) ^ 2 - c74_sylSeq (n - 1) + 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rfl
    have heq := c74_eventually_eq_floor_ahoBase_add_const_of_sylvester
      c74_sylSeq c74_sylSeq_strictMono c74_sylSeq_tendsto hsyl c hc1 hc2
    rcases Filter.eventually_atTop.mp heq with ⟨N0, hN0⟩
    rw [← summable_nat_add_iff N0]
    have hshift : Summable (fun k : ℕ => (1 : ℚ) / (c74_sylSeq (k + N0) : ℚ)) :=
      (summable_nat_add_iff N0).mpr c74_sylSeq_summable_rat
    refine hshift.congr (fun k => ?_)
    rw [hN0 (k + N0) (Nat.le_add_left N0 k)]


private lemma c74_intFloor_cast_eq_natFloor (x : ℝ) (hx : (1 : ℤ) ≤ Int.floor x) :
    ((Int.floor x : ℤ) : ℚ) = ((Nat.floor x : ℕ) : ℚ) := by
  have hx0 : (0 : ℝ) ≤ x := by
    have h1 : (1 : ℝ) ≤ x := by
      have := Int.floor_le x
      have h1z : (1 : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast hx
      linarith
    linarith
  have hnat : ((Nat.floor x : ℕ) : ℤ) = Int.floor x := Int.natCast_floor_eq_floor hx0
  rw [← hnat]
  norm_cast

/-- Classical `Int.floor` universal irrationality for every `c ∉ [1/2, 3/2)`, `α > 1`, and
    every positive-denominator tail `n ≥ N0` (no `Nat.floor` truncation or `1/0 = 0` artifact). -/
lemma c74_not_summable_tail_intFloor_add_const (α c : ℝ) (N0 : ℕ)
    (hα : 1 < α) (hcout : c < 1 / 2 ∨ 3 / 2 ≤ c)
    (hpos : ∀ k : ℕ, (1 : ℤ) ≤ Int.floor (α ^ (2 ^ (N0 + k)) + c)) :
    ¬ Summable (fun k : ℕ =>
      (1 : ℚ) / ((Int.floor (α ^ (2 ^ (N0 + k)) + c) : ℤ) : ℚ)) := by
  intro hsum
  have hnat_tail :
      Summable (fun k : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ (k + N0)) + c) : ℕ) : ℚ)) := by
    refine hsum.congr (fun k => ?_)
    have hcomm : N0 + k = k + N0 := Nat.add_comm N0 k
    rw [c74_intFloor_cast_eq_natFloor _ (hpos k), hcomm]
  have hnat_all :
      Summable (fun n : ℕ => (1 : ℚ) / ((Nat.floor (α ^ (2 ^ n) + c) : ℕ) : ℚ)) :=
    (summable_nat_add_iff N0).mp hnat_tail
  exact c74_not_summable_floor_pow_two_pow_add_const α c hα hcout hnat_all

/-- Classical `Int.floor` sharp `[1/2, 3/2)` phase transition for all `c : ℝ` over
    positive-denominator tails `n ≥ N0`. -/
lemma c74_exists_summable_tail_intFloor_add_const_iff (c : ℝ) :
    (∃ (α : ℝ) (N0 : ℕ), 1 < α ∧
      (∀ k : ℕ, (1 : ℤ) ≤ Int.floor (α ^ (2 ^ (N0 + k)) + c)) ∧
      Summable (fun k : ℕ =>
        (1 : ℚ) / ((Int.floor (α ^ (2 ^ (N0 + k)) + c) : ℤ) : ℚ))) ↔
    1 / 2 ≤ c ∧ c < 3 / 2 := by
  constructor
  · rintro ⟨α, N0, hα, hpos, hsum⟩
    by_contra hnot
    have hcout : c < 1 / 2 ∨ 3 / 2 ≤ c := by
      by_cases h1 : c < 1 / 2
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        exact hnot ⟨not_lt.mp h1, not_le.mp h2⟩
    exact c74_not_summable_tail_intFloor_add_const α c N0 hα hcout hpos hsum
  · rintro ⟨hc1, hc2⟩
    rcases (c74_exists_summable_floor_pow_two_pow_add_const_iff c).mpr ⟨hc1, hc2⟩ with
      ⟨α, hα, hsum⟩
    refine ⟨α, 0, hα, ?_, ?_⟩
    · intro k
      have hpow : (1 : ℝ) < α ^ (2 ^ (0 + k)) := one_lt_pow₀ hα (by positivity)
      exact Int.le_floor.mpr (by push_cast; linarith)
    · refine hsum.congr (fun k => ?_)
      have hpow : (1 : ℝ) < α ^ (2 ^ k) := one_lt_pow₀ hα (by positivity)
      have hposk : (1 : ℤ) ≤ Int.floor (α ^ (2 ^ k) + c) :=
        Int.le_floor.mpr (by push_cast; linarith)
      simp only [zero_add]
      rw [c74_intFloor_cast_eq_natFloor _ hposk]

/-- Classical `Int.floor` sharp `[1/2, 3/2)` phase transition starting at `n = 0` for all `c ≥ 0`
    (where every denominator `⌊α^(2^n) + c⌋ ≥ 1` automatically for every `α > 1`). -/
lemma c74_exists_summable_intFloor_add_const_iff_nonneg (c : ℝ) (hc0 : 0 ≤ c) :
    (∃ α : ℝ, 1 < α ∧
      Summable (fun n : ℕ =>
        (1 : ℚ) / ((Int.floor (α ^ (2 ^ n) + c) : ℤ) : ℚ))) ↔
    1 / 2 ≤ c ∧ c < 3 / 2 := by
  constructor
  · rintro ⟨α, hα, hsum⟩
    have hpos : ∀ k : ℕ, (1 : ℤ) ≤ Int.floor (α ^ (2 ^ (0 + k)) + c) := by
      intro k
      have hpow : (1 : ℝ) < α ^ (2 ^ (0 + k)) := one_lt_pow₀ hα (by positivity)
      exact Int.le_floor.mpr (by push_cast; linarith)
    exact (c74_exists_summable_tail_intFloor_add_const_iff c).mp
      ⟨α, 0, hα, hpos, by simpa only [zero_add] using hsum⟩
  · rintro ⟨hc1, hc2⟩
    rcases (c74_exists_summable_tail_intFloor_add_const_iff c).mpr ⟨hc1, hc2⟩ with
      ⟨α, N0, hα, hpos, hsum⟩
    refine ⟨α, hα, ?_⟩
    rw [← summable_nat_add_iff N0]
    refine hsum.congr (fun k => ?_)
    rw [Nat.add_comm N0 k]

/-- Positive-sequence version of the Aho–Sloane excess divergence dichotomy allowing any `N0 ≥ 0`
    (removing the `N0 ≥ 1` artifact inherited from `StrictMono (a : ℕ → ℕ)` permitting `a 0 = 0`). -/
lemma c74_eventually_sylvester_or_ahoExcess_sum_tendsto_atTop_pos (a : ℕ → ℕ) (ha : StrictMono a)
    (_hpos0 : 0 < a 0)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) (N0 : ℕ) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
      Filter.Tendsto (fun j => ∑ k ∈ Finset.range j, c74_ahoExcess a (N0 + k))
        Filter.atTop Filter.atTop := by
  cases N0 with
  | succ m =>
    exact c74_eventually_sylvester_or_ahoExcess_sum_tendsto_atTop a ha htend hsum (m + 1)
      (Nat.succ_pos m)
  | zero =>
    rcases c74_eventually_sylvester_or_ahoExcess_sum_tendsto_atTop a ha htend hsum 1 le_rfl with
      hsyl | hdiv
    · exact Or.inl hsyl
    · refine Or.inr ?_
      rw [Filter.tendsto_atTop_atTop] at hdiv ⊢
      intro B
      rcases hdiv (B - c74_ahoExcess a 0) with ⟨J, hJ⟩
      refine ⟨J + 1, fun j hj => ?_⟩
      have hsub : 1 ≤ j := by omega
      have hsplit :
          ∑ k ∈ Finset.range j, c74_ahoExcess a (0 + k) =
            c74_ahoExcess a 0 + ∑ k ∈ Finset.range (j - 1), c74_ahoExcess a (1 + k) := by
        have hj_eq : j = (j - 1) + 1 := by omega
        conv_lhs => rw [hj_eq, Finset.sum_range_succ']
        simp only [zero_add, add_comm]
      rw [hsplit]
      have hge := hJ (j - 1) (by omega)
      linarith

/-- Positive-sequence version of Proposition 5.2 (Aho–Sloane excess equivalence) allowing any
    `N0 ≥ 0` (removing the `1 ≤ N0` guard inherited from `StrictMono (a : ℕ → ℕ)`). -/
lemma c74_target_iff_ahoExcess_sum_bdd_above_pos (a : ℕ → ℕ) (ha : StrictMono a)
    (_hpos0 : 0 < a 0)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) (N0 : ℕ) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
      ∃ M : ℝ, ∀ K : ℕ, ∃ j ≥ K, ∑ k ∈ Finset.range j, c74_ahoExcess a (N0 + k) ≤ M := by
  cases N0 with
  | succ m =>
    exact c74_target_iff_ahoExcess_sum_bdd_above a ha htend hsum (m + 1) (Nat.succ_pos m)
  | zero =>
    rw [c74_target_iff_ahoExcess_sum_bdd_above a ha htend hsum 1 le_rfl]
    have hsplit : ∀ j : ℕ, 1 ≤ j →
        ∑ k ∈ Finset.range j, c74_ahoExcess a (0 + k) =
          c74_ahoExcess a 0 + ∑ k ∈ Finset.range (j - 1), c74_ahoExcess a (1 + k) := by
      intro j hj
      have hj_eq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj_eq, Finset.sum_range_succ']
      simp only [zero_add, add_comm]
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M + c74_ahoExcess a 0, fun K => ?_⟩
      rcases hM K with ⟨j, hj, hle⟩
      refine ⟨j + 1, by omega, ?_⟩
      rw [hsplit (j + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      linarith
    · rintro ⟨M, hM⟩
      refine ⟨M - c74_ahoExcess a 0, fun K => ?_⟩
      rcases hM (K + 1) with ⟨j, hj, hle⟩
      refine ⟨j - 1, by omega, ?_⟩
      rw [hsplit j (by omega)] at hle
      linarith
