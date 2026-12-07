import Mathlib

/-!
# Erdős Problem #414 — Coalescence of `h(n) = n + τ(n)` Orbits: Periodicity Elimination, `exitSet` Double-Counting, `τ`-Mass Bounds & Certified Small-Orbit Coalescence (Standalone Verified Library)

Standalone Mathlib-only formalization of **169 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 1 fast
5-cycle tranche (`1h 59m`) for **Erdős Problem #414 (Erdős 1979 / Guy B41)**:

> Let $h(n) = n + \tau(n)$ where $\tau(n)$ is the number of divisors of $n$. Must the forward
> orbits of every pair of positive integers $m, n \ge 1$ eventually coalesce?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Invariant-Set Structural Bounds & Periodicity Elimination (`c4_invariant_const_of_eventually_const`,
   `c4_invariant_gap_lt_two_sqrt`, `c4_invariant_tau_mass_total_gt`,
   `c4_all_coalesces_iff_cofinal_exitSet_invariant_const`, `c4_target_of_eventually_periodic_all`):**
   Proves every non-trivial `h`-invariant partition has gap `< 2√n`, cannot be eventually constant
   or periodic, and obeys sharp `τ`-mass & overshoot lower bounds.
2. **Exit-Set Double-Counting & Mod-4 Parity/Square Arithmetic (`c5_sum_exitSet_card_le_sum_tau`,
   `c5_tau_odd_iff_isSquare`, `c5_h_mod_four_eq_two_of_two_mul_odd_nonSquare`,
   `c5_h_four_mul_prime_mod_four`).**
3. **Certified Small-Orbit Coalescence (`c8_coalesces_le_59`, `c8_target_of_descent_above_59`).**
-/

set_option linter.unusedVariables false

def test_h : ℕ → ℕ := fun n => n + (Nat.divisors n).card
example : test_h^[13] 27 = test_h^[15] 1 := by decide

def c4_witness100 : ℕ → ℕ × ℕ
  | 1 => (0, 0)
  | 2 => (0, 1)
  | 3 => (2, 3)
  | 4 => (0, 2)
  | 5 => (1, 3)
  | 6 => (3, 6)
  | 7 => (0, 3)
  | 8 => (1, 5)
  | 9 => (0, 4)
  | 10 => (2, 6)
  | 11 => (4, 15)
  | 12 => (0, 5)
  | 13 => (3, 15)
  | 14 => (1, 6)
  | 15 => (13, 15)
  | 16 => (2, 11)
  | 17 => (12, 15)
  | 18 => (0, 6)
  | 19 => (11, 15)
  | 20 => (2, 8)
  | 21 => (10, 15)
  | 22 => (1, 7)
  | 23 => (12, 15)
  | 24 => (0, 7)
  | 25 => (9, 15)
  | 26 => (2, 9)
  | 27 => (13, 15)
  | 28 => (2, 9)
  | 29 => (13, 15)
  | 30 => (1, 9)
  | 31 => (12, 15)
  | 32 => (0, 8)
  | 33 => (11, 15)
  | 34 => (1, 9)
  | 35 => (10, 15)
  | 36 => (4, 13)
  | 37 => (9, 15)
  | 38 => (0, 9)
  | 39 => (8, 15)
  | 40 => (2, 12)
  | 41 => (7, 15)
  | 42 => (0, 10)
  | 43 => (6, 15)
  | 44 => (1, 11)
  | 45 => (5, 15)
  | 46 => (1, 11)
  | 47 => (4, 15)
  | 48 => (2, 14)
  | 49 => (3, 15)
  | 50 => (0, 11)
  | 51 => (2, 15)
  | 52 => (2, 13)
  | 53 => (2, 15)
  | 54 => (1, 13)
  | 55 => (1, 15)
  | 56 => (0, 12)
  | 57 => (1, 15)
  | 58 => (1, 13)
  | 59 => (1, 15)
  | 60 => (2, 16)
  | 61 => (2, 17)
  | 62 => (2, 17)
  | 63 => (3, 18)
  | 64 => (0, 13)
  | 65 => (1, 16)
  | 66 => (1, 16)
  | 67 => (1, 16)
  | 68 => (1, 16)
  | 69 => (1, 17)
  | 70 => (1, 17)
  | 71 => (0, 14)
  | 72 => (2, 20)
  | 73 => (0, 15)
  | 74 => (1, 17)
  | 75 => (2, 19)
  | 76 => (2, 19)
  | 77 => (1, 18)
  | 78 => (3, 21)
  | 79 => (1, 18)
  | 80 => (2, 20)
  | 81 => (2, 20)
  | 82 => (1, 19)
  | 83 => (39, 38)
  | 84 => (2, 21)
  | 85 => (38, 38)
  | 86 => (1, 20)
  | 87 => (37, 38)
  | 88 => (2, 22)
  | 89 => (36, 38)
  | 90 => (1, 21)
  | 91 => (35, 38)
  | 92 => (1, 21)
  | 93 => (34, 38)
  | 94 => (1, 21)
  | 95 => (33, 38)
  | 96 => (2, 23)
  | 97 => (32, 38)
  | 98 => (2, 23)
  | 99 => (31, 38)
  | 100 => (3, 24)
  | _ => (0, 0)

def c6_witness100 : ℕ → ℕ × ℕ
  | 1 => (0, 0)
  | 2 => (0, 1)
  | 3 => (2, 3)
  | 4 => (0, 2)
  | 5 => (1, 3)
  | 6 => (3, 6)
  | 7 => (0, 3)
  | 8 => (1, 5)
  | 9 => (0, 4)
  | 10 => (2, 6)
  | 11 => (8, 9)
  | 12 => (0, 5)
  | 13 => (7, 9)
  | 14 => (1, 6)
  | 15 => (6, 9)
  | 16 => (5, 9)
  | 17 => (6, 9)
  | 18 => (0, 6)
  | 19 => (5, 9)
  | 20 => (3, 9)
  | 21 => (4, 9)
  | 22 => (3, 9)
  | 23 => (4, 9)
  | 24 => (0, 7)
  | 25 => (3, 9)
  | 26 => (2, 9)
  | 27 => (13, 15)
  | 28 => (2, 9)
  | 29 => (13, 15)
  | 30 => (1, 9)
  | 31 => (12, 15)
  | 32 => (0, 8)
  | 33 => (11, 15)
  | 34 => (1, 9)
  | 35 => (10, 15)
  | 36 => (8, 15)
  | 37 => (10, 15)
  | 38 => (0, 9)
  | 39 => (9, 15)
  | 40 => (7, 18)
  | 41 => (9, 15)
  | 42 => (0, 10)
  | 43 => (8, 15)
  | 44 => (1, 11)
  | 45 => (7, 15)
  | 46 => (1, 11)
  | 47 => (8, 18)
  | 48 => (6, 18)
  | 49 => (7, 18)
  | 50 => (0, 11)
  | 51 => (6, 15)
  | 52 => (6, 18)
  | 53 => (6, 15)
  | 54 => (5, 18)
  | 55 => (5, 15)
  | 56 => (0, 12)
  | 57 => (4, 15)
  | 58 => (5, 18)
  | 59 => (4, 15)
  | 60 => (26, 38)
  | 61 => (3, 15)
  | 62 => (4, 18)
  | 63 => (2, 15)
  | 64 => (0, 13)
  | 65 => (2, 15)
  | 66 => (3, 18)
  | 67 => (2, 15)
  | 68 => (3, 18)
  | 69 => (1, 15)
  | 70 => (2, 18)
  | 71 => (0, 14)
  | 72 => (25, 38)
  | 73 => (0, 15)
  | 74 => (2, 18)
  | 75 => (0, 16)
  | 76 => (2, 18)
  | 77 => (1, 17)
  | 78 => (1, 18)
  | 79 => (1, 17)
  | 80 => (1, 19)
  | 81 => (0, 17)
  | 82 => (1, 18)
  | 83 => (39, 38)
  | 84 => (24, 38)
  | 85 => (38, 38)
  | 86 => (0, 18)
  | 87 => (37, 38)
  | 88 => (24, 38)
  | 89 => (37, 38)
  | 90 => (0, 19)
  | 91 => (36, 38)
  | 92 => (4, 23)
  | 93 => (36, 38)
  | 94 => (4, 23)
  | 95 => (35, 38)
  | 96 => (23, 38)
  | 97 => (35, 38)
  | 98 => (3, 23)
  | 99 => (34, 38)
  | 100 => (34, 38)
  | _ => (0, 0)

def c1_h (n : ℕ) : ℕ := n + (Nat.divisors n).card

lemma c1_h_gt {n : ℕ} (hn : 1 ≤ n) : n < c1_h n := by
  have hpos : 0 < (Nat.divisors n).card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  unfold c1_h
  omega

lemma c1_h_ge_add_two {n : ℕ} (hn : 2 ≤ n) : n + 2 ≤ c1_h n := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact hn_mem
  have hcard : ({1, n} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have hle : 2 ≤ n.divisors.card := by
    calc 2 = ({1, n} : Finset ℕ).card := hcard.symm
      _ ≤ n.divisors.card := Finset.card_le_card hsub
  unfold c1_h
  omega

lemma c1_h_iter_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ c1_h^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hgt := c1_h_gt ih
    omega

lemma c1_h_iter_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (fun k => c1_h^[k] n) := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  rw [Function.iterate_succ_apply']
  exact c1_h_gt (c1_h_iter_pos hn k)

lemma c1_h_iter_ge_add {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : n + k ≤ c1_h^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hgt := c1_h_gt (c1_h_iter_pos hn k)
    omega

def c1_Coalesces (m n : ℕ) : Prop := ∃ i j : ℕ, c1_h^[i] m = c1_h^[j] n

lemma c1_coalesces_refl (n : ℕ) : c1_Coalesces n n := ⟨0, 0, rfl⟩

lemma c1_coalesces_symm {m n : ℕ} (h : c1_Coalesces m n) : c1_Coalesces n m := by
  rcases h with ⟨i, j, hij⟩
  exact ⟨j, i, hij.symm⟩

lemma c1_coalesces_trans {a b c : ℕ} (hab : c1_Coalesces a b) (hbc : c1_Coalesces b c) :
    c1_Coalesces a c := by
  rcases hab with ⟨i1, j1, h1⟩
  rcases hbc with ⟨i2, j2, h2⟩
  refine ⟨i2 + i1, j1 + j2, ?_⟩
  rw [Function.iterate_add_apply, h1, ← Function.iterate_add_apply, Nat.add_comm i2 j1,
      Function.iterate_add_apply, h2, ← Function.iterate_add_apply]

lemma c1_coalesces_step (n : ℕ) : c1_Coalesces n (c1_h n) := ⟨1, 0, rfl⟩

lemma c1_coalesces_of_all_to_one (h : ∀ n : ℕ, 1 ≤ n → c1_Coalesces n 1) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  intro m n hm hn
  exact c1_coalesces_trans (h m hm) (c1_coalesces_symm (h n hn))

lemma c2_divisors_card_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (Nat.divisors n).card ≤ 2 * Nat.sqrt n := by
  let S := Finset.Icc 1 (Nat.sqrt n)
  have hsub : n.divisors ⊆ S ∪ S.image (fun d => n / d) := by
    intro d hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    by_cases hle : d ≤ Nat.sqrt n
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨n / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdvd
        exact Nat.div_pos hd_le (by omega)
      · have hgt : Nat.sqrt n < d := by omega
        have hmul : (n / d) * d = n := Nat.div_mul_cancel hdvd
        by_contra hbig
        have h1 : Nat.sqrt n + 1 ≤ n / d := by omega
        have h2 : Nat.sqrt n + 1 ≤ d := by omega
        have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (n / d) * d := Nat.mul_le_mul h1 h2
        have h4 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
        omega
      · exact Nat.div_div_self hdvd (by omega)
  have hS : S.card = Nat.sqrt n := by
    simp [S]
  calc n.divisors.card
      ≤ (S ∪ S.image (fun d => n / d)).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image (fun d => n / d)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * Nat.sqrt n := by rw [hS]; omega

lemma c2_h_le_add_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    c1_h n ≤ n + 2 * Nat.sqrt n := by
  unfold c1_h
  have h := c2_divisors_card_le_two_sqrt hn
  omega

lemma c2_h_iter_lt_sq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    c1_h^[k] n < (Nat.sqrt n + 1 + k) ^ 2 := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    simpa [pow_two] using Nat.lt_succ_sqrt n
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set m := c1_h^[k] n
    have hm_pos : 1 ≤ m := c1_h_iter_pos hn k
    have hstep : c1_h m ≤ m + 2 * Nat.sqrt m := c2_h_le_add_two_sqrt hm_pos
    set s := Nat.sqrt n + 1 + k
    have hsqrt_lt : Nat.sqrt m < s := by
      by_contra hge
      have hle : s ≤ Nat.sqrt m := by omega
      have hsq : s * s ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul hle hle
      have hmsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
      have hih : m < s * s := by simpa [pow_two] using ih
      omega
    have hnext : (Nat.sqrt n + 1 + (k + 1)) ^ 2 = s * s + 2 * s + 1 := by
      have : Nat.sqrt n + 1 + (k + 1) = s + 1 := by omega
      rw [this]
      ring
    have hih' : m < s * s := by simpa [pow_two] using ih
    omega

lemma c2_coalesces_iterate_left (n k : ℕ) : c1_Coalesces n (c1_h^[k] n) :=
  ⟨k, 0, rfl⟩

lemma c2_coalesces_iterate_iff (m n a b : ℕ) :
    c1_Coalesces (c1_h^[a] m) (c1_h^[b] n) ↔ c1_Coalesces m n := by
  constructor
  · intro h
    exact c1_coalesces_trans (c2_coalesces_iterate_left m a)
      (c1_coalesces_trans h (c1_coalesces_symm (c2_coalesces_iterate_left n b)))
  · intro h
    exact c1_coalesces_trans (c1_coalesces_symm (c2_coalesces_iterate_left m a))
      (c1_coalesces_trans h (c2_coalesces_iterate_left n b))

lemma c2_coalesces_all_of_consecutive
    (hstep : ∀ n : ℕ, 1 ≤ n → c1_Coalesces n (n + 1)) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  apply c1_coalesces_of_all_to_one
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact c1_coalesces_refl 1
    · have hk1 : 1 ≤ k := by omega
      exact c1_coalesces_trans (c1_coalesces_symm (hstep k hk1)) (ih hk1)

lemma c2_coalesces_all_of_cutoff_and_descent (N : ℕ)
    (hbase : ∀ n : ℕ, 1 ≤ n → n ≤ N → c1_Coalesces n 1)
    (hdesc : ∀ n : ℕ, N < n → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ c1_Coalesces n m) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  apply c1_coalesces_of_all_to_one
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hle : n ≤ N
    · exact hbase n hn hle
    · rcases hdesc n (by omega) with ⟨m, hm1, hmlt, hcm⟩
      exact c1_coalesces_trans hcm (ih m hmlt hm1)

lemma c3_odd_card_divisors_iff_isSquare {n : ℕ} (hn : 1 ≤ n) :
    Odd (Nat.divisors n).card ↔ IsSquare n := by
  have hne : n ≠ 0 := by omega
  let fix := n.divisors.filter (fun d => d * d = n)
  let rest := n.divisors.filter (fun d => d * d ≠ n)
  have hpart : n.divisors.card = fix.card + rest.card := by
    have hdisj : Disjoint fix rest := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [fix, rest, Finset.mem_filter] at hd1 hd2
      exact hd2.2 hd1.2
    have hunion : n.divisors = fix ∪ rest := by
      ext d
      simp only [fix, rest, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hrest_even : Even rest.card := by
    let lt_part := rest.filter (fun d => d < n / d)
    let gt_part := rest.filter (fun d => n / d < d)
    have hdisj : Disjoint lt_part gt_part := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [lt_part, gt_part, Finset.mem_filter] at hd1 hd2
      omega
    have hunion : rest = lt_part ∪ gt_part := by
      ext d
      simp only [lt_part, gt_part, rest, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ⟨hd, hneq⟩
        have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        by_cases hlt : d < n / d
        · left; exact ⟨⟨hd, hneq⟩, hlt⟩
        · right
          refine ⟨⟨hd, hneq⟩, ?_⟩
          have hne_div : d ≠ n / d := by
            intro heq
            apply hneq
            rw [← heq] at hmul
            exact hmul
          omega
      · intro h
        rcases h with ⟨⟨hd, hneq⟩, _⟩ | ⟨⟨hd, hneq⟩, _⟩ <;> exact ⟨hd, hneq⟩
    have hbij : lt_part.card = gt_part.card := by
      refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
      · intro d hd
        simp only [lt_part, gt_part, rest, Finset.mem_filter] at hd ⊢
        rcases hd with ⟨⟨hd_div, hd_neq⟩, hd_lt⟩
        have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd_div
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
        have hndvd : n / d ∣ n := Nat.div_dvd_of_dvd hdvd
        have hinv : n / (n / d) = d := Nat.div_div_self hdvd (by omega)
        refine ⟨⟨Nat.mem_divisors.mpr ⟨hndvd, hne⟩, ?_⟩, ?_⟩
        · intro hsq
          have hmul : (n / d) * d = n := Nat.div_mul_cancel hdvd
          have hpos2 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
          have heq : n / d = d := by nlinarith
          exact hd_neq (by nlinarith)
        · rw [hinv]; exact hd_lt
      · intro a ha b hb hab
        simp only [lt_part, rest, Finset.mem_filter] at ha hb
        have ha_dvd : a ∣ n := Nat.dvd_of_mem_divisors ha.1.1
        have hb_dvd : b ∣ n := Nat.dvd_of_mem_divisors hb.1.1
        have ha_inv : n / (n / a) = a := Nat.div_div_self ha_dvd (by omega)
        have hb_inv : n / (n / b) = b := Nat.div_div_self hb_dvd (by omega)
        rw [← ha_inv, hab, hb_inv]
      · intro b hb
        simp only [lt_part, gt_part, rest, Finset.mem_filter] at hb ⊢
        rcases hb with ⟨⟨hb_div, hb_neq⟩, hb_gt⟩
        have hbdvd : b ∣ n := Nat.dvd_of_mem_divisors hb_div
        have hb_pos : 0 < b := Nat.pos_of_mem_divisors hb_div
        have hnbdvd : n / b ∣ n := Nat.div_dvd_of_dvd hbdvd
        have hinv : n / (n / b) = b := Nat.div_div_self hbdvd (by omega)
        refine ⟨n / b, ⟨⟨Nat.mem_divisors.mpr ⟨hnbdvd, hne⟩, ?_⟩, ?_⟩, hinv⟩
        · intro hsq
          have hmul : (n / b) * b = n := Nat.div_mul_cancel hbdvd
          have hpos2 : 0 < n / b := Nat.div_pos (Nat.le_of_dvd (by omega) hbdvd) hb_pos
          have heq : n / b = b := by nlinarith
          exact hb_neq (by nlinarith)
        · rw [hinv]; exact hb_gt
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
    exact ⟨gt_part.card, rfl⟩
  constructor
  · intro hodd
    have hfix_ne : fix.card ≠ 0 := by
      rcases hrest_even with ⟨r, hr⟩
      rcases hodd with ⟨k, hk⟩
      omega
    have hne_fix : fix.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hfix_ne)
    rcases hne_fix with ⟨d, hd⟩
    simp only [fix, Finset.mem_filter] at hd
    exact ⟨d, hd.2.symm⟩
  · intro hsq
    rcases hsq with ⟨r, hr⟩
    have hfix_eq : fix = {r} := by
      ext d
      simp only [fix, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨_, hd⟩
        nlinarith
      · intro h
        rw [h]
        refine ⟨Nat.mem_divisors.mpr ⟨⟨r, hr⟩, hne⟩, hr.symm⟩
    rw [hpart, hfix_eq, Finset.card_singleton]
    rcases hrest_even with ⟨k, hk⟩
    exact ⟨k, by omega⟩

lemma c3_h_parity_flip_iff_isSquare {n : ℕ} (hn : 1 ≤ n) :
    c1_h n % 2 ≠ n % 2 ↔ IsSquare n := by
  rw [← c3_odd_card_divisors_iff_isSquare hn]
  unfold c1_h
  rw [Nat.odd_iff]
  omega

lemma c3_h_parity_eq_iff_not_isSquare {n : ℕ} (hn : 1 ≤ n) :
    c1_h n % 2 = n % 2 ↔ ¬ IsSquare n := by
  have h := c3_h_parity_flip_iff_isSquare hn
  tauto

lemma c3_exists_orbit_bracket {a n : ℕ} (ha : 1 ≤ a) (hle : a ≤ n) :
    ∃ j : ℕ, c1_h^[j] a ≤ n ∧ n < c1_h^[j + 1] a := by
  have hS : ∃ k : ℕ, n < c1_h^[k] a := by
    refine ⟨n + 1, ?_⟩
    have hge := c1_h_iter_ge_add ha (n + 1)
    omega
  let k := Nat.find hS
  have hk : n < c1_h^[k] a := Nat.find_spec hS
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, Function.iterate_zero, id_eq] at hk
    omega
  refine ⟨k - 1, ?_, ?_⟩
  · have hlt : k - 1 < k := by omega
    have hnot : ¬ (n < c1_h^[k - 1] a) := Nat.find_min hS hlt
    omega
  · have heq : k - 1 + 1 = k := by omega
    rw [heq]
    exact hk

lemma c3_orbit_gap_le_two_sqrt {a : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    c1_h^[j + 1] a - c1_h^[j] a ≤ 2 * Nat.sqrt (c1_h^[j] a) := by
  rw [Function.iterate_succ_apply']
  have hle := c2_h_le_add_two_sqrt (c1_h_iter_pos ha j)
  omega

lemma c3_not_coalesces_strict_bracket {a m : ℕ} (ha : 1 ≤ a)
    (hnc : ¬ c1_Coalesces m a) (i : ℕ) (hle : a ≤ c1_h^[i] m) :
    ∃ j : ℕ, c1_h^[j] a < c1_h^[i] m ∧ c1_h^[i] m < c1_h^[j + 1] a := by
  rcases c3_exists_orbit_bracket ha hle with ⟨j, hj_le, hj_lt⟩
  refine ⟨j, ?_, hj_lt⟩
  have hne : c1_h^[i] m ≠ c1_h^[j] a := fun heq => hnc ⟨i, j, heq⟩
  omega

lemma c4_h_iter_ge_add_two_mul {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    n + 2 * k ≤ c1_h^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hge2 : 2 ≤ c1_h^[k] n := by omega
    have hstep := c1_h_ge_add_two hge2
    omega

lemma c4_h_prime {p : ℕ} (hp : Nat.Prime p) : c1_h p = p + 2 := by
  unfold c1_h
  rw [hp.divisors, Finset.card_pair (Nat.Prime.one_lt hp).ne]

lemma c4_h_prime_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    c1_h (p ^ k) = p ^ k + (k + 1) := by
  unfold c1_h
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma c4_h_iter_parity_eq_of_no_square {n : ℕ} (hn : 1 ≤ n) (i : ℕ)
    (hno : ∀ k < i, ¬ IsSquare (c1_h^[k] n)) :
    c1_h^[i] n % 2 = n % 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hstep : c1_h (c1_h^[i] n) % 2 = c1_h^[i] n % 2 :=
      (c3_h_parity_eq_iff_not_isSquare (c1_h_iter_pos hn i)).mpr (hno i (Nat.lt_succ_self i))
    rw [hstep]
    exact ih (fun k hk => hno k (Nat.lt_succ_of_lt hk))

lemma c4_coalesces_opposite_parity_hits_square {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hpar : m % 2 ≠ n % 2) (hcoal : c1_Coalesces m n) :
    (∃ i : ℕ, IsSquare (c1_h^[i] m)) ∨ (∃ j : ℕ, IsSquare (c1_h^[j] n)) := by
  by_contra hnone
  push Not at hnone
  rcases hcoal with ⟨i, j, hij⟩
  have hm_par : c1_h^[i] m % 2 = m % 2 :=
    c4_h_iter_parity_eq_of_no_square hm i (fun k _ => hnone.1 k)
  have hn_par : c1_h^[j] n % 2 = n % 2 :=
    c4_h_iter_parity_eq_of_no_square hn j (fun k _ => hnone.2 k)
  rw [hij, hn_par] at hm_par
  exact hpar hm_par.symm

lemma c4_coalesces_one_iff_not_forever_bracketed {m : ℕ} (hm : 1 ≤ m) :
    c1_Coalesces m 1 ↔
      ¬ (∀ i : ℕ, ∃ j : ℕ, c1_h^[j] 1 < c1_h^[i] m ∧ c1_h^[i] m < c1_h^[j + 1] 1) := by
  constructor
  · intro hcoal hbrack
    rcases hcoal with ⟨i, j0, hij⟩
    rcases hbrack i with ⟨j, hlt1, hlt2⟩
    rw [hij] at hlt1 hlt2
    have hmono := c1_h_iter_strictMono (n := 1) (by omega)
    have hj1 : j < j0 := hmono.lt_iff_lt.mp hlt1
    have hj2 : j0 < j + 1 := hmono.lt_iff_lt.mp hlt2
    omega
  · intro hnot
    by_contra hnc
    apply hnot
    intro i
    exact c3_not_coalesces_strict_bracket (a := 1) (by omega) hnc i (c1_h_iter_pos hm i)

lemma c5_coalesces_equivalence : Equivalence c1_Coalesces :=
  ⟨c1_coalesces_refl, fun h => c1_coalesces_symm h, fun h1 h2 => c1_coalesces_trans h1 h2⟩

lemma c5_h_iter_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun k => c1_h^[k] n) :=
  (c1_h_iter_strictMono hn).injective

lemma c5_h_iter_unbounded {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    ∃ k : ℕ, B < c1_h^[k] n := by
  refine ⟨B + 1, ?_⟩
  have hge := c1_h_iter_ge_add hn (B + 1)
  omega

lemma c5_h_not_injective : ¬ Function.Injective c1_h := by
  intro hinj
  have h89 : c1_h 8 = c1_h 9 := by decide
  have : (8 : ℕ) = 9 := hinj h89
  omega

lemma c5_coalesces_prime_add_two {p : ℕ} (hp : Nat.Prime p) :
    c1_Coalesces p (p + 2) := by
  refine ⟨1, 0, ?_⟩
  simpa using c4_h_prime hp

lemma c5_not_isSquare_between_sq {r m : ℕ}
    (h1 : r * r < m) (h2 : m < (r + 1) * (r + 1)) : ¬ IsSquare m := by
  rintro ⟨s, hs⟩
  by_cases hle : s ≤ r
  · have : s * s ≤ r * r := Nat.mul_le_mul hle hle
    omega
  · have hge : r + 1 ≤ s := by omega
    have : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul hge hge
    omega

lemma c5_h_parity_eq_between_sq {r m : ℕ}
    (h1 : r * r < m) (h2 : m < (r + 1) * (r + 1)) :
    c1_h m % 2 = m % 2 := by
  have hm : 1 ≤ m := by omega
  exact (c3_h_parity_eq_iff_not_isSquare hm).mpr (c5_not_isSquare_between_sq h1 h2)

lemma c5_orbit_prefix_le {n X k : ℕ} (hn : 1 ≤ n)
    (hk : Nat.sqrt n + 1 + k ≤ Nat.sqrt X) :
    c1_h^[k] n ≤ X := by
  have hlt : c1_h^[k] n < (Nat.sqrt n + 1 + k) ^ 2 := c2_h_iter_lt_sq hn k
  have hsq : (Nat.sqrt n + 1 + k) ^ 2 ≤ Nat.sqrt X * Nat.sqrt X := by
    simpa [pow_two] using Nat.mul_le_mul hk hk
  have hle : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
  omega

lemma c6_card_divisors_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [Nat.Coprime.divisors_mul hcop, Finset.card_map, Finset.card_attach, Finset.card_product]

lemma c6_h_prime_mul_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    c1_h (p * q) = p * q + 4 := by
  unfold c1_h
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  rw [c6_card_divisors_mul_of_coprime hcop]
  have hp_card : p.divisors.card = 2 := by
    rw [hp.divisors, Finset.card_pair (Nat.Prime.one_lt hp).ne]
  have hq_card : q.divisors.card = 2 := by
    rw [hq.divisors, Finset.card_pair (Nat.Prime.one_lt hq).ne]
  rw [hp_card, hq_card]

lemma c6_h_two_mul_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    c1_h (2 * p) = 2 * p + 4 :=
  c6_h_prime_mul_prime Nat.prime_two hp (Ne.symm hp2)

lemma c6_h_sq_prime {p : ℕ} (hp : Nat.Prime p) :
    c1_h (p ^ 2) = p ^ 2 + 3 :=
  c4_h_prime_pow hp 2

lemma c6_coalesces_sq_prime_add_three {p : ℕ} (hp : Nat.Prime p) :
    c1_Coalesces (p ^ 2) (p ^ 2 + 3) := by
  refine ⟨1, 0, ?_⟩
  simpa using c6_h_sq_prime hp

lemma c6_orbit_gap_ge_two {a : ℕ} (ha : 2 ≤ a) (j : ℕ) :
    2 ≤ c1_h^[j + 1] a - c1_h^[j] a := by
  rw [Function.iterate_succ_apply']
  have hge2 : 2 ≤ c1_h^[j] a := by
    have := c1_h_iter_ge_add (by omega : 1 ≤ a) j
    omega
  have hstep := c1_h_ge_add_two hge2
  omega

def c6_witness10 : ℕ → ℕ × ℕ
  | 1 => (0, 0)
  | 2 => (0, 1)
  | 3 => (2, 3)
  | 4 => (0, 2)
  | 5 => (1, 3)
  | 6 => (3, 6)
  | 7 => (0, 3)
  | 8 => (1, 5)
  | 9 => (0, 4)
  | 10 => (2, 6)
  | _ => (0, 0)

def c7_witness50 : ℕ → ℕ × ℕ
  | 11 => (8, 9)
  | 12 => (0, 5)
  | 13 => (7, 9)
  | 14 => (1, 6)
  | 15 => (6, 9)
  | 16 => (5, 9)
  | 17 => (6, 9)
  | 18 => (0, 6)
  | 19 => (5, 9)
  | 20 => (3, 9)
  | 21 => (4, 9)
  | 22 => (3, 9)
  | 23 => (4, 9)
  | 24 => (0, 7)
  | 25 => (3, 9)
  | 26 => (2, 9)
  | 27 => (13, 15)
  | 28 => (2, 9)
  | 29 => (13, 15)
  | 30 => (1, 9)
  | 31 => (12, 15)
  | 32 => (0, 8)
  | 33 => (11, 15)
  | 34 => (1, 9)
  | 35 => (10, 15)
  | 36 => (8, 15)
  | 37 => (10, 15)
  | 38 => (0, 9)
  | 39 => (9, 15)
  | 40 => (7, 18)
  | 41 => (9, 15)
  | 42 => (0, 10)
  | 43 => (8, 15)
  | 44 => (1, 11)
  | 45 => (7, 15)
  | 46 => (1, 11)
  | 47 => (8, 18)
  | 48 => (6, 18)
  | 49 => (7, 18)
  | 50 => (0, 11)
  | _ => (0, 0)

lemma c7_h_sq_parity_flip {r : ℕ} (hr : 1 ≤ r) :
    c1_h (r * r) % 2 ≠ (r * r) % 2 :=
  (c3_h_parity_flip_iff_isSquare (by nlinarith)).mpr ⟨r, rfl⟩

def c8_witness59 : ℕ → ℕ × ℕ
  | 51 => (6, 15)
  | 52 => (6, 18)
  | 53 => (6, 15)
  | 54 => (5, 18)
  | 55 => (5, 15)
  | 56 => (0, 12)
  | 57 => (4, 15)
  | 58 => (5, 18)
  | 59 => (4, 15)
  | _ => (0, 0)

lemma c8_coalesces_iff_tail_agree (m n : ℕ) :
    c1_Coalesces m n ↔ ∃ i0 j0 : ℕ, ∀ k : ℕ, c1_h^[i0 + k] m = c1_h^[j0 + k] n := by
  constructor
  · rintro ⟨i0, j0, hij⟩
    refine ⟨i0, j0, fun k => ?_⟩
    rw [Nat.add_comm i0 k, Nat.add_comm j0 k,
      Function.iterate_add_apply, Function.iterate_add_apply, hij]
  · rintro ⟨i0, j0, h⟩
    exact ⟨i0, j0, h 0⟩

lemma c8_h_sq_even {r : ℕ} (hr : 1 ≤ r) (heven : r % 2 = 0) :
    c1_h (r * r) % 2 = 1 := by
  have hflip := c7_h_sq_parity_flip hr
  have hsq : (r * r) % 2 = 0 := by
    rw [Nat.mul_mod, heven]
  omega

lemma c8_h_sq_odd {r : ℕ} (hodd : r % 2 = 1) :
    c1_h (r * r) % 2 = 0 := by
  have hr : 1 ≤ r := by omega
  have hflip := c7_h_sq_parity_flip hr
  have hsq : (r * r) % 2 = 1 := by
    rw [Nat.mul_mod, hodd]
  omega

def c2_exitSet (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => X < c1_h n)

def c2_overshoot (X : ℕ) : ℕ :=
  ∑ r ∈ c2_exitSet X, (c1_h r - X)

def c2_landingSet (X : ℕ) : Finset ℕ :=
  (c2_exitSet X).filter (fun r => c1_h r = X + 1)

def c2_mergeCount (X : ℕ) : ℕ :=
  (c2_landingSet X).card - 1

def c2_sourceIndicator (X : ℕ) : ℕ :=
  if (c2_landingSet X).card = 0 then 1 else 0

lemma c2_coalesces_exitSet_aux (X : ℕ) :
    ∀ k n : ℕ, 1 ≤ n → n ≤ X → X - n = k →
      ∃ r ∈ c2_exitSet X, c1_Coalesces n r := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hn1 hnX hk
    by_cases hgt : X < c1_h n
    · refine ⟨n, ?_, c5_coalesces_equivalence.refl n⟩
      simp only [c2_exitSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn1, hnX⟩, hgt⟩
    · have hle : c1_h n ≤ X := Nat.le_of_not_lt hgt
      have hstep : n < c1_h n := c1_h_gt hn1
      have h1 : 1 ≤ c1_h n := by omega
      have hlt : X - c1_h n < k := by omega
      obtain ⟨r, hr, hcoal⟩ := ih (X - c1_h n) hlt (c1_h n) h1 hle rfl
      exact ⟨r, hr, c5_coalesces_equivalence.trans (c1_coalesces_step n) hcoal⟩

lemma c2_coalesces_exitSet {X n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    ∃ r ∈ c2_exitSet X, c1_Coalesces n r :=
  c2_coalesces_exitSet_aux X (X - n) n hn1 hnX rfl

lemma c2_overshoot_step (X : ℕ) :
    c2_overshoot (X + 1) + (c2_exitSet X).card =
      c2_overshoot X + (X + 1).divisors.card := by
  let S := (c2_exitSet X).filter (fun r => X + 1 < c1_h r)
  have hnotmem : X + 1 ∉ S := by
    simp only [S, c2_exitSet, Finset.mem_filter, Finset.mem_Icc]
    omega
  have h_eq : c2_exitSet (X + 1) = insert (X + 1) S := by
    ext r
    simp only [S, c2_exitSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hr : r = X + 1
      · exact Or.inl hr
      · exact Or.inr ⟨⟨⟨h1, by omega⟩, by omega⟩, h3⟩
    · rintro (rfl | ⟨⟨⟨h1, h2⟩, _⟩, h3⟩)
      · exact ⟨⟨by omega, le_rfl⟩, c1_h_gt (by omega)⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  have h_sum_S : ∑ r ∈ S, (c1_h r - (X + 1)) = ∑ r ∈ c2_exitSet X, (c1_h r - (X + 1)) := by
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro r _
    split_ifs <;> omega
  have h_card : (c2_exitSet X).card = ∑ _r ∈ c2_exitSet X, 1 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
  have h_combine :
      (∑ r ∈ c2_exitSet X, (c1_h r - (X + 1))) + (c2_exitSet X).card = c2_overshoot X := by
    rw [h_card, ← Finset.sum_add_distrib]
    unfold c2_overshoot
    refine Finset.sum_congr rfl ?_
    intro r hr
    simp only [c2_exitSet, Finset.mem_filter] at hr
    omega
  have h_top : c1_h (X + 1) - (X + 1) = (X + 1).divisors.card := by
    dsimp only [c1_h]
    omega
  have h_ov : c2_overshoot (X + 1) =
      (X + 1).divisors.card + ∑ r ∈ c2_exitSet X, (c1_h r - (X + 1)) := by
    unfold c2_overshoot
    rw [h_eq, Finset.sum_insert hnotmem, h_top, h_sum_S]
  omega

lemma c2_overshoot_add_sum_exitSet (N : ℕ) :
    c2_overshoot N + ∑ X ∈ Finset.range N, (c2_exitSet X).card =
      ∑ n ∈ Finset.Icc 1 N, n.divisors.card := by
  induction N with
  | zero =>
    simp only [c2_overshoot, c2_exitSet, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.filter_empty, Finset.sum_empty, Finset.range_zero, add_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hstep := c2_overshoot_step N
    omega

lemma c2_sum_divisors_eq_sum_div (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, n.divisors.card = ∑ d ∈ Finset.Icc 1 N, N / d := by
  induction N with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
        Nat.div_self (by omega : 0 < N + 1)]
    have h_step_div :
        ∑ d ∈ Finset.Icc 1 N, (N + 1) / d =
          (∑ d ∈ Finset.Icc 1 N, N / d) +
            ∑ d ∈ Finset.Icc 1 N, (if d ∣ N + 1 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro d _
      exact Nat.succ_div
    have h_filter_eq :
        (Finset.Icc 1 (N + 1)).filter (fun d => d ∣ N + 1) = (N + 1).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hd⟩
        exact ⟨hd, by omega⟩
      · rintro ⟨hd, _⟩
        have hd0 : d ≠ 0 := by
          intro h0
          subst h0
          simp at hd
        exact ⟨⟨by omega, Nat.le_of_dvd (by omega) hd⟩, hd⟩
    have h_div_full :
        ∑ d ∈ Finset.Icc 1 (N + 1), (if d ∣ N + 1 then 1 else 0) =
          (N + 1).divisors.card := by
      rw [← Finset.sum_filter, h_filter_eq, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)] at h_div_full
    have h_dvd_self : (if N + 1 ∣ N + 1 then (1 : ℕ) else 0) = 1 := by
      simp only [dvd_rfl, ↓reduceIte]
    omega

lemma c2_toy_sum_exitSet_le_div_sum (N : ℕ) :
    ∑ X ∈ Finset.range N, (c2_exitSet X).card ≤ ∑ d ∈ Finset.Icc 1 N, N / d := by
  have h1 := c2_overshoot_add_sum_exitSet N
  have h2 := c2_sum_divisors_eq_sum_div N
  omega

lemma c2_overshoot_le_sum_div (N : ℕ) :
    c2_overshoot N ≤ ∑ d ∈ Finset.Icc 1 N, N / d := by
  have h1 := c2_overshoot_add_sum_exitSet N
  have h2 := c2_sum_divisors_eq_sum_div N
  omega

lemma c2_exists_small_exitSet {N : ℕ} (hN : 1 ≤ N) :
    ∃ X ∈ Finset.Ico N (2 * N),
      N * (c2_exitSet X).card ≤ ∑ d ∈ Finset.Icc 1 (2 * N), (2 * N) / d := by
  set S := ∑ d ∈ Finset.Icc 1 (2 * N), (2 * N) / d
  have h_all : ∑ X ∈ Finset.range (2 * N), (c2_exitSet X).card ≤ S :=
    c2_toy_sum_exitSet_le_div_sum (2 * N)
  have h_sub : Finset.Ico N (2 * N) ⊆ Finset.range (2 * N) := by
    intro x hx
    simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
    omega
  have h_win : ∑ X ∈ Finset.Ico N (2 * N), (c2_exitSet X).card ≤ S :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => Nat.zero_le _)) h_all
  by_contra h
  push Not at h
  have h_sum_lt :
      ∑ _X ∈ Finset.Ico N (2 * N), (S + 1) ≤
        ∑ X ∈ Finset.Ico N (2 * N), N * (c2_exitSet X).card :=
    Finset.sum_le_sum (fun X hX => Nat.succ_le_of_lt (h X hX))
  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, ← Finset.mul_sum] at h_sum_lt
  have h_card : 2 * N - N = N := by omega
  rw [h_card] at h_sum_lt
  have h_mul : N * ∑ X ∈ Finset.Ico N (2 * N), (c2_exitSet X).card ≤ N * S :=
    Nat.mul_le_mul_left N h_win
  nlinarith

lemma c2_sum_div_dyadic_block (M j : ℕ) :
    ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), M / d ≤ M := by
  have h_le :
      ∑ d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), M / d ≤
        ∑ _d ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (M / 2 ^ j) := by
    refine Finset.sum_le_sum ?_
    intro d hd
    simp only [Finset.mem_Ico] at hd
    exact Nat.div_le_div_left hd.1 (Nat.pos_of_ne_zero (by positivity))
  have h_card : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j := by
    rw [Nat.card_Ico, pow_succ]
    omega
  rw [Finset.sum_const, h_card, smul_eq_mul] at h_le
  exact le_trans h_le (Nat.mul_div_le M (2 ^ j))

lemma c2_sum_div_Ico_pow_le (M k : ℕ) :
    ∑ d ∈ Finset.Ico 1 (2 ^ k), M / d ≤ k * M := by
  induction k with
  | zero =>
    simp only [pow_zero, Finset.Ico_self, Finset.sum_empty, zero_mul, le_refl]
  | succ k ih =>
    have h_split :
        ∑ d ∈ Finset.Ico 1 (2 ^ (k + 1)), M / d =
          (∑ d ∈ Finset.Ico 1 (2 ^ k), M / d) +
            ∑ d ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), M / d := by
      rw [Finset.sum_Ico_consecutive (f := fun d => M / d)
        (Nat.one_le_two_pow) (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))]
    have h_block := c2_sum_div_dyadic_block M k
    rw [h_split, Nat.succ_mul]
    omega

lemma c2_sum_div_le_mul_log (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, M / d ≤ (Nat.log 2 M + 1) * M := by
  have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) M
  have hsub : Finset.Icc 1 M ⊆ Finset.Ico 1 (2 ^ (Nat.log 2 M + 1)) := by
    intro d hd
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hd ⊢
    omega
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    (c2_sum_div_Ico_pow_le M (Nat.log 2 M + 1))

lemma c2_exists_exitSet_le_two_log {N : ℕ} (hN : 1 ≤ N) :
    ∃ X ∈ Finset.Ico N (2 * N),
      (c2_exitSet X).card ≤ 2 * (Nat.log 2 (2 * N) + 1) := by
  obtain ⟨X, hX, hbound⟩ := c2_exists_small_exitSet hN
  refine ⟨X, hX, ?_⟩
  have hlog := c2_sum_div_le_mul_log (2 * N)
  have hcomb : N * (c2_exitSet X).card ≤ (Nat.log 2 (2 * N) + 1) * (2 * N) :=
    le_trans hbound hlog
  have hmul : N * (c2_exitSet X).card ≤ N * (2 * (Nat.log 2 (2 * N) + 1)) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < N)

lemma c2_card_disjoint_orbits_le_exitSet {X : ℕ} {S : Finset ℕ}
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ X)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ c1_Coalesces u v) :
    S.card ≤ (c2_exitSet X).card := by
  classical
  let f : ℕ → ℕ := fun n =>
    if hn : n ∈ S then (c2_coalesces_exitSet (hS n hn).1 (hS n hn).2).choose else 0
  have hf_mem : ∀ n ∈ S, f n ∈ c2_exitSet X := by
    intro n hn
    dsimp only [f]
    rw [dif_pos hn]
    exact (c2_coalesces_exitSet (hS n hn).1 (hS n hn).2).choose_spec.1
  have hf_coal : ∀ n ∈ S, c1_Coalesces n (f n) := by
    intro n hn
    dsimp only [f]
    rw [dif_pos hn]
    exact (c2_coalesces_exitSet (hS n hn).1 (hS n hn).2).choose_spec.2
  refine Finset.card_le_card_of_injOn f hf_mem ?_
  intro u hu v hv huv
  by_contra hne
  have hcu : c1_Coalesces u (f u) := hf_coal u hu
  have hcv : c1_Coalesces v (f v) := hf_coal v hv
  rw [huv] at hcu
  exact hdisj u hu v hv hne (c1_coalesces_trans hcu (c1_coalesces_symm hcv))

lemma c2_card_disjoint_orbits_le_two_log {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ}
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ c1_Coalesces u v) :
    S.card ≤ 2 * (Nat.log 2 (2 * N) + 1) := by
  obtain ⟨X, hX, hcard⟩ := c2_exists_exitSet_le_two_log hN
  simp only [Finset.mem_Ico] at hX
  have hSX : ∀ n ∈ S, 1 ≤ n ∧ n ≤ X := by
    intro n hn
    obtain ⟨h1, hle⟩ := hS n hn
    exact ⟨h1, le_trans hle hX.1⟩
  exact le_trans (c2_card_disjoint_orbits_le_exitSet hSX hdisj) hcard

lemma c2_mem_exitSet_self {X : ℕ} (hX : 1 ≤ X) : X ∈ c2_exitSet X := by
  simp only [c2_exitSet, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hX, le_rfl⟩, c1_h_gt hX⟩

lemma c2_card_le_overshoot (X : ℕ) : (c2_exitSet X).card ≤ c2_overshoot X := by
  have h_card : (c2_exitSet X).card = ∑ _r ∈ c2_exitSet X, 1 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [h_card]
  unfold c2_overshoot
  refine Finset.sum_le_sum ?_
  intro r hr
  simp only [c2_exitSet, Finset.mem_filter] at hr
  omega

lemma c2_card_exitSet_le_sum_div (N : ℕ) :
    (c2_exitSet N).card ≤ ∑ d ∈ Finset.Icc 1 N, N / d :=
  le_trans (c2_card_le_overshoot N) (c2_overshoot_le_sum_div N)

lemma c2_sum_exitSet_lt_div_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ X ∈ Finset.range N, (c2_exitSet X).card < ∑ d ∈ Finset.Icc 1 N, N / d := by
  have h1 := c2_overshoot_add_sum_exitSet N
  have h2 := c2_sum_divisors_eq_sum_div N
  have h3 := c2_card_le_overshoot N
  have h4 : 1 ≤ (c2_exitSet N).card := Finset.one_le_card.mpr ⟨N, c2_mem_exitSet_self hN⟩
  omega

lemma c2_mem_landingSet_iff {X r : ℕ} :
    r ∈ c2_landingSet X ↔ 1 ≤ r ∧ c1_h r = X + 1 := by
  simp only [c2_landingSet, c2_exitSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, _⟩, heq⟩
    exact ⟨h1, heq⟩
  · rintro ⟨h1, heq⟩
    have hgt : r < c1_h r := c1_h_gt h1
    exact ⟨⟨⟨h1, by omega⟩, by omega⟩, heq⟩

lemma c2_exitSet_card_step (X : ℕ) :
    (c2_exitSet (X + 1)).card + (c2_landingSet X).card = (c2_exitSet X).card + 1 := by
  let S := (c2_exitSet X).filter (fun r => X + 1 < c1_h r)
  have hnotmem : X + 1 ∉ S := by
    simp only [S, c2_exitSet, Finset.mem_filter, Finset.mem_Icc]
    omega
  have h_eq : c2_exitSet (X + 1) = insert (X + 1) S := by
    ext r
    simp only [S, c2_exitSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hr : r = X + 1
      · exact Or.inl hr
      · exact Or.inr ⟨⟨⟨h1, by omega⟩, by omega⟩, h3⟩
    · rintro (rfl | ⟨⟨⟨h1, h2⟩, _⟩, h3⟩)
      · exact ⟨⟨by omega, le_rfl⟩, c1_h_gt (by omega)⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  have h_disj : Disjoint S (c2_landingSet X) := by
    unfold c2_landingSet
    rw [Finset.disjoint_filter]
    intro r _ h1 h2
    omega
  have h_union : S ∪ c2_landingSet X = c2_exitSet X := by
    ext r
    simp only [S, c2_landingSet, Finset.mem_union, Finset.mem_filter, c2_exitSet, Finset.mem_Icc]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : X + 1 < c1_h r
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have h_card_union : S.card + (c2_landingSet X).card = (c2_exitSet X).card := by
    rw [← Finset.card_union_of_disjoint h_disj, h_union]
  have h_card_next : (c2_exitSet (X + 1)).card = S.card + 1 := by
    rw [h_eq, Finset.card_insert_of_notMem hnotmem]
  omega

lemma c2_exitSet_card_add_sum_landing (N : ℕ) :
    (c2_exitSet N).card + ∑ X ∈ Finset.range N, (c2_landingSet X).card = N := by
  induction N with
  | zero =>
    simp only [c2_exitSet, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.filter_empty, Finset.card_empty, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := c2_exitSet_card_step N
    omega

lemma c2_exitSet_merge_source_step (X : ℕ) :
    (c2_exitSet (X + 1)).card + c2_mergeCount X =
      (c2_exitSet X).card + c2_sourceIndicator X := by
  have hstep := c2_exitSet_card_step X
  unfold c2_mergeCount c2_sourceIndicator
  split_ifs <;> omega

lemma c2_exitSet_card_add_sum_merges (N : ℕ) :
    (c2_exitSet N).card + ∑ X ∈ Finset.range N, c2_mergeCount X =
      ∑ X ∈ Finset.range N, c2_sourceIndicator X := by
  induction N with
  | zero =>
    simp only [c2_exitSet, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.filter_empty, Finset.card_empty, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := c2_exitSet_merge_source_step N
    omega

lemma c2_sum_merges_lt_sum_sources {N : ℕ} (hN : 1 ≤ N) :
    ∑ X ∈ Finset.range N, c2_mergeCount X <
      ∑ X ∈ Finset.range N, c2_sourceIndicator X := by
  have h1 := c2_exitSet_card_add_sum_merges N
  have h2 : 1 ≤ (c2_exitSet N).card := Finset.one_le_card.mpr ⟨N, c2_mem_exitSet_self hN⟩
  omega

lemma c2_landingSet_coalesces {X u v : ℕ}
    (hu : u ∈ c2_landingSet X) (hv : v ∈ c2_landingSet X) :
    c1_Coalesces u v := by
  simp only [c2_landingSet, Finset.mem_filter] at hu hv
  refine ⟨1, 1, ?_⟩
  simp only [Function.iterate_one]
  omega

lemma c2_collision_of_exitSet_drop {X : ℕ}
    (hdrop : (c2_exitSet (X + 1)).card < (c2_exitSet X).card) :
    ∃ u ∈ c2_landingSet X, ∃ v ∈ c2_landingSet X, u ≠ v ∧ c1_h u = c1_h v := by
  have hstep := c2_exitSet_card_step X
  have hge : 1 < (c2_landingSet X).card := by omega
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hge
  refine ⟨u, hu, v, hv, hne, ?_⟩
  simp only [c2_landingSet, Finset.mem_filter] at hu hv
  omega

lemma c2_all_coalesces_of_exitSet_coalesces
    (h_exit : ∀ N : ℕ, 1 ≤ N → ∃ X : ℕ, N ≤ X ∧
      ∀ u ∈ c2_exitSet X, ∀ v ∈ c2_exitSet X, c1_Coalesces u v) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  intro m n hm hn
  obtain ⟨X, hX, hpair⟩ := h_exit (max m n) (le_trans hm (le_max_left m n))
  have hmX : m ≤ X := le_trans (le_max_left m n) hX
  have hnX : n ≤ X := le_trans (le_max_right m n) hX
  obtain ⟨u, hu, hmu⟩ := c2_coalesces_exitSet hm hmX
  obtain ⟨v, hv, hnv⟩ := c2_coalesces_exitSet hn hnX
  exact c1_coalesces_trans hmu (c1_coalesces_trans (hpair u hu v hv) (c1_coalesces_symm hnv))

lemma c2_all_coalesces_iff_exitSet_coalesces :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n) ↔
      (∀ N : ℕ, 1 ≤ N → ∃ X : ℕ, N ≤ X ∧
        ∀ u ∈ c2_exitSet X, ∀ v ∈ c2_exitSet X, c1_Coalesces u v) := by
  constructor
  · intro hall N _hN
    refine ⟨N, le_rfl, ?_⟩
    intro u hu v hv
    simp only [c2_exitSet, Finset.mem_filter, Finset.mem_Icc] at hu hv
    exact hall u v hu.1.1 hv.1.1
  · exact c2_all_coalesces_of_exitSet_coalesces

lemma c2_all_coalesces_iff_small_exitSet_coalesces :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n) ↔
      (∀ N : ℕ, 1 ≤ N → ∃ X ∈ Finset.Ico N (2 * N),
        (c2_exitSet X).card ≤ 2 * (Nat.log 2 (2 * N) + 1) ∧
        ∀ u ∈ c2_exitSet X, ∀ v ∈ c2_exitSet X, c1_Coalesces u v) := by
  constructor
  · intro hall N hN
    obtain ⟨X, hX, hcard⟩ := c2_exists_exitSet_le_two_log hN
    refine ⟨X, hX, hcard, ?_⟩
    intro u hu v hv
    simp only [c2_exitSet, Finset.mem_filter, Finset.mem_Icc] at hu hv
    exact hall u v hu.1.1 hv.1.1
  · intro hsmall
    apply c2_all_coalesces_of_exitSet_coalesces
    intro N hN
    obtain ⟨X, hX, _, hpair⟩ := hsmall N hN
    simp only [Finset.mem_Ico] at hX
    exact ⟨X, hX.1, hpair⟩

lemma c2_h_ge_add_two {n : ℕ} (hn : 2 ≤ n) : n + 2 ≤ c1_h n := by
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hcard : 1 < n.divisors.card := Finset.one_lt_card.mpr ⟨1, h1, n, hn_mem, by omega⟩
  dsimp only [c1_h]
  omega

lemma c2_exitSet_card_ge_two {X : ℕ} (hX : 3 ≤ X) : 2 ≤ (c2_exitSet X).card := by
  have hX_mem : X ∈ c2_exitSet X := c2_mem_exitSet_self (by omega)
  have hpred_mem : X - 1 ∈ c2_exitSet X := by
    simp only [c2_exitSet, Finset.mem_filter, Finset.mem_Icc]
    have hge : (X - 1) + 2 ≤ c1_h (X - 1) := c2_h_ge_add_two (by omega)
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hlt : 1 < (c2_exitSet X).card :=
    Finset.one_lt_card.mpr ⟨X - 1, hpred_mem, X, hX_mem, by omega⟩
  omega

lemma c2_landing_add_source_eq_merge_succ (X : ℕ) :
    (c2_landingSet X).card + c2_sourceIndicator X = c2_mergeCount X + 1 := by
  unfold c2_mergeCount c2_sourceIndicator
  split_ifs <;> omega

lemma c2_sum_landing_add_sources (N : ℕ) :
    (∑ X ∈ Finset.range N, (c2_landingSet X).card) +
        (∑ X ∈ Finset.range N, c2_sourceIndicator X) =
      (∑ X ∈ Finset.range N, c2_mergeCount X) + N := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := c2_landing_add_source_eq_merge_succ N
    omega

lemma c2_coalesces_of_exitSet_pairwise {X : ℕ}
    (hpair : ∀ u ∈ c2_exitSet X, ∀ v ∈ c2_exitSet X, c1_Coalesces u v)
    {m n : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    c1_Coalesces m n := by
  obtain ⟨u, hu, hmu⟩ := c2_coalesces_exitSet hm1 hmX
  obtain ⟨v, hv, hnv⟩ := c2_coalesces_exitSet hn1 hnX
  exact c1_coalesces_trans hmu (c1_coalesces_trans (hpair u hu v hv) (c1_coalesces_symm hnv))

lemma c2_exitSet_coalesces_later {X Y u : ℕ} (hXY : X ≤ Y) (hu : u ∈ c2_exitSet X) :
    ∃ v ∈ c2_exitSet Y, c1_Coalesces u v := by
  simp only [c2_exitSet, Finset.mem_filter, Finset.mem_Icc] at hu
  exact c2_coalesces_exitSet hu.1.1 (le_trans hu.1.2 hXY)

lemma c2_exitSet_pairwise_anti {X Y : ℕ} (hXY : X ≤ Y)
    (hY : ∀ u ∈ c2_exitSet Y, ∀ v ∈ c2_exitSet Y, c1_Coalesces u v) :
    ∀ u ∈ c2_exitSet X, ∀ v ∈ c2_exitSet X, c1_Coalesces u v := by
  intro u hu v hv
  obtain ⟨u', hu', huu'⟩ := c2_exitSet_coalesces_later hXY hu
  obtain ⟨v', hv', hvv'⟩ := c2_exitSet_coalesces_later hXY hv
  exact c1_coalesces_trans huu' (c1_coalesces_trans (hY u' hu' v' hv') (c1_coalesces_symm hvv'))

lemma c2_exists_dense_landing_window {N : ℕ} (hN : 1 ≤ N) :
    ∃ X ∈ Finset.Ico N (2 * N),
      X ≤ (∑ k ∈ Finset.range X, (c2_landingSet k).card) + 2 * (Nat.log 2 (2 * N) + 1) := by
  obtain ⟨X, hX, hcard⟩ := c2_exists_exitSet_le_two_log hN
  have hsum := c2_exitSet_card_add_sum_landing X
  exact ⟨X, hX, by omega⟩

lemma c3_tau_mod_two_iff_isSquare {n : ℕ} (hn : 1 ≤ n) :
    n.divisors.card % 2 = 1 ↔ IsSquare n := by
  have hn0 : n ≠ 0 := by omega
  have hpart : n.divisors =
      (n.divisors.filter (fun d => d * d < n) ∪ n.divisors.filter (fun d => n < d * d)) ∪
      n.divisors.filter (fun d => d * d = n) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_trichotomy (d * d) n with h | h | h
      · exact Or.inl (Or.inl ⟨hd, h⟩)
      · exact Or.inr ⟨hd, h⟩
      · exact Or.inl (Or.inr ⟨hd, h⟩)
    · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd
  have hdisj1 : Disjoint (n.divisors.filter (fun d => d * d < n))
      (n.divisors.filter (fun d => n < d * d)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_filter] at hd1 hd2
    omega
  have hdisj2 : Disjoint
      (n.divisors.filter (fun d => d * d < n) ∪ n.divisors.filter (fun d => n < d * d))
      (n.divisors.filter (fun d => d * d = n)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hd1
    rw [Finset.mem_filter] at hd2
    omega
  have hcard : n.divisors.card =
      (n.divisors.filter (fun d => d * d < n)).card +
      (n.divisors.filter (fun d => n < d * d)).card +
      (n.divisors.filter (fun d => d * d = n)).card := by
    calc n.divisors.card
        = ((n.divisors.filter (fun d => d * d < n) ∪ n.divisors.filter (fun d => n < d * d)) ∪
            n.divisors.filter (fun d => d * d = n)).card := congrArg Finset.card hpart
      _ = (n.divisors.filter (fun d => d * d < n) ∪ n.divisors.filter (fun d => n < d * d)).card +
            (n.divisors.filter (fun d => d * d = n)).card := Finset.card_union_of_disjoint hdisj2
      _ = (n.divisors.filter (fun d => d * d < n)).card +
            (n.divisors.filter (fun d => n < d * d)).card +
            (n.divisors.filter (fun d => d * d = n)).card := by
            rw [Finset.card_union_of_disjoint hdisj1]
  have hbij : (n.divisors.filter (fun d => d * d < n)).card =
      (n.divisors.filter (fun d => n < d * d)).card := by
    refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdn, _⟩, hdd⟩
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hdlt : d < n / d := by
        by_contra hle
        have hle' : n / d ≤ d := by omega
        have : n ≤ d * d := by
          calc n = d * (n / d) := hmul.symm
            _ ≤ d * d := Nat.mul_le_mul_left d hle'
        omega
      refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn0⟩, ?_⟩
      calc n = d * (n / d) := hmul.symm
        _ < (n / d) * (n / d) := Nat.mul_lt_mul_of_pos_right hdlt (by omega)
    · intro d1 hd1 d2 hd2 heq
      rw [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have h1 : d1 * (n / d1) = n := Nat.mul_div_cancel' hd1.1.1
      have h2 : d2 * (n / d2) = n := Nat.mul_div_cancel' hd2.1.1
      have hpos : 0 < n / d1 :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at h1; exact hn0 h1.symm)
      rw [heq] at h1 hpos
      exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
    · intro e he
      rw [Finset.mem_filter, Nat.mem_divisors] at he
      rcases he with ⟨⟨hen, _⟩, hee⟩
      have hmul : e * (n / e) = n := Nat.mul_div_cancel' hen
      have hpos : 0 < n / e :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; exact hn0 hmul.symm)
      refine ⟨n / e, ?_, ?_⟩
      · rw [Finset.mem_filter, Nat.mem_divisors]
        have hlt : n / e < e := by
          by_contra hle
          have hle' : e ≤ n / e := by omega
          have : e * e ≤ n := by
            calc e * e ≤ e * (n / e) := Nat.mul_le_mul_left e hle'
              _ = n := hmul
          omega
        refine ⟨⟨Nat.div_dvd_of_dvd hen, hn0⟩, ?_⟩
        calc (n / e) * (n / e) < (n / e) * e := Nat.mul_lt_mul_of_pos_left hlt hpos
          _ = n := (Nat.mul_comm (n / e) e).trans hmul
      · exact Nat.div_eq_of_eq_mul_left hpos hmul.symm
  rw [hcard, hbij]
  constructor
  · intro hodd
    have hne : (n.divisors.filter (fun d => d * d = n)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty] at hodd
      omega
    rcases hne with ⟨d, hd⟩
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.2.symm⟩
  · rintro ⟨r, hr⟩
    have hfilt : n.divisors.filter (fun d => d * d = n) = {r} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hdd⟩
        nlinarith
      · intro hd
        rw [hd]
        exact ⟨⟨⟨r, hr⟩, hn0⟩, hr.symm⟩
    rw [hfilt, Finset.card_singleton]
    omega

lemma c3_toy_mod4_two_escape {n : ℕ} (hn : n % 4 = 2) :
    c1_h n % 4 = 0 ↔ IsSquare (n / 2) := by
  set m := n / 2 with hm_def
  have hn_eq : n = 2 * m := by omega
  have hm_odd : m % 2 = 1 := by omega
  have hm_pos : 1 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hdiv : n.divisors = m.divisors ∪ m.divisors.image (fun d => 2 * d) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hdn, _⟩
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · right
        refine ⟨k, ⟨?_, hm0⟩, by omega⟩
        rw [hn_eq] at hdn
        have h2 : 2 * k ∣ 2 * m := by
          have : k + k = 2 * k := by omega
          rwa [← this]
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp h2
      · left
        refine ⟨?_, hm0⟩
        rw [hn_eq] at hdn
        have hcop : Nat.Coprime (2 * k + 1) 2 := by
          rw [Nat.coprime_comm]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        exact hcop.dvd_of_dvd_mul_left hdn
    · rintro (⟨hdm, _⟩ | ⟨k, ⟨hkm, _⟩, rfl⟩)
      · exact ⟨dvd_trans hdm (by rw [hn_eq]; exact dvd_mul_left m 2), hn0⟩
      · exact ⟨by rw [hn_eq]; exact Nat.mul_dvd_mul_left 2 hkm, hn0⟩
  have hdisj : Disjoint m.divisors (m.divisors.image (fun d => 2 * d)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Nat.mem_divisors] at hd1
    rw [Finset.mem_image] at hd2
    rcases hd2 with ⟨k, _, rfl⟩
    rcases hd1.1 with ⟨q, hq⟩
    have hm_even : m % 2 = 0 := by
      rw [hq, Nat.mul_assoc]
      omega
    omega
  have hcard : n.divisors.card = 2 * m.divisors.card := by
    rw [hdiv, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective m.divisors (fun _ _ h => by omega)]
    omega
  have hh : c1_h n = n + n.divisors.card := rfl
  rw [hh, hcard, ← c3_tau_mod_two_iff_isSquare hm_pos]
  omega

lemma c3_toy_mod4_two_stay {n : ℕ} (hn : n % 4 = 2) :
    c1_h n % 4 = 2 ↔ ¬ IsSquare (n / 2) := by
  have hesc := c3_toy_mod4_two_escape hn
  have hpar : c1_h n % 2 = 0 := by
    have hh : c1_h n = n + n.divisors.card := rfl
    have hnot : ¬ IsSquare n := by
      rintro ⟨r, hr⟩
      have hsq : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
        rw [Nat.mul_mod]
        have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
        rcases hmod with h | h | h | h <;> rw [h] <;> decide
      omega
    have hev : n.divisors.card % 2 ≠ 1 :=
      fun h => hnot ((c3_tau_mod_two_iff_isSquare (by omega)).mp h)
    omega
  constructor
  · intro h2 hsq
    have h0 := hesc.mpr hsq
    omega
  · intro hnsq
    have hne0 : c1_h n % 4 ≠ 0 := fun h0 => hnsq (hesc.mp h0)
    omega

def c3_leapfrogStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = p.2 then p
  else
    let a' := c1_h p.1
    if a' ≤ p.2 then (a', p.2) else (p.2, a')

lemma c3_leapfrogStep_eq_self {p : ℕ × ℕ} (h : p.1 = p.2) :
    c3_leapfrogStep p = p := by
  dsimp only [c3_leapfrogStep]
  simp only [h, ↓reduceIte]

lemma c3_leapfrogStep_iter_eq_of_eq {p : ℕ × ℕ} {t : ℕ}
    (h : (c3_leapfrogStep^[t] p).1 = (c3_leapfrogStep^[t] p).2) (k : ℕ) :
    (c3_leapfrogStep^[t + k] p).1 = (c3_leapfrogStep^[t + k] p).2 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply', c3_leapfrogStep_eq_self ih]
    exact ih

lemma c3_overtake_gap_sum {a b : ℕ} (hab : a < b) (hov : b < c1_h a) :
    (b - a) + ((c3_leapfrogStep (a, b)).2 - (c3_leapfrogStep (a, b)).1) = a.divisors.card := by
  have hne : a ≠ b := by omega
  have hnotle : ¬ (c1_h a ≤ b) := by omega
  have hstep : c3_leapfrogStep (a, b) = (b, c1_h a) := by
    unfold c3_leapfrogStep
    simp only [hne, hnotle, ↓reduceIte]
  rw [hstep]
  have hh : c1_h a = a + a.divisors.card := rfl
  omega

lemma c3_non_overtake_gap_contract {a b : ℕ} (hab : a < b) (hle : c1_h a ≤ b) :
    ((c3_leapfrogStep (a, b)).2 - (c3_leapfrogStep (a, b)).1) + a.divisors.card = b - a := by
  have hne : a ≠ b := by omega
  have hstep : c3_leapfrogStep (a, b) = (c1_h a, b) := by
    dsimp only [c3_leapfrogStep]
    simp only [hne, hle, ↓reduceIte]
  rw [hstep]
  have hh : c1_h a = a + a.divisors.card := rfl
  omega

lemma c3_leapfrogStep_collision_iff {a b : ℕ} (hab : a < b) :
    (c3_leapfrogStep (a, b)).1 = (c3_leapfrogStep (a, b)).2 ↔ a.divisors.card = b - a := by
  have hne : a ≠ b := by omega
  have hh : c1_h a = a + a.divisors.card := rfl
  dsimp only [c3_leapfrogStep]
  simp only [hne, ↓reduceIte]
  split_ifs <;> omega

lemma c3_leapfrogStep_le {p : ℕ × ℕ} (hle : p.1 ≤ p.2) :
    (c3_leapfrogStep p).1 ≤ (c3_leapfrogStep p).2 := by
  dsimp only [c3_leapfrogStep]
  split_ifs <;> omega

lemma c3_leapfrogStep_iter_le {p : ℕ × ℕ} (hle : p.1 ≤ p.2) (t : ℕ) :
    (c3_leapfrogStep^[t] p).1 ≤ (c3_leapfrogStep^[t] p).2 := by
  induction t with
  | zero => exact hle
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact c3_leapfrogStep_le ih

lemma c3_leapfrogStep_pos {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) :
    1 ≤ (c3_leapfrogStep p).1 ∧ 1 ≤ (c3_leapfrogStep p).2 := by
  have hgt : p.1 < c1_h p.1 := c1_h_gt h1
  dsimp only [c3_leapfrogStep]
  split_ifs <;> exact ⟨by omega, by omega⟩

lemma c3_leapfrogStep_iter_pos {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) (t : ℕ) :
    1 ≤ (c3_leapfrogStep^[t] p).1 ∧ 1 ≤ (c3_leapfrogStep^[t] p).2 := by
  induction t with
  | zero => exact ⟨h1, h2⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact c3_leapfrogStep_pos ih.1 ih.2

lemma c3_leapfrogStep_iter_orbit (a b t : ℕ) :
    (∃ i j : ℕ, (c3_leapfrogStep^[t] (a, b)).1 = c1_h^[i] a ∧
      (c3_leapfrogStep^[t] (a, b)).2 = c1_h^[j] b) ∨
    (∃ i j : ℕ, (c3_leapfrogStep^[t] (a, b)).1 = c1_h^[j] b ∧
      (c3_leapfrogStep^[t] (a, b)).2 = c1_h^[i] a) := by
  induction t with
  | zero => exact Or.inl ⟨0, 0, rfl, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set q := c3_leapfrogStep^[t] (a, b)
    dsimp only [c3_leapfrogStep]
    split_ifs with heq hle
    · exact ih
    · rcases ih with ⟨i, j, h1, h2⟩ | ⟨i, j, h1, h2⟩
      · left
        refine ⟨i + 1, j, ?_, h2⟩
        rw [Function.iterate_succ_apply', ← h1]
      · right
        refine ⟨i, j + 1, ?_, h2⟩
        rw [Function.iterate_succ_apply', ← h1]
    · rcases ih with ⟨i, j, h1, h2⟩ | ⟨i, j, h1, h2⟩
      · right
        refine ⟨i + 1, j, h2, ?_⟩
        rw [Function.iterate_succ_apply', ← h1]
      · left
        refine ⟨i, j + 1, h2, ?_⟩
        rw [Function.iterate_succ_apply', ← h1]

lemma c3_coalesces_iter_self (n k : ℕ) : c1_Coalesces n (c1_h^[k] n) :=
  ⟨k, 0, rfl⟩

lemma c3_leapfrogStep_iter_coalesces_iff (a b t : ℕ) :
    c1_Coalesces (c3_leapfrogStep^[t] (a, b)).1 (c3_leapfrogStep^[t] (a, b)).2 ↔
      c1_Coalesces a b := by
  rcases c3_leapfrogStep_iter_orbit a b t with ⟨i, j, h1, h2⟩ | ⟨i, j, h1, h2⟩
  · rw [h1, h2]
    constructor
    · intro h
      exact c1_coalesces_trans (c3_coalesces_iter_self a i)
        (c1_coalesces_trans h (c1_coalesces_symm (c3_coalesces_iter_self b j)))
    · intro h
      exact c1_coalesces_trans (c1_coalesces_symm (c3_coalesces_iter_self a i))
        (c1_coalesces_trans h (c3_coalesces_iter_self b j))
  · rw [h1, h2]
    constructor
    · intro h
      exact c1_coalesces_trans (c3_coalesces_iter_self a i)
        (c1_coalesces_trans (c1_coalesces_symm h) (c1_coalesces_symm (c3_coalesces_iter_self b j)))
    · intro h
      exact c1_coalesces_trans (c1_coalesces_symm (c3_coalesces_iter_self b j))
        (c1_coalesces_trans (c1_coalesces_symm h) (c3_coalesces_iter_self a i))

lemma c3_coalesces_iff_leapfrog_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) :
    c1_Coalesces a b ↔
      ∃ t : ℕ, (c3_leapfrogStep^[t] (a, b)).1 = (c3_leapfrogStep^[t] (a, b)).2 := by
  constructor
  · rintro ⟨i, j, hij⟩
    set M := c1_h^[i] a
    have hM_b : c1_h^[j] b = M := hij.symm
    have hbound : ∀ t : ℕ,
        (∃ i' j' : ℕ, i' ≤ i ∧ j' ≤ j ∧
          (c3_leapfrogStep^[t] (a, b)).1 = c1_h^[i'] a ∧
          (c3_leapfrogStep^[t] (a, b)).2 = c1_h^[j'] b) ∨
        (∃ i' j' : ℕ, i' ≤ i ∧ j' ≤ j ∧
          (c3_leapfrogStep^[t] (a, b)).1 = c1_h^[j'] b ∧
          (c3_leapfrogStep^[t] (a, b)).2 = c1_h^[i'] a) := by
      intro t
      induction t with
      | zero => exact Or.inl ⟨0, 0, Nat.zero_le i, Nat.zero_le j, rfl, rfl⟩
      | succ t ih =>
        have hqle : (c3_leapfrogStep^[t] (a, b)).1 ≤ (c3_leapfrogStep^[t] (a, b)).2 :=
          c3_leapfrogStep_iter_le hab t
        rw [Function.iterate_succ_apply']
        set q := c3_leapfrogStep^[t] (a, b)
        dsimp only [c3_leapfrogStep]
        split_ifs with heq hle
        · exact ih
        · rcases ih with ⟨i', j', hi', hj', h1, h2⟩ | ⟨i', j', hi', hj', h1, h2⟩
          · have hi_lt : i' < i := by
              by_contra hge
              have hieq : i' = i := by omega
              have hq1 : q.1 = M := by rw [h1, hieq]
              have hq2 : q.2 ≤ M := by
                rw [h2, ← hM_b]
                exact (c1_h_iter_strictMono hb).monotone hj'
              omega
            left
            refine ⟨i' + 1, j', by omega, hj', ?_, h2⟩
            rw [Function.iterate_succ_apply', ← h1]
          · have hj_lt : j' < j := by
              by_contra hge
              have hjeq : j' = j := by omega
              have hq1 : q.1 = M := by rw [h1, hjeq, hM_b]
              have hq2 : q.2 ≤ M := by
                rw [h2]
                exact (c1_h_iter_strictMono ha).monotone hi'
              omega
            right
            refine ⟨i', j' + 1, hi', by omega, ?_, h2⟩
            rw [Function.iterate_succ_apply', ← h1]
        · rcases ih with ⟨i', j', hi', hj', h1, h2⟩ | ⟨i', j', hi', hj', h1, h2⟩
          · have hi_lt : i' < i := by
              by_contra hge
              have hieq : i' = i := by omega
              have hq1 : q.1 = M := by rw [h1, hieq]
              have hq2 : q.2 ≤ M := by
                rw [h2, ← hM_b]
                exact (c1_h_iter_strictMono hb).monotone hj'
              omega
            right
            refine ⟨i' + 1, j', by omega, hj', h2, ?_⟩
            rw [Function.iterate_succ_apply', ← h1]
          · have hj_lt : j' < j := by
              by_contra hge
              have hjeq : j' = j := by omega
              have hq1 : q.1 = M := by rw [h1, hjeq, hM_b]
              have hq2 : q.2 ≤ M := by
                rw [h2]
                exact (c1_h_iter_strictMono ha).monotone hi'
              omega
            left
            refine ⟨i', j' + 1, hi', by omega, h2, ?_⟩
            rw [Function.iterate_succ_apply', ← h1]
    have hsum_le : ∀ t : ℕ,
        (c3_leapfrogStep^[t] (a, b)).1 + (c3_leapfrogStep^[t] (a, b)).2 ≤ 2 * M := by
      intro t
      rcases hbound t with ⟨i', j', hi', hj', h1, h2⟩ | ⟨i', j', hi', hj', h1, h2⟩
      · have hle1 : (c3_leapfrogStep^[t] (a, b)).1 ≤ M := by
          rw [h1]; exact (c1_h_iter_strictMono ha).monotone hi'
        have hle2 : (c3_leapfrogStep^[t] (a, b)).2 ≤ M := by
          rw [h2, ← hM_b]; exact (c1_h_iter_strictMono hb).monotone hj'
        omega
      · have hle1 : (c3_leapfrogStep^[t] (a, b)).1 ≤ M := by
          rw [h1, ← hM_b]; exact (c1_h_iter_strictMono hb).monotone hj'
        have hle2 : (c3_leapfrogStep^[t] (a, b)).2 ≤ M := by
          rw [h2]; exact (c1_h_iter_strictMono ha).monotone hi'
        omega
    have hgrow : ∀ t : ℕ,
        (∀ s < t, (c3_leapfrogStep^[s] (a, b)).1 ≠ (c3_leapfrogStep^[s] (a, b)).2) →
        a + b + t ≤ (c3_leapfrogStep^[t] (a, b)).1 + (c3_leapfrogStep^[t] (a, b)).2 := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Function.iterate_zero_apply]
        omega
      | succ t ih =>
        intro hne
        have hprev := ih (fun s hs => hne s (by omega))
        have hnet : (c3_leapfrogStep^[t] (a, b)).1 ≠ (c3_leapfrogStep^[t] (a, b)).2 :=
          hne t (by omega)
        have hpos : 1 ≤ (c3_leapfrogStep^[t] (a, b)).1 :=
          (c3_leapfrogStep_iter_pos ha hb t).1
        have hgt : (c3_leapfrogStep^[t] (a, b)).1 < c1_h (c3_leapfrogStep^[t] (a, b)).1 :=
          c1_h_gt hpos
        rw [Function.iterate_succ_apply']
        set q := c3_leapfrogStep^[t] (a, b)
        dsimp only [c3_leapfrogStep]
        split_ifs <;> omega
    by_contra hno
    have hall : ∀ s < 2 * M + 1,
        (c3_leapfrogStep^[s] (a, b)).1 ≠ (c3_leapfrogStep^[s] (a, b)).2 :=
      fun s _ heq => hno ⟨s, heq⟩
    have h1 := hgrow (2 * M + 1) hall
    have h2 := hsum_le (2 * M + 1)
    omega
  · rintro ⟨t, ht⟩
    rcases c3_leapfrogStep_iter_orbit a b t with ⟨i, j, h1, h2⟩ | ⟨i, j, h1, h2⟩
    · exact ⟨i, j, by rw [← h1, ht, h2]⟩
    · exact ⟨i, j, by rw [← h2, ← ht, h1]⟩

lemma c3_leapfrogStep_gap_parity_flip {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    ((c3_leapfrogStep (x, y)).2 - (c3_leapfrogStep (x, y)).1) % 2 ≠ (y - x) % 2 ↔
      IsSquare x := by
  have hne : x ≠ y := by omega
  have hh : c1_h x = x + x.divisors.card := rfl
  rw [← c3_tau_mod_two_iff_isSquare hx]
  dsimp only [c3_leapfrogStep]
  simp only [hne, ↓reduceIte]
  split_ifs with hle <;> omega

lemma c3_coalesces_odd_gap_hits_square {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a < b)
    (hodd : (b - a) % 2 = 1) (hcoal : c1_Coalesces a b) :
    ∃ t : ℕ, IsSquare (c3_leapfrogStep^[t] (a, b)).1 := by
  rcases (c3_coalesces_iff_leapfrog_eq ha hb (le_of_lt hab)).mp hcoal with ⟨T0, hT0⟩
  have hex : ∃ T : ℕ,
      ((c3_leapfrogStep^[T] (a, b)).2 - (c3_leapfrogStep^[T] (a, b)).1) % 2 = 0 :=
    ⟨T0, by rw [hT0]; omega⟩
  classical
  let T := Nat.find hex
  have hT : ((c3_leapfrogStep^[T] (a, b)).2 - (c3_leapfrogStep^[T] (a, b)).1) % 2 = 0 :=
    Nat.find_spec hex
  have hT_pos : 0 < T := by
    by_contra h0
    have hT0' : T = 0 := by omega
    rw [hT0'] at hT
    simp only [Function.iterate_zero_apply] at hT
    omega
  set t := T - 1
  have ht_lt : t < T := by omega
  have hT_eq : T = t + 1 := by omega
  set p := c3_leapfrogStep^[t] (a, b)
  have ht_ne : (p.2 - p.1) % 2 ≠ 0 := Nat.find_min hex ht_lt
  have hp_le : p.1 ≤ p.2 := c3_leapfrogStep_iter_le (le_of_lt hab) t
  have hp_lt : p.1 < p.2 := by omega
  have hp_pos : 1 ≤ p.1 := (c3_leapfrogStep_iter_pos ha hb t).1
  have hstep : c3_leapfrogStep^[T] (a, b) = c3_leapfrogStep (p.1, p.2) := by
    rw [hT_eq, Function.iterate_succ_apply']
  rw [hstep] at hT
  have hflip :
      ((c3_leapfrogStep (p.1, p.2)).2 - (c3_leapfrogStep (p.1, p.2)).1) % 2 ≠
        (p.2 - p.1) % 2 := by
    omega
  exact ⟨t, (c3_leapfrogStep_gap_parity_flip hp_pos hp_lt).mp hflip⟩

lemma c3_leapfrog_exists_overtake_or_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) :
    ∃ t : ℕ, (c3_leapfrogStep^[t] (a, b)).1 = (c3_leapfrogStep^[t] (a, b)).2 ∨
      (c3_leapfrogStep^[t] (a, b)).2 < c1_h (c3_leapfrogStep^[t] (a, b)).1 := by
  have hmain : ∀ g : ℕ, ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x ≤ y → y - x = g →
      ∃ t : ℕ, (c3_leapfrogStep^[t] (x, y)).1 = (c3_leapfrogStep^[t] (x, y)).2 ∨
        (c3_leapfrogStep^[t] (x, y)).2 < c1_h (c3_leapfrogStep^[t] (x, y)).1 := by
    intro g
    induction g using Nat.strong_induction_on with
    | h g ih =>
      intro x y hx hy hxy hgap
      by_cases heq : x = y
      · exact ⟨0, Or.inl heq⟩
      · by_cases hov : y < c1_h x
        · exact ⟨0, Or.inr hov⟩
        · have hle : c1_h x ≤ y := by omega
          have hgt : x < c1_h x := c1_h_gt hx
          have hstep : c3_leapfrogStep (x, y) = (c1_h x, y) := by
            dsimp only [c3_leapfrogStep]
            simp only [heq, hle, ↓reduceIte]
          have hgap' : y - c1_h x < g := by omega
          rcases ih (y - c1_h x) hgap' (c1_h x) y (by omega) hy hle rfl with ⟨t, ht⟩
          refine ⟨t + 1, ?_⟩
          rw [Function.iterate_succ_apply, hstep]
          exact ht
  exact hmain (b - a) a b ha hb hab rfl

lemma c3_all_coalesces_of_leapfrog_to_one
    (h_one : ∀ n : ℕ, 2 ≤ n →
      ∃ t : ℕ, (c3_leapfrogStep^[t] (1, n)).1 = (c3_leapfrogStep^[t] (1, n)).2) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  apply c1_coalesces_of_all_to_one
  intro n hn
  by_cases h1 : n = 1
  · rw [h1]
    exact c1_coalesces_refl 1
  · have hn2 : 2 ≤ n := by omega
    exact c1_coalesces_symm
      ((c3_coalesces_iff_leapfrog_eq (by omega) hn (by omega)).mpr (h_one n hn2))

lemma c3_leapfrogStep_gap_parity_eq {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    ((c3_leapfrogStep (x, y)).2 - (c3_leapfrogStep (x, y)).1) % 2 = (y - x) % 2 ↔
      ¬ IsSquare x := by
  have h := c3_leapfrogStep_gap_parity_flip hx hxy
  tauto

lemma c3_leapfrogStep_sum_strict_mono {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (hne : p.1 ≠ p.2) :
    p.1 + p.2 < (c3_leapfrogStep p).1 + (c3_leapfrogStep p).2 := by
  have hgt : p.1 < c1_h p.1 := c1_h_gt h1
  dsimp only [c3_leapfrogStep]
  split_ifs <;> omega

lemma c3_leapfrog_non_coalesces_never_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b)
    (hnc : ¬ c1_Coalesces a b) (t : ℕ) :
    (c3_leapfrogStep^[t] (a, b)).1 < (c3_leapfrogStep^[t] (a, b)).2 := by
  have hle : (c3_leapfrogStep^[t] (a, b)).1 ≤ (c3_leapfrogStep^[t] (a, b)).2 :=
    c3_leapfrogStep_iter_le hab t
  have hne : (c3_leapfrogStep^[t] (a, b)).1 ≠ (c3_leapfrogStep^[t] (a, b)).2 :=
    fun heq => hnc ((c3_coalesces_iff_leapfrog_eq ha hb hab).mpr ⟨t, heq⟩)
  omega

lemma c3_leapfrog_gap_parity_eq_of_no_square {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b)
    (t : ℕ)
    (hne : ∀ s < t, (c3_leapfrogStep^[s] (a, b)).1 ≠ (c3_leapfrogStep^[s] (a, b)).2)
    (hnsq : ∀ s < t, ¬ IsSquare (c3_leapfrogStep^[s] (a, b)).1) :
    ((c3_leapfrogStep^[t] (a, b)).2 - (c3_leapfrogStep^[t] (a, b)).1) % 2 = (b - a) % 2 := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply]
  | succ t ih =>
    have hprev := ih (fun s hs => hne s (by omega)) (fun s hs => hnsq s (by omega))
    set p := c3_leapfrogStep^[t] (a, b)
    have hp_le : p.1 ≤ p.2 := c3_leapfrogStep_iter_le hab t
    have hp_ne : p.1 ≠ p.2 := hne t (by omega)
    have hp_lt : p.1 < p.2 := by omega
    have hp_pos : 1 ≤ p.1 := (c3_leapfrogStep_iter_pos ha hb t).1
    have hp_nsq : ¬ IsSquare p.1 := hnsq t (by omega)
    have hstep : c3_leapfrogStep^[t + 1] (a, b) = c3_leapfrogStep (p.1, p.2) := by
      rw [Function.iterate_succ_apply']
    rw [hstep, (c3_leapfrogStep_gap_parity_eq hp_pos hp_lt).mpr hp_nsq, hprev]

def c4_IsHInvariant (P : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (P (c1_h n) ↔ P n)

lemma c4_isHInvariant_iter {P : ℕ → Prop} (hinv : c4_IsHInvariant P) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) : P (c1_h^[k] n) ↔ P n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', hinv (c1_h^[k] n) (c1_h_iter_pos hn k), ih]

lemma c4_isHInvariant_not {P : ℕ → Prop} (hinv : c4_IsHInvariant P) :
    c4_IsHInvariant (fun n => ¬ P n) := by
  intro n hn
  exact not_congr (hinv n hn)

lemma c4_isHInvariant_and {P Q : ℕ → Prop} (hP : c4_IsHInvariant P) (hQ : c4_IsHInvariant Q) :
    c4_IsHInvariant (fun n => P n ∧ Q n) := by
  intro n hn
  exact and_congr (hP n hn) (hQ n hn)

lemma c4_isHInvariant_or {P Q : ℕ → Prop} (hP : c4_IsHInvariant P) (hQ : c4_IsHInvariant Q) :
    c4_IsHInvariant (fun n => P n ∨ Q n) := by
  intro n hn
  exact or_congr (hP n hn) (hQ n hn)

lemma c4_isHInvariant_of_coalesces {P : ℕ → Prop} (hinv : c4_IsHInvariant P)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcoal : c1_Coalesces m n) :
    P m ↔ P n := by
  rcases hcoal with ⟨i, j, hij⟩
  rw [← c4_isHInvariant_iter hinv hm i, hij, c4_isHInvariant_iter hinv hn j]

lemma c4_all_coalesces_iff_invariant_const :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n) ↔
      ∀ P : ℕ → Prop, c4_IsHInvariant P → ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (P m ↔ P n) := by
  constructor
  · intro hall P hinv m n hm hn
    rcases hall m n hm hn with ⟨i, j, hij⟩
    rw [← c4_isHInvariant_iter hinv hm i, hij, c4_isHInvariant_iter hinv hn j]
  · intro hconst m n hm hn
    have hinvP : c4_IsHInvariant (fun x => c1_Coalesces m x) := by
      intro x _hx
      constructor
      · intro hmx
        exact c1_coalesces_trans hmx (c1_coalesces_symm (c3_coalesces_iter_self x 1))
      · intro hmx
        exact c1_coalesces_trans hmx (c3_coalesces_iter_self x 1)
    exact (hconst (fun x => c1_Coalesces m x) hinvP m n hm hn).mp (c3_coalesces_iter_self m 0)

lemma c4_eventually_periodic_add_mul {P : ℕ → Prop} {N₀ q : ℕ}
    (hper : ∀ n ≥ N₀, P (n + q) ↔ P n) {n : ℕ} (hn : N₀ ≤ n) (t : ℕ) :
    P (n + t * q) ↔ P n := by
  induction t with
  | zero => simp only [zero_mul, add_zero]
  | succ t ih =>
    have hstep : n + (t + 1) * q = (n + t * q) + q := by ring
    rw [hstep, hper (n + t * q) (by omega), ih]

lemma c4_eventually_periodic_of_modEq {P : ℕ → Prop} {N₀ q : ℕ}
    (hper : ∀ n ≥ N₀, P (n + q) ↔ P n) {a b : ℕ} (ha : N₀ ≤ a) (hb : N₀ ≤ b)
    (hmod : a % q = b % q) : P a ↔ P b := by
  by_cases hab : a ≤ b
  · have ha_eq := Nat.div_add_mod a q
    have hb_eq := Nat.div_add_mod b q
    have hdiv_le : a / q ≤ b / q := Nat.div_le_div_right hab
    have hmul : (b / q - a / q) * q + q * (a / q) = q * (b / q) := by
      rw [Nat.sub_mul, mul_comm (a / q) q, mul_comm (b / q) q]
      exact Nat.sub_add_cancel (Nat.mul_le_mul_left q hdiv_le)
    have hba : b = a + (b / q - a / q) * q := by omega
    rw [hba, c4_eventually_periodic_add_mul hper ha (b / q - a / q)]
  · have hle : b ≤ a := by omega
    have ha_eq := Nat.div_add_mod a q
    have hb_eq := Nat.div_add_mod b q
    have hdiv_le : b / q ≤ a / q := Nat.div_le_div_right hle
    have hmul : (a / q - b / q) * q + q * (b / q) = q * (a / q) := by
      rw [Nat.sub_mul, mul_comm (b / q) q, mul_comm (a / q) q]
      exact Nat.sub_add_cancel (Nat.mul_le_mul_left q hdiv_le)
    have hab' : a = b + (a / q - b / q) * q := by omega
    rw [hab', c4_eventually_periodic_add_mul hper hb (a / q - b / q)]

lemma c4_toy_invariant_const_of_eventually_mod4 {P : ℕ → Prop} (hinv : c4_IsHInvariant P)
    {N₀ : ℕ} (hper : ∀ n ≥ N₀, P (n + 4) ↔ P n) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (P m ↔ P n) := by
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max N₀ 3 + 1)
  have hp_ge_N0 : N₀ ≤ p := by omega
  have hp_gt3 : 3 < p := by omega
  have hp_odd : p % 2 = 1 := by
    have h2 : p ≠ 2 := by omega
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl h2
    · exact hodd
  have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by omega) p
  have hp_sq_ge : N₀ ≤ p ^ 2 := le_trans hp_ge_N0 hp_le_sq
  have h2p_sq_ge : N₀ ≤ 2 * p ^ 2 := le_trans hp_sq_ge (by omega)
  have htau_p : p.divisors.card = 2 := by
    have h1 := Nat.divisors_prime_pow hp 1
    simpa [pow_one] using congrArg Finset.card h1
  have htau_p2 : (p ^ 2).divisors.card = 3 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hcop : Nat.Coprime 2 (p ^ 2) := by
    have hcop1 : Nat.Coprime 2 p := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    exact hcop1.pow_right 2
  have htau_2p2 : (2 * p ^ 2).divisors.card = 6 := by
    rw [Nat.Coprime.card_divisors_mul hcop, htau_p2]
    have h2d : (2 : ℕ).divisors.card = 2 := by decide
    rw [h2d]
  have hstep_p : P (p + 2) ↔ P p := by
    have h := hinv p (by omega)
    simpa [c1_h, htau_p] using h
  have hstep_p2 : P (p ^ 2 + 3) ↔ P (p ^ 2) := by
    have h := hinv (p ^ 2) (by omega)
    simpa [c1_h, htau_p2] using h
  have hstep_2p2 : P (2 * p ^ 2 + 6) ↔ P (2 * p ^ 2) := by
    have h := hinv (2 * p ^ 2) (by omega)
    simpa [c1_h, htau_2p2] using h
  have hp2_mod4 : p ^ 2 % 4 = 1 := by
    rw [sq, Nat.mul_mod]
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with h | h <;> rw [h]
  have h_all_ge : ∀ x ≥ N₀, P x ↔ P (p ^ 2) := by
    intro x hx
    have h01 : P (p ^ 2 + 3) ↔ P (p ^ 2) := hstep_p2
    have h20 : P (2 * p ^ 2) ↔ P (p ^ 2 + 3) := by
      rw [← hstep_2p2]
      exact c4_eventually_periodic_of_modEq hper (by omega) (by omega) (by omega)
    have hmodx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hmodx with h0 | h1 | h2 | h3
    · exact (c4_eventually_periodic_of_modEq hper hx (by omega) (by omega)).trans h01
    · exact c4_eventually_periodic_of_modEq hper hx hp_sq_ge (by omega)
    · exact (c4_eventually_periodic_of_modEq hper hx h2p_sq_ge (by omega)).trans (h20.trans h01)
    · have hmodp : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmodp with hp1 | hp3
      · have hx_p2 : P x ↔ P (p + 2) :=
          c4_eventually_periodic_of_modEq hper hx (by omega) (by omega)
        have hp_sq : P p ↔ P (p ^ 2) :=
          c4_eventually_periodic_of_modEq hper hp_ge_N0 hp_sq_ge (by omega)
        exact hx_p2.trans (hstep_p.trans hp_sq)
      · have hx_p : P x ↔ P p :=
          c4_eventually_periodic_of_modEq hper hx hp_ge_N0 (by omega)
        have hp2_sq : P (p + 2) ↔ P (p ^ 2) :=
          c4_eventually_periodic_of_modEq hper (by omega) hp_sq_ge (by omega)
        exact hx_p.trans (hstep_p.symm.trans hp2_sq)
  intro m n hm hn
  have hm' : N₀ ≤ c1_h^[N₀] m := by
    have := c1_h_iter_ge_add hm N₀; omega
  have hn' : N₀ ≤ c1_h^[N₀] n := by
    have := c1_h_iter_ge_add hn N₀; omega
  rw [← c4_isHInvariant_iter hinv hm N₀, ← c4_isHInvariant_iter hinv hn N₀,
      h_all_ge _ hm', h_all_ge _ hn']

lemma c4_invariant_const_of_eventually_periodic {P : ℕ → Prop} (hinv : c4_IsHInvariant P)
    {N₀ q : ℕ} (hq : 1 ≤ q) (hper : ∀ n ≥ N₀, P (n + q) ↔ P n) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (P m ↔ P n) := by
  obtain ⟨p, hp_gt, hp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N₀ q) (by omega) (Nat.coprime_one_left q)
  have hp_ge_N0 : N₀ ≤ p := by omega
  have h_all_ge : ∀ x ≥ N₀, P x ↔ P p := by
    intro x hx
    let k : ℕ := x % q + 3 * q - 2
    have hk_pos : 1 ≤ k := by omega
    have hpk_ge_p : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    have hpk_ge_N0 : N₀ ≤ p ^ k := le_trans hp_ge_N0 hpk_ge_p
    have hpk_pos : 1 ≤ p ^ k := by omega
    have hpk_mod : p ^ k ≡ 1 [MOD q] := by
      simpa [one_pow] using hpmod.pow k
    have htau_pk : (p ^ k).divisors.card = k + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    have hstep : P (p ^ k + (k + 1)) ↔ P (p ^ k) := by
      have h := hinv (p ^ k) hpk_pos
      simpa [c1_h, htau_pk] using h
    have hpk_p : P (p ^ k) ↔ P p := by
      apply c4_eventually_periodic_of_modEq hper hpk_ge_N0 hp_ge_N0
      exact hpk_mod.trans hpmod.symm
    have hx_step : P x ↔ P (p ^ k + (k + 1)) := by
      apply c4_eventually_periodic_of_modEq hper hx (by omega)
      have h1 : p ^ k + (k + 1) ≡ 1 + (k + 1) [MOD q] := hpk_mod.add_right (k + 1)
      have h2 : 1 + (k + 1) = x % q + 3 * q := by omega
      have h3 : (x % q + 3 * q) % q = x % q := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
      calc
        x % q = (x % q + 3 * q) % q := h3.symm
        _ = (1 + (k + 1)) % q := by rw [h2]
        _ = (p ^ k + (k + 1)) % q := h1.symm
    exact hx_step.trans (hstep.trans hpk_p)
  intro m n hm hn
  have hm' : N₀ ≤ c1_h^[N₀] m := by
    have := c1_h_iter_ge_add hm N₀; omega
  have hn' : N₀ ≤ c1_h^[N₀] n := by
    have := c1_h_iter_ge_add hn N₀; omega
  rw [← c4_isHInvariant_iter hinv hm N₀, ← c4_isHInvariant_iter hinv hn N₀,
      h_all_ge _ hm', h_all_ge _ hn']

lemma c4_h_iter_add_sum_tau (a r : ℕ) :
    a + ∑ k ∈ Finset.range r, (c1_h^[k] a).divisors.card = c1_h^[r] a := by
  induction r with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero, Function.iterate_zero_apply]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Function.iterate_succ_apply']
    rfl

lemma c4_invariant_tau_mass_gt {P : ℕ → Prop} [DecidablePred P] (hinv : c4_IsHInvariant P)
    {a N : ℕ} (ha : 1 ≤ a) (hPa : P a) (_haN : a ≤ N) :
    N - a < ∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card := by
  classical
  have hex : ∃ k : ℕ, N < c1_h^[k] a := by
    refine ⟨N + 1, ?_⟩
    have := c1_h_iter_ge_add ha (N + 1)
    omega
  let k₀ : ℕ := Nat.find hex
  have hk₀_gt : N < c1_h^[k₀] a := Nat.find_spec hex
  have hk₀_le : ∀ k < k₀, c1_h^[k] a ≤ N := by
    intro k hk
    have hnot : ¬ (N < c1_h^[k] a) := Nat.find_min hex hk
    omega
  let S : Finset ℕ := (Finset.range k₀).image (fun k => c1_h^[k] a)
  have hsub : S ⊆ (Finset.Icc 1 N).filter P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hk_lt : k < k₀ := Finset.mem_range.mp hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨c1_h_iter_pos ha k, hk₀_le k hk_lt⟩, ?_⟩
    exact (c4_isHInvariant_iter hinv ha k).mpr hPa
  have hsum_img : ∑ x ∈ S, x.divisors.card = ∑ k ∈ Finset.range k₀, (c1_h^[k] a).divisors.card := by
    rw [Finset.sum_image]
    intro k₁ _ k₂ _ hEq
    exact (c1_h_iter_strictMono ha).injective hEq
  have hsum_le : ∑ k ∈ Finset.range k₀, (c1_h^[k] a).divisors.card ≤
      ∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card := by
    rw [← hsum_img]
    exact Finset.sum_le_sum_of_subset hsub
  have htel := c4_h_iter_add_sum_tau a k₀
  omega

lemma c4_invariant_card_mul_tau_sq_gt {P : ℕ → Prop} [DecidablePred P]
    (hinv : c4_IsHInvariant P) {a N : ℕ} (ha : 1 ≤ a) (hPa : P a) (haN : a ≤ N) :
    (N - a) ^ 2 <
      ((Finset.Icc 1 N).filter P).card * ∑ x ∈ Finset.Icc 1 N, (x.divisors.card) ^ 2 := by
  have h1 : N - a < ∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card :=
    c4_invariant_tau_mass_gt hinv ha hPa haN
  have h2 : (N - a) ^ 2 < (∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card) ^ 2 :=
    Nat.pow_lt_pow_left h1 (by omega)
  have h3 : (∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card) ^ 2 ≤
      ((Finset.Icc 1 N).filter P).card *
        ∑ x ∈ (Finset.Icc 1 N).filter P, (x.divisors.card) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h4 : ∑ x ∈ (Finset.Icc 1 N).filter P, (x.divisors.card) ^ 2 ≤
      ∑ x ∈ Finset.Icc 1 N, (x.divisors.card) ^ 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset P (Finset.Icc 1 N))
  have h5 : ((Finset.Icc 1 N).filter P).card *
        ∑ x ∈ (Finset.Icc 1 N).filter P, (x.divisors.card) ^ 2 ≤
      ((Finset.Icc 1 N).filter P).card * ∑ x ∈ Finset.Icc 1 N, (x.divisors.card) ^ 2 :=
    Nat.mul_le_mul_left _ h4
  exact lt_of_lt_of_le h2 (le_trans h3 h5)

lemma c4_invariant_tau_mass_sandwich {P : ℕ → Prop} [DecidablePred P]
    (hinv : c4_IsHInvariant P) {a b N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hPa : P a) (hnb : ¬ P b) (haN : a ≤ N) (hbN : b ≤ N) :
    N - a < ∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card ∧
      (∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card) + (N - b) <
        ∑ x ∈ Finset.Icc 1 N, x.divisors.card := by
  have h1 := c4_invariant_tau_mass_gt hinv ha hPa haN
  have h2 := c4_invariant_tau_mass_gt (c4_isHInvariant_not hinv) hb hnb hbN
  have hsplit : (∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card) +
      (∑ x ∈ (Finset.Icc 1 N).filter (fun n => ¬ P n), x.divisors.card) =
      ∑ x ∈ Finset.Icc 1 N, x.divisors.card :=
    Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) P (fun x => x.divisors.card)
  exact ⟨h1, by omega⟩

lemma c4_invariant_inter_exitSet_nonempty {P : ℕ → Prop} (hinv : c4_IsHInvariant P)
    {a N : ℕ} (ha : 1 ≤ a) (hPa : P a) (haN : a ≤ N) :
    ∃ x ∈ c2_exitSet N, P x := by
  obtain ⟨r, hr, hcoal⟩ := c2_coalesces_exitSet ha haN
  have hr1 : 1 ≤ r := by
    have hmem : r ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hr).1
    exact (Finset.mem_Icc.mp hmem).1
  exact ⟨r, hr, (c4_isHInvariant_of_coalesces hinv ha hr1 hcoal).mp hPa⟩

lemma c4_invariant_exitSet_split_pos {P : ℕ → Prop} [DecidablePred P]
    (hinv : c4_IsHInvariant P) {a b N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hPa : P a) (hnb : ¬ P b) (haN : a ≤ N) (hbN : b ≤ N) :
    1 ≤ ((c2_exitSet N).filter P).card ∧
      1 ≤ ((c2_exitSet N).filter (fun n => ¬ P n)).card := by
  obtain ⟨x, hx, hPx⟩ := c4_invariant_inter_exitSet_nonempty hinv ha hPa haN
  obtain ⟨y, hy, hny⟩ :=
    c4_invariant_inter_exitSet_nonempty (c4_isHInvariant_not hinv) hb hnb hbN
  exact ⟨Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hPx⟩⟩,
         Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hny⟩⟩⟩

def c4_overshootP (P : ℕ → Prop) [DecidablePred P] (X : ℕ) : ℕ :=
  ∑ x ∈ (c2_exitSet X).filter P, (c1_h x - X)

lemma c4_exitSetP_card_le_overshootP (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    ((c2_exitSet X).filter P).card ≤ c4_overshootP P X := by
  unfold c4_overshootP
  calc
    ((c2_exitSet X).filter P).card = ∑ _x ∈ (c2_exitSet X).filter P, 1 := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ x ∈ (c2_exitSet X).filter P, (c1_h x - X) := by
      apply Finset.sum_le_sum
      intro x hx
      have hmem : x ∈ c2_exitSet X := (Finset.mem_filter.mp hx).1
      have hgt : X < c1_h x := (Finset.mem_filter.mp hmem).2
      omega

lemma c4_exitSetP_step_of_not {P : ℕ → Prop} [DecidablePred P]
    (hinv : c4_IsHInvariant P) {X : ℕ} (hnP : ¬ P (X + 1)) :
    (c2_exitSet (X + 1)).filter P = (c2_exitSet X).filter P := by
  ext x
  simp only [Finset.mem_filter, c2_exitSet, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx1, hxle⟩, hxgt⟩, hPx⟩
    have hne : x ≠ X + 1 := fun h => hnP (h ▸ hPx)
    exact ⟨⟨⟨hx1, by omega⟩, by omega⟩, hPx⟩
  · rintro ⟨⟨⟨hx1, hxle⟩, hxgt⟩, hPx⟩
    have hne : c1_h x ≠ X + 1 := by
      intro heq
      have hPx1 : P (X + 1) := by
        rw [← heq]
        exact (hinv x hx1).mpr hPx
      exact hnP hPx1
    exact ⟨⟨⟨hx1, by omega⟩, by omega⟩, hPx⟩

lemma c4_overshootP_step (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    c4_overshootP P (X + 1) + ((c2_exitSet X).filter P).card =
      c4_overshootP P X + if P (X + 1) then (X + 1).divisors.card else 0 := by
  unfold c4_overshootP
  let S : Finset ℕ := (c2_exitSet X).filter P
  let S_keep : Finset ℕ := S.filter (fun x => X + 1 < c1_h x)
  let S_hit : Finset ℕ := S.filter (fun x => ¬ (X + 1 < c1_h x))
  have hS_sum : ∑ x ∈ S, (c1_h x - X) =
      (∑ x ∈ S_keep, (c1_h x - X)) + ∑ x ∈ S_hit, (c1_h x - X) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => X + 1 < c1_h x) (fun x => c1_h x - X)).symm
  have hS_card : S.card = S_keep.card + S_hit.card := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun x => X + 1 < c1_h x) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h.symm
  have hkeep_eq : ∑ x ∈ S_keep, (c1_h x - X) =
      (∑ x ∈ S_keep, (c1_h x - (X + 1))) + S_keep.card := by
    have h1 : ∑ x ∈ S_keep, (c1_h x - X) = ∑ x ∈ S_keep, ((c1_h x - (X + 1)) + 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hgt : X + 1 < c1_h x := (Finset.mem_filter.mp hx).2
      omega
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hhit_eq : ∑ x ∈ S_hit, (c1_h x - X) = S_hit.card := by
    have h1 : ∑ x ∈ S_hit, (c1_h x - X) = ∑ _x ∈ S_hit, 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hmem : x ∈ S := (Finset.mem_filter.mp hx).1
      have hgt : X < c1_h x := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
      have hle : ¬ (X + 1 < c1_h x) := (Finset.mem_filter.mp hx).2
      omega
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hS_decomp : ∑ x ∈ S, (c1_h x - X) =
      (∑ x ∈ S_keep, (c1_h x - (X + 1))) + S.card := by
    omega
  by_cases hP : P (X + 1)
  · have hS'_eq : (c2_exitSet (X + 1)).filter P = insert (X + 1) S_keep := by
      ext x
      simp only [S_keep, S, Finset.mem_insert, Finset.mem_filter, c2_exitSet, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hx1, hxle⟩, hxgt⟩, hPx⟩
        by_cases hxe : x = X + 1
        · exact Or.inl hxe
        · exact Or.inr ⟨⟨⟨⟨hx1, by omega⟩, by omega⟩, hPx⟩, hxgt⟩
      · rintro (rfl | ⟨⟨⟨⟨hx1, hxle⟩, _⟩, hPx⟩, hxgt⟩)
        · exact ⟨⟨⟨by omega, le_rfl⟩, c1_h_gt (by omega)⟩, hP⟩
        · exact ⟨⟨⟨hx1, by omega⟩, hxgt⟩, hPx⟩
    have hnotmem : X + 1 ∉ S_keep := by
      intro hmem
      have hle : X + 1 ≤ X :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hmem).1).1).1).2
      omega
    rw [hS'_eq, Finset.sum_insert hnotmem]
    simp only [hP, ↓reduceIte]
    have hdiff : c1_h (X + 1) - (X + 1) = (X + 1).divisors.card := by
      change (X + 1) + (X + 1).divisors.card - (X + 1) = (X + 1).divisors.card
      omega
    rw [hdiff]
    change (X + 1).divisors.card + (∑ x ∈ S_keep, (c1_h x - (X + 1))) + S.card =
      (∑ x ∈ S, (c1_h x - X)) + (X + 1).divisors.card
    omega
  · have hS'_eq : (c2_exitSet (X + 1)).filter P = S_keep := by
      ext x
      simp only [S_keep, S, Finset.mem_filter, c2_exitSet, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hx1, hxle⟩, hxgt⟩, hPx⟩
        have hne : x ≠ X + 1 := fun h => hP (h ▸ hPx)
        exact ⟨⟨⟨⟨hx1, by omega⟩, by omega⟩, hPx⟩, hxgt⟩
      · rintro ⟨⟨⟨⟨hx1, hxle⟩, _⟩, hPx⟩, hxgt⟩
        exact ⟨⟨⟨hx1, by omega⟩, hxgt⟩, hPx⟩
    rw [hS'_eq]
    simp only [hP, ↓reduceIte, add_zero]
    change (∑ x ∈ S_keep, (c1_h x - (X + 1))) + S.card = ∑ x ∈ S, (c1_h x - X)
    omega

lemma c4_overshootP_add_sum_exitSetP (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    c4_overshootP P N + ∑ X ∈ Finset.range N, ((c2_exitSet X).filter P).card =
      ∑ n ∈ (Finset.Icc 1 N).filter P, n.divisors.card := by
  induction N with
  | zero =>
    unfold c4_overshootP
    have h0 : c2_exitSet 0 = ∅ := by
      ext x
      simp only [c2_exitSet, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    have hI0 : Finset.Icc 1 0 = ∅ := by decide
    simp only [h0, hI0, Finset.filter_empty, Finset.sum_empty, Finset.range_zero, add_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := c4_overshootP_step P N
    have hIcc : (Finset.Icc 1 (N + 1)).filter P =
        if P (N + 1) then insert (N + 1) ((Finset.Icc 1 N).filter P)
        else (Finset.Icc 1 N).filter P := by
      by_cases hP : P (N + 1)
      · simp only [hP, ↓reduceIte]
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hx1, hxle⟩, hPx⟩
          by_cases hxe : x = N + 1
          · exact Or.inl hxe
          · exact Or.inr ⟨⟨hx1, by omega⟩, hPx⟩
        · rintro (rfl | ⟨⟨hx1, hxle⟩, hPx⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hP⟩
          · exact ⟨⟨hx1, by omega⟩, hPx⟩
      · simp only [hP, ↓reduceIte]
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hx1, hxle⟩, hPx⟩
          have hne : x ≠ N + 1 := fun h => hP (h ▸ hPx)
          exact ⟨⟨hx1, by omega⟩, hPx⟩
        · rintro ⟨⟨hx1, hxle⟩, hPx⟩
          exact ⟨⟨hx1, by omega⟩, hPx⟩
    have hnotmem : N + 1 ∉ (Finset.Icc 1 N).filter P := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hIcc]
    by_cases hP : P (N + 1)
    · simp only [hP, ↓reduceIte] at hstep ⊢
      rw [Finset.sum_insert hnotmem]
      omega
    · simp only [hP, ↓reduceIte] at hstep ⊢
      omega

lemma c4_overshootP_le_two_sqrt_mul_card (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    c4_overshootP P X ≤ ((c2_exitSet X).filter P).card * (2 * Nat.sqrt X) := by
  unfold c4_overshootP
  calc
    ∑ x ∈ (c2_exitSet X).filter P, (c1_h x - X)
        ≤ ∑ _x ∈ (c2_exitSet X).filter P, (2 * Nat.sqrt X) := by
          apply Finset.sum_le_sum
          intro x hx
          have hx_exit : x ∈ c2_exitSet X := (Finset.mem_filter.mp hx).1
          have hx_icc : x ∈ Finset.Icc 1 X := (Finset.mem_filter.mp hx_exit).1
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx_icc).1
          have hxX : x ≤ X := (Finset.mem_Icc.mp hx_icc).2
          have htau : x.divisors.card ≤ 2 * Nat.sqrt x := c2_divisors_card_le_two_sqrt hx1
          have hsqrt : Nat.sqrt x ≤ Nat.sqrt X := Nat.sqrt_le_sqrt hxX
          have hsub : c1_h x - X ≤ x.divisors.card := by
            change x + x.divisors.card - X ≤ x.divisors.card
            omega
          omega
    _ = ((c2_exitSet X).filter P).card * (2 * Nat.sqrt X) := by
          simp only [Finset.sum_const, smul_eq_mul]

lemma c4_invariant_tau_mass_ge_overshootP_add {P : ℕ → Prop} [DecidablePred P]
    (hinv : c4_IsHInvariant P) {a N : ℕ} (ha : 1 ≤ a) (hPa : P a) (_haN : a ≤ N) :
    c4_overshootP P N + (N - a) ≤ ∑ n ∈ (Finset.Icc 1 N).filter P, n.divisors.card := by
  have hsub : Finset.Ico a N ⊆ Finset.range N := by
    intro X hX
    rw [Finset.mem_range]
    exact (Finset.mem_Ico.mp hX).2
  have hsum_ge : N - a ≤ ∑ X ∈ Finset.range N, ((c2_exitSet X).filter P).card := by
    calc
      N - a = (Finset.Ico a N).card := (Nat.card_Ico a N).symm
      _ = ∑ _X ∈ Finset.Ico a N, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ X ∈ Finset.Ico a N, ((c2_exitSet X).filter P).card := by
            apply Finset.sum_le_sum
            intro X hX
            have haX : a ≤ X := (Finset.mem_Ico.mp hX).1
            obtain ⟨x, hx, hPx⟩ := c4_invariant_inter_exitSet_nonempty hinv ha hPa haX
            exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hPx⟩⟩
      _ ≤ ∑ X ∈ Finset.range N, ((c2_exitSet X).filter P).card :=
            Finset.sum_le_sum_of_subset hsub
  have hcons := c4_overshootP_add_sum_exitSetP P N
  omega

lemma c4_exitSetP_eq_of_gap {P : ℕ → Prop} [DecidablePred P] (hinv : c4_IsHInvariant P)
    {X L : ℕ} (hgap : ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬ P (X + k)) :
    (c2_exitSet (X + L)).filter P = (c2_exitSet X).filter P := by
  induction L with
  | zero => simp only [add_zero]
  | succ L ih =>
    have hgap' : ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬ P (X + k) :=
      fun k hk1 hkL => hgap k hk1 (by omega)
    have hnot : ¬ P ((X + L) + 1) := by
      have h := hgap (L + 1) (by omega) le_rfl
      simpa [add_assoc] using h
    rw [show X + (L + 1) = (X + L) + 1 by omega]
    rw [c4_exitSetP_step_of_not hinv hnot, ih hgap']

lemma c4_overshootP_add_mul_of_gap {P : ℕ → Prop} [DecidablePred P] (hinv : c4_IsHInvariant P)
    {X L : ℕ} (hgap : ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬ P (X + k)) :
    c4_overshootP P (X + L) + L * ((c2_exitSet X).filter P).card = c4_overshootP P X := by
  induction L with
  | zero => simp only [add_zero, zero_mul]
  | succ L ih =>
    have hgap' : ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬ P (X + k) :=
      fun k hk1 hkL => hgap k hk1 (by omega)
    have hnot : ¬ P ((X + L) + 1) := by
      have h := hgap (L + 1) (by omega) le_rfl
      simpa [add_assoc] using h
    have hstep := c4_overshootP_step P (X + L)
    simp only [hnot, ↓reduceIte, add_zero] at hstep
    have heq := c4_exitSetP_eq_of_gap hinv hgap'
    have hih := ih hgap'
    rw [show X + (L + 1) = (X + L) + 1 by omega]
    rw [heq] at hstep
    have hmul : (L + 1) * ((c2_exitSet X).filter P).card =
        L * ((c2_exitSet X).filter P).card + ((c2_exitSet X).filter P).card := by ring
    omega

lemma c4_invariant_gap_lt_two_sqrt {P : ℕ → Prop} (hinv : c4_IsHInvariant P)
    {a X L : ℕ} (ha : 1 ≤ a) (hPa : P a) (haX : a ≤ X)
    (hgap : ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬ P (X + k)) :
    L + 1 ≤ 2 * Nat.sqrt X := by
  classical
  have hcons := c4_overshootP_add_mul_of_gap hinv hgap
  have hle_overshoot := c4_overshootP_le_two_sqrt_mul_card P X
  have heq := c4_exitSetP_eq_of_gap hinv hgap
  have hcard_le : ((c2_exitSet X).filter P).card ≤ c4_overshootP P (X + L) := by
    rw [← heq]
    exact c4_exitSetP_card_le_overshootP P (X + L)
  obtain ⟨x, hx, hPx⟩ := c4_invariant_inter_exitSet_nonempty hinv ha hPa haX
  have hc_pos : 0 < ((c2_exitSet X).filter P).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hPx⟩⟩
  have hmul_le : (L + 1) * ((c2_exitSet X).filter P).card ≤
      (2 * Nat.sqrt X) * ((c2_exitSet X).filter P).card := by
    have h1 : (L + 1) * ((c2_exitSet X).filter P).card =
        ((c2_exitSet X).filter P).card + L * ((c2_exitSet X).filter P).card := by ring
    have h2 : (2 * Nat.sqrt X) * ((c2_exitSet X).filter P).card =
        ((c2_exitSet X).filter P).card * (2 * Nat.sqrt X) := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hmul_le hc_pos

lemma c4_tau_sq_le_four_mul (n : ℕ) : (n.divisors.card) ^ 2 ≤ 4 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.divisors_zero, Finset.card_empty, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, le_refl]
  · have hle : n.divisors.card ≤ 2 * Nat.sqrt n := c2_divisors_card_le_two_sqrt hn
    have hsq : (n.divisors.card) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hle 2
    have hsqrt : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    calc
      (n.divisors.card) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := hsq
      _ = 4 * (Nat.sqrt n * Nat.sqrt n) := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 hsqrt

lemma c4_invariant_exists_in_short_interval {P : ℕ → Prop} (hinv : c4_IsHInvariant P)
    {a X : ℕ} (ha : 1 ≤ a) (hPa : P a) (haX : a ≤ X) :
    ∃ y : ℕ, X < y ∧ (y - X) ^ 2 ≤ 4 * X ∧ P y := by
  obtain ⟨x, hx, hPx⟩ := c4_invariant_inter_exitSet_nonempty hinv ha hPa haX
  have hx_icc : x ∈ Finset.Icc 1 X := (Finset.mem_filter.mp hx).1
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx_icc).1
  have hxX : x ≤ X := (Finset.mem_Icc.mp hx_icc).2
  have hxgt : X < c1_h x := (Finset.mem_filter.mp hx).2
  refine ⟨c1_h x, hxgt, ?_, (hinv x hx1).mpr hPx⟩
  have hsub : c1_h x - X ≤ x.divisors.card := by
    change x + x.divisors.card - X ≤ x.divisors.card
    omega
  have hsq1 : (c1_h x - X) ^ 2 ≤ (x.divisors.card) ^ 2 := Nat.pow_le_pow_left hsub 2
  have hsq2 : (x.divisors.card) ^ 2 ≤ 4 * x := c4_tau_sq_le_four_mul x
  omega

lemma c4_invariant_const_of_cofinal_exitSet_const {P : ℕ → Prop} (hinv : c4_IsHInvariant P)
    (hconst : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∀ x ∈ c2_exitSet N, ∀ y ∈ c2_exitSet N, P x ↔ P y) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (P m ↔ P n) := by
  intro m n hm hn
  obtain ⟨N, hMN, hN⟩ := hconst (max m n)
  obtain ⟨x, hx, hmx⟩ := c2_coalesces_exitSet hm (by omega : m ≤ N)
  obtain ⟨y, hy, hny⟩ := c2_coalesces_exitSet hn (by omega : n ≤ N)
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
  exact (c4_isHInvariant_of_coalesces hinv hm hx1 hmx).trans
    ((hN x hx y hy).trans (c4_isHInvariant_of_coalesces hinv hn hy1 hny).symm)

lemma c4_all_coalesces_iff_cofinal_exitSet_invariant_const :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n) ↔
      ∀ P : ℕ → Prop, c4_IsHInvariant P →
        ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∀ x ∈ c2_exitSet N, ∀ y ∈ c2_exitSet N, P x ↔ P y := by
  rw [c4_all_coalesces_iff_invariant_const]
  constructor
  · intro hall P hinv M
    refine ⟨M, le_rfl, ?_⟩
    intro x hx y hy
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    exact hall P hinv x y hx1 hy1
  · intro hcof P hinv
    exact c4_invariant_const_of_cofinal_exitSet_const hinv (hcof P hinv)

lemma c4_invariant_const_of_cofinal_short_interval_const {P : ℕ → Prop}
    (hinv : c4_IsHInvariant P)
    (hconst : ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
      ∀ y z : ℕ, X < y → (y - X) ^ 2 ≤ 4 * X → X < z → (z - X) ^ 2 ≤ 4 * X → (P y ↔ P z)) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (P m ↔ P n) := by
  intro m n hm hn
  by_contra hne
  have hex : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ P a ∧ ¬ P b := by
    by_cases hPm : P m
    · exact ⟨m, n, hm, hn, hPm, fun hPn => hne ⟨fun _ => hPn, fun _ => hPm⟩⟩
    · have hPn : P n := by
        by_contra hPn
        exact hne ⟨fun h => absurd h hPm, fun h => absurd h hPn⟩
      exact ⟨n, m, hn, hm, hPn, hPm⟩
  rcases hex with ⟨a, b, ha, hb, hPa, hnb⟩
  obtain ⟨X, hMX, hX⟩ := hconst (max a b)
  obtain ⟨y, hy1, hy2, hPy⟩ :=
    c4_invariant_exists_in_short_interval hinv ha hPa (by omega : a ≤ X)
  obtain ⟨z, hz1, hz2, hnz⟩ :=
    c4_invariant_exists_in_short_interval (c4_isHInvariant_not hinv) hb hnb (by omega : b ≤ X)
  exact hnz ((hX y z hy1 hy2 hz1 hz2).mp hPy)

lemma c4_target_of_open_gap
    (h_gap : ∀ (P : ℕ → Prop) [DecidablePred P], c4_IsHInvariant P →
      ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
        ((∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card) ≤ N - M ∨
         (∑ x ∈ (Finset.Icc 1 N).filter (fun n => ¬ P n), x.divisors.card) ≤ N - M)) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  rw [c4_all_coalesces_iff_invariant_const]
  intro P hinv m n hm hn
  classical
  by_contra hne
  have hex : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ P a ∧ ¬ P b := by
    by_cases hPm : P m
    · exact ⟨m, n, hm, hn, hPm, fun hPn => hne ⟨fun _ => hPn, fun _ => hPm⟩⟩
    · have hPn : P n := by
        by_contra hPn
        exact hne ⟨fun h => absurd h hPm, fun h => absurd h hPn⟩
      exact ⟨n, m, hn, hm, hPn, hPm⟩
  rcases hex with ⟨a, b, ha, hb, hPa, hnb⟩
  let M : ℕ := max a b
  obtain ⟨N, hMN, hbound⟩ := h_gap P hinv M
  rcases hbound with hP_le | hnP_le
  · have hgt := c4_invariant_tau_mass_gt hinv ha hPa (by omega : a ≤ N)
    omega
  · have hgt := c4_invariant_tau_mass_gt (c4_isHInvariant_not hinv) hb hnb (by omega : b ≤ N)
    omega

lemma c4_target_of_cauchy_schwarz_gap
    (h_gap : ∀ (P : ℕ → Prop) [DecidablePred P], c4_IsHInvariant P →
      ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
        (((Finset.Icc 1 N).filter P).card * ∑ x ∈ Finset.Icc 1 N, (x.divisors.card) ^ 2 ≤
            (N - M) ^ 2 ∨
         ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card *
            ∑ x ∈ Finset.Icc 1 N, (x.divisors.card) ^ 2 ≤ (N - M) ^ 2)) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  rw [c4_all_coalesces_iff_invariant_const]
  intro P hinv m n hm hn
  classical
  by_contra hne
  have hex : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ P a ∧ ¬ P b := by
    by_cases hPm : P m
    · exact ⟨m, n, hm, hn, hPm, fun hPn => hne ⟨fun _ => hPn, fun _ => hPm⟩⟩
    · have hPn : P n := by
        by_contra hPn
        exact hne ⟨fun h => absurd h hPm, fun h => absurd h hPn⟩
      exact ⟨n, m, hn, hm, hPn, hPm⟩
  rcases hex with ⟨a, b, ha, hb, hPa, hnb⟩
  let M : ℕ := max a b
  obtain ⟨N, hMN, hbound⟩ := h_gap P hinv M
  rcases hbound with hP_le | hnP_le
  · have hgt := c4_invariant_card_mul_tau_sq_gt hinv ha hPa (by omega : a ≤ N)
    have hsq : (N - M) ^ 2 ≤ (N - a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · have hgt := c4_invariant_card_mul_tau_sq_gt (c4_isHInvariant_not hinv) hb hnb (by omega : b ≤ N)
    have hsq : (N - M) ^ 2 ≤ (N - b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

lemma c4_target_of_cofinal_short_interval_const
    (h_gap : ∀ P : ℕ → Prop, c4_IsHInvariant P →
      ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
        ∀ y z : ℕ, X < y → (y - X) ^ 2 ≤ 4 * X → X < z → (z - X) ^ 2 ≤ 4 * X → (P y ↔ P z)) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  rw [c4_all_coalesces_iff_invariant_const]
  intro P hinv
  exact c4_invariant_const_of_cofinal_short_interval_const hinv (h_gap P hinv)

lemma c4_target_of_cofinal_monochromatic_run
    (h_gap : ∀ P : ℕ → Prop, c4_IsHInvariant P →
      ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
        ((∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nat.sqrt X → P (X + k)) ∨
         (∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nat.sqrt X → ¬ P (X + k)))) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  rw [c4_all_coalesces_iff_invariant_const]
  intro P hinv m n hm hn
  by_contra hne
  have hex : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ P a ∧ ¬ P b := by
    by_cases hPm : P m
    · exact ⟨m, n, hm, hn, hPm, fun hPn => hne ⟨fun _ => hPn, fun _ => hPm⟩⟩
    · have hPn : P n := by
        by_contra hPn
        exact hne ⟨fun h => absurd h hPm, fun h => absurd h hPn⟩
      exact ⟨n, m, hn, hm, hPn, hPm⟩
  rcases hex with ⟨a, b, ha, hb, hPa, hnb⟩
  obtain ⟨X, hMX, hrun⟩ := h_gap P hinv (max a b)
  rcases hrun with hrunP | hrunNotP
  · have hlt := c4_invariant_gap_lt_two_sqrt (c4_isHInvariant_not hinv) hb hnb (by omega)
      (fun k hk1 hk2 hnot => hnot (hrunP k hk1 hk2))
    omega
  · have hlt := c4_invariant_gap_lt_two_sqrt hinv ha hPa (by omega) hrunNotP
    omega

lemma c4_invariant_card_mul_two_sqrt_gt {P : ℕ → Prop} [DecidablePred P]
    (hinv : c4_IsHInvariant P) {a N : ℕ} (ha : 1 ≤ a) (hPa : P a) (haN : a ≤ N) :
    N - a < ((Finset.Icc 1 N).filter P).card * (2 * Nat.sqrt N) := by
  have h1 : N - a < ∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card :=
    c4_invariant_tau_mass_gt hinv ha hPa haN
  have h2 : ∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card ≤
      ((Finset.Icc 1 N).filter P).card * (2 * Nat.sqrt N) := by
    calc
      ∑ x ∈ (Finset.Icc 1 N).filter P, x.divisors.card
          ≤ ∑ _x ∈ (Finset.Icc 1 N).filter P, (2 * Nat.sqrt N) := by
            apply Finset.sum_le_sum
            intro x hx
            have hx_icc : x ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hx).1
            have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx_icc).1
            have hxN : x ≤ N := (Finset.mem_Icc.mp hx_icc).2
            have htau : x.divisors.card ≤ 2 * Nat.sqrt x := c2_divisors_card_le_two_sqrt hx1
            have hsqrt : Nat.sqrt x ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hxN
            omega
      _ = ((Finset.Icc 1 N).filter P).card * (2 * Nat.sqrt N) := by
            simp only [Finset.sum_const, smul_eq_mul]
  exact lt_of_lt_of_le h1 h2

lemma c4_invariant_infinitely_many {P : ℕ → Prop} (hinv : c4_IsHInvariant P)
    {a : ℕ} (ha : 1 ≤ a) (hPa : P a) (M : ℕ) :
    ∃ y : ℕ, M < y ∧ P y := by
  have hle : M ≤ max a M := le_max_right a M
  obtain ⟨y, hy1, _, hPy⟩ :=
    c4_invariant_exists_in_short_interval hinv ha hPa (le_max_left a M)
  exact ⟨y, lt_of_le_of_lt hle hy1, hPy⟩

lemma c4_invariant_const_of_eventually_const {P : ℕ → Prop} (hinv : c4_IsHInvariant P)
    {N₀ : ℕ} (hev : ∀ n ≥ N₀, P n ↔ P N₀) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (P m ↔ P n) := by
  intro m n hm hn
  have hm' : N₀ ≤ c1_h^[N₀] m := by
    have := c1_h_iter_ge_add hm N₀; omega
  have hn' : N₀ ≤ c1_h^[N₀] n := by
    have := c1_h_iter_ge_add hn N₀; omega
  rw [← c4_isHInvariant_iter hinv hm N₀, ← c4_isHInvariant_iter hinv hn N₀,
      hev _ hm', hev _ hn']

lemma c4_target_of_eventually_periodic_all
    (h_per : ∀ P : ℕ → Prop, c4_IsHInvariant P →
      ∃ N₀ q : ℕ, 1 ≤ q ∧ ∀ n ≥ N₀, P (n + q) ↔ P n) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → c1_Coalesces m n := by
  rw [c4_all_coalesces_iff_invariant_const]
  intro P hinv
  obtain ⟨N₀, q, hq, hper⟩ := h_per P hinv
  exact c4_invariant_const_of_eventually_periodic hinv hq hper

lemma c4_invariant_tau_mass_total_gt {P : ℕ → Prop} [DecidablePred P]
    (hinv : c4_IsHInvariant P) {a b N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hPa : P a) (hnb : ¬ P b) (haN : a ≤ N) (hbN : b ≤ N) :
    (N - a) + (N - b) + 1 < ∑ x ∈ Finset.Icc 1 N, x.divisors.card := by
  have h := c4_invariant_tau_mass_sandwich hinv ha hb hPa hnb haN hbN
  omega

lemma c5_tau_odd_iff_isSquare {n : ℕ} (hn : 1 ≤ n) :
    Odd n.divisors.card ↔ IsSquare n := by
  rw [Nat.odd_iff]
  exact c3_tau_mod_two_iff_isSquare hn

lemma c5_tau_mod_four_eq_zero_of_two_mul_odd_nonSquare {u : ℕ}
    (hu_odd : Odd u) (hnsq : ¬ IsSquare u) :
    4 ∣ (2 * u).divisors.card := by
  have hu1 : 1 ≤ u := by
    rcases hu_odd with ⟨k, rfl⟩
    omega
  have hcop : Nat.Coprime 2 u := by
    rw [Nat.coprime_two_left]
    exact hu_odd
  have hmul : (2 * u).divisors.card = (2 : ℕ).divisors.card * u.divisors.card :=
    hcop.card_divisors_mul
  have h2 : (2 : ℕ).divisors.card = 2 := by decide
  have heven : Even u.divisors.card := by
    rw [← Nat.not_odd_iff_even]
    intro hodd
    exact hnsq ((c5_tau_odd_iff_isSquare hu1).mp hodd)
  rcases heven with ⟨k, hk⟩
  rw [hmul, h2, hk]
  exact ⟨k, by ring⟩

lemma c5_h_mod_four_eq_two_of_two_mul_odd_nonSquare {u : ℕ}
    (hu_odd : Odd u) (hnsq : ¬ IsSquare u) :
    c1_h (2 * u) % 4 = 2 := by
  have h4 : 4 ∣ (2 * u).divisors.card :=
    c5_tau_mod_four_eq_zero_of_two_mul_odd_nonSquare hu_odd hnsq
  rcases h4 with ⟨m, hm⟩
  rcases hu_odd with ⟨k, rfl⟩
  unfold c1_h
  rw [hm]
  omega

lemma c5_tau_four_mul_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (4 * p).divisors.card = 6 := by
  have hcop2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have hcop4 : Nat.Coprime 4 p := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]
    exact hcop2.pow_left 2
  rw [hcop4.card_divisors_mul]
  have h4 : (4 : ℕ).divisors.card = 3 := by decide
  have hp_div : p.divisors.card = 2 := by
    have := Nat.divisors_prime_pow hp 1
    simp only [pow_one, Finset.card_map, Finset.card_range] at this ⊢
    rw [this, Finset.card_map, Finset.card_range]
  rw [h4, hp_div]

lemma c5_h_four_mul_prime_mod_four {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    c1_h (4 * p) % 4 = 2 := by
  unfold c1_h
  rw [c5_tau_four_mul_prime hp hp2]
  omega

lemma c5_sum_exitSet_card_le_sum_tau (M : ℕ) :
    ∑ N ∈ Finset.Icc 1 M, (c2_exitSet N).card ≤ ∑ x ∈ Finset.Icc 1 M, x.divisors.card := by
  have hrew : ∀ N ∈ Finset.Icc 1 M,
      (c2_exitSet N).card = ∑ x ∈ Finset.Icc 1 M, if x ∈ c2_exitSet N then 1 else 0 := by
    intro N hN
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp only [c2_exitSet, Finset.mem_filter, Finset.mem_Icc] at hN ⊢
    omega
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_boole, Nat.cast_id]
  have hsub : (Finset.Icc 1 M).filter (fun N => x ∈ c2_exitSet N) ⊆
      Finset.Ico x (x + x.divisors.card) := by
    intro N hN
    rw [Finset.mem_filter] at hN
    rcases hN with ⟨_, hx⟩
    unfold c2_exitSet c1_h at hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    rw [Finset.mem_Ico]
    omega
  calc ((Finset.Icc 1 M).filter (fun N => x ∈ c2_exitSet N)).card
      ≤ (Finset.Ico x (x + x.divisors.card)).card := Finset.card_le_card hsub
    _ = x.divisors.card := by simp only [Nat.card_Ico, add_tsub_cancel_left]
