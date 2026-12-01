import Mathlib

/-!
# Erdős Problem #49 (Primes Maximal Variant) — Kernel-Verified Oppermann Barrier

Self-contained Mathlib-only Lean 4 formalization (`152` verified declarations, `0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Main Results
- `c4_target_implies_oppermann_at_primes`: `Erdos49PrimesMaximalTarget` (`∀ N ≥ 2, f(N) = π(N)`)
  unconditionally implies **Oppermann's 1877 conjecture at every prime**:
  `∀ q, q.Prime → ∃ p, p.Prime ∧ q^2 - q < p ∧ p < q^2`.
- `c4_target_implies_legendre_below_prime_sq`: implies Legendre-type prime gaps below every prime square.
- `c1_primeCounting_le_f`, `c1_totient_add_sqrt_le`, `c4_target_iff_composite_chain_hall`.
-/

set_option linter.unusedVariables false

namespace Erdos49
noncomputable def f (N : ℕ) : ℕ :=
  sSup {k | ∃ A ⊆ Finset.Icc 1 N, StrictMonoOn Nat.totient ↑A ∧ A.card = k}
end Erdos49

namespace ProofHarness.Erdos49OppermannBarrier

def Erdos49PrimesMaximalTarget : Prop :=
  ∀ (N : ℕ), 2 ≤ N → Erdos49.f N = N.primeCounting

-- ==============================================================================
-- task_subnet66_erdos49: Aggregated Formal Lemma Library
-- Pinned to Lean 4 / Mathlib (Subnet 66 validator environment)
-- All declarations 100% certified by Lean 4 kernel with 0 sorry and core axioms.
-- Last updated: 2026-12-01T11:46:31.079182+00:00 | Total Declarations: 152
-- ==============================================================================



lemma c1_primeCounting_eq_card_filter (N : ℕ) :
    N.primeCounting = ((Finset.Icc 1 N).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hp_lt, hp⟩
    exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hp_lt⟩, hp⟩
  · rintro ⟨⟨_, hp_le⟩, hp⟩
    exact ⟨Nat.lt_succ_iff.mpr hp_le, hp⟩

lemma c1_strictMonoOn_totient_primes (N : ℕ) :
    StrictMonoOn Nat.totient (((Finset.Icc 1 N).filter Nat.Prime : Finset ℕ) : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  rw [Nat.totient_prime ha.2, Nat.totient_prime hb.2]
  have ha1 : 1 ≤ a := ha.2.one_le
  have hb1 : 1 ≤ b := hb.2.one_le
  omega

lemma c1_bddAbove_f_set (N : ℕ) :
    BddAbove {k : ℕ | ∃ A ⊆ Finset.Icc 1 N, StrictMonoOn Nat.totient (A : Set ℕ) ∧ A.card = k} := by
  refine ⟨N, ?_⟩
  rintro k ⟨A, hA_sub, _, rfl⟩
  calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA_sub
    _ = N := by simp

lemma c1_primeCounting_le_f (N : ℕ) :
    N.primeCounting ≤ Erdos49.f N := by
  unfold Erdos49.f
  refine le_csSup (c1_bddAbove_f_set N) ?_
  refine ⟨(Finset.Icc 1 N).filter Nat.Prime, Finset.filter_subset _ _,
    c1_strictMonoOn_totient_primes N, (c1_primeCounting_eq_card_filter N).symm⟩

lemma c1_target_of_card_le_primeCounting
    (h_upper : ∀ N : ℕ, 2 ≤ N → ∀ A ⊆ Finset.Icc 1 N,
      StrictMonoOn Nat.totient (A : Set ℕ) → A.card ≤ N.primeCounting) :
    Erdos49PrimesMaximalTarget := by
  intro N hN
  refine le_antisymm ?_ (c1_primeCounting_le_f N)
  unfold Erdos49.f
  refine csSup_le ?_ ?_
  · exact ⟨N.primeCounting, (Finset.Icc 1 N).filter Nat.Prime, Finset.filter_subset _ _,
      c1_strictMonoOn_totient_primes N, (c1_primeCounting_eq_card_filter N).symm⟩
  · rintro k ⟨A, hA_sub, hA_mono, rfl⟩
    exact h_upper N hN A hA_sub hA_mono

lemma c1_totient_add_div_minFac_le (n : ℕ) (hn : 2 ≤ n) (_hcomp : ¬ n.Prime) :
    n.totient + n / n.minFac ≤ n := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  set m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpdvd
  have h_img_sub : (Finset.range m).image (fun k => p * k) ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    rw [← hpm]
    exact Nat.mul_lt_mul_of_pos_left hk hp.pos
  have h_disj : Disjoint ((Finset.range n).filter n.Coprime)
      ((Finset.range m).image (fun k => p * k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1
    rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩
    have h1 : p ∣ Nat.gcd n (p * k) := Nat.dvd_gcd hpdvd (dvd_mul_right p k)
    rw [hx1.2.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have h_union_sub :
      ((Finset.range n).filter n.Coprime) ∪ ((Finset.range m).image (fun k => p * k)) ⊆
      Finset.range n := Finset.union_subset (Finset.filter_subset _ _) h_img_sub
  have h_card_img : ((Finset.range m).image (fun k => p * k)).card = m := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero), Finset.card_range]
  have h_card := Finset.card_le_card h_union_sub
  rw [Finset.card_union_of_disjoint h_disj, h_card_img, Finset.card_range] at h_card
  simpa [Nat.totient_eq_card_coprime] using h_card

lemma c1_totient_add_sqrt_le (n : ℕ) (hn : 2 ≤ n) (hcomp : ¬ n.Prime) :
    n.totient + Nat.sqrt n ≤ n := by
  have h1 := c1_totient_add_div_minFac_le n hn hcomp
  have hp_pos : 0 < n.minFac := (Nat.minFac_prime (by omega)).pos
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hp_le_sqrt : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
  have hsqrt_le_div : Nat.sqrt n ≤ n / n.minFac := by
    rw [Nat.le_div_iff_mul_le hp_pos]
    calc Nat.sqrt n * n.minFac ≤ Nat.sqrt n * Nat.sqrt n :=
          Nat.mul_le_mul_left _ hp_le_sqrt
      _ ≤ n := Nat.sqrt_le n
  omega

lemma c1_exists_subset_Icc_two (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_mono : StrictMonoOn Nat.totient (A : Set ℕ)) :
    ∃ B ⊆ Finset.Icc 2 N, StrictMonoOn Nat.totient (B : Set ℕ) ∧ B.card = A.card := by
  by_cases h1 : (1 : ℕ) ∈ A
  · have h2_not : (2 : ℕ) ∉ A := by
      intro h2
      have hlt := hA_mono h1 h2 (by omega : (1 : ℕ) < 2)
      simp at hlt
    refine ⟨insert 2 (A.erase 1), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
      · have hxA := Finset.mem_of_mem_erase hx'
        have hxne : x ≠ 1 := Finset.ne_of_mem_erase hx'
        have hxIcc := Finset.mem_Icc.mp (hA_sub hxA)
        exact Finset.mem_Icc.mpr ⟨by omega, hxIcc.2⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at ha hb
      rcases ha with rfl | ⟨ha1, haA⟩
      · rcases hb with rfl | ⟨hb1, hbA⟩
        · omega
        · have h1b : (1 : ℕ) < b := by
            have := (Finset.mem_Icc.mp (hA_sub hbA)).1
            omega
          have hlt := hA_mono h1 hbA h1b
          simpa using hlt
      · rcases hb with rfl | ⟨hb1, hbA⟩
        · have := (Finset.mem_Icc.mp (hA_sub haA)).1
          omega
        · exact hA_mono haA hbA hab
    · have h2_not' : (2 : ℕ) ∉ A.erase 1 := fun h => h2_not (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h2_not', Finset.card_erase_of_mem h1]
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨1, h1⟩
      omega
  · refine ⟨A, ?_, hA_mono, rfl⟩
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hA_sub hx)
    have hxne : x ≠ 1 := fun h => h1 (h ▸ hx)
    exact Finset.mem_Icc.mpr ⟨by omega, hxIcc.2⟩

lemma c2_exists_prime_between_totient_and_self (N : ℕ) (hN : 4 ≤ N) (hcomp : ¬ N.Prime)
    (hf : Erdos49.f N = N.primeCounting) :
    ∃ p : ℕ, p.Prime ∧ N.totient < p ∧ p < N := by
  by_contra hnone
  set P := (Finset.Icc 1 N).filter Nat.Prime
  have hN_not_P : N ∉ P := by
    simp only [P, Finset.mem_filter]
    intro h
    exact hcomp h.2
  set A := insert N P
  have hA_sub : A ⊆ Finset.Icc 1 N := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxP
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · exact Finset.filter_subset _ _ hxP
  have hA_mono : StrictMonoOn Nat.totient (A : Set ℕ) := by
    intro a ha b hb hab
    simp only [A, Finset.mem_coe, Finset.mem_insert, P, Finset.mem_filter, Finset.mem_Icc] at ha hb
    rcases ha with haN | ⟨⟨_, haN⟩, haP⟩
    · rcases hb with hbN | ⟨⟨_, hbN⟩, _⟩
      · omega
      · omega
    · rcases hb with hbN | ⟨⟨_, _⟩, hbP⟩
      · rw [hbN] at hab ⊢
        have hale : a ≤ N.totient := by
          by_contra hgt
          exact hnone ⟨a, haP, by omega, hab⟩
        rw [Nat.totient_prime haP]
        have ha1 : 1 ≤ a := haP.one_le
        omega
      · rw [Nat.totient_prime haP, Nat.totient_prime hbP]
        have ha1 : 1 ≤ a := haP.one_le
        have hb1 : 1 ≤ b := hbP.one_le
        omega
  have hcard : A.card = N.primeCounting + 1 := by
    rw [Finset.card_insert_of_notMem hN_not_P, ← c1_primeCounting_eq_card_filter]
  have hle : N.primeCounting + 1 ≤ Erdos49.f N := by
    unfold Erdos49.f
    exact le_csSup (c1_bddAbove_f_set N) ⟨A, hA_sub, hA_mono, hcard⟩
  omega

lemma c1_oppermann_prime_of_f_eq_primeCounting (q : ℕ) (hq : q.Prime)
    (hf : Erdos49.f (q ^ 2) = (q ^ 2).primeCounting) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hN4 : 4 ≤ q ^ 2 := by nlinarith
  have hcomp : ¬ (q ^ 2).Prime := by
    intro hNp
    have hdvd : q ∣ q ^ 2 := dvd_pow_self q (by norm_num)
    rcases hNp.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · omega
    · nlinarith
  have htot : (q ^ 2).totient = q ^ 2 - q := by
    have h1 : (q ^ 2).totient = q ^ (2 - 1) * (q - 1) := Nat.totient_prime_pow hq (by norm_num)
    rw [show 2 - 1 = 1 by rfl, pow_one, Nat.mul_sub_left_distrib, mul_one, ← sq] at h1
    exact h1
  rcases c2_exists_prime_between_totient_and_self (q ^ 2) hN4 hcomp hf with ⟨p, hp, hlt1, hlt2⟩
  rw [htot] at hlt1
  exact ⟨p, hp, hlt1, hlt2⟩

lemma c2_prime_not_mem_of_composite_mem (A : Finset ℕ)
    (hA_mono : StrictMonoOn Nat.totient (A : Set ℕ))
    {c p : ℕ} (hc : c ∈ A) (hp : p.Prime) (hlt1 : c.totient < p) (hlt2 : p < c) :
    p ∉ A := by
  intro hpA
  have hlt := hA_mono hpA hc hlt2
  rw [Nat.totient_prime hp] at hlt
  have hp1 : 1 ≤ p := hp.one_le
  omega

lemma c2_card_le_primeCounting_of_composite_injection (N : ℕ) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 2 N) (hA_mono : StrictMonoOn Nat.totient (A : Set ℕ))
    (g : ℕ → ℕ)
    (hg_inj : Set.InjOn g ((A.filter (fun n => ¬ n.Prime) : Finset ℕ) : Set ℕ))
    (hg_mem : ∀ c ∈ A.filter (fun n => ¬ n.Prime),
      (g c).Prime ∧ c.totient < g c ∧ g c < c) :
    A.card ≤ N.primeCounting := by
  rw [c1_primeCounting_eq_card_filter]
  set P := (Finset.Icc 1 N).filter Nat.Prime
  set Q := A.filter Nat.Prime
  set C := A.filter (fun n => ¬ n.Prime)
  have hdisjQC : Disjoint Q C := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunionQC : Q ∪ C = A := by
    ext x
    simp only [Q, C, Finset.mem_union, Finset.mem_filter]
    tauto
  have hA_card : A.card = Q.card + C.card := by
    rw [← hunionQC, Finset.card_union_of_disjoint hdisjQC]
  have hQ_sub : Q ⊆ P := by
    intro p hp
    simp only [Q, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hpIcc := Finset.mem_Icc.mp (hA_sub hp.1)
    exact ⟨⟨by omega, hpIcc.2⟩, hp.2⟩
  have hg_img_sub : C.image g ⊆ P \ Q := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    rcases hg_mem c hc with ⟨hgp, hlt1, hlt2⟩
    have hcA : c ∈ A := (Finset.mem_filter.mp hc).1
    have hcN : c ≤ N := (Finset.mem_Icc.mp (hA_sub hcA)).2
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgp.one_le, by omega⟩, hgp⟩
    · intro hgQ
      exact c2_prime_not_mem_of_composite_mem A hA_mono hcA hgp hlt1 hlt2 (Finset.mem_filter.mp hgQ).1
  have hC_le : C.card ≤ (P \ Q).card := by
    calc C.card = (C.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (P \ Q).card := Finset.card_le_card hg_img_sub
  have hP_card : Q.card + (P \ Q).card = P.card := by
    rw [Finset.card_sdiff_of_subset hQ_sub]
    have hle : Q.card ≤ P.card := Finset.card_le_card hQ_sub
    omega
  omega

lemma c2_hall_of_interval_prime_bound (C : Finset ℕ)
    (hC_comp : ∀ c ∈ C, ¬ c.Prime)
    (h_int : ∀ a ∈ C, ∀ b ∈ C, a ≤ b →
      (C.filter (fun c => a ≤ c ∧ c ≤ b)).card ≤ ((Finset.Ioo a.totient b).filter Nat.Prime).card) :
    ∀ S ⊆ C, S.card ≤ (S.biUnion (fun c => (Finset.Ioo c.totient c).filter Nat.Prime)).card := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    intro hSC
    by_cases hSne : S.Nonempty
    · by_cases hsplit : ∃ x ∈ S, (S.filter (fun y => x < y)).Nonempty ∧
          ∀ y ∈ S, x < y → x < y.totient
      · rcases hsplit with ⟨x, hxS, hS2ne, hgap⟩
        set S1 := S.filter (fun y => y ≤ x)
        set S2 := S.filter (fun y => x < y)
        have hdisjS : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          simp only [S1, S2, Finset.mem_filter] at hy1 hy2
          omega
        have hunionS : S1 ∪ S2 = S := by
          ext y
          simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
          · intro hy
            by_cases hle : y ≤ x
            · exact Or.inl ⟨hy, hle⟩
            · exact Or.inr ⟨hy, by omega⟩
        have hS1ne : S1.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxS, le_rfl⟩⟩
        have hcardS : S1.card + S2.card = k := by
          rw [← Finset.card_union_of_disjoint hdisjS, hunionS, hn]
        have hS1_lt : S1.card < k := by
          have := Finset.card_pos.mpr hS2ne
          omega
        have hS2_lt : S2.card < k := by
          have := Finset.card_pos.mpr hS1ne
          omega
        have hS1C : S1 ⊆ C := fun y hy => hSC (Finset.mem_filter.mp hy).1
        have hS2C : S2 ⊆ C := fun y hy => hSC (Finset.mem_filter.mp hy).1
        have h1 := ih S1.card hS1_lt S1 rfl hS1C
        have h2 := ih S2.card hS2_lt S2 rfl hS2C
        have hdisjP : Disjoint
            (S1.biUnion (fun c => (Finset.Ioo c.totient c).filter Nat.Prime))
            (S2.biUnion (fun c => (Finset.Ioo c.totient c).filter Nat.Prime)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_biUnion.mp hp1 with ⟨u, hu1, hpu⟩
          rcases Finset.mem_biUnion.mp hp2 with ⟨v, hv2, hpv⟩
          simp only [S1, S2, Finset.mem_filter, Finset.mem_Ioo] at hu1 hv2 hpu hpv
          have hxv : x < v.totient := hgap v hv2.1 hv2.2
          omega
        have hunionP :
            S.biUnion (fun c => (Finset.Ioo c.totient c).filter Nat.Prime) =
            S1.biUnion (fun c => (Finset.Ioo c.totient c).filter Nat.Prime) ∪
            S2.biUnion (fun c => (Finset.Ioo c.totient c).filter Nat.Prime) := by
          rw [← hunionS, Finset.union_biUnion]
        rw [hunionP, Finset.card_union_of_disjoint hdisjP]
        omega
      · set a := S.min' hSne
        set b := S.max' hSne
        have haS : a ∈ S := Finset.min'_mem S hSne
        have hbS : b ∈ S := Finset.max'_mem S hSne
        have hab : a ≤ b := Finset.min'_le S b hbS
        have hS_sub_int : S ⊆ C.filter (fun c => a ≤ c ∧ c ≤ b) := by
          intro c hc
          exact Finset.mem_filter.mpr ⟨hSC hc, Finset.min'_le S c hc, Finset.le_max' S c hc⟩
        have hint_sub : (Finset.Ioo a.totient b).filter Nat.Prime ⊆
            S.biUnion (fun c => (Finset.Ioo c.totient c).filter Nat.Prime) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
          rcases hp with ⟨⟨hap, hpb⟩, hpPrime⟩
          set T := S.filter (fun c => c.totient < p)
          have hTne : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haS, hap⟩⟩
          set x := T.max' hTne
          have hxT : x ∈ T := Finset.max'_mem T hTne
          have hxS : x ∈ S := (Finset.mem_filter.mp hxT).1
          have hx_tot : x.totient < p := (Finset.mem_filter.mp hxT).2
          have hpx : p < x := by
            by_cases hgt_ne : (S.filter (fun y => x < y)).Nonempty
            · have h_exists : ∃ y ∈ S, x < y ∧ y.totient ≤ x := by
                by_contra hno
                exact hsplit ⟨x, hxS, hgt_ne, fun y hy hxy => by
                  by_contra hle
                  exact hno ⟨y, hy, hxy, by omega⟩⟩
              rcases h_exists with ⟨y, hyS, hxy, hytot⟩
              have hpy : p ≤ y.totient := by
                by_contra hlt
                have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hyS, by omega⟩
                have hyx : y ≤ x := Finset.le_max' T y hyT
                omega
              have hne : p ≠ x := by
                intro heq
                exact hC_comp x (hSC hxS) (heq ▸ hpPrime)
              omega
            · have hbx : b ≤ x := by
                by_contra hxb
                exact hgt_ne ⟨b, Finset.mem_filter.mpr ⟨hbS, by omega⟩⟩
              omega
          exact Finset.mem_biUnion.mpr ⟨x, hxS,
            Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hx_tot, hpx⟩, hpPrime⟩⟩
        rw [← hn]
        calc S.card ≤ (C.filter (fun c => a ≤ c ∧ c ≤ b)).card := Finset.card_le_card hS_sub_int
          _ ≤ ((Finset.Ioo a.totient b).filter Nat.Prime).card := h_int a (hSC haS) b (hSC hbS) hab
          _ ≤ (S.biUnion (fun c => (Finset.Ioo c.totient c).filter Nat.Prime)).card :=
              Finset.card_le_card hint_sub
    · rw [← hn, Finset.not_nonempty_iff_eq_empty.mp hSne]
      simp

lemma c2_two_mul_card_sub_one_le_totient_diff (S : Finset ℕ)
    (hS3 : ∀ x ∈ S, 3 ≤ x) (hS_mono : StrictMonoOn Nat.totient (S : Set ℕ))
    (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    2 * ((S.filter (fun c => a ≤ c ∧ c ≤ b)).card - 1) ≤ b.totient - a.totient := by
  set I := S.filter (fun c => a ≤ c ∧ c ≤ b)
  have hI_img : I.image (fun c => (c.totient - a.totient) / 2) ⊆
      Finset.range ((b.totient - a.totient) / 2 + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    simp only [I, Finset.mem_filter] at hc
    rw [Finset.mem_range]
    have hcb : c.totient ≤ b.totient := by
      rcases lt_or_eq_of_le hc.2.2 with hlt | rfl
      · exact le_of_lt (hS_mono hc.1 hb hlt)
      · exact le_rfl
    have hsub : c.totient - a.totient ≤ b.totient - a.totient :=
      Nat.sub_le_sub_right hcb a.totient
    have hdiv : (c.totient - a.totient) / 2 ≤ (b.totient - a.totient) / 2 :=
      Nat.div_le_div_right hsub
    omega
  have hI_inj : Set.InjOn (fun c => (c.totient - a.totient) / 2) (I : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    simp only [Finset.mem_coe, I, Finset.mem_filter] at hx hy
    have hevx : Even x.totient := Nat.totient_even (hS3 x hx.1)
    have hevy : Even y.totient := Nat.totient_even (hS3 y hy.1)
    have heva : Even a.totient := Nat.totient_even (hS3 a ha)
    have hax : a.totient ≤ x.totient := by
      rcases lt_or_eq_of_le hx.2.1 with hlt | rfl
      · exact le_of_lt (hS_mono ha hx.1 hlt)
      · exact le_rfl
    have hay : a.totient ≤ y.totient := by
      rcases lt_or_eq_of_le hy.2.1 with hlt | rfl
      · exact le_of_lt (hS_mono ha hy.1 hlt)
      · exact le_rfl
    rcases hevx with ⟨kx, hkx⟩
    rcases hevy with ⟨ky, hky⟩
    rcases heva with ⟨ka, hka⟩
    have htot_eq : x.totient = y.totient := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hS_mono hx.1 hy.1 hlt
      omega
    · have := hS_mono hy.1 hx.1 hgt
      omega
  have hcard : I.card ≤ (b.totient - a.totient) / 2 + 1 := by
    calc I.card = (I.image (fun c => (c.totient - a.totient) / 2)).card :=
          (Finset.card_image_of_injOn hI_inj).symm
      _ ≤ (Finset.range ((b.totient - a.totient) / 2 + 1)).card := Finset.card_le_card hI_img
      _ = (b.totient - a.totient) / 2 + 1 := Finset.card_range _
  omega

lemma c3_exists_prime_in_totient_Ioo_of_sqrt_gap (c : ℕ) (hc : 2 ≤ c) (hcomp : ¬ c.Prime)
    (hgap : ∃ p : ℕ, p.Prime ∧ c - Nat.sqrt c < p ∧ p < c) :
    ∃ p : ℕ, p.Prime ∧ c.totient < p ∧ p < c := by
  rcases hgap with ⟨p, hp, h1, h2⟩
  have hdrop := c1_totient_add_sqrt_le c hc hcomp
  exact ⟨p, hp, by omega, h2⟩

lemma c3_oppermann_all_prime_squares_of_target
    (htarget : Erdos49PrimesMaximalTarget) :
    ∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  intro q hq
  have hq2 : 2 ≤ q := hq.two_le
  exact c1_oppermann_prime_of_f_eq_primeCounting q hq (htarget (q ^ 2) (by nlinarith))

lemma c3_exists_composite_injection_of_interval_prime_bound (C : Finset ℕ)
    (hC_comp : ∀ c ∈ C, ¬ c.Prime)
    (h_int : ∀ a ∈ C, ∀ b ∈ C, a ≤ b →
      (C.filter (fun c => a ≤ c ∧ c ≤ b)).card ≤ ((Finset.Ioo a.totient b).filter Nat.Prime).card) :
    ∃ g : ℕ → ℕ, Set.InjOn g (C : Set ℕ) ∧
      ∀ c ∈ C, (g c).Prime ∧ c.totient < g c ∧ g c < c := by
  have hhall : ∀ S : Finset C,
      S.card ≤ (S.biUnion (fun c : C => (Finset.Ioo (c : ℕ).totient (c : ℕ)).filter Nat.Prime)).card := by
    intro S
    set S' : Finset ℕ := S.image (fun c : C => (c : ℕ))
    have hS'C : S' ⊆ C := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
      exact c.2
    have hcardS : S'.card = S.card := by
      exact Finset.card_image_of_injective S Subtype.val_injective
    have hbiU :
        S.biUnion (fun c : C => (Finset.Ioo (c : ℕ).totient (c : ℕ)).filter Nat.Prime) =
        S'.biUnion (fun c => (Finset.Ioo c.totient c).filter Nat.Prime) := by
      ext p
      simp only [S', Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨c, hcS, hpc⟩
        exact ⟨(c : ℕ), ⟨c, hcS, rfl⟩, hpc⟩
      · rintro ⟨x, ⟨c, hcS, rfl⟩, hpx⟩
        exact ⟨c, hcS, hpx⟩
    rw [← hcardS, hbiU]
    exact c2_hall_of_interval_prime_bound C hC_comp h_int S' hS'C
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun c : C => (Finset.Ioo (c : ℕ).totient (c : ℕ)).filter Nat.Prime)).mp hhall with
    ⟨f, hf_inj, hf_mem⟩
  classical
  refine ⟨fun c => if hc : c ∈ C then f ⟨c, hc⟩ else 0, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [hx, hy, dite_true] at hxy
    exact congrArg Subtype.val (hf_inj hxy)
  · intro c hc
    simp only [hc, dite_true]
    have hm := hf_mem ⟨c, hc⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    exact ⟨hm.2, hm.1.1, hm.1.2⟩

lemma c3_target_of_interval_prime_bound
    (h_int : ∀ (N : ℕ), 2 ≤ N → ∀ A ⊆ Finset.Icc 2 N,
      StrictMonoOn Nat.totient (A : Set ℕ) →
      ∀ a ∈ A.filter (fun n => ¬ n.Prime), ∀ b ∈ A.filter (fun n => ¬ n.Prime), a ≤ b →
        ((A.filter (fun n => ¬ n.Prime)).filter (fun c => a ≤ c ∧ c ≤ b)).card ≤
          ((Finset.Ioo a.totient b).filter Nat.Prime).card) :
    Erdos49PrimesMaximalTarget := by
  refine c1_target_of_card_le_primeCounting ?_
  intro N hN A hA_sub hA_mono
  rcases c1_exists_subset_Icc_two N hN A hA_sub hA_mono with ⟨B, hB_sub, hB_mono, hB_card⟩
  rw [← hB_card]
  set C := B.filter (fun n => ¬ n.Prime)
  have hC_comp : ∀ c ∈ C, ¬ c.Prime := fun c hc => (Finset.mem_filter.mp hc).2
  rcases c3_exists_composite_injection_of_interval_prime_bound C hC_comp
      (h_int N hN B hB_sub hB_mono) with ⟨g, hg_inj, hg_mem⟩
  exact c2_card_le_primeCounting_of_composite_injection N B hB_sub hB_mono g hg_inj hg_mem

lemma c4_target_of_composite_chain_bound
    (h_chain : ∀ C : Finset ℕ, ∀ hne : C.Nonempty,
      (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime) →
      StrictMonoOn Nat.totient (C : Set ℕ) →
      C.card ≤ ((Finset.Ioo (C.min' hne).totient (C.max' hne)).filter Nat.Prime).card) :
    Erdos49PrimesMaximalTarget := by
  refine c3_target_of_interval_prime_bound ?_
  intro N _hN A hA_sub hA_mono a ha b hb hab
  set C := A.filter (fun n => ¬ n.Prime)
  set I := C.filter (fun c => a ≤ c ∧ c ≤ b)
  have haI : a ∈ I := Finset.mem_filter.mpr ⟨ha, le_rfl, hab⟩
  have hbI : b ∈ I := Finset.mem_filter.mpr ⟨hb, hab, le_rfl⟩
  have hIne : I.Nonempty := ⟨a, haI⟩
  have hmin : I.min' hIne = a :=
    le_antisymm (Finset.min'_le I a haI) (Finset.mem_filter.mp (Finset.min'_mem I hIne)).2.1
  have hmax : I.max' hIne = b :=
    le_antisymm (Finset.mem_filter.mp (Finset.max'_mem I hIne)).2.2 (Finset.le_max' I b hbI)
  have hI_comp : ∀ c ∈ I, 4 ≤ c ∧ ¬ c.Prime := by
    intro c hc
    have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
    have hcA : c ∈ A := (Finset.mem_filter.mp hcC).1
    have hcnp : ¬ c.Prime := (Finset.mem_filter.mp hcC).2
    have hc2 : 2 ≤ c := (Finset.mem_Icc.mp (hA_sub hcA)).1
    have hcne2 : c ≠ 2 := fun h => hcnp (h ▸ Nat.prime_two)
    have hcne3 : c ≠ 3 := fun h => hcnp (h ▸ Nat.prime_three)
    exact ⟨by omega, hcnp⟩
  have hI_mono : StrictMonoOn Nat.totient (I : Set ℕ) := by
    intro x hx y hy hxy
    have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hyA : y ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    exact hA_mono hxA hyA hxy
  have hbound := h_chain I hIne hI_comp hI_mono
  rw [hmin, hmax] at hbound
  exact hbound

lemma c4_totient_add_div_le_of_prime_dvd {n p : ℕ} (hp : p.Prime) (hpdvd : p ∣ n) :
    n.totient + n / p ≤ n := by
  set m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpdvd
  have h_img_sub : (Finset.range m).image (fun k => p * k) ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    rw [← hpm]
    exact Nat.mul_lt_mul_of_pos_left hk hp.pos
  have h_disj : Disjoint ((Finset.range n).filter n.Coprime)
      ((Finset.range m).image (fun k => p * k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1
    rcases Finset.mem_image.mp hx2 with ⟨k, _, rfl⟩
    have h1 : p ∣ Nat.gcd n (p * k) := Nat.dvd_gcd hpdvd (dvd_mul_right p k)
    rw [hx1.2.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have h_union_sub :
      ((Finset.range n).filter n.Coprime) ∪ ((Finset.range m).image (fun k => p * k)) ⊆
      Finset.range n := Finset.union_subset (Finset.filter_subset _ _) h_img_sub
  have h_card_img : ((Finset.range m).image (fun k => p * k)).card = m := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero), Finset.card_range]
  have h_card := Finset.card_le_card h_union_sub
  rw [Finset.card_union_of_disjoint h_disj, h_card_img, Finset.card_range] at h_card
  simpa [Nat.totient_eq_card_coprime] using h_card

lemma c4_two_mul_totient_le_of_even {n : ℕ} (heven : 2 ∣ n) :
    2 * n.totient ≤ n := by
  have h := c4_totient_add_div_le_of_prime_dvd Nat.prime_two heven
  omega

lemma c4_composite_rough_bound {a b c : ℕ} (hc : 2 ≤ c) (hcomp : ¬ c.Prime)
    (hlo : a.totient ≤ c.totient) (hhi : c ≤ b) :
    c ≤ (b - a.totient) * c.minFac := by
  have hdrop := c1_totient_add_div_minFac_le c hc hcomp
  have hdiv_le : c / c.minFac ≤ b - a.totient := by omega
  have hmul := Nat.mul_le_mul_right c.minFac hdiv_le
  rw [Nat.div_mul_cancel (Nat.minFac_dvd c)] at hmul
  exact hmul

lemma c4_composite_not_dvd_of_small_gap {a b c q : ℕ} (hc : 2 ≤ c) (hcomp : ¬ c.Prime)
    (hlo : a.totient ≤ c.totient) (hhi : c ≤ b) (hq : q.Prime)
    (hgap : (b - a.totient) * q < c) :
    ¬ (q ∣ c) := by
  intro hqdvd
  have hmin_le : c.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqdvd
  have hrough := c4_composite_rough_bound hc hcomp hlo hhi
  have hle : (b - a.totient) * c.minFac ≤ (b - a.totient) * q :=
    Nat.mul_le_mul_left _ hmin_le
  omega

lemma c4_exists_prime_in_totient_Ioo_of_two_mul_totient_le {c : ℕ}
    (hc : 4 ≤ c) (hcomp : ¬ c.Prime) (h2 : 2 * c.totient ≤ c) :
    ∃ p : ℕ, p.Prime ∧ c.totient < p ∧ p < c := by
  set m := c / 2
  have hm_ne : m ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul m hm_ne with ⟨p, hp, hmp, hp2m⟩
  have hpc : p < c := by
    have hp_le : p ≤ c := by omega
    rcases lt_or_eq_of_le hp_le with hlt | rfl
    · exact hlt
    · exact (hcomp hp).elim
  exact ⟨p, hp, by omega, hpc⟩

lemma c4_exists_prime_in_totient_Ioo_of_even {c : ℕ}
    (hc : 4 ≤ c) (hcomp : ¬ c.Prime) (heven : 2 ∣ c) :
    ∃ p : ℕ, p.Prime ∧ c.totient < p ∧ p < c :=
  c4_exists_prime_in_totient_Ioo_of_two_mul_totient_le hc hcomp
    (c4_two_mul_totient_le_of_even heven)

lemma c4_card_le_card_image_totient_composites (C : Finset ℕ) (hne : C.Nonempty)
    (hC_comp : ∀ c ∈ C, ¬ c.Prime) (hC_mono : StrictMonoOn Nat.totient (C : Set ℕ)) :
    C.card ≤ (((Finset.Icc (C.min' hne) (C.max' hne)).filter
      (fun c => ¬ c.Prime ∧ (C.min' hne).totient ≤ c.totient ∧
        c.totient ≤ (C.max' hne).totient)).image Nat.totient).card := by
  have hinj : Set.InjOn Nat.totient (C : Set ℕ) := hC_mono.injOn
  have hsub : C.image Nat.totient ⊆
      ((Finset.Icc (C.min' hne) (C.max' hne)).filter
        (fun c => ¬ c.Prime ∧ (C.min' hne).totient ≤ c.totient ∧
          c.totient ≤ (C.max' hne).totient)).image Nat.totient := by
    refine Finset.image_subset_image ?_
    intro c hc
    have hmin_le : C.min' hne ≤ c := Finset.min'_le C c hc
    have hle_max : c ≤ C.max' hne := Finset.le_max' C c hc
    have htot_lo : (C.min' hne).totient ≤ c.totient := by
      rcases lt_or_eq_of_le hmin_le with hlt | heq
      · exact le_of_lt (hC_mono (Finset.min'_mem C hne) hc hlt)
      · rw [heq]
    have htot_hi : c.totient ≤ (C.max' hne).totient := by
      rcases lt_or_eq_of_le hle_max with hlt | heq
      · exact le_of_lt (hC_mono hc (Finset.max'_mem C hne) hlt)
      · rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmin_le, hle_max⟩,
      hC_comp c hc, htot_lo, htot_hi⟩
  calc C.card = (C.image Nat.totient).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma c5_f_mono : Monotone Erdos49.f := by
  intro M N hMN
  unfold Erdos49.f
  refine csSup_le ?_ ?_
  · exact ⟨M.primeCounting, (Finset.Icc 1 M).filter Nat.Prime, Finset.filter_subset _ _,
      c1_strictMonoOn_totient_primes M, (c1_primeCounting_eq_card_filter M).symm⟩
  · rintro k ⟨A, hA_sub, hA_mono, rfl⟩
    refine le_csSup (c1_bddAbove_f_set N) ?_
    refine ⟨A, Finset.Subset.trans hA_sub (Finset.Icc_subset_Icc_right hMN), hA_mono, rfl⟩

lemma c5_card_le_of_rank_fn (N K : ℕ) (r : ℕ → ℕ)
    (hr_mono : ∀ x ∈ Finset.Icc 1 N, ∀ y ∈ Finset.Icc 1 N,
      x < y → x.totient < y.totient → r x < r y)
    (hr_lt : ∀ x ∈ Finset.Icc 1 N, r x < K)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 N)
    (hA_mono : StrictMonoOn Nat.totient (A : Set ℕ)) :
    A.card ≤ K := by
  have hr_inj : Set.InjOn r (A : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hr_mono x (hA_sub hx) y (hA_sub hy) hlt (hA_mono hx hy hlt)
      omega
    · have := hr_mono y (hA_sub hy) x (hA_sub hx) hgt (hA_mono hy hx hgt)
      omega
  have hr_img : A.image r ⊆ Finset.range K := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (hr_lt x (hA_sub hx))
  calc A.card = (A.image r).card := (Finset.card_image_of_injOn hr_inj).symm
    _ ≤ (Finset.range K).card := Finset.card_le_card hr_img
    _ = K := Finset.card_range K

lemma c5_f_eq_primeCounting_of_rank_fn (N : ℕ) (r : ℕ → ℕ)
    (hr_mono : ∀ x ∈ Finset.Icc 1 N, ∀ y ∈ Finset.Icc 1 N,
      x < y → x.totient < y.totient → r x < r y)
    (hr_lt : ∀ x ∈ Finset.Icc 1 N, r x < N.primeCounting) :
    Erdos49.f N = N.primeCounting := by
  refine le_antisymm ?_ (c1_primeCounting_le_f N)
  unfold Erdos49.f
  refine csSup_le ?_ ?_
  · exact ⟨N.primeCounting, (Finset.Icc 1 N).filter Nat.Prime, Finset.filter_subset _ _,
      c1_strictMonoOn_totient_primes N, (c1_primeCounting_eq_card_filter N).symm⟩
  · rintro k ⟨A, hA_sub, hA_mono, rfl⟩
    exact c5_card_le_of_rank_fn N N.primeCounting r hr_mono hr_lt A hA_sub hA_mono

lemma c5_f_two : Erdos49.f 2 = (2 : ℕ).primeCounting := by
  refine c5_f_eq_primeCounting_of_rank_fn 2 (fun _ => 0) ?_ ?_
  · intro x hx y hy hxy htot
    simp only [Finset.mem_Icc] at hx hy
    have hx1 : x = 1 := by omega
    have hy2 : y = 2 := by omega
    subst hx1; subst hy2
    simp at htot
  · intro x _
    decide

lemma c5_f_three : Erdos49.f 3 = (3 : ℕ).primeCounting := by
  refine c5_f_eq_primeCounting_of_rank_fn 3 (fun n => if n ≤ 2 then 0 else 1) ?_ ?_
  · intro x hx y hy hxy htot
    simp only [Finset.mem_Icc] at hx hy
    have hcases : (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at htot
    · decide
    · decide
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    have hpi : (3 : ℕ).primeCounting = 2 := by decide
    rw [hpi]
    split_ifs <;> omega

lemma c5_totient_lt_prev_prime_of_target
    (htarget : Erdos49PrimesMaximalTarget)
    {c p : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime) (hp : p.Prime) (hpc : p < c)
    (hno_prime : ∀ q : ℕ, q.Prime → p < q → c ≤ q) :
    c.totient < p := by
  rcases c2_exists_prime_between_totient_and_self c hc hcomp (htarget c (by omega)) with
    ⟨q, hq, hcq, hqc⟩
  have hqp : q ≤ p := by
    by_contra hgt
    have := hno_prime q hq (by omega)
    omega
  omega

lemma c5_prime_pow_prime_gap_of_target
    (htarget : Erdos49PrimesMaximalTarget)
    {q k : ℕ} (hq : q.Prime) (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ q ^ k - q ^ (k - 1) < p ∧ p < q ^ k := by
  have hq2 : 2 ≤ q := hq.two_le
  have hpow4 : 4 ≤ q ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
      _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk
  have hcomp : ¬ (q ^ k).Prime := by
    intro hp
    have hdvd : q ∣ q ^ k := dvd_pow_self q (by omega)
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · omega
    · have hlt : q < q ^ k := by
        calc q = q ^ 1 := (pow_one q).symm
          _ < q ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
  have htot : (q ^ k).totient = q ^ k - q ^ (k - 1) := by
    rw [Nat.totient_prime_pow hq (by omega), Nat.mul_sub_left_distrib, mul_one,
      ← pow_succ, Nat.sub_add_cancel (by omega)]
  rcases c2_exists_prime_between_totient_and_self (q ^ k) hpow4 hcomp
      (htarget (q ^ k) (by omega)) with ⟨p, hp, hlt1, hlt2⟩
  rw [htot] at hlt1
  exact ⟨p, hp, hlt1, hlt2⟩

lemma c5_semiprime_prime_gap_of_target
    (htarget : Erdos49PrimesMaximalTarget)
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r) :
    ∃ p : ℕ, p.Prime ∧ (q - 1) * (r - 1) < p ∧ p < q * r := by
  have hq2 : 2 ≤ q := hq.two_le
  have hr3 : 3 ≤ r := by omega
  have hN4 : 4 ≤ q * r := by nlinarith
  have hcomp : ¬ (q * r).Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd q (dvd_mul_right q r) with h1 | hself
    · omega
    · nlinarith
  have hcop : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (by omega)
  have htot : (q * r).totient = (q - 1) * (r - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hq, Nat.totient_prime hr]
  rcases c2_exists_prime_between_totient_and_self (q * r) hN4 hcomp
      (htarget (q * r) (by omega)) with ⟨p, hp, hlt1, hlt2⟩
  rw [htot] at hlt1
  exact ⟨p, hp, hlt1, hlt2⟩

lemma c5_f_le_card_image_totient (N : ℕ) :
    Erdos49.f N ≤ ((Finset.Icc 1 N).image Nat.totient).card := by
  unfold Erdos49.f
  refine csSup_le ?_ ?_
  · exact ⟨N.primeCounting, (Finset.Icc 1 N).filter Nat.Prime, Finset.filter_subset _ _,
      c1_strictMonoOn_totient_primes N, (c1_primeCounting_eq_card_filter N).symm⟩
  · rintro k ⟨A, hA_sub, hA_mono, rfl⟩
    calc A.card = (A.image Nat.totient).card := (Finset.card_image_of_injOn hA_mono.injOn).symm
      _ ≤ ((Finset.Icc 1 N).image Nat.totient).card :=
          Finset.card_le_card (Finset.image_subset_image hA_sub)

lemma c6_exists_dense_composite_chain_of_minimal_counterexample
    (N : ℕ) (_hN : 4 ≤ N) (hN_comp : ¬ N.Prime)
    (hmin : ∀ M : ℕ, 2 ≤ M → M < N → Erdos49.f M = M.primeCounting)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 2 N) (hNA : N ∈ A)
    (hA_mono : StrictMonoOn Nat.totient (A : Set ℕ)) (hgt : N.primeCounting < A.card) :
    ∃ (C : Finset ℕ) (hne : C.Nonempty),
      C ⊆ A ∧
      (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime) ∧
      StrictMonoOn Nat.totient (C : Set ℕ) ∧
      C.max' hne = N ∧
      ((Finset.Ioo (C.min' hne).totient N).filter Nat.Prime).card < C.card := by
  set S := A.filter (fun a => ∀ x ∈ A, a ≤ x → ¬ x.Prime)
  have hNS : N ∈ S := by
    refine Finset.mem_filter.mpr ⟨hNA, fun x hx hNx => ?_⟩
    have hxN : x ≤ N := (Finset.mem_Icc.mp (hA_sub hx)).2
    have hxEq : x = N := by omega
    rw [hxEq]
    exact hN_comp
  have hSne : S.Nonempty := ⟨N, hNS⟩
  set a := S.min' hSne
  have haS : a ∈ S := Finset.min'_mem S hSne
  have haA : a ∈ A := (Finset.mem_filter.mp haS).1
  have ha_tail : ∀ x ∈ A, a ≤ x → ¬ x.Prime := (Finset.mem_filter.mp haS).2
  have ha_not_prime : ¬ a.Prime := ha_tail a haA le_rfl
  have ha_Icc := Finset.mem_Icc.mp (hA_sub haA)
  have ha4 : 4 ≤ a := by
    have hne2 : a ≠ 2 := fun h => ha_not_prime (h ▸ Nat.prime_two)
    have hne3 : a ≠ 3 := fun h => ha_not_prime (h ▸ Nat.prime_three)
    omega
  have ha_tot_ge2 : 2 ≤ a.totient := by
    have hev : Even a.totient := Nat.totient_even (by omega)
    have hpos : 0 < a.totient := Nat.totient_pos.mpr (by omega)
    rcases hev with ⟨k, hk⟩
    omega
  have ha_tot_lt_a : a.totient < a := Nat.totient_lt a (by omega)
  have ha_tot_lt_N : a.totient < N := by omega
  have hgap_empty : ∀ x ∈ A, ¬ (a.totient < x ∧ x < a) := by
    intro x hxA ⟨h1, h2⟩
    have hxS : x ∈ S := by
      refine Finset.mem_filter.mpr ⟨hxA, fun y hyA hxy => ?_⟩
      by_cases hay : a ≤ y
      · exact ha_tail y hyA hay
      · intro hyP
        have hlt := hA_mono hyA haA (by omega)
        rw [Nat.totient_prime hyP] at hlt
        have hy1 : 1 ≤ y := hyP.one_le
        omega
    have hax : a ≤ x := Finset.min'_le S x hxS
    omega
  set A_lo := A.filter (fun x => x ≤ a.totient)
  set C := A.filter (fun x => a ≤ x)
  have hdisj : Disjoint A_lo C := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A_lo, C, Finset.mem_filter] at hx1 hx2
    omega
  have hunion : A_lo ∪ C = A := by
    ext x
    simp only [A_lo, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hle : x ≤ a.totient
      · exact Or.inl ⟨hx, hle⟩
      · have hax : a ≤ x := by
          by_contra hlt
          exact hgap_empty x hx ⟨by omega, by omega⟩
        exact Or.inr ⟨hx, hax⟩
  have hcardA : A.card = A_lo.card + C.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hAlo_sub : A_lo ⊆ Finset.Icc 1 a.totient := by
    intro x hx
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
    have hxle : x ≤ a.totient := (Finset.mem_filter.mp hx).2
    have hx2 : 2 ≤ x := (Finset.mem_Icc.mp (hA_sub hxA)).1
    exact Finset.mem_Icc.mpr ⟨by omega, hxle⟩
  have hAlo_mono : StrictMonoOn Nat.totient (A_lo : Set ℕ) :=
    hA_mono.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hAlo_le : A_lo.card ≤ a.totient.primeCounting := by
    rw [← hmin a.totient ha_tot_ge2 ha_tot_lt_N]
    unfold Erdos49.f
    exact le_csSup (c1_bddAbove_f_set a.totient) ⟨A_lo, hAlo_sub, hAlo_mono, rfl⟩
  have hpi_split :
      N.primeCounting = a.totient.primeCounting + ((Finset.Ioo a.totient N).filter Nat.Prime).card := by
    rw [c1_primeCounting_eq_card_filter, c1_primeCounting_eq_card_filter]
    have hdisjP : Disjoint ((Finset.Icc 1 a.totient).filter Nat.Prime)
        ((Finset.Ioo a.totient N).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hp1 hp2
      omega
    have hunionP :
        ((Finset.Icc 1 a.totient).filter Nat.Prime) ∪ ((Finset.Ioo a.totient N).filter Nat.Prime) =
        (Finset.Icc 1 N).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
      constructor
      · rintro (⟨⟨hp1, hp2⟩, hp⟩ | ⟨⟨hp1, hp2⟩, hp⟩)
        · exact ⟨⟨hp1, by omega⟩, hp⟩
        · exact ⟨⟨hp.one_le, by omega⟩, hp⟩
      · rintro ⟨⟨hp1, hp2⟩, hp⟩
        have hpneN : p ≠ N := fun h => hN_comp (h ▸ hp)
        by_cases hle : p ≤ a.totient
        · exact Or.inl ⟨⟨hp1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    rw [← hunionP, Finset.card_union_of_disjoint hdisjP]
  have haC : a ∈ C := Finset.mem_filter.mpr ⟨haA, le_rfl⟩
  have hNC : N ∈ C := Finset.mem_filter.mpr ⟨hNA, ha_Icc.2⟩
  have hCne : C.Nonempty := ⟨a, haC⟩
  have hCmin : C.min' hCne = a :=
    le_antisymm (Finset.min'_le C a haC) (Finset.mem_filter.mp (Finset.min'_mem C hCne)).2
  have hCmax : C.max' hCne = N :=
    le_antisymm (Finset.mem_Icc.mp (hA_sub (Finset.mem_filter.mp (Finset.max'_mem C hCne)).1)).2
      (Finset.le_max' C N hNC)
  refine ⟨C, hCne, Finset.filter_subset _ _, ?_,
    hA_mono.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)), hCmax, ?_⟩
  · intro c hc
    have hcA : c ∈ A := (Finset.mem_filter.mp hc).1
    have hac : a ≤ c := (Finset.mem_filter.mp hc).2
    exact ⟨by omega, ha_tail c hcA hac⟩
  · rw [hCmin]
    omega

lemma c6_primeCounting_mono : Monotone Nat.primeCounting := by
  intro m n hmn
  rw [c1_primeCounting_eq_card_filter, c1_primeCounting_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))

lemma c6_target_iff_exists_global_rank :
    (Erdos49PrimesMaximalTarget) ↔
    ∃ r : ℕ → ℕ, r 1 = 0 ∧
      (∀ x y : ℕ, 1 ≤ x → x < y → x.totient < y.totient → r x < r y) ∧
      (∀ n : ℕ, 2 ≤ n → r n < n.primeCounting) := by
  constructor
  · intro htarget
    let S : ℕ → Set ℕ := fun n =>
      {k : ℕ | ∃ A ⊆ Finset.Icc 1 n, n ∈ A ∧ StrictMonoOn Nat.totient (A : Set ℕ) ∧ A.card = k}
    have hS_bdd : ∀ n : ℕ, BddAbove (S n) := by
      intro n
      refine ⟨n, ?_⟩
      rintro k ⟨A, hA_sub, _, _, rfl⟩
      calc A.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hA_sub
        _ = n := by simp
    have hS_one_mem : ∀ n : ℕ, 1 ≤ n → 1 ∈ S n := by
      intro n hn
      refine ⟨{n}, ?_, Finset.mem_singleton_self n, ?_, Finset.card_singleton n⟩
      · intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
        omega
    refine ⟨fun n => sSup (S n) - 1, ?_, ?_, ?_⟩
    · dsimp only
      have hle : sSup (S 1) ≤ 1 := by
        refine csSup_le ⟨1, hS_one_mem 1 le_rfl⟩ ?_
        rintro k ⟨A, hA_sub, _, _, rfl⟩
        calc A.card ≤ (Finset.Icc 1 1).card := Finset.card_le_card hA_sub
          _ = 1 := by simp
      have hge : 1 ≤ sSup (S 1) := le_csSup (hS_bdd 1) (hS_one_mem 1 le_rfl)
      omega
    · intro x y hx hxy htot
      dsimp only
      have hne : (S x).Nonempty := ⟨1, hS_one_mem x hx⟩
      have hmem : sSup (S x) ∈ S x := Nat.sSup_mem hne (hS_bdd x)
      rcases hmem with ⟨A, hA_sub, hxA, hA_mono, hA_card⟩
      have hy_not_A : y ∉ A := by
        intro hyA
        have hyx : y ≤ x := (Finset.mem_Icc.mp (hA_sub hyA)).2
        omega
      have hsub : insert y A ⊆ Finset.Icc 1 y := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzA
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · have hzIcc := Finset.mem_Icc.mp (hA_sub hzA)
          exact Finset.mem_Icc.mpr ⟨hzIcc.1, by omega⟩
      have hmono : StrictMonoOn Nat.totient ((insert y A : Finset ℕ) : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | haA
        · rcases hb with rfl | hbA
          · omega
          · have hbx : b ≤ x := (Finset.mem_Icc.mp (hA_sub hbA)).2
            omega
        · rcases hb with rfl | hbA
          · have hax : a ≤ x := (Finset.mem_Icc.mp (hA_sub haA)).2
            rcases lt_or_eq_of_le hax with hlt | rfl
            · exact lt_trans (hA_mono haA hxA hlt) htot
            · exact htot
          · exact hA_mono haA hbA hab
      have hcard : (insert y A).card = sSup (S x) + 1 := by
        rw [Finset.card_insert_of_notMem hy_not_A, hA_card]
      have hle_y : sSup (S x) + 1 ≤ sSup (S y) :=
        le_csSup (hS_bdd y) ⟨insert y A, hsub, Finset.mem_insert_self y A, hmono, hcard⟩
      have hge_x : 1 ≤ sSup (S x) := le_csSup (hS_bdd x) (hS_one_mem x hx)
      omega
    · intro n hn
      dsimp only
      have hle : sSup (S n) ≤ n.primeCounting := by
        rw [← htarget n hn]
        refine csSup_le ⟨1, hS_one_mem n (by omega)⟩ ?_
        rintro k ⟨A, hA_sub, _, hA_mono, rfl⟩
        unfold Erdos49.f
        exact le_csSup (c1_bddAbove_f_set n) ⟨A, hA_sub, hA_mono, rfl⟩
      have hge : 1 ≤ sSup (S n) := le_csSup (hS_bdd n) (hS_one_mem n (by omega))
      omega
  · rintro ⟨r, hr1, hr_mono, hr_lt⟩ N hN
    refine c5_f_eq_primeCounting_of_rank_fn N r ?_ ?_
    · intro x hx y hy hxy htot
      exact hr_mono x y (Finset.mem_Icc.mp hx).1 hxy htot
    · intro x hx
      have hxIcc := Finset.mem_Icc.mp hx
      by_cases hx1 : x = 1
      · rw [hx1, hr1]
        have hpi2 : (2 : ℕ).primeCounting = 1 := by decide
        have hle := c6_primeCounting_mono hN
        omega
      · exact lt_of_lt_of_le (hr_lt x (by omega)) (c6_primeCounting_mono hxIcc.2)

lemma c6_f_eq_primeCounting_of_rank_upto (M : ℕ) (r : ℕ → ℕ)
    (hr1 : r 1 = 0)
    (hr_mono : ∀ x ∈ Finset.Icc 1 M, ∀ y ∈ Finset.Icc 1 M,
      x < y → x.totient < y.totient → r x < r y)
    (hr_lt : ∀ n ∈ Finset.Icc 2 M, r n < n.primeCounting) :
    ∀ N : ℕ, 2 ≤ N → N ≤ M → Erdos49.f N = N.primeCounting := by
  intro N hN2 hNM
  refine c5_f_eq_primeCounting_of_rank_fn N r ?_ ?_
  · intro x hx y hy hxy htot
    have hxM : x ∈ Finset.Icc 1 M := Finset.Icc_subset_Icc_right hNM hx
    have hyM : y ∈ Finset.Icc 1 M := Finset.Icc_subset_Icc_right hNM hy
    exact hr_mono x hxM y hyM hxy htot
  · intro x hx
    have hxIcc := Finset.mem_Icc.mp hx
    by_cases hx1 : x = 1
    · rw [hx1, hr1]
      have hpi2 : (2 : ℕ).primeCounting = 1 := by decide
      have hle := c6_primeCounting_mono hN2
      omega
    · have hx2M : x ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact lt_of_lt_of_le (hr_lt x hx2M) (c6_primeCounting_mono hxIcc.2)

def c6_rank30 (n : ℕ) : ℕ :=
  ([0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 2, 5, 3, 4, 4, 6, 3, 7, 4, 5, 5, 8, 4, 8, 6, 7, 6, 9, 4] : List ℕ).getD n 0

lemma c6_f_eq_primeCounting_upto_30 :
    ∀ N : ℕ, 2 ≤ N → N ≤ 30 → Erdos49.f N = N.primeCounting := by
  refine c6_f_eq_primeCounting_of_rank_upto 30 c6_rank30 (by decide) ?_ ?_
  · decide
  · decide

-- Note: By c3_oppermann_all_prime_squares_of_target, proving the target implies
-- that for every prime q there is a prime p with q^2 - q < p < q^2 (Oppermann's
-- conjecture on prime squares), which is an open problem in number theory.

lemma c2_totient_drop_coprime_mul {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) :
    4 * (a * b) ≤ (a * b - (a * b).totient + 1) ^ 2 := by
  have htot_eq : (a * b).totient = a.totient * b.totient := Nat.totient_mul hcop
  have hta : a.totient + 1 ≤ a := Nat.totient_lt a (by omega)
  have htb : b.totient + 1 ≤ b := Nat.totient_lt b (by omega)
  have hprod : a.totient * b.totient ≤ (a - 1) * (b - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul_id : (a - 1) * (b - 1) + a + b = a * b + 1 := by
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
    ring
  have hsum : a + b ≤ a * b - (a * b).totient + 1 := by omega
  have h4ab : 4 * (a * b) ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact le_trans h4ab (Nat.pow_le_pow_left hsum 2)

lemma c2_totient_drop_prime_pow {p k : ℕ}
    (hp : p.Prime) (hk : 3 ≤ k) (hne8 : p ^ k ≠ 8) (hne27 : p ^ k ≠ 27) :
    4 * p ^ k ≤ (p ^ k - (p ^ k).totient + 1) ^ 2 := by
  have htot : (p ^ k).totient = p ^ (k - 1) * (p - 1) :=
    Nat.totient_prime_pow hp (by omega)
  have hpk : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hsub : p ^ k - (p ^ k).totient = p ^ (k - 1) := by
    have hp1 : 1 ≤ p := hp.one_le
    have hmul : p ^ (k - 1) * (p - 1) + p ^ (k - 1) = p ^ (k - 1) * p := by
      calc p ^ (k - 1) * (p - 1) + p ^ (k - 1)
          = p ^ (k - 1) * (p - 1 + 1) := by ring
        _ = p ^ (k - 1) * p := by rw [Nat.sub_add_cancel hp1]
    omega
  have h4 : 4 ≤ p ^ (k - 2) := by
    by_cases hk3 : k = 3
    · subst hk3
      have hp2 : p ≠ 2 := fun h => hne8 (by rw [h]; decide)
      have hp3 : p ≠ 3 := fun h => hne27 (by rw [h]; decide)
      have hp4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      have := hp.two_le
      simpa using (show 4 ≤ p by omega)
    · calc 4 = 2 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
        _ ≤ p ^ (k - 2) := Nat.pow_le_pow_right hp.one_le (by omega)
  have hsq : 4 * p ^ k ≤ (p ^ (k - 1)) ^ 2 := by
    calc 4 * p ^ k
        ≤ p ^ (k - 2) * p ^ k := Nat.mul_le_mul_right _ h4
      _ = p ^ (k - 2 + k) := (pow_add p (k - 2) k).symm
      _ = p ^ ((k - 1) + (k - 1)) := by congr 1; omega
      _ = p ^ (k - 1) * p ^ (k - 1) := pow_add p (k - 1) (k - 1)
      _ = (p ^ (k - 1)) ^ 2 := (sq _).symm
  rw [hsub]
  nlinarith

lemma c2_totient_composite_drop_non_prime_sq {c : ℕ}
    (hc : 4 ≤ c) (hcomp : ¬ c.Prime) (hne8 : c ≠ 8) (hne27 : c ≠ 27)
    (hnot_sq : ∀ q : ℕ, q.Prime → c ≠ q ^ 2) :
    4 * c ≤ (c - c.totient + 1) ^ 2 := by
  have hc0 : c ≠ 0 := by omega
  have hp : c.minFac.Prime := Nat.minFac_prime (by omega)
  set p := c.minFac
  set k := c.factorization p
  set a := p ^ k
  set b := c / a
  have hk_pos : 1 ≤ k := (hp.dvd_iff_one_le_factorization hc0).mp (Nat.minFac_dvd c)
  have ha_dvd : a ∣ c := Nat.ordProj_dvd c p
  have hab : a * b = c := Nat.mul_div_cancel' ha_dvd
  have hndvd_b : ¬ p ∣ b := by
    intro hpb
    have hpow : p ^ (k + 1) ∣ c := by
      rw [pow_succ, ← hab]
      exact mul_dvd_mul_left a hpb
    have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hc0).mp hpow
    omega
  have hcop : Nat.Coprime a b := (hp.coprime_iff_not_dvd.mpr hndvd_b).pow_left k
  by_cases hb1 : b = 1
  · have hca : c = p ^ k := by rw [← hab, hb1, mul_one]
    have hk3 : 3 ≤ k := by
      by_contra hk_lt
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with hk1 | hk2
      · rw [hk1, pow_one] at hca
        exact hcomp (hca ▸ hp)
      · rw [hk2] at hca
        exact hnot_sq p hp hca
    rw [hca]
    exact c2_totient_drop_prime_pow hp hk3 (by rwa [← hca]) (by rwa [← hca])
  · have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hab
      omega
    have hb2 : 2 ≤ b := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hb0) (Ne.symm hb1)
    have ha2 : 2 ≤ a := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.one_le hk_pos
    rw [← hab]
    exact c2_totient_drop_coprime_mul ha2 hb2 hcop

lemma c2_totient_add_sqrt_eq_iff_prime_sq {c : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime) :
    c.totient + Nat.sqrt c = c ↔ ∃ q : ℕ, q.Prime ∧ c = q ^ 2 := by
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    by_cases h8 : c = 8
    · subst h8
      have hphi8 : (8 : ℕ).totient = 4 := by decide
      have hsq8 : Nat.sqrt 8 * Nat.sqrt 8 ≤ 8 := Nat.sqrt_le 8
      have hs8 : Nat.sqrt 8 ≤ 2 := by nlinarith
      omega
    · by_cases h27 : c = 27
      · subst h27
        have hphi27 : (27 : ℕ).totient = 18 := by decide
        have hsq27 : Nat.sqrt 27 * Nat.sqrt 27 ≤ 27 := Nat.sqrt_le 27
        have hs27 : Nat.sqrt 27 ≤ 5 := by nlinarith
        omega
      · have hdrop := c2_totient_composite_drop_non_prime_sq hc hcomp h8 h27 hnot
        have hsub : c - c.totient = Nat.sqrt c := by omega
        rw [hsub] at hdrop
        have hsq : Nat.sqrt c * Nat.sqrt c ≤ c := Nat.sqrt_le c
        have hs2 : 2 ≤ Nat.sqrt c := by
          rw [Nat.le_sqrt]
          omega
        nlinarith
  · rintro ⟨q, hq, rfl⟩
    have htot : (q ^ 2).totient = q * (q - 1) := by
      simpa using Nat.totient_prime_pow hq (by omega : 0 < 2)
    have hsqrt : Nat.sqrt (q ^ 2) = q := by
      rw [sq]
      exact Nat.sqrt_eq q
    rw [htot, hsqrt]
    have hq1 : 1 ≤ q := hq.one_le
    zify [hq1]
    ring

lemma c2_totient_lt_prime_of_non_prime_sq_gap_lt {p c : ℕ}
    (hp : p.Prime) (hcomp : ¬ c.Prime) (hpc : p < c)
    (hnot_sq : ∀ q : ℕ, q.Prime → c ≠ q ^ 2)
    (hgap : (c - p + 1) ^ 2 < 4 * c) :
    c.totient < p := by
  by_cases h8 : c = 8
  · subst h8
    have hphi8 : (8 : ℕ).totient = 4 := by decide
    rw [hphi8]
    have hsub : 8 - p + 1 ≤ 5 := by nlinarith
    have hp4 : 4 ≤ p := by omega
    have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
    omega
  · by_cases h27 : c = 27
    · subst h27
      have hphi27 : (27 : ℕ).totient = 18 := by decide
      rw [hphi27]
      have hsub : 27 - p + 1 ≤ 10 := by nlinarith
      have hp18 : 18 ≤ p := by omega
      have hne18 : p ≠ 18 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    · have hc4 : 4 ≤ c := by
        have hp2 := hp.two_le
        have hne3 : c ≠ 3 := fun h => hcomp (by rw [h]; decide)
        omega
      have hdrop := c2_totient_composite_drop_non_prime_sq hc4 hcomp h8 h27 hnot_sq
      have hlt_sq : (c - p + 1) ^ 2 < (c - c.totient + 1) ^ 2 := lt_of_lt_of_le hgap hdrop
      have hlt_lin : c - p + 1 < c - c.totient + 1 := by nlinarith
      omega

lemma c2_single_composite_no_prime_dichotomy {c : ℕ}
    (hc : 4 ≤ c) (hcomp : ¬ c.Prime)
    (hno : ∀ p : ℕ, p.Prime → ¬ (c.totient < p ∧ p < c)) :
    (∃ q : ℕ, q.Prime ∧ c = q ^ 2) ∨ 4 * c ≤ (c - c.totient + 1) ^ 2 := by
  by_cases hsq : ∃ q : ℕ, q.Prime ∧ c = q ^ 2
  · exact Or.inl hsq
  · right
    push Not at hsq
    have hne8 : c ≠ 8 := by
      intro h8; subst h8
      exact hno 7 (by decide) (by decide)
    have hne27 : c ≠ 27 := by
      intro h27; subst h27
      exact hno 19 (by decide) (by decide)
    exact c2_totient_composite_drop_non_prime_sq hc hcomp hne8 hne27 hsq

lemma c2_strictMono_totient_gap_lemma {c₁ c₂ : ℕ}
    (hc₁ : 4 ≤ c₁) (hcomp₁ : ¬ c₁.Prime) (hcomp₂ : ¬ c₂.Prime)
    (hlt : c₁ < c₂) (htot : c₁.totient < c₂.totient) :
    4 * c₂ ≤ (c₂ - c₁.totient + 1) ^ 2 := by
  by_cases h8 : c₂ = 8
  · subst h8
    have h46 : c₁ = 4 ∨ c₁ = 6 := by
      have h5 : c₁ ≠ 5 := fun h => hcomp₁ (by rw [h]; decide)
      have h7 : c₁ ≠ 7 := fun h => hcomp₁ (by rw [h]; decide)
      omega
    rcases h46 with rfl | rfl <;> decide
  · by_cases h27 : c₂ = 27
    · subst h27
      have hphi27 : (27 : ℕ).totient = 18 := by decide
      have h11 : 11 ≤ 27 - c₁.totient + 1 := by omega
      calc 4 * 27 ≤ 11 ^ 2 := by decide
        _ ≤ (27 - c₁.totient + 1) ^ 2 := Nat.pow_le_pow_left h11 2
    · by_cases hsq : ∃ q : ℕ, q.Prime ∧ c₂ = q ^ 2
      · rcases hsq with ⟨q, hq, rfl⟩
        have hq3 : 3 ≤ q := by
          have hq2 := hq.two_le
          by_contra hlt3
          have hqeq : q = 2 := by omega
          subst hqeq; omega
        suffices hlin : 2 * q ≤ q ^ 2 - c₁.totient + 1 by
          calc 4 * q ^ 2 = (2 * q) ^ 2 := by ring
            _ ≤ (q ^ 2 - c₁.totient + 1) ^ 2 := Nat.pow_le_pow_left hlin 2
        by_cases h1_8 : c₁ = 8
        · subst h1_8
          have hphi8 : (8 : ℕ).totient = 4 := by decide
          rw [hphi8]
          have h4q : 4 ≤ q ^ 2 := by nlinarith
          zify [h4q]; nlinarith
        · by_cases h1_27 : c₁ = 27
          · subst h1_27
            have hphi27 : (27 : ℕ).totient = 18 := by decide
            rw [hphi27]
            have hq6 : 6 ≤ q := by nlinarith
            have h18q : 18 ≤ q ^ 2 := by nlinarith
            zify [h18q]; nlinarith
          · by_cases h1_sq : ∃ p : ℕ, p.Prime ∧ c₁ = p ^ 2
            · rcases h1_sq with ⟨p, hp, rfl⟩
              have hpq : p + 1 ≤ q := by nlinarith
              have hphip : (p ^ 2).totient = p * (p - 1) := by
                simpa using Nat.totient_prime_pow hp (by omega : 0 < 2)
              rw [hphip]
              have hp1 : 1 ≤ p := hp.one_le
              have hle : p * (p - 1) ≤ q ^ 2 :=
                le_trans (Nat.mul_le_mul_left p (Nat.sub_le p 1)) (by nlinarith)
              zify [hp1, hle]
              nlinarith [sq_nonneg ((q : ℤ) - (p : ℤ) - 1)]
            · push Not at h1_sq
              have hdrop1 : 4 * c₁ ≤ (c₁ - c₁.totient + 1) ^ 2 :=
                c2_totient_composite_drop_non_prime_sq hc₁ hcomp₁ h1_8 h1_27 h1_sq
              set s := c₁ - c₁.totient + 1
              set d := q ^ 2 - c₁
              have htot_le : c₁.totient ≤ c₁ := Nat.totient_le c₁
              have hds : q ^ 2 - c₁.totient + 1 = d + s := by omega
              rw [hds]
              by_cases hd : 2 * q ≤ d
              · omega
              · have h1 : (2 * q - d) ^ 2 ≤ 4 * c₁ := by
                  have hd_le : d ≤ 2 * q := by omega
                  have hc1_eq : c₁ + d = q ^ 2 := by omega
                  zify [hd_le]
                  have hc1_z : (c₁ : ℤ) + (d : ℤ) = (q : ℤ) ^ 2 := by exact_mod_cast hc1_eq
                  nlinarith
                have hsq_le : (2 * q - d) ^ 2 ≤ s ^ 2 := le_trans h1 hdrop1
                have hle_s : 2 * q - d ≤ s := by nlinarith
                omega
      · push Not at hsq
        have hdrop2 := c2_totient_composite_drop_non_prime_sq (by omega) hcomp₂ h8 h27 hsq
        have hmono : c₂ - c₂.totient + 1 ≤ c₂ - c₁.totient + 1 := by omega
        exact le_trans hdrop2 (Nat.pow_le_pow_left hmono 2)

lemma c2_two_composites_after_prime_gap_bound
    {A : Finset ℕ} (hA_mono : StrictMonoOn Nat.totient ↑A)
    {p c₁ c₂ q : ℕ} (hpA : p ∈ A) (hc₁A : c₁ ∈ A) (hc₂A : c₂ ∈ A)
    (hp : p.Prime) (hcomp₁ : ¬ c₁.Prime) (hcomp₂ : ¬ c₂.Prime)
    (hpc₁ : p < c₁) (hc₁₂ : c₁ < c₂) (hc₂q : c₂ < q) :
    4 * c₂ ≤ (q - p) ^ 2 := by
  have hc₁4 : 4 ≤ c₁ := by
    have hp2 : 2 ≤ p := hp.two_le
    have hne3 : c₁ ≠ 3 := fun h => hcomp₁ (by rw [h]; decide)
    omega
  have htot1 : p.totient < c₁.totient := hA_mono hpA hc₁A hpc₁
  have htot2 : c₁.totient < c₂.totient := hA_mono hc₁A hc₂A hc₁₂
  have hphip : p.totient = p - 1 := Nat.totient_prime hp
  have hp_le : p ≤ c₁.totient := by
    have hp1 : 1 ≤ p := hp.one_le
    omega
  have hgap := c2_strictMono_totient_gap_lemma hc₁4 hcomp₁ hcomp₂ hc₁₂ htot2
  have hle : c₂ - c₁.totient + 1 ≤ q - p := by omega
  exact le_trans hgap (Nat.pow_le_pow_left hle 2)

lemma c2_composite_after_prime_is_prime_sq_of_gap_lt
    {A : Finset ℕ} (hA_mono : StrictMonoOn Nat.totient ↑A)
    {p c q : ℕ} (hpA : p ∈ A) (hcA : c ∈ A)
    (hp : p.Prime) (hp29 : 29 ≤ p) (hcomp : ¬ c.Prime)
    (hpc : p < c) (hcq : c < q)
    (hgap : (q - p) ^ 2 < 4 * (p + 1)) :
    ∃ r : ℕ, r.Prime ∧ c = r ^ 2 := by
  by_contra hnot
  push Not at hnot
  have hc4 : 4 ≤ c := by omega
  have hne8 : c ≠ 8 := by omega
  have hne27 : c ≠ 27 := by omega
  have hdrop := c2_totient_composite_drop_non_prime_sq hc4 hcomp hne8 hne27 hnot
  have htot : p.totient < c.totient := hA_mono hpA hcA hpc
  have hphip : p.totient = p - 1 := Nat.totient_prime hp
  have hp_le : p ≤ c.totient := by omega
  have hle : c - c.totient + 1 ≤ q - p := by omega
  have h4c : 4 * c ≤ (q - p) ^ 2 := le_trans hdrop (Nat.pow_le_pow_left hle 2)
  omega

lemma c2_composite_after_prime_is_prime_sq_of_gap_lt_all
    {A : Finset ℕ} (hA_mono : StrictMonoOn Nat.totient ↑A)
    {p c q : ℕ} (hpA : p ∈ A) (hcA : c ∈ A)
    (hp : p.Prime) (hcomp : ¬ c.Prime)
    (hpc : p < c) (hcq : c < q)
    (hgap : (q - p) ^ 2 < 4 * (p + 1)) :
    ∃ r : ℕ, r.Prime ∧ c = r ^ 2 := by
  by_contra hnot
  push Not at hnot
  have hle_lhs : c - p + 1 ≤ q - p := by omega
  have hgap_c : (c - p + 1) ^ 2 < 4 * c := by
    calc (c - p + 1) ^ 2 ≤ (q - p) ^ 2 := Nat.pow_le_pow_left hle_lhs 2
      _ < 4 * (p + 1) := hgap
      _ ≤ 4 * c := by omega
  have hlt_p := c2_totient_lt_prime_of_non_prime_sq_gap_lt hp hcomp hpc hnot hgap_c
  have htot : p.totient < c.totient := hA_mono hpA hcA hpc
  have hphip : p.totient = p - 1 := Nat.totient_prime hp
  have hp1 : 1 ≤ p := hp.one_le
  omega

lemma c2_card_composites_in_Ioo_le_one_of_sq_gap_lt
    {A : Finset ℕ} (hA_mono : StrictMonoOn Nat.totient ↑A)
    {p q : ℕ} (hpA : p ∈ A) (hp : p.Prime)
    (hgap : (q - p) ^ 2 < 4 * (p + 2)) :
    (A.filter (fun x => ¬ x.Prime ∧ p < x ∧ x < q)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  rw [Finset.mem_filter] at hc₁ hc₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb := c2_two_composites_after_prime_gap_bound hA_mono hpA hc₁.1 hc₂.1
      hp hc₁.2.1 hc₂.2.1 hc₁.2.2.1 hlt hc₂.2.2.2
    omega
  · have hb := c2_two_composites_after_prime_gap_bound hA_mono hpA hc₂.1 hc₁.1
      hp hc₂.2.1 hc₁.2.1 hc₂.2.2.1 hgt hc₁.2.2.2
    omega

lemma c2_composite_replacement_or_injection_disjoint_half
    (N : ℕ) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 2 N)
    (hA_mono : StrictMonoOn Nat.totient ↑A)
    (h_half : ∀ c ∈ A, ¬ c.Prime → 2 * c.totient ≤ c)
    (h_disj : ∀ c₁ ∈ A, ∀ c₂ ∈ A, ¬ c₁.Prime → ¬ c₂.Prime → c₁ < c₂ → c₁ ≤ c₂.totient) :
    A.card ≤ N.primeCounting := by
  classical
  let g : ℕ → ℕ := fun n =>
    if h : 4 ≤ n ∧ ¬ n.Prime ∧ 2 * n.totient ≤ n then
      Classical.choose (c4_exists_prime_in_totient_Ioo_of_two_mul_totient_le h.1 h.2.1 h.2.2)
    else n
  have hg_prime_eq : ∀ n ∈ A, n.Prime → g n = n := by
    intro n _ hp
    have hneg : ¬ (4 ≤ n ∧ ¬ n.Prime ∧ 2 * n.totient ≤ n) := fun h => h.2.1 hp
    dsimp only [g]
    exact dite_eq_right_iff.mpr (fun h => absurd h hneg)
  have hg_comp_spec : ∀ n ∈ A, ¬ n.Prime → (g n).Prime ∧ n.totient < g n ∧ g n < n := by
    intro n hn hp
    have h2N := Finset.mem_Icc.mp (hA_sub hn)
    have hn4 : 4 ≤ n := by
      have hne2 : n ≠ 2 := fun h => hp (by rw [h]; decide)
      have hne3 : n ≠ 3 := fun h => hp (by rw [h]; decide)
      omega
    have hcond : 4 ≤ n ∧ ¬ n.Prime ∧ 2 * n.totient ≤ n := ⟨hn4, hp, h_half n hn hp⟩
    dsimp only [g]
    split_ifs
    exact Classical.choose_spec
      (c4_exists_prime_in_totient_Ioo_of_two_mul_totient_le hcond.1 hcond.2.1 hcond.2.2)
  have hg_prime : ∀ n ∈ A, (g n).Prime := by
    intro n hn
    by_cases hp : n.Prime
    · rw [hg_prime_eq n hn hp]; exact hp
    · exact (hg_comp_spec n hn hp).1
  have hg_le : ∀ n ∈ A, g n ≤ N := by
    intro n hn
    have h2N := Finset.mem_Icc.mp (hA_sub hn)
    by_cases hp : n.Prime
    · rw [hg_prime_eq n hn hp]; exact h2N.2
    · exact le_trans (le_of_lt (hg_comp_spec n hn hp).2.2) h2N.2
  have hg_inj : Set.InjOn g ↑A := by
    intro x hx y hy hxy
    have hxA : x ∈ A := hx
    have hyA : y ∈ A := hy
    by_cases hpx : x.Prime <;> by_cases hpy : y.Prime
    · rw [hg_prime_eq x hxA hpx, hg_prime_eq y hyA hpy] at hxy
      exact hxy
    · exfalso
      have hb := (hg_comp_spec y hyA hpy).2
      rw [hg_prime_eq x hxA hpx] at hxy
      rw [← hxy] at hb
      have htx : x.totient = x - 1 := Nat.totient_prime hpx
      have hlt_tot : x.totient < y.totient := hA_mono hx hy hb.2
      omega
    · exfalso
      have hb := (hg_comp_spec x hxA hpx).2
      rw [hg_prime_eq y hyA hpy] at hxy
      rw [hxy] at hb
      have hty : y.totient = y - 1 := Nat.totient_prime hpy
      have hlt_tot : y.totient < x.totient := hA_mono hy hx hb.2
      omega
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbx := (hg_comp_spec x hxA hpx).2
        have hby := (hg_comp_spec y hyA hpy).2
        have hdj := h_disj x hxA y hyA hpx hpy hlt
        omega
      · have hbx := (hg_comp_spec x hxA hpx).2
        have hby := (hg_comp_spec y hyA hpy).2
        have hdj := h_disj y hyA x hxA hpy hpx hgt
        omega
  have hsub : A.image g ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hg_le n hn)), hg_prime n hn⟩
  calc A.card = (A.image g).card := (Finset.card_image_of_injOn hg_inj).symm
    _ ≤ ((Finset.range (N + 1)).filter Nat.Prime).card := Finset.card_le_card hsub
    _ = N.primeCounting := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma c2_card_le_primeCounting_Icc_one_of_disjoint_half
    (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 N)
    (hA_mono : StrictMonoOn Nat.totient ↑A)
    (h_half : ∀ c ∈ A, 2 ≤ c → ¬ c.Prime → 2 * c.totient ≤ c)
    (h_disj : ∀ c₁ ∈ A, ∀ c₂ ∈ A, 2 ≤ c₁ → ¬ c₁.Prime → ¬ c₂.Prime → c₁ < c₂ → c₁ ≤ c₂.totient) :
    A.card ≤ N.primeCounting := by
  by_cases h1 : 1 ∈ A
  · have h2_not : 2 ∉ A := by
      intro h2
      have hlt : (1 : ℕ).totient < (2 : ℕ).totient := hA_mono h1 h2 (by decide)
      exact absurd hlt (by decide)
    let B : Finset ℕ := insert 2 (A.erase 1)
    have hB_card : B.card = A.card := by
      have h2_not_erase : 2 ∉ A.erase 1 := fun h => h2_not (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h2_not_erase, Finset.card_erase_of_mem h1]
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨1, h1⟩
      omega
    have hB_sub : B ⊆ Finset.Icc 2 N := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_e
      · exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
      · have hxA := Finset.mem_of_mem_erase hx_e
        have hx1 := Finset.ne_of_mem_erase hx_e
        have hxI := Finset.mem_Icc.mp (hA_sub hxA)
        exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
    have hB_mono : StrictMonoOn Nat.totient ↑B := by
      intro x hx y hy hxy
      have hxB : x ∈ B := hx
      have hyB : y ∈ B := hy
      rcases Finset.mem_insert.mp hxB with rfl | hx_e
      · rcases Finset.mem_insert.mp hyB with rfl | hy_e
        · exact absurd hxy (lt_irrefl _)
        · have hyA := Finset.mem_of_mem_erase hy_e
          have hy1 := Finset.ne_of_mem_erase hy_e
          have h1y : 1 < y := by omega
          have hlt := hA_mono h1 hyA h1y
          simpa using hlt
      · rcases Finset.mem_insert.mp hyB with rfl | hy_e
        · have hxA := Finset.mem_of_mem_erase hx_e
          have hx1 := Finset.ne_of_mem_erase hx_e
          have hxI := Finset.mem_Icc.mp (hA_sub hxA)
          omega
        · exact hA_mono (Finset.mem_of_mem_erase hx_e) (Finset.mem_of_mem_erase hy_e) hxy
    have hB_half : ∀ c ∈ B, ¬ c.Prime → 2 * c.totient ≤ c := by
      intro c hc hcomp
      rcases Finset.mem_insert.mp hc with rfl | hc_e
      · exact absurd (by decide : Nat.Prime 2) hcomp
      · have hcA := Finset.mem_of_mem_erase hc_e
        have hc1 := Finset.ne_of_mem_erase hc_e
        have hcI := Finset.mem_Icc.mp (hA_sub hcA)
        exact h_half c hcA (by omega) hcomp
    have hB_disj : ∀ c₁ ∈ B, ∀ c₂ ∈ B, ¬ c₁.Prime → ¬ c₂.Prime → c₁ < c₂ → c₁ ≤ c₂.totient := by
      intro c₁ hc₁ c₂ hc₂ hcomp₁ hcomp₂ hlt
      rcases Finset.mem_insert.mp hc₁ with rfl | hc₁_e
      · exact absurd (by decide : Nat.Prime 2) hcomp₁
      · rcases Finset.mem_insert.mp hc₂ with rfl | hc₂_e
        · exact absurd (by decide : Nat.Prime 2) hcomp₂
        · have hc₁A := Finset.mem_of_mem_erase hc₁_e
          have hc₁1 := Finset.ne_of_mem_erase hc₁_e
          have hc₁I := Finset.mem_Icc.mp (hA_sub hc₁A)
          exact h_disj c₁ hc₁A c₂ (Finset.mem_of_mem_erase hc₂_e) (by omega) hcomp₁ hcomp₂ hlt
    rw [← hB_card]
    exact c2_composite_replacement_or_injection_disjoint_half N B hB_sub hB_mono hB_half hB_disj
  · have hA_sub2 : A ⊆ Finset.Icc 2 N := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (hA_sub hx)
      have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
    refine c2_composite_replacement_or_injection_disjoint_half N A hA_sub2 hA_mono ?_ ?_
    · intro c hc hcomp
      exact h_half c hc (Finset.mem_Icc.mp (hA_sub2 hc)).1 hcomp
    · intro c₁ hc₁ c₂ hc₂ hcomp₁ hcomp₂ hlt
      exact h_disj c₁ hc₁ c₂ hc₂ (Finset.mem_Icc.mp (hA_sub2 hc₁)).1 hcomp₁ hcomp₂ hlt

lemma c2_card_le_primeCounting_Icc_two_of_disjoint_prime_brackets
    (N : ℕ) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 2 N)
    (hA_mono : StrictMonoOn Nat.totient ↑A)
    (h_prime_in : ∀ c ∈ A, ¬ c.Prime → ∃ p : ℕ, p.Prime ∧ c.totient < p ∧ p < c)
    (h_disj : ∀ c₁ ∈ A, ∀ c₂ ∈ A, ¬ c₁.Prime → ¬ c₂.Prime → c₁ < c₂ → c₁ ≤ c₂.totient) :
    A.card ≤ N.primeCounting := by
  classical
  let g : ℕ → ℕ := fun n =>
    if h : n ∈ A ∧ ¬ n.Prime then
      Classical.choose (h_prime_in n h.1 h.2)
    else n
  have hg_prime_eq : ∀ n ∈ A, n.Prime → g n = n := by
    intro n _ hp
    have hneg : ¬ (n ∈ A ∧ ¬ n.Prime) := fun h => h.2 hp
    dsimp only [g]
    exact dite_eq_right_iff.mpr (fun h => absurd h hneg)
  have hg_comp_spec : ∀ n ∈ A, ¬ n.Prime → (g n).Prime ∧ n.totient < g n ∧ g n < n := by
    intro n hn hp
    have hcond : n ∈ A ∧ ¬ n.Prime := ⟨hn, hp⟩
    dsimp only [g]
    split_ifs
    exact Classical.choose_spec (h_prime_in n hcond.1 hcond.2)
  have hg_prime : ∀ n ∈ A, (g n).Prime := by
    intro n hn
    by_cases hp : n.Prime
    · rw [hg_prime_eq n hn hp]; exact hp
    · exact (hg_comp_spec n hn hp).1
  have hg_le : ∀ n ∈ A, g n ≤ N := by
    intro n hn
    have h2N := Finset.mem_Icc.mp (hA_sub hn)
    by_cases hp : n.Prime
    · rw [hg_prime_eq n hn hp]; exact h2N.2
    · exact le_trans (le_of_lt (hg_comp_spec n hn hp).2.2) h2N.2
  have hg_inj : Set.InjOn g ↑A := by
    intro x hx y hy hxy
    have hxA : x ∈ A := hx
    have hyA : y ∈ A := hy
    by_cases hpx : x.Prime <;> by_cases hpy : y.Prime
    · rw [hg_prime_eq x hxA hpx, hg_prime_eq y hyA hpy] at hxy
      exact hxy
    · exfalso
      have hb := (hg_comp_spec y hyA hpy).2
      rw [hg_prime_eq x hxA hpx] at hxy
      rw [← hxy] at hb
      have htx : x.totient = x - 1 := Nat.totient_prime hpx
      have hlt_tot : x.totient < y.totient := hA_mono hx hy hb.2
      omega
    · exfalso
      have hb := (hg_comp_spec x hxA hpx).2
      rw [hg_prime_eq y hyA hpy] at hxy
      rw [hxy] at hb
      have hty : y.totient = y - 1 := Nat.totient_prime hpy
      have hlt_tot : y.totient < x.totient := hA_mono hy hx hb.2
      omega
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbx := (hg_comp_spec x hxA hpx).2
        have hby := (hg_comp_spec y hyA hpy).2
        have hdj := h_disj x hxA y hyA hpx hpy hlt
        omega
      · have hbx := (hg_comp_spec x hxA hpx).2
        have hby := (hg_comp_spec y hyA hpy).2
        have hdj := h_disj y hyA x hxA hpy hpx hgt
        omega
  have hsub : A.image g ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hg_le n hn)), hg_prime n hn⟩
  calc A.card = (A.image g).card := (Finset.card_image_of_injOn hg_inj).symm
    _ ≤ ((Finset.range (N + 1)).filter Nat.Prime).card := Finset.card_le_card hsub
    _ = N.primeCounting := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma c2_card_le_primeCounting_of_disjoint_prime_brackets
    (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 N)
    (hA_mono : StrictMonoOn Nat.totient ↑A)
    (h_prime_in : ∀ c ∈ A, 2 ≤ c → ¬ c.Prime → ∃ p : ℕ, p.Prime ∧ c.totient < p ∧ p < c)
    (h_disj : ∀ c₁ ∈ A, ∀ c₂ ∈ A, 2 ≤ c₁ → ¬ c₁.Prime → ¬ c₂.Prime → c₁ < c₂ → c₁ ≤ c₂.totient) :
    A.card ≤ N.primeCounting := by
  by_cases h1 : 1 ∈ A
  · have h2_not : 2 ∉ A := by
      intro h2
      have hlt : (1 : ℕ).totient < (2 : ℕ).totient := hA_mono h1 h2 (by decide)
      exact absurd hlt (by decide)
    let B : Finset ℕ := insert 2 (A.erase 1)
    have hB_card : B.card = A.card := by
      have h2_not_erase : 2 ∉ A.erase 1 := fun h => h2_not (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h2_not_erase, Finset.card_erase_of_mem h1]
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨1, h1⟩
      omega
    have hB_sub : B ⊆ Finset.Icc 2 N := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_e
      · exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
      · have hxA := Finset.mem_of_mem_erase hx_e
        have hx1 := Finset.ne_of_mem_erase hx_e
        have hxI := Finset.mem_Icc.mp (hA_sub hxA)
        exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
    have hB_mono : StrictMonoOn Nat.totient ↑B := by
      intro x hx y hy hxy
      have hxB : x ∈ B := hx
      have hyB : y ∈ B := hy
      rcases Finset.mem_insert.mp hxB with rfl | hx_e
      · rcases Finset.mem_insert.mp hyB with rfl | hy_e
        · exact absurd hxy (lt_irrefl _)
        · have hyA := Finset.mem_of_mem_erase hy_e
          have hy1 := Finset.ne_of_mem_erase hy_e
          have h1y : 1 < y := by omega
          have hlt := hA_mono h1 hyA h1y
          simpa using hlt
      · rcases Finset.mem_insert.mp hyB with rfl | hy_e
        · have hxA := Finset.mem_of_mem_erase hx_e
          have hx1 := Finset.ne_of_mem_erase hx_e
          have hxI := Finset.mem_Icc.mp (hA_sub hxA)
          omega
        · exact hA_mono (Finset.mem_of_mem_erase hx_e) (Finset.mem_of_mem_erase hy_e) hxy
    have hB_prime_in : ∀ c ∈ B, ¬ c.Prime → ∃ p : ℕ, p.Prime ∧ c.totient < p ∧ p < c := by
      intro c hc hcomp
      rcases Finset.mem_insert.mp hc with rfl | hc_e
      · exact absurd (by decide : Nat.Prime 2) hcomp
      · have hcA := Finset.mem_of_mem_erase hc_e
        have hc1 := Finset.ne_of_mem_erase hc_e
        have hcI := Finset.mem_Icc.mp (hA_sub hcA)
        exact h_prime_in c hcA (by omega) hcomp
    have hB_disj : ∀ c₁ ∈ B, ∀ c₂ ∈ B, ¬ c₁.Prime → ¬ c₂.Prime → c₁ < c₂ → c₁ ≤ c₂.totient := by
      intro c₁ hc₁ c₂ hc₂ hcomp₁ hcomp₂ hlt
      rcases Finset.mem_insert.mp hc₁ with rfl | hc₁_e
      · exact absurd (by decide : Nat.Prime 2) hcomp₁
      · rcases Finset.mem_insert.mp hc₂ with rfl | hc₂_e
        · exact absurd (by decide : Nat.Prime 2) hcomp₂
        · have hc₁A := Finset.mem_of_mem_erase hc₁_e
          have hc₁1 := Finset.ne_of_mem_erase hc₁_e
          have hc₁I := Finset.mem_Icc.mp (hA_sub hc₁A)
          exact h_disj c₁ hc₁A c₂ (Finset.mem_of_mem_erase hc₂_e) (by omega) hcomp₁ hcomp₂ hlt
    rw [← hB_card]
    exact c2_card_le_primeCounting_Icc_two_of_disjoint_prime_brackets N B hB_sub hB_mono hB_prime_in hB_disj
  · have hA_sub2 : A ⊆ Finset.Icc 2 N := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (hA_sub hx)
      have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨by omega, hxI.2⟩
    refine c2_card_le_primeCounting_Icc_two_of_disjoint_prime_brackets N A hA_sub2 hA_mono ?_ ?_
    · intro c hc hcomp
      exact h_prime_in c hc (Finset.mem_Icc.mp (hA_sub2 hc)).1 hcomp
    · intro c₁ hc₁ c₂ hc₂ hcomp₁ hcomp₂ hlt
      exact h_disj c₁ hc₁ c₂ hc₂ (Finset.mem_Icc.mp (hA_sub2 hc₁)).1 hcomp₁ hcomp₂ hlt

lemma c2_card_le_primeCounting_of_at_most_one_composite_with_prime
    (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 N)
    (hA_mono : StrictMonoOn Nat.totient ↑A)
    (h_one : (A.filter (fun c => 2 ≤ c ∧ ¬ c.Prime)).card ≤ 1)
    (h_prime_in : ∀ c ∈ A, 2 ≤ c → ¬ c.Prime → ∃ p : ℕ, p.Prime ∧ c.totient < p ∧ p < c) :
    A.card ≤ N.primeCounting := by
  refine c2_card_le_primeCounting_of_disjoint_prime_brackets N hN A hA_sub hA_mono h_prime_in ?_
  intro c₁ hc₁ c₂ hc₂ hc₁2 hcomp₁ hcomp₂ hlt
  have h1m : c₁ ∈ A.filter (fun c => 2 ≤ c ∧ ¬ c.Prime) :=
    Finset.mem_filter.mpr ⟨hc₁, hc₁2, hcomp₁⟩
  have h2m : c₂ ∈ A.filter (fun c => 2 ≤ c ∧ ¬ c.Prime) :=
    Finset.mem_filter.mpr ⟨hc₂, by omega, hcomp₂⟩
  have heq : c₁ = c₂ := Finset.card_le_one.mp h_one c₁ h1m c₂ h2m
  omega

def c2_phi100 : List ℕ :=
  [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30, 16, 20, 16, 24, 12, 36, 18, 24, 16, 40, 12, 42, 20, 24, 22, 46, 16, 42, 20, 32, 24, 52, 18, 40, 24, 36, 28, 58, 16, 60, 30, 36, 32, 48, 20, 66, 32, 44, 24, 70, 24, 72, 36, 40, 36, 60, 24, 78, 32, 54, 40, 82, 24, 64, 42, 56, 40, 88, 24, 72, 44, 60, 46, 72, 32, 96, 42, 60, 40]

def c2_pi100 : List ℕ :=
  [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25]

def c2_rank100 : List ℕ :=
  [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 2, 5, 3, 4, 4, 6, 3, 7, 4, 5, 5, 8, 4, 8, 6, 7, 6, 9, 4, 10, 7, 8, 7, 9, 6, 11, 8, 9, 7, 12, 6, 13, 9, 10, 10, 14, 7, 13, 9, 11, 11, 15, 8, 12, 11, 12, 12, 16, 7, 17, 13, 14, 14, 15, 9, 18, 14, 15, 11, 19, 11, 20, 15, 16, 15, 17, 11, 21, 14, 17, 16, 22, 11, 18, 17, 18, 16, 23, 11, 20, 18, 19, 19, 20, 14, 24, 17, 20, 16]

lemma c2_primeCounting_le_f (N : ℕ) : N.primeCounting ≤ Erdos49.f N := by
  have hP_sub : (Finset.Icc 1 N).filter Nat.Prime ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hP_mono : StrictMonoOn Nat.totient ↑((Finset.Icc 1 N).filter Nat.Prime) := by
    intro x hx y hy hxy
    have hpx : x.Prime := (Finset.mem_filter.mp hx).2
    have hpy : y.Prime := (Finset.mem_filter.mp hy).2
    rw [Nat.totient_prime hpx, Nat.totient_prime hpy]
    have hx1 : 1 ≤ x := hpx.one_le
    omega
  have hP_card : ((Finset.Icc 1 N).filter Nat.Prime).card = N.primeCounting := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hxN⟩, hpx⟩
      exact ⟨Nat.lt_succ_of_le hxN, hpx⟩
    · rintro ⟨hxN, hpx⟩
      exact ⟨⟨hpx.one_le, Nat.lt_succ_iff.mp hxN⟩, hpx⟩
  unfold Erdos49.f
  rw [← hP_card]
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro k ⟨A, hsub, _, rfl⟩
    calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
      _ = N := by simp
  · exact ⟨(Finset.Icc 1 N).filter Nat.Prime, hP_sub, hP_mono, rfl⟩

lemma c2_card_le_f {N : ℕ} {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N)
    (hA_mono : StrictMonoOn Nat.totient ↑A) : A.card ≤ Erdos49.f N := by
  unfold Erdos49.f
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro k ⟨B, hsub, _, rfl⟩
    calc B.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
      _ = N := by simp
  · exact ⟨A, hA_sub, hA_mono, rfl⟩

lemma c2_f_eq_primeCounting_of_card_le (N : ℕ)
    (hle_all : ∀ A ⊆ Finset.Icc 1 N, StrictMonoOn Nat.totient ↑A → A.card ≤ N.primeCounting) :
    Erdos49.f N = N.primeCounting := by
  have hle : Erdos49.f N ≤ N.primeCounting := by
    unfold Erdos49.f
    apply csSup_le
    · exact ⟨0, ∅, Finset.empty_subset _, fun _ hx => False.elim (Finset.notMem_empty _ hx), Finset.card_empty⟩
    · rintro k ⟨A, hsub, hmono, rfl⟩
      exact hle_all A hsub hmono
  exact le_antisymm hle (c2_primeCounting_le_f N)

lemma c3_primeCounting_prime_step {N : ℕ} (hN : N.Prime) :
    N.primeCounting = (N - 1).primeCounting + 1 := by
  have hsub : N - 1 + 1 = N := Nat.sub_add_cancel hN.one_le
  have hite : (if N.Prime then 1 else 0) = 1 :=
    ite_eq_left_iff.mpr (fun h => absurd hN h)
  rw [Nat.primeCounting, Nat.primeCounting', Nat.primeCounting, Nat.primeCounting', hsub,
    Nat.count_succ, hite]

lemma c3_f_eq_primeCounting_of_prime_step (N : ℕ) (hN : N.Prime) (_h3 : 3 ≤ N)
    (hprev : Erdos49.f (N - 1) = (N - 1).primeCounting) :
    Erdos49.f N = N.primeCounting := by
  apply c2_f_eq_primeCounting_of_card_le
  intro A hA_sub hA_mono
  have hsub' : A.erase N ⊆ Finset.Icc 1 (N - 1) := by
    intro x hx
    rw [Finset.mem_erase] at hx
    have hxIcc := hA_sub hx.2
    rw [Finset.mem_Icc] at hxIcc ⊢
    omega
  have hmono' : StrictMonoOn Nat.totient ↑(A.erase N) :=
    hA_mono.mono (Finset.coe_subset.mpr (Finset.erase_subset N A))
  have hcard_er : (A.erase N).card ≤ Erdos49.f (N - 1) :=
    c2_card_le_f hsub' hmono'
  have hstep : N.primeCounting = (N - 1).primeCounting + 1 :=
    c3_primeCounting_prime_step hN
  have hcard_le : A.card ≤ (A.erase N).card + 1 := by
    by_cases hmem : N ∈ A
    · rw [Finset.card_erase_add_one hmem]
    · rw [Finset.erase_eq_of_notMem hmem]
      omega
  omega

lemma c3_card_filter_prime_Icc_eq_primeCounting (N : ℕ) :
    ((Finset.Icc 1 N).filter Nat.Prime).card = N.primeCounting := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpN⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hpN, hp⟩
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hpN⟩, hp⟩

lemma c3_totient_succ_prime_of_one_prime_or_twice_odd_prime {a : ℕ}
    (ha : a = 1 ∨ a.Prime ∨ ∃ q : ℕ, q.Prime ∧ 2 < q ∧ a = 2 * q) :
    (a.totient + 1).Prime := by
  rcases ha with rfl | hp | ⟨q, hq, hq2, rfl⟩
  · rw [Nat.totient_one]
    exact Nat.prime_two
  · rw [Nat.totient_prime hp, Nat.sub_add_cancel hp.one_le]
    exact hp
  · have hcop : Nat.Coprime 2 q := by
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
      intro hdvd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hdvd
      omega
    rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two, Nat.totient_prime hq]
    have h1 : (2 - 1) * (q - 1) + 1 = q := by omega
    rw [h1]
    exact hq

lemma c3_card_le_primeCounting_iff_excess_le_unused_primes
    (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_mono : StrictMonoOn Nat.totient ↑A) :
    A.card ≤ N.primeCounting ↔
      (A.filter (fun a => ¬ (a.totient + 1).Prime)).card ≤
        (((Finset.Icc 1 N).filter Nat.Prime).filter
          (fun p => ∀ a ∈ A, a.totient + 1 ≠ p)).card := by
  let P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  let A₁ : Finset ℕ := A.filter (fun a => (a.totient + 1).Prime)
  let A₂ : Finset ℕ := A.filter (fun a => ¬ (a.totient + 1).Prime)
  let I : Finset ℕ := A₁.image (fun a => a.totient + 1)
  have hPcard : P.card = N.primeCounting := c3_card_filter_prime_Icc_eq_primeCounting N
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact (Finset.mem_filter.mp ha2).2 (Finset.mem_filter.mp ha1).2
  have hunion : A₁ ∪ A₂ = A := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, A₁, A₂]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      by_cases hp : (a.totient + 1).Prime
      · exact Or.inl ⟨ha, hp⟩
      · exact Or.inr ⟨ha, hp⟩
  have hAsplit : A₁.card + A₂.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hIcard : I.card = A₁.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    have haA : a ∈ (A : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1
    have hbA : b ∈ (A : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1
    exact hA_mono.injOn haA hbA (Nat.add_right_cancel hab)
  have hIsub : I ⊆ P := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_filter.mp ha with ⟨haA, hap⟩
    have haIcc := Finset.mem_Icc.mp (hA_sub haA)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hap⟩
    by_cases ha1 : a = 1
    · subst ha1
      rw [Nat.totient_one]
      omega
    · have hlt : a.totient < a := Nat.totient_lt a (by omega)
      omega
  have hUeq : P.filter (fun p => ∀ a ∈ A, a.totient + 1 ≠ p) = P \ I := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hno⟩
      refine Finset.mem_sdiff.mpr ⟨hpP, ?_⟩
      intro hpI
      rcases Finset.mem_image.mp hpI with ⟨a, ha1, rfl⟩
      exact hno a (Finset.mem_filter.mp ha1).1 rfl
    · intro hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpnotI⟩
      refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
      intro a haA heq
      apply hpnotI
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, ?_⟩, heq⟩
      rw [heq]
      exact (Finset.mem_filter.mp hpP).2
  have hUcard : (P.filter (fun p => ∀ a ∈ A, a.totient + 1 ≠ p)).card = P.card - I.card := by
    rw [hUeq, Finset.card_sdiff_of_subset hIsub]
  have hI_le_P : I.card ≤ P.card := Finset.card_le_card hIsub
  change A.card ≤ N.primeCounting ↔
    A₂.card ≤ (P.filter (fun p => ∀ a ∈ A, a.totient + 1 ≠ p)).card
  omega

lemma c3_card_le_primeCounting_of_totient_succ_prime
    (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_mono : StrictMonoOn Nat.totient ↑A)
    (hsucc : ∀ a ∈ A, (a.totient + 1).Prime) :
    A.card ≤ N.primeCounting := by
  rw [c3_card_le_primeCounting_iff_excess_le_unused_primes N hN A hA_sub hA_mono]
  have hempty : A.filter (fun a => ¬ (a.totient + 1).Prime) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a ha
    exact not_not.mpr (hsucc a ha)
  rw [hempty, Finset.card_empty]
  exact Nat.zero_le _

lemma c3_card_le_primeCounting_of_one_prime_or_twice_odd_prime
    (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_mono : StrictMonoOn Nat.totient ↑A)
    (hmem : ∀ a ∈ A, a = 1 ∨ a.Prime ∨ ∃ q : ℕ, q.Prime ∧ 2 < q ∧ a = 2 * q) :
    A.card ≤ N.primeCounting :=
  c3_card_le_primeCounting_of_totient_succ_prime N hN A hA_sub hA_mono
    (fun a ha => c3_totient_succ_prime_of_one_prime_or_twice_odd_prime (hmem a ha))

lemma c3_card_le_primeCounting_of_inj_excess_to_unused
    (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_mono : StrictMonoOn Nat.totient ↑A)
    (g : ℕ → ℕ)
    (hginj : Set.InjOn g ↑(A.filter (fun a => ¬ (a.totient + 1).Prime)))
    (hgmem : ∀ a ∈ A, ¬ (a.totient + 1).Prime →
      (g a).Prime ∧ g a ≤ N ∧ ∀ b ∈ A, b.totient + 1 ≠ g a) :
    A.card ≤ N.primeCounting := by
  rw [c3_card_le_primeCounting_iff_excess_le_unused_primes N hN A hA_sub hA_mono]
  let A₂ := A.filter (fun a => ¬ (a.totient + 1).Prime)
  have hcard : A₂.card = (A₂.image g).card := (Finset.card_image_of_injOn hginj).symm
  rw [hcard]
  refine Finset.card_le_card ?_
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨a, ha2, rfl⟩
  rcases Finset.mem_filter.mp ha2 with ⟨haA, hnot⟩
  rcases hgmem a haA hnot with ⟨hgp, hgle, hgunused⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgp.one_le, hgle⟩, hgp⟩, hgunused⟩

lemma c3_totient_succ_prime_of_le_14 {a : ℕ} (ha1 : 1 ≤ a) (ha14 : a ≤ 14) :
    (a.totient + 1).Prime := by
  have hdec : ∀ k ∈ Finset.Icc 1 14, (k.totient + 1).Prime := by decide
  exact hdec a (Finset.mem_Icc.mpr ⟨ha1, ha14⟩)

lemma c3_excess_mem_ge_15_and_composite {a : ℕ} (ha1 : 1 ≤ a)
    (hnot : ¬ (a.totient + 1).Prime) :
    15 ≤ a ∧ ¬ a.Prime := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact hnot (c3_totient_succ_prime_of_le_14 ha1 (by omega))
  · intro hp
    exact hnot (c3_totient_succ_prime_of_one_prime_or_twice_odd_prime (Or.inr (Or.inl hp)))

lemma c3_eight_le_totient_of_not_totient_succ_prime {a : ℕ} (ha1 : 1 ≤ a)
    (hnot : ¬ (a.totient + 1).Prime) :
    8 ≤ a.totient := by
  have h15 : 15 ≤ a := (c3_excess_mem_ge_15_and_composite ha1 hnot).1
  have heven : Even a.totient := Nat.totient_even (n := a) (by omega)
  have hpos : 0 < a.totient := Nat.totient_pos.mpr (by omega)
  rcases heven with ⟨m, hm⟩
  by_contra hlt
  have hm3 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm3 with rfl | rfl | rfl
  · apply hnot; rw [hm]; decide
  · apply hnot; rw [hm]; decide
  · apply hnot; rw [hm]; decide

lemma c3_excess_mem_not_twice_prime {a : ℕ} (ha1 : 1 ≤ a)
    (hnot : ¬ (a.totient + 1).Prime) {q : ℕ} (hq : q.Prime) :
    a ≠ 2 * q := by
  rintro rfl
  by_cases hq2 : q = 2
  · subst hq2
    exact hnot (c3_totient_succ_prime_of_le_14 (by omega) (by omega))
  · have hqgt : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
    exact hnot (c3_totient_succ_prime_of_one_prime_or_twice_odd_prime
      (Or.inr (Or.inr ⟨q, hq, hqgt, rfl⟩)))

lemma c3_f_eq_primeCounting_le_14_via_totient_succ {N : ℕ} (hN2 : 2 ≤ N) (hN14 : N ≤ 14) :
    Erdos49.f N = N.primeCounting := by
  refine c2_f_eq_primeCounting_of_card_le N ?_
  intro A hA_sub hA_mono
  refine c3_card_le_primeCounting_of_totient_succ_prime N hN2 A hA_sub hA_mono ?_
  intro a ha
  have haIcc := Finset.mem_Icc.mp (hA_sub ha)
  exact c3_totient_succ_prime_of_le_14 haIcc.1 (le_trans haIcc.2 hN14)

lemma c3_f_le_half_succ (N : ℕ) (hN : 2 ≤ N) :
    Erdos49.f N ≤ (N + 1) / 2 := by
  unfold Erdos49.f
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩ ?_
  · intro a ha
    exact False.elim (Finset.notMem_empty a (Finset.mem_coe.mp ha))
  rintro k ⟨A, hA_sub, hA_mono, rfl⟩
  have hcard : A.card = (A.image Nat.totient).card :=
    (Finset.card_image_of_injOn hA_mono.injOn).symm
  let S : Finset ℕ := insert 1 ((Finset.Icc 1 ((N - 1) / 2)).image (fun m => 2 * m))
  have himg_sub : A.image Nat.totient ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, haA, rfl⟩
    have haIcc := Finset.mem_Icc.mp (hA_sub haA)
    by_cases ha3 : 3 ≤ a
    · rcases Nat.totient_even (n := a) (by omega) with ⟨m, hm⟩
      have hpos : 0 < a.totient := Nat.totient_pos.mpr (by omega)
      have hlt : a.totient < a := Nat.totient_lt a (by omega)
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, ?_, by omega⟩)
      rw [Finset.mem_Icc]
      omega
    · have ha12 : a = 1 ∨ a = 2 := by omega
      rcases ha12 with rfl | rfl
      · rw [Nat.totient_one]
        exact Finset.mem_insert_self 1 _
      · rw [Nat.totient_prime Nat.prime_two]
        exact Finset.mem_insert_self 1 _
  have hle1 : (A.image Nat.totient).card ≤ S.card := Finset.card_le_card himg_sub
  have hle2 : S.card ≤ ((Finset.Icc 1 ((N - 1) / 2)).image (fun m => 2 * m)).card + 1 :=
    Finset.card_insert_le _ _
  have hle3 : ((Finset.Icc 1 ((N - 1) / 2)).image (fun m => 2 * m)).card ≤
      (Finset.Icc 1 ((N - 1) / 2)).card := Finset.card_image_le
  have hcardIcc : (Finset.Icc 1 ((N - 1) / 2)).card = (N - 1) / 2 := by
    rw [Nat.card_Icc]
    omega
  omega

lemma c3_f_eq_half_succ_of_le_8 {N : ℕ} (hN2 : 2 ≤ N) (hN8 : N ≤ 8) :
    Erdos49.f N = (N + 1) / 2 := by
  rw [c6_f_eq_primeCounting_upto_30 N hN2 (by omega)]
  have hdec : ∀ k ∈ Finset.Icc 2 8, k.primeCounting = (k + 1) / 2 := by decide
  exact hdec N (Finset.mem_Icc.mpr ⟨hN2, hN8⟩)

lemma c3_exists_optimal_set (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, StrictMonoOn Nat.totient ↑A ∧ A.card = Erdos49.f N := by
  let S : Set ℕ := {k | ∃ A ⊆ Finset.Icc 1 N, StrictMonoOn Nat.totient ↑A ∧ A.card = k}
  have hne : S.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro a ha
    exact False.elim (Finset.notMem_empty a (Finset.mem_coe.mp ha))
  have hbdd : BddAbove S := by
    refine ⟨N, ?_⟩
    rintro k ⟨A, hA_sub, _, rfl⟩
    have hle : A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA_sub
    rw [Nat.card_Icc] at hle
    omega
  exact Nat.sSup_mem hne hbdd

lemma c3_f_mono : Monotone Erdos49.f := by
  intro M N hMN
  rcases c3_exists_optimal_set M with ⟨A, hA_sub, hA_mono, hA_card⟩
  rw [← hA_card]
  exact c2_card_le_f (Finset.Subset.trans hA_sub (Finset.Icc_subset_Icc_right hMN)) hA_mono

lemma c3_f_succ_le (N : ℕ) : Erdos49.f (N + 1) ≤ Erdos49.f N + 1 := by
  rcases c3_exists_optimal_set (N + 1) with ⟨A, hA_sub, hA_mono, hA_card⟩
  have hsub' : A.erase (N + 1) ⊆ Finset.Icc 1 N := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxne, hxA⟩
    have hxIcc := Finset.mem_Icc.mp (hA_sub hxA)
    rw [Finset.mem_Icc]
    omega
  have hmono' : StrictMonoOn Nat.totient ↑(A.erase (N + 1)) :=
    hA_mono.mono (Finset.coe_subset.mpr (Finset.erase_subset (N + 1) A))
  have hcard_er : (A.erase (N + 1)).card ≤ Erdos49.f N := c2_card_le_f hsub' hmono'
  have hcard_le : A.card ≤ (A.erase (N + 1)).card + 1 := by
    by_cases hmem : N + 1 ∈ A
    · rw [Finset.card_erase_add_one hmem]
    · rw [Finset.erase_eq_of_notMem hmem]
      omega
  omega

lemma c3_f_add_le (N k : ℕ) : Erdos49.f (N + k) ≤ Erdos49.f N + k := by
  induction k with
  | zero => simp only [Nat.add_zero, le_refl]
  | succ k ih =>
    have h1 : Erdos49.f (N + (k + 1)) ≤ Erdos49.f (N + k) + 1 := by
      rw [← Nat.add_assoc]
      exact c3_f_succ_le (N + k)
    omega

lemma c3_f_sub_le {M N : ℕ} (hMN : M ≤ N) :
    Erdos49.f N ≤ Erdos49.f M + (N - M) := by
  have h1 := c3_f_add_le M (N - M)
  rw [Nat.add_sub_of_le hMN] at h1
  exact h1

lemma c3_primeCounting_le_half_succ (N : ℕ) (hN : 2 ≤ N) :
    N.primeCounting ≤ (N + 1) / 2 :=
  le_trans (c2_primeCounting_le_f N) (c3_f_le_half_succ N hN)

lemma c3_prime_gt_max_totient_succ_unused {A : Finset ℕ} (hne : A.Nonempty)
    (hA_mono : StrictMonoOn Nat.totient ↑A) {p : ℕ}
    (hp : (A.max' hne).totient + 1 < p) :
    ∀ a ∈ A, a.totient + 1 ≠ p := by
  intro a ha heq
  have hle : a ≤ A.max' hne := Finset.le_max' A a ha
  have htot : a.totient ≤ (A.max' hne).totient := by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact le_of_lt (hA_mono (Finset.mem_coe.mpr ha)
        (Finset.mem_coe.mpr (Finset.max'_mem A hne)) hlt)
    · exact le_refl _
  omega

lemma c3_card_le_primeCounting_of_excess_le_tail_primes
    (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ) (hne : A.Nonempty)
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_mono : StrictMonoOn Nat.totient ↑A)
    (htail : (A.filter (fun a => ¬ (a.totient + 1).Prime)).card ≤
      ((Finset.Ioc ((A.max' hne).totient + 1) N).filter Nat.Prime).card) :
    A.card ≤ N.primeCounting := by
  rw [c3_card_le_primeCounting_iff_excess_le_unused_primes N hN A hA_sub hA_mono]
  refine le_trans htail (Finset.card_le_card ?_)
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpIoc, hpPrime⟩
  rcases Finset.mem_Ioc.mp hpIoc with ⟨hgt, hleN⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpPrime.one_le, hleN⟩, hpPrime⟩, ?_⟩
  exact c3_prime_gt_max_totient_succ_unused hne hA_mono hgt

lemma c3_f_eq_primeCounting_iff_forall_excess_le_unused (N : ℕ) (hN : 2 ≤ N) :
    Erdos49.f N = N.primeCounting ↔
      ∀ A ⊆ Finset.Icc 1 N, StrictMonoOn Nat.totient ↑A →
        (A.filter (fun a => ¬ (a.totient + 1).Prime)).card ≤
          (((Finset.Icc 1 N).filter Nat.Prime).filter
            (fun p => ∀ a ∈ A, a.totient + 1 ≠ p)).card := by
  constructor
  · intro hf A hA_sub hA_mono
    rw [← c3_card_le_primeCounting_iff_excess_le_unused_primes N hN A hA_sub hA_mono, ← hf]
    exact c2_card_le_f hA_sub hA_mono
  · intro hall
    refine c2_f_eq_primeCounting_of_card_le N ?_
    intro A hA_sub hA_mono
    exact (c3_card_le_primeCounting_iff_excess_le_unused_primes N hN A hA_sub hA_mono).mpr
      (hall A hA_sub hA_mono)

lemma c3_totient_add_two_le_of_composite {c : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime) :
    c.totient + 2 ≤ c := by
  have h1 := c1_totient_add_sqrt_le c (by omega) hcomp
  have h2 : 2 ≤ Nat.sqrt c := Nat.le_sqrt.mpr (by omega)
  omega

lemma c3_composite_chain_card_le_primes_iff_excess_le_unused
    {N : ℕ} (C : Finset ℕ) (hneC : C.Nonempty)
    (hC_comp : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime)
    (hC_mono : StrictMonoOn Nat.totient ↑C)
    (hC_max : C.max' hneC = N) :
    C.card ≤ ((Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime).card ↔
      (C.filter (fun c => ¬ (c.totient + 1).Prime)).card ≤
        (((Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime).filter
          (fun p => ∀ c ∈ C, c.totient + 1 ≠ p)).card := by
  let P : Finset ℕ := (Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime
  let C₁ : Finset ℕ := C.filter (fun c => (c.totient + 1).Prime)
  let C₂ : Finset ℕ := C.filter (fun c => ¬ (c.totient + 1).Prime)
  let I : Finset ℕ := C₁.image (fun c => c.totient + 1)
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact (Finset.mem_filter.mp hc2).2 (Finset.mem_filter.mp hc1).2
  have hunion : C₁ ∪ C₂ = C := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, C₁, C₂]
    constructor
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    · intro hc
      by_cases hp : (c.totient + 1).Prime
      · exact Or.inl ⟨hc, hp⟩
      · exact Or.inr ⟨hc, hp⟩
  have hCsplit : C₁.card + C₂.card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hIcard : I.card = C₁.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    have haC : a ∈ (C : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1
    have hbC : b ∈ (C : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1
    exact hC_mono.injOn haC hbC (Nat.add_right_cancel hab)
  have hIsub : I ⊆ P := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, hc1, rfl⟩
    rcases Finset.mem_filter.mp hc1 with ⟨hcC, hcp⟩
    have hmin_le : C.min' hneC ≤ c := Finset.min'_le C c hcC
    have htot_ge : (C.min' hneC).totient ≤ c.totient := by
      rcases lt_or_eq_of_le hmin_le with hlt | rfl
      · exact le_of_lt (hC_mono (Finset.mem_coe.mpr (Finset.min'_mem C hneC))
          (Finset.mem_coe.mpr hcC) hlt)
      · exact le_refl _
    have hc_le : c ≤ N := hC_max ▸ Finset.le_max' C c hcC
    have hdrop : c.totient + 2 ≤ c :=
      c3_totient_add_two_le_of_composite (hC_comp c hcC).1 (hC_comp c hcC).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hcp⟩
  have hUeq : P.filter (fun p => ∀ c ∈ C, c.totient + 1 ≠ p) = P \ I := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hno⟩
      refine Finset.mem_sdiff.mpr ⟨hpP, ?_⟩
      intro hpI
      rcases Finset.mem_image.mp hpI with ⟨c, hc1, rfl⟩
      exact hno c (Finset.mem_filter.mp hc1).1 rfl
    · intro hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpnotI⟩
      refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
      intro c hcC heq
      apply hpnotI
      refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, ?_⟩, heq⟩
      rw [heq]
      exact (Finset.mem_filter.mp hpP).2
  have hUcard : (P.filter (fun p => ∀ c ∈ C, c.totient + 1 ≠ p)).card = P.card - I.card := by
    rw [hUeq, Finset.card_sdiff_of_subset hIsub]
  have hI_le_P : I.card ≤ P.card := Finset.card_le_card hIsub
  change C.card ≤ P.card ↔
    C₂.card ≤ (P.filter (fun p => ∀ c ∈ C, c.totient + 1 ≠ p)).card
  omega

lemma c3_composite_chain_card_le_primes_of_totient_succ_prime
    {N : ℕ} (C : Finset ℕ) (hneC : C.Nonempty)
    (hC_comp : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime)
    (hC_mono : StrictMonoOn Nat.totient ↑C)
    (hC_max : C.max' hneC = N)
    (hsucc : ∀ c ∈ C, (c.totient + 1).Prime) :
    C.card ≤ ((Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime).card := by
  rw [c3_composite_chain_card_le_primes_iff_excess_le_unused C hneC hC_comp hC_mono hC_max]
  have hempty : C.filter (fun c => ¬ (c.totient + 1).Prime) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro c hc
    exact not_not.mpr (hsucc c hc)
  rw [hempty, Finset.card_empty]
  exact Nat.zero_le _

lemma c3_minimal_counterexample_dichotomy_gt_30 {N : ℕ} (hN : 2 ≤ N)
    (hne : Erdos49.f N ≠ N.primeCounting)
    (hmin : ∀ M : ℕ, 2 ≤ M → M < N → Erdos49.f M = M.primeCounting) :
    30 < N ∧ ¬ N.Prime ∧
      ((∃ q : ℕ, q.Prime ∧ N = q ^ 2 ∧
          ∀ p : ℕ, p.Prime → ¬ (N.totient < p ∧ p < N)) ∨
       (∃ (C : Finset ℕ) (hneC : C.Nonempty),
          (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime) ∧
          StrictMonoOn Nat.totient ↑C ∧
          C.max' hneC = N ∧
          4 * N ≤ (N - (C.min' hneC).totient + 1) ^ 2 ∧
          ((Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime).card < C.card)) := by
  have hgt30 : 30 < N := by
    by_contra hle
    exact hne (c6_f_eq_primeCounting_upto_30 N hN (by omega))
  have hN_comp : ¬ N.Prime := by
    intro hNp
    exact hne (c3_f_eq_primeCounting_of_prime_step N hNp (by omega)
      (hmin (N - 1) (by omega) (by omega)))
  have hexA : ∃ A ⊆ Finset.Icc 1 N, StrictMonoOn Nat.totient ↑A ∧ N.primeCounting < A.card := by
    by_contra hall
    apply hne
    refine c2_f_eq_primeCounting_of_card_le N ?_
    intro A hA_sub hA_mono
    by_contra hgt
    exact hall ⟨A, hA_sub, hA_mono, Nat.lt_of_not_ge hgt⟩
  rcases hexA with ⟨A, hA_sub, hA_mono, hA_gt⟩
  have hexA2 : ∃ A' ⊆ Finset.Icc 2 N, StrictMonoOn Nat.totient ↑A' ∧ N.primeCounting < A'.card := by
    by_cases h1 : 1 ∈ A
    · have h2not : 2 ∉ A := by
        intro h2
        have hlt := hA_mono (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) (by omega)
        rw [Nat.totient_one, Nat.totient_prime Nat.prime_two] at hlt
        omega
      refine ⟨insert 2 (A.erase 1), ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [Finset.mem_Icc]; omega
        · rcases Finset.mem_erase.mp hx' with ⟨hx1, hxA⟩
          have hxIcc := Finset.mem_Icc.mp (hA_sub hxA)
          rw [Finset.mem_Icc]; omega
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
          · omega
          · rcases Finset.mem_erase.mp hb' with ⟨hb1, hbA⟩
            have hlt := hA_mono (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr hbA) (by
              have := Finset.mem_Icc.mp (hA_sub hbA); omega)
            rw [Nat.totient_one] at hlt
            rw [Nat.totient_prime Nat.prime_two]
            exact hlt
        · rcases Finset.mem_erase.mp ha' with ⟨ha1, haA⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
          · have haIcc := Finset.mem_Icc.mp (hA_sub haA)
            have ha2 : a ≠ 2 := fun h => h2not (h ▸ haA)
            omega
          · exact hA_mono (Finset.mem_coe.mpr haA)
              (Finset.mem_coe.mpr (Finset.mem_erase.mp hb').2) hab
      · have h2not_er : 2 ∉ A.erase 1 := fun h => h2not (Finset.mem_erase.mp h).2
        rw [Finset.card_insert_of_notMem h2not_er, Finset.card_erase_add_one h1]
        exact hA_gt
    · refine ⟨A, ?_, hA_mono, hA_gt⟩
      intro x hx
      have hxIcc := Finset.mem_Icc.mp (hA_sub hx)
      have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
      rw [Finset.mem_Icc]; omega
  rcases hexA2 with ⟨A', hA'_sub, hA'_mono, hA'_gt⟩
  have hNA' : N ∈ A' := by
    by_contra hNnot
    have hsub_prev : A' ⊆ Finset.Icc 1 (N - 1) := by
      intro x hx
      have hxIcc := Finset.mem_Icc.mp (hA'_sub hx)
      have hxN : x ≠ N := fun h => hNnot (h ▸ hx)
      rw [Finset.mem_Icc]; omega
    have hle1 : A'.card ≤ Erdos49.f (N - 1) := c2_card_le_f hsub_prev hA'_mono
    rw [hmin (N - 1) (by omega) (by omega)] at hle1
    have hmono_pi : (N - 1).primeCounting ≤ N.primeCounting :=
      Nat.monotone_primeCounting (by omega)
    omega
  rcases c6_exists_dense_composite_chain_of_minimal_counterexample N (by omega) hN_comp hmin
      A' hA'_sub hNA' hA'_mono hA'_gt with
    ⟨C, hneC, _, hC_comp, hC_mono, hC_max, hC_lt⟩
  refine ⟨hgt30, hN_comp, ?_⟩
  by_cases hcard1 : C.card = 1
  · have hmin_eq : C.min' hneC = N := by
      have hle : C.min' hneC ≤ C.max' hneC := Finset.min'_le C _ (Finset.max'_mem C hneC)
      rw [hC_max] at hle
      by_contra hne_min
      have hlt_min : C.min' hneC < N := lt_of_le_of_ne hle hne_min
      have hpair : ({C.min' hneC, N} : Finset ℕ) ⊆ C := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.min'_mem C hneC
        · rw [Finset.mem_singleton.mp hx', ← hC_max]
          exact Finset.max'_mem C hneC
      have hpair_card : ({C.min' hneC, N} : Finset ℕ).card = 2 :=
        Finset.card_pair (ne_of_lt hlt_min)
      have hle_card := Finset.card_le_card hpair
      omega
    have hno : ∀ p : ℕ, p.Prime → ¬ (N.totient < p ∧ p < N) := by
      intro p hp ⟨h1, h2⟩
      have hmem : p ∈ (Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime := by
        rw [hmin_eq, Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨h1, h2⟩, hp⟩
      have hpos : 0 < ((Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime).card :=
        Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    rcases c2_single_composite_no_prime_dichotomy (by omega) hN_comp hno with
      ⟨q, hq, hNq⟩ | hgap
    · exact Or.inl ⟨q, hq, hNq, hno⟩
    · refine Or.inr ⟨C, hneC, hC_comp, hC_mono, hC_max, ?_, hC_lt⟩
      rw [hmin_eq]
      exact hgap
  · have hmin_lt : C.min' hneC < N := by
      have hle : C.min' hneC ≤ C.max' hneC := Finset.min'_le C _ (Finset.max'_mem C hneC)
      rw [hC_max] at hle
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hCeq : C = {N} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have h1 : C.min' hneC ≤ x := Finset.min'_le C x hx
          have h2 : x ≤ C.max' hneC := Finset.le_max' C x hx
          omega
        · rintro rfl
          rw [← hC_max]
          exact Finset.max'_mem C hneC
      rw [hCeq, Finset.card_singleton] at hcard1
      exact hcard1 rfl
    have hmin_mem : C.min' hneC ∈ C := Finset.min'_mem C hneC
    have hN_mem : N ∈ C := hC_max ▸ Finset.max'_mem C hneC
    have htot_lt : (C.min' hneC).totient < N.totient :=
      hC_mono (Finset.mem_coe.mpr hmin_mem) (Finset.mem_coe.mpr hN_mem) hmin_lt
    have hgap : 4 * N ≤ (N - (C.min' hneC).totient + 1) ^ 2 :=
      c2_strictMono_totient_gap_lemma (hC_comp _ hmin_mem).1 (hC_comp _ hmin_mem).2
        hN_comp hmin_lt htot_lt
    exact Or.inr ⟨C, hneC, hC_comp, hC_mono, hC_max, hgap, hC_lt⟩

lemma c3_target_of_excess_le_unused_primes
    (h_ex : ∀ (N : ℕ), 2 ≤ N → ∀ A ⊆ Finset.Icc 1 N, StrictMonoOn Nat.totient ↑A →
      (A.filter (fun a => ¬ (a.totient + 1).Prime)).card ≤
        (((Finset.Icc 1 N).filter Nat.Prime).filter
          (fun p => ∀ a ∈ A, a.totient + 1 ≠ p)).card) :
    Erdos49PrimesMaximalTarget := by
  intro N hN
  refine c2_f_eq_primeCounting_of_card_le N ?_
  intro A hA_sub hA_mono
  exact (c3_card_le_primeCounting_iff_excess_le_unused_primes N hN A hA_sub hA_mono).mpr
    (h_ex N hN A hA_sub hA_mono)

lemma c3_target_iff_forall_excess_le_unused :
    Erdos49PrimesMaximalTarget ↔
      ∀ (N : ℕ), 2 ≤ N → ∀ A ⊆ Finset.Icc 1 N, StrictMonoOn Nat.totient ↑A →
        (A.filter (fun a => ¬ (a.totient + 1).Prime)).card ≤
          (((Finset.Icc 1 N).filter Nat.Prime).filter
            (fun p => ∀ a ∈ A, a.totient + 1 ≠ p)).card := by
  constructor
  · intro ht N hN
    exact (c3_f_eq_primeCounting_iff_forall_excess_le_unused N hN).mp (ht N hN)
  · exact c3_target_of_excess_le_unused_primes

lemma c3_target_of_excess_le_unused_primes_gt_30_composite_max
    (h_ex : ∀ (N : ℕ), 30 < N → ¬ N.Prime →
      ∀ A ⊆ Finset.Icc 2 N, N ∈ A → StrictMonoOn Nat.totient ↑A →
        (A.filter (fun a => ¬ (a.totient + 1).Prime)).card ≤
          (((Finset.Icc 1 N).filter Nat.Prime).filter
            (fun p => ∀ a ∈ A, a.totient + 1 ≠ p)).card) :
    Erdos49PrimesMaximalTarget := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases hle30 : N ≤ 30
    · exact c6_f_eq_primeCounting_upto_30 N hN hle30
    by_cases hNp : N.Prime
    · exact c3_f_eq_primeCounting_of_prime_step N hNp (by omega)
        (ih (N - 1) (by omega) (by omega))
    refine c2_f_eq_primeCounting_of_card_le N ?_
    intro A hA_sub hA_mono
    by_cases hNA : N ∈ A
    · by_cases h1 : 1 ∈ A
      · have h2not : 2 ∉ A := by
          intro h2
          have hlt := hA_mono (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) (by omega)
          rw [Nat.totient_one, Nat.totient_prime Nat.prime_two] at hlt
          omega
        let A' : Finset ℕ := insert 2 (A.erase 1)
        have hA'_sub2 : A' ⊆ Finset.Icc 2 N := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rw [Finset.mem_Icc]; omega
          · rcases Finset.mem_erase.mp hx' with ⟨hx1, hxA⟩
            have hxIcc := Finset.mem_Icc.mp (hA_sub hxA)
            rw [Finset.mem_Icc]; omega
        have hA'_sub1 : A' ⊆ Finset.Icc 1 N :=
          Finset.Subset.trans hA'_sub2 (Finset.Icc_subset_Icc_left (by omega))
        have hNA' : N ∈ A' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, hNA⟩)
        have hA'_mono : StrictMonoOn Nat.totient ↑A' := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha'
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
            · omega
            · rcases Finset.mem_erase.mp hb' with ⟨hb1, hbA⟩
              have hlt := hA_mono (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr hbA) (by
                have := Finset.mem_Icc.mp (hA_sub hbA); omega)
              rw [Nat.totient_one] at hlt
              rw [Nat.totient_prime Nat.prime_two]
              exact hlt
          · rcases Finset.mem_erase.mp ha' with ⟨ha1, haA⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
            · have haIcc := Finset.mem_Icc.mp (hA_sub haA)
              have ha2 : a ≠ 2 := fun h => h2not (h ▸ haA)
              omega
            · exact hA_mono (Finset.mem_coe.mpr haA)
                (Finset.mem_coe.mpr (Finset.mem_erase.mp hb').2) hab
        have hcard_eq : A'.card = A.card := by
          have h2not_er : 2 ∉ A.erase 1 := fun h => h2not (Finset.mem_erase.mp h).2
          rw [Finset.card_insert_of_notMem h2not_er, Finset.card_erase_add_one h1]
        rw [← hcard_eq, c3_card_le_primeCounting_iff_excess_le_unused_primes N hN A' hA'_sub1 hA'_mono]
        exact h_ex N (by omega) hNp A' hA'_sub2 hNA' hA'_mono
      · have hA_sub2 : A ⊆ Finset.Icc 2 N := by
          intro x hx
          have hxIcc := Finset.mem_Icc.mp (hA_sub hx)
          have hx1 : x ≠ 1 := fun h => h1 (h ▸ hx)
          rw [Finset.mem_Icc]; omega
        rw [c3_card_le_primeCounting_iff_excess_le_unused_primes N hN A hA_sub hA_mono]
        exact h_ex N (by omega) hNp A hA_sub2 hNA hA_mono
    · have hsub_prev : A ⊆ Finset.Icc 1 (N - 1) := by
        intro x hx
        have hxIcc := Finset.mem_Icc.mp (hA_sub hx)
        have hxN : x ≠ N := fun h => hNA (h ▸ hx)
        rw [Finset.mem_Icc]; omega
      have hle1 : A.card ≤ Erdos49.f (N - 1) := c2_card_le_f hsub_prev hA_mono
      rw [ih (N - 1) (by omega) (by omega)] at hle1
      exact le_trans hle1 (Nat.monotone_primeCounting (by omega))

lemma c3_target_of_oppermann_and_wide_chain_gt_30
    (h_opp : ∀ q : ℕ, q.Prime → 30 < q ^ 2 →
      ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2)
    (h_wide : ∀ (N : ℕ) (C : Finset ℕ) (hneC : C.Nonempty),
      30 < N → ¬ N.Prime →
      (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime) →
      StrictMonoOn Nat.totient ↑C →
      C.max' hneC = N →
      4 * N ≤ (N - (C.min' hneC).totient + 1) ^ 2 →
      C.card ≤ ((Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime).card) :
    Erdos49PrimesMaximalTarget := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_contra hne
    rcases c3_minimal_counterexample_dichotomy_gt_30 hN hne
        (fun M hM hMN => ih M hMN hM) with
      ⟨hgt30, hN_comp, hbranch⟩
    rcases hbranch with ⟨q, hq, hNq, hno⟩ | ⟨C, hneC, hC_comp, hC_mono, hC_max, hgap, hC_lt⟩
    · subst hNq
      have htot : (q ^ 2).totient = q ^ 2 - q := by
        rw [Nat.totient_prime_pow hq (by omega)]
        have hq1 : q ^ (2 - 1) = q := by simp only [Nat.reduceSub, pow_one]
        rw [hq1, sq]
        exact Nat.mul_sub_one q q
      rcases h_opp q hq hgt30 with ⟨p, hp, hlt1, hlt2⟩
      exact hno p hp ⟨htot.symm ▸ hlt1, hlt2⟩
    · have hle := h_wide N C hneC hgt30 hN_comp hC_comp hC_mono hC_max hgap
      omega

lemma c3_target_of_oppermann_nonprime_succ_and_wide_excess_gt_30
    (h_opp : ∀ q : ℕ, q.Prime → 7 ≤ q → ¬ (q ^ 2 - q + 1).Prime →
      ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2)
    (h_wide_ex : ∀ (N : ℕ) (C : Finset ℕ) (hneC : C.Nonempty),
      30 < N → ¬ N.Prime →
      (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime) →
      StrictMonoOn Nat.totient ↑C →
      C.max' hneC = N →
      4 * N ≤ (N - (C.min' hneC).totient + 1) ^ 2 →
      (C.filter (fun c => ¬ (c.totient + 1).Prime)).card ≤
        (((Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime).filter
          (fun p => ∀ c ∈ C, c.totient + 1 ≠ p)).card) :
    Erdos49PrimesMaximalTarget := by
  refine c3_target_of_oppermann_and_wide_chain_gt_30 ?_ ?_
  · intro q hq hgt30
    have hq7 : 7 ≤ q := by
      by_contra hlt
      have hq6 : q ≤ 6 := by omega
      have hqne6 : q ≠ 6 := by
        intro h6
        subst h6
        exact absurd hq (by decide)
      have hq5 : q ≤ 5 := by omega
      have hsq : q ^ 2 ≤ 25 := by nlinarith
      omega
    by_cases hp1 : (q ^ 2 - q + 1).Prime
    · refine ⟨q ^ 2 - q + 1, hp1, by omega, ?_⟩
      have hsq : 7 * q ≤ q ^ 2 := by nlinarith
      omega
    · exact h_opp q hq hq7 hp1
  · intro N C hneC hgt30 hN_comp hC_comp hC_mono hC_max hgap
    rw [c3_composite_chain_card_le_primes_iff_excess_le_unused C hneC hC_comp hC_mono hC_max]
    exact h_wide_ex N C hneC hgt30 hN_comp hC_comp hC_mono hC_max hgap

lemma c4_card_filter_prime_Icc_eq_primeCounting (n : ℕ) :
    ((Finset.Icc 1 n).filter Nat.Prime).card = n.primeCounting := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hle, hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.one_lt.le, Nat.lt_succ_iff.mp hlt⟩, hp⟩

lemma c4_card_le_f {N : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_mono : StrictMonoOn Nat.totient ↑A) :
    A.card ≤ Erdos49.f N := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro k ⟨B, hB_sub, _, rfl⟩
    exact Finset.card_le_card hB_sub
  · exact ⟨A, hA_sub, hA_mono, rfl⟩

lemma c4_primeCounting_le_f (N : ℕ) : N.primeCounting ≤ Erdos49.f N := by
  rw [← c4_card_filter_prime_Icc_eq_primeCounting N]
  apply c4_card_le_f (Finset.filter_subset _ _)
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  rw [Nat.totient_prime ha.2, Nat.totient_prime hb.2]
  have := ha.2.two_le
  have := hb.2.two_le
  omega

lemma c4_primeCounting_eq_pred_of_not_prime {n : ℕ} (_hn : 1 ≤ n) (hcomp : ¬ n.Prime) :
    n.primeCounting = (n - 1).primeCounting := by
  rw [← c4_card_filter_prime_Icc_eq_primeCounting n,
      ← c4_card_filter_prime_Icc_eq_primeCounting (n - 1)]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have hne : p ≠ n := fun h => hcomp (h ▸ hp)
    exact ⟨⟨h1, by omega⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨⟨h1, by omega⟩, hp⟩

lemma c4_primeCounting_split_of_not_prime {a M : ℕ} (haM : a < M) (hcomp : ¬ M.Prime) :
    a.primeCounting + ((Finset.Ioo a M).filter Nat.Prime).card = M.primeCounting := by
  rw [← c4_card_filter_prime_Icc_eq_primeCounting a,
      ← c4_card_filter_prime_Icc_eq_primeCounting M]
  have hdisj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime)
      ((Finset.Ioo a M).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hp1 hp2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
  constructor
  · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
    · exact ⟨⟨h1, by omega⟩, hp⟩
    · exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have hne : p ≠ M := fun h => hcomp (h ▸ hp)
    by_cases hle : p ≤ a
    · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩

lemma c4_card_filter_add_card_filter_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hp : p x
  · exact ⟨fun h => h.elim And.left And.left, fun hx => Or.inl ⟨hx, hp⟩⟩
  · exact ⟨fun h => h.elim And.left And.left, fun hx => Or.inr ⟨hx, hp⟩⟩

lemma c4_one_or_two_mem_of_optimal {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_mono : StrictMonoOn Nat.totient ↑A)
    (hA_opt : A.card = Erdos49.f N) :
    1 ∈ A ∨ 2 ∈ A := by
  by_contra h
  have h1 : 1 ∉ A := fun h1A => h (Or.inl h1A)
  have h2 : 2 ∉ A := fun h2A => h (Or.inr h2A)
  have hsub : insert 2 A ⊆ Finset.Icc 1 N := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · rw [Finset.mem_Icc]; omega
    · exact hA_sub hxA
  have hmono : StrictMonoOn Nat.totient ↑(insert 2 A) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
    · omega
    · have hyI := Finset.mem_Icc.mp (hA_sub hyA)
      have hyne1 : y ≠ 1 := fun heq => h1 (heq ▸ hyA)
      have hyne2 : y ≠ 2 := fun heq => h2 (heq ▸ hyA)
      have hev : 2 ∣ y.totient := even_iff_two_dvd.mp (Nat.totient_even (by omega))
      have hpos : 0 < y.totient := Nat.totient_pos.mpr (by omega)
      have h2tot : (2 : ℕ).totient = 1 := by decide
      obtain ⟨k, hk⟩ := hev
      omega
    · have hxI := Finset.mem_Icc.mp (hA_sub hxA)
      have hxne1 : x ≠ 1 := fun heq => h1 (heq ▸ hxA)
      omega
    · exact hA_mono hxA hyA hxy
  have hle := c4_card_le_f hsub hmono
  rw [Finset.card_insert_of_notMem h2, hA_opt] at hle
  omega

lemma c4_exists_optimal_set_Icc_two_mem_two {N : ℕ} (hN : 2 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 2 N ∧ 2 ∈ A ∧
      StrictMonoOn Nat.totient ↑A ∧ A.card = Erdos49.f N := by
  obtain ⟨A, hA_sub, hA_mono, hA_card⟩ := c3_exists_optimal_set N
  by_cases h1 : 1 ∈ A
  · have h2 : 2 ∉ A := by
      intro h2A
      have hlt := hA_mono h1 h2A (by decide : (1 : ℕ) < 2)
      have h12 : (1 : ℕ).totient = 1 ∧ (2 : ℕ).totient = 1 := by decide
      omega
    refine ⟨insert 2 (A.erase 1), ?_, Finset.mem_insert_self 2 _, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_Icc]
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · omega
      · obtain ⟨hxne1, hxA⟩ := Finset.mem_erase.mp hxE
        have hxI := Finset.mem_Icc.mp (hA_sub hxA)
        omega
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxE <;> rcases hy with rfl | hyE
      · omega
      · obtain ⟨hyne1, hyA⟩ := Finset.mem_erase.mp hyE
        have hyI := Finset.mem_Icc.mp (hA_sub hyA)
        have hlt := hA_mono h1 hyA (by omega)
        have h12 : (1 : ℕ).totient = 1 ∧ (2 : ℕ).totient = 1 := by decide
        omega
      · obtain ⟨hxne1, hxA⟩ := Finset.mem_erase.mp hxE
        have hxI := Finset.mem_Icc.mp (hA_sub hxA)
        omega
      · exact hA_mono (Finset.mem_of_mem_erase hxE) (Finset.mem_of_mem_erase hyE) hxy
    · have h2E : 2 ∉ A.erase 1 := fun h => h2 (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem h2E, Finset.card_erase_add_one h1, hA_card]
  · have h2 : 2 ∈ A := (c4_one_or_two_mem_of_optimal hN hA_sub hA_mono hA_card).resolve_left h1
    refine ⟨A, ?_, h2, hA_mono, hA_card⟩
    intro x hx
    have hxI := Finset.mem_Icc.mp (hA_sub hx)
    have hxne1 : x ≠ 1 := fun heq => h1 (heq ▸ hx)
    rw [Finset.mem_Icc]
    omega

lemma c4_f_prime_eq_pred_add_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Erdos49.f p = Erdos49.f (p - 1) + 1 := by
  apply le_antisymm
  · have hsucc := c3_f_succ_le (p - 1)
    have hpeq : p - 1 + 1 = p := by omega
    rwa [hpeq] at hsucc
  · obtain ⟨A, hA_sub, hA_mono, hA_card⟩ := c3_exists_optimal_set (p - 1)
    have hp_not_mem : p ∉ A := by
      intro hpA
      have hle := (Finset.mem_Icc.mp (hA_sub hpA)).2
      omega
    have htot_lt : ∀ a ∈ A, a.totient < p.totient := by
      intro a ha
      have haI := Finset.mem_Icc.mp (hA_sub ha)
      rw [Nat.totient_prime hp]
      by_cases ha1 : a = 1
      · subst ha1
        have h1 : (1 : ℕ).totient = 1 := by decide
        omega
      · have hlt : a.totient < a := Nat.totient_lt a (by omega)
        omega
    have hins_sub : insert p A ⊆ Finset.Icc 1 p := by
      intro x hx
      rw [Finset.mem_Icc]
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · omega
      · have hxI := Finset.mem_Icc.mp (hA_sub hxA)
        omega
    have hins_mono : StrictMonoOn Nat.totient ↑(insert p A) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
      · omega
      · have hyI := Finset.mem_Icc.mp (hA_sub hyA)
        omega
      · exact htot_lt x hxA
      · exact hA_mono hxA hyA hxy
    have hle := c4_card_le_f hins_sub hins_mono
    rw [Finset.card_insert_of_notMem hp_not_mem, hA_card] at hle
    exact hle

lemma c4_f_prime_eq_primeCounting_iff_pred {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Erdos49.f p = p.primeCounting ↔ Erdos49.f (p - 1) = (p - 1).primeCounting := by
  rw [c4_f_prime_eq_pred_add_one hp hp3, c3_primeCounting_prime_step hp]
  omega

lemma c4_totient_add_div_le {c d : ℕ} (hd : 2 ≤ d) (hdvd : d ∣ c) :
    c.totient + c / d ≤ c := by
  have hd_pos : 0 < d := by omega
  have hmul : d * (c / d) = c := Nat.mul_div_cancel' hdvd
  have hsub : (Finset.range (c / d)).image (fun j => d * j) ⊆
      (Finset.range c).filter (fun m => ¬ c.Coprime m) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · calc d * j < d * (c / d) := Nat.mul_lt_mul_of_pos_left hj hd_pos
        _ = c := hmul
    · intro hcop
      have h1 : d ∣ Nat.gcd c (d * j) := Nat.dvd_gcd hdvd (dvd_mul_right d j)
      rw [hcop.gcd_eq_one] at h1
      have h2 : d ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
      omega
  have hcard : c / d ≤ ((Finset.range c).filter (fun m => ¬ c.Coprime m)).card := by
    calc c / d = (Finset.range (c / d)).card := (Finset.card_range _).symm
      _ = ((Finset.range (c / d)).image (fun j => d * j)).card := by
        symm
        exact Finset.card_image_of_injective _ (fun a b hab =>
          Nat.eq_of_mul_eq_mul_left hd_pos hab)
      _ ≤ ((Finset.range c).filter (fun m => ¬ c.Coprime m)).card :=
        Finset.card_le_card hsub
  have hsum := c4_card_filter_add_card_filter_not (Finset.range c) c.Coprime
  rw [Finset.card_range] at hsum
  have htot : c.totient = ((Finset.range c).filter c.Coprime).card := rfl
  omega

lemma c4_totient_add_sqrt_le_of_composite
    {c : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime) :
    c.totient + c.sqrt ≤ c := by
  have hp : c.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : c.minFac ∣ c := Nat.minFac_dvd c
  have hpk : c.minFac * (c / c.minFac) = c := Nat.mul_div_cancel' hp_dvd
  have hk_pos : 0 < c / c.minFac :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
  have hk_ne1 : c / c.minFac ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hpk
    exact hcomp (hpk ▸ hp)
  have hk2 : 2 ≤ c / c.minFac := by omega
  have hp_le_k : c.minFac ≤ c / c.minFac :=
    Nat.minFac_le_of_dvd hk2 ⟨c.minFac, by rw [mul_comm, hpk]⟩
  have hsqrt_le : c.sqrt ≤ c / c.minFac := by
    by_contra hlt
    have hlt' : c / c.minFac + 1 ≤ c.sqrt := by omega
    have h1 : (c / c.minFac) * (c / c.minFac) < (c / c.minFac + 1) * (c / c.minFac + 1) := by
      rw [Nat.succ_mul, Nat.mul_succ]; omega
    have h2 : (c / c.minFac + 1) * (c / c.minFac + 1) ≤ c.sqrt * c.sqrt :=
      Nat.mul_le_mul hlt' hlt'
    have h3 : c.sqrt * c.sqrt ≤ c := Nat.sqrt_le c
    have h4 : c ≤ (c / c.minFac) * (c / c.minFac) := calc
      c = c.minFac * (c / c.minFac) := hpk.symm
      _ ≤ (c / c.minFac) * (c / c.minFac) := Nat.mul_le_mul_right (c / c.minFac) hp_le_k
    omega
  have hdiv : c.totient + c / c.minFac ≤ c := c4_totient_add_div_le hp.two_le hp_dvd
  omega

lemma c4_totient_add_sqrt_eq_iff_prime_sq
    {c : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime) :
    c.totient + c.sqrt = c ↔ ∃ q : ℕ, q.Prime ∧ c = q ^ 2 := by
  constructor
  · intro heq
    have hp : c.minFac.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : c.minFac ∣ c := Nat.minFac_dvd c
    have hpk : c.minFac * (c / c.minFac) = c := Nat.mul_div_cancel' hp_dvd
    have hk_pos : 0 < c / c.minFac :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
    have hk_ne1 : c / c.minFac ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hpk
      exact hcomp (hpk ▸ hp)
    have hk2 : 2 ≤ c / c.minFac := by omega
    have hp_le_k : c.minFac ≤ c / c.minFac :=
      Nat.minFac_le_of_dvd hk2 ⟨c.minFac, by rw [mul_comm, hpk]⟩
    have hdiv : c.totient + c / c.minFac ≤ c := c4_totient_add_div_le hp.two_le hp_dvd
    have hk_le_sqrt : c / c.minFac ≤ c.sqrt := by omega
    have hsq_le : (c / c.minFac) * (c / c.minFac) ≤ c.minFac * (c / c.minFac) := calc
      (c / c.minFac) * (c / c.minFac) ≤ c.sqrt * c.sqrt := Nat.mul_le_mul hk_le_sqrt hk_le_sqrt
      _ ≤ c := Nat.sqrt_le c
      _ = c.minFac * (c / c.minFac) := hpk.symm
    have hk_le_p : c / c.minFac ≤ c.minFac :=
      Nat.le_of_mul_le_mul_right hsq_le hk_pos
    have hpeq : c.minFac = c / c.minFac := le_antisymm hp_le_k hk_le_p
    refine ⟨c.minFac, hp, ?_⟩
    calc c = c.minFac * (c / c.minFac) := hpk.symm
      _ = c.minFac * c.minFac := by rw [← hpeq]
      _ = c.minFac ^ 2 := (sq c.minFac).symm
  · rintro ⟨q, hq, rfl⟩
    have hsqrt : (q ^ 2).sqrt = q := by
      rw [sq]
      exact Nat.sqrt_eq q
    have htot : (q ^ 2).totient = q ^ 2 - q := by
      rw [Nat.totient_prime_pow hq (by decide : 0 < 2)]
      simp only [Nat.reduceSub, pow_one]
      rw [sq, Nat.mul_sub_left_distrib, mul_one]
    have hle : q ≤ q ^ 2 := by
      rw [sq]
      calc q = q * 1 := (mul_one q).symm
        _ ≤ q * q := Nat.mul_le_mul_left q hq.pos
    rw [htot, hsqrt]
    omega

lemma c4_totient_add_sqrt_lt_of_composite_not_prime_sq
    {c : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime)
    (hnsq : ∀ q : ℕ, q.Prime → c ≠ q ^ 2) :
    c.totient + c.sqrt < c := by
  have hle := c4_totient_add_sqrt_le_of_composite hc hcomp
  have hne : c.totient + c.sqrt ≠ c := by
    intro heq
    obtain ⟨q, hq, hcq⟩ := (c4_totient_add_sqrt_eq_iff_prime_sq hc hcomp).mp heq
    exact hnsq q hq hcq
  omega

lemma c4_totient_add_two_sqrt_le_succ_of_composite_not_prime_sq
    {c : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime)
    (hnsq : ∀ q : ℕ, q.Prime → c ≠ q ^ 2) :
    c.totient + 2 * c.sqrt ≤ c + 1 := by
  set p := c.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ c := Nat.minFac_dvd c
  set k := c / p
  have hpk : p * k = c := Nat.mul_div_cancel' hp_dvd
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
  have hk_ne1 : k ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hpk
    exact hcomp (hpk ▸ hp)
  have hk2 : 2 ≤ k := by omega
  have hp_le_k : p ≤ k := Nat.minFac_le_of_dvd hk2 ⟨p, by rw [mul_comm, hpk]⟩
  have hp_ne_k : p ≠ k := by
    intro heq
    exact hnsq p hp (by rw [sq, ← hpk, heq])
  by_cases hpdvd : p ∣ k
  · set m := k / p
    have hpm : p * m = k := Nat.mul_div_cancel' hpdvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hk_pos hpdvd) hp.pos
    have hm_ne1 : m ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hpm
      omega
    have hm2 : 2 ≤ m := by omega
    have hm_dvd_c : m ∣ c := ⟨p * p, by rw [← hpk, ← hpm]; ring⟩
    have hp_le_m : p ≤ m := Nat.minFac_le_of_dvd hm2 hm_dvd_c
    have hdiv : c.totient + k ≤ c := c4_totient_add_div_le hp.two_le hp_dvd
    by_cases hm4 : 4 ≤ m
    · have hsq : (2 * c.sqrt) * (2 * c.sqrt) ≤ k * k := by
        calc (2 * c.sqrt) * (2 * c.sqrt)
            = 4 * (c.sqrt * c.sqrt) := by ring
          _ ≤ 4 * c := Nat.mul_le_mul_left 4 (Nat.sqrt_le c)
          _ = 4 * (p * (p * m)) := by rw [← hpk, ← hpm]
          _ = (p * p) * (4 * m) := by ring
          _ ≤ (p * p) * (m * m) := Nat.mul_le_mul_left (p * p) (Nat.mul_le_mul_right m hm4)
          _ = (p * m) * (p * m) := by ring
          _ = k * k := by rw [hpm]
      have h2s : 2 * c.sqrt ≤ k := by
        by_contra hgt
        have hlt : k < 2 * c.sqrt := by omega
        have hlt2 : k * k < (2 * c.sqrt) * (2 * c.sqrt) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
        omega
      omega
    · have hpm_cases : (p = 2 ∧ m = 2) ∨ (p = 2 ∧ m = 3) ∨ (p = 3 ∧ m = 3) := by
        have hp2 := hp.two_le
        omega
      rcases hpm_cases with ⟨hp2, hm2'⟩ | ⟨hp2, hm3⟩ | ⟨hp3, hm3⟩
      · have hk4 : k = 4 := by rw [← hpm, hp2, hm2']
        have hc8 : c = 8 := by rw [← hpk, hp2, hk4]
        have hs : c.sqrt < 3 := Nat.sqrt_lt'.mpr (by omega)
        omega
      · have hk6 : k = 6 := by rw [← hpm, hp2, hm3]
        have hc12 : c = 12 := by rw [← hpk, hp2, hk6]
        have hs : c.sqrt < 4 := Nat.sqrt_lt'.mpr (by omega)
        omega
      · have hk9 : k = 9 := by rw [← hpm, hp3, hm3]
        have hc27 : c = 27 := by rw [← hpk, hp3, hk9]
        have hs : c.sqrt < 6 := Nat.sqrt_lt'.mpr (by omega)
        have htot27 : c.totient = 18 := by
          have hpow : c = 3 ^ 3 := by omega
          rw [hpow, Nat.totient_prime_pow Nat.prime_three (by decide : 0 < 3)]
          decide
        omega
  · have hcop : p.Coprime k := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpdvd
    have htot_c : c.totient = (p - 1) * k.totient := by
      rw [← hpk, Nat.totient_mul hcop, Nat.totient_prime hp]
    have hktot : k.totient ≤ k - 1 := by
      have := Nat.totient_lt k (by omega)
      omega
    have htot_le : c.totient ≤ (p - 1) * (k - 1) := by
      rw [htot_c]
      exact Nat.mul_le_mul_left (p - 1) hktot
    have hmul_id : (p - 1) * (k - 1) + (p + k) = c + 1 := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hk1 : 1 ≤ k := hk_pos
      zify [hp1, hk1]
      have hpk_z : (p : ℤ) * (k : ℤ) = (c : ℤ) := by exact_mod_cast hpk
      nlinarith
    have hamgm : (2 * c.sqrt) * (2 * c.sqrt) ≤ (p + k) * (p + k) := by
      have h1 : 4 * (c.sqrt * c.sqrt) ≤ 4 * (p * k) := by
        rw [hpk]
        exact Nat.mul_le_mul_left 4 (Nat.sqrt_le c)
      have h2 : 4 * (p * k) ≤ (p + k) * (p + k) := by
        zify
        nlinarith [sq_nonneg ((p : ℤ) - (k : ℤ))]
      calc (2 * c.sqrt) * (2 * c.sqrt) = 4 * (c.sqrt * c.sqrt) := by ring
        _ ≤ (p + k) * (p + k) := le_trans h1 h2
    have h2s : 2 * c.sqrt ≤ p + k := by
      by_contra hgt
      have hlt : p + k < 2 * c.sqrt := by omega
      have hlt2 : (p + k) * (p + k) < (2 * c.sqrt) * (2 * c.sqrt) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    omega

lemma c4_composite_totient_le_prime_totient_of_gap_lt_sqrt
    {p c : ℕ} (hp : p.Prime) (hc : 4 ≤ c) (hcomp : ¬ c.Prime)
    (hgap : c < p + c.sqrt) :
    c.totient ≤ p.totient := by
  have hdrop := c4_totient_add_sqrt_le_of_composite hc hcomp
  rw [Nat.totient_prime hp]
  have := hp.two_le
  omega

lemma c4_prime_lt_composite_gap_ge_sqrt_of_strictMono
    {A : Finset ℕ} (hA_mono : StrictMonoOn Nat.totient ↑A)
    {p c : ℕ} (hpA : p ∈ A) (hcA : c ∈ A)
    (hp : p.Prime) (hc : 4 ≤ c) (hcomp : ¬ c.Prime) (hlt : p < c) :
    p + c.sqrt ≤ c := by
  by_contra hgap
  have hle := c4_composite_totient_le_prime_totient_of_gap_lt_sqrt hp hc hcomp (by omega)
  have hlt_tot := hA_mono hpA hcA hlt
  omega

lemma c4_prime_lt_composite_not_sq_gap_ge_two_sqrt_of_strictMono
    {A : Finset ℕ} (hA_mono : StrictMonoOn Nat.totient ↑A)
    {p c : ℕ} (hpA : p ∈ A) (hcA : c ∈ A)
    (hp : p.Prime) (hc : 4 ≤ c) (hcomp : ¬ c.Prime)
    (hnsq : ∀ q : ℕ, q.Prime → c ≠ q ^ 2) (hlt : p < c) :
    p + 2 * c.sqrt ≤ c + 1 := by
  have hdrop := c4_totient_add_two_sqrt_le_succ_of_composite_not_prime_sq hc hcomp hnsq
  have htot := hA_mono hpA hcA hlt
  rw [Nat.totient_prime hp] at htot
  have := hp.two_le
  omega

lemma c4_composite_chain_card_le_half_totient_span
    {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, 4 ≤ c)
    (hmono : StrictMonoOn Nat.totient ↑C) :
    2 * (C.card - 1) ≤ (C.max' hne).totient - (C.min' hne).totient := by
  have heven : ∀ c ∈ C, 2 ∣ c.totient := fun c hc =>
    even_iff_two_dvd.mp (Nat.totient_even (by have := hC c hc; omega))
  have hinj : Set.InjOn (fun (c : ℕ) => c.totient / 2) (C : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    rw [Finset.mem_coe] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have htot := hmono ha hb hlt
      obtain ⟨ka, hka⟩ := heven a ha
      obtain ⟨kb, hkb⟩ := heven b hb
      omega
    · rfl
    · have htot := hmono hb ha hgt
      obtain ⟨ka, hka⟩ := heven a ha
      obtain ⟨kb, hkb⟩ := heven b hb
      omega
  have hsub : C.image (fun c => c.totient / 2) ⊆
      Finset.Icc ((C.min' hne).totient / 2) ((C.max' hne).totient / 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    rw [Finset.mem_Icc]
    have hlo : (C.min' hne).totient ≤ c.totient := by
      rcases eq_or_lt_of_le (C.min'_le c hc) with heq | hlt
      · exact le_of_eq (congrArg Nat.totient heq)
      · exact (hmono (C.min'_mem hne) hc hlt).le
    have hhi : c.totient ≤ (C.max' hne).totient := by
      rcases eq_or_lt_of_le (C.le_max' c hc) with heq | hlt
      · exact le_of_eq (congrArg Nat.totient heq)
      · exact (hmono hc (C.max'_mem hne) hlt).le
    exact ⟨Nat.div_le_div_right hlo, Nat.div_le_div_right hhi⟩
  have hcard : C.card ≤
      (Finset.Icc ((C.min' hne).totient / 2) ((C.max' hne).totient / 2)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hmin_le_max : (C.min' hne).totient ≤ (C.max' hne).totient := by
    rcases eq_or_lt_of_le (C.min'_le _ (C.max'_mem hne)) with heq | hlt
    · exact le_of_eq (congrArg Nat.totient heq)
    · exact (hmono (C.min'_mem hne) (C.max'_mem hne) hlt).le
  obtain ⟨k₁, hk₁⟩ := heven (C.min' hne) (C.min'_mem hne)
  obtain ⟨k₂, hk₂⟩ := heven (C.max' hne) (C.max'_mem hne)
  have hcard_pos : 1 ≤ C.card := Finset.Nonempty.card_pos hne
  omega

lemma c4_composite_chain_card_le_half_sub_sqrt
    {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime)
    (hmono : StrictMonoOn Nat.totient ↑C) :
    2 * (C.card - 1) + (C.max' hne).sqrt ≤ C.max' hne - (C.min' hne).totient := by
  have hspan := c4_composite_chain_card_le_half_totient_span hne (fun c hc => (hC c hc).1) hmono
  have hmax := hC (C.max' hne) (C.max'_mem hne)
  have hdrop := c4_totient_add_sqrt_le_of_composite hmax.1 hmax.2
  have hmin_le_max : (C.min' hne).totient ≤ (C.max' hne).totient := by
    rcases eq_or_lt_of_le (C.min'_le _ (C.max'_mem hne)) with heq | hlt
    · exact le_of_eq (congrArg Nat.totient heq)
    · exact (hmono (C.min'_mem hne) (C.max'_mem hne) hlt).le
  omega

lemma c4_two_mul_card_le_span_of_composite_chain
    {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime)
    (hmono : StrictMonoOn Nat.totient ↑C) :
    2 * C.card ≤ C.max' hne - (C.min' hne).totient := by
  have h := c4_composite_chain_card_le_half_sub_sqrt hne hC hmono
  have hmax4 : 4 ≤ C.max' hne := (hC (C.max' hne) (C.max'_mem hne)).1
  have hsqrt2 : 2 ≤ (C.max' hne).sqrt := by
    rw [Nat.le_sqrt]
    omega
  have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos hne
  omega

lemma c4_composite_chain_totient_succ_prime_le_gap_primes
    {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime)
    (hmono : StrictMonoOn Nat.totient ↑C) :
    (C.filter (fun c => (c.totient + 1).Prime)).card ≤
      ((Finset.Ioo (C.min' hne).totient (C.max' hne)).filter Nat.Prime).card := by
  have hinj : Set.InjOn (fun c : ℕ => c.totient + 1)
      ↑(C.filter (fun c => (c.totient + 1).Prime)) := by
    intro a ha b hb hab
    dsimp only at hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have := hmono ha.1 hb.1 hlt; omega
    · rfl
    · have := hmono hb.1 ha.1 hgt; omega
  have hsub : (C.filter (fun c => (c.totient + 1).Prime)).image (fun c => c.totient + 1) ⊆
      (Finset.Ioo (C.min' hne).totient (C.max' hne)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    obtain ⟨hcC, hcp⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_filter, Finset.mem_Ioo]
    have hlo : (C.min' hne).totient ≤ c.totient := by
      rcases eq_or_lt_of_le (C.min'_le c hcC) with heq | hlt
      · exact le_of_eq (congrArg Nat.totient heq)
      · exact (hmono (C.min'_mem hne) hcC hlt).le
    have hdrop := c3_totient_add_two_le_of_composite (hC c hcC).1 (hC c hcC).2
    have hhi : c ≤ C.max' hne := C.le_max' c hcC
    exact ⟨⟨by omega, by omega⟩, hcp⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

lemma c4_totient_le_half_of_even {N : ℕ} (heven : 2 ∣ N) :
    N.totient ≤ N / 2 := by
  have h1 := c4_totient_add_div_le (le_refl 2) heven
  have h2 : 2 * (N / 2) = N := Nat.mul_div_cancel' heven
  omega

lemma c4_exists_prime_in_totient_gap_of_two_mul_totient_le
    {N : ℕ} (hN : 4 ≤ N) (hcomp : ¬ N.Prime) (htot : 2 * N.totient ≤ N) :
    ∃ p : ℕ, p.Prime ∧ N.totient < p ∧ p < N := by
  have hpos : N.totient ≠ 0 := (Nat.totient_pos.mpr (by omega)).ne'
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul N.totient hpos
  have hp_ne : p ≠ N := fun h => hcomp (h ▸ hp)
  exact ⟨p, hp, hgt, by omega⟩

lemma c4_exists_prime_in_totient_gap_of_even
    {N : ℕ} (hN : 4 ≤ N) (heven : 2 ∣ N) :
    ∃ p : ℕ, p.Prime ∧ N.totient < p ∧ p < N := by
  have htot : N.totient ≤ N / 2 := c4_totient_le_half_of_even heven
  have hmul : 2 * (N / 2) = N := Nat.mul_div_cancel' heven
  have hcomp : ¬ N.Prime := by
    intro hNp
    have h2 : 2 = N := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hNp).mp heven
    omega
  exact c4_exists_prime_in_totient_gap_of_two_mul_totient_le hN hcomp (by omega)

lemma c4_totient_le_div_mul_totient {d N : ℕ} (hd : 0 < d) (hdvd : d ∣ N) :
    N.totient ≤ (N / d) * d.totient := by
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  let f : ℕ → ℕ × ℕ := fun m => (m / d, m % d)
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : a / d = b / d := congrArg Prod.fst hab
    have h2 : a % d = b % d := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a d, ← Nat.div_add_mod b d, h1, h2]
  have hsub : ((Finset.range N).filter N.Coprime).image f ⊆
      (Finset.range (N / d)) ×ˢ ((Finset.range d).filter d.Coprime) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt m hd, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hd, mul_comm, hmul]
      exact hm.1
    · rw [Nat.coprime_iff_gcd_eq_one]
      have hg_dvd_d : Nat.gcd d (m % d) ∣ d := Nat.gcd_dvd_left d (m % d)
      have hg_dvd_mod : Nat.gcd d (m % d) ∣ m % d := Nat.gcd_dvd_right d (m % d)
      have hg_dvd_m : Nat.gcd d (m % d) ∣ m := by
        have hsum_dvd : Nat.gcd d (m % d) ∣ d * (m / d) + m % d :=
          dvd_add (dvd_mul_of_dvd_left hg_dvd_d (m / d)) hg_dvd_mod
        rwa [Nat.div_add_mod m d] at hsum_dvd
      have hg_dvd_N : Nat.gcd d (m % d) ∣ N := dvd_trans hg_dvd_d hdvd
      have hg_dvd_1 : Nat.gcd d (m % d) ∣ 1 := by
        rw [← hm.2.gcd_eq_one]
        exact Nat.dvd_gcd hg_dvd_N hg_dvd_m
      exact Nat.eq_one_of_dvd_one hg_dvd_1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range] at hcard
  exact hcard

lemma c4_totient_mul_prime_le_of_dvd {p N : ℕ} (hp : p.Prime) (hdvd : p ∣ N) :
    p * N.totient ≤ (p - 1) * N := by
  have hle := c4_totient_le_div_mul_totient hp.pos hdvd
  rw [Nat.totient_prime hp] at hle
  have hmul : p * (N / p) = N := Nat.mul_div_cancel' hdvd
  calc p * N.totient ≤ p * ((N / p) * (p - 1)) := Nat.mul_le_mul_left p hle
    _ = (p * (N / p)) * (p - 1) := (mul_assoc p (N / p) (p - 1)).symm
    _ = N * (p - 1) := by rw [hmul]
    _ = (p - 1) * N := mul_comm N (p - 1)

lemma c4_totient_mul_prime_prod_le_of_dvd
    {p₁ p₂ N : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (h1 : p₁ ∣ N) (h2 : p₂ ∣ N) :
    p₁ * p₂ * N.totient ≤ (p₁ - 1) * (p₂ - 1) * N := by
  have hcop : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hdvd : p₁ * p₂ ∣ N := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hle := c4_totient_le_div_mul_totient (Nat.mul_pos hp₁.pos hp₂.pos) hdvd
  rw [Nat.totient_mul hcop, Nat.totient_prime hp₁, Nat.totient_prime hp₂] at hle
  have hmul : (p₁ * p₂) * (N / (p₁ * p₂)) = N := Nat.mul_div_cancel' hdvd
  calc p₁ * p₂ * N.totient
      ≤ p₁ * p₂ * ((N / (p₁ * p₂)) * ((p₁ - 1) * (p₂ - 1))) :=
        Nat.mul_le_mul_left (p₁ * p₂) hle
    _ = (p₁ * p₂ * (N / (p₁ * p₂))) * ((p₁ - 1) * (p₂ - 1)) := by ring
    _ = N * ((p₁ - 1) * (p₂ - 1)) := by rw [hmul]
    _ = (p₁ - 1) * (p₂ - 1) * N := by ring

lemma c4_exists_prime_in_totient_gap_of_dvd_two_mul_totient_le
    {d N : ℕ} (hd : 2 ≤ d) (hN : 4 ≤ N) (hcomp : ¬ N.Prime) (hdvd : d ∣ N)
    (hdtot : 2 * d.totient ≤ d) :
    ∃ p : ℕ, p.Prime ∧ N.totient < p ∧ p < N := by
  have hle := c4_totient_le_div_mul_totient (by omega) hdvd
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  have h2tot : 2 * N.totient ≤ N := calc
    2 * N.totient ≤ 2 * ((N / d) * d.totient) := Nat.mul_le_mul_left 2 hle
    _ = (N / d) * (2 * d.totient) := mul_left_comm 2 (N / d) d.totient
    _ ≤ (N / d) * d := Nat.mul_le_mul_left (N / d) hdtot
    _ = N := by rw [mul_comm, hmul]
  exact c4_exists_prime_in_totient_gap_of_two_mul_totient_le hN hcomp h2tot

lemma c4_exists_prime_in_totient_gap_of_105_dvd
    {N : ℕ} (hN : 4 ≤ N) (hdvd : 105 ∣ N) :
    ∃ p : ℕ, p.Prime ∧ N.totient < p ∧ p < N := by
  have hcomp : ¬ N.Prime := by
    intro hNp
    have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 105) hdvd
    have h3eq : 3 = N := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hNp).mp h3
    have hle : 105 ≤ N := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdtot : 2 * (105 : ℕ).totient ≤ 105 := by decide
  exact c4_exists_prime_in_totient_gap_of_dvd_two_mul_totient_le
    (by decide : 2 ≤ 105) hN hcomp hdvd hdtot

lemma c4_exists_prime_in_totient_gap_of_15_mul_prime_dvd
    {p N : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hp13 : p ≤ 13)
    (hN : 4 ≤ N) (h3 : 3 ∣ N) (h5 : 5 ∣ N) (hpN : p ∣ N) :
    ∃ q : ℕ, q.Prime ∧ N.totient < q ∧ q < N := by
  have h15 : 15 ∣ N := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
  have hnot_dvd : ¬ p ∣ 15 := by
    intro hdvd
    have hmul : p ∣ 3 * 5 := hdvd
    rcases hp.dvd_mul.mp hmul with h3p | h5p
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3p; omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h5p; omega
  have hcop15p : Nat.Coprime 15 p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnot_dvd).symm
  have h15p : 15 * p ∣ N := hcop15p.mul_dvd_of_dvd_of_dvd h15 hpN
  have hcomp : ¬ N.Prime := by
    intro hNp
    have h3eq : 3 = N := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hNp).mp h3
    have hle : 15 * p ≤ N := Nat.le_of_dvd (by omega) h15p
    omega
  have hdtot : 2 * (15 * p).totient ≤ 15 * p := by
    rw [Nat.totient_mul hcop15p, Nat.totient_prime hp]
    have h15tot : (15 : ℕ).totient = 8 := by decide
    rw [h15tot]
    omega
  exact c4_exists_prime_in_totient_gap_of_dvd_two_mul_totient_le
    (by omega : 2 ≤ 15 * p) hN hcomp h15p hdtot

lemma c4_exists_prime_in_totient_gap_of_3003_dvd
    {N : ℕ} (hN : 4 ≤ N) (hdvd : 3003 ∣ N) :
    ∃ p : ℕ, p.Prime ∧ N.totient < p ∧ p < N := by
  have hcomp : ¬ N.Prime := by
    intro hNp
    have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 3003) hdvd
    have h3eq : 3 = N := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hNp).mp h3
    have hle : 3003 ≤ N := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdtot : 2 * (3003 : ℕ).totient ≤ 3003 := by
    have h1 : (3003 : ℕ) = 3 * (7 * (11 * 13)) := by decide
    rw [h1,
      Nat.totient_mul (by decide : Nat.Coprime 3 (7 * (11 * 13))),
      Nat.totient_mul (by decide : Nat.Coprime 7 (11 * 13)),
      Nat.totient_mul (by decide : Nat.Coprime 11 13),
      Nat.totient_prime (by decide : Nat.Prime 3),
      Nat.totient_prime (by decide : Nat.Prime 7),
      Nat.totient_prime (by decide : Nat.Prime 11),
      Nat.totient_prime (by decide : Nat.Prime 13)]
    decide
  exact c4_exists_prime_in_totient_gap_of_dvd_two_mul_totient_le
    (by decide : 2 ≤ 3003) hN hcomp hdvd hdtot

lemma c4_no_prime_in_totient_gap_implies_lt_two_mul_totient
    {N : ℕ} (hN : 4 ≤ N) (hcomp : ¬ N.Prime)
    (hno : ∀ p : ℕ, p.Prime → N.totient < p → N ≤ p) :
    N < 2 * N.totient ∧ ¬ 2 ∣ N ∧ ¬ 105 ∣ N ∧ ¬ 3003 ∣ N := by
  have hlt : N < 2 * N.totient := by
    by_contra hle
    obtain ⟨p, hp, h1, h2⟩ :=
      c4_exists_prime_in_totient_gap_of_two_mul_totient_le hN hcomp (by omega)
    have := hno p hp h1
    omega
  have hnot2 : ¬ 2 ∣ N := by
    intro h2
    obtain ⟨p, hp, h1, h2'⟩ := c4_exists_prime_in_totient_gap_of_even hN h2
    have := hno p hp h1
    omega
  have hnot105 : ¬ 105 ∣ N := by
    intro h105
    obtain ⟨p, hp, h1, h2'⟩ := c4_exists_prime_in_totient_gap_of_105_dvd hN h105
    have := hno p hp h1
    omega
  have hnot3003 : ¬ 3003 ∣ N := by
    intro h3003
    obtain ⟨p, hp, h1, h2'⟩ := c4_exists_prime_in_totient_gap_of_3003_dvd hN h3003
    have := hno p hp h1
    omega
  exact ⟨hlt, hnot2, hnot105, hnot3003⟩

lemma c4_semiprime_wide_gap_condition
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    4 * (p₁ * p₂) ≤ (p₁ * p₂ - (p₁ * p₂).totient + 1) ^ 2 := by
  have hcop : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have htot : (p₁ * p₂).totient = (p₁ - 1) * (p₂ - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp₁, Nat.totient_prime hp₂]
  have hle : (p₁ - 1) * (p₂ - 1) ≤ p₁ * p₂ :=
    Nat.mul_le_mul (Nat.sub_le p₁ 1) (Nat.sub_le p₂ 1)
  have hp1 : 1 ≤ p₁ := hp₁.one_lt.le
  have hp2 : 1 ≤ p₂ := hp₂.one_lt.le
  rw [htot]
  zify [hle, hp1, hp2]
  nlinarith [sq_nonneg ((p₁ : ℤ) - (p₂ : ℤ))]

lemma c4_forall_f_eq_primeCounting_iff_composite_chain_hall (N₀ : ℕ) (_hN₀ : 2 ≤ N₀) :
    (∀ M : ℕ, 2 ≤ M → M ≤ N₀ → Erdos49.f M = M.primeCounting) ↔
      ∀ (C : Finset ℕ) (hne : C.Nonempty),
        (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime ∧ c ≤ N₀) →
        StrictMonoOn Nat.totient ↑C →
        C.card ≤ ((Finset.Ioo (C.min' hne).totient (C.max' hne)).filter Nat.Prime).card := by
  constructor
  · intro h C hne hC hmono
    set c₁ := C.min' hne
    set M := C.max' hne
    have hc₁_mem : c₁ ∈ C := C.min'_mem hne
    have hM_mem : M ∈ C := C.max'_mem hne
    obtain ⟨hc₁_4, hc₁_comp, _⟩ := hC c₁ hc₁_mem
    obtain ⟨hM_4, hM_comp, hM_le⟩ := hC M hM_mem
    have hc₁_le_M : c₁ ≤ M := C.min'_le M hM_mem
    have hc₁_tot : c₁.totient + 2 ≤ c₁ := c3_totient_add_two_le_of_composite hc₁_4 hc₁_comp
    set P_lo := (Finset.Icc 1 c₁.totient).filter Nat.Prime
    set A := P_lo ∪ C
    have hA_sub : A ⊆ Finset.Icc 1 M := by
      intro x hx
      rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp hx with hxP | hxC
      · simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hxP
        omega
      · have hx4 := (hC x hxC).1
        have hxM := C.le_max' x hxC
        omega
    have hdisj : Disjoint P_lo C := by
      rw [Finset.disjoint_left]
      intro x hxP hxC
      simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hxP
      have hmin := C.min'_le x hxC
      omega
    have hA_mono : StrictMonoOn Nat.totient ↑A := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_union] at hx hy
      rcases hx with hxP | hxC <;> rcases hy with hyP | hyC
      · simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hxP hyP
        rw [Nat.totient_prime hxP.2, Nat.totient_prime hyP.2]
        have := hxP.2.two_le; have := hyP.2.two_le; omega
      · simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hxP
        rw [Nat.totient_prime hxP.2]
        have h1 : c₁.totient ≤ y.totient := by
          rcases eq_or_lt_of_le (C.min'_le y hyC) with heq | hlt
          · exact le_of_eq (congrArg Nat.totient heq)
          · exact (hmono hc₁_mem hyC hlt).le
        have := hxP.2.two_le
        omega
      · simp only [P_lo, Finset.mem_filter, Finset.mem_Icc] at hyP
        have hmin := C.min'_le x hxC
        omega
      · exact hmono hxC hyC hxy
    have hA_card : A.card ≤ Erdos49.f M := c4_card_le_f hA_sub hA_mono
    rw [h M (by omega) hM_le, Finset.card_union_of_disjoint hdisj,
        c4_card_filter_prime_Icc_eq_primeCounting] at hA_card
    have hsplit := c4_primeCounting_split_of_not_prime (a := c₁.totient) (M := M)
      (by omega) hM_comp
    omega
  · intro h_hall M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro hM2 hM_le
      apply le_antisymm _ (c4_primeCounting_le_f M)
      obtain ⟨A, hA_sub, hA_mono, hA_card⟩ := c3_exists_optimal_set M
      rw [← hA_card]
      by_cases hM_eq2 : M = 2
      · subst hM_eq2
        have hpi2 : (2 : ℕ).primeCounting = 1 := by decide
        rw [hpi2]
        by_contra hgt
        have h2le : 2 ≤ A.card := by omega
        have hAeq : A = Finset.Icc 1 2 :=
          Finset.eq_of_subset_of_card_le hA_sub (by simpa using h2le)
        have h1A : 1 ∈ A := by rw [hAeq]; decide
        have h2A : 2 ∈ A := by rw [hAeq]; decide
        have hlt := hA_mono h1A h2A (by decide : (1 : ℕ) < 2)
        have : (1 : ℕ).totient = 1 ∧ (2 : ℕ).totient = 1 := by decide
        omega
      · have hM3 : 3 ≤ M := by omega
        by_cases hMA : M ∈ A
        · by_cases hMp : M.Prime
          · have herase_sub : A.erase M ⊆ Finset.Icc 1 (M - 1) := by
              intro a ha
              rw [Finset.mem_erase] at ha
              have haI := Finset.mem_Icc.mp (hA_sub ha.2)
              rw [Finset.mem_Icc]
              omega
            have herase_mono : StrictMonoOn Nat.totient ↑(A.erase M) :=
              hA_mono.mono (Finset.coe_subset.mpr (Finset.erase_subset M A))
            have hle_f : (A.erase M).card ≤ Erdos49.f (M - 1) :=
              c4_card_le_f herase_sub herase_mono
            have hih := ih (M - 1) (by omega) (by omega) (by omega)
            rw [hih] at hle_f
            have hstep : M.primeCounting = (M - 1).primeCounting + 1 :=
              c3_primeCounting_prime_step hMp
            have hcard_erase : (A.erase M).card + 1 = A.card :=
              Finset.card_erase_add_one hMA
            omega
          · have hM4 : 4 ≤ M := by
              by_contra hlt4
              have hM3eq : M = 3 := by omega
              exact hMp (hM3eq ▸ Nat.prime_three)
            set S := A.filter (fun a => a = 1 ∨ a.Prime)
            by_cases hSne : S.Nonempty
            · set s := S.max' hSne
              have hsS : s ∈ S := S.max'_mem hSne
              have hsA : s ∈ A := (Finset.mem_filter.mp hsS).1
              have hs_prop : s = 1 ∨ s.Prime := (Finset.mem_filter.mp hsS).2
              have hs_le_M : s ≤ M := (Finset.mem_Icc.mp (hA_sub hsA)).2
              have hs_lt_M : s < M := by
                rcases hs_prop with hs1 | hsp
                · omega
                · have hne : s ≠ M := fun h => hMp (h ▸ hsp)
                  omega
              set A_lo := A.filter (fun a => a ≤ s)
              set C := A.filter (fun a => s < a)
              have hA_split : A_lo.card + C.card = A.card := by
                have hC_eq : C = A.filter (fun a => ¬ a ≤ s) := by
                  ext a
                  simp only [C, Finset.mem_filter, not_le]
                rw [hC_eq]
                exact c4_card_filter_add_card_filter_not A (fun a => a ≤ s)
              have hMC : M ∈ C := Finset.mem_filter.mpr ⟨hMA, hs_lt_M⟩
              have hneC : C.Nonempty := ⟨M, hMC⟩
              have hC_max : C.max' hneC = M := by
                apply le_antisymm
                · apply Finset.max'_le
                  intro c hc
                  exact (Finset.mem_Icc.mp (hA_sub (Finset.mem_filter.mp hc).1)).2
                · exact Finset.le_max' C M hMC
              have hC_comp : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime ∧ c ≤ N₀ := by
                intro c hc
                obtain ⟨hcA, hsc⟩ := Finset.mem_filter.mp hc
                have hcI := Finset.mem_Icc.mp (hA_sub hcA)
                have hc_notS : ¬ (c = 1 ∨ c.Prime) := by
                  intro hprop
                  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hcA, hprop⟩
                  have hle : c ≤ s := Finset.le_max' S c hcS
                  omega
                have hc4 : 4 ≤ c := by
                  by_contra hlt4
                  have hcases : c = 1 ∨ c = 2 ∨ c = 3 := by omega
                  rcases hcases with rfl | rfl | rfl
                  · exact hc_notS (Or.inl rfl)
                  · exact hc_notS (Or.inr Nat.prime_two)
                  · exact hc_notS (Or.inr Nat.prime_three)
                exact ⟨hc4, fun hp => hc_notS (Or.inr hp), by omega⟩
              have hC_mono : StrictMonoOn Nat.totient ↑C :=
                hA_mono.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
              set c₁ := C.min' hneC
              have hc₁C : c₁ ∈ C := C.min'_mem hneC
              have hc₁A : c₁ ∈ A := (Finset.mem_filter.mp hc₁C).1
              have hs_lt_c₁ : s < c₁ := (Finset.mem_filter.mp hc₁C).2
              have hc₁_tot_gt : s.totient < c₁.totient := hA_mono hsA hc₁A hs_lt_c₁
              have hs_le_tot : s ≤ c₁.totient ∧ 2 ≤ c₁.totient := by
                rcases hs_prop with hs1 | hsp
                · rw [hs1] at hc₁_tot_gt
                  have h1 : (1 : ℕ).totient = 1 := by decide
                  omega
                · rw [Nat.totient_prime hsp] at hc₁_tot_gt
                  have := hsp.two_le
                  omega
              obtain ⟨hc₁4, hc₁_comp, _⟩ := hC_comp c₁ hc₁C
              have hc₁_le_M : c₁ ≤ M := (Finset.mem_Icc.mp (hA_sub hc₁A)).2
              have hc₁_tot_lt : c₁.totient < M := by
                have := c3_totient_add_two_le_of_composite hc₁4 hc₁_comp
                omega
              have hAlo_sub : A_lo ⊆ Finset.Icc 1 c₁.totient := by
                intro a ha
                obtain ⟨haA, has⟩ := Finset.mem_filter.mp ha
                have haI := Finset.mem_Icc.mp (hA_sub haA)
                rw [Finset.mem_Icc]
                omega
              have hAlo_mono : StrictMonoOn Nat.totient ↑A_lo :=
                hA_mono.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
              have hAlo_le : A_lo.card ≤ c₁.totient.primeCounting := by
                have hle_f := c4_card_le_f hAlo_sub hAlo_mono
                have hih := ih c₁.totient hc₁_tot_lt hs_le_tot.2 (by omega)
                omega
              have hC_le : C.card ≤ ((Finset.Ioo c₁.totient M).filter Nat.Prime).card := by
                have h := h_hall C hneC hC_comp hC_mono
                rw [hC_max] at h
                exact h
              have hsplit := c4_primeCounting_split_of_not_prime hc₁_tot_lt hMp
              omega
            · have hneA : A.Nonempty := ⟨M, hMA⟩
              have hA_max : A.max' hneA = M := by
                apply le_antisymm
                · apply Finset.max'_le
                  intro a ha
                  exact (Finset.mem_Icc.mp (hA_sub ha)).2
                · exact Finset.le_max' A M hMA
              have hA_comp : ∀ c ∈ A, 4 ≤ c ∧ ¬ c.Prime ∧ c ≤ N₀ := by
                intro c hc
                have hcI := Finset.mem_Icc.mp (hA_sub hc)
                have hc_notS : ¬ (c = 1 ∨ c.Prime) := fun hprop =>
                  hSne ⟨c, Finset.mem_filter.mpr ⟨hc, hprop⟩⟩
                have hc4 : 4 ≤ c := by
                  by_contra hlt4
                  have hcases : c = 1 ∨ c = 2 ∨ c = 3 := by omega
                  rcases hcases with rfl | rfl | rfl
                  · exact hc_notS (Or.inl rfl)
                  · exact hc_notS (Or.inr Nat.prime_two)
                  · exact hc_notS (Or.inr Nat.prime_three)
                exact ⟨hc4, fun hp => hc_notS (Or.inr hp), by omega⟩
              have hA_le := h_hall A hneA hA_comp hA_mono
              rw [hA_max] at hA_le
              have hsub_p : (Finset.Ioo (A.min' hneA).totient M).filter Nat.Prime ⊆
                  (Finset.Icc 1 M).filter Nat.Prime := by
                intro p hp
                simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hp ⊢
                exact ⟨⟨hp.2.one_lt.le, by omega⟩, hp.2⟩
              have hcard_p := Finset.card_le_card hsub_p
              rw [c4_card_filter_prime_Icc_eq_primeCounting] at hcard_p
              omega
        · have hA_sub' : A ⊆ Finset.Icc 1 (M - 1) := by
            intro a ha
            have haI := Finset.mem_Icc.mp (hA_sub ha)
            have hne : a ≠ M := fun h => hMA (h ▸ ha)
            rw [Finset.mem_Icc]
            omega
          have hle_f : A.card ≤ Erdos49.f (M - 1) := c4_card_le_f hA_sub' hA_mono
          have hih := ih (M - 1) (by omega) (by omega) (by omega)
          have hmono_pi : (M - 1).primeCounting ≤ M.primeCounting :=
            Nat.monotone_primeCounting (by omega)
          omega

lemma c4_minimal_counterexample_f_eq_primeCounting_succ
    {N : ℕ} (hN : 2 ≤ N) (hne : Erdos49.f N ≠ N.primeCounting)
    (hmin : ∀ M : ℕ, 2 ≤ M → M < N → Erdos49.f M = M.primeCounting) :
    4 ≤ N ∧ ¬ N.Prime ∧ Erdos49.f N = N.primeCounting + 1 := by
  have hge := c4_primeCounting_le_f N
  have hgt : N.primeCounting < Erdos49.f N := by omega
  have hN4 : 4 ≤ N := by
    by_contra hlt4
    have hcases : N = 2 ∨ N = 3 := by omega
    rcases hcases with rfl | rfl
    · have h2 := c3_f_eq_half_succ_of_le_8 (by decide : 2 ≤ 2) (by decide : 2 ≤ 8)
      have hpi2 : (2 : ℕ).primeCounting = 1 := by decide
      omega
    · have h3 := c3_f_eq_half_succ_of_le_8 (by decide : 2 ≤ 3) (by decide : 3 ≤ 8)
      have hpi3 : (3 : ℕ).primeCounting = 2 := by decide
      omega
  have hcomp : ¬ N.Prime := by
    intro hNp
    have hiff := c4_f_prime_eq_primeCounting_iff_pred hNp (by omega)
    exact hne (hiff.mpr (hmin (N - 1) (by omega) (by omega)))
  have hsucc := c3_f_succ_le (N - 1)
  have hNeq : N - 1 + 1 = N := by omega
  rw [hNeq, hmin (N - 1) (by omega) (by omega)] at hsucc
  have hpi := c4_primeCounting_eq_pred_of_not_prime (by omega) hcomp
  exact ⟨hN4, hcomp, by omega⟩

lemma c4_minimal_counterexample_max_mem_optimal
    {N : ℕ} (hN : 2 ≤ N) (hne : Erdos49.f N ≠ N.primeCounting)
    (hmin : ∀ M : ℕ, 2 ≤ M → M < N → Erdos49.f M = M.primeCounting)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N) (hA_mono : StrictMonoOn Nat.totient ↑A)
    (hA_opt : A.card = Erdos49.f N) :
    N ∈ A := by
  obtain ⟨hN4, hcomp, hf_eq⟩ := c4_minimal_counterexample_f_eq_primeCounting_succ hN hne hmin
  by_contra hNA
  have hA_sub' : A ⊆ Finset.Icc 1 (N - 1) := by
    intro a ha
    have haI := Finset.mem_Icc.mp (hA_sub ha)
    have ha_ne : a ≠ N := fun h => hNA (h ▸ ha)
    rw [Finset.mem_Icc]
    omega
  have hle := c4_card_le_f hA_sub' hA_mono
  rw [hA_opt, hf_eq, hmin (N - 1) (by omega) (by omega)] at hle
  have hpi := c4_primeCounting_eq_pred_of_not_prime (by omega) hcomp
  omega

lemma c4_minimal_counterexample_exists_violating_chain
    {N : ℕ} (hN : 2 ≤ N) (hne : Erdos49.f N ≠ N.primeCounting)
    (hmin : ∀ M : ℕ, 2 ≤ M → M < N → Erdos49.f M = M.primeCounting) :
    ∃ (C : Finset ℕ) (hneC : C.Nonempty),
      (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime ∧ c ≤ N) ∧
      C.max' hneC = N ∧
      StrictMonoOn Nat.totient ↑C ∧
      ((Finset.Ioo (C.min' hneC).totient N).filter Nat.Prime).card < C.card := by
  have hiff := c4_forall_f_eq_primeCounting_iff_composite_chain_hall N hN
  have hnot_all : ¬ (∀ M : ℕ, 2 ≤ M → M ≤ N → Erdos49.f M = M.primeCounting) :=
    fun hall => hne (hall N hN le_rfl)
  have hnot_hall : ¬ (∀ (C : Finset ℕ) (hneC : C.Nonempty),
      (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime ∧ c ≤ N) →
      StrictMonoOn Nat.totient ↑C →
      C.card ≤ ((Finset.Ioo (C.min' hneC).totient (C.max' hneC)).filter Nat.Prime).card) :=
    fun hh => hnot_all (hiff.mpr hh)
  have hex : ∃ (C : Finset ℕ) (hneC : C.Nonempty),
      (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime ∧ c ≤ N) ∧
      StrictMonoOn Nat.totient ↑C ∧
      ((Finset.Ioo (C.min' hneC).totient (C.max' hneC)).filter Nat.Prime).card < C.card := by
    by_contra hnone
    apply hnot_hall
    intro C hneC hC hmono
    by_contra hlt
    exact hnone ⟨C, hneC, hC, hmono, by omega⟩
  obtain ⟨C, hneC, hC, hmono, hviol⟩ := hex
  have hmax_le : C.max' hneC ≤ N := (hC (C.max' hneC) (C.max'_mem hneC)).2.2
  have hmax_eq : C.max' hneC = N := by
    by_contra hne_max
    have hmax_lt : C.max' hneC < N := by omega
    have hmax_ge2 : 2 ≤ C.max' hneC := by
      have := (hC (C.max' hneC) (C.max'_mem hneC)).1
      omega
    have hprev := (c4_forall_f_eq_primeCounting_iff_composite_chain_hall (C.max' hneC) hmax_ge2).mp
      (fun M hM2 hMle => hmin M hM2 (by omega))
    have hle := hprev C hneC
      (fun c hc => ⟨(hC c hc).1, (hC c hc).2.1, C.le_max' c hc⟩) hmono
    omega
  rw [hmax_eq] at hviol
  exact ⟨C, hneC, hC, hmax_eq, hmono, hviol⟩

lemma c4_target_iff_composite_chain_hall :
    Erdos49PrimesMaximalTarget ↔
      ∀ (C : Finset ℕ) (hne : C.Nonempty),
        (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime) →
        StrictMonoOn Nat.totient ↑C →
        C.card ≤ ((Finset.Ioo (C.min' hne).totient (C.max' hne)).filter Nat.Prime).card := by
  constructor
  · intro h C hne hC hmono
    set N₀ := C.max' hne
    have hN₀ : 2 ≤ N₀ := by
      have := (hC N₀ (C.max'_mem hne)).1
      omega
    have hiff := (c4_forall_f_eq_primeCounting_iff_composite_chain_hall N₀ hN₀).mp
      (fun M hM2 _ => h M hM2)
    exact hiff C hne (fun c hc => ⟨(hC c hc).1, (hC c hc).2, C.le_max' c hc⟩) hmono
  · intro h N hN
    have hiff := (c4_forall_f_eq_primeCounting_iff_composite_chain_hall N hN).mpr
      (fun C hne hC hmono => h C hne (fun c hc => ⟨(hC c hc).1, (hC c hc).2.1⟩) hmono)
    exact hiff N hN le_rfl

lemma c4_target_of_composite_chain_sqrt_hall
    (hsqrt : ∀ (C : Finset ℕ) (hne : C.Nonempty),
      (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime) →
      StrictMonoOn Nat.totient ↑C →
      C.card ≤ ((Finset.Ioo (C.min' hne - (C.min' hne).sqrt) (C.max' hne)).filter Nat.Prime).card) :
    Erdos49PrimesMaximalTarget := by
  rw [c4_target_iff_composite_chain_hall]
  intro C hne hC hmono
  have hc1 := hC (C.min' hne) (C.min'_mem hne)
  have hdrop := c4_totient_add_sqrt_le_of_composite hc1.1 hc1.2
  have hsub : (Finset.Ioo (C.min' hne - (C.min' hne).sqrt) (C.max' hne)).filter Nat.Prime ⊆
      (Finset.Ioo (C.min' hne).totient (C.max' hne)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  exact le_trans (hsqrt C hne hC hmono) (Finset.card_le_card hsub)

lemma c4_target_implies_prime_in_totient_gap
    (htarget : Erdos49PrimesMaximalTarget)
    {N : ℕ} (hN : 4 ≤ N) (hcomp : ¬ N.Prime) :
    ∃ p : ℕ, p.Prime ∧ N.totient < p ∧ p < N := by
  have hhall := c4_target_iff_composite_chain_hall.mp htarget
  have hne : ({N} : Finset ℕ).Nonempty := Finset.singleton_nonempty N
  have hC : ∀ c ∈ ({N} : Finset ℕ), 4 ≤ c ∧ ¬ c.Prime := by
    intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    exact ⟨hN, hcomp⟩
  have hmono : StrictMonoOn Nat.totient ↑({N} : Finset ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    omega
  have hcard := hhall {N} hne hC hmono
  simp only [Finset.card_singleton, Finset.min'_singleton, Finset.max'_singleton] at hcard
  have hpos : 0 < ((Finset.Ioo N.totient N).filter Nat.Prime).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
  exact ⟨p, hp.2, hp.1.1, hp.1.2⟩

lemma c4_target_iff_singleton_and_multichain_hall :
    Erdos49PrimesMaximalTarget ↔
      (∀ N : ℕ, 4 ≤ N → ¬ N.Prime → ∃ p : ℕ, p.Prime ∧ N.totient < p ∧ p < N) ∧
      (∀ (C : Finset ℕ) (hne : C.Nonempty),
        2 ≤ C.card →
        (∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime) →
        StrictMonoOn Nat.totient ↑C →
        C.card ≤ ((Finset.Ioo (C.min' hne).totient (C.max' hne)).filter Nat.Prime).card) := by
  constructor
  · intro htarget
    exact ⟨fun N hN hcomp => c4_target_implies_prime_in_totient_gap htarget hN hcomp,
      fun C hne _ hC hmono => c4_target_iff_composite_chain_hall.mp htarget C hne hC hmono⟩
  · rintro ⟨hsing, hmulti⟩
    rw [c4_target_iff_composite_chain_hall]
    intro C hne hC hmono
    by_cases h2 : 2 ≤ C.card
    · exact hmulti C hne h2 hC hmono
    · have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos hne
      have hcard1 : C.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
      simp only [Finset.card_singleton, Finset.min'_singleton, Finset.max'_singleton]
      obtain ⟨ha4, hacomp⟩ := hC a (Finset.mem_singleton_self a)
      obtain ⟨p, hp, h1, h2⟩ := hsing a ha4 hacomp
      have hmem : p ∈ (Finset.Ioo a.totient a).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1, h2⟩, hp⟩
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨p, hmem⟩)

lemma c4_target_implies_composite_totient_lt_of_no_prime_between
    (htarget : Erdos49PrimesMaximalTarget)
    {a c : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime)
    (hgap : ∀ p : ℕ, p.Prime → a < p → c ≤ p) :
    c.totient < a := by
  obtain ⟨p, hp, hlt1, hlt2⟩ := c4_target_implies_prime_in_totient_gap htarget hc hcomp
  by_contra hge
  have hap : a < p := by omega
  have hcp := hgap p hp hap
  omega

lemma c4_target_implies_prime_between_prime_and_gt_in_strictMono
    (htarget : Erdos49PrimesMaximalTarget)
    {A : Finset ℕ} (hA_mono : StrictMonoOn Nat.totient ↑A)
    {p c : ℕ} (hpA : p ∈ A) (hcA : c ∈ A)
    (hp : p.Prime) (hlt : p < c) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ c := by
  by_cases hcp : c.Prime
  · exact ⟨c, hcp, hlt, le_rfl⟩
  · have hc4 : 4 ≤ c := by
      have hp2 := hp.two_le
      by_contra hlt4
      have hc3 : c = 3 := by omega
      exact hcp (hc3 ▸ Nat.prime_three)
    obtain ⟨q, hq, hq1, hq2⟩ := c4_target_implies_prime_in_totient_gap htarget hc4 hcp
    have htot := hA_mono hpA hcA hlt
    rw [Nat.totient_prime hp] at htot
    have hp2 := hp.two_le
    exact ⟨q, hq, by omega, by omega⟩

lemma c4_target_implies_oppermann_at_primes
    (htarget : Erdos49PrimesMaximalTarget)
    {q : ℕ} (hq : q.Prime) :
    ∃ p : ℕ, p.Prime ∧ q ^ 2 - q < p ∧ p < q ^ 2 := by
  have hge4 : 4 ≤ q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hq.two_le hq.two_le
  have hcomp : ¬ (q ^ 2).Prime := by
    intro hqp
    have h1 : q ∣ q ^ 2 := dvd_pow_self q (by decide)
    rcases hqp.eq_one_or_self_of_dvd q h1 with hq1 | hqq
    · exact hq.ne_one hq1
    · rw [sq] at hqq
      have h2 : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq.two_le
      have hq2 := hq.two_le
      omega
  have htot : (q ^ 2).totient = q ^ 2 - q := by
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2)]
    simp only [Nat.reduceSub, pow_one]
    rw [sq, Nat.mul_sub_left_distrib, mul_one]
  obtain ⟨p, hp, h1, h2⟩ := c4_target_implies_prime_in_totient_gap htarget hge4 hcomp
  rw [htot] at h1
  exact ⟨p, hp, h1, h2⟩

lemma c4_target_implies_prime_power_gap
    (htarget : Erdos49PrimesMaximalTarget)
    {q k : ℕ} (hq : q.Prime) (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ q ^ k - q ^ (k - 1) < p ∧ p < q ^ k := by
  have hge4 : 4 ≤ q ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq.two_le 2
      _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk
  have hcomp : ¬ (q ^ k).Prime := by
    intro hqp
    have hdvd : q ∣ q ^ k := dvd_pow_self q (by omega)
    rcases hqp.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · exact hq.ne_one h1
    · have hq2 : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk
      have hlt : q < q ^ 2 := by
        rw [sq]
        calc q = q * 1 := (mul_one q).symm
          _ < q * q := Nat.mul_lt_mul_of_pos_left hq.one_lt hq.pos
      omega
  have htot : (q ^ k).totient = q ^ k - q ^ (k - 1) := by
    rw [Nat.totient_prime_pow hq (by omega)]
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega)]
  obtain ⟨p, hp, h1, h2⟩ := c4_target_implies_prime_in_totient_gap htarget hge4 hcomp
  rw [htot] at h1
  exact ⟨p, hp, h1, h2⟩

lemma c4_target_implies_semiprime_gap
    (htarget : Erdos49PrimesMaximalTarget)
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    ∃ p : ℕ, p.Prime ∧ (p₁ - 1) * (p₂ - 1) < p ∧ p < p₁ * p₂ := by
  have hge4 : 4 ≤ p₁ * p₂ := Nat.mul_le_mul hp₁.two_le hp₂.two_le
  have hcomp : ¬ (p₁ * p₂).Prime := by
    intro hpp
    rcases hpp.eq_one_or_self_of_dvd p₁ (dvd_mul_right p₁ p₂) with h1 | h2
    · exact hp₁.ne_one h1
    · have h3 : p₁ * 2 ≤ p₁ * p₂ := Nat.mul_le_mul_left p₁ hp₂.two_le
      have hp1_2 := hp₁.two_le
      omega
  have hcop : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have htot : (p₁ * p₂).totient = (p₁ - 1) * (p₂ - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp₁, Nat.totient_prime hp₂]
  obtain ⟨p, hp, h1, h2⟩ := c4_target_implies_prime_in_totient_gap htarget hge4 hcomp
  rw [htot] at h1
  exact ⟨p, hp, h1, h2⟩

lemma c4_target_implies_wide_semiprime_gap
    (htarget : Erdos49PrimesMaximalTarget)
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    4 * (p₁ * p₂) ≤ (p₁ * p₂ - (p₁ * p₂).totient + 1) ^ 2 ∧
    ∃ p : ℕ, p.Prime ∧ (p₁ * p₂).totient < p ∧ p < p₁ * p₂ := by
  refine ⟨c4_semiprime_wide_gap_condition hp₁ hp₂ hne, ?_⟩
  have hcop : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have htot : (p₁ * p₂).totient = (p₁ - 1) * (p₂ - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp₁, Nat.totient_prime hp₂]
  rw [htot]
  exact c4_target_implies_semiprime_gap htarget hp₁ hp₂ hne

lemma c4_target_implies_two_primes_in_composite_pair_gap
    (htarget : Erdos49PrimesMaximalTarget)
    {c₁ c₂ : ℕ} (hc₁ : 4 ≤ c₁) (hcomp₁ : ¬ c₁.Prime)
    (hc₂ : 4 ≤ c₂) (hcomp₂ : ¬ c₂.Prime)
    (hlt : c₁ < c₂) (htot_lt : c₁.totient < c₂.totient) :
    2 ≤ ((Finset.Ioo c₁.totient c₂).filter Nat.Prime).card := by
  have hhall := c4_target_iff_composite_chain_hall.mp htarget
  let C : Finset ℕ := {c₁, c₂}
  have hne : C.Nonempty := ⟨c₁, by simp only [C, Finset.mem_insert, true_or]⟩
  have hC : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime := by
    intro c hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨hc₁, hcomp₁⟩
    · exact ⟨hc₂, hcomp₂⟩
  have hmono : StrictMonoOn Nat.totient ↑C := by
    intro a ha b hb hab
    simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · omega
    · exact htot_lt
    · omega
    · omega
  have hcard := hhall C hne hC hmono
  have hCcard : C.card = 2 := Finset.card_pair (by omega)
  have hCmin : C.min' hne = c₁ := by
    apply le_antisymm
    · exact Finset.min'_le C c₁ (by simp only [C, Finset.mem_insert, true_or])
    · apply Finset.le_min'
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
  have hCmax : C.max' hne = c₂ := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
    · exact Finset.le_max' C c₂ (by simp only [C, Finset.mem_insert, Finset.mem_singleton, or_true])
  rw [hCcard, hCmin, hCmax] at hcard
  exact hcard

lemma c4_target_implies_prime_squares_chain_gap
    (htarget : Erdos49PrimesMaximalTarget)
    {S : Finset ℕ} (hne : S.Nonempty) (hS : ∀ q ∈ S, q.Prime) :
    S.card ≤
      ((Finset.Ioo ((S.min' hne) ^ 2 - S.min' hne) ((S.max' hne) ^ 2)).filter Nat.Prime).card := by
  have hhall := c4_target_iff_composite_chain_hall.mp htarget
  set C := S.image (fun q => q ^ 2)
  have hneC : C.Nonempty := hne.image (fun q => q ^ 2)
  have hsq_inj : Set.InjOn (fun q : ℕ => q ^ 2) (S : Set ℕ) :=
    fun _ _ _ _ hab => Nat.pow_left_injective (by decide : 2 ≠ 0) hab
  have hC_card : C.card = S.card := Finset.card_image_of_injOn hsq_inj
  have hC_comp : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨q, hqS, rfl⟩
    have hq := hS q hqS
    refine ⟨?_, ?_⟩
    · rw [sq]; exact Nat.mul_le_mul hq.two_le hq.two_le
    · intro hqp
      have hdvd : q ∣ q ^ 2 := dvd_pow_self q (by decide)
      rcases hqp.eq_one_or_self_of_dvd q hdvd with h1 | hself
      · exact hq.ne_one h1
      · rw [sq] at hself
        have h2 : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq.two_le
        have hq2 := hq.two_le
        omega
  have htot_sq : ∀ q : ℕ, q.Prime → (q ^ 2).totient = q ^ 2 - q := by
    intro q hq
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2)]
    simp only [Nat.reduceSub, pow_one]
    rw [sq, Nat.mul_sub_left_distrib, mul_one]
  have hC_mono : StrictMonoOn Nat.totient ↑C := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    rcases Finset.mem_image.mp ha with ⟨q₁, hq₁S, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q₂, hq₂S, rfl⟩
    have hq₁ := hS q₁ hq₁S
    have hq₂ := hS q₂ hq₂S
    rw [htot_sq q₁ hq₁, htot_sq q₂ hq₂]
    have hqlt : q₁ < q₂ := by
      by_contra hge
      have hle : q₂ ≤ q₁ := by omega
      have hsq : q₂ ^ 2 ≤ q₁ ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    have h1 : q₁ ≤ q₁ ^ 2 := by rw [sq]; exact Nat.le_mul_self q₁
    have h2 : q₂ ≤ q₂ ^ 2 := by rw [sq]; exact Nat.le_mul_self q₂
    have hqlt_z : (q₁ : ℤ) < (q₂ : ℤ) := by exact_mod_cast hqlt
    have hq1_z : (2 : ℤ) ≤ (q₁ : ℤ) := by exact_mod_cast hq₁.two_le
    zify [h1, h2]
    nlinarith
  have hC_min : C.min' hneC = (S.min' hne) ^ 2 := by
    apply le_antisymm
    · exact Finset.min'_le C _ (Finset.mem_image_of_mem _ (S.min'_mem hne))
    · apply Finset.le_min'
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨q, hqS, rfl⟩
      exact Nat.pow_le_pow_left (S.min'_le q hqS) 2
  have hC_max : C.max' hneC = (S.max' hne) ^ 2 := by
    apply le_antisymm
    · apply Finset.max'_le
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨q, hqS, rfl⟩
      exact Nat.pow_le_pow_left (S.le_max' q hqS) 2
    · exact Finset.le_max' C _ (Finset.mem_image_of_mem _ (S.max'_mem hne))
  have hres := hhall C hneC hC_comp hC_mono
  rw [hC_card, hC_min, hC_max, htot_sq (S.min' hne) (hS _ (S.min'_mem hne))] at hres
  exact hres

lemma c4_exists_prime_in_totient_gap_of_prime_in_sqrt_gap
    {c : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime)
    (hex : ∃ p : ℕ, p.Prime ∧ c - c.sqrt < p ∧ p < c) :
    ∃ p : ℕ, p.Prime ∧ c.totient < p ∧ p < c := by
  obtain ⟨p, hp, h1, h2⟩ := hex
  have hdrop := c4_totient_add_sqrt_le_of_composite hc hcomp
  exact ⟨p, hp, by omega, h2⟩

lemma c4_exists_prime_in_totient_gap_of_prime_in_two_sqrt_gap
    {c : ℕ} (hc : 4 ≤ c) (hcomp : ¬ c.Prime)
    (hnsq : ∀ q : ℕ, q.Prime → c ≠ q ^ 2)
    (hex : ∃ p : ℕ, p.Prime ∧ c + 1 - 2 * c.sqrt < p ∧ p < c) :
    ∃ p : ℕ, p.Prime ∧ c.totient < p ∧ p < c := by
  obtain ⟨p, hp, h1, h2⟩ := hex
  have hdrop := c4_totient_add_two_sqrt_le_succ_of_composite_not_prime_sq hc hcomp hnsq
  exact ⟨p, hp, by omega, h2⟩

lemma c4_target_implies_composite_chain_in_prime_gap_card_le
    (htarget : Erdos49PrimesMaximalTarget)
    {a b : ℕ} {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime ∧ a < c ∧ c < b)
    (hgap : ∀ p : ℕ, p.Prime → a < p → b ≤ p)
    (hmono : StrictMonoOn Nat.totient ↑C) :
    C.card ≤ ((Finset.Ioc (C.min' hne).totient a).filter Nat.Prime).card := by
  have hhall := c4_target_iff_composite_chain_hall.mp htarget
    C hne (fun c hc => ⟨(hC c hc).1, (hC c hc).2.1⟩) hmono
  have hsub : (Finset.Ioo (C.min' hne).totient (C.max' hne)).filter Nat.Prime ⊆
      (Finset.Ioc (C.min' hne).totient a).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    have hmax_lt_b : C.max' hne < b := (hC (C.max' hne) (C.max'_mem hne)).2.2.2
    by_contra hgt
    have hap : a < p := by omega
    have hbp := hgap p hp.2 hap
    omega
  exact le_trans hhall (Finset.card_le_card hsub)

lemma c4_target_implies_legendre_below_prime_sq
    (htarget : Erdos49PrimesMaximalTarget)
    {q : ℕ} (hq : q.Prime) :
    ∃ p : ℕ, p.Prime ∧ (q - 1) ^ 2 < p ∧ p < q ^ 2 := by
  obtain ⟨p, hp, h1, h2⟩ := c4_target_implies_oppermann_at_primes htarget hq
  have hle : (q - 1) ^ 2 ≤ q ^ 2 - q := by
    have hq_le : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
    have hq1_z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.one_lt.le
    zify [hq_le, hq.one_lt.le]
    nlinarith
  exact ⟨p, hp, by omega, h2⟩

lemma c5_primeCounting_succ_step (n : ℕ) :
    (n + 1).primeCounting = n.primeCounting + if (n + 1).Prime then 1 else 0 := by
  unfold Nat.primeCounting Nat.primeCounting'
  exact Nat.count_succ Nat.Prime (n + 1)

lemma c5_target_implies_goldbach_semiprime_chain_primes
    (htarget : Erdos49PrimesMaximalTarget)
    {q : ℕ} (hq : q.Prime) (S : Finset ℕ)
    (hS : ∀ a ∈ S, (a + 1) ^ 2 < q ∧ (q - a).Prime ∧ (q + a + 2).Prime) :
    S.card + 1 ≤ ((Finset.Ioo (q ^ 2 - q) (q ^ 2 + 2 * q)).filter Nat.Prime).card := by
  let g : ℕ → ℕ := fun a => (q - a) * (q + a + 2)
  have hq2 : 2 ≤ q := hq.two_le
  have hg_val : ∀ a ∈ S, a + 1 < q ∧ g a = q ^ 2 + 2 * q - a * (a + 2) ∧
      q ^ 2 < g a ∧ g a ≤ q ^ 2 + 2 * q := by
    intro a ha
    have ⟨hsq, _, _⟩ := hS a ha
    have haq : a + 1 < q := by nlinarith
    have hmul_lt : a * (a + 2) < q := by nlinarith
    refine ⟨haq, ?_, ?_, ?_⟩
    · dsimp only [g]
      zify [le_of_lt (lt_trans (Nat.lt_succ_self a) haq),
        show a * (a + 2) ≤ q ^ 2 + 2 * q by nlinarith]
      ring
    · dsimp only [g]
      zify [le_of_lt (lt_trans (Nat.lt_succ_self a) haq)]
      nlinarith
    · dsimp only [g]
      zify [le_of_lt (lt_trans (Nat.lt_succ_self a) haq)]
      nlinarith
  have hphi_g : ∀ a ∈ S, (g a).totient = q ^ 2 - (a + 1) ^ 2 := by
    intro a ha
    have ⟨hsq, hp1, hp2⟩ := hS a ha
    have haq : a + 1 < q := (hg_val a ha).1
    have hne : q - a ≠ q + a + 2 := by omega
    have hcop : (q - a).Coprime (q + a + 2) := (Nat.coprime_primes hp1 hp2).mpr hne
    have htot : (g a).totient = (q - a).totient * (q + a + 2).totient := Nat.totient_mul hcop
    rw [htot, Nat.totient_prime hp1, Nat.totient_prime hp2]
    have h1 : 1 ≤ q - a := by omega
    have h2 : 1 ≤ q + a + 2 := by omega
    zify [le_of_lt (lt_trans (Nat.lt_succ_self a) haq), h1, h2,
      show (a + 1) ^ 2 ≤ q ^ 2 by nlinarith]
    ring
  have hphi_q2 : (q ^ 2).totient = q ^ 2 - q := by
    rw [Nat.totient_prime_pow hq (by omega : 0 < 2)]
    simp only [show 2 - 1 = 1 by decide, pow_one]
    zify [hq.one_le, show q ≤ q ^ 2 by nlinarith]
    ring
  have hg_inj : Set.InjOn g ↑S := by
    intro a ha b hb hab
    have hga := (hg_val a ha).2.1
    have hgb := (hg_val b hb).2.1
    have hsqa := (hS a ha).1
    have hsqb := (hS b hb).1
    have heq : a * (a + 2) = b * (b + 2) := by
      have h1 : a * (a + 2) ≤ q ^ 2 + 2 * q := by nlinarith
      have h2 : b * (b + 2) ≤ q ^ 2 + 2 * q := by nlinarith
      omega
    nlinarith
  let C : Finset ℕ := insert (q ^ 2) (S.image g)
  have hne : C.Nonempty := Finset.insert_nonempty _ _
  have hq2_not_mem : q ^ 2 ∉ S.image g := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨a, ha, hga⟩
    have hlt := (hg_val a ha).2.2.1
    omega
  have hcard : C.card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hq2_not_mem, Finset.card_image_of_injOn hg_inj]
  have hC_comp : ∀ c ∈ C, 4 ≤ c ∧ ¬ c.Prime := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hmem
    · refine ⟨by nlinarith, ?_⟩
      rw [sq]
      exact Nat.not_prime_mul hq.ne_one hq.ne_one
    · rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
      have ⟨_, hp1, hp2⟩ := hS a ha
      refine ⟨by have := hp1.two_le; have := hp2.two_le; dsimp only [g]; nlinarith, ?_⟩
      exact Nat.not_prime_mul hp1.ne_one hp2.ne_one
  have hC_mono : StrictMonoOn Nat.totient ↑C := by
    intro x hx y hy hxy
    have hx' : x ∈ C := hx
    have hy' : y ∈ C := hy
    rcases Finset.mem_insert.mp hx' with rfl | hxm
    · rcases Finset.mem_insert.mp hy' with rfl | hym
      · exact (lt_irrefl _ hxy).elim
      · rcases Finset.mem_image.mp hym with ⟨b, hb, rfl⟩
        rw [hphi_q2, hphi_g b hb]
        have hsqb := (hS b hb).1
        have hqle : q ≤ q ^ 2 := by nlinarith
        omega
    · rcases Finset.mem_image.mp hxm with ⟨a, ha, rfl⟩
      rcases Finset.mem_insert.mp hy' with rfl | hym
      · have hlt := (hg_val a ha).2.2.1
        omega
      · rcases Finset.mem_image.mp hym with ⟨b, hb, rfl⟩
        rw [hphi_g a ha, hphi_g b hb]
        have hga := (hg_val a ha).2.1
        have hgb := (hg_val b hb).2.1
        have hsqa := (hS a ha).1
        have hsqb := (hS b hb).1
        have h1 : a * (a + 2) ≤ q ^ 2 + 2 * q := by nlinarith
        have h2 : b * (b + 2) ≤ q ^ 2 + 2 * q := by nlinarith
        have hab : b * (b + 2) < a * (a + 2) := by omega
        have hba : b < a := by nlinarith
        have hsq_lt : (b + 1) ^ 2 < (a + 1) ^ 2 := by nlinarith
        have hle : (a + 1) ^ 2 ≤ q ^ 2 := by nlinarith
        omega
  have hmin : C.min' hne = q ^ 2 := by
    apply le_antisymm
    · exact Finset.min'_le C (q ^ 2) (Finset.mem_insert_self _ _)
    · apply Finset.le_min'
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hmem
      · exact le_rfl
      · rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
        exact le_of_lt (hg_val a ha).2.2.1
  have hmax : C.max' hne ≤ q ^ 2 + 2 * q := by
    apply Finset.max'_le
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hmem
    · omega
    · rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
      exact (hg_val a ha).2.2.2
  have hhall := (c4_target_iff_composite_chain_hall.mp htarget) C hne hC_comp hC_mono
  rw [hcard, hmin, hphi_q2] at hhall
  refine le_trans hhall (Finset.card_le_card ?_)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hp ⊢
  exact ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 hmax⟩, hp.2⟩

end ProofHarness.Erdos49OppermannBarrier
